import Mathlib
import MellinAveraging.QuasiRandom
import MellinAveraging.PhaseWick.Matching

/-!
# Uniform-phase averages of products of factors

Analytic half of the phase-vs-Gaussian comparison (§4.3, text after eq:Gij; §4.2).  The phases
`θ_ℓ`, `ℓ ∈ Λ`, are independent and uniform (`QuasiRandom.phaseAvg`).  A factor is
`Y(θ) = ∑_{(ℓ,s)} u(ℓ,s) e^{± iθ_ℓ}` (`factor`).

* `integral_prod_atomPhase`: `⟨∏_r e^{± iθ_{ℓ_r}}⟩ = 1` if every `e^{iθ_ℓ}` meets its own
  conjugate `e^{-iθ_ℓ}` (the configuration is balanced) and `0` otherwise;
* `integral_prod_factor`: hence `⟨Y_1 ⋯ Y_n⟩ = phaseSum w`;
* `norm_integral_prod_factor_sub_wick_le`: `|⟨Y_1 ⋯ Y_n⟩ - wick| ≤ C(n/2,2) ρ wick(|w|)`;
* `integral_prod_factor_ofReal` + `phaseSum_le_wick`, `wick_sub_phaseSum_le`: for nonnegative
  weights `0 ≤ wick - ⟨Y_1 ⋯ Y_n⟩ ≤ C(n/2,2) ρ wick`.
-/

open Finset MeasureTheory

noncomputable section

namespace MellinAveraging.PhaseWick

open MellinAveraging.QuasiRandom

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}

/-- The sign of an atom as an integer. -/
def sgn : Bool → ℤ
  | true => 1
  | false => -1

/-- The phase `e^{± iθ_ℓ}` of the atom `(ℓ, ±)`. -/
def atomPhase (θ : Λ → ℝ) (a : Λ × Bool) : ℂ :=
  Complex.exp ((sgn a.2 : ℂ) * Complex.I * (θ a.1 : ℂ))

/-- A factor `Y(θ) = ∑_{(ℓ,s)} u(ℓ,s) e^{± iθ_ℓ}`. -/
def factor (u : Λ × Bool → ℂ) (θ : Λ → ℝ) : ℂ := ∑ a, u a * atomPhase θ a

omit [Fintype Λ] [DecidableEq Λ] in
lemma norm_atomPhase (θ : Λ → ℝ) (a : Λ × Bool) : ‖atomPhase θ a‖ = 1 := by
  rw [atomPhase, show (sgn a.2 : ℂ) * Complex.I * (θ a.1 : ℂ) =
    ((sgn a.2 * θ a.1 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [Fintype Λ] [DecidableEq Λ] in
lemma continuous_atomPhase (a : Λ × Bool) : Continuous fun θ : Λ → ℝ => atomPhase θ a := by
  unfold atomPhase
  fun_prop

/-- The net charge `#{r : c_r = (ℓ,+)} - #{r : c_r = (ℓ,-)}` of the label `ℓ`. -/
def charge (c : Fin n → Λ × Bool) (l : Λ) : ℤ := ∑ r with (c r).1 = l, sgn (c r).2

omit [Fintype Λ] in
lemma charge_eq (c : Fin n → Λ × Bool) (l : Λ) :
    charge c l = (#{r | c r = (l, true)} : ℤ) - #{r | c r = (l, false)} := by
  rw [charge, sum_filter]
  have : ∀ r, (if (c r).1 = l then sgn (c r).2 else 0) =
      (if c r = (l, true) then 1 else 0) - (if c r = (l, false) then 1 else 0) := by
    intro r
    generalize c r = a
    obtain ⟨l', b⟩ := a
    by_cases h : l' = l
    · subst h; cases b <;> simp [sgn]
    · simp [h]
  simp_rw [this]
  rw [sum_sub_distrib, sum_boole, sum_boole]

lemma balanced_iff_charge (c : Fin n → Λ × Bool) : Balanced c ↔ ∀ l, charge c l = 0 := by
  constructor
  · intro h l
    rw [charge_eq, h (l, true)]
    simp
  · intro h a
    obtain ⟨l, b⟩ := a
    have hl := h l
    rw [charge_eq, sub_eq_zero] at hl
    have hl' : #{r | c r = (l, true)} = #{r | c r = (l, false)} := by exact_mod_cast hl
    cases b
    · simpa using hl'.symm
    · simpa using hl'

omit [Fintype Λ] in
lemma prod_atomPhase (θ : Λ → ℝ) (c : Fin n → Λ × Bool) [Fintype Λ] :
    ∏ r, atomPhase θ (c r) = ∏ l, Complex.exp ((charge c l : ℂ) * Complex.I * (θ l : ℂ)) := by
  simp only [atomPhase]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  rw [← sum_fiberwise univ (fun r => (c r).1)
    (fun r => (sgn (c r).2 : ℂ) * Complex.I * (θ (c r).1 : ℂ))]
  refine sum_congr rfl fun l _ => ?_
  rw [charge, Int.cast_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [(mem_filter.mp hr).2]

omit [DecidableEq Λ] in
/-- `⟨∏_ℓ e^{i N_ℓ θ_ℓ}⟩ = 1` if all `N_ℓ = 0`, and `0` otherwise. -/
lemma integral_prod_exp_int (N : Λ → ℤ) :
    ∫ θ, ∏ l, Complex.exp ((N l : ℂ) * Complex.I * (θ l : ℂ)) ∂phaseAvg Λ =
      if ∀ l, N l = 0 then 1 else 0 := by
  rw [phaseAvg, integral_fintype_prod_eq_prod
    (fun l (x : ℝ) => Complex.exp ((N l : ℂ) * Complex.I * (x : ℂ)))]
  have h : ∀ l, ∫ x, Complex.exp ((N l : ℂ) * Complex.I * (x : ℂ)) ∂phaseMeasure =
      if N l = 0 then 1 else 0 := by
    intro l
    split_ifs with hl
    · simp [hl]
    · exact integral_phaseMeasure_exp_int (N l) hl
  simp_rw [h]
  rw [prod_boole]
  simp

/-- **The phase average of a product of phases**: `1` on balanced configurations, `0` otherwise. -/
theorem integral_prod_atomPhase (c : Fin n → Λ × Bool) :
    ∫ θ, ∏ r, atomPhase θ (c r) ∂phaseAvg Λ = if Balanced c then 1 else 0 := by
  simp_rw [prod_atomPhase]
  rw [integral_prod_exp_int]
  simp only [← balanced_iff_charge]

/-- **The phase average of a product of factors** is the sum over balanced configurations. -/
theorem integral_prod_factor (w : Fin n → Λ × Bool → ℂ) :
    ∫ θ, ∏ r, factor (w r) θ ∂phaseAvg Λ = phaseSum w := by
  have hexp : ∀ θ : Λ → ℝ, ∏ r, factor (w r) θ =
      ∑ c : Fin n → Λ × Bool, wt w c * ∏ r, atomPhase θ (c r) := by
    intro θ
    simp only [factor]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [wt, prod_mul_distrib]
  simp_rw [hexp]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_prod_atomPhase]
    rw [phaseSum, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  · intro c _
    refine integrable_phaseAvg_of_continuous
      (continuous_const.mul (continuous_finset_prod _ fun r _ => continuous_atomPhase (c r)))
      ‖wt w c‖ fun θ => ?_
    rw [norm_mul, norm_prod]
    simp [norm_atomPhase]

/-- **Phase average vs. Wick sum** (general complex weights): if every label carries at most the
fraction `ρ` of every pair covariance (of the absolute weights), then
`|⟨Y_1 ⋯ Y_n⟩ - wick w| ≤ C(n/2, 2) ρ wick |w|`. -/
theorem norm_integral_prod_factor_sub_wick_le (w : Fin n → Λ × Bool → ℂ) (ρ : ℝ)
    (hH : ∀ r s l, ∑ b, ‖w r (l, b)‖ * ‖w s (l, !b)‖ ≤
      ρ * pairCov (fun a => ‖w r a‖) (fun a => ‖w s a‖)) :
    ‖(∫ θ, ∏ r, factor (w r) θ ∂phaseAvg Λ) - wick w‖ ≤
      ((n / 2).choose 2 : ℝ) * ρ * wick (fun r a => ‖w r a‖) := by
  rw [integral_prod_factor]
  exact norm_phaseSum_sub_wick_le w ρ hH

omit [DecidableEq Λ] in
lemma phaseSum_ofReal [DecidableEq Λ] (v : Fin n → Λ × Bool → ℝ) :
    phaseSum (fun r a => (v r a : ℂ)) = ((phaseSum v : ℝ) : ℂ) := by
  simp [phaseSum, wt]

omit [DecidableEq Λ] in
lemma pairCov_ofReal (u v : Λ × Bool → ℝ) :
    pairCov (fun a => (u a : ℂ)) (fun a => (v a : ℂ)) = ((pairCov u v : ℝ) : ℂ) := by
  simp [pairCov]

omit [DecidableEq Λ] in
lemma wick_ofReal [DecidableEq Λ] (v : Fin n → Λ × Bool → ℝ) :
    wick (fun r a => (v r a : ℂ)) = ((wick v : ℝ) : ℂ) := by
  simp only [wick, pairCov_ofReal]
  push_cast
  rfl

/-- For real weights the phase average is the real number `phaseSum v`. -/
theorem integral_prod_factor_ofReal (v : Fin n → Λ × Bool → ℝ) :
    ∫ θ, ∏ r, factor (fun a => (v r a : ℂ)) θ ∂phaseAvg Λ = ((phaseSum v : ℝ) : ℂ) := by
  rw [integral_prod_factor, phaseSum_ofReal]

end MellinAveraging.PhaseWick

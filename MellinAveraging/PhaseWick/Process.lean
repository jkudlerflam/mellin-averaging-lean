import Mathlib
import MellinAveraging.QuasiRandom
import MellinAveraging.PhaseWick.PhaseAverage

/-!
# `V_0` with uniform phases is approximately a Gaussian process (§4.2)

With independent uniform phases `θ_p` in place of `ω_p y`, the paper treats
`V_0(y) = ∑_p α_p cos(ω_p y + θ_p)` as a Gaussian process with covariance
`C(y, y') = ∑_p α_p² cos(ω_p (y - y'))/2` (the display after "With independent uniform phases").
Here we quantify this at the level of all mixed moments.

* `V0`, `cov`, `gaussWick`: the process, its covariance and the Gaussian (Wick/Isserlis) value
  `∑_{perfect matchings π} ∏_{pairs} C(y_r, y_{π r})` of `E[V(y_1) ⋯ V(y_n)]` for the centered
  Gaussian process `V` with covariance `C`;
* `factor_vW`, `pairCov_vW`: `V_0(y)` is a factor in the sense of `PhaseAverage.lean`, and the
  pair covariance of two factors is `C(y, y')`;
* **`V0_moment_sub_gaussWick_le`**: if `α_p² ≤ A` for all `p`, then
  `|⟨V_0(y_1) ⋯ V_0(y_n)⟩_θ - gaussWick| ≤ C(n/2, 2) · #matchings(n) · (A/2) · V^{n/2 - 1}`,
  `V = ∑_p α_p²/2 = C(y, y)`;  `V0_moment_sub_gaussWick_le'` replaces `#matchings(n)` by `n!`.
-/

open Finset MeasureTheory

noncomputable section

namespace MellinAveraging.PhaseWick

open MellinAveraging.QuasiRandom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The process `V_0(y) = ∑_p α_p cos(ω_p y + θ_p)` with phases `θ`. -/
def V0 (α ω : ι → ℝ) (θ : ι → ℝ) (y : ℝ) : ℝ := ∑ p, α p * Real.cos (ω p * y + θ p)

/-- The covariance `C(y, y') = ∑_p α_p² cos(ω_p (y - y'))/2`. -/
def cov (α ω : ι → ℝ) (y y' : ℝ) : ℝ := ∑ p, α p ^ 2 * Real.cos (ω p * (y - y')) / 2

/-- The Gaussian (Wick) value of the `n`-point function with covariance `C`. -/
def gaussWick (α ω : ι → ℝ) {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ π ∈ matchings n, ∏ r ∈ firsts π, cov α ω (y r) (y (π r))

/-- The weights of `V_0(y)`: `(α_p/2) e^{± iω_p y}` on the atom `(p, ±)`. -/
def vW (α ω : ι → ℝ) (y : ℝ) (a : ι × Bool) : ℂ :=
  ((α a.1 / 2 : ℝ) : ℂ) * Complex.exp ((sgn a.2 : ℂ) * Complex.I * ((ω a.1 * y : ℝ) : ℂ))

omit [Fintype ι] [DecidableEq ι] in
lemma exp_sgn_mul_exp_sgn (b : Bool) (x z : ℝ) :
    Complex.exp ((sgn b : ℂ) * Complex.I * (x : ℂ)) * Complex.exp ((sgn b : ℂ) * Complex.I * (z : ℂ)) =
      Complex.exp ((sgn b : ℂ) * Complex.I * ((x + z : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma exp_sgn_mul_exp_sgn_not (b : Bool) (x z : ℝ) :
    Complex.exp ((sgn b : ℂ) * Complex.I * (x : ℂ)) *
        Complex.exp ((sgn (!b) : ℂ) * Complex.I * (z : ℂ)) =
      Complex.exp ((sgn b : ℂ) * Complex.I * ((x - z : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  cases b <;> simp only [sgn, Bool.not_true, Bool.not_false] <;> push_cast <;> ring

omit [Fintype ι] [DecidableEq ι] in
lemma exp_sgn_true_add_false (u : ℝ) :
    Complex.exp ((sgn true : ℂ) * Complex.I * (u : ℂ)) +
        Complex.exp ((sgn false : ℂ) * Complex.I * (u : ℂ)) = 2 * (Real.cos u : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  simp only [sgn, Int.cast_one, Int.cast_neg]
  ring_nf

omit [Fintype ι] [DecidableEq ι] in
lemma term_vW (a x z : ℝ) (b : Bool) :
    (a : ℂ) * Complex.exp ((sgn b : ℂ) * Complex.I * (x : ℂ)) *
        Complex.exp ((sgn b : ℂ) * Complex.I * (z : ℂ)) =
      (a : ℂ) * Complex.exp ((sgn b : ℂ) * Complex.I * ((x + z : ℝ) : ℂ)) := by
  rw [mul_assoc, exp_sgn_mul_exp_sgn]

omit [DecidableEq ι] in
lemma factor_vW (α ω : ι → ℝ) (θ : ι → ℝ) (y : ℝ) :
    factor (vW α ω y) θ = (V0 α ω θ y : ℂ) := by
  simp only [factor, vW, V0, atomPhase]
  rw [Fintype.sum_prod_type, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  dsimp only
  rw [term_vW, term_vW, ← mul_add, exp_sgn_true_add_false]
  push_cast
  ring

omit [DecidableEq ι] in
lemma pairCov_vW (α ω : ι → ℝ) (y y' : ℝ) :
    pairCov (vW α ω y) (vW α ω y') = (cov α ω y y' : ℂ) := by
  simp only [pairCov, vW, cov, flipAtom_fst, flipAtom_snd]
  rw [Fintype.sum_prod_type, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  dsimp only
  have e : ∀ b : Bool,
      ((α p / 2 : ℝ) : ℂ) * Complex.exp ((sgn b : ℂ) * Complex.I * ((ω p * y : ℝ) : ℂ)) *
        (((α p / 2 : ℝ) : ℂ) * Complex.exp ((sgn (!b) : ℂ) * Complex.I * ((ω p * y' : ℝ) : ℂ))) =
      ((α p ^ 2 / 4 : ℝ) : ℂ) *
        Complex.exp ((sgn b : ℂ) * Complex.I * ((ω p * y - ω p * y' : ℝ) : ℂ)) := by
    intro b
    rw [mul_mul_mul_comm, exp_sgn_mul_exp_sgn_not]
    push_cast
    ring
  rw [e true, e false, ← mul_add, exp_sgn_true_add_false,
    show ω p * (y - y') = ω p * y - ω p * y' by ring]
  push_cast
  ring

omit [DecidableEq ι] in
lemma norm_vW (α ω : ι → ℝ) (y : ℝ) (a : ι × Bool) : ‖vW α ω y a‖ = |α a.1| / 2 := by
  rw [vW, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show (sgn a.2 : ℂ) * Complex.I * ((ω a.1 * y : ℝ) : ℂ) =
      ((sgn a.2 * (ω a.1 * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, abs_div, abs_two]

omit [DecidableEq ι] in
lemma pairCov_norm_vW (α ω : ι → ℝ) (y y' : ℝ) :
    pairCov (fun a => ‖vW α ω y a‖) (fun a => ‖vW α ω y' a‖) = ∑ p, α p ^ 2 / 2 := by
  simp only [pairCov, norm_vW, flipAtom_fst]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool, ← sq_abs (α p)]
  dsimp only
  ring

/-- **Uniform-phase `V_0` vs. the Gaussian process with covariance `C`.**  If `α_p² ≤ A` for
all `p`, then for all `y_1, …, y_n`,
`|⟨V_0(y_1) ⋯ V_0(y_n)⟩_θ - ∑_π ∏_{pairs} C(y_r, y_{π r})|
  ≤ C(n/2, 2) · #matchings(n) · (A/2) · (∑_p α_p²/2)^{n/2 - 1}`. -/
theorem V0_moment_sub_gaussWick_le (α ω : ι → ℝ) (A : ℝ) (hA : ∀ p, α p ^ 2 ≤ A) {n : ℕ}
    (y : Fin n → ℝ) :
    |(∫ θ, ∏ r, V0 α ω θ (y r) ∂phaseAvg ι) - gaussWick α ω y| ≤
      ((n / 2).choose 2 : ℝ) * #(matchings n) * (A / 2) * (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1) := by
  set V := ∑ p, α p ^ 2 / 2 with hV
  have hVnn : 0 ≤ V := sum_nonneg fun p _ => by positivity
  set w : Fin n → ι × Bool → ℂ := fun r => vW α ω (y r) with hw
  -- the moment as a phase average of factors
  have hM : ((∫ θ, ∏ r, V0 α ω θ (y r) ∂phaseAvg ι : ℝ) : ℂ) =
      ∫ θ, ∏ r, factor (w r) θ ∂phaseAvg ι := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [hw, Complex.ofReal_prod, factor_vW]
  have hG : wick w = ((gaussWick α ω y : ℝ) : ℂ) := by
    simp only [wick, hw, pairCov_vW, gaussWick, Complex.ofReal_sum, Complex.ofReal_prod]
  have hGabs : wick (fun r a => ‖w r a‖) = #(matchings n) * V ^ (n / 2) := by
    simp only [wick, hw, pairCov_norm_vW]
    rw [← hV]
    have : ∀ π ∈ matchings n, ∏ r ∈ firsts π, V = V ^ (n / 2) := by
      intro π hπ
      rw [prod_const, (mem_matchings.mp hπ).card_firsts]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  -- the per-label fraction
  set ρ := A / 2 / V with hρ
  have hH : ∀ r s l, ∑ b, ‖w r (l, b)‖ * ‖w s (l, !b)‖ ≤
      ρ * pairCov (fun a => ‖w r a‖) (fun a => ‖w s a‖) := by
    intro r s l
    simp only [hw]
    rw [pairCov_norm_vW, ← hV, Fintype.sum_bool]
    simp only [norm_vW]
    have hl : |α l| / 2 * (|α l| / 2) + |α l| / 2 * (|α l| / 2) = α l ^ 2 / 2 := by
      rw [← sq_abs (α l)]; ring
    rw [hl]
    rcases hVnn.lt_or_eq with hVpos | hV0
    · rw [hρ, div_mul_cancel₀ _ hVpos.ne']
      linarith [hA l]
    · have : α l ^ 2 / 2 ≤ V := single_le_sum (f := fun p => α p ^ 2 / 2)
        (fun p _ => by positivity) (mem_univ l)
      rw [← hV0] at this ⊢
      have h0 : α l ^ 2 / 2 = 0 := le_antisymm this (by positivity)
      rw [h0, mul_zero]
  have key := norm_integral_prod_factor_sub_wick_le w ρ hH
  rw [← hM, hG, hGabs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at key
  refine key.trans (le_of_eq ?_)
  -- `C(m,2) ρ #M V^m = C(m,2) #M (A/2) V^{m-1}`
  rcases Nat.lt_or_ge (n / 2) 2 with hm | hm
  · rw [Nat.choose_eq_zero_of_lt hm]; simp
  · rcases hVnn.lt_or_eq with hVpos | hV0
    · have hpow : V ^ (n / 2) = V ^ (n / 2 - 1) * V := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n / 2)]
      rw [hpow, hρ]
      calc ((n / 2).choose 2 : ℝ) * (A / 2 / V) * (#(matchings n) * (V ^ (n / 2 - 1) * V))
          = ((n / 2).choose 2 : ℝ) * #(matchings n) * (A / 2) * V ^ (n / 2 - 1) * (V / V) := by
            ring
        _ = _ := by rw [div_self hVpos.ne', mul_one]
    · rw [hρ, ← hV0, div_zero, zero_pow (by omega : n / 2 ≠ 0),
        zero_pow (by omega : n / 2 - 1 ≠ 0)]
      simp

/-- The same with `#matchings(n) ≤ n!`. -/
theorem V0_moment_sub_gaussWick_le' (α ω : ι → ℝ) (A : ℝ) (hA : ∀ p, α p ^ 2 ≤ A) {n : ℕ}
    (y : Fin n → ℝ) :
    |(∫ θ, ∏ r, V0 α ω θ (y r) ∂phaseAvg ι) - gaussWick α ω y| ≤
      ((n / 2).choose 2 : ℝ) * n.factorial * (A / 2) * (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1) := by
  refine (V0_moment_sub_gaussWick_le α ω A hA y).trans ?_
  have hM : (#(matchings n) : ℝ) ≤ n.factorial := by
    have : #(matchings n) ≤ n.factorial := by
      calc #(matchings n) ≤ #(univ : Finset (Equiv.Perm (Fin n))) := card_filter_le _ _
        _ = n.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast this
  have hA0 : 0 ≤ A ∨ IsEmpty ι := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact Or.inr h
    · obtain ⟨p⟩ := h
      exact Or.inl ((sq_nonneg _).trans (hA p))
  rcases hA0 with hA0 | hι
  · have hV : 0 ≤ (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1) :=
      pow_nonneg (sum_nonneg fun p _ => by positivity) _
    have h2 : 0 ≤ ((n / 2).choose 2 : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hM h2
    have h3 : 0 ≤ A / 2 * (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1) := mul_nonneg (by linarith) hV
    calc ((n / 2).choose 2 : ℝ) * #(matchings n) * (A / 2) * (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1)
        = ((n / 2).choose 2 * #(matchings n) : ℝ) * (A / 2 * (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1)) := by
          ring
      _ ≤ ((n / 2).choose 2 * n.factorial : ℝ) * (A / 2 * (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1)) :=
          mul_le_mul_of_nonneg_right this h3
      _ = _ := by ring
  · -- no phases: `V = 0`, and both bounds vanish unless `n / 2 ≤ 1`, where `C(n/2, 2) = 0`
    have hV : (∑ p, α p ^ 2 / 2) = 0 := by simp
    rcases Nat.lt_or_ge (n / 2) 2 with hm | hm
    · rw [Nat.choose_eq_zero_of_lt hm]; simp
    · rw [hV, zero_pow (by omega)]; simp

end MellinAveraging.PhaseWick

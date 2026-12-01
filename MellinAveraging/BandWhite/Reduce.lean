import Mathlib
import MellinAveraging.BandWhite.SiteModels
import MellinAveraging.BandWhite.Sensitivity

/-!
# Tridiagonal Gaussian noise → site noise (PROOF.md §1, §5)

For coefficient matrices `U : Fin L → Λ → ℝ` (sites) and `B : ℕ → Λ → ℝ` (bonds) and a standard
Gaussian vector `g` on `Λ`, the tridiagonal noise `tridiag (linComb U g) (linComb B g)` on the free
edge operator `H₀ = paperEdgeOp L` is replaced by its site reduction `ξ = gaussPot (siteRed U B) g`:

    |E 𝔷(H₀ + tridiag(Ug, Bg); τ) - E 𝔷(H₀ + diag ξ; τ)| ≤ K (1 + log₂ L)^A L^{-1/6}

(**`tridiag_site_reduce`**), given the growth estimate `I4.UniformGaussGrowth`.

* **`bondOK_of_abs_le`** (deterministic): if `|B_j| ≤ √L/4` on all bonds `j + 1 < L`, the bond
  condition `BondOK L (L^{-1/6}) B` holds (shallow bonds `4(j+2) > L`:
  `L^{-1/6} h_j = √(j+1) ≥ √L/4`; deep bonds: `W_j, W_{j+1} ≥ L^{1/6}√L`).
* On the good event `G = {|B_j g| ≤ √L/4 ∀ j}` the thermal sandwich gives
  `S₊ ≤ 𝔷_tri ≤ S₋`, `S± = thermalRe H₀ ((1±η)τ) (ξ/(1±η))`, `η = L^{-1/6}`.
* Off `G`, both `𝔷_tri` and `S₊` are bounded by the crude bound `L^n e^{T(max|U g| + 2 max|B g|)}`
  (`prod_trace_exp_le_crude'`), and the indicator of `Gᶜ` by the Chernoff weight
  `Σ_k e^{s(|B_k g| - √L/4)}`; the product is majorized pointwise by `reduceBad`, a sum of
  exponentials of absolute values of Gaussian linear forms, whose mean is
  `≤ 6 L^{n+2} e^{-L^{2/3}/128}` (`s = L^{1/6}/16`, `T ≤ Σ_a β_a`).
* `thermal_rescale_sensitivity` with `c = 1 ± η` compares `E S±` with the site model.
-/

open Matrix NormedSpace Finset MeasureTheory ProbabilityTheory

namespace MellinAveraging.BandWhite

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit

noncomputable section

/-! ### The deterministic bond condition -/

/-- **Deterministic bond condition**: if every bond `j + 1 < L` has `|B_j| ≤ √L / 4`, then
`BondOK L (L^{-1/6}) B`. -/
theorem bondOK_of_abs_le {L : ℕ} (hL : 1 ≤ L) {B : ℕ → ℝ}
    (hB : ∀ j, j + 1 < L → |B j| ≤ √(L : ℝ) / 4) :
    BondOK L ((L : ℝ) ^ (-(1 / 6 : ℝ))) B := by
  intro j hj
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hc : (L : ℝ) ^ (-(1 / 6 : ℝ)) * (L : ℝ) ^ ((1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hsL := Real.sqrt_nonneg (L : ℝ)
  have hsqL := Real.sq_sqrt hLpos.le
  have hBj := hB j hj
  have hc0 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  by_cases hdeep : 4 * (j + 2) ≤ L
  · right
    have hsq : ∀ m : ℕ, m ≤ j + 2 → √(m : ℝ) ≤ √(L : ℝ) / 2 := by
      intro m hm
      have h4 : 4 * (m : ℝ) ≤ L := by exact_mod_cast (by omega : 4 * m ≤ L)
      have := Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    have hW : ∀ i : Fin L, (i : ℕ) ≤ j + 1 →
        (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) ≤ paperPot L i := by
      intro i hi
      have h1 : √(((i : ℕ) : ℝ) + 1) ≤ √(L : ℝ) / 2 := by
        have := hsq ((i : ℕ) + 1) (by omega)
        rwa [Nat.cast_succ] at this
      unfold paperPot paperBond paperHop
      split_ifs with h0
      · nlinarith [mul_nonneg hc0 hsL, mul_le_mul_of_nonneg_left h1 hc0]
      · have h2 : √((((i : ℕ) - 1 : ℕ) : ℝ) + 1) ≤ √(L : ℝ) / 2 := by
          have := hsq ((i : ℕ) - 1 + 1) (by omega)
          rwa [Nat.cast_succ] at this
        nlinarith [mul_nonneg hc0 hsL, mul_le_mul_of_nonneg_left h1 hc0,
          mul_le_mul_of_nonneg_left h2 hc0]
    have hm : (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) ≤
        min (paperPot L ⟨j, by omega⟩) (paperPot L ⟨j + 1, hj⟩) :=
      le_min (hW _ (by simp)) (hW _ (by simp))
    have hη0 : 0 ≤ (L : ℝ) ^ (-(1 / 6 : ℝ)) := by positivity
    calc 4 * |B j| ≤ √(L : ℝ) := by linarith
      _ = (L : ℝ) ^ (-(1 / 6 : ℝ)) * ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ)) := by
          rw [← mul_assoc, hc, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hη0
  · left
    have h16 : (L : ℝ) ≤ 16 * ((j : ℝ) + 1) := by exact_mod_cast (by omega : L ≤ 16 * (j + 1))
    have hs : √(L : ℝ) / 4 ≤ √((j : ℝ) + 1) := by
      have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
      nlinarith [Real.sqrt_nonneg ((j : ℝ) + 1)]
    unfold paperBond paperHop
    rw [← mul_assoc, hc, one_mul]
    linarith

/-! ### Gaussian exponential moments of `|linear form|` -/

section Gauss

variable {Λ : Type*} [Fintype Λ]

lemma reduce_integrable_exp_lin (v : Λ → ℝ) :
    Integrable (fun g : Λ → ℝ => Real.exp (∑ l, v l * g l)) (CorrelatedDiag.stdGauss Λ) := by
  refine (I4.integrable_exp_sum_abs (Λ := Λ) fun l => |v l|).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun l _ => ?_)
  calc v l * g l ≤ |v l * g l| := le_abs_self _
    _ = |v l| * |g l| := abs_mul _ _

lemma reduce_exp_abs_le (c y : ℝ) :
    Real.exp (c * |y|) ≤ Real.exp (c * y) + Real.exp (-(c * y)) := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-(c * y))]
  · rw [abs_of_nonpos hy, show c * -y = -(c * y) by ring]; linarith [Real.exp_pos (c * y)]

lemma reduce_lin_smul (v : Λ → ℝ) (c : ℝ) (g : Λ → ℝ) :
    c * ∑ l, v l * g l = ∑ l, (c * v l) * g l := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring

lemma reduce_integrable_exp_abs_lin (v : Λ → ℝ) (c : ℝ) :
    Integrable (fun g : Λ → ℝ => Real.exp (c * |∑ l, v l * g l|))
      (CorrelatedDiag.stdGauss Λ) := by
  refine ((reduce_integrable_exp_lin (fun l => c * v l)).add
    (reduce_integrable_exp_lin (fun l => -c * v l))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := reduce_exp_abs_le c (∑ l, v l * g l)
  rw [neg_mul_eq_neg_mul, reduce_lin_smul, reduce_lin_smul] at h
  exact h

/-- `E e^{c|Σ_l v_l g_l|} ≤ 2 e^{c² Σ_l v_l² / 2}`. -/
lemma reduce_integral_exp_abs_lin_le (v : Λ → ℝ) (c : ℝ) :
    ∫ g, Real.exp (c * |∑ l, v l * g l|) ∂CorrelatedDiag.stdGauss Λ ≤
      2 * Real.exp (c ^ 2 * (∑ l, v l ^ 2) / 2) := by
  have h1 := reduce_integrable_exp_lin (Λ := Λ) (fun l => c * v l)
  have h2 := reduce_integrable_exp_lin (Λ := Λ) (fun l => -c * v l)
  calc ∫ g, Real.exp (c * |∑ l, v l * g l|) ∂CorrelatedDiag.stdGauss Λ
      ≤ ∫ g, (Real.exp (∑ l, (c * v l) * g l) + Real.exp (∑ l, (-c * v l) * g l))
          ∂CorrelatedDiag.stdGauss Λ := by
        refine integral_mono (reduce_integrable_exp_abs_lin v c) (h1.add h2) fun g => ?_
        have h := reduce_exp_abs_le c (∑ l, v l * g l)
        rw [neg_mul_eq_neg_mul, reduce_lin_smul, reduce_lin_smul] at h
        exact h
    _ = 2 * Real.exp (c ^ 2 * (∑ l, v l ^ 2) / 2) := by
        rw [integral_add h1 h2, integral_exp_linear, integral_exp_linear]
        have e1 : ∑ l, (c * v l) ^ 2 / 2 = c ^ 2 * (∑ l, v l ^ 2) / 2 := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun l _ => by ring
        have e2 : ∑ l, (-c * v l) ^ 2 / 2 = c ^ 2 * (∑ l, v l ^ 2) / 2 := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [e1, e2]
        ring

end Gauss

/-! ### Elementary inequalities -/

lemma reduce_exp_mul_exp_le (p q : ℝ) :
    Real.exp p * Real.exp q ≤ Real.exp (2 * p) + Real.exp (2 * q) := by
  have e1 : Real.exp (2 * p) = Real.exp p * Real.exp p := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (2 * q) = Real.exp q * Real.exp q := by rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  nlinarith [sq_nonneg (Real.exp p - Real.exp q), Real.exp_pos p, Real.exp_pos q]

lemma reduce_tridiag_zero {L : ℕ} (x : Fin L → ℝ) : tridiag x (0 : ℕ → ℝ) = diagonal x := by
  ext i j
  by_cases h : i = j
  · subst h; simp [tridiag]
  · simp [tridiag, hopStep, h]

/-- `x^{6(n+2)} e^{-x⁴/128} ≤ 128^k k! / x` for `x ≥ 1`, `k = 2n + 4`. -/
lemma reduce_poly_exp_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (x ^ 6) ^ (n + 2) * Real.exp (-(x ^ 4 / 128)) ≤
      128 ^ (2 * n + 4) * ((2 * n + 4).factorial : ℝ) / x := by
  have hx0 : 0 < x := by linarith
  set k := 2 * n + 4 with hk
  set y := x ^ 4 / 128 with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 := Real.pow_div_factorial_le_exp y hy0 k
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hf] at h1
  have hyk : x ^ (8 * n + 16) = 128 ^ k * y ^ k := by
    rw [hy, div_pow, ← pow_mul, hk]
    field_simp
    ring_nf
  have h2 : x ^ (6 * n + 13) ≤ x ^ (8 * n + 16) := pow_le_pow_right₀ hx (by omega)
  have hey := Real.exp_pos y
  have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have h4 : x ^ (6 * n + 13) ≤ 128 ^ k * (k.factorial : ℝ) * Real.exp y := by
    have : (0 : ℝ) ≤ 128 ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 this]
  rw [le_div_iff₀ hx0]
  have e : (x ^ 6) ^ (n + 2) * Real.exp (-y) * x = x ^ (6 * n + 13) * Real.exp (-y) := by
    rw [← pow_mul]; ring
  rw [e]
  have hey' := Real.exp_pos (-y)
  calc x ^ (6 * n + 13) * Real.exp (-y) ≤
        128 ^ k * (k.factorial : ℝ) * Real.exp y * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right h4 hey'.le
    _ = 128 ^ k * (k.factorial : ℝ) := by rw [mul_assoc _ (Real.exp y), h3, mul_one]

/-! ### The bad-event majorant -/

section Bad

variable {L : ℕ} {Λ : Type*} [Fintype Λ]

/-- The bad-event majorant
`L^n e^{-sa} (L (Σ_j e^{4T|U_j g|} + Σ_j e^{8T|B_j g|}) + Σ_k e^{2s|B_k g|})`. -/
def reduceBad (n : ℕ) (T s a : ℝ) (U : Fin L → Λ → ℝ) (B : ℕ → Λ → ℝ) (g : Λ → ℝ) : ℝ :=
  (L : ℝ) ^ n * Real.exp (-(s * a)) *
    ((L : ℝ) * (∑ j : Fin L, Real.exp (4 * T * |linComb U g j|) +
        ∑ j : Fin L, Real.exp (8 * T * |linComb B g j|)) +
      ∑ k : Fin L, Real.exp (2 * s * |linComb B g k|))

lemma reduceBad_nonneg (n : ℕ) (T s a : ℝ) (U : Fin L → Λ → ℝ) (B : ℕ → Λ → ℝ) (g : Λ → ℝ) :
    0 ≤ reduceBad n T s a U B g := by
  unfold reduceBad; positivity

/-- **Crude bound off the good event**: if some bond `k` has `|B_k g| > a`, then
`L^n e^{T(|U_{j₀} g| + 2|B_{j₁} g|)} ≤ reduceBad`. -/
lemma reduce_crude_le_bad (hL : 1 ≤ L) (n : ℕ) (U : Fin L → Λ → ℝ) (B : ℕ → Λ → ℝ)
    (g : Λ → ℝ) {T s a : ℝ} (hs : 0 ≤ s) (hbad : ∃ j, j + 1 < L ∧ a < |linComb B g j|)
    (j₀ j₁ : Fin L) :
    (L : ℝ) ^ n * Real.exp (T * (|linComb U g j₀| + 2 * |linComb B g j₁|)) ≤
      reduceBad n T s a U B g := by
  obtain ⟨k, hk, hka⟩ := hbad
  set u := |linComb U g j₀| with hu
  set b := |linComb B g j₁| with hb
  set X := |linComb B g k| with hX
  have hLn : 0 ≤ (L : ℝ) ^ n := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set SU := ∑ j : Fin L, Real.exp (4 * T * |linComb U g j|) with hSU
  set SB := ∑ j : Fin L, Real.exp (8 * T * |linComb B g j|) with hSB
  set SX := ∑ k : Fin L, Real.exp (2 * s * |linComb B g k|) with hSX
  have h1 : Real.exp (T * (u + 2 * b)) ≤
      Real.exp (-(s * a)) * (Real.exp (T * (u + 2 * b)) * Real.exp (s * X)) := by
    have : 1 ≤ Real.exp (-(s * a)) * Real.exp (s * X) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    nlinarith [Real.exp_pos (T * (u + 2 * b))]
  have h2 := reduce_exp_mul_exp_le (T * (u + 2 * b)) (s * X)
  have h3 : Real.exp (2 * (T * (u + 2 * b))) ≤ Real.exp (4 * T * u) + Real.exp (8 * T * b) := by
    have := reduce_exp_mul_exp_le (2 * T * u) (4 * T * b)
    rw [← Real.exp_add] at this
    have e1 : 2 * T * u + 4 * T * b = 2 * (T * (u + 2 * b)) := by ring
    have e2 : 2 * (2 * T * u) = 4 * T * u := by ring
    have e3 : 2 * (4 * T * b) = 8 * T * b := by ring
    rw [e1, e2, e3] at this
    exact this
  have hu' : Real.exp (4 * T * u) ≤ SU :=
    Finset.single_le_sum (f := fun j : Fin L => Real.exp (4 * T * |linComb U g j|))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j₀)
  have hb' : Real.exp (8 * T * b) ≤ SB :=
    Finset.single_le_sum (f := fun j : Fin L => Real.exp (8 * T * |linComb B g j|))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j₁)
  have hX' : Real.exp (2 * (s * X)) ≤ SX := by
    have := Finset.single_le_sum (f := fun j : Fin L => Real.exp (2 * s * |linComb B g j|))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ (⟨k, by omega⟩ : Fin L))
    rw [show 2 * (s * X) = 2 * s * X by ring]
    exact this
  have hS0 : 0 ≤ SU + SB := by positivity
  have h4 : Real.exp (T * (u + 2 * b)) * Real.exp (s * X) ≤ (L : ℝ) * (SU + SB) + SX := by
    have : SU + SB ≤ (L : ℝ) * (SU + SB) := by nlinarith
    linarith
  unfold reduceBad
  rw [← hSU, ← hSB, ← hSX]
  calc (L : ℝ) ^ n * Real.exp (T * (u + 2 * b))
      ≤ (L : ℝ) ^ n * (Real.exp (-(s * a)) * (Real.exp (T * (u + 2 * b)) * Real.exp (s * X))) :=
        mul_le_mul_of_nonneg_left h1 hLn
    _ ≤ (L : ℝ) ^ n * (Real.exp (-(s * a)) * ((L : ℝ) * (SU + SB) + SX)) := by
        gcongr
    _ = _ := by ring

lemma reduce_integrable_bad (n : ℕ) (T s a : ℝ) (U : Fin L → Λ → ℝ) (B : ℕ → Λ → ℝ) :
    Integrable (fun g => reduceBad n T s a U B g) (CorrelatedDiag.stdGauss Λ) := by
  unfold reduceBad
  refine Integrable.const_mul ?_ _
  refine Integrable.add (Integrable.const_mul (Integrable.add ?_ ?_) _) ?_
  · exact integrable_finsetSum _ fun j _ => reduce_integrable_exp_abs_lin (U j) (4 * T)
  · exact integrable_finsetSum _ fun j _ => reduce_integrable_exp_abs_lin (B j) (8 * T)
  · exact integrable_finsetSum _ fun j _ => reduce_integrable_exp_abs_lin (B j) (2 * s)

/-- **Mean of the bad-event majorant.** -/
lemma reduce_integral_bad_le (n : ℕ) (T s a : ℝ) (U : Fin L → Λ → ℝ) (B : ℕ → Λ → ℝ)
    {σ2 M : ℝ} (hU : ∀ j, ∑ l, U j l ^ 2 ≤ σ2) (hB : ∀ j, ∑ l, B j l ^ 2 ≤ σ2)
    (h4 : (4 * T) ^ 2 * σ2 / 2 ≤ M) (h8 : (8 * T) ^ 2 * σ2 / 2 ≤ M)
    (hs : (2 * s) ^ 2 * σ2 / 2 ≤ M) :
    ∫ g, reduceBad n T s a U B g ∂CorrelatedDiag.stdGauss Λ ≤
      (L : ℝ) ^ n * Real.exp (-(s * a)) *
        ((L : ℝ) * ((L : ℝ) * (2 * Real.exp M) + (L : ℝ) * (2 * Real.exp M)) +
          (L : ℝ) * (2 * Real.exp M)) := by
  have hE : ∀ (v : Λ → ℝ) (c : ℝ), ∑ l, v l ^ 2 ≤ σ2 → c ^ 2 * σ2 / 2 ≤ M →
      ∫ g, Real.exp (c * |∑ l, v l * g l|) ∂CorrelatedDiag.stdGauss Λ ≤ 2 * Real.exp M := by
    intro v c hv hcM
    refine (reduce_integral_exp_abs_lin_le v c).trans ?_
    have : c ^ 2 * (∑ l, v l ^ 2) / 2 ≤ M := by
      have := mul_le_mul_of_nonneg_left hv (sq_nonneg c)
      linarith
    have := Real.exp_le_exp.mpr this
    linarith
  have iU : ∀ j : Fin L, Integrable (fun g : Λ → ℝ => Real.exp (4 * T * |linComb U g j|))
      (CorrelatedDiag.stdGauss Λ) := fun j => reduce_integrable_exp_abs_lin (U j) (4 * T)
  have iB : ∀ j : Fin L, Integrable (fun g : Λ → ℝ => Real.exp (8 * T * |linComb B g j|))
      (CorrelatedDiag.stdGauss Λ) := fun j => reduce_integrable_exp_abs_lin (B j) (8 * T)
  have iX : ∀ j : Fin L, Integrable (fun g : Λ → ℝ => Real.exp (2 * s * |linComb B g j|))
      (CorrelatedDiag.stdGauss Λ) := fun j => reduce_integrable_exp_abs_lin (B j) (2 * s)
  have sU : Integrable (fun g : Λ → ℝ => ∑ j : Fin L, Real.exp (4 * T * |linComb U g j|))
      (CorrelatedDiag.stdGauss Λ) := integrable_finsetSum _ fun j _ => iU j
  have sB : Integrable (fun g : Λ → ℝ => ∑ j : Fin L, Real.exp (8 * T * |linComb B g j|))
      (CorrelatedDiag.stdGauss Λ) := integrable_finsetSum _ fun j _ => iB j
  have sX : Integrable (fun g : Λ → ℝ => ∑ j : Fin L, Real.exp (2 * s * |linComb B g j|))
      (CorrelatedDiag.stdGauss Λ) := integrable_finsetSum _ fun j _ => iX j
  have IU : ∫ g, ∑ j : Fin L, Real.exp (4 * T * |linComb U g j|) ∂CorrelatedDiag.stdGauss Λ ≤
      (L : ℝ) * (2 * Real.exp M) := by
    rw [integral_finsetSum _ fun j _ => iU j]
    refine (Finset.sum_le_sum fun j _ => hE (U j) (4 * T) (hU j) h4).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have IB : ∫ g, ∑ j : Fin L, Real.exp (8 * T * |linComb B g j|) ∂CorrelatedDiag.stdGauss Λ ≤
      (L : ℝ) * (2 * Real.exp M) := by
    rw [integral_finsetSum _ fun j _ => iB j]
    refine (Finset.sum_le_sum fun (j : Fin L) _ => hE (B j) (8 * T) (hB j) h8).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have IX : ∫ g, ∑ j : Fin L, Real.exp (2 * s * |linComb B g j|) ∂CorrelatedDiag.stdGauss Λ ≤
      (L : ℝ) * (2 * Real.exp M) := by
    rw [integral_finsetSum _ fun j _ => iX j]
    refine (Finset.sum_le_sum fun (j : Fin L) _ => hE (B j) (2 * s) (hB j) hs).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have sUB : Integrable (fun g : Λ → ℝ => (L : ℝ) * (∑ j : Fin L,
      Real.exp (4 * T * |linComb U g j|) + ∑ j : Fin L, Real.exp (8 * T * |linComb B g j|)))
      (CorrelatedDiag.stdGauss Λ) := (sU.add sB).const_mul _
  unfold reduceBad
  rw [integral_const_mul, integral_add sUB sX, integral_const_mul, integral_add sU sB]
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  gcongr

end Bad

/-! ### The sandwich in expectation -/

section Core

variable {L : ℕ} {Λ : Type*} [Fintype Λ]

lemma reduce_continuous_noisy {n : ℕ} (U : Fin L → Λ → ℝ) (B : ℕ → Λ → ℝ) (τ : Fin n → ℝ) :
    Continuous fun g : Λ → ℝ => ∏ a, trace (exp ((-(τ a)) •
      (paperEdgeOp L + tridiag (linComb U g) (linComb B g)))) := by
  have hexpc : Continuous (fun X : Matrix (Fin L) (Fin L) ℝ => NormedSpace.exp X) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_continuous
  have htri : Continuous fun g : Λ → ℝ => tridiag (linComb U g) (linComb B g) := by
    refine continuous_matrix fun i j => ?_
    simp only [tridiag, hopStep, linComb]
    split_ifs <;> fun_prop
  refine continuous_finsetProd _ fun a _ => ?_
  exact (hexpc.comp ((continuous_const.add htri).const_smul (-(τ a)))).matrix_trace

/-- **The sandwich in expectation**: with `η = L^{-1/6} ≤ 1/2`, the Gaussian mean of the
tridiagonal thermal product is integrable and
`E S₊ - E Bad ≤ E 𝔷_tri ≤ E S₋ + E Bad`, `S± = thermalRe H₀ ((1±η)τ) (ξ/(1±η))`,
`Bad = reduceBad n (Σ_a τ_a) s (√L/4) U B`. -/
theorem reduce_integral_sandwich (hL : 1 ≤ L) {n : ℕ} (U : Fin L → Λ → ℝ) (B : ℕ → Λ → ℝ)
    (hBL : ∀ l, B (L - 1) l = 0) (τ : Fin n → ℝ) (hτ : ∀ a, 0 ≤ τ a) {η : ℝ}
    (hη : η = (L : ℝ) ^ (-(1 / 6 : ℝ))) (hη1 : η ≤ 1 / 2) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun g => ∏ a, trace (exp ((-(τ a)) •
      (paperEdgeOp L + tridiag (linComb U g) (linComb B g))))) (CorrelatedDiag.stdGauss Λ) ∧
    (∫ g, ∏ a, trace (exp ((-(τ a)) • (paperEdgeOp L + tridiag (linComb U g) (linComb B g))))
        ∂CorrelatedDiag.stdGauss Λ) ≤
      (∫ g, I4.thermalRe (paperEdgeOp L) (fun a => (1 - η) * τ a)
          (fun j => I4.gaussPot (siteRed U B) g j / (1 - η)) ∂CorrelatedDiag.stdGauss Λ) +
        ∫ g, reduceBad n (∑ a, τ a) s (√(L : ℝ) / 4) U B g ∂CorrelatedDiag.stdGauss Λ ∧
    (∫ g, I4.thermalRe (paperEdgeOp L) (fun a => (1 + η) * τ a)
          (fun j => I4.gaussPot (siteRed U B) g j / (1 + η)) ∂CorrelatedDiag.stdGauss Λ) -
        (∫ g, reduceBad n (∑ a, τ a) s (√(L : ℝ) / 4) U B g ∂CorrelatedDiag.stdGauss Λ) ≤
      ∫ g, ∏ a, trace (exp ((-(τ a)) • (paperEdgeOp L + tridiag (linComb U g) (linComb B g))))
        ∂CorrelatedDiag.stdGauss Λ := by
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hH : ∀ j k : Fin L, j ≠ k → paperEdgeOp L j k ≤ 0 :=
    fun j k hjk => paperEdgeOp_offdiag L (by omega) j k hjk
  set Z : (Λ → ℝ) → ℝ := fun g => ∏ a, trace (exp ((-(τ a)) •
      (paperEdgeOp L + tridiag (linComb U g) (linComb B g)))) with hZ
  set S : ℝ → (Λ → ℝ) → ℝ := fun c g => I4.thermalRe (paperEdgeOp L) (fun a => c * τ a)
      (fun j => I4.gaussPot (siteRed U B) g j / c) with hSdef
  have hZ0 : ∀ g, 0 ≤ Z g := fun g =>
    Finset.prod_nonneg fun a _ => trace_exp_nonneg' (isHermitian_noisyOp _ _) _
  have hS0 : ∀ c, 0 ≤ c → ∀ g, 0 ≤ S c g := fun c hc g =>
    I4.thermalRe_nonneg hH (fun a => mul_nonneg hc (hτ a)) _
  have hSI : ∀ c, 0 ≤ c → Integrable (S c) (CorrelatedDiag.stdGauss Λ) := by
    intro c hc
    refine (I4.integrable_thermalRe_gauss hH (t := fun a => c * τ a)
      (fun a => mul_nonneg hc (hτ a)) (siteRed U B) c⁻¹).congr
      (Filter.Eventually.of_forall fun g => ?_)
    simp only [hSdef, div_eq_inv_mul]
  have hBad0 : ∀ g, 0 ≤ reduceBad n (∑ a, τ a) s (√(L : ℝ) / 4) U B g := fun g =>
    reduceBad_nonneg _ _ _ _ _ _ _
  have hBadI : Integrable (fun g => reduceBad n (∑ a, τ a) s (√(L : ℝ) / 4) U B g)
      (CorrelatedDiag.stdGauss Λ) := reduce_integrable_bad _ _ _ _ _ _
  -- the good event: the thermal sandwich
  have hgood : ∀ g, (∀ j, j + 1 < L → |linComb B g j| ≤ √(L : ℝ) / 4) →
      S (1 + η) g ≤ Z g ∧ Z g ≤ S (1 - η) g := by
    intro g hG
    have hOK : BondOK L η (linComb B g) := hη ▸ bondOK_of_abs_le hL hG
    have hBLg : linComb B g (L - 1) = 0 := by simp [linComb, hBL]
    have h := thermal_sandwich hL (linComb U g) (linComb B g) hη0 hη1 hOK hBLg τ hτ
    rw [siteReduce_linComb] at h
    exact h
  -- the crude bounds
  have hcrude : ∀ g, ∃ j₀ j₁ : Fin L,
      Z g ≤ (L : ℝ) ^ n * Real.exp ((∑ a, τ a) * (|linComb U g j₀| + 2 * |linComb B g j₁|)) ∧
      S (1 + η) g ≤
        (L : ℝ) ^ n * Real.exp ((∑ a, τ a) * (|linComb U g j₀| + 2 * |linComb B g j₁|)) := by
    intro g
    have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_max_image Finset.univ (fun j : Fin L => |linComb U g j|) hne
    obtain ⟨j₁, -, hj₁⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin L => |linComb B g (j : ℕ)|) hne
    refine ⟨j₀, j₁, ?_, ?_⟩
    · exact prod_trace_exp_le_crude' _ _ (fun j => hj₀ j (Finset.mem_univ _)) (abs_nonneg _)
        (fun j hj => hj₁ ⟨j, by omega⟩ (Finset.mem_univ _)) τ hτ
    · set u := |linComb U g j₀| with hu
      set b := |linComb B g j₁| with hb
      have hb0 : 0 ≤ b := abs_nonneg _
      have hξ : ∀ j : Fin L, |I4.gaussPot (siteRed U B) g j| ≤ u + 2 * b := by
        intro j
        rw [← siteReduce_linComb]
        unfold siteReduce
        have h1 : |linComb U g j| ≤ u := hj₀ j (Finset.mem_univ _)
        have h2 : |linComb B g j| ≤ b := hj₁ j (Finset.mem_univ _)
        have h3 : |(if (j : ℕ) = 0 then 0 else linComb B g ((j : ℕ) - 1))| ≤ b := by
          split_ifs
          · simpa using hb0
          · exact hj₁ ⟨(j : ℕ) - 1, by omega⟩ (Finset.mem_univ _)
        calc |linComb U g j + linComb B g j +
              (if (j : ℕ) = 0 then 0 else linComb B g ((j : ℕ) - 1))|
            ≤ |linComb U g j + linComb B g j| +
                |(if (j : ℕ) = 0 then 0 else linComb B g ((j : ℕ) - 1))| := abs_add_le _ _
          _ ≤ |linComb U g j| + |linComb B g j| +
                |(if (j : ℕ) = 0 then 0 else linComb B g ((j : ℕ) - 1))| := by
              gcongr; exact abs_add_le _ _
          _ ≤ u + 2 * b := by linarith
      have hc : (0 : ℝ) < 1 + η := by linarith
      have hS : S (1 + η) g = ∏ a, trace (exp ((-((1 + η) * τ a)) • (paperEdgeOp L +
          tridiag (fun j => I4.gaussPot (siteRed U B) g j / (1 + η)) 0))) := by
        simp only [hSdef, I4.thermalRe, reduce_tridiag_zero]
      have hU' : ∀ j, |(fun j => I4.gaussPot (siteRed U B) g j / (1 + η)) j| ≤
          (u + 2 * b) / (1 + η) := by
        intro j
        simp only
        rw [abs_div, abs_of_pos hc]
        exact div_le_div_of_nonneg_right (hξ j) hc.le
      have hcr := prod_trace_exp_le_crude' (L := L)
        (fun j => I4.gaussPot (siteRed U B) g j / (1 + η)) 0 hU' le_rfl
        (fun j _ => by simp) (fun a => (1 + η) * τ a) (fun a => mul_nonneg hc.le (hτ a))
      rw [hS]
      refine hcr.trans (le_of_eq ?_)
      congr 2
      rw [← Finset.mul_sum]
      field_simp
      ring
  -- pointwise bounds
  have hpt1 : ∀ g, Z g ≤ S (1 - η) g + reduceBad n (∑ a, τ a) s (√(L : ℝ) / 4) U B g := by
    intro g
    by_cases hG : ∀ j, j + 1 < L → |linComb B g j| ≤ √(L : ℝ) / 4
    · linarith [(hgood g hG).2, hBad0 g]
    · push Not at hG
      obtain ⟨j₀, j₁, h1, -⟩ := hcrude g
      have h2 := reduce_crude_le_bad (T := ∑ a, τ a) hL n U B g hs hG j₀ j₁
      linarith [hS0 (1 - η) (by linarith) g]
  have hpt2 : ∀ g, S (1 + η) g - reduceBad n (∑ a, τ a) s (√(L : ℝ) / 4) U B g ≤ Z g := by
    intro g
    by_cases hG : ∀ j, j + 1 < L → |linComb B g j| ≤ √(L : ℝ) / 4
    · linarith [(hgood g hG).1, hBad0 g]
    · push Not at hG
      obtain ⟨j₀, j₁, -, h1⟩ := hcrude g
      have h2 := reduce_crude_le_bad (T := ∑ a, τ a) hL n U B g hs hG j₀ j₁
      linarith [hZ0 g]
  have hSm := hSI (1 - η) (by linarith)
  have hSp := hSI (1 + η) (by linarith)
  have hZI : Integrable Z (CorrelatedDiag.stdGauss Λ) := by
    refine (hSm.add hBadI).mono' (reduce_continuous_noisy U B τ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ0 g)]
    exact hpt1 g
  refine ⟨hZI, ?_, ?_⟩
  · exact (integral_mono hZI (hSm.add hBadI) hpt1).trans (le_of_eq (integral_add hSm hBadI))
  · exact (le_of_eq (integral_sub hSp hBadI).symm).trans (integral_mono (hSp.sub hBadI) hZI hpt2)

end Core

/-! ### Assembly -/

lemma reduce_final_arith {EZ E₀ Em Ep EB K₁ G G' η Cb : ℝ} (h1 : EZ ≤ Em + EB)
    (h2 : Ep - EB ≤ EZ) (h3 : |Em - E₀| ≤ K₁ * G * |1 - η - 1|)
    (h4 : |Ep - E₀| ≤ K₁ * G * |1 + η - 1|) (h5 : EB ≤ Cb * η) (hη : 0 ≤ η) (hG : 0 ≤ G)
    (hGG : G ≤ G') (hG1 : 1 ≤ G') (hCb : 0 ≤ Cb) :
    |EZ - E₀| ≤ (max K₁ 0 + Cb) * G' * η := by
  have e1 : |1 - η - 1| = η := by
    rw [show 1 - η - 1 = -η by ring, abs_neg, abs_of_nonneg hη]
  have e2 : |1 + η - 1| = η := by
    rw [show 1 + η - 1 = η by ring, abs_of_nonneg hη]
  rw [e1] at h3
  rw [e2] at h4
  have hK : K₁ * G ≤ max K₁ 0 * G' :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hG).trans
      (mul_le_mul_of_nonneg_left hGG (le_max_right _ _))
  have hK' : K₁ * G * η ≤ max K₁ 0 * G' * η := mul_le_mul_of_nonneg_right hK hη
  have hC : Cb * η ≤ Cb * G' * η :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCb hG1) hη
  have e3 : (max K₁ 0 + Cb) * G' * η = max K₁ 0 * G' * η + Cb * G' * η := by ring
  rw [e3]
  have h3' := abs_le.mp h3
  have h4' := abs_le.mp h4
  rw [abs_le]
  constructor <;> linarith [h3'.1, h3'.2, h4'.1, h4'.2]

/-- **Tridiagonal Gaussian noise reduces to site noise** (PROOF.md §1, §5): for Gaussian
coefficient matrices with per-entry variances `≤ L^{1/3}`, a vanishing Dirichlet bond `B_{L-1}`,
and site-reduced covariance at most `λ L^{1/3}` times lattice white noise,
`|E 𝔷(H₀ + tridiag(Ug, Bg); τ) - E 𝔷(H₀ + diag(ξ); τ)| ≤ K (1 + log₂ L)^A L^{-1/6}`,
`ξ = gaussPot (siteRed U B) g`, given `I4.UniformGaussGrowth`. -/
theorem tridiag_site_reduce (hG : I4.UniformGaussGrowth) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ a, 0 < β a) (lam : ℝ) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (U : Fin L → Λ → ℝ) (B : ℕ → Λ → ℝ),
        (∀ l, B (L - 1) l = 0) →
        (∀ j, ∑ l, U j l ^ 2 ≤ (L : ℝ) ^ ((1 : ℝ) / 3)) →
        (∀ j, ∑ l, B j l ^ 2 ≤ (L : ℝ) ^ ((1 : ℝ) / 3)) →
        (∀ ℓ : Fin L → ℝ, I4.covQ (siteRed U B) ℓ ≤
          lam * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2) →
        |(∫ g, ∏ a, Matrix.trace (NormedSpace.exp ((-(EdgeBounds.paperTau (β a) L)) •
              (paperEdgeOp L + tridiag (linComb U g) (linComb B g))))
              ∂CorrelatedDiag.stdGauss Λ) -
          ∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
              (I4.gaussPot (siteRed U B) g) ∂CorrelatedDiag.stdGauss Λ|
          ≤ K * (1 + Real.logb 2 L) ^ A * (L : ℝ) ^ (-(1 / 6 : ℝ)) := by
  obtain ⟨K₁, A₁, L₁, hS⟩ := thermal_rescale_sensitivity hG β hβ lam
  set Bs : ℝ := ∑ a, β a with hBs
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun a _ => (hβ a).le
  set Cb : ℝ := 6 * (128 ^ (2 * n + 4) * ((2 * n + 4).factorial : ℝ)) with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  refine ⟨max K₁ 0 + Cb, max A₁ 0, max L₁ (max ⌈(64 * Bs + 10) ^ 6⌉₊ 4), ?_⟩
  intro L hL Λ _ _ U B hBL hU hB hcov
  have hL₁ : L₁ ≤ L := le_of_max_le_left hL
  have hL4 : 4 ≤ L := le_trans (le_max_right _ _) (le_of_max_le_right hL)
  have hLc : (64 * Bs + 10) ^ 6 ≤ (L : ℝ) := by
    have h1 : ⌈(64 * Bs + 10) ^ 6⌉₊ ≤ L := le_trans (le_max_left _ _) (le_of_max_le_right hL)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  -- `x = L^{1/6}`
  set x : ℝ := (L : ℝ) ^ ((1 : ℝ) / 6) with hx
  have hx0 : 0 < x := by positivity
  have hxpow : ∀ k : ℕ, x ^ k = (L : ℝ) ^ ((k : ℝ) / 6) := by
    intro k; rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; ring
  have hx6 : x ^ 6 = L := by rw [hxpow]; norm_num
  have hx2 : (L : ℝ) ^ ((1 : ℝ) / 3) = x ^ 2 := by rw [hxpow]; norm_num
  have hx3 : √(L : ℝ) = x ^ 3 := by rw [hxpow, Real.sqrt_eq_rpow]; norm_num
  have hηx : (L : ℝ) ^ (-(1 / 6 : ℝ)) = x⁻¹ := by rw [hx, ← Real.rpow_neg hLpos.le]
  have hxc : 64 * Bs + 10 ≤ x :=
    le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) hx0.le (by rw [hx6]; exact hLc)
  have hx1 : 1 ≤ x := by linarith
  set η : ℝ := (L : ℝ) ^ (-(1 / 6 : ℝ)) with hη
  have hη0 : 0 ≤ η := by rw [hηx]; positivity
  have hη10 : η ≤ 1 / 10 := by
    rw [hηx, inv_le_comm₀ hx0 (by norm_num)]; linarith
  -- the temperatures
  have hlog : 2 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hLpos, Real.rpow_two]
    have : (4 : ℝ) ≤ L := by exact_mod_cast hL4
    norm_num
    linarith
  have hτ0 : ∀ a, 0 ≤ EdgeBounds.paperTau (β a) L := fun a =>
    mul_nonneg (hβ a).le (Real.rpow_nonneg (div_nonneg (by norm_num) (by linarith)) _)
  have hτB : ∀ a, EdgeBounds.paperTau (β a) L ≤ β a := by
    intro a
    have h1 : (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg (by norm_num) (by linarith))
        (by rw [div_le_one (by linarith)]; linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 (hβ a).le
    unfold EdgeBounds.paperTau
    linarith
  have hT0 : 0 ≤ ∑ a, EdgeBounds.paperTau (β a) L := Finset.sum_nonneg fun a _ => hτ0 a
  have hTB : ∑ a, EdgeBounds.paperTau (β a) L ≤ Bs := Finset.sum_le_sum fun a _ => hτB a
  have hcm1 : 9 / 10 ≤ 1 - η := by linarith
  have hcm2 : 1 - η ≤ 11 / 10 := by linarith
  have hcp1 : 9 / 10 ≤ 1 + η := by linarith
  have hcp2 : 1 + η ≤ 11 / 10 := by linarith
  have hη12 : η ≤ 1 / 2 := by linarith
  have hx16 : 0 ≤ x / 16 := by positivity
  have hGpos : 0 ≤ (1 + Real.logb 2 L) ^ A₁ := Real.rpow_nonneg (by linarith) _
  have hGG : (1 + Real.logb 2 L) ^ A₁ ≤ (1 + Real.logb 2 L) ^ (max A₁ 0) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have hG1 : 1 ≤ (1 + Real.logb 2 L) ^ (max A₁ 0) :=
    Real.one_le_rpow (by linarith) (le_max_right _ _)
  -- the bad event
  have hBadE : ∫ g, reduceBad n (∑ a, EdgeBounds.paperTau (β a) L) (x / 16) (√(L : ℝ) / 4) U B g
      ∂CorrelatedDiag.stdGauss Λ ≤ Cb * η := by
    set T := ∑ a, EdgeBounds.paperTau (β a) L with hT
    have hU' : ∀ j, ∑ l, U j l ^ 2 ≤ x ^ 2 := fun j => by rw [← hx2]; exact hU j
    have hB' : ∀ j, ∑ l, B j l ^ 2 ≤ x ^ 2 := fun j => by rw [← hx2]; exact hB j
    have h64 : 64 * T ≤ x := by linarith only [hxc, hTB, hBs0]
    have hT8 : (8 * T) ^ 2 ≤ x ^ 2 / 64 := by
      have := mul_le_mul h64 h64 (by linarith only [hT0]) hx0.le
      nlinarith only [this]
    have h8 : (8 * T) ^ 2 * x ^ 2 / 2 ≤ x ^ 4 / 128 := by
      nlinarith only [mul_le_mul_of_nonneg_right hT8 (sq_nonneg x)]
    have h4 : (4 * T) ^ 2 * x ^ 2 / 2 ≤ x ^ 4 / 128 := by
      have : (4 * T) ^ 2 ≤ (8 * T) ^ 2 := by nlinarith only [sq_nonneg T]
      nlinarith only [mul_le_mul_of_nonneg_right this (sq_nonneg x), h8]
    have hs' : (2 * (x / 16)) ^ 2 * x ^ 2 / 2 ≤ x ^ 4 / 128 := le_of_eq (by ring)
    refine (reduce_integral_bad_le n T (x / 16) (√(L : ℝ) / 4) U B hU' hB' h4 h8 hs').trans ?_
    have hexp : Real.exp (-(x / 16 * (√(L : ℝ) / 4))) * Real.exp (x ^ 4 / 128) =
        Real.exp (-(x ^ 4 / 128)) := by
      rw [← Real.exp_add, hx3]; congr 1; ring
    have hpoly := reduce_poly_exp_le n hx1
    rw [hηx]
    calc (L : ℝ) ^ n * Real.exp (-(x / 16 * (√(L : ℝ) / 4))) *
          ((L : ℝ) * ((L : ℝ) * (2 * Real.exp (x ^ 4 / 128)) +
            (L : ℝ) * (2 * Real.exp (x ^ 4 / 128))) + (L : ℝ) * (2 * Real.exp (x ^ 4 / 128)))
        = (L : ℝ) ^ n * (4 * (L : ℝ) ^ 2 + 2 * L) *
            (Real.exp (-(x / 16 * (√(L : ℝ) / 4))) * Real.exp (x ^ 4 / 128)) := by ring
      _ ≤ (L : ℝ) ^ n * (6 * (L : ℝ) ^ 2) * Real.exp (-(x ^ 4 / 128)) := by
          rw [hexp]
          gcongr
          nlinarith only [hL1']
      _ = 6 * ((x ^ 6) ^ (n + 2) * Real.exp (-(x ^ 4 / 128))) := by rw [hx6]; ring
      _ ≤ 6 * (128 ^ (2 * n + 4) * ((2 * n + 4).factorial : ℝ) / x) := by gcongr
      _ = Cb * x⁻¹ := by rw [hCb]; ring
  -- the sensitivity in the rescaled temperatures
  have hSm := hS L hL₁ Λ (siteRed U B) hcov (1 - η) hcm1 hcm2
  have hSp := hS L hL₁ Λ (siteRed U B) hcov (1 + η) hcp1 hcp2
  -- the sandwich in expectation
  obtain ⟨-, hup, hlow⟩ := reduce_integral_sandwich (Λ := Λ) hL1 U B hBL
    (fun a => EdgeBounds.paperTau (β a) L) hτ0 hη hη12 (s := x / 16) hx16
  exact reduce_final_arith hup hlow hSm hSp hBadE hη0 hGpos hGG hG1 hCb0

end

end MellinAveraging.BandWhite

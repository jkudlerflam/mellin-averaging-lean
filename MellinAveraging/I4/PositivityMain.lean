import Mathlib
import MellinAveraging.I4.PositivityMatrix

/-!
# Nonnegativity and domination of the Gaussian Taylor coefficients (slot model)

* `taylorCoeff_nonneg_of_tendsto_nnpoly`: an entire `F` that on `[0, ∞)` is a pointwise limit of
  polynomials with nonnegative coefficients has nonnegative real Taylor coefficients (forward
  differences, `taylorCoeff_nonneg_of_fdiff`).
* `taylorCoeff_slot_comb_nonneg`: for two Gaussian fields `M₁`, `M₂` on the same slots and a real
  `σ` with `matchSum (cov M₂) x + σ matchSum (cov M₁) x ≥ 0` for every word `x`, the Taylor
  coefficients of `Z₂ + σ Z₁` are nonnegative reals.
* **`taylorCoeff_gaussMatZ_slot_nonneg`**: `cov M ≥ 0` entrywise ⟹ all Taylor coefficients of
  `Z = gaussMatZ A (slotB P M) t` are nonnegative reals.
* **`norm_taylorCoeff_gaussMatZ_slot_le`**: `|cov M₁| ≤ cov M₂` entrywise ⟹
  `‖taylorCoeff Z₁ k‖ ≤ taylorCoeff Z₂ k` (a nonnegative real).
* **`norm_sub_taylor_le_of_dom`**: the tail bound of `I4.norm_sub_taylor_le_of_nonneg` for an
  entire `f` whose Taylor coefficients are dominated by the nonnegative coefficients of `F`:
  `|f(1) - Σ_{k≤m} f_k| ≤ Re F(R)/R^{m+1}`.
-/

open MeasureTheory Finset Matrix NormedSpace Filter Topology
open MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag
open MellinAveraging.PrimeNoise (taylorCoeff taylor_hasSum)

namespace MellinAveraging.I4

noncomputable section

/-- **Limits of nonnegative polynomials.** If an entire `F` agrees on `[0, ∞)` with the pointwise
limit of polynomials `Φ_m` with nonnegative coefficients, its Taylor coefficients are nonnegative
reals. -/
theorem taylorCoeff_nonneg_of_tendsto_nnpoly {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (Φ : ℕ → ℝ → ℝ) (hΦ : ∀ m, NNPoly (Φ m)) (f : ℝ → ℝ)
    (hlim : ∀ s, 0 ≤ s → Tendsto (fun m => Φ m s) atTop (𝓝 (f s)))
    (hFf : ∀ s : ℝ, 0 ≤ s → F s = f s) (k : ℕ) :
    0 ≤ (taylorCoeff F k).re ∧ (taylorCoeff F k).im = 0 := by
  refine taylorCoeff_nonneg_of_fdiff hF k fun h hh => ?_
  refine ⟨∑ i ∈ range (k + 1), ((-1 : ℝ) ^ (k - i) * (k.choose i : ℝ)) * f (i * h), ?_, ?_⟩
  · have hl : Tendsto (fun m => ∑ i ∈ range (k + 1),
        ((-1 : ℝ) ^ (k - i) * (k.choose i : ℝ)) * Φ m (i * h)) atTop
        (𝓝 (∑ i ∈ range (k + 1), ((-1 : ℝ) ^ (k - i) * (k.choose i : ℝ)) * f (i * h))) :=
      tendsto_finsetSum _ fun i _ => (hlim _ (by positivity)).const_mul _
    exact ge_of_tendsto' hl fun m => (hΦ m).alt_sum_nonneg hh.le k
  · unfold fdiff
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← hFf _ (by positivity)]
    push_cast
    rfl

variable {N : ℕ} {ι : Type*} [Fintype ι]

local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

/-- **Positivity for a combination of two Gaussian fields.** -/
theorem taylorCoeff_slot_comb_nonneg {n : ℕ} {A : Mat} (hA : ∀ j k, j ≠ k → A j k ≤ 0)
    {P : ι → Mat} (hP : ∀ i j k, 0 ≤ P i j k) {t : Fin n → ℝ} (ht : ∀ a, 0 ≤ t a)
    {Λ₁ Λ₂ : Type} [Fintype Λ₁] [DecidableEq Λ₁] [Fintype Λ₂] [DecidableEq Λ₂]
    (M₁ : ι → Λ₁ → ℝ) (M₂ : ι → Λ₂ → ℝ) (σ : ℝ)
    (hM : ∀ (q : ℕ) (x : Fin q → ι), 0 ≤ matchSum (cov M₂) x + σ * matchSum (cov M₁) x)
    (k : ℕ) :
    0 ≤ (taylorCoeff (fun v => gaussMatZ A (slotB P M₂) t v +
        (σ : ℂ) * gaussMatZ A (slotB P M₁) t v) k).re ∧
      (taylorCoeff (fun v => gaussMatZ A (slotB P M₂) t v +
        (σ : ℂ) * gaussMatZ A (slotB P M₁) t v) k).im = 0 := by
  refine taylorCoeff_nonneg_of_tendsto_nnpoly
    ((differentiable_gaussMatZ _ _ _ ht).add ((differentiable_gaussMatZ _ _ _ ht).const_mul _))
    (fun m s => (∫ g, truncZ A P t m s (linField (-M₂) g) ∂(stdGauss Λ₂)) +
      σ * ∫ g, truncZ A P t m s (linField (-M₁) g) ∂(stdGauss Λ₁))
    (fun m => ?_) (fun s => slotZre A P t M₂ s + σ * slotZre A P t M₁ s)
    (fun s _ => (tendsto_slotZre hA hP ht M₂ s).add
      ((tendsto_slotZre hA hP ht M₁ s).const_mul σ))
    (fun s _ => by
      show gaussMatZ A (slotB P M₂) t (s : ℂ) + (σ : ℂ) * gaussMatZ A (slotB P M₁) t (s : ℂ) = _
      rw [gaussMatZ_slot_ofReal, gaussMatZ_slot_ofReal]
      push_cast
      ring) k
  obtain ⟨T, hT, c, e, kk, w, hc, hrep⟩ := exists_rep_integral_truncZ hA hP ht m
  refine ⟨T, hT, fun τ => c τ * (matchSum (cov M₂) (w τ) + σ * matchSum (cov M₁) (w τ)), e,
    fun τ => mul_nonneg (hc τ) (hM _ _), fun s => ?_⟩
  beta_reduce
  rw [hrep Λ₂ (-M₂) s, hrep Λ₁ (-M₁) s, cov_neg, cov_neg, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun τ _ => by ring

/-- **Nonnegative Gaussian Taylor coefficients** for slot noise with nonnegative directions and an
entrywise nonnegative covariance. -/
theorem taylorCoeff_gaussMatZ_slot_nonneg {n : ℕ} {A : Mat} (hA : ∀ j k, j ≠ k → A j k ≤ 0)
    {P : ι → Mat} (hP : ∀ i j k, 0 ≤ P i j k) {t : Fin n → ℝ} (ht : ∀ a, 0 ≤ t a)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] (M : ι → Λ → ℝ) (hM : ∀ i j, 0 ≤ cov M i j)
    (k : ℕ) :
    0 ≤ (taylorCoeff (gaussMatZ A (slotB P M) t) k).re ∧
      (taylorCoeff (gaussMatZ A (slotB P M) t) k).im = 0 := by
  have h := taylorCoeff_slot_comb_nonneg hA hP ht M M 0
    (fun q x => by simpa using matchSum_nonneg hM x) k
  simpa using h

/-- **Domination of the Gaussian Taylor coefficients**: if `|cov M₁| ≤ cov M₂` entrywise, then
`‖taylorCoeff Z₁ k‖ ≤ taylorCoeff Z₂ k`. -/
theorem norm_taylorCoeff_gaussMatZ_slot_le {n : ℕ} {A : Mat} (hA : ∀ j k, j ≠ k → A j k ≤ 0)
    {P : ι → Mat} (hP : ∀ i j k, 0 ≤ P i j k) {t : Fin n → ℝ} (ht : ∀ a, 0 ≤ t a)
    {Λ₁ Λ₂ : Type} [Fintype Λ₁] [DecidableEq Λ₁] [Fintype Λ₂] [DecidableEq Λ₂]
    (M₁ : ι → Λ₁ → ℝ) (M₂ : ι → Λ₂ → ℝ) (h : ∀ i j, |cov M₁ i j| ≤ cov M₂ i j) (k : ℕ) :
    ‖taylorCoeff (gaussMatZ A (slotB P M₁) t) k‖ ≤
      (taylorCoeff (gaussMatZ A (slotB P M₂) t) k).re := by
  set Z₁ := gaussMatZ A (slotB P M₁) t with hZ₁
  set Z₂ := gaussMatZ A (slotB P M₂) t with hZ₂
  have hd₁ : Differentiable ℂ Z₁ := differentiable_gaussMatZ _ _ _ ht
  have hd₂ : Differentiable ℂ Z₂ := differentiable_gaussMatZ _ _ _ ht
  have hlin : ∀ σ : ℝ, taylorCoeff (fun v => Z₂ v + (σ : ℂ) * Z₁ v) k =
      taylorCoeff Z₂ k + σ * taylorCoeff Z₁ k := fun σ =>
    taylorCoeff_eq_of_hasSum (hd₂.add (hd₁.const_mul _))
      (fun k => taylorCoeff Z₂ k + σ * taylorCoeff Z₁ k) (fun z => by
        have h1 := taylor_hasSum (R := ‖z‖ + 1) hd₂.differentiableOn (v := z) (by simp)
        have h2 := taylor_hasSum (R := ‖z‖ + 1) hd₁.differentiableOn (v := z) (by simp)
        convert h1.add (h2.mul_left (σ : ℂ)) using 1
        funext q
        ring) k
  have hp := taylorCoeff_slot_comb_nonneg hA hP ht M₁ M₂ 1 (fun q x => by
    have h1 := abs_matchSum_le h x
    have h2 := neg_abs_le (matchSum (cov M₁) x)
    linarith) k
  have hm := taylorCoeff_slot_comb_nonneg hA hP ht M₁ M₂ (-1) (fun q x => by
    have h1 := abs_matchSum_le h x
    have h2 := le_abs_self (matchSum (cov M₁) x)
    linarith) k
  rw [← hZ₁, ← hZ₂, hlin] at hp hm
  simp only [Complex.add_re, Complex.add_im, one_mul, neg_mul, Complex.ofReal_one,
    Complex.ofReal_neg, Complex.neg_re, Complex.neg_im] at hp hm
  have hbim : (taylorCoeff Z₁ k).im = 0 := by linarith [hp.2, hm.2]
  have hb : taylorCoeff Z₁ k = ((taylorCoeff Z₁ k).re : ℂ) :=
    Complex.ext (by simp) (by simp [hbim])
  rw [hb, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hp.1, hm.1]

/-! ### The tail bound under domination -/

/-- **Tail bound under domination**: if `|f_k| ≤ c_k = F_k` with `c_k ≥ 0`, then for `R ≥ 1`,
`|f(1) - Σ_{k≤m} f_k| ≤ Re F(R) / R^{m+1}`. -/
theorem norm_sub_taylor_le_of_dom {f F : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hF : Differentiable ℂ F) (c : ℕ → ℝ) (hc : ∀ k, taylorCoeff F k = c k)
    (hc0 : ∀ k, 0 ≤ c k) (hdom : ∀ k, ‖taylorCoeff f k‖ ≤ c k) {R : ℝ} (hR : 1 ≤ R) (m : ℕ) :
    ‖f 1 - ∑ k ∈ range (m + 1), taylorCoeff f k‖ ≤ (F R).re / R ^ (m + 1) := by
  have hR0 : 0 < R := by linarith
  -- the real series of `F` at `R`
  have hFR : HasSum (fun k => c k * R ^ k) (F R).re := by
    have h := taylor_hasSum (R := ‖(R : ℂ)‖ + 1) hF.differentiableOn (v := (R : ℂ)) (by simp)
    have h' := (Complex.hasSum_re h)
    convert h' using 1
    funext k
    rw [hc]
    simp [← Complex.ofReal_pow]
  -- the series of `f` at `1`
  have hf1 : HasSum (fun k => taylorCoeff f k) (f 1) := by
    have h := taylor_hasSum (R := ‖(1 : ℂ)‖ + 1) hf.differentiableOn (v := 1) (by simp)
    simpa using h
  have htail := (hasSum_nat_add_iff' (m + 1)).mpr hf1
  -- domination of the tail
  have hb : ∀ k, ‖taylorCoeff f (k + (m + 1))‖ ≤ c (k + (m + 1)) * R ^ (k + (m + 1)) /
      R ^ (m + 1) := by
    intro k
    rw [pow_add, mul_div_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hR0.ne')]
    exact (hdom _).trans (le_mul_of_one_le_right (hc0 _) (one_le_pow₀ hR))
  have hsum : HasSum (fun k => c (k + (m + 1)) * R ^ (k + (m + 1)) / R ^ (m + 1))
      (((F R).re - ∑ k ∈ range (m + 1), c k * R ^ k) / R ^ (m + 1)) :=
    ((hasSum_nat_add_iff' (m + 1)).mpr hFR).div_const _
  refine (htail.norm_le_of_bounded hsum hb).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : 0 ≤ ∑ k ∈ range (m + 1), c k * R ^ k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (pow_nonneg hR0.le k)
  linarith

end

end MellinAveraging.I4

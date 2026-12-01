import Mathlib
import MellinAveraging.ZeroMode3

/-!
# Energy estimate for matrix exponentials and the numerical range of `t(H + wV - s)`

(M2), (M3) of `notes/plateau_lindeberg/PROOF.md`, on `EuclideanSpace ℂ (Fin n)`:

* `norm_toEuclideanLin_exp_smul_le` (M2): if `Re⟪x, A x⟫ ≤ μ‖x‖²` for all `x`, then
  `‖e^{rA} x‖ ≤ e^{rμ} ‖x‖` for `r ≥ 0` (`A` need not be normal). Proof:
  `r ↦ e^{-2μr} ‖e^{rA} x‖²` has derivative `e^{-2μr}(2 Re⟪y, Ay⟫ - 2μ‖y‖²) ≤ 0`.
* `re_inner_toEuclideanLin_le_eigenvalues₀`: Rayleigh bound `Re⟪x, H x⟫ ≤ λ_max ‖x‖²` for
  Hermitian `H`.
* `re_inner_smul_sub_add_le` (M3): for Hermitian `H` with `Re⟪x, H x⟫ ≤ Λ‖x‖²`, `Re t ≥ 0`
  and any (non-Hermitian) `V`, `c ∈ ℂ`:
  `Re⟪x, (t(H - s) + cV) x⟫ ≤ (Re t (Λ - s) + |c| Σ_{ab}|V_ab|) ‖x‖²`.
-/

open scoped InnerProductSpace
open Matrix

noncomputable section

namespace MellinAveraging.MatrixAnalysis

variable {n : ℕ}

/-- On `EuclideanSpace ℂ (Fin n)` the real inner product is the real part of the complex one. -/
theorem real_inner_euclidean (a b : EuclideanSpace ℂ (Fin n)) :
    ⟪a, b⟫_ℝ = RCLike.re ⟪a, b⟫_ℂ := by
  simp only [PiLp.inner_apply, Complex.inner, map_sum, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  rfl

/-- `d/dr e^{rA} x = A e^{rA} x`. -/
theorem hasDerivAt_toEuclideanLin_exp_smul (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (r : ℝ) :
    HasDerivAt (fun r : ℝ => toEuclideanLin (NormedSpace.exp (r • A)) x)
      (toEuclideanLin A (toEuclideanLin (NormedSpace.exp (r • A)) x)) r := by
  open scoped Matrix.Norms.Operator in (
  let Lℓ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    ((LinearMap.applyₗ x).comp
      (toEuclideanLin : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] _).toLinearMap).restrictScalars ℝ
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] EuclideanSpace ℂ (Fin n) := Lℓ.toContinuousLinearMap
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A r
  have h2 : HasDerivAt (fun r : ℝ => toEuclideanLin (NormedSpace.exp (r • A)) x)
      (toEuclideanLin (A * NormedSpace.exp (r • A)) x) r :=
    L.hasFDerivAt.comp_hasDerivAt r h
  rw [toLpLin_mul_same] at h2
  exact h2)

/-- **(M2) Energy estimate.** If `Re⟪x, A x⟫ ≤ μ‖x‖²` for all `x`, then `‖e^{rA} x‖ ≤ e^{rμ}‖x‖`
for `r ≥ 0`. -/
theorem norm_toEuclideanLin_exp_smul_le {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℝ}
    (hA : ∀ x : EuclideanSpace ℂ (Fin n), RCLike.re ⟪x, toEuclideanLin A x⟫_ℂ ≤ μ * ‖x‖ ^ 2)
    {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℂ (Fin n)) :
    ‖toEuclideanLin (NormedSpace.exp (r • A)) x‖ ≤ Real.exp (r * μ) * ‖x‖ := by
  set y : ℝ → EuclideanSpace ℂ (Fin n) := fun r => toEuclideanLin (NormedSpace.exp (r • A)) x
    with hy
  have hderiv : ∀ r, HasDerivAt y (toEuclideanLin A (y r)) r :=
    hasDerivAt_toEuclideanLin_exp_smul A x
  set f : ℝ → ℝ := fun r => Real.exp (-(2 * μ) * r) * ‖y r‖ ^ 2 with hf_def
  have hf : ∀ r, HasDerivAt f (Real.exp (-(2 * μ) * r) * (-(2 * μ)) * ‖y r‖ ^ 2 +
      Real.exp (-(2 * μ) * r) * (2 * ⟪y r, toEuclideanLin A (y r)⟫_ℝ)) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (-(2 * μ) * r))
        (Real.exp (-(2 * μ) * r) * (-(2 * μ))) r := by
      have := ((hasDerivAt_id r).const_mul (-(2 * μ))).exp
      simpa using this
    exact h1.mul (hderiv r).norm_sq
  have hanti : Antitone f := by
    refine antitone_of_hasDerivAt_nonpos hf fun r => ?_
    have h1 := hA (y r)
    have h2 := Real.exp_pos (-(2 * μ) * r)
    rw [real_inner_euclidean]
    show _ ≤ 0
    nlinarith
  have h0 : f 0 = ‖x‖ ^ 2 := by
    simp [f, y]
  have hfr : f r ≤ ‖x‖ ^ 2 := h0 ▸ hanti hr
  have hsq : ‖y r‖ ^ 2 ≤ (Real.exp (r * μ) * ‖x‖) ^ 2 := by
    calc ‖y r‖ ^ 2 = Real.exp (r * μ + r * μ) * f r := by
          simp only [f]
          rw [← mul_assoc, ← Real.exp_add]
          have : r * μ + r * μ + -(2 * μ) * r = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
      _ ≤ Real.exp (r * μ + r * μ) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hfr (Real.exp_pos _).le
      _ = (Real.exp (r * μ) * ‖x‖) ^ 2 := by rw [Real.exp_add]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- **Rayleigh bound**: for Hermitian `H`, `Re⟪x, H x⟫ ≤ λ₀ ‖x‖²` with `λ₀` the top (sorted)
eigenvalue. -/
theorem re_inner_toEuclideanLin_le_eigenvalues₀ {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (k : Fin (Fintype.card (Fin n))) (hk : (k : ℕ) = 0)
    (x : EuclideanSpace ℂ (Fin n)) :
    RCLike.re ⟪x, toEuclideanLin H x⟫_ℂ ≤ hH.eigenvalues₀ k * ‖x‖ ^ 2 :=
  MellinAveraging.SAO.re_inner_le_of_inner_eq_zero (isSymmetric_toEuclideanLin_iff.mpr hH)
    finrank_euclideanSpace k x fun j hj => absurd hj (by rw [Fin.lt_def, hk]; omega)

/-- The top eigenvalue is one of the (unsorted) eigenvalues. -/
theorem exists_eigenvalues_eq_eigenvalues₀ {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (k : Fin (Fintype.card (Fin n))) : ∃ i, hH.eigenvalues i = hH.eigenvalues₀ k :=
  ⟨Fintype.equivOfCardEq (Fintype.card_fin _) k, by
    simp [Matrix.IsHermitian.eigenvalues]⟩

theorem entrySum_smul (c : ℂ) (V : Matrix (Fin n) (Fin n) ℂ) :
    ZeroMode.entrySum (c • V) = ‖c‖ * ZeroMode.entrySum V := by
  unfold ZeroMode.entrySum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]

/-- **(M3) Numerical range of `t(H - s) + cV`.** -/
theorem re_inner_smul_sub_add_le {H V : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {Λ : ℝ}
    (hΛ : ∀ x : EuclideanSpace ℂ (Fin n), RCLike.re ⟪x, toEuclideanLin H x⟫_ℂ ≤ Λ * ‖x‖ ^ 2)
    {t : ℂ} (ht : 0 ≤ t.re) (s : ℝ) (c : ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    RCLike.re ⟪x, toEuclideanLin (t • (H - (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) + c • V) x⟫_ℂ ≤
      (t.re * (Λ - s) + ‖c‖ * ZeroMode.entrySum V) * ‖x‖ ^ 2 := by
  have hM : (H - (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
    refine hH.sub ?_
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hsym := isSymmetric_toEuclideanLin_iff.mpr hM
  rw [map_add, LinearMap.add_apply, inner_add_right, map_add]
  -- the Hermitian part
  have h1 : RCLike.re ⟪x, toEuclideanLin (t • (H - (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) x⟫_ℂ
      ≤ t.re * (Λ - s) * ‖x‖ ^ 2 := by
    set z := ⟪x, toEuclideanLin (H - (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) x⟫_ℂ with hz
    have hzim : RCLike.im z = 0 := hsym.im_inner_self_apply x
    have hzre : RCLike.re z ≤ (Λ - s) * ‖x‖ ^ 2 := by
      rw [hz, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toLpLin_one,
        LinearMap.id_apply, inner_sub_right, inner_smul_right, map_sub]
      have h2 : RCLike.re ((s : ℂ) * ⟪x, x⟫_ℂ) = s * ‖x‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x]
        simp only [RCLike.re_to_complex]
        exact Complex.re_ofReal_mul _ _
      rw [h2]
      have := hΛ x
      linarith
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, ← hz]
    have hre : RCLike.re (t * z) = t.re * RCLike.re z := by
      simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hzim ⊢
      rw [Complex.mul_re, hzim, mul_zero, sub_zero]
    rw [hre, mul_assoc]
    exact mul_le_mul_of_nonneg_left hzre ht
  -- the perturbation
  have h2 : RCLike.re ⟪x, toEuclideanLin (c • V) x⟫_ℂ ≤ ‖c‖ * ZeroMode.entrySum V * ‖x‖ ^ 2 := by
    have := ZeroMode.re_inner_toEuclideanLin_le (c • V) 0 x
    rw [sub_zero, entrySum_smul, map_zero, LinearMap.zero_apply, inner_zero_right, map_zero,
      zero_add] at this
    exact this
  calc _ ≤ t.re * (Λ - s) * ‖x‖ ^ 2 + ‖c‖ * ZeroMode.entrySum V * ‖x‖ ^ 2 := add_le_add h1 h2
    _ = _ := by ring

end MellinAveraging.MatrixAnalysis

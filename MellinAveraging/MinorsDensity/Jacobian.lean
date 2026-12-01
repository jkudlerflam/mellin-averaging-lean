import MellinAveraging.MinorsDensity.Chamber

/-!
# The Jacobian of the Dixon–Anderson map

The derivative of `λ ↦ (q(λ), a(λ))` has matrix
`∂q_i/∂λ_k = ∏_{j ≠ k} (μ_i - λ_j) / w_i`, `∂a/∂λ_k = 1`,
and its determinant satisfies `|det| = |Δ(λ)| / |Δ(μ)|`, with `Δ` the Vandermonde product.

The proof multiplies the Jacobian matrix on the right by `diag(1/∏_{j≠k}(λ_k - λ_j))` and the
Vandermonde matrix of `λ`: by Lagrange interpolation at the nodes `λ`, the product is the matrix
whose first `r` rows are `μ_i^m / w_i` and whose last row is `(0, …, 0, 1)` (the leading
coefficient of the interpolant of `X^m`). Its determinant is a Vandermonde determinant in `μ`.
-/

open Polynomial Finset

namespace MellinAveraging.MinorsDensity

noncomputable section

variable {r : ℕ}

/-- The Jacobian matrix of the Dixon–Anderson map at `λ`. -/
def daJac (μ : Fin r → ℝ) (lam : Fin (r + 1) → ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun p k =>
    Fin.snoc (α := fun _ => ℝ) (fun i => (∏ j ∈ univ.erase k, (μ i - lam j)) / wgt μ i) 1 p

/-- The derivative of the Dixon–Anderson map, as a continuous linear map. -/
def daDeriv (μ : Fin r → ℝ) (lam : Fin (r + 1) → ℝ) :
    (Fin (r + 1) → ℝ) →L[ℝ] (Fin (r + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (daJac μ lam))

lemma daDeriv_apply (μ : Fin r → ℝ) (lam h : Fin (r + 1) → ℝ) (p : Fin (r + 1)) :
    daDeriv μ lam h p = ∑ k, daJac μ lam p k * h k := by
  simp [daDeriv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

lemma det_daDeriv (μ : Fin r → ℝ) (lam : Fin (r + 1) → ℝ) :
    (daDeriv μ lam).det = (daJac μ lam).det := by
  rw [ContinuousLinearMap.det, daDeriv, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin']

/-- The Dixon–Anderson map is differentiable, with derivative `daDeriv`. -/
theorem hasFDerivAt_daMap (μ : Fin r → ℝ) (lam : Fin (r + 1) → ℝ) :
    HasFDerivAt (daMap μ) (daDeriv μ lam) lam := by
  rw [hasFDerivAt_pi']
  intro p
  induction p using Fin.lastCases with
  | last =>
    have hfun : (fun x => daMap μ x (Fin.last r)) = fun x => ∑ j, x j - ∑ i, μ i := by
      funext x; simp [aOf]
    rw [hfun]
    have h1 : ∀ j ∈ (univ : Finset (Fin (r + 1))),
        HasFDerivAt (fun y : Fin (r + 1) → ℝ => y j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => ℝ) j) lam :=
      fun j _ => hasFDerivAt_apply j lam
    have hsum := HasFDerivAt.sum (A := fun j (y : Fin (r + 1) → ℝ) => y j) h1
    have hsum' : HasFDerivAt (fun y : Fin (r + 1) → ℝ => ∑ j, y j)
        (∑ j ∈ univ, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => ℝ) j) lam := by
      convert hsum using 1
      funext y; simp [Finset.sum_apply]
    refine (hsum'.sub_const (∑ i, μ i)).congr_fderiv ?_
    ext h
    simp [daDeriv_apply, daJac]
  | cast i =>
    have hfun : (fun x => daMap μ x i.castSucc) =
        fun x => (-(wgt μ i)⁻¹) * ∏ j, (μ i - x j) := by
      funext x; simp only [daMap_castSucc, qOf]; ring
    rw [hfun]
    have h2 : ∀ j ∈ (univ : Finset (Fin (r + 1))),
        HasFDerivAt (fun y : Fin (r + 1) → ℝ => μ i - y j)
          (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => ℝ) j) lam :=
      fun j _ => (hasFDerivAt_apply j lam).const_sub (μ i)
    have hprod := HasFDerivAt.finsetProd (g := fun j (y : Fin (r + 1) → ℝ) => μ i - y j) h2
    refine (hprod.const_mul (-(wgt μ i)⁻¹)).congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_sum', Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
      daDeriv_apply, daJac, Matrix.of_apply, Fin.snoc_castSucc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-! ### The determinant -/

/-- Lagrange interpolation of `X^m` at the nodes `λ`, evaluated at `z`. -/
lemma sum_lagrange_pow {lam : Fin (r + 1) → ℝ} (hlam : Function.Injective lam) (m : ℕ)
    (hm : m ≤ r) (z : ℝ) :
    ∑ k, (∏ j ∈ univ.erase k, (z - lam j)) * (∏ j ∈ univ.erase k, (lam k - lam j))⁻¹ *
      lam k ^ m = z ^ m := by
  have hdeg : (X ^ m : ℝ[X]).degree < (univ : Finset (Fin (r + 1))).card := by
    rw [degree_X_pow, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hm
  have h := congrArg (eval z) (Lagrange.eq_interpolate (s := univ) (v := lam)
    (hlam.injOn) hdeg)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h
  rw [eval_X_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C, eval_X_pow, Lagrange.basis, Lagrange.basisDivisor, eval_prod,
    eval_sub, eval_X]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  ring

/-- The leading coefficient of the interpolant of `X^m`, `m ≤ r`. -/
lemma sum_lagrange_lead {lam : Fin (r + 1) → ℝ} (hlam : Function.Injective lam) (m : ℕ)
    (hm : m ≤ r) :
    ∑ k, (∏ j ∈ univ.erase k, (lam k - lam j))⁻¹ * lam k ^ m = if m = r then 1 else 0 := by
  have hdeg : (X ^ m : ℝ[X]).degree < (univ : Finset (Fin (r + 1))).card := by
    rw [degree_X_pow, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hm
  have h := Lagrange.coeff_eq_sum (s := univ) (v := lam) hlam.injOn hdeg
  rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel, coeff_X_pow] at h
  rw [show (if m = r then (1 : ℝ) else 0) = if r = m then 1 else 0 by
    simp only [@eq_comm _ m r], h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_X_pow, div_eq_mul_inv, mul_comm]

/-- The product `J · diag(1/∏_{j≠k}(λ_k - λ_j)) · V(λ)` computed by Lagrange interpolation. -/
lemma daJac_mul {μ : Fin r → ℝ} {lam : Fin (r + 1) → ℝ} (hlam : Function.Injective lam) :
    daJac μ lam * Matrix.diagonal (fun k => (∏ j ∈ univ.erase k, (lam k - lam j))⁻¹) *
        Matrix.vandermonde lam =
      Matrix.of fun p (m : Fin (r + 1)) =>
        Fin.snoc (α := fun _ => ℝ) (fun i => μ i ^ (m : ℕ) / wgt μ i)
          (if (m : ℕ) = r then 1 else 0) p := by
  ext p m
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.vandermonde_apply, Matrix.of_apply]
  have hm : (m : ℕ) ≤ r := Nat.lt_succ_iff.mp m.2
  induction p using Fin.lastCases with
  | last =>
    simp only [daJac, Matrix.of_apply, Fin.snoc_last, one_mul]
    exact sum_lagrange_lead hlam m hm
  | cast i =>
    simp only [daJac, Matrix.of_apply, Fin.snoc_castSucc]
    rw [← sum_lagrange_pow hlam m hm (μ i), Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

lemma det_snoc_matrix (μ : Fin r → ℝ) :
    (Matrix.of fun p (m : Fin (r + 1)) =>
        Fin.snoc (α := fun _ => ℝ) (fun i => μ i ^ (m : ℕ) / wgt μ i)
          (if (m : ℕ) = r then 1 else 0) p).det =
      (∏ i, (wgt μ i)⁻¹) * vdm μ := by
  rw [Matrix.det_succ_row _ (Fin.last r)]
  rw [Fintype.sum_eq_single (Fin.last r)]
  · simp only [Matrix.of_apply, Fin.snoc_last, Fin.val_last, ite_true, mul_one,
      Fin.succAbove_last]
    have hsub : (Matrix.of fun p (m : Fin (r + 1)) =>
        Fin.snoc (α := fun _ => ℝ) (fun i => μ i ^ (m : ℕ) / wgt μ i)
          (if (m : ℕ) = r then 1 else 0) p).submatrix Fin.castSucc Fin.castSucc =
        Matrix.diagonal (fun i => (wgt μ i)⁻¹) * Matrix.vandermonde μ := by
      ext i m
      simp [Matrix.diagonal_mul, Matrix.vandermonde_apply, div_eq_inv_mul]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul, vdm]
  · intro m hm
    have : (m : ℕ) ≠ r := fun h => hm (Fin.ext (by simp [h]))
    simp [this]

/-- `|∏_k ∏_{j ≠ k} (x_k - x_j)| = Δ(x)²`. -/
lemma abs_prod_prod_erase {n : ℕ} (x : Fin n → ℝ) :
    |∏ k, ∏ j ∈ univ.erase k, (x k - x j)| = |vdm x| ^ 2 := by
  have hsplit : ∀ k : Fin n, ∏ j ∈ univ.erase k, (x k - x j) =
      (∏ j ∈ Ioi k, (x k - x j)) * ∏ j ∈ Iio k, (x k - x j) := by
    intro k
    rw [← Finset.prod_filter_mul_prod_filter_not (univ.erase k) (fun j => k < j)]
    congr 1
    · congr 1; ext j; simp only [mem_filter, mem_erase, mem_univ, mem_Ioi]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨⟨(ne_of_lt h).symm, trivial⟩, h⟩
    · congr 1; ext j; simp only [mem_filter, mem_erase, mem_univ, mem_Iio, not_lt]
      constructor
      · exact fun h => lt_of_le_of_ne h.2 h.1.1
      · exact fun h => ⟨⟨ne_of_lt h, trivial⟩, h.le⟩
  have hswap : ∏ k, ∏ j ∈ Iio k, (x k - x j) = vdm x := by
    rw [vdm]
    exact Finset.prod_comm' (fun _k _j => by simp [and_comm])
  have habs : |∏ k, ∏ j ∈ Ioi k, (x k - x j)| = |vdm x| := by
    rw [vdm, Finset.abs_prod, Finset.abs_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Finset.abs_prod, Finset.abs_prod]
    exact Finset.prod_congr rfl fun j _ => abs_sub_comm _ _
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, abs_mul, habs, hswap, sq]

lemma vdm_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) : vdm x ≠ 0 := by
  rw [vdm, prod_ne_zero_iff]
  intro i _
  rw [prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr fun h => (ne_of_lt (mem_Ioi.mp hj)) (hx h).symm

lemma vdm_pos {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) : 0 < vdm x :=
  prod_pos fun i _ => prod_pos fun j hj => sub_pos.mpr (hx (mem_Ioi.mp hj))

/-- **The Dixon–Anderson Jacobian**: `|det ∂(q, a)/∂λ| = |Δ(λ)| / |Δ(μ)|`. -/
theorem abs_det_daJac {μ : Fin r → ℝ} (hμ : Function.Injective μ) {lam : Fin (r + 1) → ℝ}
    (hlam : Function.Injective lam) :
    |(daJac μ lam).det| = |vdm lam| / |vdm μ| := by
  have h := congrArg Matrix.det (daJac_mul (μ := μ) hlam)
  rw [det_snoc_matrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_vandermonde, ← vdm, Finset.prod_inv_distrib, Finset.prod_inv_distrib] at h
  have h2 := congrArg abs h
  simp only [abs_mul, abs_inv] at h2
  rw [abs_prod_prod_erase] at h2
  have hw : |∏ i, wgt μ i| = |vdm μ| ^ 2 := by
    simpa [wgt] using abs_prod_prod_erase μ
  rw [hw] at h2
  have hl := abs_pos.mpr (vdm_ne_zero hlam)
  have hm := abs_pos.mpr (vdm_ne_zero hμ)
  field_simp at h2
  rw [eq_div_iff hm.ne']
  nlinarith [h2]

/-- On the chamber, `|det ∂(q, a)/∂λ| = Δ(λ) / Δ(μ)`. -/
theorem abs_det_daDeriv_of_mem {μ : Fin r → ℝ} (hμ : StrictMono μ) {lam : Fin (r + 1) → ℝ}
    (hlam : lam ∈ chamber μ) :
    |(daDeriv μ lam).det| = vdm lam / vdm μ := by
  have hl := strictMono_of_mem_chamber hlam
  rw [det_daDeriv, abs_det_daJac hμ.injective hl.injective, abs_of_pos (vdm_pos hl),
    abs_of_pos (vdm_pos hμ)]

end

end MellinAveraging.MinorsDensity

import MellinAveraging.MinorsDensity.Chamber

/-!
# The secular equation for a bordered Hermitian matrix

Write an `(r+1) × (r+1)` Hermitian matrix as `H = [[A, v], [v†, h]]` with `A` its top-left
`r × r` corner, and diagonalize the corner, `A = U diag(μ) U†`. With `w = U† v`,
`det(z - H) = (z - h) ∏_i (z - μ_i) - ∑_i |w_i|² ∏_{l ≠ i} (z - μ_l)`,
i.e. the characteristic polynomial of `H` is the secular polynomial of `(|w|², h)`
(`charpoly_eq_secularPoly`). Consequently, when the `μ_i` are distinct and all `w_i ≠ 0`,
the eigenvalues of `H` strictly interlace those of `A`, and they form the unique point `λ` of the
chamber with Dixon–Anderson image `(|w_0|², …, |w_{r-1}|², h)` (`eigenvalues_bordered`).
-/

open Matrix Polynomial Finset

namespace MellinAveraging.MinorsDensity

noncomputable section

variable {r : ℕ}

/-- The complexified secular polynomial. -/
lemma map_secularPoly (μ q : Fin r → ℝ) (a : ℝ) :
    (secularPoly μ q a).map (algebraMap ℝ ℂ) =
      (X - C (a : ℂ)) * ∏ i, (X - C (μ i : ℂ)) -
        ∑ i, C (q i : ℂ) * ∏ l ∈ univ.erase i, (X - C (μ l : ℂ)) := by
  simp [secularPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_sum]

/-- The last column of `H` above the corner entry. -/
def lastCol (H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Fin r → ℂ :=
  fun i => H i.castSucc (Fin.last r)

lemma finSumFinEquiv_inr_one (j : Fin 1) : (finSumFinEquiv (Sum.inr j) : Fin (r + 1)) =
    Fin.last r := by
  ext; simp [Fin.fin_one_eq_zero j]

lemma finSumFinEquiv_inl_one (i : Fin r) : (finSumFinEquiv (Sum.inl i) : Fin (r + 1)) =
    i.castSucc := by
  ext; simp

lemma roots_prod_X_sub_C_fin {n : ℕ} (g : Fin n → ℂ) :
    (∏ j, (X - C (g j))).roots = univ.val.map g := by
  rw [Polynomial.roots_prod _ _ (prod_ne_zero_iff.mpr fun j _ => X_sub_C_ne_zero _)]
  simp only [roots_X_sub_C]
  exact Multiset.bind_singleton _ _

section Secular

variable {H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hH : H.IsHermitian)
  {U : Matrix (Fin r) (Fin r) ℂ} (hU : U ∈ unitaryGroup (Fin r) ℂ) {μ : Fin r → ℝ}
  (hA : H.submatrix Fin.castSucc Fin.castSucc = U * diagonal (fun i => (μ i : ℂ)) * star U)

include hH hU hA in
/-- **The secular equation** at a point `z` off the spectrum of the corner. -/
theorem det_scalar_sub_eq (z : ℂ) (hz : ∀ i, z ≠ μ i) :
    (scalar (Fin (r + 1)) z - H).det =
      (z - H (Fin.last r) (Fin.last r)) * ∏ i, (z - μ i) -
        ∑ i, (star ((star U *ᵥ lastCol H) i) * (star U *ᵥ lastCol H) i) *
          ∏ l ∈ univ.erase i, (z - μ l) := by
  set A := H.submatrix Fin.castSucc Fin.castSucc
  set v := lastCol H
  set h := H (Fin.last r) (Fin.last r)
  set w := star U *ᵥ v
  have hUU : star U * U = 1 := (mem_unitaryGroup_iff').mp hU
  have hUU' : U * star U = 1 := (mem_unitaryGroup_iff).mp hU
  have hzμ : ∀ i, z - μ i ≠ 0 := fun i => sub_ne_zero.mpr (hz i)
  -- block decomposition
  set e : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
  have hblk : (scalar (Fin (r + 1)) z - H).submatrix e e =
      fromBlocks (scalar (Fin r) z - A) (-replicateCol (Fin 1) v)
        (-replicateRow (Fin 1) (star v)) (scalar (Fin 1) (z - h)) := by
    ext (i | i) (j | j)
    · simp only [e, submatrix_apply, finSumFinEquiv_inl_one, Matrix.sub_apply, scalar_apply,
        diagonal_apply, fromBlocks_apply₁₁, A, Fin.castSucc_inj]
    · simp only [e, submatrix_apply, finSumFinEquiv_inl_one, finSumFinEquiv_inr_one,
        Matrix.sub_apply, scalar_apply, diagonal_apply, fromBlocks_apply₁₂, Matrix.neg_apply,
        replicateCol_apply, Fin.castSucc_ne_last, ite_false, zero_sub, v, lastCol]
    · simp only [e, submatrix_apply, finSumFinEquiv_inl_one, finSumFinEquiv_inr_one,
        Matrix.sub_apply, scalar_apply, diagonal_apply, fromBlocks_apply₂₁, Matrix.neg_apply,
        replicateRow_apply, Pi.star_apply, v, lastCol, (Fin.castSucc_ne_last j).symm, ite_false,
        zero_sub]
      rw [hH.apply]
    · simp only [e, submatrix_apply, finSumFinEquiv_inr_one, Matrix.sub_apply, scalar_apply,
        diagonal_apply, fromBlocks_apply₂₂, ite_true, h, Fin.fin_one_eq_zero i,
        Fin.fin_one_eq_zero j]
  -- the inverse of `z - A`
  set Dinv := diagonal (fun i => (z - (μ i : ℂ))⁻¹)
  set Ainv := U * Dinv * star U
  have hzA : scalar (Fin r) z - A = U * diagonal (fun i => z - (μ i : ℂ)) * star U := by
    have hd : diagonal (fun i => z - (μ i : ℂ)) =
        scalar (Fin r) z - diagonal (fun i => (μ i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [scalar_apply, diagonal_apply, hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, ← hA]
    congr 1
    rw [scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hUU']
  have hright : (scalar (Fin r) z - A) * Ainv = 1 := by
    rw [hzA]
    simp only [Ainv]
    rw [show U * diagonal (fun i => z - (μ i : ℂ)) * star U * (U * Dinv * star U) =
      U * (diagonal (fun i => z - (μ i : ℂ)) * (star U * U) * Dinv) * star U by
        simp only [Matrix.mul_assoc], hUU, Matrix.mul_one, diagonal_mul_diagonal]
    rw [show diagonal (fun i => (z - (μ i : ℂ)) * (z - (μ i : ℂ))⁻¹) = 1 by
      rw [← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (by exact_mod_cast hzμ i)]
    rw [Matrix.mul_one, hUU']
  let _ : Invertible (scalar (Fin r) z - A) := invertibleOfRightInverse _ Ainv hright
  have hinvOf : ⅟(scalar (Fin r) z - A) = Ainv := rfl
  -- determinant of the corner block
  have hdetA : (scalar (Fin r) z - A).det = ∏ i, (z - μ i) := by
    rw [hzA, det_mul, det_mul, det_diagonal, mul_comm, ← mul_assoc, ← det_mul, hUU, det_one,
      one_mul]
  -- the Schur complement
  have hschur : (scalar (Fin 1) (z - h) - -replicateRow (Fin 1) (star v) *
      ⅟(scalar (Fin r) z - A) * -replicateCol (Fin 1) v).det =
      z - h - ∑ i, star (w i) * w i * (z - μ i)⁻¹ := by
    rw [hinvOf, det_unique]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.sub_apply, scalar_apply,
      diagonal_apply_eq]
    congr 1
    have hentry : (replicateRow (Fin 1) (star v) * Ainv * replicateCol (Fin 1) v) default default
        = star v ⬝ᵥ (Ainv *ᵥ v) := by
      simp only [Matrix.mul_apply, replicateRow_apply, replicateCol_apply, dotProduct, mulVec,
        Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hentry]
    simp only [Ainv]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have hsw : star v ᵥ* U = star w := by
      simp only [w, star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
    rw [hsw]
    simp only [Dinv, mulVec_diagonal, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← det_submatrix_equiv_self e, hblk, det_fromBlocks₁₁, hdetA, hschur]
  rw [mul_sub, Finset.mul_sum, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase univ (fun l => z - (μ l : ℂ)) (mem_univ i)]
  have : z - (μ i : ℂ) ≠ 0 := by exact_mod_cast hzμ i
  field_simp

include hH hU hA in
/-- **The secular equation**: the characteristic polynomial of `H = [[U diag(μ) U†, v], [v†, h]]`
is the secular polynomial of `(|w_0|², …, |w_{r-1}|², h)`, `w = U† v`. -/
theorem charpoly_eq_secularPoly :
    H.charpoly = (secularPoly μ (fun i => Complex.normSq ((star U *ᵥ lastCol H) i))
      (H (Fin.last r) (Fin.last r)).re).map (algebraMap ℝ ℂ) := by
  have hh : ((H (Fin.last r) (Fin.last r)).re : ℂ) = H (Fin.last r) (Fin.last r) := by
    have := hH.apply (Fin.last r) (Fin.last r)
    exact Complex.conj_eq_iff_re.mp this
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hfin : (Set.range fun i => ((μ i : ℝ) : ℂ)).Finite := Set.finite_range _
  refine (hfin.infinite_compl).mono fun z hz => ?_
  have hz' : ∀ i, z ≠ μ i := fun i h => hz ⟨i, h.symm⟩
  simp only [Set.mem_ofPred_eq]
  rw [eval_charpoly, det_scalar_sub_eq hH hU hA z hz', map_secularPoly]
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_prod, eval_finsetSum, hh]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

end Secular

/-- **Eigenvalues of a bordered matrix.** Let `H` be Hermitian, with corner
`A = U diag(μ) U†`, `μ` strictly increasing, and suppose every coordinate of `w = U† v` is
nonzero. Then the eigenvalues of `H` are the coordinates of the unique point `λ` of the
interlacing chamber `λ_0 < μ_0 < λ_1 < ⋯ < μ_{r-1} < λ_r` whose Dixon–Anderson image is
`(|w_0|², …, |w_{r-1}|², h)`. -/
theorem eigenvalues_bordered {H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hH : H.IsHermitian)
    {U : Matrix (Fin r) (Fin r) ℂ} (hU : U ∈ unitaryGroup (Fin r) ℂ) {μ : Fin r → ℝ}
    (hA : H.submatrix Fin.castSucc Fin.castSucc = U * diagonal (fun i => (μ i : ℂ)) * star U)
    (hμ : StrictMono μ) (hw : ∀ i, (star U *ᵥ lastCol H) i ≠ 0) :
    ∃ lam ∈ chamber μ,
      daMap μ lam = Fin.snoc (α := fun _ => ℝ)
        (fun i => Complex.normSq ((star U *ᵥ lastCol H) i)) (H (Fin.last r) (Fin.last r)).re ∧
      Multiset.map hH.eigenvalues univ.val = Multiset.map lam univ.val := by
  set q : Fin r → ℝ := fun i => Complex.normSq ((star U *ᵥ lastCol H) i)
  set a := (H (Fin.last r) (Fin.last r)).re
  have hx : (Fin.snoc (α := fun _ => ℝ) q a) ∈ posOrthant r := by
    intro i
    simp only [Fin.snoc_castSucc, q]
    exact Complex.normSq_pos.mpr (hw i)
  obtain ⟨lam, hlam, hΦ⟩ := exists_daMap_eq hμ hx
  refine ⟨lam, hlam, hΦ, ?_⟩
  have hq : qOf μ lam = q := funext fun i => by
    have := congrFun hΦ i.castSucc
    simpa using this
  have ha : aOf μ lam = a := by
    have := congrFun hΦ (Fin.last r)
    simpa using this
  have hchar : H.charpoly = ∏ j, (X - C ((lam j : ℝ) : ℂ)) := by
    rw [charpoly_eq_secularPoly hH hU hA]
    change (secularPoly μ q a).map (algebraMap ℝ ℂ) = _
    rw [← hq, ← ha, ← prod_X_sub_C_eq_secularPoly hμ.injective lam, Polynomial.map_prod]
    simp
  have hroots := hH.roots_charpoly_eq_eigenvalues
  rw [hchar, roots_prod_X_sub_C_fin] at hroots
  have hofReal : ∀ t : ℝ, (RCLike.ofReal t : ℂ) = (t : ℂ) := fun t => rfl
  simp only [Function.comp_def, hofReal] at hroots
  have h1 : Multiset.map Complex.ofReal (univ.val.map lam) =
      Multiset.map Complex.ofReal (univ.val.map hH.eigenvalues) := by
    simp only [Multiset.map_map, Function.comp_def]
    exact hroots
  exact (Multiset.map_injective Complex.ofReal_injective h1).symm

end

end MellinAveraging.MinorsDensity

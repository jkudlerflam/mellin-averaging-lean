import MellinAveraging.GUE.Householder

/-!
# The inductive step of the tridiagonalization of the GUE (Dumitriu–Edelman, `β = 2`)

* `triMat`: the real symmetric tridiagonal matrix with given diagonal and off-diagonal entries;
  `triMat_cons_submatrix`: its block structure `[[d₀, b₀ e₀†], [b₀ e₀, triMat (rest)]]`.
* `stepU`, `stepT`: given a unitary-valued map `U'` fixing `e₀` that tridiagonalizes Hermitian
  `(N-1) × (N-1)` matrices, `stepU U' H = (1 ⊕ U'(H') Q(v))` tridiagonalizes the Hermitian
  `N × N` matrix `H` (`stepU_conj`), is unitary (`stepU_mem_unitaryGroup`), fixes `e₀`
  (`stepU_mulVec_e0`), and is measurable (`measurable_stepU`, `measurable_stepT`).
* `chiLaw k`: the law of `χ_{2k}/√2`.

Not done here: the induction assembling these steps into the full tridiagonalization with its
product law, and the Jacobian half of Dumitriu–Edelman.
-/

open MeasureTheory ProbabilityTheory Matrix Complex

namespace MellinAveraging.GUE

noncomputable section

/-! ### Tridiagonal matrices and the step of the tridiagonalization -/

section TridiagStep

/-- The law of `χ_{2k}/√2 = √(½ ∑_{i<2k} g_i²)`, `g_i` i.i.d. unit Gaussians. For `k = 0` it is the
point mass at `0`. -/
def chiLaw (k : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin k ⊕ Fin k => gaussianReal 0 1).map fun x => √((∑ i, x i ^ 2) / 2)

instance (k : ℕ) : IsProbabilityMeasure (chiLaw k) := by
  unfold chiLaw
  infer_instance

/-- The real symmetric tridiagonal matrix with diagonal entries `(p i).1` and entries
`(p i).2` between sites `i` and `i + 1` (the last `(p (n-1)).2` is not used). -/
def triMat (n : ℕ) (p : Fin n → ℝ × ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i = j then ((p i).1 : ℂ)
    else if (j : ℕ) = i + 1 then ((p i).2 : ℂ)
    else if (i : ℕ) = j + 1 then ((p j).2 : ℂ) else 0

@[simp] lemma splitFin_inl {k : ℕ} (i : Fin 1) : (splitFin (k := k)) (Sum.inl i) = 0 := rfl

@[simp] lemma splitFin_inr {k : ℕ} (i : Fin k) : (splitFin (k := k)) (Sum.inr i) = i.succ := rfl

lemma triMat_cons_submatrix {m : ℕ} (a b : ℝ) (p : Fin (m + 1) → ℝ × ℝ) :
    (triMat (m + 2) (Fin.cons (a, b) p)).submatrix splitFin splitFin
      = blockOf a ((b : ℂ) • (Pi.single 0 1 : Fin (m + 1) → ℂ)) (triMat (m + 1) p) := by
  ext (i | i) (j | j)
  · simp only [submatrix_apply, splitFin_inl, triMat, of_apply, ↓reduceIte, Fin.cons_zero,
      blockOf, fromBlocks_apply₁₁]
  · rw [Fin.fin_one_eq_zero i]
    simp only [submatrix_apply, splitFin_inl, splitFin_inr, triMat, of_apply, blockOf,
      fromBlocks_apply₁₂, (Fin.succ_ne_zero j).symm, ↓reduceIte, Fin.val_succ, Fin.val_zero,
      zero_add, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      simp [Fin.succ_ne_zero]
  · rw [Fin.fin_one_eq_zero j]
    simp only [submatrix_apply, splitFin_inl, splitFin_inr, triMat, of_apply, blockOf,
      fromBlocks_apply₂₁, Fin.succ_ne_zero i, ↓reduceIte, Fin.val_succ, Fin.val_zero,
      zero_add, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      simp [Fin.succ_ne_zero]
  · simp only [submatrix_apply, splitFin_inr, triMat, of_apply, blockOf, fromBlocks_apply₂₂,
      Fin.succ_inj, Fin.val_succ, add_left_inj, Fin.cons_succ]

lemma blockDiag1_mul {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) :
    blockDiag1 A * blockDiag1 B = blockDiag1 (A * B) := by
  simp [blockDiag1, fromBlocks_multiply]

variable {m : ℕ}

/-- The matrix `H' = Q(v) L Q(v)†` left after the first Householder step. -/
def stepH' (H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  hhUnitary (colOf H) * lowerOf H * star (hhUnitary (colOf H))

/-- The unitary of the inductive step: `(1 ⊕ U'(H') Q(v))`, as an `(m+2) × (m+2)` matrix. -/
def stepU (U' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  (blockDiag1 (U' (stepH' H) * hhUnitary (colOf H))).submatrix splitFin.symm splitFin.symm

/-- The tridiagonal parameters of the inductive step: `(a, ‖v‖)` followed by those of `H'`. -/
def stepT (T' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Fin (m + 1) → ℝ × ℝ)
    (H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) : Fin (m + 2) → ℝ × ℝ :=
  Fin.cons (cornerOf H, √(sqNorm (colOf H))) (T' (stepH' H))

lemma isHermitian_lowerOf {H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hH : H.IsHermitian) :
    (lowerOf H).IsHermitian :=
  hH.submatrix Fin.succ

lemma isHermitian_stepH' {H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hH : H.IsHermitian) :
    (stepH' H).IsHermitian :=
  isHermitian_conj (isHermitian_lowerOf hH)

lemma submatrix_unitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : β ≃ α) {V : Matrix α α ℂ} (hV : V ∈ unitaryGroup α ℂ) :
    V.submatrix e e ∈ unitaryGroup β ℂ := by
  rw [mem_unitaryGroup_iff] at hV ⊢
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose,
    hV, submatrix_one_equiv]

lemma stepU_mem_unitaryGroup
    {U' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hU' : ∀ X, U' X ∈ unitaryGroup (Fin (m + 1)) ℂ) (H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    stepU U' H ∈ unitaryGroup (Fin (m + 2)) ℂ :=
  submatrix_unitary _ (blockDiag1_mem_unitaryGroup
    (Submonoid.mul_mem _ (hU' _) (hhUnitary_mem_unitaryGroup _)))

lemma conj_submatrix_splitFin (V : Matrix (Fin 1 ⊕ Fin (m + 1)) (Fin 1 ⊕ Fin (m + 1)) ℂ)
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    V.submatrix splitFin.symm splitFin.symm * M * star (V.submatrix splitFin.symm splitFin.symm)
      = (V * M.submatrix splitFin splitFin * star V).submatrix splitFin.symm splitFin.symm := by
  conv_lhs => rw [show M = (M.submatrix splitFin splitFin).submatrix splitFin.symm splitFin.symm by
    rw [submatrix_submatrix]; simp]
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    ← star_eq_conjTranspose]

lemma submatrix_splitFin_symm (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    (M.submatrix splitFin splitFin).submatrix splitFin.symm splitFin.symm = M := by
  rw [submatrix_submatrix]
  simp

/-- The inductive step of the tridiagonalization, algebraically. -/
lemma stepU_conj
    {U' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {T' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Fin (m + 1) → ℝ × ℝ}
    (he0 : ∀ X, U' X *ᵥ (Pi.single 0 1 : Fin (m + 1) → ℂ) = Pi.single 0 1)
    (htri : ∀ X, X.IsHermitian → U' X * X * star (U' X) = triMat (m + 1) (T' X))
    {H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hH : H.IsHermitian) :
    stepU U' H * H * star (stepU U' H) = triMat (m + 2) (stepT T' H) := by
  have hWv : (U' (stepH' H) * hhUnitary (colOf H)) *ᵥ colOf H
      = ((√(sqNorm (colOf H)) : ℝ) : ℂ) • (Pi.single 0 1 : Fin (m + 1) → ℂ) := by
    rw [← mulVec_mulVec, hhUnitary_mulVec, mulVec_smul, he0]
  have hWL : (U' (stepH' H) * hhUnitary (colOf H)) * lowerOf H *
      star (U' (stepH' H) * hhUnitary (colOf H)) = triMat (m + 1) (T' (stepH' H)) := by
    calc (U' (stepH' H) * hhUnitary (colOf H)) * lowerOf H *
          star (U' (stepH' H) * hhUnitary (colOf H))
        = U' (stepH' H) * (hhUnitary (colOf H) * lowerOf H * star (hhUnitary (colOf H))) *
            star (U' (stepH' H)) := by
          rw [star_mul]
          simp only [Matrix.mul_assoc]
      _ = U' (stepH' H) * stepH' H * star (U' (stepH' H)) := rfl
      _ = triMat (m + 1) (T' (stepH' H)) := htri _ (isHermitian_stepH' hH)
  rw [stepU, conj_submatrix_splitFin, submatrix_splitFin hH, conj_blockOf, hWv, hWL, stepT,
    ← triMat_cons_submatrix, submatrix_splitFin_symm]

lemma stepU_mulVec_e0
    (U' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    stepU U' H *ᵥ (Pi.single 0 1 : Fin (m + 2) → ℂ) = Pi.single 0 1 := by
  ext i
  cases i using Fin.cases with
  | zero =>
    simp [stepU, mulVec, dotProduct, splitFin, blockDiag1, Pi.single_apply]
  | succ i =>
    simp [stepU, mulVec, dotProduct, splitFin, blockDiag1, Pi.single_apply, Fin.succ_ne_zero]

end TridiagStep

/-! ### Measurability -/

section Measurability

variable {k m : ℕ}

lemma measurable_mul_matrix {Y : Type*} [MeasurableSpace Y] {A B : Y → Matrix (Fin k) (Fin k) ℂ}
    (hA : Measurable A) (hB : Measurable B) : Measurable fun y => A y * B y := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [mul_apply]
  exact Finset.measurable_sum _ fun l _ => hA.eval_matrix.mul hB.eval_matrix

lemma measurable_colOf : Measurable (colOf (k := k)) :=
  measurable_pi_iff.mpr fun _ => Matrix.measurable_apply

lemma measurable_cornerOf : Measurable (cornerOf (k := k)) :=
  Complex.measurable_re.comp Matrix.measurable_apply

lemma measurable_lowerOf : Measurable (lowerOf (k := k)) :=
  Matrix.measurable_iff.mpr fun _ _ => Matrix.measurable_apply

lemma measurable_blockDiag1 : Measurable (blockDiag1 (k := k)) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;> simp only [blockDiag1, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact Matrix.measurable_apply

lemma measurable_submatrix {α β : Type*} (e : α → β) :
    Measurable fun M : Matrix β β ℂ => M.submatrix e e :=
  Matrix.measurable_iff.mpr fun _ _ => Matrix.measurable_apply

lemma measurable_stepH' : Measurable (stepH' (m := m)) :=
  measurable_conj_of_measurable (measurable_hhUnitary.comp measurable_colOf) measurable_lowerOf

lemma measurable_stepU
    {U' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hU' : Measurable U') : Measurable (stepU U') :=
  (measurable_submatrix _).comp (measurable_blockDiag1.comp (measurable_mul_matrix
    (hU'.comp measurable_stepH') (measurable_hhUnitary.comp measurable_colOf)))

lemma measurable_stepT {T' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Fin (m + 1) → ℝ × ℝ}
    (hT' : Measurable T') : Measurable (stepT T') := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i using Fin.cases with
  | zero =>
    simp only [stepT, Fin.cons_zero]
    exact measurable_cornerOf.prodMk
      (Real.continuous_sqrt.measurable.comp (measurable_sqNorm.comp measurable_colOf))
  | succ i =>
    simp only [stepT, Fin.cons_succ]
    exact (measurable_pi_apply i).comp (hT'.comp measurable_stepH')

end Measurability

end

end MellinAveraging.GUE

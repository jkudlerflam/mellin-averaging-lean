import Mathlib
import MellinAveraging.I5Compare.CompareDefs
import MellinAveraging.BandWhite.SiteModels

/-!
# The lattice-white model in standard Gaussian coordinates (`notes/band_white/PROOF.md` §2)

The I5′ lattice-white thermal expectation (`I5Compare.diagLaw` = `N(0,1)` per site,
`I5Compare.bondLawW j` = `N(√(j+1), 1/4)`) is rewritten as a standard-Gaussian expectation of the
thermal product of the paper's edge operator `H₀ = paperEdgeOp L` plus the tridiagonal noise with
coefficients `whiteU L`, `whiteB L` (`SiteModels.lean`):

* **`white_thermProd_eq`**: `E_W Π_a Tr e^{τ_a L^{1/6}(G - 2√L)} =
  E_g Π_a Tr e^{-τ_a (H₀ + tridiag(U^W g, B^W g))}`, via the affine change of variables
  `x_{inl i} = g_{inl i}`, `x_{inr j} = √(j+1) + g_{inr j}/2` (`whiteAffEquiv`,
  `jointLaw_white_eq`) and the pointwise identity `white_smul_randTri`.
* Coefficient facts: `sum_whiteU_sq` (`= T`), `sum_whiteB_sq` / `sum_whiteB_sq_le` (`≤ T/4`),
  with `T = L^{1/3}`.
* The site-reduced white covariance `C^W = cov (whiteSite L)`:
  `covQ_whiteSite_eq` (`ℓᵀC^Wℓ = T Σ ℓ_i² + (T/4) Σ_{j+1<L} (ℓ_j + ℓ_{j+1})²`),
  `covQ_whiteSite_le` (`≤ 2T Σ ℓ_i²`), `cov_whiteSite_nonneg`, and the row sums
  `sum_cov_whiteSite` (`= T(1 + deg_i/2)`), `sum_cov_whiteSite_le` (`≤ 2T`),
  `sum_cov_whiteSite_last` (`= 3T/2` at the edge site `L-1`), `sum_cov_whiteSite_first`,
  `sum_cov_whiteSite_bulk` (`= 2T` for `1 ≤ i ≤ L-2`).
-/

open Real Finset Matrix MeasureTheory ProbabilityTheory NormedSpace

namespace MellinAveraging.BandWhite

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit

noncomputable section

variable {L : ℕ}

/-! ### Elementary coefficient facts -/

private lemma white_s_sq (L : ℕ) :
    ((L : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = (L : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

private lemma white_s_nonneg (L : ℕ) : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma white_T_nonneg (L : ℕ) : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- `Σ_l (U^W_{jl})² = L^{1/3}`. -/
lemma sum_whiteU_sq (j : Fin L) : ∑ l, whiteU L j l ^ 2 = (L : ℝ) ^ ((1 : ℝ) / 3) := by
  simp only [whiteU, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_sq]
  exact white_s_sq L

/-- `Σ_l (B^W_{jl})² = L^{1/3}/4` for the bonds `j + 1 < L`, and `0` otherwise. -/
lemma sum_whiteB_sq (j : ℕ) :
    ∑ l, whiteB L j l ^ 2 = if j + 1 < L then (L : ℝ) ^ ((1 : ℝ) / 3) / 4 else 0 := by
  rw [Fintype.sum_sum_type]
  simp only [whiteB, Sum.elim_inl, Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, zero_add, ite_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, by omega⟩]
    · simp only [and_self, hj, ite_true]
      rw [div_pow, neg_sq, white_s_sq]
      norm_num
    · intro b _ hb
      rw [ite_eq_right]
      rintro ⟨h1, -⟩
      exact hb (Fin.ext h1)
    · simp
  · exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by tauto)]

/-- `Σ_l (B^W_{jl})² ≤ L^{1/3}/4`. -/
lemma sum_whiteB_sq_le (j : ℕ) :
    ∑ l, whiteB L j l ^ 2 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) / 4 := by
  rw [sum_whiteB_sq]
  split_ifs
  · exact le_rfl
  · have := white_T_nonneg L
    positivity

lemma whiteU_nonpos (j : Fin L) (l : Fin L ⊕ Fin L) : whiteU L j l ≤ 0 := by
  unfold whiteU
  split_ifs
  · exact neg_nonpos.mpr (white_s_nonneg L)
  · exact le_rfl

lemma whiteB_nonpos (j : ℕ) (l : Fin L ⊕ Fin L) : whiteB L j l ≤ 0 := by
  rcases l with i | i
  · exact le_rfl
  · simp only [whiteB, Sum.elim_inr]
    split_ifs
    · have := white_s_nonneg L
      linarith
    · exact le_rfl

/-! ### The noise fields -/

lemma linComb_whiteU (g : Fin L ⊕ Fin L → ℝ) (i : Fin L) :
    linComb (whiteU L) g i = -(L : ℝ) ^ ((1 : ℝ) / 6) * g (Sum.inl i) := by
  simp [linComb, whiteU, ite_mul]

lemma linComb_whiteB_of_lt (g : Fin L ⊕ Fin L → ℝ) {j : ℕ} (hj : j + 1 < L) :
    linComb (whiteB L) g j = -(L : ℝ) ^ ((1 : ℝ) / 6) / 2 * g (Sum.inr ⟨j, by omega⟩) := by
  unfold linComb
  rw [Fintype.sum_sum_type]
  simp only [whiteB, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
    ite_mul]
  rw [Finset.sum_eq_single ⟨j, by omega⟩]
  · simp [hj]
  · intro b _ hb
    rw [ite_eq_right]
    rintro ⟨h1, -⟩
    exact hb (Fin.ext h1)
  · simp

/-! ### The affine change of variables -/

/-- An affine measurable equivalence `t ↦ a + b t` of `ℝ` (`b ≠ 0`). -/
def white_affEquiv (a b : ℝ) (hb : b ≠ 0) : ℝ ≃ᵐ ℝ where
  toFun t := a + b * t
  invFun u := (u - a) / b
  left_inv t := by
    show (a + b * t - a) / b = t
    field_simp
    ring
  right_inv u := by
    show a + b * ((u - a) / b) = u
    field_simp
    ring
  measurable_toFun := (measurable_const_mul b).const_add a
  measurable_invFun := (measurable_id.sub_const a).div_const b

/-- The shifts of the white coordinates: `0` on the sites, `√(j+1)` on the bonds. -/
def white_shift (L : ℕ) : Fin L ⊕ Fin L → ℝ :=
  Sum.elim (fun _ => 0) (fun j => √((j : ℝ) + 1))

/-- The scales of the white coordinates: `1` on the sites, `1/2` on the bonds. -/
def white_scale (L : ℕ) : Fin L ⊕ Fin L → ℝ :=
  Sum.elim (fun _ => 1) (fun _ => 1 / 2)

lemma white_scale_ne_zero (L : ℕ) (s : Fin L ⊕ Fin L) : white_scale L s ≠ 0 := by
  rcases s with i | i <;> simp [white_scale]

/-- The coordinatewise affine map `x_s = shift_s + scale_s g_s`. -/
def white_coordEquiv (L : ℕ) (s : Fin L ⊕ Fin L) : ℝ ≃ᵐ ℝ :=
  white_affEquiv (white_shift L s) (white_scale L s) (white_scale_ne_zero L s)

/-- The affine change of variables `x_{inl i} = g_{inl i}`, `x_{inr j} = √(j+1) + g_{inr j}/2`. -/
def whiteAffEquiv (L : ℕ) : (Fin L ⊕ Fin L → ℝ) ≃ᵐ (Fin L ⊕ Fin L → ℝ) :=
  MeasurableEquiv.piCongrRight (white_coordEquiv L)

lemma whiteAffEquiv_inl (g : Fin L ⊕ Fin L → ℝ) (i : Fin L) :
    whiteAffEquiv L g (Sum.inl i) = g (Sum.inl i) := by
  show white_shift L (Sum.inl i) + white_scale L (Sum.inl i) * g (Sum.inl i) = _
  simp [white_shift, white_scale]

lemma whiteAffEquiv_inr (g : Fin L ⊕ Fin L → ℝ) (j : Fin L) :
    whiteAffEquiv L g (Sum.inr j) = √((j : ℝ) + 1) + g (Sum.inr j) / 2 := by
  show white_shift L (Sum.inr j) + white_scale L (Sum.inr j) * g (Sum.inr j) = _
  simp only [white_shift, white_scale, Sum.elim_inr]
  ring

private lemma white_map_gauss (a b : ℝ) (hb : b ≠ 0) :
    (gaussianReal 0 1).map (white_affEquiv a b hb) =
      gaussianReal a ⟨b ^ 2, sq_nonneg _⟩ := by
  have hfun : ⇑(white_affEquiv a b hb) = (fun t => a + t) ∘ (fun t => b * t) := rfl
  rw [hfun, ← Measure.map_map (measurable_const_add a) (measurable_const_mul b),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · exact mul_one _

/-- **The white law in standard Gaussian coordinates**: the joint law of the I5′ lattice-white
model is the image of the standard Gaussian under `whiteAffEquiv`. -/
lemma jointLaw_white_eq :
    I5Compare.jointLaw (L := L) I5Compare.diagLaw I5Compare.bondLawW =
      (CorrelatedDiag.stdGauss (Fin L ⊕ Fin L)).map (whiteAffEquiv L) := by
  have hfun : ⇑(whiteAffEquiv L) = fun x s => white_coordEquiv L s (x s) := rfl
  rw [CorrelatedDiag.stdGauss, hfun,
    Measure.pi_map_pi (fun s => (white_coordEquiv L s).measurable.aemeasurable)]
  unfold I5Compare.jointLaw
  congr 1
  funext s
  rw [white_coordEquiv, white_map_gauss]
  rcases s with i | j
  · simp only [Sum.elim_inl, I5Compare.diagLaw, white_shift, white_scale]
    exact (congrArg _ (Subtype.ext (by simp))).symm
  · simp only [Sum.elim_inr, I5Compare.bondLawW, white_shift, white_scale]
    exact (congrArg _ (Subtype.ext (by norm_num))).symm

/-! ### The pointwise matrix identity -/

/-- `L^{1/6}(randTri x - 2√L) = -(H₀ + tridiag(U^W g, B^W g))` for `x = whiteAffEquiv L g`. -/
theorem white_smul_randTri (g : Fin L ⊕ Fin L → ℝ) :
    (L : ℝ) ^ ((1 : ℝ) / 6) •
        (I5Compare.randTri (whiteAffEquiv L g) - (2 * √(L : ℝ)) • (1 : Matrix (Fin L) (Fin L) ℝ)) =
      -(paperEdgeOp L + tridiag (linComb (whiteU L) g) (linComb (whiteB L) g)) := by
  rw [tridiag_congr_bond _ (B' := fun j =>
      -(L : ℝ) ^ ((1 : ℝ) / 6) / 2 * I5Compare.extBond (fun i => g (Sum.inr i)) j)
    (fun j hj => by
      rw [linComb_whiteB_of_lt g hj]
      simp [I5Compare.extBond, show j < L by omega])]
  ext i j
  simp only [I5Compare.randTri, paperEdgeOp, tridiag, hopStep, I5Compare.diagOf,
    I5Compare.bondOf, I5Compare.extBond, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.neg_apply, Matrix.one_apply, linComb_whiteU, whiteAffEquiv_inl, whiteAffEquiv_inr,
    paperBond, paperHop, Pi.zero_apply, Fin.is_lt, dite_true, Fin.eta, smul_eq_mul]
  split_ifs <;> ring

/-- Pointwise thermal identity. -/
theorem white_thermProd_apply {n : ℕ} (β : Fin n → ℝ) (g : Fin L ⊕ Fin L → ℝ) :
    I5Compare.thermProd (I5Compare.paperTauL β L) (2 * √(L : ℝ))
        (I5Compare.randTri (whiteAffEquiv L g)) =
      ∏ a, Matrix.trace (NormedSpace.exp ((-(EdgeBounds.paperTau (β a) L)) •
          (paperEdgeOp L + tridiag (linComb (whiteU L) g) (linComb (whiteB L) g)))) := by
  unfold I5Compare.thermProd I5Compare.paperTauL
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [mul_smul, white_smul_randTri, smul_neg, neg_smul]

/-- **The lattice-white thermal expectation in standard Gaussian coordinates**:
`E_W Π_a Tr e^{τ_a L^{1/6}(G - 2√L)} = E_g Π_a Tr e^{-τ_a (H₀ + tridiag(U^W g, B^W g))}`. -/
theorem white_thermProd_eq {L : ℕ} (_hL : 1 ≤ L) {n : ℕ} (β : Fin n → ℝ) :
    ∫ x, I5Compare.thermProd (I5Compare.paperTauL β L) (2 * √(L : ℝ)) (I5Compare.randTri x)
        ∂(I5Compare.jointLaw (L := L) I5Compare.diagLaw I5Compare.bondLawW) =
      ∫ g, ∏ a, Matrix.trace (NormedSpace.exp ((-(EdgeBounds.paperTau (β a) L)) •
          (paperEdgeOp L + tridiag (linComb (whiteU L) g) (linComb (whiteB L) g))))
        ∂CorrelatedDiag.stdGauss (Fin L ⊕ Fin L) := by
  rw [jointLaw_white_eq, integral_map_equiv]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => white_thermProd_apply β g)

/-! ### The site-reduced white coefficients -/

lemma whiteSite_inl (i k : Fin L) :
    whiteSite L i (Sum.inl k) = if k = i then -(L : ℝ) ^ ((1 : ℝ) / 6) else 0 := by
  simp [whiteSite, siteRed, siteReduce, whiteU, whiteB]

lemma whiteSite_inr (i k : Fin L) :
    whiteSite L i (Sum.inr k) =
      (if (k : ℕ) = i ∧ (k : ℕ) + 1 < L then -(L : ℝ) ^ ((1 : ℝ) / 6) / 2 else 0) +
        (if (k : ℕ) + 1 = i then -(L : ℝ) ^ ((1 : ℝ) / 6) / 2 else 0) := by
  have hi := i.isLt
  have hk := k.isLt
  simp only [whiteSite, siteRed, siteReduce, whiteU, whiteB, Sum.elim_inr, reduceCtorEq,
    ite_false, zero_add]
  split_ifs <;> first | omega | ring

lemma whiteSite_nonpos (i : Fin L) (l : Fin L ⊕ Fin L) : whiteSite L i l ≤ 0 := by
  unfold whiteSite siteRed siteReduce
  have h1 := whiteU_nonpos i l
  have h2 := whiteB_nonpos (L := L) (i : ℕ) l
  have h3 := whiteB_nonpos (L := L) ((i : ℕ) - 1) l
  split_ifs <;> linarith

/-- All white covariances are nonnegative (all coefficients are `≤ 0`). -/
lemma cov_whiteSite_nonneg (i j : Fin L) : 0 ≤ CorrelatedDiag.cov (whiteSite L) i j :=
  Finset.sum_nonneg fun l _ =>
    mul_nonneg_of_nonpos_of_nonpos (whiteSite_nonpos i l) (whiteSite_nonpos j l)

private lemma white_covQ_eq_sumSq {N : ℕ} {Λ : Type*} [Fintype Λ] (M : Fin N → Λ → ℝ)
    (ℓ : Fin N → ℝ) : I4.covQ M ℓ = ∑ l, (∑ i, ℓ i * M i l) ^ 2 := by
  unfold I4.covQ CorrelatedDiag.cov
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private lemma white_sum_shift (ℓ : Fin L → ℝ) (c : ℝ) (k : Fin L) :
    ∑ i : Fin L, ℓ i * (if (k : ℕ) + 1 = i then c else 0) =
      if h : (k : ℕ) + 1 < L then ℓ ⟨k + 1, h⟩ * c else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k + 1, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right, mul_zero]
      intro hh
      exact hb (Fin.ext hh.symm)
    · simp
  · exact Finset.sum_eq_zero fun i _ => by
      have := i.isLt
      rw [ite_eq_right (by omega), mul_zero]

private lemma white_wsum_inl (ℓ : Fin L → ℝ) (k : Fin L) :
    ∑ i, ℓ i * whiteSite L i (Sum.inl k) = -(L : ℝ) ^ ((1 : ℝ) / 6) * ℓ k := by
  simp_rw [whiteSite_inl, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

private lemma white_wsum_inr (ℓ : Fin L → ℝ) (k : Fin L) :
    ∑ i, ℓ i * whiteSite L i (Sum.inr k) =
      if h : (k : ℕ) + 1 < L then -(L : ℝ) ^ ((1 : ℝ) / 6) / 2 * (ℓ k + ℓ ⟨k + 1, h⟩) else 0 := by
  simp_rw [whiteSite_inr, mul_add]
  rw [Finset.sum_add_distrib, white_sum_shift]
  by_cases h : (k : ℕ) + 1 < L
  · simp only [h, and_true, Fin.val_inj, dite_eq_left]
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  · simp only [h, and_false, ite_false, mul_zero, Finset.sum_const_zero, dite_eq_right, not_false_eq_true,
      add_zero]

/-- **The white quadratic form**: `ℓᵀ C^W ℓ = T Σ_i ℓ_i² + (T/4) Σ_{j+1<L} (ℓ_j + ℓ_{j+1})²`
(`T = L^{1/3}`). -/
theorem covQ_whiteSite_eq (ℓ : Fin L → ℝ) :
    I4.covQ (whiteSite L) ℓ =
      (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 +
        (L : ℝ) ^ ((1 : ℝ) / 3) / 4 *
          ∑ j : Fin L, (if h : (j : ℕ) + 1 < L then (ℓ j + ℓ ⟨j + 1, h⟩) ^ 2 else 0) := by
  rw [white_covQ_eq_sumSq, Fintype.sum_sum_type]
  simp_rw [white_wsum_inl, white_wsum_inr]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, neg_sq, white_s_sq]
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [mul_pow, div_pow, neg_sq, white_s_sq]
      ring
    · simp

private lemma white_sum_succ_sq_le (ℓ : Fin L → ℝ) :
    ∑ k : Fin L, (if h : (k : ℕ) + 1 < L then ℓ ⟨k + 1, h⟩ ^ 2 else 0) ≤ ∑ i, ℓ i ^ 2 := by
  cases L with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ k : Fin m,
        (if h : ((Fin.castSucc k : Fin (m + 1)) : ℕ) + 1 < m + 1 then
          ℓ ⟨_, h⟩ ^ 2 else 0) = ℓ k.succ ^ 2 := fun k => by
      rw [dite_eq_left (by simp)]
      rfl
    have h2 : (if h : ((Fin.last m : Fin (m + 1)) : ℕ) + 1 < m + 1 then
        ℓ ⟨_, h⟩ ^ 2 else 0) = 0 := by
      rw [dite_eq_right (by simp)]
    rw [Finset.sum_congr rfl fun k _ => h1 k, h2, Fin.sum_univ_succ]
    nlinarith [sq_nonneg (ℓ 0)]

private lemma white_bond_sum_le (ℓ : Fin L → ℝ) :
    ∑ j : Fin L, (if h : (j : ℕ) + 1 < L then (ℓ j + ℓ ⟨j + 1, h⟩) ^ 2 else 0) ≤
      4 * ∑ i, ℓ i ^ 2 := by
  calc ∑ j : Fin L, (if h : (j : ℕ) + 1 < L then (ℓ j + ℓ ⟨j + 1, h⟩) ^ 2 else 0)
      ≤ ∑ j : Fin L, (2 * ℓ j ^ 2 +
          2 * (if h : (j : ℕ) + 1 < L then ℓ ⟨j + 1, h⟩ ^ 2 else 0)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with h
        · nlinarith [sq_nonneg (ℓ j - ℓ ⟨j + 1, h⟩)]
        · nlinarith [sq_nonneg (ℓ j)]
    _ = 2 * ∑ i, ℓ i ^ 2 +
          2 * ∑ j : Fin L, (if h : (j : ℕ) + 1 < L then ℓ ⟨j + 1, h⟩ ^ 2 else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * ∑ i, ℓ i ^ 2 := by
        have := white_sum_succ_sq_le ℓ
        linarith

/-- **The white quadratic form is at most `2T|ℓ|²`.** -/
theorem covQ_whiteSite_le (ℓ : Fin L → ℝ) :
    I4.covQ (whiteSite L) ℓ ≤ 2 * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 := by
  rw [covQ_whiteSite_eq]
  have hT := white_T_nonneg L
  have hb := white_bond_sum_le ℓ
  have := mul_le_mul_of_nonneg_left hb (div_nonneg hT (by norm_num : (0 : ℝ) ≤ 4))
  linarith

/-! ### Row sums of the white covariance -/

private lemma white_colsum_inl (k : Fin L) :
    ∑ j, whiteSite L j (Sum.inl k) = -(L : ℝ) ^ ((1 : ℝ) / 6) := by
  simpa using white_wsum_inl (fun _ => (1 : ℝ)) k

private lemma white_colsum_inr (k : Fin L) :
    ∑ j, whiteSite L j (Sum.inr k) =
      if (k : ℕ) + 1 < L then -(L : ℝ) ^ ((1 : ℝ) / 6) else 0 := by
  have := white_wsum_inr (fun _ => (1 : ℝ)) k
  simp only [one_mul] at this
  rw [this]
  split_ifs <;> ring

private lemma white_rowsum_inr (i : Fin L) :
    ∑ k, whiteSite L i (Sum.inr k) =
      (if (i : ℕ) + 1 < L then -(L : ℝ) ^ ((1 : ℝ) / 6) / 2 else 0) +
        (if 1 ≤ (i : ℕ) then -(L : ℝ) ^ ((1 : ℝ) / 6) / 2 else 0) := by
  simp_rw [whiteSite_inr]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      rintro ⟨h1, -⟩
      exact hb (Fin.ext h1)
    · simp
  · by_cases h : 1 ≤ (i : ℕ)
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · simp only [h, ite_true]
        rw [ite_eq_left (by omega)]
      · intro b _ hb
        rw [ite_eq_right]
        intro hh
        exact hb (Fin.ext (by first | omega | (simp; omega)))
      · simp
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (by omega)]

/-- **Row sums of the white covariance**: `Σ_j C^W_{ij} = T (1 + deg_i / 2)`, where
`deg_i = [i + 1 < L] + [1 ≤ i]` is the number of bonds `(j, j+1)`, `j + 1 < L`, touching `i`. -/
theorem sum_cov_whiteSite (i : Fin L) :
    ∑ j, CorrelatedDiag.cov (whiteSite L) i j =
      (L : ℝ) ^ ((1 : ℝ) / 3) *
        (1 + ((if (i : ℕ) + 1 < L then 1 else 0) + (if 1 ≤ (i : ℕ) then 1 else 0)) / 2) := by
  unfold CorrelatedDiag.cov
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Fintype.sum_sum_type]
  simp_rw [white_colsum_inl, white_colsum_inr]
  have hterm : ∀ k : Fin L,
      whiteSite L i (Sum.inr k) * (if (k : ℕ) + 1 < L then -(L : ℝ) ^ ((1 : ℝ) / 6) else 0) =
        whiteSite L i (Sum.inr k) * -(L : ℝ) ^ ((1 : ℝ) / 6) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < L
    · rw [ite_eq_left hk]
    · have hi := i.isLt
      rw [ite_eq_right hk, whiteSite_inr, ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_mul, ← Finset.sum_mul,
    white_rowsum_inr]
  simp_rw [whiteSite_inl]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  rw [← white_s_sq L]
  split_ifs <;> ring

/-- Row sums are at most `2T`. -/
theorem sum_cov_whiteSite_le (i : Fin L) :
    ∑ j, CorrelatedDiag.cov (whiteSite L) i j ≤ 2 * (L : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [sum_cov_whiteSite]
  have hT := white_T_nonneg L
  split_ifs <;> nlinarith

/-- At the edge site `i = L - 1` (`L ≥ 2`, one bond): the row sum is `3T/2`. -/
theorem sum_cov_whiteSite_last (hL : 2 ≤ L) (i : Fin L) (hi : (i : ℕ) = L - 1) :
    ∑ j, CorrelatedDiag.cov (whiteSite L) i j = 3 * (L : ℝ) ^ ((1 : ℝ) / 3) / 2 := by
  rw [sum_cov_whiteSite, ite_eq_right (by omega), ite_eq_left (by omega)]
  ring

/-- At the site `i = 0` (`L ≥ 2`, one bond): the row sum is `3T/2`. -/
theorem sum_cov_whiteSite_first (hL : 2 ≤ L) (i : Fin L) (hi : (i : ℕ) = 0) :
    ∑ j, CorrelatedDiag.cov (whiteSite L) i j = 3 * (L : ℝ) ^ ((1 : ℝ) / 3) / 2 := by
  rw [sum_cov_whiteSite, ite_eq_left (by omega), ite_eq_right (by omega)]
  ring

/-- In the bulk `1 ≤ i ≤ L - 2` (two bonds): the row sum is `2T`. -/
theorem sum_cov_whiteSite_bulk (i : Fin L) (h1 : 1 ≤ (i : ℕ)) (h2 : (i : ℕ) + 2 ≤ L) :
    ∑ j, CorrelatedDiag.cov (whiteSite L) i j = 2 * (L : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [sum_cov_whiteSite, ite_eq_left (by omega), ite_eq_left h1]
  ring

end

end MellinAveraging.BandWhite

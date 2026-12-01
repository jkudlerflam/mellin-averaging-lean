import Mathlib
import MellinAveraging.I5Compare.BondSite
import MellinAveraging.I4.FKBound

/-!
# Bond noise → site noise: the thermal sandwich (band → white, PROOF.md §1)

For a tridiagonal noise `N = tridiag(U, B)` on the paper's free edge operator `H₀ = paperEdgeOp L`
(`ψᵀH₀ψ = D_h(ψ) + Σ_j W_j ψ_j²`, `h = paperBond L`, `W = paperPot L ≥ 0`):

* **`quadForm_tridiag`** (exact): `ψᵀ N ψ = Σ_j ξ_j ψ_j² - D_B(ψ)`, `ξ_j = U_j + B_j + B_{j-1}`
  (`siteReduce`; `D_B(ψ) = Σ_j B_j (ψ_j - ψ_{j+1})²`, with `ψ_L = 0`).
* **`abs_dirichletForm_le`**: if every bond `j + 1 < L` is relatively small, `|B_j| ≤ η h_j`, or
  deep, `4|B_j| ≤ η min(W_j, W_{j+1})` (`BondOK`), and the (matrix-invisible) Dirichlet bond
  `B_{L-1}` vanishes, then `|D_B(ψ)| ≤ η ψᵀH₀ψ` (from `I5Compare.abs_kinetic_le`).
* **`thermal_sandwich`**: `(1-η)H₀ + diag ξ ≤ H₀ + N ≤ (1+η)H₀ + diag ξ`, trace monotonicity, and
  the rescaling `e^{-t(cH₀ + diag ξ)} = e^{-(ct)(H₀ + diag(ξ/c))}`.
* **`thermal_shift_sandwich`**: a site shift `0 ≤ s_j ≤ a + η W_j` lowers the thermal product by at
  most the rescaling `η` and the factor `e^{-T a}`.
* **`prod_trace_exp_le_crude`**: the crude bound `𝔷 ≤ L^n e^{T(4L^{2/3} + max|U| + 2 max|B|)}`
  (`prod_trace_exp_le_crude'`: without the `4L^{2/3}`, using `H₀ ≥ 0`).
* **`gauss_tail`**: the Gaussian tail `P(|Σ_l M_l g_l| > x) ≤ 2 e^{-x²/(2Σ_l M_l²)}`.
-/

open Matrix NormedSpace Finset MeasureTheory ProbabilityTheory

namespace MellinAveraging.BandWhite

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit

/-- The site reduction of a tridiagonal noise: `ξ_j = U_j + B_j + B_{j-1}` (`B_{-1} = 0`). -/
def siteReduce {L : ℕ} (U : Fin L → ℝ) (B : ℕ → ℝ) (j : Fin L) : ℝ :=
  U j + B j + (if (j : ℕ) = 0 then 0 else B ((j : ℕ) - 1))

/-- The bond condition with parameter `η`: every bond `(j, j+1)` of the chain is relatively small
(`|B_j| ≤ η h_j`) or deep in the confining potential (`4|B_j| ≤ η min(W_j, W_{j+1})`). -/
def BondOK (L : ℕ) (η : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ j (hj : j + 1 < L), |B j| ≤ η * paperBond L j ∨
    4 * |B j| ≤ η * min (paperPot L ⟨j, by omega⟩) (paperPot L ⟨j + 1, hj⟩)

variable {L : ℕ}

/-! ### The bond-to-site identity -/

lemma tridiag_eq_diagonal_add (U : Fin L → ℝ) (B : ℕ → ℝ) :
    tridiag U B = diagonal U + tridiag (0 : Fin L → ℝ) B := by
  ext i j
  simp only [tridiag, Matrix.add_apply, diagonal_apply, Pi.zero_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- The tridiagonal matrix only sees the bonds `j + 1 < L`. -/
lemma tridiag_congr_bond (U : Fin L → ℝ) {B B' : ℕ → ℝ} (h : ∀ j, j + 1 < L → B j = B' j) :
    tridiag U B = tridiag U B' := by
  ext i j
  simp only [tridiag, hopStep]
  split_ifs with h1 h2 h3 <;> first | rfl | exact h _ (by omega)

lemma isHermitian_tridiag (U : Fin L → ℝ) (B : ℕ → ℝ) : (tridiag U B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, tridiag_transpose]

lemma isHermitian_noisyOp (U : Fin L → ℝ) (B : ℕ → ℝ) :
    (paperEdgeOp L + tridiag U B).IsHermitian :=
  (paperEdgeOp_isHermitian L).add (isHermitian_tridiag U B)

/-- **Bond-to-site identity** (exact): `ψᵀ tridiag(U, B) ψ = Σ_j ξ_j ψ_j² - D_B(ψ)`. -/
theorem quadForm_tridiag (U : Fin L → ℝ) (B : ℕ → ℝ) (x : Fin L → ℝ) :
    x ⬝ᵥ (tridiag U B *ᵥ x) = ∑ i, siteReduce U B i * x i ^ 2 - dirichletForm B x := by
  rw [tridiag_eq_diagonal_add, add_mulVec, dotProduct_add]
  have h := quadForm_free (0 : ℝ) B x
  rw [zero_smul, zero_sub, neg_mulVec, dotProduct_neg] at h
  have hd : x ⬝ᵥ (diagonal U *ᵥ x) = ∑ i, U i * x i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd]
  have e : ∑ i, siteReduce U B i * x i ^ 2 = ∑ i, U i * x i ^ 2 -
      ∑ i : Fin L, (0 - B i - (if (i : ℕ) = 0 then 0 else B ((i : ℕ) - 1))) * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold siteReduce
    ring
  rw [e]
  linarith

/-- **Kinetic bound**: under `BondOK` (and `B_{L-1} = 0`), `|D_B(ψ)| ≤ η ψᵀH₀ψ`. -/
theorem abs_dirichletForm_le (hL : 1 ≤ L) {B : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hB : BondOK L η B)
    (hBL : B (L - 1) = 0) (x : Fin L → ℝ) :
    |dirichletForm B x| ≤ η * (x ⬝ᵥ (paperEdgeOp L *ᵥ x)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : 0 < I5Compare.sL L := by unfold I5Compare.sL; positivity
  have hk := I5Compare.abs_kinetic_le (L := L) (β := fun j => B j / I5Compare.sL L) hη ?_ x
  · have e : I5Compare.sL L * dirichletForm (fun j => B j / I5Compare.sL L) x =
        dirichletForm B x := by
      rw [← I5Compare.dirichletForm_smul]
      congr 1
      funext j
      field_simp
    rwa [e] at hk
  · intro j hj
    by_cases hj1 : j + 1 < L
    · rcases hB j hj1 with h | h
      · left
        rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
        unfold paperBond at h
        unfold I5Compare.sL
        linarith
      · right
        have e1 : extZ (paperPot L) j = paperPot L ⟨j, by omega⟩ := by
          simp [extZ, show j < L by omega]
        have e2 : extZ (paperPot L) (j + 1) = paperPot L ⟨j + 1, hj1⟩ := by
          simp [extZ, hj1]
        rw [e1, e2, abs_div, abs_of_pos hs]
        have : 4 * I5Compare.sL L * (|B j| / I5Compare.sL L) = 4 * |B j| := by
          field_simp
        rw [this]
        exact h
    · have hjL : j = L - 1 := by omega
      left
      rw [hjL, hBL, zero_div, abs_zero]
      unfold paperHop
      positivity

/-- **Form sandwich**: `(1-η)H₀ + diag ξ ≤ H₀ + N ≤ (1+η)H₀ + diag ξ`. -/
theorem quadForm_sandwich (hL : 1 ≤ L) (U : Fin L → ℝ) {B : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hB : BondOK L η B) (hBL : B (L - 1) = 0) (x : Fin L → ℝ) :
    x ⬝ᵥ (((1 - η) • paperEdgeOp L + diagonal (siteReduce U B)) *ᵥ x) ≤
        x ⬝ᵥ ((paperEdgeOp L + tridiag U B) *ᵥ x) ∧
      x ⬝ᵥ ((paperEdgeOp L + tridiag U B) *ᵥ x) ≤
        x ⬝ᵥ (((1 + η) • paperEdgeOp L + diagonal (siteReduce U B)) *ᵥ x) := by
  have hk := abs_le.mp (abs_dirichletForm_le hL hη hB hBL x)
  rw [I5Compare.quadForm_add_diagonal, I5Compare.quadForm_add_diagonal, I5Compare.quadForm_smul,
    I5Compare.quadForm_smul, add_mulVec, dotProduct_add, quadForm_tridiag]
  constructor <;> nlinarith [hk.1, hk.2]

/-! ### Traces -/

lemma isHermitian_sandwichOp (c : ℝ) (v : Fin L → ℝ) :
    (c • paperEdgeOp L + diagonal v).IsHermitian :=
  I5Compare.sandwichOp_isHermitian c v

/-- Trace monotonicity for `t ≥ 0`: `M ≤ M'` as forms gives `Tr e^{-tM'} ≤ Tr e^{-tM}`. -/
lemma trace_exp_neg_smul_le {M M' : Matrix (Fin L) (Fin L) ℝ} (hM : M.IsHermitian)
    (hM' : M'.IsHermitian) (h : ∀ x : Fin L → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ (M' *ᵥ x)) {t : ℝ}
    (ht : 0 ≤ t) : trace (exp ((-t) • M')) ≤ trace (exp ((-t) • M)) := by
  have h' := trace_exp_le_of_quadForm (C := 0) (hM'.smul (IsSelfAdjoint.all (-t)))
    (hM.smul (IsSelfAdjoint.all (-t))) fun x => by
      rw [I5Compare.quadForm_smul, I5Compare.quadForm_smul, zero_mul, add_zero]
      have := h x
      nlinarith
  simpa using h'

/-- Rescaling: `-t (c H₀ + diag ξ) = -(c t) (H₀ + diag(ξ/c))`. -/
lemma neg_smul_sandwichOp (H₀ : Matrix (Fin L) (Fin L) ℝ) {c : ℝ} (hc : c ≠ 0)
    (ξ : Fin L → ℝ) (t : ℝ) :
    (-t) • (c • H₀ + diagonal ξ) = (-(c * t)) • (H₀ + diagonal (fun j => ξ j / c)) := by
  rw [smul_add, smul_add, smul_smul]
  congr 1
  · congr 1; ring
  · ext i j
    simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    split_ifs
    · field_simp
    · simp

lemma trace_exp_nonneg' {M : Matrix (Fin L) (Fin L) ℝ} (hM : M.IsHermitian) (t : ℝ) :
    0 ≤ trace (exp (t • M)) :=
  trace_exp_nonneg (hM.smul (IsSelfAdjoint.all t))

/-- The thermal product of the rescaled site operator. -/
lemma prod_trace_exp_sandwichOp {n : ℕ} {c : ℝ} (hc : c ≠ 0) (ξ : Fin L → ℝ) (t : Fin n → ℝ) :
    ∏ a, trace (exp ((-(t a)) • (c • paperEdgeOp L + diagonal ξ))) =
      I4.thermalRe (paperEdgeOp L) (fun a => c * t a) (fun j => ξ j / c) := by
  unfold I4.thermalRe
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [neg_smul_sandwichOp _ hc]

/-- **The thermal sandwich** (PROOF.md §1): under the bond condition, the thermal product of
`H₀ + tridiag(U, B)` lies between the site-noise products at the rescaled temperatures
`(1 ± η) t` and site noise `ξ/(1 ± η)`. (`B (L-1)` does not enter `tridiag U B` but enters
`siteReduce`; it is required to vanish, see `tridiag_congr_bond`.) -/
theorem thermal_sandwich {n : ℕ} (hL : 1 ≤ L) (U : Fin L → ℝ) (B : ℕ → ℝ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hB : BondOK L η B) (hBL : B (L - 1) = 0)
    (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) :
    I4.thermalRe (paperEdgeOp L) (fun a => (1 + η) * t a)
        (fun j => siteReduce U B j / (1 + η)) ≤
      ∏ a, trace (exp ((-(t a)) • (paperEdgeOp L + tridiag U B))) ∧
    ∏ a, trace (exp ((-(t a)) • (paperEdgeOp L + tridiag U B))) ≤
      I4.thermalRe (paperEdgeOp L) (fun a => (1 - η) * t a)
        (fun j => siteReduce U B j / (1 - η)) := by
  rw [← prod_trace_exp_sandwichOp (by linarith), ← prod_trace_exp_sandwichOp (by linarith)]
  have hS := fun x => quadForm_sandwich hL U hη0 hB hBL x
  constructor
  · refine Finset.prod_le_prod₀ (fun a _ => ?_) fun a _ => ?_
    · exact trace_exp_nonneg' (isHermitian_sandwichOp _ _) _
    · exact trace_exp_neg_smul_le (isHermitian_noisyOp U B) (isHermitian_sandwichOp _ _)
        (fun x => (hS x).2) (ht a)
  · refine Finset.prod_le_prod₀ (fun a _ => ?_) fun a _ => ?_
    · exact trace_exp_nonneg' (isHermitian_noisyOp U B) _
    · exact trace_exp_neg_smul_le (isHermitian_sandwichOp _ _) (isHermitian_noisyOp U B)
        (fun x => (hS x).1) (ht a)

/-! ### Deterministic site shifts -/

lemma isHermitian_siteOp (v : Fin L → ℝ) : (paperEdgeOp L + diagonal v).IsHermitian :=
  (paperEdgeOp_isHermitian L).add (I5Compare.isHermitian_diagonal_real v)

lemma dirichletForm_paperBond_nonneg (x : Fin L → ℝ) : 0 ≤ dirichletForm (paperBond L) x := by
  unfold dirichletForm
  refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
  unfold paperBond paperHop
  positivity

/-- `Σ_j W_j ψ_j² ≤ ψᵀH₀ψ`. -/
lemma sum_paperPot_le_quadForm (x : Fin L → ℝ) :
    ∑ i, paperPot L i * x i ^ 2 ≤ x ⬝ᵥ (paperEdgeOp L *ᵥ x) := by
  rw [paperEdgeOp_quadForm]
  linarith [dirichletForm_paperBond_nonneg x]

lemma paperEdgeOp_quadForm_nonneg (x : Fin L → ℝ) : 0 ≤ x ⬝ᵥ (paperEdgeOp L *ᵥ x) :=
  le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (paperPot_nonneg L i) (sq_nonneg _))
    (sum_paperPot_le_quadForm x)

lemma dotProduct_self_eq (x : Fin L → ℝ) : x ⬝ᵥ x = ∑ i, x i ^ 2 := by
  simp [dotProduct, sq]

/-- **Deterministic site shift**: a nonnegative shift `s` with `s_j ≤ a + η W_j` only lowers the
thermal product, and by at most the rescaling `(1+η)` and the factor `e^{-T a}`. -/
theorem thermal_shift_sandwich {n : ℕ} (ξ s : Fin L → ℝ) {a η : ℝ} (hη : 0 ≤ η)
    (hs0 : ∀ j, 0 ≤ s j) (hs : ∀ j, s j ≤ a + η * paperPot L j) (t : Fin n → ℝ)
    (ht : ∀ b, 0 ≤ t b) :
    Real.exp (-(∑ b, t b) * a) * I4.thermalRe (paperEdgeOp L) (fun b => (1 + η) * t b)
        (fun j => ξ j / (1 + η)) ≤ I4.thermalRe (paperEdgeOp L) t (fun j => ξ j + s j) ∧
      I4.thermalRe (paperEdgeOp L) t (fun j => ξ j + s j) ≤ I4.thermalRe (paperEdgeOp L) t ξ := by
  rw [← prod_trace_exp_sandwichOp (c := 1 + η) (by linarith)]
  unfold I4.thermalRe
  constructor
  · have hfac : ∀ b, trace (exp ((-(t b)) • ((1 + η) • paperEdgeOp L + diagonal ξ))) ≤
        Real.exp (t b * a) * trace (exp ((-(t b)) • (paperEdgeOp L +
          diagonal (fun j => ξ j + s j)))) := by
      intro b
      refine trace_exp_le_of_quadForm ((isHermitian_sandwichOp _ _).smul (IsSelfAdjoint.all _))
        ((isHermitian_siteOp _).smul (IsSelfAdjoint.all _)) fun x => ?_
      rw [I5Compare.quadForm_smul, I5Compare.quadForm_smul, I5Compare.quadForm_add_diagonal,
        I5Compare.quadForm_add_diagonal, I5Compare.quadForm_smul, dotProduct_self_eq]
      have hsx : ∑ i, (ξ i + s i) * x i ^ 2 ≤ ∑ i, ξ i * x i ^ 2 + a * ∑ i, x i ^ 2 +
          η * ∑ i, paperPot L i * x i ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have := mul_le_mul_of_nonneg_right (hs i) (sq_nonneg (x i))
        nlinarith
      have hW := sum_paperPot_le_quadForm x
      have htb := ht b
      have h1 : ∑ i, (ξ i + s i) * x i ^ 2 ≤ ∑ i, ξ i * x i ^ 2 + a * ∑ i, x i ^ 2 +
          η * (x ⬝ᵥ (paperEdgeOp L *ᵥ x)) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 htb]
    calc Real.exp (-(∑ b, t b) * a) *
          ∏ b, trace (exp ((-(t b)) • ((1 + η) • paperEdgeOp L + diagonal ξ)))
        ≤ Real.exp (-(∑ b, t b) * a) * ∏ b, (Real.exp (t b * a) *
            trace (exp ((-(t b)) • (paperEdgeOp L + diagonal (fun j => ξ j + s j))))) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun b _ => ?_)
            fun b _ => hfac b) (Real.exp_pos _).le
          exact trace_exp_nonneg' (isHermitian_sandwichOp _ _) _
      _ = ∏ b, trace (exp ((-(t b)) • (paperEdgeOp L + diagonal (fun j => ξ j + s j)))) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add,
            ← Finset.sum_mul, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  · refine Finset.prod_le_prod₀ (fun b _ => ?_) fun b _ => ?_
    · exact trace_exp_nonneg' (isHermitian_siteOp _) _
    · refine trace_exp_neg_smul_le (isHermitian_siteOp _) (isHermitian_siteOp _) (fun x => ?_)
        (ht b)
      rw [I5Compare.quadForm_add_diagonal, I5Compare.quadForm_add_diagonal]
      have : ∑ i, ξ i * x i ^ 2 ≤ ∑ i, (ξ i + s i) * x i ^ 2 :=
        Finset.sum_le_sum fun i _ => by nlinarith [hs0 i, sq_nonneg (x i)]
      linarith

/-! ### The crude bound -/

lemma sum_range_extZ_succ_sq_le (x : Fin L → ℝ) :
    ∑ j ∈ range L, extZ x (j + 1) ^ 2 ≤ ∑ j ∈ range L, extZ x j ^ 2 := by
  rcases L with _ | n
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ', extZ_of_le x (le_refl (n + 1))]
    have : 0 ≤ extZ x 0 ^ 2 := sq_nonneg _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith

/-- `|ψᵀ tridiag(U, B) ψ| ≤ (Ū + 2B̄)|ψ|²`. -/
lemma abs_quadForm_tridiag_le (U : Fin L → ℝ) (B : ℕ → ℝ) {Ubar Bbar : ℝ}
    (hU : ∀ j, |U j| ≤ Ubar) (hB0 : 0 ≤ Bbar) (hB : ∀ j, j + 1 < L → |B j| ≤ Bbar)
    (x : Fin L → ℝ) :
    |x ⬝ᵥ (tridiag U B *ᵥ x)| ≤ (Ubar + 2 * Bbar) * (x ⬝ᵥ x) := by
  rw [tridiag_eq_diagonal_add, add_mulVec, dotProduct_add, tridiag_quadForm, dotProduct_self_eq]
  have hd : x ⬝ᵥ (diagonal U *ᵥ x) = ∑ i, U i * x i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd]
  have h1 : |∑ i, U i * x i ^ 2| ≤ Ubar * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (x i))]
    exact mul_le_mul_of_nonneg_right (hU i) (sq_nonneg _)
  have hxx : ∑ i, x i ^ 2 = ∑ j ∈ range L, extZ x j ^ 2 := by
    rw [← WhiteNoiseLimit.sum_fin_eq_sum_range (fun j => extZ x j ^ 2)]
    simp [extZ_coe]
  have h2 : |2 * ∑ j ∈ range L, B j * extZ x j * extZ x (j + 1)| ≤
      Bbar * ∑ j ∈ range L, (extZ x j ^ 2 + extZ x (j + 1) ^ 2) := by
    rw [abs_mul, abs_two, Finset.mul_sum (s := range L) (a := Bbar)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    rw [Finset.mul_sum (s := range L) (a := (2 : ℝ))]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjL := Finset.mem_range.mp hj
    by_cases hj1 : j + 1 < L
    · rw [abs_mul, abs_mul]
      have hb := hB j hj1
      have h2 : 2 * (|extZ x j| * |extZ x (j + 1)|) ≤ extZ x j ^ 2 + extZ x (j + 1) ^ 2 := by
        nlinarith [sq_nonneg (|extZ x j| - |extZ x (j + 1)|), sq_abs (extZ x j),
          sq_abs (extZ x (j + 1))]
      have := mul_le_mul hb h2 (by positivity) hB0
      nlinarith [abs_nonneg (B j), abs_nonneg (extZ x j), abs_nonneg (extZ x (j + 1))]
    · rw [extZ_of_le x (by omega : L ≤ j + 1)]
      simp only [mul_zero, abs_zero]
      positivity
  have h3 : ∑ j ∈ range L, (extZ x j ^ 2 + extZ x (j + 1) ^ 2) ≤ 2 * ∑ i, x i ^ 2 := by
    rw [Finset.sum_add_distrib, hxx]
    linarith [sum_range_extZ_succ_sq_le x]
  calc |∑ i, U i * x i ^ 2 + 2 * ∑ j ∈ range L, B j * extZ x j * extZ x (j + 1)|
      ≤ |∑ i, U i * x i ^ 2| + |2 * ∑ j ∈ range L, B j * extZ x j * extZ x (j + 1)| :=
        abs_add_le _ _
    _ ≤ Ubar * ∑ i, x i ^ 2 + Bbar * (2 * ∑ i, x i ^ 2) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hB0)
    _ = (Ubar + 2 * Bbar) * ∑ i, x i ^ 2 := by ring

/-- **Crude bound** (sharp form, `H₀ ≥ 0`): `𝔷(H₀ + N; t) ≤ L^n e^{T(Ū + 2B̄)}`. -/
theorem prod_trace_exp_le_crude' {n : ℕ} (U : Fin L → ℝ) (B : ℕ → ℝ) {Ubar Bbar : ℝ}
    (hU : ∀ j, |U j| ≤ Ubar) (hB0 : 0 ≤ Bbar) (hB : ∀ j, j + 1 < L → |B j| ≤ Bbar)
    (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) :
    ∏ a, trace (exp ((-(t a)) • (paperEdgeOp L + tridiag U B))) ≤
      (L : ℝ) ^ n * Real.exp ((∑ a, t a) * (Ubar + 2 * Bbar)) := by
  have hfac : ∀ a, trace (exp ((-(t a)) • (paperEdgeOp L + tridiag U B))) ≤
      (L : ℝ) * Real.exp (t a * (Ubar + 2 * Bbar)) := by
    intro a
    have h := trace_exp_le_of_quadForm (M' := 0) (C := t a * (Ubar + 2 * Bbar))
      ((isHermitian_noisyOp U B).smul (IsSelfAdjoint.all (-(t a))))
      (isHermitian_zero) fun x => by
        rw [I5Compare.quadForm_smul, zero_mulVec, dotProduct_zero, zero_add, add_mulVec,
          dotProduct_add]
        have h0 := paperEdgeOp_quadForm_nonneg x
        have h1 := abs_le.mp (abs_quadForm_tridiag_le U B hU hB0 hB x)
        have hta := ht a
        nlinarith [mul_le_mul_of_nonneg_left h1.1 hta]
    rw [exp_zero, trace_one, Fintype.card_fin] at h
    linarith
  calc ∏ a, trace (exp ((-(t a)) • (paperEdgeOp L + tridiag U B)))
      ≤ ∏ a : Fin n, ((L : ℝ) * Real.exp (t a * (Ubar + 2 * Bbar))) :=
        Finset.prod_le_prod₀ (fun a _ => trace_exp_nonneg' (isHermitian_noisyOp U B) _)
          fun a _ => hfac a
    _ = (L : ℝ) ^ n * Real.exp ((∑ a, t a) * (Ubar + 2 * Bbar)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_mul]

/-- **Crude bound**: `𝔷(H₀ + N; t) ≤ L^n e^{T(4L^{2/3} + Ū + 2B̄)}` for `|U_j| ≤ Ū` and
`|B_j| ≤ B̄` on the bonds `j + 1 < L`. -/
theorem prod_trace_exp_le_crude {n : ℕ} (U : Fin L → ℝ) (B : ℕ → ℝ) {Ubar Bbar : ℝ}
    (hU : ∀ j, |U j| ≤ Ubar) (hB0 : 0 ≤ Bbar) (hB : ∀ j, j + 1 < L → |B j| ≤ Bbar)
    (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) :
    ∏ a, trace (exp ((-(t a)) • (paperEdgeOp L + tridiag U B))) ≤
      (L : ℝ) ^ n * Real.exp ((∑ a, t a) * (4 * (L : ℝ) ^ ((2 : ℝ) / 3) + Ubar + 2 * Bbar)) := by
  refine (prod_trace_exp_le_crude' U B hU hB0 hB t ht).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hT : 0 ≤ ∑ a, t a := Finset.sum_nonneg fun a _ => ht a
  have h4 : 0 ≤ 4 * (L : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  nlinarith

/-! ### Gaussian tails -/

/-- One-sided Gaussian tail (Chernoff): `P(Σ_l v_l g_l ≥ x) ≤ e^{-x²/(2Σ v²)}`. -/
lemma gauss_tail_one {Λ : Type*} [Fintype Λ] (v : Λ → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hv : 0 < ∑ l, v l ^ 2) :
    (CorrelatedDiag.stdGauss Λ).real {g | x ≤ ∑ l, v l * g l} ≤
      Real.exp (-x ^ 2 / (2 * ∑ l, v l ^ 2)) := by
  set σ2 := ∑ l, v l ^ 2 with hσ2
  set lam := x / σ2 with hlam
  have hlam0 : 0 ≤ lam := div_nonneg hx hv.le
  have hint : Integrable (fun g : Λ → ℝ => Real.exp (lam * ∑ l, v l * g l))
      (CorrelatedDiag.stdGauss Λ) := by
    refine (I4.integrable_exp_sum_abs (Λ := Λ) fun l => |lam * v l|).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_assoc]
    calc lam * v l * g l ≤ |lam * v l * g l| := le_abs_self _
      _ = |lam * v l| * |g l| := abs_mul _ _
  have h := measure_ge_le_exp_mul_mgf (μ := CorrelatedDiag.stdGauss Λ)
    (X := fun g => ∑ l, v l * g l) x hlam0 hint
  have hmgf : mgf (fun g => ∑ l, v l * g l) (CorrelatedDiag.stdGauss Λ) lam =
      Real.exp (lam ^ 2 * σ2 / 2) := by
    unfold mgf
    have e : ∀ g : Λ → ℝ, lam * ∑ l, v l * g l = ∑ l, (lam * v l) * g l := fun g => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [e]
    rw [integral_exp_linear]
    congr 1
    rw [hσ2, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hmgf, ← Real.exp_add] at h
  refine h.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
  rw [hlam]
  field_simp
  ring

/-- **Gaussian tail**: `P(|Σ_l M_l g_l| > x) ≤ 2 e^{-x²/(2Σ_l M_l²)}` (`x ≥ 0`). -/
theorem gauss_tail {Λ : Type*} [Fintype Λ] (M : Λ → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    CorrelatedDiag.stdGauss Λ {g | x < |∑ l, M l * g l|} ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * ∑ l, M l ^ 2))) := by
  set μ := CorrelatedDiag.stdGauss Λ
  by_cases hσ : ∑ l, M l ^ 2 = 0
  · rw [hσ, mul_zero, div_zero, Real.exp_zero, mul_one]
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hσ' : 0 < ∑ l, M l ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun l _ => sq_nonneg _) (Ne.symm hσ)
  have hsub : {g : Λ → ℝ | x < |∑ l, M l * g l|} ⊆
      {g | x ≤ ∑ l, M l * g l} ∪ {g | x ≤ ∑ l, (-M l) * g l} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg
    rcases lt_abs.mp hg with h | h
    · exact Or.inl (le_of_lt h)
    · right
      simp only [Set.mem_ofPred_eq, neg_mul, Finset.sum_neg_distrib]
      exact le_of_lt h
  have hneg : ∑ l, (-M l) ^ 2 = ∑ l, M l ^ 2 := by simp
  have h1 := gauss_tail_one M hx hσ'
  have h2 := gauss_tail_one (fun l => -M l) hx (by rw [hneg]; exact hσ')
  rw [hneg] at h2
  calc μ {g | x < |∑ l, M l * g l|}
      ≤ μ ({g | x ≤ ∑ l, M l * g l} ∪ {g | x ≤ ∑ l, (-M l) * g l}) := measure_mono hsub
    _ ≤ μ {g | x ≤ ∑ l, M l * g l} + μ {g | x ≤ ∑ l, (-M l) * g l} := measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {g | x ≤ ∑ l, M l * g l}) +
          ENNReal.ofReal (μ.real {g | x ≤ ∑ l, (-M l) * g l}) := by
        rw [measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * ∑ l, M l ^ 2))) +
          ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * ∑ l, M l ^ 2))) :=
        add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * ∑ l, M l ^ 2))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

end MellinAveraging.BandWhite

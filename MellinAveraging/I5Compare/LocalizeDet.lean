import MellinAveraging.I5Compare.CompareDefs
import MellinAveraging.I5Compare.ChiFacts
import MellinAveraging.WhiteNoiseLimit.EnergyBound

/-!
# Localization of the thermal product: the deterministic part (PROOF_I5prime.md §7, step 2)

For a symmetric tridiagonal `G` (`IsTri`), `A = τ(G - c)`:

* **light cone** (`pow_apply_eq_of_agree`): two tridiagonal matrices that agree on the window
  `[x-k, x+k]²` have the same `(A^m)_{yx}` for `m ≤ k`; with `|(A^m)_{yx}| ≤ N^m` (`N` a bound of
  the row sums of `|A|`) this gives `|(e^A)_{xx} - (e^B)_{xx}| ≤ 2^{-k} e^{2N}`
  (`abs_exp_apply_sub_le`);
* **spectral bound** (`trace_exp_shift_le`): `Tr e^{τ(M-c)} ≤ L e^{τ(μ-c)}` if the row sums of `|M|`
  are `≤ μ` (Gershgorin + `trace_exp_le_of_quadForm`); the diagonal of `e^A` is nonnegative;
* **localization** (`abs_trace_exp_sub_edgeComp_le`): with `R = [0, r)`, `r ≥ x₀ + 2k`,
  `|Tr e^A - Tr e^{A_E}| ≤ 2L·2^{-k}e^{2τ(ν+|c|)} + 2L e^{τ(μ_R - c)}`;
* **loops** (`deepErr_le`): the product over the loops.
-/

open Finset Matrix NormedSpace

noncomputable section

namespace MellinAveraging.I5Compare

variable {L : ℕ}

/-! ### Tridiagonal matrices and the light cone -/

/-- `A` is tridiagonal: `A i j = 0` unless `|i - j| ≤ 1`. -/
def IsTri (A : Matrix (Fin L) (Fin L) ℝ) : Prop :=
  ∀ i j : Fin L, ¬((i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1) → A i j = 0

/-- Row sums of `|A|`. -/
def rowAbs (A : Matrix (Fin L) (Fin L) ℝ) (i : Fin L) : ℝ := ∑ j, |A i j|

lemma rowAbs_nonneg (A : Matrix (Fin L) (Fin L) ℝ) (i : Fin L) : 0 ≤ rowAbs A i :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma IsTri.pow_apply_eq_zero {A : Matrix (Fin L) (Fin L) ℝ} (hA : IsTri A) :
    ∀ (m : ℕ) (y x : Fin L), ¬((y : ℕ) ≤ x + m ∧ (x : ℕ) ≤ y + m) → (A ^ m) y x = 0
  | 0, y, x, h => by
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl
    omega
  | m + 1, y, x, h => by
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : (z : ℕ) ≤ x + m ∧ (x : ℕ) ≤ z + m
    · rw [hA y z (by omega), zero_mul]
    · rw [IsTri.pow_apply_eq_zero hA m z x hz, mul_zero]

/-- **Light cone.** -/
lemma pow_apply_eq_of_agree {A B : Matrix (Fin L) (Fin L) ℝ} (hA : IsTri A) (hB : IsTri B)
    (x : Fin L) (k : ℕ)
    (hAB : ∀ y z : Fin L, (x : ℕ) ≤ y + k → (y : ℕ) ≤ x + k → (x : ℕ) ≤ z + k →
      (z : ℕ) ≤ x + k → A y z = B y z) :
    ∀ m, m ≤ k → ∀ y : Fin L, (A ^ m) y x = (B ^ m) y x
  | 0, _, y => by simp
  | m + 1, hm, y => by
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [pow_apply_eq_of_agree hA hB x k hAB m (by omega) z]
    by_cases hz : (z : ℕ) ≤ x + m ∧ (x : ℕ) ≤ z + m
    · by_cases hyz : (y : ℕ) ≤ z + 1 ∧ (z : ℕ) ≤ y + 1
      · rw [hAB y z (by omega) (by omega) (by omega) (by omega)]
      · rw [hA y z hyz, hB y z hyz]
    · rw [hB.pow_apply_eq_zero m z x hz, mul_zero, mul_zero]

lemma abs_pow_apply_le_of_rowAbs {A : Matrix (Fin L) (Fin L) ℝ} {N : ℝ} (hN0 : 0 ≤ N)
    (hN : ∀ i, rowAbs A i ≤ N) : ∀ (m : ℕ) (y x : Fin L), |(A ^ m) y x| ≤ N ^ m
  | 0, y, x => by
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | m + 1, y, x => by
    rw [pow_succ', Matrix.mul_apply, pow_succ']
    calc |∑ z, A y z * (A ^ m) z x| ≤ ∑ z, |A y z| * N ^ m := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_pow_apply_le_of_rowAbs hN0 hN m z x)
            (abs_nonneg _)
      _ = rowAbs A y * N ^ m := by rw [rowAbs, Finset.sum_mul]
      _ ≤ N * N ^ m := mul_le_mul_of_nonneg_right (hN y) (by positivity)

/-- **Diagonal entries of the exponentials of two tridiagonal matrices agreeing on the window
`[x-k, x+k]²`**: `|(e^A)_{xx} - (e^B)_{xx}| ≤ 2^{-k} e^{2N}`. -/
theorem abs_exp_apply_sub_le {A B : Matrix (Fin L) (Fin L) ℝ} (hA : IsTri A) (hB : IsTri B)
    {N : ℝ} (hN0 : 0 ≤ N) (hNA : ∀ i, rowAbs A i ≤ N) (hNB : ∀ i, rowAbs B i ≤ N)
    (x : Fin L) (k : ℕ)
    (hAB : ∀ y z : Fin L, (x : ℕ) ≤ y + k → (y : ℕ) ≤ x + k → (x : ℕ) ≤ z + k →
      (z : ℕ) ≤ x + k → A y z = B y z) :
    |exp A x x - exp B x x| ≤ (1 / 2) ^ k * Real.exp (2 * N) := by
  have hs := (WhiteNoiseLimit.hasSum_exp_apply_real A x x).sub
    (WhiteNoiseLimit.hasSum_exp_apply_real B x x)
  have hg : HasSum (fun m : ℕ => (1 / 2 : ℝ) ^ k * ((2 * N) ^ m / m.factorial))
      ((1 / 2) ^ k * Real.exp (2 * N)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (2 * N)).mul_left _
  refine hs.norm_le_of_bounded hg fun m => ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_inv, Nat.abs_cast]
  by_cases hm : m ≤ k
  · rw [pow_apply_eq_of_agree hA hB x k hAB m hm x, sub_self, abs_zero, mul_zero]
    positivity
  · have h1 : |(A ^ m) x x - (B ^ m) x x| ≤ 2 * N ^ m := by
      linarith [abs_pow_apply_le_of_rowAbs hN0 hNA m x x,
        abs_pow_apply_le_of_rowAbs hN0 hNB m x x, abs_sub ((A ^ m) x x) ((B ^ m) x x)]
    have h2 : 2 * N ^ m ≤ (1 / 2) ^ k * (2 * N) ^ m := by
      have h3 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : (1 / 2 : ℝ) ^ k * 2 ^ (k + 1) = 2 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      have h5 : 0 ≤ N ^ m := by positivity
      have h6 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      calc 2 * N ^ m = (1 / 2) ^ k * 2 ^ (k + 1) * N ^ m := by rw [h4]
        _ ≤ (1 / 2) ^ k * 2 ^ m * N ^ m := by gcongr
        _ = (1 / 2) ^ k * (2 * N) ^ m := by rw [mul_pow]; ring
    have hf : (0 : ℝ) < m.factorial := by positivity
    calc (m.factorial : ℝ)⁻¹ * |(A ^ m) x x - (B ^ m) x x|
        ≤ (m.factorial : ℝ)⁻¹ * ((1 / 2) ^ k * (2 * N) ^ m) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = (1 / 2) ^ k * ((2 * N) ^ m / m.factorial) := by ring

/-! ### Spectral facts -/

/-- The diagonal of `e^A` is nonnegative for symmetric `A` (`e^A = (e^{A/2})ᵀ e^{A/2}`). -/
lemma exp_apply_self_nonneg {A : Matrix (Fin L) (Fin L) ℝ} (hA : Aᵀ = A) (x : Fin L) :
    0 ≤ exp A x x := by
  have h2 : A = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • A := by rw [← add_smul]; norm_num
  rw [h2, Matrix.exp_add_of_commute _ _ (Commute.refl _), Matrix.mul_apply]
  have hE : (exp ((1 / 2 : ℝ) • A))ᵀ = exp ((1 / 2 : ℝ) • A) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hA]
  refine Finset.sum_nonneg fun y _ => ?_
  have : exp ((1 / 2 : ℝ) • A) x y = exp ((1 / 2 : ℝ) • A) y x := by
    conv_lhs => rw [← hE]
    rfl
  rw [this]
  exact mul_self_nonneg _

/-- **Gershgorin bound for the quadratic form** of a symmetric matrix. -/
lemma dotProduct_mulVec_le_rowAbs {M : Matrix (Fin L) (Fin L) ℝ} (hM : Mᵀ = M) {μ : ℝ}
    (hμ : ∀ i, rowAbs M i ≤ μ) (v : Fin L → ℝ) : v ⬝ᵥ (M *ᵥ v) ≤ μ * (v ⬝ᵥ v) := by
  have hsym : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun hM i) j
  have key : ∀ i j, v i * (M i j * v j) ≤ |M i j| * v i ^ 2 / 2 + |M j i| * v j ^ 2 / 2 := by
    intro i j
    rw [hsym i j]
    have h1 : v i * (M i j * v j) ≤ |M i j| * (|v i| * |v j|) := by
      calc _ ≤ |v i * (M i j * v j)| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_mul]; ring
    have h2 : 2 * (|v i| * |v j|) ≤ v i ^ 2 + v j ^ 2 := by
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    nlinarith [abs_nonneg (M i j)]
  have hsum : v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, v i * (M i j * v j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  have hswap : ∑ i, ∑ j, |M j i| * v j ^ 2 / 2 = ∑ i, ∑ j, |M i j| * v i ^ 2 / 2 :=
    Finset.sum_comm
  rw [hsum]
  calc ∑ i, ∑ j, v i * (M i j * v j)
      ≤ ∑ i, ∑ j, (|M i j| * v i ^ 2 / 2 + |M j i| * v j ^ 2 / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = ∑ i, rowAbs M i * v i ^ 2 := by
        simp only [Finset.sum_add_distrib]
        rw [hswap]
        simp only [rowAbs, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ∑ i, μ * v i ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _)
    _ = μ * (v ⬝ᵥ v) := by simp only [dotProduct, Finset.mul_sum, sq]

lemma isHermitian_of_transpose {M : Matrix (Fin L) (Fin L) ℝ} (hM : Mᵀ = M) : M.IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, hM]

lemma transpose_shift {M : Matrix (Fin L) (Fin L) ℝ} (hM : Mᵀ = M) (τ c : ℝ) :
    (τ • (M - c • (1 : Matrix (Fin L) (Fin L) ℝ)))ᵀ = τ • (M - c • 1) := by
  rw [transpose_smul, transpose_sub, transpose_smul, transpose_one, hM]

/-- `Tr e^{τ(M - c)} ≤ L e^{τ(μ - c)}` if the row sums of `|M|` are `≤ μ`. -/
lemma trace_exp_shift_le {M : Matrix (Fin L) (Fin L) ℝ} (hM : Mᵀ = M) {μ : ℝ}
    (hμ : ∀ i, rowAbs M i ≤ μ) {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) :
    trace (exp (τ • (M - c • (1 : Matrix (Fin L) (Fin L) ℝ)))) ≤ L * Real.exp (τ * (μ - c)) := by
  rw [trace_exp_shift]
  have hH : (τ • M).IsHermitian := isHermitian_of_transpose (by rw [transpose_smul, hM])
  have h := WhiteNoiseLimit.trace_exp_le_of_quadForm hH isHermitian_zero (C := τ * μ)
    fun v => by
      rw [zero_mulVec, dotProduct_zero, zero_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
      calc τ * (v ⬝ᵥ M *ᵥ v) ≤ τ * (μ * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left (dotProduct_mulVec_le_rowAbs hM hμ v) hτ
        _ = τ * μ * (v ⬝ᵥ v) := by ring
  rw [NormedSpace.exp_zero, trace_one, Fintype.card_fin] at h
  calc Real.exp (-(τ * c)) * trace (exp (τ • M))
      ≤ Real.exp (-(τ * c)) * (Real.exp (τ * μ) * L) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = L * Real.exp (τ * (μ - c)) := by
        rw [mul_sub, sub_eq_add_neg, Real.exp_add]; ring

lemma trace_exp_shift_nonneg {M : Matrix (Fin L) (Fin L) ℝ} (hM : Mᵀ = M) (τ c : ℝ) :
    0 ≤ trace (exp (τ • (M - c • (1 : Matrix (Fin L) (Fin L) ℝ)))) :=
  Finset.sum_nonneg fun x _ => exp_apply_self_nonneg (transpose_shift hM τ c) x

/-! ### Compressions and shifts -/

/-- Compression of `G` to the sites satisfying `p`. -/
def cmp (p : Fin L → Prop) [DecidablePred p] (G : Matrix (Fin L) (Fin L) ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j => if p i ∧ p j then G i j else 0

section Cmp

variable (p : Fin L → Prop) [DecidablePred p]

lemma cmp_apply_of (G : Matrix (Fin L) (Fin L) ℝ) {i j : Fin L} (hi : p i) (hj : p j) :
    cmp p G i j = G i j := by
  simp [cmp, hi, hj]

lemma cmp_transpose {G : Matrix (Fin L) (Fin L) ℝ} (hG : Gᵀ = G) : (cmp p G)ᵀ = cmp p G := by
  ext i j
  have h : G j i = G i j := congrFun (congrFun hG i) j
  simp only [transpose_apply, cmp, of_apply, h]
  by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj]

lemma IsTri.cmp {G : Matrix (Fin L) (Fin L) ℝ} (hG : IsTri G) : IsTri (cmp p G) :=
  fun i j h => by simp only [I5Compare.cmp, of_apply, hG i j h, ite_self]

lemma rowAbs_cmp_le (G : Matrix (Fin L) (Fin L) ℝ) (i : Fin L) :
    rowAbs (cmp p G) i ≤ rowAbs G i :=
  Finset.sum_le_sum fun j _ => by
    simp only [cmp, of_apply]
    split_ifs <;> simp

lemma rowAbs_cmp_of_not (G : Matrix (Fin L) (Fin L) ℝ) {i : Fin L} (hi : ¬p i) :
    rowAbs (cmp p G) i = 0 :=
  Finset.sum_eq_zero fun j _ => by simp [cmp, hi]

end Cmp

lemma edgeComp_eq_cmp (G : Matrix (Fin L) (Fin L) ℝ) :
    edgeComp G = cmp (fun i : Fin L => edgeCut L ≤ (i : ℕ)) G := by
  ext i j
  simp only [edgeComp, edgeInd, cmp, of_apply]
  split_ifs <;> simp_all

lemma IsTri.shift {M : Matrix (Fin L) (Fin L) ℝ} (hM : IsTri M) (τ c : ℝ) :
    IsTri (τ • (M - c • (1 : Matrix (Fin L) (Fin L) ℝ))) := fun i j h => by
  have hij : i ≠ j := by rintro rfl; omega
  simp [hM i j h, Matrix.one_apply_ne hij]

lemma shift_apply (M : Matrix (Fin L) (Fin L) ℝ) (τ c : ℝ) (i j : Fin L) :
    (τ • (M - c • (1 : Matrix (Fin L) (Fin L) ℝ))) i j =
      τ * (M i j - c * (1 : Matrix (Fin L) (Fin L) ℝ) i j) := by
  simp

lemma rowAbs_shift_le (M : Matrix (Fin L) (Fin L) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) (i : Fin L) :
    rowAbs (τ • (M - c • (1 : Matrix (Fin L) (Fin L) ℝ))) i ≤ τ * (rowAbs M i + |c|) := by
  unfold rowAbs
  have hone : ∑ j, (1 : Matrix (Fin L) (Fin L) ℝ) i j = 1 := by
    simp [Matrix.one_apply]
  calc ∑ j, |(τ • (M - c • (1 : Matrix (Fin L) (Fin L) ℝ))) i j|
      ≤ ∑ j, τ * (|M i j| + |c| * (1 : Matrix (Fin L) (Fin L) ℝ) i j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [shift_apply, abs_mul, abs_of_nonneg hτ]
        refine mul_le_mul_of_nonneg_left ?_ hτ
        rw [Matrix.one_apply]
        split_ifs
        · simpa using abs_sub (M i j) c
        · simp
    _ = τ * (∑ j, |M i j| + |c|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hone, mul_one]

/-! ### Localization of one trace -/

/-- **Localization of `Tr e^{τ(G-c)}`**: with `x₀ = edgeCut L`, `R = [0, r)`, `r ≥ x₀ + 2k`,
`ν ≥` all row sums of `|G|`, `μ ≥` the row sums on `R`:
`|Tr e^{τ(G-c)} - Tr e^{τ(PGP-c)}| ≤ 2L·2^{-k} e^{2τ(ν+|c|)} + 2L e^{τ(μ-c)}`. -/
theorem abs_trace_exp_sub_edgeComp_le {G : Matrix (Fin L) (Fin L) ℝ} (hGs : Gᵀ = G)
    (hGt : IsTri G) {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) {ν μ : ℝ} (hν0 : 0 ≤ ν)
    (hν : ∀ i, rowAbs G i ≤ ν) (k r : ℕ) (hr : edgeCut L + 2 * k ≤ r) (hμ0 : 0 ≤ μ)
    (hμ : ∀ i : Fin L, (i : ℕ) < r → rowAbs G i ≤ μ) :
    |trace (exp (τ • (G - c • (1 : Matrix (Fin L) (Fin L) ℝ)))) -
        trace (exp (τ • (edgeComp G - c • (1 : Matrix (Fin L) (Fin L) ℝ))))| ≤
      2 * L * ((1 / 2) ^ k * Real.exp (2 * (τ * (ν + |c|)))) +
        2 * L * Real.exp (τ * (μ - c)) := by
  classical
  set E : Fin L → Prop := fun i => edgeCut L ≤ (i : ℕ) with hEdef
  set R : Fin L → Prop := fun i => (i : ℕ) < r with hRdef
  rw [edgeComp_eq_cmp]
  set N := τ * (ν + |c|) with hNdef
  set ε := (1 / 2 : ℝ) ^ k * Real.exp (2 * N) with hεdef
  have hN0 : 0 ≤ N := by positivity
  have hε0 : 0 ≤ ε := by positivity
  set one := (1 : Matrix (Fin L) (Fin L) ℝ)
  -- row bounds of the shifted matrices
  have hrow : ∀ M : Matrix (Fin L) (Fin L) ℝ, (∀ i, rowAbs M i ≤ ν) →
      ∀ i, rowAbs (τ • (M - c • one)) i ≤ N := fun M hM i =>
    (rowAbs_shift_le M hτ c i).trans (mul_le_mul_of_nonneg_left (by linarith [hM i]) hτ)
  have hνE : ∀ i, rowAbs (cmp E G) i ≤ ν := fun i => (rowAbs_cmp_le E G i).trans (hν i)
  have hνR : ∀ i, rowAbs (cmp R G) i ≤ ν := fun i => (rowAbs_cmp_le R G i).trans (hν i)
  have hνER : ∀ i, rowAbs (cmp R (cmp E G)) i ≤ ν :=
    fun i => (rowAbs_cmp_le R _ i).trans (hνE i)
  have hμR : ∀ i, rowAbs (cmp R G) i ≤ μ := fun i => by
    by_cases hi : R i
    · exact (rowAbs_cmp_le R G i).trans (hμ i hi)
    · rw [rowAbs_cmp_of_not R G hi]; exact hμ0
  have hμER : ∀ i, rowAbs (cmp R (cmp E G)) i ≤ μ := fun i => by
    by_cases hi : R i
    · exact (rowAbs_cmp_le R _ i).trans ((rowAbs_cmp_le E G i).trans (hμ i hi))
    · rw [rowAbs_cmp_of_not R _ hi]; exact hμ0
  have hsE : (cmp E G)ᵀ = cmp E G := cmp_transpose E hGs
  have hsR : (cmp R G)ᵀ = cmp R G := cmp_transpose R hGs
  have hsER : (cmp R (cmp E G))ᵀ = cmp R (cmp E G) := cmp_transpose R hsE
  have htE : IsTri (cmp E G) := hGt.cmp E
  have htR : IsTri (cmp R G) := hGt.cmp R
  have htER : IsTri (cmp R (cmp E G)) := htE.cmp R
  -- pointwise bound on the diagonal
  have hpt : ∀ x : Fin L, |exp (τ • (G - c • one)) x x - exp (τ • (cmp E G - c • one)) x x| ≤
      2 * ε + exp (τ • (cmp R G - c • one)) x x +
        exp (τ • (cmp R (cmp E G) - c • one)) x x := by
    intro x
    have h1 := exp_apply_self_nonneg (transpose_shift hsR τ c) x
    have h2 := exp_apply_self_nonneg (transpose_shift hsER τ c) x
    by_cases hx : edgeCut L + k ≤ (x : ℕ)
    · have := abs_exp_apply_sub_le (hGt.shift τ c) (htE.shift τ c) hN0 (hrow G hν)
        (hrow _ hνE) x k fun y z h1 h2 h3 h4 => by
          rw [shift_apply, shift_apply, cmp_apply_of E G (by simp only [E]; omega)
            (by simp only [E]; omega)]
      linarith
    · have hA := abs_exp_apply_sub_le (hGt.shift τ c) (htR.shift τ c) hN0 (hrow G hν)
        (hrow _ hνR) x k fun y z h1 h2 h3 h4 => by
          rw [shift_apply, shift_apply, cmp_apply_of R G (by simp only [R]; omega)
            (by simp only [R]; omega)]
      have hB := abs_exp_apply_sub_le (htE.shift τ c) (htER.shift τ c) hN0 (hrow _ hνE)
        (hrow _ hνER) x k fun y z h1 h2 h3 h4 => by
          rw [shift_apply, shift_apply, cmp_apply_of R (cmp E G) (by simp only [R]; omega)
            (by simp only [R]; omega)]
      rw [abs_le] at hA hB ⊢
      constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
  have hTR := trace_exp_shift_le hsR hμR hτ c
  have hTER := trace_exp_shift_le hsER hμER hτ c
  calc |trace (exp (τ • (G - c • one))) - trace (exp (τ • (cmp E G - c • one)))|
      = |∑ x, (exp (τ • (G - c • one)) x x - exp (τ • (cmp E G - c • one)) x x)| := by
        rw [trace, trace, ← Finset.sum_sub_distrib]; rfl
    _ ≤ ∑ x, |exp (τ • (G - c • one)) x x - exp (τ • (cmp E G - c • one)) x x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (2 * ε + exp (τ • (cmp R G - c • one)) x x +
          exp (τ • (cmp R (cmp E G) - c • one)) x x) := Finset.sum_le_sum fun x _ => hpt x
    _ = 2 * L * ε + trace (exp (τ • (cmp R G - c • one))) +
          trace (exp (τ • (cmp R (cmp E G) - c • one))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        simp only [trace, diag_apply]
        ring
    _ ≤ 2 * L * ε + L * Real.exp (τ * (μ - c)) + L * Real.exp (τ * (μ - c)) := by
        linarith
    _ = 2 * L * ε + 2 * L * Real.exp (τ * (μ - c)) := by ring

/-! ### The product over the loops -/

lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (Z Z' K : ι → ℝ)
    (hZ : ∀ a ∈ s, |Z a| ≤ K a) (hZ' : ∀ a ∈ s, |Z' a| ≤ K a) (hK : ∀ a ∈ s, 1 ≤ K a) :
    |∏ a ∈ s, Z a - ∏ a ∈ s, Z' a| ≤ (∑ a ∈ s, |Z a - Z' a|) * ∏ a ∈ s, K a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.prod_insert ha]
    have ih' := ih (fun b hb => hZ b (Finset.mem_insert_of_mem hb))
      (fun b hb => hZ' b (Finset.mem_insert_of_mem hb))
      (fun b hb => hK b (Finset.mem_insert_of_mem hb))
    have hP : |∏ b ∈ s, Z b| ≤ ∏ b ∈ s, K b := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun b _ => abs_nonneg _)
        fun b hb => hZ b (Finset.mem_insert_of_mem hb)
    have hKs : 0 ≤ ∏ b ∈ s, K b :=
      Finset.prod_nonneg fun b hb => by linarith [hK b (Finset.mem_insert_of_mem hb)]
    have hKa := hK a (Finset.mem_insert_self a s)
    have hZa' := hZ' a (Finset.mem_insert_self a s)
    have hS : 0 ≤ ∑ b ∈ s, |Z b - Z' b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have e : Z a * ∏ b ∈ s, Z b - Z' a * ∏ b ∈ s, Z' b =
        (Z a - Z' a) * ∏ b ∈ s, Z b + Z' a * (∏ b ∈ s, Z b - ∏ b ∈ s, Z' b) := by ring
    rw [e]
    have hP' : |∏ b ∈ s, Z b| ≤ K a * ∏ b ∈ s, K b := by nlinarith
    calc |(Z a - Z' a) * ∏ b ∈ s, Z b + Z' a * (∏ b ∈ s, Z b - ∏ b ∈ s, Z' b)|
        ≤ |Z a - Z' a| * |∏ b ∈ s, Z b| + |Z' a| * |∏ b ∈ s, Z b - ∏ b ∈ s, Z' b| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |Z a - Z' a| * (K a * ∏ b ∈ s, K b) +
            K a * ((∑ b ∈ s, |Z b - Z' b|) * ∏ b ∈ s, K b) := by
          gcongr
      _ = (|Z a - Z' a| + ∑ b ∈ s, |Z b - Z' b|) * (K a * ∏ b ∈ s, K b) := by ring

/-- **Deterministic localization of the thermal product.** -/
theorem deepErr_le {n : ℕ} {G : Matrix (Fin L) (Fin L) ℝ} (hGs : Gᵀ = G) (hGt : IsTri G)
    {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) {ν μ : ℝ} (hν0 : 0 ≤ ν)
    (hν : ∀ i, rowAbs G i ≤ ν) (k r : ℕ) (hr : edgeCut L + 2 * k ≤ r) (hμ0 : 0 ≤ μ)
    (hμ : ∀ i : Fin L, (i : ℕ) < r → rowAbs G i ≤ μ) :
    deepErr τ c G ≤ (∑ a, (2 * L * ((1 / 2) ^ k * Real.exp (2 * (τ a * (ν + |c|)))) +
        2 * L * Real.exp (τ a * (μ - c)))) * ∏ a, max 1 (L * Real.exp (τ a * (ν - c))) := by
  classical
  unfold deepErr thermProd
  have hsE : (edgeComp G)ᵀ = edgeComp G := by rw [edgeComp_eq_cmp]; exact cmp_transpose _ hGs
  have hνE : ∀ i, rowAbs (edgeComp G) i ≤ ν := fun i => by
    rw [edgeComp_eq_cmp]; exact (rowAbs_cmp_le _ G i).trans (hν i)
  refine (abs_prod_sub_prod_le Finset.univ _ _ (fun a => max 1 (L * Real.exp (τ a * (ν - c))))
    (fun a _ => ?_) (fun a _ => ?_) (fun a _ => le_max_left _ _)).trans ?_
  · rw [abs_of_nonneg (trace_exp_shift_nonneg hGs _ _)]
    exact (trace_exp_shift_le hGs hν (hτ a) c).trans (le_max_right _ _)
  · rw [abs_of_nonneg (trace_exp_shift_nonneg hsE _ _)]
    exact (trace_exp_shift_le hsE hνE (hτ a) c).trans (le_max_right _ _)
  · refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ =>
      abs_trace_exp_sub_edgeComp_le hGs hGt (hτ a) c hν0 hν k r hr hμ0 hμ) ?_
    exact Finset.prod_nonneg fun a _ => le_trans zero_le_one (le_max_left _ _)

end MellinAveraging.I5Compare

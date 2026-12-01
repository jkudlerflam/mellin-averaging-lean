import Mathlib
import MellinAveraging.I4.GrowthUniform
import MellinAveraging.I4.PositivityDE

/-!
# The real-coupling bound for the site + bond Gaussian model (PROOF.md §F3)

The band-limited Gaussian model of `TridiagDE` puts a Gaussian depth vector `a = M g`
(`M : Fin (D+D) → Λ → ℝ`, any finite `Λ`) on the sites and bonds within the depth `D` of the edge:
`N = nearNoiseDE L D a = tridiag(U, B)`. At the real coupling `σ`, `|σ| ≤ 2`:

* **bond to site** (`quadForm_tridiag_eq`): `xᵀNx = Σ_j ξ_j x_j² - D_B(x)`,
  `ξ_j = U_j + B_j + B_{j-1}` (`siteRed`);
* **bad bonds** (`dirichlet_bad_le`): `σ D_B ≤ ½ D_h + 8C|x|²`, where `C` bounds the excess
  `badPart` of the bonds with `|B_j| > h_j/4` (`h = paperBond L`); hence
  (`prod_trace_exp_le_bad`) `Π_a Tr e^{-t_a(H₀ + σN)} ≤ e^{8TC} Π_a Tr e^{-(t_a/2)(H₀ + 2σ diag ξ)}`;
* **covariance** (`covQ_siteM_le`): the site-reduced field `ξ = siteM M g` has covariance at most
  `9×` that of the depth vector (each site sees ≤ 3 slots, each slot ≤ 1 site per family; Schur);
* **rare bad bonds** (`exp_badPart_sub_one_le`): when `4D ≤ L`, every noisy bond has
  `h_j ≥ σ_L/2`, so `e^{κ·badPart} - 1 ≤ e^{-σ_L/8}(e^{(κ+1)B_j} + e^{-(κ+1)B_j})`, whose Gaussian
  mean is `≤ 2e^{-L^{2/3}/8 + (κ+1)² λ L^{1/3}/2}` (`two_mul_exp_le_one`: summable against `L`).

Combining with `uniformGaussGrowth` (twice the boundaries, `E Y²`):

* **`deReal_bound_general`**: for depth covariance `≤ λ L^{1/3}` (white), uniformly in `4D ≤ L`,
  `E_g Π_a Tr e^{-τ_a(H₀ + 2 N(Mg))} ≤ K (1 + log₂ L)^A`.
* **`deGaussI4_real_bound`** (`DEGaussI4.real_bound` for `gaussZDEr`) and
  **`deGaussI4s_real_bound`** (the same for the shifted model `gaussZDErs`), under the respective
  covariance hypotheses `DECovWhite β λ`, `DECovWhiteS β λ`.
-/

open Matrix NormedSpace Finset MeasureTheory Filter

namespace MellinAveraging.I4

noncomputable section

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag
  MellinAveraging.TridiagDE MellinAveraging.WhiteNoiseLimit.CornerModel

/-! ### Bond noise as site noise -/

/-- The site reduction `ξ_j = U_j + B_j + B_{j-1}` (`B_{-1} = 0`). -/
def siteRed {L : ℕ} (U : Fin L → ℝ) (B : ℕ → ℝ) (j : Fin L) : ℝ :=
  U j + B j + (if (j : ℕ) = 0 then 0 else B ((j : ℕ) - 1))

lemma tridiag_eq_diag_add {L : ℕ} (U : Fin L → ℝ) (B : ℕ → ℝ) :
    tridiag U B = diagonal U + tridiag (0 : Fin L → ℝ) B := by
  ext i j
  simp only [tridiag, Matrix.add_apply, diagonal_apply, Pi.zero_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- **Bond-to-site identity**: `xᵀ tridiag(U, B) x = Σ_j ξ_j x_j² - D_B(x)`. -/
theorem quadForm_tridiag_eq {L : ℕ} (U : Fin L → ℝ) (B : ℕ → ℝ) (x : Fin L → ℝ) :
    x ⬝ᵥ (tridiag U B *ᵥ x) = ∑ i, siteRed U B i * x i ^ 2 - dirichletForm B x := by
  rw [tridiag_eq_diag_add, add_mulVec, dotProduct_add]
  have h := quadForm_free (0 : ℝ) B x
  rw [zero_smul, zero_sub, neg_mulVec, dotProduct_neg] at h
  have hd : x ⬝ᵥ (diagonal U *ᵥ x) = ∑ i, U i * x i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd]
  have e : ∑ i, siteRed U B i * x i ^ 2 = ∑ i, U i * x i ^ 2 -
      ∑ i : Fin L, (0 - B i - (if (i : ℕ) = 0 then 0 else B ((i : ℕ) - 1))) * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold siteRed
    ring
  rw [e]
  linarith

/-- The excess of a bad bond: `|B_j|` if `|B_j| > h_j/4`, else `0`. -/
def badPart (L : ℕ) (B : ℕ → ℝ) (j : ℕ) : ℝ :=
  if |B j| ≤ paperBond L j / 4 then 0 else |B j|

lemma badPart_nonneg (L : ℕ) (B : ℕ → ℝ) (j : ℕ) : 0 ≤ badPart L B j := by
  unfold badPart; split_ifs <;> simp

lemma sum_range_extZ_sq {L : ℕ} (x : Fin L → ℝ) :
    ∑ j ∈ range L, extZ x j ^ 2 = ∑ i, x i ^ 2 := by
  rw [← WhiteNoiseLimit.sum_fin_eq_sum_range (fun j => extZ x j ^ 2)]
  simp [extZ_coe]

lemma sum_range_extZ_succ_sq_le {L : ℕ} (x : Fin L → ℝ) :
    ∑ j ∈ range L, extZ x (j + 1) ^ 2 ≤ ∑ i, x i ^ 2 := by
  rw [← sum_range_extZ_sq]
  have h1 := Finset.sum_range_succ' (fun j => extZ x j ^ 2) L
  have h2 := Finset.sum_range_succ (fun j => extZ x j ^ 2) L
  rw [extZ_of_le x le_rfl, zero_pow two_ne_zero, add_zero] at h2
  have h0 : 0 ≤ extZ x 0 ^ 2 := sq_nonneg _
  linarith

/-- **Bad bonds**: `σ D_B(x) ≤ ½ D_h(x) + 8C|x|²` for `|σ| ≤ 2` and `C ≥ badPart`. -/
lemma dirichlet_bad_le {L : ℕ} (B : ℕ → ℝ) {σ C : ℝ} (hσ : |σ| ≤ 2) (hC0 : 0 ≤ C)
    (hC : ∀ j < L, badPart L B j ≤ C) (x : Fin L → ℝ) :
    σ * dirichletForm B x ≤ dirichletForm (paperBond L) x / 2 + 8 * C * ∑ i, x i ^ 2 := by
  have hS1 := sum_range_extZ_sq x
  have hS2 := sum_range_extZ_succ_sq_le x
  unfold dirichletForm
  set e := extZ x
  have hterm : ∀ j ∈ range L, σ * (B j * (e j - e (j + 1)) ^ 2) ≤
      paperBond L j * (e j - e (j + 1)) ^ 2 / 2 + 4 * C * (e j ^ 2 + e (j + 1) ^ 2) := by
    intro j hj
    have hjL := Finset.mem_range.mp hj
    have hb : 0 ≤ paperBond L j := by unfold paperBond paperHop; positivity
    have hsq := sq_nonneg (e j - e (j + 1))
    have hsum : 0 ≤ e j ^ 2 + e (j + 1) ^ 2 := by positivity
    have h2 : (e j - e (j + 1)) ^ 2 ≤ 2 * (e j ^ 2 + e (j + 1) ^ 2) := by
      nlinarith [sq_nonneg (e j + e (j + 1))]
    have hσB : σ * B j ≤ 2 * |B j| := by
      calc σ * B j ≤ |σ * B j| := le_abs_self _
        _ = |σ| * |B j| := abs_mul _ _
        _ ≤ 2 * |B j| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
    have hbad := hC j hjL
    unfold badPart at hbad
    have h4 : 0 ≤ 4 * C * (e j ^ 2 + e (j + 1) ^ 2) := by positivity
    have h5 : 0 ≤ paperBond L j * (e j - e (j + 1)) ^ 2 / 2 := by positivity
    split_ifs at hbad with hgood
    · have h1 : σ * B j ≤ paperBond L j / 2 := by linarith
      have h3 : σ * (B j * (e j - e (j + 1)) ^ 2) ≤ paperBond L j / 2 * (e j - e (j + 1)) ^ 2 := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hsq
      linarith
    · have h3 : σ * (B j * (e j - e (j + 1)) ^ 2) ≤ 2 * |B j| * (2 * (e j ^ 2 + e (j + 1) ^ 2)) := by
        rw [← mul_assoc]
        exact mul_le_mul hσB h2 hsq (by positivity)
      have h6 : 2 * |B j| * (2 * (e j ^ 2 + e (j + 1) ^ 2)) ≤ 4 * C * (e j ^ 2 + e (j + 1) ^ 2) := by
        have := mul_le_mul_of_nonneg_right hbad hsum
        linarith
      linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h7 : 4 * C * ∑ j ∈ range L, e (j + 1) ^ 2 ≤ 4 * C * ∑ i, x i ^ 2 :=
    mul_le_mul_of_nonneg_left hS2 (by positivity)
  have h8 : 4 * C * ∑ j ∈ range L, e j ^ 2 = 4 * C * ∑ i, x i ^ 2 := by rw [hS1]
  linarith

lemma isHermitian_tridiag' {L : ℕ} (U : Fin L → ℝ) (B : ℕ → ℝ) : (tridiag U B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, tridiag_transpose]

lemma isHermitian_diagonal' {L : ℕ} (v : Fin L → ℝ) : (diagonal v).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose]

lemma quadForm_smul' {L : ℕ} (c : ℝ) (A : Matrix (Fin L) (Fin L) ℝ) (x : Fin L → ℝ) :
    x ⬝ᵥ ((c • A) *ᵥ x) = c * (x ⬝ᵥ (A *ᵥ x)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma quadForm_add_diagonal' {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (v x : Fin L → ℝ) :
    x ⬝ᵥ ((A + diagonal v) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + ∑ i, v i * x i ^ 2 := by
  rw [add_mulVec, dotProduct_add]
  congr 1
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **One trace**: `Tr e^{-t(H₀ + σN)} ≤ e^{8tC} Tr e^{-(t/2)(H₀ + diag(2σξ))}`. -/
theorem trace_exp_le_bad {L : ℕ} (U : Fin L → ℝ) (B : ℕ → ℝ) {σ C : ℝ} (hσ : |σ| ≤ 2)
    (hC0 : 0 ≤ C) (hC : ∀ j < L, badPart L B j ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    trace (exp ((-t) • (paperEdgeOp L + σ • tridiag U B))) ≤
      Real.exp (8 * t * C) * trace (exp ((-(t / 2)) •
        (paperEdgeOp L + diagonal (fun i => 2 * σ * siteRed U B i)))) := by
  have hH1 : ((-t) • (paperEdgeOp L + σ • tridiag U B)).IsHermitian :=
    ((paperEdgeOp_isHermitian L).add ((isHermitian_tridiag' U B).smul (IsSelfAdjoint.all σ))).smul
      (IsSelfAdjoint.all _)
  have hH2 : ((-(t / 2)) • (paperEdgeOp L + diagonal (fun i => 2 * σ * siteRed U B i))).IsHermitian :=
    ((paperEdgeOp_isHermitian L).add (isHermitian_diagonal' _)).smul (IsSelfAdjoint.all _)
  refine trace_exp_le_of_quadForm hH1 hH2 fun x => ?_
  rw [quadForm_smul', quadForm_smul', add_mulVec, dotProduct_add, quadForm_smul',
    quadForm_tridiag_eq, quadForm_add_diagonal']
  have hbad := dirichlet_bad_le B hσ hC0 hC x
  have hQ := paperEdgeOp_quadForm L x
  have hpot : 0 ≤ ∑ i, paperPot L i * x i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (paperPot_nonneg L i) (sq_nonneg _)
  have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  have hsum : ∑ i, 2 * σ * siteRed U B i * x i ^ 2 = 2 * σ * ∑ i, siteRed U B i * x i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hxx, hsum]
  have key : 0 ≤ t * ((x ⬝ᵥ (paperEdgeOp L *ᵥ x)) / 2 - σ * dirichletForm B x +
      8 * C * ∑ i, x i ^ 2) := mul_nonneg ht (by linarith)
  nlinarith [key]

/-- **The thermal product**: `Π_a Tr e^{-t_a(H₀ + σN)} ≤ e^{8TC} 𝔷(H₀; t/2; 2σξ)`. -/
theorem prod_trace_exp_le_bad {n L : ℕ} (U : Fin L → ℝ) (B : ℕ → ℝ) {σ C : ℝ} (hσ : |σ| ≤ 2)
    (hC0 : 0 ≤ C) (hC : ∀ j < L, badPart L B j ≤ C) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) :
    ∏ a, trace (exp ((-t a) • (paperEdgeOp L + σ • tridiag U B))) ≤
      Real.exp (8 * (∑ a, t a) * C) *
        thermalRe (paperEdgeOp L) (fun a => t a / 2) (fun i => 2 * σ * siteRed U B i) := by
  unfold thermalRe
  have hH1 : ∀ a, ((-t a) • (paperEdgeOp L + σ • tridiag U B)).IsHermitian := fun a =>
    ((paperEdgeOp_isHermitian L).add ((isHermitian_tridiag' U B).smul (IsSelfAdjoint.all σ))).smul
      (IsSelfAdjoint.all _)
  calc ∏ a, trace (exp ((-t a) • (paperEdgeOp L + σ • tridiag U B)))
      ≤ ∏ a, (Real.exp (8 * t a * C) * trace (exp ((-(t a / 2)) •
          (paperEdgeOp L + diagonal (fun i => 2 * σ * siteRed U B i))))) :=
        Finset.prod_le_prod₀ (fun a _ => trace_exp_nonneg (hH1 a))
          (fun a _ => trace_exp_le_bad U B hσ hC0 hC (ht a))
    _ = Real.exp (8 * (∑ a, t a) * C) * ∏ a, trace (exp ((-(t a / 2)) •
          (paperEdgeOp L + diagonal (fun i => 2 * σ * siteRed U B i)))) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        congr 2
        rw [Finset.mul_sum, Finset.sum_mul]

/-! ### The site-reduced Gaussian field -/

lemma depthSiteN_single (L D : ℕ) (i : Fin (D + D)) (j : ℕ) :
    depthSiteN L D (Pi.single i 1) j =
      if j < L ∧ (i : ℕ) = L - 1 - j ∧ (i : ℕ) < D then 1 else 0 := by
  unfold depthSiteN
  by_cases h : L - 1 - j < D ∧ j < L
  · rw [dif_pos h, Pi.single_apply]
    have hiff : (Fin.castAdd D (⟨L - 1 - j, h.1⟩ : Fin D) = i) ↔ ((i : ℕ) = L - 1 - j) := by
      rw [Fin.ext_iff, Fin.coe_castAdd]; exact eq_comm
    by_cases h2 : (i : ℕ) = L - 1 - j
    · rw [if_pos (hiff.mpr h2), if_pos ⟨h.2, h2, by omega⟩]
    · rw [if_neg (fun h' => h2 (hiff.mp h')), if_neg (by omega)]
  · rw [dif_neg h, if_neg (by omega)]

lemma depthBondN_single (L D : ℕ) (i : Fin (D + D)) (j : ℕ) :
    depthBondN L D (Pi.single i 1) j =
      if j + 2 ≤ L ∧ (i : ℕ) = D + (L - 2 - j) ∧ L - 2 - j < D then 1 else 0 := by
  unfold depthBondN
  by_cases h : L - 2 - j < D ∧ j + 2 ≤ L
  · rw [dif_pos h, Pi.single_apply]
    have hiff : (Fin.natAdd D (⟨L - 2 - j, h.1⟩ : Fin D) = i) ↔ ((i : ℕ) = D + (L - 2 - j)) := by
      rw [Fin.ext_iff, Fin.coe_natAdd]; exact eq_comm
    by_cases h2 : (i : ℕ) = D + (L - 2 - j)
    · rw [if_pos (hiff.mpr h2), if_pos ⟨h.2, h2, h.1⟩]
    · rw [if_neg (fun h' => h2 (hiff.mp h')), if_neg (by omega)]
  · rw [dif_neg h, if_neg (by omega)]

/-- The three slot families seen by the site `j`. -/
def siteW1 (L D : ℕ) (j : Fin L) (i : Fin (D + D)) : ℝ := depthSiteN L D (Pi.single i 1) j
def siteW2 (L D : ℕ) (j : Fin L) (i : Fin (D + D)) : ℝ := depthBondN L D (Pi.single i 1) j
def siteW3 (L D : ℕ) (j : Fin L) (i : Fin (D + D)) : ℝ :=
  if (j : ℕ) = 0 then 0 else depthBondN L D (Pi.single i 1) ((j : ℕ) - 1)

/-- The site-reduced coefficient matrix: `ξ = siteM M g`. -/
def siteM {Λ : Type*} (L D : ℕ) (M : Fin (D + D) → Λ → ℝ) : Fin L → Λ → ℝ :=
  fun j l => ∑ i, (siteW1 L D j i + siteW2 L D j i + siteW3 L D j i) * M i l

lemma siteRed_depth (L D : ℕ) (a : Fin (D + D) → ℝ) (j : Fin L) :
    siteRed (fun j : Fin L => depthSiteN L D a j) (depthBondN L D a) j =
      ∑ i, (siteW1 L D j i + siteW2 L D j i + siteW3 L D j i) * a i := by
  simp only [siteRed, siteW1, siteW2, siteW3]
  rw [depthSiteN_eq_sum L D a j, depthBondN_eq_sum L D a j]
  split_ifs with h
  · rw [← Finset.sum_add_distrib, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [depthBondN_eq_sum L D a ((j : ℕ) - 1), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma gaussPot_siteM {Λ : Type*} [Fintype Λ] (L D : ℕ) (M : Fin (D + D) → Λ → ℝ) (g : Λ → ℝ)
    (j : Fin L) :
    gaussPot (siteM L D M) g j =
      siteRed (fun j : Fin L => depthSiteN L D (gaussPot M g) j) (depthBondN L D (gaussPot M g)) j := by
  rw [siteRed_depth]
  unfold gaussPot siteM
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- At most one nonzero `0/1` entry: the sum is at most `1`. -/
lemma sum_le_one_of_unique {ι : Type*} [Fintype ι] (f : ι → ℝ) (h01 : ∀ j, f j = 0 ∨ f j = 1)
    (huniq : ∀ j j', f j ≠ 0 → f j' ≠ 0 → j = j') : ∑ j, f j ≤ 1 := by
  by_cases hex : ∃ j₀, f j₀ ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hex
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by
      by_contra h; exact hj (huniq j j₀ h hj₀)) (by simp)]
    rcases h01 j₀ with h | h <;> rw [h] <;> norm_num
  · push_neg at hex
    simp [hex]

/-- **Schur test** for nonnegative kernels with row and column sums `≤ 1`. -/
lemma schur_le {ι κ : Type*} [Fintype ι] [Fintype κ] (P : ι → κ → ℝ) (hP0 : ∀ i k, 0 ≤ P i k)
    (hcol : ∀ k, ∑ i, P i k ≤ 1) (hrow : ∀ i, ∑ k, P i k ≤ 1) (ℓ : ι → ℝ) :
    ∑ k, (∑ i, ℓ i * P i k) ^ 2 ≤ ∑ i, ℓ i ^ 2 := by
  have hcs : ∀ k, (∑ i, ℓ i * P i k) ^ 2 ≤ ∑ i, P i k * ℓ i ^ 2 := by
    intro k
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(P i k))
      (fun i => √(P i k) * ℓ i)
    have e1 : ∀ i, √(P i k) * (√(P i k) * ℓ i) = ℓ i * P i k := fun i => by
      rw [← mul_assoc, Real.mul_self_sqrt (hP0 i k)]; ring
    have e2 : ∀ i, √(P i k) ^ 2 = P i k := fun i => Real.sq_sqrt (hP0 i k)
    have e3 : ∀ i, (√(P i k) * ℓ i) ^ 2 = P i k * ℓ i ^ 2 := fun i => by
      rw [mul_pow, Real.sq_sqrt (hP0 i k)]
    simp only [e1, e2, e3] at h
    have hs : 0 ≤ ∑ i, P i k * ℓ i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hP0 i k) (sq_nonneg _)
    calc (∑ i, ℓ i * P i k) ^ 2 ≤ (∑ i, P i k) * ∑ i, P i k * ℓ i ^ 2 := h
      _ ≤ 1 * ∑ i, P i k * ℓ i ^ 2 := mul_le_mul_of_nonneg_right (hcol k) hs
      _ = _ := one_mul _
  calc ∑ k, (∑ i, ℓ i * P i k) ^ 2 ≤ ∑ k, ∑ i, P i k * ℓ i ^ 2 :=
        Finset.sum_le_sum fun k _ => hcs k
    _ = ∑ i, ℓ i ^ 2 * ∑ k, P i k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ i, ℓ i ^ 2 * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
    _ = _ := by simp

lemma ite_01 (p : Prop) [Decidable p] : (if p then (1 : ℝ) else 0) = 0 ∨ (if p then (1 : ℝ) else 0) = 1 := by
  split_ifs <;> simp

lemma ite_01_nonneg (p : Prop) [Decidable p] : 0 ≤ (if p then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

lemma ite_ne_zero {p : Prop} [Decidable p] (h : (if p then (1 : ℝ) else 0) ≠ 0) : p := by
  by_contra hp; exact h (if_neg hp)

/-- Schur bounds for the three slot families. -/
lemma schur_siteW {L D : ℕ} (ℓ : Fin L → ℝ) :
    ∑ i, (∑ j, ℓ j * siteW1 L D j i) ^ 2 ≤ ∑ j, ℓ j ^ 2 ∧
    ∑ i, (∑ j, ℓ j * siteW2 L D j i) ^ 2 ≤ ∑ j, ℓ j ^ 2 ∧
    ∑ i, (∑ j, ℓ j * siteW3 L D j i) ^ 2 ≤ ∑ j, ℓ j ^ 2 := by
  refine ⟨schur_le _ (fun j i => ?_) (fun i => ?_) (fun j => ?_) ℓ,
    schur_le _ (fun j i => ?_) (fun i => ?_) (fun j => ?_) ℓ,
    schur_le _ (fun j i => ?_) (fun i => ?_) (fun j => ?_) ℓ⟩
  · simp only [siteW1, depthSiteN_single]; exact ite_01_nonneg _
  · simp only [siteW1, depthSiteN_single]
    refine sum_le_one_of_unique _ (fun _ => ite_01 _) fun j j' h h' => ?_
    have := ite_ne_zero h; have := ite_ne_zero h'
    exact Fin.ext (by omega)
  · simp only [siteW1, depthSiteN_single]
    refine sum_le_one_of_unique _ (fun _ => ite_01 _) fun i i' h h' => ?_
    have := ite_ne_zero h; have := ite_ne_zero h'
    exact Fin.ext (by omega)
  · simp only [siteW2, depthBondN_single]; exact ite_01_nonneg _
  · simp only [siteW2, depthBondN_single]
    refine sum_le_one_of_unique _ (fun _ => ite_01 _) fun j j' h h' => ?_
    have := ite_ne_zero h; have := ite_ne_zero h'
    exact Fin.ext (by omega)
  · simp only [siteW2, depthBondN_single]
    refine sum_le_one_of_unique _ (fun _ => ite_01 _) fun i i' h h' => ?_
    have := ite_ne_zero h; have := ite_ne_zero h'
    exact Fin.ext (by omega)
  · simp only [siteW3, depthBondN_single]; split_ifs <;> norm_num
  · simp only [siteW3, depthBondN_single]
    refine sum_le_one_of_unique _ (fun _ => by split_ifs <;> simp) fun j j' h h' => ?_
    split_ifs at h h' with h1 h2 h3 h4 <;> first | exact absurd rfl h | exact absurd rfl h' | skip
    exact Fin.ext (by omega)
  · simp only [siteW3, depthBondN_single]
    refine sum_le_one_of_unique _ (fun _ => by split_ifs <;> simp) fun i i' h h' => ?_
    split_ifs at h h' with h1 h2 h3 <;> first | exact absurd rfl h | exact absurd rfl h' | skip
    exact Fin.ext (by omega)

/-- `covQ M ℓ = Σ_l (Σ_i ℓ_i M_il)²`. -/
lemma covQ_eq_sumsq {N : ℕ} {Λ : Type*} [Fintype Λ] (M : Fin N → Λ → ℝ) (ℓ : Fin N → ℝ) :
    covQ M ℓ = ∑ l, (∑ i, ℓ i * M i l) ^ 2 := by
  unfold covQ cov
  calc ∑ i, ∑ j, ℓ i * ℓ j * ∑ l, M i l * M j l
      = ∑ i, ∑ j, ∑ l, ℓ i * M i l * (ℓ j * M j l) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ i, ∑ l, ∑ j, ℓ i * M i l * (ℓ j * M j l) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, ℓ i * M i l * (ℓ j * M j l) := Finset.sum_comm
    _ = ∑ l, (∑ i, ℓ i * M i l) ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [sq, Finset.sum_mul_sum]

/-- **Covariance of the site-reduced field**: at most `9` times the depth covariance bound. -/
theorem covQ_siteM_le {Λ : Type*} [Fintype Λ] {L D : ℕ} (M : Fin (D + D) → Λ → ℝ) {c : ℝ}
    (hc0 : 0 ≤ c) (hcov : ∀ ℓ : Fin (D + D) → ℝ, covQ M ℓ ≤ c * ∑ i, ℓ i ^ 2)
    (ℓ : Fin L → ℝ) : covQ (siteM L D M) ℓ ≤ 9 * c * ∑ j, ℓ j ^ 2 := by
  set ℓ' : Fin (D + D) → ℝ := fun i =>
    ∑ j, ℓ j * (siteW1 L D j i + siteW2 L D j i + siteW3 L D j i) with hℓ'
  have e : covQ (siteM L D M) ℓ = covQ M ℓ' := by
    rw [covQ_eq_sumsq, covQ_eq_sumsq]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    unfold siteM
    simp_rw [hℓ', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine (hcov ℓ').trans ?_
  obtain ⟨h1, h2, h3⟩ := schur_siteW (L := L) (D := D) ℓ
  have hsplit : ∀ i, ℓ' i ^ 2 ≤ 3 * ((∑ j, ℓ j * siteW1 L D j i) ^ 2 +
      (∑ j, ℓ j * siteW2 L D j i) ^ 2 + (∑ j, ℓ j * siteW3 L D j i) ^ 2) := by
    intro i
    have e2 : ℓ' i = ∑ j, ℓ j * siteW1 L D j i + ∑ j, ℓ j * siteW2 L D j i +
        ∑ j, ℓ j * siteW3 L D j i := by
      simp only [hℓ', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2]
    nlinarith [sq_nonneg (∑ j, ℓ j * siteW1 L D j i - ∑ j, ℓ j * siteW2 L D j i),
      sq_nonneg (∑ j, ℓ j * siteW1 L D j i - ∑ j, ℓ j * siteW3 L D j i),
      sq_nonneg (∑ j, ℓ j * siteW2 L D j i - ∑ j, ℓ j * siteW3 L D j i)]
  have hsum : ∑ i, ℓ' i ^ 2 ≤ 9 * ∑ j, ℓ j ^ 2 := by
    calc ∑ i, ℓ' i ^ 2 ≤ ∑ i, 3 * ((∑ j, ℓ j * siteW1 L D j i) ^ 2 +
          (∑ j, ℓ j * siteW2 L D j i) ^ 2 + (∑ j, ℓ j * siteW3 L D j i) ^ 2) :=
          Finset.sum_le_sum fun i _ => hsplit i
      _ = 3 * (∑ i, (∑ j, ℓ j * siteW1 L D j i) ^ 2 + ∑ i, (∑ j, ℓ j * siteW2 L D j i) ^ 2 +
          ∑ i, (∑ j, ℓ j * siteW3 L D j i) ^ 2) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 3 * (∑ j, ℓ j ^ 2 + ∑ j, ℓ j ^ 2 + ∑ j, ℓ j ^ 2) := by gcongr
      _ = 9 * ∑ j, ℓ j ^ 2 := by ring
  calc c * ∑ i, ℓ' i ^ 2 ≤ c * (9 * ∑ j, ℓ j ^ 2) := mul_le_mul_of_nonneg_left hsum hc0
    _ = 9 * c * ∑ j, ℓ j ^ 2 := by ring

/-- The bond field `B_j = Σ_l w_l g_l`, with variance `Σ_l w_l² ≤ c`. -/
lemma depthBondN_gaussPot {Λ : Type*} [Fintype Λ] (L D : ℕ) (M : Fin (D + D) → Λ → ℝ)
    (g : Λ → ℝ) (j : ℕ) :
    depthBondN L D (gaussPot M g) j =
      ∑ l, (∑ i, depthBondN L D (Pi.single i 1) j * M i l) * g l := by
  rw [depthBondN_eq_sum]
  simp only [gaussPot, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

lemma bond_variance_le {Λ : Type*} [Fintype Λ] {L D : ℕ} (M : Fin (D + D) → Λ → ℝ) {c : ℝ}
    (hc0 : 0 ≤ c) (hcov : ∀ ℓ : Fin (D + D) → ℝ, covQ M ℓ ≤ c * ∑ i, ℓ i ^ 2) (j : ℕ) :
    ∑ l, (∑ i, depthBondN L D (Pi.single i 1) j * M i l) ^ 2 ≤ c := by
  have h := hcov (fun i => depthBondN L D (Pi.single i 1) j)
  rw [covQ_eq_sumsq] at h
  refine h.trans ?_
  have hs : ∑ i, depthBondN L D (Pi.single i 1) j ^ 2 ≤ 1 := by
    have e : ∀ i : Fin (D + D), depthBondN L D (Pi.single i 1) j ^ 2 =
        depthBondN L D (Pi.single i 1) j := by
      intro i; rw [depthBondN_single]; split_ifs <;> norm_num
    simp only [e]
    simp only [depthBondN_single]
    refine sum_le_one_of_unique _ (fun _ => ite_01 _) fun i i' h h' => ?_
    have := ite_ne_zero h; have := ite_ne_zero h'
    exact Fin.ext (by omega)
  calc c * ∑ i, depthBondN L D (Pi.single i 1) j ^ 2 ≤ c * 1 := mul_le_mul_of_nonneg_left hs hc0
    _ = c := mul_one c

/-! ### Rare bad bonds -/

/-- Noisy bonds sit near the edge: if `4D ≤ L` and `B_j ≠ 0` then `h_j ≥ σ_L/2`. -/
lemma paperBond_ge_of_depthBondN_ne_zero {L D : ℕ} (hD : 4 * D ≤ L) {a : Fin (D + D) → ℝ}
    {j : ℕ} (h : depthBondN L D a j ≠ 0) : edgeScale L / 2 ≤ paperBond L j := by
  unfold depthBondN at h
  split_ifs at h with hc
  · unfold paperBond paperHop edgeScale
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hj : (L : ℝ) / 4 ≤ (j : ℝ) + 1 := by
      have : L ≤ 4 * (j + 1) := by omega
      have : (L : ℝ) ≤ 4 * ((j : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hs : √(L : ℝ) / 2 ≤ √((j : ℝ) + 1) := by
      have : √((L : ℝ) / 4) = √(L : ℝ) / 2 := by
        rw [Real.sqrt_div hL, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← this]
      exact Real.sqrt_le_sqrt hj
    have hc6 : (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    calc (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) / 2 = (L : ℝ) ^ ((1 : ℝ) / 6) * (√(L : ℝ) / 2) := by
          ring
      _ ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * √((j : ℝ) + 1) := mul_le_mul_of_nonneg_left hs hc6
  · exact absurd rfl h

lemma exp_abs_le_add (x : ℝ) : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [Real.exp_pos (-x)]
  · linarith [Real.exp_pos x]

/-- **A bad bond is exponentially rare**:
`e^{κ badPart} - 1 ≤ e^{-σ_L/8}(e^{(κ+1)B_j} + e^{-(κ+1)B_j})`. -/
lemma exp_badPart_sub_one_le {L : ℕ} {B : ℕ → ℝ} {j : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : B j ≠ 0 → edgeScale L / 2 ≤ paperBond L j) :
    Real.exp (κ * badPart L B j) - 1 ≤
      Real.exp (-(edgeScale L / 8)) * (Real.exp ((κ + 1) * B j) + Real.exp (-((κ + 1) * B j))) := by
  unfold badPart
  split_ifs with h
  · simp only [mul_zero, Real.exp_zero, sub_self]
    positivity
  · push_neg at h
    have hb0 : 0 ≤ paperBond L j := by unfold paperBond paperHop; positivity
    have hB0 : B j ≠ 0 := by
      intro h0; rw [h0, abs_zero] at h; linarith
    have hbig : edgeScale L / 8 < |B j| := by have := hb hB0; linarith
    calc Real.exp (κ * |B j|) - 1 ≤ Real.exp (κ * |B j|) := by linarith
      _ ≤ Real.exp (κ * |B j| + (|B j| - edgeScale L / 8)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(edgeScale L / 8)) * Real.exp |(κ + 1) * B j| := by
          rw [← Real.exp_add, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ κ + 1)]; ring_nf
      _ ≤ Real.exp (-(edgeScale L / 8)) * (Real.exp ((κ + 1) * B j) + Real.exp (-((κ + 1) * B j))) :=
          mul_le_mul_of_nonneg_left (exp_abs_le_add _) (Real.exp_pos _).le

/-- Gaussian exponential moment of a linear form. -/
lemma integral_exp_lin {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (w : Λ → ℝ) (c : ℝ) :
    ∫ g, Real.exp (c * ∑ l, w l * g l) ∂(stdGauss Λ) = Real.exp (c ^ 2 * ∑ l, w l ^ 2 / 2) := by
  have h := integral_exp_gaussLin (ι := Unit) (fun _ l => w l) (fun _ => c)
  simp only [Finset.univ_unique, Finset.sum_singleton, cov] at h
  rw [h]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma integrable_exp_lin {Λ : Type*} [Fintype Λ] (w : Λ → ℝ) (c : ℝ) :
    Integrable (fun g => Real.exp (c * ∑ l, w l * g l)) (stdGauss Λ) := by
  have h := integrable_exp_lin_gauss (N := 1) (fun _ l => w l) (fun _ => c)
  simpa [gaussPot] using h

/-! ### Asymptotics -/

lemma edgeScale_eq_sq (L : ℕ) : edgeScale L = ((L : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← sqrt_edgeScale, Real.sq_sqrt (by unfold edgeScale; positivity)]

/-- `2L e^{-L^{2/3}/8 + c L^{1/3}} ≤ 1` for large `L`. -/
lemma two_mul_exp_le_one (c : ℝ) : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    2 * (L : ℝ) * Real.exp (-(edgeScale L / 8) + c * (L : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 := by
  set Y₀ : ℝ := 16 * |c| + 1024 with hY₀
  refine ⟨⌈Y₀ ^ 3⌉₊ + 1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (Nat.le_add_left 1 _) hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL1
  set y := (L : ℝ) ^ ((1 : ℝ) / 3) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hLr _
  have hy3 : (L : ℝ) = y ^ 3 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hLr.le]; norm_num
  have hYL : Y₀ ^ 3 ≤ (L : ℝ) := by
    have h1 : Y₀ ^ 3 ≤ ⌈Y₀ ^ 3⌉₊ := Nat.le_ceil _
    have h2 : ((⌈Y₀ ^ 3⌉₊ : ℕ) : ℝ) ≤ L := by
      exact_mod_cast le_trans (Nat.le_add_right _ 1) hL
    linarith
  have hY0 : 0 ≤ Y₀ := by positivity
  have hyY : Y₀ ≤ y := by
    rw [hy3] at hYL
    exact (pow_le_pow_iff_left₀ hY0 hy0.le (by norm_num : (3 : ℕ) ≠ 0)).mp hYL
  rw [edgeScale_eq_sq, ← hy, hy3]
  have hcy : c * y ≤ y ^ 2 / 16 := by
    have : c * y ≤ |c| * y := mul_le_mul_of_nonneg_right (le_abs_self c) hy0.le
    have : 16 * |c| ≤ y := by linarith [abs_nonneg c]
    nlinarith
  have hexp : Real.exp (-(y ^ 2 / 8) + c * y) ≤ Real.exp (-(y ^ 2 / 16)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hq := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2 / 16)
  have hE : y ^ 4 / 512 ≤ Real.exp (y ^ 2 / 16) := by nlinarith [sq_nonneg (y ^ 2 / 16)]
  have hEpos := Real.exp_pos (y ^ 2 / 16)
  have hneg : Real.exp (-(y ^ 2 / 16)) = (Real.exp (y ^ 2 / 16))⁻¹ := Real.exp_neg _
  have hy1024 : 1024 ≤ y := by linarith [abs_nonneg c]
  calc 2 * y ^ 3 * Real.exp (-(y ^ 2 / 8) + c * y) ≤ 2 * y ^ 3 * Real.exp (-(y ^ 2 / 16)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 * y ^ 3 / Real.exp (y ^ 2 / 16) := by rw [hneg, ← div_eq_mul_inv]
    _ ≤ 2 * y ^ 3 / (y ^ 4 / 512) := div_le_div_of_nonneg_left (by positivity) (by positivity) hE
    _ = 1024 / y := by field_simp; ring
    _ ≤ 1 := by rw [div_le_one hy0]; exact hy1024

/-- `D ≤ 2(|κ_β| (1 + log₂ L)³ L^{1/3} + 1)` for `D = cornerDepth β L`. -/
lemma cornerDepth_le' {n : ℕ} (β : Fin n → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    (cornerDepth β L : ℝ) ≤
      2 * (|depthConst β| * (1 + Real.logb 2 L) ^ 3 * (L : ℝ) ^ ((1 : ℝ) / 3) + 1) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hT0 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  have hu0 : 0 ≤ Real.logb 2 (L : ℝ) := Real.logb_nonneg one_lt_two hL'
  have hw0 : 0 ≤ (1 + Real.logb 2 (L : ℝ)) ^ 3 := by positivity
  set y := depthConst β * (1 + Real.logb 2 L) ^ 3 * (L : ℝ) ^ ((1 : ℝ) / 3) with hy
  have hceil : (⌈y⌉₊ : ℝ) ≤ |depthConst β| * (1 + Real.logb 2 L) ^ 3 *
      (L : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [Nat.ceil_eq_zero.mpr hy0]; push_cast; positivity
    · have := Nat.ceil_lt_add_one hy0.le
      have hyabs : y ≤ |depthConst β| * (1 + Real.logb 2 L) ^ 3 * (L : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [hy]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hw0) hT0
      linarith
  have hD : (cornerDepth β L : ℝ) = 2 * (⌈y⌉₊ : ℝ) := by
    unfold cornerDepth; push_cast; rfl
  rw [hD]
  linarith

/-- **The depth is small**: `4 · cornerDepth β L ≤ L` for all large `L`. -/
theorem four_cornerDepth_le' {n : ℕ} (β : Fin n → ℝ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 4 * cornerDepth β L ≤ L := by
  set κ := |depthConst β| with hκ
  have hκ0 : 0 ≤ κ := abs_nonneg _
  set c : ℝ := 21952 * κ + 8 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨max 1 ⌈c ^ 3⌉₊, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLc : c ^ 3 ≤ (L : ℝ) := le_trans (Nat.le_ceil _)
    (by exact_mod_cast le_trans (le_max_right _ _) hL)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  set t := (L : ℝ) ^ ((1 : ℝ) / 9) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hL' (by norm_num)
  have ht9 : t ^ 9 = L := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have ht3 : (L : ℝ) ^ ((1 : ℝ) / 3) = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hlog : Real.log L ≤ 9 * t := by
    have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 1 / 9)
    rw [← ht] at this
    linarith [show t / (1 / 9) = 9 * t by ring]
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hu : Real.logb 2 L ≤ 13 * t := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hu0 : 0 ≤ Real.logb 2 (L : ℝ) := Real.logb_nonneg one_lt_two hL'
  have hw : (1 + Real.logb 2 L) ^ 3 ≤ 2744 * t ^ 3 := by
    have h1 : 1 + Real.logb 2 L ≤ 14 * t := by linarith
    calc (1 + Real.logb 2 L) ^ 3 ≤ (14 * t) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
      _ = 2744 * t ^ 3 := by ring
  have hD := cornerDepth_le' β hL1
  rw [← hκ, ht3] at hD
  have hct : c ≤ t ^ 3 := by
    rw [← pow_le_pow_iff_left₀ hc0 (by positivity) (by norm_num : (3 : ℕ) ≠ 0)]
    calc c ^ 3 ≤ L := hLc
      _ = (t ^ 3) ^ 3 := by rw [← pow_mul]; exact ht9.symm
  have ht6 : 1 ≤ t ^ 6 := one_le_pow₀ ht1
  have key : 4 * (cornerDepth β L : ℝ) ≤ L := by
    calc 4 * (cornerDepth β L : ℝ)
        ≤ 8 * (κ * (1 + Real.logb 2 L) ^ 3 * t ^ 3 + 1) := by linarith
      _ ≤ 8 * (κ * (2744 * t ^ 3) * t ^ 3 + 1) := by gcongr
      _ = 21952 * κ * t ^ 6 + 8 := by ring
      _ ≤ c * t ^ 6 := by rw [hc]; nlinarith
      _ ≤ t ^ 3 * t ^ 6 := mul_le_mul_of_nonneg_right hct (by positivity)
      _ = L := by rw [← pow_add]; exact ht9
  exact_mod_cast key

end

end MellinAveraging.I4

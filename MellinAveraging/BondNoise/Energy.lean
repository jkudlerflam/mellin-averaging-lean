import Mathlib
import MellinAveraging.I5Compare.BondSite
import MellinAveraging.WhiteNoiseLimit.LatticePrune

/-!
# The energy bound with site and bond noise (I1′, real coupling)

For the free edge operator `H₀ = paperEdgeOp L` and a tridiagonal noise matrix `tridiag(U, B)`
(sites `U`, bonds `B`), the noise quadratic form splits exactly (bond–site identity) as

    xᵀ tridiag(U, B) x = Σ_i (U_i + 2B_i) x_i² + Σ_j B_j (x_{j+1}² − x_j²) − D_B(x)

(`quadForm_tridiag_bond`, with `x_L = 0`). If `U + 2B` is the lattice potential of a cell
potential `f` (for the paper: `f = (V + W)/√2`), the first sum is controlled by the lattice
decomposition `Ū + ∇g` of `LatticePrune`; the gradient sum and the kinetic term `D_B` are small
near the edge (`|B_j| ≪ β_j`) and are absorbed by the confining potential in the bulk. The result
(`energy_bond`): for `|σ| ≤ 2`,

    xᵀ(H₀ + σ tridiag(U, B))x ≥ ¼ xᵀH₀x − K |x|²,   K = 2(8B'+3) + 8(576B'²+1) + 4,

and hence `Tr e^{-t(H₀ + σ tridiag(U,B))} ≤ e^{tK} Tr e^{-(t/4) H₀}` (`trace_exp_bond_le`).
-/

open Matrix NormedSpace Finset

namespace MellinAveraging.BondNoise

open MellinAveraging.WhiteNoiseLimit MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit.LatticePrune

variable {L : ℕ}

lemma tridiag_eq_diagonal_add (U : Fin L → ℝ) (B : ℕ → ℝ) :
    tridiag U B = diagonal U + tridiag 0 B := by
  ext i j
  simp only [tridiag, Matrix.add_apply, diagonal_apply, Pi.zero_apply]
  split_ifs <;> simp_all

lemma isHermitian_tridiag (U : Fin L → ℝ) (B : ℕ → ℝ) : (tridiag U B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, tridiag_transpose]

/-- **Bond–site identity** for the noise quadratic form. -/
theorem quadForm_tridiag_bond (U : Fin L → ℝ) (B : ℕ → ℝ) (x : Fin L → ℝ) :
    x ⬝ᵥ (tridiag U B *ᵥ x) =
      ∑ i : Fin L, (U i + 2 * B i) * x i ^ 2 +
        ∑ j ∈ range L, B j * (extZ x (j + 1) ^ 2 - extZ x j ^ 2) - dirichletForm B x := by
  rw [tridiag_eq_diagonal_add, add_mulVec, dotProduct_add, tridiag_quadForm]
  have h1 : x ⬝ᵥ (diagonal U *ᵥ x) = ∑ i : Fin L, U i * x i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin L, (U i + 2 * B i) * x i ^ 2 =
      ∑ i : Fin L, U i * x i ^ 2 + ∑ j ∈ range L, 2 * B j * extZ x j ^ 2 := by
    rw [← WhiteNoiseLimit.sum_fin_eq_sum_range (fun j => 2 * B j * extZ x j ^ 2), ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [extZ_coe]; ring
  have key : 2 * ∑ j ∈ range L, B j * extZ x j * extZ x (j + 1) =
      ∑ j ∈ range L, 2 * B j * extZ x j ^ 2 +
        ∑ j ∈ range L, B j * (extZ x (j + 1) ^ 2 - extZ x j ^ 2) -
          ∑ j ∈ range L, B j * (extZ x j - extZ x (j + 1)) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h1, h2, key]
  unfold dirichletForm
  ring

lemma quadForm_add_smul (A T : Matrix (Fin L) (Fin L) ℝ) (σ : ℝ) (x : Fin L → ℝ) :
    x ⬝ᵥ ((A + σ • T) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + σ * (x ⬝ᵥ (T *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- `Σ_j F(j+1) ≤ Σ_j F(j)` over `range N` when `F N = 0` and `F 0 ≥ 0`. -/
lemma sum_range_shift_le (F : ℕ → ℝ) (N : ℕ) (h0 : 0 ≤ F 0) (hN : F N = 0) :
    ∑ j ∈ range N, F (j + 1) ≤ ∑ j ∈ range N, F j := by
  have := Finset.sum_range_succ' F N
  rw [Finset.sum_range_succ, hN, add_zero] at this
  linarith

lemma ell_pow_two (L : ℕ) : (L : ℝ) ^ ((1 : ℝ) / 3) = ell L ^ 2 := rpow_third_eq L

/-- Bulk bonds have both endpoints deep in the confining potential. -/
lemma extZ_paperPot_deep {j : ℕ} (h : 4 * ((j : ℝ) + 1) ≤ L) : ell L ^ 4 ≤ extZ (paperPot L) j := by
  have hj : j < L := by
    have : (j : ℝ) + 1 ≤ L := by linarith
    exact_mod_cast (show (j : ℝ) < L by linarith)
  rw [show j = ((⟨j, hj⟩ : Fin L) : ℕ) from rfl, extZ_coe]
  exact paperPot_deep _ h

lemma sixth_ratio_le {L j : ℕ} (hL : 0 < L) : ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) ≤ ell L := by
  unfold ell
  refine Real.rpow_le_rpow (by positivity) (div_le_self (Nat.cast_nonneg _) ?_) (by norm_num)
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  linarith

lemma sixth_ratio_le_two {L j : ℕ} (h : (L : ℝ) ≤ 8 * ((j : ℝ) + 1)) :
    ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) ≤ 2 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1 : (L : ℝ) / ((j : ℝ) + 1) ≤ 8 := by rw [div_le_iff₀ hj]; linarith
  calc ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) ≤ (8 : ℝ) ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ (64 : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by
        rw [show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num

/-- Near bonds are large: `β_j ≥ ℓ⁴/3` when `L ≤ 8(j+1)`. -/
lemma paperBond_near {L j : ℕ} (h : (L : ℝ) ≤ 8 * ((j : ℝ) + 1)) : ell L ^ 4 / 3 ≤ paperBond L j := by
  rw [paperBond_eq]
  have hℓ := ell_nonneg L
  have hsq : (ell L ^ 3 / 3) ^ 2 ≤ (j : ℝ) + 1 := by
    have : (ell L ^ 3) ^ 2 = (L : ℝ) := by rw [← pow_mul, ell_pow_six]
    nlinarith
  have hs : ell L ^ 3 / 3 ≤ √((j : ℝ) + 1) := Real.le_sqrt_of_sq_le hsq
  calc ell L ^ 4 / 3 = ell L * (ell L ^ 3 / 3) := by ring
    _ ≤ ell L * √((j : ℝ) + 1) := mul_le_mul_of_nonneg_left hs hℓ

/-- **One bond of the gradient term**: near bonds by AM–GM against the kinetic weight, bulk
bonds against the confining potential. -/
lemma bond_grad_le (hL : 64 ≤ L) {MW b : ℝ} (hMW : 64 * MW ≤ ell L ^ 2) {j : ℕ}
    (hb : |b| ≤ ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 * MW) (p q : ℝ) :
    |b * (q ^ 2 - p ^ 2)| ≤ paperBond L j / 16 * (p - q) ^ 2 + (p ^ 2 + q ^ 2) +
      (extZ (paperPot L) j * p ^ 2 + extZ (paperPot L) (j + 1) * q ^ 2) / 64 := by
  have hℓ2 : 2 ≤ ell L := by
    apply le_of_pow_six_le (ell_nonneg L)
    rw [ell_pow_six]
    have : (64 : ℝ) ≤ L := by exact_mod_cast hL
    norm_num; linarith
  have hω0 := extZ_paperPot_nonneg L j
  have hω1 := extZ_paperPot_nonneg L (j + 1)
  have hMW0 : 0 ≤ MW := by
    have h0 := (abs_nonneg b).trans hb
    have hc : 0 < ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      positivity
    by_contra hneg
    have : ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 * MW < 0 :=
      mul_neg_of_pos_of_neg hc (lt_of_not_ge hneg)
    linarith
  have hp2 : 0 ≤ p ^ 2 := sq_nonneg _
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg _
  rcases le_or_gt (L : ℝ) (8 * ((j : ℝ) + 1)) with hnear | hdeep
  · -- near: AM–GM
    have hbM : |b| ≤ MW := by
      have := sixth_ratio_le_two hnear
      nlinarith
    have hβ := paperBond_near hnear
    have hβpos : 0 < paperBond L j := by
      have : 0 < ell L ^ 4 / 3 := by positivity
      linarith
    have hb2 : 4 * b ^ 2 ≤ paperBond L j / 2 := by
      have h1 : b ^ 2 ≤ MW ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbM 2
      have h2 : 64 * MW ^ 2 ≤ ell L ^ 4 / 64 := by
        have : (64 * MW) ^ 2 ≤ (ell L ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hMW 2
        nlinarith
      nlinarith
    have hfac : b * (q ^ 2 - p ^ 2) = -(b * (p - q) * (p + q)) := by ring
    rw [hfac, abs_neg]
    -- `|b (p-q)(p+q)| ≤ (β/16)(p-q)² + (4b²/β)(p+q)²`
    have hamgm : |b * (p - q) * (p + q)| ≤
        paperBond L j / 16 * (p - q) ^ 2 + 4 * b ^ 2 / paperBond L j * (p + q) ^ 2 := by
      have hB2 : 0 ≤ paperBond L j ^ 2 := sq_nonneg _
      have key : paperBond L j * (|b| * |p - q| * |p + q|) ≤ paperBond L j *
          (paperBond L j / 16 * (p - q) ^ 2 + 4 * b ^ 2 / paperBond L j * (p + q) ^ 2) := by
        have e : paperBond L j * (paperBond L j / 16 * (p - q) ^ 2 +
            4 * b ^ 2 / paperBond L j * (p + q) ^ 2) =
            paperBond L j ^ 2 / 16 * |p - q| ^ 2 + 4 * |b| ^ 2 * |p + q| ^ 2 := by
          rw [sq_abs, sq_abs, sq_abs]; field_simp
        rw [e]
        nlinarith [sq_nonneg (paperBond L j * |p - q| / 4 - 2 * |b| * |p + q|)]
      rw [abs_mul, abs_mul]
      exact le_of_mul_le_mul_left key hβpos
    have hsmall : 4 * b ^ 2 / paperBond L j * (p + q) ^ 2 ≤ p ^ 2 + q ^ 2 := by
      have h1 : 4 * b ^ 2 / paperBond L j ≤ 1 / 2 := by
        rw [div_le_iff₀ hβpos]; linarith
      have h2 : (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by nlinarith [sq_nonneg (p - q)]
      have h3 : 0 ≤ 4 * b ^ 2 / paperBond L j := by positivity
      nlinarith [sq_nonneg (p + q)]
    have hW : 0 ≤ (extZ (paperPot L) j * p ^ 2 + extZ (paperPot L) (j + 1) * q ^ 2) / 64 := by
      positivity
    linarith
  · -- bulk: against the confining potential
    have h1 : 4 * ((j : ℝ) + 1) ≤ L := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    have h2 : 4 * (((j + 1 : ℕ) : ℝ) + 1) ≤ L := by push_cast; linarith
    have hW0 := extZ_paperPot_deep h1
    have hW1 := extZ_paperPot_deep h2
    have hbℓ : |b| ≤ ell L / 2 * MW := by
      have := sixth_ratio_le (j := j) (by omega : 0 < L)
      nlinarith
    have hb64 : |b| ≤ ell L ^ 4 / 64 := by
      have : ell L * MW ≤ ell L ^ 3 / 64 := by
        have := mul_le_mul_of_nonneg_left hMW (ell_nonneg L)
        nlinarith
      have hℓ3 : ell L ^ 3 ≤ ell L ^ 4 / 2 := by
        have : 0 ≤ ell L ^ 3 := by positivity
        nlinarith
      nlinarith
    have hpq : |q ^ 2 - p ^ 2| ≤ p ^ 2 + q ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul]
    have e1 : |b| * |q ^ 2 - p ^ 2| ≤ |b| * (p ^ 2 + q ^ 2) :=
      mul_le_mul_of_nonneg_left hpq (abs_nonneg _)
    have e2 : |b| * (p ^ 2 + q ^ 2) ≤
        (extZ (paperPot L) j * p ^ 2 + extZ (paperPot L) (j + 1) * q ^ 2) / 64 := by
      have : |b| * p ^ 2 ≤ extZ (paperPot L) j / 64 * p ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hp2
      have : |b| * q ^ 2 ≤ extZ (paperPot L) (j + 1) / 64 * q ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hq2
      nlinarith
    have hk : 0 ≤ paperBond L j / 16 * (p - q) ^ 2 := by
      have : 0 ≤ paperBond L j := by unfold paperBond paperHop; positivity
      positivity
    linarith

lemma two_le_ell (hL : 64 ≤ L) : 2 ≤ ell L := by
  apply le_of_pow_six_le (ell_nonneg L)
  rw [ell_pow_six]
  have : (64 : ℝ) ≤ L := by exact_mod_cast hL
  norm_num; linarith

/-- **One bond of the kinetic term** is relatively small or deep (hypothesis of
`I5Compare.abs_kinetic_le` with `η = 1/16`, bonds `B/L^{1/6}`). -/
lemma bond_kinetic_small (hL : 64 ≤ L) {MW b : ℝ} (hMW : 64 * MW ≤ ell L ^ 2) {j : ℕ}
    (hb : |b| ≤ ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 * MW) :
    |b / I5Compare.sL L| ≤ 1 / 16 * paperHop j ∨
      4 * I5Compare.sL L * |b / I5Compare.sL L| ≤
        1 / 16 * min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)) := by
  have hℓ2 := two_le_ell hL
  have hsL : I5Compare.sL L = ell L := rfl
  have hℓ0 : 0 < ell L := by linarith
  have hMW0 : 0 ≤ MW := by
    have h0 := (abs_nonneg b).trans hb
    have hc : 0 < ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      positivity
    by_contra hneg
    have : ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 * MW < 0 :=
      mul_neg_of_pos_of_neg hc (lt_of_not_ge hneg)
    linarith
  rw [hsL, abs_div, abs_of_pos hℓ0]
  rcases le_or_gt (L : ℝ) (8 * ((j : ℝ) + 1)) with hnear | hdeep
  · left
    have hbM : |b| ≤ MW := by
      have := sixth_ratio_le_two hnear
      nlinarith
    have hβ := paperBond_near hnear
    rw [paperBond_eq] at hβ
    rw [div_le_iff₀ hℓ0]
    have h4 : 4 * ell L ^ 2 ≤ ell L ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hℓ2 2
      nlinarith
    have : MW ≤ ell L ^ 4 / 48 := by nlinarith
    unfold paperHop
    nlinarith
  · right
    have h1 : 4 * ((j : ℝ) + 1) ≤ L := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    have h2 : 4 * (((j + 1 : ℕ) : ℝ) + 1) ≤ L := by push_cast; linarith
    have hW0 := extZ_paperPot_deep h1
    have hW1 := extZ_paperPot_deep h2
    have hbℓ : |b| ≤ ell L / 2 * MW := by
      have := sixth_ratio_le (j := j) (by omega : 0 < L)
      nlinarith
    have hmin : ell L ^ 4 ≤ min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)) :=
      le_min hW0 hW1
    have e4 : 4 * ell L * (|b| / ell L) = 4 * |b| := by field_simp
    rw [e4]
    have : ell L * MW ≤ ell L ^ 3 / 64 := by
      have := mul_le_mul_of_nonneg_left hMW (ell_nonneg L)
      nlinarith
    have hℓ3 : 0 ≤ ell L ^ 3 := by positivity
    nlinarith

/-- The constant of the energy bound, `K = 2(8B'+3) + 8(576B'²+1) + 4`. -/
noncomputable def bondK (B' : ℝ) : ℝ := 2 * (8 * B' + 3) + 8 * (576 * B' ^ 2 + 1) + 4

/-- **The energy bound with site and bond noise**: if `U + 2B` is the lattice potential of a cell
potential `f` and the bonds are bounded by `½ (L/(j+1))^{1/6} M_W` with `64 M_W ≤ L^{1/3}`, then
for `|σ| ≤ 2`, `xᵀ(H₀ + σ tridiag(U, B))x ≥ ¼ xᵀH₀x - K|x|²`. -/
theorem energy_bond (hL : 64 ≤ L) {f : ℝ → ℝ} {B' M' Λ' : ℝ} (hf : CellPot f B' M' Λ')
    (hML : 120 * M' ≤ (L : ℝ) ^ ((1 : ℝ) / 3)) (hΛL : 6 * Λ' ≤ (L : ℝ) ^ ((1 : ℝ) / 3))
    (U : Fin L → ℝ) (B : ℕ → ℝ) (hUB : ∀ i : Fin L, U i + 2 * B i = latticePot L f i)
    {MW : ℝ} (hBb : ∀ j < L, |B j| ≤ ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 * MW)
    (hMW : 64 * MW ≤ (L : ℝ) ^ ((1 : ℝ) / 3)) {σ : ℝ} (hσ : |σ| ≤ 2) (x : Fin L → ℝ) :
    (1 / 4 : ℝ) * (x ⬝ᵥ (paperEdgeOp L *ᵥ x)) - bondK B' * (x ⬝ᵥ x) ≤
      x ⬝ᵥ ((paperEdgeOp L + σ • tridiag U B) *ᵥ x) := by
  obtain ⟨Ubar, g, hg0, hdec, hUbar, hg⟩ := latticePot_decomp_cell L hL hf hML hΛL
  have hMW' : 64 * MW ≤ ell L ^ 2 := by rw [← rpow_third_eq]; exact hMW
  have hB0 : 0 ≤ B' := hf.pruned.nonneg
  set D := dirichletForm (paperBond L) x with hDdef
  set SW := ∑ i, paperPot L i * x i ^ 2 with hSWdef
  set S := ∑ i, x i ^ 2 with hSdef
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by unfold paperBond paperHop; positivity) (sq_nonneg _)
  have hSW0 : 0 ≤ SW := Finset.sum_nonneg fun i _ => mul_nonneg (paperPot_nonneg L i) (sq_nonneg _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hxx : x ⬝ᵥ x = S := by simp [hSdef, dotProduct, sq]
  have hH : x ⬝ᵥ (paperEdgeOp L *ᵥ x) = D + SW := paperEdgeOp_quadForm L x
  -- the site part
  have hsite : |∑ i : Fin L, (U i + 2 * B i) * x i ^ 2| ≤
      (8 * B' + 3) * S + D / 4 + 4 * (576 * B' ^ 2 + 1) * S + 3 * SW / 16 :=
    abs_potential_le (paperBond L) (paperBond_pos L (by omega)) (paperPot L) (paperPot_nonneg L)
      (fun i => U i + 2 * B i) Ubar g hg0 (fun i => by rw [hUB i]; exact hdec i) hUbar
      (by positivity) hg x
  -- the gradient part
  have hgrad : |∑ j ∈ range L, B j * (extZ x (j + 1) ^ 2 - extZ x j ^ 2)| ≤
      D / 16 + 2 * S + SW / 32 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j hj => bond_grad_le hL hMW' (hBb j (Finset.mem_range.mp hj))
      (extZ x j) (extZ x (j + 1))).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
    have e1 : ∑ j ∈ range L, paperBond L j / 16 * (extZ x j - extZ x (j + 1)) ^ 2 = D / 16 := by
      rw [hDdef, dirichletForm, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hSe : ∑ j ∈ range L, extZ x j ^ 2 = S := by
      rw [hSdef, ← WhiteNoiseLimit.sum_fin_eq_sum_range (fun j => extZ x j ^ 2)]
      simp [extZ_coe]
    have hWe : ∑ j ∈ range L, extZ (paperPot L) j * extZ x j ^ 2 = SW := by
      rw [hSWdef, ← WhiteNoiseLimit.sum_fin_eq_sum_range (fun j => extZ (paperPot L) j * extZ x j ^ 2)]
      simp [extZ_coe]
    have s1 : ∑ j ∈ range L, extZ x (j + 1) ^ 2 ≤ ∑ j ∈ range L, extZ x j ^ 2 :=
      sum_range_shift_le (fun j => extZ x j ^ 2) L (sq_nonneg _) (by simp [extZ_of_le x le_rfl])
    have s2 : ∑ j ∈ range L, extZ (paperPot L) (j + 1) * extZ x (j + 1) ^ 2 ≤
        ∑ j ∈ range L, extZ (paperPot L) j * extZ x j ^ 2 :=
      sum_range_shift_le (fun j => extZ (paperPot L) j * extZ x j ^ 2) L
        (mul_nonneg (extZ_paperPot_nonneg L 0) (sq_nonneg _)) (by simp [extZ_of_le x le_rfl])
    rw [e1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  -- the kinetic part
  have hkin : |dirichletForm B x| ≤ 1 / 16 * (D + SW) := by
    have h := I5Compare.abs_kinetic_le (β := fun j => B j / I5Compare.sL L) (η := 1 / 16)
      (by norm_num) (fun j hj => bond_kinetic_small hL hMW' (hBb j hj)) x
    have hs : I5Compare.sL L * dirichletForm (fun j => B j / I5Compare.sL L) x =
        dirichletForm B x := by
      rw [← I5Compare.dirichletForm_smul]
      congr 1
      funext j
      have : I5Compare.sL L ≠ 0 := (show (0 : ℝ) < ell L by linarith [two_le_ell hL]).ne'
      field_simp
    rw [hs, hH] at h
    exact h
  rw [quadForm_add_smul, quadForm_tridiag_bond, hH, hxx]
  set A1 := ∑ i : Fin L, (U i + 2 * B i) * x i ^ 2
  set A2 := ∑ j ∈ range L, B j * (extZ x (j + 1) ^ 2 - extZ x j ^ 2)
  set A3 := dirichletForm B x
  have hσA : |σ * (A1 + A2 - A3)| ≤ 2 * (|A1| + |A2| + |A3|) := by
    rw [abs_mul]
    refine mul_le_mul hσ ?_ (abs_nonneg _) (by norm_num)
    exact (abs_sub _ _).trans (by linarith [abs_add_le A1 A2])
  have := neg_abs_le (σ * (A1 + A2 - A3))
  unfold bondK
  nlinarith

/-- **Thermal traces under the energy bound**:
`Tr e^{-t(H₀ + σ tridiag(U,B))} ≤ e^{tK} Tr e^{-(t/4) H₀}` for `|σ| ≤ 2`, `t ≥ 0`. -/
theorem trace_exp_bond_le (hL : 64 ≤ L) {f : ℝ → ℝ} {B' M' Λ' : ℝ} (hf : CellPot f B' M' Λ')
    (hML : 120 * M' ≤ (L : ℝ) ^ ((1 : ℝ) / 3)) (hΛL : 6 * Λ' ≤ (L : ℝ) ^ ((1 : ℝ) / 3))
    (U : Fin L → ℝ) (B : ℕ → ℝ) (hUB : ∀ i : Fin L, U i + 2 * B i = latticePot L f i)
    {MW : ℝ} (hBb : ∀ j < L, |B j| ≤ ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 * MW)
    (hMW : 64 * MW ≤ (L : ℝ) ^ ((1 : ℝ) / 3)) {σ : ℝ} (hσ : |σ| ≤ 2) {t : ℝ} (ht : 0 ≤ t) :
    trace (exp ((-t) • (paperEdgeOp L + σ • tridiag U B))) ≤
      Real.exp (t * bondK B') * trace (exp ((-(t / 4)) • paperEdgeOp L)) := by
  have hM : ((-t) • (paperEdgeOp L + σ • tridiag U B)).IsHermitian :=
    ((paperEdgeOp_isHermitian L).add ((isHermitian_tridiag U B).smul (IsSelfAdjoint.all σ))).smul
      (IsSelfAdjoint.all _)
  have hM' : ((-(t / 4)) • paperEdgeOp L).IsHermitian :=
    (paperEdgeOp_isHermitian L).smul (IsSelfAdjoint.all _)
  refine trace_exp_le_of_quadForm hM hM' fun x => ?_
  have h := energy_bond hL hf hML hΛL U B hUB hBb hMW hσ x
  rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hxx : 0 ≤ x ⬝ᵥ x := by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith

end MellinAveraging.BondNoise

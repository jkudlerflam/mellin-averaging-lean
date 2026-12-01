import Mathlib
import MellinAveraging.WhiteNoiseLimit.Decoupling
import MellinAveraging.WhiteNoiseLimit.LatticePrune

/-!
# The free trace bound `Tr e^{-sH₀} ≤ 4E^{3/2} + 1 + L e^{-sE}` (Weyl law by bracketing)

For the free edge operator `H₀ = paperEdgeOp L` we bound the thermal trace by a variational
(Dirichlet–Neumann bracketing) argument with no spectral asymptotics:

* cut the top `Rℓ` sites into `R` blocks of `ℓ` consecutive sites and let `P` be the projector
  onto the block-constant vectors (`blockProj`); `P` is symmetric, idempotent, of trace `R`;
* the discrete Poincaré inequality on a block (`block_poincare`) bounds the block variance by
  `ℓ²` times the block Dirichlet form, and the bond weights there are `≥ b_min`; below the blocks
  the confining potential is `≥ E` (`paperPot_ge_depth`); hence `H₀ ≥ E(1 - P)` as quadratic
  forms when `E ℓ² ≤ b_min` (`quadForm_ge_blockProj`);
* by `trace_exp_le_of_quadForm`, `Tr e^{-sH₀} ≤ Tr e^{-sE(1-P)} = R + (L - R) e^{-sE}`.

With `ℓ ≈ L^{1/3}/(2√E)` and `R ≈ E L^{1/3}/ℓ` this gives `R ≤ 4E^{3/2} + 1`
(`free_trace_le`), the Weyl law `N(E) ≲ E^{3/2}` of the Airy operator. Choosing `E = log L / s`
(`free_trace_le_log`): `Tr e^{-sH₀} ≤ 4(log L/s)^{3/2} + 2`, a power of `u = log₂ L` at
`s ∼ u^{-2/3}`.
-/

open Matrix NormedSpace Finset

noncomputable section

namespace MellinAveraging.WhiteNoiseLimit

open MellinAveraging.SAO

/-! ### Sums over blocks -/

lemma sum_range_mul_blocks (R ℓ : ℕ) (g : ℕ → ℝ) :
    ∑ q ∈ range (R * ℓ), g q = ∑ r ∈ range R, ∑ t ∈ range ℓ, g (r * ℓ + t) := by
  induction R with
  | zero => simp
  | succ R ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma blk_div {ℓ : ℕ} (hℓ : 0 < ℓ) (r t : ℕ) (ht : t < ℓ) : (r * ℓ + t) / ℓ = r := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hℓ, Nat.div_eq_of_lt ht, zero_add]

/-- Splitting a sum over the sites into the sites below the blocks and the `R` blocks of `ℓ`. -/
lemma sum_fin_blocks {L ℓ R : ℕ} (hRL : R * ℓ ≤ L) (f : ℕ → ℝ) :
    ∑ j : Fin L, f j = ∑ k ∈ range (L - R * ℓ), f k +
      ∑ r ∈ range R, ∑ t ∈ range ℓ, f (L - R * ℓ + (r * ℓ + t)) := by
  rw [Fin.sum_univ_eq_sum_range f L]
  conv_lhs => rw [show L = (L - R * ℓ) + R * ℓ by omega]
  rw [Finset.sum_range_add, sum_range_mul_blocks R ℓ (fun q => f (L - R * ℓ + q))]

/-! ### The discrete Poincaré inequality on a block -/

lemma telescope_block (y : ℕ → ℝ) (a t u : ℕ) (h : t ≤ u) :
    y (a + u) - y (a + t) = ∑ v ∈ Finset.Ico t u, (y (a + v + 1) - y (a + v)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_Ico_eq_sum_range, show t + n - t = n by omega]
  have := Finset.sum_range_sub (fun k => y (a + t + k)) n
  simp only [add_zero] at this
  rw [← add_assoc]
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1 <;> congr 1 <;> ring

lemma sq_diff_le_block (y : ℕ → ℝ) (a ℓ : ℕ) {t u : ℕ} (ht : t < ℓ) (hu : u < ℓ) :
    (y (a + t) - y (a + u)) ^ 2 ≤
      ℓ * ∑ v ∈ range (ℓ - 1), (y (a + v + 1) - y (a + v)) ^ 2 := by
  have key : ∀ t u, t ≤ u → u < ℓ → (y (a + u) - y (a + t)) ^ 2 ≤
      ℓ * ∑ v ∈ range (ℓ - 1), (y (a + v + 1) - y (a + v)) ^ 2 := by
    intro t u htu hu
    rw [telescope_block y a t u htu]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    have hsub : Finset.Ico t u ⊆ range (ℓ - 1) := by
      intro v hv
      rw [Finset.mem_Ico] at hv
      rw [Finset.mem_range]
      omega
    have hcard : ((Finset.Ico t u).card : ℝ) ≤ ℓ := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : u - t ≤ ℓ)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun v => (y (a + v + 1) - y (a + v)) ^ 2) fun v _ _ => sq_nonneg _
    have h0 : 0 ≤ ∑ v ∈ Finset.Ico t u, (y (a + v + 1) - y (a + v)) ^ 2 :=
      Finset.sum_nonneg fun v _ => sq_nonneg _
    exact mul_le_mul hcard hsum h0 (Nat.cast_nonneg _)
  rcases le_total t u with h | h
  · rw [← neg_sub, neg_sq]; exact key t u h hu
  · exact key u t h ht

/-- **Discrete Poincaré inequality on a block**: the variance of `ℓ` consecutive values is at most
`ℓ²` times the sum of the squared increments inside the block. -/
lemma block_poincare (y : ℕ → ℝ) (a ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∑ t ∈ range ℓ, (y (a + t) - (ℓ : ℝ)⁻¹ * ∑ u ∈ range ℓ, y (a + u)) ^ 2 ≤
      (ℓ : ℝ) ^ 2 * ∑ v ∈ range (ℓ - 1), (y (a + v + 1) - y (a + v)) ^ 2 := by
  set S := ∑ v ∈ range (ℓ - 1), (y (a + v + 1) - y (a + v)) ^ 2
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hpt : ∀ t ∈ range ℓ, (y (a + t) - (ℓ : ℝ)⁻¹ * ∑ u ∈ range ℓ, y (a + u)) ^ 2 ≤ ℓ * S := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    have hrw : y (a + t) - (ℓ : ℝ)⁻¹ * ∑ u ∈ range ℓ, y (a + u) =
        (ℓ : ℝ)⁻¹ * ∑ u ∈ range ℓ, (y (a + t) - y (a + u)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      field_simp
    rw [hrw, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := range ℓ) (f := fun u => y (a + t) - y (a + u))
    rw [Finset.card_range] at hcs
    have hb : ∑ u ∈ range ℓ, (y (a + t) - y (a + u)) ^ 2 ≤ ∑ _u ∈ range ℓ, (ℓ : ℝ) * S :=
      Finset.sum_le_sum fun u hu => sq_diff_le_block y a ℓ ht' (Finset.mem_range.mp hu)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hb
    have hinv : ((ℓ : ℝ)⁻¹) ^ 2 * (ℓ : ℝ) = (ℓ : ℝ)⁻¹ := by field_simp
    calc ((ℓ : ℝ)⁻¹) ^ 2 * (∑ u ∈ range ℓ, (y (a + t) - y (a + u))) ^ 2
        ≤ ((ℓ : ℝ)⁻¹) ^ 2 * ((ℓ : ℝ) * ∑ u ∈ range ℓ, (y (a + t) - y (a + u)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (ℓ : ℝ)⁻¹ * ∑ u ∈ range ℓ, (y (a + t) - y (a + u)) ^ 2 := by rw [← mul_assoc, hinv]
      _ ≤ (ℓ : ℝ)⁻¹ * ((ℓ : ℝ) * ((ℓ : ℝ) * S)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ℓ * S := by field_simp
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring_nf
  exact le_rfl

/-! ### The block projector -/

/-- The block-averaging projector on the top `Rℓ` sites (blocks of `ℓ` consecutive sites). -/
def blockProjN (L ℓ R : ℕ) (i j : ℕ) : ℝ :=
  if L - R * ℓ ≤ i ∧ L - R * ℓ ≤ j ∧ i < L ∧ j < L ∧
      (i - (L - R * ℓ)) / ℓ = (j - (L - R * ℓ)) / ℓ then (ℓ : ℝ)⁻¹ else 0

def blockProj (L ℓ R : ℕ) : Matrix (Fin L) (Fin L) ℝ := fun i j => blockProjN L ℓ R i j

variable {L ℓ R : ℕ}

lemma blockProjN_low (hℓ : 0 < ℓ) (hRL : R * ℓ ≤ L) {r t : ℕ} (hr : r < R) (ht : t < ℓ)
    (j : ℕ) : blockProjN L ℓ R (L - R * ℓ + (r * ℓ + t)) j =
      if L - R * ℓ ≤ j ∧ j < L ∧ (j - (L - R * ℓ)) / ℓ = r then (ℓ : ℝ)⁻¹ else 0 := by
  have hlt : L - R * ℓ + (r * ℓ + t) < L := by
    have : r * ℓ + t < R * ℓ := by
      calc r * ℓ + t < r * ℓ + ℓ := by omega
        _ = (r + 1) * ℓ := by ring
        _ ≤ R * ℓ := Nat.mul_le_mul_right _ hr
    omega
  have hdiv : (L - R * ℓ + (r * ℓ + t) - (L - R * ℓ)) / ℓ = r := by
    rw [Nat.add_sub_cancel_left]; exact blk_div hℓ r t ht
  unfold blockProjN
  rw [hdiv]
  by_cases h : L - R * ℓ ≤ j ∧ j < L ∧ (j - (L - R * ℓ)) / ℓ = r
  · rw [ite_eq_left ⟨by omega, h.1, hlt, h.2.1, h.2.2.symm⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ⟨h'.2.1, h'.2.2.2.1, h'.2.2.2.2.symm⟩), ite_eq_right h]

lemma blockProjN_high {k : ℕ} (hk : k < L - R * ℓ) (j : ℕ) : blockProjN L ℓ R k j = 0 := by
  unfold blockProjN
  rw [ite_eq_right (fun h => absurd h.1 (by omega))]

lemma blockProjN_symm (i j : ℕ) : blockProjN L ℓ R i j = blockProjN L ℓ R j i := by
  unfold blockProjN
  by_cases h : L - R * ℓ ≤ i ∧ L - R * ℓ ≤ j ∧ i < L ∧ j < L ∧
      (i - (L - R * ℓ)) / ℓ = (j - (L - R * ℓ)) / ℓ
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2.1, h'.1, h'.2.2.2.1, h'.2.2.1,
      h'.2.2.2.2.symm⟩)]

/-- Sum over the sites of a block indicator. -/
lemma sum_block_indicator (hℓ : 0 < ℓ) (hRL : R * ℓ ≤ L) {r : ℕ} (hr : r < R) (f : ℕ → ℝ) :
    ∑ j : Fin L, (if L - R * ℓ ≤ (j : ℕ) ∧ (j : ℕ) < L ∧ ((j : ℕ) - (L - R * ℓ)) / ℓ = r
        then f j else 0) = ∑ t ∈ range ℓ, f (L - R * ℓ + (r * ℓ + t)) := by
  rw [sum_fin_blocks hRL (fun k => if L - R * ℓ ≤ k ∧ k < L ∧ (k - (L - R * ℓ)) / ℓ = r
      then f k else 0)]
  have h1 : ∑ k ∈ range (L - R * ℓ), (if L - R * ℓ ≤ k ∧ k < L ∧ (k - (L - R * ℓ)) / ℓ = r
      then f k else 0) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [ite_eq_right (fun h => absurd h.1 (by have := Finset.mem_range.mp hk; omega))]
  rw [h1, zero_add, Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    rw [ite_eq_left]
    refine ⟨by omega, ?_, ?_⟩
    · have : r * ℓ + t < R * ℓ := by
        calc r * ℓ + t < r * ℓ + ℓ := by omega
          _ = (r + 1) * ℓ := by ring
          _ ≤ R * ℓ := Nat.mul_le_mul_right _ hr
      omega
    · rw [Nat.add_sub_cancel_left]; exact blk_div hℓ r t ht'
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    rw [ite_eq_right]
    rintro ⟨-, -, h⟩
    rw [Nat.add_sub_cancel_left, blk_div hℓ r' t ht'] at h
    exact hr' h
  · intro h; exact absurd (Finset.mem_range.mpr hr) h

lemma blockProj_mul_self (hℓ : 0 < ℓ) (hRL : R * ℓ ≤ L) :
    blockProj L ℓ R * blockProj L ℓ R = blockProj L ℓ R := by
  ext i j
  simp only [blockProj, Matrix.mul_apply]
  by_cases hi : L - R * ℓ ≤ (i : ℕ)
  · set r := ((i : ℕ) - (L - R * ℓ)) / ℓ
    have hr : r < R := by
      have : (i : ℕ) - (L - R * ℓ) < R * ℓ := by omega
      exact (Nat.div_lt_iff_lt_mul hℓ).mpr this
    obtain ⟨t, ht, hit⟩ : ∃ t, t < ℓ ∧ (i : ℕ) = L - R * ℓ + (r * ℓ + t) := by
      refine ⟨((i : ℕ) - (L - R * ℓ)) % ℓ, Nat.mod_lt _ hℓ, ?_⟩
      have h3 : r * ℓ + ((i : ℕ) - (L - R * ℓ)) % ℓ = (i : ℕ) - (L - R * ℓ) := by
        simp only [r]
        rw [Nat.mul_comm]
        exact Nat.div_add_mod _ _
      rw [h3]
      exact (Nat.add_sub_cancel' hi).symm
    have hrow : ∀ k : ℕ, blockProjN L ℓ R i k =
        if L - R * ℓ ≤ k ∧ k < L ∧ (k - (L - R * ℓ)) / ℓ = r then (ℓ : ℝ)⁻¹ else 0 := by
      intro k; rw [hit]; exact blockProjN_low hℓ hRL hr ht k
    have hsum : ∑ k : Fin L, blockProjN L ℓ R i k * blockProjN L ℓ R k j =
        ∑ k : Fin L, (if L - R * ℓ ≤ (k : ℕ) ∧ (k : ℕ) < L ∧ ((k : ℕ) - (L - R * ℓ)) / ℓ = r
          then (ℓ : ℝ)⁻¹ * blockProjN L ℓ R k j else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrow]
      split_ifs <;> simp
    have hbi := sum_block_indicator hℓ hRL hr (fun k => (ℓ : ℝ)⁻¹ * blockProjN L ℓ R k j)
    rw [hsum, hbi]
    have hcol : ∀ t' ∈ range ℓ, (ℓ : ℝ)⁻¹ * blockProjN L ℓ R (L - R * ℓ + (r * ℓ + t')) j =
        (ℓ : ℝ)⁻¹ * blockProjN L ℓ R i j := by
      intro t' ht'
      rw [blockProjN_low hℓ hRL hr (Finset.mem_range.mp ht') j, hrow j]
    rw [Finset.sum_congr rfl hcol, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    field_simp
  · have hhigh : ∀ k : ℕ, blockProjN L ℓ R i k = 0 := fun k => blockProjN_high (by omega) k
    simp [hhigh]

lemma blockProj_transpose : (blockProj L ℓ R)ᵀ = blockProj L ℓ R := by
  ext i j
  simp only [blockProj, transpose_apply]
  exact blockProjN_symm _ _

lemma trace_blockProj (hℓ : 0 < ℓ) (hRL : R * ℓ ≤ L) : trace (blockProj L ℓ R) = R := by
  simp only [Matrix.trace, Matrix.diag, blockProj]
  have h := sum_fin_blocks hRL (fun k => blockProjN L ℓ R k k)
  rw [h]
  have h1 : ∑ k ∈ range (L - R * ℓ), blockProjN L ℓ R k k = 0 :=
    Finset.sum_eq_zero fun k hk => blockProjN_high (Finset.mem_range.mp hk) k
  rw [h1, zero_add]
  have h2 : ∀ r ∈ range R, ∑ t ∈ range ℓ, blockProjN L ℓ R (L - R * ℓ + (r * ℓ + t))
      (L - R * ℓ + (r * ℓ + t)) = 1 := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    rw [Finset.sum_congr rfl fun t ht => by
      rw [blockProjN_low hℓ hRL hr' (Finset.mem_range.mp ht)]]
    have : ∀ t ∈ range ℓ, (if L - R * ℓ ≤ L - R * ℓ + (r * ℓ + t) ∧
        L - R * ℓ + (r * ℓ + t) < L ∧
        (L - R * ℓ + (r * ℓ + t) - (L - R * ℓ)) / ℓ = r then (ℓ : ℝ)⁻¹ else 0) = (ℓ : ℝ)⁻¹ := by
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [ite_eq_left]
      refine ⟨by omega, ?_, by rw [Nat.add_sub_cancel_left]; exact blk_div hℓ r t ht'⟩
      have : r * ℓ + t < R * ℓ := by
        calc r * ℓ + t < r * ℓ + ℓ := by omega
          _ = (r + 1) * ℓ := by ring
          _ ≤ R * ℓ := Nat.mul_le_mul_right _ hr'
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    field_simp
  rw [Finset.sum_congr rfl h2]
  simp

/-- `exp(a P) = 1 + (e^a - 1) P` for an idempotent `P`. -/
lemma exp_smul_idempotent {P : Matrix (Fin L) (Fin L) ℝ} (hP : P * P = P) (a : ℝ) :
    exp (a • P) = 1 + (Real.exp a - 1) • P := by
  have hpow : ∀ n : ℕ, P ^ (n + 1) = P := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, hP]
  ext i j
  have hs := hasSum_exp_apply_real (a • P) i j
  have hs2 : HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * ((a • P) ^ n) i j)
      ((1 : Matrix (Fin L) (Fin L) ℝ) i j + (Real.exp a - 1) * P i j) := by
    have e1 := (hasSum_exp_real a).mul_right (P i j)
    have e2 : HasSum (fun n : ℕ => if n = 0 then (1 : Matrix (Fin L) (Fin L) ℝ) i j - P i j
        else 0) ((1 : Matrix (Fin L) (Fin L) ℝ) i j - P i j) := hasSum_ite_eq 0 _
    convert e1.add e2 using 1
    · funext n
      rcases n with _ | n
      · simp
      · rw [smul_pow, hpow n, Matrix.smul_apply, smul_eq_mul, ite_eq_right (Nat.succ_ne_zero n),
          add_zero]
        ring
    · ring
  rw [hs.unique hs2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-! ### The quadratic form of `1 - P` and the bracketing bound -/

/-- `xᵀ(1 - P)x` is the energy of `x` below the blocks plus the block variances. -/
lemma quadForm_one_sub_blockProj (hℓ : 0 < ℓ) (hRL : R * ℓ ≤ L) (x : Fin L → ℝ) :
    x ⬝ᵥ ((1 - blockProj L ℓ R) *ᵥ x) = ∑ k ∈ range (L - R * ℓ), extZ x k ^ 2 +
      ∑ r ∈ range R, ∑ t ∈ range ℓ, (extZ x (L - R * ℓ + (r * ℓ + t)) -
        (ℓ : ℝ)⁻¹ * ∑ u ∈ range ℓ, extZ x (L - R * ℓ + (r * ℓ + u))) ^ 2 := by
  set A := L - R * ℓ
  set Pxe : ℕ → ℝ := fun k => ∑ j : Fin L, blockProjN L ℓ R k j * extZ x j with hPxe
  have hdot : x ⬝ᵥ ((1 - blockProj L ℓ R) *ᵥ x) =
      ∑ j : Fin L, extZ x j * (extZ x j - Pxe j) := by
    rw [sub_mulVec, one_mulVec]
    simp only [dotProduct, Pi.sub_apply, mulVec, blockProj, hPxe, extZ_coe]
  have hlow : ∀ r ∈ range R, ∀ t ∈ range ℓ, Pxe (A + (r * ℓ + t)) =
      (ℓ : ℝ)⁻¹ * ∑ u ∈ range ℓ, extZ x (A + (r * ℓ + u)) := by
    intro r hr t ht
    have hr' := Finset.mem_range.mp hr
    have ht' := Finset.mem_range.mp ht
    simp only [hPxe]
    have hrow : ∀ j : Fin L, blockProjN L ℓ R (A + (r * ℓ + t)) j * extZ x j =
        if A ≤ (j : ℕ) ∧ (j : ℕ) < L ∧ ((j : ℕ) - A) / ℓ = r
          then (ℓ : ℝ)⁻¹ * extZ x j else 0 := by
      intro j
      rw [blockProjN_low hℓ hRL hr' ht' j]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => hrow j]
    have := sum_block_indicator hℓ hRL hr' (fun k => (ℓ : ℝ)⁻¹ * extZ x k)
    rw [this, Finset.mul_sum]
  rw [hdot, sum_fin_blocks hRL (fun k => extZ x k * (extZ x k - Pxe k))]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have : Pxe k = 0 := by
      simp only [hPxe]
      exact Finset.sum_eq_zero fun j _ => by
        rw [blockProjN_high (Finset.mem_range.mp hk), zero_mul]
    rw [this, sub_zero, sq]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_congr rfl fun t ht => by rw [hlow r hr t ht]]
    set m := (ℓ : ℝ)⁻¹ * ∑ u ∈ range ℓ, extZ x (A + (r * ℓ + u))
    have hsum : ∑ t ∈ range ℓ, extZ x (A + (r * ℓ + t)) = ℓ * m := by
      simp only [m]
      have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
      field_simp
    have h1 : ∑ t ∈ range ℓ, extZ x (A + (r * ℓ + t)) * (extZ x (A + (r * ℓ + t)) - m) -
        ∑ t ∈ range ℓ, (extZ x (A + (r * ℓ + t)) - m) ^ 2 =
        m * ∑ t ∈ range ℓ, extZ x (A + (r * ℓ + t)) - ℓ * m * m := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ t ∈ range ℓ, extZ x (A + (r * ℓ + t)) * (extZ x (A + (r * ℓ + t)) - m) -
          (extZ x (A + (r * ℓ + t)) - m) ^ 2 = m * extZ x (A + (r * ℓ + t)) - m * m :=
        fun t _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsum] at h1
    have : m * (ℓ * m) - ℓ * m * m = 0 := by ring
    linarith

/-- **Bracketing**: if the bond weights in the blocks are `≥ b_min`, `E ℓ² ≤ b_min`, and the
confining potential below the blocks is `≥ E`, then `H₀ ≥ E (1 - P)` as quadratic forms. -/
theorem quadForm_ge_blockProj (hℓ : 0 < ℓ) (hRL : R * ℓ ≤ L) {E bmin : ℝ} (hE : 0 ≤ E)
    (hbpos : 0 < bmin) (hb : ∀ j, L - R * ℓ ≤ j → j + 1 < L → bmin ≤ paperBond L j)
    (hEb : E * (ℓ : ℝ) ^ 2 ≤ bmin)
    (hW : ∀ k : Fin L, (k : ℕ) < L - R * ℓ → E ≤ paperPot L k) (x : Fin L → ℝ) :
    E * (x ⬝ᵥ ((1 - blockProj L ℓ R) *ᵥ x)) ≤ x ⬝ᵥ (paperEdgeOp L *ᵥ x) := by
  set A := L - R * ℓ
  rw [quadForm_one_sub_blockProj hℓ hRL, paperEdgeOp_quadForm]
  set Δ : ℕ → ℝ := fun j => extZ x (j + 1) - extZ x j with hΔ
  -- (a) below the blocks: the confining potential
  have hWsum : E * ∑ k ∈ range A, extZ x k ^ 2 ≤ ∑ i, paperPot L i * x i ^ 2 := by
    have h := sum_fin_blocks hRL (fun k => extZ (paperPot L) k * extZ x k ^ 2)
    have hc : ∑ i : Fin L, paperPot L i * x i ^ 2 =
        ∑ i : Fin L, extZ (paperPot L) i * extZ x i ^ 2 := by
      simp [extZ_coe]
    rw [hc, h]
    have hblk : 0 ≤ ∑ r ∈ range R, ∑ t ∈ range ℓ, extZ (paperPot L) (A + (r * ℓ + t)) *
        extZ x (A + (r * ℓ + t)) ^ 2 :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ =>
        mul_nonneg (LatticePrune.extZ_paperPot_nonneg _ _) (sq_nonneg _)
    have hlow : E * ∑ k ∈ range A, extZ x k ^ 2 ≤
        ∑ k ∈ range A, extZ (paperPot L) k * extZ x k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hkL : k < L := by omega
      have : extZ (paperPot L) k = paperPot L ⟨k, hkL⟩ := by simp [extZ, hkL]
      rw [this]
      exact mul_le_mul_of_nonneg_right (hW ⟨k, hkL⟩ hk') (sq_nonneg _)
    linarith
  -- (b) inside the blocks: Poincaré and the bond weights
  have hpoinc : ∑ r ∈ range R, ∑ t ∈ range ℓ, (extZ x (A + (r * ℓ + t)) -
      (ℓ : ℝ)⁻¹ * ∑ u ∈ range ℓ, extZ x (A + (r * ℓ + u))) ^ 2 ≤
      (ℓ : ℝ) ^ 2 * ∑ q ∈ range (R * ℓ), (if A + q + 1 < L then Δ (A + q) ^ 2 else 0) := by
    rw [sum_range_mul_blocks R ℓ, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    have hP := block_poincare (extZ x) (A + r * ℓ) ℓ hℓ
    simp only [add_assoc] at hP
    refine hP.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsub : ∑ v ∈ range (ℓ - 1), (extZ x (A + (r * ℓ + (v + 1))) - extZ x (A + (r * ℓ + v))) ^ 2 ≤
        ∑ v ∈ range ℓ, (if A + (r * ℓ + v) + 1 < L then Δ (A + (r * ℓ + v)) ^ 2 else 0) := by
      have hle : ∀ v ∈ range (ℓ - 1), (extZ x (A + (r * ℓ + (v + 1))) - extZ x (A + (r * ℓ + v))) ^ 2 =
          (if A + (r * ℓ + v) + 1 < L then Δ (A + (r * ℓ + v)) ^ 2 else 0) := by
        intro v hv
        have hv' := Finset.mem_range.mp hv
        have hlt : A + (r * ℓ + v) + 1 < L := by
          have : r * ℓ + v + 1 < R * ℓ := by
            calc r * ℓ + v + 1 < r * ℓ + ℓ := by omega
              _ = (r + 1) * ℓ := by ring
              _ ≤ R * ℓ := Nat.mul_le_mul_right _ hr'
          omega
        rw [ite_eq_left hlt]
        simp only [hΔ]
        congr 2
      rw [Finset.sum_congr rfl hle]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        fun v _ _ => by split_ifs <;> positivity
    refine hsub.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show A + (r * ℓ + v) = A + (r * ℓ + v) by rfl]
  have hbonds : ∑ q ∈ range (R * ℓ), (if A + q + 1 < L then Δ (A + q) ^ 2 else 0) ≤
      bmin⁻¹ * dirichletForm (paperBond L) x := by
    unfold dirichletForm
    have hsplit : ∑ j ∈ range L, paperBond L j * (extZ x j - extZ x (j + 1)) ^ 2 =
        ∑ j ∈ range A, paperBond L j * (extZ x j - extZ x (j + 1)) ^ 2 +
          ∑ q ∈ range (R * ℓ), paperBond L (A + q) * (extZ x (A + q) - extZ x (A + q + 1)) ^ 2 := by
      rw [← Finset.sum_range_add]
      congr 2
      omega
    rw [hsplit, mul_add]
    have h0 : 0 ≤ bmin⁻¹ * ∑ x_1 ∈ range A,
        paperBond L x_1 * (extZ x x_1 - extZ x (x_1 + 1)) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hbpos.le) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (paperBond_nonneg L j) (sq_nonneg _))
    have h1 : ∑ q ∈ range (R * ℓ), (if A + q + 1 < L then Δ (A + q) ^ 2 else 0) ≤
        bmin⁻¹ * ∑ q ∈ range (R * ℓ),
          paperBond L (A + q) * (extZ x (A + q) - extZ x (A + q + 1)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      split_ifs with hlt
      · have hbq := hb (A + q) (by omega) hlt
        have hsq : Δ (A + q) ^ 2 = (extZ x (A + q) - extZ x (A + q + 1)) ^ 2 := by
          simp only [hΔ]; ring
        rw [hsq]
        rw [← mul_assoc]
        have : 1 ≤ bmin⁻¹ * paperBond L (A + q) := by
          rw [inv_mul_eq_div, one_le_div hbpos]; exact hbq
        nlinarith [sq_nonneg (extZ x (A + q) - extZ x (A + q + 1))]
      · exact mul_nonneg (inv_nonneg.mpr hbpos.le)
          (mul_nonneg (paperBond_nonneg L _) (sq_nonneg _))
    linarith
  have hD0 : 0 ≤ dirichletForm (paperBond L) x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (paperBond_nonneg L j) (sq_nonneg _)
  have hfin : E * (∑ r ∈ range R, ∑ t ∈ range ℓ, (extZ x (A + (r * ℓ + t)) -
      (ℓ : ℝ)⁻¹ * ∑ u ∈ range ℓ, extZ x (A + (r * ℓ + u))) ^ 2) ≤
      dirichletForm (paperBond L) x := by
    have h1 := mul_le_mul_of_nonneg_left (hpoinc.trans
      (mul_le_mul_of_nonneg_left hbonds (by positivity))) hE
    have h2 : E * ((ℓ : ℝ) ^ 2 * (bmin⁻¹ * dirichletForm (paperBond L) x)) ≤
        dirichletForm (paperBond L) x := by
      have : E * (ℓ : ℝ) ^ 2 * bmin⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hbpos]; exact hEb
      calc E * ((ℓ : ℝ) ^ 2 * (bmin⁻¹ * dirichletForm (paperBond L) x))
          = (E * (ℓ : ℝ) ^ 2 * bmin⁻¹) * dirichletForm (paperBond L) x := by ring
        _ ≤ 1 * dirichletForm (paperBond L) x := mul_le_mul_of_nonneg_right this hD0
        _ = _ := one_mul _
    exact h1.trans h2
  rw [mul_add]
  linarith

/-- **The bracketing trace bound**: `Tr e^{-sH₀} ≤ R + L e^{-sE}`. -/
theorem trace_exp_free_le_blocks (hℓ : 0 < ℓ) (hRL : R * ℓ ≤ L) {s E bmin : ℝ} (hs : 0 ≤ s)
    (hE : 0 ≤ E) (hbpos : 0 < bmin)
    (hb : ∀ j, L - R * ℓ ≤ j → j + 1 < L → bmin ≤ paperBond L j)
    (hEb : E * (ℓ : ℝ) ^ 2 ≤ bmin)
    (hW : ∀ k : Fin L, (k : ℕ) < L - R * ℓ → E ≤ paperPot L k) :
    trace (exp ((-s) • paperEdgeOp L)) ≤ R + L * Real.exp (-(s * E)) := by
  set P := blockProj L ℓ R
  have hPh : P.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, blockProj_transpose]
  have hM := (paperEdgeOp_isHermitian L).smul (IsSelfAdjoint.all (-s))
  have hM' : ((-(s * E)) • (1 - P)).IsHermitian :=
    (isHermitian_one.sub hPh).smul (IsSelfAdjoint.all _)
  have hle := trace_exp_le_of_quadForm (C := 0) hM hM' fun x => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have := quadForm_ge_blockProj hℓ hRL hE hbpos hb hEb hW x
    simp only [zero_mul, add_zero]
    nlinarith
  rw [Real.exp_zero, one_mul] at hle
  have hsplitM : (-(s * E)) • (1 - P) =
      (-(s * E)) • (1 : Matrix (Fin L) (Fin L) ℝ) + (s * E) • P := by
    rw [smul_sub, sub_eq_add_neg, ← neg_smul, neg_neg]
  have htr : trace (exp ((-(s * E)) • (1 - P))) =
      R * (1 - Real.exp (-(s * E))) + L * Real.exp (-(s * E)) := by
    rw [hsplitM, exp_smul_one_add_real, exp_smul_idempotent (blockProj_mul_self hℓ hRL),
      trace_smul, trace_add, trace_one, trace_smul, trace_blockProj hℓ hRL, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul]
    have he : Real.exp (-(s * E)) * Real.exp (s * E) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (R : ℝ) * he
  have h1 : 0 ≤ Real.exp (-(s * E)) := (Real.exp_pos _).le
  have h3 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h4 : (R : ℝ) * (1 - Real.exp (-(s * E))) ≤ R := by nlinarith
  linarith

/-! ### The choice of the blocks -/

open LatticePrune in
lemma rpow_two_thirds_eq (L : ℕ) : (L : ℝ) ^ ((2 : ℝ) / 3) = ell L ^ 4 := by
  rw [show (2 : ℝ) / 3 = ((1 : ℝ) / 3) * (2 : ℕ) by norm_num, Real.rpow_mul (Nat.cast_nonneg _),
    Real.rpow_natCast, rpow_third_eq]
  ring

open LatticePrune in
/-- **The free trace bound (Weyl law by bracketing)**: for `E ≥ 1` with `4(E+1) ≤ L^{2/3}` and
`s ≥ 0`, `Tr e^{-sH₀} ≤ 4E√E + 1 + L e^{-sE}`. -/
theorem free_trace_le (L : ℕ) {s E : ℝ} (hs : 0 ≤ s) (hE : 1 ≤ E)
    (hL : 4 * (E + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3)) :
    trace (exp ((-s) • paperEdgeOp L)) ≤ 4 * E * √E + 1 + L * Real.exp (-(s * E)) := by
  rw [rpow_two_thirds_eq] at hL
  set e := ell L with he
  have he0 : 0 ≤ e := ell_nonneg L
  have he6 : e ^ 6 = L := ell_pow_six L
  have hsE : 0 < √E := Real.sqrt_pos.mpr (by linarith)
  have hsE2 : √E ^ 2 = E := Real.sq_sqrt (by linarith)
  have he4 : 8 ≤ e ^ 4 := by linarith
  have hepos : 0 < e := by
    rcases he0.lt_or_eq with h | h
    · exact h
    · rw [← h] at he4; norm_num at he4
  -- the block length
  set x₀ := e ^ 2 / (2 * √E) with hx₀
  have hx₀1 : 1 ≤ x₀ := by
    rw [hx₀, le_div_iff₀ (by positivity), one_mul]
    nlinarith [sq_nonneg (e ^ 2 - 2 * √E)]
  set ℓ := ⌊x₀⌋₊ with hℓdef
  have hℓpos : 0 < ℓ := Nat.floor_pos.mpr hx₀1
  have hℓle : (ℓ : ℝ) ≤ x₀ := Nat.floor_le (by linarith)
  have hℓge : x₀ / 2 ≤ ℓ := by
    have h1 := Nat.lt_floor_add_one x₀
    have h2 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓpos
    linarith
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓpos
  -- the number of blocks
  set R := ⌈E * e ^ 2 / ℓ⌉₊ with hRdef
  have hRge : E * e ^ 2 / ℓ ≤ R := Nat.le_ceil _
  have hRlt : (R : ℝ) < E * e ^ 2 / ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hRℓge : E * e ^ 2 ≤ (R : ℝ) * ℓ := by
    have := mul_le_mul_of_nonneg_right hRge hℓ0.le
    rwa [div_mul_cancel₀ _ hℓ0.ne'] at this
  have hx₀le : x₀ ≤ e ^ 2 / 2 := by
    rw [hx₀]
    have : (2 : ℝ) ≤ 2 * √E := by
      have := Real.one_le_sqrt.mpr hE
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) this
  have hRℓle : (R : ℝ) * ℓ ≤ (E + 1) * e ^ 2 := by
    have := mul_lt_mul_of_pos_right hRlt hℓ0
    rw [add_mul, div_mul_cancel₀ _ hℓ0.ne', one_mul] at this
    nlinarith
  have hRℓL4 : 4 * ((R : ℝ) * ℓ) ≤ L := by
    rw [← he6]
    have : 4 * ((E + 1) * e ^ 2) ≤ e ^ 6 := by
      have := mul_le_mul_of_nonneg_right hL (sq_nonneg e)
      nlinarith
    linarith
  have hRL : R * ℓ ≤ L := by
    have : ((R * ℓ : ℕ) : ℝ) ≤ L := by push_cast; nlinarith
    exact_mod_cast this
  -- the hypotheses of the bracketing bound
  have hb : ∀ j, L - R * ℓ ≤ j → j + 1 < L → e ^ 4 / 2 ≤ paperBond L j := by
    intro j hj _
    apply paperBond_far
    have : ((L - R * ℓ : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.cast_sub hRL] at this
    push_cast at this
    linarith
  have hEb : E * (ℓ : ℝ) ^ 2 ≤ e ^ 4 / 2 := by
    have h1 : (ℓ : ℝ) ^ 2 ≤ x₀ ^ 2 := pow_le_pow_left₀ hℓ0.le hℓle 2
    have h2 : x₀ ^ 2 = e ^ 4 / (4 * E) := by
      rw [hx₀, div_pow, mul_pow, hsE2]; ring
    rw [h2] at h1
    have h3 : E * (e ^ 4 / (4 * E)) = e ^ 4 / 4 := by field_simp
    nlinarith
  have hW : ∀ k : Fin L, (k : ℕ) < L - R * ℓ → E ≤ paperPot L k := by
    intro k hk
    refine le_trans ?_ (paperPot_ge_depth L k)
    have hLpos : (0 : ℝ) < L := by rw [← he6]; positivity
    have hpow : (L : ℝ) ^ (-(1 : ℝ) / 3) = (e ^ 2)⁻¹ := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hLpos.le, rpow_third_eq]
    rw [hpow]
    have hk' : (k : ℝ) + 1 ≤ L - (R : ℝ) * ℓ := by
      have : (k : ℕ) + 1 ≤ L - R * ℓ := hk
      have h2 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ ((L - R * ℓ : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hRL] at h2
      push_cast at h2
      linarith
    have : E * e ^ 2 ≤ (L : ℝ) - 1 - k := by linarith
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hmain := trace_exp_free_le_blocks hℓpos hRL hs (by linarith) (by positivity) hb hEb hW
  -- the count of blocks
  have hRbound : (R : ℝ) ≤ 4 * E * √E + 1 := by
    have h1 : E * e ^ 2 / ℓ ≤ E * e ^ 2 / (x₀ / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hℓge
    have h2 : E * e ^ 2 / (x₀ / 2) = 4 * E * √E := by
      rw [hx₀]; field_simp; norm_num
    linarith
  linarith

/-- **The free trace bound with `E = max(1, log L / s)`**: `Tr e^{-sH₀} ≤ 4E√E + 2`. -/
theorem free_trace_le_log (L : ℕ) (hL1 : 1 ≤ L) {s : ℝ} (hs : 0 < s)
    (hL : 4 * (max 1 (Real.log L / s) + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3)) :
    trace (exp ((-s) • paperEdgeOp L)) ≤
      4 * max 1 (Real.log L / s) * √(max 1 (Real.log L / s)) + 2 := by
  set E := max 1 (Real.log L / s)
  have h := free_trace_le L hs.le (le_max_left _ _) hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hexp : (L : ℝ) * Real.exp (-(s * E)) ≤ 1 := by
    have h1 : Real.log L ≤ s * E := by
      have := le_max_right 1 (Real.log L / s)
      rw [div_le_iff₀ hs] at this
      linarith
    have h2 : Real.exp (-(s * E)) ≤ (L : ℝ)⁻¹ := by
      have h3 : Real.exp (-(s * E)) ≤ Real.exp (-Real.log L) := Real.exp_le_exp.mpr (by linarith)
      rwa [Real.exp_neg (Real.log L), Real.exp_log hLpos] at h3
    calc (L : ℝ) * Real.exp (-(s * E)) ≤ L * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h2 hLpos.le
      _ = 1 := mul_inv_cancel₀ hLpos.ne'
  linarith

end MellinAveraging.WhiteNoiseLimit

end

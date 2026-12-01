import Mathlib
import MellinAveraging.BandWhite.FreeKernel

/-!
# Single-loop Trotter path sums of the free operator (`notes/band_white/PROOF.md` §6.3)

For one loop (`nb = 1`) of time `t` with `m` Trotter slices, `K = e^{-(t/m)H₀}`:

    loopG L t m i   = Σ_P w(P) ℓ_i(P)²,
    loopD L t m i j = Σ_P w(P) (ℓ_i(P) - ℓ_j(P))²,

`w = I4.fkW`, `ℓ = I4.fkL`. Exact reduction to single paths (`loopG_eq`, `loopD_eq`) and the
two-point formula (`loopG_eq_kernel`):

    loopG L t m i = (t/m)² Σ_{r,r' < m} e^{-dτH₀}(i,i) e^{-(m-d)τH₀}(i,i),  d = |r - r'|, τ = t/m.
-/

open Finset Matrix NormedSpace Real
open MellinAveraging.WhiteNoiseLimit MellinAveraging.SAO

namespace MellinAveraging.BandWhite

noncomputable section

/-- Single-loop second occupation moment `Σ_P w(P) ℓ_i(P)²` (loop time `t`, `m` slices). -/
def loopG (L : ℕ) (t : ℝ) (m : ℕ) (i : Fin L) : ℝ :=
  ∑ P : Fin 1 → Fin (m + 1) → Fin L,
    I4.fkW (paperEdgeOp L) (fun _ => t) m P * I4.fkL (fun _ => t) m P i ^ 2

/-- Single-loop occupation-difference moment `Σ_P w(P) (ℓ_i(P) - ℓ_j(P))²`. -/
def loopD (L : ℕ) (t : ℝ) (m : ℕ) (i j : Fin L) : ℝ :=
  ∑ P : Fin 1 → Fin (m + 1) → Fin L, I4.fkW (paperEdgeOp L) (fun _ => t) m P *
    (I4.fkL (fun _ => t) m P i - I4.fkL (fun _ => t) m P j) ^ 2

/-- The time distance `|r - r'|` of two slices. -/
def tdist {m : ℕ} (r r' : Fin m) : ℕ := if r ≤ r' then (r' : ℕ) - r else (r : ℕ) - r'

lemma tdist_lt {m : ℕ} (r r' : Fin m) : tdist r r' < m := by
  unfold tdist; split_ifs <;> omega

lemma sum_fin_one {N m : ℕ} (F : (Fin 1 → Fin (m + 1) → Fin N) → ℝ) :
    ∑ P, F P = ∑ p : Fin (m + 1) → Fin N, F (fun _ => p) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (m + 1) → Fin N)) _ _ fun P => ?_
  congr 1
  funext a
  rw [Subsingleton.elim a 0]
  rfl

lemma fkW_const {N m : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (p : Fin (m + 1) → Fin N) :
    I4.fkW H (fun _ : Fin 1 => t) m (fun _ : Fin 1 => p) = cw (I4.sliceK H (t / m)) p := by
  unfold I4.fkW cw; rw [Fin.prod_univ_one]

lemma fkL_const {N m : ℕ} (t : ℝ) (p : Fin (m + 1) → Fin N) (i : Fin N) :
    I4.fkL (fun _ : Fin 1 => t) m (fun _ : Fin 1 => p) i = t / m * pocc p i := by
  unfold I4.fkL; rw [Fin.sum_univ_one]; rfl

lemma fkW_paper_nonneg {L : ℕ} {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (P : Fin 1 → Fin (m + 1) → Fin L) :
    0 ≤ I4.fkW (paperEdgeOp L) (fun _ => t) m P := by
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h
    unfold I4.fkW
    exact Finset.prod_nonneg fun a _ => (P a 0).elim0
  · exact I4.fkW_nonneg (paperEdgeOp_offdiag L h) (fun _ => ht) m P

lemma loopG_eq (L : ℕ) (t : ℝ) (m : ℕ) (i : Fin L) :
    loopG L t m i = (t / m) ^ 2 * ∑ p : Fin (m + 1) → Fin L,
      cw (I4.sliceK (paperEdgeOp L) (t / m)) p * (pocc p i * pocc p i) := by
  unfold loopG
  rw [sum_fin_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fkW_const, fkL_const]
  ring

lemma loopD_eq (L : ℕ) (t : ℝ) (m : ℕ) (i j : Fin L) :
    loopD L t m i j = (t / m) ^ 2 * ∑ p : Fin (m + 1) → Fin L,
      cw (I4.sliceK (paperEdgeOp L) (t / m)) p * (pocc p i - pocc p j) ^ 2 := by
  unfold loopD
  rw [sum_fin_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fkW_const, fkL_const, fkL_const]
  ring

lemma sum_cw_pocc_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) {m : ℕ}
    (x : ι) :
    ∑ p : Fin (m + 1) → ι, cw K p * (pocc p x * pocc p x) =
      ∑ r : Fin m, ∑ r' : Fin m, (K ^ tdist r r') x x * (K ^ (m - tdist r r')) x x := by
  rw [sum_cw_pocc_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  unfold tdist
  split_ifs <;> rfl

lemma sliceK_pow (L : ℕ) (τ : ℝ) (g : ℕ) :
    (I4.sliceK (paperEdgeOp L) τ) ^ g = exp ((-((g : ℝ) * τ)) • paperEdgeOp L) :=
  exp_smul_pow _ τ g

/-- **The two-point formula on the free operator**:
`loopG = (t/m)² Σ_{r,r'} e^{-dτH₀}(i,i) e^{-(m-d)τH₀}(i,i)`, `d = |r - r'|`, `τ = t/m`. -/
theorem loopG_eq_kernel (L : ℕ) (t : ℝ) (m : ℕ) (i : Fin L) :
    loopG L t m i = (t / m) ^ 2 * ∑ r : Fin m, ∑ r' : Fin m,
      exp ((-((tdist r r' : ℝ) * (t / m))) • paperEdgeOp L) i i *
        exp ((-(((m - tdist r r' : ℕ) : ℝ) * (t / m))) • paperEdgeOp L) i i := by
  rw [loopG_eq, sum_cw_pocc_sq_eq]
  simp only [sliceK_pow]

lemma loopD_le_loopG (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (i j : Fin L) :
    loopD L t m i j ≤ 2 * loopG L t m i + 2 * loopG L t m j := by
  unfold loopD loopG
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  have hw := fkW_paper_nonneg ht m P
  have h : (I4.fkL (fun _ => t) m P i - I4.fkL (fun _ => t) m P j) ^ 2 ≤
      2 * I4.fkL (fun _ => t) m P i ^ 2 + 2 * I4.fkL (fun _ => t) m P j ^ 2 := by
    nlinarith [sq_nonneg (I4.fkL (fun _ => t) m P i + I4.fkL (fun _ => t) m P j)]
  nlinarith [mul_le_mul_of_nonneg_left h hw]

lemma loopG_nonneg (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (i : Fin L) : 0 ≤ loopG L t m i :=
  Finset.sum_nonneg fun P _ => mul_nonneg (fkW_paper_nonneg ht m P) (sq_nonneg _)

lemma loopD_nonneg (L : ℕ) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (i j : Fin L) : 0 ≤ loopD L t m i j :=
  Finset.sum_nonneg fun P _ => mul_nonneg (fkW_paper_nonneg ht m P) (sq_nonneg _)

/-! ### Small summation helpers -/

lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (m : ℕ) :
    ∑ g ∈ Finset.Icc 1 m, f g = ∑ g ∈ Finset.range m, f (g + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- `Σ_{g<m} f(m - g) = Σ_{g=1}^{m} f(g)`. -/
lemma sum_range_reflect_Icc (f : ℕ → ℝ) (m : ℕ) :
    ∑ g ∈ Finset.range m, f (m - g) = ∑ g ∈ Finset.Icc 1 m, f g := by
  rw [sum_Icc_one_eq_sum_range, ← Finset.sum_range_reflect (fun g => f (g + 1)) m]
  refine Finset.sum_congr rfl fun g hg => ?_
  have := Finset.mem_range.mp hg
  congr 1
  omega

/-- `Σ_{g<m} f(g) ≤ f(0) + Σ_{g=1}^{m} f(g)` for `f ≥ 0`. -/
lemma sum_range_le_zero_add_Icc (f : ℕ → ℝ) (hf : ∀ g, 0 ≤ f g) (m : ℕ) :
    ∑ g ∈ Finset.range m, f g ≤ f 0 + ∑ g ∈ Finset.Icc 1 m, f g := by
  rw [sum_Icc_one_eq_sum_range]
  rcases m with _ | m
  · simp [hf 0]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ (fun g => f (g + 1))]
    linarith [hf (m + 1)]

end

end MellinAveraging.BandWhite

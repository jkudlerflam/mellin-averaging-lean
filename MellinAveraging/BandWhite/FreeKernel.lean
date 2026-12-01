import Mathlib
import MellinAveraging.WhiteNoiseLimit.PaperOperator
import MellinAveraging.I4.FKBound
import MellinAveraging.BandWhite.FreeKernelCycle
import MellinAveraging.BandWhite.FreeKernelPaths

/-!
# The free heat kernel: domination by the homogeneous cycle (`notes/band_white/PROOF.md` §6.1–6.2)

`H₀ = paperEdgeOp L = 2L^{2/3} - B`, `B = tridiag(0, h)`, `h_j = L^{1/6}√(j+1) ≤ L^{2/3}`. Embed
`Fin L ↪ ℤ/(L+1)` (`cycEmb`); then `0 ≤ B(i,j) ≤ L^{2/3} A(ι i, ι j)` (`A` = cycle adjacency; the
missing wrap-around bond only helps), hence entrywise `B^k ≤ L^{2k/3} A^k` and

    0 ≤ e^{-sH₀}(i,j) = e^{-2sL^{2/3}} e^{sB}(i,j) ≤ e^{-2sL^{2/3}} e^{sL^{2/3}A}(ι i, ι j)
      = e^{-s Hom}(ι i, ι j) = κ_s(i - j)                       (`exp_paperEdgeOp_nonneg_le_cycKer`)

with the explicit DFT kernel `cycKer` (`FreeKernelCycle.lean`). Re-exported kernel bounds:
`cycKer_zero_le` (`κ_s(0) ≤ 1/(L+1) + (π/(8sL^{2/3}))^{1/2}`) and `cycKer_le_gauss`
(`κ_s(n) ≤ 2e^{-|n|ξ + 2sL^{2/3}(cosh ξ - 1)}`, `ξ ≥ 0`, `2|n| ≤ L+1`).

Also: `exp_paperEdgeOp_le_cycHom` (the domination at the level of `e^{-s Hom}`, used for the
path-level domination of `FreeMoments.lean`), the scale identities for `u = L^{1/3}`.
-/

open Finset Matrix NormedSpace Real
open MellinAveraging.WhiteNoiseLimit MellinAveraging.SAO

namespace MellinAveraging.BandWhite

noncomputable section

/-! ### Scales -/

lemma rpow_one_sixth_mul_two_sqrt (L : ℕ) :
    (L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ)) = 2 * (L : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add' (Nat.cast_nonneg L) (by norm_num)]
  norm_num

/-- `u = L^{1/3}`: `L^{2/3} = u²`. -/
lemma rpow_two_thirds_eq_sq (L : ℕ) :
    (L : ℝ) ^ ((2 : ℝ) / 3) = ((L : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg L)]
  norm_num

/-- `u = L^{1/3}`: `L = u³`. -/
lemma natCast_eq_cube (L : ℕ) : (L : ℝ) = ((L : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg L)]
  norm_num

lemma rpow_neg_two_thirds_eq (L : ℕ) :
    (L : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / ((L : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [Real.rpow_neg (Nat.cast_nonneg L), ← rpow_two_thirds_eq_sq]
  norm_num

lemma rpow_neg_one_third_eq (L : ℕ) :
    (L : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / (L : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [Real.rpow_neg (Nat.cast_nonneg L)]
  norm_num

lemma one_le_rpow_one_third {L : ℕ} (hL : 1 ≤ L) : 1 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.one_le_rpow (by exact_mod_cast hL) (by norm_num)

/-! ### `H₀ = 2L^{2/3} - B` -/

/-- `H₀ = 2L^{2/3} - tridiag(0, h)`. -/
lemma paperEdgeOp_eq (L : ℕ) :
    paperEdgeOp L = (2 * (L : ℝ) ^ ((2 : ℝ) / 3)) • (1 : Matrix (Fin L) (Fin L) ℝ) -
      tridiag 0 (paperBond L) := by
  unfold paperEdgeOp; rw [rpow_one_sixth_mul_two_sqrt]

lemma paperBond_nonneg (L j : ℕ) : 0 ≤ paperBond L j := by
  unfold paperBond paperHop; positivity

/-- The bonds are at most `L^{2/3}`. -/
lemma paperBond_le {L j : ℕ} (hj : j + 1 ≤ L) : paperBond L j ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := by
  unfold paperBond paperHop
  have h1 : √((j : ℝ) + 1) ≤ √(L : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hj)
  have h2 := rpow_one_sixth_mul_two_sqrt L
  calc (L : ℝ) ^ ((1 : ℝ) / 6) * √((j : ℝ) + 1) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (L : ℝ) ^ ((2 : ℝ) / 3) := by linarith

lemma tridiag_bond_nonneg (L : ℕ) (i j : Fin L) : 0 ≤ tridiag 0 (paperBond L) i j := by
  rw [tridiag_zero_apply]
  unfold hopStep
  split_ifs
  · exact paperBond_nonneg _ _
  · exact paperBond_nonneg _ _
  · exact le_rfl

/-- The embedding `Fin L ↪ ℤ/(L+1)`. -/
def cycEmb (L : ℕ) (i : Fin L) : ZMod (L + 1) := ((i : ℕ) : ZMod (L + 1))

lemma cycEmb_injective (L : ℕ) : Function.Injective (cycEmb L) := by
  intro i j h
  have h' := congrArg ZMod.val h
  unfold cycEmb at h'
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h'
  exact Fin.ext h'

/-- `B(i,j) ≤ L^{2/3} A(ι i, ι j)`. -/
lemma tridiag_le_cycAdj (L : ℕ) (l j : Fin L) :
    tridiag 0 (paperBond L) l j ≤
      ((L : ℝ) ^ ((2 : ℝ) / 3) • cycAdj (L + 1)) (cycEmb L l) (cycEmb L j) := by
  have ha : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  rw [Matrix.smul_apply, smul_eq_mul, tridiag_zero_apply]
  have hjL := j.isLt
  have hlL := l.isLt
  unfold hopStep
  by_cases h1 : (j : ℕ) = l + 1
  · rw [ite_eq_left h1]
    have hc : cycEmb L j = cycEmb L l + 1 := by
      unfold cycEmb; rw [h1]; push_cast; ring
    have hb := paperBond_le (L := L) (j := l) (by omega)
    have h1' : 1 ≤ cycAdj (L + 1) (cycEmb L l) (cycEmb L j) := by
      unfold cycAdj; rw [ite_eq_left hc]; split_ifs <;> norm_num
    nlinarith
  · rw [ite_eq_right h1]
    by_cases h2 : (l : ℕ) = j + 1
    · rw [ite_eq_left h2]
      have hc : cycEmb L j = cycEmb L l - 1 := by
        unfold cycEmb; rw [h2]; push_cast; ring
      have hb := paperBond_le (L := L) (j := j) (by omega)
      have h1' : 1 ≤ cycAdj (L + 1) (cycEmb L l) (cycEmb L j) := by
        unfold cycAdj; rw [ite_eq_left hc]; split_ifs <;> norm_num
      nlinarith
    · rw [ite_eq_right h2]
      exact mul_nonneg ha (cycAdj_nonneg _ _ _)

/-- **Operator-level domination**: `e^{-sH₀}(i,j) ≤ e^{-s Hom}(ι i, ι j)` for `s ≥ 0`. -/
theorem exp_paperEdgeOp_le_cycHom (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (i j : Fin L) :
    exp ((-s) • paperEdgeOp L) i j ≤ exp ((-s) • cycHom L) (cycEmb L i) (cycEmb L j) := by
  set a := (L : ℝ) ^ ((2 : ℝ) / 3) with ha
  have ha0 : 0 ≤ a := by positivity
  have e1 : (-s) • paperEdgeOp L = (-(2 * s * a)) • (1 : Matrix (Fin L) (Fin L) ℝ) +
      s • tridiag 0 (paperBond L) := by
    rw [paperEdgeOp_eq]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [e1, exp_smul_one_add_gen, exp_cycHom_eq, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h := exp_smul_apply_le_comp (cycEmb_injective L) (tridiag_bond_nonneg L)
    (fun x y => by rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg ha0 (cycAdj_nonneg _ x y))
    (tridiag_le_cycAdj L) hs i j
  rwa [smul_smul] at h

/-- **Domination of the free heat kernel by the homogeneous cycle**:
`0 ≤ e^{-sH₀}(i,j) ≤ κ_s(i - j)` (`PROOF.md` §6.1). -/
theorem exp_paperEdgeOp_nonneg_le_cycKer {L : ℕ} (hL : 1 ≤ L) {s : ℝ} (hs : 0 ≤ s)
    (i j : Fin L) :
    0 ≤ NormedSpace.exp ((-s) • paperEdgeOp L) i j ∧
      NormedSpace.exp ((-s) • paperEdgeOp L) i j ≤ cycKer L s ((i : ℤ) - j) := by
  refine ⟨I4.sliceK_nonneg (paperEdgeOp_offdiag L (by omega)) hs i j, ?_⟩
  refine (exp_paperEdgeOp_le_cycHom L hs i j).trans (le_of_eq ?_)
  rw [exp_cycHom_apply L s _ _ ((j : ℤ) - i) (by unfold cycEmb; push_cast; ring), ← cycKer_neg]
  congr 1
  ring

lemma exp_paperEdgeOp_nonneg {L : ℕ} {s : ℝ} (hs : 0 ≤ s) (i j : Fin L) :
    0 ≤ NormedSpace.exp ((-s) • paperEdgeOp L) i j := by
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h; exact i.elim0
  · exact (exp_paperEdgeOp_nonneg_le_cycKer h hs i j).1

lemma exp_paperEdgeOp_le_one {L : ℕ} {s : ℝ} (hs : 0 ≤ s) (i j : Fin L) :
    NormedSpace.exp ((-s) • paperEdgeOp L) i j ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h; exact i.elim0
  · exact (exp_paperEdgeOp_nonneg_le_cycKer h hs i j).2.trans (cycKer_le_one L hs _)

lemma exp_paperEdgeOp_diag_le {L : ℕ} {s : ℝ} (hs : 0 ≤ s) (i : Fin L) :
    NormedSpace.exp ((-s) • paperEdgeOp L) i i ≤ cycKer L s 0 := by
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h; exact i.elim0
  · have := (exp_paperEdgeOp_nonneg_le_cycKer h hs i i).2
    rwa [sub_self] at this

end

end MellinAveraging.BandWhite

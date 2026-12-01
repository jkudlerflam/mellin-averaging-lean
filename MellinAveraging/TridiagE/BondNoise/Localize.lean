import Mathlib
import MellinAveraging.BondNoise.Localize
import MellinAveraging.TridiagE.Model

/-!
# I3′: the depth letters of the `Ω = e^m` corner (shadowing `BondNoise.Localize`)

The two statements of `BondNoise.Localize` that involve the corner's own noise, for the corner
of `TridiagE.Model`: the noise matrix in the depth letters of full depth (`noiseMatDE_eq_near`)
and the near noise as the masked full-depth noise (`nearNoiseDE_maskD`). The masking and far-trace
estimates (`maskD`, `taylor_sub_mask_le`, `far_trace_le`, …) are schedule-free and reused.
-/

open Matrix NormedSpace Finset Filter

noncomputable section

namespace MellinAveraging.TridiagE.BondNoise

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerInputs
  MellinAveraging.WhiteNoiseLimit.CornerModel MellinAveraging.SAO MellinAveraging.TridiagDE
open MellinAveraging.BondNoise MellinAveraging.TridiagDE

/-- The corner's noise matrix in the depth letters of full depth. -/
theorem noiseMatDE_eq_near (C : ℝ) (L : ℕ) :
    noiseMatDE C L = nearNoiseDE L L (nearValsDE C L L) := by
  ext r c
  simp only [noiseMatDE, nearNoiseDE, tridiag, hopStep]
  split_ifs with h1 h2 h3
  · rw [depthSiteN_full _ r.isLt, nearValsDE, Fin.append_left]
    congr 1
    simp only
    omega
  · have hr : (r : ℕ) + 2 ≤ L := by have := c.isLt; omega
    rw [depthBondN_full _ hr, nearValsDE, Fin.append_right]
    simp only
    rw [if_pos (by omega)]
    congr 1
    omega
  · have hc : (c : ℕ) + 2 ≤ L := by have := r.isLt; omega
    rw [depthBondN_full _ hc, nearValsDE, Fin.append_right]
    simp only
    rw [if_pos (by omega)]
    congr 1
    omega
  · rfl

/-- The near noise of `nearZDE` is the masked full-depth noise. -/
theorem nearNoiseDE_maskD (C : ℝ) {L D : ℕ} (hD : D ≤ L) :
    nearNoiseDE L D (nearValsDE C L D) = nearNoiseDE L L (maskD L D (nearValsDE C L L)) := by
  ext r c
  simp only [nearNoiseDE, tridiag, hopStep]
  split_ifs with h1 h2 h3
  · rw [depthSiteN_full _ r.isLt, maskD, Fin.append_left]
    unfold depthSiteN
    simp only
    by_cases h : L - 1 - (r : ℕ) < D
    · rw [dif_pos ⟨h, r.isLt⟩, if_pos h, nearValsDE, nearValsDE, Fin.append_left, Fin.append_left]
    · rw [dif_neg (fun h' => h h'.1), if_neg h]
  · have hr : (r : ℕ) + 2 ≤ L := by have := c.isLt; omega
    rw [depthBondN_full _ hr, maskD, Fin.append_right]
    unfold depthBondN
    simp only
    by_cases h : L - 2 - (r : ℕ) < D
    · rw [dif_pos ⟨h, hr⟩, if_pos h, nearValsDE, nearValsDE, Fin.append_right, Fin.append_right]
    · rw [dif_neg (fun h' => h h'.1), if_neg h]
  · have hc : (c : ℕ) + 2 ≤ L := by have := r.isLt; omega
    rw [depthBondN_full _ hc, maskD, Fin.append_right]
    unfold depthBondN
    simp only
    by_cases h : L - 2 - (c : ℕ) < D
    · rw [dif_pos ⟨h, hc⟩, if_pos h, nearValsDE, nearValsDE, Fin.append_right, Fin.append_right]
    · rw [dif_neg (fun h' => h h'.1), if_neg h]
  · rfl

end MellinAveraging.TridiagE.BondNoise

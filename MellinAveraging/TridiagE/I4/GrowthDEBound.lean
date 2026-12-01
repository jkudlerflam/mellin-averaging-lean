import Mathlib
import MellinAveraging.TridiagE.I4.PositivityDE
import MellinAveraging.I4.GrowthDEBound

/-!
# `I4.GrowthDEBound` for the §4.1 matrix with `Ω = e^m` (shadowing `MellinAveraging.I4`)

`DECovWhite β λ`, `DECovWhiteS β λ` for the depth covariance of the band-limited model of
`TridiagE.Model`, and the real-coupling bound of the shifted model from the schedule-free
`I4.deReal_bound_general`.
-/

open Matrix NormedSpace Finset MeasureTheory Filter

namespace MellinAveraging.TridiagE.I4

noncomputable section

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag
  MellinAveraging.TridiagDE MellinAveraging.WhiteNoiseLimit.CornerModel MellinAveraging.I4

/-- The depth covariance of the band-limited model is at most `λ` times lattice white noise. -/
def DECovWhite {n : ℕ} (β : Fin n → ℝ) (lam : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ ℓ : Fin (cornerDepth β L + cornerDepth β L) → ℝ,
    covQ (refMDE (rankBand L) L (cornerDepth β L)) ℓ ≤
      lam * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2

/-- The same for the shifted model `refMDEs` (`PositivityDE`). -/
def DECovWhiteS {n : ℕ} (β : Fin n → ℝ) (lam : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ ℓ : Fin (cornerDepth β L + cornerDepth β L) → ℝ,
    covQ (refMDEs (rankBand L) L (cornerDepth β L)) ℓ ≤
      lam * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2

/-- **The real-coupling bound for the shifted model** `gaussZDErs` (`PositivityDE`). -/
theorem deGaussI4s_real_bound {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {lam : ℝ}
    (hcov : DECovWhiteS β lam) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      (gaussZDErs β L 2).re ≤ K * (1 + Real.logb 2 L) ^ A := by
  obtain ⟨K, A, L₁, hgen⟩ := deReal_bound_general β hβ lam
  obtain ⟨L₂, hD⟩ := four_cornerDepth_le' β
  obtain ⟨L₃, hc⟩ := hcov
  refine ⟨K, A, max (max L₁ L₂) L₃, fun L hL => ?_⟩
  have h1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have h2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have h3 : L₃ ≤ L := le_trans (le_max_right _ _) hL
  unfold gaussZDErs
  rw [gaussZDEs_eq_slot, re_gaussMatZ_slot_two]
  exact hgen L h1 _ (hD L h2) _ _ (hc L h3)

end

end MellinAveraging.TridiagE.I4

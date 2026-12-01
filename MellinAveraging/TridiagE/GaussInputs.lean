import Mathlib
import MellinAveraging.TridiagE.Inputs
import MellinAveraging.TridiagE.I4.PositivityDE
import MellinAveraging.TridiagDE.GaussInputs

/-!
# (I4′) The named input `DEGaussI4` for the §4.1 matrix with `Ω = e^m`

The structure `TridiagDE.DEGaussI4` for the band-limited Gaussian model of `TridiagE.Model`
(`gaussZDEr`, `I4.gaussZDErs`, `refValDEG`, `rankBand` of the new schedule).
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.TridiagE

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerModel
  MellinAveraging.TridiagDE

/-- **(I4′) The band-limited Gaussian model of the site + bond corner.** -/
structure DEGaussI4 {n : ℕ} (β : Fin n → ℝ) : Prop where
  taylor : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
    (∑ j ∈ Finset.range (rankBand L + 1), PrimeNoise.taylorCoeff (gaussZDEr β L) j).re =
      ∫ g, taylorPolyDE β L (cornerDepth β L) (rankBand L)
          (refValDEG (rankBand L) L (cornerDepth β L) g)
        ∂(CorrelatedDiag.stdGauss (primeWindowDE (rankBand L) × Bool))
  real_bound : ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
    (I4.gaussZDErs β L 2).re ≤ K * (1 + Real.logb 2 L) ^ A
  second_moment : ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
    ∫ g, taylorPolyDE β L (cornerDepth β L) (rankBand L)
          (refValDEG (rankBand L) L (cornerDepth β L) g) ^ 2
        ∂(CorrelatedDiag.stdGauss (primeWindowDE (rankBand L) × Bool)) ≤
      K * (1 + Real.logb 2 L) ^ A

end MellinAveraging.TridiagE

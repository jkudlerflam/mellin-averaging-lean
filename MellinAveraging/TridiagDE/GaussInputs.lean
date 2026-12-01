import Mathlib
import MellinAveraging.TridiagDE.Inputs
import MellinAveraging.I4.PositivityDE

/-!
# (I4′) The named input for the band-limited Gaussian model of the site + bond corner

The Taylor coefficients of the Gaussian model `Z = gaussZDEr β L` are dominated by those of the
model shifted by one common Gaussian (`I4.gaussZDErs`, weight `√(2δ_L)`, `δ_L` the largest
negative part of the covariance), whose coefficients are nonnegative reals
(`I4.deGaussI4_coeff_dom`); hence `|Z(1) - Σ_{j≤m} Z_j| ≤ Re Z^s(R)/R^{m+1}`
(`I4.deGauss_tail_dom`, proved). The route needs, at every rank `L ≥ L₀`
(`k = rankBand L`, `D = cornerDepth β L`):
* `taylor`: `Re Σ_{j≤k} Z_j = E_G taylorPolyDE β L D k (a^G)` (exchange of `E_G` and the Taylor
  expansion);
* `real_bound`: `Re Z^s(2) ≤ K (1 + log₂ L)^A` (from `Z(2) ≤ K u^A`, `Z^s(2) ≤ 2 e^{36T²δ_L} Z(2)`
  and `δ_L T² = O(1)`);
* `second_moment`: `E_G taylorPolyDE β L D k (a^G)² ≤ K (1 + log₂ L)^A`.
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.TridiagDE

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerModel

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

end MellinAveraging.TridiagDE

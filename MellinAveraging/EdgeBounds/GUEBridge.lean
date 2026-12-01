import MellinAveraging.EdgeBounds.Tail
import MellinAveraging.GUE.Correlation

/-!
# Bridge to the GUE module

`EdgeBounds` works with the determinantal density `gueEigDensity N = det[φ_a(x_b)]²/N!` of the
Hermite functions `φ_j = gueHermiteFun j`. This file identifies it with the GUE eigenvalue density
`MellinAveraging.GUE.gueDensity N = Z_N⁻¹ Δ(x)² e^{-Σ x²/2}` of `GUE/Correlation.lean`, so the law
`gueEigLaw N` is the law of the GUE eigenvalues in the paper's normalization.
-/

open MeasureTheory Real
open MellinAveraging.Hermite MellinAveraging.GUE

namespace MellinAveraging.EdgeBounds

theorem gueFun_eq_gueHermiteFun (n : ℕ) : gueFun n = gueHermiteFun n := by
  funext X
  unfold gueFun gueConst gueHermiteFun
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have h : √(√(2 * π) * (n.factorial : ℝ)) = (2 * π) ^ (1 / 4 : ℝ) * √(n.factorial : ℝ) := by
    rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow (√(2 * π)),
      Real.sqrt_eq_rpow (2 * π), ← Real.rpow_mul hpi]
    norm_num
  rw [h]
  field_simp

/-- The GUE eigenvalue density of `GUE/Correlation.lean` is `gueEigDensity`. -/
theorem gueDensity_eq_gueEigDensity (N : ℕ) : gueDensity N = gueEigDensity N := by
  funext x
  rw [gueDensity_eq_detDensity, gueEigDensity_eq]
  simp_rw [gueFun_eq_gueHermiteFun]

/-- `gueEigLaw N` is `p_N(x) d^N x` with `p_N = gueDensity N`. -/
theorem gueEigLaw_eq (N : ℕ) :
    gueEigLaw N = (Measure.pi fun _ => volume).withDensity
      fun x => ENNReal.ofReal (gueDensity N x) := by
  rw [gueDensity_eq_gueEigDensity]
  rfl

end MellinAveraging.EdgeBounds

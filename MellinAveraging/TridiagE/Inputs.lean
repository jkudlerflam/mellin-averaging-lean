import Mathlib
import MellinAveraging.TridiagE.Model
import MellinAveraging.TridiagDE.Inputs

/-!
# Named inputs of the §4.1 construction with `Ω = e^m` (shadowing `TridiagDE.Inputs`)

`DECornerInputs β C` (I1′–I3′ for the corner of `TridiagE.Model`; the `localize` field now for
bands with `e^{(8k)³} ≤ L`) and `DEWhiteI5 β c` (the band-limited Gaussian model of
`TridiagE.Model` is the Airy moment up to `K u^A 2^{-c k}`, `k = TridiagE.rankBand L`).
`DECrossRank` involves only the schedule-free `taylorPolyDE` and is reused from `TridiagDE`.
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.TridiagE

open MellinAveraging.CornerPhase MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerInputs MellinAveraging.WhiteNoiseLimit.CornerModel
  MellinAveraging.TridiagDE

/-- **I1′–I3′ for the corner with site and bond noise.**
* `bound` (I1′): for `L ≥ L₀` and `|v| ≤ 2`, `‖𝔷_L(v)‖ ≤ K (1 + log₂ L)^A`.
* `weights` (I2′): for `L ≥ L₀` and `4D ≤ L` there are word weights `w_j(z)`, `z : Fin j → depth
  slots` (sites and bonds), with `Σ_z |w_j(z)| ≤ (3 Σ_a β_a)^j/j! · traceBound β L`, such that for
  every depth vector `a` and degree `d`, `taylorPolyDE β L D d a = Σ_{j≤d} Σ_z w_j(z) Π_r a_{z_r}`.
* `localize` (I3′): for `L₀ ≤ L ≤ L_r`, band `k ≥ 1` with `e^{(8k)³} ≤ L` and `4 D ≤ L`,
  `D = cornerDepth β L_r`, the Taylor polynomial of degree `k` of `𝔷_L` is that of the near
  thermal product of the corner's own depth vector up to `2^{-k}`. -/
structure DECornerInputs {n : ℕ} (β : Fin n → ℝ) (C : ℝ) : Prop where
  bound : ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ v : ℂ, ‖v‖ ≤ 2 →
    ‖cornerZDE C β L v‖ ≤ K * (1 + Real.logb 2 L) ^ A
  weights : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ D, 4 * D ≤ L →
    ∃ w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ,
      (∀ j, ∑ z : Fin j → Fin (D + D), |w j z| ≤
        (3 * ∑ a, β a) ^ j / j.factorial * traceBound β L) ∧
      ∀ (a : Fin (D + D) → ℝ) (d : ℕ), taylorPolyDE β L D d a = sitePoly w d a
  localize : ∃ L₀ : ℕ, ∀ L Lr k : ℕ, L₀ ≤ L → L ≤ Lr → 1 ≤ k →
    Real.exp 1 ^ ((8 * k) ^ 3) ≤ L → 4 * cornerDepth β Lr ≤ L →
    ‖∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff (cornerZDE C β L) j -
      ∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff
        (nearZDE β L (cornerDepth β Lr) (nearValsDE C L (cornerDepth β Lr))) j‖ ≤ 1 / 2 ^ k

/-- **(I5′ chain) The band-limited Gaussian model is the Airy moment**, with rate exponent `c`:
`|Re Z(1) - m_B(log₂ L)| ≤ K (1 + log₂ L)^A 2^{-c k}`, `k = rankBand L` (here `Ω^{-1} = e^{-k} ≤ 2^{-k}`). -/
structure DEWhiteI5 {n : ℕ} (β : Fin n → ℝ) (c : ℝ) : Prop where
  rate : ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
    |(gaussZDEr β L 1).re - AiryExpansion.airyMomentB β (Real.logb 2 L)| ≤
      K * (1 + Real.logb 2 L) ^ A * (2 : ℝ) ^ (-(c * rankBand L))

end MellinAveraging.TridiagE

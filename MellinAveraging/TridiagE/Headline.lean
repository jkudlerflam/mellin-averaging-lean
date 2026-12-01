import Mathlib
import MellinAveraging.TridiagE.Final
import MellinAveraging.TridiagE.BandWhite.Compose
import MellinAveraging.TridiagE.BandWhite.DECov
import MellinAveraging.TridiagE.I4.GrowthDESecond
import MellinAveraging.AiryExpansion.GenusInput

/-!
# §4.1–4.2 headline for the current tridiagonal construction (`Ω = e^m`, threshold `e^{(8m)³}`)

`tridiagonal_mellin_poles_final_JY_e`: the statement of `Final.tridiagonal_mellin_poles_final_JY`
for the deterministic tridiagonal matrix of the current §4.1 (sec:Tridiag, eq:cl-abprime): at the
position `y` the band is the largest `m` with `y ≥ e^{(8m)³}` (read off the unit cell of `y`,
`TridiagE.bandScale`), the band limit is `Ω = e^m`, `Q = 2^{(8m)²}`, `ω_p = Ω log(p/Q)`,
`α_p² = (2Ω log p/(πp))(1 - ω_p/Ω)` (`TridiagE.Model`; the staircase is
`TridiagE.cornerStairDE C β`). Same published inputs: the Airy genus expansion, the explicit PNT
of Johnston–Yang, Olver's uniform edge asymptotics, Dumitriu–Edelman. The rate exponent is now
`(1/2)(log 2/8)((2/3) log 2)^{1/3}` (it was `(1/2)(log 2/8)(2/3)^{1/3}` for the thresholds
`2^{(8m)³}`): the band of the rank `L` grows like `((2/3) ln L)^{1/3}/8` instead of
`((2/3) log₂ L)^{1/3}/8`.

The rank parameter is `u = log₂ L` as in `Final.tridiagonal_mellin_poles_final_JY`.

Inputs and their discharge (all in `MellinAveraging/TridiagE/`):
* I1′–I3′: `TridiagE.BondNoise.deCornerInputs`; cross-rank stability: `CrossRank.deCrossRank`
  (schedule-free);
* I4′: `TridiagE.I4.deGaussI4_of_cov` with `TridiagE.BandWhite.deCovWhite`, `deCovWhiteS`
  (Johnston–Yang PNT);
* I5′: `TridiagE.BandWhite.deWhiteI5_of_JY` at `c = 1/2` (Johnston–Yang, Olver,
  Dumitriu–Edelman).
-/

open Filter Topology

namespace MellinAveraging.Final

open MellinAveraging.TridiagE in
/-- **§4.1–4.2 (final), the current deterministic tridiagonal matrix** (`Ω = e^m`, band
threshold `e^{(8m)³}`): its Mellin transform has poles at `s = k ≥ -n` with `-Res = f_{B,k}`,
the Airy genus coefficients, to every order, and
`F̄_{B,η}(u) = m_B(u) + O(u^A e^{-(1/2)(log 2/8)((2/3) log 2)^{1/3} u^{1/3}})`.

Hypotheses: `hGen` (Airy genus expansion), `hJY` (Johnston–Yang explicit PNT), `hO` (Olver
uniform edge asymptotics), `hDE` (Dumitriu–Edelman) — all published; parameters `β_a > 0`,
`n ≥ 1`, `C > 0` with `C² ≥ 32`, a smoothing profile, `0 < η < log 2/6`. -/
theorem tridiagonal_mellin_poles_final_JY_e (hGen : AiryExpansion.AiryGenusExpansion)
    (hJY : BandWhite.PNTJohnstonYang) (hO : Literature.OlverUniformEdge)
    (hDE : Literature.DumitriuEdelmanGUE)
    {n : ℕ} (hn : 1 ≤ n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : 0 < C)
    (hC32 : 32 ≤ C ^ 2)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η) (hη6 : η < Real.log 2 / 6) :
    (∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f) ∧
    ∀ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f →
      (∃ K A U : ℝ, ∀ u, U ≤ u →
        |RankAverage.smoothAvg φ η (TridiagE.cornerStairDE C β) u -
            AiryExpansion.airyMomentB β u| ≤
          K * (1 + u) ^ A *
            Real.exp (-((1 / 2 : ℝ) * (Real.log 2 / 8 * (2 / 3 * Real.log 2) ^ ((1 : ℝ) / 3))) *
              u ^ ((1 : ℝ) / 3))) ∧
      ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -P → s.re < -n →
          mellinOne (fun v => (TridiagE.cornerStairDE C β v : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  refine ⟨hGen.airyInputs hβ, fun _ hA => ?_⟩
  have h := TridiagE.tridiagDE_mellin_poles (BandWhite.pntExplicitExponent_of_johnstonYang hJY)
    hn β hβ hC hC32 hφ hη hη6
    (TridiagE.I4.deGaussI4_of_cov β hβ (TridiagE.BandWhite.deCovWhite hJY β)
      (TridiagE.BandWhite.deCovWhiteS hJY β))
    (by norm_num : (0 : ℝ) < 1 / 2)
    (TridiagE.BandWhite.deWhiteI5_of_JY hJY hO hDE β hβ (by norm_num) (by norm_num)) hA
  rwa [min_self] at h

end MellinAveraging.Final

import MellinAveraging.NaturalLog.Tridiagonal
import MellinAveraging.TridiagE.Headline

/-!
# §4.1 in the paper's current conventions

The deterministic tridiagonal matrix of the current draft (band limit `Ω = e^m`, threshold
`e^{(8m)^3}`, `TridiagE.Model`) with the rank parameter `u_L = ln L`. This is
`Final.tridiagonal_mellin_poles_final_JY_e` transported to `ln L` by
`tridiagonal_ln_of_log2_airy`, exactly as `tridiagonal_mellin_poles_final_JY_ln` does for the
earlier `Ω = 2^m` matrix.
-/

open MeasureTheory Filter Topology Set

namespace MellinAveraging.NaturalLog

open MellinAveraging.WhiteNoiseLimit in
/-- `F_L` for the `Ω = e^m` matrix with the `ln`-normalized Hamiltonian
`H_L = (2/ln L)^{2/3} L^{1/6}(2√L − G_L)`. -/
noncomputable def cornerFDELnE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℝ :=
  (TridiagDE.thermalZM (paperEdgeOp L) (TridiagE.noiseMatDE C L)
    (fun a => paperTauLn (β a) L) 1).re

theorem cornerFDELnE_eq (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) :
    cornerFDELnE C β L = TridiagE.cornerFDE C (fun a => lnTempScale * β a) L := by
  simp only [cornerFDELnE, TridiagE.cornerFDE, TridiagE.cornerZDE, paperTauLn_eq]

theorem rankExtensionLn_cornerFDELnE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (u : ℝ) :
    rankExtensionLn (cornerFDELnE C β) u =
      TridiagE.cornerStairDE C (fun a => lnTempScale * β a) (u / lnTwo) := by
  rw [rankExtensionLn_eq, TridiagE.cornerStairDE]
  congr 1
  funext L
  exact cornerFDELnE_eq C β L

/-- **§4.1–4.2 (final, current paper conventions)**: for the deterministic tridiagonal matrix with
`Ω = e^m` and threshold `e^{(8m)^3}`, and `u_L = ln L`, the staircase of the thermal products has
`F̄_{B,η}(u) = m_B(u) + O(u^A e^{-κ′ u^{1/3}})` with
`κ′ = (1/2)(ln 2/8)((2/3) ln 2)^{1/3}(ln 2)^{-1/3} = (ln 2/16)(2/3)^{1/3}`, for the window `e^{-ηu}`,
`0 < η < 1/6`, and every profile supported in `[-ln 2, ln 2]`, and its Mellin transform (from
`u_2 = ln 2`) has poles at `s = k ≥ -n` with `-Res = f_{B,k}`, the coefficients of `m_B(u)` in
`1/u`, to every order.

Hypotheses: as `Final.tridiagonal_mellin_poles_final_JY_e` (all published). -/
theorem tridiagonal_mellin_poles_final_JY_e_ln (hGen : AiryExpansion.AiryGenusExpansion)
    (hJY : BandWhite.PNTJohnstonYang) (hO : Literature.OlverUniformEdge)
    (hDE : Literature.DumitriuEdelmanGUE)
    {n : ℕ} (hn : 1 ≤ n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : 0 < C)
    (hC32 : 32 ≤ C ^ 2)
    {ψ ψ' : ℝ → ℝ} {Ψ Ψ' η : ℝ} (hψ : Profile ψ ψ' Ψ Ψ')
    (hψsupp : ∀ y, Real.log 2 < |y| → ψ y = 0) (hη : 0 < η) (hη6 : η < 1 / 6) :
    (∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f) ∧
    ∀ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f →
      (∃ K A U : ℝ, ∀ u, U ≤ u →
        |RankAverage.smoothAvg ψ η (rankExtensionLn (cornerFDELnE C β)) u -
            AiryExpansion.airyMomentB β u| ≤
          K * (1 + u) ^ A *
            Real.exp (-((1 / 2 : ℝ) * (Real.log 2 / 8 * (2 / 3 * Real.log 2) ^ ((1 : ℝ) / 3)) *
              (Real.log 2)⁻¹ ^ ((1 : ℝ) / 3)) * u ^ ((1 : ℝ) / 3))) ∧
      ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -P → s.re < -n →
          mellinLn (fun u => (rankExtensionLn (cornerFDELnE C β) u : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  have hβ' : ∀ a, 0 < lnTempScale * β a := fun a => mul_pos lnTempScale_pos (hβ a)
  have hS : rankExtensionLn (cornerFDELnE C β) =
      fun u => TridiagE.cornerStairDE C (fun a => lnTempScale * β a) (u / lnTwo) :=
    funext (rankExtensionLn_cornerFDELnE C β)
  rw [hS]
  exact tridiagonal_ln_of_log2_airy
    (fun hφ hη' hη6' => Final.tridiagonal_mellin_poles_final_JY_e hGen hJY hO hDE hn _ hβ' hC hC32
      hφ hη' hη6') hψ hψsupp hη hη6

end MellinAveraging.NaturalLog

#print axioms MellinAveraging.NaturalLog.tridiagonal_mellin_poles_final_JY_e_ln

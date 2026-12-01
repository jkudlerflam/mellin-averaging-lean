import MellinAveraging.Literature.RandomMatrix
import MellinAveraging.AiryExpansion.GenusInput
import MellinAveraging.PlateauDefect

/-!
# §6: the moving-corner pair and its extended-Airy moment (shared definitions)

The defect of §6 pairs the corner `G_L` with the smaller corner `G_{L-k}`, `k = kMu μ L`
(eq:kmu(L), `PlateauDefect.kMu`). In the edge coordinates `X_r(x) = 2√r + r^{-1/6} x`
(`Hermite.paperEdgePoint`), each corner measured from its own edge, the off-diagonal blocks of
the minor kernel tend to the extended Airy kernel at separation `σ = k/(2L^{2/3}) = μ (u/2)^{1/3}`.

The connected two-level density is `ρ_c(x,y) = -K_{r,r'}(x,y) K_{r',r}(y,x)` with `x` at the
smaller rank `r = L-k` and `y` at the larger rank `r' = L`; its extended-Airy limit is
`-extAiryUpper σ x y * extAiryLower σ x y`. The thermal weight of a level at edge coordinate
`x` is `exp(β (2/u)^{2/3} x)` (as in `Airy.airyZmean`, where `x = -ξ`).

`pairMoment β₁ β₂ μ u` is the extended-Airy value of `⟨Z_L(β₁) Z_{L-k}(β₂)⟩`, the function
`m_μ(u)` of §6: product of the two one-point Airy moments plus the connected part.
-/

open MeasureTheory MellinAveraging.Literature

namespace MellinAveraging.Defect

/-- Edge time `β (2/u)^{2/3}`. -/
noncomputable def edgeTime (β u : ℝ) : ℝ := β * (2 / u) ^ ((2 : ℝ) / 3)

/-- Extended-Airy separation `σ = μ (u/2)^{1/3}` (eq:kmu(L)). -/
noncomputable def sigmaOf (μ u : ℝ) : ℝ := μ * (u / 2) ^ ((1 : ℝ) / 3)

/-- Connected extended-Airy pair moment: `x` at the smaller rank (temperature `β₂`), `y` at the
larger rank (temperature `β₁`). -/
noncomputable def pairConn (β₁ β₂ μ u : ℝ) : ℝ :=
  ∫ x : ℝ, ∫ y : ℝ, Real.exp (edgeTime β₂ u * x) * Real.exp (edgeTime β₁ u * y) *
    (-(extAiryUpper (sigmaOf μ u) x y * extAiryLower (sigmaOf μ u) x y))

/-- `m_μ(u)`: the extended-Airy value of `⟨Z_L(β₁) Z_{L-k}(β₂)⟩`. -/
noncomputable def pairMoment (β₁ β₂ μ u : ℝ) : ℝ :=
  AiryExpansion.airyMomentB ![β₁] u * AiryExpansion.airyMomentB ![β₂] u + pairConn β₁ β₂ μ u

end MellinAveraging.Defect

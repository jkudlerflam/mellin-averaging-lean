import MellinAveraging.Defect.Contract
import MellinAveraging.Minors.GUEFarFinal
import MellinAveraging.ThermalMoments.EFBL

/-!
# §6, the moving-rank mixed mean: shared definitions

Notation (paper §6, App. A.2): the pair of corners `r = L - k` (smaller, temperature `β₂`) and
`L` (larger, temperature `β₁`), thermal weights `w_{n,τ}(X) = e^{τ n^{1/6}(X - 2√n)}`
(`EdgeBounds.edgeWeight`), `τ = EdgeBounds.paperTau β n = β (2/log₂ n)^{2/3}`, Hermite functions
`φ_j = Hermite.gueHermiteFun j`, off-diagonal minor-kernel blocks `minorKernelUpper r L`,
`minorKernelLower r L` with coefficients `c_q = minorUpperCoeff r L q`, `d_p = minorLowerCoeff r L p`.

* `modeElt n τ i j = ∫ w_{n,τ} φ_i φ_j dX`: thermal matrix element between two Hermite modes.
* `airyElt t a b = e^{t³/12 - t(a+b)/2 - (a-b)²/(4t)} / (2√(πt))`, the closed form of
  `∫ e^{tx} Ai(x+a) Ai(x+b) dx` (paper eq:Aiintegral).
* `pairDensity t₁ t₂ σ a b = e^{-σ(a-b)} airyElt t₂ a b · airyElt t₁ a b`: the integrand of the
  connected extended-Airy pair moment in the mode variables `a > 0 > b`.
* `connFin β₁ β₂ r L = ∫∫ w_{r,τ₂}(X) w_{L,τ₁}(Y) (-K_{r,L}(X,Y) K_{L,r}(Y,X))`: the finite-rank
  connected part of `⟨Z_L(β₁) Z_r(β₂)⟩`.
* `modeSum β₁ β₂ r L H = ∑_{q=1}^{H} ∑_{p=0}^{H} c_q d_p ⟨φ_{r-q}, φ_{r+p}⟩_{w_r} ⟨φ_{L-q}, φ_{L+p}⟩_{w_L}`:
  its mode expansion truncated at `H`.
* `airySum t₁ t₂ σ h H = ∑_{q=1}^{H} ∑_{p=0}^{H} h² pairDensity t₁ t₂ σ (qh) (-ph)`: the
  corresponding Riemann sum.
* `cutoff D L = ⌈D L^{1/3} log₂ L⌉`: the mode cutoff `H`.
-/

open MeasureTheory Real
open MellinAveraging.Literature

noncomputable section

namespace MellinAveraging.Defect.Mean

/-- Thermal matrix element `∫ w_{n,τ}(X) φ_i(X) φ_j(X) dX`. -/
def modeElt (n : ℕ) (τ : ℝ) (i j : ℕ) : ℝ :=
  ∫ X, EdgeBounds.edgeWeight n τ X * (Hermite.gueHermiteFun i X * Hermite.gueHermiteFun j X)

/-- Closed form of the Airy matrix element `∫ e^{tx} Ai(x+a) Ai(x+b) dx` (eq:Aiintegral). -/
def airyElt (t a b : ℝ) : ℝ :=
  Real.exp (t ^ 3 / 12 - t * (a + b) / 2 - (a - b) ^ 2 / (4 * t)) / (2 * √(π * t))

/-- `e^{-σ(a-b)} airyElt t₂ a b · airyElt t₁ a b`. -/
def pairDensity (t₁ t₂ σ a b : ℝ) : ℝ :=
  Real.exp (-(σ * (a - b))) * (airyElt t₂ a b * airyElt t₁ a b)

/-- The finite-rank connected part of `⟨Z_L(β₁) Z_r(β₂)⟩` (`X` at rank `r`, `Y` at rank `L`). -/
def connFin (β₁ β₂ : ℝ) (r L : ℕ) : ℝ :=
  ∫ p : ℝ × ℝ, EdgeBounds.edgeWeight r (EdgeBounds.paperTau β₂ r) p.1 *
    EdgeBounds.edgeWeight L (EdgeBounds.paperTau β₁ L) p.2 *
      (-(minorKernelUpper r L p.1 p.2 * minorKernelLower r L p.2 p.1))

/-- The mode expansion of `connFin`, truncated at `q, p ≤ H`. -/
def modeSum (β₁ β₂ : ℝ) (r L H : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 H, ∑ p ∈ Finset.range (H + 1),
    minorUpperCoeff r L q * minorLowerCoeff r L p *
      (modeElt r (EdgeBounds.paperTau β₂ r) (r - q) (r + p) *
        modeElt L (EdgeBounds.paperTau β₁ L) (L - q) (L + p))

/-- The Riemann sum of `pairDensity` on the grid `(qh, -ph)`, `1 ≤ q ≤ H`, `0 ≤ p ≤ H`. -/
def airySum (t₁ t₂ σ h : ℝ) (H : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 H, ∑ p ∈ Finset.range (H + 1),
    h ^ 2 * pairDensity t₁ t₂ σ (q * h) (-(p * h))

/-- The mode cutoff `H = ⌈D L^{1/3} log₂ L⌉`. -/
def cutoff (D : ℝ) (L : ℕ) : ℕ := ⌈D * (L : ℝ) ^ (1 / 3 : ℝ) * Real.logb 2 L⌉₊

end MellinAveraging.Defect.Mean

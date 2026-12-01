import Mathlib
import MellinAveraging.TridiagE.GaussInputs
import MellinAveraging.TridiagE.Prune
import MellinAveraging.TridiagE.BondNoise.Inputs
import MellinAveraging.TridiagDE.WindowDefs

/-!
# Shared definitions for one rank window, §4.1 matrix with `Ω = e^m` (shadowing
`TridiagDE.WindowDefs`)

`refPolyDE`, `polyAtDE`, `MbandDE`, `crossDE`, `lipDE` as before (for `TridiagE.Model`), and
`siteErrDE` with the Lipschitz factor `Ω = e^k` of the noise.
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.TridiagE

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerModel
  MellinAveraging.TridiagDE

/-- The reference polynomial of the rank `Lr` in the phases. -/
def refPolyDE {n : ℕ} (β : Fin n → ℝ) (k Lr D : ℕ) (θ : primeWindowDE k → ℝ) : ℝ :=
  taylorPolyDE β Lr D k (refValDE k Lr D θ)

/-- The reference polynomial at the phases of the rank edge of the window position `x`. -/
def polyAtDE {n : ℕ} (β : Fin n → ℝ) (k Lr D : ℕ) (x : ℝ) : ℝ :=
  refPolyDE β k Lr D (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)))

/-- The amplitude sum of band `k`. -/
def MbandDE (k : ℕ) : ℝ := ∑ p ∈ primeWindowDE k, ampDE k p

/-- The cross-rank error at the sup bound `M = 2 MbandDE k`. -/
def crossDE {n : ℕ} (β : Fin n → ℝ) (KX AX : ℝ) (k L Lr : ℕ) : ℝ :=
  KX * (1 + Real.logb 2 Lr) ^ AX * (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) *
    ∑ j ∈ Finset.range (k + 1), ((1 + ∑ b, |β b|) * (2 * MbandDE k)) ^ j

/-- The Lipschitz constant on `|a| ≤ 2 MbandDE k` of a degree-`k` site polynomial whose weights
have `ℓ¹` size `(3Σβ)^j/j! · traceBound β Lr`. -/
def lipDE {n : ℕ} (β : Fin n → ℝ) (k Lr : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), (3 * ∑ a, β a) ^ j / j.factorial * j * (2 * MbandDE k) ^ (j - 1)) *
    traceBound β Lr

/-- The difference bound of the reference depth vectors of the ranks `L` and `Lr`. -/
def siteErrDE (k Lr D L : ℕ) : ℝ :=
  ((D : ℝ) + 1) * |(L : ℝ) - Lr| *
    (24 * MbandDE k / (L : ℝ) ^ 2 + 18 * Real.exp 1 ^ k * MbandDE k * (L : ℝ) ^ (-(4 : ℝ) / 3))

end MellinAveraging.TridiagE

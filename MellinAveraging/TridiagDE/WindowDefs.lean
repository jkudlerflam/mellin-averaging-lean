import Mathlib
import MellinAveraging.TridiagDE.GaussInputs
import MellinAveraging.TridiagDE.Prune
import MellinAveraging.BondNoise.Inputs
import MellinAveraging.WhiteNoiseLimit.CornerGeom

/-!
# Shared definitions for one rank window of the site + bond corner

For a rank window with reference rank `L_r`, band `k`, depth `D`:
* `refPolyDE β k Lr D θ = taylorPolyDE β Lr D k (refValDE k Lr D θ)`: the reference polynomial in
  the phases (the Taylor polynomial of degree `k` of the near thermal product of the rank `L_r`, at
  the reference depth vector with unpruned `V₀`, `W₀`);
* `polyAtDE β k Lr D x`: the same at the phases of the rank edge of the window position `x`;
* `MbandDE k = Σ_p α_p`: the amplitude sum (`|refValDE| ≤ 2 MbandDE k`);
* `crossDE`, `lipDE`, `siteErrDE`: the cross-rank error (input `DECrossRank` at `M = 2 MbandDE k`),
  the Lipschitz constant of a degree-`k` site polynomial with weights of `ℓ¹` size
  `(3Σβ)^j/j! · traceBound β L_r` on `|a| ≤ 2 MbandDE k`, and the difference of the reference depth
  vectors of the ranks `L` and `L_r`.
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.TridiagDE

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerModel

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
    (24 * MbandDE k / (L : ℝ) ^ 2 + 18 * 2 ^ k * MbandDE k * (L : ℝ) ^ (-(4 : ℝ) / 3))

end MellinAveraging.TridiagDE

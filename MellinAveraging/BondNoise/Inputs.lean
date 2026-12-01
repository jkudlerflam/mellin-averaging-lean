import Mathlib
import MellinAveraging.BondNoise.CornerBound
import MellinAveraging.BondNoise.Weights
import MellinAveraging.BondNoise.LocalizeCorner
import MellinAveraging.TridiagDE.Inputs

/-!
# `DECornerInputs` discharged: I1′–I3′ for the corner with site and bond noise

For temperatures `β_a > 0` and pruning constant `C ≥ -1` the three fields of
`TridiagDE.DECornerInputs β C` hold:
* `bound` — `cornerZDE_bound` (Schur domination of the complex coupling, bond–site energy bound);
* `weights` — `nearZDE_weights` (word expansion in site and bond letters, `ℓ¹` weights from the
  real generating function);
* `localize` — `cornerZDE_localize` (masked letters, Dirichlet decoupling with shifted bonds).
-/

namespace MellinAveraging.BondNoise

open MellinAveraging.TridiagDE

/-- **I1′–I3′ for the corner with site and bond noise.** -/
theorem deCornerInputs {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : -1 ≤ C) :
    DECornerInputs β C where
  bound := cornerZDE_bound hC β hβ
  weights := nearZDE_weights β hβ
  localize := cornerZDE_localize hC β hβ

end MellinAveraging.BondNoise

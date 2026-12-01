import Mathlib
import MellinAveraging.BondNoise.Inputs
import MellinAveraging.TridiagE.Inputs
import MellinAveraging.TridiagE.BondNoise.CornerBound
import MellinAveraging.TridiagE.BondNoise.LocalizeCorner

/-!
# `TridiagE.DECornerInputs` discharged: I1′–I3′ for the `Ω = e^m` corner

For temperatures `β_a > 0` and pruning constant `C ≥ -1` the three fields of
`TridiagE.DECornerInputs β C` hold:
* `bound` — `TridiagE.BondNoise.cornerZDE_bound`;
* `weights` — `BondNoise.nearZDE_weights` (schedule-free: it only involves `taylorPolyDE`);
* `localize` — `TridiagE.BondNoise.cornerZDE_localize` (bands with `e^{(8k)³} ≤ L`).
-/

namespace MellinAveraging.TridiagE.BondNoise

open MellinAveraging.TridiagDE
open MellinAveraging.BondNoise

/-- **I1′–I3′ for the corner with site and bond noise, `Ω = e^m`.** -/
theorem deCornerInputs {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : -1 ≤ C) :
    DECornerInputs β C where
  bound := cornerZDE_bound hC β hβ
  weights := MellinAveraging.BondNoise.nearZDE_weights β hβ
  localize := cornerZDE_localize hC β hβ

end MellinAveraging.TridiagE.BondNoise

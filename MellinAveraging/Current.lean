import MellinAveraging.NaturalLog
import MellinAveraging.NaturalLog.TridiagE
import MellinAveraging.DiscreteMellin

/-!
# Headline theorems in the paper's current conventions

The current draft uses `u_L = ln L`, windows `e^{-ηu}` with `0 < η < 1/6`, the dense-family clock
`exp(e^{8u})`, and for §4.1 the matrix with band limit `Ω = e^m` and threshold `e^{(8m)^3}`.
The statements below are those conventions. Each uses only the standard axioms; published results
enter as hypotheses, as in `Final.lean`.

* §3, frozen GUE array: `NaturalLog.typical_array_mellin_poles_final_ln`,
  `NaturalLog.cgn_topGrav_final_ln` (eq:Cgn, all connected amplitudes).
* §5, single-draw plateau: `NaturalLog.typical_array_airy_plateau_poles_final_ln`.
* §4.2, dense family: `NaturalLog.prime_phase_and_zero_mode_final_ln`,
  `NaturalLog.prime_phase_plateau_final_ln`.
* §4.1, deterministic tridiagonal matrix (Ω = e^m): `NaturalLog.tridiagonal_mellin_poles_final_JY_e_ln`.
* eq:MFB(s) as a Riemann sum and eq:Fbar as a discrete window: `DiscreteMellin` (generic in the
  knots `u_L`, including `ln L` via `DiscreteMellin.knots_log`).
-/

#print axioms MellinAveraging.NaturalLog.typical_array_mellin_poles_final_ln
#print axioms MellinAveraging.NaturalLog.cgn_topGrav_final_ln
#print axioms MellinAveraging.NaturalLog.typical_array_airy_plateau_poles_final_ln
#print axioms MellinAveraging.NaturalLog.prime_phase_and_zero_mode_final_ln
#print axioms MellinAveraging.NaturalLog.prime_phase_plateau_final_ln
#print axioms MellinAveraging.NaturalLog.tridiagonal_mellin_poles_final_JY_e_ln
#print axioms MellinAveraging.DiscreteMellin.typical_array_mellin_poles_final_discrete
#print axioms MellinAveraging.DiscreteMellin.cgn_topGrav_final_riemann

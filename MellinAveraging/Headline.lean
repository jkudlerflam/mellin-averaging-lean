import MellinAveraging.Audit.Headline
import MellinAveraging.Audit.ProfileExists
import MellinAveraging.Audit.Quad.Headline
import MellinAveraging.Audit.Quad.LawModel
import MellinAveraging.Defect.Headline

/-!
# Headline theorems in the paper's conventions

The paper uses `u_L = ln L`, windows `e^{-ηu}` with `0 < η < 1/6`, the dense-family clock
`exp(e^{8u})`, for §4.1 the matrix with band limit `Ω = e^m` and threshold `e^{(8m)^3}`, and for §6
the rank shift `k_μ(L) = ⌊2μ (u_L/2)^{1/3} L^{2/3}⌋`. Every theorem below uses only the standard
axioms.

## With only verbatim published theorems as hypotheses (`MellinAveraging/Audit/`, `Defect/`)
Inputs: Anderson–Guionnet–Zeitouni Thm 2.5.2 (GUE eigenvalue density), Johansson–Nordenstam
Thm 1.3 with the kernel (5.6)/(5.7) (GUE minors), Okounkov Thm 1 with Kontsevich's theorem in DVV
form, Dumitriu–Edelman Thm 2.12, Johnston–Yang Cor. 1.2. Olver's uniform edge asymptotics and the
genus expansion of the Airy moments are proved (`Audit.olverUniformEdge`,
`Audit.airyGenusExpansion`).

* §3, frozen GUE array: `Audit.typical_array_mellin_poles_final_ln_cited`,
  `Audit.cgn_topGrav_final_ln_cited` (all connected amplitudes).
* §5, single-draw plateau: `Audit.typical_array_airy_plateau_poles_final_ln_cited`.
* §4.2, dense family: `Audit.prime_phase_and_zero_mode_final_ln_cited`,
  `Audit.prime_phase_plateau_final_ln_cited`.
* §4.1, deterministic tridiagonal matrix: `Audit.tridiagonal_mellin_poles_final_JY_e_ln_cited`.
* eq:MFB(s) as a Riemann sum and eq:Fbar as a discrete window:
  `Audit.typical_array_mellin_poles_final_discrete_cited`, `Audit.cgn_topGrav_final_riemann_cited`.
* §6, rank-changing defect: `Defect.defect_headline_ln_cited` (genus-g defect amplitudes of
  eq:defectconn from the Mellin residues of one draw), `Defect.defect_headline_discrete_cited`,
  `Defect.defect_cylinder_ln_cited` (eq:cylinder), `Defect.defectGenus_airy2correlator`
  (eq:Airy2correlator).

## Earlier forms (published inputs in the project's normalization)
`NaturalLog.*_final_ln`, `DiscreteMellin.*`, and `Final.lean` (`u_L = log₂ L`).
-/

#print axioms MellinAveraging.Audit.typical_array_mellin_poles_final_ln_cited
#print axioms MellinAveraging.Audit.cgn_topGrav_final_ln_cited
#print axioms MellinAveraging.Audit.typical_array_airy_plateau_poles_final_ln_cited
#print axioms MellinAveraging.Audit.prime_phase_and_zero_mode_final_ln_cited
#print axioms MellinAveraging.Audit.prime_phase_plateau_final_ln_cited
#print axioms MellinAveraging.Audit.tridiagonal_mellin_poles_final_JY_e_ln_cited
#print axioms MellinAveraging.Audit.typical_array_mellin_poles_final_discrete_cited
#print axioms MellinAveraging.Audit.cgn_topGrav_final_riemann_cited
#print axioms MellinAveraging.Defect.defect_headline_ln_cited
#print axioms MellinAveraging.Defect.defect_headline_discrete_cited
#print axioms MellinAveraging.Defect.defect_cylinder_ln_cited
#print axioms MellinAveraging.Defect.defectGenus_airy2correlator

#print axioms MellinAveraging.NaturalLog.typical_array_mellin_poles_final_ln
#print axioms MellinAveraging.NaturalLog.cgn_topGrav_final_ln
#print axioms MellinAveraging.NaturalLog.typical_array_airy_plateau_poles_final_ln
#print axioms MellinAveraging.NaturalLog.prime_phase_and_zero_mode_final_ln
#print axioms MellinAveraging.NaturalLog.prime_phase_plateau_final_ln
#print axioms MellinAveraging.NaturalLog.tridiagonal_mellin_poles_final_JY_e_ln
#print axioms MellinAveraging.DiscreteMellin.typical_array_mellin_poles_final_discrete
#print axioms MellinAveraging.DiscreteMellin.cgn_topGrav_final_riemann

# mellin-averaging-lean

Lean 4 / Mathlib formalization of the results of

> J. Kudler-Flam and B. Labbedi, *2D Gravity from Mellin Averaging*, [arXiv:2612.02044](https://arxiv.org/abs/2612.02044).

Every argument of the paper is proved. Published theorems the paper relies on enter as
hypotheses, each stated as it appears in its source (`MellinAveraging/Audit/`), and each is proved
to imply the form used in the project. `MellinAveraging/Literature/AUDIT.md` lists the inputs,
their sources and how each translation is checked. Every headline theorem depends only on the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Building

Requires the toolchain in `lean-toolchain` (Lean v4.35.0) and Mathlib at the commit pinned in
`lakefile.toml`.

```
lake exe cache get
lake build
```

`MellinAveraging/Headline.lean` lists the headline theorems and prints their axioms.

## Published inputs

| Input | Source |
|---|---|
| GUE eigenvalue density | Anderson, Guionnet, Zeitouni, *An Introduction to Random Matrices* (CUP 2010), Thm 2.5.2 |
| Determinantal structure of GUE minors | Johansson, Nordenstam, EJP 11 (2006) 1342, Thm 1.3, kernel (5.6)/(5.7) as confirmed in the Erratum, EJP 12 (2007) 1048 |
| Airy moments and intersection numbers | Okounkov, IMRN 2002 no. 18, Thm 1, with Kontsevich's theorem in the form of Dijkgraaf, Verlinde, Verlinde |
| Tridiagonal model of the GUE | Dumitriu, Edelman, J. Math. Phys. 43 (2002) 5830, Thm 2.12 |
| Explicit prime number theorem | Johnston, Yang, arXiv:2204.01980, Cor. 1.2 |

Olver's uniform asymptotics of Hermite functions at the edge and the genus expansion of the Airy
moments are proved, not assumed.

## Headline theorems

In the paper's conventions: `u_L = ln L`, rank windows of width `e^{-ηu}` with `0 < η < 1/6`, and
for §6 the rank shift `k_μ(L) = ⌊2μ (u_L/2)^{1/3} L^{2/3}⌋` of eq. (6.3).

| Paper | Theorem | Inputs |
|---|---|---|
| §3, single draw of nested GUE corners: Mellin poles and residues of the rank sequence | `Audit.typical_array_mellin_poles_final_ln_cited` | AGZ, JN |
| §2–3: the residues give every connected amplitude `e^{(2g+n-2)S₀} Z_{g,n}(β)` of topological gravity | `Audit.cgn_topGrav_final_ln_cited` | AGZ, JN, Okounkov |
| §4.1, deterministic tridiagonal matrix | `Audit.tridiagonal_mellin_poles_final_JY_e_ln_cited` | Dumitriu–Edelman, Johnston–Yang |
| §4.2, dense deterministic family: Mellin transform agrees with that of the GUE moments up to an entire function | `Audit.prime_phase_and_zero_mode_final_ln_cited` | AGZ |
| §4.2 and §5, plateau of the dense family | `Audit.prime_phase_plateau_final_ln_cited` | AGZ |
| §5, canonical plateau from a single draw | `Audit.typical_array_airy_plateau_poles_final_ln_cited` | AGZ, JN |
| §6, rank-changing defect: the genus-g defect amplitudes, the `e^{-2gS₀}` terms of eq. (6.8), from the Mellin residues of one draw | `Defect.defect_headline_ln_cited`; corollaries `Defect.defect_cylinder_ln_cited` (genus zero, eq. (6.7)) and `Defect.defectGenus_airy2correlator` (eq. (6.8)) | AGZ, JN |
| eq. (2.11) as a Riemann sum, eq. (3.7) as a discrete window | `Audit.typical_array_mellin_poles_final_discrete_cited`, `Audit.cgn_topGrav_final_riemann_cited`, `Defect.defect_headline_discrete_cited` | as above |

The §3, §5 and §6 theorems also take the definition of the GUE array (nested corners of one
infinite Gaussian Hermitian matrix) as a hypothesis on the probability space. `Audit/Model.lean`
and `Audit/Quad/ArrayModel.lean` construct such an array.

## Layout

- `MellinAveraging/Audit/`: the published inputs in their source form, the reductions to the
  project's forms, the proofs of Olver's edge asymptotics and of the Airy genus expansion, and
  the headline theorems with cited inputs.
- `MellinAveraging/Literature/`: the published inputs in the project's normalization, with
  `AUDIT.md`.
- `MellinAveraging/Mellin.lean`, `RankAverage.lean`, `DiscreteMellin/`: Mellin transforms of
  rank sequences, residues, rank windows (§2, §3, App. A.3).
- `MellinAveraging/Hermite/`, `HermiteBounds/`, `ThermalMoments/`, `Minors/`, `EdgeBounds/`: the
  Airy limit of one corner and the decorrelation of distant corners (App. A.1, A.2).
- `MellinAveraging/Airy/`, `AiryExpansion/`, `TopGrav/`, `Cumulants.lean`: the Airy model and
  topological gravity (§2).
- `MellinAveraging/TridiagE/`, `BandWhite/`, `CrossRank/`, `I4/`, `I5Compare/`, `WhiteNoiseLimit/`,
  `PrimeNoise.lean`, `EdgeOperator.lean`: the deterministic tridiagonal matrix (§4.1).
- `MellinAveraging/QuasiRandom.lean`, `PhaseWick/`, `ZeroMode*.lean`, `PlateauLindeberg/`,
  `MatrixAnalysis/`: the dense family (§4.2) and its plateau.
- `MellinAveraging/PlateauDefect*.lean`: §5 and the residue algebra of §6.
- `MellinAveraging/Defect/`: §6. `Moment/` (the extended-Airy pair moment, eq. (6.8), and its
  genus expansion), `Mean/` (the mixed mean (6.9) at rate `L^{-1/3}`), `Cov/` (the covariances
  (6.10)), `Assembly/` and `Headline.lean`.
- `notes/`: informal proofs that some modules follow, with small numerical checks.
- `bridge/PNT.lean`: derives a prime number theorem input from the
  [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) project.
  It builds against that project and is not part of the default target.

Other directories hold partial formalizations of published results (Hermite asymptotics,
Dumitriu–Edelman, ribbon graphs, Harer–Zagier) and earlier versions of the constructions.

Section and equation numbers in source comments follow an earlier draft of the paper, and some
docstrings in `Literature/` predate the audit. This README and `AUDIT.md` use the arXiv
numbering and give the current account of the inputs.

## License

Apache 2.0, see `LICENSE`.

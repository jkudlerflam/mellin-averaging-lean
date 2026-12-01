# Audit of the inputs of the headline theorems

The eight headline theorems are those listed in `MellinAveraging/Current.lean`:

| # | Theorem | Paper |
|---|---|---|
| 1 | `NaturalLog.typical_array_mellin_poles_final_ln` | §3, Mellin poles of a frozen GUE array |
| 2 | `NaturalLog.cgn_topGrav_final_ln` | §3, eq:Cgn (topological-gravity amplitudes) |
| 3 | `NaturalLog.typical_array_airy_plateau_poles_final_ln` | §5, plateau of a frozen array |
| 4 | `NaturalLog.prime_phase_and_zero_mode_final_ln` | §4.3, prime phases and zero mode |
| 5 | `NaturalLog.prime_phase_plateau_final_ln` | §5, plateau of the prime-phase construction |
| 6 | `NaturalLog.tridiagonal_mellin_poles_final_JY_e_ln` | §4.1–4.2, tridiagonal matrix, `Ω = e^m` |
| 7 | `DiscreteMellin.typical_array_mellin_poles_final_discrete` | §3 with eq:MFB(s), eq:Fbar |
| 8 | `DiscreteMellin.cgn_topGrav_final_riemann` | eq:Cgn from eq:MFB(s) |

All eight depend only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`); every
external result enters as a hypothesis.

Classes:
- **(a)** a published theorem, verbatim or a direct restatement in different notation;
- **(b)** content not in the literature (the paper's own claim, a strengthened or reformulated
  version, or a derived consequence);
- **(c)** false as stated, or a risk that the theorem is vacuous.

## 1. The inputs

| Hypothesis | Used by | Class | Published source | Resolution and how the translation is checked |
|---|---|---|---|---|
| `AiryExpansion.AiryGenusExpansion` (`AiryExpansion/GenusInput.lean`), fields `expansion`, `slow` | 1, 2, 6, 7, 8 | (b) | None in this form. `slow` (`\|m_B(u) − m_B(t)\| ≤ K(2+u)^p(u−t)`) is the paper's own claim (App. A.1). `expansion` (a `1/u` expansion of the full moment `m_B`, error `O(u^{-N-1})` on all of `u ≥ 1`) is not stated in the literature either: Okounkov's Theorem 1 concerns the connected correlators, and passing to `m_B` on `u ≥ 1` needs further argument. | **Proved**, no hypothesis: `Audit.airyGenusExpansion` (`Audit/AiryGenus.lean`, `AiryGenusKey.lean`, `AiryGenusDecomp.lean`). From the determinantal definition of `m_B`: Leibniz expansion of the correlation integrals (`corrIntegral_eq_sum_permTrace`), the orthant form of each permutation trace (`permTrace_eq_orthant`), the scaling `t = √ε s` (`permTrace_scaled`), and, by induction on the dimension, `z^m ∫_{orthant} e^{−zℓ(s)−Q(s)} ds` is entire for `Q ≥ 0` invariant along a nonnegative zero direction (`exists_entire_gInt`). Hence `m_B(u) = u^n Φ(1/u)` with `Φ` entire (`hasEntireRep_airyMomentB`), which gives both fields for every `n`. |
| `Literature.OlverUniformEdge` (`Literature/SpecialFunctions.lean`) | 1, 2, 3, 5, 6, 7, 8 | (b) | A consequence of Olver's uniform Airy-type expansion of parabolic cylinder functions (F. W. J. Olver, J. Res. Nat. Bur. Standards 63B (1959) 131–169; DLMF 12.10.35), not stated there: the hypothesis is in the flat edge variable `t`, on windows `\|t\| ≤ N^δ`, with existential exponents `δ, K`. | **Proved**, no hypothesis: `Audit.olverUniformEdge` (`Audit/Olver.lean`, `OlverContour.lean`, `OlverExpansion.lean`, `OlverPR.lean`), with `δ = 1/6`, `K = 11`. From the contour representation `u_N(ξ) = K_N e^{εξ²/4} J_N(ξ)`: the edge integral is taken on the line `Re τ = c`, `c = (1+\|ξ\|)^{-1}` (it does not depend on `c`, `lineInt_edgeC`), giving `\|J_N(ξ) − Ai(ξ) + (ε/4)Ai''''(ξ)\| ≤ C(1+\|ξ\|)^{11} ε²` for all real `ξ` (`norm_edgeJ_sub_le_poly`); then Stirling for `K_N` and the shift to the centre `√(2N+1)`. |
| `Literature.WeylGUEEigenvalueDensity` (`Literature/RandomMatrix.lean`) | 1, 2, 3, 4, 5, 7, 8 | (a), restatement | G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, CUP (2010), §2.5.1 and **Theorem 2.5.2**, eqs. (2.5.2)–(2.5.4), `β = 2`. | Verbatim: `Audit.AGZTheorem252GUE` (`Audit/Weyl.lean`): the law of the ordered eigenvalues of `gueMatrix w` under `gaussCoordLaw N` is `N! C̄_N 1_{x_1≤…≤x_N} \|Δ(x)\|² ∏ e^{−x_i²/2} dx`, `N ≥ 2` (AGZ define `P_N^{(2)}` for `N ≥ 2`). AGZ's matrix is exactly `gueMatrix` (`ξ_ij = w(i,j,0)`, `η_ij = w(i,j,1)`). Reduction: `weylGUEEigenvalueDensity_of_agz` (any eigenvalue vector is a rearrangement of the ordered one; symmetrization over the `N!` orderings; `N = 1` by a direct Gaussian computation). The explicit constant of (2.5.4) is proved (`agz_eq_2_5_4`), and a measurable ordered eigenvalue map exists (`exists_agzSortedEigenvalues`). |
| `Literature.JohanssonNordenstamGUEMinors` (`Literature/RandomMatrix.lean`) | 1, 2, 3, 7, 8 | (b) as stated; (c) for the printed source | K. Johansson, E. Nordenstam, *Eigenvalues of GUE minors*, Electron. J. Probab. 11 (2006) no. 50, 1342–1371, **Theorem 1.3**, with the kernel in the form **(5.6)/(5.7)**, which the Erratum (Electron. J. Probab. 12 (2007) no. 37, 1048–1051, introduction) states are the correct expressions of `K^{GUE}`. The hypothesis itself is in the paper's normalization (`e^{−tr G²/2}`), in a gauge (`√(r!)` per level), only for gaps `r' ≥ r+2`, and contains a summability conjunct. | Verbatim: `Audit.JNTheorem13Series` (`Audit/JNDefs.lean`): the two-level correlation functions of the minors of JN's GUE (`e^{−tr H²}`, JN §3.8; `jnGUEMatrix = gueMatrix/√2`) are block determinants of `K(r,ξ;s,η)` = (5.6) for `r ≤ s` and, for `r > s`, the limit of the partial sums of (5.7). Reduction: `johanssonNordenstamGUEMinors_of_JNSeries` (`Audit/JohanssonNordenstam.lean`): scaling `X = √2 ξ`, gauge invariance of the block determinant, (5.7) = `minorKernelLower` for gaps `≥ 2`; the summability conjunct is proved (`summable_minorLower`, terms `≤ 7(p+1)^{−13/12}`). Cross-check: Definition 1.2 with the misprint below corrected, together with Lemma 5.6 of arXiv:math/0606760v2 (= Lemma 1.2 of the Erratum, `Audit.JNLemma56`), implies the series form for all gaps (`jnTheorem13Series_of_JN`). Numerics: Monte Carlo (2·10⁶ samples) of `E ∑_i ∑_j f(λ_i^{(r)}) g(λ_j^{(r')})` against `∫∫ f g det[minorBlockKernel]` for `(r,r') = (1,3), (1,4), (2,4), (2,5)`, and three-point functions, all within statistical error. **Finding (c):** Definition 1.2 of the arXiv version, identical to Definition 1.1 of the Erratum, carries an extra factor `1/2` in the second term of `φ(r,ξ;s,η)` (and, as typeset, the factorial `(−s−j−1)!` inside the square root). With the kernel as printed, Theorem 1.3 is false: for the `2×2` GUE the exact two-level density differs from it by 17–77% (`Audit.JNTheorem13AsPrinted` records the printed form; it is not used). The project's statement is correct. |
| `Literature.WittenKontsevichAiry` (`Literature/TopologicalGravity.lean`) | 2, 8 | (b), reformulation | A. Okounkov, *Generating functions for intersection numbers on moduli spaces of curves*, Int. Math. Res. Not. 2002 no. 18, 933–957, **Theorem 1**, eq. (1.4), with `E` (1.3), `E^⟲` and `G` (§1.2.2), `F_g` (Definition 1.1, unstable terms `x^{−2}`, `1/(x_1+x_2)` as in §2.6). The intersection numbers `⟨τ_d⟩` are the DVV numbers `TopGrav.intersectionNumber`, by Kontsevich's theorem (Comm. Math. Phys. 147 (1992) 1–23) in the Dijkgraaf–Verlinde–Verlinde form (Nucl. Phys. B348 (1991) 435–456); ψ-class integrals on `M̄_{g,n}` cannot be defined in Lean. | Verbatim: `Audit.OkounkovTheorem1` (`Audit/Okounkov.lean`, objects in `Audit/OkounkovDefs.lean`): for `n ≥ 1`, `x ∈ (0,∞)^n`, `∑_g F_g(x)` converges to `(2π)^{n/2}/∏ x_i^{1/2} · G(x/2^{1/3})`. Reduction: `okounkov_implies_wittenKontsevichAiry`. Steps: `m_B = ∑_ρ ∏_{b∈ρ} G(τ_b)` (`airyMoment_eq_sum_okG`, `Audit/OkounkovComb.lean`; Okounkov's `E` is the Airy-kernel cycle trace, his Lemma 2.6 being `AiryExpansion.integral_exp_mul_Ai_mul_Ai`); at `x = 2^{1/3}τ`, `τ = β(2/u)^{2/3}`, `(2π)^{−k/2}∏ x_i^{1/2} F_g(x) = Z_{g,k}(β; u)` including disk and cylinder (`okNorm_mul_okF`); tails `O(u^{−N})` from the convergence of the genus series. Numerics: the two sides of Theorem 1 agree for `n = 1` (30 digits), `n = 2` (`10^{−12}`, against (2.13)) and `n = 3` (`2·10^{−9}`, three-dimensional quadrature of (1.3) against independently computed DVV numbers). The literal (convergent) reading of Theorem 1 is used. |
| `BandWhite.PNTJohnstonYang` (`BandWhite/PNTJY.lean`) | 6 | (a), verbatim | D. R. Johnston, A. Yang, *Some explicit estimates for the error term in the prime number theorem*, arXiv:2204.01980v2, **Corollary 1.2** with **Table 1**, row `X = log 2`: `\|θ(x) − x\| ≤ A₁ x (log x)^B e^{−C√(log x)}` for `log x ≥ X`, `A₁ = A + 0.01 = 9.40`, `B = 1.515`, `C = 0.8274`. Published in J. Math. Anal. Appl. 527 (2023) 127460. | Checked against the text of arXiv v2 (Table 1, Corollary 1.2). `Chebyshev.theta x = ∑_{p ≤ x} log p`. The journal version's table was not consulted. |
| `Literature.DumitriuEdelmanGUE` (`Literature/RandomMatrix.lean`) | 6 | (a), restatement | I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002) 5830–5847, §2.3, **Theorem 2.12** (with the closing remark of its proof) and eq. (2), `β = 2`. | Verbatim: `Audit.DumitriuEdelmanTheorem212` (`Audit/DumitriuEdelman.lean`): `H_2 = (1/√2) tridiag(N(0,2); χ_{2(n−1)}, …, χ_2)` in DE's order, `χ_k` the length of `k` i.i.d. Gaussians; the unordered eigenvalue density is `c_H^2 \|Δ\|² e^{−½∑λ²}`. Reduction: `dumitriuEdelmanGUE_of_de` (the site reversal conjugates DE's matrix into `deTridiag` after a measure-preserving relabelling of the coordinates). DE's explicit constant equals `(∫ gueWeight)^{−1}` (`deConstH_two`). On the source: Theorem 2.12 asks for increasing order but displays the unordered density (read literally it would integrate to `1/n!`); eq. (7) writes `∏_{i≠j}` for `∏_{i<j}`. Neither affects the statement used. |
| `Minors.CornerPairLaw` for all pairs of corners (`hpair`) | 1, 2, 3, 7, 8 | model | The definition of the frozen GUE array, not an input. | Not vacuous: `Audit.exists_gueArray` (`Audit/Model.lean`), the infinite array of i.i.d. Gaussian coordinates with the sorted eigenvalues of its corners. |
| `Profile`, `hψsupp`, `η`, `β`, `C`, … | all | data | — | Not vacuous: `Audit.exists_profile` (`Audit/ProfileExists.lean`), a normalized smooth bump supported in `(−ln 2, ln 2)`. |

No input of the eight theorems remains in class (b): the two (b) inputs that are not
reformulations are proved, and each of the others is stated verbatim and shown to imply the
project's form.

## 2. The headline theorems with verbatim hypotheses

`Audit/Headline.lean` restates the eight theorems with suffix `_cited`. Besides data, parameters
and the array model, their only hypotheses are the verbatim statements above:

| Theorem | Published hypotheses |
|---|---|
| `Audit.typical_array_mellin_poles_final_ln_cited` | `AGZTheorem252GUE`, `JNTheorem13Series` |
| `Audit.cgn_topGrav_final_ln_cited` | `AGZTheorem252GUE`, `JNTheorem13Series`, `OkounkovTheorem1` |
| `Audit.typical_array_airy_plateau_poles_final_ln_cited` | `AGZTheorem252GUE`, `JNTheorem13Series` |
| `Audit.prime_phase_and_zero_mode_final_ln_cited` | `AGZTheorem252GUE` |
| `Audit.prime_phase_plateau_final_ln_cited` | `AGZTheorem252GUE` |
| `Audit.tridiagonal_mellin_poles_final_JY_e_ln_cited` | `BandWhite.PNTJohnstonYang`, `DumitriuEdelmanTheorem212` |
| `Audit.typical_array_mellin_poles_final_discrete_cited` | `AGZTheorem252GUE`, `JNTheorem13Series` |
| `Audit.cgn_topGrav_final_riemann_cited` | `AGZTheorem252GUE`, `JNTheorem13Series`, `OkounkovTheorem1` |

Each depends only on `propext`, `Classical.choice`, `Quot.sound` (`#print axioms` at the end of
`Audit/Headline.lean`). Build: `lake build MellinAveraging.Audit.Headline`.

## 3. Literature statements that are not inputs of the headline theorems

The following `def … : Prop` in `Literature/` are not hypotheses of any of the eight theorems:
`AiryAsymptoticsRight`, `AiryAsymptoticsLeft`, `SzegoPlancherelRotachEdge`, `KrasikovBound`
(`SpecialFunctions.lean`); `GaudinMehtaGUE`, `LedouxRiderUpperTail`, `ExtendedAiryLimitGUEMinors`,
`StochasticAiryUniversality` (`RandomMatrix.lean`); `PrimeNumberTheoremErrorTerm`,
`PNTExplicitExponent`, `RosserSchoenfeldNthPrime` (`NumberTheory.lean`; `PNTExplicitExponent` is
derived from Johnston–Yang, `BandWhite.pntExplicitExponent_of_johnstonYang`). Where the docstrings
of `Literature/*.lean` and of the original headline theorems differ from this table (citations
marked as unchecked, `AiryGenusExpansion` and `OlverUniformEdge` described as published), this
table is the current account.

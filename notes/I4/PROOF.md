# Input (I4): Gaussian growth of `Z(v) = E_G 𝔷(v)` and the exchange of `E_G` with the Taylor series

Notation (as in `WhiteNoiseLimit/Route.lean`): finite site set `ι`, a real symmetric `H₀` with
nonpositive off-diagonal entries and `H₀ ≥ 0`, temperatures `t_a ≥ 0`, `T = Σ_a t_a`,
`F₀ = Π_a Tr e^{-t_a H₀}`. A centred Gaussian potential `U = M g` (`g` standard Gaussian on a
finite index set `Λ`, `M : ι → Λ → ℝ`), covariance `C = cov M`, `σ_j² = C_jj`.

    𝔷(v; U) = Π_a Tr e^{-t_a (H₀ + v diag U)},      Z(v) = E_g 𝔷(v; M g).

(The paper's `√2 v V` is `v U` with `U = √2 V`.)

## 0. What "I4 holds only in quartic form" meant, and what is used downstream

* `Main.lean`, `TridiagonalRouteInputs.gauss_growth` already states I4 in quartic form,
  `‖Z_u(v)‖ ≤ K (1+u)^A e^{c₄ |v|⁴}` with `K, A, c₄` independent of `u`; the comment there
  ("local-time exponential moments grow like `e^{Cλ²t³}`, so only the quartic form holds") is
  the heuristic of §B below. `Route.airy_of_route_pow` / `GaussianTail.truncation_of_power_growth`
  accept growth `e^{c|v|^p}`; `airy_tri` uses it at `p = 4`, radius `R = 4`, so **only the bound on
  the circle `|v| = 4`, polynomial in `u`, is ever used.**
* `Route.airy_of_route` (the `e^{c|v|²}` version) is not used by `Main`.

## A. Exchange of `E_G` and the power series (proved: `I4/Exchange.lean`)

By `thermalZ_word_expansion` (I2), `𝔷_k(U) = Σ_x w_k(x) Π_r U_{x_r}` with
`Σ_x |w_k(x)| ≤ T^k F₀ / k!`. Hence `|𝔷_k(U)| ≤ F₀ (T ‖U‖_∞)^k / k!` and

    Σ_k |v|^k |𝔷_k(U)| ≤ F₀ e^{T|v| ‖U‖_∞} ≤ F₀ Σ_j e^{T|v| |U_j|},

which is `g`-integrable (`E e^{c|U_j|} ≤ 2 e^{c²σ_j²/2}`). By Fubini (`integral_tsum` /
dominated convergence) `Z(v) = Σ_k v^k E 𝔷_k`, a power series converging on all of `ℂ`; so `Z`
is entire, `taylorCoeff Z k = E_g 𝔷_k(M g)` (uniqueness of coefficients,
`taylorCoeff_eq_of_hasSum`), and `Σ_{k≤m} taylorCoeff Z k = E_g sitePoly w m (M g)`. This
discharges `gauss_entire` and `gauss_taylor` for the concrete `Z`.

## B. The `e^{c|v|²}` form: true at fixed `(L, Ω)`, false uniformly

*True, non-uniform.* By the complex domination `|𝔷(v;U)| ≤ 𝔷(Re v; U)`
(`norm_prod_trace_exp_coupling_le`) and Part A at real `s`, with Isserlis and
`|C_ij| ≤ σ_max²`: `E 𝔷_{2k} ≤ (T^{2k} F₀/(2k)!) (2k-1)!! σ_max^{2k}`, so

    |Z(v)| ≤ F₀ e^{T² σ_max² |v|²/2}.

For the corner, `σ_max² = max_j Var U_j ≍ 2 κ(0) (L/(j+1))^{1/3}` with `κ(0) ≈ Ω/π = 2^k/π`: on
the near window `c = T²σ_max²/2 ≍ 2^k u^{-4/3}`, which grows faster than any power of `u`. The
truncation `truncation_of_gaussian_growth'` needs `c ≤ (m+1)/8` with `m ≤ 2k`: it fails.

*False uniformly.* For real `s`, Jensen on the spectral measure of a unit vector `ψ` gives
`E Tr e^{-t(H₀+sU)} ≥ e^{-t⟨ψ,H₀ψ⟩ + t² s² Var⟨ψ,Uψ⟩/2}`. Take `ψ` a smooth bump of width `w`
(in the edge variable `x`, `1/Ω ≪ w ≪ 1`) near the edge: `⟨ψ,H₀ψ⟩ ≈ w^{-2} + O(1)`,
`Var⟨ψ,Uψ⟩ = (ψ²)ᵀC(ψ²) ≈ 2/w` (white noise of strength `√2`). With `w = 2/(t s²)`:
`Z(s) ≥ e^{t³ s⁴/4 - O(t)}` for `s² ≤ Ω t^{-1}`. A bound `K u^A e^{c s²}` with `c, K, A`
independent of `u` fails at `s² ≍ Ω/t` since `t Ω² ≫ c Ω/t + A log u` (`t = β(2/u)^{2/3}`,
`Ω = 2^k`, `k ≍ (u/768)^{1/3}`). So `e^{c|v|²}` cannot hold uniformly; the uniform growth is
quartic, `e^{c t³|v|⁴}` (the continuum `e^{Cλ²t³}` with `λ = |v|²`).

## C. The uniform quartic bound (proof)

Hypotheses (abstract; verified for the paper's objects in §D):
* (HK) heat kernel: `[e^{-τH₀}]_{jj} ≤ ρ τ^{-1/2}` for all `τ > 0`, all `j`;
* (CV) covariance (spectral side): `ℓᵀ C ℓ ≤ λ Σ_j ℓ_j²` for all `ℓ ∈ ℝ^ι`.
Put `μ = s² λ T / 2`, `θ = λ ρ T^{3/2}`.

**C1. Domination.** `|Z(v)| ≤ E 𝔷(Re v; U)` (existing `norm_prod_trace_exp_coupling_le`).

**C2. Discrete Feynman–Kac (Trotter).** For `n` slices, `δ_a = t_a/n`, `K_a = e^{-δ_a H₀}`
(entrywise `≥ 0`), `D_a = diag(e^{-δ_a s U})`:
`Tr e^{-t_a(H₀ + sU)} = lim_n Tr (K_a D_a)^n` (Lie–Trotter). Expanding the matrix product
along closed paths, `Π_a Tr (K_a D_a)^n = Σ_P W(P) e^{-s⟨ℓ(P), U⟩}` with `W(P) ≥ 0`,
`ℓ_j(P) = Σ_a δ_a #{steps of the a-th loop at j}`, `Σ_j ℓ_j = T`.

**C3. Gaussian average.** `E e^{-s⟨ℓ,U⟩} = e^{s² ℓᵀCℓ/2} ≤ e^{(s²λ/2) Σ_j ℓ_j²}`
(`integral_exp_gaussLin`, (CV)).

**C4. Jensen over sites.** With weights `ℓ_j/T`:
`exp(Σ_j (ℓ_j/T)(μ ℓ_j)) ≤ Σ_j (ℓ_j/T) e^{μ ℓ_j}`.

**C5. Reassembly into rank-one perturbations.** `ℓ_j e^{μ ℓ_j}` is again a path weight:
with `X_{a,j} = K_a (1 + ε_a E_j)`, `ε_a = e^{μ δ_a} - 1`, `E_j = e_j e_jᵀ`,

    E Π_a Tr (K_a D_a)^n ≤ Σ_j Σ_a (t_a/T) [X_{a,j}^n]_{jj} Π_{b≠a} Tr X_{b,j}^n.

(Marking the step of loop `a` at which the site `j` is visited and rotating the trace.)

**C6. Rank-one renewal.** For `X = K(1 + εE_j)`, `R_m = [X^m]_{jj}`, `κ_m = [K^m]_{jj}`:
`X^m - K^m = ε Σ_i X^i K E_j K^{m-1-i}` gives the discrete renewal equation

    R_m = (1+ε) κ_m + ε Σ_{l=1}^{m-1} R_l κ_{m-l},

hence `R_m ≤ (1+ε) Σ_q ε^q κ^{⋆(q+1)}(m)` (iterated convolution, gaps `≥ 1`). Also
`Tr X^m ≤ Tr K^m + m ε R_m` (telescoping, `K^{m-i} X^{i} ≤ X^m` entrywise).

**C7. Largest gap + exponential tilt.** For `c` antitone, `c ≤ b`, any `z ∈ (0,1]`, any `A`
with `c(g) ≤ A` whenever `(q+1) g ≥ m`:
`c^{⋆(q+1)}(m) ≤ (q+1) A z^{-m} (Σ_{g≥1} b(g) z^g)^q` (induction on `q`; split the last gap).
With `b(g) = ρ (gδ)^{-1/2}`, `z = e^{-ηδ}`, `Σ_{g≥1} g^{-1/2} e^{-ηδ g} ≤ C (ηδ)^{-1/2}`,
`ε ≤ 2μδ`, and `η = (q+1)/t`:

    ε^q c^{⋆(q+1)}(m) ≤ (q+1) A e^{q+1} (2Cμρ√t)^q (q+1)^{-q/2}.

For the sum over `j`, `Σ_j A_j = Tr e^{-(t/(q+1)) H₀}`; for the other loops
`A = ρ ((q+1)/t)^{1/2}`. Since `(ey)^q (q+1)^{-q/2} ≤ e^{c y²} 2^{-q}`-summable, with
`y = 2Cμρ√t ≍ s² θ`:

    E 𝔷(s) ≤ Σ_a (t_a/T) Ξ₁(y) max_q (q+1)^{-3/2} Tr e^{-(t_a/(q+1))H₀}
                 × Π_{b≠a} (Tr e^{-t_b H₀} + μρ√t_b Ξ₂(y)),        Ξ_i(y) ≤ C e^{c y²}.

**C8. Paper's parameters.** `t_a = β_a (2/u)^{2/3}` so `T^{3/2} ≍ 1/u`; `λρ = O(1)` (§D) so
`θ ≍ 1/u` and `y ≍ s²/u`. `Tr e^{-τ H₀} ≤ 4(log L/τ)^{3/2} + 2` (`free_trace_le_log`) is a power
of `u` and of `q`. Hence `|Z_u(v)| ≤ K u^A e^{c |v|⁴/u²} ≤ K u^A e^{c|v|⁴}`: the quartic form
of `gauss_growth`, with `c₄ → 0`.

## D. The two inputs for the paper's objects

**(HK) for `H₀ = paperEdgeOp L`.** Diagonal `2L^{2/3}`, off-diagonals `-L^{1/6}√(j+1) ≥ -L^{2/3}`.
Entrywise `e^{-τH₀} ≤ e^{-2τL^{2/3}} e^{τL^{2/3} A}` (`A` = adjacency of the path), and
`(A^{2k})_{jj} ≤ C(2k,k) ≤ 4^k/√(k+1)`, so
`[e^{-τH₀}]_{jj} ≤ E[(N/2+1)^{-1/2}]`, `N ~ Poisson(2τL^{2/3})`, `≤ (2/e)^{s} + (s/2+1)^{-1/2}`
with `s = τL^{2/3}`: `ρ = C L^{-1/3}`.

**(CV) for the prime-Gaussian potential on the near window.** `U_j = c_j V_G(y_j)`,
`C_ij = c_i c_j κ(y_i - y_j)`, `κ(z) = (Ω/π) Σ_p (log p/p) cos(ω_p z)`. Then
`ℓᵀCℓ = (Ω/π) Σ_p (log p/p) G(log(p/Q))`, `G(s) = |Σ_j z_j e^{iΩ s y_j}|²`, `z_j = c_j ℓ_j`.
PNT summation by parts (`prime_sum_vs_integral`):
`|Σ_p (log p/p) G(log(p/Q)) - ∫_0^1 G| ≤ K 2^{-k} e^{-δk}(3 sup G + ∫_0^1 |G'|)`.
Main term: `(1/π)∫_0^Ω |f̂|² ≤ (e^{1/2}/π) ∫ e^{-ω²h²/2} |f̂|² = (e^{1/2}/π)(√(2π)/h)
Σ_{ij} z_i z_j e^{-(y_i-y_j)²/(2h²)} ≤ (C/h) Σ z_j²` for points with gaps `≥ h`, `Ωh ≤ 1`.
Error: `sup G ≤ D Σ z²` (`D` sites), `∫|G'| ≤ 2(∫_0^Ω|f̂|²)^{1/2}(∫_0^Ω|f̂_1|²)^{1/2} ≤ (2C X/h) Σz²`
(`f̂_1` with weights `(y_j - y_0) z_j`, `X` = window length). So
`λ ≤ c_max² (C/h)(1 + K e^{-δk}(D h + X))`: `λρ = O(1)` as long as the window satisfies
`X ≪ e^{δk}` (`δ = 8c√(log 2) - log 2 > 0`, already the paper's condition). The edge window has
`X` polynomial in `u ≍ k³`, so this holds.

*Caveat on conventions.* Over all `L` sites the prime-Gaussian field has long-range
(quasi-periodic) correlations at distances `≳ e^{δk}` not controlled by the PNT error term, and
(CV) with `λρ = O(1)` is false there; the uniform bound must be applied to the near-window
Gaussian model (the `CornerPhase` convention: `D` depths, edge-relative positions, prefactors
`√2 (L/(L-d))^{1/6}`). `Main.TridiagonalRouteInputs.gauss_taylor` currently writes the Gaussian
model with `primeM` on `Fin (L u)` at positions `ySite i = (3/2)(i+1)^{2/3}` (bulk sites
`1..L u`, spacing `≥ 1 ≫ 1/Ω`); for those positions the sites are nearly uncorrelated with
variance `≍ Ω` each and no uniform bound holds. The Lean results below are stated for an
arbitrary Gaussian model `M` and an arbitrary `H₀`, so they apply to whichever convention the
assembly fixes; the instantiation needs the near-window model.

---

## E. The new model (2026-11-17): Dumitriu–Edelman-type tridiagonal with i.i.d. noise

`G(v) = G₀ + v N(ξ)`: `G₀` deterministic (diagonal `0`, off-diagonals `μ_i = Γ(i+½)/Γ(i)`),
`N(ξ) = Σ_l ξ_l N_l` with i.i.d. standard Gaussians `ξ = (g_i, r_i)`, `N_l = E_ii` (for `g_i`) or
`s_i (E_{i,i+1} + E_{i+1,i})` (for `r_i`). Edge operator `H(v) = L^{1/6}(2√L - G(v))`, thermal
product `𝔷(v; ξ) = Π_a Tr e^{-t_a H(v)}`. In the notation of `I4/GaussMatrix.lean`:
`A = L^{1/6}(2√L·1 - G₀)`, `B_l = -L^{1/6} N_l`, `𝔷 = matZ A B t ξ`, `Z = gaussMatZ A B t`.

### E1. Proved (Lean, no hypotheses beyond `t_a ≥ 0`)
* `I4.hasSum_gaussMatZ`: `Z(v) = Σ_k v^k E_ξ 𝔷_k(ξ)` for all complex `v`, absolutely summable.
  (Majorant from `norm_matZ_le`, `|𝔷(v;ξ)| ≤ N^n e^{T(α + |v| Σ_l β_l |ξ_l|)}`, and the Cauchy
  estimate on `|w| = 2|v|+1`; the coefficients are continuous in `ξ` because they are circle
  integrals, `taylorCoeff_matZ_eq`.)
* `I4.differentiable_gaussMatZ` (`gauss_entire`), `I4.taylorCoeff_gaussMatZ`,
  `I4.sum_taylorCoeff_gaussMatZ` (`gauss_taylor`: Taylor polynomial of `Z` = `E_ξ` of the Taylor
  polynomial of `𝔷(·;ξ)`).
* `I4.norm_gaussMatZ_le`: `|Z(v)| ≤ C e^{c|v|²}`, `C = N^n e^{Tα} 2^{|Λ|}`,
  `c = T² Σ_l β_l²/2` (`α, β_l` entry sums of `|A|`, `|B_l|`). True at each size, **not uniform**:
  `Σ_l β_l² ≍ L^{1/3}·L` here.
* `I4.norm_trace_exp_le_modulus`: `|Tr e^{-tC}| ≤ Tr e^{-t C'}`, `C'_{jj} = Re C_{jj}`,
  `C'_{jk} = -|C_{jk}|`. This is the correct replacement of `norm_prod_trace_exp_coupling_le`
  (which needs a *diagonal* perturbation and a Metzler `H₀`) when the noise is off-diagonal:
  with complex `v` the hopping `μ_i + v s_i r_i` is complex, and `|μ_i + v s_i r_i|` exceeds
  `|μ_i + Re(v) s_i r_i|` by `≈ Im(v)² s_i² r_i²/(2μ_i) = O(L^{-1/2})`, i.e. `O(L^{-1/3})` at the edge
  scale; the bound by the real coupling `Re v` itself is not available.
* `I4.norm_sub_taylor_le_of_nonneg`, `I4.airy_tail_of_nonneg` (see E3).

### E2. Uniformity: i.i.d. noise does not remove the obstruction
With identity covariance the Schur/`log Ω` issue disappears, but the obstruction of §B is the
local time, not the correlation: for real coupling `x`,
`E_ξ e^{x⟨ℓ, ξ⟩} = e^{x²‖ℓ‖²/2}` with `‖ℓ‖² = Σ_j ℓ_j² (+ bond terms)`, and in edge units
`‖ℓ‖² ≤ T · max_j ℓ_j ≤ T² L^{1/3}` (a path sitting on one site). The bound is attained to
leading order by the same localized-bump argument as in §B (a well of width `w ≍ 1/(t s²)` in the
SAO with noise strength `s`): `Z(s) ≥ e^{t³ s⁴/4 - O(t)}` for real `s` in the continuum range.
Hence `|Z_u(v)| ≤ K u^A e^{c|v|²}` with `K, A, c` independent of `u` is false; the uniform form is
quartic. The size-dependent `c` of `norm_gaussMatZ_le` makes `truncation_of_gaussian_growth'`
inapplicable (it needs `c ≤ (m+1)/8`, `m ≍ k`).

### E3. What the truncation actually needs, and the positivity reduction (recommended route)
For this model all Gaussian Taylor coefficients are nonnegative:
`Z_k := E_ξ 𝔷_k(ξ) ≥ 0` for every `k`. Proof: `-t_a H(v) = -2t_a L^{2/3} + t_a L^{1/6}(G₀ + vN(ξ))`
and `G₀ ≥ 0`, `N_l ≥ 0` entrywise, so `e^{t L^{1/6}(G₀ + vN)} = Σ_n (tL^{1/6})^n (G₀ + vΣ_l ξ_l N_l)^n/n!`
and the `v^k` coefficient of each trace (and, by Leibniz, of the product over `a`) is a polynomial
`Σ_{x : Fin k → Λ} w(x) Π_r ξ_{x_r}` with `w(x) ≥ 0` (sums of traces of words in the
nonnegative matrices `G₀`, `N_l`). For independent centred Gaussians
`E Π_r ξ_{x_r} = Π_l E ξ_l^{#x⁻¹(l)} ≥ 0` (odd moments vanish, even ones are `(2j-1)!!`).
Exchanging `E_ξ` with the series is `taylorCoeff_gaussMatZ`. (With correlated noise — the old
sinc model — Wick products can be negative and this fails.)

Consequently, for every real `R ≥ 1` (`I4.norm_sub_taylor_le_of_nonneg`):

    |Z(1) - Σ_{k≤m} Z_k| = Σ_{k>m} Z_k ≤ Z(R) / R^{m+1}.

So step (3) of the route needs **only a real-coupling bound at one `R > 1`**:
`Z_u(R) = E_ξ Π_a Tr e^{-t_a L^{1/6}(2√L - G₀ - R N(ξ))} ≤ K u^A` (e.g. `R = 2`, with `d_u ≥ k`
giving the error `K u^A 2^{-(k+1)}`). This is the thermal moment of the same tridiagonal model
with noise strength `R` (the `β = 2/R²` analogue), with no complex coupling, no growth in `v`
and no Taylor bookkeeping — the same kind of input I5 needs at `R = 1`. The positivity of the
`Z_k` is not yet formalized: it needs the word expansion of `WhiteNoiseLimit/WordExpansion.lean`
with the site projectors replaced by the noise matrices `N_l` (`wordMat` with letters `N_{x_r}`),
the nonnegativity `wordMat_nonneg`, the Leibniz rule over boundaries (`IsSitePoly.mul` with
nonnegative weights), and `CorrelatedDiag.integral_monomial` (`E Π ξ = monoP ≥ 0`).

### E4. Uniform bound itself (if wanted): status
The Feynman–Kac/Jensen reduction of `I4/FKBound.lean` (old, diagonal noise) carries over to the
diagonal part `g_i`; for the bond noise `r_i` the path weights are polynomial,
`E(μ_i + x s_i r_i)^{2n_i} ≤ μ_i^{2n_i} e^{2 n_i² x² s_i²/μ_i²}` (`n_i` = traversals of bond `i`,
`s_i²/μ_i² ≈ 1/(4i)`), and the Jensen step over bonds gives bond rank-one perturbations. The
remaining analytic inputs (rank-one renewal bounds, the heat kernel bound
`[e^{-τH₀}]_{jj} ≤ C L^{-1/3} τ^{-1/2}`, free trace bounds at `τ ≍ u^{-2/3}/q`) are as in §C.
With E3 none of this is needed for the route.

---

## F. Paper model `a_i = -i^{-1/6}V(y_i)`, `b_i = √i - ½ i^{-1/6} W(y_i)` (helper Overleaf eq:cl-abprime)

Edge operator `H(v) = L^{1/6}(2√L - G₀ - v N(ξ))`; noise coordinates `ξ = (-V(y_i))_i ∪ (-W(y_i))_i`
(jointly Gaussian, centred, `V ⊥ W`), directions `E_ii ≥ 0` and `½ i^{-1/6}(E_{i,i+1}+E_{i+1,i}) ≥ 0`.
`Z(v) = E_ξ 𝔷(v; ξ)`, `Z_k` its Taylor coefficients (`= E_ξ 𝔷_k`, `taylorCoeff_gaussMatZ`).

### F1. Positivity of the Gaussian Taylor coefficients — where it holds
`-t H(v) = -2tL^{2/3} + t L^{1/6}(G₀ + v Σ_l ξ_l N_l)` with `G₀ ≥ 0`, `N_l ≥ 0` entrywise, so
`e^{-tH(v)} = e^{-2tL^{2/3}} Σ_n (tL^{1/6})^n (G₀ + vΣξ_l N_l)^n / n!` and the `v^k` coefficient of
each trace, and by Leibniz of the product over boundaries, is
`Σ_{x : Fin k → Λ} w(x) Π_r ξ_{x_r}` with `w(x) ≥ 0` (traces of words in nonnegative matrices).
Hence

    Z_k = Σ_x w(x) E[Π_r ξ_{x_r}]     (after exchanging E with the series).

(a) **Independent noise** (the site-independent comparison model: i.i.d. unit diagonal, bonds
`√i + r_i/2`): `E Π_r ξ_{x_r} = Π_l E ξ_l^{#x⁻¹(l)} ≥ 0`. **Positivity holds.**

(b) **Correlated noise with nonnegative covariance entries** `C(l,l') ≥ 0`: Isserlis gives
`E Π_r ξ_{x_r} = Σ_{matchings} Π C ≥ 0`. **Positivity holds** (`CorrelatedDiag.isserlis_matching`).

(c) **Band-limited (sinc) noise**: `κ(z) = sin(Ωz)/(πz)` has negative lobes, so `C(l,l') < 0` for
some pairs, and `E Π ξ` can be negative. The argument **fails exactly at the step
`E[Π_r ξ_{x_r}] ≥ 0`**, and it fails path by path. Take a closed walk crossing two bonds twice
each. Its weight `(μ+vε₁)²(μ+vε₂)²` has `v²` coefficient `μ²(ε₁²+ε₂²+4ε₁ε₂)`. If
`ε₂ = -ε₁` in law (`C₁₂ = -1`), its mean is `-2μ² < 0`.
  - *Diagonal part with any covariance: positivity still holds*, by Feynman–Kac instead of
    Isserlis. For a real diagonal potential `U` and Metzler `H₀`,
    `𝔷(v;U) = E^{paths}[w e^{-v⟨ℓ,U⟩}]` with `w, ℓ ≥ 0`. So the even coefficients
    `E^{paths}[w⟨ℓ,U⟩^{2j}]/(2j)!` are ≥ 0 *pointwise in U*. The odd ones have mean 0 by
    `U ↦ -U` symmetry. Formally: discrete Trotter (`trot_eq_sum`) gives positive exponential sums,
    whose even central differences `Σ w (e^{λh/2}-e^{-λh/2})^{2j}` are ≥ 0. This survives
    `m → ∞` and gives `c_{2j} = lim Δ_h^{2j}/((2j)! h^{2j}) ≥ 0`. Not formalized.
  - *Bond part:* open. A clean fix for the paper is to make the bond two-point function
    nonnegative, e.g. Fejér weights `α_p² ∝ (1 - ω_p/Ω) log p/p`, so `κ̂` is a triangle and
    `κ(z) ∝ (sin(Ωz/2)/z)² ≥ 0`. This is still an approximate identity, so the white-noise limit
    is unchanged, and (b) then applies.

### F2. Route step (3) with positivity (proved: `I4.airy_of_route_pos`)
Under F1, `|E_θ P - m_B| ≤ wick + Re Z(R)/R^{m+1} + e_white` for every real `R ≥ 1`
(`norm_sub_taylor_le_of_nonneg`). At `R = 2`, `m = d_u ≥ k`: `Re Z(2)/2^{d+1} ≤ Re Z(2) 2^{-k}`
(`tail_two_le`).

### F3. The real-coupling bound `Z_u(2) ≤ K u^A` (lattice-white model): plan and status
For real `s`, with no complex domination needed:
1. *Bond-to-site reduction* (operator inequality). With `b_i = μ_i + ε_i`,
   `⟨x,(G-G₀)x⟩ = Σ_i ε_i(x_i²+x_{i+1}²) - Σ_i ε_i(x_i-x_{i+1})²`.
   On bonds with `|ε_i| ≤ μ_i/2`, the second sum is at most `½` of the kinetic part of `H₀`
   (`paperEdgeOp_quadForm`). Elsewhere, `(x_i-x_{i+1})² ≤ 2x_i²+2x_{i+1}²` against the confining
   potential; such bonds near the edge have probability `e^{-cL}`. Hence
   `H(s) ≥ ½H₀ - L^{1/6} diag(ε_i + ε_{i-1}) - (rare)`, and `Tr e^{-tH}` is monotone
   (`trace_exp_le_of_quadForm`). This reduces to diagonal noise with covariance `≤ 4×` lattice-white.
2. *Diagonal noise with covariance `≤ λ I`*: `I4.integral_thermalRe_le` (proved) bounds
   `E Π_a Tr e^{-t_a(H₀ + sU)}` by rank-one Trotter products with `μ' > s²λT/2`.
3. *Rank-one renewal bounds* (§C6–C7), the *heat kernel* `[e^{-τH₀}]_{jj} ≤ C L^{-1/3}τ^{-1/2}` (§D),
   and the *free trace* `Tr e^{-τH₀} ≤ 4(log L/τ)^{3/2}+2` (`free_trace_le_log`, existing).
   With `t_a = β_a(2/u)^{2/3}` this gives `θ = λρT^{3/2} ≍ 1/u` and `Z_u(2) ≤ K u^A`.
Status: steps 2 and the free trace are formalized; steps 1 and 3 are not. (For a covariance
dominated by `c × lattice-white`, step 2 applies with `λ = c L^{1/3}`.)

### F4. Exact statement for the assembly (replacing `gauss_growth`)
Replace the field `gauss_growth` of `TridiagonalRouteInputs` by the two fields

    gauss_pos : ∀ u j, 0 ≤ (PrimeNoise.taylorCoeff (Z u) j).re ∧ (PrimeNoise.taylorCoeff (Z u) j).im = 0
    gauss_real : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → (Z u 2).re ≤ K * (1 + u) ^ A

and in `airy_tri` use `I4.airy_of_route_pos … (c := fun j => (taylorCoeff (Z u) j).re)
(R := 2)` together with `I4.tail_two_le` (`d_u ≥ k`) in place of
`airy_of_route_pow … (R := 4)`. Here `hc : taylorCoeff (Z u) j = ↑(c j)` follows from `gauss_pos`
via `Complex.ext`, and `0 ≤ (Z u 2).re` holds because `Z u 2 = Σ_j c_j 2^j ≥ 0`.

---

## G. Status against `TridiagDE.DEGaussI4 β` (Fejér-tapered model, both covariances ≥ 0)

* `entire`: **proved**, `I4.deGaussI4_entire` (`β ≥ 0`). Proof: `gaussZDE = gaussMatZ`
  (`gaussZDE_eq_gaussMatZ`; the noise matrix is linear in the depth vector), then
  `differentiable_gaussMatZ`.
* `taylor`: **proved**, `I4.deGaussI4_taylor` (`β ≥ 0`), from `sum_taylorCoeff_gaussMatZ`.
* `coeff_nonneg`: **not yet**. Plan, with every analytic ingredient already in Lean:
  1. *Truncate.* `Z^M(s) := E_g Π_a e^{-τ_a c} Tr Σ_{n<M} (τ_a(c-H₀) + s τ_a N(g))^n/n!` for real `s`,
     `c = 2L^{2/3}`; then `c - H₀ ≥ 0` entrywise.
  2. *Positivity of the truncation.* As a function of `(s, ξ)` with `ξ = refValDEG g`, each truncated
     product is a nonnegative combination of monomials `s^k Π_r ξ_{x_r}`, because the entries of
     `N` in `ξ` have nonnegative directions (`depthSiteN`, `depthBondN` place `ξ` with coefficient
     +1). This is a `PosPoly` predicate closed under `+`, `·`, nonnegative constants and variables
     (as `I5Compare.IsPosExp`). So `Δ_h^{2j}` in `s` at `0` maps monomials to `h^k fdc(2j,k) Πξ`.
     Here `fdc ≥ 0` (Stirling numbers, `Δ_1^n r^k(0) = n! S(k,n)`; or use only `k = 2j` after the
     limit), and `E Π_r ξ_{x_r} = matchSum (cov refMDE) x ≥ 0` (`isserlis_matching`), because
     `cov refMDE ≥ 0` entrywise under the Fejér taper (`κ ∝ sin²(Ωz/2)/z² ≥ 0`). That last fact
     still has to be proved from the definition of `ampV`, `ampW`.
  3. *Limit.* `Z^M(s) → Z(s)` for real `s` (dominated convergence; majorant `matMajorant`), so
     `fdiff Z h (2j) ≥ 0` is real for `h > 0`, and `I4.taylorCoeff_nonneg_of_fdiff`
     (`I4/DiagPositivity.lean`, proved) gives the even coefficients. Odd coefficients vanish by
     `g ↦ -g` (`measurePreserving_pi` + `gaussianReal_map_neg`, `iteratedDeriv_comp_neg`); or
     apply step 2 with odd `n` as well, since all monomial moments are ≥ 0.
* `real_bound` (`Re Z(2) ≤ K (1+log₂ L)^A`, uniform): **not yet**. Plan in §F3. The diagonal
  Feynman–Kac/Jensen step is proved (`I4.integral_thermalRe_le`); bond-to-site, the rank-one
  renewal bounds and the heat kernel are open.
* `second_moment` (`E_g P_u² ≤ K u^A`): **not yet**. With `|P_u| ≤ Σ_{j≤d}|𝔷_j|` and the Cauchy
  estimate on the circle of radius 2, `E P_u² ≤ 4 E sup_{|v|=2}|𝔷(v;ξ)|²`. Uniformity needs the same
  local-time input as `real_bound`. The non-uniform `matMajorant` bound is not enough.

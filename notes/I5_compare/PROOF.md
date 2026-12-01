# Input (I5) by comparison with the GUE / Dumitriu–Edelman model

Status: mathematics (this file) + Lean (`MellinAveraging/I5Compare/`). Paper labels only
(`sec:Tridiag`, `eq:Jinfty`, `eq:mB`); no paper text is reproduced. Companion: the
Feynman–Kac route in `notes/I5_fk/PROOF.md`. The two routes share the step
"paper's band-limited noise → white noise" (here §3–4, there Prop. B); this file supplies the
**all-discrete** replacement of the continuum step "white noise → Airy" (there Prop. C, via
Gorin–Shkolnikov + Ramírez–Rider–Virág + Borisov) by "white lattice noise → Dumitriu–Edelman
= GUE → Airy" (§5), which uses only the proved EFBL (`ThermalMoments.gueInputs_mean`, rate
`L^{-2/3}`, from the cited Olver asymptotics) and the cited `Literature.DumitriuEdelmanGUE`.

"poly(u)" = `K(1+u)^A` with `K, A` depending only on the number `n` of boundaries and on
`β_± = max/min β_a`.

---------------------------------------------------------------------------------------------

## 0. Verdict

1. **The rate needed.** The `white` field of `Main.TridiagonalRouteInputs` asks for
   `|Re Z_u(1) − m_B(u)| ≤ poly(u)·2^{-k}` at the prime scale `k = m` (`Ω = 2^m`). Since
   `IsEdgeScale u k` forces `k ≈ (1/8)(2u/3)^{1/3}`, this is `exp(−Θ(u^{1/3}))`: much weaker
   than any `L^{-c} = 2^{-cu}`, but with **no slack in the power of `Ω`**: the band-limited
   noise of the paper's Gaussian model produces an error of exact order `Ω^{-1}` (§2), so
   `poly(u)·Ω^{-1}` is both necessary and sufficient. The final theorem
   `tridiagonal_mellin_poles_route` only has rate `exp(−(log 2/16)(2/3)^{1/3}u^{1/3}) = 2^{-m/2}`
   (from the `√ρ` pruned fraction), so weakening `white` (and `TridiagonalInputs.airy`) to
   `poly(u)·2^{-k/2}` would cost nothing downstream; what the Mellin argument really needs is
   decay faster than every power of `u`.
2. **`O(L^{-c})` is false.** A finite-`L` comparison of the paper's model with DE/GUE within
   `O(L^{-c})` provably cannot hold in the following sense: with `W` the white-noise lattice
   model (same matrix, i.i.d. `N(0,2)` diagonal), Theorem A(ii) gives the rigorous lower bound
   `E_W F − E_P F ≥ E_Z F − F(0) ≥ S(Ω)`, where `S(Ω)` is an explicit free (noise-less)
   quantity, `S(Ω) ≈ t^{-1/2}/(π^{3/2}Ω)` (continuum, small `t`), verified on the lattice
   (§2). Since `E_W F` does not depend on `Ω` and converges to `m_B` (numerically to within
   `0.2%` at `L = 10^5`; rigorously §5 + EFBL), `|E_P F − m_B| ≍ t^{-1/2}Ω^{-1} ≍ u^{1/3}2^{-m}`.
3. **What is proved (Lean, no sorry).** Theorem A (`fk_compare`): the matrix Feynman–Kac
   covariance comparison for Gaussian site potentials (Lie–Trotter + positivity), and
   Theorem B (`abs_gauss_sub_le_of_dominating`, `white_of_dominating`,
   `white_half_of_dominating`): (I5) reduced to a dominating white-noise model plus free
   (noise-less) high-pass estimates. The structural step of §5 (DE off-diagonal noise →
   diagonal noise, kinetic sandwich) is formalized as exact matrix/form statements
   (`I5Compare/BondSite.lean`).
4. **What is not proved.** (I5) itself. After Theorems A/B and §5 everything left is an estimate
   on the **free** lattice walk (no randomness in the operator): first moments of the high-pass
   energy of occupation times (at scale `Ω` and at the lattice scale), Gaussian tails of the
   maximal occupation time, the growth bound at doubled noise, plus moment facts for χ
   variables. These are the lemmas L3.1–L3.8 of `notes/I5_fk/PROOF.md` and §6 below; none is
   formalized here. So the comparison route **works** (it is not obstructed), at the needed
   rate `poly(u)·Ω^{-1}` for the noise-shape step and `poly(u)·L^{-1/6}` for the
   white-vs-GUE step, but it does not close in this session.

---------------------------------------------------------------------------------------------

## 1. Objects

* Sites `z = 1..L` (Lean `Fin L`, `i ↔ z = i+1`); edge at `z = L`.
  `J₀ = tridiag(0; √z)` (`tridiag 0 paperHop`), `H₀ = L^{1/6}(2√L − J₀)` (`paperEdgeOp L`).
  `H₀` is symmetric with off-diagonal entries `−L^{1/6}√z ≤ 0`, and
  `ψᵀH₀ψ = L^{1/6}Σ_z √z (ψ_{z+1}−ψ_z)² + Σ_z W_z ψ_z²`, `W_z ≥ 0` (`paperEdgeOp_quadForm`).
* Temperatures `t_a = β_a(2/u)^{2/3}` (`paperTau`), `a = 1..n`; `T = Σ_a t_a`.
* Thermal product with site potential `x`: `F(x) = Π_a Tr e^{−t_a(H₀ + diag x)}`
  (`I5Compare.thermalR`; `= Re thermalZ H₀ x t 1`).
* Gaussian site potentials `x = M g` (`g` standard Gaussian, covariance `C = cov M`):
  `E_C F := E F(Mg)` (`gaussThermal H₀ t M`, depends only on `C`: `gaussThermal_eq_of_cov_eq`).
* The paper's model P: `x_z = −L^{1/6} a_z`, `a = primeM g`,
  `cov a = c_z c_{z'} κ(y_z − y_{z'})`, `c_z = −√2 z^{-1/6}`, `y_z = (3/2)z^{2/3}`,
  `κ(w) = Σ_{p ∈ S}(α_p²/2)cos(ω_p w)`, `S` = primes in `(Q, eQ]`, `Ω = 2^m`, `Q = 2^{(8m)²}`.
  By the PNT, `κ` is the sinc kernel `sin(Ωw)/(πw)` up to `O(Ω² ε_Q)` on `|w| ≲ Q/(Ω log Q)`:
  band-limited white noise with cutoff `Ω` in the edge coordinate `x = (L+1−z)L^{-1/3}`.
* The white lattice model W: `x_z = −L^{1/6} w_z`, `w_z ~ N(0,2)` i.i.d. (`C^W = 2L^{1/3}·I`).
* DE: `G_D = tridiag(g; b)`, `g_z ~ N(0,1)`, `b_z = χ_{2z}/√2`, independent; the spectrum has the
  GUE law (`Literature.DumitriuEdelmanGUE`, sites reversed).
* `m_B(u) = E_SAO Π_a Tr e^{−t_a H_SAO}` (eq:mB); EFBL: `|E_GUE F_L − m_B(u_L)| ≤ poly(u) L^{-2/3}`.

## 2. The Ω-error is exactly first order (obstruction to `L^{-c}`)

By Theorem A(ii) (§3), for any decomposition `C^W = C^P + Z` with `Z ⪰ 0`,
`E_W F − E_P F ≥ E_Z F − F(0) ≥ S := ½ Σ_{zz'} Z_{zz'} ∂_z∂_{z'}F(0)` (the last step:
`e^b − 1 ≥ b` along each Feynman–Kac path, `b = ½ℓᵀZℓ`). `S` is a free quantity:
`∂_z∂_{z'}F(0) = t²∫_0^1 e^{−σtH₀}(z,z') e^{−(1−σ)tH₀}(z',z) dσ` (one boundary).

*Continuum value.* With the bulk heat kernel, the Fourier transform of the two-point kernel in
the separation `r` is `(4πt)^{-1/2}e^{−tx}∫_0^1 e^{−k²tσ(1−σ)}dσ ≈ (4πt)^{-1/2}e^{−tx}·2/(k²t)`;
`Ẑ(k) = 2·1_{|k|>Ω}` gives `S ≈ t^{-1/2}/(π^{3/2} Ω)`: exact order `Ω^{-1}`, coefficient
`> 0` (a cusp `|r|` of the two-point kernel at coinciding points; no cancellation is possible
because `Z ⪰ 0` and the Feynman–Kac weights are positive).

*Lattice check* (`numerics/highpass.py`, exact eigen-decomposition of `H₀`, ideal sinc kernel):

| `t` | `L` | `S·Ω` for `Ω = 1, 2, 4, 8, 16, 32` | continuum `t^{-1/2}/π^{3/2}` |
|---|---|---|---|
| 1.0 | 10⁶ | .074 .093 .084 .078 .076 .076 | .180 (small-`t` formula, not applicable at `t = 1`) |
| 0.3 | 10⁵ | .176 .276 .329 .299 .285 .274 | .328 |

*Monte Carlo* (`numerics/montecarlo.py`, `L = 10⁵`, `t = 1`, 20 000 samples each, edge-truncated
to 640 sites): `E Tr e^{−tH}` = DE `0.3006(25)`, W `0.3061(25)`, SAO value `0.3066`;
P with `Ω = 2, 4, 8`: `0.2054(15)`, `0.2563(21)`, `0.2840(23)`, i.e. deficits
`0.101, 0.050, 0.023` (deficit·Ω `≈ 0.20, 0.20, 0.18`). The `Ω^{-1}` law (power exactly one) is
confirmed, and W and DE agree within the statistical error.

Consequently `|E_P F − m_B| ≥ c t^{-1/2}Ω^{-1} − |E_W F − m_B|`, and `E_W F` is
`Ω`-independent: no bound `O(L^{-c})` for I5 can hold, and the comparison of P with DE/GUE must
resolve the cutoff effect. The `white` rate `poly(u)2^{-k}` is attainable only with the exact
power `Ω^{-1}`.

## 3. Theorem A — Feynman–Kac covariance comparison (Lean: `I5Compare/FeynmanKac.lean`)

**Theorem A.** Let `H₀` be real symmetric with nonpositive off-diagonal entries, `t_a ≥ 0`,
and `C^W = C^P + Z` with all three covariances of Gaussian site potentials (`Z = cov M_Z ⪰ 0`).
Then
(i) `E_P F ≤ E_W F`;
(ii) `E_Z F − F(0) ≤ E_W F − E_P F`;
(iii) `E_W F − E_P F ≤ √(E_{2C^W}F) · √((2/λ²)(E_{λZ}F − F(0)))` for every `λ > 0`.

*Proof.* (a) *Lie–Trotter* (`Trotter.lean`, `tendsto_lie_product`, with rate
`‖(e^{X/N}e^{Y/N})^N − e^{X+Y}‖ ≤ e^{3(x+y)}K(x,y)/N` in the `ℓ^∞` operator norm):
`e^{−t(H₀+diag x)} = lim_N (e^{−tH₀/N} e^{−t diag(x)/N})^N`.
(b) *Positivity*: `e^{−tH₀/N} ≥ 0` entrywise (`exp_nonneg_of_offdiag_nonneg`: shift by a
multiple of `1` to a nonnegative matrix). Hence every entry of `P·diag(e^{−t x_j/N})` is
`P_{ij} e^{⟨ℓ,x⟩}` with `P_{ij} ≥ 0`, and the class `IsPosExp` of finite nonnegative
combinations of `e^{⟨ℓ,x⟩}` is closed under sums and products; so each Trotter approximant
`F_N(x) = Σ_k w_k e^{⟨ℓ_k,x⟩}`, `w_k ≥ 0` (`isPosExp_trotterF`; the `ℓ_k` are minus the
occupation times of the lattice paths: this is the matrix Feynman–Kac formula).
(c) *Gaussian average*: `E e^{⟨ℓ,Mg⟩} = e^{½ℓᵀCℓ}` (`integral_exp_gaussLin`), so
`E_C F_N = Σ_k w_k e^{q_k(C)/2}`, `q_k(C) = ℓ_kᵀCℓ_k ≥ 0` (`trotterF_gauss_repr`).
(d) *Elementary inequalities* (`posExp_ineq`), with `a_k = q_k(C^P)/2`, `b_k = q_k(Z)/2 ≥ 0`:
`e^{a+b} ≥ e^a`; `e^{a+b} − e^a ≥ e^b − 1`; `e^{a+b} − e^a ≤ e^{a+b} b`, Cauchy–Schwarz
`Σ w e^{a+b} b ≤ (Σ w e^{2(a+b)})^{1/2}(Σ w b²)^{1/2}`, and `b² ≤ (2/λ²)(e^{λb} − 1)`.
(e) *Limit* (`tendsto_integral_trotterF`): dominated convergence with the majorant
`Π_a n e^{t_a‖H₀‖} · Π_l (e^{Tc_l g_l} + e^{−Tc_l g_l})`, `c_l = Σ_i|M_{il}|`, valid for all `N`
(`abs_trotterF_le`: `‖(e^{A/N}e^{D/N})^N‖ ≤ e^{‖A‖+‖D‖}`). The inequalities are closed. ∎

Remarks. (1) (i) is the log-convexity of `F` in the potential; (ii) shows that the comparison
error is bounded below by the free response to `Z` (used in §2). (2) The sharp form of (iii),
`E_W F − E_P F ≤ ⟨e^{Q_W}·½ℓᵀZℓ⟩` (loop-measure notation of `I5_fk` §1), is what the
`I5_fk` Prop. B estimates with a maximal-local-time truncation; (iii) is its Lean-friendly
corollary which needs only Gaussian averages.

## 4. Theorem B — reduction to a dominating model (Lean: `I5Compare/Reduction.lean`)

**Theorem B.** If `cov M_W = cov M_P + cov M_Z`, then for every `λ > 0` and every real `m`,
`|E_P F − m| ≤ |E_W F − m| + √(E_{√2M_W}F) √((2/λ²)(E_{√λM_Z}F − F(0)))`
(`abs_gauss_sub_le_of_dominating`). In the `white` form (`white_of_dominating`, `λ = 2^k`):
if for `u ≥ U₀` and `IsEdgeScale u k`

* (W) `|E_W F − m_B(u)| ≤ poly(u) 2^{-k}`,
* (G) `E_{2C^W}F ≤ poly(u)`,
* (H) `E_{2^k Z}F − F(0) ≤ poly(u)`,

then `|E_P F − m_B(u)| ≤ (1+√2)·poly(u)·2^{-k}` — exactly the `white` field. With `λ = 1`
(`white_half_of_dominating`) the first-order free bound (H₁) `E_Z F − F(0) ≤ poly(u) 2^{-k}`
gives `poly(u) 2^{-k/2}`, which is the rate of the final theorem anyway (§0.1).

*The dominating decomposition (lemma (LS), not formalized).* In the route, `Z_u` is the
Gaussian average over the `L u` sites of the edge region (`TridiagonalRouteInputs.L`), of
`y`-diameter `D ≤ poly(u)`. Claim: on these sites `C^P ⪯ (2+δ)L^{1/3}·I` (in `x`-units) with
`δ ≤ poly(u)(ε_Q Ω D + Ω²D³L^{-2/3})`. Sketch: `½ℓᵀC^Pℓ = (Ω/2π)Σ_p (log p/p) f(ω_p)`,
`f(ω) = |Σ_z c_zℓ_z e^{iωy_z}|²`, a trigonometric polynomial with frequencies in a window of
length `D`; Gallagher's inequality on `ω`-intervals of length `1/D` and the PNT on the
corresponding `p`-intervals (relative length `1/(ΩD)`) give
`½ℓᵀC^Pℓ ≤ (1 + O(ε_QΩD))(1/2π)∫_0^Ω f`; on an exactly uniform grid `(1/2π)∫_{|ω|<Ω}f` is the
grid-sinc form, `⪯` the white form (symbol `2·1_{|θ|<θ₀} ≤ 2`, `I5_fk` Lemma 2.1); the
non-uniformity of `y_z` and `c_z` across the window perturbs the sampled sinc by a matrix whose
entries carry an extra factor `|z−z'|·h̄DL^{-2/3}` and whose norm is bounded by the Schur test.
(`I5_fk` §2.4 proves the weaker pathwise `Q_P ≤ C_* Q_W` the same way.) Then
`C^W := (2+δ)L^{1/3}I` dominates `C^P`, `Z := C^W − C^P ⪰ 0` has a square root `M_Z`, and the
extra white variance `δ` changes `E_W` by `O(poly(u)δ)` (Theorem A(iii) with `Z = δI`,
`λ = 1/δ`). `δ ≤ poly(u)2^{-k}` needs `ε_Q Ω D ≤ 2^{-k}`, i.e. an explicit PNT exponent
`c_PNT > √(log 2)/4 ≈ 0.208` (`|θ(x) − x| ≤ Kx e^{−c√log x}`); the project's
`Literature.PNTExplicitExponent` (`c = 1/5`) just misses this, the published explicit forms
quoted in `I5_fk` §0.3 suffice.

*About (H).* (H₁) is a first-moment estimate of the high-pass energy `HF = ½ℓᵀZℓ` of the free
occupation times with exponential weight, i.e. `I5_fk` L3.5 (`⟨HF⟩ ≤ poly(u)/Ω`) plus the
truncation L3.6. (H) at `λ = 2^k` needs exponential moments of `Ω·HF` (true: `Ω·HF` is a sum of
many weakly dependent high modes with variance `≲ τ/(Ω√τ)` each; not written out); the sharp
`Ω^{-1}` is in any case obtained in `I5_fk` Prop. B by truncating at `ℓ* ≤ K_*`, where
`e^{Q_W} = O(1)` deterministically.

## 5. White lattice noise vs Dumitriu–Edelman (the structural step)

Goal: **(E4)** `|E_W F − E_D F| ≤ poly(u) L^{-1/6}`, where `E_D` is over the DE matrix
`G_D = tridiag(g; b)` with `F(G) = Π_a Tr e^{−t_a L^{1/6}(2√L − G)}`. Then by DE (published) and
EFBL (proved), (W) holds with `poly(u)(L^{-1/6} + L^{-2/3}) ≤ poly(u)2^{-k}`.

The DE noise sits on the diagonal (`g`, variance 1) **and** on the bonds (`b_z − √z ≈ r_z/2`).
Entrywise or path-by-path comparison with W fails (a closed lattice path picks up
`Π_z E(b_z²/z)^{m_z} = Π_zΠ_{j<m_z}(1+j/z)` from the bonds and `e^{½Σℓ²}` from the diagonal,
vs `e^{Σℓ²}` for W). The comparison works after rewriting the bond noise **exactly** as site
noise plus a small kinetic perturbation; then only the integrated (occupation-time) noise
along the walk enters, as in Theorem A.

**5.1 Bond-to-site identity (exact; Lean `BondSite.lean`).** For any `d, b`,
`ψᵀ(2√L − tridiag(d; b))ψ = Σ_z b_z(ψ_{z+1} − ψ_z)² + Σ_z (2√L − b_z − b_{z−1} − d_z)ψ_z²`
(`quadForm_free`, with the Dirichlet bond at the edge). Writing `b_z = √z + β_z`:

    L^{1/6}(2√L − G_D) = H_ξ + K_β,  H_ξ := H₀ − L^{1/6} diag(ξ),  K_β := L^{1/6} Σ_z β_z ∇_z∇_zᵀ,
    ξ_z := g_z + β_z + β_{z−1}.                                                      (5.1)

**5.2 Kinetic sandwich (exact; Lean `BondSite.lean`).** If for every bond either
`|β_z| ≤ η√z` or `4L^{1/6}|β_z| ≤ η min(W_z, W_{z+1})`, then `|ψᵀK_βψ| ≤ η ψᵀH₀ψ`, hence

    (1−η)H₀ − L^{1/6}diag ξ  ≤  L^{1/6}(2√L − G_D)  ≤  (1+η)H₀ − L^{1/6}diag ξ          (5.2)

as quadratic forms, and the thermal traces are ordered accordingly
(`trace_exp_le_of_quadForm`). *Probability:* `b_z = |Y|/√2`, `Y ∈ ℝ^{2z}` standard, is
`1/√2`-Lipschitz, so `log E e^{s(b_z − Eb_z)} ≤ s²/4` (Gaussian concentration) and
`P(|b_z − Eb_z| ≥ r) ≤ 2e^{−r²}`; with Watson's inequality `√(z−¼) < Eb_z ≤ √z`,
`|Eb_z − √z| ≤ 1/(7√z)`. Since `W_z ≥ 0.58 L^{2/3}` for `z ≤ L/2`, the hypothesis of (5.2) holds
with `η = L^{-1/2}log L` off an event of probability `≤ L^{-10}`.
*Expectations:* `(1±η)H₀ − V` vs `H₀ − V` (`V = L^{1/6}diag ξ`): by the energy bound
`H₀ ≤ 2(H₀ − V) + 2K(ξ)` (`EnergyBound` with the lattice decomposition of the Gaussian noise,
random `K` with Gaussian tails) and Hölder on eigenvalues
`Tr e^{−(1−2η)tH} ≤ (Tr e^{−tH})^{1−2η} L^{2η}`, the thermal products change by
`poly(u)·η·(1 + K)` in `L¹` after Cauchy–Schwarz with (G). Error `poly(u)L^{-1/2}log L`.

**5.3 χ → Gaussian (Feynman–Kac).** In the Trotter representation of §3 the site potential
`−L^{1/6}ξ` enters only through `E e^{⟨s,ξ⟩}`, `s_z = L^{1/6}·(occupation time at z) ≥ 0`, and
by independence `E e^{⟨s,ξ⟩} = Π_z e^{s_z²/2}·Π_z M_z(s_z + s_{z+1})`,
`M_z(r) = E e^{rβ_z}`. Let `ξ^G` use `β^G_z ~ N(μ_z, σ_z²)` with the same mean and variance.
From the exact moments `E b_z^k = Γ(z + k/2)/Γ(z)`: `E(β_z − μ_z)³ = O(z^{-1/2})`,
`E β_z⁴ = O(1)`, so for `0 ≤ r ≤ 1` `|log M_z(r) − μ_z r − σ_z²r²/2| ≤ C(r³z^{-1/2} + r⁴)`, and
for all `r ≥ 0` `|log M_z(r) − μ_z r − σ_z²r²/2| ≤ r²/4` (concentration and Jensen). Along a
loop configuration `Σ_z ρ_z ≤ C(ℓ*)² L^{1/3}·T L^{1/6}·L^{-1/2} + C(L^{1/6}ℓ*)³ T L^{1/6}
= O(t² L^{-2/3}) + O(t^{5/2}L^{-1/3})` on `{ℓ* ≤ K_*}` (sites `z ≥ L/2`; deeper sites are
killed, `I5_fk` L3.8), hence `|E_ξ F − E_{ξ^G} F| ≤ ⟨e^{Q_{ξ^G}}(e^{Σρ} − 1)⟩ ≤ poly(u)L^{-1/3}`
with the maximal-local-time truncation (`I5_fk` L3.6). Error `poly(u)L^{-1/3}`.

**5.4 Gaussian 1-dependent site noise vs white (Theorem A).** `C^{ξ^G}` is tridiagonal with
`Var ξ_z = 1 + σ_z² + σ_{z−1}²`, `Cov(ξ_z, ξ_{z+1}) = σ_z²`, and `σ_z² < 1/4` (Watson), so by
Gershgorin `C^{ξ} ⪯ 2I` (Lean `BondSite.lean`, `quadForm_cov_xi_le`). Theorem A with
`C^P := C^{ξ}`, `C^W := 2I`, `Z := 2I − C^{ξ}`:
`ℓᵀZℓ = Σ_z σ_z²(ℓ_{z+1} − ℓ_z)² + Σ_z(1 − 2σ_z² − 2σ_{z−1}²)ℓ_z²` — the lattice gradient
energy of the occupation times plus `O(Σℓ_z²/z)`, both `O(L^{-1/3})` relative to
`Q_W = Σ_z ℓ_z²` for the free walk. Theorem A(iii) at `λ = 1` and (G):
`0 ≤ E_W F − E_{ξ^G}F ≤ poly(u)·L^{-1/6}`. The deterministic mean `μ_z + μ_{z−1}`
(`|·| ≤ 2/(7√z)`) shifts the potential by `O(L^{-1/3})` in the edge region and changes `F` by a
factor `e^{O(T L^{-1/3})}`. Error `poly(u)L^{-1/6}`.

**5.5 Assembly.** (5.2)–(5.4): `|E_D F − E_W F| ≤ poly(u)L^{-1/6}`; with DE and EFBL,
`|E_W F − m_B(u)| ≤ poly(u)L^{-1/6}` — input (W) of Theorem B, with a lot of room
(`L^{-1/6} = 2^{-u/6} ≪ 2^{-k}`). Exponent obtained: `c = 1/6` (needed: any `c > 0`).

## 6. The remaining (free-walk) estimates

All of these concern the free operator `H₀` only (or the Gaussian white model through `ℓ*`):

* (F1) `⟨HF_Ω⟩ ≤ poly(u)Ω^{-1}` — `I5_fk` L3.4–L3.5 (two-point Fourier bound for the bridge).
* (F2) Gaussian tails of the maximal occupation time `ℓ*` and Kac moments — `I5_fk` L3.6.
* (F3) killing, starting points, leaving the edge region — `I5_fk` L3.7–L3.8.
* (F4) lattice gradient energy `⟨Σσ_z²(ℓ_{z+1}−ℓ_z)² e^{Q}⟩ ≤ poly(u)L^{-1/3}⟨1⟩`: same method as
  (F1) with `θ` near `π` (`1 − cos θ ≥ 1` there), i.e. L3.5 at `θ₀ = π/2`.
* (G) `E_{2C^W}F ≤ poly(u)`: `e^{2Q_W} ≤ e^{2sℓ*}` and (F2), or the I4 rank-one bound
  (`MellinAveraging/I4/FKBound.lean`, `integral_thermalRe_le`).
* (χ) the χ moment facts of §5.2–5.3 (Gamma-function identities, Watson's inequality, Gaussian
  concentration for Lipschitz functions).
* (E) the energy bound for Gaussian lattice noise with random constant of Gaussian tail (§5.2).

## 7. The theorem that would discharge I5, and the exponent

With (F1)–(F4), (G), (χ), (E), the PNT input of `I5_fk` §0.3, `DumitriuEdelmanGUE` and
`OlverUniformEdge` (cited):

    |E_P F − m_B(u)| ≤ poly(u)·(Ω^{-1} + Ω²ε_Q + L^{-1/6}) ≤ poly(u)·2^{-k}      (u ≥ U₀),

the `Ω^{-1}` from `I5_fk` Prop. B (or `Ω^{-1/2}` from Theorem B at `λ = 1`), the `L^{-1/6}`
from §5. Needed: `poly(u)2^{-k}` for `white` as stated; `poly(u)2^{-k/2}` suffices for the final
Mellin theorem after weakening `white`/`airy`.

## 8. Lean map (`MellinAveraging/I5Compare/`, all `sorry`-free)

| file | content |
|---|---|
| `Trotter.lean` | `norm_exp_sub_one_sub_le`, `norm_pow_sub_pow_le`, `norm_trotter_sub_le` (rate), `tendsto_lie_product` |
| `FeynmanKac.lean` | `IsPosExp` and closure, `exp_nonneg_of_offdiag_nonneg`, `thermalR`, `trotterF`, `isPosExp_trotterF`, `tendsto_trotterF`, `abs_trotterF_le`, `posExp_ineq`, `gaussThermal`, `tendsto_integral_trotterF`, `trotterF_gauss_repr`, `gaussThermal_eq_of_cov_eq`, **`fk_compare`** (Theorem A) |
| `Reduction.lean` | **`abs_gauss_sub_le_of_dominating`** (Theorem B), `white_of_dominating`, `white_half_of_dominating` |
| `BondSite.lean` | §5.1–5.2 exact parts: `bond_to_site`, `abs_kinetic_le`, form sandwich `quadForm_deEdgeOp_le`/`le_quadForm_deEdgeOp`, trace sandwich `trace_exp_deEdgeOp_le`/`le_trace_exp_deEdgeOp` (the Gershgorin bound of §5.4 is not formalized) |
| `RandomBond.lean` | new model (I5′, `PROOF_I5prime.md` §2): `hopWt_eq_prod_bondCount`, `integral_prod_trace_tridiag_pow_randomBond`, `integral_prod_trace_sub_randomBond` |

See `PROOF_I5prime.md` for the changed model (Gaussian bonds vs Dumitriu–Edelman).

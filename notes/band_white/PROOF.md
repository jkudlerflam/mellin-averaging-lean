# Band-limited (Fejér) Gaussian model vs lattice-white model (step 3 of the §4.2 chain)

Paper: §4.2, eq:cl-abprime, the restoring estimate eq:cl-restore (Fejér weights
`α_p² = (2Ω log p/(πp))(1 - ω_p/Ω)`). Lean: `MellinAveraging/BandWhite/`. Paper text is not
reproduced; labels only.

## 0. Statement

Rank `L`, `u = log₂ L`, `k = rankBand L` (the prime band; `Ω = 2^k`), `D = cornerDepth β L`
(sites; edge depth `D_e = D L^{-1/3} ≍ κ_β u³`), `τ_a = paperTau (β a) L`, `T = Σ_a τ_a`.
`H₀ = paperEdgeOp L` (diagonal `2L^{2/3}`, bonds `-h_j`, `h_j = L^{1/6}√(j+1) ≤ L^{2/3}`),
`ψᵀH₀ψ = Σ_j h_j(ψ_j - ψ_{j+1})² + Σ_j W_j ψ_j²`, `W_j ≥ 0` (`paperEdgeOp_quadForm`).
For a symmetric matrix `H`: `𝔷(H; t) = Π_a Tr e^{-t_a H}`.

* **Band** (`TridiagDE.gaussZDEr β L 1`): `E_g 𝔷(H₀ + N^B(g); τ)`, `N^B = tridiag(U^B, B^B)`
  supported at depths `< D`, `U^B`, `B^B` the Gaussian Fejér fields (`refMDE`).
* **White** (the I5′ convention, `I5Compare.diagLaw`, `I5Compare.bondLawW`): `G = tridiag(g, b)`,
  `g_j ~ N(0,1)`, `b_j = √(j+1) + r_j/2`, `r_j ~ N(0,1)`, all independent, all sites;
  `H^W = L^{1/6}(2√L - G) = H₀ + N^W`, `N^W = tridiag(-L^{1/6} g, -(L^{1/6}/2) r)` (no mean shift;
  Lean `BandWhite/WhiteModel.lean`, `white_thermProd_eq`).

**Theorem.** For every `ε ∈ (0,1)` there are `K, A, L₀` with, for `L ≥ L₀`,

    |E_band 𝔷 - E_white 𝔷| ≤ K (1+u)^A Ω^{-(1-ε)/(1+ε)}.

(With a fourth-order free-walk estimate, §6.4, the exponent becomes `1` and the bound
`K(1+u)^A Ω^{-1} log L`; the paper's eq:cl-restore predicts `(log Ω)/Ω`. Downstream any
exponent `c > 0` suffices: `DEWhiteI5 β c`.)

Inputs: Johnston–Yang's explicit PNT (published, §3), the shared growth estimate
`I4.UniformGaussGrowth` (proved in `MellinAveraging/I4/`).

## 1. Bond → site (exact) and the sandwich

For `N = tridiag(U, B)`: `offdiag(B) = diag(B_j + B_{j-1}) - Σ_j B_j ∇_j∇_jᵀ`, `∇_j = e_j - e_{j+1}`, so

    H₀ + N = H₀ + diag(ξ) - K_B,   ξ_j = U_j + B_j + B_{j-1},   ψᵀK_Bψ = Σ_j B_j (ψ_j - ψ_{j+1})².

If every bond has `|B_j| ≤ η h_j` or `4|B_j| ≤ η min(W_j, W_{j+1})` then `|ψᵀK_Bψ| ≤ η ψᵀH₀ψ`
(`I5Compare.abs_kinetic_le`), hence `(1-η)H₀ + diag ξ ≤ H₀ + N ≤ (1+η)H₀ + diag ξ` and by trace
monotonicity (`trace_exp_le_of_quadForm`) `𝔷((1+η)H₀ + diag ξ) ≤ 𝔷(H₀+N) ≤ 𝔷((1-η)H₀ + diag ξ)`.
Rescaling: `𝔷(cH₀ + diag ξ; t) = 𝔷(H₀ + diag(ξ/c); ct) = thermalRe H₀ (c t) (ξ/c)`.

(Lean: `η = L^{-1/6}`, threshold `|B_j| ≤ √L/4` suffices for every bond, `bondOK_of_abs_le`;
bad events by a Chernoff weight instead of Cauchy–Schwarz, `tridiag_site_reduce`, error
`K(1+u)^A L^{-1/6}`. The mean-shift discussion below applies only to the older μ/s white model.)
Take `η = L^{-1/6}`. Band: `|B_j| ≲ √(Ω log L)` at depth `< D`, `h_j ≥ L^{2/3}/√2`: the condition
fails with probability `≤ e^{-L}`. White: `B_j = -L^{1/6}(μ - √ + s r_j)`; for `j+1 ≥ L/4` the
first condition needs `|r_j| ≲ L^{1/3}`, for `j+1 < L/4` the second one (`W_j ≥ L^{2/3}`) needs
`|r_j| ≲ L^{1/3}`; failure probability `≤ L e^{-L^{2/3}/16}`. The white mean
`m_j = L^{1/6}(√(j+1) - μ_{j+1}) ∈ [0, L^{1/6}/(4√(j+1))]` contributes the site potential
`(Sm)_j = m_j + m_{j-1}` with `0 ≤ Sm ≤ L^{-1/3} + L^{-1/2} W`; it is absorbed in `η` and a factor
`e^{±T L^{-1/3}}`.

*Bad event.* `𝔷(H) ≤ L^n e^{T(4L^{2/3} + 3 max|N_e|)}`; Cauchy–Schwarz with the failure
probabilities gives `≤ e^{-L^{2/3}/64}` once `T ≤ 1/1024` (true for large `u`).

## 2. The two site-noise Gaussian models and domination

Site-reduced noises (centred Gaussian, linear in the underlying standard Gaussians):
`ξ^B = U^B + S B^B` (supported at depths `≤ D`), `ξ^W = -L^{1/6}(g + S(s ⊙ r))` (all sites),
`(Sx)_j = x_j + x_{j-1}`. Covariances `C^B = C_U + S C_B Sᵀ`, `C^W = L^{1/3}(I + S diag(s²) Sᵀ)`.
`C^W` has nonnegative entries, `C^W ⪯ 2L^{1/3}·I`.

**Domination (§3).** `C_U ⪯ (1+δ) L^{1/3} P_E` and `C_B ⪯ (1+δ) L^{1/3} diag(s²) P_E` (raw site
and bond blocks separately), hence `C^B ⪯ (1+δ) C^W` (removing independent raw variables only
lowers the covariance). `δ ≤ K(1+u)^A (2^{-4k} + 2^{2k} L^{-1/3})`.

## 3. Fejér kernel and the PNT (Lean `BandWhite/PNTJY.lean`, `BandWhite/Fejer.lean`)

**Literature (Johnston–Yang, arXiv:2204.01980, Cor. 1.2 with Table 1, row `X = log 2`):**
`|θ(x) - x| ≤ 9.40 x (log x)^{1.515} exp(-0.8274 √log x)` for `x ≥ 2` (`A₁ = 9.39 + 0.01`).
It implies `PrimeNoise.PNTErrorTerm K 0.8` (`(log x)^{1.515} e^{-0.0274√log x}` is bounded), so
`prime_sum_vs_integral` holds with `c = 0.8` and the window error is
`e^{-8(0.8)√(log 2) k} ≤ 2^{-7.6k}`.

Fejér: `F_Ω(z) = (1/π)∫_0^Ω (1 - ω/Ω) cos(ωz) dω = 2 sin²(Ωz/2)/(πΩz²) ≥ 0`, `∫ F_Ω = 1`.
The site field has covariance `κ_V(y - y') = Σ_p (α_p²/2) cos(ω_p(y - y'))`, and for weights `v`
at positions `y_i` with prefactors `c_i`:

    Σ_{ij} v_i v_j c_i c_j κ_V(y_i - y_j) = (Ω/π) Σ_p (log p/p)(1 - ω_p/Ω) f(ω_p),
    f(ω) = |Σ_i v_i c_i e^{iωy_i}|² ≥ 0,

`= (1/π)∫_0^Ω (1-ω/Ω) f + (PNT error ≤ (Ω/π)·2^{-7.6k}(3 sup f + TV f))`
(`prime_sum_vs_integral` with `F(s) = (1-s) f(Ωs)`). Main term:
`(1/2π)∫_{-Ω}^{Ω}(1-|ω|/Ω) f = Σ v_i v_j c_i c_j F_Ω(y_i - y_j)`. On the grid `y_i = h̄ i`,
`c_i = 1` (`h̄ = L^{-1/3}`, `θ₀ = Ω h̄ ≤ π`) it is exactly
`(1/(2π h̄)) ∫_{-θ₀}^{θ₀} (1 - |θ|/θ₀)|v̂(θ)|² dθ ≤ L^{1/3} Σ v_i²` (Parseval). The actual positions
and prefactors differ from the grid by `|c_i c_j - 1| ≤ D/L`, `|y_i - y_j - h̄(i-j)| ≤ h̄|i-j| D/L`
on the edge region, an entrywise error `≤ Ω D/L + Ω² h̄ D²/L` (`|F_Ω| ≤ Ω/(2π)`,
`|F_Ω'| ≤ Ω²/(4π)`), and `|Σ v_i v_j e_{ij}| ≤ D Σ v² max|e|`. So δ as in §2.

Two more covariance facts used in §6:
* entries: `|C^B_{ij}| ≤ L^{1/3} φ(i - j) + e` with the grid Fejér `φ(n) = h̄ F_Ω(h̄ n)` (sites)
  plus the analogous bond term, `Σ_n φ(n) = 1`, `φ(n) ≤ min(θ₀/(2π), 2/(πθ₀ n²))`, `e` as δ/L^{1/3};
* row sums: `r_i := Σ_j ((1+δ)C^W - C^B)_{ij} ≤ 2δ L^{1/3} + 2 L^{1/3} R(i)` with
  `R(i) = Σ_{|n| > d(i)} φ(n) ≤ 8/(π θ₀ d(i))` (Lean `fejerTail`), `d(i)` = distance of `i` to the ends of the band
  region (the edge and depth `D`); `r_i ≤ 2.1 L^{1/3}` always.

## 4. Feynman–Kac comparison with Hölder (Lean `BandWhite/FKHolder.lean`)

Trotter level `m` (`I4.trot`, `I4.fkW`, `I4.fkL`, `I4.integral_trot_gauss`):
`E_C trot_m = Σ_P w_P e^{½ ℓ_Pᵀ C ℓ_P}`, `w_P ≥ 0` (`H₀` Metzler). For `C_P ⪯ C_W`,
`Z = C_W - C_P`, `b_P = ½ℓ_PᵀZℓ_P ≥ 0`, and `1 < p' < 2`, `1/p + 1/p' = 1`:

    0 ≤ E_W trot_m - E_P trot_m = Σ w (e^{Q_W} - e^{Q_P}) ≤ Σ w e^{Q_W} b
      ≤ (Σ w e^{p Q_W})^{1/p} (Σ w b)^{(2-p')/p'} (Σ w b²)^{(p'-1)/p'}.

(`e^{a+b} - e^a ≤ e^{a+b} b`; Hölder; `b^{p'} = b^{2-p'} b^{2(p'-1)}` and Hölder again.)
`Σ w e^{pQ_W} = E_{pC_W} trot_m`, `b ≤ ½ λ_W L^{1/3} Σ_j ℓ_j²` with `λ_W L^{1/3} = ‖C_W‖`, and
`x² ≤ 2e^x` gives `Σ w b² ≤ (λ_W²/2) E_{2L^{1/3}I} trot_m`. Let `m → ∞` (`I4.tendsto_trot` and
dominated convergence; the `Σ w b` bound below is uniform in `m`).

The same inequality with `C_P = C`, `C_W = (1+δ)C` gives `|E_{(1+δ)C} - E_C| ≤ … δ^{(1-ε)/(1+ε)}`
(here `b = (δ/2)ℓᵀCℓ` and `Σ w b ≤ δ·(growth)`).

## 5. Sensitivity in the sandwich parameters (Lean `BandWhite/Sandwich.lean`)

For `c ∈ [1-η, 1+η]`: `|E_{C/c²} 𝔷(H₀ + diag ξ; c t) - E_C 𝔷(H₀ + diag ξ; t)| ≤ K(1+u)^A η`:
* temperature: `|x| e^{-sx} ≤ (2.5/s)(e^{-0.6 s x} + e^{-1.5 s x})` for all real `x`, so
  `|∂_s Tr e^{-sH}| ≤ (2.5/s)(Tr e^{-0.6sH} + Tr e^{-1.5sH})` (spectral), and the resulting
  thermal products at temperatures in `[τ/2, 2τ]` are bounded by `UniformGaussGrowth`;
* noise scale: `E_{cC}` is increasing in `c` (Feynman–Kac), and `E_{c'C} - E_{cC} ≤ (c'/c - 1)·`
  `E_{(c'+1)C}·(const)` by `e^{c'q} - e^{cq} ≤ (c'-c) q e^{c'q} ≤ (c'-c)/(1)·e^{(c'+1)q}`.

## 6. The free estimates (Lean `BandWhite/Free*.lean`)

All for the single-loop free Trotter path measure `w_p = [p closed] Π_r K(p_r, p_{r+1})`,
`K = e^{-(t/m)H₀}`, `ℓ_i(p) = (t/m)#{r : p_{r+1} = i}`; multi-loop sums factorize and
`b(Σ_a ℓ^a) ≤ n Σ_a b(ℓ^a)` (`Z ⪰ 0`), `Σ_p w_p = Tr e^{-tH₀}` (`free_trace_le_log`).

### 6.1 Homogeneous cycle domination (operator level)
`Hom` = the cycle `ℤ/(L+1)` with diagonal `2L^{2/3}` and bonds `-L^{2/3}`. Embedding
`Fin L ↪ ℤ/(L+1)`: `-H₀ ≤ -Hom|_{Fin L}` entrywise (equal diagonal; `h_j ≤ L^{2/3}`; the missing
bond `(L-1, 0)` is `0 ≤ L^{2/3}`). For Metzler matrices this gives
`0 ≤ e^{-sH₀}(i,j) ≤ e^{-s Hom}(i,j) = κ_s(i-j)`,
`κ_s(n) = (1/(L+1)) Σ_{q < L+1} e^{-2sL^{2/3}(1-cos θ_q)} cos(θ_q n)`, `θ_q = 2πq/(L+1)`.
Path level: for every closed path in `Fin L`, `w_p ≤ w^{Hom}_p`, so for every path functional
`Φ ≥ 0`, `Σ_p w_p Φ(p) ≤ Σ_{p ⊂ Fin L} w^{Hom}_p Φ(p) ≤ Σ_{p} w^{Hom}_p Φ(p)`.

### 6.2 Cycle kernel bounds (explicit DFT)
* `κ_s(0) ≤ 1/(L+1) + (π/(8 s L^{2/3}))^{1/2}` (`1 - cos θ ≥ 2θ²/π²`, sum vs integral);
* `0 ≤ κ_a(0)κ_b(0) - κ_a(n)κ_b(n) ≤ (n²/2)(ρ_a κ_b(0) + κ_a(0) ρ_b)`,
  `ρ_s = (1/(L+1))Σ_q θ_q² e^{-2sL^{2/3}(1-cos θ_q)} ≤ C (s L^{2/3})^{-3/2} + C/L`.

### 6.3 Second moments
* `G(i) := Σ_p w_p ℓ_i² = (t/m)² Σ_{r,r'} K^{|r-r'|}(i,i) K^{m-|r-r'|}(i,i) ≤ G_* := C t L^{-2/3}`
  (6.1 entrywise, 6.2), uniformly in `m`.
* `D(i,j) := Σ_p w_p (ℓ_i - ℓ_j)² ≤ D_*(|i-j|) := C t L^{-2/3} min(1, |i-j| L^{-1/3} t^{-1/2})`
  (path domination 6.1, then the cycle formula
  `Σ_p w^{Hom}_p (ℓ_i - ℓ_j)² = 2(t/m)² Σ_{r,r'} (κ_a(0)κ_b(0) - κ_a(n)κ_b(n))`, 6.2).
* deep sites (operator level, `H₀` itself): for `i` at depth `≥ D/2`,
  `G(i) ≤ C t² (e^{-c t D_e} + L² e^{-D_e²/(64 t)})` — Dirichlet decoupling at depth `D/4`
  (Duhamel), `H₀|_{deep} ≥ W ≥ c D_e` on the deep block, Gaussian off-diagonal decay of `κ_s`
  (`κ_s(n) ≤ e^{-|n|x + 2sL^{2/3}(cosh x - 1)}`).

### 6.4 The high-pass first moment
`b = ½ℓᵀZℓ = ½ Σ_i r_i ℓ_i² - ¼ Σ_{i≠j} Z_{ij}(ℓ_i - ℓ_j)²` (exact, `Z` symmetric) and
`-Z_{ij} ≤ |C_P|_{ij}` for `i ≠ j` (`C_W` has nonnegative entries), so pathwise

    b ≤ ½ Σ_i r_i⁺ ℓ_i² + ¼ Σ_{i≠j} |C_P|_{ij} (ℓ_i - ℓ_j)²,

and with 6.3 and §3:

    Σ_p w_p b ≤ ½ G_* Σ_{depth i < D/2} r_i⁺ + ½·2.1 L^{1/3} Σ_{depth i ≥ D/2} G(i)
               + ¼ Σ_{i≠j} |C_P|_{ij} D_*(|i-j|)
             ≤ C (1+u)^A (log L / Ω + δ D_e + e^{-c u^{7/3}}).

(Layers: `Σ_i R(i) ≤ (2/(πθ₀)) Σ_{d ≤ D} 1/d ≲ L^{1/3} log L/Ω`; pair term:
`Σ_n φ(n) min(1, |n| L^{-1/3} t^{-1/2}) ≲ (log(L)/θ₀) L^{-1/3} t^{-1/2}`.)
A fourth-order version (`Σ w b² ≲ (log L/Ω)²`) would allow `p' = 2` and the exponent `1`.

## 7. Assembly and error budget

    E_band 𝔷 ≤ E_P^{(1-η)} + bad ≤ E_{(1+δ)W}^{(1-η)} + Δ ≤ E_W^{(1-η)} + Δ + Δ_δ
            ≤ E_white 𝔷 + Δ + Δ_δ + Δ_η + bad,

and symmetrically from below (`E_P ≤ E_{(1+δ)W}` by monotonicity, and `E_{(1+δ)W} - E_P ≥ 0`),
where `E^{(c)}_C = E_{C/c²} thermalRe H₀ (cτ)`:
* `Δ ≤ G^{1/p} (C(1+u)^A log L/Ω)^{(1-ε)/(1+ε)} G'^{ε/(1+ε)}` (§4, §6.4),
* `Δ_δ ≤ K(1+u)^A δ^{(1-ε)/(1+ε)}`, `δ ≤ 2^{-4k} + 2^{2k}L^{-1/3}` (§3),
* `Δ_η ≤ K(1+u)^A L^{-1/6}` (§5), bad `≤ e^{-L^{2/3}/64}` (§1).
Since `2^{2k} ≤ L^{1/12}` and `log L ≍ u`, the total is `K(1+u)^{A'} Ω^{-(1-ε)/(1+ε)}`.

Composition (Lean `BandWhite/Compose.lean`): with I5′ (white → Dumitriu–Edelman, `L^{-1/2}`;
named hypothesis until it lands), DE = GUE (`Literature.DumitriuEdelmanGUE`) and EFBL
(`L^{-2/3}`): `DEWhiteI5 β c` for every `c < 1`.

## 8. Lean map (all sorry-free, axioms `propext, Classical.choice, Quot.sound`)

* §1: `Sandwich.lean` (`thermal_sandwich`), `Reduce.lean` (`bondOK_of_abs_le`, `tridiag_site_reduce`).
* §2: `SiteModels.lean` (`bandU/bandB/bandSite`, `whiteU/whiteB/whiteSite`, envelopes `rhoEnv`,
  `kapEnv`), `CovSite.lean` (`covQ_bandSite_le`, `abs_cov_bandSite_le`, `rowsum_bandSite_le`,
  `highpass_pathwise`), `WhiteModel.lean`.
* §3: `PNTJY.lean`, `Fejer.lean`, `FejerCov.lean`, `Domination.lean`.
* §4: `FKHolder.lean` (and its `sc_` copy in `SiteCompare.lean`).
* §5: `Sensitivity.lean`.
* §6: `FreeKernel*.lean`, `FreeMoments.lean`, `FreeDeep.lean`, `HighPassSum.lean`
  (`highpass_loop_bound`: the first moment is `≤ K(1+u)^12 2^{-k}`).
* §7: `SiteCompare.lean` (`site_band_white`, exponent `(1-ε)/(1+ε)` for every `ε ∈ (0,1)`),
  `Compose.lean` (`band_white_step3`; `deWhiteI5_of_JY : DEWhiteI5 β c` for `0 < c < 1`, with
  `I5Compare.latticeW_sub_airyMomentB`). The band model is cut at depth `D`, the white model has
  noise at all sites; the deep (white-only) rows enter `rhoEnv` and are controlled by
  `loopG_deep_le`, so no separate decoupling step is needed.
* I4 covariance inputs: `DECov.lean` (`negPartDE_le_entErr`, `deCovWhite : DECovWhite β 2`,
  `deCovWhite_hδ` (`c = 4`), `deCovWhiteS : DECovWhiteS β 6`, `deGaussI4`).
* Headline: `Final.tridiagonal_mellin_poles_final_JY` (inputs: genus expansion, Johnston–Yang PNT,
  Olver, Dumitriu–Edelman).

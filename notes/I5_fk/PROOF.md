# Input (I5) by a quantitative Feynman–Kac argument

Status: mathematical proof (this file) + partial Lean formalization (`MellinAveraging/I5FK/`).
Paper labels only (`sec:Tridiag`, `eq:Jinfty`, `eq:mB`); no paper text is reproduced.

Throughout, "poly(u)" means a factor `K (1+u)^A` with `K, A` depending only on the number `n` of
boundaries and on `β_± = max/min β_a`; "absolute constant" means a numerical constant.

---------------------------------------------------------------------------------------------

## 0. The statement and the rate that is actually needed

### 0.1 Objects

* Sites `z ∈ V = {1,…,L}` (paper numbering; Lean `Fin L`, site `i ↔ i+1`).
  `G(a) = A + diag(a)`, `A_{z,z+1} = A_{z+1,z} = √z` (`tridiag a paperHop`, eq:Jinfty).
* `λ := 2√L`, `h̄ := L^{-1/3}`.
* Temperatures `τ_a = β_a (2/u)^{2/3}` (`a = 1..n`), `s_a := τ_a L^{1/6}`, `s := Σ_a s_a`,
  `τ̄ := Σ_a τ_a`. Observable
  `F(a) := ∏_a e^{-λ s_a} Tr e^{s_a G(a)} = ∏_a Tr e^{-τ_a L^{1/6}(2√L - G(a))}`.
* Three centred Gaussian laws of the diagonal `a ∈ ℝ^V`, written `E_C` for covariance `C`:
  - **P** (the paper's Gaussian model, Lean `primeM`): `C^P_{zz'} = c_z c_{z'} κ(y_z - y_{z'})`,
    `c_z = -√2 z^{-1/6}`, `y_z = (3/2) z^{2/3}`,
    `κ(w) = Σ_{p∈S} (α_p²/2) cos(ω_p w) = (Ω/π) Σ_{p∈S} (log p/p) cos(ω_p w)`,
    `S = primes in (Q, eQ]`, `Ω = 2^k`, `Q = 2^{(8k)²}`, `ω_p = Ω log(p/Q) ∈ (0, Ω]`.
  - **G** (grid sinc, auxiliary): `C^G_{zz'} = 2 S_0(z - z')`, `S_0(m) = sin(θ₀ m)/(π m)`,
    `S_0(0) = θ₀/π`, `θ₀ := Ω h̄`.
  - **W** (white, Lean `iidM`/`edgeMoment 2`): `C^W = 2·Id`.
* `m(τ) := airyMoment τ` (eq:mB; Lean `AiryExpansion.airyMomentB β u = airyMoment τ`).

### 0.2 Target

(I5) as used downstream (`Main.TridiagonalRouteInputs.white`): with `Z_u(1) = E_{C^P} F`,
for `u ≥ U₀` and the prime scale `k` (`IsEdgeScale u k`),

    |E_{C^P} F - m(τ)| ≤ K (1+u)^A 2^{-k}.                                          (0.1)

### 0.3 Size of the needed rate

`IsEdgeScale u k` gives `2^{(8k)³} ≤ edgeY u = (3/2) 2^{2u/3}`, hence

    k ≤ (1/8) (2u/3 + 1)^{1/3},   Ω = 2^k ≤ exp(0.09 (u+2)^{1/3}),   L ≈ 2^u.

So `2^{-k} = exp(-Θ(u^{1/3}))`, while `L^{-c} = 2^{-cu}`. Consequently:

* **any** rate `poly(u) L^{-c}` with `c > 0` is (much) more than enough for every error that is
  governed by the lattice (walk → Brownian motion, discretisation, edge truncation);
* the one error that is governed by `Ω` — the replacement of the band-limited (sinc-type) noise
  by white noise — must be `poly(u) Ω^{-1}` **exactly** (power one) to give (0.1) as stated.
  We show it is (Prop. B). Any `poly(u) Ω^{-c'}`, `c' > 0`, would still be enough for the final
  Mellin statement (it only needs decay faster than every power of `u`), but would require
  weakening the field `white` (and `TridiagonalInputs.airy`) from `2^{-k}` to `2^{-c'k}`.
* the prime-number-theorem error of `κ` vs. the sinc kernel enters as `poly(u) Ω² ε_Q`, with
  `ε_Q = sup_{Q≤x≤eQ} |θ(x) - x|/x`. With `|θ(x)-x| ≤ K x e^{-c√log x}` this is
  `poly(u) 2^{(2 - 8c/√log 2)k}`, which is `≤ poly(u) 2^{-k}` iff `c ≥ 3√(log 2)/8 ≈ 0.3122`
  (refined argument, §2.4) — and `c > √(log 2)/2 ≈ 0.4163` for the crude argument used in the
  Lean formalization (§2.3). **The project's `Literature.PNTExplicitExponent` (`c = 1/5`) is not
  enough** for (0.1) by this method (it is enough for `2^{-0.9k}`); the published explicit forms
  suffice: Rosser–Schoenfeld (Math. Comp. 29 (1975), Thm 11: `c = 1/√R`, `R = 9.6459`, i.e.
  `c = 0.32198`, refined argument) and Platt–Trudgian (Math. Comp. 90 (2021), Thm 1:
  `|θ(x)-x| ≤ 9.39 x (log x)^{1.515} e^{-0.8274 √log x}`, `x ≥ 2`; crude argument). (Constants
  from memory; to be checked against the papers.)

### 0.4 Result

**Theorem (I5-FK).** Assume an explicit PNT with exponent `c_PNT > √(log 2)/2` (or
`> 3√(log 2)/8` with §2.4), the Gorin–Shkolnikov Feynman–Kac description of the SAO₂ semigroup
and the β = 2 identification SAO₂ ↔ Airy point process (published; §5.1), and Borisov's rate
for the conditional invariance principle (published; §5.2). Then for `u ≥ U₀`,

    |E_{C^P} F - m(τ)| ≤ poly(u) ( Ω^{-1} + Ω² ε_Q + L^{-1/18} ) ≤ poly(u) 2^{-k}.     (0.2)

Proof: Prop. B (§4) gives `|E_P F - E_W F| ≤ poly(u)(Ω^{-1} + Ω²ε_Q + L^{-1/2})`, and Prop. C
(§5) gives `|E_W F - m(τ)| ≤ poly(u) L^{-1/18}`. ∎

The exponents: `c = 1` in `Ω^{-c}` (needed: 1 as stated, any `c > 0` after weakening
downstream); `c = 1/18` in `L^{-c}` (needed: any `c > 0`). No attempt was made to optimise 1/18.

---------------------------------------------------------------------------------------------

## 1. Feynman–Kac representation (exact)

Let `X` be the continuous-time simple random walk on `ℤ` with total jump rate `λ` (rate `λ/2` to
each neighbour). For `|z - z'| = 1` put `r(z,z') = √(min(z,z')/L)` if `z, z' ∈ V` and `0`
otherwise, so `A_{zz'} = (λ/2) r(z,z')` and `0 ≤ r ≤ 1`. For a path on `[0,σ]` let
`R_σ := ∏_{jumps t ≤ σ} r(X_{t-}, X_t)` and `ℓ_σ(z) := ∫_0^σ 1{X_t = z} dt` (occupation times).

**Lemma 1.1 (FK).** For every `a ∈ ℝ^V`, `σ ≥ 0`, `x, y ∈ V`:

    (e^{σ(G(a) - λ)})_{xy} = E_x[ R_σ e^{⟨a, ℓ_σ⟩} ; X_σ = y ].

*Proof.* Dyson expansion of `e^{σ(A + D)}`, `D = diag(a) - λ`, in powers of `A`:
`e^{σ(A+D)} = Σ_n ∫_{0<t_1<⋯<t_n<σ} e^{(σ-t_n)D} A ⋯ A e^{t_1 D} dt`. The `(x,y)` entry is
`Σ_n λ^n e^{-λσ} ∫_{simplex} Σ_{x=v_0,…,v_n=y} ∏_k (r(v_{k-1},v_k)/2) e^{Σ_k a_{v_k}(t_{k+1}-t_k)} dt`,
which is the right side: given `n` jumps (Poisson(`λσ`)), the jump times are uniform order
statistics (density `n!/σ^n`) and the directions i.i.d. `±1`. ∎

**Corollary 1.2.** Let `X^1,…,X^n` be independent, `X^a` run for time `s_a`, `ℓ := Σ_a ℓ^a`. Define
the (finite, positive) loop measure on configurations of `n` closed loops

    ⟨Φ⟩ := Σ_{x ∈ V^n} E_x[ ∏_a R^a 1{X^a_{s_a} = x_a} · Φ ].

Then for every covariance `C ⪰ 0` on `ℝ^V`,

    E_C F = ⟨ e^{Q_C(ℓ)} ⟩,     Q_C(ℓ) := ½ ℓᵀ C ℓ.                                       (1.1)

*Proof.* Lemma 1.1, Tonelli (the integrand is `≥ 0`) and `E_C e^{⟨a,ℓ⟩} = e^{½ℓᵀCℓ}`. ∎

Consequences used below:
* `Q_W(ℓ) = Σ_z ℓ(z)²` (self-intersection time); `⟨1⟩ = F(0)`.
* **Monotonicity:** `C ⪯ C'` ⇒ `E_C F ≤ E_{C'} F` (pathwise `Q_C ≤ Q_{C'}`). In particular the
  thermal product is log-convex in the diagonal and `E_C F` is monotone in `C`.
* `|E_C F - E_{C'} F| ≤ ⟨ |e^{Q_C} - e^{Q_{C'}}| ⟩`.

*Discrete-time version (used in Lean).* With `N ≥ 4λ s_a` steps of size `s_a/N`,
`T_N := (I + (s_a/N)(A - λ)) e^{(s_a/N) diag(a)}` has `T_N^N → e^{s_a(G(a)-λ)}` (Lie–Trotter) and
`(T_N^N)_{xy} = Σ_{lazy paths} ∏_j P_N(v_{j-1},v_j) e^{⟨a, ℓ_N⟩}` with `P_N(v,v) = 1 - λs_a/N`,
`P_N(v,v±1) = (λs_a/2N) r(v,v±1)` and `ℓ_N(z) = (s_a/N)#{j : v_j = z}`; (1.1) holds for each `N`
with finite sums only, and every estimate below holds for the lazy walk uniformly in `N`, the
one-step characteristic function being `1 - p + p cos ξ`, `p = λ s_a/N ≤ 1/4`, which satisfies
`e^{-2p(1-cos ξ)} ≤ 1 - p + p cos ξ ≤ e^{-p(1 - cos ξ)}` (the two facts used about `Ψ` below).

---------------------------------------------------------------------------------------------

## 2. Pathwise comparison of the exponents

### 2.1 White vs. grid sinc: an exact Fourier identity

For finitely supported `ℓ : ℤ → ℝ` let `ℓ̂(θ) = Σ_z ℓ(z) e^{iθz}`. Since
`S_0(m) = (1/2π) ∫_{-θ₀}^{θ₀} e^{iθm} dθ` and `Σ_z ℓ(z)² = (1/2π) ∫_{-π}^{π} |ℓ̂|²`:

**Lemma 2.1.** `Q_G(ℓ) = (1/2π) ∫_{|θ|≤θ₀} |ℓ̂(θ)|² dθ` and

    HF(ℓ) := Q_W(ℓ) - Q_G(ℓ) = (1/2π) ∫_{θ₀ ≤ |θ| ≤ π} |ℓ̂(θ)|² dθ ≥ 0.                   (2.1)

So the grid-sinc model is *dominated* by white noise (`C^G ⪯ C^W`: `C^G/2` is the orthogonal
projection onto frequencies `|θ| < θ₀`), and the deficit is the high-frequency energy of the
occupation measure. `HF` is translation invariant and `0 ≤ HF ≤ Q_W`.

### 2.2 Prime kernel vs. sinc: the PNT term

Write `κ = κ_s + κ_r`, `κ_s(w) = sin(Ωw)/(πw) = (1/π)∫_0^Ω cos(ωw)dω`. With
`m̂(ω) := Σ_z c_z ℓ(z) e^{iω y_z}` and `f := |m̂|²`:

    ½ ℓᵀ(c c' κ)ℓ = (Ω/2π) Σ_{p∈S} (log p/p) f(ω_p),    ½ ℓᵀ(c c' κ_s)ℓ = (1/2π)∫_0^Ω f.

Partial summation against `ϑ(x) = Σ_{p≤x} log p` on `(Q, eQ]` (with `x = Q e^{ω/Ω}`) gives

**Lemma 2.2.** `|Δ_1| := |½ℓᵀ(cc'κ_r)ℓ| ≤ (Ω/2π) ε_Q (3 sup_{[0,Ω]} f + TV_{[0,Ω]} f)`, and
pathwise `sup f ≤ M_c²`, `TV f ≤ 2Ω M_c² W_y`, where `M_c = Σ_z |c_z| ℓ(z)` and `W_y` is the
`y`-diameter of `supp ℓ`. Hence `|Δ_1| ≤ (Ω/2π) ε_Q M_c² (3 + 2 Ω W_y)`.

(Write `m̂(ω) = e^{iωȳ} μ̂(ω)` with `ȳ` the centre of `supp ℓ`; `|μ̂'| ≤ M_c W_y/2`.)

### 2.3 Sinc in `y` vs. grid sinc: spacing and amplitudes

Let `E_D := {z ∈ V : L - z ≤ D/h̄}` (depth `≤ D` in edge units). For `z, z' ∈ E_D`, `D ≤ L^{2/3}/4`:
`|y_z - y_{z'} - h̄(z - z')| ≤ |z - z'| h̄ D L^{-2/3}` and `|c_z c_{z'} - 2h̄| ≤ 2h̄ D L^{-2/3}`
(from `y' = z^{-1/3}`, `c_z² = 2 z^{-1/3}`). With `|κ_s| ≤ Ω/π`, `|κ_s'| ≤ Ω²/(2π)` and
`C^G_{zz'} = 2h̄ κ_s(h̄(z-z'))`:

**Lemma 2.3.** If `supp ℓ ⊂ E_D` then
`|Δ_2| := |½ℓᵀ(cc'κ_s - C^G)ℓ| ≤ τ̄² D L^{-2/3} (Ω/π)(1 + ΩD/2) =: δ_2`  (using `Σ_z ℓ = s`).

On `E_D`: `M_c ≤ 1.5 τ̄` and `W_y ≤ 1.01 D`. Altogether, for configurations inside `E_D`,

    Q_P = Q_W - HF + Δ,   |Δ| ≤ δ := (Ω/2π) ε_Q 2.25 τ̄² (3 + 2.1 Ω D) + δ_2.               (2.2)

### 2.4 A priori bound on `Q_P` for all configurations (crude) and a refinement

Always `|κ| ≤ κ(0) ≤ (Ω/π)(1 + 3ε_Q)`, so `Q_P ≤ ½ κ(0) M_c²`; for configurations inside
`E_{L^{2/3}/2}` this gives `Q_P ≤ Q_1 := 1.6 (Ω/π) τ̄²`, and in general `Q_P ≤ κ(0) τ̄² L^{1/3}`.
In the crude argument the bad set (§4) is then chosen with `D ≍ Ω τ̄²/τ_min + (k + log u)/τ_min`,
so `Ω D` in (2.2) is `≍ Ω²`, and `δ ≤ poly(u) Ω³ ε_Q`, which is `≤ poly(u) Ω^{-1}` iff
`c_PNT ≥ √(log 2)/2`.

*Refinement* (`c_PNT > 3√(log 2)/8` suffices). For configurations of `y`-diameter `W ≤ u`,
Gallagher's inequality `|g(ω)|² ≤ δ^{-1}∫_I |g|² + ∫_I |(|g|²)'|` on intervals `I` of length
`δ = 1/W`, together with PNT on such intervals (`ε_Q ≪ 1/(ΩW)`, i.e. `c_PNT > log 2/(8√log 2)`)
and the Montgomery–Vaughan form of the large sieve `∫_0^T |Σ b_z e^{iωy_z}|² ≤ (T + 3π/h_min)Σ|b_z|²`,
gives the pathwise domination `Q_P ≤ C_* Q_W` (`C_*` absolute). Then the bad set needs only
`D ≍ (k + log u)/τ_min`, and `δ ≤ poly(u) Ω² ε_Q`, which is `≤ poly(u)Ω^{-1}` iff
`c_PNT ≥ 3√(log 2)/8`.

---------------------------------------------------------------------------------------------

## 3. Estimates for one loop (simple random walk bridges)

One loop of duration `σ = s_a` (edge temperature `τ_a`), `X` the rate-`λ` SRW. Notation:
`p_t(m) = P_0(X_t = m)`, `Ψ_t(ξ) = e^{-λt(1-cos ξ)}`, `p_t(m) = (1/2π)∫_{-π}^{π} e^{-imξ}Ψ_t(ξ)dξ`.
`P^{br} = P^{br}_{0,σ}` is the law of `X` from `0` conditioned on `X_σ = 0`. In edge units:
`λσ = 2τ_a L^{2/3}`, `σ/(λθ₀) = τ_a/(2Ω)`, `λ²θ₀³ = 4Ω³`, `h̄² λσ = 2τ_a`.
Everything below is translation invariant (functionals of the increments `X - X_0`).

**L3.1 (return probability).** `p_t(0)` is decreasing in `t`; `p_t(0) ≤ min(1, c₂(λt)^{-1/2})`,
`c₂ = √(π/8)` (from `1 - cos ξ ≥ 2ξ²/π²`), and `p_t(0) ≥ c₁ (λt)^{-1/2}` for `λt ≥ 1`
(`c₁ = 0.3`, from `1 - cos ξ ≤ ξ²/2`). Hence `C₀ := sup_{λσ≥4} p_{σ/4}(0)/p_σ(0) ≤ 2c₂/c₁ < 4.2`.

**L3.2 (Chernoff without prefactor).** For `0 ≤ m ≤ 2λt`: `p_t(m) ≤ p_t(0) e^{-m²/(4λt)}`.
*Proof.* Shift the contour `ξ ↦ ξ - iη`: `p_t(m) ≤ e^{-mη + λt(cosh η - 1)} p_{t cosh η}(0)
≤ e^{-mη + λtη²} p_t(0)` (`η ≤ 1`); take `η = m/(2λt)`. ∎

**L3.3 (bridge range).** `R^± := max_t ±(X_t - X_0)`. By the reflection principle (valid for
the continuous-time SRW: reflect after the hitting time of `r`),
`P^{br}(R^+ ≥ r) = p_σ(2r)/p_σ(0) ≤ e^{-r²/(λσ)}` for `r ≤ λσ`; same for `R^-`. In edge units,
with `ρ^± = h̄R^±`: `P^{br}(ρ^± ≥ ρ) ≤ e^{-ρ²/(2τ_a)}`.

**L3.4 (two-point Fourier bound for the bridge).** For `0 ≤ t ≤ t' ≤ σ`, `r = t' - t`:

    0 < E^{br} e^{iθ(X_t - X_{t'})} = B_r(θ) := (1/p_σ(0)) (1/2π)∫ Ψ_{σ-r}(φ) Ψ_r(φ - θ) dφ
                                  ≤ C₀ exp( -(λ/2)(1 - cos θ) r(σ - r)/σ ).

*Proof.* `1{X_σ = 0} = (1/2π)∫e^{iφX_σ}dφ` and independence of increments give the formula.
With `A = |sin((φ-θ)/2)|`, `B = |sin(φ/2)|`: `|sin(θ/2)| ≤ A + B`, so by Cauchy–Schwarz
`A² r + B²(σ-r) ≥ sin²(θ/2) r(σ-r)/σ`. Split the exponent `2λ(A²r + B²(σ-r))` in two halves:
one half gives the claimed decay, the other is `≥ (λσ/4)(1-cos(φ'))` with `φ' = φ` (if `σ-r ≥ σ/2`)
or `φ' = φ-θ` (if `r ≥ σ/2`), whose `φ`-integral is `2π p_{σ/4}(0)`. ∎

**L3.5 (high-frequency energy).** `ℓ̂(θ) = ∫_0^σ e^{iθX_t}dt`. With `μ_θ = (λ/2)(1 - cos θ)`,
`E^{br}|ℓ̂(θ)|² = 2∫_0^σ (σ-r)B_r(θ)dr ≤ 2C₀(2σ/μ_θ + 4/μ_θ²)`, and with `1-cos θ ≥ 2θ²/π²`,

    E^{br} HF(ℓ) = (1/π)∫_{θ₀}^{π} E^{br}|ℓ̂(θ)|² dθ ≤ 4πC₀ σ/(λθ₀) + (8π³C₀/3)/(λ²θ₀³)
                 = 2πC₀ τ_a/Ω + (2π³C₀/3) Ω^{-3}.                                          (3.1)

(Heuristic value `2τ_a/(πΩ)`: `E|ℓ̂(θ)|² ≈ 2σ/(λ(1-cos θ))`. Confirmed numerically, §7.)

**L3.6 (maximal local time, Kac moments).** `ℓ* := max_z ℓ(z)`, `σ_ℓ := 2√(πσ/λ)`
(edge units: `σ_ℓ = √(2πτ_a) L^{-1/6}`, and `s σ_ℓ ≤ τ̄√(2πτ_a) = O(u^{-1})`).
Kac's formula `E[ℓ(z)^m ; X_σ = 0] = m!∫_{0<t_1<⋯<t_m<σ} p_{t_1}(z)∏_{k≥2}p_{t_k-t_{k-1}}(0)p_{σ-t_m}(-z)dt`,
`Σ_z p_{t_1}(z)p_{σ-t_m}(-z) = p_{t_1+σ-t_m}(0)`, `u p_u(0) ≤ √(σ/λ)`, `p_Δ(0) ≤ (λΔ)^{-1/2}` and the
Dirichlet integral give

    E^{br} Σ_z ℓ(z)^m ≤ (σ/c₁) m! (πσ/λ)^{(m-1)/2}/Γ((m+1)/2) = (2σ/(c₁√π σ_ℓ)) Γ(m/2+1) σ_ℓ^m.

Hence (optimising `m`) `P^{br}(ℓ* ≥ K) ≤ e (2σ/(c₁√π σ_ℓ)) e^{-K²/(eσ_ℓ²)}` and
`E^{br} e^{θℓ*} ≤ 1 + C (σ/σ_ℓ) θσ_ℓ e^{θ²σ_ℓ²}`. The prefactor `σ/σ_ℓ ≍ √τ_a L^{1/3}` (union over
sites) is harmless: with `K_* := σ_ℓ (2e (log L + 2 log Ω + A log u + C))^{1/2}` and any
`θ ≤ 4ns`, `θK_* = O(u^{-1/2})` and
`E^{br}[e^{θℓ*} ; ℓ* > K_*] ≤ poly(u) Ω^{-2} u^{-A}` (Cauchy–Schwarz).

**L3.7 (starting points and killing).** `√(1-x) ≤ e^{-x/2}` and `L - min(v,v') ≥ d_0 - R^+`
(`d_0 = L - X_0`) give `R_σ ≤ exp(-N_J (d_0 - R^+)_+/(2L))`, `N_J` = number of jumps. On
`{N_J ≥ λσ/2}` this is `≤ exp(-(τ_a/2) h̄ (d_0 - R^+)_+)`; `Σ_{d≥0} e^{-c(d-R)_+} ≤ R + 1 + 1/c`. So for
translation-invariant `Φ ≥ 0`,

    ⟨Φ⟩_1 ≤ (c₂/√(2τ_a)) E^{br}[Φ (ρ^+ + h̄ + 2/τ_a)] + L p_σ(0) E^{br}[Φ ; N_J < λσ/2],

and `P^{br}(N_J < λσ/2) ≤ √(λσ) e^{-0.15λσ}/c₁ = O(e^{-0.3 τ_a L^{2/3}})`. In particular
`⟨1⟩_1 ≤ C τ_a^{-3/2}` (the disk).

**L3.8 (leaving the edge region).** `{max depth > D} ⊂ {h̄d_0 > D/2} ∪ {ρ^- > D/2}`; by L3.7 and
L3.3, `⟨Φ ; leaves E_D⟩_1 ≤ C τ_a^{-3/2}(e^{-τ_a D/8} + e^{-D²/(16τ_a)})^{1/2} (E^{br}Φ²(1+ρ^+)²)^{1/2}`
(+ the exponentially small `N_J` term). Leaving `E_{L^{2/3}/2}` costs `e^{-L^{4/3}/(32τ_a)}`.

---------------------------------------------------------------------------------------------

## 4. Proposition B (prime-kernel Gaussian model vs white noise)

**Prop. B.** For `u ≥ U₀`: `|E_{C^P}F - E_{C^W}F| ≤ poly(u)(Ω^{-1} + Ω³ε_Q + Ω⁴L^{-2/3})`
(crude, §2.3); `≤ poly(u)(Ω^{-1} + Ω²ε_Q + L^{-1/2})` with §2.4.

*Proof.* By (1.1), `E_W F - E_P F = ⟨e^{Q_W} - e^{Q_P}⟩`. Multi-loop reductions: `ℓ* ≤ Σ_a ℓ*^a`,
`Q_W ≤ s ℓ*` (so `e^{Q_W} ≤ ∏_a e^{sℓ*^a}`), `HF(Σ_a ℓ^a) ≤ n Σ_a HF(ℓ^a)` (`HF` is a positive
semidefinite quadratic form), and `⟨∏_a Φ_a⟩ = ∏_a ⟨Φ_a⟩_1`.
Fix `D := (16/τ_min)(Q_1 + 2 log Ω + A log u)` and let `Good` = all loops inside `E_D`.

(a) `Good ∩ {ℓ* ≤ nK_*}`: by (2.2), `|e^{Q_W} - e^{Q_P}| ≤ e^{Q_W}(HF + δ)e^δ ≤ e^{snK_* + δ}(HF + δ)`,
and `e^{snK_*} = O(1)`. By L3.5, L3.7 and L3.3 (to absorb `ρ^+`, splitting at `ρ^+ ≤ ρ_* = (4τ_a log(LΩ))^{1/2}`
and using `HF ≤ σℓ*` beyond), `⟨HF⟩ ≤ n Σ_a ⟨HF⟩_1^{(a)} ∏_{b≠a}⟨1⟩_1^{(b)} ≤ poly(u) Ω^{-1}`;
and `δ⟨1⟩ ≤ poly(u) δ`.
(b) `Good ∩ {ℓ* > nK_*}`: `|e^{Q_W} - e^{Q_P}| ≤ 2e^δ ∏_b e^{sℓ*^b}`, and
`⟨∏_b e^{sℓ*^b}; ∪_a{ℓ*^a > K_*}⟩ ≤ Σ_a ⟨e^{sℓ*^a}; ℓ*^a > K_*⟩_1 ∏_{b≠a}⟨e^{sℓ*^b}⟩_1 ≤ poly(u) Ω^{-2}` (L3.6, L3.7).
(c) `Bad`: `e^{Q_P} ≤ e^{Q_1}` inside `E_{L^{2/3}/2}` and `≤ e^{κ(0)τ̄²L^{1/3}}` otherwise (§2.4);
`e^{Q_W} ≤ ∏ e^{sℓ*^b}`. By L3.8 and the choice of `D` the contribution is `≤ poly(u) Ω^{-1}`.
Finally `δ ≤ poly(u)(Ω³ ε_Q + Ω⁴ L^{-2/3})` since `D ≤ poly(u) Ω`. ∎

So the noise-shape error is `Ω^{-1}` to the first power, as (0.1) requires. The PNT part is
`≤ poly(u) 2^{-k}` as soon as `c_PNT ≥ √(log 2)/2` (crude) / `3√(log 2)/8` (refined).

---------------------------------------------------------------------------------------------

## 5. Proposition C (white-noise model vs Airy moment), quantitative Gorin–Shkolnikov

**Prop. C.** `|E_{C^W} F - m(τ)| ≤ poly(u) L^{-1/18} (log L)^{1/4}`.

### 5.1 Published input on the limit side

(GS) Gorin–Shkolnikov (Ann. Probab. 46 (2018) 2287–2344, §2): for `β > 0`, the operator `U(T)`
with kernel `(2πT)^{-1/2}e^{-(x-y)²/2T} E[1{b ≥ 0} exp(-½∫_0^T b + β^{-1/2}∫ L_y(b) dW(y))]`
(`b` the standard Brownian bridge `x → y` on `[0,T]`, `L_y` its local time, `W` an independent
Brownian motion) is `e^{-T H_β/2}`, `H_β = -∂² + x + (2/√β)W'` on `[0,∞)` with Dirichlet condition,
and it is trace class. Averaging over `W` (Gaussian) for `β = 2`, with `T = 2τ`, `Y_t = b_{2t}`:

    E ∏_a Tr e^{-τ_a H_2} = ∫_{(0,∞)^n} ∏_a q_{τ_a} dξ_a E[∏_a 1{Y^a > 0} e^{-∫_0^{τ_a} Y^a} · e^{∫(Σ_a L^a)²}],   (5.1)

`Y^a` independent bridges `ξ_a → ξ_a` on `[0,τ_a]` with generator `∂²`, `q_τ = (4πτ)^{-1/2}`,
`L^a` their local-time densities.
(RRV + Airy) Ramírez–Rider–Virág (JAMS 2011): the spectrum of `H_2` is (minus) the Airy point
process (the GUE edge limit, Tracy–Widom/Forrester), so the left side of (5.1) is `m(τ)`.

### 5.2 Published input on the walk side

(Bor) Borisov (Theory Probab. Appl. 23 (1978) 63–76): for the simple random walk bridge of `N`
steps, the Prokhorov distance in `C[0,1]` between `(S_{⌊Nt⌋}/√N)` (interpolated) and the standard
Brownian bridge is `≤ C log N/√N`; by Strassen there is a coupling with
`P(‖S/√N - b‖_∞ > C log N/√N) ≤ C log N/√N`.
(DKW) Massart (1990): uniform order statistics of `N` points, `P(sup|F_N - F| > η) ≤ 2e^{-2Nη²}`.

### 5.3 Proof

In edge units (`ξ = h̄(L - z)`, `t' = tL^{-1/6}`) the loop `X̃^a` is a bridge with jumps `±h̄` at rate
`2L^{2/3}`. By (1.1), `E_W F = Σ_{ξ_0} ∏_a p_{s_a}(0) E^{br}[∏_a R^a 1{X̃^a ≥ 0} e^{Q_W}]`. Under the
bridge, given `N_J = N`, the jump chain is an `N`-step SRW bridge and the jump times are
independent uniform order statistics. Combining (Bor), (DKW), the Brownian-bridge modulus of
continuity and `|N - λσ| ≤ (λσ log L)^{1/2}` (Poisson tail), one gets a coupling with
`‖X̃^a - Y^a‖_∞ ≤ δ_L := C L^{-1/6}(log L)^{3/4}` off an event of probability `≤ C L^{-1/3} log L`.
On the coupling event:
1. *Return probability / Riemann sum.* `p_{s_a}(0) = h̄ q_{τ_a}(1 + O(τ_a^{-1}L^{-2/3}))`; the
   start-point sums are Riemann sums of BV functions (after smoothing, item 4): error `O(L^{-1/3})`.
2. *Killing.* `log R^a = -∫ξ_t dt' + M + O(τ_a L^{-1/3}(1 + ∫ξ²))` with `M` a compensated jump
   martingale of variance `≤ ½L^{-2/3}∫ξ²`; and `|∫X̃ - ∫Y| ≤ τ_a δ_L`.
3. *Boundary.* `|1{X̃ ≥ 0} - 1{Y > 0}| ≤ 1{|min Y| ≤ δ_L + h̄}`, and
   `∫_0^∞ P_{ξ_0}(|min Y| ≤ δ) dξ_0 ≤ 2δ` (`P(min ≤ m) = e^{-(ξ_0-m)²/τ}`).
4. *Self-intersection (the local-time step).* For the occupation measures `μ_X, μ_Y` and the
   Gaussian mollifier `φ_ε`, `Q^ε(μ) = ∫∫φ_ε(x-y)μ(dx)μ(dy)`. Exactly (lattice Parseval)
   `Q_W = (1/2π)∫_{|ω|<π/h̄}|μ̂_X|²`, so `0 ≤ Q_W - Q^ε(μ_X) + (tail) = HF_ε(μ_X)`; likewise
   `∫L_Y² - Q^ε(μ_Y) = HF_ε(μ_Y) ≥ 0`; by L3.4–L3.5 (and the Brownian analogue)
   `E HF_ε ≤ C τ̄ ε`; and `|Q^ε(μ_X) - Q^ε(μ_Y)| ≤ τ̄² · 2δ_L ‖φ_ε'‖_∞ ≤ τ̄² δ_L/ε²`. With
   `ε = (τ̄ δ_L)^{1/3}`: `E|Q_W - ∫(ΣL^a)²| ≤ C τ̄^{4/3} δ_L^{1/3} = O(L^{-1/18}(log L)^{1/4})`.
5. *Exponentials.* `|1_d e^{B_d} - 1_c e^{B_c}| ≤ |1_d - 1_c| e^{B_d} + |B_d - B_c| e^{max(B_d,B_c)}`,
   with the maximal-local-time truncation of L3.6 (and its Brownian analogue) to keep
   `e^{max} = O(1)` and Cauchy–Schwarz on the complement and on the coupling-failure event.
Summing the errors gives Prop. C. ∎

### 5.4 Remark: an all-discrete alternative to §5 (overlaps the GUE/DE comparison)

With random off-diagonals `b_z = χ_{2z}/√2` and `N(0,1)` diagonal (Dumitriu–Edelman, which has the
GUE spectrum), Lemma 1.1 with random hopping and the moments `E(χ²_{2z}/2)^m = Γ(z+m)/Γ(z)` give,
over the **same** loop measure, `E_{DE}F = ⟨exp(½Q_W + Σ_z Σ_{j<m_z} log(1 + j/z))⟩`, `m_z` = number
of up-crossings of the bond `(z,z+1)`. The crossing counts have compensator `√z(ℓ(z)+ℓ(z+1))/2`,
so `Σ_z m_z²/(2z) = ½Q_W + O(L^{-1/3})` in the sense of exponential moments; hence
`|E_{DE}F - E_W F| ≤ poly(u)L^{-1/3}`, and with the proved EFBL
(`ThermalMoments.gueInputs_mean`: `|E_{GUE}F - m| ≤ poly(u) L^{-2/3}`) this replaces §5 by
purely discrete estimates. This comparison is carried out in `notes/I5_compare/`.

---------------------------------------------------------------------------------------------

## 6. Numerical checks (`notes/I5_fk/*.py`)

* `pw_check.py` (`pw_check.out`): `L = 2^15`, `τ = 1/2`, 3000 paired samples, white noise
  `a_W ~ N(0,2)` and `a_G =` its exact low-pass on the site grid (`C^G`). The gap
  `E_W F - E_G F` is positive (domination, Lemma 2.1) and `(gap/E_W F)·Ω = 0.330, 0.354, 0.327, 0.311`
  for `Ω = 2, 4, 8, 16`, against the leading-order prediction `2τ/π = 0.318` of (3.1):
  the `Ω^{-1}` law (power exactly one) of Prop. B is confirmed.
* `airy_check.py`: `E_W Tr e^{-τH_L}` at `L = 4096`: `0.8195 ± 0.0047` vs Airy `0.8062` (`τ = 1/2`),
  `0.3169 ± 0.0058` vs `0.3066` (`τ = 1`); consistent with a polynomial rate (not used).

# The tridiagonal construction at plateau-scale complex temperature

Target: the sentence of §5, "Section 4 treats the tridiagonal construction only at real positive
temperature; extending it to `β ± iτu` needs an additional estimate at complex temperature."
Question: what is that estimate, and does it hold?

**Answer.** The estimate is the bound on the thermal traces at *complex noise strength* that feeds
the truncation of the noise series (§4.2: "a power series in the strength of the noise that stays
bounded by `A` up to strength 2, so truncating it after `m` orders costs `A 2^{-m}`"). At the
plateau scale `T = τu` this bound does not hold (proved for two levels; power counting and a
small numerical check for the corner), and nothing of the same kind can replace it:

* what does hold (§2, formalized) is an exact reduction of complex temperature to real
  temperature with the noise strength multiplied by `|t|/Re t = √(1 + T²/β²)`; it gives the bound
  itself for `T² ≤ Θu^{1/3}` (in particular at every fixed complex temperature), the truncation
  for `T ≤ c √β u^{1/3}`, and `exp(c τ² u^{5/3})` instead of a power of `u` at `T = τu`;
* the loss is real (§3): already for two levels the bound must grow like `e^{2R·Im t·a}` and the
  truncated series is wrong by `4^n` at order `2n` once `Im t · a ≥ 2n` (formalized); at `T = τu`
  the form factor depends on products of `~ τ² u^{2/3}` prime phases, while rank averaging is
  shown to decorrelate products of at most about `8m ≈ 0.87 u^{1/3}` of them, whatever the window.

So the plateau of the tridiagonal matrix is out of reach of the §4.2 argument; it would need the
prime phases to decorrelate at orders far beyond what the frequency gap gives (§3.4). §5 says what
the paper can claim.

Status of each statement below: **[Lean]** = proved in `MellinAveraging/TridiagPlateau/`
(no `sorry`); **[paper]** = short proof given here; **[estimate]** = power counting, not a proof.

---

## 0. Setting

`u = log₂ L`, `κ_u = (2/u)^{2/3}`. In edge units the corner of eq:cl-abprime is

    h_L = L^{1/6}(2√L − G_L) = H₀ + N                                  [Lean: edgeOp_eq_cornerMatDE]

with `H₀` the free edge operator (`paperEdgeOp L`) and `N` the tridiagonal noise matrix built from
the pruned `V`, `W` (`noiseMatDE C L`; `C` the pruning constant). For `b = β + iT`:

    t = b κ_u = s + iσ,   s = β κ_u = 2^{2/3} β u^{−2/3},   σ = T κ_u,
    Z_L(b) = Tr e^{−t h_L},        𝔷_L(z) = Tr e^{−t(H₀ + zN)} · Tr e^{−t̄(H₀ + zN)},
    𝔷_L(1) = |Z_L(b)|²                                                   [Lean: plateauZ_one_eq]

At the plateau scale `T = τu`: `F^{(2)}_{τ,L} = 𝔷_L(1)` and

    σ = 2^{2/3} τ u^{1/3} ≈ 1.59 τ u^{1/3},     |t|/s = √(1 + τ²u²/β²) ≈ τu/β,
    |t|²/s = κ_u (β² + τ²u²)/β ≈ 2^{2/3} τ² u^{4/3}/β.

The band of the rank `L` is `m ≈ (1/8)(2u/3)^{1/3} ≈ 0.109 u^{1/3}`, `Ω = 2^m`, `Q = 2^{(8m)²}`,
`y ≈ (3/2)L^{2/3} ≥ 2^{(8m)³}`. Note `σ ≈ 14.5 τ m`: **the real-time evolution lasts as many edge
time units as there are orders in the truncation**. This coincidence of powers of `u` is the
origin of everything below.

## 1. The real-temperature route, step by step, at `t = (β + iτu)κ_u`

| step of §4.2 | at complex temperature |
|---|---|
| (a) `F_L ≤ A = u^{O(1)}` on every rank (energy bound, real noise) | **holds unchanged**: `|Tr e^{−tH}| ≤ Tr e^{−sH}` for Hermitian `H`, so `F^{(2)}_{τ,L} ≤ F_L(β,β)`. [Lean: `norm_cornerZc_le`, `plateauF2DE_le`] |
| (b) rank average = average over independent phases, for products of `≤ d` phases | a statement about phases only, unchanged. `d ≤ 2m` in the repo (`TridiagDE.stair_phase_le_DE`); `d ≲ 8m` for any rank window, since the gap is `Ω(4eQ)^{−d}` and no window is longer than `y ≈ Q^{8m}` |
| (c) `|𝔷_L(z)| ≤ A` for complex `|z| ≤ 2` on unpruned ranks ⇒ truncation at order `m` costs `A2^{−m}` | **fails at `T = τu`** (holds for `T² ≤ Θu^{1/3}`); §2 (what replaces it), §3 (why nothing can at the plateau scale) |
| (d) word weights, localization to the edge region, cross-rank stability | technical; the `ℓ¹` norm of the word weights of order `j` picks up `|b|^j` in place of `β^j`, harmless for `j ≤ 2m`. Not examined further, since (c) fails |
| (e) Gaussian model: same truncation for `E_G 𝔷(z)`; band-limited → white → tridiagonal GUE → Airy | the truncation fails for the same reason (§3.3); the comparisons were not examined |

The two natural suspects — the energy bound, which sees the temperature only through `Re β`, and
the Taylor truncation, whose coefficients oscillate in `T` — are one and the same failure. The
energy bound controls a trace only through the Hermitian part of its generator. At real noise
strength that is `Re t (H₀ + N)` and nothing is lost (row (a)). At complex noise strength the
Hermitian part contains the noise multiplied by `Im t` (§2). The oscillation of the Taylor
coefficients in `T` is the same fact seen at real coupling (§3.1).

## 2. What replaces the energy bound at complex temperature

**Theorem 1 (domination).** [Lean: `norm_traceExpC_le`, `norm_traceExpC_le_real`,
`abs_effCoupling_le`] For real symmetric `H₀`, `N`, complex `t`, `z`:

    |Tr e^{−t(H₀ + zN)}| ≤ Tr e^{−(Re t · H₀ + Re(tz) · N)}.

For `Re t > 0` the right side is `Tr e^{−Re t (H₀ + λN)}` at the **effective real coupling**

    λ = Re(tz)/Re t = Re z − (Im t/Re t) Im z,        |λ| ≤ |z| |t|/Re t.

Proof. `−t(H₀+zN) = −A − iB` with `A = Re t·H₀ + Re(tz)·N`, `B = Im t·H₀ + Im(tz)·N` real
symmetric; apply `|Tr e^{−(A+iB)}| ≤ Tr e^{−A}` (Schur triangularization + Peierls,
`BondNoise.norm_trace_exp_add_I_le`). ∎

At real temperature `λ = Re z`: an imaginary noise strength is free, which is what §4.2 uses. At
complex temperature the imaginary part of the noise strength is multiplied by `Im t/Re t = T/β`.
In the two-level example of §3.1 the inequality is attained up to an additive constant `4`, so
this factor cannot be removed.

**Theorem 2 (energy bound at any real coupling).** [Lean: `trace_exp_cornerDE_coupling_le`,
`bondK_scaled_le`] For `L ≥ 2^{512}`, `1 ≤ κ ≤ L^{1/6}`, `|λ| ≤ 2κ`, `s ≥ 0`:

    Tr e^{−s(H₀ + λN)} ≤ e^{s K(κ)} Tr e^{−(s/4)H₀},      K(κ) ≤ κ² m c₁(C),
    c₁(C) = 11943936 (C+1)² + 1152 (C+1) + 18.

Proof. `λN` is the noise of the potential `κ(V+W)` at coupling `λ/κ ∈ [−2,2]`; the rescaled
potential obeys the pruning bound `κ·C√m`, so the energy bound of §4.2
(`BondNoise.trace_exp_bond_le`) applies with `K` quadratic in the pruning bound. ∎
(`K ∝ λ² m` is the usual form bound: `|λ∫g′|ψ|²| ≤ ε∫|ψ′|² + λ²‖g‖²_∞/ε`, `‖g‖_∞ ≲ C√m`.)

**Corollary 3 (the bound (c) at complex temperature).** [Lean: `norm_traceExpC_cornerDE_le`,
`norm_plateauZ_cornerDE_le`, `re_mul_bondK_le`] If `|t||z| ≤ 2κ Re t`, `1 ≤ κ ≤ L^{1/6}`:

    |𝔷_L(z)| ≤ (e^{Re t · K(κ)} Tr e^{−(Re t/4)H₀})²,
    Re t · K(κ) ≤ κ² β c₁(C) / (4 u^{1/3})       at Re t = β κ_u

(the last line uses `m ≤ u^{1/3}/8` and `κ_u u^{1/3} ≤ 2u^{−1/3}`).

**Theorem 4 (truncation along `b = β + iT`).** [Lean: `plateauZ_cornerDE_truncation`,
`cornerDE_truncation_complex`] For `R ≥ 2`, `R|b|/(2β) ≤ L^{1/6}`, every degree `d`:

    |𝔷_L(1) − Σ_{k≤d} 𝔷_{L,k}| ≤ exp( c₁(C) R² (β² + T²) / (8 β u^{1/3}) )
                                   · (Tr e^{−(τ_L(β)/4)H₀})² · R^{−(d+1)} R/(R−1).

Proof. Cauchy on `|z| = R` with Corollary 3 at `κ = R|t|/(2 Re t) = R|b|/(2β)`. ∎

The free trace is `≤ 6(1+4/β)^{3/2}(1+u)^{5/2}` (`WhiteNoiseLimit.free_trace_paperTau`), so the
only new factor is the exponential. Three regimes, with `d ≤ 2m ≈ 0.22 u^{1/3}`:

| time | exponent `c₁R²(β²+T²)/(8βu^{1/3})` | truncation |
|---|---|---|
| `T` fixed, or `T² ≤ Θu^{1/3}` | `O(1)` | (c) holds as at real temperature: `|𝔷_L(z)| ≤ K(1+u)⁵` on `|z| ≤ 2`, hence `A 2^{−m}` [Lean: `cornerDE_bound_complex`] |
| `T ≤ c√β u^{1/3}`, `c² = log 2 · 0.22/c₁` | `≤ (d/2) log 2` | `A 2^{−d/2}` [Lean: `preplateau_truncation`] |
| `T = τu` | `≥ c₁R²τ²u^{5/3}/(8β)` [Lean: `plateau_exponent_ge`] | nothing: would need `d ≳ τ²u^{5/3}/β` |

At the plateau scale every admissible `κ` is at least `Rτu/(2β)` [Lean: `plateau_kappa_ge`]: the
noise enters at real strength `~ τu/β`, and the form bound, quadratic in the strength, turns the
harmless `s·K ~ βu^{−2/3}·m` into `βu^{−2/3}·(τu/β)²·m ~ τ²u^{5/3}/β`.

## 3. Why the plateau scale is out of reach

### 3.1 Two levels [Lean: `TwoLevel.lean`]

Take `H₀ = 0` on two levels and `N = diag(a, −a)`: two degenerate levels split by the noise. Then

    𝔷(z) = 2 cosh(2s a z) + 2 cos(2σ a z)                                [Lean: plateauZ_twoLevel]

The second term is the cross term `e^{−iσ(E₁(z)−E₂(z))} + c.c.` of the form factor, `E_{1,2}(z) =
± a z`: its phase moves at the rate `2σa` in the noise strength.

* `|𝔷(iR)| ≥ 2cosh(2σaR) − 2` [Lean: `norm_plateauZ_twoLevel_I`]. Theorem 1 gives
  `|𝔷(iR)| ≤ 4cosh²(σaR) = 2cosh(2σaR) + 2`. So Theorem 1 is sharp, and any bound of type (c)
  must grow like `e^{2R·Im t·a}`.
* If `2σ|a| ≥ 4n`, the Taylor polynomial of degree `2n+1` at `z = 1` misses `𝔷(1)` by at least
  `(4/3)4^n − 2 − 2cosh(2sa)` [Lean: `twoLevel_truncation_fails`]: the error *grows*
  geometrically with the order. (The partial sums of the cosine series at argument `x ≥ 4n` are
  dominated by their last term, `x^{2n}/(2n)! ≥ 4^n`.)

With `σ = 1.59 τ u^{1/3}` and `2n = 2m = 0.22 u^{1/3}` the condition `2σ|a| ≥ 4n` reads
`|a| ≥ 0.14/τ`. So two levels whose noise expectation values differ by `0.28/τ` already defeat the
truncation at order `2m`; nothing in the pruning prevents this (it allows `|a| ~ C√m`), and a
splitting of order one is typical (§3.2).

### 3.2 The actual corner [estimate]

For real `z`, `𝔷_L(z) = Σ_{j,k} e^{−s(E_j+E_k)} e^{−iσ(E_j−E_k)}` with `E_j = E_j(z)` the
eigenvalues of `H₀ + zN`, and `dE_j/dz = ⟨ψ_j, Nψ_j⟩ =: X_j`. The role of `a` is played by
`(X_j − X_k)/2`.

* *Size of `X_j`.* For white noise of the strength of §4.1, `Var X_j = 2∫ψ_j⁴`; for the lowest
  levels this is of order one (`Var E₁ = 0.81` for the Tracy–Widom law), decreasing like
  `(log E)/E` up the spectrum. On unpruned ranks `|X_j|` is only bounded by the form bound,
  `~ C√m` for the lowest levels.
* *Deterministic version of (c).* By §3.1 a bound `|𝔷_L(z)| ≤ A` on `|z| ≤ R` needs
  `A ≳ e^{Rσ·max|X_j − X_k|}`. To truncate at order `d` one then needs
  `d log R ≳ Rσ max|X_j−X_k|`, i.e. `d ≳ eσ max|X_j−X_k| ≈ 4.3 τ u^{1/3} max|X_j−X_k|`, against
  `d < 0.87u^{1/3}`. With `max|X_j−X_k|` of order one this already fails for `τ ≳ 0.2`; and the
  ranks on which `max|X_j−X_k| ≤ G` leave out a fraction `~e^{−G²/2}` of all ranks, which is
  beyond every order in `1/u` only if `G ≫ √(log u)`. So (c) fails for every fixed `τ > 0`.
* *Gaussian version.* For Gaussian `X`, `E e^{−iσz(X_j−X_k)} = e^{−z²W}`,
  `W = σ² Var(X_j−X_k)/2 ≈ 1.3 τ² u^{2/3} Var(X_j − X_k)`. The Taylor polynomial of `e^{−z²W}` of
  degree `2n` at `z = 1` is `Σ_{k≤n}(−W)^k/k!`, of size `W^n/n!` unless `n ≳ eW`. Equivalently,
  `e^{iσX}` has its weight on Hermite degrees `≈ σ²Var X ± σ√Var X`. So the cross terms of the
  low-lying levels live at polynomial degree **`~ τ² u^{2/3}`** in the noise, the same for the
  phases, and `τ²u^{2/3} ≫ 8m ≈ 0.87u^{1/3}`. For levels at energy `E` the degree is
  `~ τ²u^{2/3}(log E)/E`; it drops below `8m` only for `E ≳ E_c ~ τ² u^{1/3} log u`. About
  `n_low ~ τ³u^{1/2}(log u)^{3/2}` levels lie below `E_c`, each with the same thermal weight as
  every other (`e^{−sE} ≈ 1`).
* *How much of `F^{(2)}` is not a polynomial of degree `< 8m`.* The cross terms between the
  `n_low` low levels and the `~u` thermal levels: `2Re(Z_low Z̄)`. Under independent phases
  their root mean square is `~(n_low u)^{1/2} ~ τ^{3/2}u^{3/4}(log u)^{3/4}`, a fraction
  `u^{−1/4}` of the plateau — a power of `u`, where §4.2 needs errors beyond every order. Rank
  by rank the only available bound is `|Z_low||Z| ≤ n_low Z_L(β) ~ u^{3/2}`, larger than the
  plateau itself, and `|Z_low|² ≤ n_low² ~ τ⁶ u (log u)³`. (In the Airy average these terms are
  small only through cancellation at frequency `σ`.)

*Between `u^{1/3}` and `u`.* The same counting says that the truncation at order `~m` is
plausible as long as `σ² Var ≲ m`, i.e. up to `T ~ u^{5/6}`; §2 proves it up to
`T ~ √β u^{1/3}`. Neither reaches `T = τu`.

What a substitute for (c) would have to be: a polynomial `P_L` of degree `< 8m` in the phases
with `|F^{(2)}_{τ,L} − P_L|` small on all ranks but a negligible fraction — closeness in mean
square over independent phases is not enough, because the remainder is then averaged over ranks,
where nothing is known about it. By the above no such polynomial exists with error beyond every
order, and none is in sight even at the leading order `u`.

*Numerical illustration* (`trunc_check.py`, `trunc_check.out`; discretized stochastic Airy
operator, 100 sites, `s = 0.4`, six noise samples, Taylor coefficients by Cauchy's formula on
`|z| = 1.25`). `d*` = smallest degree from which the Taylor polynomial at `z = 1` is within
`10⁻³` of `𝔷(1)`:

| `σ` | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| `d*` | 10 | 14 | 32 | 103 | 170 | 181 |
| `log sup_{|z|=1.25} |𝔷|` | 1.4 | 1.1 | 6.5 | 13.1 | 19.2 | 25.9 |
| `log` of the bound of Theorem 1 | 1.4 | 6.7 | 21.6 | 39.2 | 58.2 | 78.2 |

The supremum grows like `e^{6.5σ}` (Theorem 1 overestimates it, as it must outside the commuting
case, but the growth in `σ` is exponential), and the degree needed grows like `30–40 σ`. In the
construction `d/σ < 8m/σ = 0.55/τ`.

### 3.3 The Gaussian side

The same truncation is applied to `E_G 𝔷(z)` (input I4′). By §3.2 it contains the terms
`e^{−z²W_{jk}}` with `W_{jk}` up to `~τ²u^{2/3}`, whose Taylor polynomials of degree `2m` at `z=1`
are of size `W^m/m!`. Theorem 1 gives for `E_G 𝔷(z)` on `|z| = R` only
`E_G (Tr e^{−s(H₀+λN)})²` at `|λ| ~ Rτu/β`, i.e. `exp(c s³λ⁴) = exp(c R⁴τ⁴u²/β)` with the quartic
growth of I4′.

### 3.4 What independence of the phases is available, and what would be needed

*Available.* A product of `d` phases has frequency `≥ Ω(4eQ)^{−d}` in `y`
(`TridiagDE.freqDE_gap`), so its average over a `y`-window of length `W` is
`≤ 4(4eQ)^d/(WΩ)` (`TridiagDE.rank_average_phasePolyDE`). No window is longer than
`y < 2^{(8(m+1))³}`; hence `d < log₂(Ωy)/log₂(4eQ) = 8m + O(1)`. (The repo uses `W = √y`, `d ≤ 2m`.)
This is not an artefact: above `d ≈ 8m` there are more products `Π p_i` of `d` window primes than
the window can resolve (`(Q/log Q)^d/d! ≫ Ωy`), so frequencies closer than the resolution `1/W`
necessarily occur.

*Sharpness of the moment information.* [paper, classical] If a law for the noise shares all
moments of order `≤ 2n` with the Gaussian law, then for a linear statistic `X` of variance `σ_X²`

    |E e^{iλX} − e^{−λ²σ_X²/2}| ≤ 2 (λ²σ_X²/2)^n / n!

(Taylor with remainder `|λX|^{2n}/(2n)!`, `E X^{2n} = (2n−1)!! σ_X^{2n}`), which is small iff
`n ≳ eλ²σ_X²/2`. Conversely the `n`-point Gauss–Hermite quadrature for `X` (with the Gaussian
conditional law of the rest) shares all moments of order `≤ 2n−1` and has a characteristic
function that does not decay. So independence of the phases up to order `d` determines
`E e^{iλX}` only for `λ²σ_X² ≲ d`. Here `λ = σ ≈ 1.59τu^{1/3}`, `σ_X² ~ 1`, `d < 0.87u^{1/3}`.

*Needed.* Decorrelation of products of `d ~ τ²u^{2/3}` window primes along `y ≤ Q^{8m}`: bounds
for `Σ_{n₁≠n₂} a_{n₁} ā_{n₂} / (W log(n₁/n₂))` over products of `d` primes of size `Q`, i.e. mean
values of Dirichlet polynomials of length `Q^d ≫ W`, beyond the range of the gap argument and of
the Montgomery–Vaughan mean value theorem (`∫₀^W |Σ a_n n^{iy}|² dy = Σ|a_n|²(W + O(n))`). One
expects square-root cancellation among the near-resonant terms, hence the plateau; this is open.

*Changing the schedule of `Q`, `Ω`* (smaller `Q` gives independence to higher order,
`d < 2u/(3 log₂ Q)`) does not help with the present tools: step (c) would still have to be proved
at degree `d ≤ 2u/3`, and Theorem 4 needs `d ≳ τ²u^{5/3}/β`.

### 3.5 Other routes

* *Continuation in `β` from real temperatures.* The difference between the rank average and the
  Airy value is analytic in `Re b > 0` and `O(e^{−cu^{1/3}})` on real `b`; the point `β + iτu`
  sees the real axis with harmonic measure at most `≈ 2β/(πτu)`, so the two-constants theorem gives
  `e^{−cu^{1/3}·2β/(πτu)} → 1`. One would need accuracy `e^{−u·g(u)}`, `g → ∞`, at real
  temperature; even the GUE-to-Airy rate `L^{−2/3} = e^{−0.46u}` is not enough.
* *Expanding in `Im t` at fixed `Re t`*: radius of convergence `Re t` (`Z ~ t^{−3/2}`),
  and `Im t/Re t = τu/β`.
* *Polynomials in `h_L` itself* (Chebyshev): degree `~ (|t| ‖h_L‖)^{1/2} ~ L^{1/3}`.
* *Lindeberg replacement* (as for the dense construction, `PlateauLindeberg/`): needs the phases
  exactly independent, which the dense construction gets from its continuous clock. Here the rank
  is the only clock. With a continuous clock for the phases of `V`, `W` the replacement would go
  through (each prime moves `N` by `α_p ~ 2^{−32m²}` in norm, `Σ_p α_p⁴ |t|⁴` is negligible), but
  the corners would no longer be nested.

## 4. What does hold

1. `F^{(2)}_{τ,L} ≤ (e^{τ_L(β)K} Tr e^{−(τ_L(β)/4)H₀})² = u^{O(1)}` on every rank, at every
   `τ` [Lean: `plateauF2DE_le`].
2. Step (c) itself, `|𝔷_L(z)| ≤ K(1+u)⁵` for `|z| ≤ 2`, uniformly for `T² ≤ Θ u^{1/3}`
   [Lean: `cornerDE_bound_complex`]: the exact analogue of the field `bound` of
   `TridiagDE.DECornerInputs`, in particular at every fixed complex temperature.
3. The truncation step, with the rate `2^{−d/2}`, for `c₁(C)(β²+T²) ≤ log 2 · β u^{1/3} d`
   [Lean: `preplateau_truncation`]: with `d = 2m`, times `T ≤ c√β u^{1/3}`.

The remaining inputs of §4.2 (I2′–I5′) exist in the repo for real temperatures only. At a fixed
complex temperature they should extend (not checked), since every use of positivity can go
through Theorem 1 with the noise strength multiplied by the fixed factor `√(1+T²/β²)`. That
would give the form factor at fixed `T` (the ramp, order by order in the genus expansion), not
the plateau.

## 5. What the paper should say

* §5 (and the matching sentence of the introduction): replace "extending it to `β ± iτu` needs an
  additional estimate at complex temperature" by a statement that the plateau is **not claimed**
  for the tridiagonal matrix, with the reason. Suggested text:

  > Section 4 treats the tridiagonal construction at real positive temperature, and we do not
  > claim the plateau for it. The argument of Section 4.2 keeps `m ≃ (2u/3)^{1/3}/8` orders in
  > the noise, and the rank average acts as an average over independent phases only on products
  > of at most about `8m` phases, however long the window. At `T = τu` the two traces evolve for a
  > time `2^{2/3}τu^{1/3}` in edge units, the same power of `u` as `m`. The phases of the
  > low-lying levels then depend on the noise through products of order `τ²u^{2/3}` phases, and
  > the bound behind the truncation is lost: with the noise at complex strength the traces grow
  > exponentially with the time, already for two levels split by the noise, and at `T = τu` the
  > energy bound gives `exp(O(τ²u^{5/3}))` in place of a power of `u`. We can justify the
  > truncation only up to `T ∼ √β u^{1/3}`. Reaching the plateau for this matrix would require
  > the prime phases to decorrelate at orders far beyond `8m`, which the frequency gap does not
  > give.

* §5, after the residue at `s = 3`: "can be extracted from the Mellin poles of each microscopic
  construction" should read "of the Gaussian array and of the dense prime-phase construction".
* The abstract's "the same procedure also reproduces the ramp-to-plateau crossover" is correct for
  the single Gaussian array and the dense family; it should not be read as covering the
  tridiagonal matrix.

## 6. Lean files (`MellinAveraging/TridiagPlateau/`)

| file | content |
|---|---|
| `Domination.lean` | `traceExpC`, `thermalZMc`, `plateauZ`, `effCoupling`; Theorem 1 (`norm_traceExpC_le`, `norm_traceExpC_le_real`, `norm_thermalZMc_le`, `norm_plateauZ_le`), `abs_effCoupling_le`, `traceExpC_conj`, `plateauZ_one`, entire in `z` |
| `CornerBound.lean` | Theorem 2 (`trace_exp_cornerDE_coupling_le`), Corollary 3 (`norm_traceExpC_cornerDE_le`, `norm_plateauZ_cornerDE_le`), `plateauZ_cornerDE_truncation`, `bondK_scaled_le`, `re_mul_bondK_le` |
| `TwoLevel.lean` | §3.1: `plateauZ_twoLevel`, `norm_plateauZ_twoLevel_I`, `abs_cos_partial_ge`, `twoLevel_truncation_fails` |
| `Plateau.lean` | `edgeOp_eq_cornerMatDE`, `cornerZc`, `plateauF2DE`, `plateauZ_one_eq`, `norm_cornerZc_le`, `plateauF2DE_le`, Theorem 4 (`cornerDE_truncation_complex`), `preplateau_truncation`, `plateau_normSq`, `plateau_kappa_ge`, `plateau_exponent_ge` |
| `Bound.lean` | `cornerDE_bound_complex`: step (c) uniformly for `T² ≤ Θu^{1/3}`; `PlateauScaleBound C β τ`: the same statement at `T = τu_L`, i.e. the estimate §5 would need, as a named `Prop` (not proved; expected false for `τ ≠ 0`); `plateauScaleBound_zero` |

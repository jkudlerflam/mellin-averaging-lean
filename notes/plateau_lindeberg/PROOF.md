# Plateau-scale Lindeberg replacement for the prime-phase construction

Target: the paragraph after eq:tL (§5, prime-phase construction at complex temperature
`β + iτu_L`). Statement to prove: the zero mode `Π₀F^ph_τ(L) = ⟨|Tr e^{t_L(D(θ) − 2√L)}|²⟩_θ`
equals the GUE value `E_GUE |Tr e^{t_L(G − 2√L)}|²` up to `O(u_L^A L^{−1/3})`.

Notation. `L ≥ 2`, `P = L³` phases per entry (eq:Gij), `s = 2√L`, `u = u_L = log₂ L`,
`κ = (2/u)^{2/3}`, `t = t_L = (β + iτu) κ L^{1/6}` (eq:tL), `Re t = βκL^{1/6} > 0`.
For a complex `n×n` matrix `H`:

* `Z_t(H) = Tr e^{t(H − s)}`, `F_t(H) = Z_t(H) Z_{t̄}(H)` (`= |Z_t(H)|²` for Hermitian `H`);
* `T_b(H) = Re Z_b(H)` for real `b ≥ 0` (`= Σ_k e^{b(λ_k − s)}` for Hermitian `H`);
* `E(V) = Σ_{a,b} |V_ab|` (the repo's `entrySum`).

## 0. Slots

Index the phases by slots `σ = ((k ≤ l), α) ∈ S = PhaseIdx L P`; `N = |S| ≤ L⁵`. Give each slot a
value `x_σ ∈ ℝ²` and set `D(x) = Σ_σ (x_σ¹ A_σ + x_σ² B_σ)` with

* `k < l`: `A_σ = P^{−1/2}(E_kl + E_lk)`, `B_σ = P^{−1/2} i (E_kl − E_lk)`;
* `k = l`: `A_σ = √(2/P) E_kk`, `B_σ = 0`.

Phase law of a slot: `ν = law of (cos θ, sin θ)`, `θ` uniform. Then `D = phaseMatrix(θ)` (eq:Gij).
Gaussian law of a slot: `γ = N(0,½) ⊗ N(0,½)`. Then `D` is a GUE matrix: the entry `k < l` is
`P^{−1/2} Σ_α (x¹ + i x²)`, real and imaginary parts i.i.d. `N(0,½)`; the diagonal entry is
`√(2/P) Σ_α x¹ ~ N(0,1)`.

For every slot and every angle `φ`, `V_φ := cos φ A_σ + sin φ B_σ` is Hermitian with
`E(V_φ) ≤ K := 2 P^{−1/2}` (off-diagonal `P^{−1/2}(e^{iφ}E_kl + e^{−iφ}E_lk)`, diagonal
`√(2/P) cos φ E_kk`). Both `ν` and `γ` are invariant under rotations of `ℝ²`; in particular all
mixed moments of order `1, 2, 3` agree (the paper's "first three moments").

## 1. Matrix analysis (no factor `n` anywhere)

**(M1) Duhamel.** `e^Y − e^X = ∫₀¹ e^{(1−r)X} (Y − X) e^{rY} dr` (differentiate
`r ↦ e^{(1−r)X} e^{rY}`).

**(M2) Energy estimate.** If `Re⟨x, A x⟩ ≤ μ‖x‖²` for all `x`, then `‖e^{rA}x‖ ≤ e^{rμ}‖x‖`,
`r ≥ 0` (`d/dr ‖y‖² = 2 Re⟨y, Ay⟩ ≤ 2μ‖y‖²`).

**(M3) Numerical range.** `H` Hermitian with top eigenvalue `Λ`, `Re t ≥ 0`, `w ∈ ℂ`:
`Re⟨x, t(H + wV − s)x⟩ ≤ (Re t (Λ − s) + |t||w| E(V)) ‖x‖²`
(`⟨x,Hx⟩ ≤ Λ‖x‖²`, `|⟨x,Vx⟩| ≤ E(V)‖x‖²`).

**(M4) Sparse trace bound.** `|Tr(P V Q)| ≤ E(V) · ‖P‖ ‖Q‖` (operator norms):
`Tr(PVQ) = Σ_ab V_ab (QP)_ba` and `|(QP)_ba| ≤ ‖QP‖`.
This is where the trace is taken over a rank-2 direction instead of over all `n` eigenvalues.

**(M5) Difference bound.** For `H` Hermitian, `E(V) ≤ K`, `w ∈ ℂ`, `Re t ≥ 0`:
`|Z_t(H + wV) − Z_t(H)| ≤ |t||w|K e^{|t||w|K} e^{Re t (Λ − s)} ≤ |t||w|K e^{|t||w|K} T_{Re t}(H)`.
Proof: (M1) with `X = t(H − s)`, `Y = X + twV`; bound the two exponentials by (M2)+(M3)
(`e^{(1−r)X}`: `e^{(1−r)Re t(Λ−s)}`; `e^{rY}`: `e^{r(Re t(Λ−s) + |t||w|K)}`) and use (M4).
Also `|Z_t(H)| ≤ T_{Re t}(H)` and `e^{Re t(Λ − s)} ≤ T_{Re t}(H)` (eigenvalue sums).

**(M6) Two-point difference.** With `δ = x e^x`, `x = |t||w|K` (note `|t̄| = |t|`,
`Re t̄ = Re t`): `|F_t(H + wV) − F_t(H)| ≤ δ(2 + δ) T² ≤ 3 e^{4x} T²`, `T = T_{Re t}(H)`.

**(M7) Fourth derivative (Cauchy).** `φ(w) = F_t(H + wV)` is entire. For real `r`, Cauchy's
estimate on the circle `|w − r| = ρ = 1/(|t|K)` and (M6) at `|w| ≤ |r| + ρ`:
`|φ⁗(r)| ≤ 4! ρ^{−4} · 2 · 3e^{4(1 + |t|K|r|)} T² = 144 e⁴ (|t|K)⁴ e^{4|t|K|r|} T²`.

**(M8) Even Taylor.** `σ(r) = ½(φ(r) + φ(−r))` is even, so `σ′(0) = σ‴(0) = 0` and for `ρ ≥ 0`
`|σ(ρ) − σ(0) − σ″(0)ρ²/2| ≤ (ρ⁴/6) sup_{|r|≤ρ} |φ⁗(r)|`
(mean value inequality applied to `g(r) = Σ_{k≤3} (ρ−r)^k σ^{(k)}(r)/k!`, `g′ = (ρ−r)³σ⁗/6`).

## 2. One swap

**Lemma (swap).** `H` Hermitian, `A, B` with all `V_φ = cos φ A + sin φ B` Hermitian and
`E(V_φ) ≤ K`, `Re t ≥ 0`, `|t|K ≤ 1`. Then
`|∫ F_t(H + x¹A + x²B) dν − ∫ F_t(H + x¹A + x²B) dγ| ≤ C₀ (|t|K)⁴ T_{Re t}(H)²`.

Proof. Polar coordinates for `γ` (density `π^{−1} e^{−|x|²}`):
`∫ h dγ = ∫₀^∞ 2ρe^{−ρ²} [(2π)^{−1} ∫_{−π}^{π} h(ρ cos φ, ρ sin φ) dφ] dρ`, and
`∫ h dν = (2π)^{−1} ∫_{−π}^{π} h(cos φ, sin φ) dφ`. Since `V_{φ+π} = −V_φ`, the inner angular
average of `h(ρ·) = F_t(H + ρV_φ)` equals that of `σ_φ(ρ) = ½(F_t(H + ρV_φ) + F_t(H − ρV_φ))`.
So the difference is `(2π)^{−1} ∫ dφ [σ_φ(1) − ∫ 2ρe^{−ρ²} σ_φ(ρ) dρ]`. Pointwise in `φ`, using
`∫ 2ρe^{−ρ²} = ∫ 2ρ³e^{−ρ²} = 1` (i.e. `ν` and `γ` have the same `E|x|⁰`, `E|x|²`), the `σ_φ(0)`
and `σ″_φ(0)` terms cancel, and (M8)+(M7) bound what is left by
`(1/6)·144e⁴(|t|K)⁴T² [e^{4|t|K} + ∫ 2ρ⁵ e^{−ρ² + 4|t|Kρ} dρ]`, a constant times `(|t|K)⁴T²`
when `|t|K ≤ 1`. ∎

No polynomial structure in the slot variables is needed: the odd orders vanish by the
`φ → φ + π` symmetry, pointwise in `φ`, and the even order 2 is matched by `E|x|² = 1`.

## 3. Telescoping and the hybrid bound

Order the slots `σ₀, …, σ_{N−1}`; hybrid `μ_j` = slots `σ_i`, `i < j`, Gaussian, the rest phase
(`μ₀` = phase, `μ_N` = GUE). For an observable `G` write `a_j(G) = ∫ G(D) dμ_j` and
`b_j = a_j(T_β²)`, `β = Re t`. Removing slot `σ_j` (base matrix `H = D_{−j}`, independent of
`x_{σ_j}`) and applying the swap lemma inside Fubini:

`|a_{j+1}(F_t) − a_j(F_t)| ≤ C₀(|t|K)⁴ ∫ T_β(D_{−j})² dμ_j`.

The paper bounds "the remaining thermal factors" by the GUE moment eq:momentbound. That is not
enough as stated: the factor is evaluated on the **hybrid** matrix with one summand removed, not
on a GUE matrix. Fix (two steps):

1. *Weyl.* For `x` on the unit circle `E(x¹A + x²B) ≤ K`, so by Weyl's inequality (repo:
   `ZeroMode.eigenvalues₀_le_add`) every eigenvalue moves by at most `K` and
   `T_β(D_{−j}) ≤ e^{βK} T_β(D)` for `x_{σ_j}` on the circle. In `μ_j` the slot `σ_j` has the phase
   law, which lives on the circle, so `∫ T_β(D_{−j})² dμ_j ≤ e^{2βK} b_j`.
2. *Bootstrap at real temperature.* The same swap at `t = β` gives
   `|b_{j+1} − b_j| ≤ ε b_j`, `ε = C₀(βK)⁴e^{2βK}`, hence `b_j ≤ (1 − ε)^{−(N−j)} b_N` and every
   hybrid is controlled by the GUE: `b_j ≤ e^{2Nε} b_N` (`ε ≤ 1/2`).

Summing:
`|Π₀F^ph − E_GUE F_t| = |a₀ − a_N| ≤ N C₀ (|t|K)⁴ e^{2βK} e^{2Nε} · E_GUE T_β²`.

## 4. Error budget at plateau scale

`K = 2L^{−3/2}`, `N ≤ L⁵`, `|t| ≤ (β + τu)(2/u)^{2/3} L^{1/6}`, `β_eff = βκL^{1/6}`.

* `N(|t|K)⁴ ≤ 16 L⁵ L^{−6} |t|⁴ ≤ 16 (β + τu)⁴ (2/u)^{8/3} L^{−1/3}` = `O(u^{4/3} L^{−1/3})`.
* `Nε ≤ 16 C₀ e β⁴ (2/u)^{8/3} L^{−1/3} → 0`, `β_eff K → 0`, `|t|K → 0`.
* `E_GUE T_β² ≤ C u²` (eq:momentbound with two boundaries; repo: `ZeroMode.hGUE_of_weyl`).

**Result.** `|Π₀F^ph_τ(L) − E_GUE |Z_L(β + iτu_L)|²| ≤ C(β,τ) u_L^{10/3} L^{−1/3}` for `L ≥ L₀`.

So the paper's count `L²|t_L|⁴/P_L ~ L^{−1/3}` (up to powers of `u_L`) is **correct**; the
budget closes with room `L^{−1/3}`, which is beyond every power of `1/u_L`. Two points of the
paper's sentence need the precise form above:

* the fourth-order bound must be `|∂⁴| ≲ |t|⁴ E(V)⁴ T_{Re t}(H)²` with **no factor of the matrix
  size** — true because each swapped direction is a sparse rank-2 matrix (M4); bounding the trace
  by `n × operator norm` instead would cost a factor `L` and the budget would fail
  (`L^{2/3}` instead of `L^{−1/3}`);
* "the remaining thermal factors are bounded by the real-temperature moments eq:momentbound"
  holds only after the hybrid-ensemble bootstrap of §3: eq:momentbound is a GUE statement, the
  factors live on mixed phase/Gaussian matrices with one summand removed.

"Real-time evolution only adds unitary factors" is made precise by (M2)–(M3): the non-normal
perturbed generator `t(H + wV − s)` still has `‖e^{r t(H + wV − s)}‖ ≤ e^{r(Re t(Λ − s) + |t||w|E(V))}`.

## 5. To the Mellin poles

* Oscillating part: `QuasiRandom.oscMellin_primePhase` already covers `τ ≠ 0` (thermal coefficient
  `thermalCoeff β τ`), so `M_F − M_{Π₀F}` is entire for the plateau observable.
* GUE → Airy: `E_GUE |Z_L(β + iτu_L)|² = gueThermalMoment` (Weyl integration formula, extended to
  the complex symmetric observable `|Σ_k e^{t(λ_k − s)}|²`), and
  `ThermalMoments.gueThermalMoment_sub_airy_le` + `kernelMoment_airy_pair` give
  `airySFF β (τu_L) u_L + O(u^p L^{−2/3})` (as in `ThermalMoments.plateau_mean`).
* The zero mode is a staircase (constant on rank cells) with
  `Π₀F(L) = m(u_L) + O(u^A L^{−1/3})`, `m(u) = airySFF β (τu) u`, whose genus-type expansion is
  `PlateauDefect.airySFF_airyInputs`. A staircase with this rate has the Mellin poles of `m`
  (`Mellin.mellinOne_expansion`); adding the entire oscillating part gives the plateau residues
  `plateauLaurent β τ k` for the prime-phase construction.

## 6. Lean module map

* `MatrixAnalysis/Duhamel.lean` — (M1).
* `MatrixAnalysis/EnergyBound.lean` — (M2), (M3).
* `MatrixAnalysis/ThermalTrace.lean` — (M4)–(M6), complex-`t` spectral trace formula.
* `MatrixAnalysis/FourthDerivative.lean` — (M7), (M8).
* `PlateauLindeberg/Defs.lean` — `ztr`, `sff`, `ttr`, slot laws, slot matrices, hybrids.
* `PlateauLindeberg/Swap.lean` — §2.
* `PlateauLindeberg/Telescope.lean` — §3.
* `PlateauLindeberg/Endpoints.lean` — phase endpoint = `QuasiRandom.phaseMatrix`, Gaussian
  endpoint = `GUE.gue`.
* `PlateauLindeberg/ZeroMode.lean` — §4 numbers.
* `PlateauLindeberg/Mellin.lean` — §5.

## 7. Status (formalized, no sorry; axioms propext, Classical.choice, Quot.sound)

Headline: `MellinAveraging.Final.prime_phase_plateau_final` (inputs: `OlverUniformEdge`,
`WeylGUEEigenvalueDensity`, both published), from `PlateauLindeberg/ZeroModePlateau.lean`:

* `zeroMode_plateau_sub_gue`: `|Π₀F^ph_τ(L) − E_GUE|Z_L(β+iτu_L)|²| ≤ C (2+u_L)⁶ L^{−1/3}`, `L ≥ L₀`
  (the Lean bound uses `(2+u)⁶ ≥ (log L)⁴u²` instead of the sharper `u^{10/3}` of §4);
* `zeroMode_plateau_sub_gue_le`: the same at fixed `L` with every constant explicit;
* `zeroMode_plateau_airy`: `|Π₀F^ph_τ(L) − airySFF β (τu_L) u_L| ≤ A (2+u_L)^p L^{−1/3}`, `L ≥ 1`;
* `prime_phase_plateau_poles`: Mellin poles of the trajectory `plateauTraj` = `plateauLaurent`.

Constants: swap constant `C₀ = swapConst = 24e⁴(e⁴ + 16e⁸)`; per-swap error
`C₀(|t|K)⁴ T_{Re t}(H)²`, `K = 2/√P`; Weyl factor `e^{2 Re t K}`; bootstrap factor `e^{2Nε}`.

Generic pieces reusable elsewhere: `MatrixAnalysis.exp_sub_exp_eq_integral` (Duhamel, any complete
normed ℝ-algebra), `MatrixAnalysis.norm_toEuclideanLin_exp_smul_le` (energy estimate),
`MatrixAnalysis.norm_trace_mul_mul_le` (sparse trace bound), `PlateauLindeberg.norm_ztr_add_smul_sub_le`
/ `norm_sff_add_smul_sub_le` (Hermitian `H`, any `V`, complex `t`, complex `w`),
`MatrixAnalysis.norm_iteratedDeriv_four_le` / `even_taylor_bound` (Cauchy fourth derivative and even
Taylor remainder), `PlateauLindeberg.swap_bound` (any continuous `G` with the difference bound),
`PlateauLindeberg.lindeberg_telescope` (product-measure telescoping with bootstrap).

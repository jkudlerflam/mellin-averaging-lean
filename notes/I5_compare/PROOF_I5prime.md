# Input (I5′): the Gaussian-bond tridiagonal model vs Dumitriu–Edelman (= GUE)

(Change of plan, 2026-11-17: the off-diagonals of the deterministic matrix now carry
pseudorandom noise too; the Gaussian target is the tridiagonal model below.) Paper labels only.

## 0. Statement

Sites `j = 1..L` (Lean `Fin L`, `i ↔ j = i+1`), edge at `j = L`. Two random symmetric tridiagonal
matrices `G = tridiag(g; b)` with the **same** diagonal `g_j ~ N(0,1)` i.i.d. and independent
bond variables (bond `j` joins `j, j+1`):

* **DE:** `b_j = χ_{2j}/√2`, i.e. `b_j² ~ Gamma(j, 1)`. The `L × L` corner is the reversed
  Dumitriu–Edelman matrix, spectrum exactly GUE_L (`Literature.DumitriuEdelmanGUE`).
* **Gauss:** `b_j = μ_j + s_j r_j`, `r_j ~ N(0,1)`, `μ_j = Γ(j+½)/Γ(j)`, `s_j² = j − μ_j²`.
  First two moments equal those of `χ_{2j}/√2` (`E b = μ_j`, `E b² = j`).

Thermal product `𝔷(G) = Π_a Tr e^{−t_a H}`, `H = L^{1/6}(2√L − G)`, `t_a = β_a(2/u)^{2/3}`
(`paperTau`), `u = log₂ L`; write `τ_a = t_a L^{1/6}`, so `e^{−t_aH} = e^{−2τ_a√L} e^{τ_a G}`.

**Theorem (I5′).** `|E_Gauss 𝔷 − E_DE 𝔷| ≤ poly(u) · L^{-1/2}` for `L ≥ L₀`.
Composed with DE and the proved EFBL (`|E_GUE 𝔷 − m_B(u)| ≤ poly(u)L^{-2/3}`):
`|E_Gauss 𝔷 − m_B(u)| ≤ poly(u) L^{-1/2}`, i.e. `c = 1/2` (needed: any `c > 0`, since
`L^{-c} = 2^{-cu} ≪ 2^{-k}`). The heuristic size of the difference is `L^{-2/3}`.

## 1. Why not the one-entry Lindeberg swap, and what replaces it

A swap of one bond `r_j ↔ (χ_{2j}/√2 − μ_j)/s_j` with a third-order Taylor remainder needs
`Σ_j E sup|∂³_{b_j} 𝔷| ≪ 1`. The global (matrix-size-free) bounds of `MatrixAnalysis`
(`norm_ztr_add_smul_sub_le`, Cauchy estimates) give `|∂^k_{b_j}𝔷| ≲ (2τ)^k 𝔷 ~ L^{k/6}`: no
gain from the locality of a single bond, and the sum over `≍ L^{1/3}` bonds diverges. The
needed gain (each derivative costs `τ × (return probability of the walk to the bond) ≍
t^{1/2}L^{-1/6}`) is a statement about the crossing counts of the bond by the Feynman–Kac
loops. Once that is available, the swap can be done **exactly, moment by moment**, which is
both simpler and sharper (`L^{-1/2}`, heuristically `L^{-2/3}`, vs `L^{-1/6}` for the
third-order swap and `L^{-1/3}` with the third-cumulant `O(j^{-1/2})` refinement).

## 2. Exact path-sum identity (step 2; Lean `I5Compare/RandomBond.lean`, `I5Compare/ThermalSeries.lean`)

*Fixed powers* (proved, `integral_prod_trace_sub_randomBond`). For independent diagonal laws
`η_i` and bond laws `ν_j` with all moments, and `k : Fin n → ℕ`,
`E Π_a Tr G^{k_a} = Σ_P Π_j m_{ν_j}(N_j(P)) Π_i m_{η_i}(n_i(P))`, the sum over `n`-tuples `P` of
closed Motzkin paths of lengths `k_a`, `N_j(P)` = steps across bond `j`, `n_i(P)` = flat steps at
`i` (both summed over the loops). Since a closed path crosses each bond an even number of times
(**Lemma 2.1**: the indicator `h_t = 1[p_t > j]` flips exactly at the crossings of bond `j`, and
`h_0 = h_k`), `N_j(P) = 2m_j(P)`.

*Truncated thermal product.* `e^{τ(G − 2√L)} = e^{−2τ√L} e^{τG}` and, for `K ∈ ℕ`,
`𝔷_K(G) := e^{−2√LΣ_aτ_a} Π_a Σ_{k<K} τ_a^k Tr G^k / k!
        = e^{−2√LΣ_aτ_a} Σ_{k : Fin n → range K} Π_a (τ_a^{k_a}/k_a!) Π_a Tr G^{k_a}`
(`Finset.prod_univ_sum`). Hence, with the moments of the two bond laws,

    E_Gauss 𝔷_K − E_DE 𝔷_K = e^{−2√LT} Σ_{k<K} Π_a(τ_a^{k_a}/k_a!) Σ_P
        (Π_j G_j(m_j(P)) − Π_j D_j(m_j(P))) Π_i m_η(n_i(P)),                         (2.1)

all terms with `Π_i m_η(n_i) ≥ 0` (Gaussian diagonal: `0` or `(n−1)!!`), `D_j > 0`.
**Definition (DE loop functional).** For `Φ ≥ 0` on path tuples,
`⟨Φ⟩_{D,K} := e^{−2√LT} Σ_{k<K}Π_a(τ_a^{k_a}/k_a!) Σ_P Π_j D_j(m_j) Π_i m_η(n_i) Φ(P)`, so
`⟨1⟩_{D,K} = E_DE 𝔷_K` and, by (2.1),

    |E_Gauss 𝔷_K − E_DE 𝔷_K| ≤ ⟨ |Π_j ρ_j(m_j) − 1| ⟩_{D,K}.                            (2.2)

*Removing the truncation.* `𝔷_K(G) → 𝔷(G)` for every `G` (exponential series; finite product),
and `|𝔷_K(G)| ≤ Π_a L e^{τ_a‖G‖}` with `‖G‖ ≤ Σ_i|g_i| + 2Σ_j|b_j|` (`ℓ^∞` operator norm).
`E e^{c(Σ|g_i| + 2Σ|b_j|)} < ∞` for both models: Gaussian `b_j` directly; DE
`b_j = √(½Σ_{l<2j} w_l²) ≤ Σ_l |w_l|/√2`. Dominated convergence gives
`E 𝔷_K → E 𝔷` for both models, hence

    |E_Gauss 𝔷 − E_DE 𝔷| ≤ sup_K ⟨ |Π_j ρ_j(m_j) − 1| ⟩_{D,K}.                          (2.3)

## 3. The per-bond moment lemma (step 1; Lean `I5Compare/BondMoments.lean`)

Notation (real `j ≥ 1`, `m ∈ ℕ`): `D_j(m) := Π_{k<m}(j+k)` (`= Γ(j+m)/Γ(j) = E(χ²_{2j}/2)^m`);
for `μ > 0, σ ≥ 0`, `G(μ,σ;m) := Σ_{k≤m} C(2m,2k) μ^{2(m−k)} σ^k (2k−1)!!`
(`= E(μ + √σ r)^{2m}`, binomial expansion and `E r^{2k} = (2k−1)!!`, odd moments `0`);
`ρ_j(m) := G(μ_j, σ_j; m)/D_j(m)` with `σ_j = s_j²`.

**Lemma 3.0 (the bond parameters).** `μ_j := Γ(j+½)/Γ(j)` satisfies, for integers `j ≥ 1`,
`j − ¼ < μ_j² < j²/(j+¼)`; hence `σ_j := j − μ_j² ∈ (¼ − 1/(16j), ¼)`.
*Proof.* `Γ(j+½) = √π (2j)!/(4^j j!)`, so `μ_j = √π j c_j`, `c_j := C(2j,j)/4^j`, and
`c_{j+1}/c_j = (2j+1)/(2j+2)`. The sequences `f_j := c_j² j²/(j−¼)` and `g_j := c_j²(j+¼)`
satisfy `f_{j+1}/f_j = 1 − ¼/(4j³+3j²) < 1` and
`g_{j+1}/g_j = (4j³+9j²+6j+5/4)/(4j³+9j²+6j+1) > 1`; both tend to `1/π` (Wallis, or Stirling:
`c_j√(πj) → 1`). So `f_j > 1/π > g_j`, i.e. `πj²c_j² > j − ¼` and `πc_j² < 1/(j+¼)`. Finally
`j − j²/(j+¼) = (j/4)/(j+¼) = ¼ − (1/16)/(j+¼)`. ∎

**Lemma 3.1.** Let `j ≥ 1`, `μ² = j − σ`, `¼ − 1/(16j) ≤ σ ≤ ¼`, `μ > 0`. Then
(o) `ρ(0) = ρ(1) = 1`;
(a) `j^m ≤ G(m)`, `j^m ≤ D(m) ≤ j^m e^{m(m−1)/(2j)}`, `G(m) ≤ j^m e^{m²/(2j−½)}`; hence
    `e^{−m²/(2j)} ≤ ρ(m) ≤ e^{m²/(2j−½)}`;
(b) if `2 ≤ m` and `m² ≤ j`: `|log ρ(m)| ≤ 6 m³/j²`.

*Proof.* (o) `G(1) = μ² + σ = j = D(1)`, `G(0) = D(0) = 1`.
(a) `C(2m,2k)(2k−1)!! = (2m)_{2k}/(2^k k!)` (falling factorial) and
`(2m)_{2k}/(2^k k!) / C(m,k) = Π_{i<k}(2m−2i−1) ≥ 1` give `G(m) ≥ Σ_k C(m,k)μ^{2(m−k)}σ^k = j^m`.
`(2m)_{2k} ≤ (2m)^{2k}` gives `G(m) ≤ μ^{2m} Σ_k (2m²q)^k/k! ≤ μ^{2m}e^{2m²q}`, `q := σ/μ²`; then
`μ^{2m} ≤ j^m` and `2m²q ≤ 2m²·¼/(j−¼) = m²/(2j−½)`. `D(m) = j^mΠ_{k<m}(1+k/j)` and
`0 ≤ log(1+x) ≤ x` give the bounds on `D`.
(b) *Poisson form.* With `λ := 2m²q` and `P_k := Π_{i<2k}(1 − i/(2m))`,
`C(2m,2k)(2k−1)!! q^k = (λ^k/k!) P_k`, and `P_k = 0` for `k > m` (factor `i = 2m`). So
`G(m) = μ^{2m} A`, `A = Σ_{k≥0} (λ^k/k!) P_k` (finitely many nonzero terms). Note
`λ ≤ m²/(2j−½) ≤ j/(2j−½) ≤ 2/3`. Let `c_k := k(2k−1)/(2m) = Σ_{i<2k} i/(2m)`.
* `P_k ≥ 1 − c_k` for all `k` (`Π(1−a_i) ≥ 1 − Σa_i` for `a_i ∈ [0,1]` when `k ≤ m`; for
  `k > m`, `P_k = 0 ≥ 1 − c_k` since `c_k > 1`).
* `P_k ≤ 1 − c_k + 1_{k≥2} c_k²/2` for all `k` (`P_0 = 1`, `P_1 = 1 − 1/(2m)` exactly; for
  `2 ≤ k ≤ m`, `P_k ≤ e^{−c_k}`; for `k > m`, `P_k = 0` and `1 − x + x²/2 > 0`).
* Poisson sums: `Σ_k (k)_r λ^k/k! = λ^r e^λ`; `k(2k−1) = 2(k)_2 + k`, so
  `Σ_k c_k λ^k/k! = e^λ (2λ²+λ)/(2m)`; and `c_k² ≤ k⁴/m²`, `k⁴ ≤ (k)_4 + 6(k)_3 + 8(k)_2` for
  `k ≥ 2`, so `Σ_{k≥2} c_k² λ^k/k! ≤ e^λ(λ⁴+6λ³+8λ²)/m² ≤ 13 e^λ λ²/m²`.
Hence, with `y := (2λ²+λ)/(2m)` and `z := 13λ²/(2m²)`,
`e^λ(1 − y) ≤ A ≤ e^λ(1 − y + z)`. Since `m ≥ 2`, `y ≤ (7/6)λ/m ≤ 7/18 < ½`, so
`|log A − (λ − y)| ≤ y² + z` (`log(1−y) ≥ −y − y²`, `log(1−y+z) ≤ −y+z`).
*Collecting.* `log G(m) − m log j = m log(1 − σ/j) + log A`, `m log(1−σ/j) ∈ [−mσ/j − mσ²/j², −mσ/j]`;
`log D(m) − m log j = m(m−1)/(2j) − θ m³/(6j²)`, `θ ∈ [0,1]` (`x − x²/2 ≤ log(1+x) ≤ x`,
`Σ_{k<m}k² ≤ m³/3`). With `λ = 2m²σ/(j−σ)` and `λ/(2m) = mσ/(j−σ)`:

    log ρ(m) = T₁ + T₂ − λ²/m + R,
    T₁ := λ − m²/(2j) = m²((2σ−½)j + σ/2)/(j(j−σ)),
    T₂ := m/(2j) − mσ/j − mσ/(j−σ) = m((½−2σ)j − σ/2 + σ²)/(j(j−σ)),
    |R| ≤ mσ²/j² + y² + z + m³/(6j²).

By `σ ∈ [¼ − 1/(16j), ¼]`: `|(2σ−½)j + σ/2| ≤ 1/8` and `|(½−2σ)j − σ/2 + σ²| ≤ 1/8`, and
`j − σ ≥ 3j/4`, so `|T₁| ≤ m²/(6j²)`, `|T₂| ≤ m/(6j²)`. `λ ≤ m²/(2j−½) ≤ 2m²/(3j)` gives
`λ²/m ≤ 4m³/(9j²)`, `y² ≤ (49/36)λ²/m² ≤ 2m²/(3j²)`, `z ≤ 6m²/j²`, `mσ²/j² ≤ m/(16j²)`.
With `m ≤ m² ≤ m³`: `|log ρ(m)| ≤ (1/6 + 1/6 + 4/9 + 1/16 + 2/3 + 6 + 1/6) m³/j² ≤ 8 m³/j²`. ∎
(The constant is `8`, not `6`; any absolute constant is enough.)

So, writing `S := Σ_j m_j²/j` and `S₃ := Σ_j m_j³/j²` along a loop configuration
(with `m_j` the up-crossings of bond `j`, `ρ_j(0) = ρ_j(1) = 1`):

    |log Π_j ρ_j(m_j)| ≤ 8 S₃ + Σ_{j: m_j² > j} m_j²/(2j−½).                                (3.1)

## 3′. The paper's bonds `√j + r/2` (Lean `I5Compare/BondMomentsPaper.lean`)

The assembly uses the lattice-white model with bonds `√j + r_j/2` (`μ = √j`, `σ = ¼`, so
`E b² = j + ¼`, not `j`). With `j' := j + ¼`, Lemma 3.1(b) applies to `(j', σ = ¼, μ = √j)`
(`μ² = j' − ¼`), and `0 ≤ log(D_{j'}(m)/D_j(m)) = Σ_{k<m} log(1 + ¼/(j+k)) ≤ m/(4j)`. Hence

    |log ρ_j(m)| ≤ 8m³/j² + m/(4j)   (m² ≤ j),        |log ρ_j(m)| ≤ m²/(2j)   (all m),     (3.2)

(the second from `j^m ≤ G ≤ j^m e^{m²/(2j)}`, `j^m ≤ D ≤ j^m e^{m(m−1)/(2j)}`). The extra `m/(4j)`
sums to `Σ_j m_j/(4j) ≤ N/(2L)` on edge loops (`N` = total up-steps), which is `O(tL^{-1/3})`:
the rate for the paper's bonds is `c = 1/3` (for the moment-matched bonds `μ_j + s_j r` it is `½`).
The bridge between the two choices is thus not needed: we work directly with `√j + r/2`.

## 4. Localization and loop estimates (steps 3–4)

Write `⟨·⟩_D`, `⟨·⟩_W`, `⟨·⟩_F` for the loop functionals (`loopSum`) of the DE bonds, the
paper's bonds and the free bonds `b_j ≡ √j` (all with the `N(0,1)` diagonal). Bond moments:
`F: j^m`, `D: D_j(m) ∈ [j^m, j^m e^{m²/(2j)}]`, `W: G_j(m) ∈ [j^m, j^m e^{m²/(2j)}]`, so for
`Φ ≥ 0`

    ⟨Φ⟩_D ≤ ⟨Φ e^{S/2}⟩_F,   ⟨Φ⟩_W = ⟨Φ Πρ⟩_D ≤ ⟨Φ e^{S/2}⟩_F,   S := Σ_j m_j²/j.         (4.1)

`⟨·⟩_F` is the loop measure of `E_g Π_a Tr e^{τ_a(J₀ + diag g − 2√L)}`, i.e. (continuous-time
form) the free lattice walk with jump rate `τ_a√j` across bond `j`, killed at rate
`τ_a(2√L − √j − √(j−1))`, dressed by the Gaussian diagonal weight `e^{½Σ_x ℓ(x)²}`
(`ℓ` = occupation times, `Σ_x ℓ(x) = Σ_a τ_a`), as in `notes/I5_fk` §1 (Lemma 1.1 there with
`r ≡ 1` up to the hopping profile). In this picture `m_j` is the number of up-jumps across `j`.

**Lemma 4.1 (free-walk loop estimates; to be proved, the analytic core).** For `u ≥ U₀`, all
`K` and `λ ≤ 1`:
(a) *localization:* `⟨e^{S} ; some loop visits a site x < L/2⟩_F ≤ poly(u) e^{−c t L^{2/3}}`;
(b) *self-intersection of crossings:* `⟨e^{(1/2+λ) S} S^{3/2} ; edge⟩_F ≤ poly(u)`, and
    `⟨e^{S} ; edge, S > 1⟩_F ≤ poly(u) L^{−1/3}`;
(c) *total up-steps:* `⟨e^{S/2}(N/L) ; edge⟩_F ≤ poly(u) L^{−1/3}`.
*Proof sketch.* Given the occupation times, the up-jumps across `j` form a Poisson process in
the local clock of site `j` with rate `τ√j`, so `m_j ≈ τ√j ℓ(j) + O((τ√jℓ(j))^{1/2})` with
Poisson tails, and `S ≈ τ²Σ_j ℓ(j)² ≤ τ² ℓ* Σℓ`. Edge units: `ℓ* ≍ √t L^{-1/3}`(Kac moments,
`I5_fk` L3.6, Gaussian tails at that scale), `τ²ℓ*Σℓ ≍ t^{3/2} = O(u^{-1})`, so `S` has
Gaussian-type tails at scale `t^{3/2}` and `P(S > 1) ≤ e^{−c/t³} = e^{−cu²}`; `N` is Poisson
given the occupation times with mean `≍ tL^{2/3}`. (a) is `I5_fk` L3.7–L3.8 (killing and
leaving the edge region) with the Gaussian factor `e^{S}` absorbed by Cauchy–Schwarz and (b).
This is the same family of estimates as `I5_fk` L3.1–L3.8 (there for occupation times; here also
for crossing counts); they are not formalized.

*Alternative for (b) via published β-ensemble bounds* (`DE_{β'}` weights dominate
`D_j(m)e^{(2/β'−1)m(m−1)/(8j)}`, so `⟨e^{(2/β'−1)S'/8}⟩_D ≤ E_{DE_{β'}}𝔷`): this needs
`sup_L E_{DE_{β'}} Π_a Tr e^{−t_a H}` **uniformly in the small temperatures** `t_a ≍ u^{−2/3}`,
which Gorin–Shkolnikov (fixed `T`) do not provide; so it does not close (b) by itself.

## 5. Assembly (step 5)

On edge loops with `S ≤ 1` (so `m_j² ≤ j` for all `j`, `j ≥ L/2`), by (3.2) and
`m_j³/j² = (m_j²/j)^{3/2} j^{-1/2}`:
`|log Πρ| ≤ 8(2/L)^{1/2} S^{3/2} + N/(2L) =: Λ`, so `|Πρ − 1| ≤ Λ e^{Λ}`.
On edge loops with `S > 1`: `|Πρ − 1| ≤ Πρ + 1 ≤ e^{S/2} + 1`. Deep loops: same crude bound.
By (2.3) and (4.1) and Lemma 4.1:

    |E_W 𝔷 − E_DE 𝔷| ≤ sup_K ⟨|Πρ − 1|⟩_{D,K}
       ≤ sup_K ⟨(Λe^{Λ}) e^{S/2}; edge, S≤1⟩_F + 2⟨e^{S}; edge, S>1⟩_F + 2⟨e^{S}; deep⟩_F
       ≤ poly(u)(L^{−1/2} + L^{−1/3} + L^{−1/3} + e^{−ctL^{2/3}}) ≤ poly(u) L^{−1/3}.

Then `E_DE 𝔷 = E_GUE 𝔷` (`Literature.DumitriuEdelmanGUE` applied with a truncation of the
unbounded symmetric function `𝔷`, as in `ZeroMode3`), and EFBL (`ThermalMoments.gueInputs_mean`,
from the cited Olver asymptotics): `|E_GUE 𝔷 − m_B(u)| ≤ poly(u) L^{−2/3}`. Hence

    |E_W 𝔷 − m_B(u)| ≤ poly(u) L^{−1/3},   c = 1/3   (paper's bonds; ½ for μ_j + s_j r).

## 6. Status (Lean, `MellinAveraging/I5Compare/`, no sorry)

* Step 1 — **done**: `BondMoments.lean` (Lemma 3.1 (o), (a), (b), constant 8),
  `BondMomentsPaper.lean` ((3.2) for the paper's bonds `√j + r/2`).
* Step 2 — **done**: `RandomBond.lean` (path identity, `even_bondCount`), `ThermalSeries.lean`,
  `ThermalCompare.lean` (`abs_integral_thermProd_sub_le`: (2.3) for any independent laws with
  exponential moments), `BondLaws.lean` (`mom (gaussianReal μ v) (2m) = G(μ,v;m)`, exponential
  moments of Gaussians).
* Step 5 (comparison part) — **done modulo named inputs**: `I5Prime.lean`,
  `latticeW_sub_DE_le`: `|E_W 𝔷 − E_DE 𝔷| ≤ B` for the lattice-white model (`N(0,1)` diagonal,
  bonds `√(j+1) + r/2`) and DE (`χ_{2(j+1)}/√2`), given
  - `ChiFacts L` (χ exponential moments, positivity, `E(χ²_{2j}/2)^m = D_j(m)`): standard, not yet
    formalized;
  - `hF : ∀ K, loopSum diagLaw bondLawDE τ c K loopMajorant ≤ B` — the DE loop estimate, i.e.
    Lemma 4.1 (free-walk estimates) + (4.1); **the remaining analytic core**, `B = poly(u)L^{-1/3}`.
  The pointwise bound `|Πρ − 1| ≤ loopMajorant` (`abs_prod_rhoP_sub_one_le`) is proved.
* Not yet: Lemma 4.1; `ChiFacts`; `E_DE 𝔷 = E_GUE 𝔷` (truncation of `Literature.DumitriuEdelmanGUE`)
  and the composition with EFBL into the form of `TridiagDE.DEWhiteI5`.

## 7. Revision: `hF` is false; the coupling route

**`hF` cannot hold.** Take one loop (`n ≥ 1`, all other loops of length `0`) bouncing `m` times
across the bond `j = L-2` (paper `J = L-1`). Its term in `loopSum diagLaw bondLawDE τ c K` is
`e^{-τc} τ^{2m}/(2m)! · D_J(m) · loopMajorant ≥ e^{-τc} (τ² J)^m/(2m)! · e^{m²/(2J)}` (here `S = m²/J > 1`,
so `loopMajorant = e^{S/2} + 1`). Since `m²/(2J) ≫ log (2m)!` the terms are unbounded in `m`, so
`loopSum … K` → ∞ as `K → ∞` (numerically, `L = 1000`, `t = 0.3`: the log of the term is `+6.9·10⁵`
at `m = 5·10⁴`). The bound `|Πρ - 1| ≤ e^{S/2} + 1` is true pointwise but not summable against the
DE loop measure (whose weights `D_J(m) ~ m^m` already contain the large-`m` growth). The same
divergence kills every observable containing `e^{θS}`, so Lemma 4.1(b) is false as stated (all `K`).
The pointwise route would need polynomial crossing moments `⟨Σ_j m_j³/j²⟩_D` (free-walk crossing
estimates). We replace it by a pathwise coupling, which needs no crossing statistics.

**Coupling.** `Φ` = standard normal CDF, `G_J` = CDF of `Gamma(J,1)` (= law of `χ²_{2J}/2`).
`Q_J := G_J^{-1} ∘ Φ` (quantile coupling), `T_J := √Q_J`; if `r ~ N(0,1)` then `T_J(r) ~ χ_{2J}/√2`.

**Lemma 7.1 (Gamma vs Gauss, Cornish–Fisher with explicit window).** There are `J₀`, `c > 0` such that
for `J ≥ J₀`, `|r| ≤ c√J`:
`G_J(J + √J r + (1+r²)/2) ≥ Φ(r)` and `G_J(J + √J r - (1+r²)/2) ≤ Φ(r)`;
hence `|Q_J(r) - J - √J r| ≤ (1+r²)/2` and `|T_J(r) - √J - r/2| ≤ C(1+r²)/√J`.
(Numerics, `J ∈ [4, 16384]`, `|r| ≤ 1.5√J`: `(Q_J - J - √J r)/(1+r²) ∈ [-0.34, 0.37]`; the chi version
`∈ [-0.17, 0.05]·(1+r²)/√J`. Cornish–Fisher: `Q_J = J + √J r + (r²-1)/3 + O(J^{-1/2})`.)
*Proof sketch.* `Z = (Y-J)/√J` has density `h(s) = √J g_J(J+√J s)` and, with Stirling
`log Γ(J) = (J-½)log J - J + ½log 2π + θ/(12J)`, `x = s/√J`,
`log(h/φ)(s) = Jψ(x) - log(1+x) - θ/(12J)`, `ψ(x) = log(1+x) - x + x²/2 = x³/3 + O(x⁴)`.
For `s₊(r) = r + κ(1+r²)/√J`, `H(r) = P(Z ≤ s₊(r)) - Φ(r)` has
`log(h(s₊)s₊'/φ(r)) = [(⅓-κ)r³ + (κ-1)r]/√J + O((1+r⁴)/J)`, so for `κ ∈ (⅓,1)` `H' > 0` left of a
point `-r* = O(J^{-1/2})` and `H' < 0` right of it: `H` is unimodal on `[-c√J, c√J]` and `H ≥ 0`
follows from `H(±c√J) ≥ 0` (tail comparisons). Same for `s₋`. Then
`√Q - √J - r/2 = [2v - r(√Q-√J)]/(2(√Q+√J))` with `v = Q - J - √J r`.

**Comparison (replaces §4–§5).** Common space: `g ~ N(0,1)^L`, `r ~ N(0,1)^L`;
`G_W = tridiag(g; √J + r/2)`, `G_DE = tridiag(g; T_J(r))` (`J = j+1`), `Δ_j = T_J(r_j) - √J - r_j/2`.
Edge block `E = {x ≥ x₀}` (`x₀ = ⌊L/4⌋`), `G_E = P_E G P_E`. Pathwise:
1. `P_E(G_W - G_DE)P_E = offdiag(Δ)` on `E`, so `±(G_{W,E} - G_{DE,E}) ≤ δ`, `δ = 2 max_{j ≥ x₀} |Δ_j|`
   (quadratic form), and by `trace_exp_le_of_quadForm`:
   `|𝔷(G_{W,E}) - 𝔷(G_{DE,E})| ≤ (e^{2Tδ} - 1) 𝔷(G_{DE,E})`, `T = Σ_a τ_a`.
2. Localization (any symmetric tridiagonal `G`, deterministic): `A = τ(G-c)`, `A_S = τ(P_S G P_S - c)`.
   *Light cone*: if two tridiagonal matrices agree on `[x-k, x+k]²`, then `(A^m)_{xx}` agree for
   `m ≤ k`, so `|(e^A)_{xx} - (e^B)_{xx}| ≤ 2Σ_{m>k} N^m/m!`, `N` = max row-sum norm. With
   `R = [0, x₀+2k+2)`, `μ_R` = Gershgorin bound of `G` on `R`:
   `|Tr e^A - Tr e^{A_E}| ≤ 2L e^{τ(μ_R - c)} + 6L N^{k+1}e^N/(k+1)!`.
   For `x₀ ≍ L/4`, `k ≍ L/8`: `2√(x₀+2k) ≤ 2√(3L/4) = 1.73√L`, so the first term is
   `e^{-0.26 τ√L + τ·(noise)} = e^{-0.26 t L^{2/3} + O(t L^{1/6} M)}`, the second `(C t L^{-1/3})^{L/8}`.
3. Expectations: noise `M = max_x(|g_x| + |β_x| + |β_{x-1}|)` (`β` = bond minus `√J`) has
   `E e^{sM} ≤ L·C e^{Cs²}` (Gaussian; `χ`: `E e^{s|χ_{2J}/√2 - √J|} ≤ 3e^{4s²}`), so the localization
   errors are `≤ L^{O(n)} e^{O(t²L^{1/3})}(e^{-0.26 t L^{2/3}} + (CtL^{-1/3})^{L/8}) ≪ L^{-1/3}`.
   Edge term: `E[(e^{2Tδ}-1)𝔷_DE] ≤ (E(e^{2Tδ}-1)²)^{½}(E𝔷_DE²)^{½}`; `E𝔷_DE² = E_GUE𝔷²` is bounded by the
   GUE moment bound (`EdgeBounds.integral_gueEigDensity_mul_edgeTrace_pow_le`, AM–GM over the loops);
   `δ ≤ 2a + 2Σ_j(|Δ_j| - a)⁺`, `a = C(1 + 4 log L)/√(L/4)` (independent coordinates), so
   `2Ta = O(t log L · L^{-1/3})` and the excess term is `O(L^{-1})`.
**Result:** `|E_W𝔷 - E_DE𝔷| ≤ K(1+u)^A L^{-1/3}`; with `E_DE𝔷 = E_GUE𝔷` and EFBL,
`|E_W𝔷 - m_B(u)| ≤ K(1+u)^A L^{-1/3}`. The same proof covers any Gaussian bonds `m_J + s_J r` with
`|m_J - √J|, |s_J - ½| ≤ K/√J` (e.g. the moment-matched `μ_J + s_J r`).

## 8. Status of the coupling route (2026-11-17; Lean, no sorry, axioms propext/choice/Quot.sound)

**Headline:** `ComposeI5.latticeW_sub_airyMomentB (hO : OlverUniformEdge) (hDE : DumitriuEdelmanGUE)`:
for `β_a > 0`, `∃ K A L₀, ∀ L ≥ L₀`,
`|E_W 𝔷 - airyMomentB β (log₂ L)| ≤ K (1 + log₂ L)^A L^{-1/3}`, with `𝔷 = thermProd (paperTauL β L) (2√L)`
(`τ_a = paperTau(β_a,L) L^{1/6}`), `E_W` over `jointLaw diagLaw bondLawW` (bonds `√(j+1) + r/2`).
`ComposeI5.latticeW_sub_DE (hDE)`: the same bound for `|E_W 𝔷 - E_DE 𝔷|`.

Files (`MellinAveraging/I5Compare/`):
* `ChiFacts` — `chiFacts L : ChiFacts L`; `integral_exp_mul_sq_chiLaw` (`E e^{θb²} = (1-θ)^{-J}`);
  `integral_exp_mul_abs_sub_sqrt_chiLaw_le` (`E e^{s|b-√J|} ≤ 3e^{4s²}`).
* `ChiCouplingLaw` — `map_sq_chiLaw` (`χ²_{2J}/2 ~ Gamma(J,1)`, via mgf uniqueness), `cdf_chiLaw`.
* `ChiCoupling` — quantile coupling `chiQuant`, `map_chiQuant_all`, `abs_chiQuant_sub_le`.
* `GammaGauss*` — `gammaGaussWindow : GammaGaussWindow` (`κ = 4`, `c = 1`, `J₀ = 200`; Stirling,
  monotone-transport comparison on half-lines; in fact valid for all `r`).
* `DEGUELaw`, `DEGUEEig`, `DEGUE` — `map_deToJoint`, `integral_thermProd_pow_DE` (DE thermal moments
  = GUE integrals), `integral_thermProd_sq_DE_le`, `DE_thermProd_sub_airyMomentB` (EFBL for DE).
* `CompareDefs`, `LocalizeDet`, `LocalizeProb`, `Localize` — light-cone localization,
  `deepErr_sq_W`, `deepErr_sq_DE` (`E|𝔷(G) - 𝔷(PGP)|² ≤ L⁻¹` eventually).
* `CouplingMoments` — `edgeDev_moments` (exponential moments of the edge bond deviation).
* `CoupleCompare`, `CoupleIntegral` — pathwise edge comparison, `abs_integral_W_sub_DE_le`.
* `ComposeI5` — the two headline theorems.

`I5Prime.latticeW_sub_DE_le` remains in the tree but its hypothesis `hF` is unsatisfiable (§7); it
is superseded by `ComposeI5.latticeW_sub_DE`.

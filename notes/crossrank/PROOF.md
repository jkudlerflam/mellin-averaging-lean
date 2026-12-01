# Cross-rank stability of the corner (§4.2 rank window)

Targets (after the statement fixes of 0fcae54):

* `TridiagDE.DECrossRank.poly` — new model (eq:cl-abprime, site noise `U` and bond noise `B`):
  `|tp_L(a) - tp_{Lr}(a)| ≤ K (1+u)^A ρ^{1/4} Σ_{j≤d} ((1+Σ|β|) M)^j` for `|a_i| ≤ M`, `0 ≤ M`,
  `tp_N(a) = Re Σ_{j≤d} [z^j] 𝔷_N(a; z)`, `𝔷_N(a; z) = Π_b Tr e^{-τ^N_b (H^N + z 𝒩^N_a)}`,
  `H^N = paperEdgeOp N`, `𝒩^N_a = nearNoiseDE N D a`, `u = log₂ Lr`, `ρ = |L - Lr|/Lr`,
  under `8D ≤ Lr`, `2|L - Lr| ≤ Lr`, `Lr ≥ L₀`.
* `CornerModel.CrossRankStability.poly` — old model (diagonal noise only): the same for
  `sitePoly (refWeights β N D) d a`, which is `tp_N(append a 0)` (bond part zero).

## 0. Why the word-weight form was dropped

`cornerWeights` is a `Classical.choose` of `thermalZ_word_expansion`; its spec (ℓ¹ bound + Taylor
identity) fixes the weights only up to redistribution inside each permutation class of a word.
Both the symmetrized weights and "all weight on the sorted representative" satisfy it, so for
`j ≥ 2` the cross-rank ℓ¹ difference is not determined by the definitions. Only the site
polynomial is canonical, and it is all `hPre_of_corner_at` uses (`CrossRank/HPre.lean`).

## 1. Strategy

`g(z) = 𝔷_L(a; z) - 𝔷_{Lr}(a; z)` is entire. Its Taylor coefficients are the degree-`j` parts of
`tp_L - tp_{Lr}`. With `r = 1/((1+Σ|β|) M)`:

(a) **complex bound** `|𝔷_N(a; z)| ≤ B = e^{384} Π_b Tr e^{-τ_b H^N}` for `|z| ≤ 128 r`;
(b) **real comparison** `|g(x)| ≤ ε = K₁ (1+u)^{A₁} ρ` for real `x ∈ [0, r]`;
(c) **coefficient extraction** (Lemma C): (a)+(b) give `|[z^j] g| ≤ (3 + 30B) √ε / r^j`.

So `|tp_L - tp_{Lr}| ≤ (3+30B) √(K₁(1+u)^{A₁}) ρ^{1/2} Σ_j ((1+Σ|β|)M)^j`, and `ρ^{1/2} ≤ ρ^{1/4}`.
(`M = 0` by continuity in `M`; `L = Lr` is trivial.)

Exponent check: the window has `ρ ≲ L^{-1/3}`; the bound is `poly(u) L^{-1/6}`, far below the
`2^{-64k³}` that `crossErr_tiny` uses (it only needs `ρ^{1/4}`).

## 2. Lemma C (real smallness + complex boundedness ⇒ small coefficients)

`g` entire, `|g| ≤ B` on `|z| ≤ 128r`, `|g(x)| ≤ ε` on `x ∈ [0, r]`, `0 < ε`. Then
`|c_j| ≤ (3 + 30B) √ε / r^j` for all `j`.

Proof. Cauchy: `|c_k| ≤ B (128 r)^{-k}`. Let `n` be the largest integer with `(4e)^{2n} ≤ 1/ε`
(if `ε > 1` use Cauchy directly: `|c_j| ≤ B/r^j ≤ B√ε/r^j`). Let `p = Σ_{k≤n} c_k z^k`. On
`[0, r]`: `|p(x)| ≤ ε + Σ_{k>n} B 128^{-k} ≤ ε + B 128^{-n} =: η`. Lagrange interpolation at the
nodes `x_i = r i/(n+1)`, `i = 0..n`: for `|z| ≤ r`, `|z - x_k| ≤ 2r` and
`Π_{k≠i} |x_i - x_k| = (r/(n+1))^n i!(n-i)!`, so
`|p(z)| ≤ η Σ_i (2(n+1))^n / (i!(n-i)!) = η 4^n (n+1)^n/n! ≤ e (4e)^n η`.
Cauchy on `|z| = r` for `p`: `|c_j| ≤ e(4e)^n η / r^j` (`j ≤ n`). Now `(4e)^n ε ≤ √ε`, and
`(4e)^n 128^{-n} ≤ (4e)^{-n} < 4e √ε` (`128 ≥ (4e)² ≈ 118.2`, `(4e)^{2(n+1)} > 1/ε`). For `j > n`:
`|c_j| ≤ B 128^{-(n+1)}/r^j ≤ B (4e)^{-(n+1)}/r^j < B √ε/r^j`. Total `≤ (e + 4e² B + B)√ε/r^j`.

## 3. Complex bound (a)

`e^{-τ(H + z𝒩)} = e^{-τc₀} e^{τ(K - z𝒩)}`, `K = c₀ - H ≥ 0` entrywise (zero diagonal,
`c₀ = 2N^{1/6}√N`). Entrywise `|τ(K - z𝒩)_{jk}| ≤ τ(K + |z||𝒩|)_{jk}`, so (series domination,
`norm_exp_apply_le`) `|Tr e^{-τ(H+z𝒩)}| ≤ Tr e^{-τ(H - |z||𝒩|)} ≤ e^{3τ|z|M} Tr e^{-τH}`
(`|𝒩|` is tridiagonal with entries `≤ M`, form `≤ 3M`; Courant–Fischer). With `|z| ≤ 128r`,
`τ_b ≤ β_b`: `Σ_b 3τ_b |z| M ≤ 384`.

## 4. Real comparison (b), one temperature

Fix `N ∈ {L, Lr}`, real `x ∈ [0, r]` (so `xM ≤ 1`), `A_N = H^N + x𝒩^N` (real symmetric).
Depth coordinates `dd ↦ site N-1-dd`; cut depth `D' = ⌊Lr/4⌋` (`D + 1 ≤ D' ≤ min(L,Lr)/2`).

### 4.1 Truncation
`P`, `Q` = projectors on depths `< D'` / `≥ D'`; `𝒩` lives inside the `P` block.
* Lower: Gibbs–Peierls with the split `A' = PAP + QAQ`: `Tr e^{-τA'} - Tr e^{-τA} ≤
  τ Tr((PAQ+QAP) e^{-τA'}) = 0` (`e^{-τA'}` is block diagonal). Hence
  `Tr e^{-τA} ≥ Tr_P e^{-τPAP} = Tr e^{-τ G_N}`, `G_N = A.submatrix` on depths `< D'`.
* Upper: `decoupling_le`: `Tr e^{-τA} - Tr e^{-τG_N} ≤ 2τ b_cut (e^{-τA})_{J,J-1} + N e^{-τ D' α}`,
  `α = N^{-1/3}`, `J = N - D'` (the far block has `W ≥ D'α`).
  Entry: `-τA ≤ -τ(1+η)H + τ(x M + η c₀)` entrywise with `η = 2xM/N^{2/3}` (noise bonds have
  `b ≥ N^{2/3}/2`), both Metzler, so `(e^{-τA})_{J,J-1} ≤ e^{5τ}(e^{-τ(1+η)H})_{J,J-1}`, and the
  Combes–Thomas bound of `Decoupling.lean` (threshold depth `⌊D'/2⌋`, `t' = τ(1+η) ≤ 2`) gives
  `(e^{-t'H})_{J,J-1} ≤ 2 e^{10} e^{-τ ⌊D'/2⌋ α/2}`. With `b_cut ≤ N^{2/3} ≤ N`:
  `E_trunc ≤ 5 e^{15} N e^{-τ⌊D'/2⌋α/2} ≤ 10e^{15} Lr² exp(-β_min Lr^{2/3}/(41(1+u)^{2/3}))`,
  which is `≤ 1/Lr ≤ ρ` for `Lr ≥ L₀(β)` (`L ≠ Lr`).

### 4.2 The top blocks of two ranks
On depths `< D'`: `G_N = F_N + xQ`, `Q` the same for both ranks (depth vector), `|ψᵀQψ| ≤ 3M|ψ|²`.
`F_N = c₀^N - tridiag(b^N)`, `b^N_dd = N^{1/6}√(N-1-dd)`, `c₀^N = 2N^{2/3}`. Splitting
(`quadForm_free`): `ψᵀF_Nψ = Σ_dd b^N_dd (ψ_dd - ψ_{dd+1})² + Σ_dd V^N_dd ψ_dd²` (`ψ_{D'} = 0`),
`V^N_dd = c₀^N - b^N_dd - b^N_{dd-1} [dd ≥ 1]`.
With `λ = (Lr/L)^{2/3}`, `a = dd+1 ≤ D'`:
* `λ c₀^L = c₀^{Lr}` exactly;
* `Δ_dd = λ b^L_dd - b^{Lr}_dd = Lr^{2/3}(√(1-a/L) - √(1-a/Lr))`,
  `|Δ_dd| ≤ a Lr^{-1/3} |L-Lr|/L`;
* `λ b^L_dd ≥ Lr^{2/3}/√2` ⇒ `|b^{Lr} - λ b^L| ≤ √2 (D'/Lr)(|L-Lr|/L) λb^L ≤ 2ρ λ b^L`;
* `V^L_dd ≥ L^{-1/3}(2dd+1)/2` (`√L - √(L-k) ≥ k/(2√L)`), `|V^{Lr} - λV^L| ≤ |Δ_dd| + |Δ_{dd-1}|
  ≤ (2dd+1) Lr^{-1/3}|L-Lr|/L = 2ρ · Lr^{2/3}L^{-1}(2dd+1)/2 ≤ 2ρ λ V^L_dd`.
All coefficients are `≥ 0`, so `|ψᵀF_{Lr}ψ - λψᵀF_Lψ| ≤ κ λ ψᵀF_Lψ`, `κ = 2ρ`.

Forms: with `B = τ^L(F_L + xQ)`, `μ = τ^{Lr}λ/τ^L`, `σ± = (1±κ)μ`:
`σ₋B - e ≤ τ^{Lr}(F_{Lr} + xQ) ≤ σ₊B + e`, `e = τ^{Lr}|1 - (1±κ)λ| 3xM ≤ 18ρ`.
`μ = q^{2/3}`, `q = Lr log L/(L log Lr)`, `|μ - 1| ≤ |q - 1| ≤ 6ρ`; `|σ± - 1| ≤ 14ρ ≤ 1/2`
for `ρ ≤ 1/32`.

Scaling lemma (eigenvalues, `B ≥ -c₁`, `c₁ = 3τxM ≤ 3`, `σ ∈ [1/2, 3/2]`):
`|Tr e^{-σB} - Tr e^{-B}| ≤ |σ-1| (2 + c₁e^{2c₁}) Tr e^{-B/4}` (per eigenvalue
`|e^{-σu} - e^{-u}| ≤ |σ-1||u| e^{-u} e^{|σ-1||u|}`).
Courant–Fischer on the sandwich:
`|Tr e^{-τ^{Lr}G_{Lr}} - Tr e^{-τ^L G_L}| ≤ C ρ Tr e^{-τ^L H^L/4}` (top ≤ full for the last step).

### 4.3 Assembly of (b)
`|T^L_b(x) - T^{Lr}_b(x)| ≤ C ρ Θ_b (1+u)^{5/2} + 2ρ`, with `Tr e^{-τH^N/4} ≤ Θ_b(1+log₂N)^{5/2}`
(`free_trace_paperTau` at `β_b/2`, `freeE_poly`; `1 + log₂N ≤ 2(1+u)`). Products over `b`:
`|ΠT^L - ΠT^{Lr}| ≤ n T_max^{n-1} max_b |ΔT_b|` (`abs_prod_fin_sub_le`), `T_max ≤ e³Θ(2(1+u))^{5/2}`.
For `ρ > 1/32`: `|g(x)| ≤ 2B ≤ 64 B ρ`.

## 5. Old model
`nearNoiseDE N D (append a 0) = diagonal (depthEmbed N D a)`, `thermalZ H V t = thermalZM H (diag V) t`,
and `cornerWeights_spec` + `sitePoly_depthEmbed` give
`sitePoly (refWeights β N D) d a = taylorPolyDE β N D d (append a 0)`. `|append a 0| ≤ M`.

## 6. What the paper should add
One sentence in §4.2 after the rank average: the edge operator itself changes across the run
(`|L - L_r| ≲ L^{2/3}`) by a relative `O(L^{-1/3})` of both hopping and potential, so the thermal
traces at real coupling change by `poly(u) L^{-1/3}` (min–max), and the Taylor polynomial in the
noise changes by `poly(u) L^{-1/6}` (real-axis comparison + boundedness at complex coupling),
negligible against `Q^{-m}`.

## 7. Lean (MellinAveraging/CrossRank/)

| file | content |
|---|---|
| `HPre.lean` | `hPre_of_corner_at_poly`, `hPre_of_corner_poly`, `hPre_of_corner_unif_poly` (site-polynomial cross-rank input, same `eLoc + crossErr`) |
| `Interp.lean` | Lemma C `coeff_le_of_real_small` (Lagrange interpolation + Cauchy) |
| `Matrix.lean` | scaling `abs_trace_exp_smul_sub_le`, Metzler monotonicity, `dirichletTrace_le_trace`, `norm_trace_exp_complex_le`, `trace_exp_map_ofReal` |
| `Depth.lean` | depth coordinates: `paperEdgeOp_submatrix`, `nearNoise_submatrix` (rank-independent noise block) |
| `Decouple.lean` | truncation at depth `D'`: `trace_top_le_trace`, `trace_le_trace_top_add` (`truncErr`) |
| `Forms.lean` | `abs_quadForm_depthFree_sub_le` (relative comparison of free forms, `κ = 2ρ`) |
| `Compare.lean` | `abs_trace_top_sub_le` (top blocks of two ranks, `C_cmp ρ`) |
| `Eventually.lean` | `truncErr_le_inv` (`≤ 1/L_r`), temperature bounds |
| `Traces.lean` | complex bound `norm_nearZDE_le`, real values `nearZDE_ofReal`, `abs_trace_corner_sub_le` |
| `Main.lean` | `real_diff_le`, `coeff_diff_le`, `taylorPolyDE_diff_le`, **`deCrossRank`**, **`crossRankStability`** |

Constants: `K = KK n β = 63 √C₁ (6 e^{384} Θ_β)^{2n}`, `A = 5n`, `L₀` from `exists_largeR`
(largeness of `L_r`: `64 ≤ L_r`, `τ_N(β_b) ≤ 1` and the free-trace condition for all `N ≥ L_r/2`,
and `10e^{15}L_r² ≤ exp(β_b L_r^{2/3}/(64(1+log₂L_r)^{2/3}))`).

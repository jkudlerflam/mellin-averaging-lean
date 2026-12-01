# I1′–I3′ for the corner with site and bond noise (`TridiagDE.DECornerInputs`)

Model (`TridiagDE/Model.lean`, eq:cl-abprime). Edge units: `H(v) = H₀ + v N`,
`H₀ = paperEdgeOp L = c₀ − tridiag(0, β)`, `c₀ = 2L^{2/3}`, `β_j = L^{1/6}√(j+1)` (`paperBond`),
`N = tridiag(U, B)` (`noiseMatDE`) with

    U_j = (L/(j+1))^{1/6} V(y_{j+1}),     B_j = ½ (L/(j+1))^{1/6} W(y_{j+1}),

`V = paperVDE C`, `W = paperWDE C` (pruned at `36(C+1)√m` on unit cells). `𝔷_L(v) = Π_a Tr e^{-τ_a H(v)}`
(`cornerZDE`, `τ_a = paperTau β_a L`). Throughout `‖x‖² = Σ x_i²`, `D_b(x) = Σ_j b_j (x_j − x_{j+1})²`
(with `x_L = 0`), `W_i = paperPot L i ≥ 0`, so `xᵀH₀x = D_β(x) + Σ_i W_i x_i²` (`paperEdgeOp_quadForm`).

## 0. Bond–site identity (eq:cl-bondsite), exact

For any `x` (with `x_L = 0`) and any value of `B_{L-1}` (the bond to the outside never enters the matrix):

    xᵀ tridiag(U, B) x = Σ_i ξ_i x_i² − D_B(x),    ξ_i = U_i + B_i + B_{i−1}  (B_{−1} = 0).        (0.1)

(`2B_j x_j x_{j+1} = B_j(x_j² + x_{j+1}²) − B_j(x_j − x_{j+1})²`; the `j = L−1` term is `0 = B x² − B x²`.)
Moreover `ξ = (U + 2B) − ∇h` with `h_i = B_{i−1}` (`h_0 = 0`), `(∇h)_i = h_{i+1} − h_i`, and

    U_i + 2B_i = (L/(i+1))^{1/6} (V + W)(y_{i+1}) = latticePot L f i,    f = (V + W)/√2.          (0.2)

So the bond noise acts on slowly varying states as the site potential `W` (the paper's
`−∂² + x + V + W`), plus two remainders: a gradient `∇h` and the kinetic term `D_B`.

## 1. I1′: complex coupling

**Key inequality.** For real symmetric `A, M` and real `s`, `t ≥ 0`:

    |Tr e^{−t(A + i s M)}| ≤ Tr e^{−tA}.                                                        (1.1)

*Proof (Schur, no Hölder).* Schur triangulation: `A + isM = U T U*`, `U` unitary, `T` upper
triangular. Then `Tr e^{−t(A+isM)} = Σ_k e^{−t T_kk}` (diagonal of the exponential of a triangular
matrix), and `Re T_kk = (U*AU)_kk` because `(U*MU)_kk ∈ ℝ`. Hence
`|Tr e^{−t(A+isM)}| ≤ Σ_k e^{−t (U*AU)_kk} ≤ Σ_k (e^{−tU*AU})_kk = Tr e^{−tA}`; the middle step is
Jensen (`e^{−⟨u,Bu⟩} ≤ ⟨u, e^{−B}u⟩` for unit `u`, Hermitian `B`; spectral decomposition + convexity
of `exp`). Schur: by induction on the dimension, using an eigenvector `w` of the adjoint; `w^⊥` is
invariant. (Equivalently: Lie–Trotter + Hölder `|Tr(PU)^n| ≤ Tr P^n`; the Schur route avoids
Schatten norms, which Mathlib lacks.)

Applied with `A = H₀ + (Re v) N`, `M = N`, `s = Im v`:

    |𝔷_L(v)| ≤ Π_a Tr e^{−τ_a (H₀ + (Re v) N)}.                                                   (1.2)

Unlike `I4.norm_trace_exp_le_modulus` (moduli of the hoppings, which costs
`Im(v)² B_j²/(2β_j)` per bond) this keeps the real coupling exactly.

**Energy bound, real `|σ| ≤ 2`.** By (0.1), (0.2):

    xᵀ(H₀ + σN)x = xᵀH₀x + σ Σ_i (latticePot f)_i x_i² − σ Σ_i (∇h)_i x_i² − σ D_B(x).

(a) *Site part.* `f` is a cell potential (`CellPot f B' M' Λ'`, `B' = (B_V + B_W)/√2 = √2·Bband`,
`M' = (M_V+M_W)/√2`, `Λ' = (Λ_V+Λ_W)/√2`); `latticePot_decomp_cell` (needs `L ≥ 64`,
`120 M' ≤ L^{1/3}`, `6Λ' ≤ L^{1/3}`) gives `latticePot f = Ū + ∇g` with `|Ū_i| ≤ B₁ + W_i/16`,
`g_{j+1}² ≤ β_j (G + min(W_j,W_{j+1})/32)`, `B₁ = 8B' + 3`, `G = 576B'² + 1`, and
`abs_potential_le`: `|Σ(Ū+∇g)_i x_i²| ≤ (B₁ + 4G)‖x‖² + D_β/4 + (3/16)ΣW x²`. Times `|σ| ≤ 2`:
`D_β/2 + (3/8)ΣWx² + 2(B₁+4G)‖x‖²`.

(b) *Gradient part.* Summation by parts (`h_0 = 0`, `x_L = 0`):
`Σ_i (∇h)_i x_i² = Σ_j B_j (x_j² − x_{j+1}²) = Σ_j B_j (x_j − x_{j+1})(x_j + x_{j+1})`.
Near bonds (`4(j+1) ≥ L`): `|B_j| ≤ M_W` (as `(L/(j+1))^{1/6} ≤ 4^{1/6} < 2`), `β_j ≥ L^{2/3}/2`, AM–GM:
`|B_j Δ_j S_j| ≤ (β_j/16)Δ_j² + (4B_j²/β_j) S_j²`, `S_j² ≤ 2(x_j²+x_{j+1}²)`, `4B_j²/β_j ≤ 8M_W²/L^{2/3} ≤ 1`.
Deep bonds: `|B_j| ≤ ½L^{1/6}M_W ≤ min(W_j, W_{j+1})/64` (`W ≥ L^{2/3}` there, `paperPot_deep`), and
`|B_j(x_j² − x_{j+1}²)| ≤ |B_j|(x_j² + x_{j+1}²)`. Total, times 2:
`|2Σ∇h x²| ≤ D_β/8 + ΣWx²/16 + 4·2·2‖x‖²` (each site is an endpoint of ≤ 2 bonds).

(c) *Kinetic part.* `abs_kinetic_le` with `η = 1/16` (near: `|B_j| ≤ M_W ≤ β_j/16`; deep:
`4|B_j| ≤ min W/16`): `|D_B(x)| ≤ (1/16) xᵀH₀x`; times 2: `xᵀH₀x/8`.

Sum: `xᵀ(H₀+σN)x ≥ D_β(1 − ½ − ⅛ − ⅛) + ΣWx²(1 − ⅜ − 1/16 − ⅛) − K‖x‖² ≥ ¼ xᵀH₀x − K‖x‖²`,

    K = 2(8B' + 3) + 8(576B'² + 1) + 32,   B' = √2·36(C+1)√m_max.                               (1.3)

Courant–Fischer (`trace_exp_le_of_quadForm`): `Tr e^{−τ(H₀+σN)} ≤ e^{τK} Tr e^{−τH₀/4}`, so with (1.2)

    |𝔷_L(v)| ≤ Π_a e^{τ_a K} Tr e^{−(τ_a/4) H₀}   (|v| ≤ 2).                                          (1.4)

Polynomial form: `τ_a K ≤ β_a κ'(C)` (as `paperTau_mul_cornerK_le`: `τ·m_max = O(β)` since
`m_max ≤ (log₂L)^{1/3}/8`, `τ = β(2/log₂L)^{2/3}`), and `Tr e^{−(τ_a/4)H₀} = Tr e^{−(paperTau(β_a/2)/2)H₀}
≤ 4E₀√E₀ + 2 ≤ 6(1+4/β_a)^{3/2}(1+log₂L)^{5/2}` (`free_trace_paperTau`, `freeE_poly` at `β_a/2`).
Largeness: `120 M' ≤ L^{1/3}`, `6Λ' ≤ L^{1/3}` for `L ≥ 2^{512}` exactly as `Mmax_le`, `Λmax_le`
(the Fejér weights are `≤` the old ones; the bond window `(4Q, 4eQ]` has `≤ 12·2^{(8m)²}` primes).

## 2. I2′: words in site and bond letters

Write `N(a) = Σ_l a_l P_l` with entrywise nonnegative letters: `P_l = E_{jj}` (site) or
`F_j = E_{j,j+1} + E_{j+1,j}` (bond). With `X = τ(c − H₀) ≥ 0` entrywise (`c ≥ max diag`):

    Tr e^{−τ(H₀ − z N(a))} = e^{−τc} Σ_k z^k Σ_{x : Fin k → Λ} c_k(x) Π_r a_{x_r},
    c_k(x) = τ^k Σ_n (1/n!) Tr W_{n,k}(X; P_{x_0}, …, P_{x_{k−1}}) ≥ 0,

(`W_{n,k}` = sum of words with `n − k` letters `X` and the `k` letters in order), the same proof as
`WordExpansion` with `siteProj` replaced by `P_l`. Products over `a` (Leibniz) keep the weights
nonnegative. Hence for `Z_a(z) := Π_a Tr e^{−τ_a(H₀ + zN(a))}`:

    taylorCoeff Z_a k = (−1)^k Σ_x w_k(x) Π_r a_{x_r},   w_k(x) ≥ 0.                               (2.1)

**ℓ¹ weight = generating function.** `Σ_x |w_k(x)| = Σ_x w_k(x) = [z^k] G(z)`,
`G(z) = Π_a Tr e^{−τ_a(H₀ − z S)}`, `S = Σ_l P_l` (put `a ≡ 1`). `G` has nonnegative coefficients, so
for every `R > 0`, `[z^k]G ≤ G(R)/R^k`, and `S ≤ 3` (`xᵀSx ≤ Σx_i² + 2Σ|x_jx_{j+1}| ≤ 3‖x‖²`) gives
`G(R) ≤ e^{3RT'} F₀`, `T' = Σ_a τ_a`, `F₀ = Π_a Tr e^{−τ_aH₀}`. At `R = k/(3T')`:

    Σ_x |w_k(x)| ≤ (3eT'/k)^k F₀ ≤ (3T)^k/k! · F₀     if e·T' ≤ T,                                 (2.2)

using `k! ≤ k^k`. With `T = Σβ_a`, `T'/T = (2/log₂L)^{2/3} ≤ 1/e` for `log₂L ≥ 9`; and
`F₀ ≤ traceBound β L` (as `sum_abs_refWeights_le`). This is the `weights` field with letters
`Fin (D+D)` (depth slots: sites `L−1−dd`, bonds `(L−2−dd, L−1−dd)`), `taylorPolyDE = sitePoly w`.

## 3. I3′: localization at the corner depth

Letters of the full corner: all sites and bonds; far letters: sites of depth `≥ D` and bonds
`(j, j+1)` with `j ≤ L−2−D`; near letters are those of `nearNoiseDE L D`. If `a, a'` agree on near
letters and `|a|, |a'| ≤ M`, (2.1) gives `|𝔷_k(a) − 𝔷_k(a')| ≤ 2M^k far_k`, `far_k = Σ_{x far} w_k(x)`, and

    Σ_k far_k R^k = G(R) − G_near(R),   G_near(z) = Π_a Tr e^{−τ_a(H₀ − z S_near)}               (3.1)

(near-only words are the words of `S_near`). Hence for any `R > 0`

    ‖Σ_{k≤d} (𝔷_k(a) − 𝔷_k(a'))‖ ≤ 2 (1 + M/R)^d (G(R) − G_near(R)).                             (3.2)

**Far trace.** `Π T_a − Π T_a^near ≤ Σ_a (T_a − T_a^near) Π_{b≠a} T_b` (`T ≥ T^near ≥ 0`), and
Gibbs–Peierls (`trace_exp_sub_le`): `T_a − T_a^near ≤ τ_a R Tr(S_far e^{−τ_a(H₀ − RS)})`. `S_far ≤ 3Q`
(quadratic forms), `Q` = projector on the sites of depth `≥ D` (all far letters live there), and
`e^{−τH}` is PSD, so `Tr(S_far e^{−τH}) ≤ 3 Tr(Q e^{−τH})`. Positivity: for Metzler `H`,
`Tr(Q e^{−τH}) ≤ Tr e^{−τH} − Tr_{near} e^{−τ PHP}` (paths staying near are paths). Entrywise,
`−(H₀ − RS) ≤ −H'_R`, `H'_R = (c₀ − R) − tridiag(0, β + R)` (`S ≤ 1 + adjacency`), and exp is
entrywise monotone on Metzler generators, so

    T_a − T_a^near ≤ 3 τ_a R e^{τ_a R} Dec_{τ_a}(c₀ − tridiag(0, β + R); cut L − D).            (3.3)

**Decoupling with shifted bonds** (`β' = β + r`, `0 ≤ r ≤ 1`): the proof of `paper_decoupling_le`
goes through: confining potential `W' ≥ W − 2r`, conjugation cost
`ρ' = (L^{2/3}+r)(e^α+e^{−α}−2) + (L^{1/6}+r)(e^α−1) ≤ 5 + 5r ≤ 10` at `α = L^{−1/3}`, flux coefficient
`2tβ'_{J−1} ≤ 2t(L^{2/3}+1)`. With `X = (L−J)α`, `X₁ = (L−J₁)α ≥ 2`:

    Dec ≤ L e^{−t(X−2)} + 2t(L^{2/3}+1)(e^{−t(X₁−12)} e^{−α} + X₁ t e^{10t} e^{−α(2(J₁−J)+1)}).   (3.4)

**Numbers.** `R = 1`, `M = L^{1/6} M_max ≤ √L` bounds `|U|, |B|`, `τ_a ≤ 1`, `T_b(1) ≤ e^{3}L`,
cut `J = L − D`, threshold `J₁ = L − D/2` (`D = cornerDepth β L_r = 2D'`, `X = D'·2α ≥ 2κ(1+u)³`):
(3.2)–(3.4) give an error `≤ C₀ n L^{n+1} (1+√L)^k e^{−τ_min X/2}·…`, which is `≤ 2^{−k}` by the same
depth computation as `eLoc_cornerDepth_le` (`depth_condition`), since `κ_β` was chosen with slack
(`(1+√L)^k` vs `(1+√LΣβ)^k`, `log 2 < 1`).

## 4. Lean map (MellinAveraging/BondNoise/)

| file | content |
|---|---|
| `HermDomination` | Schur triangulation; (1.1) `norm_trace_exp_add_I_le`; (1.2) `norm_thermalZM_le` |
| `Energy` | (0.1) `quadForm_tridiag_bond`; §1 energy bound `energy_bond`, `trace_exp_bond_le` (`bondK`) |
| `Bands` | `MbandDE`, `MmaxDE`, `ΛmaxDE`, `VWcut = (V+W)/√2` cut at `Y`, `cellPot_VWcut`, (0.2) `siteCoup_add_bondCoup`, `MmaxDE_le`, `ΛmaxDE_le` (`1000·M ≤ L^{1/6}` for `L ≥ 2^{512}`) |
| `CornerBound` | (1.4) `norm_cornerZDE_le`, polynomial form `norm_cornerZDE_le_poly`, **`cornerZDE_bound`** |
| `LetterWords` | §2 words in arbitrary nonnegative letters: `thermalZM_letter_expansion` |
| `Weights` | `letter_series` (2.1) + real series; `depthLetter`, `nearNoiseDE_eq_sum`; (2.2) **`nearZDE_weights`** |
| `ShiftDecoupling` | (3.4) `bondChain_decoupling_le` (general bonds, potential `≥ -m`), `shift_decoupling_airy` |
| `Localize` | full-depth letters `noiseMatDE_eq_near`, `maskD`, `nearNoiseDE_maskD`; (3.2) `taylor_sub_mask_le`; (3.3) `far_trace_le` |
| `LocalizeCorner` | `shift_dec_le` (`Dec ≤ 10⁷L²e^{-τX₁}`), **`cornerZDE_localize`** |
| `Inputs` | **`deCornerInputs (hβ : ∀ a, 0 < β a) (hC : -1 ≤ C) : DECornerInputs β C`** |

Deviations from §3 as first written: the far trace is bounded without Gibbs–Peierls — with all
letters on, `H₀ − S = shiftEdgeOp L 1 − 1` exactly, the near product dominates the Dirichlet
trace of the cut (`dirichletTrace_le_trace` applied to `H₀ − S_near`, whose near block equals that
of `H₀ − S`), and `B_a ≤ A_a` is Metzler monotonicity. The shifted potential is `≥ −2`, so the
general decoupling assumes `W ≥ −m` (plateau rate `c₀ + ρ + m`); `ρ' ≤ 8`.

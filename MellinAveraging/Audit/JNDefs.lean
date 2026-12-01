import MellinAveraging.Literature.RandomMatrix

/-!
# Johansson–Nordenstam, *Eigenvalues of GUE minors*: the published statements, verbatim

Sources:
* [JN06] K. Johansson, E. Nordenstam, *Eigenvalues of GUE minors*, Electron. J. Probab. 11 (2006),
  paper no. 50, 1342–1371 — Theorem 1.3, eqs. (5.6), (5.7), §§2, 3.8;
* [JN07] K. Johansson, E. Nordenstam, *Erratum to "Eigenvalues of GUE minors"*, Electron. J.
  Probab. 12 (2007), paper no. 37, 1048–1051 — Definition 1.1 (replaces [JN06] Definition 1.2)
  and Lemma 1.2 (replaces [JN06] Lemma 5.6, which was wrong: terms were missing);
* arXiv:math/0606760v2 (17 Feb 2010), [JN06] with the erratum incorporated: its Definition 1.2 is
  [JN07] Definition 1.1 and its Lemma 5.6 is [JN07] Lemma 1.2 (identical as printed; checked on
  the rendered pages). We quote the v2 numbering below.

[JN07] states in its introduction that "the expressions given in (5.6) and (5.7) are correct"
for the GUE minor kernel, while Definition 1.2 had to be modified for `r > s`.

This file only *states* things (definitions and `def … : Prop`); the reductions to the project's
`Literature.JohanssonNordenstamGUEMinors` are in `Audit/JohanssonNordenstam.lean`.

## Objects, in JN's normalization

* `jnPhysHermite n` — the physicists' Hermite polynomial `H_n` ("as defined in for example [KS98]",
  JN §6): `H_0 = 1`, `H_1 = 2x`, `H_{n+2} = 2x H_{n+1} − 2(n+1) H_n`.
* `jnHermite k` — JN's `h_k(x) = 2^{-k/2} (k!)^{-1/2} π^{-1/4} H_k(x)` (v2 Definition 1.2),
  orthonormal for `e^{-x²}`, with `h_k ≡ 0` for `k < 0` (integer index).
* `jnHeaviside` — eq. (1.1), `H(t) = 1` for `t ≥ 0`, `0` for `t < 0`.
* `jnPhiAsPrinted`, `jnKernelAsPrinted` — `φ(r,ξ;s,η)` and `K^{GUE}(r,ξ;s,η)` of v2
  Definition 1.2 = [JN07] Definition 1.1, exactly as printed.
* `jnPhi`, `jnKernel` — the same with the second line of `φ` corrected so that it agrees with
  v2 Lemma 5.6 = [JN07] Lemma 1.2 (eq. (5.8) = [JN07] eq. (8)); see **Misprint** below.
* `jnSum56`, `jnSum57Partial`, `jnKernelSeries` — the kernel in the form (5.6) (`r ≤ s`, a finite
  sum) / (5.7) (`r > s`, the limit of the partial sums of the series; for `r = s + 1` it converges
  only conditionally, so it is a `limUnder`, not a `tsum`). This is the form [JN07] certifies as
  correct; it needs no misprint correction.
* `jnGUEMatrix` — JN's GUE (§3.8: eigenvalue density `∝ ∏_{i<j}(λ_i−λ_j)² ∏ exp(−λ_i²)`, i.e.
  matrix density `∝ e^{−tr H²}`: `H_ii ~ N(0,1/2)`, `Re H_ij, Im H_ij ~ N(0,1/4)`), realized on the
  project's Gaussian coordinates. It equals `(√2)⁻¹ • gueMatrix w` (proved in the main file).

## Statements

* `JNTheorem13With K` — [JN06] Theorem 1.3 ("The GUE minor process is determinantal with kernel
  `K^{GUE}`"), specialized to the correlation functions of `k` points at level `r` and `l` points
  at level `s > r` (§2: `ρ_n(x_1,…,x_n) = det[K(x_i; x_j)]` with respect to counting × Lebesgue
  measure on `ℕ × ℝ`; the `n = k + l` points are listed level-`r` first). Stated for every
  bounded measurable test function `F` on `ℝ^k × ℝ^l`, for the minors `H_r ⊂ H_s` of an `M × M`
  JN-GUE matrix (`s ≤ M`; JN take an infinite matrix and prove the statement "for each `M`").
  Points of the process are counted with multiplicity through eigenvalue indices; "distinct
  points" is automatic across the two levels and is injectivity of the index maps within a
  level. Bounded `F` without support restriction is the usual factorial-moment form (the number
  of points is at most `M` per level, so both sides are absolutely convergent).
* `JNTheorem13Series := JNTheorem13With jnKernelSeries` — Theorem 1.3 with the kernel in the
  form (5.6)/(5.7) that [JN07] states is correct. **Preferred cited form**: no misprint
  correction and no Lemma 5.6 needed.
* `JNTheorem13 := JNTheorem13With jnKernel` (v2 Definition 1.2 = [JN07] Definition 1.1 with the
  misprint corrected), used together with `JNLemma56`;
  `JNTheorem13AsPrinted := JNTheorem13With jnKernelAsPrinted` (verbatim; numerically **false**,
  see below — recorded, never used).
* `JNLemma56` — v2 Lemma 5.6 = [JN07] Lemma 1.2, eq. (5.8) = [JN07] eq. (8), verbatim: for
  `k ≥ 1` and `x ≠ y` the partial sums of the right side converge to the left side.

## Misprint in v2 Definition 1.2 = [JN07] Definition 1.1

The second line of `φ(r,ξ;s,η)` (for `r > s`) is printed (in both [JN07] and v2) as
`−(½ e^{(η²−ξ²)/2}/π^{1/4}) ∑_{j=−r}^{−(s+1)} h_{r+j}(ξ) √(2^{−s−j}) / √((r+j)!(−s−j−1)!) ∫_η^∞ …`.
The corrected Lemma 5.6 / [JN07] Lemma 1.2 (whose proof, [JN07] eq. (9) = [JN06] (6.4), we
re-derived) and the equality of Definition 1.2 with (5.6)/(5.7) require instead
`−(e^{(η²−ξ²)/2}/π^{1/4}) ∑_{j} h_{r+j}(ξ) √(2^{−s−j}) / (√((r+j)!) (−s−j−1)!) ∫_η^∞ …`,
i.e. no factor `½` and `(−s−j−1)!` outside the square root. Numerically (scratch scripts, double
precision): for `(r,s) = (2,1)` the exact two-level correlation function of the 2×2 JN-GUE,
`ρ(ξ;η) = (2/π)∫ …` from the Gelfand–Tsetlin (Baryshnikov) density, agrees with the corrected
kernel to 6 digits and disagrees with the printed one by 17–77%; for `r − s = 2, 3` the printed
`K(r,ξ;s,η)` differs from the series (5.7) by factors up to ~70 (sometimes with the opposite
sign), while the corrected one agrees with it. Lemma 5.6 itself, as printed, checks numerically
(`k = 1,…,4`, partial sums to `N = 8000`). So `JNTheorem13AsPrinted` is false.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace MellinAveraging.Audit

open MellinAveraging.Literature

/-! ## JN's Hermite polynomials and functions -/

/-- Physicists' Hermite polynomial `H_n(x)` (Koekoek–Swarttouw [KS98] §1.13, the convention JN
cite in §6), by its three-term recurrence `H_{n+2} = 2x H_{n+1} − 2(n+1) H_n`, `H_0 = 1`,
`H_1 = 2x`. -/
def jnPhysHermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * jnPhysHermite (n + 1) x - 2 * ((n : ℝ) + 1) * jnPhysHermite n x

/-- JN's normalized Hermite polynomials (Definition 1.2):
`h_k(x) = 2^{-k/2} (k!)^{-1/2} π^{-1/4} H_k(x)`, so that `∫ h_i h_j e^{-x²} dx = δ_ij`, and
`h_k ≡ 0` when `k < 0`. -/
def jnHermite (k : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ k then
    (2 : ℝ) ^ (-(k : ℝ) / 2) * (k.toNat.factorial : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.pi ^ (-(1 / 4 : ℝ)) * jnPhysHermite k.toNat x
  else 0

/-- JN eq. (1.1): the Heaviside function, `H(t) = 1` for `t ≥ 0` and `0` for `t < 0`. -/
def jnHeaviside (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0

/-! ## Definition 1.2: the GUE minor kernel -/

/-- `φ(r,ξ;s,η)` **exactly as printed** in Definition 1.2 (arXiv v2) = Erratum Definition 1.1:
`0` for `r ≤ s`, and for
`r > s`
`(ξ−η)^{r−s−1} √(2^{r−s}) / (r−s−1)! · e^{½(η²−ξ²)} H(ξ−η)
  − (½ e^{(η²−ξ²)/2} / π^{1/4}) ∑_{j=−r}^{−(s+1)} h_{r+j}(ξ) √(2^{−s−j}) / √((r+j)!(−s−j−1)!)
      · ∫_η^∞ (t−η)^{−s−j−1} e^{−t²} dt`.
This contains a misprint (see the module docstring); it is recorded only for the audit trail. -/
def jnPhiAsPrinted (r : ℕ) (ξ : ℝ) (s : ℕ) (η : ℝ) : ℝ :=
  if r ≤ s then 0
  else
    (ξ - η) ^ (r - s - 1) * √((2 : ℝ) ^ (r - s)) / ((r - s - 1).factorial : ℝ) *
        Real.exp (1 / 2 * (η ^ 2 - ξ ^ 2)) * jnHeaviside (ξ - η) -
      1 / 2 * Real.exp ((η ^ 2 - ξ ^ 2) / 2) / Real.pi ^ (1 / 4 : ℝ) *
        ∑ j ∈ Finset.Icc (-(r : ℤ)) (-((s : ℤ) + 1)),
          jnHermite ((r : ℤ) + j) ξ * √((2 : ℝ) ^ (-(s : ℤ) - j)) /
              √((((r : ℤ) + j).toNat.factorial : ℝ) * ((-(s : ℤ) - j - 1).toNat.factorial : ℝ)) *
            ∫ t in Set.Ioi η, (t - η) ^ (-(s : ℤ) - j - 1).toNat * Real.exp (-t ^ 2)

/-- `φ(r,ξ;s,η)` of Definition 1.2 **with the misprint corrected** as dictated by JN's Lemma 5.6:
`0` for `r ≤ s`, and for `r > s`
`(ξ−η)^{r−s−1} √(2^{r−s}) / (r−s−1)! · e^{½(η²−ξ²)} H(ξ−η)
  − (e^{(η²−ξ²)/2} / π^{1/4}) ∑_{j=−r}^{−(s+1)} h_{r+j}(ξ) √(2^{−s−j}) / (√((r+j)!) (−s−j−1)!)
      · ∫_η^∞ (t−η)^{−s−j−1} e^{−t²} dt`.
(The only changes: no factor `½`, and `(−s−j−1)!` outside the square root.) With `n = r + j`,
`k = r − s` this is `e^{(η²−ξ²)/2}` times [left side of (5.8) − finite sum of (5.8)] at
`(x, y) = (ξ, η)`. -/
def jnPhi (r : ℕ) (ξ : ℝ) (s : ℕ) (η : ℝ) : ℝ :=
  if r ≤ s then 0
  else
    (ξ - η) ^ (r - s - 1) * √((2 : ℝ) ^ (r - s)) / ((r - s - 1).factorial : ℝ) *
        Real.exp (1 / 2 * (η ^ 2 - ξ ^ 2)) * jnHeaviside (ξ - η) -
      Real.exp ((η ^ 2 - ξ ^ 2) / 2) / Real.pi ^ (1 / 4 : ℝ) *
        ∑ j ∈ Finset.Icc (-(r : ℤ)) (-((s : ℤ) + 1)),
          jnHermite ((r : ℤ) + j) ξ * √((2 : ℝ) ^ (-(s : ℤ) - j)) /
              (√((((r : ℤ) + j).toNat.factorial : ℝ)) * ((-(s : ℤ) - j - 1).toNat.factorial : ℝ)) *
            ∫ t in Set.Ioi η, (t - η) ^ (-(s : ℤ) - j - 1).toNat * Real.exp (-t ^ 2)

/-- Definition 1.2 with a given `φ`:
`K(r,ξ;s,η) = −φ(r,ξ;s,η) + ∑_{j=−∞}^{−1} √((s+j)!/(r+j)!) h_{r+j}(ξ) h_{s+j}(η) e^{−(ξ²+η²)/2}`.
The sum runs over `j = −m − 1`, `m ∈ ℕ`; since `h_k ≡ 0` for `k < 0` only finitely many terms are
nonzero, and the factorials are only ever evaluated at nonnegative arguments on those terms
(`Int.toNat` elsewhere is irrelevant). -/
def jnKernelWith (φ : ℕ → ℝ → ℕ → ℝ → ℝ) (r : ℕ) (ξ : ℝ) (s : ℕ) (η : ℝ) : ℝ :=
  -φ r ξ s η +
    ∑' m : ℕ,
      √((((s : ℤ) + (-(m : ℤ) - 1)).toNat.factorial : ℝ) /
          (((r : ℤ) + (-(m : ℤ) - 1)).toNat.factorial : ℝ)) *
        jnHermite ((r : ℤ) + (-(m : ℤ) - 1)) ξ * jnHermite ((s : ℤ) + (-(m : ℤ) - 1)) η *
          Real.exp (-(ξ ^ 2 + η ^ 2) / 2)

/-- The GUE minor kernel `K^{GUE}` of Definition 1.2, misprint in `φ` corrected (`jnPhi`). -/
def jnKernel : ℕ → ℝ → ℕ → ℝ → ℝ := jnKernelWith jnPhi

/-- The GUE minor kernel `K^{GUE}` of Definition 1.2 exactly as printed (`jnPhiAsPrinted`). -/
def jnKernelAsPrinted : ℕ → ℝ → ℕ → ℝ → ℝ := jnKernelWith jnPhiAsPrinted

/-- The `k + l` points of `ℕ × ℝ`: `(r, ξ_a)` for `a < k`, then `(s, η_b)` for `b < l`. -/
def jnPoints (r s : ℕ) {k l : ℕ} (ξ : Fin k → ℝ) (η : Fin l → ℝ) : Fin k ⊕ Fin l → ℕ × ℝ :=
  Sum.elim (fun a => (r, ξ a)) (fun b => (s, η b))

/-- The correlation matrix `[K(x_i; x_j)]_{i,j}` of §2 at the points `jnPoints r s ξ η`. -/
def jnCorrelationMatrix (K : ℕ → ℝ → ℕ → ℝ → ℝ) (r s : ℕ) {k l : ℕ} (ξ : Fin k → ℝ)
    (η : Fin l → ℝ) : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ :=
  Matrix.of fun i j =>
    K (jnPoints r s ξ η i).1 (jnPoints r s ξ η i).2 (jnPoints r s ξ η j).1 (jnPoints r s ξ η j).2

/-! ## JN's GUE -/

/-- JN's GUE matrix (§3.8: eigenvalue density `∝ ∏_{i<j}(λ_i − λ_j)² ∏_i exp(−λ_i²)`, i.e. matrix
density `∝ e^{−tr H²}`) built from i.i.d. standard Gaussian coordinates: `H_ii = w(i,i,0)/√2`,
`H_ij = (w(i,j,0) + i w(i,j,1))/2` for `i < j`, `H_ji = conj H_ij`. Its upper-left `r × r` corner
`corner r _ (jnGUEMatrix w)` is JN's main minor `H_r`. -/
def jnGUEMatrix {N : ℕ} (w : GUECoord N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    if i = j then ((w (i, i, 0) / √2 : ℝ) : ℂ)
    else if i < j then (((w (i, j, 0) : ℝ) : ℂ) + ((w (i, j, 1) : ℝ) : ℂ) * Complex.I) / 2
    else (((w (j, i, 0) : ℝ) : ℂ) - ((w (j, i, 1) : ℝ) : ℂ) * Complex.I) / 2

/-! ## Theorem 1.3 and Lemma 5.6 -/

/-- **Johansson–Nordenstam, Theorem 1.3**, two-level correlation functions, with kernel `K`:
for the minors `H_r ⊂ H_s` (`1 ≤ r < s ≤ M`) of the `M × M` JN-GUE matrix, any measurable
eigenvalue maps `μ` (of `H_r`) and `ν` (of `H_s`), and every bounded measurable `F` on
`ℝ^k × ℝ^l`,
`E ∑_{ι : Fin k ↪ Fin r} ∑_{κ : Fin l ↪ Fin s} F(μ_ι, ν_κ)
   = ∫ F(ξ, η) det[K(x_i; x_j)]_{i,j ≤ k+l} dξ dη`,
with `x = ((r,ξ_1),…,(r,ξ_k),(s,η_1),…,(s,η_l))`. -/
def JNTheorem13With (K : ℕ → ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (M r s : ℕ) (_hr : 1 ≤ r) (hrs : r < s) (hsM : s ≤ M) (k l : ℕ)
    (F : (Fin k → ℝ) × (Fin l → ℝ) → ℝ), Measurable F → IsBoundedFun F →
    ∀ (μ : GUECoord M → (Fin r → ℝ)) (ν : GUECoord M → (Fin s → ℝ)),
      Measurable μ → Measurable ν →
      (∀ w, IsEigenvalueVector (corner r (by omega) (jnGUEMatrix w)) (μ w)) →
      (∀ w, IsEigenvalueVector (corner s hsM (jnGUEMatrix w)) (ν w)) →
      ∫ w, (∑ ι : Fin k ↪ Fin r, ∑ κ : Fin l ↪ Fin s,
          F (fun a => μ w (ι a), fun b => ν w (κ b))) ∂(gaussCoordLaw M) =
        ∫ q : (Fin k → ℝ) × (Fin l → ℝ), F q * (jnCorrelationMatrix K r s q.1 q.2).det

/-- **Johansson–Nordenstam, Theorem 1.3** (EJP 11 (2006) no. 50; "The GUE minor process is
determinantal with kernel `K^{GUE}`"), two-level form, with the kernel of v2 Definition 1.2 =
Erratum (EJP 12 (2007) no. 37) Definition 1.1, its misprint corrected (`jnKernel`). Used together
with `JNLemma56`; `JNTheorem13Series` is the preferred form. -/
def JNTheorem13 : Prop := JNTheorem13With jnKernel

/-- Theorem 1.3 with Definition 1.2 **exactly as printed**. Numerically false (see the module
docstring); recorded for the audit trail only, not used. -/
def JNTheorem13AsPrinted : Prop := JNTheorem13With jnKernelAsPrinted

/-! ## The kernel in the form (5.6)/(5.7) -/

/-- JN eq. (5.6) (the kernel for `s ≥ r`):
`∑_{j=−∞}^{−1} √((s+j)!/(r+j)!) h_{r+j}(ξ) h_{s+j}(η) e^{−(ξ²+η²)/2}`, summed over `j = −m − 1`,
`m ∈ ℕ` (only finitely many nonzero terms since `h_k ≡ 0` for `k < 0`). It is also the `j`-sum of
Definition 1.2 (`jnKernelWith φ = −φ + jnSum56`, by `rfl`). -/
def jnSum56 (r : ℕ) (ξ : ℝ) (s : ℕ) (η : ℝ) : ℝ :=
  ∑' m : ℕ,
    √((((s : ℤ) + (-(m : ℤ) - 1)).toNat.factorial : ℝ) /
        (((r : ℤ) + (-(m : ℤ) - 1)).toNat.factorial : ℝ)) *
      jnHermite ((r : ℤ) + (-(m : ℤ) - 1)) ξ * jnHermite ((s : ℤ) + (-(m : ℤ) - 1)) η *
        Real.exp (-(ξ ^ 2 + η ^ 2) / 2)

/-- Partial sums `∑_{j=0}^{N−1} √((s+j)!/(r+j)!) h_{r+j}(ξ) h_{s+j}(η) e^{−(ξ²+η²)/2}` of the
series in JN eq. (5.7). -/
def jnSum57Partial (r : ℕ) (ξ : ℝ) (s : ℕ) (η : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, √(((s + j).factorial : ℝ) / ((r + j).factorial : ℝ)) *
    jnHermite ((r + j : ℕ) : ℤ) ξ * jnHermite ((s + j : ℕ) : ℤ) η *
      Real.exp (-(ξ ^ 2 + η ^ 2) / 2)

/-- The GUE minor kernel in the form [JN06] (5.6)/(5.7), which [JN07] (introduction) states are
the correct expressions of `K^{GUE}`: (5.6) for `r ≤ s`, and for `r > s`
`K(r,ξ;s,η) = −∑_{j=0}^{∞} √((s+j)!/(r+j)!) h_{r+j}(ξ) h_{s+j}(η) e^{−(ξ²+η²)/2}`, the series
taken as the limit of its partial sums (`limUnder`; it converges absolutely for `r ≥ s + 2` and
only conditionally, for `ξ ≠ η`, when `r = s + 1`). -/
def jnKernelSeries (r : ℕ) (ξ : ℝ) (s : ℕ) (η : ℝ) : ℝ :=
  if r ≤ s then jnSum56 r ξ s η else -limUnder atTop (jnSum57Partial r ξ s η)

/-- **Johansson–Nordenstam, Theorem 1.3** (EJP 11 (2006) no. 50), two-level form, with the kernel
in the form (5.6)/(5.7) (`jnKernelSeries`), which the Erratum (EJP 12 (2007) no. 37, introduction)
states are the correct expressions of `K^{GUE}`. Preferred cited form: needs neither the
misprint correction of Definition 1.2 nor Lemma 5.6. -/
def JNTheorem13Series : Prop := JNTheorem13With jnKernelSeries

/-- **Johansson–Nordenstam, Lemma 5.6** of arXiv v2 = **Lemma 1.2 of the Erratum** (EJP 12 (2007)
no. 37; the original EJP Lemma 5.6 was wrong), eq. (5.8) = Erratum eq. (8), verbatim: for `k ≥ 1`
and `x ≠ y`,
`√(2^k)/(k−1)! (x−y)^{k−1} H(x−y)
   = ∑_{n=k}^∞ √((n−k)!/n!) h_{n−k}(y) h_n(x) e^{−y²}
     + (1/π^{1/4}) ∑_{n=0}^{k−1} h_n(x) √(2^{k−n}) / (√(n!) (k−1−n)!) ∫_y^∞ (t−y)^{k−1−n} e^{−t²} dt`,
the series converging pointwise (as the limit of its partial sums `∑_{n=k}^{N}`). -/
def JNLemma56 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x y : ℝ, x ≠ y →
    Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Icc k N, √(((n - k).factorial : ℝ) / (n.factorial : ℝ)) *
            jnHermite ((n - k : ℕ) : ℤ) y * jnHermite (n : ℤ) x * Real.exp (-y ^ 2)) +
          1 / Real.pi ^ (1 / 4 : ℝ) *
            ∑ n ∈ Finset.range k,
              jnHermite (n : ℤ) x * √((2 : ℝ) ^ (k - n)) /
                  (√(n.factorial : ℝ) * ((k - 1 - n).factorial : ℝ)) *
                ∫ t in Set.Ioi y, (t - y) ^ (k - 1 - n) * Real.exp (-t ^ 2))
      atTop
      (𝓝 (√((2 : ℝ) ^ k) / ((k - 1).factorial : ℝ) * (x - y) ^ (k - 1) * jnHeaviside (x - y)))

end MellinAveraging.Audit

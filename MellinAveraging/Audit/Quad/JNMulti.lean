import MellinAveraging.Audit.JohanssonNordenstam

/-!
# Johansson–Nordenstam, Theorem 1.3, for any finite number of points and levels (verbatim)

Sources (checked against the text of arXiv:math/0606760v2 and the abstract of the Erratum):
* [JN06] K. Johansson, E. Nordenstam, *Eigenvalues of GUE minors*, Electron. J. Probab. 11 (2006),
  paper no. 50, 1342–1371; arXiv:math/0606760v2 (17 Feb 2010), the published text with the
  errors listed in the Erratum corrected (as stated on its first page);
* [JN07] K. Johansson, E. Nordenstam, *Erratum to "Eigenvalues of GUE minors"*, Electron. J.
  Probab. 12 (2007), paper no. 37, 1048–1051, DOI 10.1214/EJP.v12-816. Its abstract: "The
  expressions given in (5.6) and (5.7) are correct"; only Definition 1.2 has to be modified, in
  the case `r > s`.

## The statement

[JN06] §1.1 (paraphrased): the GUE minor process is the point process on `Λ = ℕ × ℝ` with a
point at `(n, μ)` for each eigenvalue `μ` of the `n`-th main minor `H_n = (h_rs)_{1≤r,s≤n}` of an
infinite GUE matrix `H = (h_ij)_{0<i,j}`; the GUE eigenvalue density is
`∝ ∏_{i<j}(λ_i − λ_j)² ∏_i exp(−λ_i²)` (§3.8).

**Theorem 1.3.** "The GUE minor process is determinantal with kernel `K^{GUE}`."

[JN06] §2: a determinantal point process is one whose correlation functions exist and are of the
form `ρ_n(x_1, …, x_n) = det[K(x_i; x_j)]_{1≤i,j≤n}`, with respect to the reference measure on
`Λ` (here counting measure on `ℕ` times Lebesgue measure on `ℝ`); for the definition of the
correlation functions JN refer to Daley–Vere-Jones, Soshnikov and Johansson's lecture notes, where
`ρ_n` is the density of the `n`-th factorial moment measure:
`E ∑_{x_1,…,x_n distinct points} F(x_1,…,x_n) = ∫_{Λⁿ} F ρ_n dλⁿ` for bounded measurable `F`
(the number of points at each level is finite, so both sides converge).

**The kernel.** By [JN07], the correct expressions of `K^{GUE}` are [JN06] (5.6) (for `s ≥ r`) and
(5.7) (for `s < r`):
`K(r,ξ;s,η) = ∑_{j=−∞}^{−1} √((s+j)!/(r+j)!) h_{r+j}(ξ) h_{s+j}(η) e^{−(ξ²+η²)/2}`  (5.6),
`K(r,ξ;s,η) = −∑_{j=0}^{∞} √((s+j)!/(r+j)!) h_{r+j}(ξ) h_{s+j}(η) e^{−(ξ²+η²)/2}`  (5.7),
with `h_k = 2^{−k/2}(k!)^{−1/2}π^{−1/4}H_k`, `h_k ≡ 0` for `k < 0`. This is `Audit.jnKernelSeries`
(`Audit/JNDefs.lean`; the series (5.7) is the limit of its partial sums). Definition 1.2 as
printed (in v2, identical to [JN07] Definition 1.1) is not used: it contains a misprint (see
`Audit/JNDefs.lean`, `Audit.JNTheorem13AsPrinted`).

## Formalization

* `jnLabels n`: the eigenvalues of `H_r` are listed as `μ r w 0, …, μ r w (r−1)`; a point of the
  process is labelled by a pair `(r, a)`, `a < r`, and sits at `(r, μ r w a) ∈ ℕ × ℝ`. For levels
  `n : Fin m → ℕ`, `jnLabels n` is the set of label maps `a` (`a i < n i`) for which the `m`
  labels `(n i, a i)` are pairwise distinct, i.e. the ordered `m`-tuples of distinct points of the
  process with the `i`-th point on level `n i`.
* `jnMultiMatrix K n ξ`: the matrix `[K(x_i; x_j)]_{i,j}` at `x_i = (n i, ξ i)`.
* `JNTheorem13MultiWith K`: for every `M`, every `m` and every assignment `n` of levels in
  `{1, …, M}` to `m` points, every bounded measurable `F` on `ℝ^m`, and every measurable labelling
  `μ` of the eigenvalues of the minors `H_r` (`r` among the `n i`) of the `M × M` JN-GUE matrix
  (`Audit.jnGUEMatrix`, density `∝ e^{−tr H²}`),
  `E ∑_{a ∈ jnLabels n} F(μ_{n_1}(a_1), …, μ_{n_m}(a_m)) = ∫_{ℝ^m} F(ξ) det[K(n_i,ξ_i; n_j,ξ_j)] dξ`.
  This is the statement "the `m`-point correlation function of the GUE minor process is
  `det[K(x_i;x_j)]`" restricted to `{n_1} × ℝ × ⋯ × {n_m} × ℝ` (which, summed over the level
  assignments, is the full statement on `Λ^m`), for the minors `H_r`, `r ≤ M`, of the infinite
  matrix, i.e. for an `M × M` GUE matrix.
* `JNTheorem13MultiSeries := JNTheorem13MultiWith jnKernelSeries`: **the cited form** —
  Theorem 1.3 with the kernel (5.6)/(5.7), the form [JN07] states is correct.

The two-level form `Audit.JNTheorem13Series` used in `Audit/Headline.lean` is the special case of
two groups of points on two levels (`Audit.Quad.jnTheorem13Series_of_multi`,
`Audit/Quad/JNMultiReduction.lean`).
-/

open MeasureTheory

noncomputable section

namespace MellinAveraging.Audit.Quad

open MellinAveraging.Literature MellinAveraging.Audit

/-- Labels of ordered tuples of distinct points of the GUE minor process with prescribed levels:
maps `a` with `a i < n i` (the `a i`-th eigenvalue of the minor of size `n i`) such that the
labels `(n i, a i)` are pairwise distinct. -/
def jnLabels {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun i => Finset.range (n i)).filter fun a =>
    Function.Injective fun i => (n i, a i)

/-- The correlation matrix `[K(x_i; x_j)]_{i,j}` at the points `x_i = (n i, ξ i)` of `ℕ × ℝ`. -/
def jnMultiMatrix (K : ℕ → ℝ → ℕ → ℝ → ℝ) {ι : Type*} (n : ι → ℕ) (ξ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => K (n i) (ξ i) (n j) (ξ j)

/-- **Johansson–Nordenstam, Theorem 1.3** ("The GUE minor process is determinantal with kernel
`K^{GUE}`", Electron. J. Probab. 11 (2006) no. 50; arXiv:math/0606760v2), with kernel `K`, for
`m` points on arbitrary levels `n_1, …, n_m ∈ {1, …, M}` of the minor process of the `M × M`
JN-GUE matrix: for every bounded measurable `F` on `ℝ^m` and every measurable labelling `μ` of
the eigenvalues of the minors (`μ r w a`, `a < r`, lists the eigenvalues of `H_r`),
`E ∑_{a ∈ jnLabels n} F((μ_{n_i}(a_i))_i) = ∫_{ℝ^m} F(ξ) det[K(n_i, ξ_i; n_j, ξ_j)]_{i,j} dξ`. -/
def JNTheorem13MultiWith (K : ℕ → ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (M m : ℕ) (n : Fin m → ℕ) (hn : ∀ i, 1 ≤ n i ∧ n i ≤ M) (F : (Fin m → ℝ) → ℝ),
    Measurable F → IsBoundedFun F →
    ∀ μ : ℕ → GUECoord M → ℕ → ℝ,
      (∀ i, Measurable fun w => fun a : Fin (n i) => μ (n i) w a) →
      (∀ i w, IsEigenvalueVector (corner (n i) (hn i).2 (jnGUEMatrix w))
        fun a : Fin (n i) => μ (n i) w a) →
      ∫ w, (∑ a ∈ jnLabels n, F fun i => μ (n i) w (a i)) ∂(gaussCoordLaw M) =
        ∫ ξ, F ξ * (jnMultiMatrix K n ξ).det

/-- **Johansson–Nordenstam, Theorem 1.3** (EJP 11 (2006) no. 50), all correlation functions, with
the kernel in the form (5.6)/(5.7) (`Audit.jnKernelSeries`), which the Erratum (EJP 12 (2007)
no. 37) states are the correct expressions of `K^{GUE}`. The cited form. -/
def JNTheorem13MultiSeries : Prop := JNTheorem13MultiWith jnKernelSeries

/-- Theorem 1.3 with Definition 1.2 exactly as printed (v2 = Erratum Definition 1.1). It implies
the two-level `Audit.JNTheorem13AsPrinted`, which is numerically false (see `Audit/JNDefs.lean`);
recorded for the audit trail only, never used. -/
def JNTheorem13MultiAsPrinted : Prop := JNTheorem13MultiWith jnKernelAsPrinted

end MellinAveraging.Audit.Quad

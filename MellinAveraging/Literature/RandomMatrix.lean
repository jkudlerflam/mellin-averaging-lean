import MellinAveraging.Literature.Basic
import MellinAveraging.Hermite.Conventions
import MellinAveraging.Airy.Function

/-!
# Literature black boxes: random-matrix theory (§3, §4, App. A)

All statements are in the paper's GUE normalization (`dH ∝ e^{-Tr H²/2}`, edge at `2√N`, Hermite
functions `φ_j(X) = He_j(X) e^{-X²/4}/((2π)^{1/4}√(j!))` = `Hermite.gueHermiteFun`, kernel
`K_r = ∑_{j<r} φ_j ⊗ φ_j` = `Hermite.gueKernel`, edge point `X_r(x) = 2√r + r^{-1/6} x` =
`Hermite.paperEdgePoint`); see `Literature/Basic.lean` for the matrix models.

* `WeylGUEEigenvalueDensity` — joint eigenvalue density of the GUE (Weyl integration formula).
* `GaudinMehtaGUE` — the GUE eigenvalues form a determinantal process with kernel `K_N`.
* `DumitriuEdelmanGUE` — the `β = 2` Dumitriu–Edelman tridiagonal matrix has the GUE eigenvalue law.
* `JohanssonNordenstamGUEMinors` — eigenvalues of two nested GUE corners `r < r'` form a
  determinantal process with the GUE-minor kernel (eq:minorkernel), stated for `r' ≥ r + 2`.
* `ExtendedAiryLimitGUEMinors` — at the soft edge with `r' - r ≈ 2σ r^{2/3}`, the off-diagonal
  blocks tend to the extended Airy kernel (eq:extAiry); stated in gauge-invariant form.
* `LedouxRiderUpperTail` — right-tail bound for the largest GUE eigenvalue.
* `StochasticAiryUniversality` — the paper's tridiagonal model with fixed hopping `√i` and
  i.i.d. `N(0, 2)` diagonal has the same edge point process as the GUE (Ramírez–Rider–Virág /
  Krishnapur–Rider–Virág: both converge to the stochastic Airy operator `SAO_2`), in the weak
  Laplace-functional form.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

namespace MellinAveraging.Literature

open MellinAveraging.Airy

/-! ## One GUE matrix -/

/-- **Weyl integration formula for the GUE** (Mehta, *Random Matrices*, 3rd ed., Ch. 3, Thm 3.3.1;
Anderson–Guionnet–Zeitouni, *An Introduction to Random Matrices*, Thm 2.5.2, whose `β = 2`
normalization `e^{-β x²/4}` is exactly the paper's): the unordered eigenvalues of the `N × N` GUE
(`dH ∝ e^{-Tr H²/2}`) have joint density `∝ ∏_{i<j}(x_i - x_j)² e^{-∑ x_i²/2}` on `ℝ^N`.
Stated for bounded measurable symmetric test functions and any measurable eigenvalue map.
(Theorem numbers from memory, not re-checked.)

Status: the project takes this density as the *definition* of the GUE eigenvalue law
(`GUE.gueDensity`, `EdgeBounds.gueEigDensity`); this black box is what connects it to the matrix
model with independent Gaussian entries. -/
def WeylGUEEigenvalueDensity : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ f : (Fin N → ℝ) → ℝ, Measurable f → IsBoundedFun f → IsSymmetricFun f →
    ∀ ev : GUECoord N → (Fin N → ℝ), Measurable ev →
      (∀ w, IsEigenvalueVector (gueMatrix w) (ev w)) →
      ∫ w, f (ev w) ∂(gaussCoordLaw N) = gueExpect N f

/-- **Gaudin–Mehta: the GUE is determinantal** (Gaudin–Mehta 1960; Mehta, *Random Matrices*,
Ch. 5–6; AGZ Lemma 3.2.2 / §4.2): for every `k`, the `k`-point correlation function of the GUE
eigenvalues is `det[K_N(y_a, y_b)]_{a,b ≤ k}` with `K_N = ∑_{j<N} φ_j ⊗ φ_j`, i.e.
`E ∑_{distinct i_1..i_k} f(λ_{i_1},…,λ_{i_k}) = ∫ f(y) det[K_N(y_a,y_b)] dy` for bounded measurable
`f` (no symmetry needed).

Status: given the density, this is **proved** in the project (`GUE.gue_correlation`,
`GUE/Correlation.lean`, via the Vandermonde/Gaudin integration lemma). So
`WeylGUEEigenvalueDensity` is the only genuinely external input of this pair. -/
def GaudinMehtaGUE : Prop :=
  ∀ N k : ℕ, 1 ≤ N → ∀ f : (Fin k → ℝ) → ℝ, Measurable f → IsBoundedFun f →
    ∀ ev : GUECoord N → (Fin N → ℝ), Measurable ev →
      (∀ w, IsEigenvalueVector (gueMatrix w) (ev w)) →
      ∫ w, (∑ ι : Fin k ↪ Fin N, f (fun a => ev w (ι a))) ∂(gaussCoordLaw N) =
        ∫ y : Fin k → ℝ, f y * (Matrix.of fun a b => Hermite.gueKernel N (y a) (y b)).det

/-- **Dumitriu–Edelman tridiagonal model, `β = 2`** (I. Dumitriu, A. Edelman, *Matrix models for
beta ensembles*, J. Math. Phys. 43 (2002) 5830–5847, the Hermite model `H_β`): the symmetric
tridiagonal matrix with diagonal `N(0,1)` and off-diagonal entries `χ_{2k}/√2` (`k = 1, …, N-1`),
all independent, has eigenvalue density `∝ ∏_{i<j}(x_i - x_j)² e^{-∑ x_i²/2}`, the GUE law.
(Their `H_β = (1/√2) tridiag(N(0,2); χ_{(N-1)β}, …, χ_β)`; at `β = 2` this is our matrix up to
reversing the order of the sites, which does not change the spectrum. Theorem number not
re-checked.) The paper uses only the heuristic consequence "off-diagonal `≃ √i + r_i/2`"
(`GUE.offDiag_sub_sqrt_tendstoInDistribution`, proved). -/
def DumitriuEdelmanGUE : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ f : (Fin N → ℝ) → ℝ, Measurable f → IsBoundedFun f → IsSymmetricFun f →
    ∀ ev : DECoord N → (Fin N → ℝ), Measurable ev →
      (∀ w, IsEigenvalueVectorR (deTridiag w) (ev w)) →
      ∫ w, f (ev w) ∂(deCoordLaw N) = gueExpect N f

/-- **Ledoux–Rider right tail** (M. Ledoux, B. Rider, *Small deviations for beta ensembles*,
Electron. J. Probab. 15 (2010) 1319–1343, Thm 1, upper-tail half, specialized to `β = 2`): for the
`β`-Hermite ensemble with density `∝ |Δ(x)|^β e^{-β ∑ x_i²/4}` (at `β = 2` the paper's GUE),
`P(λ_max ≥ 2√N (1 + ε)) ≤ C e^{-c N ε^{3/2}}` for all `N ≥ 1`, `0 < ε ≤ 1`. In edge units
`ε = x N^{-2/3}/2` this is `P(λ_max ≥ 2√N + N^{-1/6} x) ≤ C e^{-c' x^{3/2}}`, `0 ≤ x ≤ 2N^{2/3}`.
(Stated in density form, which is how the source states it. The left-tail half
`C e^{-c N² ε³}` is not used by the paper and not stated.)

Status: **proved** in the project for all `x ≥ 0` with `C = e^{1/2}`, `c' = 1/2`
(`EdgeBounds.gueEigLaw_tail_le_sqrt`). -/
def LedouxRiderUpperTail : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    gueProb N {x | ∃ i, 2 * Real.sqrt N * (1 + ε) ≤ x i} ≤
      C * Real.exp (-(c * N * ε ^ (3 / 2 : ℝ)))

/-! ## Two nested GUE corners -/

/-- Factorial-ratio weight of the upper off-diagonal block of eq:minorkernel,
`d_{-q}(r')/d_{-q}(r) = [(r'-q)! r! / (r'! (r-q)!)]^{1/2}`. -/
def minorUpperCoeff (r r' q : ℕ) : ℝ :=
  Real.sqrt (((r' - q).factorial * r.factorial : ℝ) / (r'.factorial * (r - q).factorial : ℝ))

/-- Factorial-ratio weight of the lower off-diagonal block of eq:minorkernel,
`d_p(r)/d_p(r') = [(r+p)! r'! / ((r'+p)! r!)]^{1/2}`. -/
def minorLowerCoeff (r r' p : ℕ) : ℝ :=
  Real.sqrt (((r + p).factorial * r'.factorial : ℝ) / ((r' + p).factorial * r.factorial : ℝ))

/-- The upper off-diagonal block (level `r` to level `r'`), unscaled:
`K_{r,r'}(X, Y) = ∑_{q=1}^{r} (d_{-q}(r')/d_{-q}(r)) φ_{r-q}(X) φ_{r'-q}(Y)`. -/
def minorKernelUpper (r r' : ℕ) (X Y : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 r,
    minorUpperCoeff r r' q * Hermite.gueHermiteFun (r - q) X * Hermite.gueHermiteFun (r' - q) Y

/-- The lower off-diagonal block (level `r'` to level `r`), unscaled:
`K_{r',r}(Y, X) = -∑_{p ≥ 0} (d_p(r)/d_p(r')) φ_{r'+p}(Y) φ_{r+p}(X)`. The series converges
absolutely for `r' ≥ r + 2` (the weights decay like `p^{-(r'-r)/2}` and `|φ_j| ≲ j^{-1/12}`); for
`r' = r + 1` it does not, and `tsum` would return `0`, which is why the statements below require
`r' ≥ r + 2`. -/
def minorKernelLower (r r' : ℕ) (Y X : ℝ) : ℝ :=
  -∑' p : ℕ,
    minorLowerCoeff r r' p * Hermite.gueHermiteFun (r' + p) Y * Hermite.gueHermiteFun (r + p) X

/-- The two-level block kernel at points `x` (level `r`) and `y` (level `r'`). -/
def minorBlockKernel (r r' : ℕ) {k l : ℕ} (x : Fin k → ℝ) (y : Fin l → ℝ) :
    Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ :=
  Matrix.fromBlocks (Matrix.of fun a b => Hermite.gueKernel r (x a) (x b))
    (Matrix.of fun a b => minorKernelUpper r r' (x a) (y b))
    (Matrix.of fun a b => minorKernelLower r r' (y a) (x b))
    (Matrix.of fun a b => Hermite.gueKernel r' (y a) (y b))

/-- **Johansson–Nordenstam: the GUE minor process is determinantal** (K. Johansson,
E. Nordenstam, *Eigenvalues of GUE minors*, Electron. J. Probab. 11 (2006) 1342–1371, main
determinantal theorem; equivalently Forrester–Nagao 2011 for the same process). For corners
`r < r'` of one GUE array, the joint correlation functions of the eigenvalues of `G_r` (points
`x`) and of `G_{r'}` (points `y`) are block determinants of the kernel with diagonal blocks
`K_r`, `K_{r'}` and the off-diagonal blocks of eq:minorkernel.

**Translation.** Johansson–Nordenstam use the weight `e^{-x²}` and Hermite polynomials
orthonormal for it; their off-diagonal blocks are `∑_{k=1}^{s} √((r-k)!/(s-k)!) h_{r-k} h_{s-k}`
(`r ≥ s`) and `-∑_{k ≤ 0} …` (`r < s`). Rescaling `x ↦ x/√2` to the paper's normalization and
conjugating by the level-dependent constants `√(r!)` (a gauge, which cancels in every
determinant) and transposing (also determinant-preserving) gives exactly `minorKernelUpper` /
`minorKernelLower`. We did not re-consult the source; as an independent check the kernel
reproduces `Cov(Tr G_r, Tr G_{r'}) = r`, `Cov(Tr G_r², Tr G_{r'}) = 0` and
`Cov(Tr G_r², Tr G_{r'}²) = 2r²`.

Conservative restrictions: only `r' ≥ r + 2` (absolute convergence of the lower block), bounded
measurable test functions. The summability of the lower series is part of the statement (it
follows from the proved Krasikov bound). -/
def JohanssonNordenstamGUEMinors : Prop :=
  ∀ (r r' : ℕ) (_hr : 1 ≤ r) (hrr : r + 2 ≤ r') (k l : ℕ) (f : (Fin k → ℝ) → ℝ)
    (g : (Fin l → ℝ) → ℝ), Measurable f → Measurable g → IsBoundedFun f → IsBoundedFun g →
    ∀ (ev : GUECoord r' → (Fin r → ℝ)) (ev' : GUECoord r' → (Fin r' → ℝ)),
      Measurable ev → Measurable ev' →
      (∀ w, IsEigenvalueVector (corner r (by omega) (gueMatrix w)) (ev w)) →
      (∀ w, IsEigenvalueVector (gueMatrix w) (ev' w)) →
      (∀ X Y : ℝ, Summable fun p : ℕ =>
          minorLowerCoeff r r' p * Hermite.gueHermiteFun (r' + p) Y *
            Hermite.gueHermiteFun (r + p) X) ∧
      ∫ w, (∑ ι : Fin k ↪ Fin r, ∑ κ : Fin l ↪ Fin r',
          f (fun a => ev w (ι a)) * g (fun b => ev' w (κ b))) ∂(gaussCoordLaw r') =
        ∫ p : (Fin k → ℝ) × (Fin l → ℝ), f p.1 * g p.2 * (minorBlockKernel r r' p.1 p.2).det

/-- The upper extended Airy kernel `∫_0^∞ e^{-σa} Ai(x+a) Ai(y+a) da` (eq:extAiry). -/
def extAiryUpper (σ x y : ℝ) : ℝ :=
  ∫ a in Set.Ioi (0 : ℝ), Real.exp (-(σ * a)) * (Ai (x + a) * Ai (y + a))

/-- The lower extended Airy kernel `-∫_{-∞}^0 e^{σb} Ai(y+b) Ai(x+b) db` (eq:extAiry). -/
def extAiryLower (σ x y : ℝ) : ℝ :=
  -∫ b in Set.Iio (0 : ℝ), Real.exp (σ * b) * (Ai (y + b) * Ai (x + b))

/-- The larger rank `r' = L + ⌊2σ L^{2/3}⌋`, so that `σ = (r' - r)/(2 L^{2/3})` asymptotically. -/
def minorRank (σ : ℝ) (L : ℕ) : ℕ := L + ⌊2 * σ * (L : ℝ) ^ (2 / 3 : ℝ)⌋₊

/-- **Extended Airy kernel limit of the GUE minor process** (Forrester–Nagao, *Determinantal
correlations for classical projection processes*, J. Stat. Mech. (2011) P08011; the extended
Airy kernel is Johansson's, *Discrete polynuclear growth and determinantal processes*, Comm.
Math. Phys. 242 (2003) 277–329; see also Adler–Nordenstam–van Moerbeke 2014). With `r = L`,
`r' = L + ⌊2σL^{2/3}⌋`, each level measured from its own edge, `X_r(x) = 2√r + r^{-1/6} x`:
the rescaled off-diagonal blocks tend to the extended Airy kernel of eq:extAiry.

**Conservative form.** Published statements fix a particular gauge (and sometimes a different
time parametrization); a gauge `K(r,x;s,y) ↦ g_r(x) K g_s(y)^{-1}` changes each block but not the
product `K_{r,r'}(x,y) K_{r',r}(y,x)`, which is also exactly what enters the covariance
(`Minors.cov_stat_eq`). We therefore state only the pointwise limit of this gauge-invariant
product (Jacobian `(r r')^{-1/6}`), without rate. The source was not consulted; the scaling was
checked by hand (`d_{-q}(r')/d_{-q}(r) ≈ e^{-kq/(2L)} = e^{-σa}` at `q = a L^{1/3}`). The diagonal
blocks' limit `r^{-1/6} K_r(X_r x, X_r y) → K_Ai(x,y)` is proved in the project
(`HermiteEdgeB.paper_hermite_edge_limit_unconditional`). -/
def ExtendedAiryLimitGUEMinors : Prop :=
  ∀ σ : ℝ, 0 < σ → ∀ x y : ℝ,
    Tendsto (fun L : ℕ =>
        ((L : ℝ) * (minorRank σ L : ℝ)) ^ (-(1 / 6 : ℝ)) *
          (minorKernelUpper L (minorRank σ L) (Hermite.paperEdgePoint L x)
              (Hermite.paperEdgePoint (minorRank σ L) y) *
            minorKernelLower L (minorRank σ L) (Hermite.paperEdgePoint (minorRank σ L) y)
              (Hermite.paperEdgePoint L x)))
      atTop (𝓝 (extAiryUpper σ x y * extAiryLower σ x y))

/-! ## The stochastic Airy operator -/

/-- The Laplace functional `E exp(-∑_j h(ξ_j))` of the GUE edge point process
`ξ_j = L^{1/6}(2√L - λ_j)`. -/
def edgeLaplaceGUE (L : ℕ) (h : ℝ → ℝ) : ℝ :=
  gueExpect L fun x => Real.exp (-∑ j, h (edgeXi L (x j)))

/-- **Stochastic Airy universality for the paper's tridiagonal model, `β = 2`** (J. Ramírez,
B. Rider, B. Virág, *Beta ensembles, stochastic Airy spectrum, and a diffusion*, J. Amer. Math.
Soc. 24 (2011) 919–944: the general tridiagonal convergence criterion, their Thm 5.1, and its
application to Dumitriu–Edelman in their §6; restated as Thm 9(i) of M. Krishnapur, B. Rider,
B. Virág, *Universality of the stochastic Airy operator*, Comm. Pure Appl. Math. 69 (2016)
145–199, whose main Thm 1 — β-ensembles with convex polynomial potential — does **not** cover
this model; semigroup/trace form: Gorin–Shkolnikov, Ann. Probab. 46 (2018) 2287–2344, Assumption
2.1, Thm 2.8, Cor. 2.10. Theorem numbers as recorded in `SAO/EdgeUniversality.lean`, which reports
checking them against the papers; we did not re-check).

The paper's random model (hopping `√1, …, √(L-1)` fixed, diagonal i.i.d. `N(0, 2)`) satisfies
`L^{1/6}(2√L - G_L) → -∂² + x + √2 B'` = `SAO_2`, and so does the GUE (via Dumitriu–Edelman);
hence both edge point processes have the same limit (for `β = 2`, the Airy point process).

**Conservative form.** We do not define `SAO_β` (Brownian motion and the variational eigenvalues
are not in Mathlib). We state only the consequence that the two edge point processes merge in
the vague topology: for `h ≥ 0` continuous with compact support,
`E_model exp(-∑_j h(ξ_j)) - E_GUE exp(-∑_j h(ξ_j)) → 0`. This is weaker than the joint
convergence of the top eigenvalues proved in the sources, and says nothing about thermal
moments (no uniform integrability). The applicability of the RRV/KRV general criterion to this
particular model (deterministic hopping, Gaussian diagonal of variance 2) is our reading of
their assumptions, which we did not re-check against the text. -/
def StochasticAiryUniversality : Prop :=
  ∀ h : ℝ → ℝ, Continuous h → HasCompactSupport h → (∀ x, 0 ≤ h x) →
    ∀ ev : (L : ℕ) → (Fin L → ℝ) → (Fin L → ℝ), (∀ L, Measurable (ev L)) →
      (∀ L (a : Fin L → ℝ), IsEigenvalueVectorR (paperTridiag a) (ev L a)) →
      Tendsto (fun L : ℕ =>
          (∫ a, Real.exp (-∑ j, h (edgeXi L (ev L a j)))
              ∂(Measure.pi fun _ : Fin L => gaussianReal 0 2)) - edgeLaplaceGUE L h)
        atTop (𝓝 0)

end MellinAveraging.Literature

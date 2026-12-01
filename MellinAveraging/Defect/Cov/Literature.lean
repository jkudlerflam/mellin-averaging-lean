import MellinAveraging.Minors.RowColumn

/-!
# §6 covariance: the multilevel GUE-minor kernel (cited) and the four-corner array law

The covariance of `F_{μ,L} = Z_L(β₁) Z_{L-k(L)}(β₂)` with `F_{μ,L'}` (paper eq. (6.10)) involves
the joint eigenvalue statistics of **four** corners `L' - k(L') < L' < L - k(L) < L`.
`Literature.JohanssonNordenstamGUEMinors` states the determinantal structure for **two** levels
only (points `x` at level `r`, `y` at level `r'`), which does not determine four-level
correlation functions. This file adds:

* `levelKernel r s X Y`: the GUE-minor kernel between level `r` (row point `X`) and level `s`
  (column point `Y`), in the paper's gauge and normalisation. It is the same object as the blocks
  of `Literature.minorBlockKernel`: `K_r` on the diagonal, `minorKernelUpper r s` for `r < s`, and
  `minorKernelLower s r` for `r > s`.
* `multiLevelMat lev pos`: the matrix `[K(lev i, pos i; lev j, pos j)]_{i,j}`.
* `JohanssonNordenstamGUEMinors4` (**published**, cited below): the four-level case of the
  multilevel determinantal formula of the GUE minor process.
* `CornerQuadLaw` (**modelling**, the four-corner analogue of `Minors.CornerPairLaw`): the joint law
  of the eigenvalues of four corners of the array is that of four nested corners of one GUE matrix.

## The cited theorem and why `JohanssonNordenstamGUEMinors4` is verbatim published

**Johansson–Nordenstam**, *Eigenvalues of GUE minors*, Electron. J. Probab. 11 (2006), no. 50,
1342–1371 (corrected version arXiv:math/0606760v2, which incorporates Nordenstam's erratum,
EJP 12 (2007)), **Theorem 1.3**: the GUE minor process, i.e. the point process on `ℕ × ℝ` with a
point at `(n, μ)` iff the `n`-th main minor `H_n` has eigenvalue `μ`, is determinantal with kernel
`K_GUE` of **Definition 1.2**. "Determinantal" (their §2) means that every correlation function
`ρ_m((n_1, μ_1), …, (n_m, μ_m))` w.r.t. counting measure on `ℕ` times Lebesgue measure is
`det[K_GUE(n_i, μ_i; n_j, μ_j)]_{i,j ≤ m}`. In particular, for any finite set of levels and any
numbers of points at each level, the factorial-moment identity holds for bounded measurable test
functions; we use four levels.

**Kernel in series form.** Definition 1.2 writes the block `r > s` in closed form,
`-φ(r,ξ;s,η) + ∑_{j≤-1} …`. The **same** multilevel correlation functions are derived in series
form by Forrester–Nagao, *Determinantal correlations for classical projection processes*,
J. Stat. Mech. (2011) P08011 (arXiv:0801.0100), §4.2, eqs. (4.25)–(4.29) with the Gaussian case of
(4.26): for species `s ≥ t` the block is `∑_{k=1}^{t} (γ_{s-k}/γ_{t-k}) η_{s-k}(x) η_{t-k}(y)`,
for `s < t` it is `-∑_{k ≤ 0} (γ_{s-k}/γ_{t-k}) η_{s-k}(x) η_{t-k}(y)`, with
`η_j = h_j e^{-x²/2}` orthonormal and `γ_j = (-1)^j (2^j j! √π)^{1/2}`; FN (4.30)–(4.35) identify it
with JN's kernel up to a gauge. This series form is the one the paper uses (App. A.2, "Gaussian
specializations of the finite-rank formulas in [Forrester:2011]") and the one already used by
`Literature.JohanssonNordenstamGUEMinors`.

**Translation to `levelKernel`.** (i) Transpose (`det` is invariant): our block with the row at
the smaller level `r < s` is FN's block `(s, r)` (the finite sum), our block with the row at the
larger level is FN's block `(r, s)` (the series). (ii) Gauge: FN's coefficients are
`(-1)^{s-t} 2^{(s-t)/2} √((s-k)!/(t-k)!)`; ours are `minorUpperCoeff r s q = √((s-q)!/(r-q)!) ·
√(r!/s!)` and `minorLowerCoeff r s p = √((r+p)!/(s+p)!) · √(s!/r!)`; the ratios are `g(r)/g(s)`
resp. `g(s)/g(r)` with `g(n) = (-1)^n 2^{-n/2} √(n!)`, a gauge `K(r,·;s,·) ↦ g(r)/g(s) K`, which
cancels in every determinant. (iii) Normalisation: FN/JN use `e^{-Tr M²}` (weight `e^{-x²}`), the
paper `e^{-Tr G²/2}`, `G = √2 M`; with `φ_j(X) = 2^{-1/4} η_j(X/√2)` each kernel entry becomes
`(1/√2) K_FN(X/√2, Y/√2)`, which is exactly the Jacobian of the `m`-point densities. (iv) FN's
`M_{N+1} = [[M_N, w],[w†, a]]` (their (3.1)): `M_N` is the upper-left corner, as `Literature.corner`.
Diagonal blocks (`s = t`) are the one-level kernels `K_r`.

**Conservative restrictions** (as in `Literature.JohanssonNordenstamGUEMinors`): consecutive
levels differ by at least `2` (the lower series then converges absolutely), test functions are
bounded and measurable, and the top level `r₄` is the full matrix of `gaussCoordLaw r₄`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open MellinAveraging.Literature

noncomputable section

namespace MellinAveraging.Defect.Cov

/-! ## The multilevel kernel in the paper's gauge -/

/-- The GUE-minor kernel `K(r, X; s, Y)`: row point `X` at level `r`, column point `Y` at
level `s` (blocks of eq:minorkernel). -/
def levelKernel (r s : ℕ) (X Y : ℝ) : ℝ :=
  if r = s then Hermite.gueKernel r X Y
  else if r < s then minorKernelUpper r s X Y
  else minorKernelLower s r X Y

/-- The multilevel kernel matrix `[K(lev i, pos i; lev j, pos j)]_{i,j}`. -/
def multiLevelMat {α : Type*} (lev : α → ℕ) (pos : α → ℝ) : Matrix α α ℝ :=
  Matrix.of fun i j => levelKernel (lev i) (lev j) (pos i) (pos j)

/-- Levels of the points of the four groups `(Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄)`. -/
def lev4 (r₁ r₂ r₃ r₄ : ℕ) {k₁ k₂ k₃ k₄ : ℕ} : (Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄) → ℕ :=
  Sum.elim (Sum.elim (fun _ => r₁) (fun _ => r₂)) (Sum.elim (fun _ => r₃) (fun _ => r₄))

/-- Positions of the points of the four groups. -/
def pos4 {k₁ k₂ k₃ k₄ : ℕ}
    (p : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) × ((Fin k₃ → ℝ) × (Fin k₄ → ℝ))) :
    (Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄) → ℝ :=
  Sum.elim (Sum.elim p.1.1 p.1.2) (Sum.elim p.2.1 p.2.2)

/-- **Johansson–Nordenstam, four levels** (JN 2006, Thm 1.3 with Def. 1.2; series form of the
kernel: Forrester–Nagao 2011, §4.2, eqs. (4.25)–(4.29); see the module docstring for the
translation to the paper's gauge). For corners `r₁ < r₂ < r₃ < r₄` (consecutive gaps `≥ 2`) of
the GUE matrix of `gaussCoordLaw r₄` and bounded measurable test functions `f_a` of `k_a` points
at level `r_a`, the factorial-moment identity holds with the `(k₁+k₂+k₃+k₄)`-point correlation
function `det[K(r_{a(i)}, x_i; r_{a(j)}, x_j)]`. -/
def JohanssonNordenstamGUEMinors4 : Prop :=
  ∀ (r₁ r₂ r₃ r₄ : ℕ) (_hr : 1 ≤ r₁) (h₁₂ : r₁ + 2 ≤ r₂) (h₂₃ : r₂ + 2 ≤ r₃) (h₃₄ : r₃ + 2 ≤ r₄)
    (k₁ k₂ k₃ k₄ : ℕ) (f₁ : (Fin k₁ → ℝ) → ℝ) (f₂ : (Fin k₂ → ℝ) → ℝ) (f₃ : (Fin k₃ → ℝ) → ℝ)
    (f₄ : (Fin k₄ → ℝ) → ℝ), Measurable f₁ → Measurable f₂ → Measurable f₃ → Measurable f₄ →
    IsBoundedFun f₁ → IsBoundedFun f₂ → IsBoundedFun f₃ → IsBoundedFun f₄ →
    ∀ (ev₁ : GUECoord r₄ → (Fin r₁ → ℝ)) (ev₂ : GUECoord r₄ → (Fin r₂ → ℝ))
      (ev₃ : GUECoord r₄ → (Fin r₃ → ℝ)) (ev₄ : GUECoord r₄ → (Fin r₄ → ℝ)),
      Measurable ev₁ → Measurable ev₂ → Measurable ev₃ → Measurable ev₄ →
      (∀ w, IsEigenvalueVector (corner r₁ (by omega) (gueMatrix w)) (ev₁ w)) →
      (∀ w, IsEigenvalueVector (corner r₂ (by omega) (gueMatrix w)) (ev₂ w)) →
      (∀ w, IsEigenvalueVector (corner r₃ (by omega) (gueMatrix w)) (ev₃ w)) →
      (∀ w, IsEigenvalueVector (gueMatrix w) (ev₄ w)) →
      ∫ w, (∑ ι₁ : Fin k₁ ↪ Fin r₁, ∑ ι₂ : Fin k₂ ↪ Fin r₂, ∑ ι₃ : Fin k₃ ↪ Fin r₃,
          ∑ ι₄ : Fin k₄ ↪ Fin r₄,
            f₁ (fun a => ev₁ w (ι₁ a)) * f₂ (fun a => ev₂ w (ι₂ a)) *
              f₃ (fun a => ev₃ w (ι₃ a)) * f₄ (fun a => ev₄ w (ι₄ a))) ∂(gaussCoordLaw r₄) =
        ∫ p : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) × ((Fin k₃ → ℝ) × (Fin k₄ → ℝ)),
          f₁ p.1.1 * f₂ p.1.2 * f₃ p.2.1 * f₄ p.2.2 *
            (multiLevelMat (lev4 r₁ r₂ r₃ r₄) (pos4 p)).det

/-! ## The array model for four corners -/

/-- **One GUE array, four corners (modelling hypothesis).** The joint law of the eigenvalues of
the corners of ranks `r₁ ≤ r₂ ≤ r₃ ≤ r₄` of the array is that of the eigenvalues of the
upper-left `r₁`, `r₂`, `r₃` corners and of the full matrix of `gaussCoordLaw r₄`. This is the
four-corner analogue of `Minors.CornerPairLaw` (the definition of nested corners of one array). -/
def CornerQuadLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {r₁ r₂ r₃ r₄ : ℕ}
    (h₁ : r₁ ≤ r₄) (h₂ : r₂ ≤ r₄) (h₃ : r₃ ≤ r₄) (lam₁ : Ω → Fin r₁ → ℝ) (lam₂ : Ω → Fin r₂ → ℝ)
    (lam₃ : Ω → Fin r₃ → ℝ) (lam₄ : Ω → Fin r₄ → ℝ) : Prop :=
  ∃ (ev₁ : GUECoord r₄ → (Fin r₁ → ℝ)) (ev₂ : GUECoord r₄ → (Fin r₂ → ℝ))
    (ev₃ : GUECoord r₄ → (Fin r₃ → ℝ)) (ev₄ : GUECoord r₄ → (Fin r₄ → ℝ)),
    Measurable ev₁ ∧ Measurable ev₂ ∧ Measurable ev₃ ∧ Measurable ev₄ ∧
    (∀ w, IsEigenvalueVector (corner r₁ h₁ (gueMatrix w)) (ev₁ w)) ∧
    (∀ w, IsEigenvalueVector (corner r₂ h₂ (gueMatrix w)) (ev₂ w)) ∧
    (∀ w, IsEigenvalueVector (corner r₃ h₃ (gueMatrix w)) (ev₃ w)) ∧
    (∀ w, IsEigenvalueVector (gueMatrix w) (ev₄ w)) ∧
    P.map (fun ω => ((lam₁ ω, lam₂ ω), (lam₃ ω, lam₄ ω))) =
      (gaussCoordLaw r₄).map (fun w => ((ev₁ w, ev₂ w), (ev₃ w, ev₄ w)))

/-! ## Basic facts about the multilevel kernel -/

lemma levelKernel_self (r : ℕ) (X Y : ℝ) : levelKernel r r X Y = Hermite.gueKernel r X Y := by
  simp [levelKernel]

lemma levelKernel_of_lt {r s : ℕ} (h : r < s) (X Y : ℝ) :
    levelKernel r s X Y = minorKernelUpper r s X Y := by
  simp [levelKernel, h.ne, h]

lemma levelKernel_of_gt {r s : ℕ} (h : s < r) (X Y : ℝ) :
    levelKernel r s X Y = minorKernelLower s r X Y := by
  simp [levelKernel, h.ne', not_lt.2 h.le]

/-- The two-level block of `multiLevelMat` is `Literature.minorBlockKernel`. -/
lemma multiLevelMat_two {r r' : ℕ} (h : r < r') {k l : ℕ} (x : Fin k → ℝ) (y : Fin l → ℝ) :
    multiLevelMat (Sum.elim (fun _ : Fin k => r) (fun _ : Fin l => r')) (Sum.elim x y)
      = minorBlockKernel r r' x y := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [multiLevelMat, minorBlockKernel, levelKernel_self, levelKernel_of_lt h,
      levelKernel_of_gt h]

/-- The four-level matrix in block form: the two groups `(r₁, r₂)` and `(r₃, r₄)`. -/
lemma multiLevelMat_four_eq_fromBlocks (r₁ r₂ r₃ r₄ : ℕ) {k₁ k₂ k₃ k₄ : ℕ}
    (p : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) × ((Fin k₃ → ℝ) × (Fin k₄ → ℝ))) :
    multiLevelMat (lev4 r₁ r₂ r₃ r₄) (pos4 p)
      = fromBlocks (multiLevelMat (Sum.elim (fun _ : Fin k₁ => r₁) (fun _ : Fin k₂ => r₂))
            (Sum.elim p.1.1 p.1.2))
          (Matrix.of fun i j => levelKernel (Sum.elim (fun _ : Fin k₁ => r₁)
              (fun _ : Fin k₂ => r₂) i) (Sum.elim (fun _ : Fin k₃ => r₃) (fun _ : Fin k₄ => r₄) j)
              (Sum.elim p.1.1 p.1.2 i) (Sum.elim p.2.1 p.2.2 j))
          (Matrix.of fun i j => levelKernel (Sum.elim (fun _ : Fin k₃ => r₃)
              (fun _ : Fin k₄ => r₄) i) (Sum.elim (fun _ : Fin k₁ => r₁) (fun _ : Fin k₂ => r₂) j)
              (Sum.elim p.2.1 p.2.2 i) (Sum.elim p.1.1 p.1.2 j))
          (multiLevelMat (Sum.elim (fun _ : Fin k₃ => r₃) (fun _ : Fin k₄ => r₄))
            (Sum.elim p.2.1 p.2.2)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

end MellinAveraging.Defect.Cov

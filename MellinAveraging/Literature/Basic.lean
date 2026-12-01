import Mathlib

/-!
# Literature black boxes: shared conventions

The published theorems the paper imports are stated (not proved) as `def … : Prop` in the files of
`MellinAveraging/Literature/`. This file fixes the random-matrix objects they talk about, all in
the paper's normalization (§2, §3):

* **GUE.** `dH ∝ e^{-Tr H²/2}`: independent entries on and above the diagonal, `G_ii ~ N(0,1)`,
  `Re G_ij, Im G_ij ~ N(0,1/2)` for `i < j`, so `⟨G_ii²⟩ = ⟨|G_ij|²⟩ = 1` and the spectral edge is
  at `2√N`. We realize it as the image of i.i.d. standard Gaussian coordinates
  `w : Fin N × Fin N × Fin 2 → ℝ` (`gaussCoordLaw`) under `gueMatrix` (coordinates with `i > j`
  and `(i, i, 1)` are unused). The upper-left `r × r` corner (`corner`) of the `N × N` matrix is the
  rank-`r` corner `G_r` of the paper's array, jointly for all `r ≤ N`.
* **Eigenvalues** are never chosen by an algorithm: a statement quantifies over every measurable
  eigenvalue map `ev` with `charpoly A = ∏ (X - ev_i)` (`IsEigenvalueVector`). All test functions are
  symmetric, so the choice of ordering is irrelevant.
* **GUE eigenvalue weight** `gueWeight N x = ∏_{i<j} (x_j - x_i)² e^{-∑ x_i²/2}` and the normalized
  expectation `gueExpect` (normalized by its own integral, so no closed-form constant is assumed).
* **Edge coordinate** `edgeXi L λ = L^{1/6} (2√L - λ)` (paper eq:xi).
* **Tridiagonal models.** `paperTridiag a`: the paper's eq:Jinfty corner, hopping `√1, √2, …,
  √(L-1)` and diagonal `a`; `deTridiag w`: the Dumitriu–Edelman `β = 2` model in the paper's
  normalization (diagonal `N(0,1)`, off-diagonal `χ_{2k}/√2 = √(½ ∑_{l<2k} g_l²)`).
-/

open MeasureTheory ProbabilityTheory Polynomial

noncomputable section

namespace MellinAveraging.Literature

/-! ## Gaussian coordinates and the paper's GUE -/

/-- Coordinates of an `N × N` GUE matrix: one real number for each `(i, j, c)`. -/
abbrev GUECoord (N : ℕ) : Type := Fin N × Fin N × Fin 2 → ℝ

/-- The law of the coordinates: i.i.d. standard Gaussians. -/
def gaussCoordLaw (N : ℕ) : Measure (GUECoord N) :=
  Measure.pi fun _ : Fin N × Fin N × Fin 2 => gaussianReal 0 1

/-- The paper's GUE matrix built from Gaussian coordinates: `G_ii = w(i,i,0)`,
`G_ij = (w(i,j,0) + i w(i,j,1))/√2` for `i < j`, `G_ji = conj G_ij`. Under `gaussCoordLaw` this
has density `∝ e^{-Tr G²/2}`, `⟨G_ii²⟩ = ⟨|G_ij|²⟩ = 1`. -/
def gueMatrix {N : ℕ} (w : GUECoord N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    if i = j then ((w (i, i, 0) : ℝ) : ℂ)
    else if i < j then
      (((w (i, j, 0) : ℝ) : ℂ) + ((w (i, j, 1) : ℝ) : ℂ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)
    else
      (((w (j, i, 0) : ℝ) : ℂ) - ((w (j, i, 1) : ℝ) : ℂ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)

/-- The upper-left `r × r` corner of an `N × N` matrix. -/
def corner {N : ℕ} (r : ℕ) (h : r ≤ N) (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  A.submatrix (Fin.castLE h) (Fin.castLE h)

/-- `x` lists the eigenvalues of `A` with multiplicity: `charpoly A = ∏_i (X - x_i)`. -/
def IsEigenvalueVector {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (x : n → ℝ) :
    Prop :=
  A.charpoly = ∏ i, (X - C ((x i : ℝ) : ℂ))

/-- Real version: `x` lists the eigenvalues of the real matrix `A` with multiplicity. -/
def IsEigenvalueVectorR {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (x : n → ℝ) :
    Prop :=
  A.charpoly = ∏ i, (X - C (x i))

/-- `f` is bounded. -/
def IsBoundedFun {α : Type*} (f : α → ℝ) : Prop := ∃ C : ℝ, ∀ x, |f x| ≤ C

/-- `f` is a symmetric function of `N` real variables. -/
def IsSymmetricFun {N : ℕ} (f : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x

/-! ## The GUE eigenvalue weight -/

/-- `gueWeight N x = ∏_{i<j} (x_j - x_i)² e^{-∑ x_i²/2}` (paper normalization, `β = 2`). -/
def gueWeight (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2) * Real.exp (-(∑ i, x i ^ 2) / 2)

/-- Expectation against the normalized GUE eigenvalue density `gueWeight / ∫ gueWeight`. -/
def gueExpect (N : ℕ) (f : (Fin N → ℝ) → ℝ) : ℝ :=
  (∫ x, f x * gueWeight N x) / ∫ x, gueWeight N x

/-- Probability of a set of eigenvalue configurations under the normalized GUE density. -/
def gueProb (N : ℕ) (E : Set (Fin N → ℝ)) : ℝ :=
  (∫ x in E, gueWeight N x) / ∫ x, gueWeight N x

/-- The paper's reflected edge coordinate `ξ = L^{1/6} (2√L - λ)` (eq:xi). -/
def edgeXi (L : ℕ) (lam : ℝ) : ℝ := (L : ℝ) ^ (1 / 6 : ℝ) * (2 * Real.sqrt L - lam)

/-! ## Tridiagonal models -/

/-- The `L × L` corner of the paper's tridiagonal matrix eq:Jinfty with diagonal `a`: hopping
`√1, √2, …, √(L-1)` (the entry `(i, i+1)`, 0-indexed, is `√(i+1)`). -/
def paperTridiag {L : ℕ} (a : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j =>
    if i = j then a i
    else if (i : ℕ) + 1 = j then Real.sqrt ((j : ℕ) : ℝ)
    else if (j : ℕ) + 1 = i then Real.sqrt ((i : ℕ) : ℝ)
    else 0

/-- Coordinates of the Dumitriu–Edelman model: `N` diagonal Gaussians and, for each off-diagonal
position, `2N` Gaussians (only the first `2(i+1)` are used at position `i`). -/
abbrev DECoord (N : ℕ) : Type := Fin N ⊕ (Fin N × Fin (2 * N)) → ℝ

/-- The law of the coordinates: i.i.d. standard Gaussians. -/
def deCoordLaw (N : ℕ) : Measure (DECoord N) :=
  Measure.pi fun _ : Fin N ⊕ (Fin N × Fin (2 * N)) => gaussianReal 0 1

/-- Off-diagonal entry at position `(i, i+1)` (0-indexed): `χ_{2(i+1)}/√2 = √(½ ∑_{l<2(i+1)} g_l²)`. -/
def deOffDiag {N : ℕ} (w : DECoord N) (i : Fin N) : ℝ :=
  Real.sqrt ((∑ l : Fin (2 * N), if (l : ℕ) < 2 * ((i : ℕ) + 1) then w (Sum.inr (i, l)) ^ 2 else 0) / 2)

/-- The Dumitriu–Edelman `β = 2` tridiagonal matrix in the paper's normalization: diagonal
`N(0,1)`, off-diagonal `(i, i+1)` entry `χ_{2(i+1)}/√2` (the order is reversed with respect to
Dumitriu–Edelman's `H_β`, which does not change the eigenvalue law). -/
def deTridiag {N : ℕ} (w : DECoord N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if i = j then w (Sum.inl i)
    else if (i : ℕ) + 1 = j then deOffDiag w i
    else if (j : ℕ) + 1 = i then deOffDiag w j
    else 0

end MellinAveraging.Literature

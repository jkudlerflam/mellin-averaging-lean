import Mathlib

/-!
# Cauchy interlacing for Hermitian matrices

Let `T` be a symmetric operator on a finite-dimensional inner product space `E` of dimension `n`
and `S` its compression to an `m`-dimensional space `F` (an isometry `ι : F → E` with
`⟪y, S y⟫ = ⟪ι y, T (ι y)⟫`). With both spectra listed in decreasing order
(`LinearMap.IsSymmetric.eigenvalues`), Cauchy's interlacing inequalities hold:
`α_{k + (n - m)} ≤ β_k ≤ α_k`.

The proof is the Courant–Fischer subspace argument: a subspace of dimension `k + 1` spanned by
top eigenvectors of `S` and the span of the bottom `n - k` eigenvectors of `T` intersect
nontrivially, and on a common nonzero vector the Rayleigh quotient is squeezed between the two
eigenvalues.

The matrix corollary `Matrix.IsHermitian.cauchy_interlacing` treats the top-left `r × r` corner
of an `(r + 1) × (r + 1)` Hermitian matrix.
-/

open scoped InnerProductSpace
open Module

namespace MellinAveraging.MinorsDensity

variable {𝕜 : Type*} [RCLike 𝕜]

section Rayleigh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)

include hT in
/-- Spectral expansion of the quadratic form of a symmetric operator. -/
lemma re_inner_self_apply_eq_sum (x : E) :
    RCLike.re ⟪x, T x⟫_𝕜 =
      ∑ j, hT.eigenvalues hn j * ‖⟪hT.eigenvectorBasis hn j, x⟫_𝕜‖ ^ 2 := by
  set e := hT.eigenvectorBasis hn
  rw [← e.sum_inner_mul_inner x (T x), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ⟪e j, T x⟫_𝕜 = (hT.eigenvalues hn j : 𝕜) * ⟪e j, x⟫_𝕜 := by
    rw [← hT (e j) x, hT.apply_eigenvectorBasis hn j, inner_smul_left, RCLike.conj_ofReal]
  rw [h1, ← inner_conj_symm, mul_left_comm, RCLike.conj_mul]
  norm_cast

/-- Parseval in the eigenvector basis. -/
lemma norm_sq_eq_sum (x : E) :
    ‖x‖ ^ 2 = ∑ j, ‖⟪hT.eigenvectorBasis hn j, x⟫_𝕜‖ ^ 2 :=
  ((hT.eigenvectorBasis hn).sum_sq_norm_inner_right x).symm

/-- Upper Rayleigh bound: on vectors orthogonal to the top `k` eigenvectors the quadratic form is
at most `α_k ‖x‖²`. -/
lemma re_inner_le_of_inner_eq_zero (k : Fin n) (x : E)
    (hx : ∀ j < k, ⟪hT.eigenvectorBasis hn j, x⟫_𝕜 = 0) :
    RCLike.re ⟪x, T x⟫_𝕜 ≤ hT.eigenvalues hn k * ‖x‖ ^ 2 := by
  rw [re_inner_self_apply_eq_sum hT hn, norm_sq_eq_sum hT hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases lt_or_ge j k with hjk | hjk
  · simp [hx j hjk]
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hjk) (by positivity)

/-- Lower Rayleigh bound: on vectors orthogonal to the eigenvectors below `k` the quadratic form is
at least `α_k ‖x‖²`. -/
lemma le_re_inner_of_inner_eq_zero (k : Fin n) (x : E)
    (hx : ∀ j, k < j → ⟪hT.eigenvectorBasis hn j, x⟫_𝕜 = 0) :
    hT.eigenvalues hn k * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜 := by
  rw [re_inner_self_apply_eq_sum hT hn, norm_sq_eq_sum hT hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases lt_or_ge k j with hjk | hjk
  · simp [hx j hjk]
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hjk) (by positivity)

/-- The span of the eigenvectors with index in `s`. -/
noncomputable def eigenSpan (s : Set (Fin n)) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (hT.eigenvectorBasis hn '' s)

lemma finrank_eigenSpan (s : Finset (Fin n)) :
    finrank 𝕜 (eigenSpan hT hn (s : Set (Fin n))) = s.card := by
  have hli : LinearIndependent 𝕜 (fun j : (s : Set (Fin n)) => hT.eigenvectorBasis hn j) :=
    (hT.eigenvectorBasis hn).orthonormal.linearIndependent.comp _ Subtype.val_injective
  rw [eigenSpan, Set.image_eq_range, finrank_span_eq_card hli]
  simp

lemma inner_eq_zero_of_mem_eigenSpan {s : Set (Fin n)} {x : E} (hx : x ∈ eigenSpan hT hn s)
    {j : Fin n} (hj : j ∉ s) : ⟪hT.eigenvectorBasis hn j, x⟫_𝕜 = 0 := by
  have hle : eigenSpan hT hn s ≤ (𝕜 ∙ hT.eigenvectorBasis hn j)ᗮ := by
    rw [eigenSpan, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hij : j ≠ i := fun h => hj (h ▸ hi)
    exact (hT.eigenvectorBasis hn).orthonormal.inner_eq_zero hij
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hle hx)

end Rayleigh

/-- Two subspaces whose dimensions add up to more than the ambient dimension meet in a nonzero
vector. -/
lemma exists_ne_zero_mem_inf {E : Type*} [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
    (V W : Submodule 𝕜 E) (h : finrank 𝕜 E < finrank 𝕜 V + finrank 𝕜 W) :
    ∃ x, x ∈ V ∧ x ∈ W ∧ x ≠ 0 := by
  by_contra hne
  push Not at hne
  have hbot : V ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    exact hx0 (hne x (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hx).2)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hbot, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_le (V ⊔ W)
  omega

section Compression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
variable {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)
variable {S : F →ₗ[𝕜] F} (hS : S.IsSymmetric) {m : ℕ} (hm : finrank 𝕜 F = m)
variable (ι : F →ₗ[𝕜] E) (hι : ∀ y, ‖ι y‖ = ‖y‖)
  (hTS : ∀ y, ⟪y, S y⟫_𝕜 = ⟪ι y, T (ι y)⟫_𝕜)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
include hι in
lemma injective_of_norm_eq : Function.Injective ι := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  have := hι y
  rw [hy, norm_zero] at this
  exact (Submodule.mem_bot 𝕜).mpr (norm_eq_zero.mp this.symm)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
include hι in
lemma finrank_map_of_norm_eq (V : Submodule 𝕜 F) : finrank 𝕜 (V.map ι) = finrank 𝕜 V :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ι (injective_of_norm_eq ι hι) V)).symm

omit [FiniteDimensional 𝕜 F] in
include hn hm hι in
lemma le_of_norm_eq : m ≤ n := by
  rw [← hm, ← hn]
  exact LinearMap.finrank_le_finrank_of_injective (injective_of_norm_eq ι hι)

include hι hTS in
/-- **Cauchy interlacing, upper half**: `β_k ≤ α_k`. -/
theorem eigenvalues_compression_le (k : Fin m) :
    hS.eigenvalues hm k ≤ hT.eigenvalues hn ⟨k, lt_of_lt_of_le k.2 (le_of_norm_eq hn hm ι hι)⟩ := by
  set k' : Fin n := ⟨k, lt_of_lt_of_le k.2 (le_of_norm_eq hn hm ι hι)⟩
  set V := (eigenSpan hS hm ((Finset.Iic k : Finset (Fin m)) : Set (Fin m))).map ι
  set W := eigenSpan hT hn ((Finset.Ici k' : Finset (Fin n)) : Set (Fin n))
  have hV : finrank 𝕜 V = k + 1 := by
    rw [finrank_map_of_norm_eq ι hι, finrank_eigenSpan, Fin.card_Iic]
  have hW : finrank 𝕜 W = n - k := by
    rw [finrank_eigenSpan, Fin.card_Ici]
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_ne_zero_mem_inf V W (by rw [hV, hW, hn]; omega)
  obtain ⟨y, hyV, rfl⟩ := Submodule.mem_map.mp hxV
  have hup : RCLike.re ⟪ι y, T (ι y)⟫_𝕜 ≤ hT.eigenvalues hn k' * ‖ι y‖ ^ 2 :=
    re_inner_le_of_inner_eq_zero hT hn k' (ι y) fun j hj =>
      inner_eq_zero_of_mem_eigenSpan hT hn hxW (by simpa using hj)
  have hlow : hS.eigenvalues hm k * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, S y⟫_𝕜 :=
    le_re_inner_of_inner_eq_zero hS hm k y fun j hj =>
      inner_eq_zero_of_mem_eigenSpan hS hm hyV (by simpa using hj)
  rw [hTS, ← hι y] at hlow
  have hpos : 0 < ‖ι y‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right (hlow.trans hup) hpos

include hι hTS in
/-- **Cauchy interlacing, lower half**: `α_{k + (n - m)} ≤ β_k`. -/
theorem le_eigenvalues_compression (k : Fin m) :
    hT.eigenvalues hn ⟨k + (n - m), by have := le_of_norm_eq hn hm ι hι; omega⟩ ≤
      hS.eigenvalues hm k := by
  have hmn := le_of_norm_eq hn hm ι hι
  set k' : Fin n := ⟨k + (n - m), by omega⟩
  set V := (eigenSpan hS hm ((Finset.Ici k : Finset (Fin m)) : Set (Fin m))).map ι
  set W := eigenSpan hT hn ((Finset.Iic k' : Finset (Fin n)) : Set (Fin n))
  have hV : finrank 𝕜 V = m - k := by
    rw [finrank_map_of_norm_eq ι hι, finrank_eigenSpan, Fin.card_Ici]
  have hW : finrank 𝕜 W = k + (n - m) + 1 := by
    rw [finrank_eigenSpan, Fin.card_Iic]
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_ne_zero_mem_inf V W (by rw [hV, hW, hn]; omega)
  obtain ⟨y, hyV, rfl⟩ := Submodule.mem_map.mp hxV
  have hlow : hT.eigenvalues hn k' * ‖ι y‖ ^ 2 ≤ RCLike.re ⟪ι y, T (ι y)⟫_𝕜 :=
    le_re_inner_of_inner_eq_zero hT hn k' (ι y) fun j hj =>
      inner_eq_zero_of_mem_eigenSpan hT hn hxW (by simpa using hj)
  have hup : RCLike.re ⟪y, S y⟫_𝕜 ≤ hS.eigenvalues hm k * ‖y‖ ^ 2 :=
    re_inner_le_of_inner_eq_zero hS hm k y fun j hj =>
      inner_eq_zero_of_mem_eigenSpan hS hm hyV (by simpa using hj)
  rw [hTS, ← hι y] at hup
  have hpos : 0 < ‖ι y‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right (hlow.trans hup) hpos

end Compression

/-! ### The matrix statement: the top-left corner of a Hermitian matrix -/

section Matrix

open Matrix

variable {r : ℕ}

/-- The `(r + 1) × r` matrix of the inclusion `𝕜^r → 𝕜^{r+1}` (append a zero). -/
def cornerIncl (r : ℕ) : Matrix (Fin (r + 1)) (Fin r) 𝕜 :=
  Matrix.of fun i j => if i = j.castSucc then 1 else 0

lemma cornerIncl_mulVec_castSucc (y : Fin r → 𝕜) (j : Fin r) :
    (cornerIncl r *ᵥ y) j.castSucc = y j := by
  simp [cornerIncl, Matrix.mulVec, dotProduct]

lemma cornerIncl_mulVec_last (y : Fin r → 𝕜) : (cornerIncl r *ᵥ y) (Fin.last r) = 0 := by
  simp [cornerIncl, Matrix.mulVec, dotProduct, Fin.castSucc_ne_last, eq_comm (a := Fin.last r)]

lemma norm_toEuclideanLin_cornerIncl (y : EuclideanSpace 𝕜 (Fin r)) :
    ‖toEuclideanLin (cornerIncl r) y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp [Matrix.toLpLin_apply, cornerIncl_mulVec_castSucc, cornerIncl_mulVec_last]

lemma inner_toEuclideanLin_corner (A : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝕜)
    (y : EuclideanSpace 𝕜 (Fin r)) :
    ⟪y, toEuclideanLin (A.submatrix Fin.castSucc Fin.castSucc) y⟫_𝕜 =
      ⟪toEuclideanLin (cornerIncl r) y,
        toEuclideanLin A (toEuclideanLin (cornerIncl r) y)⟫_𝕜 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  have h1 := cornerIncl_mulVec_castSucc (𝕜 := 𝕜) y.ofLp
  have h2 := cornerIncl_mulVec_last (𝕜 := 𝕜) y.ofLp
  generalize cornerIncl r *ᵥ y.ofLp = z at h1 h2
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, h1, h2, Pi.star_apply, star_zero,
    mul_zero, add_zero, Matrix.submatrix_apply]

/-- **Cauchy interlacing for Hermitian matrices.** Let `A` be an `(r+1) × (r+1)` Hermitian
matrix and `B` its top-left `r × r` corner. With the eigenvalues of both listed in decreasing
order (`Matrix.IsHermitian.eigenvalues₀`), `α_{k+1} ≤ β_k ≤ α_k` for every `k < r`. -/
theorem cauchy_interlacing {A : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝕜} (hA : A.IsHermitian)
    (k : Fin r) :
    hA.eigenvalues₀ ⟨k + 1, by simp⟩ ≤
        (hA.submatrix Fin.castSucc).eigenvalues₀ ⟨k, by simp⟩ ∧
      (hA.submatrix Fin.castSucc).eigenvalues₀ ⟨k, by simp⟩ ≤ hA.eigenvalues₀ ⟨k, by simp⟩ := by
  set hB := hA.submatrix Fin.castSucc
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  have hS := isSymmetric_toEuclideanLin_iff.mpr hB
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin (r + 1))) = Fintype.card (Fin (r + 1)) :=
    finrank_euclideanSpace
  have hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin r)) = Fintype.card (Fin r) :=
    finrank_euclideanSpace
  have hι := norm_toEuclideanLin_cornerIncl (𝕜 := 𝕜) (r := r)
  have hTS := inner_toEuclideanLin_corner A
  set k' : Fin (Fintype.card (Fin r)) := ⟨k, by simp⟩
  constructor
  · have h := le_eigenvalues_compression hT hn hS hm _ hι hTS k'
    have e : hA.eigenvalues₀ = hT.eigenvalues hn := rfl
    rw [e]
    convert h using 2 <;> first | rfl | (ext; simp [k'])
  · have h := eigenvalues_compression_le hT hn hS hm _ hι hTS k'
    exact h

end Matrix

end MellinAveraging.MinorsDensity

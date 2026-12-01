import Mathlib
import MellinAveraging.SAO.EdgeUniversality

/-!
# Weyl's inequality for the paper's matrix and measurability of its edge eigenvalues

The sorted eigenvalues of `G_L = tridiag a paperHop` are `1`-Lipschitz functions of the diagonal
`a` in the sup norm (`eigenvalues₀_tridiag_lipschitz`), by the Courant–Fischer argument:
if `⟪x, T x⟫ ≤ ⟪x, S x⟫ + C‖x‖²` for all `x` then `λ_k(T) ≤ λ_k(S) + C` (`eigenvalues_le_add`).
Hence `a ↦ edgeEigen L a k` is continuous (`continuous_edgeEigen`), and the eigenvalue maps of any
measurable realization of the paper's matrix are measurable (`measurable_edgeEigen_comp`).

The Rayleigh-quotient lemmas of the section `Rayleigh` and `exists_ne_zero_mem_inf` are copied
from `MellinAveraging/MinorsDensity/Interlacing.lean` (Courant–Fischer subspace argument).
-/

open scoped InnerProductSpace
open Module

namespace MellinAveraging.SAO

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


/-- **Weyl / Courant–Fischer comparison**: if `re⟪x, T x⟫ ≤ re⟪x, S x⟫ + C ‖x‖²` for all `x`,
then the `k`-th largest eigenvalues satisfy `λ_k(T) ≤ λ_k(S) + C`. -/
theorem eigenvalues_le_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hS : S.IsSymmetric) {n : ℕ}
    (hn : finrank 𝕜 E = n) {C : ℝ}
    (hC : ∀ x, RCLike.re ⟪x, T x⟫_𝕜 ≤ RCLike.re ⟪x, S x⟫_𝕜 + C * ‖x‖ ^ 2) (k : Fin n) :
    hT.eigenvalues hn k ≤ hS.eigenvalues hn k + C := by
  set V := eigenSpan hT hn ((Finset.Iic k : Finset (Fin n)) : Set (Fin n))
  set W := eigenSpan hS hn ((Finset.Ici k : Finset (Fin n)) : Set (Fin n))
  have hV : finrank 𝕜 V = k + 1 := by
    rw [finrank_eigenSpan]; simp
  have hW : finrank 𝕜 W = n - k := by
    rw [finrank_eigenSpan]; simp
  have hk := k.isLt
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_ne_zero_mem_inf V W (by rw [hV, hW, hn]; omega)
  have h1 : hT.eigenvalues hn k * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜 :=
    le_re_inner_of_inner_eq_zero hT hn k x fun j hj =>
      inner_eq_zero_of_mem_eigenSpan hT hn hxV (by simp; exact hj)
  have h2 : RCLike.re ⟪x, S x⟫_𝕜 ≤ hS.eigenvalues hn k * ‖x‖ ^ 2 :=
    re_inner_le_of_inner_eq_zero hS hn k x fun j hj =>
      inner_eq_zero_of_mem_eigenSpan hS hn hxW (by simp; exact hj)
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have := hC x
  have h3 : hT.eigenvalues hn k * ‖x‖ ^ 2 ≤ (hS.eigenvalues hn k + C) * ‖x‖ ^ 2 := by
    nlinarith
  exact le_of_mul_le_mul_right h3 hpos


/-! ### The paper's matrix: Lipschitz dependence of the sorted eigenvalues on the diagonal -/

open Matrix in
/-- The quadratic forms of `tridiag a b` and `tridiag a' b` differ by `∑_i (a_i - a'_i) x_i²`. -/
lemma inner_tridiag_eq {L : ℕ} (a a' : Fin L → ℝ) (b : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin L)) :
    ⟪x, toEuclideanLin (tridiag a b) x⟫_ℝ =
      ⟪x, toEuclideanLin (tridiag a' b) x⟫_ℝ + ∑ i, (a i - a' i) * x i ^ 2 := by
  have hdiff : tridiag a b = tridiag a' b + diagonal (a - a') := by
    ext i j
    by_cases h : i = j
    · subst h; simp [tridiag]
    · simp [tridiag, h]
  rw [hdiff, map_add, LinearMap.add_apply, inner_add_right]
  congr 1
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : ((toEuclideanLin (diagonal (a - a'))) x).ofLp i = (a i - a' i) * x.ofLp i := by
    simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hc]
  ring

/-- **Weyl's inequality for the paper's matrix**: if `|a_i - a'_i| ≤ ε` for all `i`, then every
sorted eigenvalue moves by at most `ε`. -/
lemma eigenvalues₀_tridiag_le {L : ℕ} (a a' : Fin L → ℝ) {ε : ℝ} (hε : ∀ i, |a i - a' i| ≤ ε)
    (k : Fin (Fintype.card (Fin L))) :
    (isHermitian_tridiag a paperHop).eigenvalues₀ k ≤
      (isHermitian_tridiag a' paperHop).eigenvalues₀ k + ε := by
  refine eigenvalues_le_add
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_tridiag a paperHop))
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_tridiag a' paperHop))
    finrank_euclideanSpace (fun x => ?_) k
  simp only [RCLike.re_to_real]
  rw [inner_tridiag_eq a a' paperHop x, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have : ∑ i, (a i - a' i) * x i ^ 2 ≤ ∑ i, ε * x i ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hε i)) (sq_nonneg _)
  linarith

/-- The sorted eigenvalues of the paper's matrix are `1`-Lipschitz in the diagonal (sup norm),
hence continuous. -/
lemma continuous_eigenvalues₀_tridiag {L : ℕ} (k : Fin (Fintype.card (Fin L))) :
    Continuous fun a : Fin L → ℝ => (isHermitian_tridiag a paperHop).eigenvalues₀ k := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a a' => ?_).continuous
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  have h1 : ∀ i, |a i - a' i| ≤ dist a a' := fun i => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist a a' i
  have h2 : ∀ i, |a' i - a i| ≤ dist a a' := fun i => by
    rw [abs_sub_comm]; exact h1 i
  have e1 := eigenvalues₀_tridiag_le a a' h1 k
  have e2 := eigenvalues₀_tridiag_le a' a h2 k
  rw [abs_le]; constructor <;> linarith

/-- The edge eigenvalues `a ↦ edgeEigen L a k` are continuous in the diagonal. -/
lemma continuous_edgeEigen (L k : ℕ) : Continuous fun a : Fin L → ℝ => edgeEigen L a k := by
  by_cases h : k < L
  · simp only [edgeEigen, h, ↓reduceDIte]
    exact continuous_const.mul (continuous_const.sub (continuous_eigenvalues₀_tridiag _))
  · simp only [edgeEigen, h, ↓reduceDIte]
    exact continuous_const

/-- **Measurability of the edge eigenvalues** of any measurable realization of the matrices. -/
lemma measurable_edgeEigen_comp {Ω : Type*} [MeasurableSpace Ω]
    {A : ∀ L : ℕ, Ω → (Fin L → ℝ)} (hA : ∀ L, Measurable (A L)) (L k : ℕ) :
    Measurable fun ω => edgeEigen L (A L ω) k :=
  (continuous_edgeEigen L k).measurable.comp (hA L)

end MellinAveraging.SAO

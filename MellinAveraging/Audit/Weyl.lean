import MellinAveraging.Literature.RandomMatrix
import MellinAveraging.ZeroMode3

/-!
# Audit: the Weyl / AGZ joint eigenvalue density of the GUE, verbatim

`Literature.WeylGUEEigenvalueDensity` is a *restatement* of a published theorem (symmetric test
functions, arbitrary eigenvalue maps, normalization by `∫ gueWeight`). This file states the
published theorem verbatim and proves that it implies the project's hypothesis.

**Source.** G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), §2.5.1 (definition
of `P_N^{(2)}`, the law of the GUE) and **Theorem 2.5.2** (joint distribution of eigenvalues: GOE
and GUE), eqs. (2.5.2)–(2.5.4). We state the `β = 2` (GUE) half; the `β = 1` (GOE) half is not
used by the project and is not stated.

* `AGZTheorem252GUE` — the verbatim statement.
* `weylGUEEigenvalueDensity_of_agz` — `AGZTheorem252GUE → Literature.WeylGUEEigenvalueDensity`.
* `agz_eq_2_5_4` — the second equality of (2.5.4) at `β = 2` (the explicit value of `N! C̄_N`) is
  *proved* from the project's Mehta integral (`GUE.integral_gueDensity`), so it is not part of the
  hypothesis; it confirms that the normalization in the verbatim statement is the one in AGZ.
* `exists_agzSortedEigenvalues` — the hypothesis is not vacuous: a measurable map to the ordered
  eigenvalues `λ_1(X) ≤ … ≤ λ_N(X)` exists.

**Proof of the reduction.** For any eigenvalue map `ev` and symmetric `f`, `f (ev w) = f (λ(w))`
with `λ(w)` the ordered eigenvalues (two vectors with the same `∏ (X - x_i)` have the same
multiset of entries, and the monotone rearrangement is unique). The ordered density
`N! C̄ 1_{x_1≤…≤x_N} w(x)` is symmetrized over the `N!` orderings: `w = |Δ|² e^{-∑x²/2}` vanishes
on ties, so `∑_σ 1_{x∘σ monotone} w(x) = w(x)` pointwise and `∫ f w = N! ∫_{x_1≤…≤x_N} f w`.
The case `N = 1`, outside the scope of AGZ's definition of `P_N^{(2)}` (`N = 2, 3, …`), is a direct
Gaussian computation (`WeylAudit.integral_comp_ev_one`). Helper lemmas are in the sub-namespace
`MellinAveraging.Audit.WeylAudit`.
-/

open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped ENNReal Nat Real

noncomputable section

namespace MellinAveraging.Audit

open MellinAveraging.Literature

/-! ## The verbatim statement -/

/-- **AGZ Definition 2.5.1**, eq. (2.5.2): the Vandermonde determinant
`Δ(x) = det({x_i^{j-1}}_{i,j=1}^N)` (`= ∏_{i<j} (x_j - x_i)`, `agzVandermonde_eq`). Mathlib's
`Matrix.vandermonde x` has entries `x_i ^ j`, `0 ≤ j < N`, i.e. `x_i^{j-1}` in AGZ's 1-indexing. -/
def agzVandermonde {N : ℕ} (x : Fin N → ℝ) : ℝ := (Matrix.vandermonde x).det

/-- The unnormalized weight of (2.5.3)/(2.5.4): `|Δ(x)|^β ∏_{i=1}^N e^{-β x_i²/4}`. -/
def agzWeight (β : ℕ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  |agzVandermonde x| ^ β * ∏ i, Real.exp (-((β : ℝ) * x i ^ 2) / 4)

/-- AGZ's constant `C̄_N^{(β)}`, defined by the first equality of (2.5.4):
`N! C̄_N^{(β)} = N! (∫_{-∞}^{∞} ⋯ ∫_{-∞}^{∞} |Δ(x)|^β ∏_{i=1}^N e^{-β x_i²/4} dx_i)^{-1}`.
The integral is the Lebesgue integral of a nonnegative function (`lintegral`, valued in
`[0, ∞]`), so no integrability side condition is hidden in the definition. -/
def agzCbar (β N : ℕ) : ℝ≥0∞ :=
  (∫⁻ x : Fin N → ℝ, ENNReal.ofReal (agzWeight β x))⁻¹

/-- The density (2.5.3) of the ordered eigenvalues:
`N! C̄_N^{(β)} 1_{x_1 ≤ ⋯ ≤ x_N} |Δ(x)|^β ∏_{i=1}^N e^{-β x_i²/4}`
(`x_1 ≤ ⋯ ≤ x_N` is `Monotone x` for `x : Fin N → ℝ`). -/
def agzOrderedDensity (β N : ℕ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  (N ! : ℝ≥0∞) * agzCbar β N * Set.indicator {y : Fin N → ℝ | Monotone y} 1 x *
    ENNReal.ofReal (agzWeight β x)

/-- **Anderson–Guionnet–Zeitouni, Theorem 2.5.2, `β = 2` (GUE)**, verbatim.

*Source.* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, CUP
(2010), §2.5.1 and Theorem 2.5.2 (p. 52). Content (paraphrased): for `X` random with law
`P_N^{(β)}`, `β = 1, 2`, the joint distribution of the ordered eigenvalues
`λ_1(X) ≤ ⋯ ≤ λ_N(X)` has, with respect to Lebesgue measure, the density (2.5.3)
`N! C̄_N^{(β)} 1_{x_1≤⋯≤x_N} |Δ(x)|^β ∏_{i=1}^N e^{-βx_i²/4}`, where by (2.5.4)
`N! C̄_N^{(β)} = N! (∫ ⋯ ∫ |Δ(x)|^β ∏_{i=1}^N e^{-βx_i²/4} dx_i)^{-1}
= (2π)^{-N/2} (β/2)^{βN(N-1)/4+N/2} ∏_{j=1}^N Γ(β/2)/Γ(jβ/2)`.

*Conventions, one by one.*
* `P_N^{(2)}` (§2.5.1) is the law of the Hermitian matrix with `X_{ii} = ξ_{i,i}` and
  `X_{ij} = (ξ_{i,j} + i η_{i,j})/√2`, `X_{ji} = (ξ_{i,j} - i η_{i,j})/√2` for `i < j`, where
  `{ξ_{i,j}, η_{i,j}}` are i.i.d. real `N(0,1)`. This is exactly `gueMatrix w` under
  `gaussCoordLaw N` (i.i.d. `N(0,1)` coordinates), with `ξ_{i,j} = w (i, j, 0)`,
  `η_{i,j} = w (i, j, 1)`; the coordinates with `i > j` and `(i, i, 1)` are unused, which does not
  change the law of the matrix. AGZ define `P_N^{(2)}` for `N = 2, 3, …`, hence `2 ≤ N`.
* "The eigenvalues `λ_1(X) ≤ ⋯ ≤ λ_N(X)`": any `lam w : Fin N → ℝ` that lists the eigenvalues of
  `gueMatrix w` with multiplicity (`charpoly = ∏ (X - λ_i)`, `IsEigenvalueVector`) in increasing
  order (`Monotone`). This vector is unique, so the quantifier over `lam` is over a single map;
  it is required to be measurable (it is: `exists_agzSortedEigenvalues`).
* "Has density `p` with respect to Lebesgue measure": the law `(gaussCoordLaw N).map lam` equals
  `volume.withDensity p`, `volume` being Lebesgue measure on `ℝ^N = Fin N → ℝ`.
* `p = agzOrderedDensity 2 N`, i.e. (2.5.3) with `β = 2`, `Δ` as in Definition 2.5.1, and
  `C̄_N^{(2)}` defined by the first equality of (2.5.4) (`agzCbar`). The second equality of
  (2.5.4) (the explicit value) is not assumed; at `β = 2` it is proved in `agz_eq_2_5_4`. -/
def AGZTheorem252GUE : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ lam : GUECoord N → (Fin N → ℝ), Measurable lam →
    (∀ w, Monotone (lam w)) → (∀ w, IsEigenvalueVector (gueMatrix w) (lam w)) →
      (gaussCoordLaw N).map lam =
        (volume : Measure (Fin N → ℝ)).withDensity (agzOrderedDensity 2 N)

/-! Helper lemmas live in the sub-namespace `WeylAudit`. -/
namespace WeylAudit

/-! ## The weight -/

theorem agzVandermonde_eq {N : ℕ} (x : Fin N → ℝ) :
    agzVandermonde x = ∏ i : Fin N, ∏ j ∈ Ioi i, (x j - x i) :=
  Matrix.det_vandermonde x

/-- At `β = 2` the AGZ weight is the project's `gueWeight`. -/
theorem agzWeight_two {N : ℕ} (x : Fin N → ℝ) : agzWeight 2 x = gueWeight N x := by
  rw [agzWeight, gueWeight, sq_abs, agzVandermonde_eq, ← Finset.prod_pow]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => (Finset.prod_pow _ _ _).symm
  · rw [← Real.exp_sum]
    congr 1
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

theorem gueWeight_nonneg (N : ℕ) (x : Fin N → ℝ) : 0 ≤ gueWeight N x := by
  rw [ZeroMode.gueWeight_eq]
  exact mul_nonneg (GUE.gueNorm_pos N).le (GUE.gueDensity_nonneg N x)

theorem integrable_gueWeight (N : ℕ) : Integrable (gueWeight N) := by
  have h := (EdgeBounds.integrable_gueEigDensity N).const_mul (GUE.gueNorm N)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [ZeroMode.gueWeight_eq, EdgeBounds.gueDensity_eq_gueEigDensity]

/-- Mehta's integral, as proved in the project: `∫ gueWeight = Z_N = N! (2π)^{N/2} ∏_{n<N} n!`. -/
theorem integral_gueWeight (N : ℕ) : ∫ x, gueWeight N x = GUE.gueNorm N := by
  simp_rw [ZeroMode.gueWeight_eq]
  rw [integral_const_mul, GUE.integral_gueDensity, mul_one]

theorem agzCbar_two (N : ℕ) : agzCbar 2 N = ENNReal.ofReal (GUE.gueNorm N)⁻¹ := by
  rw [agzCbar]
  simp_rw [agzWeight_two]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gueWeight N)
    (ae_of_all _ (gueWeight_nonneg N)), integral_gueWeight,
    ENNReal.ofReal_inv_of_pos (GUE.gueNorm_pos N)]

/-- Permutation invariance of the squared Vandermonde: `Δ(x ∘ σ) = sign σ · Δ(x)`. -/
theorem agzVandermonde_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    agzVandermonde (x ∘ σ) = (Equiv.Perm.sign σ : ℝ) * agzVandermonde x := by
  rw [agzVandermonde, agzVandermonde, ← Matrix.det_permute]
  rfl

theorem gueWeight_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    gueWeight N (x ∘ σ) = gueWeight N x := by
  rw [← agzWeight_two, ← agzWeight_two, agzWeight, agzWeight, agzVandermonde_comp_perm, abs_mul]
  congr 1
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · exact Equiv.prod_comp σ (fun i => Real.exp (-((2 : ℕ) * x i ^ 2 : ℝ) / 4))

theorem gueWeight_eq_zero_of_not_injective {N : ℕ} {x : Fin N → ℝ}
    (hx : ¬ Function.Injective x) : gueWeight N x = 0 := by
  rw [gueWeight]
  have : ∃ i j : Fin N, i < j ∧ x i = x j := by
    simp only [Function.Injective, not_forall] at hx
    obtain ⟨i, j, hij, hne⟩ := hx
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, hij⟩
    · exact ⟨j, i, h, hij.symm⟩
  obtain ⟨i, j, hlt, heq⟩ := this
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
  exact Finset.prod_eq_zero (Finset.mem_Ioi.2 hlt) (by rw [heq, sub_self]; ring)

/-! ## Symmetrization over the `N!` orderings -/

theorem measurableSet_monotone (N : ℕ) : MeasurableSet {x : Fin N → ℝ | Monotone x} := by
  have : {x : Fin N → ℝ | Monotone x} = ⋂ i : Fin N, ⋂ j : Fin N, {x | i ≤ j → x i ≤ x j} := by
    ext x
    simp [Monotone]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i ≤ j
  · simp only [hij, true_implies]
    exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  · simp [hij]

/-- An injective `x` has exactly one sorting permutation. -/
theorem sum_ite_monotone_comp_perm {N : ℕ} {x : Fin N → ℝ} (hx : Function.Injective x) :
    ∑ σ : Equiv.Perm (Fin N), (if Monotone (x ∘ σ) then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single (Tuple.sort x)]
  · simp [Tuple.monotone_sort]
  · intro σ _ hσ
    split_ifs with hm
    · exact absurd (Equiv.ext fun i =>
        hx (congrFun (Tuple.unique_monotone hm (Tuple.monotone_sort x)) i)) hσ
    · rfl
  · simp

theorem measurePreserving_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ))
      (volume : Measure (Fin N → ℝ)) (volume : Measure (Fin N → ℝ)) :=
  measurePreserving_arrowCongr' (fun _ : Fin N => (volume : Measure ℝ))
    (fun _ : Fin N => (volume : Measure ℝ)) σ.symm (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id _)

theorem arrowCongr'_symm_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ) x = x ∘ σ := rfl

/-- **Symmetrization.** If `F` is integrable, symmetric, and vanishes off the injective vectors,
then `∫ F = N! ∫_{x_1 ≤ ⋯ ≤ x_N} F`. -/
theorem integral_eq_factorial_mul_integral_monotone {N : ℕ} (F : (Fin N → ℝ) → ℝ)
    (hF : Integrable F) (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, F (x ∘ σ) = F x)
    (hzero : ∀ x, ¬ Function.Injective x → F x = 0) :
    ∫ x, F x = (N ! : ℝ) * ∫ x, Set.indicator {y : Fin N → ℝ | Monotone y} F x := by
  set S := {y : Fin N → ℝ | Monotone y}
  have hpt : ∀ x, F x = ∑ σ : Equiv.Perm (Fin N), S.indicator F (x ∘ σ) := by
    intro x
    simp only [Set.indicator_apply, S, Set.mem_ofPred_eq, hsym]
    by_cases hx : Function.Injective x
    · have h1 := sum_ite_monotone_comp_perm hx
      calc F x = F x * ∑ σ : Equiv.Perm (Fin N), (if Monotone (x ∘ σ) then (1 : ℝ) else 0) := by
            rw [h1, mul_one]
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            split_ifs <;> simp
    · simp [hzero x hx]
  have hSF : Integrable (S.indicator F) := hF.indicator (measurableSet_monotone N)
  have hint : ∀ σ : Equiv.Perm (Fin N), Integrable fun x => S.indicator F (x ∘ σ) := by
    intro σ
    have := ((measurePreserving_comp_perm σ).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 hSF
    exact this
  calc ∫ x, F x = ∫ x, ∑ σ : Equiv.Perm (Fin N), S.indicator F (x ∘ σ) :=
        integral_congr_ae (ae_of_all _ hpt)
    _ = ∑ σ : Equiv.Perm (Fin N), ∫ x, S.indicator F (x ∘ σ) :=
        integral_finsetSum _ fun σ _ => hint σ
    _ = ∑ _σ : Equiv.Perm (Fin N), ∫ x, S.indicator F x := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        exact (measurePreserving_comp_perm σ).integral_comp' (S.indicator F)
    _ = (N ! : ℝ) * ∫ x, S.indicator F x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]

/-! ## Eigenvalue vectors are rearrangements of each other -/

theorem roots_prod_X_sub_C_fin {R : Type*} [CommRing R] [IsDomain R] {N : ℕ} (z : Fin N → R) :
    (∏ i, (X - C (z i))).roots = ↑(List.ofFn z) := by
  rw [Finset.prod_eq_multiset_prod,
    show (fun i => X - C (z i)) = (fun a => X - C a) ∘ z from rfl, ← Multiset.map_map,
    Polynomial.roots_multiset_prod_X_sub_C, Fin.univ_val_map]

/-- Two eigenvalue vectors of the same matrix list the same numbers. -/
theorem perm_ofFn_of_isEigenvalueVector {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {x y : Fin N → ℝ}
    (hx : IsEigenvalueVector A x) (hy : IsEigenvalueVector A y) :
    List.Perm (List.ofFn x) (List.ofFn y) := by
  have h := congrArg Polynomial.roots (hx.symm.trans hy)
  rw [roots_prod_X_sub_C_fin (fun i => ((x i : ℝ) : ℂ)),
    roots_prod_X_sub_C_fin (fun i => ((y i : ℝ) : ℂ)), Multiset.coe_eq_coe] at h
  have h2 := h.map Complex.re
  simpa [List.map_ofFn, Function.comp_def] using h2

/-- A list of the same numbers, once sorted, is the monotone one. -/
theorem comp_sort_eq_of_perm {N : ℕ} {x y : Fin N → ℝ} (h : List.Perm (List.ofFn x) (List.ofFn y))
    (hy : Monotone y) : x ∘ Tuple.sort x = y := by
  apply List.ofFn_injective
  refine List.Perm.eq_of_sortedLE (Tuple.monotone_sort x).sortedLE_ofFn hy.sortedLE_ofFn ?_
  exact ((Tuple.sort x).ofFn_comp_perm x).trans h

/-- For symmetric `f`, `f` of any eigenvalue vector equals `f` of the ordered one. -/
theorem symm_apply_eq_of_isEigenvalueVector {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {x y : Fin N → ℝ} (hx : IsEigenvalueVector A x) (hy : IsEigenvalueVector A y)
    (hmono : Monotone y)
    {f : (Fin N → ℝ) → ℝ} (hf : IsSymmetricFun f) : f x = f y := by
  rw [← comp_sort_eq_of_perm (perm_ofFn_of_isEigenvalueVector hx hy) hmono, hf]

/-! ## The ordered eigenvalues -/

/-- The eigenvalues of `gueMatrix w` in increasing order (`eigenvalues₀` lists them
decreasingly). -/
def agzSortedEigenvalues {N : ℕ} (w : GUECoord N) : Fin N → ℝ := fun i =>
  (ZeroMode.isHermitian_gueMatrix w).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm (Fin.rev i))

theorem monotone_agzSortedEigenvalues {N : ℕ} (w : GUECoord N) :
    Monotone (agzSortedEigenvalues w) := by
  intro i j hij
  apply (ZeroMode.isHermitian_gueMatrix w).eigenvalues₀_antitone
  rw [Fin.le_def]
  simp only [Fin.val_cast, Fin.val_rev]
  have := Fin.le_def.1 hij
  omega

theorem measurable_agzSortedEigenvalues (N : ℕ) :
    Measurable (agzSortedEigenvalues : GUECoord N → Fin N → ℝ) :=
  measurable_pi_iff.2 fun _ => (ZeroMode.continuous_eigenvalues₀_gueMatrix _).measurable

theorem isEigenvalueVector_agzSortedEigenvalues {N : ℕ} (w : GUECoord N) :
    IsEigenvalueVector (gueMatrix w) (agzSortedEigenvalues w) := by
  have hA := ZeroMode.isHermitian_gueMatrix w
  unfold IsEigenvalueVector
  rw [hA.charpoly_eq]
  let g : Fin (Fintype.card (Fin N)) → ℂ[X] := fun k => X - C ((hA.eigenvalues₀ k : ℝ) : ℂ)
  exact (Equiv.prod_comp ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm) g).trans
    (Equiv.prod_comp (Fin.revPerm.trans (finCongr (Fintype.card_fin N).symm)) g).symm


/-! ## From the ordered density to symmetric test functions (`N ≥ 2`) -/

theorem measurable_gueWeight (N : ℕ) : Measurable (gueWeight N) := by
  unfold gueWeight
  fun_prop

theorem agzOrderedDensity_two_eq {N : ℕ} (x : Fin N → ℝ) :
    agzOrderedDensity 2 N x = ENNReal.ofReal ((N ! : ℝ) * (GUE.gueNorm N)⁻¹ *
      Set.indicator {y : Fin N → ℝ | Monotone y} (gueWeight N) x) := by
  have hZ := GUE.gueNorm_pos N
  rw [agzOrderedDensity, agzCbar_two, agzWeight_two]
  by_cases hx : Monotone x
  · have hx' : x ∈ {y : Fin N → ℝ | Monotone y} := hx
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx', Pi.one_apply, mul_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
  · have hx' : x ∉ {y : Fin N → ℝ | Monotone y} := hx
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx']
    simp

theorem measurable_agzOrderedDensity_two (N : ℕ) : Measurable (agzOrderedDensity 2 N) := by
  have : agzOrderedDensity 2 N = fun x => ENNReal.ofReal ((N ! : ℝ) * (GUE.gueNorm N)⁻¹ *
      Set.indicator {y : Fin N → ℝ | Monotone y} (gueWeight N) x) :=
    funext agzOrderedDensity_two_eq
  rw [this]
  exact (measurable_const.mul
    ((measurable_gueWeight N).indicator (measurableSet_monotone N))).ennreal_ofReal

/-- The verbatim statement gives the project's formula for the ordered eigenvalues, `N ≥ 2`. -/
theorem integral_comp_sorted_of_agz (h : AGZTheorem252GUE) {N : ℕ} (hN : 2 ≤ N)
    {lam : GUECoord N → (Fin N → ℝ)} (hm : Measurable lam) (hmono : ∀ w, Monotone (lam w))
    (hev : ∀ w, IsEigenvalueVector (gueMatrix w) (lam w))
    {f : (Fin N → ℝ) → ℝ} (hf : Measurable f) (hfb : IsBoundedFun f) (hfs : IsSymmetricFun f) :
    ∫ w, f (lam w) ∂(gaussCoordLaw N) = gueExpect N f := by
  have hZ := GUE.gueNorm_pos N
  set S := {y : Fin N → ℝ | Monotone y}
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, h N hN lam hm hmono hev,
    integral_withDensity_eq_integral_toReal_smul (measurable_agzOrderedDensity_two N)
      (ae_of_all _ fun x => by rw [agzOrderedDensity_two_eq]; exact ENNReal.ofReal_lt_top)]
  have hd : ∀ x, (agzOrderedDensity 2 N x).toReal • f x =
      ((N ! : ℝ) * (GUE.gueNorm N)⁻¹) * S.indicator (fun y => f y * gueWeight N y) x := by
    intro x
    rw [agzOrderedDensity_two_eq, ENNReal.toReal_ofReal, smul_eq_mul]
    · by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        ring
    · exact mul_nonneg (by positivity)
        (Set.indicator_nonneg (fun y _ => gueWeight_nonneg N y) x)
  simp_rw [hd]
  obtain ⟨C, hC⟩ := hfb
  have hFi : Integrable (fun x => f x * gueWeight N x) :=
    (integrable_gueWeight N).bdd_mul hf.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hsym := integral_eq_factorial_mul_integral_monotone (fun x => f x * gueWeight N x) hFi
    (fun σ x => by simp only [hfs σ x, gueWeight_comp_perm])
    (fun x hx => by simp only [gueWeight_eq_zero_of_not_injective hx, mul_zero])
  rw [integral_const_mul, gueExpect, integral_gueWeight, hsym]
  field_simp
  rfl

/-! ## `N = 1` -/

theorem charpoly_fin_one (A : Matrix (Fin 1) (Fin 1) ℂ) : A.charpoly = X - C (A 0 0) := by
  rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]
  rfl

theorem eq_of_isEigenvalueVector_one {A : Matrix (Fin 1) (Fin 1) ℂ} {x : Fin 1 → ℝ}
    (hx : IsEigenvalueVector A x) : ((x 0 : ℝ) : ℂ) = A 0 0 := by
  unfold IsEigenvalueVector at hx
  rw [Fin.prod_univ_one, charpoly_fin_one] at hx
  have := congrArg (fun p : ℂ[X] => p.coeff 0) hx
  simpa using this.symm

/-- `N = 1` (outside AGZ's range `N = 2, 3, …`): the `1 × 1` GUE is `N(0,1)`, and
`gueExpect 1 f = ∫ f(t) e^{-t²/2} dt / √(2π)`. -/
theorem integral_comp_ev_one {f : (Fin 1 → ℝ) → ℝ} (hf : Measurable f)
    {ev : GUECoord 1 → (Fin 1 → ℝ)} (hev : ∀ w, IsEigenvalueVector (gueMatrix w) (ev w)) :
    ∫ w, f (ev w) ∂(gaussCoordLaw 1) = gueExpect 1 f := by
  have hpt : ∀ w, ev w = fun _ => w (0, 0, 0) := by
    intro w
    funext i
    rw [Fin.fin_one_eq_zero i]
    have := eq_of_isEigenvalueVector_one (hev w)
    simp only [gueMatrix, Matrix.of_apply, ite_true] at this
    exact_mod_cast this
  simp_rw [hpt]
  have hc : Measurable fun t : ℝ => (fun _ : Fin 1 => t) :=
    measurable_pi_iff.2 fun _ => measurable_id
  have hmp : MeasurePreserving (fun w : GUECoord 1 => w (0, 0, 0)) (gaussCoordLaw 1)
      (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 × Fin 1 × Fin 2 => gaussianReal 0 1) (0, 0, 0)
  have h1 : ∫ w, f (fun _ => w (0, 0, 0)) ∂(gaussCoordLaw 1) =
      ∫ t, f (fun _ => t) ∂(gaussianReal 0 1) := by
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable (hf.comp hc).aestronglyMeasurable).symm
  have he : ∀ t : ℝ, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t = fun _ => t := by
    intro t
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hw : ∀ t : ℝ, gueWeight 1 (fun _ => t) = Real.exp (-(t ^ 2) / 2) := by
    intro t
    simp [gueWeight]
  have h2 : ∫ x : Fin 1 → ℝ, f x * gueWeight 1 x = ∫ t : ℝ, f (fun _ => t) *
      Real.exp (-(t ^ 2) / 2) := by
    refine ((volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp'
      (fun x : Fin 1 → ℝ => f x * gueWeight 1 x)).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [he, hw]
  have hZ : GUE.gueNorm 1 = Real.sqrt (2 * π) := by
    simp [GUE.gueNorm]
  rw [h1, integral_gaussianReal_eq_integral_smul one_ne_zero, gueExpect, integral_gueWeight, h2,
    hZ, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  ring

end WeylAudit

open WeylAudit

/-- The verbatim hypothesis is not vacuous: the ordered eigenvalue map exists and is measurable. -/
theorem exists_agzSortedEigenvalues (N : ℕ) :
    ∃ lam : GUECoord N → (Fin N → ℝ), Measurable lam ∧ (∀ w, Monotone (lam w)) ∧
      ∀ w, IsEigenvalueVector (gueMatrix w) (lam w) :=
  ⟨agzSortedEigenvalues, measurable_agzSortedEigenvalues N, monotone_agzSortedEigenvalues,
    isEigenvalueVector_agzSortedEigenvalues⟩

/-! ## The explicit constant of (2.5.4) at `β = 2` (proved, not assumed) -/

/-- The right side of the second equality of AGZ (2.5.4):
`(2π)^{-N/2} (β/2)^{βN(N-1)/4 + N/2} ∏_{j=1}^N Γ(β/2)/Γ(jβ/2)`. -/
def agzExplicitConst (β N : ℕ) : ℝ :=
  (2 * π) ^ (-(N : ℝ) / 2) * ((β : ℝ) / 2) ^ ((β : ℝ) * N * (N - 1) / 4 + N / 2) *
    ∏ j ∈ Finset.Icc 1 N, Real.Gamma ((β : ℝ) / 2) / Real.Gamma ((j : ℝ) * β / 2)

theorem WeylAudit.two_pi_rpow_neg_half (N : ℕ) :
    (2 * π) ^ (-(N : ℝ) / 2) = (Real.sqrt (2 * π) ^ N)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), neg_div,
    Real.rpow_neg (by positivity)]
  congr 2
  ring

theorem WeylAudit.prod_Icc_Gamma (N : ℕ) :
    ∏ j ∈ Finset.Icc 1 N, Real.Gamma (j : ℝ) = ∏ n ∈ Finset.range N, (n ! : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]
    congr 1
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]

/-- **AGZ (2.5.4), second equality, at `β = 2`**: `N! C̄_N^{(2)} = (2π)^{-N/2} ∏_{j=1}^N 1/Γ(j)`.
Proved from the project's Mehta integral `∫ |Δ|² e^{-∑x²/2} = N! (2π)^{N/2} ∏_{n<N} n!`
(`GUE.integral_gueDensity`), so the explicit value is not an extra assumption. -/
theorem agz_eq_2_5_4 (N : ℕ) : (N ! : ℝ) * (agzCbar 2 N).toReal = agzExplicitConst 2 N := by
  have hZ := GUE.gueNorm_pos N
  have hs : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  have hp : 0 < ∏ n ∈ Finset.range N, (n ! : ℝ) :=
    Finset.prod_pos fun n _ => by exact_mod_cast n.factorial_pos
  have hF : (0 : ℝ) < N ! := by exact_mod_cast N.factorial_pos
  rw [agzCbar_two, ENNReal.toReal_ofReal (inv_nonneg.2 hZ.le), agzExplicitConst]
  have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have h2 : ∀ j : ℕ, Real.Gamma (((2 : ℕ) : ℝ) / 2) / Real.Gamma ((j : ℝ) * (2 : ℕ) / 2) =
      (Real.Gamma (j : ℝ))⁻¹ := by
    intro j
    rw [h1, Real.Gamma_one, one_div]
    congr 2
    push_cast
    ring
  rw [Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_inv_distrib, prod_Icc_Gamma, h1,
    Real.one_rpow, mul_one]
  rw [two_pi_rpow_neg_half, GUE.gueNorm]
  field_simp

/-! ## The reduction -/

/-- **The project's `WeylGUEEigenvalueDensity` follows from the verbatim AGZ Theorem 2.5.2
(`β = 2`).** -/
theorem weylGUEEigenvalueDensity_of_agz (h : AGZTheorem252GUE) : WeylGUEEigenvalueDensity := by
  intro N hN f hf hfb hfs ev _ hev
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · obtain rfl : N = 1 := by omega
    exact integral_comp_ev_one hf hev
  · have hpt : ∀ w, f (ev w) = f (agzSortedEigenvalues w) := fun w =>
      symm_apply_eq_of_isEigenvalueVector (hev w) (isEigenvalueVector_agzSortedEigenvalues w)
        (monotone_agzSortedEigenvalues w) hfs
    simp_rw [hpt]
    exact integral_comp_sorted_of_agz h hN2 (measurable_agzSortedEigenvalues N)
      monotone_agzSortedEigenvalues isEigenvalueVector_agzSortedEigenvalues hf hfb hfs

end MellinAveraging.Audit

#print axioms MellinAveraging.Audit.weylGUEEigenvalueDensity_of_agz
#print axioms MellinAveraging.Audit.agz_eq_2_5_4
#print axioms MellinAveraging.Audit.exists_agzSortedEigenvalues

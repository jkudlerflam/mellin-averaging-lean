import MellinAveraging.Audit.Quad.ArrayModel
import MellinAveraging.Symmetrize

/-!
# Audit: a GUE array with an exchangeable labelling (`hlaw` + pair law + four-corner law)

The §6 theorems of `Defect/Cov` (`hcov₂_of_JN`, `productCov_of_JN`,
`defect_genus_from_GUE_of_JN`) take, besides `CornerPairLaw` and `CornerQuadLaw`, the exact
one-level law `P.map (ev L) = EdgeBounds.gueEigLaw L` (`hlaw`). `gueEigLaw L` is the *symmetric*
(unordered) eigenvalue law, so `hlaw` constrains the labelling of the eigenvalues: a sorted
labelling does not satisfy it for `L ≥ 2`. Here we show that all three hypotheses hold
simultaneously for one array, given Weyl's formula (`Literature.WeylGUEEigenvalueDensity`, which
follows from AGZ Theorem 2.5.2, `Audit.weylGUEEigenvalueDensity_of_agz`).

## The labelling

`gueMatrix w` never reads the coordinates `w (i,i,1)` (`diagIm w`). They are i.i.d. standard
Gaussians independent of the matrix, and we use them to label the eigenvalues:
`labEv L w = canonEv L w ∘ (Tuple.sort (diagIm w))⁻¹`, i.e. the eigenvalues (in the order of the
fixed measurable eigenvalue map `gueEv`, applied to the coordinates with `w (i,i,1)` erased) listed
in the relative order of `w (0,0,1), …, w (L-1,L-1,1)`. Composing an eigenvalue vector with a
permutation gives an eigenvalue vector, so `labEv L w` lists the eigenvalues of `gueMatrix w` for
every `w` (`isEigenvalueVector_labEv`).

## Exchangeability and the law

For `σ ∈ S_L`, relabelling the coordinates `(i,i,1) ↦ (σ i, σ i, 1)` preserves
`gaussCoordLaw L` (`measurePreserving_permCoord`), fixes `canonEv`, and replaces `diagIm w` by
`diagIm w ∘ σ`; off the null set of ties, `sort (u ∘ σ) = σ⁻¹ * sort u`
(`Tuple.eq_sort_iff`), so `labEv L (T_σ w) = labEv L w ∘ σ` (`labEv_permCoord`). Hence the law
of `labEv L` is permutation invariant (`integral_labEv_comp_perm`), Weyl gives its integrals
against symmetric functions (`integral_labEv_of_symm`), and averaging over `S_L` gives
`(gaussCoordLaw L).map (labEv L) = gueEigLaw L` (`map_labEv`).

## Main results

* `map_labEv`: the law of the exchangeable labelling is `gueEigLaw L` (from Weyl).
* `exists_gueArray_law`: one infinite GUE array (`arrayEvOf labEv`) satisfies `hlaw`, `CornerPairLaw`
  for every pair of corners and `CornerQuadLaw` for every four corners (from Weyl).
-/

open MeasureTheory ProbabilityTheory Polynomial

noncomputable section

namespace MellinAveraging.Audit.Quad

open MellinAveraging.Literature MellinAveraging.Audit MellinAveraging.Symmetrize

/-! ## Eigenvalue vectors under relabelling -/

/-- Relabelling an eigenvalue vector gives an eigenvalue vector. -/
theorem isEigenvalueVector_comp_perm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {x : n → ℝ} (h : IsEigenvalueVector A x) (σ : Equiv.Perm n) :
    IsEigenvalueVector A (x ∘ σ) := by
  unfold IsEigenvalueVector at *
  rw [h]
  exact (Equiv.prod_comp σ fun i => X - C ((x i : ℝ) : ℂ)).symm

/-! ## The unused coordinates and the labelling -/

/-- The coordinates `w (i,i,1)`, which `gueMatrix` does not read. -/
def diagIm {L : ℕ} (w : GUECoord L) : Fin L → ℝ := fun i => w (i, i, 1)

/-- `w` with the coordinates `w (i,i,1)` set to `0`. -/
def cleanCoord {L : ℕ} (w : GUECoord L) : GUECoord L :=
  fun k => if k.1 = k.2.1 ∧ k.2.2 = 1 then 0 else w k

theorem gueMatrix_cleanCoord {L : ℕ} (w : GUECoord L) :
    gueMatrix (cleanCoord w) = gueMatrix w := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [gueMatrix, cleanCoord]
  · by_cases hlt : i < j
    · simp [gueMatrix, cleanCoord, hij, hlt]
    · have hji : j ≠ i := Ne.symm hij
      simp [gueMatrix, cleanCoord, hij, hlt, hji]

theorem measurable_diagIm (L : ℕ) : Measurable (diagIm (L := L)) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem measurable_cleanCoord (L : ℕ) : Measurable (cleanCoord (L := L)) := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases h : k.1 = k.2.1 ∧ k.2.2 = 1
  · simp only [cleanCoord, h, and_self, ite_true]
    exact measurable_const
  · simp only [cleanCoord, h, ite_false]
    exact measurable_pi_apply k

/-- The eigenvalues of `gueMatrix w` in the order of `gueEv`, read from the cleaned coordinates. -/
def canonEv (L : ℕ) (w : GUECoord L) : Fin L → ℝ := gueEv L (cleanCoord w)

theorem measurable_canonEv (L : ℕ) : Measurable (canonEv L) :=
  (measurable_gueEv L).comp (measurable_cleanCoord L)

/-- **The exchangeable labelling**: the eigenvalues of `gueMatrix w` listed in the relative order
of the unused coordinates `w (i,i,1)`. -/
def labEv (L : ℕ) (w : GUECoord L) : Fin L → ℝ :=
  canonEv L w ∘ ⇑(Tuple.sort (diagIm w))⁻¹

theorem isEigenvalueVector_labEv {L : ℕ} (w : GUECoord L) :
    IsEigenvalueVector (gueMatrix w) (labEv L w) := by
  have h := isEigenvalueVector_gueEv (cleanCoord w)
  rw [gueMatrix_cleanCoord] at h
  exact isEigenvalueVector_comp_perm h _

/-- `{u | sort u = τ}` is measurable (`Tuple.eq_sort_iff`). -/
theorem measurableSet_sort_eq {L : ℕ} (τ : Equiv.Perm (Fin L)) :
    MeasurableSet {u : Fin L → ℝ | Tuple.sort u = τ} := by
  have e : {u : Fin L → ℝ | Tuple.sort u = τ} =
      (⋂ i : Fin L, ⋂ j : Fin L, {u : Fin L → ℝ | i ≤ j → u (τ i) ≤ u (τ j)}) ∩
        ⋂ i : Fin L, ⋂ j : Fin L,
          {u : Fin L → ℝ | i < j → u (τ i) = u (τ j) → τ i < τ j} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff]
    exact Iff.rfl
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  · by_cases hij : i ≤ j
    · simp only [hij, true_implies]
      exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · simp only [hij, false_implies, Set.ofPred_true]
      exact MeasurableSet.univ
  · by_cases hij : i < j
    · by_cases hτ : τ i < τ j
      · simp only [hij, hτ, implies_true, Set.ofPred_true]
        exact MeasurableSet.univ
      · simp only [hij, hτ, true_implies, imp_false]
        exact (measurableSet_eq_fun (f := fun u : Fin L → ℝ => u (τ i)) (g := fun u => u (τ j))
          (measurable_pi_apply _) (measurable_pi_apply _)).compl
    · simp only [hij, false_implies, Set.ofPred_true]
      exact MeasurableSet.univ

theorem labEv_apply_eq_sum {L : ℕ} (w : GUECoord L) (i : Fin L) :
    labEv L w i = ∑ τ : Equiv.Perm (Fin L),
      if Tuple.sort (diagIm w) = τ then canonEv L w (τ⁻¹ i) else 0 := by
  rw [Finset.sum_ite_eq]
  simp [labEv]

theorem measurable_labEv (L : ℕ) : Measurable (labEv L) := by
  refine measurable_pi_iff.2 fun i => ?_
  simp_rw [labEv_apply_eq_sum]
  refine Finset.measurable_sum _ fun τ _ => ?_
  exact Measurable.ite ((measurableSet_sort_eq τ).preimage (measurable_diagIm L))
    ((measurable_pi_apply _).comp (measurable_canonEv L)) measurable_const

/-! ## Relabelling the unused coordinates -/

/-- The permutation of the coordinate labels moving `(i,i,1)` to `(σ i, σ i, 1)`. -/
def swapIdx {L : ℕ} (σ : Equiv.Perm (Fin L)) : Equiv.Perm (Fin L × Fin L × Fin 2) where
  toFun k := if k.1 = k.2.1 ∧ k.2.2 = 1 then (σ k.1, σ k.1, 1) else k
  invFun k := if k.1 = k.2.1 ∧ k.2.2 = 1 then (σ⁻¹ k.1, σ⁻¹ k.1, 1) else k
  left_inv := by
    rintro ⟨i, j, c⟩
    by_cases h : i = j ∧ c = 1
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp only [h, ite_false]
  right_inv := by
    rintro ⟨i, j, c⟩
    by_cases h : i = j ∧ c = 1
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp only [h, ite_false]

/-- `T_σ w = w ∘ swapIdx σ`: `(T_σ w)(i,i,1) = w(σ i, σ i, 1)`, all other coordinates fixed. -/
def permCoord {L : ℕ} (σ : Equiv.Perm (Fin L)) : GUECoord L ≃ᵐ GUECoord L :=
  MeasurableEquiv.arrowCongr' (swapIdx σ).symm (MeasurableEquiv.refl ℝ)

theorem permCoord_apply {L : ℕ} (σ : Equiv.Perm (Fin L)) (w : GUECoord L) :
    permCoord σ w = w ∘ swapIdx σ := rfl

theorem measurePreserving_permCoord {L : ℕ} (σ : Equiv.Perm (Fin L)) :
    MeasurePreserving (permCoord σ) (gaussCoordLaw L) (gaussCoordLaw L) :=
  measurePreserving_arrowCongr' (fun _ : Fin L × Fin L × Fin 2 => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1) (swapIdx σ).symm (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id _)

theorem diagIm_permCoord {L : ℕ} (σ : Equiv.Perm (Fin L)) (w : GUECoord L) :
    diagIm (permCoord σ w) = diagIm w ∘ σ := by
  funext i
  simp [diagIm, permCoord_apply, swapIdx]

theorem cleanCoord_permCoord {L : ℕ} (σ : Equiv.Perm (Fin L)) (w : GUECoord L) :
    cleanCoord (permCoord σ w) = cleanCoord w := by
  funext k
  obtain ⟨i, j, c⟩ := k
  by_cases h : i = j ∧ c = 1
  · obtain ⟨rfl, rfl⟩ := h
    simp [cleanCoord]
  · simp only [cleanCoord, permCoord_apply, Function.comp_apply, swapIdx, Equiv.coe_fn_mk, h,
      ite_false]

/-- Off ties, sorting commutes with relabelling: `sort (u ∘ σ) = σ⁻¹ * sort u`. -/
theorem sort_comp_perm {L : ℕ} {u : Fin L → ℝ} (hu : Function.Injective u)
    (σ : Equiv.Perm (Fin L)) : Tuple.sort (u ∘ σ) = σ⁻¹ * Tuple.sort u := by
  symm
  rw [Tuple.eq_sort_iff]
  constructor
  · have e : (u ∘ σ) ∘ ⇑(σ⁻¹ * Tuple.sort u) = u ∘ Tuple.sort u := by
      funext x
      simp
    rw [e]
    exact Tuple.monotone_sort u
  · intro i j hij heq
    exfalso
    have h1 := hu heq
    simp only [Equiv.Perm.mul_apply] at h1
    exact hij.ne ((Tuple.sort u).injective ((σ⁻¹).injective (σ.injective h1)))

theorem labEv_permCoord {L : ℕ} (σ : Equiv.Perm (Fin L)) {w : GUECoord L}
    (hw : Function.Injective (diagIm w)) : labEv L (permCoord σ w) = labEv L w ∘ σ := by
  have hc : canonEv L (permCoord σ w) = canonEv L w := by
    simp only [canonEv, cleanCoord_permCoord]
  funext i
  simp only [labEv, Function.comp_apply, hc, diagIm_permCoord, sort_comp_perm hw, mul_inv_rev,
    inv_inv, Equiv.Perm.mul_apply]

/-! ## Ties are null -/

theorem isProbabilityMeasure_gaussCoordLaw (L : ℕ) : IsProbabilityMeasure (gaussCoordLaw L) := by
  unfold gaussCoordLaw; infer_instance

/-- Two distinct coordinates coincide with probability `0`. -/
theorem gaussCoordLaw_eq_null {L : ℕ} {a b : Fin L × Fin L × Fin 2} (hab : a ≠ b) :
    gaussCoordLaw L {w | w a = w b} = 0 := by
  have := isProbabilityMeasure_gaussCoordLaw L
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hind : iIndepFun (fun k (w : GUECoord L) => w k) (gaussCoordLaw L) :=
    iIndepFun_pi (μ := fun _ : Fin L × Fin L × Fin 2 => gaussianReal 0 1)
      (X := fun _ (x : ℝ) => x) (fun _ => aemeasurable_id)
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
    (measurable_pi_apply b).aemeasurable).1 (hind.indepFun hab)
  have hma : (gaussCoordLaw L).map (fun w => w a) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin L × Fin L × Fin 2 => gaussianReal 0 1) a).map_eq
  have hmb : (gaussCoordLaw L).map (fun w => w b) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin L × Fin L × Fin 2 => gaussianReal 0 1) b).map_eq
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have e : gaussCoordLaw L {w | w a = w b} =
      ((gaussCoordLaw L).map fun w => (w a, w b)) {p : ℝ × ℝ | p.1 = p.2} := by
    rw [Measure.map_apply ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) hD]
    rfl
  have hsl : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := fun x => by
    ext y; simp [eq_comm]
  rw [e, h2, hma, hmb, Measure.prod_apply hD]
  simp_rw [hsl, measure_singleton, lintegral_zero]

/-- The unused diagonal coordinates are a.s. pairwise distinct. -/
theorem ae_injective_diagIm (L : ℕ) :
    ∀ᵐ w ∂gaussCoordLaw L, Function.Injective (diagIm w) := by
  have h : ∀ i j : Fin L, i ≠ j → ∀ᵐ w ∂gaussCoordLaw L, diagIm w i ≠ diagIm w j := by
    intro i j hij
    have hne : ((i, i, 1) : Fin L × Fin L × Fin 2) ≠ (j, j, 1) := by simp [hij]
    rw [ae_iff]
    simpa [diagIm] using gaussCoordLaw_eq_null hne
  have h' : ∀ᵐ w ∂gaussCoordLaw L, ∀ i j : Fin L, i ≠ j → diagIm w i ≠ diagIm w j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun w h => absurd hij h
    · filter_upwards [h i j hij] with w hw _ using hw
  filter_upwards [h'] with w hw
  intro i j hij
  by_contra hne
  exact hw i j hne hij

/-! ## Exchangeability and the law -/

/-- **Exchangeability** of the labelling. -/
theorem integral_labEv_comp_perm {L : ℕ} (σ : Equiv.Perm (Fin L)) (g : (Fin L → ℝ) → ℝ) :
    ∫ w, g (labEv L w ∘ σ) ∂gaussCoordLaw L = ∫ w, g (labEv L w) ∂gaussCoordLaw L := by
  calc ∫ w, g (labEv L w ∘ σ) ∂gaussCoordLaw L
      = ∫ w, g (labEv L (permCoord σ w)) ∂gaussCoordLaw L := by
        refine integral_congr_ae ?_
        filter_upwards [ae_injective_diagIm L] with w hw
        rw [labEv_permCoord σ hw]
    _ = ∫ w, g (labEv L w) ∂gaussCoordLaw L :=
        (measurePreserving_permCoord σ).integral_comp' (fun w => g (labEv L w))

/-- **Weyl** for the labelling: integrals of symmetric bounded measurable functions. -/
theorem integral_labEv_of_symm (hW : WeylGUEEigenvalueDensity) (L : ℕ)
    {f : (Fin L → ℝ) → ℝ} (hf : Measurable f) (hb : IsBoundedFun f) (hs : IsSymmetricFun f) :
    ∫ w, f (labEv L w) ∂gaussCoordLaw L = ∫ y, f y ∂EdgeBounds.gueEigLaw L := by
  have := isProbabilityMeasure_gaussCoordLaw L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hc : ∀ y : Fin 0 → ℝ, f y = f default := fun y => congrArg f (Subsingleton.elim _ _)
    rw [integral_congr_ae (ae_of_all _ fun w => hc (labEv 0 w)),
      integral_congr_ae (ae_of_all _ fun y => hc y), integral_const, integral_const,
      probReal_univ, probReal_univ]
  rw [hW L hL f hf hb hs (labEv L) (measurable_labEv L) isEigenvalueVector_labEv,
    ZeroMode.gueExpect_eq_integral, integral_gueEigLaw]
  simp_rw [mul_comm (f _)]

/-- **The law of the exchangeable labelling is `gueEigLaw L`** (from Weyl). -/
theorem map_labEv (hW : WeylGUEEigenvalueDensity) (L : ℕ) :
    (gaussCoordLaw L).map (labEv L) = EdgeBounds.gueEigLaw L := by
  have hm := measurable_labEv L
  have := isProbabilityMeasure_gaussCoordLaw L
  have : IsProbabilityMeasure ((gaussCoordLaw L).map (labEv L)) :=
    inferInstance
  refine Measure.ext fun A hA => ?_
  rw [← ofReal_measureReal (measure_ne_top _ A), ← ofReal_measureReal (measure_ne_top _ A)]
  congr 1
  rw [← integral_indicator_one hA, ← integral_indicator_one hA,
    integral_map hm.aemeasurable ((measurable_one.indicator hA).aestronglyMeasurable)]
  set g : (Fin L → ℝ) → ℝ := A.indicator 1 with hg
  have hgm : Measurable g := measurable_one.indicator hA
  have hgb : ∀ y, |g y| ≤ 1 := fun y => by
    rw [hg]; by_cases h : y ∈ A <;> simp [h]
  have hsym : ∫ w, g (labEv L w) ∂gaussCoordLaw L =
      ∫ w, symAvg g (labEv L w) ∂gaussCoordLaw L := by
    unfold symAvg
    have hi : ∀ k : PermIdx L,
        Integrable (fun w => g (labEv L w ∘ permOf L k)) (gaussCoordLaw L) := fun k =>
      Integrable.of_bound ((hgm.comp ((measurable_comp_perm _).comp hm)).aestronglyMeasurable) 1
        (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hgb _)
    rw [integral_div, integral_finsetSum _ fun k _ => hi k]
    simp_rw [integral_labEv_comp_perm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (0 : ℝ) < Fintype.card (PermIdx L) := by exact_mod_cast Fintype.card_pos
    field_simp
  have hsb : IsBoundedFun (symAvg g) := ⟨1, fun y => by
    unfold symAvg
    have hc : (0 : ℝ) < Fintype.card (PermIdx L) := by exact_mod_cast Fintype.card_pos
    rw [abs_div, abs_of_pos hc, div_le_one hc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : PermIdx L, |g (y ∘ permOf L k)| ≤ ∑ _k : PermIdx L, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => hgb _
      _ = Fintype.card (PermIdx L) := by simp⟩
  rw [hsym, integral_labEv_of_symm hW L (measurable_symAvg hgm) hsb (symAvg_symm g),
    integral_symAvg_gueEigLaw g (Integrable.of_bound hgm.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hgb y))]

/-! ## One array with all three properties -/

/-- **`hlaw`, `CornerPairLaw` and `CornerQuadLaw` hold simultaneously** (given Weyl) for the
infinite GUE array labelled exchangeably (`arrayEvOf labEv`). -/
theorem exists_gueArray_law (hW : WeylGUEEigenvalueDensity) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ ev : (L : ℕ) → Ω → (Fin L → ℝ), (∀ L, Measurable (ev L)) ∧
        (∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) ∧
        (∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L)) ∧
        ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
          Defect.Cov.CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄) := by
  have hfe : ∀ L (w : GUECoord L), IsEigenvalueVector (gueMatrix w) (labEv L w) :=
    fun _ w => isEigenvalueVector_labEv w
  refine ⟨ArrayCoord, inferInstance, arrayLaw, inferInstance, arrayEvOf labEv,
    measurable_arrayEvOf measurable_labEv, fun L => ?_,
    fun _ _ h => cornerPairLaw_arrayEvOf measurable_labEv hfe h,
    fun _ _ _ _ h₁ h₂ h₃ => cornerQuadLaw_arrayEvOf measurable_labEv hfe h₁ h₂ h₃⟩
  rw [show arrayEvOf labEv L = labEv L ∘ restrictArray L from rfl,
    ← Measure.map_map (measurable_labEv L) (measurable_restrictArray L), map_restrictArray,
    map_labEv hW]

end MellinAveraging.Audit.Quad

#print axioms MellinAveraging.Audit.Quad.map_labEv
#print axioms MellinAveraging.Audit.Quad.exists_gueArray_law

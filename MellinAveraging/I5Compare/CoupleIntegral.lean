import MellinAveraging.I5Compare.CoupleCompare

/-!
# The coupled comparison, integrated (PROOF_I5prime.md §7)

* `map_wMap`, `map_dMap`: the coupling space carries both models
  (`couplingLaw.map wMap = jointLaw diagLaw bondLawW`, `couplingLaw.map dMap = jointLaw diagLaw bondLawDE`).
* `integral_mul_le_sqrt_mul_sqrt`: Cauchy–Schwarz for nonnegative functions.
* **`abs_integral_W_sub_DE_le`**:
  `|E_W 𝔷 - E_DE 𝔷| ≤ ‖deepErr‖_{2,W} + ‖deepErr‖_{2,DE} + ‖e^{2TD} - 1‖₂ (‖𝔷‖_{2,DE} + ‖deepErr‖_{2,DE})`.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

variable {L : ℕ}

/-! ### The coupling realizes both models -/

lemma measurable_wMap : Measurable (wMap (L := L)) := by
  refine measurable_pi_iff.mpr fun s => ?_
  rcases s with i | j
  · exact measurable_pi_apply _
  · show Measurable fun x : Fin L ⊕ Fin L → ℝ => bondW j (x (Sum.inr j))
    unfold bondW; fun_prop

lemma measurable_dMap : Measurable (dMap (L := L)) := by
  refine measurable_pi_iff.mpr fun s => ?_
  rcases s with i | j
  · exact measurable_pi_apply _
  · exact (measurable_chiQuant _).comp (measurable_pi_apply _)

lemma map_bondW (j : Fin L) : (gaussianReal 0 1).map (bondW j) = bondLawW j := by
  have h : bondW j = (fun y => √((j : ℝ) + 1) + y) ∘ (fun r => (1 / 2 : ℝ) * r) := by
    funext r; simp only [bondW, Function.comp]; ring
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, bondLawW]
  congr 1
  · ring
  · ext; simp; norm_num

/-- The lattice-white model on the coupling space. -/
theorem map_wMap : (couplingLaw L).map wMap = jointLaw diagLaw bondLawW := by
  have hf : (wMap : (Fin L ⊕ Fin L → ℝ) → (Fin L ⊕ Fin L → ℝ)) =
      fun x s => (Sum.elim (fun _ : Fin L => (id : ℝ → ℝ)) (fun j : Fin L => bondW j) s) (x s) := by
    funext x s; rcases s with i | j <;> rfl
  rw [hf, couplingLaw, jointLaw, jointLaw, Measure.pi_map_pi]
  · congr 1; funext s; rcases s with i | j
    · simp
    · exact map_bondW j
  · intro s; rcases s with i | j
    · exact measurable_id.aemeasurable
    · exact (by unfold bondW; fun_prop : Measurable (bondW j)).aemeasurable

/-- The Dumitriu–Edelman model on the coupling space. -/
theorem map_dMap : (couplingLaw L).map dMap = jointLaw diagLaw bondLawDE := by
  have hf : (dMap : (Fin L ⊕ Fin L → ℝ) → (Fin L ⊕ Fin L → ℝ)) =
      fun x s => (Sum.elim (fun _ : Fin L => (id : ℝ → ℝ)) (fun j : Fin L => bondD j) s) (x s) := by
    funext x s; rcases s with i | j <;> rfl
  rw [hf, couplingLaw, jointLaw, jointLaw, Measure.pi_map_pi]
  · congr 1; funext s; rcases s with i | j
    · simp
    · exact map_chiQuant_all _
  · intro s; rcases s with i | j
    · exact measurable_id.aemeasurable
    · exact (measurable_chiQuant _).aemeasurable

/-! ### Cauchy–Schwarz -/

lemma integrable_of_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) : Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf2).mono' hf (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]

lemma integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  refine (hf2.add hg2).mono' (hf.mul hg) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

/-- **Cauchy–Schwarz** for nonnegative functions. -/
lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hfL : MemLp f (ENNReal.ofReal 2) μ := by rw [h2]; exact (memLp_two_iff_integrable_sq hf).2 hf2
  have hgL : MemLp g (ENNReal.ofReal 2) μ := by rw [h2]; exact (memLp_two_iff_integrable_sq hg).2 hg2
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hfL hgL
  simp only [Real.rpow_two] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  convert h using 3

lemma integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) : ∫ x, f x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) := by
  have h := integral_mul_le_sqrt_mul_sqrt hf0 (fun _ => zero_le_one) hf
    aestronglyMeasurable_const hf2 (integrable_const _)
  simpa using h

/-! ### The integrated comparison -/

lemma measurable_thermProd_randTri' {n : ℕ} (τ : Fin n → ℝ) (c : ℝ) :
    Measurable fun y : Fin L ⊕ Fin L → ℝ => thermProd τ c (randTri y) :=
  measurable_thermProd_comp τ c continuous_randTri

/-- **The coupled comparison**: `|E_W 𝔷 - E_DE 𝔷|` is bounded by the `L²` norms of the
localization errors, of `e^{2TD} - 1` (`D = edgeDev a`) and of the DE thermal product. -/
theorem abs_integral_W_sub_DE_le {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) {a : ℝ}
    (ha : 0 ≤ a)
    (hW2 : Integrable (fun y => deepErr τ c (randTri (L := L) y) ^ 2) (jointLaw diagLaw bondLawW))
    (hD2 : Integrable (fun y => deepErr τ c (randTri (L := L) y) ^ 2) (jointLaw diagLaw bondLawDE))
    (hZ2 : Integrable (fun y => thermProd τ c (randTri (L := L) y) ^ 2) (jointLaw diagLaw bondLawDE))
    (hZW : Integrable (fun y => thermProd τ c (randTri (L := L) y)) (jointLaw diagLaw bondLawW))
    (hE2 : Integrable (fun x => (Real.exp (2 * (∑ b, τ b) * edgeDev a x) - 1) ^ 2)
      (couplingLaw L)) :
    |(∫ y, thermProd τ c (randTri (L := L) y) ∂(jointLaw diagLaw bondLawW)) -
        ∫ y, thermProd τ c (randTri (L := L) y) ∂(jointLaw diagLaw bondLawDE)| ≤
      √(∫ y, deepErr τ c (randTri (L := L) y) ^ 2 ∂(jointLaw diagLaw bondLawW)) +
        √(∫ y, deepErr τ c (randTri (L := L) y) ^ 2 ∂(jointLaw diagLaw bondLawDE)) +
        √(∫ x, (Real.exp (2 * (∑ b, τ b) * edgeDev a x) - 1) ^ 2 ∂(couplingLaw L)) *
          (√(∫ y, thermProd τ c (randTri (L := L) y) ^ 2 ∂(jointLaw diagLaw bondLawDE)) +
            √(∫ y, deepErr τ c (randTri (L := L) y) ^ 2 ∂(jointLaw diagLaw bondLawDE))) := by
  set μ := couplingLaw L
  set Z : (Fin L ⊕ Fin L → ℝ) → ℝ := fun y => thermProd τ c (randTri (L := L) y) with hZdef
  set d : (Fin L ⊕ Fin L → ℝ) → ℝ := fun y => deepErr τ c (randTri (L := L) y) with hddef
  set e : (Fin L ⊕ Fin L → ℝ) → ℝ := fun x => Real.exp (2 * (∑ b, τ b) * edgeDev a x) - 1
    with hedef
  have hZm : Measurable Z := measurable_thermProd_randTri' τ c
  have hdm : Measurable d := measurable_deepErr_randTri τ c
  have hem : Measurable e := by
    have := measurable_edgeDev L a
    simp only [hedef]; fun_prop
  have hT : 0 ≤ ∑ b, τ b := Finset.sum_nonneg fun b _ => hτ b
  have he0 : ∀ x, 0 ≤ e x := fun x => by
    have := Real.one_le_exp (by have := edgeDev_nonneg ha x; positivity :
      (0 : ℝ) ≤ 2 * (∑ b, τ b) * edgeDev a x)
    simp only [hedef]; linarith
  have hd0 : ∀ y, 0 ≤ d y := fun y => abs_nonneg _
  have hZ0 : ∀ y, 0 ≤ Z y := fun y => thermProd_nonneg τ c (randTri_transpose y)
  -- transport to the coupling space
  have hwm := measurable_wMap (L := L)
  have hdmap := measurable_dMap (L := L)
  have tW : ∀ F : (Fin L ⊕ Fin L → ℝ) → ℝ, Measurable F →
      ∫ y, F y ∂(jointLaw diagLaw bondLawW) = ∫ x, F (wMap x) ∂μ := fun F hF => by
    rw [← map_wMap, integral_map hwm.aemeasurable hF.aestronglyMeasurable]
  have tD : ∀ F : (Fin L ⊕ Fin L → ℝ) → ℝ, Measurable F →
      ∫ y, F y ∂(jointLaw diagLaw bondLawDE) = ∫ x, F (dMap x) ∂μ := fun F hF => by
    rw [← map_dMap, integral_map hdmap.aemeasurable hF.aestronglyMeasurable]
  have iW : ∀ F : (Fin L ⊕ Fin L → ℝ) → ℝ, Measurable F →
      Integrable F (jointLaw diagLaw bondLawW) → Integrable (fun x => F (wMap x)) μ :=
    fun F hF h => by
      rw [← map_wMap] at h
      exact (integrable_map_measure hF.aestronglyMeasurable hwm.aemeasurable).1 h
  have iD : ∀ F : (Fin L ⊕ Fin L → ℝ) → ℝ, Measurable F →
      Integrable F (jointLaw diagLaw bondLawDE) → Integrable (fun x => F (dMap x)) μ :=
    fun F hF h => by
      rw [← map_dMap] at h
      exact (integrable_map_measure hF.aestronglyMeasurable hdmap.aemeasurable).1 h
  have hW2' := iW _ (hdm.pow_const 2) hW2
  have hD2' := iD _ (hdm.pow_const 2) hD2
  have hZ2' := iD _ (hZm.pow_const 2) hZ2
  have hZW' := iW _ hZm hZW
  have mdW : AEStronglyMeasurable (fun x => d (wMap x)) μ := (hdm.comp hwm).aestronglyMeasurable
  have mdD : AEStronglyMeasurable (fun x => d (dMap x)) μ := (hdm.comp hdmap).aestronglyMeasurable
  have mZD : AEStronglyMeasurable (fun x => Z (dMap x)) μ := (hZm.comp hdmap).aestronglyMeasurable
  have me : AEStronglyMeasurable e μ := hem.aestronglyMeasurable
  have hZD' : Integrable (fun x => Z (dMap x)) μ := integrable_of_integrable_sq mZD hZ2'
  have hdW1 : Integrable (fun x => d (wMap x)) μ := integrable_of_integrable_sq mdW hW2'
  have hdD1 : Integrable (fun x => d (dMap x)) μ := integrable_of_integrable_sq mdD hD2'
  have heZ : Integrable (fun x => e x * Z (dMap x)) μ := integrable_mul_of_sq me mZD hE2 hZ2'
  have hed : Integrable (fun x => e x * d (dMap x)) μ := integrable_mul_of_sq me mdD hE2 hD2'
  rw [tW Z hZm, tD Z hZm, tW _ (hdm.pow_const 2), tD _ (hdm.pow_const 2), tD _ (hZm.pow_const 2),
    ← integral_sub hZW' hZD']
  -- pointwise bound and integration
  have hpt : ∀ x, |Z (wMap x) - Z (dMap x)| ≤
      d (wMap x) + d (dMap x) + (e x * Z (dMap x) + e x * d (dMap x)) := fun x => by
    have := abs_thermProd_couple_le hτ c ha x
    simp only [hZdef, hddef, hedef]
    linarith [mul_add (Real.exp (2 * (∑ b, τ b) * edgeDev a x) - 1)
      (thermProd τ c (randTri (dMap x))) (deepErr τ c (randTri (dMap x)))]
  have hI1 : Integrable (fun x => d (wMap x) + d (dMap x)) μ := hdW1.add hdD1
  have hI2 : Integrable (fun x => e x * Z (dMap x) + e x * d (dMap x)) μ := heZ.add hed
  have hint : |∫ x, (Z (wMap x) - Z (dMap x)) ∂μ| ≤
      ∫ x, (d (wMap x) + d (dMap x) + (e x * Z (dMap x) + e x * d (dMap x))) ∂μ := by
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => abs_nonneg _)
      (hI1.add hI2) (Filter.Eventually.of_forall hpt))
  rw [integral_add hI1 hI2, integral_add hdW1 hdD1, integral_add heZ hed] at hint
  have c1 := integral_le_sqrt_integral_sq (fun x => hd0 (wMap x)) mdW hW2'
  have c2 := integral_le_sqrt_integral_sq (fun x => hd0 (dMap x)) mdD hD2'
  have c3 := integral_mul_le_sqrt_mul_sqrt he0 (fun x => hZ0 (dMap x)) me mZD hE2 hZ2'
  have c4 := integral_mul_le_sqrt_mul_sqrt he0 (fun x => hd0 (dMap x)) me mdD hE2 hD2'
  refine hint.trans ?_
  rw [mul_add]
  linarith

end MellinAveraging.I5Compare

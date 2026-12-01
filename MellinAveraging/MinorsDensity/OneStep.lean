import MellinAveraging.MinorsDensity.Jacobian

/-!
# The one-step law of nested GUE corners (Dixon–Anderson, `β = 2`)

Let `μ_0 < ⋯ < μ_{r-1}` be fixed. If `q_0, …, q_{r-1}` are i.i.d. `Exp(1)` and `a ∼ N(0,1)` is
independent of them, then the point `λ` of the interlacing chamber with Dixon–Anderson image
`(q, a)` (equivalently: the roots of the secular polynomial) has density
`p(λ | μ) = (2π)^{-1/2} Δ(λ) / Δ(μ) · exp(-(∑ λ_j² - ∑ μ_i²)/2)` on the chamber
`λ_0 < μ_0 < λ_1 < ⋯ < μ_{r-1} < λ_r`.

In the random-matrix application (`Secular.lean`) `q_i = |w_i|²` with `w = U† v` the column
added to `G_r` written in the eigenbasis of `G_r`, and `a` the new diagonal entry; for the GUE
normalization `E|v_i|² = 1`, `a ∼ N(0,1)`, the `|w_i|²` are i.i.d. `Exp(1)`.

Main results:
* `map_daMap_stepLaw`: the push-forward of `p(· | μ) dλ` under the Dixon–Anderson map is
  `Exp(1)^{⊗ r} ⊗ N(0,1)`.
* `map_eq_stepLaw`: any random point of the chamber whose Dixon–Anderson image has law
  `Exp(1)^{⊗ r} ⊗ N(0,1)` has law `p(· | μ) dλ`.
* `lintegral_stepDensity`: the Dixon–Anderson integral `∫_{chamber} p(λ | μ) dλ = 1`.
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

namespace MellinAveraging.MinorsDensity

noncomputable section

variable {r : ℕ}

/-! ### Products of one-variable densities -/

/-- Fubini for a product of one-variable functions on `ℝ^n` (lower Lebesgue integral). -/
theorem lintegral_fin_prod_eq_prod {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    {f : Fin n → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ t, f i t ∂(μ i) := by
  induction n with
  | zero => simp [Measure.pi_univ]
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin n → ℝ => ∏ x, f x.succ (y x))
      (hf 0).aemeasurable
      (Finset.measurable_prod _ fun (j : Fin n) _ =>
        (hf j.succ).comp (measurable_pi_apply j)).aemeasurable,
      ih fun i => hf i.succ]

/-- A product of measures with densities is the product measure with the product density. -/
theorem pi_withDensity {n : ℕ} {ν : Fin n → Measure ℝ} [∀ i, SigmaFinite (ν i)]
    {f : Fin n → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((ν i).withDensity (f i))] :
    Measure.pi (fun i => (ν i).withDensity (f i)) =
      (Measure.pi ν).withDensity (fun x => ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_fin_prod_eq_prod hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-! ### The law of `(q, a)` -/

/-- The marginal laws: `Exp(1)` for the first `r` coordinates, `N(0,1)` for the last. -/
def qaMarginal (r : ℕ) : Fin (r + 1) → Measure ℝ :=
  Fin.snoc (α := fun _ => Measure ℝ) (fun _ => expMeasure 1) (gaussianReal 0 1)

/-- **The law of `(q, a)`**: `q_i` i.i.d. `Exp(1)`, `a ∼ N(0,1)`, all independent. -/
def qaLaw (r : ℕ) : Measure (Fin (r + 1) → ℝ) := Measure.pi (qaMarginal r)

instance isProbabilityMeasure_qaMarginal (i : Fin (r + 1)) :
    IsProbabilityMeasure (qaMarginal r i) := by
  induction i using Fin.lastCases with
  | last => simp only [qaMarginal, Fin.snoc_last]; infer_instance
  | cast i =>
    simp only [qaMarginal, Fin.snoc_castSucc]
    exact isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure (qaLaw r) := by
  unfold qaLaw; infer_instance

/-- The density of `qaLaw` on `(0, ∞)^r × ℝ`. -/
def qaDensity (x : Fin (r + 1) → ℝ) : ℝ :=
  (∏ i : Fin r, Real.exp (-x i.castSucc)) * gaussianPDFReal 0 1 (x (Fin.last r))

lemma qaDensity_nonneg (x : Fin (r + 1) → ℝ) : 0 ≤ qaDensity x :=
  mul_nonneg (prod_nonneg fun i _ => (Real.exp_pos _).le) (gaussianPDFReal_nonneg _ _ _)

lemma measurable_qaDensity : Measurable (qaDensity (r := r)) := by
  unfold qaDensity
  refine Measurable.mul (Finset.measurable_prod _ fun i _ => ?_) ?_
  · exact Real.measurable_exp.comp (measurable_pi_apply _).neg
  · exact (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply _)

lemma expMeasure_one_eq :
    expMeasure 1 = (volume.restrict (Ioi 0)).withDensity
      (fun t => ENNReal.ofReal (Real.exp (-t))) := by
  have h1 : (fun t => exponentialPDF 1 t) =
      (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) := by
    funext t
    rw [exponentialPDF_eq]
    by_cases ht : 0 ≤ t
    · simp [ht, Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
    · simp [ht, Set.indicator_of_notMem (fun h => ht (Set.mem_Ici.mp h))]
  have h2 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [h2, show exponentialPDF 1 = fun t => exponentialPDF 1 t from rfl, h1,
    withDensity_indicator measurableSet_Ici, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

lemma gaussianReal_zero_one_eq :
    gaussianReal 0 1 = volume.withDensity (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rfl

/-- `qaLaw` has density `qaDensity` with respect to Lebesgue measure on `(0, ∞)^r × ℝ`. -/
theorem qaLaw_eq :
    qaLaw r = (volume.restrict (posOrthant r)).withDensity
      (fun x => ENNReal.ofReal (qaDensity x)) := by
  set S : Fin (r + 1) → Set ℝ := Fin.snoc (α := fun _ => Set ℝ) (fun _ => Ioi 0) univ
  set f : Fin (r + 1) → ℝ → ℝ≥0∞ := Fin.snoc (α := fun _ => ℝ → ℝ≥0∞)
    (fun _ t => ENNReal.ofReal (Real.exp (-t))) (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t))
  have hf : ∀ i, Measurable (f i) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [f, Fin.snoc_last]
      exact ENNReal.measurable_ofReal.comp (measurable_gaussianPDFReal 0 1)
    | cast i =>
      simp only [f, Fin.snoc_castSucc]
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)
  have hmarg : qaMarginal r = fun i => (volume.restrict (S i)).withDensity (f i) := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [qaMarginal, S, f, Fin.snoc_last, Measure.restrict_univ]
      exact gaussianReal_zero_one_eq
    | cast i =>
      simp only [qaMarginal, S, f, Fin.snoc_castSucc]
      exact expMeasure_one_eq
  haveI : ∀ i, SigmaFinite ((volume.restrict (S i)).withDensity (f i)) := by
    intro i
    rw [← congrFun hmarg i]
    infer_instance
  have hS : Set.univ.pi S = posOrthant r := by
    ext x
    simp only [Set.mem_univ_pi, posOrthant, Set.mem_setOf_eq, Fin.forall_fin_succ', S,
      Fin.snoc_castSucc, Fin.snoc_last, Set.mem_Ioi, Set.mem_univ, and_true]
  rw [qaLaw, hmarg, pi_withDensity hf, ← Measure.restrict_pi_pi, hS, ← volume_pi]
  congr 1
  funext x
  rw [Fin.prod_univ_castSucc, qaDensity, ENNReal.ofReal_mul (prod_nonneg fun i _ =>
    (Real.exp_pos _).le), ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  simp [f]

/-! ### The transition density -/

/-- **The one-step transition density** of nested GUE corners:
`p(λ | μ) = (2π)^{-1/2} Δ(λ)/Δ(μ) · exp(-(∑ λ_j² - ∑ μ_i²)/2)`. -/
def stepDensity (μ : Fin r → ℝ) (lam : Fin (r + 1) → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * (vdm lam / vdm μ) *
    Real.exp (-(∑ j, lam j ^ 2 - ∑ i, μ i ^ 2) / 2)

/-- The transition law: density `p(· | μ)` on the interlacing chamber. -/
def stepLaw (μ : Fin r → ℝ) : Measure (Fin (r + 1) → ℝ) :=
  (volume.restrict (chamber μ)).withDensity fun lam => ENNReal.ofReal (stepDensity μ lam)

lemma measurableSet_chamber (μ : Fin r → ℝ) : MeasurableSet (chamber μ) := by
  have : chamber μ = ⋂ i : Fin r,
      ({lam : Fin (r + 1) → ℝ | lam i.castSucc < μ i} ∩ {lam | μ i < lam i.succ}) := by
    ext lam; simp [chamber]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_lt (measurable_pi_apply _) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply _))

lemma stepDensity_eq {μ : Fin r → ℝ} (hμ : StrictMono μ) {lam : Fin (r + 1) → ℝ}
    (hlam : lam ∈ chamber μ) :
    stepDensity μ lam = |(daDeriv μ lam).det| * qaDensity (daMap μ lam) := by
  rw [abs_det_daDeriv_of_mem hμ hlam, qaDensity, gaussianPDFReal]
  simp only [daMap_castSucc, daMap_last, NNReal.coe_one, mul_one, sub_zero]
  have htr := sum_sq_eq hμ.injective lam
  have hexp : Real.exp (-(∑ j, lam j ^ 2 - ∑ i, μ i ^ 2) / 2) =
      (∏ i, Real.exp (-qOf μ lam i)) * Real.exp (-aOf μ lam ^ 2 / 2) := by
    rw [← Real.exp_sum, ← Real.exp_add, htr]
    congr 1
    rw [Finset.sum_neg_distrib]
    ring
  rw [stepDensity, hexp]
  ring

lemma differentiable_daMap (μ : Fin r → ℝ) : Differentiable ℝ (daMap μ) :=
  fun lam => (hasFDerivAt_daMap μ lam).differentiableAt

lemma measurable_daMap (μ : Fin r → ℝ) : Measurable (daMap μ) :=
  (differentiable_daMap μ).continuous.measurable

/-- `(ν.withDensity (g ∘ Φ)).map Φ = (ν.map Φ).withDensity g`. -/
lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {Φ : α → β} (hΦ : Measurable Φ) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (ν.withDensity (g ∘ Φ)).map Φ = (ν.map Φ).withDensity g := by
  ext s hs
  rw [Measure.map_apply hΦ hs, withDensity_apply _ (hΦ hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hΦ]
  rfl

/-- **The Dixon–Anderson change of variables.** The push-forward of the transition law under
`λ ↦ (q(λ), a(λ))` is `Exp(1)^{⊗ r} ⊗ N(0,1)`. -/
theorem map_daMap_stepLaw {μ : Fin r → ℝ} (hμ : StrictMono μ) :
    (stepLaw μ).map (daMap μ) = qaLaw r := by
  have hC := measurableSet_chamber μ
  have hderiv : ∀ lam ∈ chamber μ,
      HasFDerivWithinAt (daMap μ) (daDeriv μ lam) (chamber μ) lam :=
    fun lam _ => (hasFDerivAt_daMap μ lam).hasFDerivWithinAt
  have hinj := injOn_daMap (μ := μ) hμ.injective
  have hJ := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure (Fin (r + 1) → ℝ))
    hC.nullMeasurableSet hderiv hinj
  rw [image_daMap_chamber hμ] at hJ
  have hΦ := measurable_daMap μ
  have hg : Measurable fun x : Fin (r + 1) → ℝ => ENNReal.ofReal (qaDensity x) :=
    ENNReal.measurable_ofReal.comp measurable_qaDensity
  have hdet := aemeasurable_ofReal_abs_det_fderivWithin (volume : Measure (Fin (r + 1) → ℝ))
    hC hderiv
  have hstep : stepLaw μ = ((volume.restrict (chamber μ)).withDensity
      fun lam => ENNReal.ofReal |(daDeriv μ lam).det|).withDensity
        ((fun x => ENNReal.ofReal (qaDensity x)) ∘ daMap μ) := by
    rw [← withDensity_mul₀ hdet (hg.comp hΦ).aemeasurable, stepLaw]
    refine withDensity_congr_ae ((ae_restrict_iff' hC).mpr
      (Filter.Eventually.of_forall fun lam hlam => ?_))
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [stepDensity_eq hμ hlam, ENNReal.ofReal_mul (abs_nonneg _)]
  rw [hstep, map_withDensity_comp hΦ hg, hJ, qaLaw_eq]

lemma stepLaw_restrict (μ : Fin r → ℝ) : (stepLaw μ).restrict (chamber μ) = stepLaw μ := by
  rw [stepLaw, restrict_withDensity (measurableSet_chamber μ),
    Measure.restrict_restrict (measurableSet_chamber μ), Set.inter_self]

/-- The transition law is a probability measure. -/
theorem isProbabilityMeasure_stepLaw {μ : Fin r → ℝ} (hμ : StrictMono μ) :
    IsProbabilityMeasure (stepLaw μ) := by
  constructor
  have h := congrArg (fun ν : Measure (Fin (r + 1) → ℝ) => ν univ) (map_daMap_stepLaw hμ)
  simp only [Measure.map_apply (measurable_daMap μ) MeasurableSet.univ, Set.preimage_univ,
    measure_univ] at h
  exact h

/-- **The Dixon–Anderson integral**:
`∫_{λ_0 < μ_0 < ⋯ < μ_{r-1} < λ_r} (2π)^{-1/2} Δ(λ)/Δ(μ) e^{-(∑λ² - ∑μ²)/2} dλ = 1`. -/
theorem lintegral_stepDensity {μ : Fin r → ℝ} (hμ : StrictMono μ) :
    ∫⁻ lam in chamber μ, ENNReal.ofReal (stepDensity μ lam) = 1 := by
  have h := (isProbabilityMeasure_stepLaw hμ).measure_univ
  rwa [stepLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

/-- **The one-step law.** Let `X` be a random vector with law `Exp(1)^{⊗ r} ⊗ N(0,1)` and let
`Λ` be a random point of the interlacing chamber whose Dixon–Anderson image is `X`
(i.e. `Λ` lists the roots of the secular polynomial of `X`). Then `Λ` has density
`p(· | μ)`. -/
theorem map_eq_stepLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Fin r → ℝ}
    (hμ : StrictMono μ) {X Λ : Ω → Fin (r + 1) → ℝ} (hX : Measurable X)
    (hlaw : P.map X = qaLaw r) (hΛ : ∀ ω, Λ ω ∈ chamber μ)
    (hΛX : ∀ ω, daMap μ (Λ ω) = X ω) :
    Measurable Λ ∧ P.map Λ = stepLaw μ := by
  have hC := measurableSet_chamber μ
  have hderiv : ∀ lam ∈ chamber μ,
      HasFDerivWithinAt (daMap μ) (daDeriv μ lam) (chamber μ) lam :=
    fun lam _ => (hasFDerivAt_daMap μ lam).hasFDerivWithinAt
  have he := measurableEmbedding_of_fderivWithin hC hderiv (injOn_daMap (μ := μ) hμ.injective)
  set Λ' : Ω → chamber μ := fun ω => ⟨Λ ω, hΛ ω⟩
  have hcomp : (chamber μ).domRestrict (daMap μ) ∘ Λ' = X := funext fun ω => hΛX ω
  have hΛ'm : Measurable Λ' := he.measurable_comp_iff.mp (hcomp ▸ hX)
  have hΛm : Measurable Λ := measurable_subtype_coe.comp hΛ'm
  refine ⟨hΛm, ?_⟩
  have h1 : (P.map Λ').map ((chamber μ).domRestrict (daMap μ)) = P.map X := by
    rw [Measure.map_map he.measurable hΛ'm, hcomp]
  have h2 : (Measure.comap Subtype.val (stepLaw μ)).map ((chamber μ).domRestrict (daMap μ)) =
      (stepLaw μ).map (daMap μ) := by
    conv_rhs => rw [← stepLaw_restrict, ← map_comap_subtype_coe hC]
    rw [Measure.map_map (measurable_daMap μ) measurable_subtype_coe]
    rfl
  have h3 : P.map Λ' = Measure.comap Subtype.val (stepLaw μ) := by
    have := he.comap_map (P.map Λ')
    rw [h1, hlaw, ← map_daMap_stepLaw hμ, ← h2, he.comap_map] at this
    exact this.symm
  rw [show Λ = Subtype.val ∘ Λ' from rfl, ← Measure.map_map measurable_subtype_coe hΛ'm, h3,
    map_comap_subtype_coe hC, stepLaw_restrict]

end

end MellinAveraging.MinorsDensity

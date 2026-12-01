import MellinAveraging.Minors.JNBridge
import MellinAveraging.Minors.GUECov

/-!
# Row/column envelopes, gauges, one-level identities and the array model

* **Gauges.** The correlation identities are invariant under the gauge `K(s,t) ↦ h(s) K(s,t)/h'(t)`
  (`TwoLevelCorrelation.gauge`, `OneLevelCorrelation.gauge`).
* **Row/column envelopes.** For the GUE minors the lower block `K₂₁(y,x)` decays only
  polynomially in `x` and `y` beyond the edges, while the rows of `K₁₁, K₁₂` (in `x`) and the
  columns of `K₂₂, K₁₂` (in `y`) decay like Gaussians. The natural bounds are therefore
  `|K(z,w)| ≤ √R(z) √C(w)` with separate row and column envelopes; in every Leibniz term each point
  appears once as a row and once as a column, so the effective one-point weight is `√(R C)`.
  The gauge `h = (C/R)^{1/4}` turns row/column bounds into symmetric bounds with envelope
  `m = √(R C)` (`abs_gaugeK_le`), so all of `ContinuumCov` applies unchanged.
* **One-level identities** follow from the two-level one with an empty second (or first) set of
  points (`oneLevel₁_of_twoLevel`, `oneLevel₂_of_twoLevel`).
* **The array model** (`CornerPairLaw`): the joint law of the eigenvalues of two corners of the
  array is that of the corner and full eigenvalues under `gaussCoordLaw` — the definition of one
  GUE array; under it the cited identity transfers to the array (`TwoLevelCorrelation.transfer`).
-/

open MeasureTheory Finset Matrix
open MellinAveraging.Literature

namespace MellinAveraging.Minors

/-! ## Gauges -/

/-- The gauge transformation `h(s) K(s,t) / h'(t)`. -/
noncomputable def gaugeK (h h' : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ := h s * K s t / h' t

lemma det_crossMat_gauge {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (hh : ∀ s, h s ≠ 0) (x : ι → ℝ) :
    (crossMat (gaugeK h h K) x x).det = (crossMat K x x).det := by
  rw [det_apply', det_apply']
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [crossMat, of_apply, gaugeK]
  rw [prod_div_distrib, prod_mul_distrib, Equiv.prod_comp σ (fun i => h (x i))]
  have : ∏ i, h (x i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hh _
  field_simp

theorem TwoLevelCorrelation.gauge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r r' : ℕ}
    {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ} {K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ}
    {A₁ A₂ : (ℝ → ℝ) → Prop} (h12 : TwoLevelCorrelation μ lam lam' K₁₁ K₁₂ K₂₁ K₂₂ A₁ A₂)
    (h₁ h₂ : ℝ → ℝ) (hh₁ : ∀ s, h₁ s ≠ 0) (hh₂ : ∀ s, h₂ s ≠ 0) :
    TwoLevelCorrelation μ lam lam' (gaugeK h₁ h₁ K₁₁) (gaugeK h₁ h₂ K₁₂) (gaugeK h₂ h₁ K₂₁)
      (gaugeK h₂ h₂ K₂₂) A₁ A₂ := by
  intro ι κ _ _ _ _ F G hF hG
  obtain ⟨hi, he⟩ := h12 ι κ F G hF hG
  refine ⟨hi, he.trans ?_⟩
  congr 1
  funext p
  congr 1
  exact (det_blockMat_gauge K₁₁ K₁₂ K₂₁ K₂₂ h₁ h₂ hh₁ hh₂ p.1 p.2).symm

theorem OneLevelCorrelation.gauge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ}
    {lam : Ω → Fin r → ℝ} {K : ℝ → ℝ → ℝ} {A : (ℝ → ℝ) → Prop}
    (h1 : OneLevelCorrelation μ lam K A) (h : ℝ → ℝ) (hh : ∀ s, h s ≠ 0) :
    OneLevelCorrelation μ lam (gaugeK h h K) A := by
  intro ι _ _ F hF
  obtain ⟨hi, he⟩ := h1 ι F hF
  refine ⟨hi, he.trans ?_⟩
  congr 1
  funext x
  rw [det_crossMat_gauge K h hh x]

/-! ## Row/column envelopes -/

/-- The gauge `h = (C/R)^{1/4}`. -/
noncomputable def gaugeOf (R C : ℝ → ℝ) (z : ℝ) : ℝ := √(√(C z / R z))

/-- The effective envelope `m = √(R C)`. -/
noncomputable def envOf (R C : ℝ → ℝ) (z : ℝ) : ℝ := √(R z * C z)

lemma gaugeOf_pos {R C : ℝ → ℝ} (hR : ∀ z, 0 < R z) (hC : ∀ z, 0 < C z) (z : ℝ) :
    0 < gaugeOf R C z := by
  unfold gaugeOf
  exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (div_pos (hC z) (hR z)))

lemma envOf_nonneg (R C : ℝ → ℝ) (z : ℝ) : 0 ≤ envOf R C z := Real.sqrt_nonneg _

lemma gaugeOf_mul_sqrt {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    √(√(c / a)) * √a = √(√(a * c)) := by
  rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]
  congr 1
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h1 : √(c / a) * √(c / a) = c / a := Real.mul_self_sqrt (by positivity)
  calc a * c = (√(c / a) * √(c / a)) * (a * a) := by rw [h1]; field_simp
    _ = √(c / a) * a * (√(c / a) * a) := by ring

lemma sqrt_div_gaugeOf {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    √c / √(√(c / a)) = √(√(a * c)) := by
  have hpos : 0 < √(√(c / a)) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (div_pos hc ha))
  rw [div_eq_iff hpos.ne']
  have h := gaugeOf_mul_sqrt ha hc
  -- `√(√(ac)) · √(√(c/a)) = √c`
  have hsq : √(√(c / a)) * √(√(c / a)) = √(c / a) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hca : √(c / a) * √a = √c := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  calc √c = √(c / a) * √a := hca.symm
    _ = √(√(c / a)) * √(√(c / a)) * √a := by rw [hsq]
    _ = √(√(a * c)) * √(√(c / a)) := by rw [← h]; ring

/-- **Row/column bounds become symmetric bounds in the gauge `(C/R)^{1/4}`.** -/
lemma abs_gaugeK_le {K : ℝ → ℝ → ℝ} {R₁ C₁ R₂ C₂ : ℝ → ℝ} (hR₁ : ∀ z, 0 < R₁ z)
    (hC₁ : ∀ z, 0 < C₁ z) (hR₂ : ∀ z, 0 < R₂ z) (hC₂ : ∀ z, 0 < C₂ z) {e : ℝ}
    (hK : ∀ s t, |K s t| ≤ e * (√(R₁ s) * √(C₂ t))) (s t : ℝ) :
    |gaugeK (gaugeOf R₁ C₁) (gaugeOf R₂ C₂) K s t|
      ≤ e * (√(envOf R₁ C₁ s) * √(envOf R₂ C₂ t)) := by
  have hg₁ := gaugeOf_pos hR₁ hC₁ s
  have hg₂ := gaugeOf_pos hR₂ hC₂ t
  unfold gaugeK
  rw [abs_div, abs_mul, abs_of_pos hg₁, abs_of_pos hg₂]
  have e1 : gaugeOf R₁ C₁ s * √(R₁ s) = √(envOf R₁ C₁ s) := by
    unfold gaugeOf envOf; exact gaugeOf_mul_sqrt (hR₁ s) (hC₁ s)
  have e2 : √(C₂ t) / gaugeOf R₂ C₂ t = √(envOf R₂ C₂ t) := by
    unfold gaugeOf envOf; exact sqrt_div_gaugeOf (hR₂ t) (hC₂ t)
  calc gaugeOf R₁ C₁ s * |K s t| / gaugeOf R₂ C₂ t
      ≤ gaugeOf R₁ C₁ s * (e * (√(R₁ s) * √(C₂ t))) / gaugeOf R₂ C₂ t := by
        gcongr; exact hK s t
    _ = e * ((gaugeOf R₁ C₁ s * √(R₁ s)) * (√(C₂ t) / gaugeOf R₂ C₂ t)) := by
        field_simp
    _ = e * (√(envOf R₁ C₁ s) * √(envOf R₂ C₂ t)) := by rw [e1, e2]

lemma measurable_gaugeOf {R C : ℝ → ℝ} (hR : Measurable R) (hC : Measurable C) :
    Measurable (gaugeOf R C) := by
  unfold gaugeOf
  exact ((hC.div hR).sqrt).sqrt

lemma measurable_gaugeK {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) {h h' : ℝ → ℝ}
    (hh : Measurable h) (hh' : Measurable h') : Measurable (Function.uncurry (gaugeK h h' K)) := by
  unfold gaugeK
  exact ((hh.comp measurable_fst).mul hK).div (hh'.comp measurable_snd)

/-! ## One-level identities from the two-level one -/

lemma integral_prod_fst_of_isEmpty {ι κ : Type*} [Fintype ι] [Fintype κ] [IsEmpty κ]
    (g : (ι → ℝ) → ℝ) : ∫ p : (ι → ℝ) × (κ → ℝ), g p.1 = ∫ x : ι → ℝ, g x := by
  have h := integral_prod_mul (μ := (volume : Measure (ι → ℝ))) (ν := (volume : Measure (κ → ℝ)))
    g (fun _ => (1 : ℝ))
  rw [← Measure.volume_eq_prod] at h
  simp only [mul_one] at h
  rw [h]
  have hv : (volume : Measure (κ → ℝ)) = Measure.dirac isEmptyElim :=
    Measure.pi_of_empty (fun _ : κ => (volume : Measure ℝ))
  rw [hv, integral_const]
  simp

lemma integral_prod_snd_of_isEmpty {ι κ : Type*} [Fintype ι] [Fintype κ] [IsEmpty ι]
    (g : (κ → ℝ) → ℝ) : ∫ p : (ι → ℝ) × (κ → ℝ), g p.2 = ∫ y : κ → ℝ, g y := by
  have h := integral_prod_mul (μ := (volume : Measure (ι → ℝ))) (ν := (volume : Measure (κ → ℝ)))
    (fun _ => (1 : ℝ)) g
  rw [← Measure.volume_eq_prod] at h
  simp only [one_mul] at h
  rw [h]
  have hv : (volume : Measure (ι → ℝ)) = Measure.dirac isEmptyElim :=
    Measure.pi_of_empty (fun _ : ι => (volume : Measure ℝ))
  rw [hv, integral_const]
  simp

/-- The one-level identity at level 1 from the two-level one (no points at level 2). -/
theorem oneLevel₁_of_twoLevel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r r' : ℕ}
    {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ} {K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ}
    {A₁ A₂ : (ℝ → ℝ) → Prop} (h12 : TwoLevelCorrelation μ lam lam' K₁₁ K₁₂ K₂₁ K₂₂ A₁ A₂) :
    OneLevelCorrelation μ lam K₁₁ A₁ := by
  intro ι _ _ F hF
  obtain ⟨hi, he⟩ := h12 ι Empty F (fun e => e.elim) hF (fun e => e.elim)
  simp only [univ_eq_empty, prod_empty, mul_one, sum_const, card_univ, Fintype.card_embedding_eq,
    Fintype.card_empty, Nat.descFactorial_zero, one_smul] at hi he
  refine ⟨hi, he.trans ?_⟩
  have hdet : ∀ p : (ι → ℝ) × (Empty → ℝ), (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det
      = (crossMat K₁₁ p.1 p.1).det := fun p => det_fromBlocks_of_isEmpty_right _ _ _ _
  simp_rw [hdet]
  exact integral_prod_fst_of_isEmpty (fun x => (∏ i, F i (x i)) * (crossMat K₁₁ x x).det)

/-- The one-level identity at level 2 from the two-level one (no points at level 1). -/
theorem oneLevel₂_of_twoLevel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r r' : ℕ}
    {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ} {K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ}
    {A₁ A₂ : (ℝ → ℝ) → Prop} (h12 : TwoLevelCorrelation μ lam lam' K₁₁ K₁₂ K₂₁ K₂₂ A₁ A₂) :
    OneLevelCorrelation μ lam' K₂₂ A₂ := by
  intro κ _ _ G hG
  obtain ⟨hi, he⟩ := h12 Empty κ (fun e => e.elim) G (fun e => e.elim) hG
  simp only [univ_eq_empty, prod_empty, one_mul, sum_const, card_univ, Fintype.card_embedding_eq,
    Fintype.card_empty, Nat.descFactorial_zero, one_smul] at hi he
  refine ⟨hi, he.trans ?_⟩
  have hdet : ∀ p : (Empty → ℝ) × (κ → ℝ), (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det
      = (crossMat K₂₂ p.2 p.2).det := fun p => det_fromBlocks_of_isEmpty_left _ _ _ _
  simp_rw [hdet]
  exact integral_prod_snd_of_isEmpty (fun y => (∏ j, G j (y j)) * (crossMat K₂₂ y y).det)

/-! ## The array model -/

/-- **One GUE array (modelling hypothesis).** The joint law of the eigenvalues `lam` of the rank-`r`
corner and `lam'` of the rank-`r'` corner of the array is that of the eigenvalues of the
upper-left `r × r` corner and of the full matrix of `gaussCoordLaw r'`. -/
def CornerPairLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {r r' : ℕ} (hrr : r ≤ r')
    (lam : Ω → Fin r → ℝ) (lam' : Ω → Fin r' → ℝ) : Prop :=
  ∃ (evc : GUECoord r' → (Fin r → ℝ)) (evf : GUECoord r' → (Fin r' → ℝ)),
    Measurable evc ∧ Measurable evf ∧
    (∀ w, IsEigenvalueVector (corner r hrr (gueMatrix w)) (evc w)) ∧
    (∀ w, IsEigenvalueVector (gueMatrix w) (evf w)) ∧
    P.map (fun ω => (lam ω, lam' ω)) = (gaussCoordLaw r').map (fun w => (evc w, evf w))

/-- Transfer of a two-level identity along equal joint laws. -/
theorem TwoLevelCorrelation.transfer {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {r r' : ℕ} {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ}
    {ev : Ω' → Fin r → ℝ} {ev' : Ω' → Fin r' → ℝ} (hlam : Measurable lam)
    (hlam' : Measurable lam') (hev : Measurable ev) (hev' : Measurable ev')
    (hlaw : P.map (fun ω => (lam ω, lam' ω)) = Q.map (fun w => (ev w, ev' w)))
    {K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ} {A₁ A₂ : (ℝ → ℝ) → Prop}
    (hA₁ : ∀ h, A₁ h → Measurable h) (hA₂ : ∀ h, A₂ h → Measurable h)
    (h12 : TwoLevelCorrelation Q ev ev' K₁₁ K₁₂ K₂₁ K₂₂ A₁ A₂) :
    TwoLevelCorrelation P lam lam' K₁₁ K₁₂ K₂₁ K₂₂ A₁ A₂ := by
  intro ι κ _ _ _ _ F G hF hG
  obtain ⟨hi, he⟩ := h12 ι κ F G hF hG
  set Φ : (Fin r → ℝ) × (Fin r' → ℝ) → ℝ := fun z => ∑ h : ι ↪ Fin r, ∑ h' : κ ↪ Fin r',
    (∏ i, F i (z.1 (h i))) * ∏ j, G j (z.2 (h' j)) with hΦ
  have hΦm : Measurable Φ :=
    Finset.measurable_sum _ fun h _ => Finset.measurable_sum _ fun h' _ =>
      (Finset.measurable_prod _ fun i _ =>
        (hA₁ _ (hF i)).comp ((measurable_pi_apply (h i)).comp measurable_fst)).mul
      (Finset.measurable_prod _ fun j _ =>
        (hA₂ _ (hG j)).comp ((measurable_pi_apply (h' j)).comp measurable_snd))
  have hmP : Measurable fun ω => (lam ω, lam' ω) := hlam.prodMk hlam'
  have hmQ : Measurable fun w => (ev w, ev' w) := hev.prodMk hev'
  have eP : (fun ω => ∑ h : ι ↪ Fin r, ∑ h' : κ ↪ Fin r',
      (∏ i, F i (lam ω (h i))) * ∏ j, G j (lam' ω (h' j))) = Φ ∘ fun ω => (lam ω, lam' ω) := rfl
  have eQ : (fun w => ∑ h : ι ↪ Fin r, ∑ h' : κ ↪ Fin r',
      (∏ i, F i (ev w (h i))) * ∏ j, G j (ev' w (h' j))) = Φ ∘ fun w => (ev w, ev' w) := rfl
  rw [eQ] at hi he
  refine ⟨?_, ?_⟩
  · rw [eP, ← integrable_map_measure hΦm.aestronglyMeasurable hmP.aemeasurable, hlaw,
      integrable_map_measure hΦm.aestronglyMeasurable hmQ.aemeasurable]
    exact hi
  · rw [← he]
    show ∫ ω, Φ (lam ω, lam' ω) ∂P = ∫ w, Φ (ev w, ev' w) ∂Q
    rw [← integral_map hmP.aemeasurable hΦm.aestronglyMeasurable, hlaw,
      integral_map hmQ.aemeasurable hΦm.aestronglyMeasurable]

end MellinAveraging.Minors

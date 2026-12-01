import MellinAveraging.Defect.Cov.Connected

/-!
# Correlation identities with one point per level, on the array

* `twoLevel_on_array`: the cited two-level theorem (`Literature.JohanssonNordenstamGUEMinors`)
  transferred to two corners of the array along `Minors.CornerPairLaw`.
* `expect_one_eq`, `expect_two_eq`: `E ∑_i f(λ_i) = ∫ f K_r(x,x)` and
  `E (∑_i f(λ_i))(∑_j g(λ'_j)) = ∫∫ f g det(minorBlockKernel)` for bounded nonnegative `f, g`.
* `expect_four_eq`: from the cited four-level theorem (`JohanssonNordenstamGUEMinors4`) and
  `CornerQuadLaw`, `E ∏_{a≤4} ∑_i f_a(λ^{(a)}_i) = ∫ ∏ f_a(x_a) det[K(r_a, x_a; r_b, x_b)]`.
* measurability of the multilevel kernel matrix (`measurable_multiLevelMat_det`).
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open MellinAveraging.Literature MellinAveraging.Minors

noncomputable section

namespace MellinAveraging.Defect.Cov

/-! ## One point -/

lemma sum_embedding_fin_one {β : Type*} [Fintype β] (g : β → ℝ) :
    ∑ ι : Fin 1 ↪ β, g (ι 0) = ∑ i, g i :=
  Fintype.sum_equiv Equiv.uniqueEmbeddingEquivResult _ _ (fun _ => rfl)

lemma integral_fin_one (g : ℝ → ℝ) : ∫ x : Fin 1 → ℝ, g (x 0) = ∫ t, g t :=
  (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' g

lemma integrable_fin_one {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun x : Fin 1 → ℝ => g (x 0)) :=
  (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding |>.2 hg

/-! ## Measurability of the multilevel kernel -/

lemma measurable_levelKernel {r s : ℕ} (h : r = s ∨ r + 4 ≤ s ∨ s + 4 ≤ r) :
    Measurable (Function.uncurry (levelKernel r s)) := by
  rcases h with rfl | h | h
  · have e : Function.uncurry (levelKernel r r) = Function.uncurry (Hermite.gueKernel r) := by
      funext p; exact levelKernel_self r p.1 p.2
    rw [e]; exact measurable_gueKernel r
  · have e : Function.uncurry (levelKernel r s) = Function.uncurry (minorKernelUpper r s) := by
      funext p; exact levelKernel_of_lt (by omega) p.1 p.2
    rw [e]; exact measurable_minorKernelUpper r s
  · have e : Function.uncurry (levelKernel r s) = fun p : ℝ × ℝ => minorKernelLower s r p.1 p.2 := by
      funext p; exact levelKernel_of_gt (by omega) p.1 p.2
    rw [e]
    obtain ⟨k, rfl⟩ : ∃ k, r = s + k := ⟨r - s, by omega⟩
    have hm := measurable_minorKernelLower s (s + k)
      (fun X Y => summable_minorKernelLower_terms (r := s) (k := k) (by omega) X Y)
    exact hm

lemma measurable_multiLevelMat_det {P α : Type*} [MeasurableSpace P] [Fintype α] [DecidableEq α]
    (lev : α → ℕ) (hlev : ∀ i j, lev i = lev j ∨ lev i + 4 ≤ lev j ∨ lev j + 4 ≤ lev i)
    (pos : P → α → ℝ) (hpos : ∀ i, Measurable fun p => pos p i) :
    Measurable fun p => (multiLevelMat lev (pos p)).det := by
  apply measurable_det_of_entries
  intro i j
  simp only [multiLevelMat, of_apply]
  exact measurable_kernel_comp (measurable_levelKernel (hlev i j)) (hpos i) (hpos j)

/-! ## Two levels on the array -/

section Array

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The cited two-level identity on two corners of the array. -/
theorem twoLevel_on_array (hJN : JohanssonNordenstamGUEMinors) {r r' : ℕ} (hr : 1 ≤ r)
    (hrr : r + 2 ≤ r') {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ} (hlam : Measurable lam)
    (hlam' : Measurable lam') (hpair : CornerPairLaw P (by omega) lam lam') :
    TwoLevelCorrelation P lam lam' (Hermite.gueKernel r) (minorKernelUpper r r')
      (minorKernelLower r r') (Hermite.gueKernel r') BddNonneg BddNonneg := by
  obtain ⟨evc, evf, hevc, hevf, hc, hf, hlaw⟩ := hpair
  exact (twoLevelCorrelation_bdd_of_JN hJN hr hrr evc evf hevc hevf hc hf).transfer hlam hlam'
    hevc hevf hlaw (fun _ hh => hh.1) (fun _ hh => hh.1)

lemma prod_fin_one_eq (f : ℝ → ℝ) (x : Fin 1 → ℝ) : ∏ i : Fin 1, (fun _ => f) i (x i) = f (x 0) := by
  simp

/-- `E (∑ f(λ_i))(∑ g(λ'_j)) = ∫∫ f g det(minorBlockKernel)`. -/
theorem expect_two_eq (hJN : JohanssonNordenstamGUEMinors) {r r' : ℕ} (hr : 1 ≤ r)
    (hrr : r + 2 ≤ r') {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ} (hlam : Measurable lam)
    (hlam' : Measurable lam') (hpair : CornerPairLaw P (by omega) lam lam') {f g : ℝ → ℝ}
    (hf : BddNonneg f) (hg : BddNonneg g) :
    ∫ ω, (∑ i, f (lam ω i)) * (∑ j, g (lam' ω j)) ∂P
      = ∫ q : (Fin 1 → ℝ) × (Fin 1 → ℝ), f (q.1 0) * g (q.2 0) *
          (minorBlockKernel r r' q.1 q.2).det := by
  obtain ⟨-, he⟩ := twoLevel_on_array hJN hr hrr hlam hlam' hpair (Fin 1) (Fin 1)
    (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)
  have hL : ∀ ω, (∑ h : Fin 1 ↪ Fin r, ∑ h' : Fin 1 ↪ Fin r',
      (∏ i, (fun _ => f) i (lam ω (h i))) * ∏ j, (fun _ => g) j (lam' ω (h' j)))
      = (∑ i, f (lam ω i)) * (∑ j, g (lam' ω j)) := by
    intro ω
    simp only [Fin.prod_univ_one]
    rw [Finset.sum_mul_sum]
    rw [← sum_embedding_fin_one (fun i => ∑ j, f (lam ω i) * g (lam' ω j))]
    refine sum_congr rfl fun h _ => ?_
    exact sum_embedding_fin_one (fun j => f (lam ω (h 0)) * g (lam' ω j))
  simp_rw [hL] at he
  rw [he]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [Fin.prod_univ_one, minorBlockKernel_eq_blockMat]

/-- `E ∑ f(λ_i) = ∫ f K_r(x,x)` at the smaller of two corners. -/
theorem expect_one_eq_fst (hJN : JohanssonNordenstamGUEMinors) {r r' : ℕ} (hr : 1 ≤ r)
    (hrr : r + 2 ≤ r') {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ} (hlam : Measurable lam)
    (hlam' : Measurable lam') (hpair : CornerPairLaw P (by omega) lam lam') {f : ℝ → ℝ}
    (hf : BddNonneg f) :
    ∫ ω, (∑ i, f (lam ω i)) ∂P = ∫ x : Fin 1 → ℝ, f (x 0) * Hermite.gueKernel r (x 0) (x 0) := by
  obtain ⟨-, he⟩ := oneLevel₁_of_twoLevel (twoLevel_on_array hJN hr hrr hlam hlam' hpair) (Fin 1)
    (fun _ => f) (fun _ => hf)
  have hL : ∀ ω, (∑ h : Fin 1 ↪ Fin r, ∏ i, (fun _ => f) i (lam ω (h i))) = ∑ i, f (lam ω i) := by
    intro ω
    simp only [Fin.prod_univ_one]
    exact sum_embedding_fin_one (fun i => f (lam ω i))
  simp_rw [hL] at he
  rw [he]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [crossMat, Matrix.det_unique]

/-- `E ∑ f(λ'_j) = ∫ f K_{r'}(x,x)` at the larger of two corners. -/
theorem expect_one_eq_snd (hJN : JohanssonNordenstamGUEMinors) {r r' : ℕ} (hr : 1 ≤ r)
    (hrr : r + 2 ≤ r') {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ} (hlam : Measurable lam)
    (hlam' : Measurable lam') (hpair : CornerPairLaw P (by omega) lam lam') {f : ℝ → ℝ}
    (hf : BddNonneg f) :
    ∫ ω, (∑ j, f (lam' ω j)) ∂P = ∫ x : Fin 1 → ℝ, f (x 0) * Hermite.gueKernel r' (x 0) (x 0) := by
  obtain ⟨-, he⟩ := oneLevel₂_of_twoLevel (twoLevel_on_array hJN hr hrr hlam hlam' hpair) (Fin 1)
    (fun _ => f) (fun _ => hf)
  have hL : ∀ ω, (∑ h : Fin 1 ↪ Fin r', ∏ i, (fun _ => f) i (lam' ω (h i))) = ∑ j, f (lam' ω j) := by
    intro ω
    simp only [Fin.prod_univ_one]
    exact sum_embedding_fin_one (fun i => f (lam' ω i))
  simp_rw [hL] at he
  rw [he]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [crossMat, Matrix.det_unique]

/-! ## Four levels on the array -/

/-- **`E ∏_{a≤4} ∑_i f_a(λ^{(a)}_i)` from the cited four-level theorem and `CornerQuadLaw`.** -/
theorem expect_four_eq (hJN4 : JohanssonNordenstamGUEMinors4) {r₁ r₂ r₃ r₄ : ℕ} (hr : 1 ≤ r₁)
    (h₁₂ : r₁ + 2 ≤ r₂) (h₂₃ : r₂ + 2 ≤ r₃) (h₃₄ : r₃ + 2 ≤ r₄) {lam₁ : Ω → Fin r₁ → ℝ}
    {lam₂ : Ω → Fin r₂ → ℝ} {lam₃ : Ω → Fin r₃ → ℝ} {lam₄ : Ω → Fin r₄ → ℝ}
    (hl₁ : Measurable lam₁) (hl₂ : Measurable lam₂) (hl₃ : Measurable lam₃)
    (hl₄ : Measurable lam₄)
    (hquad : CornerQuadLaw P (by omega) (by omega) (by omega) lam₁ lam₂ lam₃ lam₄)
    {f₁ f₂ f₃ f₄ : ℝ → ℝ} (hm₁ : Measurable f₁) (hm₂ : Measurable f₂) (hm₃ : Measurable f₃)
    (hm₄ : Measurable f₄) (hb₁ : IsBoundedFun f₁) (hb₂ : IsBoundedFun f₂)
    (hb₃ : IsBoundedFun f₃) (hb₄ : IsBoundedFun f₄) :
    ∫ ω, (∑ i, f₁ (lam₁ ω i)) * (∑ i, f₂ (lam₂ ω i)) * (∑ i, f₃ (lam₃ ω i)) *
        (∑ i, f₄ (lam₄ ω i)) ∂P
      = ∫ p : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ((Fin 1 → ℝ) × (Fin 1 → ℝ)),
          f₁ (p.1.1 0) * f₂ (p.1.2 0) * f₃ (p.2.1 0) * f₄ (p.2.2 0) *
            (multiLevelMat (lev4 r₁ r₂ r₃ r₄) (pos4 p)).det := by
  obtain ⟨ev₁, ev₂, ev₃, ev₄, he₁, he₂, he₃, he₄, hc₁, hc₂, hc₃, hc₄, hlaw⟩ := hquad
  set Φ : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ((Fin r₃ → ℝ) × (Fin r₄ → ℝ)) → ℝ := fun z =>
    (∑ i, f₁ (z.1.1 i)) * (∑ i, f₂ (z.1.2 i)) * (∑ i, f₃ (z.2.1 i)) * (∑ i, f₄ (z.2.2 i))
    with hΦ
  have hΦm : Measurable Φ := by
    have s₁ : Measurable fun z : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ((Fin r₃ → ℝ) × (Fin r₄ → ℝ)) =>
        ∑ i, f₁ (z.1.1 i) := Finset.measurable_sum _ fun i _ =>
      hm₁.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
    have s₂ : Measurable fun z : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ((Fin r₃ → ℝ) × (Fin r₄ → ℝ)) =>
        ∑ i, f₂ (z.1.2 i) := Finset.measurable_sum _ fun i _ =>
      hm₂.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
    have s₃ : Measurable fun z : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ((Fin r₃ → ℝ) × (Fin r₄ → ℝ)) =>
        ∑ i, f₃ (z.2.1 i) := Finset.measurable_sum _ fun i _ =>
      hm₃.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    have s₄ : Measurable fun z : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ((Fin r₃ → ℝ) × (Fin r₄ → ℝ)) =>
        ∑ i, f₄ (z.2.2 i) := Finset.measurable_sum _ fun i _ =>
      hm₄.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    exact ((s₁.mul s₂).mul s₃).mul s₄
  have hmP : Measurable fun ω => ((lam₁ ω, lam₂ ω), (lam₃ ω, lam₄ ω)) :=
    (hl₁.prodMk hl₂).prodMk (hl₃.prodMk hl₄)
  have hmQ : Measurable fun w => ((ev₁ w, ev₂ w), (ev₃ w, ev₄ w)) :=
    (he₁.prodMk he₂).prodMk (he₃.prodMk he₄)
  have hLHS : ∫ ω, (∑ i, f₁ (lam₁ ω i)) * (∑ i, f₂ (lam₂ ω i)) * (∑ i, f₃ (lam₃ ω i)) *
      (∑ i, f₄ (lam₄ ω i)) ∂P = ∫ w, Φ ((ev₁ w, ev₂ w), (ev₃ w, ev₄ w)) ∂(gaussCoordLaw r₄) := by
    show ∫ ω, Φ ((lam₁ ω, lam₂ ω), (lam₃ ω, lam₄ ω)) ∂P = _
    rw [← integral_map hmP.aemeasurable hΦm.aestronglyMeasurable, hlaw,
      integral_map hmQ.aemeasurable hΦm.aestronglyMeasurable]
  rw [hLHS]
  have hJ := hJN4 r₁ r₂ r₃ r₄ hr h₁₂ h₂₃ h₃₄ 1 1 1 1 (fun x => f₁ (x 0)) (fun x => f₂ (x 0))
    (fun x => f₃ (x 0)) (fun x => f₄ (x 0)) (hm₁.comp (measurable_pi_apply 0))
    (hm₂.comp (measurable_pi_apply 0)) (hm₃.comp (measurable_pi_apply 0))
    (hm₄.comp (measurable_pi_apply 0))
    (by obtain ⟨C, hC⟩ := hb₁; exact ⟨C, fun x => hC _⟩)
    (by obtain ⟨C, hC⟩ := hb₂; exact ⟨C, fun x => hC _⟩)
    (by obtain ⟨C, hC⟩ := hb₃; exact ⟨C, fun x => hC _⟩)
    (by obtain ⟨C, hC⟩ := hb₄; exact ⟨C, fun x => hC _⟩) ev₁ ev₂ ev₃ ev₄ he₁ he₂ he₃ he₄
    hc₁ hc₂ hc₃ hc₄
  rw [← hJ]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show (∑ i, f₁ (ev₁ w i)) * (∑ i, f₂ (ev₂ w i)) * (∑ i, f₃ (ev₃ w i)) * (∑ i, f₄ (ev₄ w i))
    = ∑ ι₁ : Fin 1 ↪ Fin r₁, ∑ ι₂ : Fin 1 ↪ Fin r₂, ∑ ι₃ : Fin 1 ↪ Fin r₃,
        ∑ ι₄ : Fin 1 ↪ Fin r₄, f₁ (ev₁ w (ι₁ 0)) * f₂ (ev₂ w (ι₂ 0)) * f₃ (ev₃ w (ι₃ 0)) *
          f₄ (ev₄ w (ι₄ 0))
  rw [← sum_embedding_fin_one (fun i => f₁ (ev₁ w i)),
    ← sum_embedding_fin_one (fun i => f₂ (ev₂ w i)),
    ← sum_embedding_fin_one (fun i => f₃ (ev₃ w i)),
    ← sum_embedding_fin_one (fun i => f₄ (ev₄ w i))]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

end Array

end MellinAveraging.Defect.Cov

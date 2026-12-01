import MellinAveraging.ThermalMoments.GUEMoment
import MellinAveraging.Airy.SFF

/-!
# Two-point thermal moments: the kernel moment for `n = 2`

For two boundaries there are two set partitions, `{{0},{1}}` and `{{0,1}}`, so

  `⟨Z(τ₀) Z(τ₁)⟩_K = ∫ e^{(τ₀+τ₁)x} K(x,x) dx + ∫∫ e^{τ₀x + τ₁y} (K(x,x)K(y,y) - K(x,y)K(y,x))`.

For the Airy kernel this is the project's `Airy.airyPairMoment` (`kernelMoment_airy_pair`), whose
value at complex-conjugate temperatures is the Airy form factor `Airy.airySFF`.
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.ThermalMoments

/-! ### Set partitions of `Fin 2` -/

theorem univ_fin2_ne_bot : (univ : Finset (Fin 2)) ≠ ⊥ := by
  rw [Finset.bot_eq_empty]; exact Finset.univ_nonempty.ne_empty

/-- The one-block partition of `Fin 2`. -/
def indiscrete2 : Finpartition (univ : Finset (Fin 2)) := Finpartition.indiscrete univ_fin2_ne_bot

theorem bot_part_fin2 (a : Fin 2) :
    (⊥ : Finpartition (univ : Finset (Fin 2))).part a = {a} := by
  apply Finpartition.part_eq_of_mem
  · rw [Finpartition.parts_bot]
    exact Finset.mem_map_of_mem _ (mem_univ a)
  · exact mem_singleton_self a

theorem indiscrete2_part (a : Fin 2) : indiscrete2.part a = univ := by
  apply Finpartition.part_eq_of_mem
  · simp [indiscrete2]
  · exact mem_univ a

theorem finpartition_fin2 (P : Finpartition (univ : Finset (Fin 2))) :
    P = ⊥ ∨ P = indiscrete2 := by
  have hm : ∀ a : Fin 2, a ∈ P.part a := fun a => P.mem_part (mem_univ a)
  by_cases h : (1 : Fin 2) ∈ P.part 0
  · right
    have h0 : P.part 0 = univ := by
      ext a; fin_cases a
      · simpa using hm 0
      · simpa using h
    have h1 : P.part 1 = P.part 0 := P.part_eq_of_mem (P.part_mem.2 (mem_univ 0)) h
    refine finpartition_ext_part fun a => ?_
    fin_cases a
    · rw [indiscrete2_part]; exact h0
    · rw [indiscrete2_part]; exact h1.trans h0
  · left
    have h0 : P.part 0 = {0} := by
      ext a; fin_cases a
      · simpa using hm 0
      · simpa using h
    have h1 : P.part 1 = {1} := by
      ext a; fin_cases a
      · constructor
        · intro h'
          exfalso
          have e := P.part_eq_of_mem (P.part_mem.2 (mem_univ 1)) h'
          exact h (e ▸ hm 1)
        · intro h'
          simp at h'
      · simpa using hm 1
    refine finpartition_ext_part fun a => ?_
    fin_cases a
    · rw [bot_part_fin2]; exact h0
    · rw [bot_part_fin2]; exact h1

theorem bot_ne_indiscrete2 : (⊥ : Finpartition (univ : Finset (Fin 2))) ≠ indiscrete2 := by
  intro h
  have e := congrArg (fun P : Finpartition (univ : Finset (Fin 2)) => P.part 0) h
  simp only [bot_part_fin2, indiscrete2_part] at e
  have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by rw [e]; exact mem_univ _
  simp at h1

theorem sum_finpartition_fin2 {M : Type*} [AddCommMonoid M]
    (G : Finpartition (univ : Finset (Fin 2)) → M) : ∑ π, G π = G ⊥ + G indiscrete2 := by
  have huniv : (univ : Finset (Finpartition (univ : Finset (Fin 2)))) = {⊥, indiscrete2} := by
    ext P
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact finpartition_fin2 P
  rw [huniv, sum_pair bot_ne_indiscrete2]

/-! ### Reindexing correlation integrals -/

theorem corrIntegralC_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι') (K : ℝ → ℝ → ℝ) (τ' : ι' → ℂ) :
    corrIntegralC K τ' = corrIntegralC K (fun i => τ' (e i)) := by
  unfold corrIntegralC
  have hmp := measurePreserving_piCongrLeft (fun _ : ι' => (volume : Measure ℝ)) e
  set T := MeasurableEquiv.piCongrLeft (fun _ : ι' => ℝ) e with hT
  have hTe : ∀ (y : ι → ℝ) (i : ι), T y (e i) = y i := by
    intro y i
    rw [hT, MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : ι' => ℝ) e y i
  set F : (ι' → ℝ) → ℂ := fun y' =>
    (∏ i, Complex.exp (τ' i * y' i)) * ((kernelMatrix K y').det : ℂ) with hF
  have step : ∫ y' : ι' → ℝ, F y' ∂(Measure.pi fun _ => volume) =
      ∫ y : ι → ℝ, F (T y) ∂(Measure.pi fun _ => volume) := (hmp.integral_comp' F).symm
  rw [show (∫ y' : ι' → ℝ, (∏ i, Complex.exp (τ' i * y' i)) * ((kernelMatrix K y').det : ℂ)
      ∂(Measure.pi fun _ => volume)) = ∫ y' : ι' → ℝ, F y' ∂(Measure.pi fun _ => volume) from rfl,
    step]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hF]
  have hprod : ∏ i', Complex.exp (τ' i' * (T y i' : ℂ)) = ∏ i, Complex.exp (τ' (e i) * (y i : ℂ)) := by
    rw [← Equiv.prod_comp e]
    exact prod_congr rfl fun i _ => by rw [hTe]
  have hdet : (kernelMatrix K (T y)).det = (kernelMatrix K y).det := by
    rw [← Matrix.det_reindex_self e (kernelMatrix K y)]
    congr 1
    ext i' j'
    simp only [kernelMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    rw [← hTe y (e.symm i'), ← hTe y (e.symm j'), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hprod, hdet]

/-- The two blocks of `⊥` are labelled by `Fin 2`. -/
def botEquiv2 : Fin 2 ≃ Parts (⊥ : Finpartition (univ : Finset (Fin 2))) :=
  Equiv.ofBijective (fun a => ⟨{a}, by rw [Finpartition.parts_bot]; exact Finset.mem_map_of_mem _ (mem_univ a)⟩)
    ⟨fun a b h => by simpa using congrArg Subtype.val h, fun b => by
      obtain ⟨t, ht⟩ := b
      have ht' := ht
      rw [Finpartition.parts_bot, Finset.mem_map] at ht'
      obtain ⟨a, _, rfl⟩ := ht'
      exact ⟨a, rfl⟩⟩

theorem botEquiv2_val (a : Fin 2) : (botEquiv2 a).1 = {a} := rfl

instance : Unique (Parts indiscrete2) where
  default := ⟨univ, by simp [indiscrete2]⟩
  uniq b := by
    obtain ⟨t, ht⟩ := b
    have : t = univ := by simpa [indiscrete2] using ht
    exact Subtype.ext this

/-! ### `n = 2` -/

theorem corrIntegralC_fin1 (K : ℝ → ℝ → ℝ) (c : ℂ) :
    corrIntegralC (ι := Fin 1) K (fun _ => c) = ∫ x : ℝ, Complex.exp (c * x) * (K x x : ℂ) := by
  unfold corrIntegralC
  have h := ((volume_preserving_funUnique (Fin 1) ℝ).symm).integral_comp'
    (fun y : Fin 1 → ℝ => (∏ i, Complex.exp ((fun _ => c) i * (y i : ℂ))) *
      ((kernelMatrix K y).det : ℂ))
  refine h.symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [kernelMatrix, Matrix.det_unique, Fin.prod_univ_one]

theorem corrIntegralC_fin2 (K : ℝ → ℝ → ℝ) (τ : Fin 2 → ℂ) :
    corrIntegralC (ι := Fin 2) K τ = ∫ p : ℝ × ℝ, Complex.exp (τ 0 * p.1) * Complex.exp (τ 1 * p.2) *
      ((K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1 : ℝ) : ℂ) := by
  unfold corrIntegralC
  have h := ((volume_preserving_finTwoArrow ℝ).symm).integral_comp'
    (fun y : Fin 2 → ℝ => (∏ i, Complex.exp (τ i * (y i : ℂ))) * ((kernelMatrix K y).det : ℂ))
  refine h.symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp [kernelMatrix, Matrix.det_fin_two, Fin.prod_univ_two]

/-- **The kernel moment for two boundaries.** -/
theorem kernelMoment_two (K : ℝ → ℝ → ℝ) (τ : Fin 2 → ℂ) :
    kernelMoment K τ = (∫ x : ℝ, Complex.exp ((τ 0 + τ 1) * x) * (K x x : ℂ)) +
      ∫ p : ℝ × ℝ, Complex.exp (τ 0 * p.1) * Complex.exp (τ 1 * p.2) *
        ((K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1 : ℝ) : ℂ) := by
  unfold kernelMoment
  rw [sum_finpartition_fin2, add_comm]
  congr 1
  · rw [corrIntegralC_reindex (Equiv.ofUnique (Fin 1) (Parts indiscrete2)),
      ← corrIntegralC_fin1 K (τ 0 + τ 1)]
    congr 1
    funext i
    beta_reduce
    have hval : ((Equiv.ofUnique (Fin 1) (Parts indiscrete2)) i).1 = univ := by
      rw [Subsingleton.elim ((Equiv.ofUnique (Fin 1) (Parts indiscrete2)) i) default]
      rfl
    rw [hval, Fin.sum_univ_two]
  · rw [corrIntegralC_reindex botEquiv2, ← corrIntegralC_fin2 K τ]
    congr 1
    funext i
    beta_reduce
    rw [botEquiv2_val, sum_singleton]

/-! ### The Airy pair moment -/

theorem airyKernel_symm (x y : ℝ) : Airy.airyKernel x y = Airy.airyKernel y x := by
  unfold Airy.airyKernel
  congr 1; funext t; ring

/-- `⟨Z_Ai(b₁) Z_Ai(b₂)⟩` as the kernel moment of `K_Ai` at `τ_a = b_a (2/u)^{2/3}`. -/
theorem kernelMoment_airy_pair {b₁ b₂ : ℂ} {u : ℝ} (hu : 0 < u) (h₁ : 0 < b₁.re)
    (h₂ : 0 < b₂.re) :
    kernelMoment Airy.airyKernel (fun a : Fin 2 => paperTauC (![b₁, b₂] a) u) =
      Airy.airyPairMoment b₁ b₂ u := by
  set w : ℝ := (2 / u) ^ ((2 : ℝ) / 3) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hτ0 : paperTauC b₁ u = b₁ * (w : ℂ) := rfl
  have hτ1 : paperTauC b₂ u = b₂ * (w : ℂ) := rfl
  rw [kernelMoment_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hτ0, hτ1]
  unfold Airy.airyPairMoment
  rw [Airy.airyZmean_eq_integral, Airy.airyZmean_eq_integral, ← hw]
  -- integrability
  have hσ₁ : 0 < b₁.re * w := mul_pos h₁ hw0
  have hσ₂ : 0 < b₂.re * w := mul_pos h₂ hw0
  have hf : ∀ (b : ℂ), 0 < b.re * w →
      Integrable (fun x : ℝ => Complex.exp (b * (w : ℂ) * x) * (Airy.airyKernel x x : ℂ)) := by
    intro b hb
    refine (AiryBounds.integrable_exp_mul_airyKernel_diag hb).mono'
      ((Complex.measurable_exp.comp (measurable_const.mul Complex.measurable_ofReal)).mul
        (Complex.measurable_ofReal.comp
          (measurable_airyKernel.comp (measurable_id.prodMk measurable_id)))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg
      (AiryBounds.airyKernel_diag_nonneg x)]
    apply le_of_eq
    congr 2
    simp [Complex.mul_re]
  have hprod := (hf b₁ hσ₁).mul_prod (hf b₂ hσ₂)
  have hsq : Integrable (fun p : ℝ × ℝ => Complex.exp (b₁ * (w : ℂ) * p.1 + b₂ * (w : ℂ) * p.2) *
      ((Airy.airyKernel p.1 p.2 ^ 2 : ℝ) : ℂ)) (volume.prod volume) := by
    refine hprod.norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((Complex.measurable_exp.comp ((measurable_const.mul
        (Complex.measurable_ofReal.comp measurable_fst)).add (measurable_const.mul
        (Complex.measurable_ofReal.comp measurable_snd)))).mul
        (Complex.measurable_ofReal.comp (measurable_airyKernel.pow_const 2))).aestronglyMeasurable
    · simp only [norm_mul, Complex.exp_add, Complex.norm_real, Real.norm_eq_abs]
      have hcs := abs_airyKernel_le_sqrt p.1 p.2
      have hx0 := AiryBounds.airyKernel_diag_nonneg p.1
      have hy0 := AiryBounds.airyKernel_diag_nonneg p.2
      have hK2 : |Airy.airyKernel p.1 p.2 ^ 2| ≤ |Airy.airyKernel p.1 p.1| * |Airy.airyKernel p.2 p.2| := by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hx0, abs_of_nonneg hy0, ← sq_abs]
        calc |Airy.airyKernel p.1 p.2| ^ 2 ≤ (√(Airy.airyKernel p.1 p.1) * √(Airy.airyKernel p.2 p.2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hcs 2
          _ = _ := by rw [mul_pow, Real.sq_sqrt hx0, Real.sq_sqrt hy0]
      calc _ ≤ ‖Complex.exp (b₁ * (w : ℂ) * p.1)‖ * ‖Complex.exp (b₂ * (w : ℂ) * p.2)‖ *
            (|Airy.airyKernel p.1 p.1| * |Airy.airyKernel p.2 p.2|) :=
            mul_le_mul_of_nonneg_left hK2 (by positivity)
        _ = _ := by ring
  have hsplit : (fun p : ℝ × ℝ => Complex.exp (b₁ * (w : ℂ) * p.1) * Complex.exp (b₂ * (w : ℂ) * p.2) *
      ((Airy.airyKernel p.1 p.1 * Airy.airyKernel p.2 p.2 -
        Airy.airyKernel p.1 p.2 * Airy.airyKernel p.2 p.1 : ℝ) : ℂ)) =
      fun p => (Complex.exp (b₁ * (w : ℂ) * p.1) * (Airy.airyKernel p.1 p.1 : ℂ)) *
          (Complex.exp (b₂ * (w : ℂ) * p.2) * (Airy.airyKernel p.2 p.2 : ℂ)) -
        Complex.exp (b₁ * (w : ℂ) * p.1 + b₂ * (w : ℂ) * p.2) *
          ((Airy.airyKernel p.1 p.2 ^ 2 : ℝ) : ℂ) := by
    funext p
    rw [airyKernel_symm p.2 p.1, Complex.exp_add]
    push_cast
    ring
  rw [Measure.volume_eq_prod]
  rw [hsplit, integral_sub hprod hsq,
    integral_prod_mul (fun x : ℝ => Complex.exp (b₁ * (w : ℂ) * x) * (Airy.airyKernel x x : ℂ))
      (fun y : ℝ => Complex.exp (b₂ * (w : ℂ) * y) * (Airy.airyKernel y y : ℂ))]
  have e0 : (fun x : ℝ => Complex.exp ((b₁ * (w : ℂ) + b₂ * (w : ℂ)) * x) * (Airy.airyKernel x x : ℂ)) =
      fun x : ℝ => Complex.exp ((b₁ + b₂) * (w : ℂ) * x) * (Airy.airyKernel x x : ℂ) := by
    funext x; congr 2; ring
  rw [e0]
  ring

end MellinAveraging.ThermalMoments

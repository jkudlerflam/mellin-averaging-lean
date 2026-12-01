import MellinAveraging.ThermalMoments.Expansion

/-!
# Replacing one kernel by another in the correlation integrals (App. A.1, second step)

The terms of the expansion of `Expansion.lean`, in edge coordinates, are the correlation integrals

  `C_K(τ) = ∫_{ℝ^ι} ∏_i e^{τ_i y_i} det[K(y_i, y_j)] dy`   (`corrIntegralC`, complex `τ`).

They depend on the temperatures only through `|e^{τ_i y_i}| = e^{(Re τ_i) y_i}`. Suppose two kernels
`K₁, K₂` have a common envelope `m ≥ 0`, `|K_l(x,y)| ≤ √m(x) √m(y)` (Cauchy–Schwarz for a positive
kernel gives this with `m(x) = K(x,x)`), that `m ≥ 1` on a set `I`, and that `|K₁ - K₂| ≤ ε` on
`I × I`. Then (`norm_corrIntegralC_sub_le`)

  `|C_{K₁}(τ) - C_{K₂}(τ)| ≤ k!·k·(ε + 4T)·Λ^k`,   `k = |ι|`,

where `Λ ≥ 1` bounds the one-point integrals `∫ e^{(Re τ_i) x} m(x) dx` and `T` bounds the tails
`∫_{x ∉ I} e^{(Re τ_i) x} m(x) dx`. Also `|C_K(τ)| ≤ k! ∏_i ∫ e^{(Re τ_i) x} m(x) dx`
(`norm_corrIntegralC_le`): "the joint density of several levels is at most `k!` times the product
of the one-level densities".

Proof: expand both determinants over permutations, telescope each product of `k` kernel entries,
bound the difference of the `j`-th entries by `(ε + 2·1_{Iᶜ}(x) + 2·1_{Iᶜ}(y)) √m(x) √m(y)`, and
integrate the resulting sums of products of one-variable functions coordinatewise (Fubini).
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.ThermalMoments

/-- The correlation integral `∫_{ℝ^ι} ∏_i e^{τ_i y_i} det[K(y_i, y_j)] dy` (complex `τ`). -/
def corrIntegralC {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℝ → ℝ → ℝ) (τ : ι → ℂ) : ℂ :=
  ∫ y : ι → ℝ, (∏ i, Complex.exp (τ i * y i)) * ((kernelMatrix K y).det : ℂ)
    ∂(Measure.pi fun _ => volume)

/-- The kernel moment `⟨∏_{a} Z(τ_a)⟩_K = ∑_π C_K((∑_{a ∈ b} τ_a)_{b ∈ π})` of a determinantal
process with kernel `K` (for `K = K_Ai` and real `τ` this is `AiryExpansion.airyMoment`). -/
def kernelMoment {n : ℕ} (K : ℝ → ℝ → ℝ) (τ : Fin n → ℂ) : ℂ :=
  ∑ π : Finpartition (univ : Finset (Fin n)),
    corrIntegralC (ι := Parts π) K (fun b => ∑ a ∈ b.1, τ a)

/-! ### Telescoping a product -/

/-- `|∏ a - ∏ b| ≤ (∑ c) ∏ M` when `|a_i|, |b_i| ≤ M_i` and `|a_i - b_i| ≤ c_i M_i`. -/
theorem abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b M c : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ M i) (hb : ∀ i ∈ s, |b i| ≤ M i)
    (hab : ∀ i ∈ s, |a i - b i| ≤ c i * M i) (hc : ∀ i ∈ s, 0 ≤ c i) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (∑ i ∈ s, c i) * ∏ i ∈ s, M i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    have ha' : ∀ i ∈ t, |a i| ≤ M i := fun i hi => ha i (mem_insert_of_mem hi)
    have hb' : ∀ i ∈ t, |b i| ≤ M i := fun i hi => hb i (mem_insert_of_mem hi)
    have ih' := ih ha' hb' (fun i hi => hab i (mem_insert_of_mem hi))
      (fun i hi => hc i (mem_insert_of_mem hi))
    rw [prod_insert hk, prod_insert hk, sum_insert hk, prod_insert hk]
    have hM : ∀ i ∈ insert k t, 0 ≤ M i := fun i hi => (abs_nonneg _).trans (ha i hi)
    have hMk := hM k (mem_insert_self k t)
    have hPa : |∏ i ∈ t, a i| ≤ ∏ i ∈ t, M i := by
      rw [abs_prod]
      exact prod_le_prod₀ (fun i _ => abs_nonneg _) ha'
    have hPM : 0 ≤ ∏ i ∈ t, M i := prod_nonneg fun i hi => hM i (mem_insert_of_mem hi)
    have hbk := hb k (mem_insert_self k t)
    have habk := hab k (mem_insert_self k t)
    have hck := hc k (mem_insert_self k t)
    have hsum : 0 ≤ ∑ i ∈ t, c i := sum_nonneg fun i hi => hc i (mem_insert_of_mem hi)
    calc |a k * ∏ i ∈ t, a i - b k * ∏ i ∈ t, b i|
        = |(a k - b k) * ∏ i ∈ t, a i + b k * (∏ i ∈ t, a i - ∏ i ∈ t, b i)| := by
          congr 1; ring
      _ ≤ |a k - b k| * |∏ i ∈ t, a i| + |b k| * |∏ i ∈ t, a i - ∏ i ∈ t, b i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (c k * M k) * ∏ i ∈ t, M i + M k * ((∑ i ∈ t, c i) * ∏ i ∈ t, M i) :=
          add_le_add (mul_le_mul habk hPa (abs_nonneg _) (mul_nonneg hck hMk))
            (mul_le_mul hbk ih' (abs_nonneg _) hMk)
      _ = (c k + ∑ i ∈ t, c i) * (M k * ∏ i ∈ t, M i) := by ring

/-! ### Pointwise bounds on determinants -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem measurable_det_kernelMatrix {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable (fun y : ι → ℝ => (kernelMatrix K y).det) := by
  simp_rw [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => Measurable.const_mul ?_ _
  refine Finset.measurable_prod _ fun i _ => ?_
  simp only [kernelMatrix, Matrix.of_apply]
  have h2 : Measurable fun y : ι → ℝ => (y (σ i), y i) :=
    (measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i)
  exact hK.comp h2

theorem prod_sqrt_mul_sqrt_perm (m : ℝ → ℝ) (hm : ∀ x, 0 ≤ m x) (σ : Equiv.Perm ι) (y : ι → ℝ) :
    ∏ i, (√(m (y (σ i))) * √(m (y i))) = ∏ i, m (y i) := by
  rw [prod_mul_distrib, Equiv.prod_comp σ (fun i => √(m (y i))), ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => Real.mul_self_sqrt (hm _)

/-- `|det[K(y_i,y_j)]| ≤ k! ∏ m(y_i)`. -/
theorem abs_det_kernelMatrix_le {K : ℝ → ℝ → ℝ} (m : ℝ → ℝ) (hm : ∀ x, 0 ≤ m x)
    (hK : ∀ x y, |K x y| ≤ √(m x) * √(m y)) (y : ι → ℝ) :
    |(kernelMatrix K y).det| ≤ (Fintype.card ι).factorial * ∏ i, m (y i) := by
  rw [Matrix.det_apply']
  simp only [kernelMatrix, Matrix.of_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ σ : Equiv.Perm ι, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, K (y (σ i)) (y i)|
      ≤ ∏ i, m (y i) := by
    intro σ
    rw [abs_mul, abs_prod]
    have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, ← prod_sqrt_mul_sqrt_perm m hm σ y]
    exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hK _ _
  refine (sum_le_sum fun σ _ => this σ).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- `|det K₁ - det K₂| ≤ k! (k ε + 4 ∑_i 1_{Iᶜ}(y_i)) ∏_i m(y_i)`. -/
theorem abs_det_sub_det_le {K₁ K₂ : ℝ → ℝ → ℝ} (m : ℝ → ℝ) (hm : ∀ x, 0 ≤ m x)
    (hK₁ : ∀ x y, |K₁ x y| ≤ √(m x) * √(m y)) (hK₂ : ∀ x y, |K₂ x y| ≤ √(m x) * √(m y))
    (I : Set ℝ) (hI : ∀ x ∈ I, 1 ≤ m x) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ x ∈ I, ∀ y ∈ I, |K₁ x y - K₂ x y| ≤ ε) (y : ι → ℝ) :
    |(kernelMatrix K₁ y).det - (kernelMatrix K₂ y).det| ≤
      (Fintype.card ι).factorial *
        ((Fintype.card ι) * ε + 4 * ∑ i, Iᶜ.indicator (fun _ => (1 : ℝ)) (y i)) *
          ∏ i, m (y i) := by
  set ind : ℝ → ℝ := Iᶜ.indicator (fun _ => (1 : ℝ)) with hind
  have hind0 : ∀ x, 0 ≤ ind x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  -- entrywise bound
  have hentry : ∀ x y, |K₁ x y - K₂ x y| ≤ (ε + 2 * ind x + 2 * ind y) * (√(m x) * √(m y)) := by
    intro x y
    have hs : 0 ≤ √(m x) * √(m y) := by positivity
    by_cases hx : x ∈ I
    · by_cases hy : y ∈ I
      · have h1 : 1 ≤ √(m x) := Real.one_le_sqrt.2 (hI x hx)
        have h2 : 1 ≤ √(m y) := Real.one_le_sqrt.2 (hI y hy)
        have hx0 : ind x = 0 := Set.indicator_of_notMem (by simpa using hx) _
        have hy0 : ind y = 0 := Set.indicator_of_notMem (by simpa using hy) _
        have h12 : 1 ≤ √(m x) * √(m y) := by nlinarith
        calc |K₁ x y - K₂ x y| ≤ ε := hdiff x hx y hy
          _ ≤ ε * (√(m x) * √(m y)) := le_mul_of_one_le_right hε h12
          _ = _ := by rw [hx0, hy0]; ring
      · have : ind y = 1 := Set.indicator_of_mem (by simpa using hy) _
        calc |K₁ x y - K₂ x y| ≤ |K₁ x y| + |K₂ x y| := abs_sub _ _
          _ ≤ 2 * (√(m x) * √(m y)) := by linarith [hK₁ x y, hK₂ x y]
          _ ≤ (ε + 2 * ind x + 2 * ind y) * (√(m x) * √(m y)) := by
              apply mul_le_mul_of_nonneg_right _ hs
              rw [this]; linarith [hind0 x]
    · have : ind x = 1 := Set.indicator_of_mem (by simpa using hx) _
      calc |K₁ x y - K₂ x y| ≤ |K₁ x y| + |K₂ x y| := abs_sub _ _
        _ ≤ 2 * (√(m x) * √(m y)) := by linarith [hK₁ x y, hK₂ x y]
        _ ≤ (ε + 2 * ind x + 2 * ind y) * (√(m x) * √(m y)) := by
            apply mul_le_mul_of_nonneg_right _ hs
            rw [this]; linarith [hind0 y]
  rw [Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib]
  simp only [kernelMatrix, Matrix.of_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ σ : Equiv.Perm ι,
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, K₁ (y (σ i)) (y i) -
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, K₂ (y (σ i)) (y i)|
      ≤ ((Fintype.card ι) * ε + 4 * ∑ i, ind (y i)) * ∏ i, m (y i) := by
    intro σ
    rw [← mul_sub, abs_mul]
    have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, ← prod_sqrt_mul_sqrt_perm m hm σ y]
    refine (abs_prod_sub_prod_le univ _ _ _ (fun i => ε + 2 * ind (y (σ i)) + 2 * ind (y i))
      (fun i _ => hK₁ _ _) (fun i _ => hK₂ _ _) (fun i _ => hentry _ _)
      (fun i _ => by linarith [hind0 (y (σ i)), hind0 (y i)])).trans ?_
    apply le_of_eq
    congr 1
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← mul_sum,
      Equiv.sum_comp σ (fun i => ind (y i))]
    ring
  refine (sum_le_sum fun σ _ => this σ).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
  ring

/-! ### Integrated bounds -/

theorem norm_prod_cexp_mul (τ : ι → ℂ) (y : ι → ℝ) :
    ‖∏ i, Complex.exp (τ i * y i)‖ = ∏ i, Real.exp ((τ i).re * y i) := by
  rw [norm_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.norm_exp]
  congr 1
  simp

theorem measurable_corrIntegrand {K : ℝ → ℝ → ℝ} (hKm : Measurable (Function.uncurry K))
    (τ : ι → ℂ) :
    Measurable (fun y : ι → ℝ => (∏ i, Complex.exp (τ i * y i)) * ((kernelMatrix K y).det : ℂ)) := by
  refine Measurable.mul ?_ (Complex.measurable_ofReal.comp (measurable_det_kernelMatrix hKm))
  refine Finset.measurable_prod _ fun i _ => ?_
  exact Complex.measurable_exp.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp (measurable_pi_apply i)))

/-- The integrand of a correlation integral is integrable, dominated by
`k! ∏_i e^{(Re τ_i) y_i} m(y_i)`. -/
theorem integrable_corrIntegrand {K : ℝ → ℝ → ℝ} (hKm : Measurable (Function.uncurry K))
    (m : ℝ → ℝ) (hm : ∀ x, 0 ≤ m x) (hK : ∀ x y, |K x y| ≤ √(m x) * √(m y)) (τ : ι → ℂ)
    (hint : ∀ i, Integrable (fun x => Real.exp ((τ i).re * x) * m x)) :
    Integrable (fun y : ι → ℝ => (∏ i, Complex.exp (τ i * y i)) * ((kernelMatrix K y).det : ℂ))
      (Measure.pi fun _ => volume) := by
  have hdom : Integrable (fun y : ι → ℝ =>
      ((Fintype.card ι).factorial : ℝ) * ∏ i, (Real.exp ((τ i).re * y i) * m (y i)))
      (Measure.pi fun _ => volume) :=
    (Integrable.fintype_prod (f := fun i x => Real.exp ((τ i).re * x) * m x)
      (μ := fun _ => volume) hint).const_mul _
  refine hdom.mono' (measurable_corrIntegrand hKm τ).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [norm_mul, norm_prod_cexp_mul, Complex.norm_real, Real.norm_eq_abs, prod_mul_distrib]
  have h1 := abs_det_kernelMatrix_le m hm hK y
  have h2 : 0 ≤ ∏ i, Real.exp ((τ i).re * y i) := prod_nonneg fun i _ => (Real.exp_pos _).le
  calc (∏ i, Real.exp ((τ i).re * y i)) * |(kernelMatrix K y).det|
      ≤ (∏ i, Real.exp ((τ i).re * y i)) * ((Fintype.card ι).factorial * ∏ i, m (y i)) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-- `|C_K(τ)| ≤ k! ∏_i ∫ e^{(Re τ_i) x} m(x) dx`. -/
theorem norm_corrIntegralC_le {K : ℝ → ℝ → ℝ} (hKm : Measurable (Function.uncurry K))
    (m : ℝ → ℝ) (hm : ∀ x, 0 ≤ m x) (hK : ∀ x y, |K x y| ≤ √(m x) * √(m y)) (τ : ι → ℂ)
    (hint : ∀ i, Integrable (fun x => Real.exp ((τ i).re * x) * m x)) :
    ‖corrIntegralC K τ‖ ≤
      (Fintype.card ι).factorial * ∏ i, ∫ x, Real.exp ((τ i).re * x) * m x := by
  unfold corrIntegralC
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_fintype_prod_eq_prod (f := fun i x => Real.exp ((τ i).re * x) * m x)
    (μ := fun _ => volume), ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _)
    ((Integrable.fintype_prod (f := fun i x => Real.exp ((τ i).re * x) * m x)
      (μ := fun _ => volume) hint).const_mul _) (ae_of_all _ fun y => ?_)
  simp only
  rw [norm_mul, norm_prod_cexp_mul, Complex.norm_real, Real.norm_eq_abs, prod_mul_distrib]
  have h1 := abs_det_kernelMatrix_le m hm hK y
  have h2 : 0 ≤ ∏ i, Real.exp ((τ i).re * y i) := prod_nonneg fun i _ => (Real.exp_pos _).le
  calc (∏ i, Real.exp ((τ i).re * y i)) * |(kernelMatrix K y).det|
      ≤ (∏ i, Real.exp ((τ i).re * y i)) * ((Fintype.card ι).factorial * ∏ i, m (y i)) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-- **Kernel comparison for one correlation integral.** -/
theorem norm_corrIntegralC_sub_le {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁m : Measurable (Function.uncurry K₁)) (hK₂m : Measurable (Function.uncurry K₂))
    (m : ℝ → ℝ) (hm : ∀ x, 0 ≤ m x)
    (hK₁ : ∀ x y, |K₁ x y| ≤ √(m x) * √(m y)) (hK₂ : ∀ x y, |K₂ x y| ≤ √(m x) * √(m y))
    {I : Set ℝ} (hImeas : MeasurableSet I) (hI : ∀ x ∈ I, 1 ≤ m x) {ε T Λ : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ x ∈ I, ∀ y ∈ I, |K₁ x y - K₂ x y| ≤ ε) (τ : ι → ℂ)
    (hint : ∀ i, Integrable (fun x => Real.exp ((τ i).re * x) * m x))
    (hΛ : ∀ i, ∫ x, Real.exp ((τ i).re * x) * m x ≤ Λ) (hΛ1 : 1 ≤ Λ)
    (hT : ∀ i, ∫ x in Iᶜ, Real.exp ((τ i).re * x) * m x ≤ T) :
    ‖corrIntegralC K₁ τ - corrIntegralC K₂ τ‖ ≤
      (Fintype.card ι).factorial * (Fintype.card ι) * (ε + 4 * T) * Λ ^ Fintype.card ι := by
  set k := Fintype.card ι
  set v : ι → ℝ → ℝ := fun i x => Real.exp ((τ i).re * x) * m x with hv
  set ind : ℝ → ℝ := Iᶜ.indicator (fun _ => (1 : ℝ)) with hind
  -- the one-variable factors
  set h : ι → ι → ℝ → ℝ := fun j i => if i = j then Iᶜ.indicator (v i) else v i with hh
  have hv0 : ∀ i x, 0 ≤ v i x := fun i x => mul_nonneg (Real.exp_pos _).le (hm x)
  have hhint : ∀ j i, Integrable (h j i) := by
    intro j i
    by_cases hij : i = j
    · simp only [hh, if_pos hij]; exact (hint i).indicator hImeas.compl
    · simp only [hh, if_neg hij]; exact hint i
  -- pointwise domination
  set g : (ι → ℝ) → ℝ := fun y =>
    (k.factorial : ℝ) * ((k : ℝ) * ε * (∏ i, v i (y i)) + 4 * ∑ j, ∏ i, h j i (y i)) with hg
  have hgint : Integrable g (Measure.pi fun _ => volume) := by
    refine Integrable.const_mul (Integrable.add ?_ ?_) _
    · exact (Integrable.fintype_prod (f := v) (μ := fun _ => volume) hint).const_mul _
    · exact (integrable_finsetSum _ fun j _ =>
        Integrable.fintype_prod (f := h j) (μ := fun _ => volume) (hhint j)).const_mul _
  have hprod_h : ∀ j (y : ι → ℝ), ∏ i, h j i (y i) = ind (y j) * ∏ i, v i (y i) := by
    intro j y
    by_cases hyj : y j ∈ I
    · have h0 : h j j (y j) = 0 := by
        simp only [hh, if_pos rfl]
        exact Set.indicator_of_notMem (by simpa using hyj) _
      rw [prod_eq_zero (mem_univ j) h0,
        show ind (y j) = 0 from Set.indicator_of_notMem (by simpa using hyj) _, zero_mul]
    · have hind1 : ind (y j) = 1 := Set.indicator_of_mem (by simpa using hyj) _
      rw [hind1, one_mul]
      refine prod_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        simp only [hh, if_pos rfl]
        exact Set.indicator_of_mem (by simpa using hyj) _
      · simp only [hh, if_neg hij]
  have hpt : ∀ y : ι → ℝ,
      ‖(∏ i, Complex.exp (τ i * y i)) * (((kernelMatrix K₁ y).det : ℂ) - (kernelMatrix K₂ y).det)‖
        ≤ g y := by
    intro y
    rw [norm_mul, norm_prod_cexp_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_det_sub_det_le m hm hK₁ hK₂ I hI hε hdiff y
    have h2 : 0 ≤ ∏ i, Real.exp ((τ i).re * y i) := prod_nonneg fun i _ => (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left h1 h2).trans (le_of_eq ?_)
    have e1 : ∑ j, ∏ i, h j i (y i) = (∑ j, ind (y j)) * ∏ i, v i (y i) := by
      rw [sum_mul]; exact sum_congr rfl fun j _ => hprod_h j y
    have e2 : ∏ i, v i (y i) = (∏ i, Real.exp ((τ i).re * y i)) * ∏ i, m (y i) :=
      prod_mul_distrib
    show _ = (k.factorial : ℝ) * ((k : ℝ) * ε * (∏ i, v i (y i)) + 4 * ∑ j, ∏ i, h j i (y i))
    rw [e1, e2]
    ring
  -- the difference as one integral
  have hdiffint : corrIntegralC K₁ τ - corrIntegralC K₂ τ =
      ∫ y : ι → ℝ, (∏ i, Complex.exp (τ i * y i)) *
        (((kernelMatrix K₁ y).det : ℂ) - (kernelMatrix K₂ y).det) ∂(Measure.pi fun _ => volume) := by
    unfold corrIntegralC
    rw [← integral_sub (integrable_corrIntegrand hK₁m m hm hK₁ τ hint)
      (integrable_corrIntegrand hK₂m m hm hK₂ τ hint)]
    congr 1
    funext y
    ring
  rw [hdiffint]
  refine (norm_integral_le_of_norm_le hgint (ae_of_all _ hpt)).trans ?_
  -- integrate the domination
  have hintg : ∫ y, g y ∂(Measure.pi fun _ => volume) =
      (k.factorial : ℝ) * ((k : ℝ) * ε * (∏ i, ∫ x, v i x) +
        4 * ∑ j, ∏ i, ∫ x, h j i x) := by
    simp only [hg]
    rw [integral_const_mul, integral_add
      ((Integrable.fintype_prod (f := v) (μ := fun _ => volume) hint).const_mul _)
      ((integrable_finsetSum _ fun j _ =>
        Integrable.fintype_prod (f := h j) (μ := fun _ => volume) (hhint j)).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ => Integrable.fintype_prod (f := h j) (μ := fun _ => volume) (hhint j)]
    have e1 : ∫ y : ι → ℝ, ∏ i, v i (y i) ∂(Measure.pi fun _ => volume) = ∏ i, ∫ x, v i x :=
      integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure ℝ)) v
    have e2 : ∀ j, ∫ y : ι → ℝ, ∏ i, h j i (y i) ∂(Measure.pi fun _ => volume) =
        ∏ i, ∫ x, h j i x :=
      fun j => integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure ℝ)) (h j)
    rw [e1, Finset.sum_congr rfl fun j _ => e2 j]
  rw [hintg]
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hvint0 : ∀ i, 0 ≤ ∫ x, v i x := fun i => integral_nonneg fun x => hv0 i x
  have hP1 : ∏ i, ∫ x, v i x ≤ Λ ^ k := by
    calc ∏ i, ∫ x, v i x ≤ ∏ _i : ι, Λ := prod_le_prod₀ (fun i _ => hvint0 i) fun i _ => hΛ i
      _ = Λ ^ k := by rw [prod_const, card_univ]
  have hP2 : ∀ j, ∏ i, ∫ x, h j i x ≤ T * Λ ^ k := by
    intro j
    have hT0 : 0 ≤ T := (setIntegral_nonneg hImeas.compl fun x _ => hv0 j x).trans (hT j)
    have hfac : ∀ i, ∫ x, h j i x = if i = j then ∫ x in Iᶜ, v i x else ∫ x, v i x := by
      intro i
      by_cases hij : i = j
      · simp only [hh, if_pos hij]; exact integral_indicator hImeas.compl
      · simp only [hh, if_neg hij]
    have hle : ∀ i, ∫ x, h j i x ≤ if i = j then T else Λ := by
      intro i
      rw [hfac]
      split_ifs with hij
      · exact hT i
      · exact hΛ i
    have h0 : ∀ i, 0 ≤ ∫ x, h j i x := fun i => by
      rw [hfac]
      split_ifs
      · exact setIntegral_nonneg hImeas.compl fun x _ => hv0 i x
      · exact hvint0 i
    calc ∏ i, ∫ x, h j i x ≤ ∏ i, (if i = j then T else Λ) :=
          prod_le_prod₀ (fun i _ => h0 i) fun i _ => hle i
      _ = T * ∏ i ∈ univ.erase j, (if i = j then T else Λ) := by
          rw [← mul_prod_erase univ _ (mem_univ j), if_pos rfl]
      _ = T * Λ ^ (k - 1) := by
          rw [prod_congr rfl fun i hi => if_neg (ne_of_mem_erase hi), prod_const, card_erase_of_mem
            (mem_univ j), card_univ]
      _ ≤ T * Λ ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ1 (Nat.sub_le k 1)) hT0
  have hsum : ∑ j, ∏ i, ∫ x, h j i x ≤ k * (T * Λ ^ k) := by
    calc ∑ j, ∏ i, ∫ x, h j i x ≤ ∑ _j : ι, T * Λ ^ k := sum_le_sum fun j _ => hP2 j
      _ = k * (T * Λ ^ k) := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
  calc (k.factorial : ℝ) * ((k : ℝ) * ε * (∏ i, ∫ x, v i x) + 4 * ∑ j, ∏ i, ∫ x, h j i x)
      ≤ (k.factorial : ℝ) * ((k : ℝ) * ε * Λ ^ k + 4 * (k * (T * Λ ^ k))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hP1 (mul_nonneg hk0 hε))
          (mul_le_mul_of_nonneg_left hsum (by norm_num))) hf0
    _ = (k.factorial : ℝ) * k * (ε + 4 * T) * Λ ^ k := by ring

end MellinAveraging.ThermalMoments

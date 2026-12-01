import Mathlib
import MellinAveraging.GUE.Tridiagonalize

/-!
# `χ²_{2J}/2` is `Gamma(J, 1)`

For `x ~ N(0,1)^{2J}` (indexed by `Fin J ⊕ Fin J`), `(∑ xᵢ²)/2 ~ Gamma(J, 1)`. Hence the law
`GUE.chiLaw J` of `χ_{2J}/√2 = √((∑ xᵢ²)/2)` has square `Gamma(J, 1)`:

* `measure_eq_of_mgf_eqOn`: two probability laws on `ℝ` whose moment generating functions are
  finite and agree on an open interval `(-ε, ε)` coincide (analytic continuation of the complex
  mgf to the imaginary axis, then `Measure.ext_of_charFun`).
* `map_halfSumSq_eq_gamma`: `(N(0,1)^{2J}).map (fun x ↦ (∑ xᵢ²)/2) = gammaMeasure J 1`
  (both mgfs equal `(1 - t)⁻ᴶ` for `t < 1`).
* `map_sq_chiLaw`: `(GUE.chiLaw J).map (· ^ 2) = gammaMeasure J 1`.
* `cdf_chiLaw`: `cdf (chiLaw J) y = cdf (gammaMeasure J 1) (y²)` for `y ≥ 0`;
  `cdf_chiLaw_of_neg`: `cdf (chiLaw J) y = 0` for `y < 0`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace MellinAveraging.I5Compare

/-- **Uniqueness from the mgf near `0`.** Two probability measures on `ℝ` whose exponential
moments `∫ e^{tx}` are finite and equal for `t ∈ (-ε, ε)` are equal. -/
theorem measure_eq_of_mgf_eqOn {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    (hμ : ∀ t ∈ Ioo (-ε) ε, Integrable (fun x => rexp (t * x)) μ)
    (hν : ∀ t ∈ Ioo (-ε) ε, Integrable (fun x => rexp (t * x)) ν)
    (h : ∀ t ∈ Ioo (-ε) ε, mgf id μ t = mgf id ν t) : μ = ν := by
  set S : Set ℂ := {z | z.re ∈ Ioo (-ε) ε} with hS
  have hSμ : S ⊆ {z | z.re ∈ interior (integrableExpSet id μ)} := fun z hz =>
    interior_maximal (fun t ht => hμ t ht) isOpen_Ioo hz
  have hSν : S ⊆ {z | z.re ∈ interior (integrableExpSet id ν)} := fun z hz =>
    interior_maximal (fun t ht => hν t ht) isOpen_Ioo hz
  have hA : AnalyticOnNhd ℂ (complexMGF id μ) S := analyticOnNhd_complexMGF.mono hSμ
  have hB : AnalyticOnNhd ℂ (complexMGF id ν) S := analyticOnNhd_complexMGF.mono hSν
  have hconn : IsPreconnected S :=
    ((convex_Ioo (-ε) ε).linear_preimage Complex.reLm).isPreconnected
  have h0 : (0 : ℂ) ∈ S := by simp [hS, hε]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), complexMGF id μ z = complexMGF id ν z := by
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
        complexMGF id μ (x : ℂ) = complexMGF id ν (x : ℂ) := by
      have hmem : Ioo (-ε) ε ∈ 𝓝[≠] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) hε)
      filter_upwards [hmem] with x hx
      rw [complexMGF_ofReal, complexMGF_ofReal, h x hx]
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    exact ht.frequently hev.frequently
  have hEq := hA.eqOn_of_preconnected_of_frequently_eq hB hconn h0 hfreq
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact hEq (by simp [hS, hε])

/-- `E e^{t x²/2} = (1 - t)^{-1/2}` for `x ~ N(0,1)`, `t < 1`. -/
lemma integral_exp_mul_sq_half_gaussian {t : ℝ} (ht : t < 1) :
    ∫ x, rexp (t * (x ^ 2 / 2)) ∂gaussianReal 0 1 = (√(1 - t))⁻¹ := by
  have h1t : 0 < 1 - t := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • rexp (t * (x ^ 2 / 2)) =
      (√(2 * π))⁻¹ * rexp (-((1 - t) / 2) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian]
  have h2 : π / ((1 - t) / 2) = (2 * π) / (1 - t) := by field_simp
  rw [h2, Real.sqrt_div' _ h1t.le]
  have h3 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h4 : 0 < √(1 - t) := Real.sqrt_pos.2 h1t
  field_simp

/-- `E e^{t (∑ xᵢ²)/2} = (1 - t)^{-J}` for `x ~ N(0,1)^{2J}`, `t < 1`. -/
lemma integral_exp_halfSumSq {J : ℕ} {t : ℝ} (ht : t < 1) :
    ∫ x, rexp (t * ((∑ i, x i ^ 2) / 2))
        ∂(Measure.pi fun _ : Fin J ⊕ Fin J => gaussianReal 0 1) = ((1 - t)⁻¹) ^ J := by
  have h : ∀ x : Fin J ⊕ Fin J → ℝ,
      rexp (t * ((∑ i, x i ^ 2) / 2)) = ∏ i, rexp (t * (x i ^ 2 / 2)) := by
    intro x
    rw [← Real.exp_sum, Finset.sum_div, Finset.mul_sum]
  simp_rw [h]
  rw [integral_fintype_prod_eq_pow (fun y => rexp (t * (y ^ 2 / 2))),
    integral_exp_mul_sq_half_gaussian ht]
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [← two_mul, pow_mul, inv_pow, Real.sq_sqrt (by linarith)]

/-- `E e^{tY} = (1 - t)^{-J}` for `Y ~ Gamma(J, 1)`, `t < 1`. -/
lemma integral_exp_gamma {J : ℕ} (hJ : 1 ≤ J) {t : ℝ} (ht : t < 1) :
    ∫ x, rexp (t * x) ∂gammaMeasure J 1 = ((1 - t)⁻¹) ^ J := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h1t : 0 < 1 - t := by linarith
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (f := gammaPDF J 1)
    (measurable_gammaPDFReal _ _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∀ x, (gammaPDF J 1 x).toReal • rexp (t * x) = gammaPDFReal J 1 x * rexp (t * x) := by
    intro x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hJ' one_pos x), smul_eq_mul]
  simp_rw [h1]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0) (fun x hx => by
      simp only [mem_Ici, not_le] at hx
      simp [gammaPDFReal, not_le.2 hx])]
  rw [integral_Ici_eq_integral_Ioi]
  have h2 : ∀ x ∈ Ioi (0 : ℝ), gammaPDFReal J 1 x * rexp (t * x) =
      (Gamma J)⁻¹ * (x ^ ((J : ℝ) - 1) * rexp (-((1 - t) * x))) := by
    intro x hx
    have hx' : 0 ≤ x := le_of_lt hx
    simp only [gammaPDFReal, hx', ↓reduceIte, Real.one_rpow]
    have he : rexp (-((1 - t) * x)) = rexp (-(1 * x)) * rexp (t * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi hJ' h1t, Real.rpow_natCast, one_div]
  have hG : Gamma J ≠ 0 := (Real.Gamma_pos_of_pos hJ').ne'
  field_simp

/-- **`χ²_{2J}/2 ~ Gamma(J, 1)`**: half the squared norm of `2J` independent unit Gaussians. -/
theorem map_halfSumSq_eq_gamma {J : ℕ} (hJ : 1 ≤ J) :
    (Measure.pi fun _ : Fin J ⊕ Fin J => gaussianReal 0 1).map (fun x => (∑ i, x i ^ 2) / 2)
      = gammaMeasure J 1 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have := isProbabilityMeasure_gammaMeasure hJ' one_pos
  have hmeas : Measurable (fun x : Fin J ⊕ Fin J → ℝ => (∑ i, x i ^ 2) / 2) := by fun_prop
  refine measure_eq_of_mgf_eqOn one_pos (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · rw [integrable_map_measure (by fun_prop) hmeas.aemeasurable]
    apply Integrable.of_integral_ne_zero
    simp only [Function.comp_def]
    rw [integral_exp_halfSumSq ht.2]
    exact pow_ne_zero _ (inv_ne_zero (sub_pos.2 ht.2).ne')
  · apply Integrable.of_integral_ne_zero
    rw [integral_exp_gamma hJ ht.2]
    exact pow_ne_zero _ (inv_ne_zero (sub_pos.2 ht.2).ne')
  · rw [mgf_id_map hmeas.aemeasurable]
    simp only [mgf, id]
    rw [integral_exp_halfSumSq ht.2, integral_exp_gamma hJ ht.2]

/-- **Deliverable 1.** The square of `χ_{2J}/√2` is `Gamma(J, 1)`. -/
theorem map_sq_chiLaw {J : ℕ} (hJ : 1 ≤ J) :
    (GUE.chiLaw J).map (fun y => y ^ 2) = gammaMeasure J 1 := by
  rw [GUE.chiLaw, Measure.map_map (by fun_prop) (by fun_prop), ← map_halfSumSq_eq_gamma hJ]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [Real.sq_sqrt (by positivity)]

/-- The CDF of `χ_{2J}/√2` at `y ≥ 0` is the `Gamma(J, 1)` CDF at `y²`. -/
theorem cdf_chiLaw {J : ℕ} (hJ : 1 ≤ J) {y : ℝ} (hy : 0 ≤ y) :
    cdf (GUE.chiLaw J) y = cdf (gammaMeasure J 1) (y ^ 2) := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have := isProbabilityMeasure_gammaMeasure hJ' one_pos
  rw [cdf_eq_real, cdf_eq_real, ← map_halfSumSq_eq_gamma hJ, GUE.chiLaw, measureReal_def,
    measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext x
  simp only [mem_preimage, mem_Iic]
  exact Real.sqrt_le_left hy

/-- The CDF of `χ_{2J}/√2` vanishes on `(-∞, 0)`. -/
theorem cdf_chiLaw_of_neg (J : ℕ) {y : ℝ} (hy : y < 0) : cdf (GUE.chiLaw J) y = 0 := by
  rw [cdf_eq_real, GUE.chiLaw, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have : (fun x : Fin J ⊕ Fin J → ℝ => √((∑ i, x i ^ 2) / 2)) ⁻¹' Iic y = ∅ := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hy (Real.sqrt_nonneg _)
  rw [this, measure_empty, ENNReal.toReal_zero]

end MellinAveraging.I5Compare

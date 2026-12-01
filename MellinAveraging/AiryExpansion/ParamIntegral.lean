import Mathlib

/-!
# Entire parametric integrals `z ↦ ∫ e^{z L(x)} g(x) dμ(x)`

If `e^{a |L|} |g|` is integrable for every `a ≥ 0`, then `z ↦ ∫ e^{z L} g` is an entire function
(`differentiable_integral_cexp_mul`), and on real `z = ε` it is the real integral
`∫ e^{ε L} g` (`integral_cexp_mul_ofReal`). This is how the rescaled Airy traces are shown to be
entire functions of `ε = 2/u`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set Metric

namespace MellinAveraging.AiryExpansion

theorem norm_cexp_mul_ofReal_le (z : ℂ) (r : ℝ) : ‖cexp (z * r)‖ ≤ Real.exp (‖z‖ * |r|) := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal]
  apply Real.exp_le_exp.mpr
  calc z.re * r ≤ |z.re * r| := le_abs_self _
    _ = |z.re| * |r| := abs_mul _ _
    _ ≤ ‖z‖ * |r| := by gcongr; exact Complex.abs_re_le_norm z

/-- **Entire parametric integrals.** -/
theorem differentiable_integral_cexp_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {L : α → ℝ} {g : α → ℂ} (hL : Measurable L) (hg : AEStronglyMeasurable g μ)
    (hint : ∀ a : ℝ, Integrable (fun x => Real.exp (a * |L x|) * ‖g x‖) μ) :
    Differentiable ℂ (fun z : ℂ => ∫ x, cexp (z * L x) * g x ∂μ) := by
  intro z₀
  have hmeasL : Measurable fun x => (L x : ℂ) := Complex.measurable_ofReal.comp hL
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun x => cexp (z * L x) * g x) μ := by
    intro z
    have : Measurable fun x => cexp (z * L x) :=
      Complex.measurable_exp.comp (measurable_const.mul hmeasL)
    exact this.aestronglyMeasurable.mul hg
  have hF_int : Integrable (fun x => cexp (z₀ * L x) * g x) μ := by
    refine (hint ‖z₀‖).mono' (hmeas z₀) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_cexp_mul_ofReal_le z₀ (L x)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (fun x => (L x : ℂ) * cexp (z₀ * L x) * g x) μ := by
    have h1 : AEStronglyMeasurable (fun x => (L x : ℂ)) μ := hmeasL.aestronglyMeasurable
    have := h1.mul (hmeas z₀)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]; ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := z₀)
    (F := fun z x => cexp (z * L x) * g x)
    (F' := fun z x => (L x : ℂ) * cexp (z * L x) * g x)
    (bound := fun x => Real.exp ((‖z₀‖ + 2) * |L x|) * ‖g x‖)
    (ball_mem_nhds z₀ one_pos) (Eventually.of_forall hmeas) hF_int hF'_meas ?_ (hint _) ?_
  · exact key.2.differentiableAt
  · refine Eventually.of_forall fun x z hz => ?_
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 := by linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |L x| ≤ Real.exp (|L x|) := by linarith [Real.add_one_le_exp (|L x|)]
    have h2 : ‖cexp (z * L x)‖ ≤ Real.exp ((‖z₀‖ + 1) * |L x|) :=
      (norm_cexp_mul_ofReal_le z (L x)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz' (abs_nonneg _)))
    calc |L x| * ‖cexp (z * L x)‖ * ‖g x‖
        ≤ Real.exp (|L x|) * Real.exp ((‖z₀‖ + 1) * |L x|) * ‖g x‖ := by gcongr
      _ = Real.exp ((‖z₀‖ + 2) * |L x|) * ‖g x‖ := by rw [← Real.exp_add]; ring_nf
  · refine Eventually.of_forall fun x z _ => ?_
    have := ((hasDerivAt_mul_const (x := z) (L x : ℂ)).cexp).mul_const (g x)
    convert this using 1
    ring

/-- On real parameters the complex parametric integral is the real one. -/
theorem integral_cexp_mul_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (L g : α → ℝ) (ε : ℝ) :
    ∫ x, cexp ((ε : ℂ) * L x) * (g x : ℂ) ∂μ = ((∫ x, Real.exp (ε * L x) * g x ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  congr 1; funext x
  push_cast
  rfl

/-- `e^{a|r| - κ r²}` is integrable on `ℝ` for `κ > 0`. -/
theorem integrable_exp_mul_abs_sub_mul_sq (a : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun r : ℝ => Real.exp (a * |r| - κ * r ^ 2)) := by
  have hint := (integrable_exp_neg_mul_sq (b := κ / 2) (by positivity)).const_mul
    (Real.exp (a ^ 2 / (2 * κ)))
  have hc : Continuous fun r : ℝ => Real.exp (a * |r| - κ * r ^ 2) := by fun_prop
  refine hint.mono' hc.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h2 : 0 ≤ (a - κ * |r|) ^ 2 / (2 * κ) := by positivity
  have h1 : a * |r| = a ^ 2 / (2 * κ) + κ / 2 * |r| ^ 2 - (a - κ * |r|) ^ 2 / (2 * κ) := by
    field_simp; ring
  rw [sq_abs] at h1
  linarith

end MellinAveraging.AiryExpansion

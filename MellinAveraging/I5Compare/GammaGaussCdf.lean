import MellinAveraging.I5Compare.CouplingDefs

/-!
# CDF calculus for the Gamma and standard Gaussian laws

Helper file for `GammaGauss.lean`: the CDFs of `gammaMeasure a 1` and `gaussianReal 0 1` are
continuous, differentiable (with derivative the density) where the density is continuous, and the
Gamma CDF vanishes on `(-∞, 0]`.  Also: monotonicity on half-lines from derivative signs.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology Set

namespace MellinAveraging.I5Compare

/-- The Gamma density is integrable. -/
lemma integrable_gammaPDFReal_aux {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) := by
  have h : (fun x => (gammaPDF a r x).toReal) = gammaPDFReal a r := by
    funext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x)]
  rw [← h]
  refine integrable_toReal_of_lintegral_ne_top ?_ ?_
  · exact (measurable_gammaPDFReal a r).ennreal_ofReal.aemeasurable
  · rw [lintegral_gammaPDF_eq_one ha hr]; exact ENNReal.one_ne_top

/-- A CDF given by an integrable density is `cdf a + ∫_a^b f`. -/
lemma cdf_eq_add_integral_of_density {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f) (hμ : ∀ x, cdf μ x = ∫ t in Iic x, f t) (a b : ℝ) :
    cdf μ b = cdf μ a + ∫ t in a..b, f t := by
  rw [hμ b, hμ a, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

lemma hasDerivAt_cdf_of_density {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f) (hμ : ∀ x, cdf μ x = ∫ t in Iic x, f t) (hmeas : StronglyMeasurable f)
    {x : ℝ} (hc : ContinuousAt f x) : HasDerivAt (cdf μ) (f x) x := by
  have h := (intervalIntegral.integral_hasDerivAt_right (a := 0) hf.intervalIntegrable
    hmeas.stronglyMeasurableAtFilter hc).const_add (cdf μ 0)
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun b => cdf_eq_add_integral_of_density hf hμ 0 b)

lemma continuous_cdf_of_density {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f) (hμ : ∀ x, cdf μ x = ∫ t in Iic x, f t) : Continuous (cdf μ) := by
  have h : Continuous fun b => cdf μ 0 + ∫ t in (0 : ℝ)..b, f t :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0)
  exact h.congr fun b => (cdf_eq_add_integral_of_density hf hμ 0 b).symm

lemma continuousAt_gammaPDFReal_one {a y : ℝ} (hy : 0 < y) :
    ContinuousAt (gammaPDFReal a 1) y := by
  have h : (fun x => 1 ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(1 * x)))
      =ᶠ[𝓝 y] gammaPDFReal a 1 := by
    filter_upwards [Ioi_mem_nhds hy] with x hx
    simp only [gammaPDFReal, le_of_lt (mem_Ioi.1 hx), ↓reduceIte]
  refine ContinuousAt.congr ?_ h
  have h1 : ContinuousAt (fun x : ℝ => x ^ (a - 1)) y :=
    Real.continuousAt_rpow_const _ _ (Or.inl hy.ne')
  exact (continuousAt_const.mul h1).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt

/-- Derivative of the `Gamma(a, 1)` CDF at `y > 0`. -/
lemma hasDerivAt_cdf_gamma {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (cdf (gammaMeasure a 1)) (gammaPDFReal a 1 y) y :=
  hasDerivAt_cdf_of_density (integrable_gammaPDFReal_aux ha one_pos)
    (cdf_gammaMeasure_eq_integral ha one_pos) (stronglyMeasurable_gammaPDFReal a 1)
    (continuousAt_gammaPDFReal_one hy)

lemma continuous_cdf_gamma {a : ℝ} (ha : 0 < a) : Continuous (cdf (gammaMeasure a 1)) :=
  continuous_cdf_of_density (integrable_gammaPDFReal_aux ha one_pos)
    (cdf_gammaMeasure_eq_integral ha one_pos)

lemma cdf_gamma_eq_zero_of_nonpos {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : y ≤ 0) :
    cdf (gammaMeasure a 1) y = 0 := by
  have h0 : cdf (gammaMeasure a 1) 0 = 0 := by
    rw [cdf_gammaMeasure_eq_integral ha one_pos, integral_Iic_eq_integral_Iio]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    simp [gammaPDFReal, not_le.2 (mem_Iio.1 hx)]
  exact le_antisymm ((monotone_cdf _ hy).trans_eq h0) (cdf_nonneg _ _)

lemma cdf_gaussianReal_std_eq (x : ℝ) :
    cdf (gaussianReal 0 1) x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun t _ => gaussianPDFReal_nonneg 0 1 t)]

lemma continuous_gaussianPDFReal_std : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal; fun_prop

/-- Derivative of the standard normal CDF. -/
lemma hasDerivAt_cdf_gauss (t : ℝ) :
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
  hasDerivAt_cdf_of_density (integrable_gaussianPDFReal 0 1) cdf_gaussianReal_std_eq
    (measurable_gaussianPDFReal 0 1).stronglyMeasurable continuous_gaussianPDFReal_std.continuousAt

lemma continuous_cdf_gauss : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_cdf_of_density (integrable_gaussianPDFReal 0 1) cdf_gaussianReal_std_eq

/-! ### Monotonicity on half-lines from derivative signs -/

lemma antitoneOn_Ici_of_hasDerivAt {H H' : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt H (H' t) t)
    (hs : ∀ t, 0 < t → H' t ≤ 0) : AntitoneOn H (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun t ht => (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; intro t ht; rw [(hd t (le_of_lt ht)).deriv]; exact hs t ht

lemma monotoneOn_Ici_of_hasDerivAt {H H' : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt H (H' t) t)
    (hs : ∀ t, 0 < t → 0 ≤ H' t) : MonotoneOn H (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun t ht => (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; intro t ht; rw [(hd t (le_of_lt ht)).deriv]; exact hs t ht

lemma monotoneOn_Iic_of_hasDerivAt {H H' : ℝ → ℝ} (hd : ∀ t, t ≤ 0 → HasDerivAt H (H' t) t)
    (hs : ∀ t, t < 0 → 0 ≤ H' t) : MonotoneOn H (Iic 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [interior_Iic]
    exact fun t ht => (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Iic]; intro t ht; rw [(hd t (le_of_lt ht)).deriv]; exact hs t ht

end MellinAveraging.I5Compare

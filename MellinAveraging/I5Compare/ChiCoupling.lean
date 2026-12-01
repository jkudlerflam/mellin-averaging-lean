import Mathlib
import MellinAveraging.GUE.Tridiagonalize
import MellinAveraging.I5Compare.CouplingDefs
import MellinAveraging.I5Compare.ChiCouplingLaw

/-!
# The χ–Gauss quantile coupling (PROOF_I5prime.md §7)

`Φ` = standard normal CDF, `F_J` = CDF of `χ_{2J}/√2` (`GUE.chiLaw J`), `G_J` = CDF of
`Gamma(J, 1)`; by `cdf_chiLaw`, `F_J(y) = G_J(y²)` for `y ≥ 0`.

* `chiQuant J r = inf {y ≥ 0 | Φ(r) ≤ F_J(y)}`: the quantile coupling `T_J = F_J⁻¹ ∘ Φ`
  (equivalently `T_J = √(G_J⁻¹ ∘ Φ)`, see `chiQuant_eq_sqrt`).
* `chiQuant_le_iff`: the Galois connection `T_J(r) ≤ y ↔ Φ(r) ≤ F_J(y)`.
* `measurable_chiQuant`, `chiQuant_nonneg`, `monotone_chiQuant`.
* `map_chiQuant` / `map_chiQuant_all`: `(gaussianReal 0 1).map (chiQuant J) = GUE.chiLaw J`
  (every `J`).
* `gammaQuant`, `gammaQuant_eq_sq`, `chiQuant_eq_sqrt`: `T_J = √(G_J⁻¹ ∘ Φ)` for `J ≥ 1`.
* `abs_chiQuant_sub_le`: under `GammaGaussWindow`,
  `|T_J(r) - √J - r/2| ≤ C(1 + r²)/√J` for `J ≥ J₀`, `|r| ≤ c√J`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace MellinAveraging.I5Compare

/-! ### Generalities on CDFs -/

/-- A CDF increases strictly across an interval of positive mass. -/
lemma cdf_lt_cdf_of_measure_Ioc_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {x y : ℝ}
    (hxy : x < y) (h : μ (Ioc x y) ≠ 0) : cdf μ x < cdf μ y := by
  have h1 : μ (Iic y) = μ (Iic x) + μ (Ioc x y) := by
    rw [← Iic_union_Ioc_eq_Iic hxy.le, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  have h2 : μ (Iic x) < μ (Iic y) := by
    rw [h1]
    exact ENNReal.lt_add_right (measure_ne_top _ _) h
  rw [← ofReal_cdf, ← ofReal_cdf] at h2
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (cdf_nonneg _ _)).1 h2

/-- The CDF of a probability measure without atoms is continuous. -/
lemma continuous_cdf_of_measure_singleton {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ x, μ {x} = 0) : Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨?_, (cdf μ).right_continuous a⟩
  rw [← continuousWithinAt_Iio_iff_Iic, (monotone_cdf μ).continuousWithinAt_Iio_iff_leftLim_eq]
  have h1 := (cdf μ).measure_singleton a
  rw [measure_cdf, h a] at h1
  have h2 : Function.leftLim (cdf μ) a ≤ cdf μ a := (monotone_cdf μ).leftLim_le le_rfl
  have h3 : cdf μ a - Function.leftLim (cdf μ) a ≤ 0 := ENNReal.ofReal_eq_zero.1 h1.symm
  linarith

/-! ### The standard normal CDF -/

lemma gaussianReal_Ioc_ne_zero {x y : ℝ} (hxy : x < y) : gaussianReal 0 1 (Ioc x y) ≠ 0 := by
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h'
  linarith

lemma strictMono_cdf_gaussianReal : StrictMono (cdf (gaussianReal 0 1)) := fun _ _ hxy =>
  cdf_lt_cdf_of_measure_Ioc_ne_zero hxy (gaussianReal_Ioc_ne_zero hxy)

lemma cdf_gaussianReal_pos (r : ℝ) : 0 < cdf (gaussianReal 0 1) r :=
  lt_of_le_of_lt (cdf_nonneg _ _) (strictMono_cdf_gaussianReal (sub_one_lt r))

lemma cdf_gaussianReal_lt_one (r : ℝ) : cdf (gaussianReal 0 1) r < 1 :=
  lt_of_lt_of_le (strictMono_cdf_gaussianReal (lt_add_one r)) (cdf_le_one _ _)

lemma continuous_cdf_gaussianReal : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_cdf_of_measure_singleton fun _ =>
    gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton

/-- **Probability integral transform**: under `N(0,1)`, `P(Φ(r) ≤ p) = p` for `p ∈ [0, 1]`. -/
lemma gaussianReal_cdf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gaussianReal 0 1 {r | cdf (gaussianReal 0 1) r ≤ p} = ENNReal.ofReal p := by
  rcases hp0.eq_or_lt with rfl | hp0
  · have : {r | cdf (gaussianReal 0 1) r ≤ 0} = ∅ := by
      ext r
      simp [cdf_gaussianReal_pos r]
    rw [this, measure_empty, ENNReal.ofReal_zero]
  rcases hp1.eq_or_lt with rfl | hp1
  · have : {r | cdf (gaussianReal 0 1) r ≤ 1} = univ := by
      ext r
      simp [cdf_le_one]
    rw [this, measure_univ, ENNReal.ofReal_one]
  obtain ⟨r₀, hr₀⟩ : p ∈ range (cdf (gaussianReal 0 1)) := by
    refine mem_range_of_exists_le_of_exists_ge continuous_cdf_gaussianReal ?_ ?_
    · obtain ⟨a, ha⟩ :=
        ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds hp0)).exists
      exact ⟨a, ha.le⟩
    · obtain ⟨b, hb⟩ :=
        ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds hp1)).exists
      exact ⟨b, hb.le⟩
  have : {r | cdf (gaussianReal 0 1) r ≤ p} = Iic r₀ := by
    ext r
    simp only [mem_ofPred_eq, mem_Iic, ← hr₀]
    exact strictMono_cdf_gaussianReal.le_iff_le
  rw [this, ← ofReal_cdf, hr₀]

/-! ### The Gamma CDF -/

lemma cdf_gammaMeasure_of_neg {J : ℕ} (hJ : 1 ≤ J) {y : ℝ} (hy : y < 0) :
    cdf (gammaMeasure J 1) y = 0 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [cdf_gammaMeasure_eq_lintegral hJ' one_pos, setLIntegral_congr_fun measurableSet_Iic
    (fun x hx => gammaPDF_of_neg (lt_of_le_of_lt hx hy))]
  simp

lemma cdf_gammaMeasure_lt {J : ℕ} (hJ : 1 ≤ J) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    cdf (gammaMeasure J 1) x < cdf (gammaMeasure J 1) y := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have := isProbabilityMeasure_gammaMeasure hJ' one_pos
  refine cdf_lt_cdf_of_measure_Ioc_ne_zero hxy ?_
  rw [gammaMeasure, withDensity_apply _ measurableSet_Ioc]
  refine ((setLIntegral_pos_iff (f := gammaPDF J 1)
    (measurable_gammaPDFReal _ _).ennreal_ofReal).2 ?_).ne'
  have hsupp : Function.support (gammaPDF J 1) ∩ Ioc x y = Ioc x y := by
    refine inter_eq_right.2 fun z hz => ?_
    rw [Function.mem_support, gammaPDF, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact gammaPDFReal_pos hJ' one_pos (hx.trans_lt hz.1)
  rw [hsupp, Real.volume_Ioc]
  simpa using hxy

/-! ### The quantile coupling -/

/-- **The quantile coupling** `T_J = F_J⁻¹ ∘ Φ`, `F_J` the CDF of `χ_{2J}/√2`:
`chiQuant J r = inf {y ≥ 0 | Φ(r) ≤ F_J(y)}`. If `r ~ N(0,1)` then `chiQuant J r ~ χ_{2J}/√2`
(`map_chiQuant`), and `chiQuant J r = √(G_J⁻¹(Φ(r)))` (`chiQuant_eq_sqrt`). -/
noncomputable def chiQuant (J : ℕ) (r : ℝ) : ℝ :=
  sInf {y : ℝ | 0 ≤ y ∧ cdf (gaussianReal 0 1) r ≤ cdf (GUE.chiLaw J) y}

lemma chiQuant_set_nonempty (J : ℕ) (r : ℝ) :
    {y : ℝ | 0 ≤ y ∧ cdf (gaussianReal 0 1) r ≤ cdf (GUE.chiLaw J) y}.Nonempty := by
  obtain ⟨y, hy1, hy2⟩ := (((tendsto_cdf_atTop (GUE.chiLaw J)).eventually
    (lt_mem_nhds (cdf_gaussianReal_lt_one r))).and (eventually_ge_atTop 0)).exists
  exact ⟨y, hy2, hy1.le⟩

lemma chiQuant_mem (J : ℕ) (r : ℝ) :
    0 ≤ chiQuant J r ∧ cdf (gaussianReal 0 1) r ≤ cdf (GUE.chiLaw J) (chiQuant J r) := by
  have hne := chiQuant_set_nonempty J r
  refine ⟨Real.sInf_nonneg fun y hy => hy.1, ?_⟩
  have hlim : Tendsto (cdf (GUE.chiLaw J)) (𝓝[>] (chiQuant J r))
      (𝓝 (cdf (GUE.chiLaw J) (chiQuant J r))) :=
    ((cdf (GUE.chiLaw J)).right_continuous _).mono Ioi_subset_Ici_self
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt hne hy
  exact hs.2.trans (monotone_cdf _ hsy.le)

theorem chiQuant_nonneg (J : ℕ) (r : ℝ) : 0 ≤ chiQuant J r := (chiQuant_mem J r).1

/-- **Galois connection** of the quantile coupling: `T_J(r) ≤ y ↔ Φ(r) ≤ F_J(y)`. -/
theorem chiQuant_le_iff (J : ℕ) (r y : ℝ) :
    chiQuant J r ≤ y ↔ cdf (gaussianReal 0 1) r ≤ cdf (GUE.chiLaw J) y := by
  constructor
  · intro h
    exact (chiQuant_mem J r).2.trans (monotone_cdf _ h)
  · intro h
    have hy : 0 ≤ y := by
      by_contra hy
      push Not at hy
      rw [cdf_chiLaw_of_neg J hy] at h
      exact (cdf_gaussianReal_pos r).not_ge h
    exact csInf_le ⟨0, fun z hz => hz.1⟩ ⟨hy, h⟩

theorem monotone_chiQuant (J : ℕ) : Monotone (chiQuant J) := fun r r' h =>
  (chiQuant_le_iff J r _).2 ((monotone_cdf _ h).trans (chiQuant_mem J r').2)

theorem measurable_chiQuant (J : ℕ) : Measurable (chiQuant J) :=
  (monotone_chiQuant J).measurable

/-- If `r ~ N(0,1)` then `chiQuant J r ~ χ_{2J}/√2` (every `J`, including `J = 0`). -/
theorem map_chiQuant_all (J : ℕ) : (gaussianReal 0 1).map (chiQuant J) = GUE.chiLaw J := by
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply (measurable_chiQuant J) measurableSet_Iic]
  have : chiQuant J ⁻¹' Iic y = {r | cdf (gaussianReal 0 1) r ≤ cdf (GUE.chiLaw J) y} := by
    ext r
    exact chiQuant_le_iff J r y
  rw [this, gaussianReal_cdf_le (cdf_nonneg _ _) (cdf_le_one _ _), ofReal_cdf]

/-- **Deliverable 2.** If `r ~ N(0,1)` then `chiQuant J r ~ χ_{2J}/√2`
(the hypothesis is not needed, see `map_chiQuant_all`). -/
theorem map_chiQuant {J : ℕ} (_hJ : 1 ≤ J) : (gaussianReal 0 1).map (chiQuant J) = GUE.chiLaw J :=
  map_chiQuant_all J

/-- The squared coupling is the Gamma quantile coupling `G_J⁻¹ ∘ Φ`:
`T_J(r)² ≤ y ↔ Φ(r) ≤ G_J(y)` for `y ≥ 0`. -/
theorem sq_chiQuant_le_iff {J : ℕ} (hJ : 1 ≤ J) (r : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    chiQuant J r ^ 2 ≤ y ↔ cdf (gaussianReal 0 1) r ≤ cdf (gammaMeasure J 1) y := by
  have hT := chiQuant_nonneg J r
  have h : chiQuant J r ^ 2 ≤ y ↔ chiQuant J r ≤ √y := by
    constructor
    · intro h
      calc chiQuant J r = √(chiQuant J r ^ 2) := (Real.sqrt_sq hT).symm
        _ ≤ √y := Real.sqrt_le_sqrt h
    · intro h
      calc chiQuant J r ^ 2 ≤ √y ^ 2 := pow_le_pow_left₀ hT h 2
        _ = y := Real.sq_sqrt hy
  rw [h, chiQuant_le_iff, cdf_chiLaw hJ (Real.sqrt_nonneg _), Real.sq_sqrt hy]

/-- The Gamma quantile coupling `Q_J = G_J⁻¹ ∘ Φ`, `G_J` the `Gamma(J, 1)` CDF. -/
noncomputable def gammaQuant (J : ℕ) (r : ℝ) : ℝ :=
  sInf {y : ℝ | 0 ≤ y ∧ cdf (gaussianReal 0 1) r ≤ cdf (gammaMeasure J 1) y}

/-- `Q_J = T_J²`. -/
theorem gammaQuant_eq_sq {J : ℕ} (hJ : 1 ≤ J) (r : ℝ) : gammaQuant J r = chiQuant J r ^ 2 := by
  have hS : {y : ℝ | 0 ≤ y ∧ cdf (gaussianReal 0 1) r ≤ cdf (gammaMeasure J 1) y} =
      Ici (chiQuant J r ^ 2) := by
    ext y
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hy, h⟩
      exact (sq_chiQuant_le_iff hJ r hy).2 h
    · intro h
      have hy : 0 ≤ y := (sq_nonneg _).trans h
      exact ⟨hy, (sq_chiQuant_le_iff hJ r hy).1 h⟩
  rw [gammaQuant, hS, csInf_Ici]

/-- `T_J = √(G_J⁻¹ ∘ Φ)`. -/
theorem chiQuant_eq_sqrt {J : ℕ} (hJ : 1 ≤ J) (r : ℝ) :
    chiQuant J r = Real.sqrt (gammaQuant J r) := by
  rw [gammaQuant_eq_sq hJ, Real.sqrt_sq (chiQuant_nonneg J r)]

/-! ### The window bound -/

/-- Elementary algebra behind `abs_chiQuant_sub_le`: if `T ≥ 0`, `T² = s² + s r + v`,
`|v| ≤ w` and `|r| ≤ c s`, then `2 s |T - s - r/2| ≤ 2w + r² + c w`. -/
lemma two_mul_abs_sub_le_of_sq_eq {T s r v w c : ℝ} (hT : 0 ≤ T) (hs : 0 < s)
    (hTs : T ^ 2 = s ^ 2 + s * r + v) (hv : |v| ≤ w) (hr : |r| ≤ c * s) :
    2 * s * |T - s - r / 2| ≤ 2 * w + r ^ 2 + c * w := by
  have hw : 0 ≤ w := (abs_nonneg v).trans hv
  have h1 : (T + s) * (T - s) = s * r + v := by linear_combination hTs
  have h2 : 2 * (T + s) * (T - s - r / 2) = 2 * v - r * (T - s) := by
    linear_combination 2 * h1
  have h3 : s * |T - s| ≤ s * |r| + w := by
    have h : (T + s) * |T - s| = |s * r + v| := by
      rw [← h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ T + s)]
    calc s * |T - s| ≤ (T + s) * |T - s| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |s * r + v| := h
      _ ≤ |s * r| + |v| := abs_add_le _ _
      _ ≤ s * |r| + w := by rw [abs_mul, abs_of_pos hs]; linarith
  have h4 : 2 * s * |T - s - r / 2| ≤ 2 * w + |r| * |T - s| := by
    have h : 2 * (T + s) * |T - s - r / 2| = |2 * v - r * (T - s)| := by
      rw [← h2, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (T + s))]
    calc 2 * s * |T - s - r / 2| ≤ 2 * (T + s) * |T - s - r / 2| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |2 * v - r * (T - s)| := h
      _ ≤ |2 * v| + |r * (T - s)| := abs_sub _ _
      _ ≤ 2 * w + |r| * |T - s| := by
          rw [abs_mul, abs_mul, abs_two]; linarith
  have hr0 : 0 ≤ |r| := abs_nonneg r
  have h5 : s * (2 * s * |T - s - r / 2|) ≤ s * (2 * w + r ^ 2 + c * w) := by
    calc s * (2 * s * |T - s - r / 2|) ≤ s * (2 * w + |r| * |T - s|) :=
          mul_le_mul_of_nonneg_left h4 hs.le
      _ = 2 * w * s + |r| * (s * |T - s|) := by ring
      _ ≤ 2 * w * s + |r| * (s * |r| + w) := by gcongr
      _ = 2 * w * s + s * |r| ^ 2 + |r| * w := by ring
      _ ≤ 2 * w * s + s * |r| ^ 2 + c * s * w := by gcongr
      _ = s * (2 * w + r ^ 2 + c * w) := by rw [sq_abs]; ring
  exact le_of_mul_le_mul_left h5 hs

/-- **Deliverable 3.** Under the Gamma–Gauss CDF window, the quantile coupling satisfies
`|T_J(r) - √J - r/2| ≤ C(1 + r²)/√J` for `J ≥ J₀` and `|r| ≤ c√J`. -/
theorem abs_chiQuant_sub_le (hW : GammaGaussWindow) :
    ∃ C c : ℝ, 0 < c ∧ ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ r : ℝ, |r| ≤ c * Real.sqrt J →
      |chiQuant J r - Real.sqrt J - r / 2| ≤ C * (1 + r ^ 2) / Real.sqrt J := by
  obtain ⟨κ, c, hc, J₀, hW⟩ := hW
  refine ⟨(2 * |κ| + 1 + c * |κ|) / 2, c, hc, max J₀ 1, fun J hJ r hr => ?_⟩
  have hJ1 : 1 ≤ J := le_trans (le_max_right _ _) hJ
  have hJ0 : J₀ ≤ J := le_trans (le_max_left _ _) hJ
  obtain ⟨hup, hlo⟩ := hW J hJ0 r hr
  have hs : 0 < Real.sqrt J := Real.sqrt_pos.2 (by exact_mod_cast hJ1)
  have hss : Real.sqrt J ^ 2 = J := Real.sq_sqrt (Nat.cast_nonneg J)
  have hk : κ * (1 + r ^ 2) ≤ |κ| * (1 + r ^ 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)
  have hup' : cdf (gaussianReal 0 1) r ≤
      cdf (gammaMeasure J 1) (J + Real.sqrt J * r + |κ| * (1 + r ^ 2)) :=
    hup.trans (monotone_cdf _ (by linarith))
  have hlo' : cdf (gammaMeasure J 1) (J + Real.sqrt J * r - |κ| * (1 + r ^ 2)) ≤
      cdf (gaussianReal 0 1) r :=
    (monotone_cdf _ (by linarith)).trans hlo
  have hT0 := chiQuant_nonneg J r
  -- upper bound `T² ≤ J + √J r + w`
  have hT2up : chiQuant J r ^ 2 ≤ J + Real.sqrt J * r + |κ| * (1 + r ^ 2) := by
    have haw : 0 ≤ (J : ℝ) + Real.sqrt J * r + |κ| * (1 + r ^ 2) := by
      by_contra h
      push Not at h
      rw [cdf_gammaMeasure_of_neg hJ1 h] at hup'
      exact (cdf_gaussianReal_pos r).not_ge hup'
    exact (sq_chiQuant_le_iff hJ1 r haw).2 hup'
  -- lower bound `J + √J r - w ≤ T²`
  have hT2lo : (J : ℝ) + Real.sqrt J * r - |κ| * (1 + r ^ 2) ≤ chiQuant J r ^ 2 := by
    by_contra h
    push Not at h
    have h1 : cdf (gaussianReal 0 1) r ≤ cdf (gammaMeasure J 1) (chiQuant J r ^ 2) :=
      (sq_chiQuant_le_iff hJ1 r (sq_nonneg _)).1 le_rfl
    have h2 := cdf_gammaMeasure_lt hJ1 (sq_nonneg (chiQuant J r)) h
    linarith
  have hv : |chiQuant J r ^ 2 - J - Real.sqrt J * r| ≤ |κ| * (1 + r ^ 2) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have key := two_mul_abs_sub_le_of_sq_eq hT0 hs
    (by rw [hss]; ring : chiQuant J r ^ 2 = Real.sqrt J ^ 2 + Real.sqrt J * r +
      (chiQuant J r ^ 2 - J - Real.sqrt J * r)) hv hr
  rw [le_div_iff₀ hs]
  nlinarith [sq_nonneg r, abs_nonneg κ]

end MellinAveraging.I5Compare

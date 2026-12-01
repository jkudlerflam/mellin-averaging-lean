import MellinAveraging.Airy.Function

/-!
# The paper's definition of `Ai`: `Ai(x) = (1/π) ∫_0^∞ cos(t³/3 + x t) dt`

The cosine integral converges only conditionally. We prove (`tendsto_integral_cos_Ai`)
`(1/π) ∫_0^R cos(t³/3 + x t) dt → Ai x` as `R → ∞`, so the contour-integral `Ai` of
`Airy/Function.lean` is the paper's (standard) Airy function.

Proof: `∫_{-R}^{R} exp((c + i s)³/3 − x (c + i s)) ds` has `c`-derivative
`−i (exp(φ(c + iR)) − exp(φ(c − iR)))` (integrate the total `s`-derivative), so moving the segment
from `c = 0` to `c = 1` changes it by at most `2 e^{1/3 + |x|}/R²`; at `c = 1` it tends to
`2π Ai x`, and at `c = 0` it equals `2 ∫_0^R cos(s³/3 + x s) ds`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real Interval

namespace MellinAveraging.Airy

/-- The contour integral over the segment `Re t = c`, `|Im t| ≤ R`. -/
def segInt (c x R : ℝ) : ℂ := ∫ s in (-R)..R, kern c x s

lemma hasDerivAt_segInt (x R c₀ : ℝ) :
    HasDerivAt (fun c => segInt c x R) (-I * (kern c₀ x R - kern c₀ x (-R))) c₀ := by
  set C := |c₀| + 1 with hC
  set E : ℝ → ℝ := fun s => Real.exp ((C + C ^ 3 / 3 + C * |x|) +
    (1 + |x|) * |s| - (c₀ - 1) * s ^ 2) with hE
  have hZ : ‖(x : ℂ)‖ ≤ |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hball : ∀ c ∈ Metric.ball c₀ 1, |c| ≤ C ∧ c₀ - 1 ≤ c := by
    intro c hc
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hc
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, by linarith⟩ <;>
      linarith [le_abs_self c₀, neg_abs_le c₀]
  have hbound : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ι (-R) R → ∀ c ∈ Metric.ball c₀ 1,
      ‖(((c : ℂ) + s * I) ^ 2 - x) * kern c x s‖ ≤ (2 + |x|) * E s := by
    refine Eventually.of_forall fun s _ c hcb => ?_
    obtain ⟨h1, h2⟩ := hball c hcb
    have b2 := norm_pow_mul_kern_le 2 h1 h2 hZ s
    have b0 := norm_pow_mul_kern_le 0 h1 h2 hZ s
    simp only [Nat.factorial, Nat.cast_one, pow_zero, one_mul] at b0 b2
    have : (((c : ℂ) + s * I) ^ 2 - x) * kern c x s =
        (-((c : ℂ) + s * I)) ^ 2 * kern c x s - (x : ℂ) * kern c x s := by ring
    rw [this]
    calc ‖(-((c : ℂ) + s * I)) ^ 2 * kern c x s - (x : ℂ) * kern c x s‖
        ≤ ‖(-((c : ℂ) + s * I)) ^ 2 * kern c x s‖ + ‖(x : ℂ)‖ * ‖kern c x s‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 2 * E s + |x| * E s := by
          gcongr
          · simpa using b2
      _ = (2 + |x|) * E s := by ring
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun c s => kern c x s)
    (F' := fun c s => (((c : ℂ) + s * I) ^ 2 - x) * kern c x s)
    (a := -R) (b := R) (μ := volume)
    (Metric.ball_mem_nhds c₀ one_pos)
    (Eventually.of_forall fun c => (continuous_kern c x).aestronglyMeasurable)
    ((continuous_kern c₀ x).intervalIntegrable _ _)
    ((by unfold kern; fun_prop : Continuous
      (fun s : ℝ => (((c₀ : ℂ) + s * I) ^ 2 - x) * kern c₀ x s)).aestronglyMeasurable)
    hbound ((by fun_prop : Continuous (fun s => (2 + |x|) * E s)).intervalIntegrable _ _)
    (Eventually.of_forall fun s _ c _ => hasDerivAt_kern_c c x s)
  have hftc : ∫ s in (-R)..R, (((c₀ : ℂ) + s * I) ^ 2 - x) * kern c₀ x s =
      -I * (kern c₀ x R - kern c₀ x (-R)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_kern_s c₀ x s)
      ((by unfold kern; fun_prop : Continuous
        (fun s : ℝ => (((c₀ : ℂ) + s * I) ^ 2 - x) * I * kern c₀ x s)).intervalIntegrable
          (-R) R)
    rw [← h, ← intervalIntegral.integral_const_mul]
    congr 1; funext s
    rw [show -I * ((((c₀ : ℂ) + s * I) ^ 2 - x) * I * kern c₀ x s) =
      -(I * I) * ((((c₀ : ℂ) + s * I) ^ 2 - x) * kern c₀ x s) by ring, I_mul_I]
    ring
  have := key.2
  rw [hftc] at this
  exact this

lemma norm_kern_real (c x s : ℝ) :
    ‖kern c x s‖ = Real.exp (c ^ 3 / 3 - c * s ^ 2 - x * c) := by
  rw [norm_kern]; simp

/-- Moving the segment from `Re t = 0` to `Re t = c ≥ 0` costs at most `2 e^{c³/3 + c|x|}/R²`. -/
lemma norm_segInt_sub_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) {R : ℝ} (hR : 0 < R) :
    ‖segInt c x R - segInt 0 x R‖ ≤ 2 * Real.exp (c ^ 3 / 3 + c * |x|) / R ^ 2 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun c => segInt c x R) (fun σ _ => hasDerivAt_segInt x R σ)
    ((by unfold kern; fun_prop : Continuous
      (fun σ : ℝ => -I * (kern σ x R - kern σ x (-R)))).intervalIntegrable 0 c)
  rw [← hftc]
  set A := Real.exp (c ^ 3 / 3 + c * |x|) with hA
  have hb : ∀ σ ∈ Ioc (0:ℝ) c, ‖-I * (kern σ x R - kern σ x (-R))‖ ≤
      2 * A * Real.exp (-R ^ 2 * σ) := by
    intro σ hσ
    have h0 : 0 ≤ σ := hσ.1.le
    have hσc : σ ≤ c := hσ.2
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have e : ∀ s : ℝ, s ^ 2 = R ^ 2 → ‖kern σ x s‖ ≤ A * Real.exp (-R ^ 2 * σ) := by
      intro s hs
      rw [norm_kern_real, hs, hA, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have e1 : σ ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ h0 hσc 3
      have e2 : -(x * σ) ≤ c * |x| := by
        have : |x * σ| ≤ c * |x| := by
          rw [abs_mul, abs_of_nonneg h0, mul_comm]
          exact mul_le_mul_of_nonneg_right hσc (abs_nonneg x)
        linarith [neg_abs_le (x * σ)]
      nlinarith
    calc ‖kern σ x R - kern σ x (-R)‖ ≤ ‖kern σ x R‖ + ‖kern σ x (-R)‖ := norm_sub_le _ _
      _ ≤ A * Real.exp (-R ^ 2 * σ) + A * Real.exp (-R ^ 2 * σ) :=
          add_le_add (e R rfl) (e (-R) (by ring))
      _ = _ := by ring
  have hR2 : 0 < R ^ 2 := by positivity
  calc ‖∫ σ in (0:ℝ)..c, -I * (kern σ x R - kern σ x (-R))‖
      ≤ ∫ σ in (0:ℝ)..c, 2 * A * Real.exp (-R ^ 2 * σ) :=
        intervalIntegral.norm_integral_le_of_norm_le hc (Eventually.of_forall fun σ hσ => hb σ hσ)
          ((by fun_prop : Continuous (fun σ : ℝ => 2 * A * Real.exp (-R ^ 2 * σ))).intervalIntegrable
            0 c)
    _ = ∫ σ in Ioc (0:ℝ) c, 2 * A * Real.exp (-R ^ 2 * σ) := intervalIntegral.integral_of_le hc
    _ ≤ ∫ σ in Ioi (0:ℝ), 2 * A * Real.exp (-R ^ 2 * σ) := by
        apply setIntegral_mono_set
        · exact ((exp_neg_integrableOn_Ioi 0 hR2).const_mul (2 * A))
        · exact Eventually.of_forall fun σ => by positivity
        · exact Ioc_subset_Ioi_self.eventuallyLE
    _ = 2 * A / R ^ 2 := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -R ^ 2 < 0) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp

/-- On the imaginary axis the segment integral is `2 ∫_0^R cos(s³/3 + x s) ds`. -/
lemma segInt_zero (x R : ℝ) :
    segInt 0 x R = ((2 * ∫ s in (0:ℝ)..R, Real.cos (s ^ 3 / 3 + x * s) : ℝ) : ℂ) := by
  have hk : ∀ s : ℝ, kern 0 x s = cexp (-(((s ^ 3 / 3 + x * s : ℝ) : ℂ) * I)) := by
    intro s; unfold kern; congr 1; push_cast; ring_nf; rw [I_pow_three]; ring
  unfold segInt
  have hcont : Continuous (kern 0 x) := continuous_kern 0 x
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hneg : ∫ s in (-R)..0, kern 0 x s = ∫ s in (0:ℝ)..R, kern 0 x (-s) := by
    rw [intervalIntegral.integral_comp_neg (fun s => kern 0 x s)]; simp
  have hi1 : IntervalIntegrable (fun s => kern 0 x (-s)) volume 0 R :=
    (hcont.comp continuous_neg).intervalIntegrable 0 R
  rw [hneg, ← intervalIntegral.integral_add hi1 (hcont.intervalIntegrable _ _)]
  push_cast
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  congr 1; funext s
  rw [hk, hk, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

/-- **The paper's definition of the Airy function**:
`(1/π) ∫_0^R cos(t³/3 + x t) dt → Ai x` as `R → ∞`. -/
theorem tendsto_integral_cos_Ai (x : ℝ) :
    Tendsto (fun R => 1 / π * ∫ t in (0:ℝ)..R, Real.cos (t ^ 3 / 3 + x * t)) atTop
      (𝓝 (Ai x)) := by
  -- the segment at `c = 1` tends to `2π Ai x`
  have h1 : Tendsto (fun R => segInt 1 x R) atTop (𝓝 (2 * π * (Ai x : ℂ))) := by
    have := intervalIntegral_tendsto_integral (integrable_kern one_pos (x : ℂ))
      tendsto_neg_atTop_atBot tendsto_id
    have e : ∫ s : ℝ, kern 1 x s = 2 * π * (Ai x : ℂ) := by
      rw [Ai_eq_integral one_pos]
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    rw [← e]
    exact this
  -- the difference tends to zero
  have h2 : Tendsto (fun R => segInt 1 x R - segInt 0 x R) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R : ℝ => 2 * Real.exp (1 ^ 3 / 3 + 1 * |x|) / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact norm_segInt_sub_le zero_le_one x hR
  have h3 : Tendsto (fun R => segInt 0 x R) atTop (𝓝 (2 * π * (Ai x : ℂ))) := by
    have := h1.sub h2
    simp only [sub_sub_cancel, sub_zero] at this
    exact this
  simp_rw [segInt_zero] at h3
  have h4 := (Complex.continuous_re.tendsto _).comp h3
  simp only [Function.comp_def, Complex.ofReal_re] at h4
  have h5 := h4.const_mul (1 / (2 * π))
  convert h5 using 2
  · ring
  · simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, mul_zero, sub_zero]
    field_simp

end MellinAveraging.Airy

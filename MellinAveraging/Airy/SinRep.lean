import MellinAveraging.Airy.Cosine

/-!
# `Ai'` as an oscillatory integral

`tendsto_integral_sin_Ai'`: `−(1/π) ∫_0^R t sin(t³/3 + x t) dt → Ai' x` as `R → ∞`. Same segment
argument as `Airy/Cosine.lean`, applied to `(−t) exp(t³/3 − x t)`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real Interval

namespace MellinAveraging.Airy

/-! ### `Ai'` as an oscillatory integral -/

/-- The segment integral `∫_{-R}^{R} (−t) exp(t³/3 − x t) ds`, `t = c + i s`. -/
def segInt1 (c x R : ℝ) : ℂ := ∫ s in (-R)..R, (-((c : ℂ) + s * I)) * kern c x s

lemma hasDerivAt_kern1_c (c : ℝ) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun c' : ℝ => (-((c' : ℂ) + s * I)) * kern c' z s)
      (-kern c z s + (-((c : ℂ) + s * I)) * ((((c : ℂ) + s * I) ^ 2 - z) * kern c z s)) c := by
  have h1 : HasDerivAt (fun c' : ℝ => -((c' : ℂ) + s * I)) (-1) c :=
    ((hasDerivAt_id c).ofReal_comp.add_const ((s:ℂ) * I)).neg.congr_deriv (by simp)
  convert h1.mul (hasDerivAt_kern_c c z s) using 1; ring

lemma hasDerivAt_kern1_s (c : ℝ) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (-((c : ℂ) + s * I)) * kern c z s)
      (I * (-kern c z s + (-((c : ℂ) + s * I)) * ((((c : ℂ) + s * I) ^ 2 - z) * kern c z s))) s := by
  have h1 : HasDerivAt (fun s : ℝ => -((c : ℂ) + s * I)) (-I) s :=
    (((hasDerivAt_id s).ofReal_comp.mul_const I).const_add (c : ℂ)).neg.congr_deriv (by simp)
  convert h1.mul (hasDerivAt_kern_s c z s) using 1; ring

lemma hasDerivAt_segInt1 (x R c₀ : ℝ) :
    HasDerivAt (fun c => segInt1 c x R)
      (-I * ((-((c₀ : ℂ) + R * I)) * kern c₀ x R -
        (-((c₀ : ℂ) + ((-R : ℝ) : ℂ) * I)) * kern c₀ x (-R))) c₀ := by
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
      ‖-kern c x s + (-((c : ℂ) + s * I)) * ((((c : ℂ) + s * I) ^ 2 - x) * kern c x s)‖ ≤
        (7 + |x|) * E s := by
    refine Eventually.of_forall fun s _ c hcb => ?_
    obtain ⟨h1, h2⟩ := hball c hcb
    have b3 : ‖(-((c : ℂ) + s * I)) ^ 3 * kern c x s‖ ≤ 6 * E s := by
      have := norm_pow_mul_kern_le 3 h1 h2 hZ s
      rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial] ] at this
      exact this
    have b1 : ‖(-((c : ℂ) + s * I)) ^ 1 * kern c x s‖ ≤ 1 * E s := by
      have := norm_pow_mul_kern_le 1 h1 h2 hZ s
      rw [Nat.factorial_one, Nat.cast_one] at this
      exact this
    have b0 : ‖(-((c : ℂ) + s * I)) ^ 0 * kern c x s‖ ≤ 1 * E s := by
      have := norm_pow_mul_kern_le 0 h1 h2 hZ s
      rw [Nat.factorial_zero, Nat.cast_one] at this
      exact this
    have e : -kern c x s + (-((c : ℂ) + s * I)) * ((((c : ℂ) + s * I) ^ 2 - x) * kern c x s) =
        -((-((c : ℂ) + s * I)) ^ 0 * kern c x s) + (-((c : ℂ) + s * I)) ^ 3 * kern c x s -
          (x : ℂ) * ((-((c : ℂ) + s * I)) ^ 1 * kern c x s) := by ring
    rw [e]
    calc ‖-((-((c : ℂ) + s * I)) ^ 0 * kern c x s) + (-((c : ℂ) + s * I)) ^ 3 * kern c x s -
          (x : ℂ) * ((-((c : ℂ) + s * I)) ^ 1 * kern c x s)‖
        ≤ ‖-((-((c : ℂ) + s * I)) ^ 0 * kern c x s) + (-((c : ℂ) + s * I)) ^ 3 * kern c x s‖ +
          ‖(x : ℂ) * ((-((c : ℂ) + s * I)) ^ 1 * kern c x s)‖ := norm_sub_le _ _
      _ ≤ (‖(-((c : ℂ) + s * I)) ^ 0 * kern c x s‖ + ‖(-((c : ℂ) + s * I)) ^ 3 * kern c x s‖) +
          ‖(x : ℂ)‖ * ‖(-((c : ℂ) + s * I)) ^ 1 * kern c x s‖ := by
          rw [norm_mul]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_neg])
      _ ≤ (1 * E s + 6 * E s) + |x| * (1 * E s) := by
          gcongr
      _ = (7 + |x|) * E s := by ring
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (c : ℝ) (s : ℝ) => (-((c : ℂ) + s * I)) * kern c x s)
    (F' := fun (c : ℝ) (s : ℝ) => -kern c x s + (-((c : ℂ) + s * I)) * ((((c : ℂ) + s * I) ^ 2 - x) *
      kern c x s))
    (a := -R) (b := R) (μ := volume)
    (Metric.ball_mem_nhds c₀ one_pos)
    (Eventually.of_forall fun c => (by unfold kern; fun_prop : Continuous
      (fun s : ℝ => (-((c : ℂ) + s * I)) * kern c x s)).aestronglyMeasurable)
    ((by unfold kern; fun_prop : Continuous
      (fun s : ℝ => (-((c₀ : ℂ) + s * I)) * kern c₀ x s)).intervalIntegrable _ _)
    ((by unfold kern; fun_prop : Continuous (fun s : ℝ => -kern c₀ x s +
      (-((c₀ : ℂ) + s * I)) * ((((c₀ : ℂ) + s * I) ^ 2 - x) * kern c₀ x s))).aestronglyMeasurable)
    hbound ((by fun_prop : Continuous (fun s => (7 + |x|) * E s)).intervalIntegrable _ _)
    (Eventually.of_forall fun s _ c _ => hasDerivAt_kern1_c c x s)
  have hftc : ∫ s in (-R)..R, (-kern c₀ x s + (-((c₀ : ℂ) + s * I)) *
      ((((c₀ : ℂ) + s * I) ^ 2 - x) * kern c₀ x s)) =
      -I * ((-((c₀ : ℂ) + R * I)) * kern c₀ x R -
        (-((c₀ : ℂ) + ((-R : ℝ) : ℂ) * I)) * kern c₀ x (-R)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_kern1_s c₀ x s)
      ((by unfold kern; fun_prop : Continuous
        (fun s : ℝ => I * (-kern c₀ x s + (-((c₀ : ℂ) + s * I)) *
          ((((c₀ : ℂ) + s * I) ^ 2 - x) * kern c₀ x s)))).intervalIntegrable (-R) R)
    rw [← h, ← intervalIntegral.integral_const_mul]
    congr 1; funext s
    rw [show -I * (I * (-kern c₀ x s + (-((c₀ : ℂ) + s * I)) *
        ((((c₀ : ℂ) + s * I) ^ 2 - x) * kern c₀ x s))) =
      -(I * I) * (-kern c₀ x s + (-((c₀ : ℂ) + s * I)) *
        ((((c₀ : ℂ) + s * I) ^ 2 - x) * kern c₀ x s)) by ring, I_mul_I]
    ring
  have := key.2
  rw [hftc] at this
  exact this

lemma norm_segInt1_sub_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) {R : ℝ} (hR : 0 < R) :
    ‖segInt1 c x R - segInt1 0 x R‖ ≤ 2 * (c + R) * Real.exp (c ^ 3 / 3 + c * |x|) / R ^ 2 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun c => segInt1 c x R) (fun σ _ => hasDerivAt_segInt1 x R σ)
    ((by unfold kern; fun_prop : Continuous
      (fun σ : ℝ => -I * ((-((σ : ℂ) + R * I)) * kern σ x R -
        (-((σ : ℂ) + ((-R : ℝ) : ℂ) * I)) * kern σ x (-R)))).intervalIntegrable 0 c)
  rw [← hftc]
  set A := Real.exp (c ^ 3 / 3 + c * |x|) with hA
  have hb : ∀ σ ∈ Ioc (0:ℝ) c, ‖-I * ((-((σ : ℂ) + R * I)) * kern σ x R -
      (-((σ : ℂ) + ((-R : ℝ) : ℂ) * I)) * kern σ x (-R))‖ ≤
      2 * (c + R) * A * Real.exp (-R ^ 2 * σ) := by
    intro σ hσ
    have h0 : 0 ≤ σ := hσ.1.le
    have hσc : σ ≤ c := hσ.2
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have e : ∀ s : ℝ, |s| = R →
        ‖(-((σ : ℂ) + s * I)) * kern σ x s‖ ≤ (c + R) * A * Real.exp (-R ^ 2 * σ) := by
      intro s hs
      have hs2 : s ^ 2 = R ^ 2 := by rw [← sq_abs, hs]
      rw [norm_mul, norm_neg, norm_kern_real, hs2, hA, mul_assoc, ← Real.exp_add]
      apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
      · calc ‖(σ : ℂ) + s * I‖ ≤ |σ| + |s| := norm_ctr_le σ s
          _ = σ + R := by rw [abs_of_nonneg h0, hs]
          _ ≤ c + R := by linarith
      · apply Real.exp_le_exp.mpr
        have e1 : σ ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ h0 hσc 3
        have e2 : -(x * σ) ≤ c * |x| := by
          have : |x * σ| ≤ c * |x| := by
            rw [abs_mul, abs_of_nonneg h0, mul_comm]
            exact mul_le_mul_of_nonneg_right hσc (abs_nonneg x)
          linarith [neg_abs_le (x * σ)]
        nlinarith
    have eR : (((R : ℝ)) : ℂ) = (R : ℂ) := rfl
    calc ‖(-((σ : ℂ) + R * I)) * kern σ x R - (-((σ : ℂ) + ((-R : ℝ) : ℂ) * I)) * kern σ x (-R)‖
        ≤ ‖(-((σ : ℂ) + R * I)) * kern σ x R‖ +
          ‖(-((σ : ℂ) + ((-R : ℝ) : ℂ) * I)) * kern σ x (-R)‖ := norm_sub_le _ _
      _ ≤ (c + R) * A * Real.exp (-R ^ 2 * σ) + (c + R) * A * Real.exp (-R ^ 2 * σ) :=
          add_le_add (e R (abs_of_pos hR)) (e (-R) (by rw [abs_neg, abs_of_pos hR]))
      _ = _ := by ring
  have hR2 : 0 < R ^ 2 := by positivity
  have hcR : 0 ≤ c + R := by linarith
  calc ‖∫ σ in (0:ℝ)..c, -I * ((-((σ : ℂ) + R * I)) * kern σ x R -
        (-((σ : ℂ) + ((-R : ℝ) : ℂ) * I)) * kern σ x (-R))‖
      ≤ ∫ σ in (0:ℝ)..c, 2 * (c + R) * A * Real.exp (-R ^ 2 * σ) :=
        intervalIntegral.norm_integral_le_of_norm_le hc (Eventually.of_forall fun σ hσ => hb σ hσ)
          ((by fun_prop : Continuous
            (fun σ : ℝ => 2 * (c + R) * A * Real.exp (-R ^ 2 * σ))).intervalIntegrable 0 c)
    _ = ∫ σ in Ioc (0:ℝ) c, 2 * (c + R) * A * Real.exp (-R ^ 2 * σ) :=
        intervalIntegral.integral_of_le hc
    _ ≤ ∫ σ in Ioi (0:ℝ), 2 * (c + R) * A * Real.exp (-R ^ 2 * σ) := by
        apply setIntegral_mono_set
        · exact ((exp_neg_integrableOn_Ioi 0 hR2).const_mul (2 * (c + R) * A))
        · exact Eventually.of_forall fun σ => by positivity
        · exact Ioc_subset_Ioi_self.eventuallyLE
    _ = 2 * (c + R) * A / R ^ 2 := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -R ^ 2 < 0) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp

/-- On the imaginary axis: `∫_{-R}^{R} (−is) e^{−i(s³/3 + x s)} ds = −2 ∫_0^R s sin(s³/3 + x s) ds`. -/
lemma segInt1_zero (x R : ℝ) :
    segInt1 0 x R = ((-2 * ∫ s in (0:ℝ)..R, s * Real.sin (s ^ 3 / 3 + x * s) : ℝ) : ℂ) := by
  have hk : ∀ s : ℝ, kern 0 x s = cexp (-(((s ^ 3 / 3 + x * s : ℝ) : ℂ) * I)) := by
    intro s; unfold kern; congr 1; push_cast; ring_nf; rw [I_pow_three]; ring
  unfold segInt1
  have hcont : Continuous (fun s : ℝ => (-(((0:ℝ) : ℂ) + s * I)) * kern 0 x s) := by
    unfold kern; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hneg : ∫ s in (-R)..0, (-(((0:ℝ) : ℂ) + s * I)) * kern 0 x s =
      ∫ s in (0:ℝ)..R, (-(((0:ℝ) : ℂ) + ((-s : ℝ) : ℂ) * I)) * kern 0 x (-s) := by
    rw [intervalIntegral.integral_comp_neg
      (fun s => (-(((0:ℝ) : ℂ) + (s : ℂ) * I)) * kern 0 x s)]
    simp
  have hi1 : IntervalIntegrable (fun s : ℝ => (-(((0:ℝ) : ℂ) + ((-s : ℝ) : ℂ) * I)) *
      kern 0 x (-s)) volume 0 R :=
    (hcont.comp continuous_neg).intervalIntegrable 0 R
  rw [hneg, ← intervalIntegral.integral_add hi1 (hcont.intervalIntegrable _ _)]
  push_cast
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  congr 1; funext s
  rw [hk, hk, Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]
  push_cast
  ring_nf

/-- **`Ai'` as an oscillatory integral**: `−(1/π) ∫_0^R t sin(t³/3 + x t) dt → Ai' x`. -/
theorem tendsto_integral_sin_Ai' (x : ℝ) :
    Tendsto (fun R => -(1 / π) * ∫ t in (0:ℝ)..R, t * Real.sin (t ^ 3 / 3 + x * t)) atTop
      (𝓝 (Ai' x)) := by
  have h1 : Tendsto (fun R => segInt1 1 x R) atTop (𝓝 (2 * π * (Ai' x : ℂ))) := by
    have := intervalIntegral_tendsto_integral (integrable_pow_mul_kern 1 one_pos (x : ℂ))
      tendsto_neg_atTop_atBot tendsto_id
    have e : ∫ s : ℝ, (-(((1:ℝ) : ℂ) + s * I)) ^ 1 * kern 1 x s = 2 * π * (Ai' x : ℂ) := by
      have : (2 * π : ℂ) ≠ 0 := by
        have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        exact mul_ne_zero two_ne_zero this
      rw [Ai'_eq_integral one_pos, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
    have e1 : ∀ R, segInt1 1 x R =
        ∫ s in (-R)..R, (-(((1:ℝ) : ℂ) + s * I)) ^ 1 * kern 1 x s := fun R => by
      simp only [segInt1, pow_one]
    simp_rw [e1]
    rw [← e]
    exact this
  have h2 : Tendsto (fun R => segInt1 1 x R - segInt1 0 x R) atTop (𝓝 0) := by
    generalize hA : Real.exp (1 ^ 3 / 3 + 1 * |x|) = A
    have hlim : Tendsto (fun R : ℝ => 2 * A * (1 / R ^ 2) + 2 * A * (1 / R)) atTop (𝓝 0) := by
      have a1 : Tendsto (fun R : ℝ => 1 / R ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      have a2 : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (a1.const_mul (2 * A)).add (a2.const_mul (2 * A))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with R hR
    refine (norm_segInt1_sub_le zero_le_one x hR).trans (le_of_eq ?_)
    rw [hA]
    field_simp
  have h3 : Tendsto (fun R => segInt1 0 x R) atTop (𝓝 (2 * π * (Ai' x : ℂ))) := by
    have := h1.sub h2
    simp only [sub_sub_cancel, sub_zero] at this
    exact this
  simp_rw [segInt1_zero] at h3
  have h4 := (Complex.continuous_re.tendsto _).comp h3
  simp only [Function.comp_def, Complex.ofReal_re] at h4
  have h5 := h4.const_mul (1 / (2 * π))
  convert h5 using 2
  · ring
  · simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, mul_zero, sub_zero]
    field_simp

end MellinAveraging.Airy

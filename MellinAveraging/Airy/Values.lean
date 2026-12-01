import MellinAveraging.Airy.SinRep

/-!
# The values `Ai(0)` and `Ai'(0)`

* `tendsto_integral_cos_Ai`, `tendsto_integral_sin_Ai'` (files `Cosine`, `SinRep`) express
  `Ai 0`, `Ai' 0` as limits of `(1/π) ∫_0^R cos(t³/3) dt`, `−(1/π) ∫_0^R t sin(t³/3) dt`.
* `tendsto_integral_gk`: `∫_0^R t^k e^{i t³/3} dt → e^{iπ(k+1)/6} ∫_0^∞ ρ^k e^{−ρ³/3} dρ` for
  `k ≤ 1`: rotate the segment `[0, R]` onto the ray `arg t = π/6` using a primitive of the entire
  function `t^k e^{i t³/3}` (Morera, `Differentiable.isExactOn_univ`); the arc contributes
  `O(R^{k−2})` by Jordan's inequality.
* `Ai_zero`: `Ai 0 = 1 / (3^{2/3} Γ(2/3))`, `Ai'_zero`: `Ai' 0 = −1 / (3^{1/3} Γ(1/3))`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real Interval

namespace MellinAveraging.Airy

/-! ### Rotation onto the ray `arg t = π/6` -/

/-- `g_k(t) = t^k e^{i t³/3}`. -/
def gk (k : ℕ) (t : ℂ) : ℂ := t ^ k * cexp (I * t ^ 3 / 3)

lemma differentiable_gk (k : ℕ) : Differentiable ℂ (gk k) := by
  unfold gk; fun_prop

lemma omega_cube : cexp (((π / 6 : ℝ) : ℂ) * I) ^ 3 = I := by
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [show (3:ℂ) * (↑π / 6 * I) = ↑π / 2 * I by ring]
  exact Complex.exp_pi_div_two_mul_I

lemma gk_ray (k : ℕ) (ρ : ℝ) :
    gk k (ρ * cexp (((π / 6 : ℝ) : ℂ) * I)) * cexp (((π / 6 : ℝ) : ℂ) * I) =
      cexp (((π / 6 : ℝ) : ℂ) * I) ^ (k + 1) * ((ρ ^ k * Real.exp (-(ρ ^ 3) / 3) : ℝ) : ℂ) := by
  unfold gk
  have h3 : ((ρ : ℂ) * cexp (((π / 6 : ℝ) : ℂ) * I)) ^ 3 = (ρ : ℂ) ^ 3 * I := by
    rw [mul_pow, omega_cube]
  have h4 : I * ((ρ : ℂ) ^ 3 * I) / 3 = (((-(ρ ^ 3) / 3 : ℝ)) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [h3, h4, Complex.ofReal_mul, ← Complex.ofReal_exp, mul_pow, pow_succ]
  push_cast
  ring

lemma re_arc (R θ : ℝ) :
    (I * ((R : ℂ) * cexp (θ * I)) ^ 3 / 3).re = -(R ^ 3 * Real.sin (3 * θ)) / 3 := by
  have h : ((R : ℂ) * cexp (θ * I)) ^ 3 =
      ((R ^ 3 * Real.cos (3 * θ) : ℝ) : ℂ) + ((R ^ 3 * Real.sin (3 * θ) : ℝ) : ℂ) * I := by
    rw [mul_pow, ← Complex.exp_nat_mul,
      show ((3:ℕ) : ℂ) * (↑θ * I) = ((3 * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [h]
  simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, one_mul,
    mul_zero, mul_one, zero_add, add_zero, zero_sub, sub_zero]

lemma norm_gk_arc (k : ℕ) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖gk k (R * cexp (θ * I)) * (R * (cexp (θ * I) * I))‖ =
      R ^ (k + 1) * Real.exp (-(R ^ 3 * Real.sin (3 * θ)) / 3) := by
  unfold gk
  rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hR, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
    Complex.norm_exp, re_arc]
  ring

/-- Rotation: `∫_0^R t^k e^{i t³/3} dt → e^{iπ(k+1)/6} ∫_0^∞ ρ^k e^{−ρ³/3} dρ` for `k ≤ 1`. -/
theorem tendsto_integral_gk {k : ℕ} (hk : k ≤ 1)
    (hint : IntegrableOn (fun ρ : ℝ => ρ ^ k * Real.exp (-(ρ ^ 3) / 3)) (Ioi 0)) :
    Tendsto (fun R : ℝ => ∫ ρ in (0:ℝ)..R, gk k ρ) atTop
      (𝓝 (cexp (((π / 6 : ℝ) : ℂ) * I) ^ (k + 1) *
        ((∫ ρ in Ioi (0:ℝ), ρ ^ k * Real.exp (-(ρ ^ 3) / 3) : ℝ) : ℂ))) := by
  set ω := cexp (((π / 6 : ℝ) : ℂ) * I) with hω
  obtain ⟨G, hG⟩ := (differentiable_gk k).isExactOn_univ
  have hG' : ∀ z, HasDerivAt G (gk k z) z := fun z => hG z (mem_univ z)
  have hgc : Continuous (gk k) := (differentiable_gk k).continuous
  -- integral along a ray
  have hray : ∀ (w : ℂ) (R : ℝ), ∫ ρ in (0:ℝ)..R, gk k (ρ * w) * w = G (R * w) - G 0 := by
    intro w R
    have hd : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => G (ρ * w)) (gk k (ρ * w) * w) ρ := by
      intro ρ
      have h1 : HasDerivAt (fun ρ : ℝ => (ρ : ℂ) * w) w ρ := by
        simpa using (hasDerivAt_id ρ).ofReal_comp.mul_const w
      exact (hG' _).comp ρ h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hd ρ)
      ((by fun_prop : Continuous (fun ρ : ℝ => gk k (ρ * w) * w)).intervalIntegrable _ _)]
    simp
  -- integral along the arc `|t| = R`, `0 ≤ arg t ≤ π/6`
  have harc : ∀ R : ℝ, G (R * ω) - G R = ∫ θ in (0:ℝ)..(π / 6),
      gk k (R * cexp (θ * I)) * (R * (cexp (θ * I) * I)) := by
    intro R
    have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => G (R * cexp (θ * I)))
        (gk k (R * cexp (θ * I)) * (R * (cexp (θ * I) * I))) θ := by
      intro θ
      have h1 : HasDerivAt (fun θ : ℝ => (R : ℂ) * cexp (θ * I)) (R * (cexp (θ * I) * I)) θ := by
        have := ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp.const_mul (R : ℂ)
        simpa using this
      exact (hG' _).comp θ h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      ((by fun_prop : Continuous (fun θ : ℝ =>
        gk k (R * cexp (θ * I)) * (R * (cexp (θ * I) * I)))).intervalIntegrable _ _)]
    simp [hω]
  -- the arc is small
  have harc_le : ∀ R : ℝ, 1 ≤ R → ‖G (R * ω) - G R‖ ≤ π / 2 * (1 / R) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hc : 0 < 2 * R ^ 3 / π := by positivity
    rw [harc R]
    have hb : ∀ θ ∈ Ioc (0:ℝ) (π / 6),
        ‖gk k (R * cexp (θ * I)) * (R * (cexp (θ * I) * I))‖ ≤
          R ^ (k + 1) * Real.exp (-(2 * R ^ 3 / π) * θ) := by
      intro θ hθ
      rw [norm_gk_arc k hR0.le θ]
      gcongr
      have hs := Real.mul_le_sin (by linarith [hθ.1] : 0 ≤ 3 * θ)
        (by linarith [hθ.2] : 3 * θ ≤ π / 2)
      have hR3 : 0 < R ^ 3 := by positivity
      have : 2 / π * (3 * θ) = 3 * (2 / π * θ) := by ring
      have h2 : R ^ 3 * (2 / π * (3 * θ)) ≤ R ^ 3 * Real.sin (3 * θ) :=
        mul_le_mul_of_nonneg_left hs hR3.le
      have h3 : -(2 * R ^ 3 / π) * θ = -(R ^ 3 * (2 / π * (3 * θ))) / 3 := by ring
      rw [h3]
      linarith
    calc ‖∫ θ in (0:ℝ)..(π / 6), gk k (R * cexp (θ * I)) * (R * (cexp (θ * I) * I))‖
        ≤ ∫ θ in (0:ℝ)..(π / 6), R ^ (k + 1) * Real.exp (-(2 * R ^ 3 / π) * θ) :=
          intervalIntegral.norm_integral_le_of_norm_le (by positivity)
            (Eventually.of_forall fun θ hθ => hb θ hθ)
            ((by fun_prop : Continuous (fun θ : ℝ =>
              R ^ (k + 1) * Real.exp (-(2 * R ^ 3 / π) * θ))).intervalIntegrable _ _)
      _ = ∫ θ in Ioc (0:ℝ) (π / 6), R ^ (k + 1) * Real.exp (-(2 * R ^ 3 / π) * θ) :=
          intervalIntegral.integral_of_le (by positivity)
      _ ≤ ∫ θ in Ioi (0:ℝ), R ^ (k + 1) * Real.exp (-(2 * R ^ 3 / π) * θ) := by
          apply setIntegral_mono_set
          · exact (exp_neg_integrableOn_Ioi 0 hc).const_mul _
          · exact Eventually.of_forall fun θ => by positivity
          · exact Ioc_subset_Ioi_self.eventuallyLE
      _ = R ^ (k + 1) * (π / (2 * R ^ 3)) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(2 * R ^ 3 / π) < 0) 0]
          simp only [mul_zero, Real.exp_zero]
          field_simp
      _ ≤ R ^ 2 * (π / (2 * R ^ 3)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by omega)) (by positivity)
      _ = π / 2 * (1 / R) := by field_simp
  -- assemble
  have hsplit : ∀ R : ℝ, ∫ ρ in (0:ℝ)..R, gk k ρ =
      ω ^ (k + 1) * ((∫ ρ in (0:ℝ)..R, ρ ^ k * Real.exp (-(ρ ^ 3) / 3) : ℝ) : ℂ) -
        (G (R * ω) - G R) := by
    intro R
    have h1 := hray 1 R
    have h2 := hray ω R
    simp only [mul_one] at h1
    have h3 : ∫ ρ in (0:ℝ)..R, gk k (ρ * ω) * ω =
        ω ^ (k + 1) * ((∫ ρ in (0:ℝ)..R, ρ ^ k * Real.exp (-(ρ ^ 3) / 3) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      congr 1; funext ρ
      exact gk_ray k ρ
    rw [h1, ← h3, h2]
    ring
  simp_rw [hsplit]
  have hlim1 : Tendsto (fun R : ℝ => ω ^ (k + 1) *
      ((∫ ρ in (0:ℝ)..R, ρ ^ k * Real.exp (-(ρ ^ 3) / 3) : ℝ) : ℂ)) atTop
      (𝓝 (ω ^ (k + 1) * ((∫ ρ in Ioi (0:ℝ), ρ ^ k * Real.exp (-(ρ ^ 3) / 3) : ℝ) : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)).const_mul _
  have hlim2 : Tendsto (fun R : ℝ => G (R * ω) - G R) atTop (𝓝 0) := by
    have hl : Tendsto (fun R : ℝ => π / 2 * (1 / R)) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).div_atTop
        tendsto_id).const_mul (π / 2)
      simpa using this
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [eventually_ge_atTop 1] with R hR
    exact harc_le R hR
  simpa using hlim1.sub hlim2

/-! ### The values -/

lemma integral_rho_pow_exp (k : ℕ) :
    ∫ ρ in Ioi (0:ℝ), ρ ^ k * Real.exp (-(ρ ^ 3) / 3) =
      (1 / 3 : ℝ) ^ (-((k : ℝ) + 1) / 3) * (1 / 3) * Real.Gamma (((k : ℝ) + 1) / 3) := by
  rw [← _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := k) (b := 1 / 3) (by norm_num)
    (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ0 : 0 ≤ ρ := le_of_lt hρ
  rw [Real.rpow_natCast, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  ring_nf

lemma integrableOn_rho_pow_exp (k : ℕ) :
    IntegrableOn (fun ρ : ℝ => ρ ^ k * Real.exp (-(ρ ^ 3) / 3)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rho_pow_exp]
  have : 0 < Real.Gamma (((k : ℝ) + 1) / 3) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- `Γ(1/3) Γ(2/3) = 2π/√3`. -/
lemma Gamma_third_mul : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * π / √3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1:ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    Real.sin_pi_div_three] at h
  rw [h]
  have : (0:ℝ) < √3 := by positivity
  field_simp

/-- **`Ai(0) = 1 / (3^{2/3} Γ(2/3))`**. -/
theorem Ai_zero : Ai 0 = 1 / ((3 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (2 / 3)) := by
  have h1 := tendsto_integral_cos_Ai 0
  simp only [zero_mul, add_zero] at h1
  -- `∫_0^R cos(ρ³/3) = Re ∫_0^R g₀`
  have h2 := tendsto_integral_gk (Nat.zero_le 1) (integrableOn_rho_pow_exp 0)
  have hre : ∀ R : ℝ, (∫ ρ in (0:ℝ)..R, gk 0 ρ).re = ∫ ρ in (0:ℝ)..R, Real.cos (ρ ^ 3 / 3) := by
    intro R
    have e : ∀ ρ : ℝ, gk 0 ρ = ((Real.cos (ρ ^ 3 / 3) : ℝ) : ℂ) +
        ((Real.sin (ρ ^ 3 / 3) : ℝ) : ℂ) * I := by
      intro ρ
      unfold gk
      rw [pow_zero, one_mul, show I * (ρ : ℂ) ^ 3 / 3 = ((ρ ^ 3 / 3 : ℝ) : ℂ) * I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp_rw [e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    simp
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  simp only [Function.comp_def, hre] at h3
  have h4 := h3.const_mul (1 / π)
  have hlim := tendsto_nhds_unique h1 h4
  rw [hlim, integral_rho_pow_exp 0]
  simp only [zero_add, pow_one, Nat.cast_zero, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [show cexp (((π / 6 : ℝ) : ℂ) * I) = ((Real.cos (π / 6) : ℝ) : ℂ) +
      ((Real.sin (π / 6) : ℝ) : ℂ) * I by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] ]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
  rw [Real.cos_pi_div_six]
  have hG := Gamma_third_mul
  have hΓ2 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h33 : (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) = 3 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have h13 : (1 / 3 : ℝ) ^ (-1 / 3 : ℝ) = (3 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    norm_num
  rw [h13]
  have h3p : 0 < (3 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hs3 : (0:ℝ) < √3 := by positivity
  have hπ : 0 < π := Real.pi_pos
  rw [eq_div_iff (by positivity)]
  have hG' : Real.Gamma (1 / 3) = 2 * π / √3 / Real.Gamma (2 / 3) := by
    rw [eq_div_iff hΓ2.ne', hG]
  rw [hG']
  calc 1 / π * (√3 / 2 * ((3 : ℝ) ^ ((1 : ℝ) / 3) * (1 / 3) *
        (2 * π / √3 / Real.Gamma (2 / 3)))) * ((3 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (2 / 3))
      = (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) / 3 := by
        field_simp
    _ = 1 := by rw [h33]; norm_num

/-- **`Ai'(0) = −1 / (3^{1/3} Γ(1/3))`**. -/
theorem Ai'_zero : Ai' 0 = -1 / ((3 : ℝ) ^ ((1 : ℝ) / 3) * Real.Gamma (1 / 3)) := by
  have h1 := tendsto_integral_sin_Ai' 0
  simp only [zero_mul, add_zero] at h1
  have h2 := tendsto_integral_gk (le_refl 1) (integrableOn_rho_pow_exp 1)
  have him : ∀ R : ℝ, (∫ ρ in (0:ℝ)..R, gk 1 ρ).im =
      ∫ ρ in (0:ℝ)..R, ρ * Real.sin (ρ ^ 3 / 3) := by
    intro R
    have e : ∀ ρ : ℝ, gk 1 ρ = ((ρ * Real.cos (ρ ^ 3 / 3) : ℝ) : ℂ) +
        ((ρ * Real.sin (ρ ^ 3 / 3) : ℝ) : ℂ) * I := by
      intro ρ
      unfold gk
      rw [pow_one, show I * (ρ : ℂ) ^ 3 / 3 = ((ρ ^ 3 / 3 : ℝ) : ℂ) * I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    simp
  have h3 := (Complex.continuous_im.tendsto _).comp h2
  simp only [Function.comp_def, him] at h3
  have h4 := h3.const_mul (-(1 / π))
  have hlim := tendsto_nhds_unique h1 h4
  rw [hlim, integral_rho_pow_exp 1]
  have hω2 : cexp (((π / 6 : ℝ) : ℂ) * I) ^ (1 + 1) = ((Real.cos (π / 3) : ℝ) : ℂ) +
      ((Real.sin (π / 3) : ℝ) : ℂ) * I := by
    rw [← Complex.exp_nat_mul, show (((1 + 1 : ℕ)) : ℂ) * (((π / 6 : ℝ) : ℂ) * I) =
      ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  rw [hω2]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self,
    add_zero, zero_add]
  rw [Real.sin_pi_div_three]
  have hG := Gamma_third_mul
  have h23 : (1 / 3 : ℝ) ^ (-((1:ℕ) + (1:ℝ)) / 3) = (3 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    norm_num
  have h33 : (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) = 3 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hΓ1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h3p : 0 < (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hs3 : (0:ℝ) < √3 := by positivity
  have hπ : 0 < π := Real.pi_pos
  push_cast at h23 ⊢
  rw [h23, eq_div_iff (by positivity)]
  have hG' : Real.Gamma (2 / 3) = 2 * π / √3 / Real.Gamma (1 / 3) := by
    rw [eq_div_iff hΓ1.ne', mul_comm, hG]
  rw [show ((1:ℝ) + 1) / 3 = 2 / 3 by norm_num, hG']
  field_simp
  linear_combination (-1 : ℝ) * h33

end MellinAveraging.Airy

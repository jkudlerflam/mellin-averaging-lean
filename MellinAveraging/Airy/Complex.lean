import MellinAveraging.Airy.TwoPoint
import MellinAveraging.Airy.Cosine

/-!
# Airy thermal moments at complex temperature (`Re τ > 0`)

Complex-temperature versions of the Laplace-transform identities, needed for the spectral form
factor `⟨|Z(β + iT)|²⟩`:

* `integral_cexp_mul_Ai_mul_Ai_add`: `∫ e^{τx} Ai(x) Ai(x+d) dx
     = (π/τ)^{1/2} e^{τ³/12 − τd/2 − d²/(4τ)} / (2π)`;
* `integral_cexp_mul_airyKernel_diag`: `∫ e^{τx} K(x,x) dx = (π/τ)^{1/2} e^{τ³/12} / (2π τ)`;
* `integral_cexp_mul_airyKernel_sq`: `∫∫ e^{τ₁x+τ₂y} K(x,y)² dx dy
     = (2/S) (π/τ₁)^{1/2}(π/τ₂)^{1/2}/(4π²) e^{(τ₁³+τ₂³)/12}
         ∫_0^∞ exp(−S t/2 − (1/(4τ₁) + 1/(4τ₂)) t²) dt`, `S = τ₁ + τ₂`.

`(π/τ)^{1/2}` is Mathlib's principal power; `cpow_half_pi_div` rewrites it as `√π / τ^{1/2}`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace MellinAveraging.Airy

lemma ne_zero_of_re_pos {τ : ℂ} (h : 0 < τ.re) : τ ≠ 0 := by
  rintro rfl; simp at h

lemma arg_ne_pi_of_re_pos {τ : ℂ} (h : 0 < τ.re) : τ.arg ≠ π := by
  intro h'
  have := (Complex.arg_eq_pi_iff.mp h').1
  linarith

/-- `(π/τ)^{1/2} = √π / τ^{1/2}` for `Re τ > 0`. -/
lemma cpow_half_pi_div {τ : ℂ} (h : 0 < τ.re) :
    ((π : ℂ) / τ) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) / τ ^ (1 / 2 : ℂ) := by
  have hτ := ne_zero_of_re_pos h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_eq_mul_inv, cpow_def_of_ne_zero (mul_ne_zero hπ (inv_ne_zero hτ)),
    log_ofReal_mul Real.pi_pos (inv_ne_zero hτ), log_inv _ (arg_ne_pi_of_re_pos h),
    cpow_def_of_ne_zero hτ, Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos,
    Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1; push_cast; ring

lemma norm_cexp_ofReal_mul (τ : ℂ) (x : ℝ) : ‖cexp (τ * x)‖ = Real.exp (τ.re * x) := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal]

/-- **Shifted second moment at complex temperature.** -/
theorem integral_cexp_mul_Ai_mul_Ai_add {τ : ℂ} (hτ : 0 < τ.re) (d : ℝ) :
    ∫ x : ℝ, cexp (τ * x) * ((Ai x : ℂ) * Ai (x + d)) =
      ((π : ℂ) / τ) ^ (1 / 2 : ℂ) * cexp (τ ^ 3 / 12 - τ * d / 2 - d ^ 2 / (4 * τ)) /
        (2 * π) := by
  set c := τ.re / 2 with hc
  have hc0 : 0 < c := half_pos hτ
  have hτc : τ.re = 2 * c := by rw [hc]; ring
  have hτ0 : τ ≠ 0 := ne_zero_of_re_pos hτ
  set F : ℝ → ℝ → ℂ := fun x s => cexp (τ * x) * (Ai x : ℂ) * kern c ((x + d : ℝ) : ℂ) s
    with hF_def
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h1 : Integrable (fun x : ℝ => ‖Real.exp (c * x) * Ai x‖) := (integrable_exp_mul_Ai hc0).norm
    have h2 : Integrable (fun s : ℝ => Real.exp (-(d * c)) *
        Real.exp (c ^ 3 / 3 + 0 * |s| - c * s ^ 2)) :=
      (integrable_exp_quad hc0 (c ^ 3 / 3) 0).const_mul _
    refine (h1.mul_prod h2).mono' ?_ (Eventually.of_forall fun q => le_of_eq ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [F, Function.uncurry_def]
      unfold kern
      fun_prop
    · simp only [Function.uncurry, F]
      simp only [norm_mul, norm_cexp_ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_kern_real, abs_mul, Real.abs_exp, hτc]
      have : Real.exp (2 * c * q.1) * Real.exp (c ^ 3 / 3 - c * q.2 ^ 2 - (q.1 + d) * c) =
          Real.exp (c * q.1) * (Real.exp (-(d * c)) *
            Real.exp (c ^ 3 / 3 + 0 * |q.2| - c * q.2 ^ 2)) := by
        simp only [← Real.exp_add]; congr 1; ring
      linear_combination |Ai q.1| * this
  have hL : ∀ x : ℝ, ∫ s : ℝ, F x s =
      2 * π * (cexp (τ * x) * ((Ai x : ℂ) * Ai (x + d))) := by
    intro x
    simp only [F]
    rw [integral_const_mul]
    have h := Ai_eq_integral hc0 (x + d)
    have h2 : ∫ s : ℝ, kern c ((x + d : ℝ) : ℂ) s = 2 * π * (Ai (x + d) : ℂ) := by
      rw [h]; field_simp
    rw [h2]; ring
  set K : ℂ := 2 * τ * c - τ ^ 2 - d with hK
  set d' : ℂ := τ ^ 3 / 3 - τ ^ 2 * c + τ * c ^ 2 - d * c with hd'
  have hR : ∀ s : ℝ, ∫ x : ℝ, F x s = cexp (-τ * (s : ℂ) ^ 2 + (K * I) * s + d') := by
    intro s
    have hpt : ∀ x : ℝ, F x s = (kern c 0 s * cexp (-(d * ((c : ℂ) + s * I)))) *
        (cexp ((τ - ((c : ℂ) + s * I)) * x) * Ai x) := by
      intro x
      simp only [F]
      unfold kern
      have e : cexp (τ * x) * cexp ((c + s * I) ^ 3 / 3 - ((x + d : ℝ) : ℂ) * (c + s * I)) =
          cexp ((c + s * I) ^ 3 / 3 - 0 * (c + s * I)) * cexp (-(d * (c + s * I))) *
            cexp ((τ - (c + s * I)) * x) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      linear_combination (Ai x : ℂ) * e
    simp_rw [hpt]
    rw [integral_const_mul, integral_cexp_mul_Ai (p := τ - ((c : ℂ) + s * I)) (by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero]
      linarith)]
    unfold kern
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hK, hd']
    linear_combination (τ * (s : ℂ) ^ 2) * I_sq
  have hswap := integral_integral_swap hF
  simp_rw [hL, hR] at hswap
  rw [integral_const_mul, integral_cexp_quadratic (b := -τ) (by simpa using hτ)] at hswap
  have hexp : d' - (K * I) ^ 2 / (4 * -τ) = τ ^ 3 / 12 - τ * d / 2 - d ^ 2 / (4 * τ) := by
    rw [mul_pow, I_sq, hK, hd']
    field_simp
    ring
  rw [hexp, neg_neg] at hswap
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [eq_div_iff (by simpa using hπ), ← hswap]
  ring

/-- **The Airy density at complex temperature**: `∫ e^{τx} K(x,x) dx = (π/τ)^{1/2} e^{τ³/12}/(2πτ)`. -/
theorem integral_cexp_mul_airyKernel_diag {τ : ℂ} (hτ : 0 < τ.re) :
    ∫ x : ℝ, cexp (τ * x) * (airyKernel x x : ℂ) =
      ((π : ℂ) / τ) ^ (1 / 2 : ℂ) * cexp (τ ^ 3 / 12) / (2 * π) / τ := by
  have hτ0 : τ ≠ 0 := ne_zero_of_re_pos hτ
  set M := ∫ y : ℝ, cexp (τ * y) * ((Ai y : ℂ) * Ai (y + 0)) with hM_def
  have hM : M = ((π : ℂ) / τ) ^ (1 / 2 : ℂ) * cexp (τ ^ 3 / 12) / (2 * π) := by
    rw [hM_def, integral_cexp_mul_Ai_mul_Ai_add hτ 0]
    congr 3; push_cast; ring
  set f : ℝ → ℝ → ℂ := fun t x => cexp (τ * x) * ((Ai (x + t) : ℂ) * Ai (x + t)) with hf_def
  set g : ℝ → ℂ := fun y => cexp (τ * y) * ((Ai y : ℂ) * Ai (y + 0)) with hg_def
  have hshift : ∀ t x, f t x = cexp (-τ * t) * g (x + t) := by
    intro t x
    simp only [f, g, add_zero]
    rw [show cexp (τ * x) = cexp (-τ * t) * cexp (τ * ((x + t : ℝ) : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  have hgint : Integrable g := by
    refine (integrable_exp_mul_Ai_sq hτ).mono'
      (Continuous.aestronglyMeasurable (by simp only [g]; fun_prop))
      (Eventually.of_forall fun y => le_of_eq ?_)
    simp only [g, add_zero]
    rw [norm_mul, norm_cexp_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]; ring
  have hinner : ∀ t, ∫ x, f t x = cexp (-τ * t) * M := by
    intro t
    simp_rw [hshift t]
    rw [integral_const_mul, integral_add_right_eq_self g t]
  have hcont : Continuous (Function.uncurry f) := by
    simp only [f, Function.uncurry_def]
    fun_prop
  have hnorm : ∀ t x, ‖f t x‖ = Real.exp (τ.re * x) * (Ai (x + t) * Ai (x + t)) := by
    intro t x
    simp only [f]
    rw [norm_mul, norm_cexp_ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg _)]
  have hprod : Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod volume) := by
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
    · exact ((hgint.comp_add_right t).const_mul (cexp (-τ * t))).congr
        (Eventually.of_forall fun x => (hshift t x).symm)
    · have hr : ∀ t, ∫ x, ‖Function.uncurry f (t, x)‖ =
          Real.exp (-τ.re * t) * ∫ y, Real.exp (τ.re * y) * Ai y ^ 2 := by
        intro t
        simp only [Function.uncurry_apply_pair, hnorm]
        rw [← integral_add_right_eq_self (fun y => Real.exp (τ.re * y) * Ai y ^ 2) t,
          ← integral_const_mul]
        congr 1; funext x
        rw [show Real.exp (τ.re * x) = Real.exp (-τ.re * t) * Real.exp (τ.re * (x + t)) by
          rw [← Real.exp_add]; congr 1; ring]
        ring
      simp_rw [hr]
      exact (exp_neg_integrableOn_Ioi 0 hτ).mul_const _
  have hswap := integral_integral_swap hprod
  have hLHS : ∫ x : ℝ, cexp (τ * x) * (airyKernel x x : ℂ) =
      ∫ x : ℝ, ∫ t in Ioi (0:ℝ), f t x := by
    congr 1; funext x
    unfold airyKernel
    rw [← integral_complex_ofReal, ← integral_const_mul]
    congr 1; funext t
    simp only [f]; push_cast; ring
  rw [hLHS, ← hswap]
  simp_rw [hinner]
  rw [integral_mul_const, integral_exp_mul_complex_Ioi (by simpa using hτ) 0, hM]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp


/-- `∫ e^{τ x} Ai(x+a) Ai(x+a+t) dx` at complex `τ`. -/
lemma integral_cexp_mul_Ai_shift {τ : ℂ} (hτ : 0 < τ.re) (a t : ℝ) :
    ∫ x : ℝ, cexp (τ * x) * ((Ai (x + a) : ℂ) * Ai (x + (a + t))) =
      cexp (-τ * a) * (((π : ℂ) / τ) ^ (1 / 2 : ℂ) *
        cexp (τ ^ 3 / 12 - τ * t / 2 - t ^ 2 / (4 * τ)) / (2 * π)) := by
  have h := integral_add_right_eq_self
    (fun z : ℝ => cexp (τ * ((z - a : ℝ) : ℂ)) * ((Ai z : ℂ) * Ai (z + t))) (μ := volume) a
  simp only [add_sub_cancel_right] at h
  simp_rw [← add_assoc]
  rw [h]
  have e2 : ∀ z : ℝ, cexp (τ * ((z - a : ℝ) : ℂ)) * ((Ai z : ℂ) * Ai (z + t)) =
      cexp (-τ * a) * (cexp (τ * z) * ((Ai z : ℂ) * Ai (z + t))) := by
    intro z
    rw [show cexp (τ * ((z - a : ℝ) : ℂ)) = cexp (-τ * a) * cexp (τ * z) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  simp_rw [e2]
  rw [integral_const_mul, integral_cexp_mul_Ai_mul_Ai_add hτ t]

/-- **Kernel-squared moment at complex temperatures.** -/
theorem integral_cexp_mul_airyKernel_sq {τ₁ τ₂ : ℂ} (h₁ : 0 < τ₁.re) (h₂ : 0 < τ₂.re) :
    ∫ p : ℝ × ℝ, cexp (τ₁ * p.1 + τ₂ * p.2) * ((airyKernel p.1 p.2 ^ 2 : ℝ) : ℂ) =
      2 / (τ₁ + τ₂) * (((π : ℂ) / τ₁) ^ (1 / 2 : ℂ) * cexp (τ₁ ^ 3 / 12) / (2 * π)) *
        (((π : ℂ) / τ₂) ^ (1 / 2 : ℂ) * cexp (τ₂ ^ 3 / 12) / (2 * π)) *
        ∫ t in Ioi (0:ℝ),
          cexp (-((τ₁ + τ₂) * t / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * t ^ 2) := by
  set μT : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    with hμT
  set g : ℂ → ℝ → ℝ × ℝ → ℂ := fun τ x T =>
    cexp (τ * x) * ((Ai (x + T.1) : ℂ) * Ai (x + (T.1 + T.2))) with hg
  set Φ : ℝ × ℝ → ℝ × ℝ → ℂ := fun X T => g τ₁ X.1 T * g τ₂ X.2 T with hΦ_def
  obtain ⟨B₁, hB₁0, hB₁⟩ := exp_mul_Ai_mul_Ai_bound h₁
  obtain ⟨B₂, hB₂0, hB₂⟩ := exp_mul_Ai_mul_Ai_bound h₂
  set Sr := τ₁.re + τ₂.re with hSr
  have hSr0 : 0 < Sr := add_pos h₁ h₂
  set S := τ₁ + τ₂ with hS
  have hSne : S ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [hS, Complex.add_re, Complex.zero_re] at this
    linarith
  set H₁ : ℝ × ℝ → ℝ := fun X =>
    B₁ * B₂ * (Real.exp (-(τ₁.re / 2 * |X.1|)) * Real.exp (-(τ₂.re / 2 * |X.2|))) with hH₁_def
  set H₂ : ℝ × ℝ → ℝ := fun T =>
    Real.exp (-(Sr / 2) * T.1) * Real.exp (-(Sr / 4) * T.2) with hH₂_def
  have hH₁ : Integrable H₁ (volume : Measure (ℝ × ℝ)) :=
    ((integrable_exp_neg_mul_abs (half_pos h₁)).mul_prod
      (integrable_exp_neg_mul_abs (half_pos h₂))).const_mul (B₁ * B₂)
  have hH₂ : Integrable H₂ μT :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < Sr / 2)).mul_prod
      (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < Sr / 4))
  have hT : ∀ᵐ T ∂μT, 0 < T.1 ∧ 0 < T.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
  have hnorm_g : ∀ (τ : ℂ) (x : ℝ) (T : ℝ × ℝ), ‖g τ x T‖ =
      |Real.exp (τ.re * x) * (Ai (x + T.1) * Ai (x + (T.1 + T.2)))| := by
    intro τ x T
    simp only [g]
    rw [norm_mul, norm_cexp_ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul (Real.exp _), Real.abs_exp]
  have hbound : ∀ X T, 0 < T.1 → 0 < T.2 → ‖Φ X T‖ ≤ H₁ X * H₂ T := by
    intro X T ha ht
    have b1 := hB₁ X.1 T.1 (T.1 + T.2) ha.le (by linarith)
    have b2 := hB₂ X.2 T.1 (T.1 + T.2) ha.le (by linarith)
    simp only [Φ]
    rw [norm_mul, hnorm_g, hnorm_g]
    calc |Real.exp (τ₁.re * X.1) * (Ai (X.1 + T.1) * Ai (X.1 + (T.1 + T.2)))| *
          |Real.exp (τ₂.re * X.2) * (Ai (X.2 + T.1) * Ai (X.2 + (T.1 + T.2)))|
        ≤ (B₁ * Real.exp (-(τ₁.re / 2 * |X.1|)) *
            Real.exp (-(τ₁.re / 4 * (T.1 + (T.1 + T.2))))) *
          (B₂ * Real.exp (-(τ₂.re / 2 * |X.2|)) *
            Real.exp (-(τ₂.re / 4 * (T.1 + (T.1 + T.2))))) :=
          mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
      _ = H₁ X * H₂ T := by
          simp only [H₁, H₂]
          have : Real.exp (-(τ₁.re / 4 * (T.1 + (T.1 + T.2)))) *
              Real.exp (-(τ₂.re / 4 * (T.1 + (T.1 + T.2)))) =
              Real.exp (-(Sr / 2) * T.1) * Real.exp (-(Sr / 4) * T.2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hSr]; ring
          linear_combination (B₁ * B₂ * Real.exp (-(τ₁.re / 2 * |X.1|)) *
            Real.exp (-(τ₂.re / 2 * |X.2|))) * this
  have hcont : Continuous (Function.uncurry Φ) := by
    simp only [Φ, g, Function.uncurry_def]
    fun_prop
  have hΦ : Integrable (Function.uncurry Φ) ((volume : Measure (ℝ × ℝ)).prod μT) := by
    refine (hH₁.mul_prod hH₂).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hT] with z hz
    exact hbound z.1 z.2 hz.1 hz.2
  have hΦX : ∀ X, Integrable (Φ X) μT := by
    intro X
    refine (hH₂.const_mul (H₁ X)).mono'
      (hcont.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable ?_
    filter_upwards [hT] with T hT'
    exact hbound X T hT'.1 hT'.2
  have hpt : ∀ X : ℝ × ℝ, cexp (τ₁ * X.1 + τ₂ * X.2) * ((airyKernel X.1 X.2 ^ 2 : ℝ) : ℂ) =
      2 * ∫ T, Φ X T ∂μT := by
    intro X
    rw [airyKernel_sq, hμT, integral_prod _ (hΦX X)]
    have e : ∀ a : ℝ, ∫ t in Ioi (0:ℝ), Φ X (a, t) =
        cexp (τ₁ * X.1 + τ₂ * X.2) *
          ((airyKernel (X.1 + a) (X.2 + a) * (Ai (X.1 + a) * Ai (X.2 + a)) : ℝ) : ℂ) := by
      intro a
      unfold airyKernel
      rw [← integral_mul_const, ← integral_complex_ofReal, ← integral_const_mul]
      congr 1; funext t
      simp only [Φ, g]
      push_cast
      rw [Complex.exp_add, ← add_assoc, ← add_assoc]
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_complex_ofReal]
    push_cast; ring
  set N₁ : ℂ := ((π : ℂ) / τ₁) ^ (1 / 2 : ℂ) * cexp (τ₁ ^ 3 / 12) / (2 * π) with hN₁
  set N₂ : ℂ := ((π : ℂ) / τ₂) ^ (1 / 2 : ℂ) * cexp (τ₂ ^ 3 / 12) / (2 * π) with hN₂
  calc ∫ p : ℝ × ℝ, cexp (τ₁ * p.1 + τ₂ * p.2) * ((airyKernel p.1 p.2 ^ 2 : ℝ) : ℂ)
      = ∫ X : ℝ × ℝ, 2 * ∫ T, Φ X T ∂μT := by simp_rw [hpt]
    _ = 2 * ∫ T, (∫ X : ℝ × ℝ, Φ X T) ∂μT := by
        rw [integral_const_mul, integral_integral_swap hΦ]
    _ = 2 * ∫ T, cexp (-S * T.1) * (N₁ * N₂ *
          cexp (-(S * T.2 / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * T.2 ^ 2)) ∂μT := by
        congr 1
        apply integral_congr_ae (Eventually.of_forall fun T => ?_)
        simp only [Φ]
        rw [Measure.volume_eq_prod, integral_prod_mul (fun x => g τ₁ x T) (fun y => g τ₂ y T)]
        simp only [g]
        rw [integral_cexp_mul_Ai_shift h₁, integral_cexp_mul_Ai_shift h₂]
        have hL : cexp (-τ₁ * T.1) * cexp (τ₁ ^ 3 / 12 - τ₁ * T.2 / 2 - T.2 ^ 2 / (4 * τ₁)) *
            (cexp (-τ₂ * T.1) * cexp (τ₂ ^ 3 / 12 - τ₂ * T.2 / 2 - T.2 ^ 2 / (4 * τ₂))) =
            cexp ((-τ₁ * T.1 + (τ₁ ^ 3 / 12 - τ₁ * T.2 / 2 - T.2 ^ 2 / (4 * τ₁))) +
              (-τ₂ * T.1 + (τ₂ ^ 3 / 12 - τ₂ * T.2 / 2 - T.2 ^ 2 / (4 * τ₂)))) := by
          simp only [Complex.exp_add]
        have hR : cexp (-S * T.1) * (cexp (τ₁ ^ 3 / 12) * cexp (τ₂ ^ 3 / 12) *
              cexp (-(S * T.2 / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * T.2 ^ 2)) =
            cexp (-S * T.1 + (τ₁ ^ 3 / 12 + τ₂ ^ 3 / 12 +
              (-(S * T.2 / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * T.2 ^ 2))) := by
          simp only [Complex.exp_add]
        have hexp : cexp (-τ₁ * T.1) * cexp (τ₁ ^ 3 / 12 - τ₁ * T.2 / 2 - T.2 ^ 2 / (4 * τ₁)) *
            (cexp (-τ₂ * T.1) * cexp (τ₂ ^ 3 / 12 - τ₂ * T.2 / 2 - T.2 ^ 2 / (4 * τ₂))) =
            cexp (-S * T.1) * (cexp (τ₁ ^ 3 / 12) * cexp (τ₂ ^ 3 / 12) *
              cexp (-(S * T.2 / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * T.2 ^ 2)) := by
          rw [hL, hR]; congr 1; rw [hS]
          have h1 : τ₁ ≠ 0 := ne_zero_of_re_pos h₁
          have h2 : τ₂ ≠ 0 := ne_zero_of_re_pos h₂
          field_simp; ring
        rw [hN₁, hN₂]
        calc cexp (-τ₁ * T.1) * (((π : ℂ) / τ₁) ^ (1 / 2 : ℂ) *
              cexp (τ₁ ^ 3 / 12 - τ₁ * T.2 / 2 - T.2 ^ 2 / (4 * τ₁)) / (2 * π)) *
            (cexp (-τ₂ * T.1) * (((π : ℂ) / τ₂) ^ (1 / 2 : ℂ) *
              cexp (τ₂ ^ 3 / 12 - τ₂ * T.2 / 2 - T.2 ^ 2 / (4 * τ₂)) / (2 * π)))
            = ((π : ℂ) / τ₁) ^ (1 / 2 : ℂ) * ((π : ℂ) / τ₂) ^ (1 / 2 : ℂ) / (2 * π * (2 * π)) *
              (cexp (-τ₁ * T.1) * cexp (τ₁ ^ 3 / 12 - τ₁ * T.2 / 2 - T.2 ^ 2 / (4 * τ₁)) *
                (cexp (-τ₂ * T.1) *
                  cexp (τ₂ ^ 3 / 12 - τ₂ * T.2 / 2 - T.2 ^ 2 / (4 * τ₂)))) := by ring
          _ = ((π : ℂ) / τ₁) ^ (1 / 2 : ℂ) * ((π : ℂ) / τ₂) ^ (1 / 2 : ℂ) / (2 * π * (2 * π)) *
              (cexp (-S * T.1) * (cexp (τ₁ ^ 3 / 12) * cexp (τ₂ ^ 3 / 12) *
                cexp (-(S * T.2 / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * T.2 ^ 2))) := by
              rw [hexp]
          _ = _ := by ring
    _ = _ := by
        rw [hμT, integral_prod_mul (fun a : ℝ => cexp (-S * a))
          (fun t : ℝ => N₁ * N₂ * cexp (-(S * t / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * t ^ 2)),
          integral_exp_mul_complex_Ioi (by simp only [hS, Complex.neg_re, Complex.add_re]; linarith) 0,
          integral_const_mul]
        generalize (∫ t in Ioi (0:ℝ),
          cexp (-(S * t / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * t ^ 2)) = J
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        field_simp

end MellinAveraging.Airy

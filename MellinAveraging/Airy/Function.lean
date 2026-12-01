import Mathlib

/-!
# The Airy function

Mathlib has no Airy function. We define it through the absolutely convergent contour integral
along a vertical line `Re t = c > 0`,

  `Ai z = (1/(2πi)) ∫_{c-i∞}^{c+i∞} exp(t³/3 − z t) dt
        = (1/(2π)) ∫_ℝ exp((c + i s)³/3 − z (c + i s)) ds`,

prove that the right side does not depend on `c > 0`, and derive:

* `AiC` is entire; its restriction `Ai` to the real axis is real-valued and smooth;
* the Airy equation `Ai'' = x Ai` (`hasDerivAt_Ai`, `hasDerivAt_Ai'`, `airy_ode`);
* the bound `|Ai x| ≤ exp(c³/3 − c x) / (2 √(π c))` for every `c > 0` (`abs_Ai_le`), hence the
  decay `|Ai x| ≤ exp(−(2/3) x^{3/2}) / (2 √π x^{1/4})` for `x > 0` (`abs_Ai_le_decay`);
* the two-sided Laplace transform `∫ e^{p x} Ai x dx = e^{p³/3}` for `Re p > 0`
  (`integral_cexp_mul_Ai`), by Fourier inversion. This identity characterizes `Ai` uniquely
  (a function is determined by its Fourier transform), so it fixes the normalization.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real FourierTransform ContDiff

namespace MellinAveraging.Airy

/-! ### The contour integrand -/

/-- Integrand of the contour representation: `exp(t³/3 − z t)` at `t = c + s i`. -/
def kern (c : ℝ) (z : ℂ) (s : ℝ) : ℂ := cexp ((c + s * I) ^ 3 / 3 - z * (c + s * I))

lemma phase_re (c : ℝ) (z : ℂ) (s : ℝ) :
    ((c + s * I) ^ 3 / 3 - z * (c + s * I)).re = c ^ 3 / 3 - c * s ^ 2 - z.re * c + z.im * s := by
  have : (c + s * I) ^ 3 / 3 - z * (c + s * I) =
      ((c:ℂ) ^ 3 / 3 - c * s ^ 2 - z * c) + (c ^ 2 * s - s ^ 3 / 3 - z * s) * I := by
    ring_nf; rw [I_sq, I_pow_three]; ring
  rw [this]
  simp [Complex.add_re, Complex.mul_re, pow_succ]

lemma norm_kern (c : ℝ) (z : ℂ) (s : ℝ) :
    ‖kern c z s‖ = Real.exp (c ^ 3 / 3 - c * s ^ 2 - z.re * c + z.im * s) := by
  rw [kern, Complex.norm_exp, phase_re]

lemma continuous_kern (c : ℝ) (z : ℂ) : Continuous (kern c z) := by
  unfold kern; fun_prop

lemma norm_ctr_le (c s : ℝ) : ‖(c : ℂ) + s * I‖ ≤ |c| + |s| := by
  calc ‖(c : ℂ) + s * I‖ ≤ ‖(c:ℂ)‖ + ‖(s:ℂ) * I‖ := norm_add_le _ _
    _ = |c| + |s| := by simp

/-- Gaussian domination: `exp(A + B|s| − a s²)` is integrable for `a > 0`. -/
lemma integrable_exp_quad {a : ℝ} (ha : 0 < a) (A B : ℝ) :
    Integrable (fun s : ℝ => Real.exp (A + B * |s| - a * s ^ 2)) := by
  have hg := (integrable_exp_neg_mul_sq (half_pos ha)).const_mul (Real.exp (A + B ^ 2 / (2 * a)))
  refine hg.mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ (a / 2) * (|s| - B / a) ^ 2 := by positivity
  have h2 : |s| ^ 2 = s ^ 2 := sq_abs s
  have h3 : (a / 2) * (|s| - B / a) ^ 2 = a / 2 * |s| ^ 2 - B * |s| + B ^ 2 / (2 * a) := by
    field_simp; ring
  nlinarith

/-- Uniform bound for `(−t)^k exp(t³/3 − z t)` on the line `t = c + s i`, in terms of upper
bounds `C ≥ |c|`, `Z ≥ ‖z‖` and a lower bound `c₀ ≤ c`. -/
lemma norm_pow_mul_kern_le (k : ℕ) {c C c₀ Z : ℝ} {z : ℂ} (hC : |c| ≤ C) (hc₀ : c₀ ≤ c)
    (hZ : ‖z‖ ≤ Z) (s : ℝ) :
    ‖(-((c : ℂ) + s * I)) ^ k * kern c z s‖ ≤
      k.factorial * Real.exp ((C + C ^ 3 / 3 + C * Z) + (1 + Z) * |s| - c₀ * s ^ 2) := by
  rw [norm_mul, norm_pow, norm_neg, norm_kern]
  have hf : (0:ℝ) < k.factorial := by positivity
  have h1 : ‖(c : ℂ) + s * I‖ ^ k ≤ k.factorial * Real.exp (|c| + |s|) := by
    have := Real.pow_div_factorial_le_exp (|c| + |s|) (by positivity) k
    calc ‖(c : ℂ) + s * I‖ ^ k ≤ (|c| + |s|) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_ctr_le c s) k
      _ ≤ k.factorial * Real.exp (|c| + |s|) := by
          rw [div_le_iff₀ hf] at this; linarith
  have hZ0 : 0 ≤ Z := (norm_nonneg z).trans hZ
  have hC0 : 0 ≤ C := (abs_nonneg c).trans hC
  have h2 : Real.exp (c ^ 3 / 3 - c * s ^ 2 - z.re * c + z.im * s) ≤
      Real.exp (C ^ 3 / 3 + C * Z + Z * |s| - c₀ * s ^ 2) := by
    apply Real.exp_le_exp.mpr
    have e1 : c ^ 3 ≤ C ^ 3 := by
      calc c ^ 3 ≤ |c ^ 3| := le_abs_self _
        _ = |c| ^ 3 := abs_pow c 3
        _ ≤ C ^ 3 := pow_le_pow_left₀ (abs_nonneg c) hC 3
    have e2 : -(z.re * c) ≤ C * Z := by
      have : |z.re * c| ≤ Z * C := by
        rw [abs_mul]
        exact mul_le_mul ((abs_re_le_norm z).trans hZ) hC (abs_nonneg _) hZ0
      linarith [neg_abs_le (z.re * c)]
    have e3 : z.im * s ≤ Z * |s| := by
      calc z.im * s ≤ |z.im * s| := le_abs_self _
        _ = |z.im| * |s| := abs_mul _ _
        _ ≤ Z * |s| := mul_le_mul_of_nonneg_right ((abs_im_le_norm z).trans hZ) (abs_nonneg s)
    have e4 : -(c * s ^ 2) ≤ -(c₀ * s ^ 2) := by nlinarith [sq_nonneg s]
    linarith
  calc ‖(c : ℂ) + s * I‖ ^ k * Real.exp (c ^ 3 / 3 - c * s ^ 2 - z.re * c + z.im * s)
      ≤ (k.factorial * Real.exp (|c| + |s|)) * Real.exp (C ^ 3 / 3 + C * Z + Z * |s| - c₀ * s ^ 2) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ ≤ k.factorial * Real.exp ((C + C ^ 3 / 3 + C * Z) + (1 + Z) * |s| - c₀ * s ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hf.le
        apply Real.exp_le_exp.mpr
        linarith

lemma integrable_pow_mul_kern (k : ℕ) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    Integrable (fun s : ℝ => (-((c : ℂ) + s * I)) ^ k * kern c z s) := by
  refine ((integrable_exp_quad hc (|c| + |c| ^ 3 / 3 + |c| * ‖z‖) (1 + ‖z‖)).const_mul
    (k.factorial : ℝ)).mono' ?_ (Eventually.of_forall fun s =>
      norm_pow_mul_kern_le k le_rfl le_rfl le_rfl s)
  exact (by unfold kern; fun_prop : Continuous _).aestronglyMeasurable

lemma integrable_kern {c : ℝ} (hc : 0 < c) (z : ℂ) : Integrable (kern c z) := by
  simpa using integrable_pow_mul_kern 0 hc z

/-! ### The contour integrals `Gk` and their `z`-derivatives -/

/-- `Gk k c z = (1/2π) ∫ (−t)^k exp(t³/3 − z t) ds` along `t = c + i s`; the `k`-th
`z`-derivative of `Gk 0 c`. -/
def Gk (k : ℕ) (c : ℝ) (z : ℂ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ s : ℝ, (-((c : ℂ) + s * I)) ^ k * kern c z s

lemma hasDerivAt_kern_z (c : ℝ) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun w => kern c w s) (-((c : ℂ) + s * I) * kern c z s) z := by
  unfold kern
  have : HasDerivAt (fun w : ℂ => ((c:ℂ) + s * I) ^ 3 / 3 - w * (c + s * I))
      (-((c:ℂ) + s * I)) z := by
    simpa using ((hasDerivAt_id z).mul_const ((c:ℂ) + s * I)).const_sub
      (((c:ℂ) + s * I) ^ 3 / 3)
  convert this.cexp using 1; ring

lemma norm_le_of_mem_ball {z w : ℂ} (hw : w ∈ Metric.ball z 1) : ‖w‖ ≤ ‖z‖ + 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
    _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
    _ ≤ ‖z‖ + 1 := by linarith

theorem hasDerivAt_Gk (k : ℕ) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    HasDerivAt (Gk k c) (Gk (k + 1) c z) z := by
  unfold Gk
  apply HasDerivAt.const_mul
  have hbound : ∀ᵐ s ∂(volume : Measure ℝ), ∀ w ∈ Metric.ball z 1,
      ‖(-((c : ℂ) + s * I)) ^ (k + 1) * kern c w s‖ ≤
        ((k + 1).factorial : ℝ) * Real.exp ((|c| + |c| ^ 3 / 3 + |c| * (‖z‖ + 1)) +
          (1 + (‖z‖ + 1)) * |s| - c * s ^ 2) :=
    Eventually.of_forall fun s w hw =>
      norm_pow_mul_kern_le (k + 1) le_rfl le_rfl (norm_le_of_mem_ball hw) s
  have hdiff : ∀ᵐ s ∂(volume : Measure ℝ), ∀ w ∈ Metric.ball z 1,
      HasDerivAt (fun w => (-((c : ℂ) + s * I)) ^ k * kern c w s)
        ((-((c : ℂ) + s * I)) ^ (k + 1) * kern c w s) w := by
    refine Eventually.of_forall fun s w _ => ?_
    have := (hasDerivAt_kern_z c w s).const_mul ((-((c : ℂ) + s * I)) ^ k)
    convert this using 1; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun w => (integrable_pow_mul_kern k hc w).aestronglyMeasurable)
    (integrable_pow_mul_kern k hc z) (integrable_pow_mul_kern (k + 1) hc z).aestronglyMeasurable
    hbound ((integrable_exp_quad hc _ _).const_mul _) hdiff).2

/-! ### Integration by parts along the contour -/

lemma hasDerivAt_kern_s (c : ℝ) (z : ℂ) (s : ℝ) :
    HasDerivAt (kern c z) ((((c : ℂ) + s * I) ^ 2 - z) * I * kern c z s) s := by
  have h1 : HasDerivAt (fun s : ℝ => (c : ℂ) + s * I) I s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const I).const_add (c : ℂ)
  have h2 := ((h1.pow 3).div_const 3).sub (h1.const_mul z)
  unfold kern
  convert h2.cexp using 1
  norm_num; ring

/-- `∫ (t² − z) exp(t³/3 − z t) dt = 0` along the line: the integrand is a total derivative. -/
theorem integral_quad_mul_kern_eq_zero {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ∫ s : ℝ, (((c : ℂ) + s * I) ^ 2 - z) * kern c z s = 0 := by
  have hint : Integrable (fun s : ℝ => (((c : ℂ) + s * I) ^ 2 - z) * kern c z s) := by
    refine ((integrable_pow_mul_kern 2 hc z).sub ((integrable_kern hc z).const_mul z)).congr
      (Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply]; ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_kern_s c z)
    ((hint.mul_const I).congr (Eventually.of_forall fun s => by simp only; ring))
    (integrable_kern hc z)
  have h1 : ∫ s : ℝ, (((c : ℂ) + s * I) ^ 2 - z) * I * kern c z s =
      (∫ s : ℝ, (((c : ℂ) + s * I) ^ 2 - z) * kern c z s) * I := by
    rw [← integral_mul_const]; congr 1; funext s; ring
  rw [h1] at h0
  exact (mul_eq_zero.mp h0).resolve_right I_ne_zero

lemma hasDerivAt_kern_c (c : ℝ) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun c' : ℝ => kern c' z s) ((((c : ℂ) + s * I) ^ 2 - z) * kern c z s) c := by
  have h1 : HasDerivAt (fun c' : ℝ => (c' : ℂ) + s * I) 1 c := by
    simpa using (hasDerivAt_id c).ofReal_comp.add_const ((s:ℂ) * I)
  have h2 := ((h1.pow 3).div_const 3).sub (h1.const_mul z)
  unfold kern
  convert h2.cexp using 1
  norm_num; ring

/-- The contour integral does not depend on the abscissa `c > 0` (Cauchy's theorem, proved by
differentiating in `c`: the `c`-derivative of the integrand is a total `s`-derivative). -/
theorem integral_kern_indep {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (z : ℂ) :
    ∫ s : ℝ, kern c z s = ∫ s : ℝ, kern c' z s := by
  have hd : ∀ c₀ ∈ Ioi (0:ℝ), HasDerivAt (fun c => ∫ s : ℝ, kern c z s) 0 c₀ := by
    intro c₀ hc₀
    have hc₀ : 0 < c₀ := hc₀
    have hball : ∀ c ∈ Metric.ball c₀ (c₀ / 2), |c| ≤ 3 * c₀ / 2 ∧ c₀ / 2 ≤ c := by
      intro c hc
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hc
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
    set E : ℝ → ℝ := fun s => Real.exp ((3 * c₀ / 2 + (3 * c₀ / 2) ^ 3 / 3 + 3 * c₀ / 2 * ‖z‖) +
      (1 + ‖z‖) * |s| - c₀ / 2 * s ^ 2) with hE
    have hbound : ∀ᵐ s ∂(volume : Measure ℝ), ∀ c ∈ Metric.ball c₀ (c₀ / 2),
        ‖(((c : ℂ) + s * I) ^ 2 - z) * kern c z s‖ ≤ (2 + ‖z‖) * E s := by
      refine Eventually.of_forall fun s c hcb => ?_
      obtain ⟨h1, h2⟩ := hball c hcb
      have b2 := norm_pow_mul_kern_le 2 h1 h2 (le_refl ‖z‖) s
      have b0 := norm_pow_mul_kern_le 0 h1 h2 (le_refl ‖z‖) s
      simp only [Nat.factorial, Nat.cast_one, pow_zero, one_mul] at b0 b2
      have : (((c : ℂ) + s * I) ^ 2 - z) * kern c z s =
          (-((c : ℂ) + s * I)) ^ 2 * kern c z s - z * kern c z s := by ring
      rw [this]
      calc ‖(-((c : ℂ) + s * I)) ^ 2 * kern c z s - z * kern c z s‖
          ≤ ‖(-((c : ℂ) + s * I)) ^ 2 * kern c z s‖ + ‖z‖ * ‖kern c z s‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ 2 * E s + ‖z‖ * E s := by
            gcongr
            · simpa using b2
        _ = (2 + ‖z‖) * E s := by ring
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun c s => kern c z s)
      (F' := fun c s => (((c : ℂ) + s * I) ^ 2 - z) * kern c z s)
      (Metric.ball_mem_nhds c₀ (half_pos hc₀))
      (Eventually.of_forall fun c => (continuous_kern c z).aestronglyMeasurable)
      (integrable_kern hc₀ z)
      ((by unfold kern; fun_prop : Continuous
        (fun s : ℝ => (((c₀ : ℂ) + s * I) ^ 2 - z) * kern c₀ z s)).aestronglyMeasurable)
      hbound ((integrable_exp_quad (half_pos hc₀) _ _).const_mul _)
      (Eventually.of_forall fun s c _ => hasDerivAt_kern_c c z s)
    have := key.2
    rwa [integral_quad_mul_kern_eq_zero hc₀] at this
  exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hc hc'

theorem Gk_indep (k : ℕ) {c : ℝ} (hc : 0 < c) : Gk k c = Gk k 1 := by
  induction k with
  | zero =>
    funext z
    simp only [Gk, pow_zero, one_mul]
    rw [integral_kern_indep hc one_pos]
  | succ k ih =>
    funext z
    rw [← (hasDerivAt_Gk k hc z).deriv, ← (hasDerivAt_Gk k one_pos z).deriv, ih]

theorem Gk_two {c : ℝ} (hc : 0 < c) (z : ℂ) : Gk 2 c z = z * Gk 0 c z := by
  have h := integral_quad_mul_kern_eq_zero hc z
  have e : ∫ s : ℝ, (((c : ℂ) + s * I) ^ 2 - z) * kern c z s =
      (∫ s : ℝ, (-((c:ℂ) + s * I)) ^ 2 * kern c z s) -
        z * ∫ s : ℝ, (-((c:ℂ) + s * I)) ^ 0 * kern c z s := by
    rw [← integral_const_mul, ← integral_sub (integrable_pow_mul_kern 2 hc z)
      ((integrable_pow_mul_kern 0 hc z).const_mul z)]
    congr 1; funext s; ring
  rw [e] at h
  unfold Gk
  linear_combination (2 * π : ℂ)⁻¹ * h

/-! ### The Airy function -/

/-- The Airy function on `ℂ`: `(1/2πi) ∫_{1−i∞}^{1+i∞} exp(t³/3 − z t) dt`. -/
def AiC (z : ℂ) : ℂ := Gk 0 1 z

/-- Its derivative. -/
def AiC' (z : ℂ) : ℂ := Gk 1 1 z

/-- The contour can be any vertical line `Re t = c > 0`. -/
theorem AiC_eq {c : ℝ} (hc : 0 < c) (z : ℂ) :
    AiC z = (2 * π : ℂ)⁻¹ * ∫ s : ℝ, kern c z s := by
  rw [AiC, ← Gk_indep 0 hc]; simp [Gk]

theorem hasDerivAt_AiC (z : ℂ) : HasDerivAt AiC (AiC' z) z := hasDerivAt_Gk 0 one_pos z

/-- The Airy equation on `ℂ`. -/
theorem hasDerivAt_AiC' (z : ℂ) : HasDerivAt AiC' (z * AiC z) z := by
  have := hasDerivAt_Gk 1 one_pos z
  rwa [Gk_two one_pos] at this

theorem differentiable_AiC : Differentiable ℂ AiC := fun z => (hasDerivAt_AiC z).differentiableAt

/-- `AiC` is entire. -/
theorem analyticAt_AiC (z : ℂ) : AnalyticAt ℂ AiC z := differentiable_AiC.analyticAt z

lemma conj_kern (c x s : ℝ) : (starRingEnd ℂ) (kern c x s) = kern c x (-s) := by
  unfold kern
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_div₀, map_pow, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  push_cast; ring

lemma Gk_conj (k : ℕ) (c x : ℝ) : (starRingEnd ℂ) (Gk k c x) = Gk k c x := by
  unfold Gk
  rw [map_mul, ← integral_conj]
  congr 1
  · rw [map_inv₀, map_mul, Complex.conj_ofReal]
    congr 2
    exact map_ofNat _ 2
  · rw [← integral_neg_eq_self (fun s : ℝ => (-((c:ℂ) + s * I)) ^ k * kern c x s)]
    congr 1; funext s
    rw [map_mul, conj_kern, map_pow]
    congr 2
    simp only [map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

/-- The Airy function on the real line. -/
def Ai (x : ℝ) : ℝ := (AiC x).re

/-- The derivative of the Airy function on the real line. -/
def Ai' (x : ℝ) : ℝ := (AiC' x).re

/-- `AiC` is real on the real axis. -/
theorem AiC_ofReal (x : ℝ) : AiC x = (Ai x : ℂ) :=
  (Complex.conj_eq_iff_re.mp (Gk_conj 0 1 x)).symm

theorem AiC'_ofReal (x : ℝ) : AiC' x = (Ai' x : ℂ) :=
  (Complex.conj_eq_iff_re.mp (Gk_conj 1 1 x)).symm

/-- Contour representation of `Ai` on the real line, for any abscissa `c > 0`. -/
theorem Ai_eq_integral {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (Ai x : ℂ) = (2 * π : ℂ)⁻¹ * ∫ s : ℝ, kern c x s := by
  rw [← AiC_ofReal, AiC_eq hc]

theorem Ai'_eq_integral {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (Ai' x : ℂ) = (2 * π : ℂ)⁻¹ * ∫ s : ℝ, (-((c : ℂ) + s * I)) ^ 1 * kern c x s := by
  rw [← AiC'_ofReal, AiC', ← Gk_indep 1 hc, Gk]

theorem hasDerivAt_Ai (x : ℝ) : HasDerivAt Ai (Ai' x) x :=
  (hasDerivAt_AiC x).real_of_complex

/-- The Airy equation: `Ai'' = x Ai`. -/
theorem hasDerivAt_Ai' (x : ℝ) : HasDerivAt Ai' (x * Ai x) x := by
  have h := (hasDerivAt_AiC' x).real_of_complex
  rw [Complex.re_ofReal_mul] at h
  exact h

theorem deriv_Ai : deriv Ai = Ai' := funext fun x => (hasDerivAt_Ai x).deriv

theorem deriv_Ai' : deriv Ai' = fun x => x * Ai x := funext fun x => (hasDerivAt_Ai' x).deriv

theorem airy_ode (x : ℝ) : deriv (deriv Ai) x = x * Ai x := by
  rw [deriv_Ai, deriv_Ai']

theorem differentiable_Ai : Differentiable ℝ Ai := fun x => (hasDerivAt_Ai x).differentiableAt

theorem differentiable_Ai' : Differentiable ℝ Ai' := fun x => (hasDerivAt_Ai' x).differentiableAt

theorem continuous_Ai : Continuous Ai := differentiable_Ai.continuous

theorem continuous_Ai' : Continuous Ai' := differentiable_Ai'.continuous

/-- `Ai` is real-analytic on `ℝ`. -/
theorem analyticAt_Ai (x : ℝ) : AnalyticAt ℝ Ai x := (analyticAt_AiC x).re_ofReal

/-- `Ai` is smooth (indeed real-analytic). -/
theorem contDiff_Ai {n : WithTop ℕ∞} : ContDiff ℝ n Ai :=
  AnalyticOnNhd.contDiff fun x _ => analyticAt_Ai x

attribute [fun_prop] continuous_Ai continuous_Ai'

/-! ### Bounds on the real line -/

lemma norm_two_pi_inv : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- For every `c > 0`: `|Ai x| ≤ exp(c³/3 − c x) / (2 √(π c))`. -/
theorem abs_Ai_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |Ai x| ≤ Real.exp (c ^ 3 / 3 - c * x) / (2 * √(π * c)) := by
  have h1 : |Ai x| = ‖(2 * π : ℂ)⁻¹ * ∫ s : ℝ, kern c x s‖ := by
    rw [← Ai_eq_integral hc, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖∫ s : ℝ, kern c x s‖ ≤ Real.exp (c ^ 3 / 3 - c * x) * √(π / c) := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← integral_gaussian, ← integral_const_mul]
    congr 1; funext s
    rw [norm_kern, ← Real.exp_add]; congr 1; simp; ring
  rw [h1, norm_mul, norm_two_pi_inv]
  calc (2 * π)⁻¹ * ‖∫ s : ℝ, kern c x s‖
      ≤ (2 * π)⁻¹ * (Real.exp (c ^ 3 / 3 - c * x) * √(π / c)) := by gcongr
    _ = Real.exp (c ^ 3 / 3 - c * x) / (2 * √(π * c)) := by
      have hπ : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
      have hc' : 0 < √c := Real.sqrt_pos.mpr hc
      have hπ' : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
      field_simp
      linear_combination hπ

/-- Decay on the positive axis: `|Ai x| ≤ exp(−(2/3) x^{3/2}) / (2 √π x^{1/4})` for `x > 0`
(take `c = √x` above). -/
theorem abs_Ai_le_decay {x : ℝ} (hx : 0 < x) :
    |Ai x| ≤ Real.exp (-(2 / 3) * x * √x) / (2 * √(π * √x)) := by
  have h := abs_Ai_le (Real.sqrt_pos.mpr hx) x
  have hs : (√x) ^ 2 = x := Real.sq_sqrt hx.le
  have e : (√x) ^ 3 / 3 - √x * x = -(2 / 3) * x * √x := by
    have : (√x) ^ 3 = x * √x := by rw [pow_succ, hs]
    rw [this]; ring
  rwa [e] at h

/-- For every `c > 0`, `|Ai' x| ≤ D e^{−c x}`. -/
theorem abs_Ai'_le {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, ∀ x : ℝ, |Ai' x| ≤ D * Real.exp (-(c * x)) := by
  refine ⟨(2 * π)⁻¹ * ∫ s : ℝ, ‖(c : ℂ) + s * I‖ * Real.exp (c ^ 3 / 3 - c * s ^ 2),
    fun x => ?_⟩
  have h1 : |Ai' x| = ‖(2 * π : ℂ)⁻¹ * ∫ s : ℝ, (-((c : ℂ) + s * I)) ^ 1 * kern c x s‖ := by
    rw [← Ai'_eq_integral hc, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖∫ s : ℝ, (-((c : ℂ) + s * I)) ^ 1 * kern c x s‖ ≤
      (∫ s : ℝ, ‖(c : ℂ) + s * I‖ * Real.exp (c ^ 3 / 3 - c * s ^ 2)) * Real.exp (-(c * x)) := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← integral_mul_const]
    congr 1; funext s
    rw [norm_mul, pow_one, norm_neg, norm_kern, mul_assoc, ← Real.exp_add]
    congr 2; simp; ring
  rw [h1, norm_mul, norm_two_pi_inv]
  calc (2 * π)⁻¹ * ‖∫ s : ℝ, (-((c : ℂ) + s * I)) ^ 1 * kern c x s‖
      ≤ (2 * π)⁻¹ * ((∫ s : ℝ, ‖(c : ℂ) + s * I‖ * Real.exp (c ^ 3 / 3 - c * s ^ 2)) *
          Real.exp (-(c * x))) := by gcongr
    _ = _ := by ring

/-- Integrability from a two-sided exponential bound. -/
lemma integrable_of_abs_le_exp_neg_abs {f : ℝ → ℝ} (hf : Continuous f) {A b : ℝ} (hb : 0 < b)
    (h : ∀ x, |f x| ≤ A * Real.exp (-(b * |x|))) : Integrable f := by
  refine (integrable_inv_one_add_sq.const_mul (A * (1 + 2 / b ^ 2))).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (h x)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine (h x).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  have h1x : 0 < 1 + x ^ 2 := by positivity
  rw [le_mul_inv_iff₀ h1x, Real.exp_neg, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have e1 := Real.pow_div_factorial_le_exp (b * |x|) (by positivity) 2
  have e2 : 1 ≤ Real.exp (b * |x|) := Real.one_le_exp (by positivity)
  have e3 : (b * |x|) ^ 2 = b ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs]
  rw [e3] at e1
  norm_num [Nat.factorial] at e1
  have hb2 : 0 < b ^ 2 := by positivity
  have : x ^ 2 ≤ 2 / b ^ 2 * Real.exp (b * |x|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb2]; nlinarith
  nlinarith

/-- `|e^{r x} Ai x| ≤ A e^{−(r/2)|x|}` for `r > 0`. -/
theorem exp_mul_Ai_bound {r : ℝ} (hr : 0 < r) :
    ∃ A : ℝ, ∀ x : ℝ, |Real.exp (r * x) * Ai x| ≤ A * Real.exp (-(r / 2 * |x|)) := by
  set A₁ := Real.exp ((3 * r / 2) ^ 3 / 3) / (2 * √(π * (3 * r / 2)))
  set A₂ := Real.exp ((r / 2) ^ 3 / 3) / (2 * √(π * (r / 2)))
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  refine ⟨A₁ + A₂, fun x => ?_⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 x with hx | hx
  · have h := abs_Ai_le (c := 3 * r / 2) (by linarith) x
    rw [abs_of_nonneg hx]
    have e : Real.exp (r * x) * Real.exp ((3 * r / 2) ^ 3 / 3 - 3 * r / 2 * x) =
        Real.exp ((3 * r / 2) ^ 3 / 3) * Real.exp (-(r / 2 * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.exp (r * x) * |Ai x|
        ≤ Real.exp (r * x) * (Real.exp ((3 * r / 2) ^ 3 / 3 - 3 * r / 2 * x) /
            (2 * √(π * (3 * r / 2)))) := by gcongr
      _ = A₁ * Real.exp (-(r / 2 * x)) := by
        rw [← mul_div_assoc, e]; simp only [A₁]; ring
      _ ≤ (A₁ + A₂) * Real.exp (-(r / 2 * x)) := by gcongr; linarith
  · have h := abs_Ai_le (c := r / 2) (by linarith) x
    rw [abs_of_nonpos hx]
    have e : Real.exp (r * x) * Real.exp ((r / 2) ^ 3 / 3 - r / 2 * x) =
        Real.exp ((r / 2) ^ 3 / 3) * Real.exp (-(r / 2 * -x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.exp (r * x) * |Ai x|
        ≤ Real.exp (r * x) * (Real.exp ((r / 2) ^ 3 / 3 - r / 2 * x) /
            (2 * √(π * (r / 2)))) := by gcongr
      _ = A₂ * Real.exp (-(r / 2 * -x)) := by
        rw [← mul_div_assoc, e]; simp only [A₂]; ring
      _ ≤ (A₁ + A₂) * Real.exp (-(r / 2 * -x)) := by gcongr; linarith

theorem integrable_exp_mul_Ai {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => Real.exp (r * x) * Ai x) := by
  obtain ⟨A, hA⟩ := exp_mul_Ai_bound hr
  exact integrable_of_abs_le_exp_neg_abs (by fun_prop) (half_pos hr) hA

theorem integrable_exp_mul_Ai_sq {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x => Real.exp (β * x) * Ai x ^ 2) := by
  obtain ⟨A, hA⟩ := exp_mul_Ai_bound (half_pos hβ)
  refine integrable_of_abs_le_exp_neg_abs (A := A ^ 2) (by fun_prop) (half_pos (half_pos hβ))
    fun x => ?_
  have e : Real.exp (β * x) * Ai x ^ 2 = (Real.exp (β / 2 * x) * Ai x) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [e, abs_pow]
  have hy : Real.exp (-(β / 2 / 2 * |x|)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ β / 2 / 2 * |x| := by positivity
    linarith)
  calc |Real.exp (β / 2 * x) * Ai x| ^ 2 ≤ (A * Real.exp (-(β / 2 / 2 * |x|))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hA x) 2
    _ = A ^ 2 * Real.exp (-(β / 2 / 2 * |x|)) ^ 2 := by ring
    _ ≤ A ^ 2 * Real.exp (-(β / 2 / 2 * |x|)) := by
        gcongr
        exact pow_le_of_le_one (Real.exp_pos _).le hy (by norm_num)

end MellinAveraging.Airy

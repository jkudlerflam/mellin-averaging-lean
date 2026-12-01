import MellinAveraging.ThermalMoments.Comparison
import MellinAveraging.ThermalMoments.UniformEdge
import MellinAveraging.EdgeBounds.Tail
import MellinAveraging.Airy.Moments

/-!
# Replacing `\widehat K_r` by `K_Ai` in one correlation integral (App. A.1, eq:Akernel → eq:Amean)

For the edge-rescaled GUE kernel `\widehat K_r = edgeKernel r` and the Airy kernel `K_Ai`:

* both are positive kernels: `|K(x,y)| ≤ √K(x,x) √K(y,y)` (`abs_edgeKernel_le`,
  `abs_airyKernel_le_sqrt`);
* one-point Laplace transforms (`integral_exp_mul_edgeKernel_diag_le`,
  `integral_exp_mul_airyKernel_diag_le`): `∫ e^{σx} K(x,x) dx ≤ σ^{-3/2} e^{σ³/4 + 3σ/4}` for
  `σ > 0`, uniformly in `r` (the GUE bound is `EdgeBounds.integral_gueKernel_edgeWeight_le`, the
  Haagerup–Thorbjørnsen formula; the Airy one is exact);
* tails (`setIntegral_compl_Icc_le`): the thermal weight cuts off the levels deeper than
  `|x| ∼ u^{5/3}`, and levels further than `∼ u^{2/3}` outside the edge contribute `e^{-u/2}`;
* the kernel difference on the window is `olver_edgeKernel` (from `Literature.OlverUniformEdge`).

Main result (`corr_edge_sub_airy_le`): for temperatures with real parts in
`[b₀ (2/u)^{2/3}, B (2/u)^{2/3}]`, `u = log₂ r`, and at most `n` points,

  `|C_{\widehat K_r}(τ) - C_{K_Ai}(τ)| ≤ A (2 + u)^p r^{-2/3}`   for all `r ≥ r₀`,

with `r₀, A, p` depending only on `n, b₀, B` (not on the imaginary parts of `τ`).
-/

open MeasureTheory Finset Set

noncomputable section

namespace MellinAveraging.ThermalMoments

open MellinAveraging.Hermite (edgeKernel)

/-! ### The two kernels -/

theorem airyKernel_eq_hermite (x y : ℝ) : Airy.airyKernel x y = Hermite.airyKernel x y := by
  show Airy.airyKernel x y = Hermite.airyTypeKernel Airy.Ai Airy.Ai' x y
  unfold Hermite.airyTypeKernel
  split_ifs with h
  · subst h; exact Airy.airyKernel_diag x
  · exact Airy.airyKernel_eq h

theorem measurable_airyKernel : Measurable (Function.uncurry Airy.airyKernel) := by
  have e : Function.uncurry Airy.airyKernel = fun p : ℝ × ℝ =>
      if p.1 = p.2 then Airy.Ai' p.1 ^ 2 - p.1 * Airy.Ai p.1 ^ 2
      else (Airy.Ai p.1 * Airy.Ai' p.2 - Airy.Ai' p.1 * Airy.Ai p.2) / (p.1 - p.2) := by
    funext p
    show Airy.airyKernel p.1 p.2 = _
    rw [airyKernel_eq_hermite]
    rfl
  rw [e]
  have hA := Airy.continuous_Ai
  have hA' := Airy.continuous_Ai'
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) ?_ ?_
  · exact (((hA'.comp continuous_fst).pow 2).sub
      (continuous_fst.mul ((hA.comp continuous_fst).pow 2))).measurable
  · exact (((hA.comp continuous_fst).mul (hA'.comp continuous_snd)).sub
      ((hA'.comp continuous_fst).mul (hA.comp continuous_snd))).measurable.div
      (measurable_fst.sub measurable_snd)

theorem continuous_edgeKernel (r : ℕ) : Continuous (Function.uncurry (edgeKernel r)) := by
  have hp : Continuous (Hermite.edgePoint r) := by unfold Hermite.edgePoint; fun_prop
  show Continuous fun p : ℝ × ℝ =>
    Hermite.edgeScale r * Hermite.hermiteKernel r (Hermite.edgePoint r p.1) (Hermite.edgePoint r p.2)
  unfold Hermite.hermiteKernel
  exact continuous_const.mul (continuous_finsetSum _ fun n _ =>
    ((Hermite.continuous_hermiteFun n).comp (hp.comp continuous_fst)).mul
      ((Hermite.continuous_hermiteFun n).comp (hp.comp continuous_snd)))

theorem edgeScale_nonneg (r : ℕ) : 0 ≤ Hermite.edgeScale r := by
  unfold Hermite.edgeScale Hermite.edgeT; positivity

theorem edgeKernel_diag_nonneg (r : ℕ) (x : ℝ) : 0 ≤ edgeKernel r x x :=
  mul_nonneg (edgeScale_nonneg r) (Hermite.hermiteKernel_diag_nonneg _ _)

/-- Cauchy–Schwarz for the finite-rank kernel. -/
theorem abs_edgeKernel_le (r : ℕ) (x y : ℝ) :
    |edgeKernel r x y| ≤ √(edgeKernel r x x) * √(edgeKernel r y y) := by
  have hs := edgeScale_nonneg r
  set a : ℕ → ℝ := fun n => Hermite.hermiteFun n (Hermite.edgePoint r x)
  set b : ℕ → ℝ := fun n => Hermite.hermiteFun n (Hermite.edgePoint r y)
  have hxy : edgeKernel r x y = Hermite.edgeScale r * ∑ n ∈ range r, a n * b n := rfl
  have hxx : edgeKernel r x x = Hermite.edgeScale r * ∑ n ∈ range r, a n ^ 2 := by
    simp only [edgeKernel, Hermite.hermiteKernel, a, sq]
  have hyy : edgeKernel r y y = Hermite.edgeScale r * ∑ n ∈ range r, b n ^ 2 := by
    simp only [edgeKernel, Hermite.hermiteKernel, b, sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range r) a b
  have hA : 0 ≤ ∑ n ∈ range r, a n ^ 2 := sum_nonneg fun n _ => sq_nonneg _
  have h1 : |∑ n ∈ range r, a n * b n| ≤
      √(∑ n ∈ range r, a n ^ 2) * √(∑ n ∈ range r, b n ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact Real.abs_le_sqrt hcs
  rw [hxy, hxx, hyy, abs_mul, abs_of_nonneg hs, Real.sqrt_mul hs, Real.sqrt_mul hs]
  calc Hermite.edgeScale r * |∑ n ∈ range r, a n * b n|
      ≤ Hermite.edgeScale r * (√(∑ n ∈ range r, a n ^ 2) * √(∑ n ∈ range r, b n ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hs
    _ = (√(Hermite.edgeScale r) * √(Hermite.edgeScale r)) *
          (√(∑ n ∈ range r, a n ^ 2) * √(∑ n ∈ range r, b n ^ 2)) := by
        rw [Real.mul_self_sqrt hs]
    _ = _ := by ring

theorem two_abs_mul_le (a b l : ℝ) (hl : 0 < l) : 2 * |a * b| ≤ l * (a * a) + b * b / l := by
  have key : l * (a * a) + b * b / l - 2 * |a * b| = (l * |a| - |b|) ^ 2 / l := by
    rw [abs_mul, ← abs_mul_abs_self a, ← abs_mul_abs_self b]
    field_simp
    ring
  have : 0 ≤ (l * |a| - |b|) ^ 2 / l := div_nonneg (sq_nonneg _) hl.le
  linarith

theorem sq_le_mul_of_forall {c A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → 2 * |c| ≤ l * A + B / l) : c ^ 2 ≤ A * B := by
  rcases eq_or_ne c 0 with hc | hc
  · rw [hc]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg hA hB
  have hc0 : 0 < |c| := abs_pos.2 hc
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · exfalso
    have hl : 0 < (B + 1) / (2 * |c|) := by positivity
    have h1 := h _ hl
    rw [← hA0, mul_zero, zero_add, div_div_eq_mul_div, le_div_iff₀ (by linarith)] at h1
    nlinarith
  · have hl : 0 < |c| / A := div_pos hc0 hApos
    have h1 := h _ hl
    rw [div_mul_cancel₀ _ hApos.ne', div_div_eq_mul_div] at h1
    have h2 : |c| ≤ B * A / |c| := by linarith
    rw [le_div_iff₀ hc0] at h2
    nlinarith [sq_abs c]

/-- Cauchy–Schwarz for the Airy kernel `K(x,y) = ∫_0^∞ Ai(x+t) Ai(y+t) dt`. -/
theorem abs_airyKernel_le_sqrt (x y : ℝ) :
    |Airy.airyKernel x y| ≤ √(Airy.airyKernel x x) * √(Airy.airyKernel y y) := by
  have hx0 := AiryBounds.airyKernel_diag_nonneg x
  have hy0 := AiryBounds.airyKernel_diag_nonneg y
  rw [← Real.sqrt_mul hx0]
  apply Real.abs_le_sqrt
  refine sq_le_mul_of_forall hx0 hy0 fun l hl => ?_
  have hxy := Airy.integrableOn_Ai_mul_Ai x y
  have hxx := Airy.integrableOn_Ai_mul_Ai x x
  have hyy := Airy.integrableOn_Ai_mul_Ai y y
  unfold Airy.airyKernel
  calc 2 * |∫ t in Ioi (0 : ℝ), Airy.Ai (x + t) * Airy.Ai (y + t)|
      ≤ 2 * ∫ t in Ioi (0 : ℝ), |Airy.Ai (x + t) * Airy.Ai (y + t)| :=
        mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by norm_num)
    _ = ∫ t in Ioi (0 : ℝ), 2 * |Airy.Ai (x + t) * Airy.Ai (y + t)| :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ t in Ioi (0 : ℝ), (l * (Airy.Ai (x + t) * Airy.Ai (x + t)) +
          Airy.Ai (y + t) * Airy.Ai (y + t) / l) :=
        setIntegral_mono (hxy.abs.const_mul 2) ((hxx.const_mul l).add (hyy.div_const l))
          fun t => two_abs_mul_le _ _ _ hl
    _ = l * (∫ t in Ioi (0 : ℝ), Airy.Ai (x + t) * Airy.Ai (x + t)) +
          (∫ t in Ioi (0 : ℝ), Airy.Ai (y + t) * Airy.Ai (y + t)) / l := by
        rw [integral_add (hxx.const_mul l) (hyy.div_const l), integral_const_mul, integral_div]

/-! ### One-point Laplace transforms -/

/-- `M(s) = s^{-3/2} e^{s³/4 + 3s/4}`. -/
def mgfB (s : ℝ) : ℝ := s ^ (-(3 / 2 : ℝ)) * Real.exp (s ^ 3 / 4 + 3 * s / 4)

theorem rpow_neg_three_halves_le {s : ℝ} (hs : 0 < s) : s ^ (-(3 / 2 : ℝ)) ≤ 1 + (s ^ 2)⁻¹ := by
  have h2 : 0 ≤ (s ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg s)
  rcases le_or_gt s 1 with h1 | h1
  · have : s ^ (-(3 / 2 : ℝ)) ≤ s ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hs h1 (by norm_num)
    rw [show s ^ (-(2 : ℝ)) = (s ^ 2)⁻¹ by rw [Real.rpow_neg hs.le, Real.rpow_two]] at this
    linarith
  · have : s ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1.le (by norm_num)
    linarith

theorem mgfB_le {s : ℝ} (hs : 0 < s) :
    mgfB s ≤ (1 + (s ^ 2)⁻¹) * Real.exp (s ^ 3 / 4 + 3 * s / 4) :=
  mul_le_mul_of_nonneg_right (rpow_neg_three_halves_le hs) (Real.exp_pos _).le

theorem edge_diag_exp_eq {r : ℕ} (hr : 0 < r) (σ x : ℝ) :
    Real.exp (σ * x) * edgeKernel r x x =
      (r : ℝ) ^ (-(1 / 6 : ℝ)) *
        (fun X => Hermite.gueKernel r X X * EdgeBounds.edgeWeight r σ X)
          (2 * √(r : ℝ) + (r : ℝ) ^ (-(1 / 6 : ℝ)) * x) := by
  rw [← Hermite.paper_edgeKernel_eq r x x]
  simp only [Hermite.paperEdgePoint, EdgeBounds.edgeWeight]
  have h6 := EdgeBounds.rpow_sixth_mul_rpow_neg_sixth hr
  have : σ * (r : ℝ) ^ (1 / 6 : ℝ) * (2 * √(r : ℝ) + (r : ℝ) ^ (-(1 / 6 : ℝ)) * x - 2 * √(r : ℝ))
      = σ * x := by
    rw [add_sub_cancel_left]
    calc σ * (r : ℝ) ^ (1 / 6 : ℝ) * ((r : ℝ) ^ (-(1 / 6 : ℝ)) * x)
        = σ * ((r : ℝ) ^ (1 / 6 : ℝ) * (r : ℝ) ^ (-(1 / 6 : ℝ))) * x := by ring
      _ = σ * x := by rw [h6, mul_one]
  rw [this]
  ring

theorem integrable_gueKernel_edgeWeight (r : ℕ) (σ : ℝ) :
    Integrable (fun X => Hermite.gueKernel r X X * EdgeBounds.edgeWeight r σ X) := by
  refine ((EdgeBounds.integrable_gueKernel_diag_mul_exp r (σ * (r : ℝ) ^ (1 / 6 : ℝ))).const_mul
    (Real.exp (-(2 * √(r : ℝ) * (σ * (r : ℝ) ^ (1 / 6 : ℝ)))))).congr (ae_of_all _ fun X => ?_)
  simp only
  rw [EdgeBounds.edgeWeight_eq]
  ring

theorem integrable_exp_mul_edgeKernel_diag {r : ℕ} (hr : 0 < r) (σ : ℝ) :
    Integrable (fun x => Real.exp (σ * x) * edgeKernel r x x) := by
  have hs : (r : ℝ) ^ (-(1 / 6 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hr) _).ne'
  rw [funext (edge_diag_exp_eq hr σ)]
  exact (((integrable_gueKernel_edgeWeight r σ).comp_add_left (2 * √(r : ℝ))).comp_mul_left'
    hs).const_mul _

theorem integral_exp_mul_edgeKernel_diag_le {r : ℕ} (hr : 0 < r) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, Real.exp (σ * x) * edgeKernel r x x ≤ mgfB σ := by
  set s := (r : ℝ) ^ (-(1 / 6 : ℝ)) with hs_def
  have hs : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast hr) _
  set Φ : ℝ → ℝ := fun X => Hermite.gueKernel r X X * EdgeBounds.edgeWeight r σ X with hΦ
  rw [funext (edge_diag_exp_eq hr σ), integral_const_mul]
  have h1 := Measure.integral_comp_mul_left (fun y => Φ (2 * √(r : ℝ) + y)) s
  have h2 := integral_add_left_eq_self (μ := (volume : Measure ℝ)) Φ (2 * √(r : ℝ))
  rw [h1, h2, smul_eq_mul, abs_of_pos (inv_pos.2 hs), ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  exact EdgeBounds.integral_gueKernel_edgeWeight_le r hσ

theorem integral_exp_mul_airyKernel_diag_le {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, Real.exp (σ * x) * Airy.airyKernel x x ≤ mgfB σ := by
  rw [Airy.integral_exp_mul_airyKernel_diag hσ, mgfB, Real.rpow_neg hσ.le]
  have hT : 0 < σ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hσ _
  have hpi : 1 ≤ 2 * √Real.pi := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
    rw [Real.sqrt_one] at this
    linarith
  have he : Real.exp (σ ^ 3 / 12) ≤ Real.exp (σ ^ 3 / 4 + 3 * σ / 4) :=
    Real.exp_le_exp.2 (by nlinarith [pow_pos hσ 3])
  calc Real.exp (σ ^ 3 / 12) / (2 * √Real.pi * σ ^ (3 / 2 : ℝ))
      ≤ Real.exp (σ ^ 3 / 12) / σ ^ (3 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hT (le_mul_of_one_le_left hT.le hpi)
    _ ≤ Real.exp (σ ^ 3 / 4 + 3 * σ / 4) / σ ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_right he hT.le
    _ = (σ ^ (3 / 2 : ℝ))⁻¹ * Real.exp (σ ^ 3 / 4 + 3 * σ / 4) := by rw [div_eq_inv_mul]

/-! ### Tails and the window -/

/-- The thermal weight cuts the integral off outside `[-a, b]`. -/
theorem setIntegral_compl_Icc_le {ρ : ℝ → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) {σ θ a b : ℝ} (hσ : 0 < σ)
    (hθ : 0 < θ) (hint0 : Integrable (fun x => Real.exp (σ * x) * ρ x))
    (hint1 : Integrable (fun x => Real.exp ((σ + θ) * x) * ρ x))
    (hint2 : Integrable (fun x => Real.exp ((σ / 2) * x) * ρ x)) :
    ∫ x in (Icc (-a) b)ᶜ, Real.exp (σ * x) * ρ x ≤
      Real.exp (-(θ * b)) * (∫ x, Real.exp ((σ + θ) * x) * ρ x) +
        Real.exp (-(σ * a / 2)) * ∫ x, Real.exp ((σ / 2) * x) * ρ x := by
  set g : ℝ → ℝ := fun x => Real.exp (-(θ * b)) * (Real.exp ((σ + θ) * x) * ρ x) +
    Real.exp (-(σ * a / 2)) * (Real.exp ((σ / 2) * x) * ρ x) with hg_def
  have hg : Integrable g := (hint1.const_mul _).add (hint2.const_mul _)
  have hg0 : ∀ x, 0 ≤ g x := fun x => add_nonneg
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hρ0 x)))
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hρ0 x)))
  have hpt : ∀ x ∈ (Icc (-a) b)ᶜ, Real.exp (σ * x) * ρ x ≤ g x := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    have hr := hρ0 x
    rcases hx with hx | hx
    · have h1 : Real.exp (σ * x) ≤ Real.exp (-(σ * a / 2)) * Real.exp ((σ / 2) * x) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      have h2 : Real.exp (σ * x) * ρ x ≤
          Real.exp (-(σ * a / 2)) * (Real.exp ((σ / 2) * x) * ρ x) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hr
      have h3 : 0 ≤ Real.exp (-(θ * b)) * (Real.exp ((σ + θ) * x) * ρ x) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hr)
      simp only [hg_def]; linarith
    · have h1 : Real.exp (σ * x) ≤ Real.exp (-(θ * b)) * Real.exp ((σ + θ) * x) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      have h2 : Real.exp (σ * x) * ρ x ≤ Real.exp (-(θ * b)) * (Real.exp ((σ + θ) * x) * ρ x) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hr
      have h3 : 0 ≤ Real.exp (-(σ * a / 2)) * (Real.exp ((σ / 2) * x) * ρ x) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hr)
      simp only [hg_def]; linarith
  calc ∫ x in (Icc (-a) b)ᶜ, Real.exp (σ * x) * ρ x ≤ ∫ x in (Icc (-a) b)ᶜ, g x :=
        setIntegral_mono_on hint0.integrableOn hg.integrableOn measurableSet_Icc.compl hpt
    _ ≤ ∫ x, g x := setIntegral_le_integral hg (ae_of_all _ hg0)
    _ = _ := by
        rw [hg_def, integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
          integral_const_mul]

theorem integral_indicator_exp_le {a b σ : ℝ} (hab : -a ≤ b) (hσ : 0 ≤ σ) :
    ∫ x, (Icc (-a) b).indicator (fun x => Real.exp (σ * x)) x ≤ (a + b) * Real.exp (σ * b) := by
  rw [integral_indicator measurableSet_Icc]
  calc ∫ x in Icc (-a) b, Real.exp (σ * x) ≤ ∫ _ in Icc (-a) b, Real.exp (σ * b) :=
        setIntegral_mono_on (by fun_prop : Continuous fun x => Real.exp (σ * x)).integrableOn_Icc
          continuous_const.integrableOn_Icc measurableSet_Icc
          fun x hx => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.2 hσ)
    _ = (a + b) * Real.exp (σ * b) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
        ring

/-- A fixed power of `u = log₂ r` is eventually below `r^δ`. -/
theorem polylog_window {K : ℝ} (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → K * (2 + Real.logb 2 r) ^ 2 + 3 ≤ (r : ℝ) ^ δ := by
  set ε := δ / 4 with hε_def
  have hε : 0 < ε := by positivity
  set Q := K * (2 + 2 / ε) ^ 2 + 3 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨⌈Q ^ (2 / δ)⌉₊ + 1, fun r hr => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := by omega
    exact_mod_cast this
  have hr0 : (0 : ℝ) < r := by linarith
  have hrQ : Q ^ (2 / δ) ≤ r := by
    have := Nat.le_ceil (Q ^ (2 / δ))
    have h2 : (⌈Q ^ (2 / δ)⌉₊ : ℝ) ≤ r := by exact_mod_cast (by omega : ⌈Q ^ (2 / δ)⌉₊ ≤ r)
    linarith
  -- `log₂ r ≤ (2/ε) r^ε`
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hrε : 1 ≤ (r : ℝ) ^ ε := Real.one_le_rpow hr1 hε.le
  have hlb : Real.logb 2 r ≤ 2 / ε * (r : ℝ) ^ ε := by
    rw [Real.logb]
    have h1 := Real.log_le_rpow_div hr0.le hε
    rw [div_le_iff₀ (by linarith)]
    calc Real.log r ≤ (r : ℝ) ^ ε / ε := h1
      _ = 2 / ε * (r : ℝ) ^ ε * (1 / 2) := by ring
      _ ≤ 2 / ε * (r : ℝ) ^ ε * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have hlb0 : 0 ≤ Real.logb 2 r := Real.logb_nonneg (by norm_num) hr1
  have hsum : 2 + Real.logb 2 r ≤ (2 + 2 / ε) * (r : ℝ) ^ ε := by nlinarith
  have hsq : (2 + Real.logb 2 r) ^ 2 ≤ (2 + 2 / ε) ^ 2 * (r : ℝ) ^ (δ / 2) := by
    have h1 : (2 + Real.logb 2 r) ^ 2 ≤ ((2 + 2 / ε) * (r : ℝ) ^ ε) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsum 2
    have h2 : ((r : ℝ) ^ ε) ^ 2 = (r : ℝ) ^ (δ / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, hε_def]; norm_num; ring_nf
    rw [mul_pow, h2] at h1
    exact h1
  have hrδ2 : 1 ≤ (r : ℝ) ^ (δ / 2) := Real.one_le_rpow hr1 (by positivity)
  have hQr : Q ≤ (r : ℝ) ^ (δ / 2) := by
    calc Q = (Q ^ (2 / δ)) ^ (δ / 2) := by
          rw [← Real.rpow_mul hQ0]; field_simp; simp
      _ ≤ (r : ℝ) ^ (δ / 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hQ0 _) hrQ (by positivity)
  have hsplit : (r : ℝ) ^ δ = (r : ℝ) ^ (δ / 2) * (r : ℝ) ^ (δ / 2) := by
    rw [← Real.rpow_add hr0]; ring_nf
  calc K * (2 + Real.logb 2 r) ^ 2 + 3 ≤ K * ((2 + 2 / ε) ^ 2 * (r : ℝ) ^ (δ / 2)) +
        3 * (r : ℝ) ^ (δ / 2) := add_le_add (mul_le_mul_of_nonneg_left hsq hK) (by linarith)
    _ = Q * (r : ℝ) ^ (δ / 2) := by rw [hQ]; ring
    _ ≤ (r : ℝ) ^ (δ / 2) * (r : ℝ) ^ (δ / 2) :=
        mul_le_mul_of_nonneg_right hQr (by positivity)
    _ = (r : ℝ) ^ δ := hsplit.symm

/-! ### The scale `t = (u/2)^{1/3}` -/

theorem scale_facts {u : ℝ} (hu : 1 ≤ u) :
    0 < (u / 2) ^ (1 / 3 : ℝ) ∧ ((u / 2) ^ (1 / 3 : ℝ)) ^ 3 = u / 2 ∧
      (2 / u) ^ (2 / 3 : ℝ) * ((u / 2) ^ (1 / 3 : ℝ)) ^ 2 = 1 ∧
      1 / 2 ≤ (u / 2) ^ (1 / 3 : ℝ) ∧ (u / 2) ^ (1 / 3 : ℝ) ≤ 2 + u := by
  have hu0 : 0 < u := by linarith
  have hu2 : 0 < u / 2 := by positivity
  set t := (u / 2) ^ (1 / 3 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hu2 _
  have ht3 : t ^ 3 = u / 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hu2.le]; norm_num
  have hc : (2 / u) ^ (2 / 3 : ℝ) * t ^ 2 = 1 := by
    have e : ((u / 2) ^ (1 / 3 : ℝ)) ^ 2 = (u / 2) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu2.le]; norm_num
    rw [ht, e, ← Real.mul_rpow (by positivity) hu2.le,
      show 2 / u * (u / 2) = (1 : ℝ) by field_simp, Real.one_rpow]
  refine ⟨ht0, ht3, hc, ?_, ?_⟩
  · by_contra h
    rw [not_le] at h
    have : t ^ 3 < (1 / 2) ^ 3 := pow_lt_pow_left₀ h ht0.le (by norm_num)
    rw [ht3] at this
    linarith
  · have h1 : t ≤ 1 + t ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (t - 1)) (le_of_lt (add_pos ht0 one_pos)), sq_nonneg t]
    linarith

theorem exp_neg_cube_le {r : ℕ} (hr : 2 ≤ r) :
    Real.exp (-((Real.logb 2 r / 2) ^ (1 / 3 : ℝ)) ^ 3) ≤ (r : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hr0 : (0 : ℝ) < r := by linarith
  have hu : 1 ≤ Real.logb 2 r := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hr0]
    simp only [Real.rpow_one]; exact_mod_cast hr
  obtain ⟨-, ht3, -⟩ := scale_facts hu
  rw [ht3, Real.rpow_def_of_pos hr0]
  apply Real.exp_le_exp.2
  have hlog : Real.log r = Real.logb 2 r * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  rw [hlog]
  have h2 : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-! ### Bounds at one temperature -/

/-- The constants of the comparison, in terms of `b₀`, `B' = 4B`, `B`. -/
def cE₁ (B' : ℝ) : ℝ := B' ^ 3 / 4 + 3 * B' / 4

def cE₂ (B' : ℝ) : ℝ := B' ^ 3 + 3 * B' / 4 + 1

theorem mgfB_le_poly {b₀ B' σ t w : ℝ} (hb₀ : 0 < b₀) (hσ : 0 < σ) (hσB : σ ≤ B')
    (hσt : b₀ ≤ σ * t ^ 2) (ht0 : 0 ≤ t) (htw : t ≤ w) (hw : 1 ≤ w) :
    mgfB σ ≤ (1 + 1 / b₀ ^ 2) * Real.exp (cE₁ B') * w ^ 4 := by
  have h1 := mgfB_le hσ
  have hexp : Real.exp (σ ^ 3 / 4 + 3 * σ / 4) ≤ Real.exp (cE₁ B') := by
    apply Real.exp_le_exp.2
    unfold cE₁
    have : σ ^ 3 ≤ B' ^ 3 := pow_le_pow_left₀ hσ.le hσB 3
    linarith
  have hinv : (σ ^ 2)⁻¹ ≤ t ^ 4 / b₀ ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : b₀ ^ 2 ≤ (σ * t ^ 2) ^ 2 := pow_le_pow_left₀ hb₀.le hσt 2
    nlinarith
  have ht4 : t ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ ht0 htw 4
  have hw4 : 1 ≤ w ^ 4 := one_le_pow₀ hw
  have hpoly : 1 + (σ ^ 2)⁻¹ ≤ (1 + 1 / b₀ ^ 2) * w ^ 4 := by
    have : t ^ 4 / b₀ ^ 2 ≤ w ^ 4 / b₀ ^ 2 := div_le_div_of_nonneg_right ht4 (by positivity)
    have e : (1 + 1 / b₀ ^ 2) * w ^ 4 = w ^ 4 + w ^ 4 / b₀ ^ 2 := by ring
    rw [e]; linarith
  calc mgfB σ ≤ (1 + (σ ^ 2)⁻¹) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4) := h1
    _ ≤ ((1 + 1 / b₀ ^ 2) * w ^ 4) * Real.exp (cE₁ B') :=
        mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)
    _ = (1 + 1 / b₀ ^ 2) * Real.exp (cE₁ B') * w ^ 4 := by ring

theorem right_tail_le {B' σ t : ℝ} (hσ : 0 < σ) (hσB : σ ≤ B') (ht : 1 / 2 ≤ t) :
    Real.exp (-(t * (3 * t ^ 2))) * mgfB (σ + t) ≤
      5 * Real.exp (cE₂ B') * Real.exp (-(t ^ 3)) := by
  have ht0 : 0 < t := by linarith
  have hst : 0 < σ + t := by linarith
  have h1 := mgfB_le hst
  have hinv : ((σ + t) ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht 2
    nlinarith [mul_pos hσ ht0, sq_nonneg σ]
  have hcube : (σ + t) ^ 3 ≤ 4 * (σ ^ 3 + t ^ 3) := by
    nlinarith [mul_nonneg hst.le (sq_nonneg (σ - t))]
  have hB3 : σ ^ 3 ≤ B' ^ 3 := pow_le_pow_left₀ hσ.le hσB 3
  have hcub2 : t ^ 3 - 3 * t / 4 + 1 ≥ 0 := by
    nlinarith [mul_nonneg ht0.le (sq_nonneg (t - 1 / 2)), sq_nonneg (t - 1 / 2)]
  have hexp : -(t * (3 * t ^ 2)) + ((σ + t) ^ 3 / 4 + 3 * (σ + t) / 4) ≤ cE₂ B' + -(t ^ 3) := by
    unfold cE₂
    nlinarith
  calc Real.exp (-(t * (3 * t ^ 2))) * mgfB (σ + t)
      ≤ Real.exp (-(t * (3 * t ^ 2))) *
          ((1 + ((σ + t) ^ 2)⁻¹) * Real.exp ((σ + t) ^ 3 / 4 + 3 * (σ + t) / 4)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (1 + ((σ + t) ^ 2)⁻¹) *
          Real.exp (-(t * (3 * t ^ 2)) + ((σ + t) ^ 3 / 4 + 3 * (σ + t) / 4)) := by
        rw [Real.exp_add (-(t * (3 * t ^ 2)))]; ring
    _ ≤ 5 * Real.exp (cE₂ B' + -(t ^ 3)) :=
        mul_le_mul (by linarith) (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (by norm_num)
    _ = 5 * Real.exp (cE₂ B') * Real.exp (-(t ^ 3)) := by rw [Real.exp_add]; ring

theorem left_tail_le {b₀ B' σ t w : ℝ} (hb₀ : 0 < b₀) (hσ : 0 < σ) (hσB : σ ≤ B')
    (hσt : b₀ ≤ σ * t ^ 2) (ht0 : 0 ≤ t) (htw : t ≤ w) (hw : 1 ≤ w) :
    Real.exp (-(σ * (2 / b₀ * t ^ 5) / 2)) * mgfB (σ / 2) ≤
      (1 + 4 / b₀ ^ 2) * Real.exp (cE₁ B') * w ^ 4 * Real.exp (-(t ^ 3)) := by
  have hσ2 : 0 < σ / 2 := by linarith
  have h1 := mgfB_le hσ2
  have hexp : Real.exp ((σ / 2) ^ 3 / 4 + 3 * (σ / 2) / 4) ≤ Real.exp (cE₁ B') := by
    apply Real.exp_le_exp.2
    unfold cE₁
    have : (σ / 2) ^ 3 ≤ B' ^ 3 := pow_le_pow_left₀ hσ2.le (by linarith) 3
    linarith
  have hinv : ((σ / 2) ^ 2)⁻¹ ≤ 4 * t ^ 4 / b₀ ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : b₀ ^ 2 ≤ (σ * t ^ 2) ^ 2 := pow_le_pow_left₀ hb₀.le hσt 2
    nlinarith
  have ht4 : t ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ ht0 htw 4
  have hw4 : 1 ≤ w ^ 4 := one_le_pow₀ hw
  have hpoly : 1 + ((σ / 2) ^ 2)⁻¹ ≤ (1 + 4 / b₀ ^ 2) * w ^ 4 := by
    have : 4 * t ^ 4 / b₀ ^ 2 ≤ 4 * w ^ 4 / b₀ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have e : (1 + 4 / b₀ ^ 2) * w ^ 4 = w ^ 4 + 4 * w ^ 4 / b₀ ^ 2 := by ring
    rw [e]; linarith
  have hcut : Real.exp (-(σ * (2 / b₀ * t ^ 5) / 2)) ≤ Real.exp (-(t ^ 3)) := by
    apply Real.exp_le_exp.2
    have : σ * (2 / b₀ * t ^ 5) / 2 = (σ * t ^ 2) * t ^ 3 / b₀ := by field_simp
    rw [this, neg_le_neg_iff, le_div_iff₀ hb₀]
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
    nlinarith
  calc Real.exp (-(σ * (2 / b₀ * t ^ 5) / 2)) * mgfB (σ / 2)
      ≤ Real.exp (-(t ^ 3)) * (((1 + 4 / b₀ ^ 2) * w ^ 4) * Real.exp (cE₁ B')) := by
        apply mul_le_mul hcut _ (by unfold mgfB; positivity) (Real.exp_pos _).le
        exact h1.trans (mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity))
    _ = (1 + 4 / b₀ ^ 2) * Real.exp (cE₁ B') * w ^ 4 * Real.exp (-(t ^ 3)) := by ring

/-- The tail of one positive density with the uniform one-point bound `∫ e^{sx} ρ ≤ M(s)`. -/
theorem one_kernel_tail {ρ : ℝ → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρint : ∀ s : ℝ, 0 < s → Integrable (fun x => Real.exp (s * x) * ρ x))
    (hρM : ∀ s : ℝ, 0 < s → ∫ x, Real.exp (s * x) * ρ x ≤ mgfB s)
    {b₀ B' σ t w : ℝ} (hb₀ : 0 < b₀) (hσ : 0 < σ) (hσB : σ ≤ B')
    (hσt : b₀ ≤ σ * t ^ 2) (ht : 1 / 2 ≤ t) (htw : t ≤ w) (hw : 1 ≤ w) :
    ∫ x in (Icc (-(2 / b₀ * t ^ 5)) (3 * t ^ 2))ᶜ, Real.exp (σ * x) * ρ x ≤
      (5 * Real.exp (cE₂ B') + (1 + 4 / b₀ ^ 2) * Real.exp (cE₁ B')) * w ^ 4 *
        Real.exp (-(t ^ 3)) := by
  have ht0 : 0 < t := by linarith
  have h := setIntegral_compl_Icc_le hρ0 hσ ht0 (hρint σ hσ) (hρint (σ + t) (by linarith))
    (hρint (σ / 2) (by linarith)) (a := 2 / b₀ * t ^ 5) (b := 3 * t ^ 2)
  have hR := right_tail_le hσ hσB ht
  have hL := left_tail_le hb₀ hσ hσB hσt ht0.le htw hw
  have hM1 := hρM (σ + t) (by linarith)
  have hM2 := hρM (σ / 2) (by linarith)
  have hw4 : 1 ≤ w ^ 4 := one_le_pow₀ hw
  have hE : 0 ≤ Real.exp (-(t ^ 3)) := (Real.exp_pos _).le
  refine h.trans ?_
  calc Real.exp (-(t * (3 * t ^ 2))) * (∫ x, Real.exp ((σ + t) * x) * ρ x) +
        Real.exp (-(σ * (2 / b₀ * t ^ 5) / 2)) * ∫ x, Real.exp ((σ / 2) * x) * ρ x
      ≤ Real.exp (-(t * (3 * t ^ 2))) * mgfB (σ + t) +
          Real.exp (-(σ * (2 / b₀ * t ^ 5) / 2)) * mgfB (σ / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hM1 (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left hM2 (Real.exp_pos _).le)
    _ ≤ 5 * Real.exp (cE₂ B') * Real.exp (-(t ^ 3)) +
          (1 + 4 / b₀ ^ 2) * Real.exp (cE₁ B') * w ^ 4 * Real.exp (-(t ^ 3)) := add_le_add hR hL
    _ ≤ _ := by
        have : 5 * Real.exp (cE₂ B') * Real.exp (-(t ^ 3)) ≤
            5 * Real.exp (cE₂ B') * w ^ 4 * Real.exp (-(t ^ 3)) := by
          apply mul_le_mul_of_nonneg_right _ hE
          exact le_mul_of_one_le_right (by positivity) hw4
        nlinarith

/-! ### One correlation integral: `\widehat K_r` versus `K_Ai` -/

theorem sqrt_le_sqrt_of_le {a b : ℝ} (h : a ≤ b) : √a ≤ √b := Real.sqrt_le_sqrt h

set_option maxHeartbeats 4000000 in
/-- **Kernel replacement in one correlation integral.** For at most `n` points with
temperatures `τ_i` whose real parts lie in `[b₀ c_r, B c_r]`, `c_r = (2/u_r)^{2/3}`,
`u_r = log₂ r`, the edge-rescaled GUE correlation integral equals the Airy one up to
`A (2 + u_r)^p r^{-2/3}`, for `r ≥ r₀`. The constants depend on `n, b₀, B` and the exponents of
`Literature.OlverUniformEdge` only. -/
theorem corr_edge_sub_airy_le (hO : Literature.OlverUniformEdge) (n : ℕ) {b₀ B : ℝ}
    (hb₀ : 0 < b₀) (hB : 0 ≤ B) :
    ∃ r₀ : ℕ, ∃ A : ℝ, ∃ p : ℕ, ∀ r : ℕ, r₀ ≤ r → 2 ≤ r →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ n → ∀ τ : ι → ℂ,
        (∀ i, b₀ * (2 / Real.logb 2 r) ^ (2 / 3 : ℝ) ≤ (τ i).re ∧
          (τ i).re ≤ B * (2 / Real.logb 2 r) ^ (2 / 3 : ℝ)) →
        ‖corrIntegralC (edgeKernel r) τ - corrIntegralC Airy.airyKernel τ‖ ≤
          A * (2 + Real.logb 2 r) ^ p * (r : ℝ) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨δ, hδ, D, hD, kk, hker⟩ := olver_edgeKernel hO
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = 3 + 2 / b₀ := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  obtain ⟨r₀, hr₀⟩ := polylog_window hK'0 hδ
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = 4 * B := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ℝ, D₁ = (1 + 1 / b₀ ^ 2) * Real.exp (cE₁ B') := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D₂ : ℝ, D₂ = (3 + 2 / b₀) * Real.exp (3 * B) := ⟨_, rfl⟩
  obtain ⟨D₃, hD₃⟩ : ∃ D₃ : ℝ,
    D₃ = 5 * Real.exp (cE₂ B') + (1 + 4 / b₀ ^ 2) * Real.exp (cE₁ B') := ⟨_, rfl⟩
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℝ, Lc = 2 * D₁ + D₂ + 1 := ⟨_, rfl⟩
  have hD₁0 : 0 ≤ D₁ := by rw [hD₁]; positivity
  have hD₂0 : 0 ≤ D₂ := by rw [hD₂]; positivity
  have hD₃0 : 0 ≤ D₃ := by rw [hD₃]; positivity
  have hLc1 : 1 ≤ Lc := by rw [hLc]; linarith
  refine ⟨r₀, (n.factorial : ℝ) * n * (D * (4 + K') ^ kk + 8 * D₃) * Lc ^ n, 2 * kk + 4 + 5 * n,
    fun r hr hr2 ι _ _ hn τ hτ => ?_⟩
  -- the scale
  have hr0 : 0 < r := by omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hu : 1 ≤ Real.logb 2 r := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hrR]
    simp only [Real.rpow_one]; exact_mod_cast hr2
  obtain ⟨ht0, ht3, hc, ht12, htw⟩ := scale_facts hu
  have hexpt := exp_neg_cube_le hr2
  have hwin := hr₀ r hr
  obtain ⟨u, hu_def⟩ : ∃ u, u = Real.logb 2 r := ⟨_, rfl⟩
  rw [← hu_def] at hu ht0 ht3 hc ht12 htw hexpt hwin hτ ⊢
  obtain ⟨t, ht_def⟩ : ∃ t, t = (u / 2) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  rw [← ht_def] at ht0 ht3 hc ht12 htw hexpt
  obtain ⟨c, hc_def⟩ : ∃ c, c = (2 / u) ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  rw [← hc_def] at hc hτ
  obtain ⟨w, hw_def⟩ : ∃ w, w = 2 + u := ⟨_, rfl⟩
  rw [← hw_def] at htw hwin ⊢
  have hw1 : 1 ≤ w := by rw [hw_def]; linarith
  have hw0 : 0 ≤ w := by linarith
  have hc0 : 0 < c := by
    rw [hc_def]; exact Real.rpow_pos_of_pos (by positivity) _
  have ht2 : 1 / 4 ≤ t ^ 2 := by nlinarith
  have hc4 : c ≤ 4 := by nlinarith
  -- window
  obtain ⟨Sp, hSp⟩ : ∃ Sp : ℝ, Sp = 3 * t ^ 2 := ⟨_, rfl⟩
  obtain ⟨Sm, hSm⟩ : ∃ Sm : ℝ, Sm = 2 / b₀ * t ^ 5 := ⟨_, rfl⟩
  obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = K' * w ^ 2 := ⟨_, rfl⟩
  rw [← hS_def] at hwin
  have ht2w : t ^ 2 ≤ w := by
    have : t ^ 2 ≤ 1 + t ^ 3 := by
      nlinarith [sq_nonneg (t - 1), mul_nonneg ht0.le (sq_nonneg (t - 1))]
    rw [hw_def]; linarith
  have ht5w : t ^ 5 ≤ w ^ 2 := by
    have e : t ^ 5 = t ^ 3 * t ^ 2 := by ring
    rw [e, ht3]
    have : u / 2 ≤ w := by rw [hw_def]; linarith
    calc u / 2 * t ^ 2 ≤ w * t ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg t)
      _ ≤ w * w := mul_le_mul_of_nonneg_left ht2w hw0
      _ = w ^ 2 := by ring
  have hS0 : 0 ≤ S := by rw [hS_def]; positivity
  have hb₀w : 0 ≤ 2 / b₀ * w ^ 2 := by positivity
  have hSpS : Sp ≤ S := by
    have hww : w ≤ w ^ 2 := by nlinarith
    have h1 : Sp ≤ 3 * w ^ 2 := by rw [hSp]; linarith
    have h2 : S = 3 * w ^ 2 + 2 / b₀ * w ^ 2 := by rw [hS_def, hK']; ring
    linarith
  have hSmS : Sm ≤ S := by
    have h1 : Sm ≤ 2 / b₀ * w ^ 2 := by
      rw [hSm]; exact mul_le_mul_of_nonneg_left ht5w (by positivity)
    have h2 : S = 3 * w ^ 2 + 2 / b₀ * w ^ 2 := by rw [hS_def, hK']; ring
    nlinarith [sq_nonneg w]
  have hSp0 : 0 ≤ Sp := by rw [hSp]; positivity
  have hSm0 : 0 ≤ Sm := by rw [hSm]; positivity
  -- the kernel difference on the window
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = D * (4 + S) ^ kk * (r : ℝ) ^ (-(2 / 3 : ℝ)) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε_def]; positivity
  have hdiff : ∀ x ∈ Icc (-Sm) Sp, ∀ y ∈ Icc (-Sm) Sp,
      |edgeKernel r x y - Airy.airyKernel x y| ≤ ε := by
    intro x hx y hy
    rw [airyKernel_eq_hermite, hε_def]
    exact hker r hr0 S hS0 hwin x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- the common envelope
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ → ℝ, m = fun x =>
    edgeKernel r x x + Airy.airyKernel x x + (Icc (-Sm) Sp).indicator (fun _ => 1) x := ⟨_, rfl⟩
  have hind0 : ∀ x, 0 ≤ (Icc (-Sm) Sp).indicator (fun _ => (1 : ℝ)) x :=
    fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hmx : ∀ x, m x =
      edgeKernel r x x + Airy.airyKernel x x + (Icc (-Sm) Sp).indicator (fun _ => 1) x :=
    fun x => by rw [hm_def]
  have hm0 : ∀ x, 0 ≤ m x := fun x => by
    rw [hmx]
    exact add_nonneg (add_nonneg (edgeKernel_diag_nonneg r x)
      (AiryBounds.airyKernel_diag_nonneg x)) (hind0 x)
  have hρm : ∀ x, edgeKernel r x x ≤ m x := fun x => by
    rw [hmx]; linarith [AiryBounds.airyKernel_diag_nonneg x, hind0 x]
  have hAm : ∀ x, Airy.airyKernel x x ≤ m x := fun x => by
    rw [hmx]; linarith [edgeKernel_diag_nonneg r x, hind0 x]
  have hK₁ : ∀ x y, |edgeKernel r x y| ≤ √(m x) * √(m y) := fun x y =>
    (abs_edgeKernel_le r x y).trans (mul_le_mul (Real.sqrt_le_sqrt (hρm x))
      (Real.sqrt_le_sqrt (hρm y)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hK₂ : ∀ x y, |Airy.airyKernel x y| ≤ √(m x) * √(m y) := fun x y =>
    (abs_airyKernel_le_sqrt x y).trans (mul_le_mul (Real.sqrt_le_sqrt (hAm x))
      (Real.sqrt_le_sqrt (hAm y)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hIm : ∀ x ∈ Icc (-Sm) Sp, 1 ≤ m x := fun x hx => by
    rw [hmx, Set.indicator_of_mem hx]
    linarith [edgeKernel_diag_nonneg r x, AiryBounds.airyKernel_diag_nonneg x]
  -- per temperature
  have hσfacts : ∀ i, 0 < (τ i).re ∧ (τ i).re ≤ B' ∧ b₀ ≤ (τ i).re * t ^ 2 ∧
      (τ i).re * t ^ 2 ≤ B := by
    intro i
    obtain ⟨h1, h2⟩ := hτ i
    refine ⟨lt_of_lt_of_le (mul_pos hb₀ hc0) h1, ?_, ?_, ?_⟩
    · rw [hB']; nlinarith
    · have := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
      calc b₀ = b₀ * (c * t ^ 2) := by rw [hc, mul_one]
        _ = b₀ * c * t ^ 2 := by ring
        _ ≤ _ := this
    · have := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
      calc (τ i).re * t ^ 2 ≤ B * c * t ^ 2 := this
        _ = B * (c * t ^ 2) := by ring
        _ = B := by rw [hc, mul_one]
  have hsplit : ∀ σ : ℝ, (fun x => Real.exp (σ * x) * m x) = fun x =>
      Real.exp (σ * x) * edgeKernel r x x + Real.exp (σ * x) * Airy.airyKernel x x +
        (Icc (-Sm) Sp).indicator (fun x => Real.exp (σ * x)) x := by
    intro σ
    funext x
    rw [hmx]
    simp only [Set.indicator_apply]
    split_ifs <;> ring
  have hindint : ∀ σ : ℝ,
      Integrable (fun x => (Icc (-Sm) Sp).indicator (fun x => Real.exp (σ * x)) x) :=
    fun σ => ((by fun_prop : Continuous fun x => Real.exp (σ * x)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have hint : ∀ i, Integrable (fun x => Real.exp ((τ i).re * x) * m x) := by
    intro i
    rw [hsplit]
    exact ((integrable_exp_mul_edgeKernel_diag hr0 _).add
      (AiryBounds.integrable_exp_mul_airyKernel_diag (hσfacts i).1)).add (hindint _)
  obtain ⟨Λ, hΛ_def⟩ : ∃ Λ : ℝ, Λ = Lc * w ^ 5 := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛ_def]; exact one_le_mul_of_one_le_of_one_le hLc1 (one_le_pow₀ hw1)
  have hΛ : ∀ i, ∫ x, Real.exp ((τ i).re * x) * m x ≤ Λ := by
    intro i
    obtain ⟨hσ0, hσB, hσt, hσt'⟩ := hσfacts i
    have hI1 : Integrable (fun x => Real.exp ((τ i).re * x) * edgeKernel r x x +
        Real.exp ((τ i).re * x) * Airy.airyKernel x x) :=
      (integrable_exp_mul_edgeKernel_diag hr0 _).add
        (AiryBounds.integrable_exp_mul_airyKernel_diag hσ0)
    rw [hsplit, integral_add hI1 (hindint _),
      integral_add (integrable_exp_mul_edgeKernel_diag hr0 _)
      (AiryBounds.integrable_exp_mul_airyKernel_diag hσ0)]
    have h1 := (integral_exp_mul_edgeKernel_diag_le hr0 hσ0).trans
      (mgfB_le_poly hb₀ hσ0 hσB hσt ht0.le htw hw1)
    have h2 := (integral_exp_mul_airyKernel_diag_le hσ0).trans
      (mgfB_le_poly hb₀ hσ0 hσB hσt ht0.le htw hw1)
    rw [← hD₁] at h1 h2
    have h3 : ∫ x, (Icc (-Sm) Sp).indicator (fun x => Real.exp ((τ i).re * x)) x ≤ (Sm + Sp) *
        Real.exp ((τ i).re * Sp) := integral_indicator_exp_le (by linarith) hσ0.le
    have h4 : (Sm + Sp) * Real.exp ((τ i).re * Sp) ≤ D₂ * w ^ 5 := by
      have he : Real.exp ((τ i).re * Sp) ≤ Real.exp (3 * B) := by
        apply Real.exp_le_exp.2; rw [hSp]; nlinarith
      have hw5 : w ^ 2 ≤ w ^ 5 := pow_le_pow_right₀ hw1 (by norm_num)
      have ht5 : t ^ 5 ≤ w ^ 5 := pow_le_pow_left₀ ht0.le htw 5
      have ht2' : t ^ 2 ≤ w ^ 5 := (pow_le_pow_left₀ ht0.le htw 2).trans hw5
      have hsum : Sm + Sp ≤ (3 + 2 / b₀) * w ^ 5 := by
        rw [hSm, hSp]
        have : 2 / b₀ * t ^ 5 ≤ 2 / b₀ * w ^ 5 := mul_le_mul_of_nonneg_left ht5 (by positivity)
        nlinarith
      calc (Sm + Sp) * Real.exp ((τ i).re * Sp) ≤ ((3 + 2 / b₀) * w ^ 5) * Real.exp (3 * B) :=
            mul_le_mul hsum he (Real.exp_pos _).le (by positivity)
        _ = D₂ * w ^ 5 := by rw [hD₂]; ring
    have hw45 : w ^ 4 ≤ w ^ 5 := pow_le_pow_right₀ hw1 (by norm_num)
    have h5 : D₁ * w ^ 4 ≤ D₁ * w ^ 5 := mul_le_mul_of_nonneg_left hw45 hD₁0
    have h6 : Λ = (2 * D₁ + D₂ + 1) * w ^ 5 := by rw [hΛ_def, hLc]
    have h7 : 0 ≤ w ^ 5 := by positivity
    rw [h6]
    nlinarith
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = 2 * D₃ * w ^ 4 * (r : ℝ) ^ (-(2 / 3 : ℝ)) := ⟨_, rfl⟩
  have hT : ∀ i, ∫ x in (Icc (-Sm) Sp)ᶜ, Real.exp ((τ i).re * x) * m x ≤ T := by
    intro i
    obtain ⟨hσ0, hσB, hσt, hσt'⟩ := hσfacts i
    have hcongr : ∫ x in (Icc (-Sm) Sp)ᶜ, Real.exp ((τ i).re * x) * m x =
        ∫ x in (Icc (-Sm) Sp)ᶜ, (Real.exp ((τ i).re * x) * edgeKernel r x x +
          Real.exp ((τ i).re * x) * Airy.airyKernel x x) := by
      refine setIntegral_congr_fun measurableSet_Icc.compl fun x hx => ?_
      rw [hmx, Set.indicator_of_notMem (show x ∉ Icc (-Sm) Sp from hx)]
      ring
    rw [hcongr, integral_add (integrable_exp_mul_edgeKernel_diag hr0 _).integrableOn
      (AiryBounds.integrable_exp_mul_airyKernel_diag hσ0).integrableOn]
    have hA := one_kernel_tail (ρ := fun x => edgeKernel r x x) (edgeKernel_diag_nonneg r)
      (fun s _ => integrable_exp_mul_edgeKernel_diag hr0 s)
      (fun s hs => integral_exp_mul_edgeKernel_diag_le hr0 hs) hb₀ hσ0 hσB hσt ht12 htw hw1
    have hB2 := one_kernel_tail (ρ := fun x => Airy.airyKernel x x)
      AiryBounds.airyKernel_diag_nonneg
      (fun s hs => AiryBounds.integrable_exp_mul_airyKernel_diag hs)
      (fun s hs => integral_exp_mul_airyKernel_diag_le hs) hb₀ hσ0 hσB hσt ht12 htw hw1
    rw [← hD₃, ← hSm, ← hSp] at hA hB2
    have hw40 : 0 ≤ D₃ * w ^ 4 := by positivity
    calc _ ≤ D₃ * w ^ 4 * Real.exp (-(t ^ 3)) + D₃ * w ^ 4 * Real.exp (-(t ^ 3)) :=
          add_le_add hA hB2
      _ ≤ D₃ * w ^ 4 * (r : ℝ) ^ (-(2 / 3 : ℝ)) + D₃ * w ^ 4 * (r : ℝ) ^ (-(2 / 3 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hexpt hw40) (mul_le_mul_of_nonneg_left hexpt hw40)
      _ = T := by rw [hT_def]; ring
  -- the comparison
  have hmain := norm_corrIntegralC_sub_le (continuous_edgeKernel r).measurable
    measurable_airyKernel m hm0 hK₁ hK₂ measurableSet_Icc hIm hε0 hdiff τ hint hΛ hΛ1 hT
  refine hmain.trans ?_
  -- bookkeeping
  have hrp : 0 ≤ (r : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
  have hkn : (((Fintype.card ι).factorial : ℝ) * (Fintype.card ι)) ≤ (n.factorial : ℝ) * n := by
    have h1 : ((Fintype.card ι).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.factorial_le hn
    have h2 : ((Fintype.card ι : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hΛk : Λ ^ Fintype.card ι ≤ Lc ^ n * w ^ (5 * n) := by
    calc Λ ^ Fintype.card ι ≤ Λ ^ n := pow_le_pow_right₀ hΛ1 hn
      _ = Lc ^ n * w ^ (5 * n) := by rw [hΛ_def, mul_pow, pow_mul]
  have h4S : (4 + S) ^ kk ≤ (4 + K') ^ kk * w ^ (2 * kk) := by
    rw [pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by linarith)
    rw [hS_def]
    have : 1 ≤ w ^ 2 := one_le_pow₀ hw1
    nlinarith
  have hε4T : ε + 4 * T ≤ (D * (4 + K') ^ kk + 8 * D₃) * w ^ (2 * kk + 4) *
      (r : ℝ) ^ (-(2 / 3 : ℝ)) := by
    have hw1' : w ^ (2 * kk) ≤ w ^ (2 * kk + 4) := pow_le_pow_right₀ hw1 (by omega)
    have hw2' : w ^ 4 ≤ w ^ (2 * kk + 4) := pow_le_pow_right₀ hw1 (by omega)
    have e1 : ε ≤ D * (4 + K') ^ kk * w ^ (2 * kk + 4) * (r : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [hε_def]
      apply mul_le_mul_of_nonneg_right _ hrp
      calc D * (4 + S) ^ kk ≤ D * ((4 + K') ^ kk * w ^ (2 * kk)) :=
            mul_le_mul_of_nonneg_left h4S hD
        _ ≤ D * ((4 + K') ^ kk * w ^ (2 * kk + 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw1' (by positivity)) hD
        _ = D * (4 + K') ^ kk * w ^ (2 * kk + 4) := by ring
    have e2 : 4 * T ≤ 8 * D₃ * w ^ (2 * kk + 4) * (r : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [hT_def]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2' hD₃0) hrp
      nlinarith
    calc ε + 4 * T ≤ D * (4 + K') ^ kk * w ^ (2 * kk + 4) * (r : ℝ) ^ (-(2 / 3 : ℝ)) +
          8 * D₃ * w ^ (2 * kk + 4) * (r : ℝ) ^ (-(2 / 3 : ℝ)) := add_le_add e1 e2
      _ = _ := by ring
  have hε4T0 : 0 ≤ ε + 4 * T := by
    have : 0 ≤ T := by rw [hT_def]; positivity
    linarith
  have hΛk0 : 0 ≤ Λ ^ Fintype.card ι := by positivity
  calc ((Fintype.card ι).factorial : ℝ) * (Fintype.card ι) * (ε + 4 * T) * Λ ^ Fintype.card ι
      ≤ ((n.factorial : ℝ) * n) * ((D * (4 + K') ^ kk + 8 * D₃) * w ^ (2 * kk + 4) *
          (r : ℝ) ^ (-(2 / 3 : ℝ))) * (Lc ^ n * w ^ (5 * n)) := by
        apply mul_le_mul _ hΛk hΛk0 (by positivity)
        exact mul_le_mul hkn hε4T hε4T0 (by positivity)
    _ = (n.factorial : ℝ) * n * (D * (4 + K') ^ kk + 8 * D₃) * Lc ^ n *
          w ^ (2 * kk + 4 + 5 * n) * (r : ℝ) ^ (-(2 / 3 : ℝ)) := by ring

end MellinAveraging.ThermalMoments

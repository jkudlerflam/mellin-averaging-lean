import MellinAveraging.Airy.Laplace

/-!
# The Airy function on the positive axis

For the `Ai` of `MellinAveraging/Airy/Function.lean`:

* `abs_Ai'_le_exp`: for every `c > 0`, `|Ai' x| ≤ e^{c³/3 − c x} (√(π c) + 1/c) / (2π)`
  (contour bound on `Re t = c`);
* `abs_Ai_le_right`, `abs_Ai'_le_right`: for `x ≥ 0`,
  `|Ai x| ≤ (e^{1/3}/(2√π)) e^{−(2/3) x^{3/2}}` and
  `|Ai' x| ≤ (e^{1/3}(√π + 1)/(2π)) (1 + √x) e^{−(2/3) x^{3/2}}`;
* `Ai_pos`, `Ai'_neg`, `strictAntiOn_Ai`: `Ai > 0`, `Ai' < 0` on `[0, ∞)`, so `Ai` is strictly
  decreasing there.

Positivity: `E = Ai · Ai'` has `E' = Ai'² + x Ai² ≥ 0` on `[0, ∞)` and `E → 0` at `+∞`, so
`E ≤ 0` there; a zero of `E` at `x₁ ≥ 0` forces `E ≡ 0`, hence `Ai ≡ 0`, on `[x₁, ∞)`. Both this
and `Ai < 0` on `[x₁, ∞)` contradict the Laplace transform `∫ e^{q x} Ai x dx = e^{q³/3}`
(`q = x₁ + 2`), because the left half-line contributes at most `e^{1/3 + (q−1) x₁}/√π`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace MellinAveraging.AiryBounds

open MellinAveraging.Airy

/-! ### Contour bound for `Ai'` -/

/-- `∫ |s| e^{−c s²} ds = 1/c`. -/
lemma integral_abs_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ s : ℝ, |s| * Real.exp (-c * s ^ 2) = 1 / c := by
  have h1 : ∫ r in Ioi (0:ℝ), r * Real.exp (-c * r ^ 2) = (2 * c)⁻¹ := by
    have h := integral_mul_cexp_neg_mul_sq (b := (c : ℂ)) (by simpa using hc)
    have e : ∀ r : ℝ, (r : ℂ) * cexp (-(c : ℂ) * (r : ℂ) ^ 2) =
        ((r * Real.exp (-c * r ^ 2) : ℝ) : ℂ) := by
      intro r; push_cast; ring_nf
    simp_rw [e] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have h2 := integral_comp_abs (f := fun r => r * Real.exp (-c * r ^ 2))
  simp only [sq_abs] at h2
  rw [h2, h1]
  field_simp

lemma integrable_abs_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun s : ℝ => |s| * Real.exp (-c * s ^ 2)) := by
  refine (integrable_mul_exp_neg_mul_sq hc).abs.congr (Eventually.of_forall fun s => ?_)
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)]

/-- For every `c > 0`: `|Ai' x| ≤ e^{c³/3 − c x} (√(π c) + 1/c) / (2π)`. -/
theorem abs_Ai'_le_exp {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |Ai' x| ≤ Real.exp (c ^ 3 / 3 - c * x) * (√(π * c) + 1 / c) / (2 * π) := by
  have h1 : |Ai' x| = ‖(2 * π : ℂ)⁻¹ * ∫ s : ℝ, (-((c : ℂ) + s * I)) ^ 1 * kern c x s‖ := by
    rw [← Ai'_eq_integral hc, Complex.norm_real, Real.norm_eq_abs]
  set G : ℝ → ℝ := fun s => Real.exp (c ^ 3 / 3 - c * x) *
    (c * Real.exp (-c * s ^ 2) + |s| * Real.exp (-c * s ^ 2)) with hG_def
  have hGint : Integrable G :=
    (((integrable_exp_neg_mul_sq hc).const_mul c).add
      (integrable_abs_mul_exp_neg_mul_sq hc)).const_mul _
  have hG : ∫ s, G s = Real.exp (c ^ 3 / 3 - c * x) * (c * √(π / c) + 1 / c) := by
    simp only [G]
    rw [integral_const_mul, integral_add ((integrable_exp_neg_mul_sq hc).const_mul c)
      (integrable_abs_mul_exp_neg_mul_sq hc), integral_const_mul, integral_gaussian,
      integral_abs_mul_exp_neg_mul_sq hc]
  have h2 : ‖∫ s : ℝ, (-((c : ℂ) + s * I)) ^ 1 * kern c x s‖ ≤ ∫ s, G s := by
    refine norm_integral_le_of_norm_le hGint (Eventually.of_forall fun s => ?_)
    rw [norm_mul, pow_one, norm_neg, norm_kern]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, G]
    have hn : ‖(c : ℂ) + s * I‖ ≤ c + |s| := by
      have := norm_ctr_le c s
      rwa [abs_of_pos hc] at this
    have e : Real.exp (c ^ 3 / 3 - c * s ^ 2 - x * c) =
        Real.exp (c ^ 3 / 3 - c * x) * Real.exp (-c * s ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    calc ‖(c : ℂ) + s * I‖ * (Real.exp (c ^ 3 / 3 - c * x) * Real.exp (-c * s ^ 2))
        ≤ (c + |s|) * (Real.exp (c ^ 3 / 3 - c * x) * Real.exp (-c * s ^ 2)) := by gcongr
      _ = _ := by ring
  rw [h1, norm_mul, norm_two_pi_inv]
  calc (2 * π)⁻¹ * ‖∫ s : ℝ, (-((c : ℂ) + s * I)) ^ 1 * kern c x s‖
      ≤ (2 * π)⁻¹ * (Real.exp (c ^ 3 / 3 - c * x) * (c * √(π / c) + 1 / c)) := by
        rw [← hG]; gcongr
    _ = _ := by
        have hcs : c * √(π / c) = √(π * c) := by
          rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
          have hc' : 0 < √c := Real.sqrt_pos.mpr hc
          have : c = √c * √c := (Real.mul_self_sqrt hc.le).symm
          field_simp
          linarith [this]
        rw [hcs]; ring

/-! ### Exponential decay on `[0, ∞)` -/

lemma sqrt_pow_three {x : ℝ} (hx : 0 ≤ x) : (√x) ^ 3 = x * √x := by
  rw [pow_succ, Real.sq_sqrt hx]

lemma exponent_sqrt {x : ℝ} (hx : 0 ≤ x) : (√x) ^ 3 / 3 - √x * x = -(2 / 3) * x * √x := by
  rw [sqrt_pow_three hx]; ring

/-- On `[0,1]`, `e^{−x} ≤ e^{−(2/3) x^{3/2}}`. -/
lemma exp_neg_le_of_le_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ Real.exp (-(2 / 3) * x * √x) := by
  apply Real.exp_le_exp.mpr
  have hs : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
  nlinarith [Real.sqrt_nonneg x]

/-- **Right tail of `Ai`**: `|Ai x| ≤ (e^{1/3}/(2√π)) e^{−(2/3) x^{3/2}}` for `x ≥ 0`. -/
theorem abs_Ai_le_right {x : ℝ} (hx : 0 ≤ x) :
    |Ai x| ≤ Real.exp (1 / 3) / (2 * √π) * Real.exp (-(2 / 3) * x * √x) := by
  rcases le_total 1 x with hx1 | hx1
  · refine (abs_Ai_le_decay (by linarith)).trans ?_
    have h1 : √π ≤ √(π * √x) := by
      apply Real.sqrt_le_sqrt
      have : 1 ≤ √x := Real.one_le_sqrt.mpr hx1
      nlinarith [Real.pi_pos]
    have h2 : 1 ≤ Real.exp (1 / 3) := Real.one_le_exp (by norm_num)
    have hπ : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hE := Real.exp_pos (-(2 / 3) * x * √x)
    calc Real.exp (-(2 / 3) * x * √x) * (2 * √π)
        ≤ (Real.exp (1 / 3) * Real.exp (-(2 / 3) * x * √x)) * (2 * √π) := by
          gcongr; nlinarith
      _ ≤ (Real.exp (1 / 3) * Real.exp (-(2 / 3) * x * √x)) * (2 * √(π * √x)) := by gcongr
  · refine (abs_Ai_le one_pos x).trans ?_
    rw [one_pow, one_mul, mul_one, div_mul_eq_mul_div]
    gcongr
    rw [show (1:ℝ) / 3 - x = 1 / 3 + -x by ring, Real.exp_add]
    gcongr
    exact Real.exp_le_exp.mp (exp_neg_le_of_le_one hx hx1)

/-- **Right tail of `Ai'`**:
`|Ai' x| ≤ (e^{1/3}(√π + 1)/(2π)) (1 + √x) e^{−(2/3) x^{3/2}}` for `x ≥ 0`. -/
theorem abs_Ai'_le_right {x : ℝ} (hx : 0 ≤ x) :
    |Ai' x| ≤ Real.exp (1 / 3) * (√π + 1) / (2 * π) * (1 + √x) *
      Real.exp (-(2 / 3) * x * √x) := by
  have hπ : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have h13 : 1 ≤ Real.exp (1 / 3) := Real.one_le_exp (by norm_num)
  have hE := Real.exp_pos (-(2 / 3) * x * √x)
  rcases le_total 1 x with hx1 | hx1
  · have hc : 1 ≤ √x := Real.one_le_sqrt.mpr hx1
    have h := abs_Ai'_le_exp (by linarith : 0 < √x) x
    rw [exponent_sqrt hx] at h
    refine h.trans ?_
    have hb : √(π * √x) + 1 / √x ≤ (√π + 1) * (1 + √x) := by
      have hsx : √x ≤ x := by nlinarith [Real.mul_self_sqrt hx]
      have e1 : √(π * √x) ≤ √π * √x := by
        rw [Real.sqrt_mul Real.pi_pos.le]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsx) (Real.sqrt_nonneg _)
      have e2 : 1 / √x ≤ 1 := by rw [div_le_one (by linarith)]; exact hc
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc Real.exp (-(2 / 3) * x * √x) * (√(π * √x) + 1 / √x)
        ≤ Real.exp (-(2 / 3) * x * √x) * ((√π + 1) * (1 + √x)) := by gcongr
      _ ≤ Real.exp (1 / 3) * Real.exp (-(2 / 3) * x * √x) * ((√π + 1) * (1 + √x)) := by
          gcongr; nlinarith
      _ = _ := by field_simp
  · have h := abs_Ai'_le_exp one_pos x
    rw [one_pow, one_mul, mul_one, div_one] at h
    refine h.trans ?_
    rw [show (1:ℝ) / 3 - x = 1 / 3 + -x by ring, Real.exp_add]
    have e1 := exp_neg_le_of_le_one hx hx1
    have e2 : 1 ≤ 1 + √x := by linarith [Real.sqrt_nonneg x]
    rw [div_le_iff₀ (by positivity)]
    calc Real.exp (1 / 3) * Real.exp (-x) * (√π + 1)
        ≤ Real.exp (1 / 3) * Real.exp (-(2 / 3) * x * √x) * (√π + 1) := by gcongr
      _ ≤ Real.exp (1 / 3) * ((1 + √x) * Real.exp (-(2 / 3) * x * √x)) * (√π + 1) := by
          gcongr; nlinarith
      _ = _ := by field_simp

/-! ### Positivity and monotonicity on `[0, ∞)` -/

/-- Real Laplace transform: `∫ e^{q x} Ai x dx = e^{q³/3}` for `q > 0`. -/
lemma integral_exp_mul_Ai {q : ℝ} (hq : 0 < q) :
    ∫ x : ℝ, Real.exp (q * x) * Ai x = Real.exp (q ^ 3 / 3) := by
  have h := integral_cexp_mul_Ai (p := (q : ℂ)) (by simpa using hq)
  have e : ∀ x : ℝ, cexp ((q : ℂ) * x) * (Ai x : ℂ) = ((Real.exp (q * x) * Ai x : ℝ) : ℂ) := by
    intro x; push_cast; ring
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

lemma integrable_exp_neg_abs_sub (x₀ : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-|x - x₀|)) := by
  have h : Integrable (fun x : ℝ => Real.exp (-|x|)) :=
    integrable_of_abs_le_exp_neg_abs (by fun_prop) one_pos (A := 1) fun x => by
      rw [abs_of_pos (Real.exp_pos _), one_mul, one_mul]
  exact h.comp_sub_right x₀

lemma integral_exp_neg_abs_sub (x₀ : ℝ) : ∫ x : ℝ, Real.exp (-|x - x₀|) = 2 := by
  rw [integral_sub_right_eq_self (fun x => Real.exp (-|x|)) x₀,
    integral_comp_abs (f := fun x => Real.exp (-x)), integral_exp_neg_Ioi_zero, mul_one]

/-- `Ai` is not `≤ 0` on a whole half-line `[x₀, ∞)` (Laplace transform at `q = x₀ + 2`). -/
lemma not_forall_Ai_nonpos {x₀ : ℝ} (hx₀ : 0 ≤ x₀) : ¬ ∀ x, x₀ ≤ x → Ai x ≤ 0 := by
  intro h
  set q := x₀ + 2 with hq
  have hq0 : 0 < q := by linarith
  set K := Real.exp (1 / 3) / (2 * √π) * Real.exp ((q - 1) * x₀) with hK
  have hbound : ∀ x, Real.exp (q * x) * Ai x ≤ K * Real.exp (-|x - x₀|) := by
    intro x
    rcases le_total x₀ x with hx | hx
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (h x hx)).trans (by positivity)
    · have hA := abs_Ai_le one_pos x
      rw [one_pow, one_mul, mul_one] at hA
      calc Real.exp (q * x) * Ai x ≤ Real.exp (q * x) * |Ai x| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
        _ ≤ Real.exp (q * x) * (Real.exp (1 / 3 - x) / (2 * √π)) := by gcongr
        _ = Real.exp (1 / 3) / (2 * √π) * Real.exp ((q - 1) * x) := by
            rw [mul_div_assoc', ← Real.exp_add, show q * x + (1 / 3 - x) = 1 / 3 + (q - 1) * x by
              ring, Real.exp_add]; ring
        _ ≤ K * Real.exp (-|x - x₀|) := by
            rw [hK, mul_assoc, ← Real.exp_add, abs_of_nonpos (by linarith : x - x₀ ≤ 0)]
            gcongr
            nlinarith
  have hmono := integral_mono (integrable_exp_mul_Ai hq0)
    ((integrable_exp_neg_abs_sub x₀).const_mul K) hbound
  rw [integral_exp_mul_Ai hq0, integral_const_mul, integral_exp_neg_abs_sub] at hmono
  -- `e^{q³/3} ≤ e^{1/3 + (q-1)x₀}/√π < e^{1/3 + (q-1)x₀} ≤ e^{q³/3}`
  have hπ1 : 1 < √π := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  have hexp : Real.exp (1 / 3 + (q - 1) * x₀) ≤ Real.exp (q ^ 3 / 3) := by
    apply Real.exp_le_exp.mpr
    rw [hq]; nlinarith [sq_nonneg x₀, pow_nonneg hx₀ 3]
  have e : K * 2 = Real.exp (1 / 3 + (q - 1) * x₀) / √π := by
    rw [hK, Real.exp_add]; field_simp
  rw [e] at hmono
  have h1 := hexp.trans hmono
  rw [le_div_iff₀ (by linarith)] at h1
  have h2 := Real.exp_pos (1 / 3 + (q - 1) * x₀)
  nlinarith

/-- The energy `Ai · Ai'` has derivative `Ai'² + x Ai²`. -/
lemma hasDerivAt_Ai_mul_Ai' (x : ℝ) :
    HasDerivAt (fun x => Ai x * Ai' x) (Ai' x ^ 2 + x * Ai x ^ 2) x := by
  convert (hasDerivAt_Ai x).mul (hasDerivAt_Ai' x) using 1; ring

lemma tendsto_Ai_atTop : Tendsto Ai atTop (𝓝 0) := by
  have hlim : Tendsto (fun x => Real.exp (1 / 3) / (2 * √π) * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp (1 / 3) / (2 * √π))
  refine squeeze_zero_norm (fun x => ?_) hlim
  have h := abs_Ai_le one_pos x
  rw [one_pow, one_mul, mul_one, show (1:ℝ) / 3 - x = 1 / 3 + -x by ring, Real.exp_add] at h
  rw [Real.norm_eq_abs]
  refine h.trans (le_of_eq ?_); ring

lemma tendsto_Ai'_atTop : Tendsto Ai' atTop (𝓝 0) := by
  set D := Real.exp (1 / 3) * (√π + 1) / (2 * π)
  have hlim : Tendsto (fun x => D * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D
  refine squeeze_zero_norm (fun x => ?_) hlim
  have h := abs_Ai'_le_exp one_pos x
  rw [one_pow, one_mul, mul_one, div_one,
    show (1:ℝ) / 3 - x = 1 / 3 + -x by ring, Real.exp_add] at h
  rw [Real.norm_eq_abs]
  refine h.trans (le_of_eq ?_); simp only [D]; ring

lemma monotoneOn_Ai_mul_Ai' : MonotoneOn (fun x => Ai x * Ai' x) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => (hasDerivAt_Ai_mul_Ai' x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_Ai_mul_Ai' x).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_)
  rw [interior_Ici] at hx
  rw [(hasDerivAt_Ai_mul_Ai' x).deriv]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hx) (sq_nonneg _))

/-- `Ai · Ai' ≤ 0` on `[0, ∞)`. -/
lemma Ai_mul_Ai'_nonpos {x : ℝ} (hx : 0 ≤ x) : Ai x * Ai' x ≤ 0 :=
  ge_of_tendsto (by simpa using tendsto_Ai_atTop.mul tendsto_Ai'_atTop)
    ((eventually_ge_atTop x).mono fun y hy =>
      monotoneOn_Ai_mul_Ai' (show x ∈ Ici 0 from hx) (show y ∈ Ici 0 from hx.trans hy) hy)

/-- `Ai · Ai'` has no zero on `[0, ∞)`. -/
lemma Ai_mul_Ai'_ne_zero {x₁ : ℝ} (hx₁ : 0 ≤ x₁) : Ai x₁ * Ai' x₁ ≠ 0 := by
  intro h0
  have hE : ∀ y, x₁ ≤ y → Ai y * Ai' y = 0 := fun y hy =>
    le_antisymm (Ai_mul_Ai'_nonpos (hx₁.trans hy))
      (h0 ▸ monotoneOn_Ai_mul_Ai' (show x₁ ∈ Ici 0 from hx₁)
        (show y ∈ Ici 0 from hx₁.trans hy) hy)
  have hAi : ∀ y, x₁ < y → Ai y = 0 := by
    intro y hy
    have hev : (fun x => Ai x * Ai' x) =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using hE z (le_of_lt hz)
    have hd0 : HasDerivAt (fun x => Ai x * Ai' x) 0 y :=
      (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hev
    have h1 := (hasDerivAt_Ai_mul_Ai' y).unique hd0
    have hy0 : 0 < y := hx₁.trans_lt hy
    have h2 : y * Ai y ^ 2 = 0 := by
      nlinarith [sq_nonneg (Ai' y), mul_nonneg hy0.le (sq_nonneg (Ai y))]
    have h3 : Ai y ^ 2 = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hy0.ne'
      · exact h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h3
  exact not_forall_Ai_nonpos (x₀ := x₁ + 1) (by linarith) fun y hy => (hAi y (by linarith)).le

/-- **`Ai > 0` on `[0, ∞)`.** -/
theorem Ai_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Ai x := by
  by_contra hneg
  push Not at hneg
  have hne : ∀ z, 0 ≤ z → Ai z ≠ 0 := fun z hz h =>
    Ai_mul_Ai'_ne_zero hz (by rw [h, zero_mul])
  apply not_forall_Ai_nonpos hx
  intro y hy
  by_contra hpos
  push Not at hpos
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hy continuous_Ai.continuousOn
    (show (0:ℝ) ∈ Icc (Ai x) (Ai y) from ⟨hneg, hpos.le⟩)
  exact hne z (hx.trans hz.1) hz0

/-- **`Ai' < 0` on `[0, ∞)`.** -/
theorem Ai'_neg {x : ℝ} (hx : 0 ≤ x) : Ai' x < 0 := by
  have h4 : Ai x * Ai' x < 0 := lt_of_le_of_ne (Ai_mul_Ai'_nonpos hx) (Ai_mul_Ai'_ne_zero hx)
  by_contra h
  push Not at h
  have := mul_nonneg (Ai_pos hx).le h
  linarith

/-- **`Ai` is strictly decreasing on `[0, ∞)`.** -/
theorem strictAntiOn_Ai : StrictAntiOn Ai (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) continuous_Ai.continuousOn fun x hx => by
    rw [interior_Ici] at hx
    rw [deriv_Ai]
    exact Ai'_neg (le_of_lt hx)

/-- **Two-sided right-tail bound**: `0 < Ai x ≤ (e^{1/3}/(2√π)) e^{−(2/3) x^{3/2}}` for `x ≥ 0`. -/
theorem Ai_pos_and_le_right {x : ℝ} (hx : 0 ≤ x) :
    0 < Ai x ∧ Ai x ≤ Real.exp (1 / 3) / (2 * √π) * Real.exp (-(2 / 3) * x * √x) :=
  ⟨Ai_pos hx, (le_abs_self _).trans (abs_Ai_le_right hx)⟩

end MellinAveraging.AiryBounds

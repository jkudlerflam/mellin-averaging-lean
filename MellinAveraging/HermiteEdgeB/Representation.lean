import MellinAveraging.Hermite.EdgeLimit
import MellinAveraging.Airy.Function

/-!
# Hermite functions at the soft edge as an Airy-type contour integral

The probabilists' Hermite polynomial is a Gaussian average along *any* vertical line:

  `√(2π) He_N(y) = ∫ (a + i s)^N exp((a - y + i s)²/2) ds`   (every real `a`)

(`lineInt_eq`; proved from the three-term recurrence by integrating a total derivative, so no
contour deformation is needed). Choosing the line `a = T³ + T` through the right of the
coalescing saddle point (`T = N^{1/6}`) and rescaling `s = T u` gives an exact formula for the
rescaled Hermite function `u_N(ξ) = 2^{-1/4} N^{1/12} ψ_N(√(2N) + 2^{-1/2} N^{-1/6} ξ)`
(`edgeFun_eq_integral`):

  `u_N(ξ) = K_N · exp(ε ξ²/4) · (2π)⁻¹ ∫ (1 + τ/T²)^N exp(T²τ²/2 - T⁴τ - ξτ) du`,
  `τ = 1 + i u`,  `ε = N^{-1/3} = T^{-2}`,

with the explicit constant `K_N = 2^{-1/4}N^{1/12} (√π N!)^{-1/2} N^{(3N+1)/6} √(2π) e^{-N/2}`.
The integrand tends to `exp(τ³/3 - ξτ)`, the integrand of `Ai` on the line `Re τ = 1`
(`MellinAveraging.Airy.kern 1 ξ u`).
-/

open Complex MeasureTheory Filter
open scoped Real

noncomputable section

namespace MellinAveraging.HermiteEdgeB

open MellinAveraging.Hermite MellinAveraging.Airy

/-! ## Gaussian factor on a vertical line -/

/-- `exp((b + i s)²/2)`. -/
def gaussLine (b s : ℝ) : ℂ := cexp (((b : ℂ) + s * I) ^ 2 / 2)

lemma norm_gaussLine (b s : ℝ) : ‖gaussLine b s‖ = Real.exp ((b ^ 2 - s ^ 2) / 2) := by
  rw [gaussLine, Complex.norm_exp]
  congr 1
  have : ((b : ℂ) + s * I) ^ 2 / 2 = (((b ^ 2 - s ^ 2) / 2 : ℝ) : ℂ) + ((b * s : ℝ) : ℂ) * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

lemma continuous_gaussLine (b : ℝ) : Continuous (gaussLine b) := by
  unfold gaussLine; fun_prop

lemma hasDerivAt_line (a s : ℝ) : HasDerivAt (fun s : ℝ => (a : ℂ) + s * I) I s := by
  simpa using ((hasDerivAt_id s).ofReal_comp.mul_const I).const_add (a : ℂ)

lemma hasDerivAt_gaussLine (b s : ℝ) :
    HasDerivAt (gaussLine b) (((b : ℂ) + s * I) * I * gaussLine b s) s := by
  have h : HasDerivAt (fun s : ℝ => ((b : ℂ) + s * I) ^ 2 / 2) (((b : ℂ) + s * I) * I) s := by
    have := ((hasDerivAt_line b s).pow 2).div_const 2
    convert this using 1
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast; ring
  have h2 := h.cexp
  unfold gaussLine
  convert h2 using 1
  ring

lemma integral_gaussLine (b : ℝ) : ∫ s : ℝ, gaussLine b s = (√(2 * π) : ℂ) := by
  have h := integral_cexp_quadratic (b := -(1 / 2 : ℂ)) (by norm_num) ((b : ℂ) * I)
    ((b : ℂ) ^ 2 / 2)
  have e : ∀ s : ℝ, gaussLine b s =
      cexp (-(1 / 2 : ℂ) * (s : ℂ) ^ 2 + (b : ℂ) * I * s + (b : ℂ) ^ 2 / 2) := by
    intro s; unfold gaussLine; congr 1; ring_nf; rw [I_sq]; ring
  simp_rw [e, h]
  have e2 : (b : ℂ) ^ 2 / 2 - ((b : ℂ) * I) ^ 2 / (4 * -(1 / 2 : ℂ)) = 0 := by
    ring_nf; rw [I_sq]; ring
  rw [e2, Complex.exp_zero, mul_one]
  have e3 : (π : ℂ) / -(-(1 / 2 : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  rw [e3, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

lemma norm_pow_line_le (k : ℕ) (a s : ℝ) :
    ‖((a : ℂ) + s * I) ^ k‖ ≤ k.factorial * Real.exp (|a| + |s|) := by
  rw [norm_pow]
  have hf : (0 : ℝ) < k.factorial := by positivity
  have := Real.pow_div_factorial_le_exp (|a| + |s|) (by positivity) k
  rw [div_le_iff₀ hf] at this
  calc ‖(a : ℂ) + s * I‖ ^ k ≤ (|a| + |s|) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_ctr_le a s) k
    _ ≤ k.factorial * Real.exp (|a| + |s|) := by linarith

lemma integrable_pow_mul_gaussLine (k : ℕ) (a b : ℝ) :
    Integrable (fun s : ℝ => ((a : ℂ) + s * I) ^ k * gaussLine b s) := by
  refine ((integrable_exp_quad (a := 1 / 2) (by norm_num) (|a| + b ^ 2 / 2) 1).const_mul
    (k.factorial : ℝ)).mono'
    (Continuous.aestronglyMeasurable (by unfold gaussLine; fun_prop))
    (Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_gaussLine]
  calc ‖((a : ℂ) + s * I) ^ k‖ * Real.exp ((b ^ 2 - s ^ 2) / 2)
      ≤ k.factorial * Real.exp (|a| + |s|) * Real.exp ((b ^ 2 - s ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right (norm_pow_line_le k a s) (Real.exp_pos _).le
    _ = k.factorial * Real.exp (|a| + b ^ 2 / 2 + 1 * |s| - 1 / 2 * s ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ## `He_N` as a vertical-line integral -/

/-- `∫ (a + i s)^N exp((a - y + i s)²/2) ds`. -/
def lineInt (N : ℕ) (a y : ℝ) : ℂ := ∫ s : ℝ, ((a : ℂ) + s * I) ^ N * gaussLine (a - y) s

lemma lineInt_zero (a y : ℝ) : lineInt 0 a y = (√(2 * π) : ℂ) := by
  simp only [lineInt, pow_zero, one_mul]; exact integral_gaussLine _

lemma line_sub (a y s : ℝ) : (((a - y : ℝ) : ℂ) + s * I) = ((a : ℂ) + s * I) - y := by
  push_cast; ring

lemma lineInt_one (a y : ℝ) : lineInt 1 a y = (√(2 * π) : ℂ) * y := by
  have hint0 := integrable_pow_mul_gaussLine 0 a (a - y)
  have hint1 := integrable_pow_mul_gaussLine 1 a (a - y)
  have hg : Integrable (gaussLine (a - y)) := by simpa using hint0
  have hd : Integrable (fun s : ℝ => (((a - y : ℝ) : ℂ) + s * I) * I * gaussLine (a - y) s) := by
    refine ((hint1.sub (hint0.const_mul (y : ℂ))).mul_const I).congr
      (Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply, line_sub, pow_one, pow_zero, one_mul]; ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_gaussLine (a - y)) hd hg
  have e : ∫ s : ℝ, (((a - y : ℝ) : ℂ) + s * I) * I * gaussLine (a - y) s =
      (lineInt 1 a y - y * lineInt 0 a y) * I := by
    rw [lineInt, lineInt, ← integral_const_mul, ← integral_sub hint1 (hint0.const_mul _),
      ← integral_mul_const]
    congr 1; funext s; rw [line_sub]; ring
  rw [e] at h0
  have h1 := (mul_eq_zero.mp h0).resolve_right I_ne_zero
  rw [lineInt_zero] at h1
  linear_combination h1

lemma lineInt_succ_succ (N : ℕ) (a y : ℝ) :
    lineInt (N + 2) a y = y * lineInt (N + 1) a y - ((N : ℂ) + 1) * lineInt N a y := by
  have hiN := integrable_pow_mul_gaussLine N a (a - y)
  have hiN1 := integrable_pow_mul_gaussLine (N + 1) a (a - y)
  have hiN2 := integrable_pow_mul_gaussLine (N + 2) a (a - y)
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun s : ℝ => ((a : ℂ) + s * I) ^ (N + 1) * gaussLine (a - y) s)
      ((((N : ℂ) + 1) * (((a : ℂ) + s * I) ^ N * gaussLine (a - y) s) +
        (((a : ℂ) + s * I) ^ (N + 2) * gaussLine (a - y) s) -
        y * (((a : ℂ) + s * I) ^ (N + 1) * gaussLine (a - y) s)) * I) s := by
    intro s
    have h := ((hasDerivAt_line a s).pow (N + 1)).mul (hasDerivAt_gaussLine (a - y) s)
    convert h using 1
    simp only [Pi.pow_apply]
    rw [line_sub, Nat.add_sub_cancel]
    push_cast
    ring
  have i1 : Integrable (fun s : ℝ =>
      ((N : ℂ) + 1) * (((a : ℂ) + s * I) ^ N * gaussLine (a - y) s)) := hiN.const_mul _
  have i2 : Integrable (fun s : ℝ =>
      ((N : ℂ) + 1) * (((a : ℂ) + s * I) ^ N * gaussLine (a - y) s) +
        ((a : ℂ) + s * I) ^ (N + 2) * gaussLine (a - y) s) := i1.add hiN2
  have i3 : Integrable (fun s : ℝ =>
      (y : ℂ) * (((a : ℂ) + s * I) ^ (N + 1) * gaussLine (a - y) s)) := hiN1.const_mul _
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv ((i2.sub i3).mul_const I) hiN1
  rw [integral_mul_const, integral_sub i2 i3, integral_add i1 hiN2, integral_const_mul,
    integral_const_mul] at h0
  have h1 := (mul_eq_zero.mp h0).resolve_right I_ne_zero
  simp only [lineInt]
  linear_combination h1

/-- **Vertical-line representation of `He_N`**: for every real `a`,
`∫ (a + i s)^N exp((a - y + i s)²/2) ds = √(2π) He_N(y)`. -/
theorem lineInt_eq (N : ℕ) (a y : ℝ) : lineInt N a y = (√(2 * π) : ℂ) * (He N y : ℂ) := by
  suffices h : ∀ n, lineInt n a y = (√(2 * π) : ℂ) * (He n y : ℂ) ∧
      lineInt (n + 1) a y = (√(2 * π) : ℂ) * (He (n + 1) y : ℂ) from (h N).1
  intro n
  induction n with
  | zero => exact ⟨by simp [lineInt_zero], by simp [lineInt_one]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show n + 1 + 1 = n + 2 from rfl, lineInt_succ_succ, ih.1, ih.2, He_succ_succ]
    push_cast; ring

/-! ## The edge integrand -/

/-- The edge integrand `(1 + τ/T²)^N exp(T²τ²/2 - T⁴τ - ξτ)`, `τ = 1 + i u`, `T = N^{1/6}`. -/
def edgeIntegrand (N : ℕ) (ξ u : ℝ) : ℂ :=
  (1 + (1 + u * I) / (edgeT N : ℂ) ^ 2) ^ N *
    cexp ((edgeT N : ℂ) ^ 2 * (1 + u * I) ^ 2 / 2 - (edgeT N : ℂ) ^ 4 * (1 + u * I) -
      ξ * (1 + u * I))

/-- `J_N(ξ) = (2π)⁻¹ ∫ edgeIntegrand N ξ u du`. -/
def edgeJ (N : ℕ) (ξ : ℝ) : ℂ := (2 * π : ℂ)⁻¹ * ∫ u : ℝ, edgeIntegrand N ξ u

/-- The normalising constant `K_N = λ_N c_N T^{3N+1} √(2π) e^{-N/2}`. -/
def edgeConst (N : ℕ) : ℝ :=
  edgeNorm N * hfConst N * edgeT N ^ (3 * N + 1) * √(2 * π) * Real.exp (-(N : ℝ) / 2)

lemma lineInt_edge {N : ℕ} (hN : 0 < N) (ξ : ℝ) :
    lineInt N (edgeT N ^ 3 + edgeT N) (2 * edgeT N ^ 3 + ξ / edgeT N) =
      ((edgeT N ^ (3 * N + 1) * Real.exp (edgeT N ^ 6 / 2 + edgeT N ^ 2 * ξ +
        ξ ^ 2 / (2 * edgeT N ^ 2)) : ℝ) : ℂ) * ∫ u : ℝ, edgeIntegrand N ξ u := by
  have hT0 : 0 < edgeT N := edgeT_pos hN
  set T := edgeT N with hT
  set g : ℝ → ℂ := fun s => (((T ^ 3 + T : ℝ) : ℂ) + s * I) ^ N *
    gaussLine ((T ^ 3 + T) - (2 * T ^ 3 + ξ / T)) s with hg
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  have key : ∀ u : ℝ, g (T * u) = ((T ^ (3 * N) * Real.exp (T ^ 6 / 2 + T ^ 2 * ξ +
      ξ ^ 2 / (2 * T ^ 2)) : ℝ) : ℂ) * edgeIntegrand N ξ u := by
    intro u
    have e1 : (((T ^ 3 + T : ℝ) : ℂ) + ((T * u : ℝ) : ℂ) * I) =
        (T : ℂ) ^ 3 * (1 + (1 + u * I) / (T : ℂ) ^ 2) := by
      push_cast; field_simp; ring
    have e2 : ((((T ^ 3 + T) - (2 * T ^ 3 + ξ / T) : ℝ) : ℂ) + ((T * u : ℝ) : ℂ) * I) ^ 2 / 2 =
        ((T ^ 6 / 2 + T ^ 2 * ξ + ξ ^ 2 / (2 * T ^ 2) : ℝ) : ℂ) +
        ((T : ℂ) ^ 2 * (1 + u * I) ^ 2 / 2 - (T : ℂ) ^ 4 * (1 + u * I) - ξ * (1 + u * I)) := by
      push_cast; field_simp; ring
    simp only [hg, gaussLine]
    rw [e1, e2, Complex.exp_add, mul_pow, edgeIntegrand, ← hT]
    push_cast
    rw [← pow_mul]
    ring
  have hsub := Measure.integral_comp_mul_left g T
  rw [abs_inv, abs_of_pos hT0] at hsub
  have hint : lineInt N (T ^ 3 + T) (2 * T ^ 3 + ξ / T) = (T : ℂ) * ∫ u : ℝ, g (T * u) := by
    rw [hsub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hT0.ne',
      Complex.ofReal_one, one_mul]
    rfl
  rw [hint]
  simp_rw [key]
  rw [integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  ring

/-- **Exact contour formula at the edge.** For `N ≥ 1`,
`u_N(ξ) = K_N · exp(ξ²/(4T²)) · J_N(ξ)`. -/
theorem edgeFun_eq_integral {N : ℕ} (hN : 0 < N) (ξ : ℝ) :
    (edgeFun N ξ : ℂ) =
      ((edgeConst N * Real.exp (ξ ^ 2 / (4 * edgeT N ^ 2)) : ℝ) : ℂ) * edgeJ N ξ := by
  have hT0 : 0 < edgeT N := edgeT_pos hN
  have h6 : (N : ℝ) = edgeT N ^ 6 := (edgeT_pow_six N).symm
  set T := edgeT N with hT
  set x := edgePoint N ξ with hx
  have hs : √2 * (√2 * T)⁻¹ = T⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hy : √2 * x = 2 * T ^ 3 + ξ / T := by
    rw [hx, edgePoint, sqrt_two_mul_eq, edgeScale, ← hT]
    calc √2 * (√2 * T ^ 3 + (√2 * T)⁻¹ * ξ) = (√2 * √2) * T ^ 3 + (√2 * (√2 * T)⁻¹) * ξ := by
          ring
      _ = 2 * T ^ 3 + ξ / T := by rw [sqrt_two_sq, hs]; ring
  have h2 : 2 * x ^ 2 = (2 * T ^ 3 + ξ / T) ^ 2 := by
    rw [← hy, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hx2 : x ^ 2 / 2 = T ^ 6 + T ^ 2 * ξ + ξ ^ 2 / (4 * T ^ 2) := by
    calc x ^ 2 / 2 = (2 * x ^ 2) / 4 := by ring
      _ = (2 * T ^ 3 + ξ / T) ^ 2 / 4 := by rw [h2]
      _ = T ^ 6 + T ^ 2 * ξ + ξ ^ 2 / (4 * T ^ 2) := by field_simp; ring
  have hHe : (He N (√2 * x) : ℂ) = ((√(2 * π))⁻¹ : ℝ) *
      lineInt N (T ^ 3 + T) (2 * T ^ 3 + ξ / T) := by
    rw [← hy, lineInt_eq]
    have : (√(2 * π) : ℂ) ≠ 0 := by
      have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
      exact_mod_cast this.ne'
    push_cast
    field_simp
  -- the real constant
  set A := T ^ 6 / 2 + T ^ 2 * ξ + ξ ^ 2 / (2 * T ^ 2) with hA
  have hexp : Real.exp (-x ^ 2 / 2) * Real.exp A =
      Real.exp (-(N : ℝ) / 2) * Real.exp (ξ ^ 2 / (4 * T ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring, hx2, h6, hA]
    field_simp; ring
  set r := √(2 * π) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrr : r * r = 2 * π := Real.mul_self_sqrt (by positivity)
  have hsq : r⁻¹ = r * (2 * π)⁻¹ := by
    rw [← hrr, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
  have hreal : edgeNorm N * hfConst N * r⁻¹ * (T ^ (3 * N + 1) * (Real.exp (-x ^ 2 / 2) *
      Real.exp A)) = edgeConst N * Real.exp (ξ ^ 2 / (4 * T ^ 2)) * (2 * π)⁻¹ := by
    rw [hexp, hsq, edgeConst, ← hT, ← hr]
    ring
  rw [edgeFun, hermiteFun, ← hx, edgeJ]
  push_cast
  rw [hHe, lineInt_edge hN, ← hT, ← hA]
  push_cast
  have hc : ((edgeConst N * Real.exp (ξ ^ 2 / (4 * T ^ 2)) : ℝ) : ℂ) * (2 * (π : ℂ))⁻¹ =
      ((edgeNorm N * hfConst N * r⁻¹ * (T ^ (3 * N + 1) * (Real.exp (-x ^ 2 / 2) *
      Real.exp A)) : ℝ) : ℂ) := by
    rw [hreal]; push_cast; ring
  push_cast at hc
  linear_combination (∫ u : ℝ, edgeIntegrand N ξ u) * hc.symm

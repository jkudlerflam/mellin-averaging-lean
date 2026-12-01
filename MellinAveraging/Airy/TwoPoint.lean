import MellinAveraging.Airy.Moments

/-!
# Connected two-point thermal moment of the Airy ensemble

The Airy point process is determinantal with kernel `K` (literature input, not proved here), so
the connected two-point function of `Z(τ) = Σ_j e^{τ x_j}` is
  `⟨Z(τ₁) Z(τ₂)⟩_c = ∫ e^{(τ₁+τ₂) x} K(x,x) dx − ∫∫ e^{τ₁ x + τ₂ y} K(x,y)² dx dy`
(`airyTwoPointConn`). Results:

* `integral_exp_mul_Ai_mul_Ai_add`: `∫ e^{τ x} Ai(x) Ai(x+d) dx
     = e^{τ³/12 − τ d/2 − d²/(4τ)} / (2 √(π τ))`.
* `airyKernel_sq`: `K(x,y)² = 2 ∫_0^∞ K(x+a, y+a) Ai(x+a) Ai(y+a) da`.
* `integral_exp_mul_airyKernel_sq`: `∫∫ e^{τ₁x+τ₂y} K(x,y)² = (2/S) E₁ E₂ ∫_0^∞
     exp(−S t/2 − (1/(4τ₁) + 1/(4τ₂)) t²) dt`, `S = τ₁ + τ₂`, `E_i = e^{τ_i³/12}/(2√(πτ_i))`.
* `airyTwoPointConn_eq`: the resulting exact formula for `⟨Z(τ₁) Z(τ₂)⟩_c`.
* `tendsto_airyCylinder` (paper, after eq:AiryDisk): with `τ_i = β_i (2/u)^{2/3}`,
  `⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c → √(β₁β₂) / (2π(β₁+β₂))` as `u → ∞` (the double trumpet).
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace MellinAveraging.Airy

/-- Shifted second moment: `∫ e^{τ x} Ai(x) Ai(x + d) dx = e^{τ³/12 − τd/2 − d²/(4τ)}/(2√(πτ))`. -/
theorem integral_exp_mul_Ai_mul_Ai_add {τ : ℝ} (hτ : 0 < τ) (d : ℝ) :
    ∫ x : ℝ, Real.exp (τ * x) * (Ai x * Ai (x + d)) =
      Real.exp (τ ^ 3 / 12 - τ * d / 2 - d ^ 2 / (4 * τ)) / (2 * √(π * τ)) := by
  set c := τ / 2 with hc
  have hc0 : 0 < c := half_pos hτ
  set F : ℝ → ℝ → ℂ := fun x s => ((Real.exp (τ * x) * Ai x : ℝ) : ℂ) * kern c (x + d) s
    with hF_def
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h1 : Integrable (fun x : ℝ => ((Real.exp (c * x) * Ai x : ℝ) : ℂ)) :=
      (integrable_exp_mul_Ai hc0).ofReal
    have h2 : Integrable (fun s : ℝ => ((Real.exp (-(d * c)) : ℝ) : ℂ) * kern c 0 s) :=
      (integrable_kern hc0 0).const_mul _
    refine (h1.mul_prod h2).mono ?_ (Eventually.of_forall fun q => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [F]
      unfold kern
      fun_prop
    · simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_kern, abs_of_pos (Real.exp_pos _)]
      apply le_of_eq
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.zero_im, add_zero]
      rw [mul_comm (Real.exp (τ * q.1)) |Ai q.1|, mul_comm (Real.exp (c * q.1)) |Ai q.1|,
        mul_assoc, mul_assoc, ← Real.exp_add]
      congr 1
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; rw [hc]; ring
  have hL : ∀ x : ℝ, ∫ s : ℝ, F x s =
      ((2 * π * (Real.exp (τ * x) * (Ai x * Ai (x + d))) : ℝ) : ℂ) := by
    intro x
    simp only [F]
    rw [integral_const_mul]
    have h := Ai_eq_integral hc0 (x + d)
    have h2 : ∫ s : ℝ, kern c (↑x + ↑d) s = 2 * π * (Ai (x + d) : ℂ) := by
      rw [h]; push_cast; field_simp
    rw [h2]; push_cast; ring
  have hR : ∀ s : ℝ, ∫ x : ℝ, F x s =
      cexp ((-τ : ℂ) * (s : ℂ) ^ 2 + (-(d * I)) * s + ((τ ^ 3 / 12 - τ * d / 2 : ℝ) : ℂ)) := by
    intro s
    have hpt : ∀ x : ℝ, F x s = (kern c 0 s * cexp (-(d * (c + s * I)))) *
        (cexp (((c : ℂ) - s * I) * x) * Ai x) := by
      intro x
      simp only [F]
      unfold kern
      push_cast
      have e : cexp (τ * x) * cexp ((c + s * I) ^ 3 / 3 - (x + d) * (c + s * I)) =
          cexp ((c + s * I) ^ 3 / 3 - 0 * (c + s * I)) * cexp (-(d * (c + s * I))) *
            cexp ((c - s * I) * x) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; rw [hc]; push_cast; ring
      linear_combination (Ai x : ℂ) * e
    simp_rw [hpt]
    rw [integral_const_mul, integral_cexp_mul_Ai (p := (c : ℂ) - s * I) (by simpa using hc0)]
    unfold kern
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hc]; push_cast
    linear_combination (τ * s ^ 2) * I_sq
  have hswap := integral_integral_swap hF
  simp_rw [hL, hR] at hswap
  rw [integral_cexp_quadratic (by simpa using hτ), integral_complex_ofReal] at hswap
  have hsq : ((π : ℂ) / -(-τ : ℂ)) ^ (1 / 2 : ℂ) = ((√(π / τ) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  have hexp : ((τ ^ 3 / 12 - τ * d / 2 : ℝ) : ℂ) - (-(d * I)) ^ 2 / (4 * (-τ : ℂ)) =
      ((τ ^ 3 / 12 - τ * d / 2 - d ^ 2 / (4 * τ) : ℝ) : ℂ) := by
    have : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    push_cast
    field_simp
    linear_combination (24 * (d : ℂ) ^ 2) * I_sq
  rw [hsq, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at hswap
  have hswap' := Complex.ofReal_injective hswap
  rw [integral_const_mul] at hswap'
  set M := ∫ x : ℝ, Real.exp (τ * x) * (Ai x * Ai (x + d)) with hM
  set E := Real.exp (τ ^ 3 / 12 - τ * d / 2 - d ^ 2 / (4 * τ)) with hE
  have hπ : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hτ' : 0 < √τ := Real.sqrt_pos.mpr hτ
  have hπ' : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  rw [Real.sqrt_div Real.pi_pos.le] at hswap'
  field_simp at hswap'
  rw [Real.sqrt_mul Real.pi_pos.le, eq_div_iff (by positivity)]
  have h : √π * (M * (2 * (√π * √τ))) = √π * E := by
    linear_combination hswap' + 2 * M * √τ * hπ
  exact mul_left_cancel₀ hπ'.ne' h

/-- `|e^{τx} Ai(x+a) Ai(x+b)| ≤ B e^{−(τ/2)|x|} e^{−(τ/4)(a+b)}` for `a, b ≥ 0`. -/
theorem exp_mul_Ai_mul_Ai_bound {τ : ℝ} (hτ : 0 < τ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x a b : ℝ, 0 ≤ a → 0 ≤ b →
      |Real.exp (τ * x) * (Ai (x + a) * Ai (x + b))| ≤
        B * Real.exp (-(τ / 2 * |x|)) * Real.exp (-(τ / 4 * (a + b))) := by
  set A₁ := Real.exp (τ ^ 3 / 3) / (2 * √(π * τ)) with hA₁
  set A₂ := Real.exp ((τ / 4) ^ 3 / 3) / (2 * √(π * (τ / 4))) with hA₂
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨A₁ ^ 2 + A₂ ^ 2, by positivity, fun x a b ha hb => ?_⟩
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have key : ∀ (c A : ℝ), 0 < c → A = Real.exp (c ^ 3 / 3) / (2 * √(π * c)) →
      ∀ z, |Ai z| ≤ A * Real.exp (-(c * z)) := by
    intro c A hc hA z
    refine (abs_Ai_le hc z).trans (le_of_eq ?_)
    rw [hA, sub_eq_add_neg, Real.exp_add]; ring
  rcases le_total 0 x with hx | hx
  · have h1 := key τ A₁ hτ hA₁ (x + a)
    have h2 := key τ A₁ hτ hA₁ (x + b)
    have e : Real.exp (τ * x) * Real.exp (-(τ * (x + a))) * Real.exp (-(τ * (x + b))) =
        Real.exp (-(τ * x)) * Real.exp (-(τ * (a + b))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.exp (τ * x) * (|Ai (x + a)| * |Ai (x + b)|)
        ≤ Real.exp (τ * x) * ((A₁ * Real.exp (-(τ * (x + a)))) *
            (A₁ * Real.exp (-(τ * (x + b))))) := by gcongr
      _ = A₁ ^ 2 * (Real.exp (-(τ * x)) * Real.exp (-(τ * (a + b)))) := by
          linear_combination A₁ ^ 2 * e
      _ ≤ (A₁ ^ 2 + A₂ ^ 2) * (Real.exp (-(τ / 2 * |x|)) * Real.exp (-(τ / 4 * (a + b)))) := by
          apply mul_le_mul (by nlinarith [sq_nonneg A₂]) _ (by positivity) (by positivity)
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · apply Real.exp_le_exp.mpr; rw [abs_of_nonneg hx]; nlinarith
          · apply Real.exp_le_exp.mpr; nlinarith
      _ = _ := by ring
  · have h1 := key (τ / 4) A₂ (by positivity) hA₂ (x + a)
    have h2 := key (τ / 4) A₂ (by positivity) hA₂ (x + b)
    have e : Real.exp (τ * x) * Real.exp (-(τ / 4 * (x + a))) * Real.exp (-(τ / 4 * (x + b))) =
        Real.exp (-(τ / 2 * |x|)) * Real.exp (-(τ / 4 * (a + b))) := by
      rw [abs_of_nonpos hx, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.exp (τ * x) * (|Ai (x + a)| * |Ai (x + b)|)
        ≤ Real.exp (τ * x) * ((A₂ * Real.exp (-(τ / 4 * (x + a)))) *
            (A₂ * Real.exp (-(τ / 4 * (x + b))))) := by gcongr
      _ = A₂ ^ 2 * (Real.exp (-(τ / 2 * |x|)) * Real.exp (-(τ / 4 * (a + b)))) := by
          linear_combination A₂ ^ 2 * e
      _ ≤ (A₁ ^ 2 + A₂ ^ 2) * (Real.exp (-(τ / 2 * |x|)) * Real.exp (-(τ / 4 * (a + b)))) := by
          gcongr; linarith [sq_nonneg A₁]
      _ = _ := by ring

lemma abs_airyKernel_le (p q : ℝ) :
    |airyKernel p q| ≤
      Real.exp (1 / 3 - p) / (2 * √π) * (Real.exp (1 / 3 - q) / (2 * √π)) / 2 := by
  set C := Real.exp (1 / 3 - p) / (2 * √π) * (Real.exp (1 / 3 - q) / (2 * √π)) with hC
  have hb : Integrable (fun t => C * Real.exp (-2 * t)) (volume.restrict (Ioi 0)) :=
    (exp_neg_integrableOn_Ioi 0 two_pos).const_mul C
  unfold airyKernel
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hb (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    calc |Ai (p + t)| * |Ai (q + t)|
        ≤ (Real.exp (1 / 3 - p) / (2 * √π) * Real.exp (-t)) *
            (Real.exp (1 / 3 - q) / (2 * √π) * Real.exp (-t)) :=
          mul_le_mul (abs_Ai_add_le p t) (abs_Ai_add_le q t) (abs_nonneg _) (by positivity)
      _ = C * Real.exp (-2 * t) := by
          rw [show -2 * t = -t + -t by ring, Real.exp_add]; ring
  · rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0]
    simp; ring

lemma hasDerivAt_airyKernel_shift (x y a : ℝ) :
    HasDerivAt (fun a => airyKernel (x + a) (y + a)) (-(Ai (x + a) * Ai (y + a))) a := by
  have hx := hasDerivAt_comp_add hasDerivAt_Ai x a
  have hx' := hasDerivAt_comp_add hasDerivAt_Ai' x a
  rcases eq_or_ne x y with rfl | hxy
  · have : (fun a => airyKernel (x + a) (x + a)) =
        fun a => Ai' (x + a) ^ 2 - (x + a) * Ai (x + a) ^ 2 :=
      funext fun a => airyKernel_diag _
    rw [this]
    have hlin : HasDerivAt (fun a => x + a) 1 a := (hasDerivAt_id a).const_add x
    convert (hx'.pow 2).sub (hlin.mul (hx.pow 2)) using 1
    simp only [Pi.pow_apply]; ring
  · have hy := hasDerivAt_comp_add hasDerivAt_Ai y a
    have hy' := hasDerivAt_comp_add hasDerivAt_Ai' y a
    have hne : ∀ a : ℝ, x + a ≠ y + a := fun a h => hxy (by linarith)
    have : (fun a => airyKernel (x + a) (y + a)) =
        fun a => (Ai (x + a) * Ai' (y + a) - Ai' (x + a) * Ai (y + a)) / (x - y) := by
      funext a; rw [airyKernel_eq (hne a)]; congr 1; ring
    rw [this]
    have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
    convert ((hx.mul hy').sub (hx'.mul hy)).div_const (x - y) using 1
    field_simp; ring

/-- `K(x,y)² = 2 ∫_0^∞ K(x+a, y+a) Ai(x+a) Ai(y+a) da` (since `∂_a K(x+a,y+a) = −Ai(x+a)Ai(y+a)`). -/
theorem airyKernel_sq (x y : ℝ) :
    airyKernel x y ^ 2 =
      2 * ∫ a in Ioi (0:ℝ), airyKernel (x + a) (y + a) * (Ai (x + a) * Ai (y + a)) := by
  set k : ℝ → ℝ := fun a => airyKernel (x + a) (y + a) with hk_def
  have hk : ∀ a, HasDerivAt k (-(Ai (x + a) * Ai (y + a))) a := hasDerivAt_airyKernel_shift x y
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun a => (hk a).continuousAt
  have hk2 : ∀ a, HasDerivAt (fun a => k a ^ 2)
      (-(2 * (k a * (Ai (x + a) * Ai (y + a))))) a := by
    intro a; convert (hk a).pow 2 using 1; ring
  set Kx := Real.exp (1 / 3 - x) / (2 * √π) with hKx
  set Ky := Real.exp (1 / 3 - y) / (2 * √π) with hKy
  have hKx0 : 0 ≤ Kx := by positivity
  have hKy0 : 0 ≤ Ky := by positivity
  have hkb : ∀ a, |k a| ≤ Kx * Ky / 2 * Real.exp (-2 * a) := by
    intro a
    refine (abs_airyKernel_le (x + a) (y + a)).trans (le_of_eq ?_)
    rw [show 1 / 3 - (x + a) = (1 / 3 - x) + (-a) by ring,
      show 1 / 3 - (y + a) = (1 / 3 - y) + (-a) by ring, Real.exp_add, Real.exp_add,
      show -2 * a = -a + -a by ring, Real.exp_add]
    simp only [Kx, Ky]; ring
  have hAA : ∀ a, |Ai (x + a) * Ai (y + a)| ≤ Kx * Ky * Real.exp (-2 * a) := by
    intro a
    rw [abs_mul, show -2 * a = -a + -a by ring, Real.exp_add]
    calc |Ai (x + a)| * |Ai (y + a)| ≤ (Kx * Real.exp (-a)) * (Ky * Real.exp (-a)) :=
          mul_le_mul (abs_Ai_add_le x a) (abs_Ai_add_le y a) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hint' : IntegrableOn (fun a => -(2 * (k a * (Ai (x + a) * Ai (y + a))))) (Ioi 0) := by
    refine integrableOn_Ioi_of_abs_le (by fun_prop) (by norm_num : (0:ℝ) < 4)
      (C := 2 * (Kx * Ky / 2) * (Kx * Ky)) fun a _ => ?_
    rw [abs_neg, abs_mul, abs_mul, abs_two]
    calc 2 * (|k a| * |Ai (x + a) * Ai (y + a)|)
        ≤ 2 * ((Kx * Ky / 2 * Real.exp (-2 * a)) * (Kx * Ky * Real.exp (-2 * a))) := by
          gcongr
          · exact hkb a
          · exact hAA a
      _ = _ := by rw [show -4 * a = -2 * a + -2 * a by ring, Real.exp_add]; ring
  have hint : IntegrableOn (fun a => k a ^ 2) (Ioi 0) := by
    refine integrableOn_Ioi_of_abs_le (by fun_prop) (by norm_num : (0:ℝ) < 4)
      (C := (Kx * Ky / 2) ^ 2) fun a _ => ?_
    rw [abs_pow]
    calc |k a| ^ 2 ≤ (Kx * Ky / 2 * Real.exp (-2 * a)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hkb a) 2
      _ = _ := by rw [show -4 * a = -2 * a + -2 * a by ring, Real.exp_add]; ring
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun a _ => hk2 a) hint' hint
  have hk2c : Continuous (fun a => k a ^ 2) := by fun_prop
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hk2c.continuousWithinAt
    (fun a _ => hk2 a) hint' hlim
  rw [integral_neg, integral_const_mul] at key
  simp only [k, add_zero] at key
  linarith

lemma integrable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => Real.exp (-(b * |x|))) :=
  integrable_of_abs_le_exp_neg_abs (by fun_prop) hb (A := 1) fun x => by
    rw [abs_of_pos (Real.exp_pos _), one_mul]

/-- `∫ e^{τ x} Ai(x+a) Ai(x+a+t) dx = e^{−τ a} e^{τ³/12 − τt/2 − t²/(4τ)}/(2√(πτ))`. -/
lemma integral_exp_mul_Ai_shift {τ : ℝ} (hτ : 0 < τ) (a t : ℝ) :
    ∫ x : ℝ, Real.exp (τ * x) * (Ai (x + a) * Ai (x + (a + t))) =
      Real.exp (-τ * a) *
        (Real.exp (τ ^ 3 / 12 - τ * t / 2 - t ^ 2 / (4 * τ)) / (2 * √(π * τ))) := by
  have h := integral_add_right_eq_self
    (fun z => Real.exp (τ * (z - a)) * (Ai z * Ai (z + t))) (μ := volume) a
  simp only [add_sub_cancel_right] at h
  simp_rw [← add_assoc]
  rw [h]
  have e2 : ∀ z : ℝ, Real.exp (τ * (z - a)) * (Ai z * Ai (z + t)) =
      Real.exp (-τ * a) * (Real.exp (τ * z) * (Ai z * Ai (z + t))) := by
    intro z; rw [show τ * (z - a) = -τ * a + τ * z by ring, Real.exp_add]; ring
  simp_rw [e2]
  rw [integral_const_mul, integral_exp_mul_Ai_mul_Ai_add hτ t]

/-- **Kernel-squared moment**: `∫∫ e^{τ₁x+τ₂y} K(x,y)² dx dy
  = (2/(τ₁+τ₂)) E₁ E₂ ∫_0^∞ exp(−(τ₁+τ₂) t/2 − (1/(4τ₁) + 1/(4τ₂)) t²) dt`,
with `E_i = e^{τ_i³/12}/(2√(π τ_i))`. -/
theorem integral_exp_mul_airyKernel_sq {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
    ∫ p : ℝ × ℝ, Real.exp (τ₁ * p.1 + τ₂ * p.2) * airyKernel p.1 p.2 ^ 2 =
      2 / (τ₁ + τ₂) * (Real.exp (τ₁ ^ 3 / 12) / (2 * √(π * τ₁))) *
        (Real.exp (τ₂ ^ 3 / 12) / (2 * √(π * τ₂))) *
        ∫ t in Ioi (0:ℝ),
          Real.exp (-((τ₁ + τ₂) * t / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * t ^ 2) := by
  set μT : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    with hμT
  set g : ℝ → ℝ → ℝ × ℝ → ℝ := fun τ x T =>
    Real.exp (τ * x) * (Ai (x + T.1) * Ai (x + (T.1 + T.2))) with hg
  set Φ : ℝ × ℝ → ℝ × ℝ → ℝ := fun X T => g τ₁ X.1 T * g τ₂ X.2 T with hΦ_def
  obtain ⟨B₁, hB₁0, hB₁⟩ := exp_mul_Ai_mul_Ai_bound h₁
  obtain ⟨B₂, hB₂0, hB₂⟩ := exp_mul_Ai_mul_Ai_bound h₂
  set S := τ₁ + τ₂ with hS
  have hS0 : 0 < S := by positivity
  set H₁ : ℝ × ℝ → ℝ := fun X =>
    B₁ * B₂ * (Real.exp (-(τ₁ / 2 * |X.1|)) * Real.exp (-(τ₂ / 2 * |X.2|))) with hH₁_def
  set H₂ : ℝ × ℝ → ℝ := fun T =>
    Real.exp (-(S / 2) * T.1) * Real.exp (-(S / 4) * T.2) with hH₂_def
  have hH₁ : Integrable H₁ (volume : Measure (ℝ × ℝ)) :=
    ((integrable_exp_neg_mul_abs (half_pos h₁)).mul_prod
      (integrable_exp_neg_mul_abs (half_pos h₂))).const_mul (B₁ * B₂)
  have hH₂ : Integrable H₂ μT :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < S / 2)).mul_prod
      (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < S / 4))
  have hT : ∀ᵐ T ∂μT, 0 < T.1 ∧ 0 < T.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
  have hbound : ∀ X T, 0 < T.1 → 0 < T.2 → ‖Φ X T‖ ≤ H₁ X * H₂ T := by
    intro X T ha ht
    have b1 := hB₁ X.1 T.1 (T.1 + T.2) ha.le (by linarith)
    have b2 := hB₂ X.2 T.1 (T.1 + T.2) ha.le (by linarith)
    rw [Real.norm_eq_abs, abs_mul]
    calc |g τ₁ X.1 T| * |g τ₂ X.2 T|
        ≤ (B₁ * Real.exp (-(τ₁ / 2 * |X.1|)) * Real.exp (-(τ₁ / 4 * (T.1 + (T.1 + T.2))))) *
          (B₂ * Real.exp (-(τ₂ / 2 * |X.2|)) * Real.exp (-(τ₂ / 4 * (T.1 + (T.1 + T.2))))) :=
          mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
      _ = H₁ X * H₂ T := by
          simp only [H₁, H₂]
          have : Real.exp (-(τ₁ / 4 * (T.1 + (T.1 + T.2)))) *
              Real.exp (-(τ₂ / 4 * (T.1 + (T.1 + T.2)))) =
              Real.exp (-(S / 2) * T.1) * Real.exp (-(S / 4) * T.2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hS]; ring
          linear_combination (B₁ * B₂ * Real.exp (-(τ₁ / 2 * |X.1|)) *
            Real.exp (-(τ₂ / 2 * |X.2|))) * this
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
  -- pointwise: e^{..} K² = 2 ∫ Φ X T dμT
  have hpt : ∀ X : ℝ × ℝ, Real.exp (τ₁ * X.1 + τ₂ * X.2) * airyKernel X.1 X.2 ^ 2 =
      2 * ∫ T, Φ X T ∂μT := by
    intro X
    rw [airyKernel_sq, hμT, integral_prod _ (hΦX X)]
    have e : ∀ a : ℝ, ∫ t in Ioi (0:ℝ), Φ X (a, t) =
        Real.exp (τ₁ * X.1 + τ₂ * X.2) *
          (airyKernel (X.1 + a) (X.2 + a) * (Ai (X.1 + a) * Ai (X.2 + a))) := by
      intro a
      unfold airyKernel
      rw [← integral_mul_const, ← integral_const_mul]
      congr 1; funext t
      simp only [Φ, g]
      rw [Real.exp_add, ← add_assoc, ← add_assoc]
      ring
    simp_rw [e]
    rw [integral_const_mul]
    ring
  calc ∫ p : ℝ × ℝ, Real.exp (τ₁ * p.1 + τ₂ * p.2) * airyKernel p.1 p.2 ^ 2
      = ∫ X : ℝ × ℝ, 2 * ∫ T, Φ X T ∂μT := by simp_rw [hpt]
    _ = 2 * ∫ T, (∫ X : ℝ × ℝ, Φ X T) ∂μT := by
        rw [integral_const_mul, integral_integral_swap hΦ]
    _ = 2 * ∫ T, Real.exp (-S * T.1) *
          ((Real.exp (τ₁ ^ 3 / 12) / (2 * √(π * τ₁))) *
            (Real.exp (τ₂ ^ 3 / 12) / (2 * √(π * τ₂))) *
            Real.exp (-(S * T.2 / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * T.2 ^ 2)) ∂μT := by
        congr 1
        apply integral_congr_ae (Eventually.of_forall fun T => ?_)
        simp only [Φ]
        rw [Measure.volume_eq_prod, integral_prod_mul (fun x => g τ₁ x T) (fun y => g τ₂ y T)]
        simp only [g]
        rw [integral_exp_mul_Ai_shift h₁, integral_exp_mul_Ai_shift h₂]
        have hL : Real.exp (-τ₁ * T.1) * Real.exp (τ₁ ^ 3 / 12 - τ₁ * T.2 / 2 - T.2 ^ 2 / (4 * τ₁)) *
            (Real.exp (-τ₂ * T.1) * Real.exp (τ₂ ^ 3 / 12 - τ₂ * T.2 / 2 - T.2 ^ 2 / (4 * τ₂))) =
            Real.exp ((-τ₁ * T.1 + (τ₁ ^ 3 / 12 - τ₁ * T.2 / 2 - T.2 ^ 2 / (4 * τ₁))) +
              (-τ₂ * T.1 + (τ₂ ^ 3 / 12 - τ₂ * T.2 / 2 - T.2 ^ 2 / (4 * τ₂)))) := by
          simp only [Real.exp_add]
        have hR : Real.exp (-S * T.1) * (Real.exp (τ₁ ^ 3 / 12) * Real.exp (τ₂ ^ 3 / 12) *
              Real.exp (-(S * T.2 / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * T.2 ^ 2)) =
            Real.exp (-S * T.1 + (τ₁ ^ 3 / 12 + τ₂ ^ 3 / 12 +
              (-(S * T.2 / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * T.2 ^ 2))) := by
          simp only [Real.exp_add]
        have hexp : Real.exp (-τ₁ * T.1) *
            Real.exp (τ₁ ^ 3 / 12 - τ₁ * T.2 / 2 - T.2 ^ 2 / (4 * τ₁)) *
            (Real.exp (-τ₂ * T.1) * Real.exp (τ₂ ^ 3 / 12 - τ₂ * T.2 / 2 - T.2 ^ 2 / (4 * τ₂))) =
            Real.exp (-S * T.1) * (Real.exp (τ₁ ^ 3 / 12) * Real.exp (τ₂ ^ 3 / 12) *
              Real.exp (-(S * T.2 / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * T.2 ^ 2)) := by
          rw [hL, hR]; congr 1; rw [hS]; field_simp; ring
        simp only [div_eq_mul_inv] at hexp ⊢
        linear_combination ((2 * √(π * τ₁))⁻¹ * (2 * √(π * τ₂))⁻¹) * hexp
    _ = _ := by
        rw [hμT, integral_prod_mul (fun a => Real.exp (-S * a))
          (fun t => (Real.exp (τ₁ ^ 3 / 12) / (2 * √(π * τ₁))) *
            (Real.exp (τ₂ ^ 3 / 12) / (2 * √(π * τ₂))) *
            Real.exp (-(S * t / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * t ^ 2)),
          integral_exp_mul_Ioi (by linarith : -S < 0) 0, integral_const_mul]
        generalize (∫ t in Ioi (0:ℝ),
          Real.exp (-(S * t / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * t ^ 2)) = J
        simp only [mul_zero, Real.exp_zero]
        field_simp

/-! ### The connected two-point function and its small-coupling limit -/

/-- Connected two-point thermal moment of the Airy point process in edge coordinates:
`⟨Z(τ₁)Z(τ₂)⟩_c = ∫ e^{(τ₁+τ₂)x} K(x,x) dx − ∫∫ e^{τ₁x+τ₂y} K(x,y)² dx dy`. -/
def airyTwoPointConn (τ₁ τ₂ : ℝ) : ℝ :=
  (∫ x : ℝ, Real.exp ((τ₁ + τ₂) * x) * airyKernel x x) -
    ∫ p : ℝ × ℝ, Real.exp (τ₁ * p.1 + τ₂ * p.2) * airyKernel p.1 p.2 ^ 2

theorem airyTwoPointConn_eq {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
    airyTwoPointConn τ₁ τ₂ =
      Real.exp ((τ₁ + τ₂) ^ 3 / 12) / (2 * √π * (τ₁ + τ₂) ^ ((3 : ℝ) / 2)) -
      2 / (τ₁ + τ₂) * (Real.exp (τ₁ ^ 3 / 12) / (2 * √(π * τ₁))) *
        (Real.exp (τ₂ ^ 3 / 12) / (2 * √(π * τ₂))) *
        ∫ t in Ioi (0:ℝ),
          Real.exp (-((τ₁ + τ₂) * t / 2) - (1 / (4 * τ₁) + 1 / (4 * τ₂)) * t ^ 2) := by
  unfold airyTwoPointConn
  rw [integral_exp_mul_airyKernel_diag (by positivity), integral_exp_mul_airyKernel_sq h₁ h₂]

/-- The paper's cylinder amplitude `⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c`, with `τ_i = β_i (2/u)^{2/3}`. -/
def airyCylinder (β₁ β₂ u : ℝ) : ℝ :=
  airyTwoPointConn (β₁ * (2 / u) ^ ((2 : ℝ) / 3)) (β₂ * (2 / u) ^ ((2 : ℝ) / 3))

lemma integral_mul_exp_neg_mul_sq_Ioi {k : ℝ} (hk : 0 < k) :
    ∫ r in Ioi (0:ℝ), r * Real.exp (-k * r ^ 2) = 1 / (2 * k) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r => -Real.exp (-k * r ^ 2) / (2 * k))
      (r * Real.exp (-k * r ^ 2)) r := by
    intro r
    have := (((hasDerivAt_pow 2 r).const_mul (-k)).exp.neg).div_const (2 * k)
    convert this using 1
    field_simp; ring
  have hint' : IntegrableOn (fun r => r * Real.exp (-k * r ^ 2)) (Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq hk).integrableOn
  have hint : IntegrableOn (fun r => -Real.exp (-k * r ^ 2) / (2 * k)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hk).neg.div_const _).integrableOn
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun r _ => hd r) hint' hint
  have hc : Continuous (fun r : ℝ => -Real.exp (-k * r ^ 2) / (2 * k)) := by fun_prop
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt (fun r _ => hd r) hint' hlim]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
  ring

section Limit

variable {β₁ β₂ : ℝ}

/-- `j(ε) = ∫_0^∞ exp(−(β₁+β₂) ε r/2 − (1/(4β₁) + 1/(4β₂)) r²) dr`. -/
def cylJ (β₁ β₂ ε : ℝ) : ℝ :=
  ∫ r in Ioi (0:ℝ), Real.exp (-((β₁ + β₂) * ε * r / 2) - (1 / (4 * β₁) + 1 / (4 * β₂)) * r ^ 2)

lemma hasDerivAt_cylJ (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    HasDerivAt (cylJ β₁ β₂) (-((β₁ + β₂) / 2) * (1 / (2 * (1 / (4 * β₁) + 1 / (4 * β₂))))) 0 := by
  set σ := β₁ + β₂ with hσ
  set k := 1 / (4 * β₁) + 1 / (4 * β₂) with hk
  have hσ0 : 0 < σ := by positivity
  have hk0 : 0 < k := by positivity
  have hF0 : IntegrableOn (fun r => Real.exp (-(σ * 0 * r / 2) - k * r ^ 2)) (Ioi 0) := by
    refine ((integrable_exp_neg_mul_sq hk0).integrableOn).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    simp only; congr 1; ring
  have hbound_int : Integrable (fun r => σ / 2 * Real.exp (0 + (1 + σ / 2) * |r| - k * r ^ 2))
      (volume.restrict (Ioi 0)) :=
    ((integrable_exp_quad hk0 0 (1 + σ / 2)).const_mul (σ / 2)).integrableOn
  have hbound : ∀ᵐ r ∂(volume.restrict (Ioi (0:ℝ))), ∀ ε ∈ Metric.ball (0:ℝ) 1,
      ‖-(σ * r / 2) * Real.exp (-(σ * ε * r / 2) - k * r ^ 2)‖ ≤
        σ / 2 * Real.exp (0 + (1 + σ / 2) * |r| - k * r ^ 2) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
    intro ε hε
    have hr0 : 0 < r := hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    have hε' : -1 < ε := by linarith [neg_abs_le ε]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hr0,
      abs_of_pos (by positivity : 0 < σ * r / 2)]
    have hre : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have he : Real.exp (-(σ * ε * r / 2) - k * r ^ 2) ≤ Real.exp (σ / 2 * r - k * r ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_pos (mul_pos hσ0 hr0) (by linarith : (0:ℝ) < 1 + ε)])
    calc σ * r / 2 * Real.exp (-(σ * ε * r / 2) - k * r ^ 2)
        = σ / 2 * (r * Real.exp (-(σ * ε * r / 2) - k * r ^ 2)) := by ring
      _ ≤ σ / 2 * (Real.exp r * Real.exp (σ / 2 * r - k * r ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hre he (Real.exp_pos _).le (Real.exp_pos _).le
      _ = σ / 2 * Real.exp (0 + (1 + σ / 2) * r - k * r ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  have hdiff : ∀ᵐ r ∂(volume.restrict (Ioi (0:ℝ))), ∀ ε ∈ Metric.ball (0:ℝ) 1,
      HasDerivAt (fun ε => Real.exp (-(σ * ε * r / 2) - k * r ^ 2))
        (-(σ * r / 2) * Real.exp (-(σ * ε * r / 2) - k * r ^ 2)) ε := by
    refine Eventually.of_forall fun r ε _ => ?_
    have h1 : HasDerivAt (fun ε : ℝ => -(σ * ε * r / 2) - k * r ^ 2) (-(σ * r / 2)) ε :=
      ((((hasDerivAt_id ε).const_mul σ).mul_const r).div_const 2).neg.sub_const
        (k * r ^ 2) |>.congr_deriv (by ring)
    exact h1.exp.congr_deriv (by ring)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun ε r => Real.exp (-(σ * ε * r / 2) - k * r ^ 2))
    (F' := fun ε r => -(σ * r / 2) * Real.exp (-(σ * ε * r / 2) - k * r ^ 2))
    (Metric.ball_mem_nhds (0:ℝ) one_pos)
    (Eventually.of_forall fun ε => (by fun_prop : Continuous
      (fun r => Real.exp (-(σ * ε * r / 2) - k * r ^ 2))).aestronglyMeasurable)
    hF0 (by fun_prop : Continuous
      (fun r => -(σ * r / 2) * Real.exp (-(σ * 0 * r / 2) - k * r ^ 2))).aestronglyMeasurable
    hbound hbound_int hdiff
  have hval : ∫ r in Ioi (0:ℝ), -(σ * r / 2) * Real.exp (-(σ * 0 * r / 2) - k * r ^ 2) =
      -(σ / 2) * (1 / (2 * k)) := by
    rw [← integral_mul_exp_neg_mul_sq_Ioi hk0, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    ring_nf
  rw [hval] at key
  exact key.2

lemma cylJ_zero (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    cylJ β₁ β₂ 0 = √π * (2 * √β₁ * √β₂) / √(β₁ + β₂) / 2 := by
  unfold cylJ
  have e : ∀ r : ℝ, Real.exp (-((β₁ + β₂) * 0 * r / 2) - (1 / (4 * β₁) + 1 / (4 * β₂)) * r ^ 2) =
      Real.exp (-(1 / (4 * β₁) + 1 / (4 * β₂)) * r ^ 2) := by
    intro r; congr 1; ring
  simp_rw [e]
  rw [integral_gaussian_Ioi]
  congr 1
  have hπk : π / (1 / (4 * β₁) + 1 / (4 * β₂)) = π * (4 * β₁ * β₂) / (β₁ + β₂) := by
    field_simp; ring
  rw [hπk, Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The rescaled cylinder `F(ε) = a e^{A ε²} − b e^{B ε²} j(ε)`; `airyCylinder = F(2/u)/(2/u)`. -/
def cylF (β₁ β₂ ε : ℝ) : ℝ :=
  1 / (2 * √π * (β₁ + β₂) * √(β₁ + β₂)) * Real.exp ((β₁ + β₂) ^ 3 / 12 * ε ^ 2) -
    1 / (2 * π * (β₁ + β₂) * (√β₁ * √β₂)) * Real.exp ((β₁ ^ 3 + β₂ ^ 3) / 12 * ε ^ 2) *
      cylJ β₁ β₂ ε

lemma cylF_zero (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) : cylF β₁ β₂ 0 = 0 := by
  unfold cylF
  rw [cylJ_zero hβ₁ hβ₂]
  have hπ : π = √π ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have h1 : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : 0 < √β₁ := Real.sqrt_pos.mpr hβ₁
  have h3 : 0 < √β₂ := Real.sqrt_pos.mpr hβ₂
  have h4 : 0 < √(β₁ + β₂) := Real.sqrt_pos.mpr (by positivity)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
    mul_one]
  generalize √π = p at hπ h1 ⊢
  rw [hπ]
  field_simp
  ring

lemma hasDerivAt_cylF (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    HasDerivAt (cylF β₁ β₂) (√β₁ * √β₂ / (2 * π * (β₁ + β₂))) 0 := by
  have hJ := hasDerivAt_cylJ hβ₁ hβ₂
  have hA : HasDerivAt (fun ε : ℝ => Real.exp ((β₁ + β₂) ^ 3 / 12 * ε ^ 2)) 0 0 := by
    convert ((hasDerivAt_pow 2 (0:ℝ)).const_mul ((β₁ + β₂) ^ 3 / 12)).exp using 1; simp
  have hB : HasDerivAt (fun ε : ℝ => Real.exp ((β₁ ^ 3 + β₂ ^ 3) / 12 * ε ^ 2)) 0 0 := by
    convert ((hasDerivAt_pow 2 (0:ℝ)).const_mul ((β₁ ^ 3 + β₂ ^ 3) / 12)).exp using 1; simp
  have := (hA.const_mul (1 / (2 * √π * (β₁ + β₂) * √(β₁ + β₂)))).sub
    ((hB.const_mul (1 / (2 * π * (β₁ + β₂) * (√β₁ * √β₂)))).mul hJ)
  unfold cylF
  convert this using 1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
    mul_one, zero_mul, zero_add]
  obtain ⟨s₁, hs₁, rfl⟩ : ∃ s, 0 < s ∧ β₁ = s ^ 2 :=
    ⟨√β₁, Real.sqrt_pos.mpr hβ₁, (Real.sq_sqrt hβ₁.le).symm⟩
  obtain ⟨s₂, hs₂, rfl⟩ : ∃ s, 0 < s ∧ β₂ = s ^ 2 :=
    ⟨√β₂, Real.sqrt_pos.mpr hβ₂, (Real.sq_sqrt hβ₂.le).symm⟩
  rw [Real.sqrt_sq hs₁.le, Real.sqrt_sq hs₂.le]
  have h4 : 0 < √(s₁ ^ 2 + s₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  ring

/-- Scaling form: for `w > 0`, `⟨Z(β₁ w) Z(β₂ w)⟩_c = F(w^{3/2}) / w^{3/2}`. -/
lemma airyTwoPointConn_scale (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {w : ℝ} (hw : 0 < w) :
    airyTwoPointConn (β₁ * w) (β₂ * w) = cylF β₁ β₂ (w * √w) / (w * √w) := by
  rw [airyTwoPointConn_eq (by positivity) (by positivity)]
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ w = s ^ 2 :=
    ⟨√w, Real.sqrt_pos.mpr hw, (Real.sq_sqrt hw.le).symm⟩
  rw [Real.sqrt_sq hs.le]
  -- substitution  in the Gaussian integral
  have hJ : ∫ t in Ioi (0:ℝ), Real.exp (-((β₁ * s ^ 2 + β₂ * s ^ 2) * t / 2) -
      (1 / (4 * (β₁ * s ^ 2)) + 1 / (4 * (β₂ * s ^ 2))) * t ^ 2) =
        s * cylJ β₁ β₂ (s ^ 2 * s) := by
    have h := integral_comp_mul_left_Ioi (fun t => Real.exp (-((β₁ * s ^ 2 + β₂ * s ^ 2) * t / 2) -
      (1 / (4 * (β₁ * s ^ 2)) + 1 / (4 * (β₂ * s ^ 2))) * t ^ 2)) 0 hs
    rw [mul_zero, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hs.ne'] at h
    unfold cylJ
    rw [← h]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    congr 1
    field_simp
  rw [hJ]
  unfold cylF
  have hrp : (β₁ * s ^ 2 + β₂ * s ^ 2) ^ ((3 : ℝ) / 2) =
      (β₁ + β₂) * s ^ 2 * (√(β₁ + β₂) * s) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, show β₁ * s ^ 2 + β₂ * s ^ 2 = (β₁ + β₂) * s ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have hexpA : Real.exp ((β₁ * s ^ 2 + β₂ * s ^ 2) ^ 3 / 12) =
      Real.exp ((β₁ + β₂) ^ 3 / 12 * (s ^ 2 * s) ^ 2) := by
    congr 1; ring
  have hexpB : Real.exp ((β₁ * s ^ 2) ^ 3 / 12) * Real.exp ((β₂ * s ^ 2) ^ 3 / 12) =
      Real.exp ((β₁ ^ 3 + β₂ ^ 3) / 12 * (s ^ 2 * s) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexpB' : Real.exp ((β₁ ^ 3 + β₂ ^ 3) / 12 * (s ^ 2 * s) ^ 2) =
      Real.exp ((β₁ * s ^ 2) ^ 3 / 12) * Real.exp ((β₂ * s ^ 2) ^ 3 / 12) := hexpB.symm
  rw [hrp, hexpA, hexpB', Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_mul hβ₁.le, Real.sqrt_mul hβ₂.le, Real.sqrt_sq hs.le]
  obtain ⟨s₁, hs₁, rfl⟩ : ∃ s, 0 < s ∧ β₁ = s ^ 2 :=
    ⟨√β₁, Real.sqrt_pos.mpr hβ₁, (Real.sq_sqrt hβ₁.le).symm⟩
  obtain ⟨s₂, hs₂, rfl⟩ : ∃ s, 0 < s ∧ β₂ = s ^ 2 :=
    ⟨√β₂, Real.sqrt_pos.mpr hβ₂, (Real.sq_sqrt hβ₂.le).symm⟩
  rw [Real.sqrt_sq hs₁.le, Real.sqrt_sq hs₂.le]
  have hπ : π = √π ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have h1 : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have h4 : 0 < √(s₁ ^ 2 + s₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  generalize √π = p at hπ h1 ⊢
  rw [hπ]
  field_simp

/-- **Leading cylinder** (paper, after eq:AiryDisk): as `u → ∞`,
`⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c → √(β₁β₂) / (2π(β₁+β₂))`, the double-trumpet amplitude. -/
theorem tendsto_airyCylinder (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Tendsto (fun u => airyCylinder β₁ β₂ u) atTop
      (𝓝 (√(β₁ * β₂) / (2 * π * (β₁ + β₂)))) := by
  have hslope := (hasDerivAt_cylF hβ₁ hβ₂).tendsto_slope_zero_right
  rw [Real.sqrt_mul hβ₁.le]
  have hε : Tendsto (fun u : ℝ => 2 / u) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_const_nhds.div_atTop tendsto_id
    · filter_upwards [eventually_gt_atTop 0] with u hu
      exact div_pos two_pos hu
  refine (hslope.comp hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  simp only [Function.comp_apply, zero_add, cylF_zero hβ₁ hβ₂, sub_zero, smul_eq_mul]
  unfold airyCylinder
  have h2u : 0 < 2 / u := by positivity
  set w := (2 / u) ^ ((2 : ℝ) / 3) with hw_def
  have hw : 0 < w := Real.rpow_pos_of_pos h2u _
  have hww : w * √w = 2 / u := by
    have : w ^ ((3 : ℝ) / 2) = 2 / u := by
      rw [hw_def, ← Real.rpow_mul h2u.le]; norm_num
    rw [← this, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hw, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [airyTwoPointConn_scale hβ₁ hβ₂ hw, hww]
  ring

end Limit

end MellinAveraging.Airy

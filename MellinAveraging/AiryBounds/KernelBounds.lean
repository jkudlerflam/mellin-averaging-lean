import MellinAveraging.AiryBounds.LeftTail
import MellinAveraging.Airy.Kernel

/-!
# Bounds on the Airy density `K_Ai(x, x)` and global bounds on `Ai`, `Ai'`

`airyKernel` is `K_Ai(x,y) = ∫_0^∞ Ai(x+t) Ai(y+t) dt` from `MellinAveraging/Airy/Kernel.lean`,
with `airyKernel_diag : K(x,x) = Ai'(x)² − x Ai(x)²`.

* `airyKernel_diag_nonneg`: `0 ≤ K(x,x)`;
* `airyKernel_diag_le_exp`: for every `c > 0`, `K(x,x) ≤ e^{2c³/3 − 2cx}/(8π c²)`;
* `airyKernel_diag_le_decay` (`c = √x`): `K(x,x) ≤ e^{−(4/3)x^{3/2}}/(8π x)` for `x > 0`;
* `airyKernel_diag_le_right`: `K(x,x) ≤ (e²/(8π)) e^{−(4/3)x^{3/2}}` for `x ≥ 0`;
* `airyKernel_diag_le_left`: `K(x,x) ≤ C √(1+|x|)` for `x ≤ 0`;
* `airyKernel_diag_le`: `K(x,x) ≤ C √(1+|x|)` for all `x`;
* `abs_airyKernel_le`: `|K(x,y)| ≤ (K(x,x) + K(y,y))/2`;
* integrability: `integrableOn_airyKernel_diag_Ioi` (`K(x,x)` on `(a, ∞)`),
  `integrable_exp_mul_airyKernel_diag` (`e^{τx} K(x,x)`, `τ > 0`),
  `integrable_rpow_mul_airyKernel_diag` (`(1+|x|)^{−p} K(x,x)`, `p > 3/2`);
* global: `sqrt_mul_Ai_sq_le`, `Ai'_sq_le`, `abs_Ai_le_rpow`, `abs_Ai'_le_rpow`:
  `|Ai x| ≤ C (1+|x|)^{−1/4}`, `|Ai' x| ≤ C (1+|x|)^{1/4}` on all of `ℝ`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real

namespace MellinAveraging.AiryBounds

open MellinAveraging.Airy

/-! ### Global bounds on `Ai` and `Ai'` -/

/-- `√(1+|x|) Ai(x)² ≤ C` on all of `ℝ`. -/
theorem sqrt_mul_Ai_sq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, √(1 + |x|) * Ai x ^ 2 ≤ C := by
  obtain ⟨C, hC, h⟩ := sqrt_mul_Ai_sq_le_left
  set a₀ := Real.exp (1 / 3) / (2 * √π) with ha₀
  refine ⟨C + a₀ ^ 2, by positivity, fun x => ?_⟩
  rcases le_total x 0 with hx | hx
  · have := h x hx; nlinarith [sq_nonneg a₀]
  · have hA := abs_Ai_le one_pos x
    rw [one_pow, one_mul, mul_one, show (1:ℝ) / 3 - x = 1 / 3 + -x by ring, Real.exp_add] at hA
    have h1 : √(1 + |x|) ≤ Real.exp x := by
      rw [abs_of_nonneg hx]
      calc √(1 + x) ≤ 1 + x := by
            rw [Real.sqrt_le_left (by linarith)]; nlinarith
        _ ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h2 : Ai x ^ 2 ≤ (a₀ * Real.exp (-x)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA.trans (le_of_eq (by rw [ha₀]; ring))) 2
    have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have he' : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc √(1 + |x|) * Ai x ^ 2 ≤ Real.exp x * (a₀ * Real.exp (-x)) ^ 2 := by gcongr
      _ = a₀ ^ 2 * (Real.exp x * Real.exp (-x)) * Real.exp (-x) := by ring
      _ ≤ a₀ ^ 2 * 1 * 1 := by rw [he]; gcongr
      _ ≤ C + a₀ ^ 2 := by linarith

/-- `Ai'(x)² ≤ C √(1+|x|)` on all of `ℝ`. -/
theorem Ai'_sq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, Ai' x ^ 2 ≤ C * √(1 + |x|) := by
  obtain ⟨C, hC, h⟩ := Ai'_sq_le_left
  set b₀ := Real.exp (1 / 3) * (√π + 1) / (2 * π) with hb₀
  refine ⟨C + b₀ ^ 2, by positivity, fun x => ?_⟩
  have h1 : 1 ≤ √(1 + |x|) := Real.one_le_sqrt.mpr (by linarith [abs_nonneg x])
  rcases le_total x 0 with hx | hx
  · have := h x hx
    have : 0 ≤ b₀ ^ 2 * √(1 + |x|) := by positivity
    nlinarith
  · have hA := abs_Ai'_le_exp one_pos x
    rw [one_pow, one_mul, mul_one, div_one] at hA
    have hA' : |Ai' x| ≤ b₀ := by
      refine hA.trans ?_
      rw [hb₀]; gcongr; linarith
    have h2 : Ai' x ^ 2 ≤ b₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA' 2
    calc Ai' x ^ 2 ≤ b₀ ^ 2 * 1 := by rw [mul_one]; exact h2
      _ ≤ (C + b₀ ^ 2) * √(1 + |x|) := by gcongr; linarith

/-- **Global bound on `Ai`**: `|Ai x| ≤ C (1+|x|)^{−1/4}`. -/
theorem abs_Ai_le_rpow :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |Ai x| ≤ C * (1 + |x|) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, _, h⟩ := sqrt_mul_Ai_sq_le
  exact ⟨√C, Real.sqrt_nonneg _, fun x =>
    abs_le_of_sqrt_mul_sq_le (by linarith [abs_nonneg x]) (h x)⟩

/-- **Global bound on `Ai'`**: `|Ai' x| ≤ C (1+|x|)^{1/4}`. -/
theorem abs_Ai'_le_rpow :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |Ai' x| ≤ C * (1 + |x|) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := Ai'_sq_le
  exact ⟨√C, Real.sqrt_nonneg _, fun x =>
    abs_le_of_sq_le_mul_sqrt (by linarith [abs_nonneg x]) hC (h x)⟩

/-! ### The Airy density `K(x,x)` -/

theorem airyKernel_diag_nonneg (x : ℝ) : 0 ≤ airyKernel x x :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_self_nonneg _

theorem continuous_airyKernel_diag : Continuous (fun x => airyKernel x x) := by
  simp_rw [airyKernel_diag]; fun_prop

/-- For every `c > 0`: `K(x,x) ≤ e^{2c³/3 − 2cx}/(8π c²)`. -/
theorem airyKernel_diag_le_exp {c : ℝ} (hc : 0 < c) (x : ℝ) :
    airyKernel x x ≤ Real.exp (2 * c ^ 3 / 3 - 2 * c * x) / (8 * π * c ^ 2) := by
  set K := Real.exp (2 * c ^ 3 / 3 - 2 * c * x) / (4 * π * c) with hK
  have hb : ∀ t, Ai (x + t) * Ai (x + t) ≤ K * Real.exp (-(2 * c) * t) := by
    intro t
    have h := abs_Ai_le hc (x + t)
    have e1 : Ai (x + t) * Ai (x + t) = |Ai (x + t)| ^ 2 := by rw [sq_abs]; ring
    have hs : √(π * c) ^ 2 = π * c := Real.sq_sqrt (by positivity)
    rw [e1]
    calc |Ai (x + t)| ^ 2 ≤ (Real.exp (c ^ 3 / 3 - c * (x + t)) / (2 * √(π * c))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = Real.exp (c ^ 3 / 3 - c * (x + t)) * Real.exp (c ^ 3 / 3 - c * (x + t)) /
            (4 * √(π * c) ^ 2) := by ring
      _ = K * Real.exp (-(2 * c) * t) := by
          rw [hs, ← Real.exp_add, hK, div_mul_eq_mul_div, ← Real.exp_add,
            show c ^ 3 / 3 - c * (x + t) + (c ^ 3 / 3 - c * (x + t)) =
              2 * c ^ 3 / 3 - 2 * c * x + -(2 * c) * t by ring]
          ring
  have hg : IntegrableOn (fun t => K * Real.exp (-(2 * c) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 2 * c)).const_mul K
  unfold airyKernel
  calc ∫ t in Ioi (0:ℝ), Ai (x + t) * Ai (x + t)
      ≤ ∫ t in Ioi (0:ℝ), K * Real.exp (-(2 * c) * t) :=
        setIntegral_mono (integrableOn_Ai_mul_Ai x x) hg hb
    _ = K / (2 * c) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0]
        simp only [mul_zero, Real.exp_zero]
        rw [neg_div_neg_eq]; ring
    _ = _ := by rw [hK, div_div]; congr 1; ring

/-- **Sharp right tail of the density**: `K(x,x) ≤ e^{−(4/3)x^{3/2}}/(8π x)` for `x > 0`. -/
theorem airyKernel_diag_le_decay {x : ℝ} (hx : 0 < x) :
    airyKernel x x ≤ Real.exp (-(4 / 3) * x * √x) / (8 * π * x) := by
  have h := airyKernel_diag_le_exp (Real.sqrt_pos.mpr hx) x
  have e1 : 2 * (√x) ^ 3 / 3 - 2 * √x * x = -(4 / 3) * x * √x := by
    rw [sqrt_pow_three hx.le]; ring
  rwa [e1, Real.sq_sqrt hx.le] at h

/-- **Right tail of the density**: `K(x,x) ≤ (e²/(8π)) e^{−(4/3)x^{3/2}}` for `x ≥ 0`. -/
theorem airyKernel_diag_le_right {x : ℝ} (hx : 0 ≤ x) :
    airyKernel x x ≤ Real.exp 2 / (8 * π) * Real.exp (-(4 / 3) * x * √x) := by
  have hE := Real.exp_pos (-(4 / 3) * x * √x)
  rcases le_total 1 x with hx1 | hx1
  · refine (airyKernel_diag_le_decay (by linarith)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have : Real.exp 2 / (8 * π) * Real.exp (-(4 / 3) * x * √x) * (8 * π * x) =
        Real.exp 2 * x * Real.exp (-(4 / 3) * x * √x) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
    rw [this]
    have h3 : 1 ≤ Real.exp 2 * x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hE.le]
  · refine (airyKernel_diag_le_exp one_pos x).trans ?_
    simp only [one_pow, mul_one]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    gcongr
    have hs : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
    nlinarith [Real.sqrt_nonneg x]

/-- **Left tail of the density**: `K(x,x) ≤ C √(1+|x|)` for `x ≤ 0`. -/
theorem airyKernel_diag_le_left :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≤ 0 → airyKernel x x ≤ C * √(1 + |x|) := by
  obtain ⟨C, hC, h⟩ := airyDensity_le_left
  exact ⟨C, hC, fun x hx => by rw [airyKernel_diag]; exact h x hx⟩

/-- **Global density bound**: `K(x,x) ≤ C √(1+|x|)` for all `x`. -/
theorem airyKernel_diag_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, airyKernel x x ≤ C * √(1 + |x|) := by
  obtain ⟨C, hC, h⟩ := airyKernel_diag_le_left
  refine ⟨C + Real.exp 2 / (8 * π), by positivity, fun x => ?_⟩
  have h1 : 1 ≤ √(1 + |x|) := Real.one_le_sqrt.mpr (by linarith [abs_nonneg x])
  have hD : 0 ≤ Real.exp 2 / (8 * π) := by positivity
  rcases le_total x 0 with hx | hx
  · have := h x hx
    nlinarith [mul_nonneg hD (Real.sqrt_nonneg (1 + |x|))]
  · have h2 := airyKernel_diag_le_right hx
    have h3 : Real.exp (-(4 / 3) * x * √x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := Real.sqrt_nonneg x; nlinarith)
    have h4 : airyKernel x x ≤ Real.exp 2 / (8 * π) := by nlinarith
    nlinarith [mul_nonneg hC (Real.sqrt_nonneg (1 + |x|)), mul_le_mul_of_nonneg_left h1 hD]

/-- `|K(x,y)| ≤ (K(x,x) + K(y,y))/2`. -/
theorem abs_airyKernel_le (x y : ℝ) :
    |airyKernel x y| ≤ (airyKernel x x + airyKernel y y) / 2 := by
  have hint : IntegrableOn
      (fun t => (Ai (x + t) * Ai (x + t) + Ai (y + t) * Ai (y + t)) / 2) (Ioi 0) :=
    ((integrableOn_Ai_mul_Ai x x).add (integrableOn_Ai_mul_Ai y y)).div_const 2
  unfold airyKernel
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun t => ?_)).trans
    (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|Ai (x + t)| - |Ai (y + t)|), sq_abs (Ai (x + t)),
      sq_abs (Ai (y + t))]
  · rw [integral_div, integral_add (integrableOn_Ai_mul_Ai x x) (integrableOn_Ai_mul_Ai y y)]

/-! ### Integrability -/

/-- `K(x,x)` is integrable on every `(a, ∞)` (finitely many Airy points above `a`). -/
theorem integrableOn_airyKernel_diag_Ioi (a : ℝ) :
    IntegrableOn (fun x => airyKernel x x) (Ioi a) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi a two_pos).const_mul
    (Real.exp (2 / 3) / (8 * π))) continuous_airyKernel_diag.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (airyKernel_diag_nonneg x)]
  refine (airyKernel_diag_le_exp one_pos x).trans (le_of_eq ?_)
  simp only [one_pow, mul_one]
  rw [show (2:ℝ) / 3 - 2 * x = 2 / 3 + -2 * x by ring, Real.exp_add]
  ring

/-- `x ↦ e^{τx} K(x,x)` is integrable on `ℝ` for `τ > 0`. -/
theorem integrable_exp_mul_airyKernel_diag {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x => Real.exp (τ * x) * airyKernel x x) := by
  set C₁ := Real.exp (2 * τ ^ 3 / 3) / (8 * π * τ ^ 2) with hC₁
  set C₂ := Real.exp (2 * (τ / 4) ^ 3 / 3) / (8 * π * (τ / 4) ^ 2) with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine integrable_of_abs_le_exp_neg_abs
    ((by fun_prop : Continuous fun x => Real.exp (τ * x)).mul continuous_airyKernel_diag)
    (half_pos hτ) (A := C₁ + C₂) fun x => ?_
  have hpos : 0 ≤ Real.exp (τ * x) * airyKernel x x :=
    mul_nonneg (Real.exp_pos _).le (airyKernel_diag_nonneg x)
  rw [abs_of_nonneg hpos]
  rcases le_total 0 x with hx | hx
  · have h := airyKernel_diag_le_exp hτ x
    calc Real.exp (τ * x) * airyKernel x x
        ≤ Real.exp (τ * x) * (Real.exp (2 * τ ^ 3 / 3 - 2 * τ * x) / (8 * π * τ ^ 2)) := by
          gcongr
      _ = C₁ * Real.exp (-(τ * x)) := by
          rw [hC₁, mul_div_assoc', ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
          congr 2; ring
      _ ≤ (C₁ + C₂) * Real.exp (-(τ / 2 * |x|)) := by
          rw [abs_of_nonneg hx]
          apply mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
            (by positivity)
  · have h := airyKernel_diag_le_exp (by positivity : 0 < τ / 4) x
    calc Real.exp (τ * x) * airyKernel x x
        ≤ Real.exp (τ * x) * (Real.exp (2 * (τ / 4) ^ 3 / 3 - 2 * (τ / 4) * x) /
            (8 * π * (τ / 4) ^ 2)) := by gcongr
      _ = C₂ * Real.exp (-(τ / 2 * |x|)) := by
          rw [hC₂, abs_of_nonpos hx, mul_div_assoc', ← Real.exp_add, div_mul_eq_mul_div,
            ← Real.exp_add]
          congr 2; ring
      _ ≤ (C₁ + C₂) * Real.exp (-(τ / 2 * |x|)) := by gcongr; linarith

/-- `x ↦ (1+|x|)^{−p} K(x,x)` is integrable on `ℝ` for `p > 3/2`. -/
theorem integrable_rpow_mul_airyKernel_diag {p : ℝ} (hp : 3 / 2 < p) :
    Integrable (fun x => (1 + |x|) ^ (-p) * airyKernel x x) := by
  obtain ⟨C, hC, h⟩ := airyKernel_diag_le
  have hint : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(p - 1 / 2))) :=
    integrable_one_add_norm (by rw [Module.finrank_self]; push_cast; linarith)
  refine (hint.const_mul C).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((by fun_prop : Continuous (fun x : ℝ => 1 + |x|)).rpow_const
      (fun x => Or.inl (by positivity))).mul continuous_airyKernel_diag |>.aestronglyMeasurable
  · have h1 : 0 < 1 + |x| := by positivity
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1.le _) (airyKernel_diag_nonneg x))]
    have hs : √(1 + |x|) = (1 + |x|) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    calc (1 + |x|) ^ (-p) * airyKernel x x ≤ (1 + |x|) ^ (-p) * (C * √(1 + |x|)) := by
          gcongr; exact h x
      _ = C * ((1 + |x|) ^ (-p) * (1 + |x|) ^ (1 / 2 : ℝ)) := by rw [hs]; ring
      _ = C * (1 + |x|) ^ (-(p - 1 / 2)) := by
          rw [← Real.rpow_add h1]; congr 2; ring

end MellinAveraging.AiryBounds

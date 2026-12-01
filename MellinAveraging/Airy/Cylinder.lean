import MellinAveraging.Airy.TwoPoint

/-!
# The Airy cylinder in closed form

* `erf`: the error function `erf x = (2/√π) ∫_0^x e^{−t²} dt` (same definition as
  `PlateauDefect.erf`).
* `cyl_erf_identity`: for `S, P > 0`,
  `D(S) − (2/S) e^{(S³−3SP)/12}/(4π√P) ∫_0^∞ e^{−St/2 − S t²/(4P)} dt = D(S) erf(√(SP)/2)`,
  `D(S) = e^{S³/12}/(2√π S^{3/2})` (complete the square; Gaussian tail).
* `airyTwoPointConn_eq_erf`: `⟨Z(τ₁)Z(τ₂)⟩_c = D(τ₁+τ₂) · erf(√((τ₁+τ₂)τ₁τ₂)/2)` (Okounkov).
* `airyCylinder_eq_erf`: in the paper's variables,
  `⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c = ⟨Z_Ai(β₁+β₂;u)⟩ · erf(√((β₁+β₂)β₁β₂)/u)`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real

namespace MellinAveraging.Airy

/-- The error function `erf x = (2/√π) ∫_0^x e^{−t²} dt`. -/
def erf (x : ℝ) : ℝ := 2 / √π * ∫ t in (0:ℝ)..x, Real.exp (-t ^ 2)

lemma integrableOn_gauss_Ioi (a : ℝ) : IntegrableOn (fun w : ℝ => Real.exp (-w ^ 2)) (Ioi a) := by
  have := (integrable_exp_neg_mul_sq one_pos).integrableOn (s := Ioi a)
  simpa using this

/-- Gaussian tail: `∫_z^∞ e^{−w²} dw = (√π/2)(1 − erf z)` for `z ≥ 0`. -/
lemma integral_Ioi_gauss_tail {z : ℝ} (hz : 0 ≤ z) :
    ∫ w in Ioi z, Real.exp (-w ^ 2) = √π / 2 * (1 - erf z) := by
  have htot : ∫ w in Ioi (0:ℝ), Real.exp (-w ^ 2) = √π / 2 := by
    have := integral_gaussian_Ioi 1
    simpa using this
  have hsplit : ∫ w in Ioi (0:ℝ), Real.exp (-w ^ 2) =
      (∫ w in Ioc (0:ℝ) z, Real.exp (-w ^ 2)) + ∫ w in Ioi z, Real.exp (-w ^ 2) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_gauss_Ioi 0).mono_set Ioc_subset_Ioi_self) (integrableOn_gauss_Ioi z),
      Ioc_union_Ioi_eq_Ioi hz]
  rw [← intervalIntegral.integral_of_le hz, htot] at hsplit
  unfold erf
  have hπ : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  linarith

/-- `∫_0^∞ e^{−St/2 − S t²/(4P)} dt = e^{SP/4} (2√P/√S) (√π/2)(1 − erf(√(SP)/2))`. -/
theorem integral_exp_lin_quad {S P : ℝ} (hS : 0 < S) (hP : 0 < P) :
    ∫ t in Ioi (0:ℝ), Real.exp (-(S * t / 2) - S / (4 * P) * t ^ 2) =
      Real.exp (S * P / 4) * (2 * √P / √S) * (√π / 2 * (1 - erf (√(S * P) / 2))) := by
  set κ := S / (4 * P) with hκ
  have hκ0 : 0 < κ := by positivity
  have e1 : ∀ t : ℝ, Real.exp (-(S * t / 2) - κ * t ^ 2) =
      Real.exp (S * P / 4) * Real.exp (-κ * (t + P) ^ 2) := by
    intro t; rw [← Real.exp_add]; congr 1; rw [hκ]; field_simp; ring
  simp_rw [e1]
  rw [integral_const_mul]
  have e2 : ∫ t in Ioi (0:ℝ), Real.exp (-κ * (t + P) ^ 2) =
      ∫ y in Ioi P, Real.exp (-κ * y ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self
        (fun y => (Ioi P).indicator (fun y => Real.exp (-κ * y ^ 2)) y) P]
    congr 1; funext t
    simp only [indicator, mem_Ioi]
    by_cases h : 0 < t
    · simp [h, show P < t + P by linarith]
    · simp [h, show ¬ P < t + P by linarith]
  rw [e2]
  have hsκ : 0 < √κ := Real.sqrt_pos.mpr hκ0
  have e3 := integral_comp_mul_left_Ioi (fun w => Real.exp (-w ^ 2)) P hsκ
  have e4 : ∀ y : ℝ, Real.exp (-(√κ * y) ^ 2) = Real.exp (-κ * y ^ 2) := by
    intro y; congr 1; rw [mul_pow, Real.sq_sqrt hκ0.le]; ring
  simp only [e4, smul_eq_mul] at e3
  rw [e3]
  have hsS : 0 < √S := Real.sqrt_pos.mpr hS
  have hsP : 0 < √P := Real.sqrt_pos.mpr hP
  have hk : √κ = √S / (2 * √P) := by
    rw [hκ, Real.sqrt_div hS.le, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hPP : √P * √P = P := Real.mul_self_sqrt hP.le
  have hz : √κ * P = √(S * P) / 2 := by
    rw [hk, Real.sqrt_mul hS.le]
    field_simp
    linear_combination (-1 : ℝ) * hPP
  rw [hz, integral_Ioi_gauss_tail (by positivity), hk]
  field_simp

/-- **The erf identity** behind the Airy cylinder. -/
theorem cyl_erf_identity {S P : ℝ} (hS : 0 < S) (hP : 0 < P) :
    Real.exp (S ^ 3 / 12) / (2 * √π * S ^ ((3 : ℝ) / 2)) -
      2 / S * (Real.exp ((S ^ 3 - 3 * S * P) / 12) / (4 * π * √P)) *
        ∫ t in Ioi (0:ℝ), Real.exp (-(S * t / 2) - S / (4 * P) * t ^ 2) =
    Real.exp (S ^ 3 / 12) / (2 * √π * S ^ ((3 : ℝ) / 2)) * erf (√(S * P) / 2) := by
  rw [integral_exp_lin_quad hS hP]
  have h32 : S ^ ((3 : ℝ) / 2) = S * √S := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hS, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hexp : Real.exp ((S ^ 3 - 3 * S * P) / 12) * Real.exp (S * P / 4) =
      Real.exp (S ^ 3 / 12) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h32]
  have hsS : 0 < √S := Real.sqrt_pos.mpr hS
  have hsP : 0 < √P := Real.sqrt_pos.mpr hP
  have hπ : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hππ : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  generalize erf (√(S * P) / 2) = E
  rw [← hexp]
  generalize Real.exp ((S ^ 3 - 3 * S * P) / 12) = X
  generalize Real.exp (S * P / 4) = Y
  have hπ2 : π = √π ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  generalize √π = p at hπ2 hπ ⊢
  rw [hπ2]
  field_simp
  ring

/-- **Okounkov's formula** for the connected two-point Airy moment at real temperatures:
`⟨Z(τ₁)Z(τ₂)⟩_c = e^{S³/12}/(2√π S^{3/2}) · erf(√(S τ₁ τ₂)/2)`, `S = τ₁ + τ₂`. -/
theorem airyTwoPointConn_eq_erf {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
    airyTwoPointConn τ₁ τ₂ =
      Real.exp ((τ₁ + τ₂) ^ 3 / 12) / (2 * √π * (τ₁ + τ₂) ^ ((3 : ℝ) / 2)) *
        erf (√((τ₁ + τ₂) * (τ₁ * τ₂)) / 2) := by
  rw [airyTwoPointConn_eq h₁ h₂, ← cyl_erf_identity (by positivity) (by positivity)]
  have hκ : 1 / (4 * τ₁) + 1 / (4 * τ₂) = (τ₁ + τ₂) / (4 * (τ₁ * τ₂)) := by
    field_simp; ring
  rw [hκ]
  congr 1
  have hE : Real.exp (τ₁ ^ 3 / 12) / (2 * √(π * τ₁)) * (Real.exp (τ₂ ^ 3 / 12) / (2 * √(π * τ₂))) =
      Real.exp (((τ₁ + τ₂) ^ 3 - 3 * (τ₁ + τ₂) * (τ₁ * τ₂)) / 12) / (4 * π * √(τ₁ * τ₂)) := by
    have hx : Real.exp (τ₁ ^ 3 / 12) * Real.exp (τ₂ ^ 3 / 12) =
        Real.exp (((τ₁ + τ₂) ^ 3 - 3 * (τ₁ + τ₂) * (τ₁ * τ₂)) / 12) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hx, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul h₁.le]
    have hππ : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
    have hπ : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    have h1 : 0 < √τ₁ := Real.sqrt_pos.mpr h₁
    have h2 : 0 < √τ₂ := Real.sqrt_pos.mpr h₂
    have hπ2 : π = √π ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
    generalize √π = p at hπ2 hπ ⊢
    rw [hπ2]
    field_simp
    norm_num
  rw [mul_assoc (2 / (τ₁ + τ₂)), hE]

/-- `⟨Z_Ai(β;u)⟩` as an integral over the edge coordinate `x = −ξ`. -/
lemma airyDisk_eq_integral (β u : ℝ) :
    airyDisk β u = ∫ x : ℝ, Real.exp (β * (2 / u) ^ ((2 : ℝ) / 3) * x) * airyKernel x x := by
  unfold airyDisk
  rw [← integral_neg_eq_self]
  simp only [neg_neg, mul_neg, neg_mul]

/-- **The Airy cylinder in closed form** (paper's variables):
`⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c = ⟨Z_Ai(β₁+β₂;u)⟩ · erf(√((β₁+β₂) β₁ β₂)/u)`. -/
theorem airyCylinder_eq_erf {β₁ β₂ u : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hu : 0 < u) :
    airyCylinder β₁ β₂ u = airyDisk (β₁ + β₂) u * erf (√((β₁ + β₂) * β₁ * β₂) / u) := by
  set w := (2 / u) ^ ((2 : ℝ) / 3) with hw_def
  have h2u : 0 < 2 / u := by positivity
  have hw : 0 < w := Real.rpow_pos_of_pos h2u _
  have hww : w * √w = 2 / u := by
    have : w ^ ((3 : ℝ) / 2) = 2 / u := by
      rw [hw_def, ← Real.rpow_mul h2u.le]; norm_num
    rw [← this, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hw, Real.rpow_one,
      Real.sqrt_eq_rpow]
  unfold airyCylinder
  rw [← hw_def, airyTwoPointConn_eq_erf (by positivity) (by positivity)]
  have hD : Real.exp ((β₁ * w + β₂ * w) ^ 3 / 12) / (2 * √π * (β₁ * w + β₂ * w) ^ ((3 : ℝ) / 2)) =
      airyDisk (β₁ + β₂) u := by
    rw [airyDisk_eq_integral, ← hw_def, ← integral_exp_mul_airyKernel_diag (by positivity)]
    congr 1; funext x; congr 2; ring
  rw [hD]
  congr 2
  have e : (β₁ * w + β₂ * w) * (β₁ * w * (β₂ * w)) = ((β₁ + β₂) * β₁ * β₂) * (w * √w) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hw.le]; ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hww]
  field_simp

end MellinAveraging.Airy

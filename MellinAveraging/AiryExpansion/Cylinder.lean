import MellinAveraging.AiryExpansion.OnePoint
import MellinAveraging.AiryExpansion.ParamIntegral
import MellinAveraging.Airy.TwoPoint

/-!
# Genus expansion of the two-boundary Airy moment and the cylinder

`MellinAveraging.Airy.TwoPoint` gives the connected two-point function at the paper's coupling,
`airyCylinder β₁ β₂ u = ⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c = F(ε)/ε` with `ε = 2/u` and
`F(ε) = a e^{A ε²} − b e^{B ε²} J(ε)`, `J(ε) = ∫_0^∞ exp(−(β₁+β₂) ε r/2 − κ r²) dr`
(`airyTwoPointConn_scale`). `J` extends to an entire function of `ε` (`cylJc`), so
`airyCylinder(u) = u Φ_c(1/u)` with `Φ_c(z) = F(2z)/2` entire and `Φ_c(0) = F(0)/2 = 0`.

* `entireRep_airyCylinder`, `airyInputs_airyCylinder`: the connected two-point function has a
  large-`u` expansion; `airyCylinder_coeff_neg_one`: it has **no `u¹` term** (it starts at the
  cylinder order `u⁰ = u^{2-n}`, `n = 2`); `airyCylinder_coeff_zero`: its `u⁰` coefficient is the
  double trumpet `√(β₁β₂)/(2π(β₁+β₂))` (paper eq:doubletrumpet, eq:cl-dtgluing).
* `airyTwoMoment β₁ β₂ u = ⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩ = ⟨Z Z⟩_c + ⟨Z⟩⟨Z⟩` (determinantal formula);
  `airyInputs_airyTwoMoment`: `AiryInputs` with `n = 2`.
* `cylinder_from_coefficients` (paper, below eq:cumulant):
  `Z_{0,2} = f_{12,0} − f_{1,−1} f_{2,1} − f_{1,1} f_{2,−1} = √(β₁β₂)/(2π(β₁+β₂))`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real Nat

namespace MellinAveraging.AiryExpansion

open MellinAveraging.Airy

/-- `κ = 1/(4β₁) + 1/(4β₂)`. -/
def cylKappa (β₁ β₂ : ℝ) : ℝ := 1 / (4 * β₁) + 1 / (4 * β₂)

/-- Complex extension of `J(ε) = ∫_0^∞ exp(−(β₁+β₂) ε r/2 − κ r²) dr`. -/
def cylJc (β₁ β₂ : ℝ) (z : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), cexp (z * ((-((β₁ + β₂) * r / 2) : ℝ) : ℂ)) *
    ((Real.exp (-(cylKappa β₁ β₂ * r ^ 2)) : ℝ) : ℂ)

variable {β₁ β₂ : ℝ}

theorem differentiable_cylJc (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Differentiable ℂ (cylJc β₁ β₂) := by
  have hκ : 0 < cylKappa β₁ β₂ := by unfold cylKappa; positivity
  refine differentiable_integral_cexp_mul (by fun_prop) (by fun_prop) fun a => ?_
  have h := (integrable_exp_mul_abs_sub_mul_sq (a * ((β₁ + β₂) / 2)) hκ).integrableOn
    (s := Ioi (0 : ℝ))
  refine h.congr (Eventually.of_forall fun r => ?_)
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← Real.exp_add]
  congr 1
  rw [show -((β₁ + β₂) * r / 2) = -((β₁ + β₂) / 2) * r by ring, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < (β₁ + β₂) / 2)]
  ring

theorem cylJc_ofReal (ε : ℝ) : cylJc β₁ β₂ ε = (cylJ β₁ β₂ ε : ℂ) := by
  unfold cylJc
  rw [integral_cexp_mul_ofReal]
  congr 1
  unfold cylJ cylKappa
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Complex extension of `F(ε) = a e^{Aε²} − b e^{Bε²} J(ε)`. -/
def cylFc (β₁ β₂ : ℝ) (z : ℂ) : ℂ :=
  ((1 / (2 * √π * (β₁ + β₂) * √(β₁ + β₂)) : ℝ) : ℂ) * cexp (((β₁ + β₂) ^ 3 / 12 : ℝ) * z ^ 2) -
    ((1 / (2 * π * (β₁ + β₂) * (√β₁ * √β₂)) : ℝ) : ℂ) *
      cexp (((β₁ ^ 3 + β₂ ^ 3) / 12 : ℝ) * z ^ 2) * cylJc β₁ β₂ z

theorem differentiable_cylFc (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Differentiable ℂ (cylFc β₁ β₂) := by
  have hJ := differentiable_cylJc hβ₁ hβ₂
  unfold cylFc
  fun_prop

theorem cylFc_ofReal (ε : ℝ) : cylFc β₁ β₂ ε = (cylF β₁ β₂ ε : ℂ) := by
  unfold cylFc cylF
  rw [cylJc_ofReal]
  push_cast
  rfl

/-- `Φ_c(z) = F(2z)/2`, so that `⟨Z Z⟩_c(u) = u Φ_c(1/u)`. -/
def cylPhi (β₁ β₂ : ℝ) (z : ℂ) : ℂ := cylFc β₁ β₂ (2 * z) / 2

theorem differentiable_cylPhi (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Differentiable ℂ (cylPhi β₁ β₂) := by
  have h := differentiable_cylFc hβ₁ hβ₂
  unfold cylPhi
  fun_prop

/-- `w √w = 2/u` for `w = (2/u)^{2/3}`. -/
theorem rpow_two_thirds_mul_sqrt {u : ℝ} (hu : 0 < u) :
    (2 / u) ^ ((2 : ℝ) / 3) * √((2 / u) ^ ((2 : ℝ) / 3)) = 2 / u := by
  have h2u : 0 < 2 / u := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h2u.le, ← Real.rpow_add h2u]
  norm_num

/-- The connected two-point function is `u Φ_c(1/u)`. -/
theorem entireRep_airyCylinder (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    EntireRep (airyCylinder β₁ β₂) 1 (cylPhi β₁ β₂) := by
  refine ⟨differentiable_cylPhi hβ₁ hβ₂, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hw : 0 < (2 / u) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  unfold airyCylinder
  rw [airyTwoPointConn_scale hβ₁ hβ₂ hw, rpow_two_thirds_mul_sqrt hu0]
  unfold cylPhi
  rw [show (2 : ℂ) * (u : ℂ)⁻¹ = ((2 / u : ℝ) : ℂ) by push_cast; ring, cylFc_ofReal]
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  push_cast
  field_simp

theorem airyInputs_airyCylinder (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    AiryInputs (airyCylinder β₁ β₂) 1 (expCoeff (cylPhi β₁ β₂) 1) :=
  (entireRep_airyCylinder hβ₁ hβ₂).airyInputs

theorem cylPhi_zero (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) : cylPhi β₁ β₂ 0 = 0 := by
  unfold cylPhi
  rw [mul_zero, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, cylFc_ofReal, cylF_zero hβ₁ hβ₂]
  simp

/-- The double trumpet `√(β₁β₂)/(2π(β₁+β₂))` is `Φ_c'(0)`. -/
theorem hasDerivAt_cylPhi_zero (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    HasDerivAt (cylPhi β₁ β₂) ((√(β₁ * β₂) / (2 * π * (β₁ + β₂)) : ℝ) : ℂ) 0 := by
  have hdiff := differentiable_cylPhi hβ₁ hβ₂
  have hc : HasDerivAt (cylPhi β₁ β₂) (deriv (cylPhi β₁ β₂) 0) 0 := (hdiff 0).hasDerivAt
  have hr1 : HasDerivAt (fun x : ℝ => cylPhi β₁ β₂ (x : ℂ)) (deriv (cylPhi β₁ β₂) 0) 0 :=
    HasDerivAt.comp_ofReal (e := cylPhi β₁ β₂) (z := 0) (by simpa using hc)
  have hF := hasDerivAt_cylF hβ₁ hβ₂
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have hF0 : HasDerivAt (cylF β₁ β₂) (√β₁ * √β₂ / (2 * π * (β₁ + β₂)))
      ((fun x : ℝ => 2 * x) 0) := by simpa using hF
  have hF2 : HasDerivAt (fun x : ℝ => cylF β₁ β₂ (2 * x) / 2)
      (√β₁ * √β₂ / (2 * π * (β₁ + β₂)) * 2 / 2) 0 :=
    (hF0.comp (0 : ℝ) h2).div_const 2
  have hr2 : HasDerivAt (fun x : ℝ => cylPhi β₁ β₂ (x : ℂ))
      ((√β₁ * √β₂ / (2 * π * (β₁ + β₂)) * 2 / 2 : ℝ) : ℂ) 0 := by
    have := hF2.ofReal_comp
    convert this using 1
    funext x
    unfold cylPhi
    rw [show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring, cylFc_ofReal]
    push_cast; ring
  have heq := hr1.unique hr2
  rw [heq] at hc
  convert hc using 2
  rw [Real.sqrt_mul hβ₁.le]
  ring

/-- **No `u¹` term**: the connected two-point function starts at order `u⁰ = u^{2-n}`. -/
theorem airyCylinder_coeff_neg_one (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    expCoeff (cylPhi β₁ β₂) 1 (-1) = 0 := by
  rw [expCoeff_of_le (by norm_num)]
  norm_num [tcoeff_zero, cylPhi_zero hβ₁ hβ₂]

theorem cylPhi_tcoeff_one (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    tcoeff (cylPhi β₁ β₂) 1 = ((√(β₁ * β₂) / (2 * π * (β₁ + β₂)) : ℝ) : ℂ) := by
  rw [tcoeff_one, (hasDerivAt_cylPhi_zero hβ₁ hβ₂).deriv]

/-- **The cylinder**: the `u⁰` coefficient of `⟨Z Z⟩_c` is `√(β₁β₂)/(2π(β₁+β₂))`. -/
theorem airyCylinder_coeff_zero (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    expCoeff (cylPhi β₁ β₂) 1 0 = √(β₁ * β₂) / (2 * π * (β₁ + β₂)) := by
  rw [expCoeff_of_le (by norm_num), show ((0 : ℤ) + ((1 : ℕ) : ℤ)).toNat = 1 by norm_num,
    cylPhi_tcoeff_one hβ₁ hβ₂, Complex.ofReal_re]

/-! ### The two-boundary moment -/

/-- The two-boundary Airy moment `m_{12}(u) = ⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩ = ⟨Z Z⟩_c + ⟨Z⟩⟨Z⟩`
(determinantal formula: `ρ₂(x,y) = K(x,x)K(y,y) − K(x,y)²`). -/
def airyTwoMoment (β₁ β₂ u : ℝ) : ℝ := airyCylinder β₁ β₂ u + airyDisk β₁ u * airyDisk β₂ u

/-- `Φ_{12}(z) = z Φ_c(z) + Φ_1(z) Φ_2(z)`. -/
def twoPhi (β₁ β₂ : ℝ) (z : ℂ) : ℂ := z ^ 1 * cylPhi β₁ β₂ z + diskPhi β₁ z * diskPhi β₂ z

theorem entireRep_airyTwoMoment (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    EntireRep (airyTwoMoment β₁ β₂) 2 (twoPhi β₁ β₂) :=
  ((entireRep_airyCylinder hβ₁ hβ₂).raise 1).add
    ((entireRep_airyDisk hβ₁).mul (entireRep_airyDisk hβ₂))

/-- **Two-boundary genus expansion** (`AiryInputs` with `n = 2`). -/
theorem airyInputs_airyTwoMoment (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    AiryInputs (airyTwoMoment β₁ β₂) 2 (expCoeff (twoPhi β₁ β₂) 2) :=
  (entireRep_airyTwoMoment hβ₁ hβ₂).airyInputs

/-- **Paper, below eq:cumulant**: `Z_{0,2} = f_{12,0} − f_{1,−1} f_{2,1} − f_{1,1} f_{2,−1}`, and
this equals the double trumpet `√(β₁β₂)/(2π(β₁+β₂))` (eq:doubletrumpet). -/
theorem cylinder_from_coefficients (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    expCoeff (twoPhi β₁ β₂) 2 0 - expCoeff (diskPhi β₁) 1 (-1) * expCoeff (diskPhi β₂) 1 1 -
      expCoeff (diskPhi β₁) 1 1 * expCoeff (diskPhi β₂) 1 (-1) =
        √(β₁ * β₂) / (2 * π * (β₁ + β₂)) := by
  have hc := differentiable_cylPhi hβ₁ hβ₂
  have h1 := differentiable_diskPhi β₁
  have h2 := differentiable_diskPhi β₂
  rw [airyDisk_coeff_neg_one, airyDisk_coeff_neg_one, airyDisk_coeff_one, airyDisk_coeff_one,
    expCoeff_of_le (by norm_num), show ((0 : ℤ) + ((2 : ℕ) : ℤ)).toNat = 2 by norm_num]
  unfold twoPhi
  have hA : Differentiable ℂ (fun z => z ^ 1 * cylPhi β₁ β₂ z) := by fun_prop
  have hB : Differentiable ℂ (fun z => diskPhi β₁ z * diskPhi β₂ z) := by fun_prop
  rw [tcoeff_add (Φ := fun z => z ^ 1 * cylPhi β₁ β₂ z)
    (Ψ := fun z => diskPhi β₁ z * diskPhi β₂ z) hA hB]
  have hpm := tcoeff_pow_mul 1 hc 2
  simp only [show (1 : ℕ) ≤ 2 by norm_num, ite_true] at hpm
  rw [hpm, tcoeff_mul h1 h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    show 2 - 1 = 1 by norm_num, Nat.sub_self]
  rw [cylPhi_tcoeff_one hβ₁ hβ₂, diskPhi_tcoeff_zero, diskPhi_tcoeff_zero, diskPhi_tcoeff_one,
    diskPhi_tcoeff_one, diskPhi_tcoeff_two, diskPhi_tcoeff_two]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, add_zero]
  ring

/-- **`h₀`** (hypothesis of `RankAverage.coeff_zero_connected_two` and
`Main.cylinder_from_residues`): the one-boundary expansions have no `u⁰` term. -/
theorem airyDisk_h₀ (β₁ β₂ : ℝ) :
    expCoeff (diskPhi β₁) 1 0 * expCoeff (diskPhi β₂) 1 0 = 0 := by
  rw [airyDisk_coeff_zero, zero_mul]

/-- **The leading two-point term is the double trumpet** (eq:cl-dtgluing): the residue combination
`f_{12,0} − f_{1,−1} f_{2,1} − f_{1,1} f_{2,−1}` equals the trumpet gluing integral
`∫_0^∞ b Z_tr(β₁,b) Z_tr(β₂,b) db`. -/
theorem cylinder_eq_trumpet_gluing (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    expCoeff (twoPhi β₁ β₂) 2 0 - expCoeff (diskPhi β₁) 1 (-1) * expCoeff (diskPhi β₂) 1 1 -
      expCoeff (diskPhi β₁) 1 1 * expCoeff (diskPhi β₂) 1 (-1) =
        ∫ b in Ioi (0 : ℝ), b * RankAverage.trumpet β₁ b * RankAverage.trumpet β₂ b := by
  rw [cylinder_from_coefficients hβ₁ hβ₂, RankAverage.integral_doubleTrumpet hβ₁ hβ₂]

end MellinAveraging.AiryExpansion

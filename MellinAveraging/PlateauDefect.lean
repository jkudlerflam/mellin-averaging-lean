import Mathlib

/-!
# Plateau and rank-changing defect (paper §2, §5, §6)

Explicit real/complex-analysis computations of §2 (topological gravity), §5 (the canonical
plateau) and §6 (a rank-changing defect).  Labels refer to the paper's `\label`s.

## Literature inputs (not proved; they enter as hypotheses or are not used)
* `eq:AiryDisk` (closed form of the Airy one-boundary mean) and `eq:sffairy` (Airy form factor):
  the hypotheses `hdisk` and `hsff` of `sff_eq_m2Formula`.  Everything after that theorem is
  proved for the explicit right-hand side `m2Formula` (`eq:E|Z|2`).
* `eq:Aiintegral` and `eq:rhoc` (Airy-function integrals, extended Airy kernel): only the
  elementary integrals that the paper does with them are formalized
  (`disk_from_airy_integral`, `trumpet_split`, `integral_dressing_sinh`,
  `airy_two_correlator_mu_zero`).
* Rank-window and Gaussian-to-Airy estimates (`eq:F2tau=m2tau+O`, the `O(L^{-c})` statement of
  §6) are not used: residues are computed for the smooth Airy moment `m_τ^{(2)}`.  That the
  window does not move Mellin poles is the business of `Mellin.lean`.
* `erf` is not in Mathlib; it is defined here as `(2/√π)∫₀ˣ e^{-t²}dt`.

## Mellin residues
`tendsto_sub_mul_mellin`: if `G(u) = c u^{-k} + o(u^{-k})` (and `|G - c u^{-k}| ≤ C u^{-k}` on
`[1,∞)`) then `(s-k) ∫₁^∞ u^{s-1} G(u) du → -c` as `s → k⁻`; for a simple pole this limit is the
residue, so "the coefficient of `u^{-k}` is `-Res_{s=k}`" (`eq:f_B,k`).

## Map to the paper
§2
* `disk_density_integral`, `disk_density_gravity` — `eq:cl-diskdensity`.
* `disk_from_airy_integral`, `airy_disk_from_integral` — `eq:AiryDisk` from `eq:Aiintegral`.
* `double_trumpet_gluing` — `eq:cl-dtgluing` / `eq:doubletrumpet`.
* `trumpet_rescale`, `lambda_power_total`, `effective_coupling` — `eq:cl-trumpetLam`,
  `eq:cl-Lampower`, `S̃₀ = S₀ - (3/2)log Λ`.

§5
* `airyDiskMean_two_beta`, `plateau_erf_argument_tendsto`, `norm_sq_airyDiskMean_eq`,
  `disconnected_tendsto` — `eq:cl-plateauorders` (second line corrected, see below).
* `norm_sq_airyDiskMean`, `sff_eq_m2Formula` — `eq:E|Z|2` from `eq:AiryDisk` + `eq:sffairy`.
* `m2Formula_leading` — `m_τ^{(2)}(u) = u erf(√(2β)τ)/(4√π(2β)^{3/2}) + O(u^{-1})`, explicit.
* `plateau_residue` — `-Res_{s=-1} = erf(√(2β)τ)/(4√π(2β)^{3/2})`.
* `hasDerivAt_plateauH`, `plateau_residue_one` — the `-Res_{s=1}` formula.
* `hasDerivAt_plateauH'_zero`, `plateauH_taylor_two`, `plateau_residue_three` — the
  `-Res_{s=3}` formula (second Taylor coefficient of `H`, where `m_τ^{(2)}(u) = u H(u^{-2})`).
* `plateauCoeff_tendsto_atTop`, `plateauCoeff1_tendsto_atTop`, `plateauCoeff3_tendsto_atTop`,
  `plateau_series` — `eq:cl-plateauseries` and the `τ → ∞` limits for `g = 0, 1, 2`.
* `plateauCoeff_div_tendsto_ramp`, `sff_connected_tendsto_ramp` — ramp limit (`eq:ramp`).
* `erf_taylor_bound`, `plateau_small_tau_expansion` — `T/(4πβ) - T³/(6πu²) + βT⁵/(10πu⁴)`
  with remainder `≤ β²|T|⁷/(21πu⁶)`.
* `one_point_exponent`, `one_point_prefactor` — `eq:cl-onepointphase`.
* `tL_scaling` — `eq:tL`, `|t_L| ∼ u_L^{1/3}L^{1/6}`.

§6
* `defectMu_eq_ratio`, `defectMu_tendsto_zero/finite/atTop` — `μ` and the three regimes.
* `defectMu_kMu_sub_le`, `defectMu_kMu_tendsto` — `eq:kmu(L)` keeps `μ` fixed.
* `coupling_diff_bounds`, `coupling_diff_le`, `inv_coupling_diff_le`,
  `coupling_diff_beyond_all_orders` — `eq:cl-du`, `eq:cl-couplingdiff`.
* `trumpet_split` — `eq:cl-trumpetsplit`; `integral_dressing_sinh` — `eq:cl-sinh`.
* `defectCylinder_zero` — `eq:cylinder` at `μ = 0` is `eq:doubletrumpet`.
* `airy_two_correlator_mu_zero` — `eq:Airy2correlator` at `μ = 0` equals the connected part of
  `eq:sffairy` (real `β₁, β₂`).
* `trumpetC_sff`, `defectCylinder_sff_eq` — `eq:cl-trumpetsSFF`.
* `integral_mul_exp_quad_linear`, `defectCylinderSFF_closed_form`, `defectCylinderSFF_zero` —
  the erfc closed form and its `μ = 0` limit (`eq:ramp`).
* `integral_quad_linear_bounds`, `defectCylinderSFF_bounds`, `defectCylinderSFF_power_law` —
  `eq:cl-largex`, `eq:Kpwrlaw`.
* `ell_to_energy` — `eq:cl-elltoE`, `eq:K=intdE`.

## Discrepancy found
`eq:cl-plateauorders`, second line: `|⟨Z_Ai(β+iτu)⟩|² ≃ u²/(16π|β+iτu|³)` drops the factor
`e^{-2βτ² + 2β³/(3u²)}`; the correct statement (`norm_sq_airyDiskMean_eq`,
`disconnected_tendsto`) is `|⟨Z_Ai(β+iτu)⟩|² ≃ e^{-2βτ²}/(16πτ³u)`.  Only the order `u^{-1}` is
used in the paper, so nothing downstream changes.
-/

noncomputable section

open Real MeasureTheory Set Filter Topology Asymptotics

namespace MellinAveraging.PlateauDefect

/-! ## The error function -/

/-- The Gaussian integrand `t ↦ e^{-t²}`. -/
lemma continuous_gauss : Continuous fun t : ℝ => exp (-t ^ 2) := by fun_prop

/-- The error function `erf x = (2/√π) ∫₀ˣ e^{-t²} dt` (not in Mathlib). -/
def erf (x : ℝ) : ℝ := 2 / √π * ∫ t in (0 : ℝ)..x, exp (-t ^ 2)

/-- The complementary error function `erfc = 1 - erf`. -/
def erfc (x : ℝ) : ℝ := 1 - erf x

lemma sqrt_pi_pos : 0 < √π := Real.sqrt_pos.2 pi_pos

lemma hasDerivAt_erf (x : ℝ) : HasDerivAt erf (2 / √π * exp (-x ^ 2)) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (f := fun t : ℝ => exp (-t ^ 2))
    (a := 0) (b := x) (continuous_gauss.intervalIntegrable _ _)
    (continuous_gauss.stronglyMeasurableAtFilter _ _) continuous_gauss.continuousAt
  exact h.const_mul (2 / √π)

lemma differentiable_erf : Differentiable ℝ erf := fun x => (hasDerivAt_erf x).differentiableAt

lemma continuous_erf : Continuous erf := differentiable_erf.continuous

@[simp] lemma erf_zero : erf 0 = 0 := by simp [erf]

lemma erf_neg (x : ℝ) : erf (-x) = -erf x := by
  unfold erf
  have h1 : ∫ t in (0 : ℝ)..(-x), exp (-t ^ 2) = ∫ t in (0 : ℝ)..(-x), exp (-(-t) ^ 2) := by
    simp
  rw [h1, intervalIntegral.integral_comp_neg (fun t => exp (-t ^ 2)), neg_neg, neg_zero,
    intervalIntegral.integral_symm]
  ring

lemma integral_gauss_Ioi : ∫ t in Ioi (0 : ℝ), exp (-t ^ 2) = √π / 2 := by
  simpa using integral_gaussian_Ioi 1

lemma integrableOn_gauss_Ioi : IntegrableOn (fun t : ℝ => exp (-t ^ 2)) (Ioi 0) := by
  simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn

lemma tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_gauss_Ioi tendsto_id
  rw [integral_gauss_Ioi] at h
  have h2 := h.const_mul (2 / √π)
  have : 2 / √π * (√π / 2) = 1 := by field_simp [sqrt_pi_pos.ne']
  rw [this] at h2
  exact h2

lemma tendsto_erfc_atTop : Tendsto erfc atTop (𝓝 0) := by
  have := tendsto_erf_atTop.const_sub 1
  rw [sub_self] at this
  exact this

lemma monotone_erf : Monotone erf :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_erf fun x => by
    have := sqrt_pi_pos; positivity

lemma erf_le_one (x : ℝ) : erf x ≤ 1 := monotone_erf.ge_of_tendsto tendsto_erf_atTop x

lemma erf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erf x := by
  simpa using monotone_erf hx

lemma erfc_nonneg (x : ℝ) : 0 ≤ erfc x := by simp [erfc, erf_le_one]

/-- `erf` is Lipschitz with constant `2/√π`. -/
lemma abs_erf_sub_le (x y : ℝ) : |erf x - erf y| ≤ 2 / √π * |x - y| := by
  have hsub : erf x - erf y = 2 / √π * ∫ t in y..x, exp (-t ^ 2) := by
    unfold erf
    rw [← mul_sub, intervalIntegral.integral_interval_sub_left
      (continuous_gauss.intervalIntegrable _ _) (continuous_gauss.intervalIntegrable _ _)]
  rw [hsub, abs_mul, abs_of_pos (a := 2 / √π) (by have := sqrt_pi_pos; positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by have := sqrt_pi_pos; positivity)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := fun t : ℝ => exp (-t ^ 2)) (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (by nlinarith [sq_nonneg t]))
  simpa [Real.norm_eq_abs, one_mul] using this


/-! ## Section 2: topological gravity, disk and double trumpet -/

lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add' hx (by norm_num), rpow_one,
    sqrt_eq_rpow]

lemma Gamma_three_halves : Gamma (3 / 2) = √π / 2 := by
  have := Real.Gamma_nat_add_one_add_half 0
  norm_num at this
  rw [← this]

/-- `eq:cl-diskdensity`, first equality: the Laplace transform of the square-root edge density,
`∫₀^∞ (√ξ/π) e^{-aξ} dξ = 1/(2√π a^{3/2})`. -/
theorem disk_density_integral {a : ℝ} (ha : 0 < a) :
    ∫ ξ in Ioi (0 : ℝ), √ξ / π * exp (-(a * ξ)) = 1 / (2 * √π * a ^ (3 / 2 : ℝ)) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (r := a) (by norm_num) ha
  have e : ∀ ξ ∈ Ioi (0 : ℝ), √ξ / π * exp (-(a * ξ)) =
      π⁻¹ * (ξ ^ ((3 / 2 : ℝ) - 1) * exp (-(a * ξ))) := by
    intro ξ _
    rw [sqrt_eq_rpow]; norm_num; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h, Gamma_three_halves,
    div_rpow zero_le_one ha.le, one_rpow]
  have hpi : √π ^ 2 = π := sq_sqrt pi_pos.le
  have ha' : 0 < a ^ (3 / 2 : ℝ) := rpow_pos_of_pos ha _
  have := sqrt_pi_pos
  field_simp
  exact hpi

/-- `eq:cl-diskdensity`, second equality: at `a = β(2/u)^{2/3}` the edge integral is the disk
amplitude `u/(4√π β^{3/2})`, the leading term of `eq:AiryDisk`. -/
theorem disk_density_gravity {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ∫ ξ in Ioi (0 : ℝ), √ξ / π * exp (-(β * (2 / u) ^ (2 / 3 : ℝ) * ξ)) =
      u / (4 * √π * β ^ (3 / 2 : ℝ)) := by
  rw [disk_density_integral (by positivity), mul_rpow hβ.le (by positivity),
    ← rpow_mul (by positivity)]
  norm_num
  have := sqrt_pi_pos
  have : 0 < β ^ (3 / 2 : ℝ) := rpow_pos_of_pos hβ _
  field_simp
  ring

/-- `eq:Aiintegral` at `a = b`, integrated over the Airy modes `a > 0`
(`K_Ai(x,x) = ∫₀^∞ Ai(x+a)² da`): the resulting Laplace integral is elementary. -/
theorem disk_from_airy_integral {t : ℝ} (ht : 0 < t) :
    ∫ a in Ioi (0 : ℝ), exp (t ^ 3 / 12 - t * a) / (2 * √(π * t)) =
      exp (t ^ 3 / 12) / (2 * √π * t ^ (3 / 2 : ℝ)) := by
  have e : ∀ a ∈ Ioi (0 : ℝ), exp (t ^ 3 / 12 - t * a) / (2 * √(π * t)) =
      (exp (t ^ 3 / 12) / (2 * √(π * t))) * exp ((-t) * a) := by
    intro a _; rw [sub_eq_add_neg, exp_add]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, exp_zero]
  rw [rpow_three_halves ht.le, sqrt_mul pi_pos.le]
  have := sqrt_pi_pos
  have := sqrt_pos.2 ht
  field_simp

/-- With `t = β(2/u)^{2/3}`, the result of `disk_from_airy_integral` is exactly the full
one-boundary mean `eq:AiryDisk`, `u/(4√π β^{3/2}) · exp(β³/(3u²))`. -/
theorem airy_disk_from_integral {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    exp ((β * (2 / u) ^ (2 / 3 : ℝ)) ^ 3 / 12) /
        (2 * √π * (β * (2 / u) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) =
      u / (4 * √π * β ^ (3 / 2 : ℝ)) * exp (β ^ 3 / (3 * u ^ 2)) := by
  have h3 : ((2 / u) ^ (2 / 3 : ℝ)) ^ 3 = (2 / u) ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  rw [mul_pow, h3, mul_rpow hβ.le (by positivity), ← rpow_mul (by positivity)]
  norm_num
  have := sqrt_pi_pos
  have : 0 < β ^ (3 / 2 : ℝ) := rpow_pos_of_pos hβ _
  have e : β ^ 3 * (2 / u) ^ 2 / 12 = β ^ 3 / (3 * u ^ 2) := by field_simp; ring
  rw [e]
  field_simp
  ring

/-- The trumpet `Z_tr(β,b) = (4πβ)^{-1/2} e^{-b²/(4β)}` for real `β > 0`. -/
def trumpet (β b : ℝ) : ℝ := (√(4 * π * β))⁻¹ * exp (-b ^ 2 / (4 * β))

/-- `∫₀^∞ b e^{-c b²} db = 1/(2c)`. -/
lemma integral_mul_exp_neg_mul_sq_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ b in Ioi (0 : ℝ), b * exp (-c * b ^ 2) = 1 / (2 * c) := by
  have hlim : Tendsto (fun b : ℝ => -exp (-c * b ^ 2) / (2 * c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun b : ℝ => -c * b ^ 2) atTop atBot :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith)
    have := ((tendsto_exp_atBot.comp h1).neg).div_const (2 * c)
    simpa using this
  have := integral_Ioi_of_hasDerivAt_of_nonneg (a := 0) (l := 0)
    (g := fun b => -exp (-c * b ^ 2) / (2 * c)) (g' := fun b => b * exp (-c * b ^ 2))
    (Continuous.continuousWithinAt (by fun_prop))
    (fun x _ => by
      have h1 : HasDerivAt (fun b => -c * b ^ 2) (-c * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (-c)
      have h2 := h1.exp.neg.div_const (2 * c)
      convert h2 using 1
      field_simp)
    (fun x hx => mul_nonneg (le_of_lt hx) (exp_pos _).le) hlim
  rw [this]; simp; ring

lemma sqrt_four_pi_mul (β : ℝ) : √(4 * π * β) = 2 * √π * √β := by
  rw [sqrt_mul (by positivity), sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    sqrt_sq (by norm_num)]

/-- `eq:cl-dtgluing`: gluing two trumpets with the measure `b db` gives the double trumpet
`√(β₁β₂)/(2π(β₁+β₂))` (`eq:doubletrumpet`). -/
theorem double_trumpet_gluing {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h2 : 0 < β₂) :
    ∫ b in Ioi (0 : ℝ), b * trumpet β₁ b * trumpet β₂ b =
      √(β₁ * β₂) / (2 * π * (β₁ + β₂)) := by
  set c := (β₁ + β₂) / (4 * β₁ * β₂) with hcdef
  have hc : 0 < c := by positivity
  have e : ∀ b ∈ Ioi (0 : ℝ), b * trumpet β₁ b * trumpet β₂ b =
      ((√(4 * π * β₁))⁻¹ * (√(4 * π * β₂))⁻¹) * (b * exp (-c * b ^ 2)) := by
    intro b _
    simp only [trumpet]
    have : exp (-b ^ 2 / (4 * β₁)) * exp (-b ^ 2 / (4 * β₂)) = exp (-c * b ^ 2) := by
      rw [← exp_add]; congr 1; rw [hcdef]; field_simp; ring
    calc _ = ((√(4 * π * β₁))⁻¹ * (√(4 * π * β₂))⁻¹) *
          (b * (exp (-b ^ 2 / (4 * β₁)) * exp (-b ^ 2 / (4 * β₂)))) := by ring
      _ = _ := by rw [this]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_mul_exp_neg_mul_sq_Ioi hc, sqrt_four_pi_mul β₁, sqrt_four_pi_mul β₂,
    sqrt_mul h1.le, hcdef]
  have := sqrt_pi_pos
  have s1 := sqrt_pos.2 h1
  have s2 := sqrt_pos.2 h2
  have e1 : √β₁ ^ 2 = β₁ := sq_sqrt h1.le
  have e2 : √β₂ ^ 2 = β₂ := sq_sqrt h2.le
  have ep : √π ^ 2 = π := sq_sqrt pi_pos.le
  field_simp
  rw [e1, e2, ep]
  ring

/-- `eq:cl-Lampower`, first part: under `b → √Λ b`, `b db Z_tr(Λβ,b) → Λ^{1/2} b db Z_tr(β,b)`
(the last factor `√Λ` is the Jacobian `db → √Λ db`). -/
theorem trumpet_rescale {Λ : ℝ} (hΛ : 0 < Λ) (β b : ℝ) :
    (√Λ * b) * trumpet (Λ * β) (√Λ * b) * √Λ = √Λ * (b * trumpet β b) := by
  simp only [trumpet]
  have hs := sqrt_pos.2 hΛ
  have e : √(4 * π * (Λ * β)) = √Λ * √(4 * π * β) := by
    rw [show 4 * π * (Λ * β) = Λ * (4 * π * β) by ring, sqrt_mul hΛ.le]
  have e2 : -(√Λ * b) ^ 2 / (4 * (Λ * β)) = -b ^ 2 / (4 * β) := by
    rw [mul_pow, sq_sqrt hΛ.le]; field_simp
  rw [e, e2]
  field_simp

/-- `eq:cl-Lampower`, second part: the `Λ`-power count `(3g-3+n) + n/2 = (3/2)(2g+n-2)`. -/
theorem lambda_power_total {Λ : ℝ} (hΛ : 0 < Λ) (g n : ℕ) :
    Λ ^ ((3 * g - 3 + n : ℝ)) * Λ ^ ((n : ℝ) / 2) = Λ ^ (3 / 2 * (2 * g + n - 2 : ℝ)) := by
  rw [← rpow_add hΛ]; congr 1; ring

/-- The `Λ`-power is absorbed in the effective coupling `S̃₀ = S₀ - (3/2) log Λ`:
`e^{-S₀χ} Λ^{(3/2)χ} = e^{-S̃₀χ}` with `χ = 2g+n-2`. -/
theorem effective_coupling {S₀ Λ : ℝ} (hΛ : 0 < Λ) (χ : ℝ) :
    exp (-S₀ * χ) * Λ ^ (3 / 2 * χ) = exp (-(S₀ - 3 / 2 * log Λ) * χ) := by
  rw [rpow_def_of_pos hΛ, ← exp_add]; ring_nf


/-! ## Section 5: the canonical plateau -/

/-- `eq:AiryDisk`: the closed form of the Airy one-boundary mean at complex inverse temperature
`b` (principal branch of `b^{3/2}`), at `e^{S₀} = u`. -/
def airyDiskMean (b : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) / (4 * (√π : ℂ) * b ^ ((3 / 2 : ℝ) : ℂ)) * Complex.exp (b ^ 3 / (3 * (u : ℂ) ^ 2))

/-- The plateau coefficient `erf(√(2β)τ)/(4√π(2β)^{3/2})` (the claimed `-Res_{s=-1}`). -/
def plateauCoeff (β τ : ℝ) : ℝ := erf (√(2 * β) * τ) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ))

/-- The right-hand side of `eq:E|Z|2`. -/
def m2Formula (β τ u : ℝ) : ℝ :=
  u * exp (8 * β ^ 3 / (3 * u ^ 2)) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) *
      erf (√(2 * β * (τ ^ 2 + β ^ 2 / u ^ 2))) +
    exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / (3 * u ^ 2)) /
      (16 * π * u * (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ))

/-- At real positive inverse temperature the closed form `eq:AiryDisk` is real. -/
lemma airyDiskMean_ofReal {β : ℝ} (hβ : 0 ≤ β) (u : ℝ) :
    airyDiskMean (β : ℂ) u =
      ((u / (4 * √π * β ^ (3 / 2 : ℝ)) * exp (β ^ 3 / (3 * u ^ 2)) : ℝ) : ℂ) := by
  rw [airyDiskMean, ← Complex.ofReal_cpow hβ]
  push_cast
  ring_nf

/-- `eq:cl-plateauorders`, first display: `⟨Z_Ai(2β)⟩ = u e^{8β³/(3u²)}/(4√π(2β)^{3/2})`. -/
theorem airyDiskMean_two_beta {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    airyDiskMean ((2 * β : ℝ) : ℂ) u =
      ((u * exp (8 * β ^ 3 / (3 * u ^ 2)) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [airyDiskMean_ofReal (by linarith)]
  congr 1
  rw [show (2 * β) ^ 3 = 8 * β ^ 3 by ring]
  ring

lemma sq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ 2 = (x ^ 2) ^ (3 / 2 : ℝ) := by
  rw [← rpow_natCast, ← rpow_mul hx, ← rpow_natCast x 2, ← rpow_mul hx]; norm_num

lemma sq_rpow_three_halves' {u : ℝ} (hu : 0 ≤ u) : (u ^ 2) ^ (3 / 2 : ℝ) = u ^ 3 := by
  rw [← rpow_natCast u 2, ← rpow_mul hu]; norm_num

/-- The modulus squared of the one-boundary mean at `b = β + iτu`:
`|⟨Z_Ai(β+iτu)⟩|² = e^{-2βτ² + 2β³/(3u²)} / (16π u (τ²+β²/u²)^{3/2})`, the second summand of
`eq:E|Z|2`.  (The phase `e^{-iτ³u/3}` of `eq:cl-onepointphase` cancels.) -/
theorem norm_sq_airyDiskMean {β τ u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ‖airyDiskMean ((β : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I) u‖ ^ 2 =
      exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / (3 * u ^ 2)) /
        (16 * π * u * (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ)) := by
  set b : ℂ := (β : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I with hb
  have hX : ‖b‖ ^ 2 = β ^ 2 + (τ * u) ^ 2 := by
    rw [hb, Complex.norm_add_mul_I, sq_sqrt (by positivity)]
  have hre : (b ^ 3).re = β ^ 3 - 3 * β * (τ * u) ^ 2 := by
    rw [hb]; simp [pow_succ, Complex.mul_re, Complex.mul_im]; ring
  have hz : (b ^ 3 / (3 * (u : ℂ) ^ 2)).re = β ^ 3 / (3 * u ^ 2) - β * τ ^ 2 := by
    have : (3 * (u : ℂ) ^ 2) = ((3 * u ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.div_ofReal_re, hre]
    field_simp
  have hn : ‖airyDiskMean b u‖ =
      u / (4 * √π * ‖b‖ ^ (3 / 2 : ℝ)) * exp (β ^ 3 / (3 * u ^ 2) - β * τ ^ 2) := by
    rw [airyDiskMean, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_cpow_real,
      Complex.norm_exp, hz]
    simp [abs_of_pos hu, abs_of_pos sqrt_pi_pos]
  have hW : (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ) = (β ^ 2 + (τ * u) ^ 2) ^ (3 / 2 : ℝ) / u ^ 3 := by
    rw [show τ ^ 2 + β ^ 2 / u ^ 2 = (β ^ 2 + (τ * u) ^ 2) / u ^ 2 by field_simp; ring,
      div_rpow (by positivity) (by positivity), sq_rpow_three_halves' hu.le]
  rw [hn, hW, mul_pow, div_pow, mul_pow, mul_pow, sq_rpow_three_halves (norm_nonneg _), hX,
    sq_sqrt pi_pos.le, ← exp_nat_mul]
  have hW0 : 0 < (β ^ 2 + (τ * u) ^ 2) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (by positivity) _
  have he : (↑(2 : ℕ) : ℝ) * (β ^ 3 / (3 * u ^ 2) - β * τ ^ 2) =
      -2 * β * τ ^ 2 + 2 * β ^ 3 / (3 * u ^ 2) := by push_cast; ring
  rw [he]
  field_simp
  ring

/-- `eq:E|Z|2`: substituting the one-boundary mean `eq:AiryDisk` into the Airy form-factor
identity `eq:sffairy` gives the explicit formula `m2Formula`.  The two Airy-ensemble facts are
literature inputs and enter as hypotheses:
* `hdisk` (`eq:AiryDisk`): the Airy mean `Zmean b u` equals the closed form for `Re b > 0`;
* `hsff` (`eq:sffairy`): `sff T u = ⟨|Z_Ai(β+iT)|²⟩` at `e^{S₀} = u` is
  `|⟨Z_Ai(β+iT)⟩|² + ⟨Z_Ai(2β)⟩ erf(e^{-S₀}√(2β(β²+T²)))`.
Then `m_τ^{(2)}(u) = sff (τu) u` (`eq:m2tau`) equals `m2Formula β τ u`. -/
theorem sff_eq_m2Formula {β τ : ℝ} (hβ : 0 < β)
    (Zmean : ℂ → ℝ → ℂ)
    (hdisk : ∀ (b : ℂ) (u : ℝ), 0 < b.re → 0 < u → Zmean b u = airyDiskMean b u)
    (sff : ℝ → ℝ → ℝ)
    (hsff : ∀ T u : ℝ, 0 < u → sff T u =
      ‖Zmean ((β : ℂ) + (T : ℂ) * Complex.I) u‖ ^ 2 +
        (Zmean ((2 * β : ℝ) : ℂ) u).re * erf (u⁻¹ * √(2 * β * (β ^ 2 + T ^ 2))))
    {u : ℝ} (hu : 0 < u) :
    sff (τ * u) u = m2Formula β τ u := by
  rw [hsff _ _ hu, hdisk _ _ (by simp [hβ]) hu, hdisk _ _ (by simp; linarith) hu,
    norm_sq_airyDiskMean hβ hu, airyDiskMean_two_beta hβ, Complex.ofReal_re]
  have harg : u⁻¹ * √(2 * β * (β ^ 2 + (τ * u) ^ 2)) = √(2 * β * (τ ^ 2 + β ^ 2 / u ^ 2)) := by
    rw [show 2 * β * (τ ^ 2 + β ^ 2 / u ^ 2) = 2 * β * (β ^ 2 + (τ * u) ^ 2) / u ^ 2 by
      field_simp; ring, sqrt_div' _ (by positivity), sqrt_sq hu.le]
    field_simp
  rw [harg, m2Formula]
  ring

lemma exp_sub_one_le_mul_exp (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have h := add_one_le_exp (-x)
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_right h (exp_pos x).le]

lemma rpow_three_halves_sq {τ : ℝ} (hτ : 0 ≤ τ) : (τ ^ 2) ^ (3 / 2 : ℝ) = τ ^ 3 :=
  sq_rpow_three_halves' hτ

/-- `eq:cl-plateauorders` and the leading plateau coefficient, with an explicit error:
for `β, τ > 0` there is `C` with `|m^{(2)}_τ(u) - u·erf(√(2β)τ)/(4√π(2β)^{3/2})| ≤ C/u`
for all `u ≥ 1`. -/
theorem m2Formula_leading {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    ∃ C, ∀ u ≥ 1, |m2Formula β τ u - plateauCoeff β τ * u| ≤ C / u := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    have := sqrt_pi_pos
    have : 0 < (2 * β) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (by linarith) _
    rw [hA]; positivity
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ, x0 = √(2 * β) * τ := ⟨_, rfl⟩
  have hx0pos : 0 < x0 := by rw [hx0]; exact mul_pos (sqrt_pos.2 (by linarith)) hτ
  have hx0sq : x0 ^ 2 = 2 * β * τ ^ 2 := by rw [hx0, mul_pow, sq_sqrt (by linarith)]
  refine ⟨A * (8 * β ^ 3 / 3 * exp (8 * β ^ 3 / 3) + 2 / √π * (2 * β ^ 3 / x0)) +
    exp (2 * β ^ 3 / 3) / (16 * π * τ ^ 3), ?_⟩
  intro u hu
  have hu0 : 0 < u := by linarith
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hsplit : m2Formula β τ u - plateauCoeff β τ * u =
      A * u * (exp (8 * β ^ 3 / (3 * u ^ 2)) * erf (√(2 * β * (τ ^ 2 + β ^ 2 / u ^ 2))) -
        erf x0) +
      exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / (3 * u ^ 2)) /
        (16 * π * u * (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ)) := by
    rw [hA, hx0, m2Formula, plateauCoeff]; ring
  rw [hsplit]
  generalize hy : √(2 * β * (τ ^ 2 + β ^ 2 / u ^ 2)) = y
  have hysq : y ^ 2 = x0 ^ 2 + 2 * β ^ 3 / u ^ 2 := by
    rw [← hy, sq_sqrt (by positivity), hx0sq]; field_simp
  have hy0 : 0 ≤ y := by rw [← hy]; exact sqrt_nonneg _
  have hyx : x0 ≤ y := by nlinarith [sq_nonneg (y - x0), (by positivity : (0:ℝ) ≤ 2 * β ^ 3 / u ^ 2)]
  have hysub : y - x0 ≤ 2 * β ^ 3 / u ^ 2 / x0 := by
    rw [le_div_iff₀ hx0pos]; nlinarith
  -- bound on the exponential factor
  have hc0 : 0 ≤ 8 * β ^ 3 / (3 * u ^ 2) := by positivity
  have hcle : 8 * β ^ 3 / (3 * u ^ 2) ≤ 8 * β ^ 3 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pow_pos hβ 3]
  have hE1 : 0 ≤ exp (8 * β ^ 3 / (3 * u ^ 2)) - 1 := by
    have := add_one_le_exp (8 * β ^ 3 / (3 * u ^ 2)); linarith
  have hE2 : exp (8 * β ^ 3 / (3 * u ^ 2)) - 1 ≤ 8 * β ^ 3 / 3 / u ^ 2 * exp (8 * β ^ 3 / 3) := by
    calc exp (8 * β ^ 3 / (3 * u ^ 2)) - 1
        ≤ 8 * β ^ 3 / (3 * u ^ 2) * exp (8 * β ^ 3 / (3 * u ^ 2)) := exp_sub_one_le_mul_exp _
      _ ≤ 8 * β ^ 3 / (3 * u ^ 2) * exp (8 * β ^ 3 / 3) := by gcongr
      _ = 8 * β ^ 3 / 3 / u ^ 2 * exp (8 * β ^ 3 / 3) := by ring
  have herf0 : 0 ≤ erf y := erf_nonneg hy0
  have herf1 : erf y ≤ 1 := erf_le_one y
  have hlip := abs_erf_sub_le y x0
  rw [abs_of_nonneg (by linarith : 0 ≤ y - x0)] at hlip
  have h1 : |exp (8 * β ^ 3 / (3 * u ^ 2)) * erf y - erf x0| ≤
      (8 * β ^ 3 / 3 * exp (8 * β ^ 3 / 3) + 2 / √π * (2 * β ^ 3 / x0)) / u ^ 2 := by
    have e : exp (8 * β ^ 3 / (3 * u ^ 2)) * erf y - erf x0 =
        (exp (8 * β ^ 3 / (3 * u ^ 2)) - 1) * erf y + (erf y - erf x0) := by ring
    rw [e]
    have hsp := sqrt_pi_pos
    calc _ ≤ |(exp (8 * β ^ 3 / (3 * u ^ 2)) - 1) * erf y| + |erf y - erf x0| := abs_add_le _ _
      _ ≤ 8 * β ^ 3 / 3 / u ^ 2 * exp (8 * β ^ 3 / 3) * 1 + 2 / √π * (2 * β ^ 3 / u ^ 2 / x0) := by
          rw [abs_mul, abs_of_nonneg hE1, abs_of_nonneg herf0]
          gcongr
          exact hlip.trans (by gcongr)
      _ = _ := by field_simp
  -- bound on the disconnected term
  have hP0 : 0 ≤ exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / (3 * u ^ 2)) /
      (16 * π * u * (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ)) := by positivity
  have hP1 : exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / (3 * u ^ 2)) /
      (16 * π * u * (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ)) ≤
      exp (2 * β ^ 3 / 3) / (16 * π * τ ^ 3) / u := by
    have hnum : exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / (3 * u ^ 2)) ≤ exp (2 * β ^ 3 / 3) := by
      apply exp_le_exp.2
      have : 2 * β ^ 3 / (3 * u ^ 2) ≤ 2 * β ^ 3 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pow_pos hβ 3]
      nlinarith [sq_nonneg τ]
    have hden : τ ^ 3 ≤ (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← rpow_three_halves_sq hτ.le]
      exact rpow_le_rpow (by positivity) (by linarith [(by positivity : (0:ℝ) ≤ β ^ 2 / u ^ 2)])
        (by norm_num)
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 0 < τ ^ 3 := by positivity
    calc exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / (3 * u ^ 2)) * (16 * π * τ ^ 3 * u)
        ≤ exp (2 * β ^ 3 / 3) * (16 * π * τ ^ 3 * u) := by gcongr
      _ ≤ exp (2 * β ^ 3 / 3) * (16 * π * u * (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ)) := by
          have : 16 * π * τ ^ 3 * u ≤ 16 * π * u * (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ) := by
            have := pi_pos
            nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0:ℝ) ≤ 16 * π * u)]
          gcongr
  calc _ ≤ |A * u * (exp (8 * β ^ 3 / (3 * u ^ 2)) * erf y - erf x0)| +
        |exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / (3 * u ^ 2)) /
          (16 * π * u * (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ))| := abs_add_le _ _
    _ ≤ A * u * ((8 * β ^ 3 / 3 * exp (8 * β ^ 3 / 3) + 2 / √π * (2 * β ^ 3 / x0)) / u ^ 2) +
        exp (2 * β ^ 3 / 3) / (16 * π * τ ^ 3) / u := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < A * u), abs_of_nonneg hP0]
        gcongr
    _ = _ := by field_simp


/-! ### Mellin residues from asymptotic coefficients

`M_G(s) = ∫₁^∞ u^{s-1} G(u) du`.  If `G(u) = c u^{-k} + R(u)` with `R = o(u^{-k})` (and
`|R| ≤ C u^{-k}` on `[1,∞)`), then `M_G` converges for `s < k` and `(s - k) M_G(s) → -c` as
`s → k⁻`.  For a transform with a simple pole at `k` this limit is the residue, so this is the
statement "a coefficient of `u^{-k}` is minus the Mellin residue at `s = k`" (`eq:f_B,k`). -/

lemma integral_Ioi_one_rpow {a : ℝ} (ha : a < -1) : ∫ u in Ioi (1 : ℝ), u ^ a = -1 / (a + 1) := by
  rw [integral_Ioi_rpow_of_lt ha one_pos, one_rpow]

theorem tendsto_sub_mul_mellin {k c C : ℝ} {G : ℝ → ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (Ioi 1)))
    (hbound : ∀ u ≥ 1, |G u - c * u ^ (-k)| ≤ C * u ^ (-k))
    (hlim : Tendsto (fun u => u ^ k * (G u - c * u ^ (-k))) atTop (𝓝 0)) :
    Tendsto (fun s => (s - k) * ∫ u in Ioi 1, u ^ (s - 1) * G u) (𝓝[<] k) (𝓝 (-c)) := by
  have hC : 0 ≤ C := by
    have := hbound 1 le_rfl
    simp only [one_rpow, mul_one] at this
    exact (abs_nonneg _).trans this
  have hmeas : ∀ s : ℝ, AEStronglyMeasurable (fun u : ℝ => u ^ s) (volume.restrict (Ioi 1)) :=
    fun s => (measurable_id.pow_const s).aestronglyMeasurable
  -- the remainder
  set R : ℝ → ℝ := fun u => G u - c * u ^ (-k) with hRdef
  have hRm : AEStronglyMeasurable R (volume.restrict (Ioi 1)) :=
    hG.sub ((hmeas (-k)).const_mul c)
  -- decomposition of the transform for `s < k`
  have hdec : ∀ s < k, (s - k) * ∫ u in Ioi 1, u ^ (s - 1) * G u =
      -c + (s - k) * ∫ u in Ioi 1, u ^ (s - 1) * R u := by
    intro s hs
    have hi1 : IntegrableOn (fun u : ℝ => u ^ (s - 1) * (c * u ^ (-k))) (Ioi 1) := by
      have := (integrableOn_Ioi_rpow_of_lt (a := s - 1 - k) (by linarith) one_pos).const_mul c
      refine IntegrableOn.congr_fun this (fun u hu => ?_) measurableSet_Ioi
      have hu0 : 0 < u := lt_trans one_pos hu
      rw [show s - 1 - k = (s - 1) + (-k) by ring, rpow_add hu0]; ring
    have hi2 : IntegrableOn (fun u : ℝ => u ^ (s - 1) * R u) (Ioi 1) := by
      refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := s - 1 - k) (by linarith)
        one_pos).const_mul C) ((hmeas _).mul hRm) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
      have hu0 : 0 < u := lt_trans one_pos hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hu0 _),
        show s - 1 - k = (s - 1) + (-k) by ring, rpow_add hu0]
      calc u ^ (s - 1) * |R u| ≤ u ^ (s - 1) * (C * u ^ (-k)) :=
            mul_le_mul_of_nonneg_left (hbound u hu.le) (rpow_pos_of_pos hu0 _).le
        _ = C * (u ^ (s - 1) * u ^ (-k)) := by ring
    have e : ∫ u in Ioi 1, u ^ (s - 1) * G u =
        ∫ u in Ioi 1, (u ^ (s - 1) * (c * u ^ (-k)) + u ^ (s - 1) * R u) := by
      congr 1; funext u; simp only [hRdef]; ring
    have e2 : ∫ u in Ioi 1, u ^ (s - 1) * (c * u ^ (-k)) = c * (-1 / (s - k)) := by
      have h0 := integral_Ioi_one_rpow (a := s - 1 - k) (by linarith)
      rw [show s - 1 - k + 1 = s - k by ring] at h0
      rw [← h0, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      have hu0 : 0 < u := lt_trans one_pos hu
      rw [show s - 1 - k = (s - 1) + (-k) by ring, rpow_add hu0]; ring
    rw [e, integral_add hi1 hi2, e2, mul_add]
    have : s - k ≠ 0 := by linarith
    field_simp
  -- the remainder term tends to zero
  have hrem : Tendsto (fun s => (s - k) * ∫ u in Ioi 1, u ^ (s - 1) * R u) (𝓝[<] k) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨U₀, hU₀⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (by linarith)
    set U := max U₀ 1 with hU
    have hU1 : 1 ≤ U := le_max_right _ _
    refine ⟨ε / (2 * (C * U ^ 2 + 1)), by positivity, ?_⟩
    intro s hs hsd
    have hsk : s < k := hs
    rw [Real.dist_eq, abs_sub_comm] at hsd
    have hks : k - s < ε / (2 * (C * U ^ 2 + 1)) := by rwa [abs_of_pos (by linarith)] at hsd
    -- pointwise bound
    have hpt : ∀ u ∈ Ioi (1 : ℝ), ‖u ^ (s - 1) * R u‖ ≤
        C * U ^ 2 * u ^ (-2 : ℝ) + ε / 2 * u ^ (s - 1 - k) := by
      intro u hu
      have hu0 : 0 < u := lt_trans one_pos hu
      have hu1 : 1 ≤ u := hu.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hu0 _)]
      have hsplit : u ^ (s - 1 - k) = u ^ (s - 1) * u ^ (-k) := by
        rw [show s - 1 - k = (s - 1) + (-k) by ring, rpow_add hu0]
      have hpos1 : 0 ≤ C * U ^ 2 * u ^ (-2 : ℝ) := by positivity
      have hpos2 : 0 ≤ ε / 2 * u ^ (s - 1 - k) := by positivity
      rcases le_or_gt u U with huU | huU
      · -- `1 < u ≤ U`: use the uniform bound
        have h1 : u ^ (s - 1) * |R u| ≤ C * u ^ (s - 1 - k) := by
          rw [hsplit]
          calc u ^ (s - 1) * |R u| ≤ u ^ (s - 1) * (C * u ^ (-k)) :=
                mul_le_mul_of_nonneg_left (hbound u hu1) (rpow_pos_of_pos hu0 _).le
            _ = C * (u ^ (s - 1) * u ^ (-k)) := by ring
        have h2 : u ^ (s - 1 - k) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
        have h3 : 1 ≤ U ^ 2 * u ^ (-2 : ℝ) := by
          rw [rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul,
            show (u ^ (2 : ℝ)) = u ^ 2 by norm_cast]
          exact pow_le_pow_left₀ hu0.le huU 2
        calc u ^ (s - 1) * |R u| ≤ C * u ^ (s - 1 - k) := h1
          _ ≤ C * 1 := by gcongr
          _ ≤ C * (U ^ 2 * u ^ (-2 : ℝ)) := by gcongr
          _ ≤ _ := by linarith
      · -- `u > U`: use the little-o bound
        have hUu : U₀ ≤ u := le_trans (le_max_left _ _) huU.le
        have h := hU₀ u hUu
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (rpow_pos_of_pos hu0 _)] at h
        have hR : |R u| ≤ ε / 2 * u ^ (-k) := by
          rw [rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hu0 _)]
          linarith
        calc u ^ (s - 1) * |R u| ≤ u ^ (s - 1) * (ε / 2 * u ^ (-k)) :=
              mul_le_mul_of_nonneg_left hR (rpow_pos_of_pos hu0 _).le
          _ = ε / 2 * u ^ (s - 1 - k) := by rw [hsplit]; ring
          _ ≤ _ := by linarith
    have hint1 : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    have hint2 : IntegrableOn (fun u : ℝ => u ^ (s - 1 - k)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    have hnorm := norm_integral_le_of_norm_le ((hint1.const_mul (C * U ^ 2)).add
      (hint2.const_mul (ε / 2))) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hpt))
    simp only [Pi.add_apply] at hnorm
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul, integral_Ioi_one_rpow (by norm_num),
      integral_Ioi_one_rpow (by linarith)] at hnorm
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_neg (by linarith : s - k < 0)]
    rw [Real.norm_eq_abs] at hnorm
    have e3 : -1 / (s - 1 - k + 1) = 1 / (k - s) := by
      rw [show s - 1 - k + 1 = -(k - s) by ring, div_neg, neg_div, neg_neg]
    rw [e3] at hnorm
    norm_num at hnorm
    have hks0 : 0 < k - s := by linarith
    calc -(s - k) * |∫ u in Ioi 1, u ^ (s - 1) * R u|
        ≤ (k - s) * (C * U ^ 2 + ε / 2 * (1 / (k - s))) := by
          rw [neg_sub]; exact mul_le_mul_of_nonneg_left (by simpa using hnorm) hks0.le
      _ = (k - s) * (C * U ^ 2) + ε / 2 := by field_simp
      _ < ε / (2 * (C * U ^ 2 + 1)) * (C * U ^ 2 + 1) + ε / 2 := by
          have : (k - s) * (C * U ^ 2) ≤ (k - s) * (C * U ^ 2 + 1) := by nlinarith
          nlinarith [mul_lt_mul_of_pos_right hks (by positivity : (0:ℝ) < C * U ^ 2 + 1)]
      _ = ε := by field_simp; ring
  have := hrem.const_add (-c)
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hdec s hs).symm


lemma measurable_erf : Measurable erf := continuous_erf.measurable

lemma measurable_m2Formula (β τ : ℝ) : Measurable (m2Formula β τ) := by
  unfold m2Formula
  have := measurable_erf
  fun_prop

/-- The leading late-time Mellin residue: `-Res_{s=-1} M_{m_τ^{(2)}} = erf(√(2β)τ)/(4√π(2β)^{3/2})`
(in the real-variable form `(s+1) M(s) → -c` as `s → -1⁻`). -/
theorem plateau_residue {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    Tendsto (fun s => (s + 1) * ∫ u in Ioi 1, u ^ (s - 1) * m2Formula β τ u) (𝓝[<] (-1))
      (𝓝 (-plateauCoeff β τ)) := by
  obtain ⟨C, hC⟩ := m2Formula_leading hβ hτ
  have hC0 : 0 ≤ C := by
    have := hC 1 le_rfl
    rw [div_one] at this
    exact (abs_nonneg _).trans this
  have h := tendsto_sub_mul_mellin (k := -1) (c := plateauCoeff β τ) (C := C)
    (G := m2Formula β τ) (measurable_m2Formula β τ).aestronglyMeasurable
    (fun u hu => by
      rw [neg_neg, rpow_one]
      calc _ ≤ C / u := hC u hu
        _ ≤ C * u := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (1:ℝ) ≤ u * u) hC0])
    (by
      have hlim : Tendsto (fun u : ℝ => C / u ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop 1] with u hu
      have hu0 : 0 < u := by linarith
      rw [neg_neg, rpow_one, rpow_neg_one, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos hu0]
      calc u⁻¹ * |m2Formula β τ u - plateauCoeff β τ * u| ≤ u⁻¹ * (C / u) := by
            gcongr; exact hC u hu
        _ = C / u ^ 2 := by field_simp)
  simpa [sub_neg_eq_add] using h

/-- The function `H` with `m^{(2)}_τ(u) = u · H(u^{-2})` (`eq:E|Z|2` written in `δ = u^{-2}`);
the coefficient of `u^{1-2g}` is the `g`-th Taylor coefficient of `H` at `0`. -/
def plateauH (β τ δ : ℝ) : ℝ :=
  exp (8 * β ^ 3 / 3 * δ) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) *
      erf (√(2 * β * (τ ^ 2 + β ^ 2 * δ))) +
    δ * (exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / 3 * δ) /
      (16 * π * (τ ^ 2 + β ^ 2 * δ) ^ (3 / 2 : ℝ)))

lemma m2Formula_eq_plateauH (β τ : ℝ) {u : ℝ} (hu : 0 < u) :
    m2Formula β τ u = u * plateauH β τ (1 / u ^ 2) := by
  simp only [m2Formula, plateauH]
  rw [show 8 * β ^ 3 / (3 * u ^ 2) = 8 * β ^ 3 / 3 * (1 / u ^ 2) by ring,
    show β ^ 2 / u ^ 2 = β ^ 2 * (1 / u ^ 2) by ring,
    show 2 * β ^ 3 / (3 * u ^ 2) = 2 * β ^ 3 / 3 * (1 / u ^ 2) by ring]
  have : 0 < (τ ^ 2 + β ^ 2 * (1 / u ^ 2)) ^ (3 / 2 : ℝ) ∨
      (τ ^ 2 + β ^ 2 * (1 / u ^ 2)) ^ (3 / 2 : ℝ) = 0 := by
    rcases (rpow_nonneg (by positivity : (0:ℝ) ≤ τ ^ 2 + β ^ 2 * (1 / u ^ 2)) (3 / 2)).lt_or_eq
      with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  rcases this with h | h
  · field_simp
  · rw [h]; simp; ring

lemma plateauH_zero {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    plateauH β τ 0 = plateauCoeff β τ := by
  simp only [plateauH, plateauCoeff, mul_zero, exp_zero, add_zero, zero_mul]
  rw [sqrt_mul (by linarith), sqrt_sq hτ.le]
  ring

/-- The paper's claimed `-Res_{s=1} M_{F_τ^{(2)}}`. -/
def plateauCoeff1 (β τ : ℝ) : ℝ :=
  (2 * β) ^ (3 / 2 : ℝ) / (12 * √π) * erf (√(2 * β) * τ) +
    β * exp (-2 * β * τ ^ 2) / (8 * π * τ) + exp (-2 * β * τ ^ 2) / (16 * π * τ ^ 3)

/-- The first Taylor coefficient of `H` at `0` is the paper's `-Res_{s=1}` formula. -/
theorem hasDerivAt_plateauH {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    HasDerivAt (plateauH β τ) (plateauCoeff1 β τ) 0 := by
  set K := 4 * √π * (2 * β) ^ (3 / 2 : ℝ) with hK
  -- exponential factor
  have h1 : HasDerivAt (fun δ : ℝ => exp (8 * β ^ 3 / 3 * δ) / K)
      (exp (8 * β ^ 3 / 3 * 0) * (8 * β ^ 3 / 3 * 1) / K) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (8 * β ^ 3 / 3)).exp).div_const K
  -- the error function factor
  have hq : HasDerivAt (fun δ : ℝ => 2 * β * (τ ^ 2 + β ^ 2 * δ)) (2 * β * (β ^ 2 * 1)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (β ^ 2)).const_add (τ ^ 2)).const_mul (2 * β)
  have hq0 : (2 * β * (τ ^ 2 + β ^ 2 * 0)) ≠ 0 := by rw [mul_zero, add_zero]; positivity
  have hs := hq.sqrt hq0
  have h2 := (hasDerivAt_erf (√(2 * β * (τ ^ 2 + β ^ 2 * 0)))).comp (0 : ℝ) hs
  -- disconnected factor
  have hden : HasDerivAt (fun δ : ℝ => 16 * π * (τ ^ 2 + β ^ 2 * δ) ^ (3 / 2 : ℝ))
      (16 * π * (β ^ 2 * 1 * (3 / 2 : ℝ) * (τ ^ 2 + β ^ 2 * 0) ^ ((3 / 2 : ℝ) - 1))) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul (β ^ 2)).const_add (τ ^ 2)).rpow_const (p := 3 / 2)
      (Or.inl (by simp only [id, mul_zero, add_zero]; positivity))).const_mul (16 * π)
  have hnum : HasDerivAt (fun δ : ℝ => exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / 3 * δ))
      (exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / 3 * 0) * (2 * β ^ 3 / 3 * 1)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (2 * β ^ 3 / 3)).const_add (-2 * β * τ ^ 2)).exp
  have hg := hnum.div hden (by rw [mul_zero, add_zero]; positivity)
  have h3 := (hasDerivAt_id (0 : ℝ)).mul hg
  have htot := (h1.mul h2).add h3
  unfold plateauH
  convert htot using 1
  · funext δ
    simp only [hK, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Function.comp_apply, id]
  -- algebra
  simp only [mul_zero, add_zero, exp_zero, id, zero_mul, one_mul, mul_one, Function.comp_apply,
    Pi.div_apply]
  rw [sq_sqrt (by positivity), rpow_three_halves_sq hτ.le, sqrt_mul (by linarith),
    sqrt_sq hτ.le, hK]
  unfold plateauCoeff1
  rw [rpow_three_halves (by linarith), show -(2 * β * τ ^ 2) = -2 * β * τ ^ 2 by ring]
  have hs2 : √(2 * β) ^ 2 = 2 * β := sq_sqrt (by linarith)
  have hsp : √π ^ 2 = π := sq_sqrt pi_pos.le
  have := sqrt_pi_pos
  have : 0 < √(2 * β) := sqrt_pos.2 (by linarith)
  field_simp
  rw [hs2]
  linear_combination 9216 * β ^ 2 * τ ^ 2 * rexp (-(2 * β * τ ^ 2)) * hsp


/-- The first subleading late-time residue: `-Res_{s=1}` of the transform of
`m^{(2)}_τ(u) - u·plateauCoeff` equals the paper's formula `plateauCoeff1`.  (Subtracting the
leading term `c u` only changes the transform by `-c/(s+1)`, which is regular at `s = 1`.) -/
theorem plateau_residue_one {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    Tendsto (fun s => (s - 1) *
        ∫ u in Ioi 1, u ^ (s - 1) * (m2Formula β τ u - plateauCoeff β τ * u))
      (𝓝[<] 1) (𝓝 (-plateauCoeff1 β τ)) := by
  obtain ⟨C, hC⟩ := m2Formula_leading hβ hτ
  apply tendsto_sub_mul_mellin (k := 1) (C := C + |plateauCoeff1 β τ|)
  · exact ((measurable_m2Formula β τ).sub (measurable_id.const_mul _)).aestronglyMeasurable
  · intro u hu
    have hu0 : 0 < u := by linarith
    rw [rpow_neg_one]
    calc |m2Formula β τ u - plateauCoeff β τ * u - plateauCoeff1 β τ * u⁻¹|
        ≤ |m2Formula β τ u - plateauCoeff β τ * u| + |plateauCoeff1 β τ * u⁻¹| := abs_sub _ _
      _ ≤ C / u + |plateauCoeff1 β τ| * u⁻¹ := by
          rw [abs_mul, abs_inv, abs_of_pos hu0]
          gcongr
          exact hC u hu
      _ = (C + |plateauCoeff1 β τ|) * u⁻¹ := by ring
  · have hslope := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_plateauH hβ hτ)
    have hδ : Tendsto (fun u : ℝ => 1 / u ^ 2) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).congr
          (fun u => by simp [one_div])
      · filter_upwards [eventually_gt_atTop 0] with u hu
        exact (one_div_pos.2 (by positivity)).ne'
    have := (hslope.comp hδ).sub_const (plateauCoeff1 β τ)
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    simp only [Function.comp, slope_def_field]
    rw [rpow_one, rpow_neg_one, m2Formula_eq_plateauH β τ hu, ← plateauH_zero hβ hτ]
    field_simp
    ring

lemma tendsto_erf_sqrt_mul_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun τ => erf (√(2 * β) * τ)) atTop (𝓝 1) :=
  tendsto_erf_atTop.comp (tendsto_id.const_mul_atTop (sqrt_pos.2 (by linarith)))

lemma tendsto_exp_div_pow {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun τ : ℝ => exp (-2 * β * τ ^ 2) / τ ^ n) atTop (𝓝 0) := by
  have hE : Tendsto (fun τ : ℝ => exp (-2 * β * τ ^ 2)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith))
  have hI : Tendsto (fun τ : ℝ => (τ ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hn)
  simpa [div_eq_mul_inv] using hE.mul hI

/-- Plateau height, `g = 0`: `lim_{τ→∞} [-Res_{s=-1}] = 1/(4√π(2β)^{3/2})`. -/
theorem plateauCoeff_tendsto_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (plateauCoeff β) atTop
      (𝓝 (1 / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) * (8 * β ^ 3 / 3) ^ 0 / (Nat.factorial 0))) := by
  have := (tendsto_erf_sqrt_mul_atTop hβ).div_const (4 * √π * (2 * β) ^ (3 / 2 : ℝ))
  have e : plateauCoeff β = fun τ => erf (√(2 * β) * τ) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) := rfl
  rw [e]
  convert this using 2
  simp

lemma two_beta_three_halves_sq {β : ℝ} (hβ : 0 < β) :
    (2 * β) ^ (3 / 2 : ℝ) * (2 * β) ^ (3 / 2 : ℝ) = 8 * β ^ 3 := by
  rw [← rpow_add (by linarith)]; norm_num; ring

/-- Plateau height, `g = 1`: `lim_{τ→∞} [-Res_{s=1}] = (8β³/3)/(4√π(2β)^{3/2})`. -/
theorem plateauCoeff1_tendsto_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (plateauCoeff1 β) atTop
      (𝓝 (1 / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) * (8 * β ^ 3 / 3) ^ 1 / (Nat.factorial 1))) := by
  have h := (((tendsto_erf_sqrt_mul_atTop hβ).const_mul ((2 * β) ^ (3 / 2 : ℝ) / (12 * √π))).add
    ((tendsto_exp_div_pow hβ one_ne_zero).const_mul (β / (8 * π)))).add
    ((tendsto_exp_div_pow hβ (by norm_num : (3 : ℕ) ≠ 0)).const_mul (1 / (16 * π)))
  have e : ∀ τ, plateauCoeff1 β τ = (2 * β) ^ (3 / 2 : ℝ) / (12 * √π) * erf (√(2 * β) * τ) +
      β / (8 * π) * (exp (-2 * β * τ ^ 2) / τ ^ 1) +
      1 / (16 * π) * (exp (-2 * β * τ ^ 2) / τ ^ 3) := by
    intro τ; unfold plateauCoeff1; ring
  rw [funext e]
  convert h using 2
  have h8 := two_beta_three_halves_sq hβ
  have : 0 < (2 * β) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (by linarith) _
  have := sqrt_pi_pos
  rw [show 8 * β ^ 3 / 3 = (2 * β) ^ (3 / 2 : ℝ) * (2 * β) ^ (3 / 2 : ℝ) / 3 by rw [h8]]
  simp only [Nat.factorial, Nat.cast_one, mul_zero, add_zero, mul_one, pow_one, div_one]
  field_simp
  ring

/-- The paper's claimed `-Res_{s=3} M_{F_τ^{(2)}}`. -/
def plateauCoeff3 (β τ : ℝ) : ℝ :=
  (2 * β) ^ (9 / 2 : ℝ) / (72 * √π) * erf (√(2 * β) * τ) +
    exp (-2 * β * τ ^ 2) / π * (5 * β ^ 4 / (24 * τ) - β ^ 3 / (32 * τ ^ 3)) +
    exp (-2 * β * τ ^ 2) / (16 * π * τ ^ 3) * (2 * β ^ 3 / 3 - 3 * β ^ 2 / (2 * τ ^ 2))

/-- Plateau height, `g = 2`: `lim_{τ→∞} [-Res_{s=3}] = (8β³/3)²/(2! · 4√π(2β)^{3/2})`. -/
theorem plateauCoeff3_tendsto_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (plateauCoeff3 β) atTop
      (𝓝 (1 / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) * (8 * β ^ 3 / 3) ^ 2 / (Nat.factorial 2))) := by
  have h := (((((tendsto_erf_sqrt_mul_atTop hβ).const_mul
    ((2 * β) ^ (9 / 2 : ℝ) / (72 * √π))).add
    ((tendsto_exp_div_pow hβ one_ne_zero).const_mul (5 * β ^ 4 / (24 * π)))).sub
    ((tendsto_exp_div_pow hβ (by norm_num : (3 : ℕ) ≠ 0)).const_mul (β ^ 3 / (32 * π)))).add
    ((tendsto_exp_div_pow hβ (by norm_num : (3 : ℕ) ≠ 0)).const_mul (2 * β ^ 3 / (48 * π)))).sub
    ((tendsto_exp_div_pow hβ (by norm_num : (5 : ℕ) ≠ 0)).const_mul (3 * β ^ 2 / (32 * π)))
  have e : ∀ τ, plateauCoeff3 β τ = (2 * β) ^ (9 / 2 : ℝ) / (72 * √π) * erf (√(2 * β) * τ) +
      5 * β ^ 4 / (24 * π) * (exp (-2 * β * τ ^ 2) / τ ^ 1) -
      β ^ 3 / (32 * π) * (exp (-2 * β * τ ^ 2) / τ ^ 3) +
      2 * β ^ 3 / (48 * π) * (exp (-2 * β * τ ^ 2) / τ ^ 3) -
      3 * β ^ 2 / (32 * π) * (exp (-2 * β * τ ^ 2) / τ ^ 5) := by
    intro τ; unfold plateauCoeff3; ring
  rw [funext e]
  convert h using 2
  have h8 := two_beta_three_halves_sq hβ
  have h92 : (2 * β) ^ (9 / 2 : ℝ) = (2 * β) ^ 3 * (2 * β) ^ (3 / 2 : ℝ) := by
    rw [show (9 / 2 : ℝ) = 3 + 3 / 2 by norm_num, rpow_add (by linarith),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h83 : (2 * β) ^ 3 = (2 * β) ^ (3 / 2 : ℝ) * (2 * β) ^ (3 / 2 : ℝ) := by rw [h8]; ring
  rw [h92, h83]
  have : 0 < (2 * β) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (by linarith) _
  have := sqrt_pi_pos
  rw [show 8 * β ^ 3 / 3 = (2 * β) ^ (3 / 2 : ℝ) * (2 * β) ^ (3 / 2 : ℝ) / 3 by rw [h8]]
  simp only [Nat.factorial, Nat.succ_eq_add_one, mul_zero, sub_zero, add_zero, mul_one]
  push_cast
  field_simp
  ring

/-- `eq:cl-plateauseries`: `u e^{8β³/(3u²)}/(4√π(2β)^{3/2}) = Σ_g u^{1-2g} (8β³/3)^g/g! /(4√π(2β)^{3/2})`. -/
theorem plateau_series (β : ℝ) {u : ℝ} (hu : 0 < u) :
    HasSum (fun g : ℕ => u ^ (1 - 2 * (g : ℤ)) *
        (1 / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) * (8 * β ^ 3 / 3) ^ g / (Nat.factorial g)))
      (u * exp (8 * β ^ 3 / (3 * u ^ 2)) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (8 * β ^ 3 / 3 / u ^ 2)
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 := h.mul_left (u / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)))
  rw [show 8 * β ^ 3 / (3 * u ^ 2) = 8 * β ^ 3 / 3 / u ^ 2 by ring]
  convert h2 using 1
  · funext g
    rw [zpow_sub₀ hu.ne', zpow_one, show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, div_pow (8 * β ^ 3 / 3) (u ^ 2), ← pow_mul]
    field_simp
  · ring

/-- `erf x / x → 2/√π` as `x → 0`. -/
lemma tendsto_erf_div_self : Tendsto (fun x => erf x / x) (𝓝[≠] 0) (𝓝 (2 / √π)) := by
  have h := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_erf 0)
  have e : slope erf 0 = fun x => erf x / x := by funext x; simp [slope_def_field]
  rw [e] at h
  simpa using h

/-- The ramp limit of the plateau coefficient: for `τ√β ≪ 1`,
`plateauCoeff β τ ≈ τ/(4πβ)`, so `u·plateauCoeff = T/(4πβ)`, the large-time cylinder ramp
`eq:ramp`. -/
theorem plateauCoeff_div_tendsto_ramp {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun τ => plateauCoeff β τ / τ) (𝓝[≠] 0) (𝓝 (1 / (4 * π * β))) := by
  have hs : 0 < √(2 * β) := sqrt_pos.2 (by linarith)
  have hmap : Tendsto (fun τ : ℝ => √(2 * β) * τ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Tendsto (fun τ : ℝ => √(2 * β) * τ) (𝓝 0) (𝓝 (√(2 * β) * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact mul_ne_zero hs.ne' hτ
  have h := ((tendsto_erf_div_self.comp hmap).const_mul
    (√(2 * β) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ))))
  have e : ∀ τ ∈ ({0}ᶜ : Set ℝ), plateauCoeff β τ / τ =
      √(2 * β) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) * ((fun x => erf x / x) ∘ fun τ => √(2 * β) * τ) τ := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := hτ
    simp only [Function.comp, plateauCoeff]
    field_simp
  have h2 := h.congr' ((eventually_nhdsWithin_of_forall e).mono fun τ hτ => hτ.symm)
  convert h2 using 2
  rw [rpow_three_halves (by linarith)]
  have := sqrt_pi_pos
  have hs2 : √(2 * β) ^ 2 = 2 * β := sq_sqrt (by linarith)
  have hsp : √π ^ 2 = π := sq_sqrt pi_pos.le
  field_simp
  exact hsp


/-- Consistency of `eq:sffairy` with the cylinder ramp `eq:ramp`: at fixed `T`, the connected
part `⟨Z_Ai(2β)⟩ erf(e^{-S₀}√(2β(β²+T²)))` tends to `√(β²+T²)/(4πβ)` as `e^{S₀} = u → ∞`. -/
theorem sff_connected_tendsto_ramp {β : ℝ} (hβ : 0 < β) (T : ℝ) :
    Tendsto (fun u : ℝ => u * exp (8 * β ^ 3 / (3 * u ^ 2)) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) *
        erf (u⁻¹ * √(2 * β * (β ^ 2 + T ^ 2)))) atTop
      (𝓝 (√(β ^ 2 + T ^ 2) / (4 * π * β))) := by
  have hK0 : 0 < √(2 * β * (β ^ 2 + T ^ 2)) := sqrt_pos.2 (by positivity)
  have hmap : Tendsto (fun u : ℝ => u⁻¹ * √(2 * β * (β ^ 2 + T ^ 2))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using tendsto_inv_atTop_zero.mul_const √(2 * β * (β ^ 2 + T ^ 2))
    · filter_upwards [eventually_gt_atTop 0] with u hu
      exact mul_ne_zero (inv_ne_zero hu.ne') hK0.ne'
  have hexp : Tendsto (fun u : ℝ => exp (8 * β ^ 3 / (3 * u ^ 2))) atTop (𝓝 1) := by
    have : Tendsto (fun u : ℝ => 8 * β ^ 3 / (3 * u ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))
    have h := (continuous_exp.tendsto 0).comp this
    rw [exp_zero] at h
    exact h
  have h := (hexp.mul (tendsto_erf_div_self.comp hmap)).const_mul
    (√(2 * β * (β ^ 2 + T ^ 2)) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)))
  have e : ∀ᶠ u in atTop, √(2 * β * (β ^ 2 + T ^ 2)) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) *
      (exp (8 * β ^ 3 / (3 * u ^ 2)) *
        ((fun x => erf x / x) ∘ fun u => u⁻¹ * √(2 * β * (β ^ 2 + T ^ 2))) u) =
      u * exp (8 * β ^ 3 / (3 * u ^ 2)) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) *
        erf (u⁻¹ * √(2 * β * (β ^ 2 + T ^ 2))) := by
    filter_upwards [eventually_gt_atTop 0] with u hu
    simp only [Function.comp]
    have : 0 < (2 * β) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (by linarith) _
    have := sqrt_pi_pos
    field_simp
  convert h.congr' e using 2
  rw [sqrt_mul (by linarith), rpow_three_halves (by linarith)]
  have := sqrt_pi_pos
  have hs : 0 < √(2 * β) := sqrt_pos.2 (by linarith)
  have hsp : √π ^ 2 = π := sq_sqrt pi_pos.le
  field_simp
  rw [hsp]

lemma exp_neg_le_quad {s : ℝ} (hs : 0 ≤ s) : exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
  have hd : ∀ x, HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - exp (-s)) (-1 + x + exp (-x)) x := by
    intro x
    have h1 := (((hasDerivAt_id' x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub
      ((hasDerivAt_neg x).exp)
    convert h1 using 1
    push_cast; ring
  have hmono : MonotoneOn (fun s : ℝ => 1 - s + s ^ 2 / 2 - exp (-s)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      (fun x _ => ?_)
    have := add_one_le_exp (-x); linarith
  have := hmono (Set.mem_Ici.2 le_rfl) hs hs
  simp at this
  linarith

lemma cubic_le_exp_neg {s : ℝ} (hs : 0 ≤ s) : 1 - s + s ^ 2 / 2 - s ^ 3 / 6 ≤ exp (-s) := by
  have hd : ∀ x, HasDerivAt (fun s : ℝ => exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
      (1 - x + x ^ 2 / 2 - exp (-x)) x := by
    intro x
    have h1 := ((hasDerivAt_neg x).exp).sub
      ((((hasDerivAt_id' x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub
        ((hasDerivAt_pow 3 x).div_const 6))
    convert h1 using 1
    push_cast; ring
  have hmono : MonotoneOn (fun s : ℝ => exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => ?_)
    rw [interior_Ici] at hx
    have := exp_neg_le_quad (le_of_lt hx); linarith
  have := hmono (Set.mem_Ici.2 le_rfl) hs hs
  simp at this
  linarith

lemma integral_poly_upper (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (1 - t ^ 2 + t ^ 4 / 2) = x - x ^ 3 / 3 + x ^ 5 / 10 := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => t - t ^ 3 / 3 + t ^ 5 / 10) (f' := fun t : ℝ => 1 - t ^ 2 + t ^ 4 / 2)
    (a := 0) (b := x)
    (fun t _ => by
      have h := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 10)
      convert h using 1; push_cast; ring)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [this]; ring

lemma integral_poly_lower (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6) =
      x - x ^ 3 / 3 + x ^ 5 / 10 - x ^ 7 / 42 := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => t - t ^ 3 / 3 + t ^ 5 / 10 - t ^ 7 / 42)
    (f' := fun t : ℝ => 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6) (a := 0) (b := x)
    (fun t _ => by
      have h := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 10)).sub ((hasDerivAt_pow 7 t).div_const 42)
      convert h using 1; push_cast; ring)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [this]; ring

lemma erf_taylor_bound_nonneg {x : ℝ} (hx : 0 ≤ x) :
    |erf x - 2 / √π * (x - x ^ 3 / 3 + x ^ 5 / 10)| ≤ 2 / √π * (x ^ 7 / 42) := by
  have hup : ∫ t in (0 : ℝ)..x, exp (-t ^ 2) ≤ x - x ^ 3 / 3 + x ^ 5 / 10 := by
    rw [← integral_poly_upper]
    refine intervalIntegral.integral_mono_on hx (continuous_gauss.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop) (fun t _ => ?_)
    have := exp_neg_le_quad (sq_nonneg t)
    rw [show (t ^ 2) ^ 2 = t ^ 4 by ring] at this
    exact this
  have hlo : x - x ^ 3 / 3 + x ^ 5 / 10 - x ^ 7 / 42 ≤ ∫ t in (0 : ℝ)..x, exp (-t ^ 2) := by
    rw [← integral_poly_lower]
    refine intervalIntegral.integral_mono_on hx
      (by apply Continuous.intervalIntegrable; fun_prop) (continuous_gauss.intervalIntegrable _ _)
      (fun t _ => ?_)
    have := cubic_le_exp_neg (sq_nonneg t)
    rw [show (t ^ 2) ^ 2 = t ^ 4 by ring, show (t ^ 2) ^ 3 = t ^ 6 by ring] at this
    exact this
  have hpos : 0 < 2 / √π := by have := sqrt_pi_pos; positivity
  rw [erf, ← mul_sub, abs_mul, abs_of_pos hpos]
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  rw [abs_le]; constructor <;> linarith

/-- Taylor bound for `erf` to fifth order: `erf x = (2/√π)(x - x³/3 + x⁵/10) + R`,
`|R| ≤ (2/√π)|x|⁷/42`. -/
theorem erf_taylor_bound (x : ℝ) :
    |erf x - 2 / √π * (x - x ^ 3 / 3 + x ^ 5 / 10)| ≤ 2 / √π * (|x| ^ 7 / 42) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact erf_taylor_bound_nonneg hx
  · have h := erf_taylor_bound_nonneg (le_of_lt (neg_pos.2 hx))
    rw [erf_neg] at h
    rw [abs_of_neg hx]
    calc |erf x - 2 / √π * (x - x ^ 3 / 3 + x ^ 5 / 10)|
        = |-erf x - 2 / √π * (-x - (-x) ^ 3 / 3 + (-x) ^ 5 / 10)| := by
          rw [← abs_neg]; congr 1; ring
      _ ≤ _ := h

/-- Small-`τ` expansion of the leading plateau coefficient (display after `eq:cl-plateauorders`):
with `T = τu`,
`u·erf(√(2β)τ)/(4√π(2β)^{3/2}) = T/(4πβ) - T³/(6πu²) + βT⁵/(10πu⁴) + R`,
`|R| ≤ β²|T|⁷/(21πu⁶)` (the size of the next term). -/
theorem plateau_small_tau_expansion {β : ℝ} (hβ : 0 < β) (T : ℝ) {u : ℝ} (hu : 0 < u) :
    |u * plateauCoeff β (T / u) -
        (T / (4 * π * β) - T ^ 3 / (6 * π * u ^ 2) + β * T ^ 5 / (10 * π * u ^ 4))|
      ≤ β ^ 2 * |T| ^ 7 / (21 * π * u ^ 6) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ β = s ^ 2 / 2 :=
    ⟨√(2 * β), sqrt_pos.2 (by linarith), by rw [sq_sqrt (by linarith)]; ring⟩
  have h2s : √(2 * (s ^ 2 / 2)) = s := by rw [show 2 * (s ^ 2 / 2) = s ^ 2 by ring, sqrt_sq hs.le]
  have hK : (2 * (s ^ 2 / 2)) ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [show 2 * (s ^ 2 / 2) = s ^ 2 by ring, sq_rpow_three_halves' hs.le]
  have hsp := sqrt_pi_pos
  have hsp2 : √π ^ 2 = π := sq_sqrt pi_pos.le
  have hb := erf_taylor_bound (s * (T / u))
  have hid : u * plateauCoeff (s ^ 2 / 2) (T / u) -
      (T / (4 * π * (s ^ 2 / 2)) - T ^ 3 / (6 * π * u ^ 2) + s ^ 2 / 2 * T ^ 5 / (10 * π * u ^ 4)) =
      u / (4 * √π * s ^ 3) * (erf (s * (T / u)) -
        2 / √π * (s * (T / u) - (s * (T / u)) ^ 3 / 3 + (s * (T / u)) ^ 5 / 10)) := by
    unfold plateauCoeff
    rw [h2s, hK]
    field_simp
    linear_combination (-24 * s * T * (u ^ 2 * 10 * (u ^ 2 * 3 - s ^ 2 * T ^ 2) +
      s ^ 4 * T ^ 4 * 3)) * hsp2
  rw [hid, abs_mul, abs_of_pos (by positivity)]
  calc u / (4 * √π * s ^ 3) * |erf (s * (T / u)) -
        2 / √π * (s * (T / u) - (s * (T / u)) ^ 3 / 3 + (s * (T / u)) ^ 5 / 10)|
      ≤ u / (4 * √π * s ^ 3) * (2 / √π * (|s * (T / u)| ^ 7 / 42)) := by gcongr
    _ = (s ^ 2 / 2) ^ 2 * |T| ^ 7 / (21 * π * u ^ 6) := by
      rw [abs_mul, abs_div, abs_of_pos hs, abs_of_pos hu]
      field_simp
      rw [hsp2]
      ring

/-- `eq:cl-onepointphase`, first line: the exponent of the one-boundary mean at `β + iτu`,
`(β+iτu)³/(3u²) = -iτ³u/3 - βτ² + iβ²τ/u + β³/(3u²)`. -/
theorem one_point_exponent (β τ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ((β : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I) ^ 3 / (3 * (u : ℂ) ^ 2) =
      -Complex.I * τ ^ 3 * u / 3 - β * τ ^ 2 + Complex.I * β ^ 2 * τ / u + β ^ 3 / (3 * u ^ 2) := by
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by
    rw [pow_succ, Complex.I_sq]; ring]
  ring

lemma cpow_ofReal_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hz), Complex.cpow_def_of_ne_zero hr',
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr hz, ← Complex.exp_add,
    Complex.ofReal_log hr.le]
  ring_nf

lemma I_cpow_neg_three_halves : Complex.I ^ (-(3 / 2 : ℂ)) = Complex.exp (-(3 * π / 4) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
  ring_nf

/-- `eq:cl-onepointphase`, second line: `(β+iτu)^{-3/2} = e^{-3πi/4}(τu)^{-3/2}(1+O(u^{-1}))`,
stated as `(β+iτu)^{-3/2}(τu)^{3/2} - e^{-3πi/4} = O(u^{-1})` for `τ > 0`. -/
theorem one_point_prefactor {β τ : ℝ} (hτ : 0 < τ) :
    (fun u : ℝ => ((β : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ)) *
        ((τ * u : ℝ) : ℂ) ^ (3 / 2 : ℂ) - Complex.exp (-(3 * π / 4) * Complex.I))
      =O[atTop] (fun u : ℝ => u⁻¹) := by
  have hI : Complex.I ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hf := (Complex.hasStrictDerivAt_cpow_const (c := -(3 / 2 : ℂ)) hI).hasDerivAt.isBigO_sub
  have hz : Tendsto (fun u : ℝ => Complex.I + ((β / (τ * u) : ℝ) : ℂ)) atTop (𝓝 Complex.I) := by
    have h0 : Tendsto (fun u : ℝ => β / (τ * u)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hτ)
    have := (Complex.continuous_ofReal.tendsto 0).comp h0
    simpa using tendsto_const_nhds.add this
  have h1 := hf.comp_tendsto hz
  have h2 : (fun u : ℝ => (Complex.I + ((β / (τ * u) : ℝ) : ℂ)) - Complex.I) =O[atTop]
      (fun u : ℝ => u⁻¹) := by
    refine IsBigO.of_bound (|β| / τ) ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hu]
    rw [abs_div, abs_of_pos (by positivity : 0 < τ * u)]
    field_simp
    rfl
  refine (h1.trans h2).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_gt_atTop 0] with u hu
  have hr : 0 < τ * u := by positivity
  have hzne : Complex.I + ((β / (τ * u) : ℝ) : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [Complex.add_im, Complex.I_im, Complex.ofReal_im, Complex.zero_im] at this
    norm_num at this
  have hsplit : (β : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I =
      ((τ * u : ℝ) : ℂ) * (Complex.I + ((β / (τ * u) : ℝ) : ℂ)) := by
    have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
    push_cast
    field_simp
    ring
  simp only [Function.comp]
  have hr0 : ((τ * u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hne : ((τ * u : ℝ) : ℂ) ^ (3 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hr0 h.1
  have hcancel : ((τ * u : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)) * ((τ * u : ℝ) : ℂ) ^ (3 / 2 : ℂ) = 1 := by
    rw [Complex.cpow_neg]; exact inv_mul_cancel₀ hne
  rw [hsplit, cpow_ofReal_mul hr hzne, I_cpow_neg_three_halves]
  linear_combination (-(Complex.I + ((β / (τ * u) : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ))) * hcancel


/-! ## Section 6: a rank-changing defect -/

/-- The scaled rank separation of `§6`, `μ = σ (2e^{-S₀})^{1/3}` with `σ = k/(2L^{2/3})`,
written with `u = e^{S₀}`. -/
def defectMu (k L u : ℝ) : ℝ := k / (2 * L ^ (2 / 3 : ℝ)) * (2 / u) ^ (1 / 3 : ℝ)

/-- `μ` is a fixed multiple of the ratio `k/(L^{2/3} e^{S₀/3})`. -/
theorem defectMu_eq_ratio (k : ℝ) {L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    defectMu k L u = 2 ^ (1 / 3 : ℝ) / 2 * (k / (L ^ (2 / 3 : ℝ) * u ^ (1 / 3 : ℝ))) := by
  rw [defectMu, div_rpow (by norm_num) hu.le]
  have : 0 < L ^ (2 / 3 : ℝ) := rpow_pos_of_pos hL _
  have : 0 < u ^ (1 / 3 : ℝ) := rpow_pos_of_pos hu _
  field_simp

/-- The three regimes of `§6` (`μ → 0`, finite, `∞` according as `k ≪`, `∼`, `≫ L^{2/3}e^{S₀/3}`):
first regime. -/
theorem defectMu_tendsto_zero {α : Type*} {l : Filter α} {k L u : α → ℝ}
    (hL : ∀ a, 0 < L a) (hu : ∀ a, 0 < u a)
    (h : Tendsto (fun a => k a / (L a ^ (2 / 3 : ℝ) * u a ^ (1 / 3 : ℝ))) l (𝓝 0)) :
    Tendsto (fun a => defectMu (k a) (L a) (u a)) l (𝓝 0) := by
  have := h.const_mul (2 ^ (1 / 3 : ℝ) / 2)
  rw [mul_zero] at this
  exact this.congr fun a => (defectMu_eq_ratio _ (hL a) (hu a)).symm

/-- Second regime: `k ∼ c L^{2/3}e^{S₀/3}` gives a finite `μ = 2^{1/3} c/2`. -/
theorem defectMu_tendsto_finite {α : Type*} {l : Filter α} {k L u : α → ℝ} {c : ℝ}
    (hL : ∀ a, 0 < L a) (hu : ∀ a, 0 < u a)
    (h : Tendsto (fun a => k a / (L a ^ (2 / 3 : ℝ) * u a ^ (1 / 3 : ℝ))) l (𝓝 c)) :
    Tendsto (fun a => defectMu (k a) (L a) (u a)) l (𝓝 (2 ^ (1 / 3 : ℝ) / 2 * c)) :=
  (h.const_mul _).congr fun a => (defectMu_eq_ratio _ (hL a) (hu a)).symm

/-- Third regime: `k ≫ L^{2/3}e^{S₀/3}` gives `μ → ∞`. -/
theorem defectMu_tendsto_atTop {α : Type*} {l : Filter α} {k L u : α → ℝ}
    (hL : ∀ a, 0 < L a) (hu : ∀ a, 0 < u a)
    (h : Tendsto (fun a => k a / (L a ^ (2 / 3 : ℝ) * u a ^ (1 / 3 : ℝ))) l atTop) :
    Tendsto (fun a => defectMu (k a) (L a) (u a)) l atTop :=
  (h.const_mul_atTop (by positivity)).congr fun a => (defectMu_eq_ratio _ (hL a) (hu a)).symm

/-- The coupling at rank `L`, `u_L = log₂ L`. -/
def uRank (L : ℕ) : ℝ := Real.logb 2 L

/-- `eq:kmu(L)`: `k_μ(L) = ⌊2μ(u_L/2)^{1/3}L^{2/3}⌋`. -/
def kMu (μ : ℝ) (L : ℕ) : ℕ := ⌊2 * μ * (uRank L / 2) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ)⌋₊

lemma one_le_uRank {L : ℕ} (hL : 2 ≤ L) : 1 ≤ uRank L := by
  rw [uRank, Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
  simpa using (show (2 : ℝ) ≤ L by exact_mod_cast hL)

lemma uRank_pos {L : ℕ} (hL : 2 ≤ L) : 0 < uRank L := lt_of_lt_of_le one_pos (one_le_uRank hL)

/-- With the choice `eq:kmu(L)`, the actual scaled separation differs from the prescribed `μ`
only by the rounding: `|μ_L - μ| ≤ (2/u_L)^{1/3}/(2L^{2/3})`. -/
theorem defectMu_kMu_sub_le {μ : ℝ} (hμ : 0 ≤ μ) {L : ℕ} (hL : 2 ≤ L) :
    |defectMu (kMu μ L) L (uRank L) - μ| ≤ (2 / uRank L) ^ (1 / 3 : ℝ) / (2 * (L : ℝ) ^ (2 / 3 : ℝ)) := by
  have hu := uRank_pos hL
  have hL0 : (0 : ℝ) < L := by positivity
  set X := 2 * μ * (uRank L / 2) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hk1 : ((kMu μ L : ℕ) : ℝ) ≤ X := Nat.floor_le hX0
  have hk2 : X < (kMu μ L : ℝ) + 1 := Nat.lt_floor_add_one X
  have hμX : defectMu X L (uRank L) = μ := by
    rw [defectMu, hX]
    have h1 : (uRank L / 2) ^ (1 / 3 : ℝ) * (2 / uRank L) ^ (1 / 3 : ℝ) = 1 := by
      rw [← mul_rpow (by positivity) (by positivity)]
      rw [show uRank L / 2 * (2 / uRank L) = 1 by field_simp, one_rpow]
    have : 0 < (L : ℝ) ^ (2 / 3 : ℝ) := rpow_pos_of_pos hL0 _
    field_simp
    linear_combination μ * h1
  have e : defectMu (kMu μ L) L (uRank L) - defectMu X L (uRank L) =
      ((kMu μ L : ℝ) - X) * ((2 / uRank L) ^ (1 / 3 : ℝ) / (2 * (L : ℝ) ^ (2 / 3 : ℝ))) := by
    simp only [defectMu]; ring
  have e' : defectMu (kMu μ L) L (uRank L) - μ =
      ((kMu μ L : ℝ) - X) * ((2 / uRank L) ^ (1 / 3 : ℝ) / (2 * (L : ℝ) ^ (2 / 3 : ℝ))) := by
    rw [← e, hμX]
  rw [e', abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (2 / uRank L) ^ (1 / 3 : ℝ) /
    (2 * (L : ℝ) ^ (2 / 3 : ℝ)))]
  have : |((kMu μ L : ℕ) : ℝ) - X| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc |((kMu μ L : ℕ) : ℝ) - X| * ((2 / uRank L) ^ (1 / 3 : ℝ) / (2 * (L : ℝ) ^ (2 / 3 : ℝ)))
      ≤ 1 * ((2 / uRank L) ^ (1 / 3 : ℝ) / (2 * (L : ℝ) ^ (2 / 3 : ℝ))) := by gcongr
    _ = _ := one_mul _

/-- Consequently `μ_L → μ` as `L → ∞`. -/
theorem defectMu_kMu_tendsto {μ : ℝ} (hμ : 0 ≤ μ) :
    Tendsto (fun L : ℕ => defectMu (kMu μ L) L (uRank L)) atTop (𝓝 μ) := by
  have hlim : Tendsto (fun L : ℕ => 2 ^ (1 / 3 : ℝ) / (2 * (L : ℝ) ^ (2 / 3 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_rpow_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with L hL
  rw [Real.norm_eq_abs]
  refine (defectMu_kMu_sub_le hμ hL).trans ?_
  have hu := one_le_uRank hL
  exact div_le_div_of_nonneg_right
    (rpow_le_rpow (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith) (by norm_num))
    (by positivity)

/-- `eq:cl-du` with two-sided bounds: for `2k ≤ L`,
`k/(L log 2) ≤ u_L - u_{L-k} ≤ 2k/(L log 2)` and `u_L - u_{L-k} ≤ 1`. -/
theorem coupling_diff_bounds {L k : ℕ} (hk : 2 * k ≤ L) (hL : 0 < L) :
    (k : ℝ) / (L * Real.log 2) ≤ uRank L - uRank (L - k) ∧
      uRank L - uRank (L - k) ≤ 2 * k / (L * Real.log 2) ∧
      uRank L - uRank (L - k) ≤ 1 := by
  have hkL : k ≤ L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hcast : ((L - k : ℕ) : ℝ) = L - k := by push_cast [hkL]; ring
  have hk2 : (2 : ℝ) * k ≤ L := by exact_mod_cast hk
  have hr : (0 : ℝ) < L - k := by
    have : (0:ℝ) ≤ k := by positivity
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiff : uRank L - uRank (L - k) = Real.log (L / (L - k)) / Real.log 2 := by
    rw [uRank, uRank, hcast, Real.logb, Real.logb, Real.log_div hLr.ne' hr.ne']
    ring
  rw [hdiff]
  have hq : 0 < (L : ℝ) / (L - k) := div_pos hLr hr
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hlog2]
    have := Real.one_sub_inv_le_log_of_pos hq
    rw [inv_div] at this
    have e : 1 - (L - k) / L = (k : ℝ) / L := by field_simp; ring
    rw [e] at this
    have : (k : ℝ) / L * L ≤ Real.log (L / (L - k)) * L := by gcongr
    rw [div_mul_cancel₀ _ hLr.ne'] at this
    nlinarith
  · rw [div_le_div_iff₀ hlog2 (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos hq
    have e : (L : ℝ) / (L - k) - 1 = k / (L - k) := by field_simp; ring
    rw [e] at h1
    have h2 : (k : ℝ) / (L - k) ≤ 2 * k / L := by
      rw [div_le_div_iff₀ hr hLr]
      have : (0:ℝ) ≤ k := by positivity
      nlinarith
    have : Real.log (L / (L - k)) * L ≤ 2 * k := by
      have := h1.trans h2
      rwa [le_div_iff₀ hLr] at this
    nlinarith
  · rw [div_le_one hlog2]
    apply Real.log_le_log hq
    rw [div_le_iff₀ hr]; linarith

/-- `u_L^a L^{-b} → 0` for `b > 0`: powers of `u_L = log₂ L` lose against powers of `L`. -/
lemma tendsto_uRank_rpow_mul_rpow_neg (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L : ℕ => uRank L ^ a * (L : ℝ) ^ (-b)) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := h.const_mul ((Real.log 2)⁻¹ ^ a)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  simp only [Function.comp, uRank, Real.logb]
  rw [div_eq_mul_inv, mul_rpow hlog (by positivity), rpow_def_of_pos hL0]
  ring_nf

lemma kMu_le {μ : ℝ} (hμ : 0 ≤ μ) {L : ℕ} (hL : 2 ≤ L) :
    (kMu μ L : ℝ) ≤ 2 * μ * (uRank L / 2) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ) :=
  Nat.floor_le (by have := uRank_pos hL; positivity)

/-- Eventually `2k_μ(L) ≤ L`, since `k_μ(L) ∼ u_L^{1/3}L^{2/3} ≪ L`. -/
lemma eventually_two_kMu_le {μ : ℝ} (hμ : 0 ≤ μ) : ∀ᶠ L : ℕ in atTop, 2 * kMu μ L ≤ L := by
  have h := (tendsto_uRank_rpow_mul_rpow_neg (1 / 3) (b := 1 / 3) (by norm_num)).const_mul
    (4 * μ * 2 ^ (-(1 / 3) : ℝ))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 2] with L hL hL2
  have hL0 : (0 : ℝ) < L := by positivity
  have hu := uRank_pos hL2
  have hk := kMu_le hμ hL2
  have key : 2 * (kMu μ L : ℝ) ≤ L := by
    have e : 2 * (2 * μ * (uRank L / 2) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ)) =
        4 * μ * 2 ^ (-(1 / 3) : ℝ) * (uRank L ^ (1 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3) : ℝ)) * L := by
      rw [div_rpow hu.le (by norm_num), rpow_neg (by norm_num), rpow_neg hL0.le]
      have h23 : (L : ℝ) ^ (2 / 3 : ℝ) * ((L : ℝ) ^ (1 / 3 : ℝ)) = L := by
        rw [← rpow_add hL0]; norm_num
      have : 0 < (L : ℝ) ^ (1 / 3 : ℝ) := rpow_pos_of_pos hL0 _
      have : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) := rpow_pos_of_pos two_pos _
      field_simp
      linear_combination (4 * μ) * h23
    have : 2 * (kMu μ L : ℝ) ≤ 4 * μ * 2 ^ (-(1 / 3) : ℝ) *
        (uRank L ^ (1 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3) : ℝ)) * L := by rw [← e]; linarith
    nlinarith
  exact_mod_cast key

/-- `eq:cl-couplingdiff`, first part: eventually
`0 ≤ u_L - u_{r_μ(L)} ≤ 2^{5/3} μ u_L^{1/3} L^{-1/3}/log 2`. -/
theorem coupling_diff_le {μ : ℝ} (hμ : 0 ≤ μ) : ∀ᶠ L : ℕ in atTop,
    0 ≤ uRank L - uRank (L - kMu μ L) ∧
      uRank L - uRank (L - kMu μ L) ≤
        2 ^ (5 / 3 : ℝ) * μ * uRank L ^ (1 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3) : ℝ) / Real.log 2 := by
  filter_upwards [eventually_two_kMu_le hμ, eventually_ge_atTop 2] with L hk hL2
  obtain ⟨h1, h2, -⟩ := coupling_diff_bounds hk (by omega)
  have hL0 : (0 : ℝ) < L := by positivity
  have hu := uRank_pos hL2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨le_trans (by positivity) h1, h2.trans ?_⟩
  have hk' := kMu_le hμ hL2
  have e : 2 * (2 * μ * (uRank L / 2) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ)) / (L * Real.log 2) =
      2 ^ (5 / 3 : ℝ) * μ * uRank L ^ (1 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3) : ℝ) / Real.log 2 := by
    rw [div_rpow hu.le (by norm_num), rpow_neg hL0.le]
    have h23 : (L : ℝ) ^ (2 / 3 : ℝ) * ((L : ℝ) ^ (1 / 3 : ℝ)) = L := by
      rw [← rpow_add hL0]; norm_num
    have h53 : (2 : ℝ) ^ (5 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
      rw [← rpow_add two_pos]; norm_num
    have : 0 < (L : ℝ) ^ (1 / 3 : ℝ) := rpow_pos_of_pos hL0 _
    have : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) := rpow_pos_of_pos two_pos _
    field_simp
    linear_combination (4 * μ) * h23 - (μ * L) * h53
  rw [← e]
  gcongr

/-- `eq:cl-couplingdiff`: the two corners have the same coupling to all perturbative orders,
`u_L^n (u_L - u_{r_μ(L)}) → 0` for every `n`. -/
theorem coupling_diff_beyond_all_orders {μ : ℝ} (hμ : 0 ≤ μ) (n : ℝ) :
    Tendsto (fun L : ℕ => uRank L ^ n * (uRank L - uRank (L - kMu μ L))) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := (tendsto_uRank_rpow_mul_rpow_neg (n + 1 / 3) (b := 1 / 3) (by norm_num)).const_mul
    (2 ^ (5 / 3 : ℝ) * μ / Real.log 2)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [coupling_diff_le hμ, eventually_ge_atTop 2] with L hd hL2
    exact mul_nonneg (rpow_nonneg (uRank_pos hL2).le _) hd.1
  · filter_upwards [coupling_diff_le hμ, eventually_ge_atTop 2] with L hd hL2
    have hu := uRank_pos hL2
    calc uRank L ^ n * (uRank L - uRank (L - kMu μ L))
        ≤ uRank L ^ n * (2 ^ (5 / 3 : ℝ) * μ * uRank L ^ (1 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3) : ℝ) /
          Real.log 2) := by gcongr; exact hd.2
      _ = _ := by rw [rpow_add hu]; ring

/-- `eq:cl-couplingdiff`, second part: eventually
`0 ≤ u_{r_μ(L)}^{-1} - u_L^{-1} ≤ 2^{8/3} μ u_L^{-5/3} L^{-1/3}/log 2`. -/
theorem inv_coupling_diff_le {μ : ℝ} (hμ : 0 ≤ μ) : ∀ᶠ L : ℕ in atTop,
    0 ≤ (uRank (L - kMu μ L))⁻¹ - (uRank L)⁻¹ ∧
      (uRank (L - kMu μ L))⁻¹ - (uRank L)⁻¹ ≤
        2 ^ (8 / 3 : ℝ) * μ * uRank L ^ (-(5 / 3) : ℝ) * (L : ℝ) ^ (-(1 / 3) : ℝ) / Real.log 2 := by
  filter_upwards [coupling_diff_le hμ, eventually_two_kMu_le hμ, eventually_ge_atTop 4]
    with L hd hk hL4
  obtain ⟨-, -, h1⟩ := coupling_diff_bounds hk (by omega)
  have hu2 : 2 ≤ uRank L := by
    rw [uRank, Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    have : (4 : ℝ) ≤ L := by exact_mod_cast hL4
    norm_num; linarith
  have hu := (by linarith : (0:ℝ) < uRank L)
  have hur : uRank L / 2 ≤ uRank (L - kMu μ L) := by linarith
  have hur0 : 0 < uRank (L - kMu μ L) := by linarith
  have e : (uRank (L - kMu μ L))⁻¹ - (uRank L)⁻¹ =
      (uRank L - uRank (L - kMu μ L)) / (uRank L * uRank (L - kMu μ L)) := by
    field_simp
  rw [e]
  refine ⟨div_nonneg hd.1 (by positivity), ?_⟩
  have hL0 : (0 : ℝ) < L := by positivity
  calc (uRank L - uRank (L - kMu μ L)) / (uRank L * uRank (L - kMu μ L))
      ≤ (uRank L - uRank (L - kMu μ L)) / (uRank L * (uRank L / 2)) := by
        gcongr; exact hd.1
    _ ≤ (2 ^ (5 / 3 : ℝ) * μ * uRank L ^ (1 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3) : ℝ) / Real.log 2) /
          (uRank L * (uRank L / 2)) := by gcongr; exact hd.2
    _ = _ := by
      have h83 : (2 : ℝ) ^ (8 / 3 : ℝ) = 2 * 2 ^ (5 / 3 : ℝ) := by
        rw [show (8 / 3 : ℝ) = 1 + 5 / 3 by norm_num, rpow_add two_pos, rpow_one]
      have h53 : uRank L ^ (-(5 / 3) : ℝ) * (uRank L * uRank L) = uRank L ^ (1 / 3 : ℝ) := by
        rw [show uRank L * uRank L = uRank L ^ (2 : ℝ) by norm_cast; ring, ← rpow_add hu]
        norm_num
      rw [h83, ← h53]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      field_simp


/-- `eq:cl-trumpetsplit`: with `λ = (2e^{-S₀})^{1/3}` (so `λ³ = 2e^{-S₀}`), `t_i = β_iλ²`,
`a = λv`, `b = λv'` and `da db = λ² dv dv'`, the product of the two elementary integrals
`eq:Aiintegral` is the product of two trumpets at `ℓ = v - v'` times the dressing factor. -/
theorem trumpet_split {β₁ β₂ S₀ lam : ℝ} (h1 : 0 < β₁) (h2 : 0 < β₂) (hl : 0 < lam)
    (hlam : lam ^ 3 = 2 * exp (-S₀)) (v v' : ℝ) :
    lam ^ 2 * (exp ((β₁ * lam ^ 2) ^ 3 / 12 - β₁ * lam ^ 2 * (lam * v + lam * v') / 2 -
          (lam * v - lam * v') ^ 2 / (4 * (β₁ * lam ^ 2))) / (2 * √(π * (β₁ * lam ^ 2)))) *
      (exp ((β₂ * lam ^ 2) ^ 3 / 12 - β₂ * lam ^ 2 * (lam * v + lam * v') / 2 -
          (lam * v - lam * v') ^ 2 / (4 * (β₂ * lam ^ 2))) / (2 * √(π * (β₂ * lam ^ 2)))) =
    trumpet β₁ (v - v') * trumpet β₂ (v - v') *
      exp (exp (-2 * S₀) * (β₁ ^ 3 + β₂ ^ 3) / 3 - exp (-S₀) * (β₁ + β₂) * (v + v')) := by
  have he : exp (-S₀) = lam ^ 3 / 2 := by linarith
  have he2 : exp (-2 * S₀) = (lam ^ 3 / 2) ^ 2 := by
    rw [show -2 * S₀ = -S₀ + -S₀ by ring, exp_add, he]; ring
  rw [he, he2]
  have hs : ∀ β : ℝ, 0 < β → √(π * (β * lam ^ 2)) = √π * √β * lam := by
    intro β hβ
    rw [show π * (β * lam ^ 2) = (π * β) * lam ^ 2 by ring, sqrt_mul (by positivity),
      sqrt_sq hl.le, sqrt_mul pi_pos.le]
  rw [hs β₁ h1, hs β₂ h2]
  unfold trumpet
  rw [sqrt_four_pi_mul, sqrt_four_pi_mul]
  have hsp := sqrt_pi_pos
  have hs1 := sqrt_pos.2 h1
  have hs2 := sqrt_pos.2 h2
  have hL : ∀ A B c₁ c₂ : ℝ, lam ^ 2 * (exp A / c₁) * (exp B / c₂) =
      lam ^ 2 / (c₁ * c₂) * exp (A + B) := by
    intro A B c₁ c₂; rw [exp_add]; ring
  have hR : ∀ A B C c₁ c₂ : ℝ, c₁⁻¹ * exp A * (c₂⁻¹ * exp B) * exp C =
      (c₁ * c₂)⁻¹ * exp (A + B + C) := by
    intro A B C c₁ c₂; rw [exp_add, exp_add, mul_inv]; ring
  rw [hL, hR]
  congr 1
  · field_simp
  · congr 1
    field_simp
    ring

/-- `eq:cl-sinh`: `∫₀^ℓ e^{-κ(2v-ℓ)} dv = ℓ · sinh(κℓ)/(κℓ)`. -/
theorem integral_dressing_sinh {κ ℓ : ℝ} (hκ : κ ≠ 0) (hℓ : ℓ ≠ 0) :
    ∫ v in (0 : ℝ)..ℓ, exp (-κ * (2 * v - ℓ)) = ℓ * (sinh (κ * ℓ) / (κ * ℓ)) := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v : ℝ => -exp (-κ * (2 * v - ℓ)) / (2 * κ))
    (f' := fun v : ℝ => exp (-κ * (2 * v - ℓ))) (a := 0) (b := ℓ)
    (fun v _ => by
      have h := (((((hasDerivAt_id' v).const_mul 2).sub_const ℓ).const_mul (-κ)).exp.neg).div_const
        (2 * κ)
      convert h using 1
      field_simp)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [this, sinh_eq]
  rw [show -κ * (2 * ℓ - ℓ) = -(κ * ℓ) by ring, show -κ * (2 * 0 - ℓ) = κ * ℓ by ring]
  field_simp
  ring

/-- The defect-weighted double trumpet `eq:cylinder`, `∫₀^∞ ℓ dℓ Z_tr(β₁,ℓ)Z_tr(β₂,ℓ)e^{-μℓ}`. -/
def defectCylinder (μ β₁ β₂ : ℝ) : ℝ :=
  ∫ ℓ in Ioi (0 : ℝ), ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * exp (-μ * ℓ)

/-- At `μ = 0` the defect cylinder is the ordinary double trumpet `eq:doubletrumpet`. -/
theorem defectCylinder_zero {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h2 : 0 < β₂) :
    defectCylinder 0 β₁ β₂ = √(β₁ * β₂) / (2 * π * (β₁ + β₂)) := by
  simp only [defectCylinder, neg_zero, zero_mul, exp_zero, mul_one]
  exact double_trumpet_gluing h1 h2

/-- The trumpet at complex inverse temperature, `Z_tr(b,ℓ) = (4πb)^{-1/2} e^{-ℓ²/(4b)}`
(principal branch). -/
def trumpetC (b : ℂ) (ℓ : ℝ) : ℂ := (4 * π * b) ^ (-(1 / 2 : ℂ)) * Complex.exp (-(ℓ : ℂ) ^ 2 / (4 * b))

/-- `eq:cl-trumpetsSFF`: at `β₁ = β + iT`, `β₂ = β - iT` the two trumpets combine into the
real Gaussian `e^{-βℓ²/[2(β²+T²)]}/(4π√(β²+T²))`. -/
theorem trumpetC_sff {β : ℝ} (hβ : 0 < β) (T ℓ : ℝ) :
    trumpetC (β + T * Complex.I) ℓ * trumpetC (β - T * Complex.I) ℓ =
      ((exp (-(β * ℓ ^ 2) / (2 * (β ^ 2 + T ^ 2))) / (4 * π * √(β ^ 2 + T ^ 2)) : ℝ) : ℂ) := by
  set w : ℂ := 4 * π * ((β : ℂ) + T * Complex.I) with hw
  have hwc : 4 * π * ((β : ℂ) - T * Complex.I) = (starRingEnd ℂ) w := by
    rw [hw]; simp [map_mul, map_add, Complex.conj_ofReal, map_ofNat]; ring
  have harg : w.arg ≠ π := by
    rw [Ne, Complex.arg_eq_pi_iff]
    intro h
    have : w.re = 4 * π * β := by rw [hw]; simp
    rw [this] at h
    have := h.1; have := pi_pos; nlinarith
  have hconj : ((starRingEnd ℂ) w) ^ (-(1 / 2 : ℂ)) = (starRingEnd ℂ) (w ^ (-(1 / 2 : ℂ))) := by
    have h := Complex.cpow_conj w (-(1 / 2 : ℂ)) harg
    have hn : (starRingEnd ℂ) (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
    rw [hn] at h
    rw [h, Complex.conj_conj]
  have hnormw : ‖w‖ = 4 * π * √(β ^ 2 + T ^ 2) := by
    rw [hw, norm_mul, Complex.norm_add_mul_I]
    simp [abs_of_pos pi_pos]
  have hpow : w ^ (-(1 / 2 : ℂ)) * (starRingEnd ℂ) (w ^ (-(1 / 2 : ℂ))) =
      (((4 * π * √(β ^ 2 + T ^ 2))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_real, hnormw, ← rpow_natCast, ← rpow_mul (by positivity)]
    norm_num
    rw [rpow_neg_one]
    push_cast; ring
  have hb1 : (β : ℂ) + T * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hb2 : (β : ℂ) - T * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hprod : ((β : ℂ) + T * Complex.I) * ((β : ℂ) - T * Complex.I) = ((β ^ 2 + T ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hR : ((β ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hexp : -(ℓ : ℂ) ^ 2 / (4 * ((β : ℂ) + T * Complex.I)) +
      -(ℓ : ℂ) ^ 2 / (4 * ((β : ℂ) - T * Complex.I)) =
      ((-(β * ℓ ^ 2) / (2 * (β ^ 2 + T ^ 2)) : ℝ) : ℂ) := by
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    rw [div_add_div _ _ (mul_ne_zero h4 hb1) (mul_ne_zero h4 hb2),
      show 4 * ((β : ℂ) + T * Complex.I) * (4 * ((β : ℂ) - T * Complex.I)) =
        16 * (((β : ℂ) + T * Complex.I) * ((β : ℂ) - T * Complex.I)) by ring, hprod]
    push_cast
    field_simp
    ring
  unfold trumpetC
  rw [show 4 * (π : ℂ) * ((β : ℂ) + T * Complex.I) = w from rfl, hwc, hconj]
  calc w ^ (-(1 / 2 : ℂ)) * Complex.exp (-(ℓ : ℂ) ^ 2 / (4 * ((β : ℂ) + T * Complex.I))) *
        ((starRingEnd ℂ) (w ^ (-(1 / 2 : ℂ))) *
          Complex.exp (-(ℓ : ℂ) ^ 2 / (4 * ((β : ℂ) - T * Complex.I))))
      = (w ^ (-(1 / 2 : ℂ)) * (starRingEnd ℂ) (w ^ (-(1 / 2 : ℂ)))) *
          Complex.exp (-(ℓ : ℂ) ^ 2 / (4 * ((β : ℂ) + T * Complex.I)) +
            -(ℓ : ℂ) ^ 2 / (4 * ((β : ℂ) - T * Complex.I))) := by
        rw [Complex.exp_add]; ring
    _ = _ := by
        rw [hpow, hexp, ← Complex.ofReal_exp]
        push_cast
        ring


/-- The defect cylinder at `β ± iT` in the real form of the display after `eq:cl-trumpetsSFF`:
`(4π√(β²+T²))⁻¹ ∫₀^∞ ℓ dℓ exp[-βℓ²/(2(β²+T²)) - μℓ]`. -/
def defectCylinderSFF (μ β T : ℝ) : ℝ :=
  1 / (4 * π * √(β ^ 2 + T ^ 2)) *
    ∫ ℓ in Ioi (0 : ℝ), ℓ * exp (-(β * ℓ ^ 2) / (2 * (β ^ 2 + T ^ 2)) - μ * ℓ)

/-- The cylinder `eq:cylinder` continued to `β₁ = β + iT`, `β₂ = β - iT` is the real integral
`defectCylinderSFF`. -/
theorem defectCylinder_sff_eq {β : ℝ} (hβ : 0 < β) (μ T : ℝ) :
    ∫ ℓ in Ioi (0 : ℝ), (ℓ : ℂ) * (trumpetC (β + T * Complex.I) ℓ *
        trumpetC (β - T * Complex.I) ℓ) * Complex.exp (-(μ : ℂ) * ℓ) =
      (defectCylinderSFF μ β T : ℂ) := by
  have e : ∀ ℓ : ℝ, (ℓ : ℂ) * (trumpetC (β + T * Complex.I) ℓ * trumpetC (β - T * Complex.I) ℓ) *
      Complex.exp (-(μ : ℂ) * ℓ) =
      ((1 / (4 * π * √(β ^ 2 + T ^ 2)) *
        (ℓ * exp (-(β * ℓ ^ 2) / (2 * (β ^ 2 + T ^ 2)) - μ * ℓ)) : ℝ) : ℂ) := by
    intro ℓ
    rw [trumpetC_sff hβ, sub_eq_add_neg, exp_add]
    push_cast
    ring_nf
  simp_rw [e]
  rw [integral_complex_ofReal, integral_const_mul]
  rfl

lemma hasDerivAt_erfc (x : ℝ) : HasDerivAt erfc (-(2 / √π * exp (-x ^ 2))) x :=
  (hasDerivAt_erf x).const_sub 1

/-- `∫₀^∞ ℓ e^{-aℓ² - μℓ} dℓ = (1/(2a)) [1 - √π x e^{x²} erfc x]`, `x = μ/(2√a)`. -/
theorem integral_mul_exp_quad_linear {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) :
    ∫ ℓ in Ioi (0 : ℝ), ℓ * exp (-a * ℓ ^ 2 - μ * ℓ) =
      1 / (2 * a) * (1 - √π * (μ / (2 * √a)) * exp ((μ / (2 * √a)) ^ 2) *
        erfc (μ / (2 * √a))) := by
  have hsa : 0 < √a := sqrt_pos.2 ha
  have hsa2 : √a ^ 2 = a := sq_sqrt ha.le
  have hsp := sqrt_pi_pos
  set x := μ / (2 * √a) with hx
  have hμx : μ = 2 * √a * x := by rw [hx]; field_simp
  set g : ℝ → ℝ := fun ℓ => -exp (-a * ℓ ^ 2 - μ * ℓ) / (2 * a) +
    μ / (2 * a) * exp (x ^ 2) * (√π / (2 * √a)) * erfc (√a * ℓ + x) with hg
  have hderiv : ∀ ℓ : ℝ, HasDerivAt g (ℓ * exp (-a * ℓ ^ 2 - μ * ℓ)) ℓ := by
    intro ℓ
    have hq : HasDerivAt (fun ℓ : ℝ => -a * ℓ ^ 2 - μ * ℓ) (-a * (2 * ℓ) - μ) ℓ := by
      have := ((hasDerivAt_pow 2 ℓ).const_mul (-a)).sub ((hasDerivAt_id' ℓ).const_mul μ)
      convert this using 1; push_cast; ring
    have h1 := (hq.exp.neg).div_const (2 * a)
    have hlin : HasDerivAt (fun ℓ : ℝ => √a * ℓ + x) (√a * 1) ℓ :=
      ((hasDerivAt_id' ℓ).const_mul √a).add_const x
    have h2 := ((hasDerivAt_erfc (√a * ℓ + x)).comp ℓ hlin).const_mul
      (μ / (2 * a) * exp (x ^ 2) * (√π / (2 * √a)))
    have h := h1.add h2
    convert h using 1
    · funext y
      simp only [hg, Pi.add_apply, Pi.neg_apply, Function.comp]
    have hexp : exp (x ^ 2) * exp (-(√a * ℓ + x) ^ 2) = exp (-a * ℓ ^ 2 - μ * ℓ) := by
      rw [← exp_add]; congr 1; rw [hμx]; ring_nf; rw [hsa2]; ring
    have h2' : μ / (2 * a) * exp (x ^ 2) * (√π / (2 * √a)) *
        (-(2 / √π * exp (-(√a * ℓ + x) ^ 2)) * (√a * 1)) =
        -(μ / (2 * a)) * (exp (x ^ 2) * exp (-(√a * ℓ + x) ^ 2)) := by
      field_simp
    rw [h2', hexp]
    field_simp
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hq : Tendsto (fun ℓ : ℝ => -a * ℓ ^ 2 - μ * ℓ) atTop atBot := by
      have h1 : Tendsto (fun ℓ : ℝ => -a * ℓ ^ 2) atTop atBot :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith)
      refine tendsto_atBot_mono' atTop ?_ h1
      filter_upwards [eventually_ge_atTop 0] with ℓ hℓ
      nlinarith
    have hE := ((tendsto_exp_atBot.comp hq).neg).div_const (2 * a)
    have hL : Tendsto (fun ℓ : ℝ => √a * ℓ + x) atTop atTop :=
      tendsto_atTop_add_const_right _ x (tendsto_id.const_mul_atTop hsa)
    have hC := (tendsto_erfc_atTop.comp hL).const_mul (μ / (2 * a) * exp (x ^ 2) * (√π / (2 * √a)))
    have := hE.add hC
    simp only [neg_zero, zero_div, mul_zero, add_zero] at this
    exact this
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg (a := 0) (l := 0) (g := g)
    (g' := fun ℓ => ℓ * exp (-a * ℓ ^ 2 - μ * ℓ))
    (hderiv 0).continuousAt.continuousWithinAt (fun ℓ _ => hderiv ℓ)
    (fun ℓ hℓ => mul_nonneg (le_of_lt hℓ) (exp_pos _).le) hlim
  rw [hint, hg]
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, exp_zero]
  rw [hμx]
  field_simp
  ring_nf

/-- The closed form of the defect cylinder at `β ± iT` (display after `eq:cl-trumpetsSFF`):
`Z^{(μ)}_{0,2}(β±iT) = √(β²+T²)/(4πβ) [1 - √π x e^{x²} erfc x]`,
`x = μ√((β²+T²)/(2β))`. -/
theorem defectCylinderSFF_closed_form {β : ℝ} (hβ : 0 < β) {μ : ℝ} (hμ : 0 ≤ μ) (T : ℝ) :
    defectCylinderSFF μ β T = √(β ^ 2 + T ^ 2) / (4 * π * β) *
      (1 - √π * (μ * √((β ^ 2 + T ^ 2) / (2 * β))) *
        exp ((μ * √((β ^ 2 + T ^ 2) / (2 * β))) ^ 2) * erfc (μ * √((β ^ 2 + T ^ 2) / (2 * β)))) := by
  have hR : 0 < β ^ 2 + T ^ 2 := by positivity
  have ha : 0 < β / (2 * (β ^ 2 + T ^ 2)) := by positivity
  have e : ∀ ℓ : ℝ, -(β * ℓ ^ 2) / (2 * (β ^ 2 + T ^ 2)) - μ * ℓ =
      -(β / (2 * (β ^ 2 + T ^ 2))) * ℓ ^ 2 - μ * ℓ := by intro ℓ; ring
  simp_rw [defectCylinderSFF, e]
  rw [integral_mul_exp_quad_linear ha hμ]
  have hx : μ / (2 * √(β / (2 * (β ^ 2 + T ^ 2)))) = μ * √((β ^ 2 + T ^ 2) / (2 * β)) := by
    have h1 : √(β / (2 * (β ^ 2 + T ^ 2))) * √((β ^ 2 + T ^ 2) / (2 * β)) = 1 / 2 := by
      rw [← sqrt_mul ha.le]
      rw [show β / (2 * (β ^ 2 + T ^ 2)) * ((β ^ 2 + T ^ 2) / (2 * β)) = (1 / 2) ^ 2 by
        field_simp, sqrt_sq (by norm_num)]
    have h2 : 0 < √(β / (2 * (β ^ 2 + T ^ 2))) := sqrt_pos.2 ha
    field_simp
    linear_combination (-(2 : ℝ) * μ) * h1
  rw [hx]
  have hsR : √(β ^ 2 + T ^ 2) ^ 2 = β ^ 2 + T ^ 2 := sq_sqrt hR.le
  have : 0 < √(β ^ 2 + T ^ 2) := sqrt_pos.2 hR
  field_simp
  rw [hsR]

/-- At `μ = 0` the bracket is `1`: the ordinary cylinder ramp `eq:ramp`, `√(β²+T²)/(4πβ)`. -/
theorem defectCylinderSFF_zero {β : ℝ} (hβ : 0 < β) (T : ℝ) :
    defectCylinderSFF 0 β T = √(β ^ 2 + T ^ 2) / (4 * π * β) := by
  rw [defectCylinderSFF_closed_form hβ le_rfl]
  simp

/-- `∫₀^∞ ℓⁿ e^{-μℓ} dℓ = n!/μ^{n+1}`. -/
lemma integral_pow_mul_exp_neg_mul (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∫ ℓ in Ioi (0 : ℝ), ℓ ^ n * exp (-(μ * ℓ)) = n.factorial / μ ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := μ) (by positivity) hμ
  have e : ∀ ℓ ∈ Ioi (0 : ℝ), ℓ ^ n * exp (-(μ * ℓ)) = ℓ ^ ((n : ℝ) + 1 - 1) * exp (-(μ * ℓ)) := by
    intro ℓ _; rw [add_sub_cancel_right, rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi e, h, Real.Gamma_nat_eq_factorial,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
  rw [one_div, inv_pow]; ring

lemma integrableOn_pow_mul_exp_neg_mul (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun ℓ : ℝ => ℓ ^ n * exp (-(μ * ℓ))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_pow_mul_exp_neg_mul n hμ]
  have := Nat.factorial_pos n
  positivity

/-- Large-`x` bounds behind `eq:cl-largex`:
`1/μ² - 6a/μ⁴ ≤ ∫₀^∞ ℓ e^{-aℓ²-μℓ} dℓ ≤ 1/μ²` for `a, μ > 0`. -/
theorem integral_quad_linear_bounds {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    1 / μ ^ 2 - 6 * a / μ ^ 4 ≤ ∫ ℓ in Ioi (0 : ℝ), ℓ * exp (-a * ℓ ^ 2 - μ * ℓ) ∧
      ∫ ℓ in Ioi (0 : ℝ), ℓ * exp (-a * ℓ ^ 2 - μ * ℓ) ≤ 1 / μ ^ 2 := by
  have i1 := integrableOn_pow_mul_exp_neg_mul 1 hμ
  have i3 := integrableOn_pow_mul_exp_neg_mul 3 hμ
  have I1 := integral_pow_mul_exp_neg_mul 1 hμ
  have I3 := integral_pow_mul_exp_neg_mul 3 hμ
  simp only [pow_one] at i1 I1
  have I1' : ∫ ℓ in Ioi (0 : ℝ), ℓ * exp (-(μ * ℓ)) = 1 / μ ^ 2 := by rw [I1]; norm_num
  have I3' : ∫ ℓ in Ioi (0 : ℝ), ℓ ^ 3 * exp (-(μ * ℓ)) = 6 / μ ^ 4 := by
    rw [I3]; simp [Nat.factorial]
  have hf : IntegrableOn (fun ℓ : ℝ => ℓ * exp (-a * ℓ ^ 2 - μ * ℓ)) (Ioi 0) := by
    refine Integrable.mono' i1 (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun ℓ hℓ => ?_))
    have hℓ0 : 0 ≤ ℓ := le_of_lt hℓ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    nlinarith [sq_nonneg ℓ]
  constructor
  · have hlow : IntegrableOn (fun ℓ : ℝ => ℓ * exp (-(μ * ℓ)) - a * (ℓ ^ 3 * exp (-(μ * ℓ))))
        (Ioi 0) := i1.sub (i3.const_mul a)
    calc 1 / μ ^ 2 - 6 * a / μ ^ 4
        = ∫ ℓ in Ioi (0 : ℝ), (ℓ * exp (-(μ * ℓ)) - a * (ℓ ^ 3 * exp (-(μ * ℓ)))) := by
          rw [integral_sub i1 (i3.const_mul a), integral_const_mul, I1', I3']
          ring
      _ ≤ _ := by
          refine setIntegral_mono_on hlow hf measurableSet_Ioi (fun ℓ hℓ => ?_)
          have hℓ0 : 0 ≤ ℓ := le_of_lt hℓ
          have h1 := add_one_le_exp (-a * ℓ ^ 2)
          have e : exp (-a * ℓ ^ 2 - μ * ℓ) = exp (-a * ℓ ^ 2) * exp (-(μ * ℓ)) := by
            rw [← exp_add]; ring_nf
          rw [e]
          have hE := exp_pos (-(μ * ℓ))
          nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hℓ0 hE.le)]
  · rw [← I1']
    refine setIntegral_mono_on hf i1 measurableSet_Ioi (fun ℓ hℓ => ?_)
    have hℓ0 : 0 ≤ ℓ := le_of_lt hℓ
    gcongr
    nlinarith [sq_nonneg ℓ]

/-- `eq:cl-largex`, `eq:Kpwrlaw` with explicit error: with `R = √(β²+T²)` and
`T_* = √(2β)/μ`, `1 - (3/2)(T_*/R)² ≤ 4πμ²R · Z^{(μ)}_{0,2}(β±iT) ≤ 1`.  Equivalently
`x = μR/√(2β) = R/T_*` and the bracket is `1/(2x²)(1 + O(x^{-2}))`. -/
theorem defectCylinderSFF_bounds {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (T : ℝ) :
    1 - 3 / 2 * (√(2 * β) / μ) ^ 2 / (β ^ 2 + T ^ 2) ≤
        4 * π * μ ^ 2 * √(β ^ 2 + T ^ 2) * defectCylinderSFF μ β T ∧
      4 * π * μ ^ 2 * √(β ^ 2 + T ^ 2) * defectCylinderSFF μ β T ≤ 1 := by
  have hR : 0 < β ^ 2 + T ^ 2 := by positivity
  have hsR : 0 < √(β ^ 2 + T ^ 2) := sqrt_pos.2 hR
  have ha : 0 < β / (2 * (β ^ 2 + T ^ 2)) := by positivity
  have e : ∀ ℓ : ℝ, -(β * ℓ ^ 2) / (2 * (β ^ 2 + T ^ 2)) - μ * ℓ =
      -(β / (2 * (β ^ 2 + T ^ 2))) * ℓ ^ 2 - μ * ℓ := by intro ℓ; ring
  obtain ⟨h1, h2⟩ := integral_quad_linear_bounds ha hμ
  have hZ : 4 * π * μ ^ 2 * √(β ^ 2 + T ^ 2) * defectCylinderSFF μ β T =
      μ ^ 2 * ∫ ℓ in Ioi (0 : ℝ), ℓ * exp (-(β / (2 * (β ^ 2 + T ^ 2))) * ℓ ^ 2 - μ * ℓ) := by
    simp_rw [defectCylinderSFF, e]
    have := pi_pos
    field_simp
  rw [hZ]
  have hs2 : √(2 * β) ^ 2 = 2 * β := sq_sqrt (by linarith)
  constructor
  · calc 1 - 3 / 2 * (√(2 * β) / μ) ^ 2 / (β ^ 2 + T ^ 2)
        = μ ^ 2 * (1 / μ ^ 2 - 6 * (β / (2 * (β ^ 2 + T ^ 2))) / μ ^ 4) := by
          rw [div_pow, hs2]; field_simp; ring
      _ ≤ _ := by gcongr
  · calc _ ≤ μ ^ 2 * (1 / μ ^ 2) := by gcongr
      _ = 1 := by field_simp

/-- `eq:Kpwrlaw`: late-time power-law decay, `Z^{(μ)}_{0,2}(β±iT) ≃ 1/(4πμ²|T|)` as `T → ∞`. -/
theorem defectCylinderSFF_power_law {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) :
    Tendsto (fun T : ℝ => 4 * π * μ ^ 2 * T * defectCylinderSFF μ β T) atTop (𝓝 1) := by
  have hRinf : Tendsto (fun T : ℝ => β ^ 2 + T ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  -- `4πμ²R Z → 1` by squeezing
  have hlow : Tendsto (fun T : ℝ => 1 - 3 / 2 * (√(2 * β) / μ) ^ 2 / (β ^ 2 + T ^ 2)) atTop
      (𝓝 1) := by
    have := (tendsto_const_nhds (x := 3 / 2 * (√(2 * β) / μ) ^ 2)).div_atTop hRinf
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have hmain : Tendsto (fun T : ℝ => 4 * π * μ ^ 2 * √(β ^ 2 + T ^ 2) * defectCylinderSFF μ β T)
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun T => (defectCylinderSFF_bounds hβ hμ T).1) (fun T => (defectCylinderSFF_bounds hβ hμ T).2)
  -- `T/R → 1`
  have hratio : Tendsto (fun T : ℝ => T / √(β ^ 2 + T ^ 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℝ => β ^ 2 / T ^ 2 + 1) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := β ^ 2)).div_atTop (tendsto_pow_atTop two_ne_zero)
      simpa using this.add_const 1
    have h2 := ((continuous_sqrt.tendsto 1).comp h1).inv₀ (by simp)
    simp only [sqrt_one, inv_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [Function.comp]
    rw [show β ^ 2 / T ^ 2 + 1 = (β ^ 2 + T ^ 2) / T ^ 2 by field_simp,
      sqrt_div' _ (by positivity), sqrt_sq hT.le]
    have : 0 < √(β ^ 2 + T ^ 2) := sqrt_pos.2 (by positivity)
    field_simp
  have := hratio.mul hmain
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have : 0 < √(β ^ 2 + T ^ 2) := sqrt_pos.2 (by positivity)
  field_simp

/-- `eq:cl-elltoE`: the change of variables `ℓ = 2√E |T|` (`ℓ dℓ = 2T² dE`),
`∫₀^∞ ℓ dℓ e^{-βℓ²/(2T²) - μℓ} = 2T² ∫₀^∞ dE e^{-2βE - 2μ√E|T|}`.  Dividing by `4π|T|`
gives `eq:cl-elltoE`, and `2T²/(4π|T|) = |T|/(2π)` gives `eq:K=intdE`. -/
theorem ell_to_energy (β μ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    ∫ ℓ in Ioi (0 : ℝ), ℓ * exp (-(β * ℓ ^ 2) / (2 * T ^ 2) - μ * ℓ) =
      2 * T ^ 2 * ∫ E in Ioi (0 : ℝ), exp (-2 * β * E - 2 * μ * √E * |T|) := by
  have hA0 : 0 < |T| := abs_pos.2 hT
  rw [← sq_abs T]
  generalize |T| = A at hA0 ⊢
  have hsub := integral_comp_rpow_Ioi (fun E : ℝ => exp (-2 * β * E - 2 * μ * √E * A))
    (p := 2) two_ne_zero
  rw [← hsub]
  have e1 : ∀ x ∈ Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
      exp (-2 * β * x ^ (2 : ℝ) - 2 * μ * √(x ^ (2 : ℝ)) * A) =
      2 * (x * exp (-2 * β * x ^ 2 - 2 * μ * A * x)) := by
    intro x hx
    have hx0 : 0 < x := hx
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, show (x ^ (2 : ℝ)) = x ^ 2 by norm_cast,
      sqrt_sq hx0.le, smul_eq_mul, abs_two]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul]
  have hsub2 := integral_comp_mul_left_Ioi
    (fun ℓ : ℝ => ℓ * exp (-(β * ℓ ^ 2) / (2 * A ^ 2) - μ * ℓ)) 0 (by positivity : 0 < 2 * A)
  rw [mul_zero] at hsub2
  have e2 : ∀ x : ℝ, (2 * A * x) * exp (-(β * (2 * A * x) ^ 2) / (2 * A ^ 2) - μ * (2 * A * x)) =
      2 * A * (x * exp (-2 * β * x ^ 2 - 2 * μ * A * x)) := by
    intro x
    have : A ≠ 0 := hA0.ne'
    rw [show -(β * (2 * A * x) ^ 2) / (2 * A ^ 2) - μ * (2 * A * x) =
      -2 * β * x ^ 2 - 2 * μ * A * x by field_simp]
    ring
  simp_rw [e2] at hsub2
  rw [integral_const_mul, smul_eq_mul] at hsub2
  have : A ≠ 0 := hA0.ne'
  calc ∫ ℓ in Ioi (0 : ℝ), ℓ * exp (-(β * ℓ ^ 2) / (2 * A ^ 2) - μ * ℓ)
      = (2 * A) * ((2 * A)⁻¹ * ∫ ℓ in Ioi (0 : ℝ), ℓ * exp (-(β * ℓ ^ 2) / (2 * A ^ 2) - μ * ℓ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ = (2 * A) * (2 * A * ∫ x in Ioi (0 : ℝ), x * exp (-2 * β * x ^ 2 - 2 * μ * A * x)) := by
        rw [hsub2]
    _ = _ := by ring


/-! ### Section 5, continued: sizes in `eq:cl-plateauorders` and `eq:tL` -/

/-- `eq:cl-plateauorders`, first line: at `e^{S₀} = u`, `T = τu`,
`e^{-S₀}√(2β(β²+T²)) → √(2β) τ`. -/
theorem plateau_erf_argument_tendsto {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    Tendsto (fun u : ℝ => u⁻¹ * √(2 * β * (β ^ 2 + (τ * u) ^ 2))) atTop (𝓝 (√(2 * β) * τ)) := by
  have hδ : Tendsto (fun u : ℝ => 2 * β * (τ ^ 2 + β ^ 2 / u ^ 2)) atTop (𝓝 (2 * β * (τ ^ 2 + 0))) :=
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).const_add _).const_mul _
  have h := (continuous_sqrt.tendsto _).comp hδ
  rw [add_zero, sqrt_mul (by linarith), sqrt_sq hτ.le] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  simp only [Function.comp]
  rw [show 2 * β * (τ ^ 2 + β ^ 2 / u ^ 2) = 2 * β * (β ^ 2 + (τ * u) ^ 2) / u ^ 2 by
    field_simp; ring, sqrt_div' _ (by positivity), sqrt_sq hu.le]
  field_simp

/-- `eq:cl-plateauorders`, second line, corrected.  The exact modulus is
`|⟨Z_Ai(β+iτu)⟩|² = u²/(16π|β+iτu|³) · e^{-2βτ² + 2β³/(3u²)}`, so at fixed `τ`
`u |⟨Z_Ai(β+iτu)⟩|² → e^{-2βτ²}/(16πτ³)`: the paper's `≃ 1/(16πτ³u)` omits the factor
`e^{-2βτ²}` (harmless for the order-of-magnitude claim, which is all that is used). -/
theorem norm_sq_airyDiskMean_eq {β τ u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    ‖airyDiskMean ((β : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I) u‖ ^ 2 =
      u ^ 2 / (16 * π * ‖(β : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I‖ ^ 3) *
        exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / (3 * u ^ 2)) := by
  rw [norm_sq_airyDiskMean hβ hu]
  have hX : ‖(β : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I‖ ^ 2 = β ^ 2 + (τ * u) ^ 2 := by
    rw [Complex.norm_add_mul_I, sq_sqrt (by positivity)]
  have h3 : ‖(β : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I‖ ^ 3 = (β ^ 2 + (τ * u) ^ 2) ^ (3 / 2 : ℝ) := by
    rw [← hX, sq_rpow_three_halves' (norm_nonneg _)]
  have hW : (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ) = (β ^ 2 + (τ * u) ^ 2) ^ (3 / 2 : ℝ) / u ^ 3 := by
    rw [show τ ^ 2 + β ^ 2 / u ^ 2 = (β ^ 2 + (τ * u) ^ 2) / u ^ 2 by field_simp; ring,
      div_rpow (by positivity) (by positivity), sq_rpow_three_halves' hu.le]
  rw [h3, hW]
  have : 0 < (β ^ 2 + (τ * u) ^ 2) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (by positivity) _
  field_simp

theorem disconnected_tendsto {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    Tendsto (fun u : ℝ => u * ‖airyDiskMean ((β : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I) u‖ ^ 2)
      atTop (𝓝 (exp (-2 * β * τ ^ 2) / (16 * π * τ ^ 3))) := by
  have h0 : Tendsto (fun u : ℝ => β ^ 2 / u ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h0' : Tendsto (fun u : ℝ => 2 * β ^ 3 / (3 * u ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))
  have hnum : Tendsto (fun u : ℝ => exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / (3 * u ^ 2))) atTop
      (𝓝 (exp (-2 * β * τ ^ 2 + 0))) :=
    (continuous_exp.tendsto _).comp (h0'.const_add _)
  have hden : Tendsto (fun u : ℝ => 16 * π * (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ)) atTop
      (𝓝 (16 * π * (τ ^ 2 + 0) ^ (3 / 2 : ℝ))) :=
    ((h0.const_add _).rpow_const (Or.inl (by positivity))).const_mul _
  rw [add_zero] at hnum
  rw [add_zero, rpow_three_halves_sq hτ.le] at hden
  have h := hnum.div hden (by positivity)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  simp only [Pi.div_apply]
  rw [norm_sq_airyDiskMean hβ hu]
  have : 0 < (τ ^ 2 + β ^ 2 / u ^ 2) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (by positivity) _
  field_simp

/-- `eq:tL`: `|t_L|/(u^{1/3}L^{1/6}) = |β+iτu|(2/u)^{2/3}/u^{1/3} → 2^{2/3}|τ|`, i.e.
`|t_L| ∼ u_L^{1/3}L^{1/6}`. -/
theorem tL_scaling (β τ : ℝ) :
    Tendsto (fun u : ℝ => ‖(β : ℂ) + ((τ * u : ℝ) : ℂ) * Complex.I‖ * (2 / u) ^ (2 / 3 : ℝ) /
      u ^ (1 / 3 : ℝ)) atTop (𝓝 (2 ^ (2 / 3 : ℝ) * |τ|)) := by
  have h0 : Tendsto (fun u : ℝ => β ^ 2 / u ^ 2 + τ ^ 2) atTop (𝓝 (0 + τ ^ 2)) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).add_const _
  have h := ((continuous_sqrt.tendsto _).comp h0).const_mul (2 ^ (2 / 3 : ℝ))
  rw [zero_add, sqrt_sq_eq_abs] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  simp only [Function.comp]
  rw [Complex.norm_add_mul_I, div_rpow (by norm_num) hu.le]
  have e : β ^ 2 + (τ * u) ^ 2 = (β ^ 2 / u ^ 2 + τ ^ 2) * u ^ 2 := by field_simp
  rw [e, sqrt_mul (by positivity), sqrt_sq hu.le]
  have h23 : u ^ (2 / 3 : ℝ) * u ^ (1 / 3 : ℝ) = u := by rw [← rpow_add hu]; norm_num
  have : 0 < u ^ (2 / 3 : ℝ) := rpow_pos_of_pos hu _
  have : 0 < u ^ (1 / 3 : ℝ) := rpow_pos_of_pos hu _
  generalize √(β ^ 2 / u ^ 2 + τ ^ 2) = S
  field_simp
  linear_combination S * h23

/-! ### Section 5, continued: the pole at `s = 3` -/

/-- The disconnected factor `g(δ) = e^{-2βτ² + 2β³δ/3}/(16π(τ²+β²δ)^{3/2})` of `plateauH`. -/
def plateauG (β τ δ : ℝ) : ℝ :=
  exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / 3 * δ) / (16 * π * (τ ^ 2 + β ^ 2 * δ) ^ (3 / 2 : ℝ))

/-- Its derivative (quotient rule). -/
def plateauG' (β τ δ : ℝ) : ℝ :=
  (exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / 3 * δ) * (2 * β ^ 3 / 3) *
      (16 * π * (τ ^ 2 + β ^ 2 * δ) ^ (3 / 2 : ℝ)) -
    exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / 3 * δ) *
      (16 * π * (β ^ 2 * (3 / 2 : ℝ) * (τ ^ 2 + β ^ 2 * δ) ^ ((3 / 2 : ℝ) - 1)))) /
    (16 * π * (τ ^ 2 + β ^ 2 * δ) ^ (3 / 2 : ℝ)) ^ 2

/-- The derivative of the error-function factor `Φ(δ) = erf √(2β(τ²+β²δ))`. -/
def plateauPhi' (β τ δ : ℝ) : ℝ :=
  2 / √π * exp (-√(2 * β * (τ ^ 2 + β ^ 2 * δ)) ^ 2) *
    (2 * β * β ^ 2 / (2 * √(2 * β * (τ ^ 2 + β ^ 2 * δ))))

/-- The derivative of `plateauH` near `δ = 0`. -/
def plateauH' (β τ δ : ℝ) : ℝ :=
  exp (8 * β ^ 3 / 3 * δ) * (8 * β ^ 3 / 3) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) *
      erf (√(2 * β * (τ ^ 2 + β ^ 2 * δ))) +
    exp (8 * β ^ 3 / 3 * δ) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ)) * plateauPhi' β τ δ +
    (plateauG β τ δ + δ * plateauG' β τ δ)

lemma hasDerivAt_plateauG {β τ δ : ℝ} (hδ : 0 < τ ^ 2 + β ^ 2 * δ) :
    HasDerivAt (plateauG β τ) (plateauG' β τ δ) δ := by
  have hden : HasDerivAt (fun δ : ℝ => 16 * π * (τ ^ 2 + β ^ 2 * δ) ^ (3 / 2 : ℝ))
      (16 * π * (β ^ 2 * 1 * (3 / 2 : ℝ) * (τ ^ 2 + β ^ 2 * δ) ^ ((3 / 2 : ℝ) - 1))) δ :=
    ((((hasDerivAt_id δ).const_mul (β ^ 2)).const_add (τ ^ 2)).rpow_const (p := 3 / 2)
      (Or.inl hδ.ne')).const_mul (16 * π)
  have hnum : HasDerivAt (fun δ : ℝ => exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / 3 * δ))
      (exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / 3 * δ) * (2 * β ^ 3 / 3 * 1)) δ :=
    (((hasDerivAt_id δ).const_mul (2 * β ^ 3 / 3)).const_add (-2 * β * τ ^ 2)).exp
  have h := hnum.div hden (by positivity)
  exact (show HasDerivAt (plateauG β τ) _ δ from h).congr_deriv (by simp only [plateauG', mul_one])

lemma hasDerivAt_plateauPhi {β τ δ : ℝ} (hβ : 0 < β) (hδ : 0 < τ ^ 2 + β ^ 2 * δ) :
    HasDerivAt (fun δ => erf (√(2 * β * (τ ^ 2 + β ^ 2 * δ)))) (plateauPhi' β τ δ) δ := by
  have hq : HasDerivAt (fun δ : ℝ => 2 * β * (τ ^ 2 + β ^ 2 * δ)) (2 * β * (β ^ 2 * 1)) δ :=
    (((hasDerivAt_id δ).const_mul (β ^ 2)).const_add (τ ^ 2)).const_mul (2 * β)
  have hs := hq.sqrt (by positivity)
  have h := (hasDerivAt_erf (√(2 * β * (τ ^ 2 + β ^ 2 * δ)))).comp δ hs
  exact (show HasDerivAt (fun δ => erf (√(2 * β * (τ ^ 2 + β ^ 2 * δ)))) _ δ from h).congr_deriv
    (by simp only [plateauPhi', mul_one])

lemma hasDerivAt_plateauH' {β τ δ : ℝ} (hβ : 0 < β) (hδ : 0 < τ ^ 2 + β ^ 2 * δ) :
    HasDerivAt (plateauH β τ) (plateauH' β τ δ) δ := by
  set K := 4 * √π * (2 * β) ^ (3 / 2 : ℝ) with hK
  have h1 : HasDerivAt (fun δ : ℝ => exp (8 * β ^ 3 / 3 * δ) / K)
      (exp (8 * β ^ 3 / 3 * δ) * (8 * β ^ 3 / 3 * 1) / K) δ :=
    (((hasDerivAt_id δ).const_mul (8 * β ^ 3 / 3)).exp).div_const K
  have h2 := hasDerivAt_plateauPhi hβ hδ
  have h3 := (hasDerivAt_id δ).mul (hasDerivAt_plateauG hδ)
  have htot := (h1.mul h2).add h3
  convert htot using 1
  · funext x
    simp only [plateauH, plateauG, hK, Pi.add_apply, Pi.mul_apply, id]
  · simp only [plateauH', hK, id, one_mul, mul_one]

/-- `d/dδ [δ G(δ)]` at `0` is `G(0)` when `G` is continuous at `0`. -/
lemma hasDerivAt_mul_self_zero {G : ℝ → ℝ} (hG : ContinuousAt G 0) :
    HasDerivAt (fun δ => δ * G δ) (G 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hG.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have : δ ≠ 0 := hδ
  rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ this]

lemma continuousAt_plateauG' {β τ : ℝ} (hτ : 0 < τ) : ContinuousAt (plateauG' β τ) 0 := by
  have hb : ContinuousAt (fun δ : ℝ => τ ^ 2 + β ^ 2 * δ) 0 := by fun_prop
  have hb0 : τ ^ 2 + β ^ 2 * 0 ≠ 0 := by rw [mul_zero, add_zero]; positivity
  have hr1 := hb.rpow_const (p := 3 / 2) (Or.inl hb0)
  have hr2 := hb.rpow_const (p := 3 / 2 - 1) (Or.inl hb0)
  have he : ContinuousAt (fun δ : ℝ => exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / 3 * δ)) 0 := by fun_prop
  have hden : (16 * π * (τ ^ 2 + β ^ 2 * 0) ^ (3 / 2 : ℝ)) ^ 2 ≠ 0 := by
    rw [mul_zero, add_zero]; positivity
  exact (((he.mul continuousAt_const).mul (continuousAt_const.mul hr1)).sub
    (he.mul (continuousAt_const.mul (continuousAt_const.mul hr2)))).div
    ((continuousAt_const.mul hr1).pow 2) hden

/-- The second Taylor coefficient of `H` at `0`: `H''(0) = 2 · plateauCoeff3`. -/
theorem hasDerivAt_plateauH'_zero {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    HasDerivAt (plateauH' β τ) (2 * plateauCoeff3 β τ) 0 := by
  have hpos : 0 < τ ^ 2 + β ^ 2 * 0 := by rw [mul_zero, add_zero]; positivity
  have hE : HasDerivAt (fun δ : ℝ => exp (8 * β ^ 3 / 3 * δ))
      (exp (8 * β ^ 3 / 3 * 0) * (8 * β ^ 3 / 3 * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (8 * β ^ 3 / 3)).exp
  have hPhi := hasDerivAt_plateauPhi hβ hpos
  have hq : HasDerivAt (fun δ : ℝ => 2 * β * (τ ^ 2 + β ^ 2 * δ)) (2 * β * (β ^ 2 * 1)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (β ^ 2)).const_add (τ ^ 2)).const_mul (2 * β)
  have hq0 : 2 * β * (τ ^ 2 + β ^ 2 * 0) ≠ 0 := by rw [mul_zero, add_zero]; positivity
  have hs := hq.sqrt hq0
  have hsq0 : 2 * √(2 * β * (τ ^ 2 + β ^ 2 * 0)) ≠ 0 := by
    have := sqrt_pos.2 (lt_of_le_of_ne (by positivity) hq0.symm); positivity
  have hPhi' := (((hs.pow 2).neg.exp).const_mul (2 / √π)).mul
    ((hasDerivAt_const (0 : ℝ) (2 * β * β ^ 2)).div (hs.const_mul 2) hsq0)
  have hG := hasDerivAt_plateauG (β := β) hpos
  have hδG := hasDerivAt_mul_self_zero (continuousAt_plateauG' (β := β) hτ)
  set K := 4 * √π * (2 * β) ^ (3 / 2 : ℝ) with hK
  have T1 := ((hE.mul_const (8 * β ^ 3 / 3)).div_const K).mul hPhi
  have T2 := (hE.div_const K).mul (show HasDerivAt (plateauPhi' β τ) _ 0 from hPhi')
  have htot := (T1.add T2).add (hG.add hδG)
  convert htot using 1
  · funext δ
    simp only [plateauH', hK, Pi.add_apply, Pi.mul_apply]
  simp only [mul_zero, add_zero, exp_zero, one_mul, mul_one, Pi.div_apply, Pi.neg_apply,
    Pi.pow_apply, zero_mul, zero_sub, Nat.cast_ofNat, plateauPhi', plateauG', plateauCoeff3, hK]
  norm_num
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ β = s ^ 2 / 2 :=
    ⟨√(2 * β), sqrt_pos.2 (by linarith), by rw [sq_sqrt (by linarith)]; ring⟩
  rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show 2 * (s ^ 2 / 2) = s ^ 2 by ring]
  have h9 : (s ^ 2) ^ (9 / 2 : ℝ) = s ^ 9 := by
    rw [← rpow_natCast s 2, ← rpow_mul hs0.le]; norm_num
  have h3 : (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := sq_rpow_three_halves' hs0.le
  have ht3 : (τ ^ 2) ^ (3 / 2 : ℝ) = τ ^ 3 := sq_rpow_three_halves' hτ.le
  have ht1 : (τ ^ 2) ^ (1 / 2 : ℝ) = τ := by rw [← sqrt_eq_rpow, sqrt_sq hτ.le]
  have hst : √(s ^ 2 * τ ^ 2) = s * τ := by
    rw [← mul_pow, sqrt_sq (by positivity)]
  rw [h9, h3, ht3, ht1, hst, sqrt_sq hs0.le, mul_pow]
  generalize rexp (-(s ^ 2 * τ ^ 2)) = e
  generalize erf (s * τ) = E
  have hp2 : √π ^ 2 = π := sq_sqrt pi_pos.le
  have hp := sqrt_pi_pos
  generalize √π = p at hp2 hp ⊢
  rw [← hp2]
  field_simp
  ring


/-- Second-order expansion of `H` at `0`:
`H(δ) = H(0) + plateauCoeff1·δ + plateauCoeff3·δ² + o(δ²)`. -/
theorem plateauH_taylor_two {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    (fun δ => plateauH β τ δ - plateauH β τ 0 - plateauCoeff1 β τ * δ - plateauCoeff3 β τ * δ ^ 2)
      =o[𝓝 0] (fun δ => δ ^ 2) := by
  have hmem : ∀ δ ∈ Ioi (-(τ ^ 2) / β ^ 2), 0 < τ ^ 2 + β ^ 2 * δ := by
    intro δ hδ
    have h := (div_lt_iff₀ (by positivity : (0:ℝ) < β ^ 2)).1 (mem_Ioi.1 hδ)
    linarith
  have hs0 : (0 : ℝ) ∈ Ioi (-(τ ^ 2) / β ^ 2) := by
    rw [mem_Ioi]; apply div_neg_of_neg_of_pos <;> nlinarith [sq_pos_of_pos hτ, sq_pos_of_pos hβ]
  have hH'0 : plateauH' β τ 0 = plateauCoeff1 β τ :=
    (hasDerivAt_plateauH' hβ (hmem 0 hs0)).unique (hasDerivAt_plateauH hβ hτ)
  have hderiv : ∀ δ ∈ Ioi (-(τ ^ 2) / β ^ 2), HasDerivWithinAt
      (fun δ => plateauH β τ δ - plateauCoeff1 β τ * δ - plateauCoeff3 β τ * δ ^ 2)
      (plateauH' β τ δ - plateauCoeff1 β τ - 2 * plateauCoeff3 β τ * δ)
      (Ioi (-(τ ^ 2) / β ^ 2)) δ := by
    intro δ hδ
    have h := ((hasDerivAt_plateauH' hβ (hmem δ hδ)).sub ((hasDerivAt_id δ).const_mul
      (plateauCoeff1 β τ))).sub ((hasDerivAt_pow 2 δ).const_mul (plateauCoeff3 β τ))
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [mul_one, Nat.cast_ofNat]
    ring
  have hlo := (hasDerivAt_plateauH'_zero hβ hτ).isLittleO
  have hf' : (fun δ => plateauH' β τ δ - plateauCoeff1 β τ - 2 * plateauCoeff3 β τ * δ)
      =o[𝓝[Ioi (-(τ ^ 2) / β ^ 2)] 0] fun δ => (δ - 0) ^ 1 := by
    refine (hlo.mono nhdsWithin_le_nhds).congr (fun δ => ?_) (fun δ => ?_)
    · rw [hH'0, smul_eq_mul]; ring
    · ring
  have key := Convex.isLittleO_pow_succ_real (convex_Ioi _) hs0 hderiv hf'
  rw [nhdsWithin_eq_nhds.2 (isOpen_Ioi.mem_nhds hs0)] at key
  refine key.congr (fun δ => ?_) (fun δ => ?_)
  · ring
  · ring

/-- The second subleading late-time residue: `-Res_{s=3}` of the transform of
`m^{(2)}_τ(u) - u·plateauCoeff - u⁻¹·plateauCoeff1` equals the paper's formula `plateauCoeff3`. -/
theorem plateau_residue_three {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    Tendsto (fun s => (s - 3) * ∫ u in Ioi 1, u ^ (s - 1) *
        (m2Formula β τ u - plateauCoeff β τ * u - plateauCoeff1 β τ * u⁻¹))
      (𝓝[<] 3) (𝓝 (-plateauCoeff3 β τ)) := by
  -- the remainder, as a function of `u`
  set G : ℝ → ℝ := fun u => m2Formula β τ u - plateauCoeff β τ * u - plateauCoeff1 β τ * u⁻¹
    with hGdef
  have hlimR : Tendsto (fun u : ℝ => u ^ (3 : ℝ) * (G u - plateauCoeff3 β τ * u ^ (-(3 : ℝ))))
      atTop (𝓝 0) := by
    have hR := (plateauH_taylor_two hβ hτ).tendsto_div_nhds_zero
    have hδ : Tendsto (fun u : ℝ => 1 / u ^ 2) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).congr (fun u => by simp)
    refine (hR.comp hδ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    simp only [Function.comp, hGdef]
    rw [m2Formula_eq_plateauH β τ hu, ← plateauH_zero hβ hτ, rpow_neg hu.le,
      show (u ^ (3 : ℝ)) = u ^ 3 by norm_cast]
    field_simp
  obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.1 hlimR) 1 one_pos
  obtain ⟨C₀, hC₀⟩ := m2Formula_leading hβ hτ
  set U' := max U 1 with hU'
  have hU1 : 1 ≤ U' := le_max_right _ _
  refine tendsto_sub_mul_mellin (k := 3)
    (C := max 1 ((|C₀| + |plateauCoeff1 β τ|) * U' ^ 2 + |plateauCoeff3 β τ|)) ?_ ?_ hlimR
  · exact (((measurable_m2Formula β τ).sub (measurable_id.const_mul _)).sub
      (measurable_inv.const_mul _)).aestronglyMeasurable
  · intro u hu
    have hu0 : 0 < u := by linarith
    have hu3 : 0 < u ^ (3 : ℝ) := rpow_pos_of_pos hu0 _
    have hneg : u ^ (-(3 : ℝ)) = (u ^ 3)⁻¹ := by
      rw [rpow_neg hu0.le, show (u ^ (3 : ℝ)) = u ^ 3 by norm_cast]
    have hu30 : (0 : ℝ) < u ^ 3 := by positivity
    have hG1 : |G u| ≤ |m2Formula β τ u - plateauCoeff β τ * u| + |plateauCoeff1 β τ| * u⁻¹ := by
      have := abs_sub (m2Formula β τ u - plateauCoeff β τ * u) (plateauCoeff1 β τ * u⁻¹)
      rwa [abs_mul, abs_inv, abs_of_pos hu0] at this
    have hG2 : |G u - plateauCoeff3 β τ * (u ^ 3)⁻¹| ≤ |G u| + |plateauCoeff3 β τ| * (u ^ 3)⁻¹ := by
      have := abs_sub (G u) (plateauCoeff3 β τ * (u ^ 3)⁻¹)
      rwa [abs_mul, abs_inv, abs_of_pos hu30] at this
    rw [hneg]
    rcases le_or_gt U u with hUu | hUu
    · -- large `u`: the little-o bound
      have h := hU u hUu
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hu3, hneg,
        show (u ^ (3 : ℝ)) = u ^ 3 by norm_cast] at h
      have h' : |G u - plateauCoeff3 β τ * (u ^ 3)⁻¹| < 1 / u ^ 3 := by
        rw [lt_div_iff₀' hu30]; exact h
      calc |G u - plateauCoeff3 β τ * (u ^ 3)⁻¹| ≤ (u ^ 3)⁻¹ := (h'.trans_eq (one_div _)).le
        _ = 1 * (u ^ 3)⁻¹ := (one_mul _).symm
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · -- `1 ≤ u < U`: the uniform bound from `m2Formula_leading`
      have hm := hC₀ u hu
      have h1u : u⁻¹ ≤ U' ^ 2 * (u ^ 3)⁻¹ := by
        have hle : u ≤ U' := le_trans hUu.le (le_max_left _ _)
        rw [show U' ^ 2 * (u ^ 3)⁻¹ = U' ^ 2 / u ^ 3 by ring, le_div_iff₀ hu30,
          show u⁻¹ * u ^ 3 = u ^ 2 by field_simp]
        nlinarith
      have hC : C₀ / u ≤ |C₀| * u⁻¹ := by
        rw [div_eq_mul_inv]; gcongr; exact le_abs_self _
      calc |G u - plateauCoeff3 β τ * (u ^ 3)⁻¹|
          ≤ (|C₀| + |plateauCoeff1 β τ|) * u⁻¹ + |plateauCoeff3 β τ| * (u ^ 3)⁻¹ := by
            nlinarith
        _ ≤ (|C₀| + |plateauCoeff1 β τ|) * (U' ^ 2 * (u ^ 3)⁻¹) +
              |plateauCoeff3 β τ| * (u ^ 3)⁻¹ := by gcongr
        _ = ((|C₀| + |plateauCoeff1 β τ|) * U' ^ 2 + |plateauCoeff3 β τ|) * (u ^ 3)⁻¹ := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _


/-! ### Section 6, continued: `eq:Airy2correlator` at `μ = 0` versus `eq:sffairy` -/

/-- `∫₀^∞ e^{-cℓ²} sinh(kℓ) dℓ = (√π/(2√c)) e^{k²/(4c)} erf(k/(2√c))`. -/
lemma integral_gauss_sinh {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) :
    ∫ ℓ in Ioi (0 : ℝ), exp (-c * ℓ ^ 2) * sinh (k * ℓ) =
      √π / (2 * √c) * exp (k ^ 2 / (4 * c)) * erf (k / (2 * √c)) := by
  have hsc : 0 < √c := sqrt_pos.2 hc
  have hsc2 : √c ^ 2 = c := sq_sqrt hc.le
  have hsp := sqrt_pi_pos
  set m := k / (2 * √c) with hm
  have hkm : k = 2 * √c * m := by rw [hm]; field_simp
  set G : ℝ → ℝ := fun ℓ => √π / (4 * √c) * exp (m ^ 2) *
    (erf (√c * ℓ - m) - erf (√c * ℓ + m)) with hG
  have hderiv : ∀ ℓ : ℝ, HasDerivAt G (exp (-c * ℓ ^ 2) * sinh (k * ℓ)) ℓ := by
    intro ℓ
    have hl1 : HasDerivAt (fun ℓ : ℝ => √c * ℓ - m) (√c * 1) ℓ :=
      ((hasDerivAt_id' ℓ).const_mul √c).sub_const m
    have hl2 : HasDerivAt (fun ℓ : ℝ => √c * ℓ + m) (√c * 1) ℓ :=
      ((hasDerivAt_id' ℓ).const_mul √c).add_const m
    have h := (((hasDerivAt_erf _).comp ℓ hl1).sub ((hasDerivAt_erf _).comp ℓ hl2)).const_mul
      (√π / (4 * √c) * exp (m ^ 2))
    convert h using 1
    · funext y
      simp only [hG, Pi.sub_apply, Function.comp]
    have e1 : exp (m ^ 2) * exp (-(√c * ℓ - m) ^ 2) = exp (-c * ℓ ^ 2) * exp (k * ℓ) := by
      rw [← exp_add, ← exp_add, hkm]; congr 1; ring_nf; rw [hsc2]; ring
    have e2 : exp (m ^ 2) * exp (-(√c * ℓ + m) ^ 2) = exp (-c * ℓ ^ 2) * exp (-(k * ℓ)) := by
      rw [← exp_add, ← exp_add, hkm]; congr 1; ring_nf; rw [hsc2]; ring
    rw [sinh_eq]
    have : √π / (4 * √c) * exp (m ^ 2) *
        (2 / √π * exp (-(√c * ℓ - m) ^ 2) * (√c * 1) - 2 / √π * exp (-(√c * ℓ + m) ^ 2) * (√c * 1)) =
        (exp (m ^ 2) * exp (-(√c * ℓ - m) ^ 2) - exp (m ^ 2) * exp (-(√c * ℓ + m) ^ 2)) / 2 := by
      field_simp; ring
    rw [this, e1, e2]; ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hL1 : Tendsto (fun ℓ : ℝ => √c * ℓ - m) atTop atTop :=
      tendsto_atTop_add_const_right _ (-m) (tendsto_id.const_mul_atTop hsc)
    have hL2 : Tendsto (fun ℓ : ℝ => √c * ℓ + m) atTop atTop :=
      tendsto_atTop_add_const_right _ m (tendsto_id.const_mul_atTop hsc)
    have := ((tendsto_erf_atTop.comp hL1).sub (tendsto_erf_atTop.comp hL2)).const_mul
      (√π / (4 * √c) * exp (m ^ 2))
    rw [sub_self, mul_zero] at this
    exact this.congr (fun ℓ => by simp [hG, sub_eq_add_neg])
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg (a := 0) (l := 0) (g := G)
    (g' := fun ℓ => exp (-c * ℓ ^ 2) * sinh (k * ℓ))
    (hderiv 0).continuousAt.continuousWithinAt (fun ℓ _ => hderiv ℓ)
    (fun ℓ hℓ => mul_nonneg (exp_pos _).le
      (Real.sinh_nonneg_iff.2 (mul_nonneg hk (le_of_lt hℓ)))) hlim
  rw [hint, hG]
  simp only [mul_zero, zero_sub, zero_add, erf_neg]
  have : m ^ 2 = k ^ 2 / (4 * c) := by rw [hm, div_pow, mul_pow, hsc2]; ring
  rw [this]
  field_simp
  ring

/-- Consistency of `eq:Airy2correlator` (at `μ = 0`, real `β₁, β₂ > 0`) with `eq:sffairy`:
the dressed double-trumpet integral equals the closed-form connected Airy correlator
`⟨Z_Ai(β₁+β₂)⟩ · erf(e^{-S₀}√(β₁β₂(β₁+β₂)))` at `e^{S₀} = u`; at `β_{1,2} = β ± iT` this is
the connected term of `eq:sffairy`. -/
theorem airy_two_correlator_mu_zero {β₁ β₂ u : ℝ} (h1 : 0 < β₁) (h2 : 0 < β₂) (hu : 0 < u) :
    ∫ ℓ in Ioi (0 : ℝ), ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * exp (u⁻¹ ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3) *
        (sinh (u⁻¹ * (β₁ + β₂) * ℓ) / (u⁻¹ * (β₁ + β₂) * ℓ)) =
      u * exp ((β₁ + β₂) ^ 3 / (3 * u ^ 2)) / (4 * √π * (β₁ + β₂) ^ (3 / 2 : ℝ)) *
        erf (u⁻¹ * √(β₁ * β₂ * (β₁ + β₂))) := by
  obtain ⟨s₁, hs₁, rfl⟩ : ∃ s : ℝ, 0 < s ∧ β₁ = s ^ 2 := ⟨√β₁, sqrt_pos.2 h1, (sq_sqrt h1.le).symm⟩
  obtain ⟨s₂, hs₂, rfl⟩ : ∃ s : ℝ, 0 < s ∧ β₂ = s ^ 2 := ⟨√β₂, sqrt_pos.2 h2, (sq_sqrt h2.le).symm⟩
  set B := s₁ ^ 2 + s₂ ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have hsB := sqrt_pos.2 hB0
  have hsB2 : √B ^ 2 = B := sq_sqrt hB0.le
  have hsp := sqrt_pi_pos
  have hsp2 : √π ^ 2 = π := sq_sqrt pi_pos.le
  set c := B / (4 * s₁ ^ 2 * s₂ ^ 2) with hc
  have hc0 : 0 < c := by positivity
  set k := u⁻¹ * B with hk
  have hk0 : 0 < k := by positivity
  have hsc : √c = √B / (2 * s₁ * s₂) := by
    rw [hc, show B / (4 * s₁ ^ 2 * s₂ ^ 2) = B / (2 * s₁ * s₂) ^ 2 by ring,
      sqrt_div' _ (by positivity), sqrt_sq (by positivity)]
  have e : ∀ ℓ ∈ Ioi (0 : ℝ), ℓ * trumpet (s₁ ^ 2) ℓ * trumpet (s₂ ^ 2) ℓ *
      exp (u⁻¹ ^ 2 * ((s₁ ^ 2) ^ 3 + (s₂ ^ 2) ^ 3) / 3) *
        (sinh (u⁻¹ * (s₁ ^ 2 + s₂ ^ 2) * ℓ) / (u⁻¹ * (s₁ ^ 2 + s₂ ^ 2) * ℓ)) =
      exp (u⁻¹ ^ 2 * ((s₁ ^ 2) ^ 3 + (s₂ ^ 2) ^ 3) / 3) / (4 * π * s₁ * s₂ * k) *
        (exp (-c * ℓ ^ 2) * sinh (k * ℓ)) := by
    intro ℓ hℓ
    have hℓ0 : (ℓ : ℝ) ≠ 0 := (ne_of_gt hℓ)
    simp only [trumpet]
    rw [sqrt_four_pi_mul, sqrt_four_pi_mul, sqrt_sq hs₁.le, sqrt_sq hs₂.le]
    have hexp : exp (-ℓ ^ 2 / (4 * s₁ ^ 2)) * exp (-ℓ ^ 2 / (4 * s₂ ^ 2)) = exp (-c * ℓ ^ 2) := by
      rw [← exp_add]; congr 1; rw [hc, hB]; field_simp; ring
    rw [← hexp, hk, hB]
    field_simp
    rw [hsp2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_gauss_sinh hc0 hk0.le, hsc]
  have hkm : k / (2 * (√B / (2 * s₁ * s₂))) = u⁻¹ * √(s₁ ^ 2 * s₂ ^ 2 * (s₁ ^ 2 + s₂ ^ 2)) := by
    rw [show s₁ ^ 2 * s₂ ^ 2 * (s₁ ^ 2 + s₂ ^ 2) = (s₁ * s₂) ^ 2 * B by rw [hB]; ring,
      sqrt_mul (by positivity), sqrt_sq (by positivity), hk]
    field_simp
    rw [hsB2]
  rw [hkm]
  have hexp2 : exp (u⁻¹ ^ 2 * ((s₁ ^ 2) ^ 3 + (s₂ ^ 2) ^ 3) / 3) *
      exp (k ^ 2 / (4 * (B / (4 * s₁ ^ 2 * s₂ ^ 2)))) = exp (B ^ 3 / (3 * u ^ 2)) := by
    rw [← exp_add]; congr 1; rw [hk, hB]; field_simp; ring
  rw [← hc] at hexp2
  have hB32 : B ^ (3 / 2 : ℝ) = B * √B := rpow_three_halves hB0.le
  rw [← hB, hB32]
  calc exp (u⁻¹ ^ 2 * ((s₁ ^ 2) ^ 3 + (s₂ ^ 2) ^ 3) / 3) / (4 * π * s₁ * s₂ * k) *
        (√π / (2 * (√B / (2 * s₁ * s₂))) * exp (k ^ 2 / (4 * c)) *
          erf (u⁻¹ * √(s₁ ^ 2 * s₂ ^ 2 * B)))
      = (exp (u⁻¹ ^ 2 * ((s₁ ^ 2) ^ 3 + (s₂ ^ 2) ^ 3) / 3) * exp (k ^ 2 / (4 * c))) *
          (√π / (2 * (√B / (2 * s₁ * s₂))) / (4 * π * s₁ * s₂ * k)) *
          erf (u⁻¹ * √(s₁ ^ 2 * s₂ ^ 2 * B)) := by ring
    _ = _ := by
      rw [hexp2, hk]
      field_simp
      rw [hsp2]

end MellinAveraging.PlateauDefect

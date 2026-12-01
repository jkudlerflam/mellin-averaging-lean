import MellinAveraging.Airy.TwoPoint

/-!
# The connected two-boundary Airy amplitude in closed form, all genera

* `airyTwoPointConn_eq_closed`: for `τ₁, τ₂ > 0` the connected two-point thermal moment of the
  Airy point process is
  `⟨Z(τ₁)Z(τ₂)⟩_c = √(τ₁τ₂)/(2π(τ₁+τ₂)) · e^{(τ₁+τ₂)³/12} · ∫_0^1 e^{−τ₁τ₂(τ₁+τ₂) r²/4} dr`
  (the error-function form: the Gaussian tail in the kernel-squared term cancels the
  one-point term exactly).
* `airyCylinder_eq_closed`: in the paper's variables (`τ_i = β_i (2/u)^{2/3}`)
  `⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c = √(β₁β₂)/(2π(β₁+β₂)) ∫_0^1 exp((s³/3 − β₁β₂ s r²)/u²) dr`,
  `s = β₁ + β₂`.
* `airyCylinder_hasSum`: the genus expansion
  `⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c = ∑_{g ≥ 0} u^{−2g} cylCoeff β₁ β₂ g`, convergent for every `u > 0`,
  with the genus-`g` coefficient
  `cylCoeff β₁ β₂ g = √(β₁β₂)/(2π s) · (1/g!) ∫_0^1 (s³/3 − β₁β₂ s r²)^g dr`
  `            = √(β₁β₂)/(2π s) · (1/g!) ∑_{k ≤ g} C(g,k) (s³/3)^{g−k} (−β₁β₂ s)^k / (2k+1)`
  (`cylCoeff_eq_sum`). The `g = 0` term is the double trumpet `√(β₁β₂)/(2π(β₁+β₂))`.
-/

noncomputable section

open MeasureTheory Filter Topology Set intervalIntegral
open scoped Real Nat

namespace MellinAveraging.WittenKontsevich

open MellinAveraging.Airy

/-! ### Gaussian integrals on a half-line -/

/-- Translation on a half-line: `∫_{t>0} g(t + c) dt = ∫_{v>c} g(v) dv`. -/
lemma integral_Ioi_comp_add (g : ℝ → ℝ) (c : ℝ) :
    ∫ t in Ioi (0:ℝ), g (t + c) = ∫ v in Ioi c, g v := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have h : (Ioi (0:ℝ)).indicator (fun t => g (t + c)) =
      fun t => (Ioi c).indicator g (t + c) := by
    ext t
    by_cases ht : 0 < t
    · have : c < t + c := by linarith
      simp [indicator, ht, this]
    · have : ¬ c < t + c := by linarith
      simp [indicator, ht, this]
  rw [h]
  exact integral_add_right_eq_self (fun v => (Ioi c).indicator g v) c

/-- Splitting a half-line integral: `∫_{v>c} g = ∫_{v>0} g − ∫_0^c g` for `c ≥ 0`. -/
lemma integral_Ioi_eq_sub {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) {c : ℝ} (hc : 0 ≤ c) :
    ∫ v in Ioi c, g v = (∫ v in Ioi (0:ℝ), g v) - ∫ v in (0:ℝ)..c, g v := by
  rw [intervalIntegral.integral_of_le hc, ← Ioc_union_Ioi_eq_Ioi hc,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi hc))]
  ring

/-- **Gaussian tail**: for `b > 0`, `a ≥ 0`,
`∫_0^∞ e^{−a t − b t²} dt = e^{a²/(4b)} (√(π/b)/2 − ∫_0^{a/(2b)} e^{−b v²} dv)`. -/
lemma integral_exp_lin_quad_Ioi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∫ t in Ioi (0:ℝ), Real.exp (-(a * t) - b * t ^ 2) =
      Real.exp (a ^ 2 / (4 * b)) *
        (√(π / b) / 2 - ∫ v in (0:ℝ)..(a / (2 * b)), Real.exp (-b * v ^ 2)) := by
  have hsq : ∀ t : ℝ, Real.exp (-(a * t) - b * t ^ 2) =
      Real.exp (a ^ 2 / (4 * b)) * Real.exp (-b * (t + a / (2 * b)) ^ 2) := by
    intro t
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [hsq]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [integral_Ioi_comp_add (fun v => Real.exp (-b * v ^ 2)) (a / (2 * b)),
    integral_Ioi_eq_sub (integrable_exp_neg_mul_sq hb).integrableOn (by positivity),
    integral_gaussian_Ioi]

/-- `∫_0^c e^{−b v²} dv = c ∫_0^1 e^{−b c² r²} dr`. -/
lemma integral_gauss_rescale (b c : ℝ) :
    ∫ v in (0:ℝ)..c, Real.exp (-b * v ^ 2) = c * ∫ r in (0:ℝ)..1, Real.exp (-(b * c ^ 2) * r ^ 2) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun v => Real.exp (-b * v ^ 2)) hc
  simp only [mul_zero, mul_one] at h
  have h' : ∫ v in (0:ℝ)..c, Real.exp (-b * v ^ 2) =
      c * ∫ x in (0:ℝ)..1, Real.exp (-b * (c * x) ^ 2) := by
    rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [h']
  congr 1
  refine intervalIntegral.integral_congr (fun r _ => ?_)
  congr 1
  ring

/-! ### The closed form -/

/-- **Connected two-point Airy function in closed form**: for `τ₁, τ₂ > 0`,
`⟨Z(τ₁)Z(τ₂)⟩_c = √(τ₁τ₂)/(2π(τ₁+τ₂)) · e^{(τ₁+τ₂)³/12} ∫_0^1 e^{−τ₁τ₂(τ₁+τ₂) r²/4} dr`. -/
theorem airyTwoPointConn_eq_closed {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
    airyTwoPointConn τ₁ τ₂ =
      √(τ₁ * τ₂) / (2 * π * (τ₁ + τ₂)) * Real.exp ((τ₁ + τ₂) ^ 3 / 12) *
        ∫ r in (0:ℝ)..1, Real.exp (-(τ₁ * τ₂ * (τ₁ + τ₂) / 4) * r ^ 2) := by
  set s := τ₁ + τ₂ with hs
  have hs0 : 0 < s := by positivity
  set b := 1 / (4 * τ₁) + 1 / (4 * τ₂) with hb_def
  have hb : b = s / (4 * (τ₁ * τ₂)) := by rw [hb_def, hs]; field_simp; ring
  have hb0 : 0 < b := by rw [hb]; positivity
  rw [airyTwoPointConn_eq h₁ h₂]
  try rw [← hs]
  try rw [← hb_def]
  have hI := integral_exp_lin_quad_Ioi (a := s / 2) (b := b) (by positivity) hb0
  have hfun : (fun t : ℝ => Real.exp (-(s * t / 2) - b * t ^ 2)) =
      fun t => Real.exp (-(s / 2 * t) - b * t ^ 2) := by
    ext t; ring_nf
  rw [hfun, hI]
  have hc : s / 2 / (2 * b) = τ₁ * τ₂ := by
    rw [hb]; field_simp; ring_nf
  have hbc : b * (τ₁ * τ₂) ^ 2 = τ₁ * τ₂ * s / 4 := by
    rw [hb]; field_simp
  rw [hc, integral_gauss_rescale, hbc]
  set J := ∫ r in (0:ℝ)..1, Real.exp (-(τ₁ * τ₂ * s / 4) * r ^ 2) with hJ
  have hexp : Real.exp (τ₁ ^ 3 / 12) * Real.exp (τ₂ ^ 3 / 12) * Real.exp ((s / 2) ^ 2 / (4 * b)) =
      Real.exp (s ^ 3 / 12) := by
    rw [← Real.exp_add, ← Real.exp_add, hb, hs]
    congr 1
    field_simp
    ring
  have hsqb : √(π / b) = 2 * √π * √(τ₁ * τ₂) / √s := by
    rw [hb, show π / (s / (4 * (τ₁ * τ₂))) = (2:ℝ) ^ (2:ℕ) * (π * (τ₁ * τ₂)) / s by
      rw [div_div_eq_mul_div]; ring,
      Real.sqrt_div' _ hs0.le, Real.sqrt_mul' _ (by positivity), Real.sqrt_mul' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  have hs32 : s ^ ((3 : ℝ) / 2) = s * √s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hs0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hπ1 : √(π * τ₁) = √π * √τ₁ := Real.sqrt_mul Real.pi_pos.le _
  have hπ2 : √(π * τ₂) = √π * √τ₂ := Real.sqrt_mul Real.pi_pos.le _
  have h12 : √(τ₁ * τ₂) = √τ₁ * √τ₂ := Real.sqrt_mul h₁.le _
  have hπ : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hτ1 : √τ₁ ^ 2 = τ₁ := Real.sq_sqrt h₁.le
  have hτ2 : √τ₂ ^ 2 = τ₂ := Real.sq_sqrt h₂.le
  have hss : √s ^ 2 = s := Real.sq_sqrt hs0.le
  have hp0 : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have ht1 : 0 < √τ₁ := Real.sqrt_pos.mpr h₁
  have ht2 : 0 < √τ₂ := Real.sqrt_pos.mpr h₂
  have hsq0 : 0 < √s := Real.sqrt_pos.mpr hs0
  rw [hsqb, hs32, hπ1, hπ2, h12, ← hexp]
  generalize Real.exp (τ₁ ^ 3 / 12) = E1
  generalize Real.exp (τ₂ ^ 3 / 12) = E2
  generalize Real.exp ((s / 2) ^ 2 / (4 * b)) = E3
  generalize √π = p at hπ hp0 ⊢
  generalize √τ₁ = x at hτ1 ht1 ⊢
  generalize √τ₂ = y at hτ2 ht2 ⊢
  generalize √s = z at hss hsq0 ⊢
  rw [← hπ, ← hτ1, ← hτ2, ← hss]
  field_simp
  ring

/-! ### The paper's variables and the genus expansion -/

/-- **The connected two-boundary Airy amplitude in closed form** (paper's variables,
`τ_i = β_i (2/u)^{2/3}`, `s = β₁ + β₂`):
`⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c = √(β₁β₂)/(2π s) ∫_0^1 exp((s³/3 − β₁β₂ s r²)/u²) dr`. -/
theorem airyCylinder_eq_closed {β₁ β₂ u : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hu : 0 < u) :
    airyCylinder β₁ β₂ u = √(β₁ * β₂) / (2 * π * (β₁ + β₂)) *
      ∫ r in (0:ℝ)..1,
        Real.exp (((β₁ + β₂) ^ 3 / 3 - β₁ * β₂ * (β₁ + β₂) * r ^ 2) / u ^ 2) := by
  unfold airyCylinder
  set w := (2 / u) ^ ((2 : ℝ) / 3) with hw_def
  have h2u : 0 < 2 / u := by positivity
  have hw : 0 < w := Real.rpow_pos_of_pos h2u _
  have hw3 : w ^ 3 = 4 / u ^ 2 := by
    rw [hw_def, ← Real.rpow_mul_natCast h2u.le]
    norm_num
    rw [div_pow]; norm_num
  rw [airyTwoPointConn_eq_closed (mul_pos h₁ hw) (mul_pos h₂ hw)]
  have hsq : √(β₁ * w * (β₂ * w)) = w * √(β₁ * β₂) := by
    rw [show β₁ * w * (β₂ * w) = w ^ 2 * (β₁ * β₂) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hw.le]
  rw [hsq, show β₁ * w + β₂ * w = w * (β₁ + β₂) by ring]
  have hint : (∫ r in (0:ℝ)..1, Real.exp (-(β₁ * w * (β₂ * w) * (w * (β₁ + β₂)) / 4) * r ^ 2)) =
      ∫ r in (0:ℝ)..1, Real.exp (-(β₁ * β₂ * (β₁ + β₂) / u ^ 2) * r ^ 2) := by
    refine intervalIntegral.integral_congr (fun r _ => ?_)
    have hc : β₁ * w * (β₂ * w) * (w * (β₁ + β₂)) / 4 = β₁ * β₂ * (β₁ + β₂) / u ^ 2 := by
      rw [show β₁ * w * (β₂ * w) * (w * (β₁ + β₂)) / 4 = w ^ 3 * (β₁ * β₂ * (β₁ + β₂)) / 4 by ring,
        hw3]
      field_simp
    simp only [hc]
  rw [hint]
  have hint2 : (∫ r in (0:ℝ)..1,
        Real.exp (((β₁ + β₂) ^ 3 / 3 - β₁ * β₂ * (β₁ + β₂) * r ^ 2) / u ^ 2)) =
      Real.exp ((β₁ + β₂) ^ 3 / (3 * u ^ 2)) *
        ∫ r in (0:ℝ)..1, Real.exp (-(β₁ * β₂ * (β₁ + β₂) / u ^ 2) * r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun r _ => ?_)
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hint2]
  have hexp : (w * (β₁ + β₂)) ^ 3 / 12 = (β₁ + β₂) ^ 3 / (3 * u ^ 2) := by
    rw [mul_pow, hw3]; field_simp; ring
  rw [hexp]
  field_simp

/-- The genus-`g` coefficient of the connected two-boundary Airy amplitude:
`√(β₁β₂)/(2π s) · (1/g!) ∫_0^1 (s³/3 − β₁β₂ s r²)^g dr`, `s = β₁ + β₂`. -/
def cylCoeff (β₁ β₂ : ℝ) (g : ℕ) : ℝ :=
  √(β₁ * β₂) / (2 * π * (β₁ + β₂)) *
    ((g ! : ℝ)⁻¹ * ∫ r in (0:ℝ)..1, ((β₁ + β₂) ^ 3 / 3 - β₁ * β₂ * (β₁ + β₂) * r ^ 2) ^ g)

/-- **Genus expansion of the connected two-boundary Airy amplitude**, all genera:
`⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c = ∑_{g ≥ 0} cylCoeff β₁ β₂ g · u^{−2g}` (convergent for `u > 0`). -/
theorem airyCylinder_hasSum {β₁ β₂ u : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hu : 0 < u) :
    HasSum (fun g : ℕ => cylCoeff β₁ β₂ g * (u ^ 2)⁻¹ ^ g) (airyCylinder β₁ β₂ u) := by
  rw [airyCylinder_eq_closed h₁ h₂ hu]
  set P : ℝ → ℝ := fun r => (β₁ + β₂) ^ 3 / 3 - β₁ * β₂ * (β₁ + β₂) * r ^ 2 with hP
  set q : ℝ := (u ^ 2)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  set M : ℝ := (β₁ + β₂) ^ 3 / 3 + β₁ * β₂ * (β₁ + β₂) with hM
  have hPbound : ∀ r ∈ Set.uIoc (0:ℝ) 1, |P r| ≤ M := by
    intro r hr
    rw [Set.uIoc_of_le zero_le_one] at hr
    have hr0 : 0 ≤ r := hr.1.le
    have hr1 : r ≤ 1 := hr.2
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hB : 0 ≤ β₁ * β₂ * (β₁ + β₂) := by positivity
    have hA : 0 ≤ (β₁ + β₂) ^ 3 / 3 := by positivity
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg r]
  have hcont : Continuous P := by rw [hP]; fun_prop
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (a := (0:ℝ)) (b := 1)
    (μ := volume) (F := fun (g : ℕ) (r : ℝ) => (P r * q) ^ g / (g ! : ℝ))
    (f := fun r => Real.exp (P r * q))
    (fun g _ => (M * q) ^ g / (g ! : ℝ))
    (fun g => (by fun_prop : Continuous fun r => (P r * q) ^ g / (g ! : ℝ)).aestronglyMeasurable)
    (fun g => Filter.Eventually.of_forall fun r hr => by
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, abs_mul, abs_of_nonneg hq0]
      gcongr
      exact hPbound r hr)
    (Filter.Eventually.of_forall fun r _ => Real.summable_pow_div_factorial _)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun r _ => by
      have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (P r * q)
      rwa [← Real.exp_eq_exp_ℝ] at h)
  have hfun : (fun r => Real.exp (P r * q)) =
      fun r => Real.exp (((β₁ + β₂) ^ 3 / 3 - β₁ * β₂ * (β₁ + β₂) * r ^ 2) / u ^ 2) := by
    ext r; simp only [hP, hq, div_eq_mul_inv]
  rw [hfun] at key
  convert key.mul_left (√(β₁ * β₂) / (2 * π * (β₁ + β₂))) using 1
  ext g
  unfold cylCoeff
  rw [mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr (fun r _ => ?_)
  simp only [hP]
  rw [mul_pow]
  field_simp

/-- The genus-`g` coefficient as a finite sum:
`∫_0^1 (A − B r²)^g dr = ∑_{k ≤ g} C(g,k) A^{g−k} (−B)^k / (2k+1)`. -/
theorem integral_poly_pow (A B : ℝ) (g : ℕ) :
    ∫ r in (0:ℝ)..1, (A - B * r ^ 2) ^ g =
      ∑ k ∈ Finset.range (g + 1), (g.choose k : ℝ) * A ^ (g - k) * (-B) ^ k / (2 * k + 1) := by
  have hexp : ∀ r : ℝ, (A - B * r ^ 2) ^ g =
      ∑ k ∈ Finset.range (g + 1), (g.choose k : ℝ) * A ^ (g - k) * (-B) ^ k * r ^ (2 * k) := by
    intro r
    rw [show A - B * r ^ 2 = (-B) * r ^ 2 + A by ring, add_pow]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_pow, ← pow_mul]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun k _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, ne_eq, add_eq_zero, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  push_cast
  field_simp

/-- `cylCoeff` as an explicit finite sum (a polynomial in `β₁, β₂` times `√(β₁β₂)/(2πs)`). -/
theorem cylCoeff_eq_sum (β₁ β₂ : ℝ) (g : ℕ) :
    cylCoeff β₁ β₂ g = √(β₁ * β₂) / (2 * π * (β₁ + β₂)) * ((g ! : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (g + 1), (g.choose k : ℝ) * ((β₁ + β₂) ^ 3 / 3) ^ (g - k) *
        (-(β₁ * β₂ * (β₁ + β₂))) ^ k / (2 * k + 1)) := by
  rw [cylCoeff, integral_poly_pow]

/-- The genus-zero coefficient is the double trumpet `√(β₁β₂)/(2π(β₁+β₂))`. -/
theorem cylCoeff_zero (β₁ β₂ : ℝ) :
    cylCoeff β₁ β₂ 0 = √(β₁ * β₂) / (2 * π * (β₁ + β₂)) := by
  simp [cylCoeff]

/-! ### The two-point numbers of the Airy model -/

/-- Re-expansion `∑_k c_k (xy)^k (x+y)^{N−2k} = ∑_d (∑_{k ≤ d} c_k C(N−2k, d−k)) x^d y^{N−d}`. -/
lemma sum_mul_pow_expand (x y : ℝ) (g N : ℕ) (hN : 2 * g ≤ N) (c : ℕ → ℝ) :
    ∑ k ∈ Finset.range (g + 1), c k * (x * y) ^ k * (x + y) ^ (N - 2 * k) =
      ∑ d ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.range (g + 1),
          if k ≤ d then c k * ((N - 2 * k).choose (d - k) : ℝ) else 0) * x ^ d * y ^ (N - d) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_range_add_sum_Ico _ (show k ≤ N + 1 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.range k) (fun d hd => by
    have : ¬ k ≤ d := by
      have := Finset.mem_range.mp hd
      omega
    simp [this]), zero_add]
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  rw [← Finset.sum_range_add_sum_Ico _ (show N - 2 * k + 1 ≤ N + 1 - k by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (N - 2 * k + 1) (N + 1 - k)) (fun j hj => by
    have : N - 2 * k < j := by
      have := (Finset.mem_Ico.mp hj).1
      omega
    simp [Nat.choose_eq_zero_of_lt this]), add_zero]
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ N - 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have e1 : N - (k + j) = N - 2 * k - j + k := by omega
  rw [e1, pow_add, pow_add, mul_pow]
  ring

/-- **The Airy two-point numbers**: for `g ≥ 1` and `d₁ + d₂ = 3g − 1`,
`airyTwo g d₁ = (8^g g!)⁻¹ ∑_{k ≤ min(g, d₁)} (−1)^k C(g,k) C(3g−1−2k, d₁−k) / (3^{g−k}(2k+1))`.
These are the coefficients of the genus-`g` connected two-boundary Airy amplitude
(`cylCoeff_eq_airyTwo`); the correspondence with topological gravity asserts
`airyTwo g d = ⟨τ_d τ_{3g−1−d}⟩_g`. -/
def airyTwo (g d : ℕ) : ℚ :=
  ((8 : ℚ) ^ g * g !)⁻¹ * ∑ k ∈ Finset.range (g + 1),
    if k ≤ d then (-1 : ℚ) ^ k * (g.choose k : ℚ) * ((3 * g - 1 - 2 * k).choose (d - k) : ℚ) /
      (3 ^ (g - k) * (2 * k + 1)) else 0

/-- `airyTwo` cast to `ℝ`. -/
lemma airyTwo_cast (g d : ℕ) : (airyTwo g d : ℝ) = ((8 : ℝ) ^ g * g !)⁻¹ *
    ∑ k ∈ Finset.range (g + 1), if k ≤ d then (-1 : ℝ) ^ k * (g.choose k : ℝ) *
      ((3 * g - 1 - 2 * k).choose (d - k) : ℝ) / (3 ^ (g - k) * (2 * k + 1)) else 0 := by
  unfold airyTwo
  rw [Rat.cast_mul, Rat.cast_sum]
  congr 1
  · push_cast; ring
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs
    · push_cast; ring
    · simp

/-- **All genera**: the genus-`g ≥ 1` connected two-boundary Airy coefficient in the
topological-gravity form, with the Airy two-point numbers `airyTwo g d` in place of
`⟨τ_d τ_{3g−1−d}⟩_g`:
`cylCoeff β₁ β₂ g = ∑_{d₁+d₂=3g−1} airyTwo g d₁ · 2^{3g−1} β₁^{d₁} β₂^{d₂} √(β₁β₂)/π`. -/
theorem cylCoeff_eq_airyTwo {g : ℕ} (hg : 1 ≤ g) {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) :
    cylCoeff β₁ β₂ g = ∑ d ∈ Finset.range (3 * g),
      (airyTwo g d : ℝ) * 2 ^ (3 * g - 1) * β₁ ^ d * β₂ ^ (3 * g - 1 - d) * √(β₁ * β₂) / π := by
  rw [cylCoeff_eq_sum]
  set s := β₁ + β₂ with hs
  set p := β₁ * β₂ with hp
  have hs0 : 0 < s := by positivity
  set c : ℕ → ℝ := fun k => (-1 : ℝ) ^ k * (g.choose k : ℝ) / (3 ^ (g - k) * (2 * k + 1)) with hc
  have hterm : ∀ k ∈ Finset.range (g + 1),
      (g.choose k : ℝ) * (s ^ 3 / 3) ^ (g - k) * (-(p * s)) ^ k / (2 * k + 1) =
        s * (c k * p ^ k * s ^ (3 * g - 1 - 2 * k)) := by
    intro k hk
    have hk' : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : s ^ (3 * (g - k)) * s ^ k = s * s ^ (3 * g - 1 - 2 * k) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    have h3 : (3 : ℝ) ^ (g - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have e : (g.choose k : ℝ) * (s ^ 3 / 3) ^ (g - k) * (-(p * s)) ^ k / (2 * k + 1) =
        (-1) ^ k * (g.choose k : ℝ) / (3 ^ (g - k) * (2 * k + 1)) * p ^ k *
          (s ^ (3 * (g - k)) * s ^ k) := by
      rw [div_pow, ← pow_mul, neg_pow, mul_pow]
      field_simp <;> ring
    rw [e, hexp]
    simp only [hc]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hN : 2 * g ≤ 3 * g - 1 := by omega
  rw [sum_mul_pow_expand β₁ β₂ g (3 * g - 1) hN c, show 3 * g - 1 + 1 = 3 * g by omega]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [airyTwo_cast]
  have h8 : (8 : ℝ) ^ g = 2 * 2 ^ (3 * g - 1) := by
    rw [← pow_succ', show 3 * g - 1 + 1 = 3 * g by omega, pow_mul]
    norm_num
  have hsum : (∑ k ∈ Finset.range (g + 1),
        if k ≤ d then c k * ((3 * g - 1 - 2 * k).choose (d - k) : ℝ) else 0) =
      ∑ k ∈ Finset.range (g + 1),
        if k ≤ d then (-1 : ℝ) ^ k * (g.choose k : ℝ) * ((3 * g - 1 - 2 * k).choose (d - k) : ℝ) /
          (3 ^ (g - k) * (2 * k + 1)) else 0 := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs
    · simp only [hc]; ring
    · rfl
  rw [hsum, h8]
  have hπ : 0 < π := Real.pi_pos
  field_simp <;> ring

end MellinAveraging.WittenKontsevich

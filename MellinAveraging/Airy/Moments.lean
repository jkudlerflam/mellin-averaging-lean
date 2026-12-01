import MellinAveraging.Airy.Kernel
import MellinAveraging.Airy.Laplace

/-!
# One-point thermal moment of the Airy ensemble

* `integral_exp_mul_airyKernel_diag`: for `τ > 0`,
  `∫_ℝ e^{τ x} K(x, x) dx = e^{τ³/12} / (2 √π τ^{3/2})`.
  Proof: `K(x,x) = ∫_0^∞ Ai(x+t)² dt`; exchange the integrals, shift `x ↦ x − t`, use
  `∫ e^{τ x} Ai(x)² dx = e^{τ³/12}/(2√(πτ))` and `∫_0^∞ e^{−τ t} dt = 1/τ`.

* `airyDisk_eq` (paper, eq:AiryDisk): with the edge at `0`, levels `ξ = −x`, the paper's
  low-temperature scaling `Z_Ai(β; u) = Σ_j exp(−β (2/u)^{2/3} ξ_j)` and `u = e^{S₀}`,
  the one-boundary average `⟨Z_Ai(β; u)⟩ = ∫ dξ K(−ξ,−ξ) e^{−β (2/u)^{2/3} ξ}` equals
  `u / (4 √π β^{3/2}) · exp(β³ / (3 u²))`.

* `airyDisk_hasSum`: the large-`u` (genus) expansion
  `⟨Z_Ai(β; u)⟩ = Σ_{g ≥ 0} u^{1−2g} β^{3g − 3/2} / (4 √π 3^g g!)`.

* `integral_sqrt_mul_exp` (paper, eq:cl-diskdensity): `∫_0^∞ (√ξ/π) e^{−τ ξ} dξ = 1/(2√π τ^{3/2})`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real Nat

namespace MellinAveraging.Airy

/-- **One-point Laplace transform of the Airy density**:
`∫_ℝ e^{τ x} K(x,x) dx = e^{τ³/12} / (2 √π τ^{3/2})` for `τ > 0`. -/
theorem integral_exp_mul_airyKernel_diag {τ : ℝ} (hτ : 0 < τ) :
    ∫ x : ℝ, Real.exp (τ * x) * airyKernel x x =
      Real.exp (τ ^ 3 / 12) / (2 * √π * τ ^ ((3 : ℝ) / 2)) := by
  set M := ∫ x : ℝ, Real.exp (τ * x) * Ai x ^ 2 with hM_def
  have hM : M = Real.exp (τ ^ 3 / 12) / (2 * √(π * τ)) := integral_exp_mul_Ai_sq hτ
  set f : ℝ → ℝ → ℝ := fun t x => Real.exp (τ * x) * (Ai (x + t) * Ai (x + t)) with hf_def
  have hshift : ∀ t x, f t x =
      Real.exp (-τ * t) * (fun y => Real.exp (τ * y) * Ai y ^ 2) (x + t) := by
    intro t x
    simp only [f]
    rw [show Real.exp (τ * x) = Real.exp (-τ * t) * Real.exp (τ * (x + t)) by
      rw [← Real.exp_add]; ring_nf]
    ring
  have hinner : ∀ t, ∫ x, f t x = Real.exp (-τ * t) * M := by
    intro t
    simp_rw [hshift t]
    rw [integral_const_mul, integral_add_right_eq_self (fun y => Real.exp (τ * y) * Ai y ^ 2) t]
  have hint_inner : ∀ t, Integrable (f t) := by
    intro t
    refine (((integrable_exp_mul_Ai_sq hτ).comp_add_right t).const_mul
      (Real.exp (-τ * t))).congr (Eventually.of_forall fun x => ?_)
    rw [hshift t x]
  have hcont : Continuous (Function.uncurry f) := by
    simp only [f, Function.uncurry_def]
    fun_prop
  have hprod : Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod volume) := by
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hint_inner, ?_⟩
    have : ∀ t, ∫ x, ‖Function.uncurry f (t, x)‖ = Real.exp (-τ * t) * M := by
      intro t
      rw [← hinner t]
      congr 1; funext x
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · rfl
      · simp only [Function.uncurry_apply_pair, f]
        exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
    simp_rw [this]
    exact (exp_neg_integrableOn_Ioi 0 hτ).mul_const M
  have hswap := integral_integral_swap hprod
  have hLHS : ∫ x : ℝ, Real.exp (τ * x) * airyKernel x x =
      ∫ x : ℝ, ∫ t in Ioi (0:ℝ), f t x := by
    congr 1; funext x
    unfold airyKernel
    rw [← integral_const_mul]
  rw [hLHS, ← hswap]
  simp_rw [hinner]
  rw [integral_mul_const, integral_exp_mul_Ioi (by linarith : -τ < 0) 0, hM]
  have h32 : τ ^ ((3 : ℝ) / 2) = τ * √τ := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hτ, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [h32, Real.sqrt_mul Real.pi_pos.le]
  have hτ' : 0 < √τ := Real.sqrt_pos.mpr hτ
  have hπ' : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- The paper's one-boundary Airy average `⟨Z_Ai(β; u)⟩`, with levels `ξ = −x` measured inward
from the edge, level density `K_Ai(−ξ, −ξ)`, and the scaling `Z_Ai(β; u) = Σ_j e^{−β (2/u)^{2/3} ξ_j}`.
-/
def airyDisk (β u : ℝ) : ℝ :=
  ∫ ξ : ℝ, Real.exp (-(β * (2 / u) ^ ((2 : ℝ) / 3)) * ξ) * airyKernel (-ξ) (-ξ)

/-- **Paper, eq:AiryDisk**: `⟨Z_Ai(β; u)⟩ = u / (4 √π β^{3/2}) · exp(β³ / (3 u²))`. -/
theorem airyDisk_eq {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    airyDisk β u = u / (4 * √π * β ^ ((3 : ℝ) / 2)) * Real.exp (β ^ 3 / (3 * u ^ 2)) := by
  set w := (2 / u) ^ ((2 : ℝ) / 3) with hw
  have h2u : 0 < 2 / u := by positivity
  have hw0 : 0 < w := Real.rpow_pos_of_pos h2u _
  have hτ : 0 < β * w := mul_pos hβ hw0
  unfold airyDisk
  rw [← integral_neg_eq_self]
  simp only [neg_neg, mul_neg, neg_mul]
  rw [integral_exp_mul_airyKernel_diag hτ]
  have hw3 : w ^ 3 = (2 / u) ^ 2 := by
    rw [hw, ← Real.rpow_mul_natCast h2u.le]
    norm_num
  have hw32 : w ^ ((3 : ℝ) / 2) = 2 / u := by
    rw [hw, ← Real.rpow_mul h2u.le]
    norm_num
  rw [Real.mul_rpow hβ.le hw0.le, hw32, mul_pow, hw3]
  have hexp : β ^ 3 * (2 / u) ^ 2 / 12 = β ^ 3 / (3 * u ^ 2) := by
    field_simp; ring
  rw [hexp]
  have hβ32 : 0 < β ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hβ _
  have hπ' : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  ring

/-- **Genus expansion of the disk**: `⟨Z_Ai(β; u)⟩ = Σ_{g≥0} u^{1−2g} β^{3g} / (3^g g!) ·
u⁰/(4√π β^{3/2})`; the `g = 0` term is the topological-gravity disk `u / (4 √π β^{3/2})`. -/
theorem airyDisk_hasSum {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasSum (fun g : ℕ => u / (4 * √π * β ^ ((3 : ℝ) / 2)) *
      ((β ^ 3 / 3) ^ g / g ! * (u ^ 2)⁻¹ ^ g)) (airyDisk β u) := by
  rw [airyDisk_eq hβ hu]
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (β ^ 3 / (3 * u ^ 2))
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h.mul_left (u / (4 * √π * β ^ ((3 : ℝ) / 2))) using 2 with g
  rw [show β ^ 3 / (3 * u ^ 2) = (β ^ 3 / 3) * (u ^ 2)⁻¹ by field_simp, mul_pow]
  ring

/-- **Paper, eq:cl-diskdensity**: the square-root edge density `√ξ/π` gives
`∫_0^∞ (√ξ/π) e^{−τ ξ} dξ = 1 / (2 √π τ^{3/2})`. -/
theorem integral_sqrt_mul_exp {τ : ℝ} (hτ : 0 < τ) :
    ∫ ξ in Ioi (0:ℝ), √ξ / π * Real.exp (-τ * ξ) = 1 / (2 * √π * τ ^ ((3 : ℝ) / 2)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (r := τ) (by norm_num) hτ
  have hG : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hG] at h
  have e : ∀ ξ ∈ Ioi (0:ℝ), √ξ / π * Real.exp (-τ * ξ) =
      π⁻¹ * (ξ ^ ((3 : ℝ) / 2 - 1) * Real.exp (-(τ * ξ))) := by
    intro ξ _
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h,
    Real.div_rpow zero_le_one hτ.le, Real.one_rpow]
  have hπ : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hπ' : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hτ32 : 0 < τ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hτ _
  field_simp
  linear_combination hπ

end MellinAveraging.Airy

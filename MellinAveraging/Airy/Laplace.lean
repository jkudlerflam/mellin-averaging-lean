import MellinAveraging.Airy.Function

/-!
# Laplace transform of the Airy function and of its square

* `integral_cexp_mul_Ai`: `∫_ℝ e^{p x} Ai x dx = e^{p³/3}` for `Re p > 0`.
  On the line `Re t = c` the function `x ↦ e^{c x} Ai x` is (up to `2π`) the Fourier transform of
  `s ↦ exp((c + i s)³/3)`; Mathlib's Fourier inversion theorem inverts it.
* `integral_exp_mul_Ai_sq`: `∫_ℝ e^{β x} Ai(x)² dx = e^{β³/12} / (2 √(π β))` for `β > 0`.
  Write one factor `Ai` as its contour integral on `Re t = β/2`, exchange the integrals (Fubini),
  use the Laplace transform for the other factor, and do the remaining Gaussian integral.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real FourierTransform

namespace MellinAveraging.Airy

/-- The Fourier transform of `s ↦ exp((c + i s)³/3)` is `w ↦ 2π e^{2π c w} Ai(2π w)`. -/
lemma fourier_kern {c : ℝ} (hc : 0 < c) (w : ℝ) :
    𝓕 (kern c 0) w = 2 * π * cexp (2 * π * c * w) * AiC (2 * π * w) := by
  rw [AiC_eq hc, Real.fourier_eq']
  have : ∀ s : ℝ, kern c (2 * π * w : ℂ) s =
      cexp (-(2 * π * c * w : ℂ)) * (cexp (↑(-2 * π * (inner ℝ s w)) * I) • kern c 0 s) := by
    intro s
    rw [smul_eq_mul, Real.inner_apply]
    unfold kern
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [this, integral_const_mul]
  rw [Complex.exp_neg]
  have h1 : cexp (2 * π * c * w : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  congr 1; funext v; rw [mul_comm I]

/-- **Laplace transform of `Ai`**: `∫_ℝ e^{p x} Ai x dx = e^{p³/3}` for `Re p > 0`. -/
theorem integral_cexp_mul_Ai {p : ℂ} (hp : 0 < p.re) :
    ∫ x : ℝ, cexp (p * x) * Ai x = cexp (p ^ 3 / 3) := by
  set c := p.re with hc_def
  set σ := p.im with hσ_def
  have hp' : p = (c : ℂ) + σ * I := (Complex.re_add_im p).symm
  have hint : Integrable (kern c 0) := integrable_kern hp 0
  have hfour : 𝓕 (kern c 0) = fun w : ℝ =>
      ((2 * π * (Real.exp (c * (2 * π * w)) * Ai (2 * π * w)) : ℝ) : ℂ) := by
    funext w
    rw [fourier_kern hp, show (2 * π * w : ℂ) = ((2 * π * w : ℝ) : ℂ) by push_cast; ring,
      AiC_ofReal]
    push_cast; ring_nf
  have hFint : Integrable (𝓕 (kern c 0)) := by
    rw [hfour]
    exact (((integrable_exp_mul_Ai hp).comp_mul_left'
      (by positivity : (2 * π : ℝ) ≠ 0)).const_mul (2 * π)).ofReal
  have hinv := hint.fourierInv_fourier_eq hFint (continuous_kern c 0).continuousAt (v := σ)
  rw [Real.fourierInv_eq', hfour] at hinv
  have hrhs : kern c 0 σ = cexp (p ^ 3 / 3) := by
    rw [kern, zero_mul, sub_zero, hp']
  rw [hrhs] at hinv
  rw [← hinv]
  set g : ℝ → ℂ := fun y => cexp (p * y) * Ai y with hg
  have hpt : ∀ w : ℝ, cexp (↑(2 * π * inner ℝ w σ) * I) •
      (((2 * π * (Real.exp (c * (2 * π * w)) * Ai (2 * π * w))) : ℝ) : ℂ) =
        (2 * π : ℝ) • g (2 * π * w) := by
    intro w
    simp only [g, smul_eq_mul, Real.inner_apply, Complex.real_smul]
    push_cast
    have : cexp (2 * π * (w * σ) * I) * cexp (c * (2 * π * w)) = cexp (p * (2 * π * w)) := by
      rw [← Complex.exp_add, hp']; congr 1; ring
    rw [← this]; ring
  simp_rw [hpt]
  rw [integral_smul, Measure.integral_comp_mul_left g (2 * π), smul_smul,
    abs_inv, abs_of_pos (by positivity : (0:ℝ) < 2 * π), mul_inv_cancel₀ (by positivity),
    one_smul]

/-- **Laplace transform of `Ai²`**: `∫_ℝ e^{β x} Ai(x)² dx = e^{β³/12} / (2 √(π β))`. -/
theorem integral_exp_mul_Ai_sq {β : ℝ} (hβ : 0 < β) :
    ∫ x : ℝ, Real.exp (β * x) * Ai x ^ 2 = Real.exp (β ^ 3 / 12) / (2 * √(π * β)) := by
  set c := β / 2 with hc
  have hc0 : 0 < c := half_pos hβ
  set F : ℝ → ℝ → ℂ := fun x s => ((Real.exp (β * x) * Ai x : ℝ) : ℂ) * kern c x s with hF_def
  -- integrability on the product
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h1 : Integrable (fun x : ℝ => ((Real.exp (c * x) * Ai x : ℝ) : ℂ)) :=
      (integrable_exp_mul_Ai hc0).ofReal
    have h2 : Integrable (kern c 0) := integrable_kern hc0 0
    refine (h1.mul_prod h2).mono ?_ (Eventually.of_forall fun q => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [F]
      unfold kern
      fun_prop
    · simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_kern, abs_of_pos (Real.exp_pos _)]
      apply le_of_eq
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
      rw [mul_comm (Real.exp (β * q.1)) |Ai q.1|, mul_comm (Real.exp (c * q.1)) |Ai q.1|,
        mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; rw [hc]; ring
  -- inner `s`-integral: the contour representation of `Ai`
  have hL : ∀ x : ℝ, ∫ s : ℝ, F x s = ((2 * π * (Real.exp (β * x) * Ai x ^ 2) : ℝ) : ℂ) := by
    intro x
    simp only [F]
    rw [integral_const_mul]
    have h := Ai_eq_integral hc0 x
    have h2 : ∫ s : ℝ, kern c x s = 2 * π * (Ai x : ℂ) := by
      rw [h]; field_simp
    rw [h2]; push_cast; ring
  -- inner `x`-integral: the Laplace transform of `Ai`
  have hR : ∀ s : ℝ, ∫ x : ℝ, F x s = ((Real.exp (β ^ 3 / 12 - β * s ^ 2)) : ℂ) := by
    intro s
    have hpt : ∀ x : ℝ, F x s = kern c 0 s * (cexp (((c : ℂ) - s * I) * x) * Ai x) := by
      intro x
      simp only [F]
      unfold kern
      push_cast
      have e : cexp (β * x) * cexp ((c + s * I) ^ 3 / 3 - x * (c + s * I)) =
          cexp ((c + s * I) ^ 3 / 3 - 0 * (c + s * I)) * cexp ((c - s * I) * x) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hc]; push_cast; ring
      linear_combination (Ai x : ℂ) * e
    simp_rw [hpt]
    rw [integral_const_mul, integral_cexp_mul_Ai (p := (c : ℂ) - s * I) (by simpa using hc0)]
    unfold kern
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    rw [hc]; push_cast
    linear_combination (β * s ^ 2) * I_sq
  have hswap := integral_integral_swap hF
  simp_rw [hL, hR] at hswap
  rw [integral_complex_ofReal, integral_complex_ofReal] at hswap
  have hswap' := Complex.ofReal_injective hswap
  have hg : ∫ s : ℝ, Real.exp (β ^ 3 / 12 - β * s ^ 2) = Real.exp (β ^ 3 / 12) * √(π / β) := by
    rw [← integral_gaussian, ← integral_const_mul]
    congr 1; funext s; rw [← Real.exp_add]; ring_nf
  rw [hg, integral_const_mul] at hswap'
  have hπ : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hβ' : 0 < √β := Real.sqrt_pos.mpr hβ
  have hπ' : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  rw [Real.sqrt_div Real.pi_pos.le] at hswap'
  field_simp at hswap'
  set M := ∫ x : ℝ, Real.exp (β * x) * Ai x ^ 2 with hM
  rw [Real.sqrt_mul Real.pi_pos.le, eq_div_iff (by positivity)]
  have h : √π * (M * (2 * (√π * √β))) = √π * Real.exp (β ^ 3 / 12) := by
    linear_combination hswap' + 2 * M * √β * hπ
  exact mul_left_cancel₀ hπ'.ne' h

end MellinAveraging.Airy

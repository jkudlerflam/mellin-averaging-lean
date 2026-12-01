import Mathlib
import MellinAveraging.PrimeNoise
import MellinAveraging.CorrelatedDiag.Isserlis

/-!
# Taylor tails in the coupling: bounded (pruned) and Gaussian-growth families

Analytic steps (1) and (3) of the route from the uniform-phase average to the white-noise
average (§4.2, the display `|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ A 2^{-m}`).

* `cauchy_coeff_le_R`, `cauchy_truncation_R`: Cauchy estimates on a circle of any radius
  `R > 1`: `|𝔷_k| ≤ A R^{-k}` and `|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ A R^{-(m+1)} R/(R-1)` (for `R = 2` this
  is `PrimeNoise.cauchy_truncation`, used for the pruned potential).
* `truncation_of_gaussian_growth`: for an entire family with `|𝔷(v)| ≤ C e^{c|v|²}` (the
  growth of a Gaussian average `E_G 𝔷(v)`), `|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ 2 C e^{c R²} / R^{m+1}` for
  every `R ≥ 2`; `truncation_of_gaussian_growth'`: with `R² = (m+1)/(2c)`, the tail is
  `≤ 2 C (2 c e/(m+1))^{(m+1)/2}`, super-exponentially small in `m`.
* `integral_exp_linear`: the Gaussian exponential moment of a linear form,
  `E exp(Σ_l u_l g_l) = exp(Σ_l u_l²/2)` (the mechanism behind `e^{c v²}` growth);
  `integral_exp_gaussLin`: for the correlated vector `a = Mg`, `E e^{Σ x_i a_i} = e^{xᵀCx/2}`.
* `truncation_of_power_growth`: the tail for growth `e^{c|v|^p}` (`p = 4` is what Gaussian
  tails of the maximal local time give for `E_G 𝔷(v)`).
-/

open Complex MeasureTheory ProbabilityTheory Finset
open MellinAveraging.PrimeNoise (taylorCoeff taylor_hasSum)

namespace MellinAveraging.WhiteNoiseLimit

/-- **Cauchy's estimate on the circle of radius `R`**: `|𝔷_k| ≤ A / R^k`. -/
theorem cauchy_coeff_le_R {f : ℂ → ℂ} {R R' A : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R')) (hA : ∀ v : ℂ, ‖v‖ = R → ‖f v‖ ≤ A)
    (k : ℕ) : ‖taylorCoeff f k‖ ≤ A / R ^ k := by
  have hcl : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) hR.ne']
    exact hf.mono (Metric.closedBall_subset_ball hRR')
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hcl
    (fun z hz => hA z (mem_sphere_zero_iff_norm.mp hz))
  rw [taylorCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖
      ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * A / R ^ k) := by gcongr
    _ = A / R ^ k := by field_simp

/-- **Cauchy truncation on the circle of radius `R > 1`**:
`|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ (A / R^{m+1}) · R/(R-1)`. -/
theorem cauchy_truncation_R {f : ℂ → ℂ} {R R' A : ℝ} (hR : 1 < R) (hRR' : R < R')
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R')) (hA : ∀ v : ℂ, ‖v‖ = R → ‖f v‖ ≤ A)
    (m : ℕ) :
    ‖f 1 - ∑ k ∈ Finset.range (m + 1), taylorCoeff f k‖ ≤ A / R ^ (m + 1) * (R / (R - 1)) := by
  have hR0 : 0 < R := by linarith
  have hs := taylor_hasSum hf (v := 1) (by simp; linarith)
  simp only [one_pow, mul_one] at hs
  have htail := (hasSum_nat_add_iff' (m + 1)).mpr hs
  have hr0 : (0 : ℝ) ≤ 1 / R := by positivity
  have hr1 : 1 / R < 1 := by rw [div_lt_one hR0]; exact hR
  have hg : HasSum (fun n : ℕ => A / R ^ (n + (m + 1))) (A / R ^ (m + 1) * (R / (R - 1))) := by
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (A / R ^ (m + 1))
    convert this using 1
    · funext n
      rw [pow_add, one_div, inv_pow]
      field_simp
    · congr 1
      have hR1 : R - 1 ≠ 0 := by linarith
      field_simp
  exact htail.norm_le_of_bounded hg (fun n => cauchy_coeff_le_R hR0 hRR' hf hA _)

/-- **Taylor tail of an entire family with Gaussian growth**: if `|𝔷(v)| ≤ C e^{c|v|²}` on `ℂ`
(as for a Gaussian average `E_G 𝔷(v)`), then for every `R ≥ 2`,
`|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ 2 C e^{c R²} / R^{m+1}`. -/
theorem truncation_of_gaussian_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C c : ℝ}
    (hfb : ∀ v, ‖f v‖ ≤ C * Real.exp (c * ‖v‖ ^ 2)) {R : ℝ} (hR : 2 ≤ R) (m : ℕ) :
    ‖f 1 - ∑ k ∈ Finset.range (m + 1), taylorCoeff f k‖ ≤
      2 * C * Real.exp (c * R ^ 2) / R ^ (m + 1) := by
  have hC : 0 ≤ C := by
    have h0 := hfb 0
    have : 0 < Real.exp (c * ‖(0 : ℂ)‖ ^ 2) := Real.exp_pos _
    nlinarith [norm_nonneg (f 0)]
  have hR1 : 1 < R := by linarith
  have h := cauchy_truncation_R (R' := R + 1) hR1 (by linarith) hf.differentiableOn
    (A := C * Real.exp (c * R ^ 2)) (fun v hv => by rw [← hv]; exact hfb v) m
  refine h.trans ?_
  have hRpos : 0 < R ^ (m + 1) := by positivity
  have hq : R / (R - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hA0 : 0 ≤ C * Real.exp (c * R ^ 2) / R ^ (m + 1) := by positivity
  calc C * Real.exp (c * R ^ 2) / R ^ (m + 1) * (R / (R - 1))
      ≤ C * Real.exp (c * R ^ 2) / R ^ (m + 1) * 2 := mul_le_mul_of_nonneg_left hq hA0
    _ = 2 * C * Real.exp (c * R ^ 2) / R ^ (m + 1) := by ring

/-- **Super-exponential Taylor tail**: with the optimal radius `R² = (m+1)/(2c)` (admissible when
`(m+1)/(2c) ≥ 4`), `|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ 2 C (2 c e /(m+1))^{(m+1)/2}`. -/
theorem truncation_of_gaussian_growth' {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C c : ℝ}
    (hc : 0 < c) (hfb : ∀ v, ‖f v‖ ≤ C * Real.exp (c * ‖v‖ ^ 2)) {m : ℕ}
    (hm : 4 ≤ ((m : ℝ) + 1) / (2 * c)) :
    ‖f 1 - ∑ k ∈ Finset.range (m + 1), taylorCoeff f k‖ ≤
      2 * C * (2 * c * Real.exp 1 / ((m : ℝ) + 1)) ^ (((m : ℝ) + 1) / 2) := by
  set X : ℝ := ((m : ℝ) + 1) / (2 * c) with hX
  have hX0 : 0 < X := by positivity
  set R := Real.sqrt X with hRdef
  have hR2 : R ^ 2 = X := Real.sq_sqrt hX0.le
  have hR : 2 ≤ R := by
    rw [hRdef, show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hm
  refine (truncation_of_gaussian_growth hf hfb hR m).trans (le_of_eq ?_)
  have hcR : c * R ^ 2 = ((m : ℝ) + 1) / 2 := by
    rw [hR2, hX]; field_simp
  have hRpow : R ^ (m + 1) = X ^ (((m : ℝ) + 1) / 2) := by
    rw [hRdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    congr 1
    push_cast
    ring
  rw [hcR, hRpow, show Real.exp (((m : ℝ) + 1) / 2) = Real.exp 1 ^ (((m : ℝ) + 1) / 2) by
    rw [← Real.exp_mul, one_mul]]
  rw [mul_div_assoc, ← Real.div_rpow (by positivity) hX0.le]
  congr 2
  rw [hX]
  field_simp

/-! ### Gaussian exponential moments -/

variable {Λ : Type*} [Fintype Λ]

/-- **Exponential moment of a Gaussian linear form**: `E exp(Σ_l u_l g_l) = exp(Σ_l u_l²/2)`
for a standard Gaussian vector `g`. -/
theorem integral_exp_linear (u : Λ → ℝ) :
    ∫ g, Real.exp (∑ l, u l * g l) ∂(CorrelatedDiag.stdGauss Λ) = Real.exp (∑ l, u l ^ 2 / 2) := by
  simp_rw [Real.exp_sum]
  rw [CorrelatedDiag.stdGauss,
    integral_fintype_prod_eq_prod (f := fun l (x : ℝ) => Real.exp (u l * x))]
  refine Finset.prod_congr rfl fun l _ => ?_
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (u l)
  rw [mgf] at h
  simp only [id] at h
  rw [h]
  congr 1
  push_cast
  ring

/-- **Taylor tail for growth `e^{c|v|^p}`** (e.g. `p = 4`, the growth expected for
`E_G 𝔷(v)` from Gaussian tails of the maximal local time): for every `R ≥ 2`,
`|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ 2 C e^{c R^p} / R^{m+1}`; with `R^p ≈ (m+1)/(pc)` this is
`≈ 2C (p c e/(m+1))^{(m+1)/p}`, still super-exponentially small in `m`. -/
theorem truncation_of_power_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C c : ℝ} {p : ℕ}
    (hfb : ∀ v, ‖f v‖ ≤ C * Real.exp (c * ‖v‖ ^ p)) {R : ℝ} (hR : 2 ≤ R) (m : ℕ) :
    ‖f 1 - ∑ k ∈ Finset.range (m + 1), taylorCoeff f k‖ ≤
      2 * C * Real.exp (c * R ^ p) / R ^ (m + 1) := by
  have hC : 0 ≤ C := by
    have h0 := hfb 0
    have : 0 < Real.exp (c * ‖(0 : ℂ)‖ ^ p) := Real.exp_pos _
    nlinarith [norm_nonneg (f 0)]
  have hR1 : 1 < R := by linarith
  have h := cauchy_truncation_R (R' := R + 1) hR1 (by linarith) hf.differentiableOn
    (A := C * Real.exp (c * R ^ p)) (fun v hv => by rw [← hv]; exact hfb v) m
  refine h.trans ?_
  have hq : R / (R - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hA0 : 0 ≤ C * Real.exp (c * R ^ p) / R ^ (m + 1) := by positivity
  calc C * Real.exp (c * R ^ p) / R ^ (m + 1) * (R / (R - 1))
      ≤ C * Real.exp (c * R ^ p) / R ^ (m + 1) * 2 := mul_le_mul_of_nonneg_left hq hA0
    _ = 2 * C * Real.exp (c * R ^ p) / R ^ (m + 1) := by ring

/-- **Exponential moment of a linear form in a correlated Gaussian vector**: for
`a_i = Σ_l M(i,l) g_l`, `E exp(Σ_i x_i a_i) = exp(½ Σ_{ij} x_i x_j C(i,j))`, `C = cov M`. In the
Feynman–Kac representation `x_i` is the time a path spends at site `i`, so the Gaussian average of
`e^{-v Σ_i a_i x_i}` is `e^{v² xᵀCx/2}`. -/
theorem integral_exp_gaussLin [DecidableEq Λ] {ι : Type*} [Fintype ι] (M : ι → Λ → ℝ)
    (x : ι → ℝ) :
    ∫ g, Real.exp (∑ i, x i * ∑ l, M i l * g l) ∂(CorrelatedDiag.stdGauss Λ) =
      Real.exp ((∑ i, ∑ j, x i * x j * CorrelatedDiag.cov M i j) / 2) := by
  have e : ∀ g : Λ → ℝ, ∑ i, x i * ∑ l, M i l * g l = ∑ l, (∑ i, x i * M i l) * g l := by
    intro g
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_exp_linear]
  congr 1
  unfold CorrelatedDiag.cov
  rw [← Finset.sum_div]
  congr 1
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end MellinAveraging.WhiteNoiseLimit

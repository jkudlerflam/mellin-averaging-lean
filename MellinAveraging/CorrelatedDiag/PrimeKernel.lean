import Mathlib
import MellinAveraging.PrimeNoise
import MellinAveraging.CorrelatedDiag.PathWick

/-!
# The paper's correlated diagonal and its Gaussian model

The diagonal of §4.2 is `a_i = -√2 i^{-1/6} V₀(y_i)`, `y_i = (3/2) i^{2/3}` (paper sites
`i = 1, …, L`; below `i : Fin L` is the paper's site `i + 1`), with
`V₀(y) = Σ_p α_p cos(ω_p y + θ_p)` and independent uniform phases `θ_p`.

* `aPhase`: this diagonal; `integral_aPhase_mul`: its covariance under uniform phases is
  `C(i,j) = c_i c_j κ(y_i - y_j)`, `c_i = -√2 (i+1)^{-1/6}`, `κ(z) = Σ_p (α_p²/2) cos(ω_p z)`
  (`kappa_eq`: `κ(z) = (Ω/π) Σ_p (log p/p) cos(ω_p z)`).
* `primeM`: the **Gaussian model** with the same covariance,
  `V_G(y) = Σ_p (α_p/√2)(ξ_p cos ω_p y + η_p sin ω_p y)` with independent standard Gaussians
  `ξ_p, η_p`; `cov_primeM`: `cov primeM = C`.
* `paper_gaussian_sub_edgeMoment`: the exact path–Wick difference between the edge moment with
  the Gaussian-model diagonal and the i.i.d. `N(0,2)` edge moment.
* Size of the kernel: `cov_primeM_self` (`C(i,i) = 2 (i+1)^{-1/3} κ(0)`), `abs_kappa_le`,
  `abs_cov_primeM_le` (`|C(i,j)| ≤ 2 ((i+1)(j+1))^{-1/6} κ(0)`).
-/

open Finset Matrix MeasureTheory ProbabilityTheory Real
open MellinAveraging.SAO MellinAveraging.PrimeNoise

namespace MellinAveraging.CorrelatedDiag

noncomputable section

/-- The rank coordinate `y = (3/2) (i+1)^{2/3}` of the (0-based) site `i`. -/
def ySite (i : ℕ) : ℝ := 3 / 2 * ((i : ℝ) + 1) ^ ((2 : ℝ) / 3)

/-- The prefactor `-√2 (i+1)^{-1/6}`. -/
def cSite (i : ℕ) : ℝ := -√2 * ((i : ℝ) + 1) ^ (-(1 : ℝ) / 6)

lemma cSite_mul (i j : ℕ) :
    cSite i * cSite j = 2 * (((i : ℝ) + 1) * ((j : ℝ) + 1)) ^ (-(1 : ℝ) / 6) := by
  unfold cSite
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  linear_combination (((i : ℝ) + 1) ^ (-(1 : ℝ) / 6) * ((j : ℝ) + 1) ^ (-(1 : ℝ) / 6)) * this

lemma cSite_sq (i : ℕ) : cSite i ^ 2 = 2 * ((i : ℝ) + 1) ^ (-(1 : ℝ) / 3) := by
  rw [sq, cSite_mul, show ((i : ℝ) + 1) * ((i : ℝ) + 1) = ((i : ℝ) + 1) ^ (2 : ℝ) by
    rw [Real.rpow_two]; ring, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The two-point function `κ(z) = Σ_p (α_p²/2) cos(ω_p z)` of the prime noise. -/
def kappa (Ω Q : ℝ) (S : Finset ℕ) (z : ℝ) : ℝ :=
  ∑ p : S, amp Ω p ^ 2 / 2 * cos (omega Ω Q p * z)

/-- `κ(z) = (Ω/π) Σ_p (log p / p) cos(ω_p z)` (`prime_noise_covariance`). -/
lemma kappa_eq {Ω : ℝ} (hΩ : 0 ≤ Ω) (Q : ℝ) (S : Finset ℕ) (z : ℝ) :
    kappa Ω Q S z = Ω / π * ∑ p ∈ S, Real.log p / p * cos (omega Ω Q p * z) := by
  rw [kappa, Finset.mul_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [amp, Real.sq_sqrt (by have := Real.log_natCast_nonneg (p : ℕ); positivity)]
  ring

lemma kappa_zero_nonneg (Ω Q : ℝ) (S : Finset ℕ) : 0 ≤ kappa Ω Q S 0 := by
  unfold kappa
  exact Finset.sum_nonneg fun p _ => by simp only [mul_zero, Real.cos_zero, mul_one]; positivity

lemma abs_kappa_le (Ω Q : ℝ) (S : Finset ℕ) (z : ℝ) : |kappa Ω Q S z| ≤ kappa Ω Q S 0 := by
  unfold kappa
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ amp Ω p ^ 2 / 2)]
  simp only [mul_zero, Real.cos_zero, mul_one]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- **The paper's diagonal with uniform phases**: `a_i(θ) = -√2 (i+1)^{-1/6} V₀(y_i)`,
`V₀(y) = Σ_p α_p cos(ω_p y + θ_p)`. -/
def aPhase (Ω Q : ℝ) (S : Finset ℕ) {L : ℕ} (θ : S → ℝ) (i : Fin L) : ℝ :=
  cSite i * ∑ p : S, amp Ω p * cos (omega Ω Q p * ySite i + θ p)

/-- **The Gaussian model** `a_i = Σ_l M(i,l) g_l`, `l = (p, cos/sin)`:
`a_i = c_i Σ_p (α_p/√2)(ξ_p cos(ω_p y_i) + η_p sin(ω_p y_i))`. -/
def primeM (Ω Q : ℝ) (S : Finset ℕ) {L : ℕ} (i : Fin L) (l : S × Bool) : ℝ :=
  cSite i * (amp Ω l.1 / √2) *
    (if l.2 then sin (omega Ω Q l.1 * ySite i) else cos (omega Ω Q l.1 * ySite i))

/-- **The covariance of the Gaussian model**: `C(i,j) = c_i c_j κ(y_i - y_j)`. -/
theorem cov_primeM (Ω Q : ℝ) (S : Finset ℕ) {L : ℕ} (i j : Fin L) :
    cov (primeM Ω Q S (L := L)) i j = cSite i * cSite j * kappa Ω Q S (ySite i - ySite j) := by
  unfold cov primeM kappa
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have h2 : (amp Ω p / √2) * (amp Ω p / √2) = amp Ω p ^ 2 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq]
  rw [mul_sub, Real.cos_sub]
  linear_combination (cSite i * cSite j *
    (sin (omega Ω Q p * ySite i) * sin (omega Ω Q p * ySite j) +
      cos (omega Ω Q p * ySite i) * cos (omega Ω Q p * ySite j))) * h2

/-- The variance per site: `C(i,i) = 2 (i+1)^{-1/3} κ(0)`. -/
theorem cov_primeM_self (Ω Q : ℝ) (S : Finset ℕ) {L : ℕ} (i : Fin L) :
    cov (primeM Ω Q S (L := L)) i i = 2 * ((i : ℝ) + 1) ^ (-(1 : ℝ) / 3) * kappa Ω Q S 0 := by
  rw [cov_primeM, sub_self, ← sq, cSite_sq]

/-- `|C(i,j)| ≤ 2 ((i+1)(j+1))^{-1/6} κ(0)`: the covariance does not decay in absolute value
below the scale of `κ`. -/
theorem abs_cov_primeM_le (Ω Q : ℝ) (S : Finset ℕ) {L : ℕ} (i j : Fin L) :
    |cov (primeM Ω Q S (L := L)) i j| ≤
      2 * (((i : ℝ) + 1) * ((j : ℝ) + 1)) ^ (-(1 : ℝ) / 6) * kappa Ω Q S 0 := by
  rw [cov_primeM, cSite_mul, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_kappa_le _ _ _ _) (by positivity)

/-- **Uniform phases and the Gaussian model have the same covariance**:
`E_θ[a_i(θ) a_j(θ)] = C(i,j)`. -/
theorem integral_aPhase_mul (Ω Q : ℝ) (S : Finset ℕ) {L : ℕ} (i j : Fin L) :
    ∫ θ, aPhase Ω Q S θ i * aPhase Ω Q S θ j ∂(Measure.pi fun _ : S => phaseMeasure) =
      cov (primeM Ω Q S (L := L)) i j := by
  classical
  have h := covariance_uniform_phases (fun p : S => amp Ω p) (fun p : S => omega Ω Q p)
    (ySite i) (ySite j - ySite i)
  rw [show ySite i + (ySite j - ySite i) = ySite j by ring] at h
  have e : ∀ θ : S → ℝ, aPhase Ω Q S θ i * aPhase Ω Q S θ j = cSite i * cSite j *
      ((∑ p : S, amp Ω p * cos (omega Ω Q p * ySite i + θ p)) *
        ∑ p : S, amp Ω p * cos (omega Ω Q p * ySite j + θ p)) := fun θ => by
    unfold aPhase; ring
  simp_rw [e]
  rw [integral_const_mul, h, cov_primeM, kappa, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show omega Ω Q p * (ySite j - ySite i) = -(omega Ω Q p * (ySite i - ySite j)) by ring,
    Real.cos_neg]
  ring

/-- **The paper's Gaussian-model edge moment against the i.i.d. one**: exactly
`(2√L)^{-k} Σ_p hopWt(p) (W_C(p) - W_{2δ}(p))`, `C(i,j) = c_i c_j κ(y_i - y_j)`. -/
theorem paper_gaussian_sub_edgeMoment (Ω Q : ℝ) (S : Finset ℕ) (L k : ℕ) :
    ((2 * √(L : ℝ)) ^ k)⁻¹ *
        ∫ g, trace ((tridiag (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l) paperHop) ^ k)
          ∂(stdGauss (S × Bool))
      - edgeMoment 2 L k =
      ((2 * √(L : ℝ)) ^ k)⁻¹ * ∑ p ∈ closedMotzkin L k, hopWt paperHop p *
        (wickRec (fun i j : Fin L => cSite i * cSite j * kappa Ω Q S (ySite i - ySite j))
            (nFlat p) (flatSites p) - wickRec iidCov (nFlat p) (flatSites p)) := by
  have hC : cov (primeM Ω Q S (L := L)) =
      fun i j : Fin L => cSite i * cSite j * kappa Ω Q S (ySite i - ySite j) :=
    funext fun i => funext fun j => cov_primeM Ω Q S i j
  rw [correlated_sub_edgeMoment, hC]

end

end MellinAveraging.CorrelatedDiag

import Mathlib
import MellinAveraging.I5Compare.BondMoments
import MellinAveraging.I5Compare.ThermalCompare
import MellinAveraging.SAO.GaussianMoments

/-!
# The concrete laws of the lattice-white model (input I5′)

* `mom_gaussianReal_even`: `E (μ + √σ r)^{2m} = G(μ,σ;m)` (`gaussEvenMom`).
* `hasExpMoments_gaussianReal`, `mom_gaussianReal_nonneg_zero`: exponential moments, and the
  centred Gaussian has nonnegative moments (odd ones vanish).
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

lemma sum_range_two_mul_succ_of_odd_zero (f : ℕ → ℝ) (hf : ∀ k, f (2 * k + 1) = 0) (m : ℕ) :
    ∑ n ∈ range (2 * m + 1), f n = ∑ k ∈ range (m + 1), f (2 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, hf m, Finset.sum_range_succ (fun k => f (2 * k)) (m + 1)]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    ring

/-- **Even moments of a Gaussian bond**: `E (μ + √v r)^{2m} = G(μ, v; m)`. -/
theorem mom_gaussianReal_even (μ : ℝ) (v : ℝ≥0) (m : ℕ) :
    mom (gaussianReal μ v) (2 * m) = gaussEvenMom μ v m := by
  unfold mom gaussEvenMom
  have hmap : gaussianReal μ v = (gaussianReal 0 v).map (μ + ·) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [add_comm μ, add_pow]
  rw [integral_finsetSum _ fun n _ =>
    ((integrable_pow_gaussianReal v n).mul_const _).mul_const _]
  simp_rw [integral_mul_const]
  rw [sum_range_two_mul_succ_of_odd_zero (fun n => (∫ x, x ^ n ∂(gaussianReal 0 v)) *
    μ ^ (2 * m - n) * ((2 * m).choose n : ℝ)) (fun k => by
      rw [integral_pow_odd_gaussianReal]; ring)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [integral_pow_even_gaussianReal, show 2 * m - 2 * k = 2 * (m - k) by omega]
  ring

lemma integrable_exp_abs_gaussianReal (μ : ℝ) (v : ℝ≥0) (s : ℝ) :
    Integrable (fun y => Real.exp (s * |y|)) (gaussianReal μ v) := by
  refine ((integrable_exp_mul_gaussianReal s).add (integrable_exp_mul_gaussianReal (-s))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-s * y)]
  · rw [abs_of_nonpos h, show s * -y = -s * y by ring]; linarith [Real.exp_pos (s * y)]

lemma hasExpMoments_gaussianReal (μ : ℝ) (v : ℝ≥0) : HasExpMoments (gaussianReal μ v) :=
  fun s _ => integrable_exp_abs_gaussianReal μ v s

lemma mom_gaussianReal_zero_nonneg (v : ℝ≥0) (r : ℕ) : 0 ≤ mom (gaussianReal 0 v) r := by
  unfold mom
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, integral_pow_even_gaussianReal]; positivity
  · rw [integral_pow_odd_gaussianReal]

end MellinAveraging.I5Compare

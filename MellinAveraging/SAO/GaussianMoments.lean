import Mathlib

/-!
# Moments of a centred real Gaussian

For `X ~ N(0, v)`: `E[X^{2j}] = v^j (2j-1)!!` and `E[X^{2j+1}] = 0`.

Proof: the moments are the Taylor coefficients of the moment generating function
`h(t) = exp(v t²/2)` (`ProbabilityTheory.iteratedDeriv_mgf_zero`), and `h' = v t h` gives the
recursion `h^{(n+2)} = v t h^{(n+1)} + (n+1) v h^{(n)}`, hence `m_{n+2} = (n+1) v m_n`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat ContDiff

namespace MellinAveraging.SAO

noncomputable section

/-- The Gaussian moment generating function `t ↦ exp(v t²/2)`. -/
def gaussMGF (v : ℝ) (t : ℝ) : ℝ := Real.exp (v * t ^ 2 / 2)

lemma contDiff_gaussMGF (v : ℝ) : ContDiff ℝ ∞ (gaussMGF v) := by
  unfold gaussMGF; fun_prop

lemma differentiable_iteratedDeriv_gaussMGF (v : ℝ) (m : ℕ) :
    Differentiable ℝ (iteratedDeriv m (gaussMGF v)) :=
  (contDiff_gaussMGF v).differentiable_iteratedDeriv m (by exact_mod_cast ENat.natCast_lt_top m)

lemma hasDerivAt_iteratedDeriv_gaussMGF (v : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv m (gaussMGF v)) (iteratedDeriv (m + 1) (gaussMGF v) t) t := by
  rw [iteratedDeriv_succ]
  exact ((differentiable_iteratedDeriv_gaussMGF v m) t).hasDerivAt

lemma deriv_gaussMGF (v : ℝ) : deriv (gaussMGF v) = fun t => v * t * gaussMGF v t := by
  funext t
  have h : HasDerivAt (fun t : ℝ => v * t ^ 2 / 2) (v * t) t := by
    have := ((hasDerivAt_pow 2 t).const_mul v).div_const 2
    convert this using 1; push_cast; ring
  show deriv (fun t => Real.exp (v * t ^ 2 / 2)) t = _
  rw [h.exp.deriv]
  unfold gaussMGF
  ring

/-- `h^{(n+2)}(t) = v t h^{(n+1)}(t) + (n+1) v h^{(n)}(t)` for `h(t) = exp(v t²/2)`. -/
lemma iteratedDeriv_gaussMGF_rec (v : ℝ) (n : ℕ) :
    iteratedDeriv (n + 2) (gaussMGF v) = fun t =>
      v * t * iteratedDeriv (n + 1) (gaussMGF v) t + (n + 1) * v * iteratedDeriv n (gaussMGF v) t := by
  induction n with
  | zero =>
    funext t
    conv_lhs => rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_gaussMGF]
    have hh : HasDerivAt (gaussMGF v) (v * t * gaussMGF v t) t := by
      have := hasDerivAt_iteratedDeriv_gaussMGF v 0 t
      rwa [iteratedDeriv_zero, iteratedDeriv_one, deriv_gaussMGF] at this
    have : HasDerivAt (fun y => v * y * gaussMGF v y)
        (v * 1 * gaussMGF v t + v * t * (v * t * gaussMGF v t)) t :=
      ((hasDerivAt_id' t).const_mul v).mul hh
    rw [this.deriv, iteratedDeriv_one, deriv_gaussMGF, iteratedDeriv_zero]
    push_cast; ring
  | succ n ih =>
    funext t
    conv_lhs => rw [iteratedDeriv_succ, ih]
    have h1 := hasDerivAt_iteratedDeriv_gaussMGF v (n + 1) t
    have h0 := hasDerivAt_iteratedDeriv_gaussMGF v n t
    have : HasDerivAt (fun y => v * y * iteratedDeriv (n + 1) (gaussMGF v) y +
        (n + 1) * v * iteratedDeriv n (gaussMGF v) y)
        (v * 1 * iteratedDeriv (n + 1) (gaussMGF v) t +
          v * t * iteratedDeriv (n + 1 + 1) (gaussMGF v) t +
          (n + 1) * v * iteratedDeriv (n + 1) (gaussMGF v) t) t :=
      (((hasDerivAt_id' t).const_mul v).mul h1).add (h0.const_mul ((n + 1 : ℝ) * v))
    rw [this.deriv]
    push_cast; ring

/-- The Taylor coefficients `m_n = h^{(n)}(0)` satisfy `m_{n+2} = (n+1) v m_n`. -/
lemma gaussMGF_coeff_rec (v : ℝ) (n : ℕ) :
    iteratedDeriv (n + 2) (gaussMGF v) 0 = (n + 1) * v * iteratedDeriv n (gaussMGF v) 0 := by
  rw [iteratedDeriv_gaussMGF_rec]
  ring

lemma gaussMGF_coeff_even (v : ℝ) (j : ℕ) :
    iteratedDeriv (2 * j) (gaussMGF v) 0 = v ^ j * ((2 * j - 1)‼ : ℕ) := by
  induction j with
  | zero => simp [gaussMGF]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, gaussMGF_coeff_rec, ih]
    rcases j with _ | j
    · simp
    · rw [show 2 * (j + 1) + 2 - 1 = (2 * j + 1) + 2 by omega,
        show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Nat.doubleFactorial_add_two]
      push_cast; ring

lemma gaussMGF_coeff_odd (v : ℝ) (j : ℕ) : iteratedDeriv (2 * j + 1) (gaussMGF v) 0 = 0 := by
  induction j with
  | zero => simp [deriv_gaussMGF]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, gaussMGF_coeff_rec, ih, mul_zero]

/-- Moments of `N(0, v)` as Taylor coefficients of `exp(v t²/2)`. -/
lemma integral_pow_gaussianReal_eq (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ n ∂(gaussianReal 0 v) = iteratedDeriv n (gaussMGF v) 0 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    simp [integrableExpSet_id_gaussianReal]
  have := iteratedDeriv_mgf_zero h0 n
  rw [mgf_id_gaussianReal] at this
  have e : (fun t : ℝ => Real.exp (0 * t + (v : ℝ) * t ^ 2 / 2)) = gaussMGF v := by
    funext t; simp [gaussMGF]
  rw [e] at this
  rw [this]
  rfl

/-- **Even Gaussian moments**: `E[X^{2j}] = v^j (2j-1)!!` for `X ~ N(0, v)`. -/
theorem integral_pow_even_gaussianReal (v : ℝ≥0) (j : ℕ) :
    ∫ x, x ^ (2 * j) ∂(gaussianReal 0 v) = (v : ℝ) ^ j * ((2 * j - 1)‼ : ℕ) := by
  rw [integral_pow_gaussianReal_eq, gaussMGF_coeff_even]

/-- **Odd Gaussian moments vanish**: `E[X^{2j+1}] = 0` for `X ~ N(0, v)`. -/
theorem integral_pow_odd_gaussianReal (v : ℝ≥0) (j : ℕ) :
    ∫ x, x ^ (2 * j + 1) ∂(gaussianReal 0 v) = 0 := by
  rw [integral_pow_gaussianReal_eq, gaussMGF_coeff_odd]

/-- All moments of `N(0, v)` are finite. -/
theorem integrable_pow_gaussianReal (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    simp [integrableExpSet_id_gaussianReal]
  exact integrable_pow_of_mem_interior_integrableExpSet h0 n

end

end MellinAveraging.SAO

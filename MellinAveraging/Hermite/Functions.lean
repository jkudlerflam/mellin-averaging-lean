import Mathlib

/-!
# Orthonormal Hermite functions

Convention (physicists').  Mathlib's `Polynomial.hermite n` is the *probabilists'* Hermite
polynomial `He_n` (monic, `He_{n+1} = x He_n - He_n'`).  The physicists' polynomial is
`H_n(x) = 2^{n/2} He_n(√2 x)`, so the standard orthonormal Hermite functions

  `ψ_n(x) = (2^n n! √π)^{-1/2} H_n(x) e^{-x²/2}`

are, in terms of Mathlib's polynomial,

  `ψ_n(x) = (√π · n!)^{-1/2} He_n(√2 x) e^{-x²/2}`.

This is `hermiteFun n x`.  These functions are orthonormal in `L²(ℝ, dx)`, satisfy the
three-term recurrence `x ψ_n = √((n+1)/2) ψ_{n+1} + √(n/2) ψ_{n-1}`, the ladder relation
`ψ_n' = √(n/2) ψ_{n-1} - √((n+1)/2) ψ_{n+1}`, and the oscillator equation
`ψ_n'' = (x² - 2n - 1) ψ_n`.

(The GUE-normalised functions of the paper, `He_j(X) e^{-X²/4} / ((2π)^{1/4} √(j!))`, are
`2^{-1/4} ψ_j(X/√2)`; see `MellinAveraging/Hermite/Conventions.lean`.)

Natural-number subtraction: `ψ (n - 1)` at `n = 0` is `ψ 0`, but it always comes multiplied
by `√n = 0`, so all formulas below hold for every `n : ℕ`.
-/

open Polynomial Real MeasureTheory

noncomputable section

namespace MellinAveraging.Hermite

/-! ## Probabilists' Hermite polynomials: derivative and recurrence -/

/-- `He_{n+1}' = (n+1) He_n` (Appell property). -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = C ((n : ℤ) + 1) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_C_mul, hermite_succ n]
    push_cast
    simp only [C_add, C_1, map_natCast]
    ring

/-- Three-term recurrence `He_{n+2} = X He_{n+1} - (n+1) He_n`. -/
theorem hermite_succ_succ (n : ℕ) :
    hermite (n + 2) = X * hermite (n + 1) - C ((n : ℤ) + 1) * hermite n := by
  rw [hermite_succ (n + 1), derivative_hermite_succ]

/-- Real evaluation of the probabilists' Hermite polynomial `He_n`. -/
def He (n : ℕ) (y : ℝ) : ℝ := aeval y (hermite n)

@[simp] theorem He_zero (y : ℝ) : He 0 y = 1 := by simp [He]

@[simp] theorem He_one (y : ℝ) : He 1 y = y := by simp [He]

theorem He_succ_succ (n : ℕ) (y : ℝ) :
    He (n + 2) y = y * He (n + 1) y - ((n : ℝ) + 1) * He n y := by
  simp only [He, hermite_succ_succ, map_sub, map_mul, aeval_X, aeval_C]
  simp

theorem hasDerivAt_He_succ (n : ℕ) (y : ℝ) :
    HasDerivAt (He (n + 1)) (((n : ℝ) + 1) * He n y) y := by
  have h := Polynomial.hasDerivAt_aeval (𝕜 := ℝ) (hermite (n + 1)) y
  rw [derivative_hermite_succ, map_mul, aeval_C] at h
  have e : (algebraMap ℤ ℝ) ((n : ℤ) + 1) = (n : ℝ) + 1 := by simp
  rw [e] at h
  exact h

theorem hasDerivAt_He_zero (y : ℝ) : HasDerivAt (He 0) 0 y := by
  have : He 0 = fun _ => 1 := funext He_zero
  rw [this]; exact hasDerivAt_const _ _

/-! ## Normalisation constants -/

/-- `c_n = (√π · n!)^{-1/2}`. -/
def hfConst (n : ℕ) : ℝ := (√(√π * (n.factorial : ℝ)))⁻¹

theorem hfConst_pos (n : ℕ) : 0 < hfConst n := by
  unfold hfConst
  have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  positivity

/-- `c_{n+1} √(n+1) = c_n`. -/
theorem hfConst_succ_mul_sqrt (n : ℕ) : hfConst (n + 1) * √((n : ℝ) + 1) = hfConst n := by
  unfold hfConst
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    show √π * (((n : ℝ) + 1) * n.factorial) = (√π * n.factorial) * ((n : ℝ) + 1) by ring,
    Real.sqrt_mul (by positivity), mul_inv]
  field_simp

theorem hfConst_zero_sq : hfConst 0 ^ 2 = (√π)⁻¹ := by
  unfold hfConst
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [inv_pow, Nat.factorial_zero, Nat.cast_one, mul_one, Real.sq_sqrt hpi.le]

/-! ## Hermite functions -/

/-- The orthonormal Hermite function `ψ_n(x) = (√π n!)^{-1/2} He_n(√2 x) e^{-x²/2}`
(equivalently `(2^n n! √π)^{-1/2} H_n(x) e^{-x²/2}` with physicists' `H_n`). -/
def hermiteFun (n : ℕ) (x : ℝ) : ℝ := hfConst n * He n (√2 * x) * Real.exp (-(x ^ 2) / 2)

/-- The derivative of `ψ_n`, in lowering form: `ψ_n' = √2 √n ψ_{n-1} - x ψ_n`. -/
def hermiteFunDeriv (n : ℕ) (x : ℝ) : ℝ :=
  √2 * √(n : ℝ) * hermiteFun (n - 1) x - x * hermiteFun n x

theorem hasDerivAt_gauss (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
  have h : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert this using 1; ring
  exact h.exp

/-- Three-term recurrence, `√2 x ψ_n = √(n+1) ψ_{n+1} + √n ψ_{n-1}`. -/
theorem sqrt2_mul_hermiteFun (n : ℕ) (x : ℝ) :
    √2 * x * hermiteFun n x =
      √((n : ℝ) + 1) * hermiteFun (n + 1) x + √(n : ℝ) * hermiteFun (n - 1) x := by
  cases n with
  | zero =>
    have h := hfConst_succ_mul_sqrt 0
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one] at h
    simp [hermiteFun, h]
    ring
  | succ n =>
    have h1 := hfConst_succ_mul_sqrt (n + 1)
    have h0 := hfConst_succ_mul_sqrt n
    have hs : √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    simp only [hermiteFun, Nat.add_sub_cancel, He_succ_succ]
    push_cast at h1 ⊢
    linear_combination
      (-((√2 * x) * He (n + 1) (√2 * x) - ((n : ℝ) + 1) * He n (√2 * x)) *
          Real.exp (-x ^ 2 / 2)) * h1
        + (√((n : ℝ) + 1) * He n (√2 * x) * Real.exp (-x ^ 2 / 2)) * h0
        - (hfConst (n + 1) * He n (√2 * x) * Real.exp (-x ^ 2 / 2)) * hs

theorem hasDerivAt_hermiteFun (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFun n) (hermiteFunDeriv n x) x := by
  have hg := hasDerivAt_gauss x
  have hlin : HasDerivAt (fun x : ℝ => √2 * x) √2 x := by
    simpa using (hasDerivAt_id x).const_mul √2
  cases n with
  | zero =>
    have hfun : hermiteFun 0 = fun x => hfConst 0 * Real.exp (-(x ^ 2) / 2) := by
      funext y; simp [hermiteFun]
    have hd : hermiteFunDeriv 0 x = hfConst 0 * (Real.exp (-(x ^ 2) / 2) * (-x)) := by
      simp only [hermiteFunDeriv, hfun]; simp; ring
    rw [hfun, hd]
    exact hg.const_mul (hfConst 0)
  | succ n =>
    have hH : HasDerivAt (fun x : ℝ => He (n + 1) (√2 * x))
        (((n : ℝ) + 1) * He n (√2 * x) * √2) x :=
      (hasDerivAt_He_succ n (√2 * x)).comp x hlin
    have := (hH.const_mul (hfConst (n + 1))).mul hg
    have h0 := hfConst_succ_mul_sqrt n
    have hs : √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    refine HasDerivAt.congr_deriv (f := hermiteFun (n + 1)) this ?_
    simp only [hermiteFunDeriv, hermiteFun, Nat.add_sub_cancel]
    push_cast
    linear_combination (√2 * He n (√2 * x) * Real.exp (-x ^ 2 / 2) * √((n : ℝ) + 1)) * h0
      - (√2 * He n (√2 * x) * Real.exp (-x ^ 2 / 2) * hfConst (n + 1)) * hs

theorem deriv_hermiteFun (n : ℕ) : deriv (hermiteFun n) = hermiteFunDeriv n :=
  funext fun x => (hasDerivAt_hermiteFun n x).deriv

theorem differentiable_hermiteFun (n : ℕ) : Differentiable ℝ (hermiteFun n) :=
  fun x => (hasDerivAt_hermiteFun n x).differentiableAt

theorem continuous_hermiteFun (n : ℕ) : Continuous (hermiteFun n) :=
  (differentiable_hermiteFun n).continuous

/-- Raising form of the derivative: `ψ_n' = x ψ_n - √2 √(n+1) ψ_{n+1}`. -/
theorem hermiteFunDeriv_eq_raise (n : ℕ) (x : ℝ) :
    hermiteFunDeriv n x = x * hermiteFun n x - √2 * √((n : ℝ) + 1) * hermiteFun (n + 1) x := by
  have h := sqrt2_mul_hermiteFun n x
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [hermiteFunDeriv]
  linear_combination (-√2) * h + (x * hermiteFun n x) * h2

theorem sqrt_div_two (a : ℝ) : √(a / 2) = √a * √2 / 2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.sqrt_div' a (by norm_num : (0 : ℝ) ≤ 2), div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-√a) * h2

/-- **Three-term recurrence**: `x ψ_n = √((n+1)/2) ψ_{n+1} + √(n/2) ψ_{n-1}`. -/
theorem hermiteFun_three_term (n : ℕ) (x : ℝ) :
    x * hermiteFun n x =
      √(((n : ℝ) + 1) / 2) * hermiteFun (n + 1) x + √((n : ℝ) / 2) * hermiteFun (n - 1) x := by
  have h := sqrt2_mul_hermiteFun n x
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [sqrt_div_two, sqrt_div_two]
  linear_combination (√2 / 2) * h - (x * hermiteFun n x / 2) * h2

/-- **Ladder relation**: `ψ_n' = √(n/2) ψ_{n-1} - √((n+1)/2) ψ_{n+1}`. -/
theorem hasDerivAt_hermiteFun_ladder (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFun n)
      (√((n : ℝ) / 2) * hermiteFun (n - 1) x - √(((n : ℝ) + 1) / 2) * hermiteFun (n + 1) x)
      x := by
  convert hasDerivAt_hermiteFun n x using 1
  have h := sqrt2_mul_hermiteFun n x
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [sqrt_div_two, sqrt_div_two, hermiteFunDeriv]
  linear_combination (√2 / 2) * h - (x * hermiteFun n x / 2) * h2

/-- The derivative of `ψ_n'`: `ψ_n'' = (x² - 2n - 1) ψ_n`. -/
theorem hasDerivAt_hermiteFunDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFunDeriv n) ((x ^ 2 - 2 * n - 1) * hermiteFun n x) x := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  show HasDerivAt (fun y => √2 * √(n : ℝ) * hermiteFun (n - 1) y - y * hermiteFun n y) _ x
  have := ((hasDerivAt_hermiteFun (n - 1) x).const_mul (√2 * √(n : ℝ))).sub
    ((hasDerivAt_id x).mul (hasDerivAt_hermiteFun n x))
  refine this.congr_deriv ?_
  simp only [id, one_mul]
  cases n with
  | zero =>
    simp only [hermiteFunDeriv, Nat.cast_zero, Real.sqrt_zero]
    ring
  | succ n =>
    have hr := hermiteFunDeriv_eq_raise n x
    have hs : √((n : ℝ) + 1) * √((n : ℝ) + 1) = (n : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    simp only [Nat.add_sub_cancel] at hr ⊢
    rw [hr, hermiteFunDeriv]
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination (-(√((n : ℝ) + 1) * √((n : ℝ) + 1)) * hermiteFun (n + 1) x) * h2
      - (2 * hermiteFun (n + 1) x) * hs

/-- **Oscillator equation**: `ψ_n'' = (x² - 2n - 1) ψ_n`. -/
theorem deriv_deriv_hermiteFun (n : ℕ) (x : ℝ) :
    deriv (deriv (hermiteFun n)) x = (x ^ 2 - 2 * n - 1) * hermiteFun n x := by
  rw [deriv_hermiteFun]; exact (hasDerivAt_hermiteFunDeriv n x).deriv

/-! ## Integrability and orthonormality -/

/-- `p(x) e^{-x²}` is integrable for every real polynomial `p`. -/
theorem integrable_eval_mul_exp_neg_sq (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-(x ^ 2))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [add_mul]
  | monomial n a =>
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (n : ℝ))
      (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    have h' : Integrable (fun x : ℝ => x ^ n * Real.exp (-(x ^ 2))) := by
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      simp [Real.rpow_natCast]
    simpa [mul_assoc] using h'.const_mul a

theorem He_eq_eval (n : ℕ) (y : ℝ) :
    He n y = ((hermite n).map (Int.castRingHom ℝ)).eval y := by
  simp [He, aeval_def, eval_map]

/-- `x^k ψ_m(x) ψ_n(x)` is integrable. -/
theorem integrable_pow_mul_hermiteFun_mul (k m n : ℕ) :
    Integrable (fun x : ℝ => x ^ k * hermiteFun m x * hermiteFun n x) := by
  set P : ℝ[X] := X ^ k * ((hermite m).map (Int.castRingHom ℝ)).comp (C √2 * X) *
    ((hermite n).map (Int.castRingHom ℝ)).comp (C √2 * X)
  have h := (integrable_eval_mul_exp_neg_sq P).const_mul (hfConst m * hfConst n)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [P, hermiteFun, eval_mul, eval_pow, eval_X, eval_comp, eval_C, ← He_eq_eval]
  have he : Real.exp (-(x ^ 2)) = Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]; ring

theorem integrable_hermiteFun_mul (m n : ℕ) :
    Integrable (fun x : ℝ => hermiteFun m x * hermiteFun n x) := by
  simpa using integrable_pow_mul_hermiteFun_mul 0 m n

theorem integrable_id_mul_hermiteFun_mul (m n : ℕ) :
    Integrable (fun x : ℝ => x * hermiteFun m x * hermiteFun n x) := by
  simpa using integrable_pow_mul_hermiteFun_mul 1 m n

theorem integrable_hermiteFun_mul_deriv (m n : ℕ) :
    Integrable (fun x : ℝ => hermiteFun m x * hermiteFunDeriv n x) := by
  have := ((integrable_hermiteFun_mul m (n - 1)).const_mul (√2 * √(n : ℝ))).sub
    (integrable_id_mul_hermiteFun_mul m n)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [hermiteFunDeriv, Pi.sub_apply]; ring

theorem integrable_deriv_mul_hermiteFun (m n : ℕ) :
    Integrable (fun x : ℝ => hermiteFunDeriv m x * hermiteFun n x) := by
  have := ((integrable_hermiteFun_mul (m - 1) n).const_mul (√2 * √(m : ℝ))).sub
    (integrable_id_mul_hermiteFun_mul m n)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [hermiteFunDeriv, Pi.sub_apply]; ring

/-- Integration by parts: `∫ ψ_m ψ_n' = -∫ ψ_m' ψ_n`. -/
theorem integral_hermiteFun_mul_deriv (m n : ℕ) :
    ∫ x, hermiteFun m x * hermiteFunDeriv n x = -∫ x, hermiteFunDeriv m x * hermiteFun n x :=
  integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hasDerivAt_hermiteFun m x)
    (fun x _ => hasDerivAt_hermiteFun n x) (integrable_hermiteFun_mul_deriv m n)
    (integrable_deriv_mul_hermiteFun m n) (integrable_hermiteFun_mul m n)

/-- Ladder adjointness: `√(n+1) ⟨ψ_m, ψ_{n+1}⟩ = √m ⟨ψ_{m-1}, ψ_n⟩`. -/
theorem sqrt_mul_integral_succ (m n : ℕ) :
    √((n : ℝ) + 1) * ∫ x, hermiteFun m x * hermiteFun (n + 1) x =
      √(m : ℝ) * ∫ x, hermiteFun (m - 1) x * hermiteFun n x := by
  have e1 : (fun x => hermiteFun m x * hermiteFunDeriv n x) = fun x =>
      x * hermiteFun m x * hermiteFun n x -
        (√2 * √((n : ℝ) + 1)) * (hermiteFun m x * hermiteFun (n + 1) x) := by
    funext x; rw [hermiteFunDeriv_eq_raise]; ring
  have e2 : (fun x => hermiteFunDeriv m x * hermiteFun n x) = fun x =>
      (√2 * √(m : ℝ)) * (hermiteFun (m - 1) x * hermiteFun n x) -
        x * hermiteFun m x * hermiteFun n x := by
    funext x; simp only [hermiteFunDeriv]; ring
  have h := integral_hermiteFun_mul_deriv m n
  rw [e1, e2, integral_sub (integrable_id_mul_hermiteFun_mul m n)
      ((integrable_hermiteFun_mul m (n + 1)).const_mul _),
    integral_sub ((integrable_hermiteFun_mul (m - 1) n).const_mul _)
      (integrable_id_mul_hermiteFun_mul m n),
    integral_const_mul, integral_const_mul] at h
  have hs2 : √2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hs2
  linear_combination (-1 : ℝ) * h

theorem integral_hermiteFun_zero_mul_self : ∫ x, hermiteFun 0 x * hermiteFun 0 x = 1 := by
  have e : (fun x => hermiteFun 0 x * hermiteFun 0 x) =
      fun x => hfConst 0 ^ 2 * Real.exp (-1 * x ^ 2) := by
    funext x
    simp only [hermiteFun, He_zero, mul_one]
    rw [show hfConst 0 * Real.exp (-x ^ 2 / 2) * (hfConst 0 * Real.exp (-x ^ 2 / 2)) =
      hfConst 0 ^ 2 * (Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) by ring, ← Real.exp_add]
    congr 2; ring
  rw [e, integral_const_mul, integral_gaussian, div_one, hfConst_zero_sq]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne'

theorem integral_hermiteFun_zero_mul_succ (n : ℕ) :
    ∫ x, hermiteFun 0 x * hermiteFun (n + 1) x = 0 := by
  have h := sqrt_mul_integral_succ 0 n
  simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at h
  have hp : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  exact (mul_eq_zero.1 h).resolve_left hp.ne'

/-- **Orthonormality**: `∫ ψ_m ψ_n = δ_{mn}`. -/
theorem integral_hermiteFun_mul (m n : ℕ) :
    ∫ x, hermiteFun m x * hermiteFun n x = if m = n then 1 else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa using integral_hermiteFun_zero_mul_self
    | succ n => simpa using integral_hermiteFun_zero_mul_succ n
  | succ m ih =>
    cases n with
    | zero =>
      have : ∫ x, hermiteFun (m + 1) x * hermiteFun 0 x =
          ∫ x, hermiteFun 0 x * hermiteFun (m + 1) x := by
        congr 1; funext x; ring
      rw [this, integral_hermiteFun_zero_mul_succ]; simp
    | succ n =>
      have h := sqrt_mul_integral_succ (m + 1) n
      rw [Nat.add_sub_cancel, ih n] at h
      have hp : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      by_cases hmn : m = n
      · subst hmn
        simp only [ite_true, mul_one] at h
        push_cast at h
        simp only [ite_true]
        exact mul_left_cancel₀ hp.ne' (by rw [h, mul_one])
      · simp only [hmn, ite_false, mul_zero] at h
        have : m + 1 ≠ n + 1 := by omega
        simp only [this, ite_false]
        exact (mul_eq_zero.1 h).resolve_left hp.ne'

theorem integral_hermiteFun_sq (n : ℕ) : ∫ x, hermiteFun n x ^ 2 = 1 := by
  simpa [sq] using integral_hermiteFun_mul n n

end MellinAveraging.Hermite

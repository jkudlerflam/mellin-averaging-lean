import MellinAveraging.Hermite.Functions

/-!
# Elementary facts about the Hermite functions used for the uniform bounds

For the orthonormal Hermite functions `ψ_n = hermiteFun n` of
`MellinAveraging/Hermite/Functions.lean`:

* parity: `ψ_n(-x) = (-1)^n ψ_n(x)` (`hermiteFun_neg`);
* values at the origin: `ψ_{n+1}(0) ψ_n(0) = 0`, `π (n+1) ψ_n(0)^4 ≤ 1`,
  and `π ψ_n'(0)^4 ≤ 4n` (`hermiteFun_zero_pow_four_le`, `hermiteFunDeriv_zero_pow_four_le`);
* rapid decay at `+∞`: `x^k ψ_n(x) → 0` (`tendsto_pow_mul_hermiteFun`).
-/

open Real Filter Topology

noncomputable section

namespace MellinAveraging.HermiteBounds

open MellinAveraging.Hermite

/-! ## Parity -/

theorem He_neg (n : ℕ) (y : ℝ) : He n (-y) = (-1) ^ n * He n y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | n + 2, ih =>
      rw [He_succ_succ, He_succ_succ, ih n (by omega), ih (n + 1) (by omega)]
      ring

theorem hermiteFun_neg (n : ℕ) (x : ℝ) : hermiteFun n (-x) = (-1) ^ n * hermiteFun n x := by
  simp only [hermiteFun, mul_neg, He_neg, neg_sq]
  ring

theorem hermiteFun_neg_sq (n : ℕ) (x : ℝ) : hermiteFun n (-x) ^ 2 = hermiteFun n x ^ 2 := by
  rw [hermiteFun_neg, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  simp

/-! ## Values at the origin -/

/-- `√(n+2) ψ_{n+2}(0) = -√(n+1) ψ_n(0)`. -/
theorem hermiteFun_zero_rec (n : ℕ) :
    √((n : ℝ) + 2) * hermiteFun (n + 2) 0 = -(√((n : ℝ) + 1) * hermiteFun n 0) := by
  have h := sqrt2_mul_hermiteFun (n + 1) 0
  simp only [mul_zero, zero_mul, Nat.add_sub_cancel] at h
  push_cast at h
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at h
  linarith

theorem hermiteFun_one_zero : hermiteFun 1 0 = 0 := by simp [hermiteFun]

theorem hermiteFun_zero_zero_sq : hermiteFun 0 0 ^ 2 = (√π)⁻¹ := by
  simp [hermiteFun, hfConst_zero_sq]

/-- One of `ψ_n(0)`, `ψ_{n+1}(0)` vanishes. -/
theorem hermiteFun_succ_zero_mul (n : ℕ) : hermiteFun (n + 1) 0 * hermiteFun n 0 = 0 := by
  induction n with
  | zero => simp [hermiteFun_one_zero]
  | succ n ih =>
    have h := hermiteFun_zero_rec n
    have hp : 0 < √((n : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
    have : √((n : ℝ) + 2) * (hermiteFun (n + 2) 0 * hermiteFun (n + 1) 0) = 0 := by
      rw [← mul_assoc, h]
      linear_combination (-√((n : ℝ) + 1)) * ih
    exact (mul_eq_zero.1 this).resolve_left hp.ne'

/-- `π (n+1) ψ_n(0)^4 ≤ 1`, i.e. `ψ_n(0)^2 ≤ (π (n+1))^{-1/2}`. -/
theorem hermiteFun_zero_pow_four_le (n : ℕ) :
    π * ((n : ℝ) + 1) * hermiteFun n 0 ^ 4 ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      have h := hermiteFun_zero_zero_sq
      have hs : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
      have hpos : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
      have : hermiteFun 0 0 ^ 4 = (√π ^ 2)⁻¹ := by
        rw [show hermiteFun 0 0 ^ 4 = (hermiteFun 0 0 ^ 2) ^ 2 by ring, h, inv_pow]
      rw [this, hs]; simp [Real.pi_pos.ne']
    | 1, _ => simp [hermiteFun_one_zero]
    | n + 2, ih =>
      have h := hermiteFun_zero_rec n
      have IH := ih n (by omega)
      have hs2 : √((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by positivity)
      have hs1 : √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
      -- `(n+2) ψ_{n+2}(0)^2 = (n+1) ψ_n(0)^2`
      have hsq : ((n : ℝ) + 2) * hermiteFun (n + 2) 0 ^ 2 = ((n : ℝ) + 1) * hermiteFun n 0 ^ 2 := by
        have := congrArg (· ^ 2) h
        simp only [mul_pow, neg_sq, hs1, hs2] at this
        exact this
      set u := hermiteFun n 0 ^ 2 with hu
      set v := hermiteFun (n + 2) 0 ^ 2 with hv
      have hv4 : hermiteFun (n + 2) 0 ^ 4 = v ^ 2 := by rw [hv]; ring
      have hu4 : hermiteFun n 0 ^ 4 = u ^ 2 := by rw [hu]; ring
      rw [hu4] at IH
      rw [hv4]
      push_cast
      have hpi := Real.pi_pos
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      -- `(n+2)^2 π (n+3) v^2 = π (n+3) (n+1)^2 u^2 ≤ (n+3)(n+1) ≤ (n+2)^2`
      have key : ((n : ℝ) + 2) ^ 2 * (π * ((n : ℝ) + 2 + 1) * v ^ 2) ≤ ((n : ℝ) + 2) ^ 2 := by
        have e : ((n : ℝ) + 2) ^ 2 * (π * ((n : ℝ) + 2 + 1) * v ^ 2) =
            ((n : ℝ) + 3) * ((n : ℝ) + 1) * (π * ((n : ℝ) + 1) * u ^ 2) := by
          have : ((n : ℝ) + 2) ^ 2 * v ^ 2 = ((n : ℝ) + 1) ^ 2 * u ^ 2 := by
            rw [← mul_pow, ← mul_pow, hsq]
          linear_combination (π * ((n : ℝ) + 3)) * this
        rw [e]
        calc ((n : ℝ) + 3) * ((n : ℝ) + 1) * (π * ((n : ℝ) + 1) * u ^ 2)
            ≤ ((n : ℝ) + 3) * ((n : ℝ) + 1) * 1 := by gcongr
          _ ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
      have hp2 : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
      nlinarith

/-- `ψ_n'(0) = √2 √n ψ_{n-1}(0)`. -/
theorem hermiteFunDeriv_zero (n : ℕ) :
    hermiteFunDeriv n 0 = √2 * √(n : ℝ) * hermiteFun (n - 1) 0 := by
  simp [hermiteFunDeriv]

/-- `ψ_n(0) ψ_n'(0) = 0`. -/
theorem hermiteFun_zero_mul_deriv (n : ℕ) : hermiteFun n 0 * hermiteFunDeriv n 0 = 0 := by
  rw [hermiteFunDeriv_zero]
  cases n with
  | zero => simp
  | succ n =>
    have := hermiteFun_succ_zero_mul n
    simp only [Nat.add_sub_cancel]
    linear_combination (√2 * √((n + 1 : ℕ) : ℝ)) * this

/-- `π ψ_n'(0)^4 ≤ 4 n`. -/
theorem hermiteFunDeriv_zero_pow_four_le (n : ℕ) :
    π * hermiteFunDeriv n 0 ^ 4 ≤ 4 * n := by
  rw [hermiteFunDeriv_zero]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h := hermiteFun_zero_pow_four_le n
    have h2 : √2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    have hn : √(((n + 1 : ℕ) : ℝ)) ^ 4 = ((n : ℝ) + 1) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]; push_cast; ring
    have e : π * (√2 * √(((n + 1 : ℕ) : ℝ)) * hermiteFun n 0) ^ 4 =
        4 * ((n : ℝ) + 1) * (π * ((n : ℝ) + 1) * hermiteFun n 0 ^ 4) := by
      rw [mul_pow, mul_pow, h2, hn]; ring
    rw [e]; push_cast
    have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by positivity
    calc 4 * ((n : ℝ) + 1) * (π * ((n : ℝ) + 1) * hermiteFun n 0 ^ 4)
        ≤ 4 * ((n : ℝ) + 1) * 1 := by gcongr
      _ = 4 * ((n : ℝ) + 1) := by ring

/-! ## Rapid decay at `+∞` -/

theorem tendsto_pow_mul_exp_neg_sq (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / 2) (1 / 2) (by norm_num)).comp
    (tendsto_pow_atTop (two_ne_zero : (2 : ℕ) ≠ 0))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp]
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  rw [show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast,
    Real.rpow_natCast]
  congr 2; ring

/-- `x^k ψ_n(x) → 0` as `x → +∞`. -/
theorem tendsto_pow_mul_hermiteFun (n k : ℕ) :
    Tendsto (fun x => x ^ k * hermiteFun n x) atTop (𝓝 0) := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      have := (tendsto_pow_mul_exp_neg_sq k).const_mul (hfConst 0)
      rw [mul_zero] at this
      refine this.congr fun x => ?_
      simp [hermiteFun]; ring
    | 1, _ =>
      have := (tendsto_pow_mul_exp_neg_sq (k + 1)).const_mul (hfConst 1 * √2)
      rw [mul_zero] at this
      refine this.congr fun x => ?_
      simp [hermiteFun]; ring
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega) (k + 1)
      have h0 := ih n (by omega) k
      have hp : 0 < √((n : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
      have := ((h1.const_mul √2).sub (h0.const_mul √((n : ℝ) + 1))).div_const √((n : ℝ) + 2)
      simp only [mul_zero, sub_zero, zero_div] at this
      refine this.congr fun x => ?_
      have h := sqrt2_mul_hermiteFun (n + 1) x
      simp only [Nat.add_sub_cancel] at h
      push_cast at h
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at h
      field_simp
      linear_combination (x ^ k) * h

/-- `x^k ψ_m(x) ψ_n(x) → 0` as `x → +∞`. -/
theorem tendsto_pow_mul_hermiteFun_mul (k m n : ℕ) :
    Tendsto (fun x => x ^ k * hermiteFun m x * hermiteFun n x) atTop (𝓝 0) := by
  have := (tendsto_pow_mul_hermiteFun m k).mul (tendsto_pow_mul_hermiteFun n 0)
  simp only [mul_zero, pow_zero, one_mul] at this
  exact this

/-- `ψ_n(x) ψ_n'(x) → 0` as `x → +∞`. -/
theorem tendsto_hermiteFun_mul_deriv (n : ℕ) :
    Tendsto (fun x => hermiteFun n x * hermiteFunDeriv n x) atTop (𝓝 0) := by
  have := ((tendsto_pow_mul_hermiteFun_mul 0 n (n - 1)).const_mul (√2 * √(n : ℝ))).sub
    (tendsto_pow_mul_hermiteFun_mul 1 n n)
  simp only [mul_zero, sub_zero] at this
  refine this.congr fun x => ?_
  simp [hermiteFunDeriv]; ring

end MellinAveraging.HermiteBounds

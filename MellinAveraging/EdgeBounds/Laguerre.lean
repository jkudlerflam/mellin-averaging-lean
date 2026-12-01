import MellinAveraging.Hermite.Conventions

/-!
# The exponential moment of the GUE one-point density (Laguerre formula)

For the paper's GUE normalisation (`⟨G_ii²⟩ = ⟨|G_ij|²⟩ = 1`, Hermite functions
`φ_j(X) = He_j(X) e^{-X²/4} / ((2π)^{1/4} √(j!))`), we prove the closed form
(Haagerup–Thorbjørnsen)

  `∫ φ_j(X)² e^{sX} dX = e^{s²/2} Σ_{m ≤ j} C(j,m) s^{2m} / m!`,
  `∫ K_N(X,X) e^{sX} dX = e^{s²/2} Σ_{m < N} C(N,m+1) s^{2m} / m!`.

Route: the Appell (translation) formula `He_j(y + s) = Σ_k C(j,k) s^k He_{j-k}(y)` from the
Taylor expansion of `He_j` and `He_j^{(k)} = j!/(j-k)! He_{j-k}`; the shift `X = Y + s`
turns `φ_j(X)² e^{sX}` into the square of a finite combination of `φ_{j-k}(Y)`, which is
integrated by orthonormality.
-/

open Real Finset MeasureTheory Polynomial
open MellinAveraging.Hermite

noncomputable section

namespace MellinAveraging.EdgeBounds

/-! ## Translation formula for `He_j` -/

theorem iterate_derivative_hermite (k j : ℕ) :
    derivative^[k] (hermite j) = C ((j.descFactorial k : ℕ) : ℤ) * hermite (j - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul]
    rcases Nat.lt_or_ge k j with h | h
    · obtain ⟨m, hm⟩ : ∃ m, j - k = m + 1 := ⟨j - k - 1, by omega⟩
      rw [hm, derivative_hermite_succ, show j - (k + 1) = m by omega, ← mul_assoc, ← C_mul,
        Nat.descFactorial_succ, hm]
      push_cast
      ring_nf
    · have hd : j.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have h0 : j - k = 0 := by omega
      have h1 : j - (k + 1) = 0 := by omega
      rw [hd, h0, h1, hermite_zero, derivative_C]
      simp

theorem hasseDeriv_hermite (k j : ℕ) :
    hasseDeriv k (hermite j) = C ((j.choose k : ℕ) : ℤ) * hermite (j - k) := by
  have h1 := congrFun (factorial_smul_hasseDeriv (R := ℤ) (k := k)) (hermite j)
  rw [iterate_derivative_hermite, Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : (k.factorial : ℤ[X]) * hasseDeriv k (hermite j) =
      (k.factorial : ℤ[X]) * (C ((j.choose k : ℕ) : ℤ) * hermite (j - k)) := by
    have e : (k.factorial • hasseDeriv k) (hermite j) =
        (k.factorial : ℤ[X]) * hasseDeriv k (hermite j) := by
      rw [LinearMap.smul_apply, nsmul_eq_mul]
    rw [← e, h1]
    simp only [Nat.cast_mul, C_mul, ← mul_assoc, C_eq_natCast]
  have hk : (k.factorial : ℤ[X]) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  exact mul_left_cancel₀ hk h2

theorem He_eq_eval_map (n : ℕ) (y : ℝ) :
    He n y = ((hermite n).map (Int.castRingHom ℝ)).eval y := by
  rw [He, aeval_def, eval₂_eq_eval_map]
  rfl

/-- **Appell / translation formula**: `He_j(y + s) = Σ_{k ≤ j} C(j,k) s^k He_{j-k}(y)`. -/
theorem He_add (j : ℕ) (y s : ℝ) :
    He j (y + s) = ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * s ^ k * He (j - k) y := by
  set P : ℝ[X] := (hermite j).map (Int.castRingHom ℝ) with hP
  have hdeg : (taylor y P).natDegree < j + 1 := by
    rw [natDegree_taylor, hP]
    have := natDegree_map_le (f := Int.castRingHom ℝ) (p := hermite j)
    rw [natDegree_hermite] at this
    omega
  rw [He_eq_eval_map, ← hP, add_comm, ← taylor_eval, eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [taylor_coeff, hP, hasseDeriv_map, hasseDeriv_hermite, He_eq_eval_map]
  simp only [Polynomial.map_mul, map_C, eval_mul, eval_C]
  simp
  ring

/-! ## Integrability -/

theorem continuous_He (n : ℕ) : Continuous (He n) := by
  have : He n = fun y => ((hermite n).map (Int.castRingHom ℝ)).eval y :=
    funext (He_eq_eval_map n)
  rw [this]
  exact Polynomial.continuous _

theorem continuous_gueHermiteFun (j : ℕ) : Continuous (gueHermiteFun j) := by
  unfold gueHermiteFun
  have := continuous_He j
  fun_prop

theorem integrable_gueHermiteFun_mul (a b : ℕ) :
    MeasureTheory.Integrable (fun X => gueHermiteFun a X * gueHermiteFun b X) := by
  have e : (fun X => gueHermiteFun a X * gueHermiteFun b X) =
      fun X => ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2 ^ (-(1 / 4 : ℝ))) *
        (fun x => hermiteFun a x * hermiteFun b x) (X / √2) := by
    funext X
    rw [gueHermiteFun_eq, gueHermiteFun_eq]
    ring
  rw [e]
  exact ((integrable_hermiteFun_mul a b).comp_div (by positivity)).const_mul _

/-- The coefficients of `φ_j(Y + s) e^{s(Y+s)/2}` in the basis `φ_{j-k}(Y)`. -/
def shiftCoeff (j k : ℕ) (s : ℝ) : ℝ :=
  Real.exp (s ^ 2 / 4) * (j.choose k : ℝ) * s ^ k *
    (√((j - k).factorial : ℝ) / √(j.factorial : ℝ))

theorem gueHermiteFun_shift (j : ℕ) (s Y : ℝ) :
    gueHermiteFun j (Y + s) * Real.exp (s * (Y + s) / 2) =
      ∑ k ∈ Finset.range (j + 1), shiftCoeff j k s * gueHermiteFun (j - k) Y := by
  have hc : (0 : ℝ) < (2 * π) ^ (1 / 4 : ℝ) := by positivity
  have hexp : Real.exp (-((Y + s) ^ 2) / 4) * Real.exp (s * (Y + s) / 2) =
      Real.exp (-(Y ^ 2) / 4) * Real.exp (s ^ 2 / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold gueHermiteFun shiftCoeff
  rw [He_add, div_mul_eq_mul_div, mul_assoc, hexp, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hf1 : (0 : ℝ) < √((j - k).factorial : ℝ) := by
    apply Real.sqrt_pos.mpr; exact_mod_cast (j - k).factorial_pos
  have hf2 : (0 : ℝ) < √(j.factorial : ℝ) := by
    apply Real.sqrt_pos.mpr; exact_mod_cast j.factorial_pos
  field_simp

theorem integrable_gueHermiteFun_sq_mul_exp_aux (j : ℕ) (s : ℝ) :
    MeasureTheory.Integrable (fun Y =>
      (∑ k ∈ Finset.range (j + 1), shiftCoeff j k s * gueHermiteFun (j - k) Y) ^ 2) := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  have := (integrable_gueHermiteFun_mul (j - l) (j - k)).const_mul
    (shiftCoeff j l s * shiftCoeff j k s)
  refine this.congr (Filter.Eventually.of_forall fun Y => ?_)
  simp only
  ring

theorem gueHermiteFun_sq_mul_exp_eq (j : ℕ) (s X : ℝ) :
    gueHermiteFun j X ^ 2 * Real.exp (s * X) =
      (∑ k ∈ Finset.range (j + 1), shiftCoeff j k s * gueHermiteFun (j - k) (X - s)) ^ 2 := by
  rw [← gueHermiteFun_shift, sub_add_cancel, mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

theorem integrable_gueHermiteFun_sq_mul_exp (j : ℕ) (s : ℝ) :
    MeasureTheory.Integrable (fun X => gueHermiteFun j X ^ 2 * Real.exp (s * X)) := by
  simp_rw [gueHermiteFun_sq_mul_exp_eq]
  exact (integrable_gueHermiteFun_sq_mul_exp_aux j s).comp_sub_right s

theorem integrable_gueHermiteFun_mul_mul_exp (a b : ℕ) (s : ℝ) :
    MeasureTheory.Integrable
      (fun X => gueHermiteFun a X * gueHermiteFun b X * Real.exp (s * X)) := by
  refine Integrable.mono' (((integrable_gueHermiteFun_sq_mul_exp a s).add
    (integrable_gueHermiteFun_sq_mul_exp b s)).div_const 2) ?_ ?_
  · exact ((continuous_gueHermiteFun a).mul (continuous_gueHermiteFun b)).mul
      (by fun_prop) |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun X => ?_
    have he : 0 < Real.exp (s * X) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos he, abs_mul]
    have h2 : |gueHermiteFun a X| * |gueHermiteFun b X| ≤
        (gueHermiteFun a X ^ 2 + gueHermiteFun b X ^ 2) / 2 := by
      have := two_mul_le_add_sq |gueHermiteFun a X| |gueHermiteFun b X|
      rw [sq_abs, sq_abs] at this
      linarith
    calc |gueHermiteFun a X| * |gueHermiteFun b X| * Real.exp (s * X)
        ≤ (gueHermiteFun a X ^ 2 + gueHermiteFun b X ^ 2) / 2 * Real.exp (s * X) :=
          mul_le_mul_of_nonneg_right h2 he.le
      _ = (gueHermiteFun a X ^ 2 * Real.exp (s * X) +
            gueHermiteFun b X ^ 2 * Real.exp (s * X)) / 2 := by ring

/-! ## The integral -/

theorem integral_gueHermiteFun_sq_mul_exp (j : ℕ) (s : ℝ) :
    ∫ X, gueHermiteFun j X ^ 2 * Real.exp (s * X)
      = Real.exp (s ^ 2 / 2) *
          ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * s ^ (2 * m) / m.factorial := by
  simp_rw [gueHermiteFun_sq_mul_exp_eq]
  rw [integral_sub_right_eq_self
    (fun Y => (∑ k ∈ Finset.range (j + 1), shiftCoeff j k s * gueHermiteFun (j - k) Y) ^ 2) s]
  have hsq : ∀ Y, (∑ k ∈ range (j + 1), shiftCoeff j k s * gueHermiteFun (j - k) Y) ^ 2 =
      ∑ k ∈ range (j + 1), ∑ l ∈ range (j + 1), (shiftCoeff j k s * shiftCoeff j l s) *
        (gueHermiteFun (j - k) Y * gueHermiteFun (j - l) Y) := by
    intro Y
    rw [sq, Finset.sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ =>
    (integrable_gueHermiteFun_mul _ _).const_mul _)]
  have hint : ∀ k ∈ range (j + 1), ∫ Y, ∑ l ∈ range (j + 1), (shiftCoeff j k s * shiftCoeff j l s) *
      (gueHermiteFun (j - k) Y * gueHermiteFun (j - l) Y) = shiftCoeff j k s ^ 2 := by
    intro k hk
    rw [integral_finsetSum _ (fun l _ => (integrable_gueHermiteFun_mul _ _).const_mul _)]
    simp_rw [integral_const_mul, integral_gueHermiteFun_mul]
    rw [Finset.sum_eq_single k]
    · simp [sq]
    · intro l hl hlk
      have : j - k ≠ j - l := by
        simp only [Finset.mem_range] at hk hl
        omega
      simp [this]
    · intro h
      exact absurd hk h
  rw [sum_congr rfl hint, Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkj : k ≤ j := by simp only [Finset.mem_range] at hk; omega
  have hfac : (j.choose k : ℝ) * k.factorial * (j - k).factorial = j.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hj0 : (j.factorial : ℝ) ≠ 0 := by positivity
  have hE : Real.exp (s ^ 2 / 4) ^ 2 = Real.exp (s ^ 2 / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs : (s ^ k) ^ 2 = s ^ (2 * k) := by rw [← pow_mul, mul_comm]
  unfold shiftCoeff
  rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), hE, hs]
  field_simp
  linear_combination ((j.choose k : ℝ) * s ^ (2 * k)) * hfac

/-! ## The one-point density -/

/-- Hockey-stick summation: `Σ_{j<N} Σ_{m≤j} C(j,m) x_m = Σ_{m<N} C(N,m+1) x_m`. -/
theorem sum_range_sum_choose (x : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range N, ∑ m ∈ range (j + 1), (j.choose m : ℝ) * x m =
      ∑ m ∈ range N, (N.choose (m + 1) : ℝ) * x m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun m => ((N + 1).choose (m + 1) : ℝ) * x m)]
    simp_rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib]
    rw [sum_range_succ (fun m => (N.choose m : ℝ) * x m) N]
    simp only [Nat.choose_self, Nat.choose_succ_self, Nat.cast_zero, Nat.cast_one]
    ring

theorem gueKernel_diag_mul_exp_eq (N : ℕ) (s : ℝ) :
    (fun X => gueKernel N X X * Real.exp (s * X)) =
      fun X => ∑ j ∈ range N, gueHermiteFun j X ^ 2 * Real.exp (s * X) := by
  funext X
  unfold gueKernel
  rw [Finset.sum_mul]
  simp [sq]

theorem integrable_gueKernel_diag_mul_exp (N : ℕ) (s : ℝ) :
    MeasureTheory.Integrable (fun X => gueKernel N X X * Real.exp (s * X)) := by
  rw [gueKernel_diag_mul_exp_eq]
  exact integrable_finsetSum _ fun j _ => integrable_gueHermiteFun_sq_mul_exp j s

/-- **Exponential moment of the GUE one-point density** (Haagerup–Thorbjørnsen):
`∫ K_N(X,X) e^{sX} dX = e^{s²/2} Σ_{m<N} C(N,m+1) s^{2m}/m!`. -/
theorem integral_gueKernel_diag_mul_exp (N : ℕ) (s : ℝ) :
    ∫ X, gueKernel N X X * Real.exp (s * X)
      = Real.exp (s ^ 2 / 2) *
          ∑ m ∈ Finset.range N, (N.choose (m + 1) : ℝ) * s ^ (2 * m) / m.factorial := by
  rw [gueKernel_diag_mul_exp_eq,
    integral_finsetSum _ (fun j _ => integrable_gueHermiteFun_sq_mul_exp j s)]
  simp_rw [integral_gueHermiteFun_sq_mul_exp]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [mul_div_assoc]
  exact sum_range_sum_choose (fun m => s ^ (2 * m) / m.factorial) N

end MellinAveraging.EdgeBounds

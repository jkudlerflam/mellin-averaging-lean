import Mathlib

/-!
# The Lie product formula for real matrices

`(e^{X/N} e^{Y/N})^N → e^{X+Y}` as `N → ∞`, for real square matrices, with the explicit rate
`‖(e^{X/N} e^{Y/N})^N - e^{X+Y}‖ ≤ e^{x+y} K / N` (`x = ‖X‖`, `y = ‖Y‖`, operator `ℓ^∞` norm).
This is the finite-dimensional Feynman–Kac input of `I5Compare.FeynmanKac`: with `Y` diagonal the
Trotter products are finite nonnegative combinations of exponentials of linear forms.

* `norm_one_le`: `‖1‖ ≤ 1` for the `ℓ^∞` operator norm (also for `Fin 0`).
* `norm_pow_le_pow`: `‖A^k‖ ≤ ‖A‖^k` for all `k`.
* `norm_exp_le_exp_norm`: `‖e^A‖ ≤ e^{‖A‖}`.
* `norm_exp_sub_one_sub_le`: `‖e^A - 1 - A‖ ≤ ‖A‖² e^{‖A‖}`.
* `norm_pow_sub_pow_le`: `‖P^N - Q^N‖ ≤ N r^N ‖P - Q‖` if `‖P‖, ‖Q‖ ≤ r`, `1 ≤ r`.
* **`tendsto_lie_product`**: the Lie product formula.
-/

open Matrix NormedSpace Filter Topology

namespace MellinAveraging.I5Compare

open scoped Matrix.Norms.Operator

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

lemma norm_one_le : ‖(1 : Mat)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, linfty_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  simp

lemma norm_pow_le_pow (A : Mat) : ∀ k : ℕ, ‖A ^ k‖ ≤ ‖A‖ ^ k
  | 0 => by simpa using norm_one_le
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le_pow A k) (norm_nonneg _))

lemma hasSum_exp_mat (A : Mat) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ))⁻¹ • A ^ k) (exp A) :=
  NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A

lemma hasSum_real_exp (r : ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ))⁻¹ * r ^ k) (Real.exp r) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa [smul_eq_mul] using h

lemma norm_exp_le_exp_norm (A : Mat) : ‖exp A‖ ≤ Real.exp ‖A‖ :=
  (hasSum_exp_mat A).norm_le_of_bounded (hasSum_real_exp ‖A‖) fun k => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le_pow A k) (by positivity)

/-- `‖e^A - 1 - A‖ ≤ ‖A‖² e^{‖A‖}`. -/
lemma norm_exp_sub_one_sub_le (A : Mat) : ‖exp A - 1 - A‖ ≤ ‖A‖ ^ 2 * Real.exp ‖A‖ := by
  have h2 : HasSum (fun k : ℕ => (((k + 2).factorial : ℝ))⁻¹ • A ^ (k + 2)) (exp A - 1 - A) := by
    have := (hasSum_nat_add_iff' 2).mpr (hasSum_exp_mat A)
    simpa [Finset.sum_range_succ, sub_sub] using this
  have hr : HasSum (fun k : ℕ => ‖A‖ ^ 2 * (((k.factorial : ℝ))⁻¹ * ‖A‖ ^ k))
      (‖A‖ ^ 2 * Real.exp ‖A‖) := (hasSum_real_exp ‖A‖).mul_left _
  refine h2.norm_le_of_bounded hr fun k => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hf : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast Nat.factorial_le (by omega)
  calc ((k + 2).factorial : ℝ)⁻¹ * ‖A ^ (k + 2)‖ ≤ (k.factorial : ℝ)⁻¹ * ‖A‖ ^ (k + 2) :=
        mul_le_mul hf (norm_pow_le_pow A _) (norm_nonneg _) (by positivity)
    _ = ‖A‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖A‖ ^ k) := by ring

/-- Telescoping: `‖P^N - Q^N‖ ≤ N r^N ‖P - Q‖` if `‖P‖, ‖Q‖ ≤ r` and `1 ≤ r`. -/
lemma norm_pow_sub_pow_le {P Q : Mat} {r : ℝ} (hP : ‖P‖ ≤ r) (hQ : ‖Q‖ ≤ r) (hr : 1 ≤ r) :
    ∀ N : ℕ, ‖P ^ N - Q ^ N‖ ≤ N * r ^ N * ‖P - Q‖
  | 0 => by simp
  | N + 1 => by
    have ih := norm_pow_sub_pow_le hP hQ hr N
    have e : P ^ (N + 1) - Q ^ (N + 1) = P * (P ^ N - Q ^ N) + (P - Q) * Q ^ N := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul]
      have : Q * Q ^ N = Q ^ N * Q := (pow_mul_comm' Q N).symm
      rw [← pow_succ', ← pow_succ']
      simp only [pow_succ']
      noncomm_ring
    have hQN : ‖Q ^ N‖ ≤ r ^ N :=
      (norm_pow_le_pow Q N).trans (pow_le_pow_left₀ (norm_nonneg _) hQ N)
    have hrN : r ^ N ≤ r ^ (N + 1) := pow_le_pow_right₀ hr (Nat.le_succ N)
    have hr0 : 0 ≤ r := le_trans zero_le_one hr
    rw [e]
    calc ‖P * (P ^ N - Q ^ N) + (P - Q) * Q ^ N‖
        ≤ ‖P‖ * ‖P ^ N - Q ^ N‖ + ‖P - Q‖ * ‖Q ^ N‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ r * (N * r ^ N * ‖P - Q‖) + ‖P - Q‖ * r ^ (N + 1) := by
          gcongr
          exact hQN.trans hrN
      _ = ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) * ‖P - Q‖ := by push_cast; ring

/-- The one-step Trotter error: `‖e^a e^b - e^{a+b}‖ ≤ K(‖a‖, ‖b‖)` with
`K = (‖a‖² + (1 + ‖a‖)‖b‖² + ‖a‖‖b‖ + (‖a‖ + ‖b‖)²) e^{2(‖a‖ + ‖b‖)}`. -/
lemma norm_exp_mul_exp_sub_exp_add_le (a b : Mat) :
    ‖exp a * exp b - exp (a + b)‖ ≤
      (‖a‖ ^ 2 + (1 + ‖a‖) * ‖b‖ ^ 2 + ‖a‖ * ‖b‖ + (‖a‖ + ‖b‖) ^ 2) *
        Real.exp (2 * (‖a‖ + ‖b‖)) := by
  set x := ‖a‖
  set y := ‖b‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have e : exp a * exp b - exp (a + b) =
      (exp a - 1 - a) * exp b + (1 + a) * (exp b - 1 - b) + a * b - (exp (a + b) - 1 - (a + b)) := by
    noncomm_ring
  have h1 : ‖(exp a - 1 - a) * exp b‖ ≤ x ^ 2 * Real.exp (2 * (x + y)) := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖exp a - 1 - a‖ * ‖exp b‖ ≤ (x ^ 2 * Real.exp x) * Real.exp y :=
          mul_le_mul (norm_exp_sub_one_sub_le a) (norm_exp_le_exp_norm b) (norm_nonneg _)
            (by positivity)
      _ = x ^ 2 * Real.exp (x + y) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ x ^ 2 * Real.exp (2 * (x + y)) := by gcongr; linarith
  have h1a : ‖(1 : Mat) + a‖ ≤ 1 + x := (norm_add_le _ _).trans (by linarith [norm_one_le (n := n)])
  have h2 : ‖(1 + a) * (exp b - 1 - b)‖ ≤ (1 + x) * y ^ 2 * Real.exp (2 * (x + y)) := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖(1 : Mat) + a‖ * ‖exp b - 1 - b‖ ≤ (1 + x) * (y ^ 2 * Real.exp y) :=
          mul_le_mul h1a (norm_exp_sub_one_sub_le b) (norm_nonneg _) (by positivity)
      _ ≤ (1 + x) * (y ^ 2 * Real.exp (2 * (x + y))) := by gcongr; linarith
      _ = _ := by ring
  have h3 : ‖a * b‖ ≤ x * y * Real.exp (2 * (x + y)) := by
    refine (norm_mul_le _ _).trans ?_
    have : 1 ≤ Real.exp (2 * (x + y)) := Real.one_le_exp (by positivity)
    nlinarith [mul_nonneg hx hy]
  have hab : ‖a + b‖ ≤ x + y := norm_add_le _ _
  have h4 : ‖exp (a + b) - 1 - (a + b)‖ ≤ (x + y) ^ 2 * Real.exp (2 * (x + y)) := by
    refine (norm_exp_sub_one_sub_le (a + b)).trans ?_
    have : Real.exp ‖a + b‖ ≤ Real.exp (2 * (x + y)) := Real.exp_le_exp.mpr (by linarith)
    have hs : ‖a + b‖ ^ 2 ≤ (x + y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
    exact mul_le_mul hs this (by positivity) (by positivity)
  rw [e]
  calc _ ≤ ‖(exp a - 1 - a) * exp b‖ + ‖(1 + a) * (exp b - 1 - b)‖ + ‖a * b‖ +
        ‖exp (a + b) - 1 - (a + b)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ x ^ 2 * Real.exp (2 * (x + y)) + (1 + x) * y ^ 2 * Real.exp (2 * (x + y)) +
        x * y * Real.exp (2 * (x + y)) + (x + y) ^ 2 * Real.exp (2 * (x + y)) := by
        gcongr
    _ = _ := by ring

/-- **The Lie product formula** with rate: for `N ≥ 1`,
`‖(e^{X/N} e^{Y/N})^N - e^{X+Y}‖ ≤ e^{3(x+y)} (x² + (1+x)y² + xy + (x+y)²) / N`. -/
lemma norm_trotter_sub_le (X Y : Mat) {N : ℕ} (hN : 1 ≤ N) :
    ‖(exp ((N : ℝ)⁻¹ • X) * exp ((N : ℝ)⁻¹ • Y)) ^ N - exp (X + Y)‖ ≤
      Real.exp (3 * (‖X‖ + ‖Y‖)) *
        (‖X‖ ^ 2 + (1 + ‖X‖) * ‖Y‖ ^ 2 + ‖X‖ * ‖Y‖ + (‖X‖ + ‖Y‖) ^ 2) / N := by
  set x := ‖X‖
  set y := ‖Y‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set c : ℝ := (N : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ hN1
  set a : Mat := c • X
  set b : Mat := c • Y
  have ha : ‖a‖ = c * x := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  have hb : ‖b‖ = c * y := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  -- the exact powers
  have hQN : exp (a + b) ^ N = exp (X + Y) := by
    rw [← Matrix.exp_nsmul]
    congr 1
    rw [← smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
  set r : ℝ := Real.exp (c * (x + y)) with hr
  have hr1 : 1 ≤ r := Real.one_le_exp (by positivity)
  have hP : ‖exp a * exp b‖ ≤ r := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖exp a‖ * ‖exp b‖ ≤ Real.exp ‖a‖ * Real.exp ‖b‖ :=
          mul_le_mul (norm_exp_le_exp_norm a) (norm_exp_le_exp_norm b) (norm_nonneg _)
            (by positivity)
      _ = r := by rw [← Real.exp_add, ha, hb, hr]; ring_nf
  have hQ : ‖exp (a + b)‖ ≤ r := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
      _ = c * (x + y) := by rw [ha, hb]; ring
  have hrN : r ^ N = Real.exp (x + y) := by
    rw [hr, ← Real.exp_nat_mul, ← mul_assoc, hc, mul_inv_cancel₀ hNpos.ne', one_mul]
  have hstep := norm_exp_mul_exp_sub_exp_add_le a b
  rw [ha, hb] at hstep
  set K : ℝ := x ^ 2 + (1 + x) * y ^ 2 + x * y + (x + y) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hstep' : ‖exp a * exp b - exp (a + b)‖ ≤ c ^ 2 * K * Real.exp (2 * (x + y)) := by
    refine hstep.trans ?_
    have e1 : (c * x) ^ 2 + (1 + c * x) * (c * y) ^ 2 + c * x * (c * y) + (c * x + c * y) ^ 2 ≤
        c ^ 2 * K := by
      rw [hK]
      have : c * x ≤ x := mul_le_of_le_one_left hx hc1
      nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg y), mul_nonneg hc0 hx, sq_nonneg c]
    have e2 : Real.exp (2 * (c * x + c * y)) ≤ Real.exp (2 * (x + y)) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_of_le_one_left hx hc1, mul_le_of_le_one_left hy hc1]
    exact mul_le_mul e1 e2 (by positivity) (by positivity)
  have htel := norm_pow_sub_pow_le hP hQ hr1 N
  rw [hQN, hrN] at htel
  refine htel.trans ?_
  calc (N : ℝ) * Real.exp (x + y) * ‖exp a * exp b - exp (a + b)‖
      ≤ N * Real.exp (x + y) * (c ^ 2 * K * Real.exp (2 * (x + y))) := by gcongr
    _ = Real.exp (3 * (x + y)) * K / N := by
        have e3 : Real.exp (3 * (x + y)) = Real.exp (x + y) * Real.exp (2 * (x + y)) := by
          rw [← Real.exp_add]; ring_nf
        rw [e3, hc]
        field_simp

/-- **The Lie product formula**: `‖(e^{X/N} e^{Y/N})^N - e^{X+Y}‖ → 0`. -/
theorem tendsto_lie_product (X Y : Mat) :
    Tendsto (fun N : ℕ => ‖(exp ((N : ℝ)⁻¹ • X) * exp ((N : ℝ)⁻¹ • Y)) ^ N - exp (X + Y)‖) atTop
      (𝓝 0) := by
  set B : ℝ := Real.exp (3 * (‖X‖ + ‖Y‖)) *
    (‖X‖ ^ 2 + (1 + ‖X‖) * ‖Y‖ ^ 2 + ‖X‖ * ‖Y‖ + (‖X‖ + ‖Y‖) ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun N hN => norm_trotter_sub_le X Y hN⟩) ?_
  exact tendsto_const_div_atTop_nhds_zero_nat B

end MellinAveraging.I5Compare

import Mathlib

/-!
# Uniform bound on the GUE moment generating function (edge scale)

The GUE (paper normalization `⟨|G_ij|²⟩ = 1`) satisfies the Haagerup–Thorbjørnsen identity
`E Tr e^{sG} = e^{s²/2} Σ_{m<N} C(N, m+1) s^{2m}/m!` (proved in `Laguerre.lean`).
This file bounds the right-hand side, a pure statement about a finite sum:

* `poisson_sq_mul_le_one` : the Poisson mode bound `w · (e^{-w} w^m/m!)² ≤ 1`
  (from Stirling's lower bound on `m!`);
* `sum_bessel_le` : `Σ_{m<n} w^{2m}/(m!(m+1)!) ≤ e^{2w}/(w√w)`;
* `laguerre_mgf_le` : the general bound, with `z = √N s`, `δ = s/√N`, `w = z e^{-δ/2}`,
  `e^{s²/2} Σ_{m<N} C(N,m+1) s^{2m}/m! ≤ N e^{s²} e^{2w}/(w√w)`;
* `laguerre_mgf_edge_le` : at the edge scale `s = σ N^{1/6}`,
  `e^{-2√N s} e^{s²/2} Σ_{m<N} C(N,m+1) s^{2m}/m! ≤ σ^{-3/2} e^{σ³/4 + 3σ/4}`,
  uniformly in `N ≥ 1`.
-/

open Real Finset

noncomputable section

namespace MellinAveraging.EdgeBounds

/-! ### Elementary exponential inequalities -/

/-- `t e^{1-t} ≤ 1`. -/
theorem mul_exp_one_sub_le_one (t : ℝ) : t * Real.exp (1 - t) ≤ 1 := by
  have h := Real.add_one_le_exp (t - 1)
  have h2 : t * Real.exp (1 - t) ≤ Real.exp (t - 1) * Real.exp (1 - t) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  rw [← Real.exp_add, show t - 1 + (1 - t) = 0 by ring, Real.exp_zero] at h2
  exact h2

/-- `t³ e^{2-2t} ≤ 4` for `t ≥ 0`. -/
theorem cube_mul_exp_le_four {t : ℝ} (ht : 0 ≤ t) : t ^ 3 * Real.exp (2 - 2 * t) ≤ 4 := by
  have h1 : t / 2 ≤ Real.exp (t / 2 - 1) := by
    have := Real.add_one_le_exp (t / 2 - 1); linarith
  have h2 : t ≤ 2 * Real.exp (t / 2 - 1) := by linarith
  have h3 : t ^ 3 ≤ (2 * Real.exp (t / 2 - 1)) ^ 3 := pow_le_pow_left₀ ht h2 3
  have he1 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hE : (2 * Real.exp (t / 2 - 1)) ^ 3 * Real.exp (2 - 2 * t)
      = 8 * Real.exp (-1 - t / 2) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add,
      show ((3 : ℕ) : ℝ) * (t / 2 - 1) + (2 - 2 * t) = -1 - t / 2 by push_cast; ring]
    norm_num
  have h4 : Real.exp (-1 - t / 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h5 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he1
  calc t ^ 3 * Real.exp (2 - 2 * t)
      ≤ (2 * Real.exp (t / 2 - 1)) ^ 3 * Real.exp (2 - 2 * t) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = 8 * Real.exp (-1 - t / 2) := hE
    _ ≤ 4 := by linarith

/-- `e^{-a} ≤ 1 - a + a²/2` for `a ≥ 0`. -/
theorem exp_neg_le_quadratic {a : ℝ} (ha : 0 ≤ a) : Real.exp (-a) ≤ 1 - a + a ^ 2 / 2 := by
  have h := Real.sum_le_exp_of_nonneg ha 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  have hp : 0 ≤ 1 - a + a ^ 2 / 2 := by nlinarith [sq_nonneg (a - 1)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos a)]
  have hpoly : (1 - a + a ^ 2 / 2) * (1 + a + a ^ 2 / 2 + a ^ 3 / 6)
      = 1 + a ^ 3 / 6 + a ^ 4 / 12 + a ^ 5 / 12 := by ring
  have hq : 1 ≤ (1 - a + a ^ 2 / 2) * (1 + a + a ^ 2 / 2 + a ^ 3 / 6) := by
    rw [hpoly]; have : 0 ≤ a ^ 3 / 6 + a ^ 4 / 12 + a ^ 5 / 12 := by positivity
    linarith
  have hle : (1 - a + a ^ 2 / 2) * (1 + a + a ^ 2 / 2 + a ^ 3 / 6)
      ≤ (1 - a + a ^ 2 / 2) * Real.exp a :=
    mul_le_mul_of_nonneg_left (by linarith) hp
  linarith

/-! ### (a) Poisson mode bound -/

/-- **Poisson mode bound**: `w · (e^{-w} w^m/m!)² ≤ 1`, i.e. every Poisson(`w`) probability is
at most `1/√w`. -/
theorem poisson_sq_mul_le_one {w : ℝ} (hw : 0 < w) (m : ℕ) :
    w * (Real.exp (-w) * w ^ m / m.factorial) ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    have h1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : w * Real.exp (-w) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos w)]
      linarith [Real.add_one_le_exp w]
    calc w * Real.exp (-w) ^ 2 = (w * Real.exp (-w)) * Real.exp (-w) := by ring
      _ ≤ 1 * 1 := mul_le_mul h2 h1 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    obtain ⟨t, rfl⟩ : ∃ t, w = t * m := ⟨w / m, by field_simp⟩
    have ht : 0 < t := by
      by_contra h; push Not at h; nlinarith
    have hu0 : 0 ≤ t * Real.exp (1 - t) := by positivity
    have hu1 : t * Real.exp (1 - t) ≤ 1 := mul_exp_one_sub_le_one t
    have hS := Stirling.le_factorial_stirling m
    have hS0 : 0 ≤ √(2 * π * m) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
    have hS2 : (√(2 * π * m) * ((m : ℝ) / Real.exp 1) ^ m) ^ 2 ≤ (m.factorial : ℝ) ^ 2 :=
      pow_le_pow_left₀ hS0 hS 2
    have hE : Real.exp (1 - t) ^ m = Real.exp 1 ^ m * Real.exp (-(t * m)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    have hsq : √(2 * π * m) ^ 2 = 2 * π * m := Real.sq_sqrt (by positivity)
    have he : Real.exp 1 ^ m ≠ 0 := by positivity
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    have key : t * m * (Real.exp (-(t * m)) * (t * m) ^ m) ^ 2
        = (√(2 * π * m) * ((m : ℝ) / Real.exp 1) ^ m) ^ 2 *
            (t * ((t * Real.exp (1 - t)) ^ m) ^ 2 / (2 * π)) := by
      rw [mul_pow (√(2 * π * m)), hsq, mul_pow t (Real.exp (1 - t)), hE, div_pow,
        mul_pow t (m : ℝ)]
      field_simp
    have hum : (t * Real.exp (1 - t)) ^ m ≤ t * Real.exp (1 - t) :=
      pow_le_of_le_one hu0 hu1 (Nat.pos_iff_ne_zero.mp hm)
    have hum2 : ((t * Real.exp (1 - t)) ^ m) ^ 2 ≤ (t * Real.exp (1 - t)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hu0 _) hum 2
    have htu : t * (t * Real.exp (1 - t)) ^ 2 = t ^ 3 * Real.exp (2 - 2 * t) := by
      rw [mul_pow, show (2 : ℝ) - 2 * t = ((2 : ℕ) : ℝ) * (1 - t) by push_cast; ring,
        Real.exp_nat_mul]
      ring
    have h4 : t * ((t * Real.exp (1 - t)) ^ m) ^ 2 ≤ 4 := by
      calc t * ((t * Real.exp (1 - t)) ^ m) ^ 2 ≤ t * (t * Real.exp (1 - t)) ^ 2 :=
            mul_le_mul_of_nonneg_left hum2 ht.le
        _ = t ^ 3 * Real.exp (2 - 2 * t) := htu
        _ ≤ 4 := cube_mul_exp_le_four ht.le
    have hfrac : t * ((t * Real.exp (1 - t)) ^ m) ^ 2 / (2 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Real.pi_gt_three
      linarith
    rw [div_pow, mul_div_assoc', div_le_one (by positivity), key]
    calc _ ≤ (√(2 * π * m) * ((m : ℝ) / Real.exp 1) ^ m) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ (m.factorial : ℝ) ^ 2 := by rw [mul_one]; exact hS2

/-- Every Poisson(`w`) probability is at most `1/√w`. -/
theorem poisson_le_inv_sqrt {w : ℝ} (hw : 0 < w) (m : ℕ) :
    Real.exp (-w) * w ^ m / m.factorial ≤ (√w)⁻¹ := by
  have h := poisson_sq_mul_le_one hw m
  set P := Real.exp (-w) * w ^ m / m.factorial
  have hP : 0 ≤ P := by positivity
  have hsw : 0 < √w := Real.sqrt_pos.mpr hw
  have hsq : √w ^ 2 = w := Real.sq_sqrt hw.le
  rw [← one_div, le_div_iff₀ hsw]
  have h0 : 0 ≤ P * √w := by positivity
  have : (P * √w) ^ 2 ≤ 1 := by rw [mul_pow, hsq]; linarith
  nlinarith

/-! ### (b) Bessel-type sum -/

/-- **Bessel-type sum**: `Σ_{m<n} w^{2m}/(m!(m+1)!) ≤ e^{2w}/(w√w)`. -/
theorem sum_bessel_le {w : ℝ} (hw : 0 < w) (n : ℕ) :
    ∑ m ∈ Finset.range n, w ^ (2 * m) / (m.factorial * (m + 1).factorial)
      ≤ Real.exp (2 * w) / (w * √w) := by
  have hsw : 0 < √w := Real.sqrt_pos.mpr hw
  -- termwise: `w^{2m}/(m!(m+1)!) = (e^{2w}/w) P(m) P(m+1) ≤ e^{2w}/(w√w) · P(m+1)`
  have hterm : ∀ m : ℕ, w ^ (2 * m) / (m.factorial * (m + 1).factorial)
      ≤ Real.exp (2 * w) / (w * √w) *
          (Real.exp (-w) * (w ^ (m + 1) / (m + 1).factorial)) := by
    intro m
    have hP := poisson_le_inv_sqrt hw m
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have hf1 : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast (m + 1).factorial_pos
    have heq : w ^ (2 * m) / (m.factorial * (m + 1).factorial)
        = Real.exp (2 * w) / w * (Real.exp (-w) * w ^ m / m.factorial) *
            (Real.exp (-w) * (w ^ (m + 1) / (m + 1).factorial)) := by
      have h2w : Real.exp (2 * w) = Real.exp w ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hew : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
      have hw' : w ≠ 0 := hw.ne'
      rw [h2w, Real.exp_neg, pow_succ w m, pow_mul w 2 m]
      field_simp
      ring
    rw [heq]
    have hQ : 0 ≤ Real.exp (-w) * (w ^ (m + 1) / (m + 1).factorial) := by positivity
    have hA : 0 ≤ Real.exp (2 * w) / w := by positivity
    calc Real.exp (2 * w) / w * (Real.exp (-w) * w ^ m / m.factorial) *
          (Real.exp (-w) * (w ^ (m + 1) / (m + 1).factorial))
        ≤ Real.exp (2 * w) / w * (√w)⁻¹ *
          (Real.exp (-w) * (w ^ (m + 1) / (m + 1).factorial)) := by
          gcongr
      _ = Real.exp (2 * w) / (w * √w) *
          (Real.exp (-w) * (w ^ (m + 1) / (m + 1).factorial)) := by
          ring
  have hsum : ∑ m ∈ Finset.range n, w ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp w := by
    have h := Real.sum_le_exp_of_nonneg hw.le (n + 1)
    rw [Finset.sum_range_succ'] at h
    have h0 : (0 : ℝ) ≤ w ^ 0 / (Nat.factorial 0 : ℝ) := by positivity
    linarith
  calc ∑ m ∈ Finset.range n, w ^ (2 * m) / (m.factorial * (m + 1).factorial)
      ≤ ∑ m ∈ Finset.range n, Real.exp (2 * w) / (w * √w) *
          (Real.exp (-w) * (w ^ (m + 1) / (m + 1).factorial)) := Finset.sum_le_sum fun m _ => hterm m
    _ = Real.exp (2 * w) / (w * √w) * (Real.exp (-w) *
          ∑ m ∈ Finset.range n, w ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ Real.exp (2 * w) / (w * √w) * (Real.exp (-w) * Real.exp w) := by
        gcongr
    _ = Real.exp (2 * w) / (w * √w) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-! ### (c) The general bound -/

/-- `N(N-1)⋯(N-k+1) ≤ N^k e^{-k(k-1)/(2N)}`. -/
theorem descFactorial_le_exp {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (N.descFactorial k : ℝ) ≤ (N : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 2) / N) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    rcases lt_or_ge k N with hk | hk
    · rw [Nat.cast_sub hk.le]
      have hkN : (k : ℝ) < N := by exact_mod_cast hk
      have h1 : (N : ℝ) - k ≤ N * Real.exp (-(k : ℝ) / N) := by
        have := Real.add_one_le_exp (-(k : ℝ) / N)
        have h2 : (N : ℝ) * (-(k : ℝ) / N + 1) = N - k := by field_simp; ring
        nlinarith
      have h0 : (0 : ℝ) ≤ N - k := by linarith
      calc ((N : ℝ) - k) * (N.descFactorial k : ℝ)
          ≤ (N * Real.exp (-(k : ℝ) / N)) *
              ((N : ℝ) ^ k * Real.exp (-((k : ℝ) * (k - 1) / 2) / N)) :=
            mul_le_mul h1 ih (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (k + 1) * Real.exp (-(((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 1) / 2) / N) := by
            rw [pow_succ]
            have : -(k : ℝ) / N + -((k : ℝ) * (k - 1) / 2) / N
                = -(((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 1) / 2) / N := by
              push_cast; field_simp; ring
            rw [← this, Real.exp_add]; ring
    · rw [Nat.sub_eq_zero_of_le hk, Nat.cast_zero, zero_mul]
      positivity

/-- `C(N, m+1) ≤ N^{m+1} e^{-m(m+1)/(2N)}/(m+1)!`. -/
theorem choose_succ_le {N : ℕ} (hN : 0 < N) (m : ℕ) :
    (N.choose (m + 1) : ℝ) ≤
      (N : ℝ) ^ (m + 1) * Real.exp (-(((m : ℝ) + 1) * m / 2) / N) / (m + 1).factorial := by
  have hf : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast (m + 1).factorial_pos
  rw [le_div_iff₀ hf]
  have h := descFactorial_le_exp hN (m + 1)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h
  push_cast at h
  rw [show ((m : ℝ) + 1 - 1) = m by ring] at h
  linarith

/-- **General bound** on the Haagerup–Thorbjørnsen sum, with `z = √N s`, `δ = s/√N`,
`w = z e^{-δ/2}`: `e^{s²/2} Σ_{m<N} C(N,m+1) s^{2m}/m! ≤ N e^{s²} e^{2w}/(w√w)`. -/
theorem laguerre_mgf_le {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s) :
    Real.exp (s ^ 2 / 2) * ∑ m ∈ Finset.range N, (N.choose (m + 1) : ℝ) * s ^ (2 * m) / m.factorial
      ≤ N * Real.exp (s ^ 2) * Real.exp (2 * (√N * s * Real.exp (-(s / √N) / 2)))
          / ((√N * s * Real.exp (-(s / √N) / 2)) * √(√N * s * Real.exp (-(s / √N) / 2))) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set r := √(N : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hNR
  have hr2 : r ^ 2 = N := Real.sq_sqrt hNR.le
  set w := r * s * Real.exp (-(s / r) / 2) with hw
  have hw0 : 0 < w := by positivity
  -- `w^{2m} = N^m s^{2m} e^{-(s/r) m}`
  have hw2m : ∀ m : ℕ, w ^ (2 * m) = (N : ℝ) ^ m * s ^ (2 * m) * Real.exp (-(s / r) * m) := by
    intro m
    rw [hw, mul_pow, mul_pow, ← Real.exp_nat_mul, pow_mul r, hr2,
      show ((2 * m : ℕ) : ℝ) * (-(s / r) / 2) = -(s / r) * m by push_cast; ring]
  have hterm : ∀ m ∈ Finset.range N, Real.exp (s ^ 2 / 2) *
      ((N.choose (m + 1) : ℝ) * s ^ (2 * m) / m.factorial)
      ≤ N * Real.exp (s ^ 2) * (w ^ (2 * m) / (m.factorial * (m + 1).factorial)) := by
    intro m _
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have hf1 : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast (m + 1).factorial_pos
    have hC := choose_succ_le hN m
    -- exponent comparison
    have hexp : s ^ 2 / 2 + -(((m : ℝ) + 1) * m / 2) / N ≤ s ^ 2 + -(s / r) * m := by
      have hid : s ^ 2 + -(s / r) * m - (s ^ 2 / 2 + -(((m : ℝ) + 1) * m / 2) / N)
          = (s - m / r) ^ 2 / 2 + m / (2 * N) := by
        rw [← hr2]; field_simp; ring
      have : 0 ≤ (s - m / r) ^ 2 / 2 + m / (2 * N) := by positivity
      linarith
    have hE : Real.exp (s ^ 2 / 2) * Real.exp (-(((m : ℝ) + 1) * m / 2) / N)
        ≤ Real.exp (s ^ 2) * Real.exp (-(s / r) * m) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr hexp
    rw [hw2m m]
    calc Real.exp (s ^ 2 / 2) * ((N.choose (m + 1) : ℝ) * s ^ (2 * m) / m.factorial)
        ≤ Real.exp (s ^ 2 / 2) * (((N : ℝ) ^ (m + 1) *
            Real.exp (-(((m : ℝ) + 1) * m / 2) / N) / (m + 1).factorial) *
              s ^ (2 * m) / m.factorial) := by gcongr
      _ = N * ((Real.exp (s ^ 2 / 2) * Real.exp (-(((m : ℝ) + 1) * m / 2) / N)) *
            ((N : ℝ) ^ m * s ^ (2 * m))) / (m.factorial * (m + 1).factorial) := by
          ring
      _ ≤ N * ((Real.exp (s ^ 2) * Real.exp (-(s / r) * m)) *
            ((N : ℝ) ^ m * s ^ (2 * m))) / (m.factorial * (m + 1).factorial) := by
          have hY : 0 ≤ (N : ℝ) ^ m * s ^ (2 * m) := by positivity
          have hD : 0 < (m.factorial : ℝ) * (m + 1).factorial := by positivity
          rw [div_le_div_iff_of_pos_right hD]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hY) hNR.le
      _ = N * Real.exp (s ^ 2) * ((N : ℝ) ^ m * s ^ (2 * m) * Real.exp (-(s / r) * m) /
            (m.factorial * (m + 1).factorial)) := by ring
  calc Real.exp (s ^ 2 / 2) * ∑ m ∈ Finset.range N, (N.choose (m + 1) : ℝ) * s ^ (2 * m) /
        m.factorial
      = ∑ m ∈ Finset.range N, Real.exp (s ^ 2 / 2) *
          ((N.choose (m + 1) : ℝ) * s ^ (2 * m) / m.factorial) := by rw [Finset.mul_sum]
    _ ≤ ∑ m ∈ Finset.range N, N * Real.exp (s ^ 2) *
          (w ^ (2 * m) / (m.factorial * (m + 1).factorial)) := Finset.sum_le_sum hterm
    _ = N * Real.exp (s ^ 2) *
          ∑ m ∈ Finset.range N, w ^ (2 * m) / (m.factorial * (m + 1).factorial) := by
        rw [Finset.mul_sum]
    _ ≤ N * Real.exp (s ^ 2) * (Real.exp (2 * w) / (w * √w)) :=
        mul_le_mul_of_nonneg_left (sum_bessel_le hw0 N) (by positivity)
    _ = N * Real.exp (s ^ 2) * Real.exp (2 * w) / (w * √w) := by ring

/-! ### (d) Edge scale -/

/-- Exponent bookkeeping: with `z = r s`, `δ = s/r`, `w = z e^{-δ/2}`,
`e^{-2z} e^{s²} e^{2w} ≤ e^{zδ²/4}`. -/
theorem exp_edge_exponent_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Real.exp (-(2 * (r * s))) * (Real.exp (s ^ 2) *
        Real.exp (2 * (r * s * Real.exp (-(s / r) / 2))))
      ≤ Real.exp (r * s * (s / r) ^ 2 / 4) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hδ : 0 ≤ s / r / 2 := by positivity
  have hq := exp_neg_le_quadratic hδ
  rw [show -(s / r / 2) = -(s / r) / 2 by ring] at hq
  have hz : 0 ≤ r * s := by positivity
  have h2 : 2 * (r * s * Real.exp (-(s / r) / 2)) ≤ 2 * (r * s * (1 - s / r / 2 + (s / r / 2) ^ 2 / 2)) := by
    gcongr
  have hr' : r ≠ 0 := hr.ne'
  have hid : -(2 * (r * s)) + (s ^ 2 + 2 * (r * s * (1 - s / r / 2 + (s / r / 2) ^ 2 / 2)))
      = r * s * (s / r) ^ 2 / 4 := by
    field_simp; ring
  linarith

/-- **Edge-scale bound**: for `s = σ N^{1/6}`,
`e^{-2√N s} e^{s²/2} Σ_{m<N} C(N,m+1) s^{2m}/m! ≤ σ^{-3/2} e^{σ³/4 + 3σ/4}`, uniformly in `N`. -/
theorem laguerre_mgf_edge_le {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) :
    Real.exp (-(2 * √N * (σ * (N : ℝ) ^ (1 / 6 : ℝ)))) *
      (Real.exp ((σ * (N : ℝ) ^ (1 / 6 : ℝ)) ^ 2 / 2) *
        ∑ m ∈ Finset.range N, (N.choose (m + 1) : ℝ) * (σ * (N : ℝ) ^ (1 / 6 : ℝ)) ^ (2 * m) /
          m.factorial)
      ≤ σ ^ (-(3 / 2 : ℝ)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set q := (N : ℝ) ^ (1 / 6 : ℝ) with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hNR _
  have hq1 : 1 ≤ q := Real.one_le_rpow hN1 (by norm_num)
  have hq6 : q ^ 6 = N := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hNR.le]; norm_num
  have hsqrtN : √(N : ℝ) = q ^ 3 := by
    rw [← hq6, show q ^ 6 = (q ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hs : 0 < σ * q := by positivity
  have hmain := laguerre_mgf_le hN hs
  rw [hsqrtN] at hmain
  rw [hsqrtN]
  have hr0 : (0 : ℝ) < q ^ 3 := by positivity
  have hexp := exp_edge_exponent_le hr0 hs
  have hzδ : q ^ 3 * (σ * q) * (σ * q / q ^ 3) ^ 2 / 4 = σ ^ 3 / 4 := by
    field_simp
  rw [hzδ] at hexp
  set w := q ^ 3 * (σ * q) * Real.exp (-(σ * q / q ^ 3) / 2) with hw
  have hw0 : 0 < w := by positivity
  have hD : σ * q / q ^ 3 = σ / q ^ 2 := by field_simp
  have hDle : σ * q / q ^ 3 ≤ σ := by
    rw [hD, div_le_iff₀ (by positivity)]
    have : 1 ≤ q ^ 2 := one_le_pow₀ hq1
    nlinarith
  have hsqrtw : √w = q ^ 2 * √σ * Real.exp (-(σ * q / q ^ 3) / 4) := by
    rw [Real.sqrt_eq_iff_mul_self_eq hw0.le (by positivity)]
    have hσs : √σ * √σ = σ := Real.mul_self_sqrt hσ.le
    have hee : Real.exp (-(σ * q / q ^ 3) / 4) * Real.exp (-(σ * q / q ^ 3) / 4)
        = Real.exp (-(σ * q / q ^ 3) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hw]
    calc q ^ 3 * (σ * q) * Real.exp (-(σ * q / q ^ 3) / 2)
        = q ^ 4 * (√σ * √σ) *
            (Real.exp (-(σ * q / q ^ 3) / 4) * Real.exp (-(σ * q / q ^ 3) / 4)) := by
          rw [hσs, hee]; ring
      _ = _ := by ring
  have hww : w * √w = σ * √σ * N * Real.exp (-(3 * (σ * q / q ^ 3) / 4)) := by
    have h34 : Real.exp (-(σ * q / q ^ 3) / 2) * Real.exp (-(σ * q / q ^ 3) / 4)
        = Real.exp (-(3 * (σ * q / q ^ 3) / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsqrtw, ← h34, ← hq6, hw]; ring
  have hσpow : σ ^ (-(3 / 2 : ℝ)) = (σ * √σ)⁻¹ := by
    rw [Real.rpow_neg hσ.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hσ, Real.rpow_one, Real.sqrt_eq_rpow]
  have h2 : 2 * q ^ 3 * (σ * q) = 2 * (q ^ 3 * (σ * q)) := by ring
  rw [h2]
  have hσ' : σ * √σ ≠ 0 := by positivity
  have hNne : (N : ℝ) ≠ 0 := hNR.ne'
  calc Real.exp (-(2 * (q ^ 3 * (σ * q)))) * (Real.exp ((σ * q) ^ 2 / 2) *
        ∑ m ∈ Finset.range N, (N.choose (m + 1) : ℝ) * (σ * q) ^ (2 * m) / m.factorial)
      ≤ Real.exp (-(2 * (q ^ 3 * (σ * q)))) *
          (N * Real.exp ((σ * q) ^ 2) * Real.exp (2 * w) / (w * √w)) :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = N / (w * √w) * (Real.exp (-(2 * (q ^ 3 * (σ * q)))) * (Real.exp ((σ * q) ^ 2) *
          Real.exp (2 * w))) := by ring
    _ ≤ N / (w * √w) * Real.exp (σ ^ 3 / 4) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (σ * √σ)⁻¹ * Real.exp (3 * (σ * q / q ^ 3) / 4) * Real.exp (σ ^ 3 / 4) := by
        rw [hww, Real.exp_neg]
        field_simp
    _ ≤ (σ * √σ)⁻¹ * Real.exp (3 * σ / 4) * Real.exp (σ ^ 3 / 4) := by
        gcongr
    _ = σ ^ (-(3 / 2 : ℝ)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4) := by
        rw [hσpow, Real.exp_add]; ring

end MellinAveraging.EdgeBounds

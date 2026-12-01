import MellinAveraging.HermiteBounds.Decay
import MellinAveraging.HermiteBounds.WKB

/-!
# Uniform `n^{-1/12}` bound for the Hermite functions (Krasikov-type)

**Theorem** (`hermiteFun_sq_le`, `abs_hermiteFun_le`): for every `n : ℕ` and `x : ℝ`,

  `ψ_n(x)² ≤ 7 (2n+1)^{-1/6}`,   i.e.   `|ψ_n(x)| ≤ √7 (2n+1)^{-1/12}`,

and hence `|ψ_n(x)| ≤ √7 n^{-1/12}` for `n ≥ 1` (`abs_hermiteFun_le_nat`) and the uniform bound
`|ψ_n(x)| ≤ √7` (`abs_hermiteFun_le_uniform`). The exponent `1/12` is sharp (the edge scaling
`ψ_n(√(2n+1) + s/(√2 n^{1/6})) ≈ 2^{1/4} n^{-1/12} Ai(s)`).

Proof. Put `μ = (2n+1)^{1/6}`, so the turning point is `μ³ = √(2n+1)`.
* `0 ≤ x ≤ μ³`: the monotone WKB Sonin function of `WKB.lean` gives
  `μ² ψ_n(x)⁴ R(0)⁵ ≤ 49 P(0)²`; the values `ψ_n(0)`, `ψ_n'(0)` (one of them vanishes,
  `π(n+1)ψ_n(0)⁴ ≤ 1`, `πψ_n'(0)⁴ ≤ 4n`) give `P(0)² ≤ R(0)⁵`; so `ψ_n(x)² ≤ 7/μ`.
* `x ≥ μ³`: `ψ_n²` is nonincreasing beyond the turning point (`Decay.lean`).
* `x < 0`: parity.
-/

open Real Set Filter Topology

noncomputable section

namespace MellinAveraging.HermiteBounds

open MellinAveraging.Hermite

/-- `μ_n = (2n+1)^{1/6}`; `μ_n³ = √(2n+1)` is the turning point. -/
def edgeMu (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) ^ (1 / 6 : ℝ)

theorem edgeMu_pos (n : ℕ) : 0 < edgeMu n := Real.rpow_pos_of_pos (by positivity) _

theorem edgeMu_pow_six (n : ℕ) : edgeMu n ^ 6 = 2 * (n : ℝ) + 1 := by
  unfold edgeMu
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem edgeMu_pow_three (n : ℕ) : edgeMu n ^ 3 = turningPoint n := by
  unfold turningPoint
  rw [← edgeMu_pow_six, show (6 : ℕ) = 3 * 2 from rfl, pow_mul,
    Real.sqrt_sq (pow_nonneg (edgeMu_pos n).le 3)]

theorem two_le_edgeMu_pow_four {n : ℕ} (hn : 1 ≤ n) : 2 ≤ edgeMu n ^ 4 := by
  have h6 := edgeMu_pow_six n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h12 : (edgeMu n ^ 4) ^ 3 = (2 * (n : ℝ) + 1) ^ 2 := by
    rw [← h6]; ring
  by_contra h
  push Not at h
  have h0 : 0 ≤ edgeMu n ^ 4 := by positivity
  have : (edgeMu n ^ 4) ^ 3 < 2 ^ 3 := pow_lt_pow_left₀ h h0 (by norm_num)
  rw [h12] at this
  nlinarith

/-- The initial value of the WKB Sonin function for `ψ_n`: `Z_c(0) ≤ 1`, i.e.
`P(0)² ≤ R(0)⁵`. -/
theorem wkbP_zero_hermite_sq_le {n : ℕ} (hn : 1 ≤ n) :
    wkbP (edgeMu n) 0 (hermiteFun n 0) (hermiteFunDeriv n 0) ^ 2 ≤
      wkbR (edgeMu n) 0 ^ 5 := by
  set μ := edgeMu n with hμdef
  set u := hermiteFun n 0
  set v := hermiteFunDeriv n 0
  set L : ℝ := 2 * (n : ℝ) + 1 with hL
  have h6 : μ ^ 6 = L := edgeMu_pow_six n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL1 : 3 ≤ L := by rw [hL]; linarith
  have hR0 : wkbR μ 0 = L + 2 * μ ^ 2 := by unfold wkbR; rw [h6]; ring
  have hRL : L ≤ wkbR μ 0 := by rw [hR0]; nlinarith [sq_nonneg μ]
  have hR1 : 1 ≤ wkbR μ 0 := by linarith
  have hP : wkbP μ 0 u v = (L * wkbR μ 0 ^ 2 + wkbR μ 0 / 2) * u ^ 2 + wkbR μ 0 ^ 2 * v ^ 2 := by
    unfold wkbP wkbA; rw [h6]; ring
  have huv : u * v = 0 := hermiteFun_zero_mul_deriv n
  have hpi := Real.pi_gt_three
  rcases mul_eq_zero.1 huv with hu | hv
  · -- `ψ_n(0) = 0`: `P(0)² = R⁴ v⁴`, `v⁴ ≤ 4n/π ≤ L ≤ R`
    rw [hP, hu]
    have hv4 := hermiteFunDeriv_zero_pow_four_le n
    have hv4' : v ^ 4 ≤ wkbR μ 0 := by
      have : π * v ^ 4 ≤ 4 * n := hv4
      have hv0 : 0 ≤ v ^ 4 := by positivity
      nlinarith
    have hR4 : 0 ≤ wkbR μ 0 ^ 4 := by positivity
    calc ((L * wkbR μ 0 ^ 2 + wkbR μ 0 / 2) * 0 ^ 2 + wkbR μ 0 ^ 2 * v ^ 2) ^ 2
        = wkbR μ 0 ^ 4 * v ^ 4 := by ring
      _ ≤ wkbR μ 0 ^ 4 * wkbR μ 0 := mul_le_mul_of_nonneg_left hv4' hR4
      _ = wkbR μ 0 ^ 5 := by ring
  · -- `ψ_n'(0) = 0`: `P(0)² ≤ R⁴ (L + 1/2)² u⁴ ≤ R⁴ L ≤ R⁵`
    rw [hP, hv]
    have hu4 := hermiteFun_zero_pow_four_le n
    have hu0 : 0 ≤ u ^ 4 := by positivity
    have hcoef : L * wkbR μ 0 ^ 2 + wkbR μ 0 / 2 ≤ wkbR μ 0 ^ 2 * (L + 1 / 2) := by
      nlinarith
    have hcoef0 : 0 ≤ L * wkbR μ 0 ^ 2 + wkbR μ 0 / 2 :=
      add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
    -- `(L + 1/2)² u⁴ ≤ L`
    have hkey : (L + 1 / 2) ^ 2 * u ^ 4 ≤ L := by
      have hnp : 0 < π * ((n : ℝ) + 1) := by positivity
      have h1 : (L + 1 / 2) ^ 2 ≤ L * (π * ((n : ℝ) + 1)) := by
        rw [hL]
        nlinarith [mul_le_mul_of_nonneg_right hpi.le
          (by positivity : (0 : ℝ) ≤ (2 * (n : ℝ) + 1) * ((n : ℝ) + 1))]
      have h2 : (L + 1 / 2) ^ 2 * u ^ 4 * (π * ((n : ℝ) + 1)) ≤ (L + 1 / 2) ^ 2 := by
        have : (L + 1 / 2) ^ 2 * u ^ 4 * (π * ((n : ℝ) + 1)) =
            (L + 1 / 2) ^ 2 * (π * ((n : ℝ) + 1) * u ^ 4) := by ring
        rw [this]
        calc (L + 1 / 2) ^ 2 * (π * ((n : ℝ) + 1) * u ^ 4) ≤ (L + 1 / 2) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hu4 (sq_nonneg _)
          _ = (L + 1 / 2) ^ 2 := mul_one _
      exact le_of_mul_le_mul_right (h2.trans h1) hnp
    calc ((L * wkbR μ 0 ^ 2 + wkbR μ 0 / 2) * u ^ 2 + wkbR μ 0 ^ 2 * 0 ^ 2) ^ 2
        = (L * wkbR μ 0 ^ 2 + wkbR μ 0 / 2) ^ 2 * u ^ 4 := by ring
      _ ≤ (wkbR μ 0 ^ 2 * (L + 1 / 2)) ^ 2 * u ^ 4 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcoef0 hcoef 2) hu0
      _ = wkbR μ 0 ^ 4 * ((L + 1 / 2) ^ 2 * u ^ 4) := by ring
      _ ≤ wkbR μ 0 ^ 4 * L := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ ≤ wkbR μ 0 ^ 4 * wkbR μ 0 := mul_le_mul_of_nonneg_left hRL (by positivity)
      _ = wkbR μ 0 ^ 5 := by ring

/-- The bound on `[0, √(2n+1)]` for `n ≥ 1`. -/
theorem hermiteFun_sq_le_of_mem {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ turningPoint n) : hermiteFun n x ^ 2 ≤ 7 / edgeMu n := by
  have hμ0 := edgeMu_pos n
  have hμ4 := two_le_edgeMu_pow_four hn
  have hy' : ∀ t, HasDerivAt (hermiteFunDeriv n) ((t ^ 2 - edgeMu n ^ 6) * hermiteFun n t) t := by
    intro t; rw [edgeMu_pow_six]
    convert hasDerivAt_hermiteFunDeriv n t using 2; ring
  have hb := wkb_bound hμ0 hμ4 (hasDerivAt_hermiteFun n) hy' hx0
    (by rw [edgeMu_pow_three]; exact hx1)
  have hP := wkbP_zero_hermite_sq_le hn
  have hR0 : 0 < wkbR (edgeMu n) 0 ^ 5 := pow_pos (wkbR_zero_pos hμ0) 5
  -- `μ² ψ⁴ ≤ 49`
  have h49 : edgeMu n ^ 2 * hermiteFun n x ^ 4 ≤ 49 := by
    have : edgeMu n ^ 2 * hermiteFun n x ^ 4 * wkbR (edgeMu n) 0 ^ 5 ≤
        49 * wkbR (edgeMu n) 0 ^ 5 := hb.trans (by linarith)
    exact le_of_mul_le_mul_right this hR0
  have hsq : (edgeMu n * hermiteFun n x ^ 2) ^ 2 ≤ 7 ^ 2 := by
    calc (edgeMu n * hermiteFun n x ^ 2) ^ 2 = edgeMu n ^ 2 * hermiteFun n x ^ 4 := by ring
      _ ≤ 49 := h49
      _ = 7 ^ 2 := by norm_num
  have h7 : edgeMu n * hermiteFun n x ^ 2 ≤ 7 :=
    (sq_le_sq₀ (mul_nonneg hμ0.le (sq_nonneg _)) (by norm_num)).1 hsq
  rw [le_div_iff₀ hμ0]
  linarith

/-- **Uniform bound**: `ψ_n(x)² ≤ 7 / (2n+1)^{1/6}` for all `n`, `x`. -/
theorem hermiteFun_sq_le_div (n : ℕ) (x : ℝ) : hermiteFun n x ^ 2 ≤ 7 / edgeMu n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `ψ_0(x)² = π^{-1/2} e^{-x²} ≤ 1 ≤ 7`
    have hμ : edgeMu 0 = 1 := by simp [edgeMu]
    rw [hμ]
    have h : hermiteFun 0 x ^ 2 = (√π)⁻¹ * Real.exp (-(x ^ 2)) := by
      simp only [hermiteFun, He_zero, mul_one]
      rw [mul_pow, hfConst_zero_sq, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [h]
    have h1 : (√π)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (Real.sqrt_pos.2 Real.pi_pos)]
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have h2 : Real.exp (-(x ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    have h3 : 0 ≤ (√π)⁻¹ := by positivity
    nlinarith [Real.exp_pos (-(x ^ 2))]
  · have hn1 : 1 ≤ n := hn
    have key : ∀ t, 0 ≤ t → hermiteFun n t ^ 2 ≤ 7 / edgeMu n := by
      intro t ht
      rcases le_total t (turningPoint n) with h | h
      · exact hermiteFun_sq_le_of_mem hn1 ht h
      · exact (hermiteFun_sq_le_turning n h).trans
          (hermiteFun_sq_le_of_mem hn1 (turningPoint_nonneg n) le_rfl)
    rcases le_total 0 x with h | h
    · exact key x h
    · rw [← hermiteFun_neg_sq]; exact key (-x) (by linarith)

/-- **Krasikov-type uniform bound**: `ψ_n(x)² ≤ 7 (2n+1)^{-1/6}`. -/
theorem hermiteFun_sq_le (n : ℕ) (x : ℝ) :
    hermiteFun n x ^ 2 ≤ 7 * (2 * (n : ℝ) + 1) ^ (-(1 / 6 : ℝ)) := by
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  exact hermiteFun_sq_le_div n x

/-- **Krasikov-type uniform bound**: `|ψ_n(x)| ≤ √7 (2n+1)^{-1/12}`. -/
theorem abs_hermiteFun_le (n : ℕ) (x : ℝ) :
    |hermiteFun n x| ≤ √7 * (2 * (n : ℝ) + 1) ^ (-(1 / 12 : ℝ)) := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  have e : (√7 * (2 * (n : ℝ) + 1) ^ (-(1 / 12 : ℝ))) ^ 2 =
      7 * (2 * (n : ℝ) + 1) ^ (-(1 / 6 : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [e]
  exact hermiteFun_sq_le n x

/-- **Krasikov's bound** `|ψ_n(x)| ≲ n^{-1/12}` (explicit constant `√7`), for `n ≥ 1`. -/
theorem abs_hermiteFun_le_nat {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |hermiteFun n x| ≤ √7 * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
  refine (abs_hermiteFun_le n x).trans ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (2 * (n : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 12 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hn' (by linarith) (by norm_num)
  exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)

/-- Uniform boundedness: `|ψ_n(x)| ≤ √7` for all `n`, `x`. -/
theorem abs_hermiteFun_le_uniform (n : ℕ) (x : ℝ) : |hermiteFun n x| ≤ √7 := by
  refine (abs_hermiteFun_le n x).trans ?_
  have : (2 * (n : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      (by norm_num)
  calc √7 * (2 * (n : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ √7 * 1 :=
        mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
    _ = √7 := mul_one _

theorem edgeMu_sq (n : ℕ) : edgeMu n ^ 2 = (2 * (n : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  unfold edgeMu
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem hermiteFun_zero_sq_le_one (x : ℝ) : hermiteFun 0 x ^ 2 ≤ 1 := by
  have h : hermiteFun 0 x ^ 2 = (√π)⁻¹ * Real.exp (-(x ^ 2)) := by
    simp only [hermiteFun, He_zero, mul_one]
    rw [mul_pow, hfConst_zero_sq, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [h]
  have h1 : (√π)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (Real.sqrt_pos.2 Real.pi_pos)]
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have h2 : Real.exp (-(x ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have h3 : 0 ≤ (√π)⁻¹ := by positivity
  nlinarith [Real.exp_pos (-(x ^ 2))]

/-- **WKB envelope in the oscillatory region**: for `x² ≤ 2n+1`,

  `(2n+1-x²)² ψ_n(x)⁴ ≤ 2n+1 + 2(2n+1)^{1/3} - x²`,

i.e. `ψ_n(x)² ≤ √(2n+1+2(2n+1)^{1/3}-x²) / (2n+1-x²)`, which is `≈ (2n+1-x²)^{-1/2}` in the
bulk (the semiclassical amplitude, with constant `1` in place of `2/π`). -/
theorem hermiteFun_envelope (n : ℕ) {x : ℝ} (hx : x ^ 2 ≤ 2 * (n : ℝ) + 1) :
    (2 * (n : ℝ) + 1 - x ^ 2) ^ 2 * hermiteFun n x ^ 4 ≤
      2 * (n : ℝ) + 1 + 2 * (2 * (n : ℝ) + 1) ^ (1 / 3 : ℝ) - x ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_add, Real.one_rpow, mul_one] at hx ⊢
    have h0 := hermiteFun_zero_sq_le_one x
    have hx0 := sq_nonneg x
    have hq : (1 - x ^ 2) ^ 2 ≤ 1 := by nlinarith
    have h4 : hermiteFun 0 x ^ 4 ≤ 1 := by
      have : hermiteFun 0 x ^ 4 = (hermiteFun 0 x ^ 2) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (hermiteFun 0 x)]
    nlinarith [mul_le_mul hq h4 (by positivity) (by norm_num : (0 : ℝ) ≤ 1)]
  · have hn1 : 1 ≤ n := hn
    have hμ0 := edgeMu_pos n
    have hμ4 := two_le_edgeMu_pow_four hn1
    have h6 := edgeMu_pow_six n
    have h2 := edgeMu_sq n
    have hy' : ∀ t, HasDerivAt (hermiteFunDeriv n)
        ((t ^ 2 - edgeMu n ^ 6) * hermiteFun n t) t := by
      intro t; rw [edgeMu_pow_six]
      convert hasDerivAt_hermiteFunDeriv n t using 2; ring
    -- reduce to `x ≥ 0` by parity
    have key : ∀ t, 0 ≤ t → t ^ 2 ≤ 2 * (n : ℝ) + 1 →
        (2 * (n : ℝ) + 1 - t ^ 2) ^ 2 * hermiteFun n t ^ 4 ≤
          2 * (n : ℝ) + 1 + 2 * (2 * (n : ℝ) + 1) ^ (1 / 3 : ℝ) - t ^ 2 := by
      intro t ht0 ht2
      have ht1 : t ≤ edgeMu n ^ 3 := by
        rw [edgeMu_pow_three, turningPoint]
        exact (le_abs_self t).trans (Real.abs_le_sqrt ht2)
      have hb := wkb_G_bound hμ0 hμ4 (hasDerivAt_hermiteFun n) hy' ht0 ht1
      have hP := wkbP_zero_hermite_sq_le hn1
      have hR0 := wkbR_zero_pos hμ0
      have ht6 : t ^ 2 ≤ edgeMu n ^ 6 := by rw [h6]; exact ht2
      have hRt := wkbR_pos hμ0 ht6
      -- `G² y⁴ ≤ R⁵`
      have hGy : wkbG (edgeMu n) t ^ 2 * hermiteFun n t ^ 4 ≤ wkbR (edgeMu n) t ^ 5 := by
        have h1 : wkbG (edgeMu n) t ^ 2 * hermiteFun n t ^ 4 * wkbR (edgeMu n) 0 ^ 5 ≤
            wkbR (edgeMu n) t ^ 5 * wkbR (edgeMu n) 0 ^ 5 := by
          refine hb.trans ?_
          rw [mul_comm (wkbR (edgeMu n) t ^ 5)]
          exact mul_le_mul_of_nonneg_right hP (pow_pos hRt 5).le
        exact le_of_mul_le_mul_right h1 (pow_pos hR0 5)
      -- `G ≥ q R²`
      set q := edgeMu n ^ 6 - t ^ 2 with hq
      have hq0 : 0 ≤ q := by rw [hq]; linarith
      have hGq : q * wkbR (edgeMu n) t ^ 2 ≤ wkbG (edgeMu n) t := by
        unfold wkbG
        have : 0 ≤ wkbR (edgeMu n) t / 2 := by linarith
        have : 0 ≤ 5 * t ^ 2 / 4 := by positivity
        rw [hq]; linarith
      have hGq2 : (q * wkbR (edgeMu n) t ^ 2) ^ 2 ≤ wkbG (edgeMu n) t ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hq0 (sq_nonneg _)) hGq 2
      have h3 : wkbR (edgeMu n) t ^ 4 * (q ^ 2 * hermiteFun n t ^ 4) ≤
          wkbR (edgeMu n) t ^ 4 * wkbR (edgeMu n) t := by
        calc wkbR (edgeMu n) t ^ 4 * (q ^ 2 * hermiteFun n t ^ 4)
            = (q * wkbR (edgeMu n) t ^ 2) ^ 2 * hermiteFun n t ^ 4 := by ring
          _ ≤ wkbG (edgeMu n) t ^ 2 * hermiteFun n t ^ 4 :=
              mul_le_mul_of_nonneg_right hGq2 (by positivity)
          _ ≤ wkbR (edgeMu n) t ^ 5 := hGy
          _ = wkbR (edgeMu n) t ^ 4 * wkbR (edgeMu n) t := by ring
      have h4 := le_of_mul_le_mul_left h3 (pow_pos hRt 4)
      have eq1 : q = 2 * (n : ℝ) + 1 - t ^ 2 := by rw [hq, h6]
      have eq2 : wkbR (edgeMu n) t = 2 * (n : ℝ) + 1 + 2 * (2 * (n : ℝ) + 1) ^ (1 / 3 : ℝ) - t ^ 2 := by
        unfold wkbR; rw [h6, h2]
      rw [eq1, eq2] at h4
      exact h4
    rcases le_total 0 x with h | h
    · exact key x h hx
    · have := key (-x) (by linarith) (by rw [neg_sq]; exact hx)
      rw [neg_sq, show hermiteFun n (-x) ^ 4 = (hermiteFun n (-x) ^ 2) ^ 2 by ring,
        hermiteFun_neg_sq, show (hermiteFun n x ^ 2) ^ 2 = hermiteFun n x ^ 4 by ring] at this
      exact this

end MellinAveraging.HermiteBounds

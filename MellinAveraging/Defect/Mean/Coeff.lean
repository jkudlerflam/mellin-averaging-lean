import MellinAveraging.Defect.Mean.Defs

/-!
# The minor-kernel coefficients are `e^{-kq/(2L)}` up to `O(kq(k+q)/L²)` (App. A.2, (A.7))

With `L = r + k`:
* `abs_minorUpperCoeff_sub_exp_le`: `|c_q - e^{-kq/(2L)}| ≤ kq(k+q)/(2(r+1-q)L)` for `1 ≤ q ≤ r`;
* `abs_minorLowerCoeff_sub_exp_le`: `|d_p - e^{-kp/(2L)}| ≤ kp(k+p)/(2(r+1)L)`;
* `minorUpperCoeff_le_one`, `minorLowerCoeff_le_one`.
Both follow from the two-sided factorial-ratio bounds of `Minors/FactorialRatio.lean` and
`|e^{-x} - e^{-y}| ≤ |x - y|` for `x, y ≥ 0`.
-/

open Real
open MellinAveraging.Literature

noncomputable section

namespace MellinAveraging.Defect.Mean

/-- `|e^{-x} - e^{-y}| ≤ |x - y|` for `x, y ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge hxy)
  have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by linarith [Real.add_one_le_exp (-(y - x))]
  have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  rw [h2]
  nlinarith

theorem minorUpperCoeff_le_one {r k q : ℕ} (hq : q ≤ r) : minorUpperCoeff r (r + k) q ≤ 1 := by
  rw [Minors.minorUpperCoeff_eq hq]
  refine (Minors.dFac_neg_ratio_le hq).trans (Real.exp_le_one_iff.2 ?_)
  rw [neg_nonpos]; positivity

theorem minorLowerCoeff_le_one (r k p : ℕ) : minorLowerCoeff r (r + k) p ≤ 1 := by
  rw [Minors.minorLowerCoeff_eq]
  refine (Minors.dFac_nat_ratio_le p r k).trans (Real.exp_le_one_iff.2 ?_)
  rw [neg_nonpos]; positivity

/-- Upper coefficient: `|c_q - e^{-kq/(2L)}| ≤ kq(k+q)/(2(r+1-q)L)`, `L = r + k`. -/
theorem abs_minorUpperCoeff_sub_exp_le {r k q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ r) :
    |minorUpperCoeff r (r + k) q - Real.exp (-((k : ℝ) * q / (2 * ((r : ℝ) + k))))| ≤
      (k : ℝ) * q * (k + q) / (2 * ((r : ℝ) + 1 - q) * ((r : ℝ) + k)) := by
  rw [Minors.minorUpperCoeff_eq hq]
  have hup := Minors.dFac_neg_ratio_le (k := k) hq
  have hlo := Minors.exp_le_dFac_neg_ratio (k := k) hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hA : (0 : ℝ) < (r : ℝ) - q + 1 := by linarith
  have hB : (0 : ℝ) < (r : ℝ) + k := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  set x := (k : ℝ) * q / (2 * ((r : ℝ) + k)) with hx
  set y := (k : ℝ) * q / (2 * ((r : ℝ) - q + 1)) with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hxy : x ≤ y := by
    rw [hx, hy]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  have hd := abs_exp_neg_sub_exp_neg_le hx0 hy0
  rw [abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x)] at hd
  have hd' := (abs_le.1 hd).2
  have hR : |Minors.dFac (-(q : ℤ)) (r + k) / Minors.dFac (-(q : ℤ)) r - Real.exp (-x)| ≤
      y - x := by
    rw [abs_le]; constructor <;> linarith
  refine hR.trans ?_
  have hA0 : (r : ℝ) - q + 1 ≠ 0 := hA.ne'
  have hB0 : (r : ℝ) + k ≠ 0 := hB.ne'
  have e : y - x = (k : ℝ) * q * (k + q - 1) / (2 * ((r : ℝ) - q + 1) * ((r : ℝ) + k)) := by
    rw [hx, hy]; field_simp; ring
  rw [e, show (r : ℝ) + 1 - q = (r : ℝ) - q + 1 by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : 0 ≤ (k : ℝ) * q := by positivity
  nlinarith

/-- Lower coefficient: `|d_p - e^{-kp/(2L)}| ≤ kp(k+p)/(2(r+1)L)`, `L = r + k`. -/
theorem abs_minorLowerCoeff_sub_exp_le (r k p : ℕ) :
    |minorLowerCoeff r (r + k) p - Real.exp (-((k : ℝ) * p / (2 * ((r : ℝ) + k))))| ≤
      (k : ℝ) * p * (k + p) / (2 * ((r : ℝ) + 1) * ((r : ℝ) + k)) := by
  rw [Minors.minorLowerCoeff_eq]
  have hup := Minors.dFac_nat_ratio_le p r k
  have hlo := Minors.exp_le_dFac_nat_ratio p r k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rcases Nat.eq_zero_or_pos (r + k) with h0 | hpos
  · have hk : k = 0 := by omega
    subst hk
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, add_zero] at hup hlo ⊢
    rw [show Minors.dFac (p : ℤ) r / Minors.dFac (p : ℤ) r = 1 from
      div_self (Minors.dFac_nat_pos p r).ne']
    simp
  have hB : (0 : ℝ) < (r : ℝ) + k := by exact_mod_cast hpos
  set x₀ := (k : ℝ) * p / (2 * ((r : ℝ) + k)) with hx₀
  set x₁ := (k : ℝ) * p / (2 * ((r : ℝ) + k + p)) with hx₁
  set y := (k : ℝ) * p / (2 * ((r : ℝ) + 1)) with hy
  have hx₀0 : 0 ≤ x₀ := by positivity
  have hx₁0 : 0 ≤ x₁ := by positivity
  have hy0 : 0 ≤ y := by positivity
  have h10 : x₁ ≤ x₀ := by
    rw [hx₁, hx₀]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h0y : x₀ ≤ y := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [hx₀, hy]
    · rw [hx₀, hy]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
            linarith)
  have hd1 := abs_exp_neg_sub_exp_neg_le hx₁0 hx₀0
  rw [abs_sub_comm x₁ x₀, abs_of_nonneg (by linarith : 0 ≤ x₀ - x₁)] at hd1
  set E := (k : ℝ) * p * (k + p) / (2 * ((r : ℝ) + 1) * ((r : ℝ) + k)) with hE
  have hB0 : (r : ℝ) + k ≠ 0 := hB.ne'
  have hC0 : (r : ℝ) + k + p ≠ 0 := by positivity
  have hD0 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hE1 : x₀ - x₁ ≤ E := by
    have e : x₀ - x₁ = (k : ℝ) * p * p / (2 * ((r : ℝ) + k) * ((r : ℝ) + k + p)) := by
      rw [hx₀, hx₁]; field_simp; ring
    rw [e, hE, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (k : ℝ) * p := by positivity
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have h1 : (p : ℝ) * ((r : ℝ) + 1) ≤ (k + p) * ((r : ℝ) + k + p) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (k : ℝ) * p * (2 * ((r : ℝ) + k)))
    nlinarith [mul_nonneg this hp0, mul_nonneg (mul_nonneg this hp0) hk0,
      mul_nonneg (mul_nonneg this hp0) hr0, mul_nonneg (mul_nonneg this hp0) hp0,
      mul_nonneg (mul_nonneg (mul_nonneg this hp0) hp0) hk0,
      mul_nonneg (mul_nonneg (mul_nonneg this hp0) hk0) hk0,
      mul_nonneg (mul_nonneg (mul_nonneg this hp0) hr0) hk0,
      mul_nonneg (mul_nonneg (mul_nonneg this hp0) hr0) hp0,
      mul_nonneg (mul_nonneg (mul_nonneg this hp0) hr0) hr0,
      mul_nonneg (mul_nonneg (mul_nonneg this hk0) hr0) hr0,
      mul_nonneg (mul_nonneg (mul_nonneg this hk0) hk0) hr0,
      mul_nonneg (mul_nonneg (mul_nonneg this hk0) hk0) hk0,
      mul_nonneg (mul_nonneg (mul_nonneg this hk0) hk0) hp0, mul_nonneg this hk0,
      mul_nonneg (mul_nonneg this hk0) hr0, mul_nonneg (mul_nonneg this hk0) hp0]
  have hE2 : y - x₀ ≤ E := by
    have e : y - x₀ = (k : ℝ) * p * (k - 1) / (2 * ((r : ℝ) + 1) * ((r : ℝ) + k)) := by
      rw [hy, hx₀]; field_simp; ring
    rw [e, hE]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ (k : ℝ) * p := by positivity
    nlinarith [mul_nonneg this hp0, mul_nonneg (mul_nonneg this hp0) hk0,
      mul_nonneg (mul_nonneg this hp0) hr0, mul_nonneg (mul_nonneg this hk0) hk0,
      mul_nonneg (mul_nonneg this hk0) hr0, mul_nonneg this hk0, mul_nonneg this hr0,
      mul_nonneg (mul_nonneg (mul_nonneg this hp0) hk0) hk0,
      mul_nonneg (mul_nonneg (mul_nonneg this hp0) hk0) hr0,
      mul_nonneg (mul_nonneg (mul_nonneg this hp0) hr0) hr0,
      mul_nonneg (mul_nonneg (mul_nonneg this hk0) hk0) hk0,
      mul_nonneg (mul_nonneg (mul_nonneg this hk0) hk0) hr0,
      mul_nonneg (mul_nonneg (mul_nonneg this hk0) hr0) hr0,
      mul_nonneg (mul_nonneg (mul_nonneg this hp0) hp0) hk0,
      mul_nonneg (mul_nonneg (mul_nonneg this hp0) hp0) hr0, mul_nonneg (mul_nonneg this hp0) hp0]
  rw [abs_le]
  constructor
  · have hd2 := abs_exp_neg_sub_exp_neg_le hx₀0 hy0
    rw [abs_sub_comm x₀ y, abs_of_nonneg (by linarith : 0 ≤ y - x₀)] at hd2
    have := (abs_le.1 hd2).2
    linarith
  · rw [abs_le] at hd1
    linarith [hd1.2]

end MellinAveraging.Defect.Mean

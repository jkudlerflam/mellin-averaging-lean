import MellinAveraging.I5Compare.CouplingDefs

/-!
# Elementary inequalities for the Gamma/Gauss window

Helper file for `GammaGauss.lean`.  For each of the four explicit couplings
`T(t)` (with derivative `d = T'(t)`) we verify the sign of

    Λ = (x - 1) log T - T + log d - (x - 1/2) log x + x + t²/2,     x = J,

which by `GammaGaussStirling` controls `g_J(T(t)) T'(t)` against `φ(t)`:

* `elem_UR` (`t ≥ 0`, `T = x + √x t + (1 + t²)/2`):           `Λ ≤ 0`;
* `elem_LR` (`t ≥ 0`, `T = x + √x t - 1`):                     `Λ ≥ 1/(12 x)`;
* `elem_UL` (`t ≤ 0`, `T = x exp((1 + 1/x) t/√x)`):            `Λ ≥ 1/(12 x)`;
* `elem_LL` (`t ≤ 0`, `T = x + √x t - 4 > 0`):                 `Λ ≤ 0`.
-/

open Real

namespace MellinAveraging.I5Compare

/-- `z - z²/2 ≤ log (1 + z)` for `z ≥ 0`. -/
lemma sub_sq_div_two_le_log_one_add {z : ℝ} (hz : 0 ≤ z) : z - z ^ 2 / 2 ≤ Real.log (1 + z) := by
  have h := Real.le_log_one_add_of_nonneg hz
  have : z - z ^ 2 / 2 ≤ 2 * z / (z + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hz (sq_nonneg z)]
  linarith

/-- `log (1 + z) ≤ z - z²/2` for `-1 < z ≤ 0`. -/
lemma log_one_add_le_sub_sq_div_two {z : ℝ} (hz1 : -1 < z) (hz : z ≤ 0) :
    Real.log (1 + z) ≤ z - z ^ 2 / 2 := by
  set p := -z with hp_def
  have hp : 0 ≤ p := by linarith
  have hp1 : p < 1 := by linarith
  have hw : 0 ≤ p / (1 - p) := div_nonneg hp (by linarith)
  have h := Real.le_log_one_add_of_nonneg hw
  have e : 1 + p / (1 - p) = (1 + z)⁻¹ := by
    have : (1 : ℝ) - p ≠ 0 := by linarith
    have : (1 : ℝ) + z ≠ 0 := by linarith
    field_simp
    linarith
  rw [e, Real.log_inv] at h
  have e2 : 2 * (p / (1 - p)) / (p / (1 - p) + 2) = 2 * p / (2 - p) := by
    have : (1 : ℝ) - p ≠ 0 := by linarith
    have : (2 : ℝ) - p ≠ 0 := by linarith
    have : p / (1 - p) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [e2] at h
  have : p + p ^ 2 / 2 ≤ 2 * p / (2 - p) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hp (sq_nonneg p)]
  nlinarith

/-- `z - z²/2 + 2 z³ ≤ log (1 + z)` for `-1/2 ≤ z ≤ 0`. -/
lemma log_one_add_ge_cubic {z : ℝ} (hz1 : -1 / 2 ≤ z) (hz : z ≤ 0) :
    z - z ^ 2 / 2 + 2 * z ^ 3 ≤ Real.log (1 + z) := by
  have hz' : |(-z)| < 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hz' 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add] at h
  rw [abs_of_nonneg (by linarith : 0 ≤ -z)] at h
  have h2 := (abs_le.1 h).1
  have hb : (-z) ^ (2 + 1) / (1 - -z) ≤ 2 * (-z) ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ (-z) ^ 3 := pow_nonneg (by linarith) 3
    norm_num
    nlinarith
  norm_num at h2 hb
  nlinarith

/-- `exp (-q) ≤ 1 - q + q²/2 - q³/9` for `0 ≤ q ≤ 1`. -/
lemma exp_neg_le_cubic {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.exp (-q) ≤ 1 - q + q ^ 2 / 2 - q ^ 3 / 9 := by
  have habs : |(-q)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hq]; exact hq1
  have h := Real.exp_bound habs (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  rw [abs_of_nonneg hq] at h
  have h2 := (abs_le.1 h).2
  have : q ^ 4 ≤ q ^ 3 := by
    have : q ^ 4 = q ^ 3 * q := by ring
    rw [this]; exact mul_le_of_le_one_right (pow_nonneg hq 3) hq1
  nlinarith [pow_nonneg hq 3]

/-- `exp w ≤ 1 + w + w²` for `w ≤ 0`. -/
lemma exp_le_one_add_add_sq_of_nonpos {w : ℝ} (hw : w ≤ 0) :
    Real.exp w ≤ 1 + w + w ^ 2 := by
  rcases le_total (-1) w with hw1 | hw1
  · have habs : |w| ≤ 1 := by rw [abs_of_nonpos hw]; linarith
    have h := Real.exp_bound habs (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    have h2 := (abs_le.1 h).2
    rw [abs_of_nonpos hw] at h2
    have : (-w) ^ 3 ≤ w ^ 2 := by
      have : (-w) ^ 3 = w ^ 2 * (-w) := by ring
      rw [this]; exact mul_le_of_le_one_right (sq_nonneg w) (by linarith)
    nlinarith [sq_nonneg w]
  · have : Real.exp w ≤ 1 := Real.exp_le_one_iff.2 hw
    nlinarith

/-- **UR**: `t ≥ 0`, `T = x + √x t + (1+t²)/2`, `T' = √x + t`: `Λ ≤ 0`. -/
lemma elem_UR {x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) :
    (x - 1) * Real.log (x + √x * t + (1 + t ^ 2) / 2) - (x + √x * t + (1 + t ^ 2) / 2)
      + Real.log (√x + t) - (x - 1 / 2) * Real.log x + x + t ^ 2 / 2 ≤ 0 := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < √x := Real.sqrt_pos.2 hx0
  have hs2 : √x ^ 2 = x := Real.sq_sqrt hx0.le
  set s := √x with hs_def
  set y := x + s * t + (1 + t ^ 2) / 2 with hy_def
  have hy : 0 < y := by positivity
  have hd : 0 < s + t := by linarith
  have hlogs : Real.log s = Real.log x / 2 := by rw [hs_def, Real.log_sqrt hx0.le]
  have h1 : Real.log (s + t) + Real.log s ≤ Real.log y := by
    rw [← Real.log_mul hd.ne' hs.ne']
    apply Real.log_le_log (by positivity)
    nlinarith [sq_nonneg t]
  set u := t / s with hu_def
  have hu : 0 ≤ u := by positivity
  have hyx : y / x = 1 + u + u ^ 2 / 2 + 1 / (2 * x) := by
    rw [hy_def, hu_def, ← hs2]
    field_simp
    ring
  have h2 : Real.log y - Real.log x ≤ u + 1 / (2 * x) := by
    rw [← Real.log_div hy.ne' hx0.ne', Real.log_le_iff_le_exp (by positivity), hyx, Real.exp_add]
    have e1 := Real.quadratic_le_exp_of_nonneg hu
    have e2 := Real.add_one_le_exp (1 / (2 * x))
    have e3 : 1 ≤ Real.exp u := Real.one_le_exp hu
    have hpos : 0 ≤ 1 / (2 * x) := by positivity
    have e4 : 1 * (1 / (2 * x)) ≤ Real.exp u * (1 / (2 * x)) := mul_le_mul_of_nonneg_right e3 hpos
    calc 1 + u + u ^ 2 / 2 + 1 / (2 * x) ≤ Real.exp u * (1 + 1 / (2 * x)) := by nlinarith
      _ ≤ Real.exp u * Real.exp (1 / (2 * x)) := by
        gcongr; linarith
  have h3 : x * (Real.log y - Real.log x) ≤ s * t + 1 / 2 := by
    have := mul_le_mul_of_nonneg_left h2 hx0.le
    have e : x * (u + 1 / (2 * x)) = s * t + 1 / 2 := by
      rw [hu_def, ← hs2]; field_simp
    linarith
  have hyeq : y = x + s * t + (1 + t ^ 2) / 2 := hy_def
  nlinarith

/-- **LR**: `t ≥ 0`, `T = x + √x t - 1`, `T' = √x`: `Λ ≥ 1/(12 x)`. -/
lemma elem_LR {x t : ℝ} (hx : 5 ≤ x) (ht : 0 ≤ t) :
    1 / (12 * x) ≤ (x - 1) * Real.log (x + √x * t - 1) - (x + √x * t - 1)
      + Real.log √x - (x - 1 / 2) * Real.log x + x + t ^ 2 / 2 := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < √x := Real.sqrt_pos.2 hx0
  have hs2 : √x ^ 2 = x := Real.sq_sqrt hx0.le
  have hlogs : Real.log √x = Real.log x / 2 := Real.log_sqrt hx0.le
  set s := √x with hs_def
  set y := x + s * t - 1 with hy_def
  have hy : 0 < y := by nlinarith [mul_nonneg hs.le ht]
  set e := 1 / x with he_def
  have hxe : x * e = 1 := by rw [he_def]; field_simp
  have he0 : 0 < e := by positivity
  have he5 : e ≤ 1 / 5 := by rw [he_def]; rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  set z := y / x - 1 with hz_def
  have hz1 : 1 + z = y / x := by ring
  have hlog : Real.log y = Real.log x + Real.log (1 + z) := by
    rw [hz1, Real.log_div hy.ne' hx0.ne']; ring
  have hyz : y = x * (1 + z) := by rw [hz1]; field_simp
  have hzt : t = s * (z + e) := by
    rw [hz_def, hy_def, he_def]
    field_simp
    rw [← hs2]; ring
  have ht2 : t ^ 2 = x * (z + e) ^ 2 := by rw [hzt, mul_pow, hs2]
  have hzlow : -e ≤ z := by
    have : 0 ≤ s * t := mul_nonneg hs.le ht
    have : z + e = s * t * e := by
      rw [hz_def, hy_def, he_def]; field_simp; ring
    nlinarith
  -- Λ = (x - 1) log(1+z) - x z + x (z+e)²/2
  have hΛ : (x - 1) * Real.log y - y + Real.log s - (x - 1 / 2) * Real.log x + x + t ^ 2 / 2
      = (x - 1) * Real.log (1 + z) - x * z + x * (z + e) ^ 2 / 2 := by
    rw [hlog, hlogs, ht2, hyz]; ring
  rw [hΛ]
  have hexp : x * (z + e) ^ 2 / 2 = x * z ^ 2 / 2 + z + e / 2 := by
    have : x * (z + e) ^ 2 = x * z ^ 2 + 2 * z * (x * e) + e * (x * e) := by ring
    rw [this, hxe]; ring
  have h12 : 1 / (12 * x) = e / 12 := by rw [he_def]; field_simp
  rw [hexp, h12]
  rcases le_total 0 z with hz | hz
  · have hf := sub_sq_div_two_le_log_one_add hz
    have := mul_le_mul_of_nonneg_left hf (by linarith : (0 : ℝ) ≤ x - 1)
    nlinarith [sq_nonneg z]
  · have hf := log_one_add_ge_cubic (z := z) (by linarith) hz
    have := mul_le_mul_of_nonneg_left hf (by linarith : (0 : ℝ) ≤ x - 1)
    have hz3 : -e ^ 3 ≤ z ^ 3 := by
      have hq : 0 ≤ z ^ 2 - z * e + e ^ 2 := by nlinarith [sq_nonneg (z - e / 2)]
      have := mul_nonneg (by linarith : 0 ≤ z + e) hq
      nlinarith
    have ha := mul_le_mul_of_nonneg_left hz3 (by linarith : (0 : ℝ) ≤ x - 1)
    have hb : x * e ^ 3 = e ^ 2 := by
      have : x * e ^ 3 = (x * e) * e ^ 2 := by ring
      rw [this, hxe, one_mul]
    have hc : 0 ≤ e ^ 3 := pow_nonneg he0.le 3
    have hd : e ^ 2 ≤ e / 5 := by nlinarith
    linarith [sq_nonneg z]

/-- **LL**: `t ≤ 0`, `T = x + √x t - 4 > 0`, `T' = √x`: `Λ ≤ 0`. -/
lemma elem_LL {x t : ℝ} (hx : 1 ≤ x) (ht : t ≤ 0) (hy : 0 < x + √x * t - 4) :
    (x - 1) * Real.log (x + √x * t - 4) - (x + √x * t - 4)
      + Real.log √x - (x - 1 / 2) * Real.log x + x + t ^ 2 / 2 ≤ 0 := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < √x := Real.sqrt_pos.2 hx0
  have hs2 : √x ^ 2 = x := Real.sq_sqrt hx0.le
  have hlogs : Real.log √x = Real.log x / 2 := Real.log_sqrt hx0.le
  set s := √x with hs_def
  set y := x + s * t - 4 with hy_def
  set e := 1 / x with he_def
  have hxe : x * e = 1 := by rw [he_def]; field_simp
  have he0 : 0 < e := by positivity
  set z := y / x - 1 with hz_def
  have hz1 : 1 + z = y / x := by ring
  have hlog : Real.log y = Real.log x + Real.log (1 + z) := by
    rw [hz1, Real.log_div hy.ne' hx0.ne']; ring
  have hyz : y = x * (1 + z) := by rw [hz1]; field_simp
  have hzt : t = s * (z + 4 * e) := by
    rw [hz_def, hy_def, he_def]
    field_simp
    rw [← hs2]; ring
  have ht2 : t ^ 2 = x * (z + 4 * e) ^ 2 := by rw [hzt, mul_pow, hs2]
  have hzm1 : -1 < z := by
    have : 0 < 1 + z := by rw [hz1]; positivity
    linarith
  have hz0 : z ≤ -4 * e := by
    have : s * t ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨hs.le, ht⟩)
    have : z + 4 * e = s * t * e := by
      rw [hz_def, hy_def, he_def]; field_simp; ring
    nlinarith
  have hΛ : (x - 1) * Real.log y - y + Real.log s - (x - 1 / 2) * Real.log x + x + t ^ 2 / 2
      = (x - 1) * Real.log (1 + z) - x * z + x * (z + 4 * e) ^ 2 / 2 := by
    rw [hlog, hlogs, ht2, hyz]; ring
  rw [hΛ]
  have hexp : x * (z + 4 * e) ^ 2 / 2 = x * z ^ 2 / 2 + 4 * z + 8 * e := by
    have : x * (z + 4 * e) ^ 2 = x * z ^ 2 + 8 * z * (x * e) + 16 * e * (x * e) := by ring
    rw [this, hxe]; ring
  rw [hexp]
  have hf := log_one_add_le_sub_sq_div_two hzm1 (by linarith)
  have := mul_le_mul_of_nonneg_left hf (by linarith : (0 : ℝ) ≤ x - 1)
  have hzz : z * (z + 1) ≤ 0 := mul_nonpos_iff.2 (Or.inr ⟨by linarith, by linarith⟩)
  nlinarith

/-- Core estimate for **UL**: for `w ≤ 0` and `x ≥ 200`,
`x (e^w - 1 - w - w²/2) + w² ≤ 1/(2x)`. -/
lemma elem_UL_core {x w : ℝ} (hx : 200 ≤ x) (hw : w ≤ 0) :
    x * (Real.exp w - 1 - w - w ^ 2 / 2) + w ^ 2 ≤ 1 / (2 * x) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨q, rfl⟩ : ∃ q, w = -q := ⟨-w, by ring⟩
  have hq : 0 ≤ q := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = 1 / x := ⟨_, rfl⟩
  have hxe : x * e = 1 := by rw [he]; field_simp
  have he0 : 0 < e := by rw [he]; positivity
  have he200 : e ≤ 1 / 200 := by
    rw [he, div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have h2x : 1 / (2 * x) = e / 2 := by rw [he]; field_simp
  rw [h2x]
  have hsq : (-q) ^ 2 = q ^ 2 := by ring
  rw [hsq]
  rcases le_total q 1 with hq1 | hq1
  · have h := exp_neg_le_cubic hq hq1
    have h1 : x * (Real.exp (-q) - 1 - -q - q ^ 2 / 2) ≤ x * (-(q ^ 3 / 9)) :=
      mul_le_mul_of_nonneg_left (by linarith) hx0.le
    rcases le_total 9 (x * q) with hxq | hxq
    · have : q ^ 2 * (9 - x * q) ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨sq_nonneg q, by linarith⟩)
      have : x * (-(q ^ 3 / 9)) = -(q ^ 2 * (x * q)) / 9 := by ring
      linarith
    · have hq9 : q ≤ 9 * e := by
        have e1 : q = (x * q) * e := by
          have : (x * q) * e = q * (x * e) := by ring
          rw [this, hxe, mul_one]
        have e2 : (x * q) * e ≤ 9 * e := mul_le_mul_of_nonneg_right hxq he0.le
        linarith
      have h3 : q ^ 2 ≤ 81 * e ^ 2 := by
        have := mul_le_mul hq9 hq9 hq (by linarith)
        nlinarith
      have h4 : 0 ≤ x * q ^ 3 := by positivity
      have h5 : e * e ≤ 1 / 200 * e := mul_le_mul_of_nonneg_right he200 he0.le
      have : x * (-(q ^ 3 / 9)) = -(x * q ^ 3) / 9 := by ring
      nlinarith
  · have h1 : Real.exp (-q) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 := Real.exp_neg_one_lt_d9
    have h3 : 0 ≤ 63 / 100 - q + 495 / 1000 * q ^ 2 := by nlinarith [sq_nonneg (q - 100 / 99)]
    have h4 : x * (Real.exp (-q) - 1 - -q - q ^ 2 / 2) ≤ x * (37 / 100 - 1 + q - q ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by norm_num at h2; linarith) hx0.le
    have h5 := mul_nonneg hx0.le h3
    have h6 : 0 ≤ q ^ 2 * (5 / 1000 * x - 1) := mul_nonneg (sq_nonneg q) (by linarith)
    have : x * (37 / 100 - 1 + q - q ^ 2 / 2) + q ^ 2
        = -(x * (63 / 100 - q + 495 / 1000 * q ^ 2)) - q ^ 2 * (5 / 1000 * x - 1) := by ring
    linarith

/-- Quadratic comparison for **UL**: `x w² - 2 w² ≤ x w²/a²` with `a = 1 + 1/x`. -/
lemma elem_UL_quad {x w : ℝ} (hx : 200 ≤ x) :
    x * w ^ 2 - 2 * w ^ 2 ≤ x * w ^ 2 / (1 + 1 / x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = 1 / x := ⟨_, rfl⟩
  rw [← he]
  have hxe : x * e = 1 := by rw [he]; field_simp
  have he0 : 0 < e := by rw [he]; positivity
  rw [le_div_iff₀ (by positivity)]
  have : (x * w ^ 2 - 2 * w ^ 2) * (1 + e) ^ 2
      = w ^ 2 * (x + 2 * (x * e) + (x * e) * e - 2 - 4 * e - 2 * e ^ 2) := by ring
  rw [this, hxe]
  nlinarith [mul_nonneg (sq_nonneg w) he0.le, mul_nonneg (sq_nonneg w) (sq_nonneg e)]

/-- Log comparison for **UL**: `1/(2x) + 1/(12x) ≤ log(1 + 1/x)`. -/
lemma elem_UL_log {x : ℝ} (hx : 200 ≤ x) :
    1 / (2 * x) + 1 / (12 * x) ≤ Real.log (1 + 1 / x) := by
  have hx0 : 0 < x := by linarith
  have ha : 0 < 1 + 1 / x := by positivity
  have h := Real.one_sub_inv_le_log_of_pos ha
  have e1 : 1 - (1 + 1 / x)⁻¹ = 1 / (x + 1) := by field_simp; ring
  have e2 : 1 / (2 * x) + 1 / (12 * x) ≤ 1 / (x + 1) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith
  linarith

/-- **UL**: `t ≤ 0`, `T = x exp((1 + 1/x) t/√x)`, `T' = T (1 + 1/x)/√x`: `Λ ≥ 1/(12 x)`. -/
lemma elem_UL {x t : ℝ} (hx : 200 ≤ x) (ht : t ≤ 0) :
    1 / (12 * x) ≤ (x - 1) * Real.log (x * Real.exp ((1 + 1 / x) * t / √x))
      - x * Real.exp ((1 + 1 / x) * t / √x)
      + Real.log (x * Real.exp ((1 + 1 / x) * t / √x) * ((1 + 1 / x) / √x))
      - (x - 1 / 2) * Real.log x + x + t ^ 2 / 2 := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < √x := Real.sqrt_pos.2 hx0
  have hs2 : √x ^ 2 = x := Real.sq_sqrt hx0.le
  have hlogs : Real.log √x = Real.log x / 2 := Real.log_sqrt hx0.le
  have hlog := elem_UL_log hx
  have hquad := elem_UL_quad (w := (1 + 1 / x) * t / √x) hx
  have ha : 0 < 1 + 1 / x := by positivity
  generalize 1 + 1 / x = a at ha hlog hquad ⊢
  generalize √x = s at hs hs2 hlogs hquad ⊢
  have hw : a * t / s ≤ 0 :=
    div_nonpos_iff.2 (Or.inr ⟨mul_nonpos_iff.2 (Or.inl ⟨ha.le, ht⟩), hs.le⟩)
  have ht2 : t ^ 2 = x * (a * t / s) ^ 2 / a ^ 2 := by
    rw [← hs2]; field_simp
  have hcore := elem_UL_core hx hw
  generalize a * t / s = w at hw ht2 hcore hquad ⊢
  have hlogT : Real.log (x * Real.exp w) = Real.log x + w := by
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlogd : Real.log (x * Real.exp w * (a / s)) = Real.log x + w + Real.log a - Real.log s := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hx0.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_div ha.ne' hs.ne']
    ring
  rw [hlogT, hlogd, hlogs, ht2]
  linarith

end MellinAveraging.I5Compare

import Mathlib
import MellinAveraging.WhiteNoiseLimit.CornerSize

/-!
# Elementary geometry of the rank windows (§4.2)

For a rank window `(y₀, y₀ + W]`, `W = √y`, `y ∈ [y₀/2, 2y₀]`, of the edge coordinate:

* `rankWindow_ranks`: the ranks `L = edgeRank x` of the window points lie below the top rank
  `L_r = edgeRank (y₀ + W)`, with `L_r ≤ 2L`, `L_r - L ≤ 4 L_r^{2/3}`, and their edges
  `y_{L+1}` lie in `[y₀, y₀ + W + 1]`.
* `rankWindow_logb`: `|log₂ L_r - edgeU y₀| ≤ 8/√y₀`, `log₂ L ≤ log₂ L_r ≤ log₂ L + 1`.
* `rankEdge_sub_ySite_le`: the edge region of depth `D ≤ L/4` has length `≤ 2 D L^{-1/3}`.
* `rankWindow_band`: if the window sits inside the band `k` with margins `W`, `2W`, every near
  site `y_{L-dd}`, `dd < D`, is in band `k`, and `rankBand L = k`.
* `exceptional_band_interval`: for `y₀` in the smooth window `[edgeY (u-w), edgeY (u+w)]`, off one
  exceptional interval of length `3W` the window around `y₀` sits inside one band, of scale
  `≥ k - 1`.
-/

noncomputable section

namespace MellinAveraging.WhiteNoiseLimit.CornerModel

open MellinAveraging.CornerPhase

/-! ### Helpers -/

lemma geom_rpow_three_halves {a : ℝ} (ha : 0 ≤ a) : a ^ ((3 : ℝ) / 2) = Real.sqrt a ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

lemma geom_cbrt_cube {a : ℝ} (ha : 0 ≤ a) : (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

lemma geom_rpow_two_thirds {a : ℝ} (ha : 0 ≤ a) : a ^ ((2 : ℝ) / 3) = (a ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

/-- The common setup of a rank window, in the variables `s = √(2y₀/3)`, `t = √(2(y₀+W)/3)`. -/
lemma geom_window_st {y y₀ W : ℝ} {Lr : ℕ} (hy₀ : (2 : ℝ) ^ 20 ≤ y₀) (hy : y ≤ 2 * y₀)
    (hy' : y₀ ≤ 2 * y) (hW : W = Real.sqrt y) (hLr : Lr = EdgeWindow.edgeRank (y₀ + W)) :
    0 ≤ W ∧ W ^ 2 ≤ 2 * y₀ ∧
    800 ≤ Real.sqrt (2 * y₀ / 3) ∧ Real.sqrt (2 * y₀ / 3) ^ 2 = 2 * y₀ / 3 ∧
    Real.sqrt (2 * (y₀ + W) / 3) ^ 2 = 2 * (y₀ + W) / 3 ∧
    Real.sqrt (2 * y₀ / 3) ≤ Real.sqrt (2 * (y₀ + W) / 3) ∧
    W ≤ 2 * Real.sqrt (2 * y₀ / 3) ∧
    Real.sqrt (2 * (y₀ + W) / 3) ≤ Real.sqrt (2 * y₀ / 3) + 2 / 3 ∧
    (2 * y₀ / 3) ^ ((3 : ℝ) / 2) = Real.sqrt (2 * y₀ / 3) ^ 3 ∧
    (2 * (y₀ + W) / 3) ^ ((3 : ℝ) / 2) = Real.sqrt (2 * (y₀ + W) / 3) ^ 3 ∧
    (Lr : ℝ) ≤ Real.sqrt (2 * (y₀ + W) / 3) ^ 3 ∧
    Real.sqrt (2 * (y₀ + W) / 3) ^ 3 < (Lr : ℝ) + 1 := by
  have hy₀' : (1048576 : ℝ) ≤ y₀ := by norm_num at hy₀; linarith
  have hyn : 0 ≤ y := by linarith
  have hW0 : 0 ≤ W := by rw [hW]; exact Real.sqrt_nonneg _
  have hW2 : W ^ 2 ≤ 2 * y₀ := by rw [hW, Real.sq_sqrt hyn]; exact hy
  set s := Real.sqrt (2 * y₀ / 3) with hs
  set t := Real.sqrt (2 * (y₀ + W) / 3) with ht
  have hs2 : s ^ 2 = 2 * y₀ / 3 := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = 2 * (y₀ + W) / 3 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs800 : 800 ≤ s := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hs0 ?_
    rw [hs2]
    have e : (800 : ℝ) ^ 2 = 640000 := by norm_num
    rw [e]
    linarith
  have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
  have hWs : W ≤ 2 * s := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have e : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
    rw [e, hs2]
    linarith
  have hts : t ≤ s + 2 / 3 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have e : (s + 2 / 3) ^ 2 = s ^ 2 + 4 / 3 * s + 4 / 9 := by ring
    rw [e, ht2, hs2]
    linarith
  have hsP : (2 * y₀ / 3) ^ ((3 : ℝ) / 2) = s ^ 3 := geom_rpow_three_halves (by positivity)
  have htP : (2 * (y₀ + W) / 3) ^ ((3 : ℝ) / 2) = t ^ 3 := geom_rpow_three_halves (by positivity)
  have hfl : (Lr : ℝ) ≤ t ^ 3 ∧ t ^ 3 < (Lr : ℝ) + 1 := by
    rw [hLr, EdgeWindow.edgeRank, htP]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  exact ⟨hW0, hW2, hs800, hs2, ht2, hst, hWs, hts, hsP, htP, hfl.1, hfl.2⟩

/-- `t³ - s³ ≤ (t² - s²)(t + s)` for `0 ≤ s ≤ t`. -/
lemma geom_cube_sub_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    t ^ 3 - s ^ 3 ≤ (t ^ 2 - s ^ 2) * (t + s) := by
  have h1 : 0 ≤ t - s := by linarith
  have h2 : 0 ≤ t * s := mul_nonneg (hs.trans hst) hs
  have e : (t ^ 2 - s ^ 2) * (t + s) - (t ^ 3 - s ^ 3) = t * s * (t - s) := by ring
  linarith [mul_nonneg h2 h1]

/-! ### 1. The ranks of a window -/

/-- `L_r - L ≤ 4 L_r^{2/3}` in the variables `s ≤ z ≤ t`. -/
lemma geom_rank_spread {s t z W : ℝ} {L Lr : ℕ} (hs800 : 800 ≤ s) (hst : s ≤ t)
    (hs2t2 : t ^ 2 - s ^ 2 = 2 * W / 3) (hWs : W ≤ 2 * s)
    (hLrt : (Lr : ℝ) ≤ t ^ 3) (htLr : t ^ 3 < (Lr : ℝ) + 1) (hsz : s ^ 3 ≤ z ^ 3)
    (hzL : z ^ 3 < (L : ℝ) + 1) :
    (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3) := by
  have hLr0 : (0 : ℝ) ≤ Lr := Nat.cast_nonneg _
  have hr0 : 0 ≤ (Lr : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hr3 : ((Lr : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = Lr := geom_cbrt_cube hLr0
  rw [geom_rpow_two_thirds hLr0]
  set r := (Lr : ℝ) ^ ((1 : ℝ) / 3) with hr
  have hs0 : 0 ≤ s := by linarith
  have ht800 : 800 ≤ t := le_trans hs800 hst
  have ht0 : 0 ≤ t := by linarith
  have ht3 : (800 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht800 3
  have e800 : (800 : ℝ) ^ 3 = 512000000 := by norm_num
  rw [e800] at ht3
  have htr : 9 / 10 * t ≤ r := by
    refine le_of_pow_le_pow_left₀ three_ne_zero hr0 ?_
    have e : (9 / 10 * t) ^ 3 = 729 / 1000 * t ^ 3 := by ring
    rw [e, hr3]
    linarith
  have hrr : 81 / 100 * t ^ 2 ≤ r ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) htr 2
    have e : (9 / 10 * t) ^ 2 = 81 / 100 * t ^ 2 := by ring
    linarith
  have hdiff : t ^ 3 - s ^ 3 ≤ 8 / 3 * t ^ 2 := by
    have hc := geom_cube_sub_le hs0 hst
    rw [hs2t2] at hc
    have h1 : 2 * W / 3 * (t + s) ≤ 4 * s / 3 * (2 * t) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 : s * t ≤ t * t := mul_le_mul_of_nonneg_right hst ht0
    have e1 : 4 * s / 3 * (2 * t) = 8 / 3 * (s * t) := by ring
    have e2 : t * t = t ^ 2 := by ring
    linarith
  have ht2' : (2 : ℝ) ≤ t ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num) ht800 2
    have e : (800 : ℝ) ^ 2 = 640000 := by norm_num
    linarith
  linarith

/-- **The ranks of a rank window.** For `y₀ ≥ 2^{20}`, `W = √y`, `y ∈ [y₀/2, 2y₀]`, the top rank
`L_r = edgeRank (y₀ + W)` and the rank `L = edgeRank x` of a window point `x ∈ (y₀, y₀ + W]`. -/
theorem rankWindow_ranks {y y₀ W x : ℝ} {L Lr : ℕ} (hy₀ : (2 : ℝ) ^ 20 ≤ y₀) (hy : y ≤ 2 * y₀)
    (hy' : y₀ ≤ 2 * y) (hW : W = Real.sqrt y) (hLr : Lr = EdgeWindow.edgeRank (y₀ + W))
    (hx : x ∈ Set.Ioc y₀ (y₀ + W)) (hL : L = EdgeWindow.edgeRank x) :
    L ≤ Lr ∧ (Lr : ℝ) ≤ 2 * L ∧ (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3) ∧
      y₀ ≤ EdgeWindow.rankEdge L ∧ EdgeWindow.rankEdge L ≤ y₀ + W + 1 ∧
      (2 * y₀ / 3) ^ ((3 : ℝ) / 2) - 1 ≤ L ∧ (Lr : ℝ) ≤ (2 * (y₀ + W) / 3) ^ ((3 : ℝ) / 2) := by
  obtain ⟨hW0, hW2, hs800, hs2, ht2, hst, hWs, hts, hsP, htP, hLrt, htLr⟩ :=
    geom_window_st hy₀ hy hy' hW hLr
  set s := Real.sqrt (2 * y₀ / 3) with hs
  set t := Real.sqrt (2 * (y₀ + W) / 3) with ht
  obtain ⟨hx1, hx2⟩ := hx
  have hy₀' : (1048576 : ℝ) ≤ y₀ := by norm_num at hy₀; linarith
  have hx3 : (3 : ℝ) ≤ x := by linarith
  set z := Real.sqrt (2 * x / 3) with hz
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hsz : s ≤ z := Real.sqrt_le_sqrt (by linarith)
  have hzt : z ≤ t := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 ≤ s := by linarith
  have hzP : (2 * x / 3) ^ ((3 : ℝ) / 2) = z ^ 3 := geom_rpow_three_halves (by linarith)
  have hLz : (L : ℝ) ≤ z ^ 3 ∧ z ^ 3 < (L : ℝ) + 1 := by
    rw [hL, EdgeWindow.edgeRank, hzP]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have hs3z : s ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hs0 hsz 3
  have hz3t : z ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hz0 hzt 3
  -- `L ≤ L_r`
  have h1 : L ≤ Lr := by
    rw [hL, hLr, EdgeWindow.edgeRank, EdgeWindow.edgeRank, hzP, htP]
    exact Nat.floor_le_floor hz3t
  -- `L_r ≤ 2 L`
  have h2 : (Lr : ℝ) ≤ 2 * L := by
    have ht3 : t ^ 3 ≤ (s + 2 / 3) ^ 3 := pow_le_pow_left₀ (by linarith) hts 3
    have hcube : (s + 2 / 3) ^ 3 ≤ 2 * s ^ 3 - 2 := by
      have e : (s + 2 / 3) ^ 3 = s ^ 3 + 2 * s ^ 2 + 4 / 3 * s + 8 / 27 := by ring
      have h3 : 0 ≤ (s - 800) * s ^ 2 := mul_nonneg (by linarith) (by positivity)
      have h4 : 0 ≤ (s - 800) * s := mul_nonneg (by linarith) hs0
      have e3 : (s - 800) * s ^ 2 = s ^ 3 - 800 * s ^ 2 := by ring
      have e4 : (s - 800) * s = s ^ 2 - 800 * s := by ring
      linarith
    linarith [hLz.2]
  -- `L_r - L ≤ 4 L_r^{2/3}`
  have h3 : (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3) :=
    geom_rank_spread hs800 hst (by rw [hs2, ht2]; ring) hWs hLrt htLr hs3z hLz.2
  -- the edge of `L`
  obtain ⟨hE1, hE2⟩ := EdgeWindow.rankEdge_edgeRank_sub_le hx3
  have hneg : (2 * x / 3) ^ (-(1 : ℝ) / 2) ≤ 1 / 2 := by
    rw [neg_div, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, ← hz, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [← hL] at hE1 hE2
  refine ⟨h1, h2, h3, by linarith, by linarith, ?_, ?_⟩
  · rw [hsP]; linarith [hLz.2]
  · rw [htP]; exact hLrt

/-! ### 2. The centre of a window -/

/-- **The logarithmic centre of a rank window**: `|log₂ L_r - edgeU y₀| ≤ 8/√y₀`. -/
theorem rankWindow_logb_centre {y y₀ W : ℝ} {Lr : ℕ} (hy₀ : (2 : ℝ) ^ 20 ≤ y₀) (hy : y ≤ 2 * y₀)
    (hy' : y₀ ≤ 2 * y) (hW : W = Real.sqrt y) (hLr : Lr = EdgeWindow.edgeRank (y₀ + W)) :
    |Real.logb 2 Lr - EdgeWindow.edgeU y₀| ≤ 8 / Real.sqrt y₀ := by
  obtain ⟨hW0, hW2, hs800, hs2, ht2, hst, hWs, hts, hsP, htP, hLrt, htLr⟩ :=
    geom_window_st hy₀ hy hy' hW hLr
  set s := Real.sqrt (2 * y₀ / 3) with hs
  set t := Real.sqrt (2 * (y₀ + W) / 3) with ht
  have hy₀' : (1048576 : ℝ) ≤ y₀ := by norm_num at hy₀; linarith
  have hs0 : 0 < s := by linarith
  set q := Real.sqrt y₀ with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  have hq2 : q ^ 2 = y₀ := Real.sq_sqrt (by linarith)
  have hWq : W ≤ 3 / 2 * q := by nlinarith
  have hsq : s ^ 2 = 2 / 3 * q ^ 2 := by rw [hs2, hq2]; ring
  have hqs : q ≤ 5 / 4 * s := by nlinarith
  set P := s ^ 3 with hP
  have hP0 : 0 < P := by positivity
  have hs3 : (800 : ℝ) ^ 3 ≤ P := pow_le_pow_left₀ (by norm_num) hs800 3
  have hPt : P ≤ t ^ 3 := pow_le_pow_left₀ hs0.le hst 3
  have hLr1 : P / 2 ≤ (Lr : ℝ) := by linarith
  have hLr0 : (0 : ℝ) < Lr := by linarith
  -- `edgeU y₀ = log₂ P`
  have hU : EdgeWindow.edgeU y₀ = Real.logb 2 P := by
    rw [EdgeWindow.edgeU, ← hs2, hP, Real.logb_pow, Real.logb_pow]
    push_cast; ring
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl0 : (0 : ℝ) < Real.log 2 := by linarith
  -- the natural-log deviation
  have hup : Real.log Lr - Real.log P ≤ 4 / q := by
    rw [← Real.log_div hLr0.ne' hP0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hLr0 hP0)).trans ?_
    rw [div_sub_one hP0.ne', div_le_div_iff₀ hP0 hq0]
    have hc := geom_cube_sub_le hs0.le hst
    have hts2 : t ^ 2 - s ^ 2 = 2 * W / 3 := by rw [hs2, ht2]; ring
    rw [hts2] at hc
    -- `(L_r - P) q ≤ (t³ - s³) q ≤ (2W/3)(t+s) q ≤ q² (2s + 2/3) ≤ 4 s³`
    have h1 : ((Lr : ℝ) - P) * q ≤ 2 * W / 3 * (t + s) * q :=
      mul_le_mul_of_nonneg_right (by linarith) hq0.le
    have h2 : 2 * W / 3 * (t + s) * q ≤ q * (2 * s + 2 / 3) * q := by
      apply mul_le_mul_of_nonneg_right _ hq0.le
      exact mul_le_mul (by linarith) (by linarith) (by positivity) hq0.le
    have h3 : q * (2 * s + 2 / 3) * q = 2 / 3 * (3 / 2 * s ^ 2) * (3 * s + 1) := by
      have : q * (2 * s + 2 / 3) * q = q ^ 2 * (2 * s + 2 / 3) := by ring
      rw [this, show q ^ 2 = 3 / 2 * s ^ 2 by rw [hsq]; ring]; ring
    have h4 : 2 / 3 * (3 / 2 * s ^ 2) * (3 * s + 1) ≤ 4 * P := by
      rw [hP]; nlinarith
    linarith
  have hlo : Real.log P - Real.log Lr ≤ 4 / q := by
    rw [← Real.log_div hP0.ne' hLr0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hP0 hLr0)).trans ?_
    rw [div_sub_one hLr0.ne', div_le_div_iff₀ hLr0 hq0]
    have h1 : (P - Lr) * q ≤ 1 * q := mul_le_mul_of_nonneg_right (by linarith) hq0.le
    have h2 : q ≤ 2 * P := by
      have : s ≤ P := by
        rw [hP]; nlinarith
      linarith
    linarith
  rw [hU, abs_le]
  have hdiv : Real.logb 2 Lr - Real.logb 2 P = (Real.log Lr - Real.log P) / Real.log 2 := by
    unfold Real.logb; ring
  rw [hdiv]
  have h8 : 4 / q / Real.log 2 ≤ 8 / q := by
    rw [div_le_iff₀ hl0]
    have : 4 / q = 8 / q * (1 / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hl2.le (by positivity)
  constructor
  · rw [le_div_iff₀ hl0]
    have : -(8 / q) * Real.log 2 ≤ -(4 / q) := by
      have := (div_le_iff₀ hl0).1 h8
      linarith
    linarith
  · rw [div_le_iff₀ hl0]
    have := (div_le_iff₀ hl0).1 h8
    linarith

/-- **The window ranks within one octave**: `log₂ L ≤ log₂ L_r ≤ log₂ L + 1`. -/
theorem rankWindow_logb {y y₀ W x : ℝ} {L Lr : ℕ} (hy₀ : (2 : ℝ) ^ 20 ≤ y₀) (hy : y ≤ 2 * y₀)
    (hy' : y₀ ≤ 2 * y) (hW : W = Real.sqrt y) (hLr : Lr = EdgeWindow.edgeRank (y₀ + W))
    (hx : x ∈ Set.Ioc y₀ (y₀ + W)) (hL : L = EdgeWindow.edgeRank x) :
    |Real.logb 2 Lr - EdgeWindow.edgeU y₀| ≤ 8 / Real.sqrt y₀ ∧
      Real.logb 2 L ≤ Real.logb 2 Lr ∧ Real.logb 2 Lr ≤ Real.logb 2 L + 1 := by
  obtain ⟨h1, h2, -, -, -, h6, -⟩ := rankWindow_ranks hy₀ hy hy' hW hLr hx hL
  obtain ⟨-, -, hs800, -, -, -, -, -, -, -, -, -⟩ := geom_window_st hy₀ hy hy' hW hLr
  have hsP : (2 * y₀ / 3) ^ ((3 : ℝ) / 2) = Real.sqrt (2 * y₀ / 3) ^ 3 :=
    geom_rpow_three_halves (by norm_num at hy₀; linarith)
  have hs3 : (800 : ℝ) ^ 3 ≤ Real.sqrt (2 * y₀ / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hs800 3
  have hL0 : (0 : ℝ) < L := by rw [hsP] at h6; linarith
  have hLLr : (L : ℝ) ≤ Lr := Nat.cast_le.2 h1
  refine ⟨rankWindow_logb_centre hy₀ hy hy' hW hLr,
    Real.logb_le_logb_of_le (by norm_num) hL0 hLLr, ?_⟩
  calc Real.logb 2 Lr ≤ Real.logb 2 (2 * L) :=
        Real.logb_le_logb_of_le (by norm_num) (hL0.trans_le hLLr) h2
    _ = Real.logb 2 L + 1 := by
        rw [Real.logb_mul (by norm_num) hL0.ne', Real.logb_self_eq_one (by norm_num)]; ring

/-! ### 3. The edge region of a rank -/

/-- **The edge region of depth `D`**: `y_{L+1} - y_{L-D+1} ≤ 2 D L^{-1/3}` for `4D ≤ L`. -/
theorem rankEdge_sub_ySite_le {L D : ℕ} (_hD : 1 ≤ D) (hDL : 4 * D ≤ L) :
    EdgeWindow.rankEdge L - CorrelatedDiag.ySite (L - D) ≤ 2 * D * (L : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hDL' : D ≤ L := by omega
  have hcast : ((L - D : ℕ) : ℝ) = (L : ℝ) - D := Nat.cast_sub hDL'
  have hDLr : 4 * (D : ℝ) ≤ L := by exact_mod_cast hDL
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  unfold EdgeWindow.rankEdge CorrelatedDiag.ySite
  rw [hcast]
  have ha0 : (0 : ℝ) ≤ (L : ℝ) - D + 1 := by linarith
  have hb0 : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  rw [geom_rpow_two_thirds ha0, geom_rpow_two_thirds hb0, neg_div, Real.rpow_neg hL0]
  set α := ((L : ℝ) - D + 1) ^ ((1 : ℝ) / 3) with hα
  set β := ((L : ℝ) + 1) ^ ((1 : ℝ) / 3) with hβ
  set ℓ := (L : ℝ) ^ ((1 : ℝ) / 3) with hℓ
  have hα3 : α ^ 3 = (L : ℝ) - D + 1 := geom_cbrt_cube ha0
  have hβ3 : β ^ 3 = (L : ℝ) + 1 := geom_cbrt_cube hb0
  have hℓ3 : ℓ ^ 3 = L := geom_cbrt_cube hL0
  have hα0 : 0 ≤ α := by positivity
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hαβ : α ≤ β := Real.rpow_le_rpow ha0 (by linarith) (by norm_num)
  have hℓα : ℓ ≤ 2 * α := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
    rw [mul_pow, hα3, hℓ3]; nlinarith
  have hLpos : (0 : ℝ) < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; omega
    · exact_mod_cast h
  have hℓpos : 0 < ℓ := Real.rpow_pos_of_pos hLpos _
  -- `(3/2) α (β² - α²) ≤ β³ - α³ = D`
  have key : 3 / 2 * α * (β ^ 2 - α ^ 2) ≤ D := by
    have hD : (D : ℝ) = β ^ 3 - α ^ 3 := by rw [hα3, hβ3]; ring
    rw [hD]
    have h1 : 0 ≤ β - α := by linarith
    have h2 : 0 ≤ β ^ 2 - α * β / 2 - α ^ 2 / 2 := by nlinarith
    nlinarith [mul_nonneg h1 h2]
  have hsq : 0 ≤ β ^ 2 - α ^ 2 := by nlinarith
  rw [← mul_sub, le_mul_inv_iff₀ hℓpos]
  have : 3 / 2 * (β ^ 2 - α ^ 2) * ℓ ≤ 3 / 2 * (β ^ 2 - α ^ 2) * (2 * α) :=
    mul_le_mul_of_nonneg_left hℓα (by positivity)
  nlinarith

/-! ### 4. Band constancy on a window -/

/-- **Band constancy**: a rank `L` with edge in `[y₀, y₀ + W + 1]` and edge region of depth `D`
of length `≤ W`, inside a window with margins `W`, `2W` in the band `k`, has all its near sites
in the band `k`, and `rankBand L = k`. -/
theorem rankWindow_band {k L D : ℕ} {y₀ W : ℝ} (hk : 1 ≤ k)
    (hlo : (2 : ℝ) ^ ((8 * k) ^ 3) + W ≤ y₀) (hhi : y₀ + 2 * W < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3))
    (hW : 1 ≤ W) (hL1 : y₀ ≤ EdgeWindow.rankEdge L) (hL2 : EdgeWindow.rankEdge L ≤ y₀ + W + 1)
    (hDL : D ≤ L) (hedge : EdgeWindow.rankEdge L - CorrelatedDiag.ySite (L - D) ≤ W) :
    (∀ dd : Fin D, (2 : ℝ) ^ ((8 * k) ^ 3) ≤ CorrelatedDiag.ySite (L - 1 - dd) ∧
        CorrelatedDiag.ySite (L - 1 - dd) < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3)) ∧ rankBand L = k := by
  have heL : EdgeWindow.rankEdge L = CorrelatedDiag.ySite L := rfl
  refine ⟨fun dd => ?_, ?_⟩
  · have hdd := dd.isLt
    have hge : CorrelatedDiag.ySite (L - D) ≤ CorrelatedDiag.ySite (L - 1 - dd) :=
      ySite_le_ySite (by omega)
    have hle : CorrelatedDiag.ySite (L - 1 - dd) ≤ CorrelatedDiag.ySite L :=
      ySite_le_ySite (by omega)
    rw [← heL] at hle
    exact ⟨by linarith, by linarith⟩
  · exact bandScale_eq_of_mem hk (by linarith) (by linarith)

/-! ### 5. The exceptional interval of the smooth window -/

lemma geom_band_succ (j : ℕ) : 16 * (2 : ℝ) ^ ((8 * j) ^ 3) ≤ (2 : ℝ) ^ ((8 * (j + 1)) ^ 3) := by
  have hn : (8 * j) ^ 3 + 4 ≤ (8 * (j + 1)) ^ 3 := by
    have e : (8 * (j + 1)) ^ 3 = (8 * j) ^ 3 + (1536 * j ^ 2 + 1536 * j + 512) := by ring
    rw [e]
    exact Nat.add_le_add_left (le_add_left (by norm_num)) _
  calc 16 * (2 : ℝ) ^ ((8 * j) ^ 3) = (2 : ℝ) ^ ((8 * j) ^ 3 + 4) := by rw [pow_add]; ring
    _ ≤ _ := two_pow_mono hn

lemma geom_band_conclusion {m k : ℕ} {y₀ W : ℝ} (hm : 1 ≤ m) (hW : 0 ≤ W)
    (h1 : (2 : ℝ) ^ ((8 * m) ^ 3) + W ≤ y₀) (h2 : y₀ + 2 * W < (2 : ℝ) ^ ((8 * (m + 1)) ^ 3))
    (hkm : k ≤ m + 1) :
    1 ≤ bandScale y₀ ∧ (2 : ℝ) ^ ((8 * bandScale y₀) ^ 3) + W ≤ y₀ ∧
      y₀ + 2 * W < (2 : ℝ) ^ ((8 * (bandScale y₀ + 1)) ^ 3) ∧ k ≤ bandScale y₀ + 1 := by
  have hb : bandScale y₀ = m := bandScale_eq_of_mem hm (by linarith) (by linarith)
  rw [hb]
  exact ⟨hm, h1, h2, hkm⟩

/-- **The exceptional interval**: for `y₀` in the smooth window `[edgeY (u - w), edgeY (u + w)]`
around `Y = edgeY u ≥ 2^{513}` (in the band `k`), off one interval `[c₁, c₁ + 3W]`, `W = √Y`, the
window `(y₀ - W, y₀ + 2W)` lies inside the band `bandScale y₀ ≥ k - 1`. -/
theorem exceptional_band_interval {u w W : ℝ} {k : ℕ} (hY : (2 : ℝ) ^ 513 ≤ edgeY u)
    (hw : w ≤ 1 / 2) (hW : W = Real.sqrt (edgeY u)) (hk : 1 ≤ k)
    (hk1 : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ edgeY u) (hk2 : edgeY u < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3)) :
    ∃ c₁ : ℝ, ∀ y₀, edgeY (u - w) ≤ y₀ → y₀ ≤ edgeY (u + w) → y₀ ∉ Set.Icc c₁ (c₁ + 3 * W) →
      1 ≤ bandScale y₀ ∧ (2 : ℝ) ^ ((8 * bandScale y₀) ^ 3) + W ≤ y₀ ∧
        y₀ + 2 * W < (2 : ℝ) ^ ((8 * (bandScale y₀ + 1)) ^ 3) ∧ k ≤ bandScale y₀ + 1 := by
  set Y := edgeY u with hYdef
  have hY0 : 0 < Y := EdgeWindow.edgeY_pos u
  have h256 : (256 : ℝ) ≤ 2 ^ 513 := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ 513 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hYbig : (256 : ℝ) ≤ Y := h256.trans hY
  -- `W = √Y ≤ Y/16`
  have hW0 : 0 ≤ W := by rw [hW]; exact Real.sqrt_nonneg _
  have hW2 : W ^ 2 = Y := by rw [hW]; exact Real.sq_sqrt hY0.le
  have hW16 : 16 ≤ W := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hW0 ?_
    rw [hW2]; norm_num; exact hYbig
  have hWY : W ≤ Y / 16 := by
    have h := mul_le_mul_of_nonneg_right hW16 hW0
    have e : W * W = Y := by rw [← hW2]; ring
    linarith
  -- the smooth window lies in `[Y/2, 2Y]`
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hup : ∀ y₀, y₀ ≤ edgeY (u + w) → y₀ ≤ 2 * Y := by
    intro y₀ h
    have h1 : edgeY (u + w) ≤ edgeY (u + 1 / 2) := EdgeWindow.edgeY_le_edgeY (by linarith)
    have h2 : edgeY (u + 1 / 2) ≤ 2 * Y := by
      rw [EdgeWindow.edgeY_add, ← hYdef]
      have h3 : Real.exp (2 * Real.log 2 / 3 * (1 / 2)) ≤ 2 := by
        calc Real.exp (2 * Real.log 2 / 3 * (1 / 2)) ≤ Real.exp (Real.log 2) :=
              Real.exp_le_exp.2 (by linarith)
          _ = 2 := Real.exp_log (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left h3 hY0.le
      linarith
    linarith
  have hlow : ∀ y₀, edgeY (u - w) ≤ y₀ → Y / 2 ≤ y₀ := by
    intro y₀ h
    have h1 : edgeY (u - 1 / 2) ≤ edgeY (u - w) := EdgeWindow.edgeY_le_edgeY (by linarith)
    have h2 : Y / 2 ≤ edgeY (u - 1 / 2) := by
      rw [sub_eq_add_neg, EdgeWindow.edgeY_add, ← hYdef]
      have h3 : 1 / 2 ≤ Real.exp (2 * Real.log 2 / 3 * (-(1 / 2))) := by
        calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 hY0.le
      linarith
    linarith
  have hBk1 := geom_band_succ k
  have hBk2 := geom_band_succ (k + 1)
  have hBk0 : (0 : ℝ) < 2 ^ ((8 * k) ^ 3) := by positivity
  by_cases hA : (2 : ℝ) ^ ((8 * (k + 1)) ^ 3) ≤ 4 * Y
  · -- the boundary `B_{k+1}` is near: exclude around it
    -- (`linarith` is confused by the numeral power `2^513`; it is not needed here)
    clear hY h256
    refine ⟨(2 : ℝ) ^ ((8 * (k + 1)) ^ 3) - 2 * W, fun y₀ h1 h2 hc => ?_⟩
    have hy1 := hlow y₀ h1
    have hy2 := hup y₀ h2
    rcases not_and_or.1 (fun h => hc ⟨h.1, h.2⟩) with h | h
    · -- below: band `k`
      have h' : y₀ < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3) - 2 * W := lt_of_not_ge h
      exact geom_band_conclusion hk hW0 (by linarith) (by linarith) (by omega)
    · -- above: band `k + 1`
      have h' : (2 : ℝ) ^ ((8 * (k + 1)) ^ 3) - 2 * W + 3 * W < y₀ := lt_of_not_ge h
      exact geom_band_conclusion (m := k + 1) (by omega) hW0 (by linarith) (by linarith)
        (by omega)
  · -- the boundary `B_k` is the only one near: exclude around it
    have hA' : 4 * Y < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3) := lt_of_not_ge hA
    refine ⟨(2 : ℝ) ^ ((8 * k) ^ 3) - 2 * W, fun y₀ h1 h2 hc => ?_⟩
    have hy1 := hlow y₀ h1
    have hy2 := hup y₀ h2
    rcases not_and_or.1 (fun h => hc ⟨h.1, h.2⟩) with h | h
    · -- below: band `k - 1`
      have h' : y₀ < (2 : ℝ) ^ ((8 * k) ^ 3) - 2 * W := lt_of_not_ge h
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rcases Nat.eq_zero_or_pos j with hj | hj
      · exfalso
        subst hj
        have hB1 : (2 : ℝ) ^ ((8 * (0 + 1)) ^ 3) * 2 = 2 ^ 513 := by
          rw [← pow_succ]; rfl
        generalize (2 : ℝ) ^ ((8 * (0 + 1)) ^ 3) = B at hB1 h'
        generalize (2 : ℝ) ^ 513 = C at hB1 hY
        linarith
      · clear hY h256
        have hBj := geom_band_succ j
        exact geom_band_conclusion hj hW0 (by linarith) (by linarith) le_rfl
    · -- above: band `k`
      clear hY h256
      have h' : (2 : ℝ) ^ ((8 * k) ^ 3) - 2 * W + 3 * W < y₀ := lt_of_not_ge h
      exact geom_band_conclusion hk hW0 (by linarith) (by linarith) (by omega)

end MellinAveraging.WhiteNoiseLimit.CornerModel

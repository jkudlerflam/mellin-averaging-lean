import Mathlib
import MellinAveraging.Main

/-!
# Superposition of narrow rank windows, with exceptional windows

A variant of `MellinAveraging.EdgeWindow.abs_smoothAvg_sub_le_of_windows`: the rank windows
`(y₀, y₀ + W]`, `W = √(edgeY u)`, are only required for starts `y₀` in the narrow range
`[edgeY (u - w), edgeY (u + w)]`, `w = e^{-ηu}`, actually used by the superposition, and the
windows whose start lies in an exceptional interval `[c₁, c₁ + 3W]` may be arbitrary (they are
bounded crudely by `M + |T|`; at most four grid windows start there, each of kernel mass
`≤ W Φ E edgeUCoeff / a`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace MellinAveraging

namespace EdgeWindow

/-- The arithmetic of the exceptional windows: four windows of kernel mass `≤ W Φ E β / a`. -/
lemma superpose_exc_arith {Φ N E w W Y a β : ℝ} (hΦ : 0 ≤ Φ) (hN : 0 ≤ N) (hw : 0 < w)
    (hEw : E * w = 1) (hW : 0 < W) (hWW : W * W = Y) (ha : 10 / 13 * Y ≤ a)
    (hβ : β ≤ 11 / 5) :
    4 * (W * (Φ * (E * β / a)) * N) ≤ 12 * Φ * N / (w * W) := by
  have hY : 0 < Y := by rw [← hWW]; positivity
  have ha0 : 0 < a := by linarith
  have hE : E = w⁻¹ := eq_inv_of_mul_eq_one_left hEw
  subst hE
  have hwne := hw.ne'
  have hWne := hW.ne'
  have hane := ha0.ne'
  rw [le_div_iff₀ (by positivity)]
  have e : 4 * (W * (Φ * (w⁻¹ * β / a)) * N) * (w * W) = 4 * (Φ * N) * β * (W * W) / a := by
    field_simp
  rw [e, div_le_iff₀ ha0, hWW]
  have hΦN : 0 ≤ Φ * N := mul_nonneg hΦ hN
  have h1 : Φ * N * β * Y ≤ Φ * N * (11 / 5) * Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ hΦN) hY.le
  have h2 : Φ * N * Y ≤ Φ * N * (13 / 10 * a) :=
    mul_le_mul_of_nonneg_left (by linarith) hΦN
  have h3 : 0 ≤ Φ * N * a := mul_nonneg hΦN ha0.le
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Superposition of narrow rank windows, with exceptional windows.** If the average of `F`
over every edge window `(y₀, y₀ + W]`, `W = √(edgeY u)`, with start
`y₀ ∈ [edgeY (u - w), edgeY (u + w)]` (`w = e^{-ηu}`) outside the exceptional interval
`[c₁, c₁ + 3W]` is within `ε ≥ 0` of `T`, then
`|F̄(u) - T| ≤ ε + 100 (Φ + Φ') M / (w² W) + 12 Φ (M + |T|) / (w W)`,
`M` a bound of `|F|` near `u`. -/
theorem abs_smoothAvg_sub_le_of_windows_exc {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ}
    (hφ : Profile φ φ' Φ Φ') {F : ℝ → ℝ} (hFm : Measurable F) {u M T ε c₁ : ℝ}
    (hε : 0 ≤ ε)
    (hw : Real.exp (-η * u) ≤ 1 / 2) (hY : 64 ≤ edgeY u)
    (hFM : ∀ v, |v - u| ≤ 1 → |F v| ≤ M)
    (hwin : ∀ y₀, edgeY (u - Real.exp (-η * u)) ≤ y₀ → y₀ ≤ edgeY (u + Real.exp (-η * u)) →
      y₀ ∉ Set.Icc c₁ (c₁ + 3 * Real.sqrt (edgeY u)) →
      |windowAvg F (Real.sqrt (edgeY u)) y₀ - T| ≤ ε) :
    |RankAverage.smoothAvg φ η F u - T| ≤
      ε + 100 * (Φ + Φ') * M / (Real.exp (-η * u) ^ 2 * Real.sqrt (edgeY u)) +
        12 * Φ * (M + |T|) / (Real.exp (-η * u) * Real.sqrt (edgeY u)) := by
  classical
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound 0)
  have hΦ' : 0 ≤ Φ' := (abs_nonneg _).trans (hφ.deriv_bound 0)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hFM u (by simp))
  -- `w = e^{-ηu}`, `E = e^{ηu} = 1/w`
  obtain ⟨w, hw_def⟩ : ∃ w, w = Real.exp (-η * u) := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E, E = Real.exp (η * u) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw_def]; exact Real.exp_pos _
  have hE0 : 0 < E := by rw [hE_def]; exact Real.exp_pos _
  have hwE : w = E⁻¹ := by rw [hw_def, hE_def, neg_mul, Real.exp_neg]
  have hEw : E * w = 1 := by rw [hwE, mul_inv_cancel₀ hE0.ne']
  have hEinv : E = w⁻¹ := by rw [hwE, inv_inv]
  have hww : Real.exp (-(η * u)) = w := by rw [hw_def, neg_mul]
  rw [← hw_def] at hw hwin ⊢
  have hE2 : 2 ≤ E := by nlinarith
  -- `Y = edgeY u`, `W = √Y`
  obtain ⟨Y, hY_def⟩ : ∃ Y, Y = edgeY u := ⟨_, rfl⟩
  rw [← hY_def] at hY hwin ⊢
  obtain ⟨W, hW_def⟩ : ∃ W, W = Real.sqrt Y := ⟨_, rfl⟩
  rw [← hW_def] at hwin ⊢
  have hY0 : 0 < Y := by linarith
  have hW0 : 0 < W := by rw [hW_def]; exact Real.sqrt_pos.2 hY0
  have hWW : W * W = Y := by rw [hW_def]; exact Real.mul_self_sqrt hY0.le
  have hW8 : 8 ≤ W := by nlinarith
  have hWY : W ≤ Y / 8 := by nlinarith
  -- `r = 2^{1/3}`
  obtain ⟨r, hr_def⟩ : ∃ r, r = Real.exp (Real.log 2 / 3) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr_def]; exact Real.exp_pos _
  have hr3 : r ^ 3 = 2 := by
    have : r ^ 3 = Real.exp (Real.log 2 / 3 + Real.log 2 / 3 + Real.log 2 / 3) := by
      rw [Real.exp_add, Real.exp_add, hr_def]; ring
    rw [this, show Real.log 2 / 3 + Real.log 2 / 3 + Real.log 2 / 3 = Real.log 2 by ring,
      Real.exp_log (by norm_num)]
  obtain ⟨hr_lb, hr_ub⟩ := cbrt_two_bounds hr0 hr3
  -- the ends `a = edgeY (u - w)`, `b = edgeY (u + w)` of the window
  obtain ⟨a, ha_def⟩ : ∃ a, a = edgeY (u - w) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = edgeY (u + w) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha_def]; exact edgeY_pos _
  have hab : a ≤ b := by rw [ha_def, hb_def]; exact edgeY_le_edgeY (by linarith)
  have hb_le : b ≤ 13 / 10 * Y := by
    have h1 : b = Y * Real.exp (2 * Real.log 2 / 3 * w) := by rw [hb_def, hY_def, edgeY_add]
    have h2 : Real.exp (2 * Real.log 2 / 3 * w) ≤ r := by
      rw [hr_def]; exact Real.exp_le_exp.2 (by nlinarith)
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 hY0.le]
  have ha_ge : 10 / 13 * Y ≤ a := by
    have h1 : a = Y * Real.exp (2 * Real.log 2 / 3 * (-w)) := by
      rw [ha_def, hY_def, sub_eq_add_neg, edgeY_add]
    have h2 : Y ≤ a * r := by
      rw [h1, hr_def, mul_assoc, ← Real.exp_add]
      have h3 : 0 ≤ 2 * Real.log 2 / 3 * (-w) + Real.log 2 / 3 := by nlinarith
      have h4 := Real.add_one_le_exp (2 * Real.log 2 / 3 * (-w) + Real.log 2 / 3)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hr_ub ha0.le]
  have hY1 : edgeY (u + 1) = Y * r ^ 2 := by
    rw [edgeY_add, ← hY_def, hr_def, sq, ← Real.exp_add]
    congr 2
    ring
  have hYm1 : edgeY (u - 1) ≤ a := by rw [ha_def]; exact edgeY_le_edgeY (by linarith)
  rw [← ha_def, ← hb_def] at hwin
  -- the number `J` of windows and the end `cE = a + J W ≥ b`
  obtain ⟨J, hJ_def⟩ : ∃ J : ℕ, J = ⌈(b - a) / W⌉₊ := ⟨_, rfl⟩
  have hJ1 : b - a ≤ J * W := by
    have := Nat.le_ceil ((b - a) / W)
    rw [← hJ_def, div_le_iff₀ hW0] at this
    exact this
  have hJ2 : (J : ℝ) * W < b - a + W := by
    have h1 := Nat.ceil_lt_add_one (R := ℝ) (div_nonneg (sub_nonneg.2 hab) hW0.le)
    rw [← hJ_def] at h1
    have h2 := mul_lt_mul_of_pos_right h1 hW0
    rw [add_mul, div_mul_cancel₀ _ hW0.ne', one_mul] at h2
    exact h2
  obtain ⟨cE, hcE_def⟩ : ∃ cE, cE = a + J * W := ⟨_, rfl⟩
  have hbc : b ≤ cE := by rw [hcE_def]; linarith
  have hcE_le : cE ≤ edgeY (u + 1) := by
    rw [hY1, hcE_def]
    have hr2 : 25 / 16 ≤ r ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hr2 hY0.le
    linarith
  -- on `[a, cE]` the centre stays within `1` of `u`
  have hVclose : ∀ y, a ≤ y → y ≤ cE → |edgeU y - u| ≤ 1 := by
    intro y hy1 hy2
    have h1 : u - 1 ≤ edgeU y := by
      have := edgeU_le_edgeU (edgeY_pos (u - 1)) (hYm1.trans hy1)
      rwa [edgeU_edgeY] at this
    have h2 : edgeU y ≤ u + 1 := by
      have := edgeU_le_edgeU (ha0.trans_le hy1) (hy2.trans hcE_le)
      rwa [edgeU_edgeY] at this
    rw [abs_le]; constructor <;> linarith
  have hGM : ∀ y, a ≤ y → y ≤ cE → |F (edgeU y)| ≤ M := fun y h1 h2 => hFM _ (hVclose y h1 h2)
  -- integrability
  have hGmeas : Measurable (fun y => F (edgeU y)) := hFm.comp measurable_edgeU
  have hGint : ∀ p q, a ≤ p → p ≤ q → q ≤ cE →
      IntervalIntegrable (fun y => F (edgeU y)) volume p q := by
    intro p q hp hpq hq
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
    refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne
      hGmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun y hy => by
      rw [Real.norm_eq_abs]; exact hGM y (by linarith [hy.1]) (by linarith [hy.2])
  have hκcont : ContinuousOn (edgeSmoothKernel φ E u) (Ioi 0) := fun y hy =>
    (hasDerivAt_edgeSmoothKernel hφ.deriv E u hy).continuousAt.continuousWithinAt
  have hκint : ∀ p q, 0 < p → p ≤ q → IntervalIntegrable (edgeSmoothKernel φ E u) volume p q := by
    intro p q hp hpq
    refine (hκcont.mono (fun z hz => ?_)).intervalIntegrable
    rw [uIcc_of_le hpq] at hz
    exact hp.trans_le hz.1
  have hGκint : ∀ p q, a ≤ p → p ≤ q → q ≤ cE →
      IntervalIntegrable (fun y => F (edgeU y) * edgeSmoothKernel φ E u y) volume p q := by
    intro p q hp hpq hq
    refine (hGint p q hp hpq hq).mul_continuousOn (hκcont.mono (fun z hz => ?_))
    rw [uIcc_of_le hpq] at hz
    exact ha0.trans_le (hp.trans hz.1)
  -- the kernel is nonnegative, and vanishes beyond `b`
  have hκnn : ∀ y, 0 < y → 0 ≤ edgeSmoothKernel φ E u y := by
    intro y hy
    unfold edgeSmoothKernel
    exact mul_nonneg (hφ.nonneg _) (div_nonneg (mul_nonneg hE0.le edgeUCoeff_pos.le) hy.le)
  have hκzero : ∀ y, b ≤ y → edgeSmoothKernel φ E u y = 0 := by
    intro y hy
    have h1 : u + w ≤ edgeU y := by
      have := edgeU_le_edgeU (x := edgeY (u + w)) (y := y) (edgeY_pos (u + w))
        (by rw [← hb_def]; exact hy)
      rwa [edgeU_edgeY] at this
    have h2 : 1 ≤ (edgeU y - u) * E := by
      have := mul_le_mul_of_nonneg_right (show w ≤ edgeU y - u by linarith) hE0.le
      linarith
    unfold edgeSmoothKernel
    rw [RankAverage.profile_eq_zero_of_one_le_abs hφ.continuous hφ.supp
      (h2.trans (le_abs_self _)), zero_mul]
  -- change of variables
  have hcv : ∀ g : ℝ → ℝ, ∫ v in (u - w)..(u + w), g (edgeY v) * (edgeY v * (2 * Real.log 2 / 3))
      = ∫ y in a..b, g y := by
    intro g; rw [ha_def, hb_def]; exact integral_comp_edgeY g _ _
  have hβc : edgeUCoeff * (2 * Real.log 2 / 3) = 1 := by
    unfold edgeUCoeff; field_simp
  have hpt : ∀ v, edgeSmoothKernel φ E u (edgeY v) * (edgeY v * (2 * Real.log 2 / 3))
      = φ ((v - u) * E) * E := by
    intro v
    have hy := (edgeY_pos v).ne'
    unfold edgeSmoothKernel
    rw [edgeU_edgeY]
    calc φ ((v - u) * E) * (E * edgeUCoeff / edgeY v) * (edgeY v * (2 * Real.log 2 / 3))
        = φ ((v - u) * E) * E * (edgeUCoeff * (2 * Real.log 2 / 3)) * (edgeY v / edgeY v) := by
          ring
      _ = φ ((v - u) * E) * E := by rw [hβc, div_self hy]; ring
  have hF1 : RankAverage.smoothAvg φ η F u = ∫ y in a..b, F (edgeU y) * edgeSmoothKernel φ E u y := by
    rw [RankAverage.smoothAvg_eq_intervalIntegral hφ.continuous hφ.supp η F (a := u - w)
      (b := u + w) (le_of_eq (by rw [hww])) (le_of_eq (by rw [hww])),
      ← hcv (fun y => F (edgeU y) * edgeSmoothKernel φ E u y)]
    refine intervalIntegral.integral_congr (fun v _ => ?_)
    simp only [edgeU_edgeY]
    rw [mul_assoc, hpt v, RankAverage.smoothKernel, ← hE_def]
  have hK1 : ∫ y in a..b, edgeSmoothKernel φ E u y = 1 := by
    rw [← hcv (edgeSmoothKernel φ E u)]
    have : ∫ v in (u - w)..(u + w), edgeSmoothKernel φ E u (edgeY v) * (edgeY v * (2 * Real.log 2 / 3))
        = ∫ v in (u - w)..(u + w), φ ((v - u) / w) / w := by
      refine intervalIntegral.integral_congr (fun v _ => ?_)
      simp only [hpt v]
      simp only [hEinv, div_eq_mul_inv]
    rw [this, RankAverage.integral_window_eq hφ.continuous hφ.supp hw0 le_rfl le_rfl, hφ.one]
  -- extend from `[a, b]` to `[a, cE]`
  have hext : ∫ y in a..cE, F (edgeU y) * edgeSmoothKernel φ E u y
      = ∫ y in a..b, F (edgeU y) * edgeSmoothKernel φ E u y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
      (hGκint a b le_rfl hab hbc) (hGκint b cE hab hbc le_rfl)]
    have h0 : ∫ y in b..cE, F (edgeU y) * edgeSmoothKernel φ E u y = ∫ y in b..cE, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le hbc] at hy
      simp only [hκzero y hy.1, mul_zero]
    rw [h0, intervalIntegral.integral_zero, add_zero]
  have hextK : ∫ y in a..cE, edgeSmoothKernel φ E u y = ∫ y in a..b, edgeSmoothKernel φ E u y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
      (hκint a b ha0 hab) (hκint b cE (ha0.trans_le hab) hbc)]
    have h0 : ∫ y in b..cE, edgeSmoothKernel φ E u y = ∫ y in b..cE, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le hbc] at hy
      simp only [hκzero y hy.1]
    rw [h0, intervalIntegral.integral_zero, add_zero]
  -- split `[a, cE]` into the windows `[a + k W, a + k W + W]`, `k < J`
  have e_end : ∀ k : ℕ, a + ((k + 1 : ℕ) : ℝ) * W = a + k * W + W := fun k => by
    push_cast; ring
  have hk1 : ∀ k : ℕ, a ≤ a + k * W := fun k => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hW0.le; linarith
  have hk2 : ∀ k ∈ Finset.range J, a + k * W + W ≤ cE := by
    intro k hk
    have hk' : k + 1 ≤ J := Finset.mem_range.1 hk
    have hk'' : (k : ℝ) + 1 ≤ J := by exact_mod_cast hk'
    have := mul_le_mul_of_nonneg_right hk'' hW0.le
    rw [hcE_def]; linarith
  have hsumGκ : ∑ k ∈ Finset.range J,
        ∫ y in (a + k * W)..(a + k * W + W), F (edgeU y) * edgeSmoothKernel φ E u y
      = ∫ y in a..cE, F (edgeU y) * edgeSmoothKernel φ E u y := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun y => F (edgeU y) * edgeSmoothKernel φ E u y) (a := fun k : ℕ => a + k * W) (n := J)
      (fun k hk => by
        simp only [e_end]
        exact hGκint _ _ (hk1 k) (by linarith) (hk2 k (Finset.mem_range.2 hk)))
    simp only [e_end, Nat.cast_zero, zero_mul, add_zero] at h
    rw [h, hcE_def]
  have hsumκ : ∑ k ∈ Finset.range J, ∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y
      = ∫ y in a..cE, edgeSmoothKernel φ E u y := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := edgeSmoothKernel φ E u) (a := fun k : ℕ => a + k * W) (n := J)
      (fun k hk => by
        simp only [e_end]
        exact hκint _ _ (ha0.trans_le (hk1 k)) (by linarith))
    simp only [e_end, Nat.cast_zero, zero_mul, add_zero] at h
    rw [h, hcE_def]
  have hFbar : RankAverage.smoothAvg φ η F u = ∑ k ∈ Finset.range J,
      ∫ y in (a + k * W)..(a + k * W + W), F (edgeU y) * edgeSmoothKernel φ E u y := by
    rw [hsumGκ, hext, hF1]
  have hone : ∑ k ∈ Finset.range J, ∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y
      = 1 := by
    rw [hsumκ, hextK, hK1]
  -- one window: the kernel against the window average, plus an oscillation term
  obtain ⟨L, hL_def⟩ : ∃ L, L = 5 * (Φ + Φ') * E ^ 2 / a ^ 2 := ⟨_, rfl⟩
  have hLip : ∀ y z, a ≤ y → a ≤ z →
      |edgeSmoothKernel φ E u y - edgeSmoothKernel φ E u z| ≤ L * |y - z| := by
    intro y z hy hz; rw [hL_def]; exact abs_edgeSmoothKernel_sub_le hφ (by linarith) ha0 hy hz
  have hL0 : 0 ≤ L := by rw [hL_def]; positivity
  have hosc : ∀ p, a ≤ p → ∀ y, p ≤ y → y ≤ p + W →
      |edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z| ≤ L * W := by
    intro p hp y hy1 hy2
    have hint : IntervalIntegrable (edgeSmoothKernel φ E u) volume p (p + W) :=
      hκint p (p + W) (ha0.trans_le hp) (by linarith)
    have e1 : edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z
        = W⁻¹ * ∫ z in p..p + W, (edgeSmoothKernel φ E u y - edgeSmoothKernel φ E u z) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hW0.ne', one_mul]
    have hz' : ∀ z ∈ Set.uIoc p (p + W), ‖edgeSmoothKernel φ E u y - edgeSmoothKernel φ E u z‖ ≤ L * W := by
      intro z hz
      rw [uIoc_of_le (by linarith)] at hz
      rw [Real.norm_eq_abs]
      calc |edgeSmoothKernel φ E u y - edgeSmoothKernel φ E u z| ≤ L * |y - z| :=
            hLip y z (hp.trans hy1) (by linarith [hz.1])
        _ ≤ L * W := by
            gcongr
            rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
    have e2 := intervalIntegral.norm_integral_le_of_norm_le_const hz'
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hW0] at e2
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hW0)]
    calc W⁻¹ * |∫ z in p..p + W, (edgeSmoothKernel φ E u y - edgeSmoothKernel φ E u z)|
        ≤ W⁻¹ * (L * W * W) := by gcongr
      _ = L * W := by field_simp
  have hRb : ∀ p, a ≤ p → p + W ≤ cE →
      |∫ y in p..p + W, F (edgeU y) *
          (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z)|
        ≤ M * (L * W) * W := by
    intro p hp hpc
    have hz' : ∀ y ∈ Set.uIoc p (p + W), ‖F (edgeU y) *
        (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z)‖ ≤ M * (L * W) := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hGM y (by linarith [hy.1]) (by linarith [hy.2]))
        (hosc p hp y hy.1.le hy.2) (abs_nonneg _) hM
    have := intervalIntegral.norm_integral_le_of_norm_le_const hz'
    rwa [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hW0] at this
  have hdec : ∀ p, a ≤ p → p + W ≤ cE →
      ∫ y in p..p + W, F (edgeU y) * edgeSmoothKernel φ E u y =
        (∫ y in p..p + W, edgeSmoothKernel φ E u y) * windowAvg F W p +
        ∫ y in p..p + W, F (edgeU y) *
          (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z) := by
    intro p hp hpc
    have hG := hGint p (p + W) hp (by linarith) hpc
    have hGκ := hGκint p (p + W) hp (by linarith) hpc
    have e : ∫ y in p..p + W, F (edgeU y) *
          (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z)
        = (∫ y in p..p + W, F (edgeU y) * edgeSmoothKernel φ E u y)
          - (∫ y in p..p + W, F (edgeU y)) * (W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z) := by
      simp only [mul_sub]
      rw [intervalIntegral.integral_sub hGκ (hG.mul_const _), intervalIntegral.integral_mul_const]
    rw [e, windowAvg]
    ring
  -- assemble
  have hmain : RankAverage.smoothAvg φ η F u - T =
      ∑ k ∈ Finset.range J, (∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y) *
          (windowAvg F W (a + k * W) - T) +
      ∑ k ∈ Finset.range J, ∫ y in (a + k * W)..(a + k * W + W), F (edgeU y) *
          (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u z) := by
    rw [hFbar, Finset.sum_congr rfl (fun (k : ℕ) hk => hdec (a + k * W) (hk1 k) (hk2 k hk)),
      Finset.sum_add_distrib]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hone]
    ring
  -- the grid points `a + k W`, `k < J`, lie in `[a, b)`
  have hk_lt_b : ∀ k ∈ Finset.range J, a + k * W < b := by
    intro k hk
    have hk' : k + 1 ≤ J := Finset.mem_range.1 hk
    have hk'' : (k : ℝ) + 1 ≤ J := by exact_mod_cast hk'
    have := mul_le_mul_of_nonneg_right hk'' hW0.le
    linarith
  -- the kernel mass of one window is at most `Kx = W Φ E β / a`
  obtain ⟨Kx, hKx_def⟩ : ∃ Kx, Kx = W * (Φ * (E * edgeUCoeff / a)) := ⟨_, rfl⟩
  have hKx0 : 0 ≤ Kx := by
    rw [hKx_def]
    exact mul_nonneg hW0.le (mul_nonneg hΦ (div_nonneg (mul_nonneg hE0.le edgeUCoeff_pos.le) ha0.le))
  have hκle : ∀ y, a ≤ y → edgeSmoothKernel φ E u y ≤ Φ * (E * edgeUCoeff / a) := by
    intro y hy
    have hy0 : 0 < y := ha0.trans_le hy
    unfold edgeSmoothKernel
    have h1 : φ ((edgeU y - u) * E) ≤ Φ := (le_abs_self _).trans (hφ.bound _)
    have h2 : E * edgeUCoeff / y ≤ E * edgeUCoeff / a :=
      div_le_div_of_nonneg_left (mul_nonneg hE0.le edgeUCoeff_pos.le) ha0 hy
    exact mul_le_mul h1 h2 (div_nonneg (mul_nonneg hE0.le edgeUCoeff_pos.le) hy0.le) hΦ
  have hmass : ∀ p, a ≤ p → ∫ y in p..p + W, edgeSmoothKernel φ E u y ≤ Kx := by
    intro p hp
    have h := intervalIntegral.integral_mono_on (by linarith : p ≤ p + W)
      (hκint p (p + W) (ha0.trans_le hp) (by linarith)) intervalIntegrable_const
      (fun y hy => hκle y (hp.trans hy.1))
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h
    rw [hKx_def]; exact h
  -- crude bound on an exceptional window
  have hcrude : ∀ p, a ≤ p → p + W ≤ cE → |windowAvg F W p - T| ≤ M + |T| := by
    intro p hp hpc
    have h1 : |∫ y in p..p + W, F (edgeU y)| ≤ M * W := by
      have hz : ∀ y ∈ Set.uIoc p (p + W), ‖F (edgeU y)‖ ≤ M := by
        intro y hy
        rw [uIoc_of_le (by linarith)] at hy
        rw [Real.norm_eq_abs]; exact hGM y (by linarith [hy.1]) (by linarith [hy.2])
      have := intervalIntegral.norm_integral_le_of_norm_le_const hz
      rwa [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hW0] at this
    have h2 : |windowAvg F W p| ≤ M := by
      rw [windowAvg, abs_mul, abs_of_pos (inv_pos.2 hW0)]
      calc W⁻¹ * |∫ y in p..p + W, F (edgeU y)| ≤ W⁻¹ * (M * W) := by gcongr
        _ = M := by field_simp
    calc |windowAvg F W p - T| ≤ |windowAvg F W p| + |T| := abs_sub _ _
      _ ≤ M + |T| := by linarith
  -- at most four grid points lie in the exceptional interval `[c₁, c₁ + 3W]`
  have hcard : ((Finset.range J).filter
      (fun k : ℕ => a + k * W ∈ Set.Icc c₁ (c₁ + 3 * W))).card ≤ 4 := by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = ⌈(c₁ - a) / W⌉₊ := ⟨_, rfl⟩
    calc _ ≤ (Finset.Ico k₀ (k₀ + 4)).card := by
          refine Finset.card_le_card (fun k hk => ?_)
          rw [Finset.mem_filter] at hk
          obtain ⟨_, hk1', hk2'⟩ := hk
          rw [Finset.mem_Ico]
          constructor
          · rw [hk₀, Nat.ceil_le, div_le_iff₀ hW0]; linarith
          · have h1 : (k : ℝ) * W ≤ ((c₁ - a) / W + 3) * W := by
              rw [add_mul, div_mul_cancel₀ _ hW0.ne']; linarith
            have h1' : (k : ℝ) ≤ (c₁ - a) / W + 3 := le_of_mul_le_mul_right h1 hW0
            have h2 := Nat.le_ceil ((c₁ - a) / W)
            rw [← hk₀] at h2
            have h3 : (k : ℝ) < k₀ + 4 := by linarith
            exact_mod_cast h3
      _ = 4 := by simp
  have hb1 : |∑ k ∈ Finset.range J, (∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y) *
      (windowAvg F W (a + k * W) - T)| ≤ ε + 4 * (Kx * (M + |T|)) := by
    have hMT : 0 ≤ M + |T| := by positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range J, |(∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y) *
          (windowAvg F W (a + k * W) - T)|
        ≤ ∑ k ∈ Finset.range J, ((∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y) * ε
            + if a + k * W ∈ Set.Icc c₁ (c₁ + 3 * W) then Kx * (M + |T|) else 0) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hc0 : 0 ≤ ∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y :=
            intervalIntegral.integral_nonneg (by linarith)
              (fun y hy => hκnn y (by linarith [hy.1, hk1 k]))
          rw [abs_mul, abs_of_nonneg hc0]
          split_ifs with hex
          · have h1 := hcrude _ (hk1 k) (hk2 k hk)
            have h2 := hmass _ (hk1 k)
            have h4 := mul_nonneg hc0 hε
            calc _ ≤ (∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y) * (M + |T|) :=
                  mul_le_mul_of_nonneg_left h1 hc0
              _ ≤ Kx * (M + |T|) := mul_le_mul_of_nonneg_right h2 hMT
              _ ≤ _ := by linarith
          · rw [add_zero]
            exact mul_le_mul_of_nonneg_left (hwin _ (hk1 k) (hk_lt_b k hk).le hex) hc0
      _ = ε + ((Finset.range J).filter
            (fun k : ℕ => a + k * W ∈ Set.Icc c₁ (c₁ + 3 * W))).card * (Kx * (M + |T|)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hone, one_mul, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ε + 4 * (Kx * (M + |T|)) := by
          have h3 : 0 ≤ Kx * (M + |T|) := mul_nonneg hKx0 hMT
          have h4 : (((Finset.range J).filter
              (fun k : ℕ => a + k * W ∈ Set.Icc c₁ (c₁ + 3 * W))).card : ℝ) ≤ 4 := by
            exact_mod_cast hcard
          nlinarith
  have hb2 : |∑ k ∈ Finset.range J, ∫ y in (a + k * W)..(a + k * W + W), F (edgeU y) *
      (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u z)|
        ≤ J * (M * (L * W) * W) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Finset.range J, M * (L * W) * W :=
          Finset.sum_le_sum (fun k hk => hRb _ (hk1 k) (hk2 k hk))
      _ = J * (M * (L * W) * W) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfin : (J : ℝ) * (M * (L * W) * W) ≤ 100 * (Φ + Φ') * M / (w ^ 2 * W) := by
    rw [hL_def]
    exact superpose_arith (by positivity) hM hw0 hEw hW0 hWW hY0 ha_ge (by linarith)
  have hfin2 : 4 * (Kx * (M + |T|)) ≤ 12 * Φ * (M + |T|) / (w * W) := by
    rw [hKx_def]
    exact superpose_exc_arith (N := M + |T|) hΦ (by positivity) hw0 hEw hW0 hWW ha_ge
      edgeUCoeff_le
  rw [hmain]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (ε + 4 * (Kx * (M + |T|))) + J * (M * (L * W) * W) := add_le_add hb1 hb2
    _ ≤ _ := by linarith [hfin, hfin2]

end EdgeWindow

end MellinAveraging

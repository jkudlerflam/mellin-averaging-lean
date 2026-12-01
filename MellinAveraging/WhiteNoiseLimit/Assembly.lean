import Mathlib
import MellinAveraging.WhiteNoiseLimit.Superpose

/-!
# From rank-window bounds to the Mellin poles (model independent)

The last step of §4.2 for any staircase `F` (the deterministic tridiagonal constructions of the
paper): if the average of `F` over every rank window `(y₀, y₀ + √y]` of the smooth window
(`y = edgeY u`, `edgeU y₀ ∈ [u - w, u + w]`, `w = e^{-ηu}`), except those starting in one
exceptional interval of length `3√y` (the windows meeting a prime band boundary), is the Airy
moment `m(u)` up to `K (1+u)^A e^{-c u^{1/3}}`, then

* `F̄(u) = m(u) + O((1+u)^A e^{-c u^{1/3}})` (superposition of the rank windows,
  `EdgeWindow.abs_smoothAvg_sub_le_of_windows_exc`; the superposition errors decay like
  `e^{-(log 2/3 - 2η)u}`), and
* the Mellin transform of `F` has poles at `s = k ≥ -n` with `-Res = f_k` to every order
  (`mellin_poles_of_windowAvg_close`).

Main result: `mellin_poles_of_window_bounds`.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace MellinAveraging.WhiteNoiseLimit

/-- `e^{-(log 2/3 - 2η)u} ≤ e^{-c u^{1/3}}` for `u ≥ max 1 ((c/(log 2/3 - 2η))^{3/2})`. -/
lemma exp_lin_le_exp_cbrt {η c u : ℝ} (hc : 0 < c) (hη6 : η < Real.log 2 / 6)
    (hu1 : 1 ≤ u) (hu : (c / (Real.log 2 / 3 - 2 * η)) ^ ((3 : ℝ) / 2) ≤ u) :
    Real.exp (-(Real.log 2 / 3 - 2 * η) * u) ≤ Real.exp (-c * u ^ ((1 : ℝ) / 3)) := by
  set c' := Real.log 2 / 3 - 2 * η with hc'
  have hc'0 : 0 < c' := by rw [hc']; linarith
  have hu0 : 0 < u := by linarith
  have h23 : c / c' ≤ u ^ ((2 : ℝ) / 3) := by
    have := Real.rpow_le_rpow (by positivity) hu (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
      Real.rpow_one] at this
  have h13 : 0 ≤ u ^ ((1 : ℝ) / 3) := by positivity
  have e1 : c' * (c / c') = c := by field_simp
  have e2 : c' * u ^ ((2 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) = c' * u := by
    rw [mul_assoc, ← Real.rpow_add hu0]; norm_num
  have key : c * u ^ ((1 : ℝ) / 3) ≤ c' * u := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h23 hc'0.le) h13
    rw [e1, e2] at this
    exact this
  exact Real.exp_le_exp.2 (by linarith)

/-- `1/(w² √(edgeY u)) ≤ e^{-(log 2/3 - 2η) u}`, `w = e^{-ηu}`. -/
lemma inv_window_le (η u : ℝ) :
    1 / (Real.exp (-η * u) ^ 2 * Real.sqrt (edgeY u)) ≤
      Real.exp (-(Real.log 2 / 3 - 2 * η) * u) := by
  have hsq : Real.exp (Real.log 2 / 3 * u) ≤ Real.sqrt (edgeY u) := by
    rw [EdgeWindow.edgeY_eq_exp]
    have h3 : Real.sqrt (Real.exp (2 * Real.log 2 / 3 * u)) = Real.exp (Real.log 2 / 3 * u) := by
      rw [show 2 * Real.log 2 / 3 * u = Real.log 2 / 3 * u + Real.log 2 / 3 * u by ring,
        Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [← h3]
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
  have hden : Real.exp ((Real.log 2 / 3 - 2 * η) * u) ≤
      Real.exp (-η * u) ^ 2 * Real.sqrt (edgeY u) := by
    have h4 : Real.exp ((Real.log 2 / 3 - 2 * η) * u) =
        Real.exp (-η * u) ^ 2 * Real.exp (Real.log 2 / 3 * u) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  rw [div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hden), neg_mul, Real.exp_neg,
    inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), one_mul]
  exact hden

set_option maxHeartbeats 1000000 in
/-- **From rank-window bounds to the rate and the Mellin poles** (model independent). -/
theorem mellin_poles_of_window_bounds {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ')
    (hη : 0 < η) (hη6 : η < Real.log 2 / 6) {F m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ}
    (hA : AiryInputs m n f) (hFm : Measurable F)
    (hFg : ∃ K : ℝ, ∃ P : ℕ, ∀ v, |F v| ≤ K * (1 + |v|) ^ P) {c : ℝ} (hc : 0 < c)
    (hwin : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∃ c₁ : ℝ, ∀ y₀,
      edgeY (u - Real.exp (-η * u)) ≤ y₀ → y₀ ≤ edgeY (u + Real.exp (-η * u)) →
      y₀ ∉ Set.Icc c₁ (c₁ + 3 * Real.sqrt (edgeY u)) →
      |EdgeWindow.windowAvg F (Real.sqrt (edgeY u)) y₀ - m u| ≤
        K * (1 + u) ^ A * Real.exp (-c * u ^ ((1 : ℝ) / 3))) :
    (∃ K A U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η F u - m u| ≤
        K * (1 + u) ^ A * Real.exp (-c * u ^ ((1 : ℝ) / 3))) ∧
    ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -n →
        mellinOne (fun v => (F v : ℂ)) s =
          -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
        Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  obtain ⟨KF, P, hFgb⟩ := hFg
  obtain ⟨K, A, U₀, hw⟩ := hwin
  obtain ⟨Ks, p, hslow⟩ := hA.slow
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound 0)
  have hΦ' : 0 ≤ Φ' := (abs_nonneg _).trans (hφ.deriv_bound 0)
  -- the constants
  set B : ℝ := (|m 1| + |Ks|) * 3 ^ (p + 1) + |KF| * 3 ^ P with hB
  set Kt : ℝ := |K| + (100 * (Φ + Φ') + 12 * Φ) * B with hKt
  set At : ℝ := |A| + (P + p + 1 : ℕ) with hAt
  set U : ℝ := max (max U₀ 1) (max (Real.log 2 / η)
    (max ((c / (Real.log 2 / 3 - 2 * η)) ^ ((3 : ℝ) / 2)) (Real.log 64 * 3 / (2 * Real.log 2))))
    with hU
  have hrate : ∀ u, U ≤ u → |RankAverage.smoothAvg φ η F u - m u| ≤
      Kt * (1 + u) ^ At * Real.exp (-c * u ^ ((1 : ℝ) / 3)) := by
    intro u hu
    have huU₀ : U₀ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
    have hu1 : 1 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
    have huη : Real.log 2 / η ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
    have huc : (c / (Real.log 2 / 3 - 2 * η)) ^ ((3 : ℝ) / 2) ≤ u :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hu
    have hu64 : Real.log 64 * 3 / (2 * Real.log 2) ≤ u :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hu
    have hu0 : 0 ≤ u := by linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    -- `w ≤ 1/2`, `edgeY u ≥ 64`
    have hwle : Real.exp (-η * u) ≤ 1 / 2 := by
      have hlu : Real.log 2 ≤ η * u := by rw [div_le_iff₀ hη] at huη; linarith
      have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      rw [← h2]
      exact Real.exp_le_exp.2 (by linarith)
    have hY : 64 ≤ edgeY u := by
      rw [EdgeWindow.edgeY_eq_exp]
      have h1 : Real.log 64 ≤ 2 * Real.log 2 / 3 * u := by
        rw [div_le_iff₀ (by positivity)] at hu64; linarith
      have h2 : (64 : ℝ) ≤ Real.exp (2 * Real.log 2 / 3 * u) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 64)]; exact Real.exp_le_exp.2 h1
      nlinarith
    -- the bound `M` of `F` near `u` and `|m u|`
    set M : ℝ := |KF| * 3 ^ P * (1 + u) ^ (P : ℝ) with hM
    have h1u : (1 : ℝ) ≤ 1 + u := by linarith
    have hFM : ∀ v, |v - u| ≤ 1 → |F v| ≤ M := by
      intro v hv
      refine (hFgb v).trans ?_
      have hv' : 1 + |v| ≤ 3 * (1 + u) := by
        have : |v| ≤ u + 1 := abs_le.2 ⟨by linarith [(abs_le.1 hv).1], by linarith [(abs_le.1 hv).2]⟩
        linarith
      rw [hM, Real.rpow_natCast, mul_assoc, ← mul_pow]
      calc KF * (1 + |v|) ^ P ≤ |KF| * (1 + |v|) ^ P :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |KF| * (3 * (1 + u)) ^ P :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv' P) (abs_nonneg _)
    have hmu : |m u| ≤ (|m 1| + |Ks|) * 3 ^ (p + 1) * (1 + u) ^ ((p + 1 : ℕ) : ℝ) := by
      have h := hslow 1 u le_rfl hu1
      have h2 : |m u| ≤ |m 1| + |Ks| * (2 + u) ^ p * (u - 1) := by
        have := abs_sub_abs_le_abs_sub (m u) (m 1)
        have h3 : Ks * (2 + u) ^ p * (u - 1) ≤ |Ks| * (2 + u) ^ p * (u - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
            (by linarith)
        linarith
      have h3 : (2 + u) ^ p * (u - 1) ≤ (3 * (1 + u)) ^ (p + 1) := by
        rw [pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) p) (by linarith)
          (by linarith) (by positivity)
      rw [Real.rpow_natCast, mul_assoc, ← mul_pow]
      have h4 : |m 1| ≤ |m 1| * (3 * (1 + u)) ^ (p + 1) :=
        le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith))
      have h5 : |Ks| * (2 + u) ^ p * (u - 1) ≤ |Ks| * (3 * (1 + u)) ^ (p + 1) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      linarith
    -- the superposition
    set ε : ℝ := |K| * (1 + u) ^ A * Real.exp (-c * u ^ ((1 : ℝ) / 3)) with hε
    have hε0 : 0 ≤ ε := by positivity
    obtain ⟨c₁, hc₁⟩ := hw u huU₀
    have hsup := EdgeWindow.abs_smoothAvg_sub_le_of_windows_exc hφ hFm (ε := ε) (T := m u)
      (c₁ := c₁) hε0 hwle hY hFM (fun y₀ h1 h2 h3 => (hc₁ y₀ h1 h2 h3).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K)
          (by positivity)) (Real.exp_pos _).le))
    -- the superposition errors
    set w := Real.exp (-η * u) with hwdef
    set Y := Real.sqrt (edgeY u) with hYdef
    have hw0 : 0 < w := Real.exp_pos _
    have hw1 : w ≤ 1 := by linarith
    have hY0 : 0 < Y := Real.sqrt_pos.mpr (by linarith)
    set E := Real.exp (-(Real.log 2 / 3 - 2 * η) * u) with hE
    have hinv : 1 / (w ^ 2 * Y) ≤ E := inv_window_le η u
    have hinv' : 1 / (w * Y) ≤ E := by
      refine le_trans ?_ hinv
      apply one_div_le_one_div_of_le (by positivity)
      have : w ^ 2 ≤ w := by nlinarith
      exact mul_le_mul_of_nonneg_right this hY0.le
    have hEc : E ≤ Real.exp (-c * u ^ ((1 : ℝ) / 3)) := exp_lin_le_exp_cbrt hc hη6 hu1 huc
    set X := (1 + u) ^ At with hX
    have hX1 : 1 ≤ X := Real.one_le_rpow h1u (by positivity)
    have hPX : (1 + u) ^ (P : ℝ) ≤ X :=
      Real.rpow_le_rpow_of_exponent_le h1u (by rw [hAt]; push_cast; linarith [abs_nonneg A])
    have hpX : (1 + u) ^ ((p + 1 : ℕ) : ℝ) ≤ X :=
      Real.rpow_le_rpow_of_exponent_le h1u (by rw [hAt]; push_cast; linarith [abs_nonneg A])
    have hAX : (1 + u) ^ A ≤ X :=
      Real.rpow_le_rpow_of_exponent_le h1u (by rw [hAt]; linarith [le_abs_self A])
    have hB0 : 0 ≤ B := by positivity
    have hBX : B * X = (|m 1| + |Ks|) * 3 ^ (p + 1) * X + |KF| * 3 ^ P * X := by
      rw [hB]; ring
    have h1M : M ≤ |KF| * 3 ^ P * X := by
      rw [hM]; exact mul_le_mul_of_nonneg_left hPX (by positivity)
    have h2M : |m u| ≤ (|m 1| + |Ks|) * 3 ^ (p + 1) * X :=
      hmu.trans (mul_le_mul_of_nonneg_left hpX (by positivity))
    have h3M : 0 ≤ (|m 1| + |Ks|) * 3 ^ (p + 1) * X := by positivity
    have hMB : M ≤ B * X := by linarith
    have hMT : M + |m u| ≤ B * X := by linarith
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hFM u (by simp))
    have t1 : 100 * (Φ + Φ') * M / (w ^ 2 * Y) ≤ 100 * (Φ + Φ') * B * X * E :=
      calc 100 * (Φ + Φ') * M / (w ^ 2 * Y) = (100 * (Φ + Φ') * M) * (1 / (w ^ 2 * Y)) := by
            ring
        _ ≤ (100 * (Φ + Φ') * (B * X)) * E :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMB (by positivity)) hinv (by positivity)
              (by positivity)
        _ = 100 * (Φ + Φ') * B * X * E := by ring
    have t2 : 12 * Φ * (M + |m u|) / (w * Y) ≤ 12 * Φ * B * X * E :=
      calc 12 * Φ * (M + |m u|) / (w * Y) = (12 * Φ * (M + |m u|)) * (1 / (w * Y)) := by ring
        _ ≤ (12 * Φ * (B * X)) * E :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMT (by positivity)) hinv' (by positivity)
              (by positivity)
        _ = 12 * Φ * B * X * E := by ring
    have t0 : ε ≤ |K| * X * Real.exp (-c * u ^ ((1 : ℝ) / 3)) := by
      rw [hε]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAX (abs_nonneg _))
        (Real.exp_pos _).le
    have t3 : (100 * (Φ + Φ') * B * X + 12 * Φ * B * X) * E ≤
        (100 * (Φ + Φ') * B * X + 12 * Φ * B * X) * Real.exp (-c * u ^ ((1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hEc (by positivity)
    have hfin : Kt * X * Real.exp (-c * u ^ ((1 : ℝ) / 3)) =
        |K| * X * Real.exp (-c * u ^ ((1 : ℝ) / 3)) +
          (100 * (Φ + Φ') * B * X + 12 * Φ * B * X) * Real.exp (-c * u ^ ((1 : ℝ) / 3)) := by
      rw [hKt]; ring
    have hsplit : (100 * (Φ + Φ') * B * X + 12 * Φ * B * X) * E =
        100 * (Φ + Φ') * B * X * E + 12 * Φ * B * X * E := by ring
    rw [hfin]
    linarith
  refine ⟨⟨Kt, At, U, hrate⟩, ?_⟩
  have hW := hφ.windowHyp hη hFm hFgb
  have hclose : ∀ N : ℕ, ∃ C U' : ℝ, ∀ u, U' ≤ u →
      |RankAverage.smoothAvg φ η F u - m u| ≤ C * u ^ (-(N : ℝ)) := by
    intro N
    obtain ⟨C, hC⟩ := rpow_mul_exp_neg_cbrt_le (A := At) hc N
    refine ⟨Kt * C, max U 1, fun u hu => ?_⟩
    have hu1 : 1 ≤ u := le_of_max_le_right hu
    refine (hrate u (le_of_max_le_left hu)).trans ?_
    have := hC u hu1
    have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
    calc Kt * (1 + u) ^ At * Real.exp (-c * u ^ ((1 : ℝ) / 3))
        = Kt * ((1 + u) ^ At * Real.exp (-c * u ^ ((1 : ℝ) / 3))) := by ring
      _ ≤ Kt * (C * u ^ (-(N : ℝ))) := mul_le_mul_of_nonneg_left this hKt0
      _ = Kt * C * u ^ (-(N : ℝ)) := by ring
  refine ⟨P, fun N => ?_⟩
  obtain ⟨G, hGd, hGM⟩ := mellin_poles_of_windowAvg_close hW hA.expansion hclose N
  exact ⟨G, hGd, fun s hsP hsn => hGM s hsP hsn, residue_of_poles hGd⟩

end MellinAveraging.WhiteNoiseLimit

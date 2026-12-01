import Mathlib
import MellinAveraging.TridiagDE.Window
import MellinAveraging.WhiteNoiseLimit.Assembly

/-!
# The Mellin poles of the deterministic tridiagonal matrix with site and bond noise (§4.2)

* **`window_bound_DE`**: for all large bands `k`, every rank window `(y₀, y₀ + √Y]` inside the band
  `k` with margins has `|windowAvg F √Y y₀ - m_B(log₂ L_r)| ≤ K (1 + log₂ L_r)^A 2^{-min(c,1/2) k}`,
  `L_r = edgeRank (y₀ + √Y)` (all inputs I1′–I5′ discharged or assumed, numerics of
  `TridiagDE.Size`).
* `window_bounds_u_DE`: the per-window bounds in the form of
  `WhiteNoiseLimit.mellin_poles_of_window_bounds` (rate `min(c,1/2) (log 2/8)(2/3)^{1/3}`), via the
  exceptional interval of the smooth window (`exceptional_band_interval`) and the slow variation of
  `m_B` (`AiryInputs.slow`).
* `cornerStairDE_growth`: polynomial growth of the staircase (I1′).
* **`tridiagDE_mellin_poles`**: the headline theorem.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace MellinAveraging.TridiagDE

open MellinAveraging.CornerPhase MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerInputs MellinAveraging.WhiteNoiseLimit.CornerModel

/-! ### Numerical helpers -/

/-- `√(a t) ≤ (a + 1) √t`. -/
lemma sqrt_mul_le_succ_mul {a t : ℝ} (ha : 0 ≤ a) : Real.sqrt (a * t) ≤ (a + 1) * Real.sqrt t := by
  rw [Real.sqrt_mul ha]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

lemma rpow_three_eq {X : ℝ} : X ^ 3 = X ^ (3 : ℝ) := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The thresholds of `window_bound_DE`. -/
lemma thresholds_le {L1 L2 L3 LX L4a L4b L4c L5 LG kP kW kX kL k : ℕ}
    (h : max (max 1 (max (max (max L1 L2) (max L3 LX))
      (max (max L4a L4b) (max (max L4c L5) (max LG 2))))) (max (max kP kW) (max kX kL)) ≤ k) :
    1 ≤ k ∧ L1 ≤ k ∧ L2 ≤ k ∧ L3 ≤ k ∧ LX ≤ k ∧ L4a ≤ k ∧ L4b ≤ k ∧ L4c ≤ k ∧ L5 ≤ k ∧
      LG ≤ k ∧ 2 ≤ k ∧ kP ≤ k ∧ kW ≤ k ∧ kX ≤ k ∧ kL ≤ k := by
  simp only [max_le_iff] at h
  tauto

lemma cube_facts {k : ℕ} (hk : 1 ≤ k) : 20 ≤ (8 * k) ^ 3 ∧ k ≤ (8 * k) ^ 3 := by
  have h8 : 8 ≤ 8 * k := by omega
  have h := Nat.pow_le_pow_left h8 3
  have h2 : 8 * k ≤ (8 * k) ^ 3 := Nat.le_self_pow (by norm_num) _
  constructor <;> omega

/-- **The numerics of one window**: the eight error terms of `window_core_DE`, with the bounds of
`TridiagDE.Size` inserted, are `≤ K_c X^{A_c} E_r`. -/
lemma window_numerics_DE {X t Er cE ρ T A R1 R2 WS1 WS2 D1 D2 κ CT AT K1 A1 KX AX K4 A4 K4' A4'
      K5 A5 : ℝ}
    (hX1 : 1 ≤ X) (hκ : 0 ≤ κ) (hCT : 0 ≤ CT) (hAT : 0 ≤ AT)
    (hT : T = CT * X ^ AT) (hA : A = |K1| * X ^ |A1|)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (_hD10 : 0 < D1) (hD1 : 1 / D1 = t) (hD20 : 0 < D2)
    (hD2 : 1 / D2 ≤ t)
    (hEr : t ≤ Er) (hsq : Real.sqrt t ≤ Er) (hcE0 : 0 ≤ cE) (hcE : cE ≤ Er)
    (_hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 12 * (8 * κ + 16) * X ^ 3 * t)
    (hR1 : R1 ≤ T * t) (hR2 : R2 ≤ T ^ 2 * t) (hWS1 : WS1 ≤ T * t) (hWS2 : WS2 ≤ T ^ 2 * t) :
    A / D1 + (1 / D1 + |KX| * X ^ |AX| * t + T * (1 + κ) * X ^ 3 * t) + A * ρ +
        Real.sqrt (|K4'| * X ^ |A4'| + R2 + WS2) * Real.sqrt ρ + R1 +
        (WS1 + |K4| * X ^ |A4| / D2 + K5 * X ^ A5 * cE) ≤
      (|K1| + 1 + |KX| + CT * (1 + κ) + |K1| * (12 * (8 * κ + 16)) +
          ((|K4'| + 2 * CT ^ 2) * (12 * (8 * κ + 16)) + 1) + 2 * CT + |K4| + |K5|) *
        X ^ (|A1| + |AX| + |A4| + |A4'| + |A5| + 2 * AT + 3) * Er := by
  set Ac := |A1| + |AX| + |A4| + |A4'| + |A5| + 2 * AT + 3 with hAc
  set R0 := 12 * (8 * κ + 16) with hR0
  set Qc := (|K4'| + 2 * CT ^ 2) * R0 with hQc
  set P := X ^ Ac with hP
  have hX0 : 0 < X := by linarith
  have hEr0 : 0 ≤ Er := ht0.trans hEr
  have hR00 : 0 ≤ R0 := by rw [hR0]; positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by rw [hAc]; positivity)
  have hPE : 0 ≤ P * Er := by positivity
  have hle : ∀ a : ℝ, a ≤ Ac → X ^ a ≤ P := fun a ha => Real.rpow_le_rpow_of_exponent_le hX1 ha
  have hX3 : X ^ 3 = X ^ (3 : ℝ) := rpow_three_eq
  have n1 := abs_nonneg A1
  have n2 := abs_nonneg AX
  have n3 := abs_nonneg A4
  have n4 := abs_nonneg A4'
  have n5 := abs_nonneg A5
  have eA1 : |A1| ≤ Ac := by rw [hAc]; linarith
  have eAX : |AX| ≤ Ac := by rw [hAc]; linarith
  have eA4 : |A4| ≤ Ac := by rw [hAc]; linarith
  have eA5 : |A5| ≤ Ac := by rw [hAc]; linarith
  have eAT3 : AT + 3 ≤ Ac := by rw [hAc]; linarith
  have eAT : AT ≤ Ac := by rw [hAc]; linarith
  have eA13 : |A1| + 3 ≤ Ac := by rw [hAc]; linarith
  have eAg : |A4'| + 2 * AT + 3 ≤ Ac := by rw [hAc]; linarith
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAP : A ≤ |K1| * P := by rw [hA]; exact mul_le_mul_of_nonneg_left (hle _ eA1) (abs_nonneg _)
  have hTX3 : T * X ^ 3 ≤ CT * P := by
    rw [hT, mul_assoc, hX3, ← Real.rpow_add hX0]
    exact mul_le_mul_of_nonneg_left (hle _ eAT3) hCT
  have hTP : T ≤ CT * P := by
    rw [hT]
    exact mul_le_mul_of_nonneg_left (hle _ eAT) hCT
  have T1 : A / D1 ≤ |K1| * P * Er := by
    rw [div_eq_mul_one_div, hD1]
    exact mul_le_mul hAP hEr ht0 (by positivity)
  have T2 : 1 / D1 + |KX| * X ^ |AX| * t + T * (1 + κ) * X ^ 3 * t ≤
      (1 + |KX| + CT * (1 + κ)) * P * Er := by
    have e1 : 1 / D1 ≤ P * Er := by
      rw [hD1]; exact hEr.trans (le_mul_of_one_le_left hEr0 hP1)
    have e2 : |KX| * X ^ |AX| * t ≤ |KX| * P * Er :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hle _ eAX) (abs_nonneg _)) hEr ht0 (by positivity)
    have e3 : T * (1 + κ) * X ^ 3 * t ≤ CT * (1 + κ) * P * Er := by
      have : T * (1 + κ) * X ^ 3 = (1 + κ) * (T * X ^ 3) := by ring
      rw [this]
      have hκ0 : 0 ≤ 1 + κ := by positivity
      calc (1 + κ) * (T * X ^ 3) * t ≤ (1 + κ) * (CT * P) * Er :=
            mul_le_mul (mul_le_mul_of_nonneg_left hTX3 hκ0) hEr ht0 (by positivity)
        _ = CT * (1 + κ) * P * Er := by ring
    have : (1 + |KX| + CT * (1 + κ)) * P * Er = P * Er + |KX| * P * Er + CT * (1 + κ) * P * Er := by
      ring
    linarith
  have T3 : A * ρ ≤ |K1| * R0 * P * Er := by
    have hXA : X ^ |A1| * X ^ 3 ≤ P := by
      rw [hX3, ← Real.rpow_add hX0]
      exact hle _ eA13
    calc A * ρ ≤ A * (R0 * X ^ 3 * t) := mul_le_mul_of_nonneg_left hρ hA0
      _ = |K1| * R0 * (X ^ |A1| * X ^ 3) * t := by rw [hA]; ring
      _ ≤ |K1| * R0 * P * Er := by
          have hR0' : 0 ≤ |K1| * R0 := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hXA hR0') hEr ht0 (by positivity)
  have T4 : Real.sqrt (|K4'| * X ^ |A4'| + R2 + WS2) * Real.sqrt ρ ≤ (Qc + 1) * P * Er := by
    set M2 := |K4'| * X ^ |A4'| + 2 * T ^ 2 with hM2
    have hM20 : 0 ≤ M2 := by positivity
    have hMle : |K4'| * X ^ |A4'| + R2 + WS2 ≤ M2 := by
      have a1 : T ^ 2 * t ≤ T ^ 2 := mul_le_of_le_one_right (by positivity) ht1
      rw [hM2]; linarith
    have hT2 : T ^ 2 = CT ^ 2 * X ^ (2 * AT) := by
      rw [hT, mul_pow, ← Real.rpow_natCast (X ^ AT) 2, ← Real.rpow_mul hX0.le]
      rw [show AT * ((2 : ℕ) : ℝ) = 2 * AT by push_cast; ring]
    have hM2le : M2 * X ^ 3 ≤ (|K4'| + 2 * CT ^ 2) * X ^ (|A4'| + 2 * AT + 3) := by
      have b1 : X ^ |A4'| ≤ X ^ (|A4'| + 2 * AT) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have b2 : X ^ (2 * AT) ≤ X ^ (|A4'| + 2 * AT) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have b3 : X ^ (|A4'| + 2 * AT + 3) = X ^ (|A4'| + 2 * AT) * X ^ 3 := by
        rw [hX3, ← Real.rpow_add hX0]
      rw [b3, hM2, hT2]
      have hX30 : 0 ≤ X ^ 3 := by positivity
      have c1 : |K4'| * X ^ |A4'| ≤ |K4'| * X ^ (|A4'| + 2 * AT) :=
        mul_le_mul_of_nonneg_left b1 (abs_nonneg _)
      have c2 : 2 * (CT ^ 2 * X ^ (2 * AT)) ≤ 2 * CT ^ 2 * X ^ (|A4'| + 2 * AT) := by
        have := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ CT ^ 2)
        linarith
      have := mul_le_mul_of_nonneg_right (add_le_add c1 c2) hX30
      calc (|K4'| * X ^ |A4'| + 2 * (CT ^ 2 * X ^ (2 * AT))) * X ^ 3
          ≤ (|K4'| * X ^ (|A4'| + 2 * AT) + 2 * CT ^ 2 * X ^ (|A4'| + 2 * AT)) * X ^ 3 := this
        _ = (|K4'| + 2 * CT ^ 2) * (X ^ (|A4'| + 2 * AT) * X ^ 3) := by ring
    have hMρ : M2 * ρ ≤ Qc * P * t := by
      calc M2 * ρ ≤ M2 * (R0 * X ^ 3 * t) := mul_le_mul_of_nonneg_left hρ hM20
        _ = R0 * (M2 * X ^ 3) * t := by ring
        _ ≤ R0 * ((|K4'| + 2 * CT ^ 2) * X ^ (|A4'| + 2 * AT + 3)) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2le hR00) ht0
        _ ≤ R0 * ((|K4'| + 2 * CT ^ 2) * P) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hle _ eAg) (by positivity)) hR00) ht0
        _ = Qc * P * t := by rw [hQc]; ring
    have hQc0 : 0 ≤ Qc := by rw [hQc]; positivity
    have hQP : 0 ≤ Qc * P := by positivity
    calc Real.sqrt (|K4'| * X ^ |A4'| + R2 + WS2) * Real.sqrt ρ
        ≤ Real.sqrt M2 * Real.sqrt ρ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMle) (Real.sqrt_nonneg _)
      _ = Real.sqrt (M2 * ρ) := (Real.sqrt_mul hM20 ρ).symm
      _ ≤ Real.sqrt ((Qc * P) * t) := Real.sqrt_le_sqrt hMρ
      _ ≤ (Qc * P + 1) * Real.sqrt t := sqrt_mul_le_succ_mul hQP
      _ ≤ ((Qc + 1) * P) * Er := by
          have : Qc * P + 1 ≤ (Qc + 1) * P := by
            have := le_mul_of_one_le_right zero_le_one hP1
            linarith
          exact mul_le_mul this hsq (Real.sqrt_nonneg _) (by positivity)
      _ = (Qc + 1) * P * Er := by ring
  have T5 : R1 ≤ CT * P * Er := hR1.trans (mul_le_mul hTP hEr ht0 (by positivity))
  have T6 : WS1 ≤ CT * P * Er := hWS1.trans (mul_le_mul hTP hEr ht0 (by positivity))
  have T7 : |K4| * X ^ |A4| / D2 ≤ |K4| * P * Er := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hle _ eA4) (abs_nonneg _)) (hD2.trans hEr)
      (by positivity) (by positivity)
  have T8 : K5 * X ^ A5 * cE ≤ |K5| * P * Er :=
    mul_le_mul ((le_abs_mul_rpow_abs hX1).trans (mul_le_mul_of_nonneg_left (hle _ eA5)
      (abs_nonneg _))) hcE hcE0 (by positivity)
  have hsum : (|K1| + 1 + |KX| + CT * (1 + κ) + |K1| * R0 + (Qc + 1) + 2 * CT + |K4| + |K5|) * P *
      Er = |K1| * P * Er + (1 + |KX| + CT * (1 + κ)) * P * Er + |K1| * R0 * P * Er +
      (Qc + 1) * P * Er + CT * P * Er + CT * P * Er + |K4| * P * Er + |K5| * P * Er := by
    ring
  rw [hsum]
  linarith

set_option maxHeartbeats 4000000 in
/-- **One rank window inside the band `k`** (all inputs): for all large bands `k`, if
`2^{(8k)³} + √Y ≤ y₀`, `y₀ + 2√Y < 2^{(8(k+1))³}` and `Y/2 ≤ y₀ ≤ 2Y`, then
`|windowAvg F √Y y₀ - m_B(log₂ L_r)| ≤ K (1 + log₂ L_r)^A 2^{-min(c,1/2) k}`,
`L_r = edgeRank (y₀ + √Y)`. -/
theorem window_bound_DE (hPNT : Literature.PNTExplicitExponent) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : 0 < C) (hC32 : 32 ≤ C ^ 2) (hI4 : DEGaussI4 β) {c : ℝ}
    (hc : 0 < c) (hI5 : DEWhiteI5 β c) :
    ∃ K A : ℝ, ∃ k₀ : ℕ, ∀ (Y y₀ : ℝ) (k : ℕ), k₀ ≤ k →
      (2 : ℝ) ^ ((8 * k) ^ 3) + Real.sqrt Y ≤ y₀ →
      y₀ + 2 * Real.sqrt Y < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3) → Y ≤ 2 * y₀ → y₀ ≤ 2 * Y →
      |EdgeWindow.windowAvg (cornerStairDE C β) (Real.sqrt Y) y₀ -
          AiryExpansion.airyMomentB β (Real.logb 2 (EdgeWindow.edgeRank (y₀ + Real.sqrt Y)))| ≤
        K * (1 + Real.logb 2 (EdgeWindow.edgeRank (y₀ + Real.sqrt Y))) ^ A *
          (2 : ℝ) ^ (-(min c (1 / 2) * k)) := by
  have hCI := BondNoise.deCornerInputs β hβ (C := C) (by linarith)
  obtain ⟨K1, A1, L1, hI1⟩ := hCI.bound
  obtain ⟨L2, hI2⟩ := hCI.weights
  obtain ⟨L3, hI3⟩ := hCI.localize
  obtain ⟨KX, AX, LX, hX⟩ := (CrossRank.deCrossRank hβ).poly
  obtain ⟨L4a, hI4t⟩ := hI4.taylor
  obtain ⟨K4, A4, L4b, hI4r⟩ := hI4.real_bound
  obtain ⟨K4', A4', L4c, hI4s⟩ := hI4.second_moment
  obtain ⟨K5, A5, L5, hI5r⟩ := hI5.rate
  obtain ⟨kP, hkP⟩ := prunedFractionDE_le hPNT hC hC32
  obtain ⟨kW, hkW⟩ := window_tiny_DE β hβ
  obtain ⟨kX, hkX⟩ := cross_tiny_DE' β KX AX
  obtain ⟨kL, hkL⟩ := lip_tiny_DE' β hβ
  obtain ⟨LG, hLG⟩ := eventually_polylog_le_cbrt (32 * |depthConst β| + 48)
  refine ⟨|K1| + 1 + |KX| + (∏ a, 6 * ((1 + 1 / β a) * Real.sqrt (1 + 1 / β a))) *
      (1 + |depthConst β|) + |K1| * (12 * (8 * |depthConst β| + 16)) +
      ((|K4'| + 2 * (∏ a, 6 * ((1 + 1 / β a) * Real.sqrt (1 + 1 / β a))) ^ 2) *
        (12 * (8 * |depthConst β| + 16)) + 1) +
      2 * (∏ a, 6 * ((1 + 1 / β a) * Real.sqrt (1 + 1 / β a))) + |K4| + |K5|,
    |A1| + |AX| + |A4| + |A4'| + |A5| + 2 * ((5 / 2 : ℝ) * n) + 3,
    max (max 1 (max (max (max L1 L2) (max L3 LX))
      (max (max L4a L4b) (max (max L4c L5) (max LG 2))))) (max (max kP kW) (max kX kL)),
    fun Y y₀ k hk hlo hhi hY hY' => ?_⟩
  obtain ⟨hk1, hL1k, hL2k, hL3k, hLXk, hL4ak, hL4bk, hL4ck, hL5k, hLGk, h2k, hkP', hkW', hkX',
    hkL'⟩ := thresholds_le hk
  obtain ⟨h8k, hkk⟩ := cube_facts hk1
  -- sizes
  have hW0 : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
  have hB20 : (2 : ℝ) ^ 20 ≤ 2 ^ ((8 * k) ^ 3) := two_pow_mono h8k
  have hy₀B : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y₀ := by linarith
  have hy₀20 : (2 : ℝ) ^ 20 ≤ y₀ := le_trans hB20 hy₀B
  have hy₀' : (1048576 : ℝ) ≤ y₀ := by norm_num at hy₀20; linarith
  have hy₀3 : 3 ≤ y₀ := by linarith
  have hY0 : 0 < Y := by linarith
  have hkB : (k : ℝ) ≤ 2 ^ ((8 * k) ^ 3) := by
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ ((8 * k) ^ 3) := two_pow_mono hkk
    linarith
  have hy₀k : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * y₀ / 3 := by
    have h4 : (2 : ℝ) ^ ((8 * k) ^ 3) = 2 ^ ((8 * k) ^ 3 - 2) * 2 ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (le_trans (by norm_num) h8k)]
    have : (0 : ℝ) ≤ 2 ^ ((8 * k) ^ 3 - 2) := by positivity
    linarith
  -- the top rank
  obtain ⟨hc2W, hy₀c, hy₀Lr⟩ := rankWindow_top hy₀20 hY hY'
  have hkLr : k ≤ EdgeWindow.edgeRank (y₀ + Real.sqrt Y) := by
    have : (k : ℝ) ≤ EdgeWindow.edgeRank (y₀ + Real.sqrt Y) := by linarith
    exact_mod_cast this
  obtain ⟨Lr, hLr⟩ : ∃ Lr, Lr = EdgeWindow.edgeRank (y₀ + Real.sqrt Y) := ⟨_, rfl⟩
  rw [← hLr] at hkLr hy₀c hy₀Lr ⊢
  have hLr2 : 2 ≤ Lr := le_trans h2k hkLr
  have hLr1 : 1 ≤ Lr := le_trans (by norm_num) hLr2
  have hG := hLG Lr (le_trans hLGk hkLr)
  obtain ⟨hD16, -, -, hGN⟩ := depth_window_facts β hLr1 hG
  have hDc := (Nat.cast_nonneg (cornerDepth β Lr) : (0 : ℝ) ≤ _)
  have hD2 : 2 * cornerDepth β Lr + 2 ≤ Lr := by
    have : ((2 * cornerDepth β Lr + 2 : ℕ) : ℝ) ≤ Lr := by push_cast; linarith
    exact_mod_cast this
  have hD2' : 2 * cornerDepth β Lr + 2 < Lr := by
    have : ((2 * cornerDepth β Lr + 2 : ℕ) : ℝ) < Lr := by push_cast; linarith
    exact_mod_cast this
  have hD4 : 4 * cornerDepth β Lr ≤ Lr := by
    have : ((4 * cornerDepth β Lr : ℕ) : ℝ) ≤ Lr := by push_cast; linarith
    exact_mod_cast this
  have hD8 : 8 * cornerDepth β Lr ≤ Lr := by
    have : ((8 * cornerDepth β Lr : ℕ) : ℝ) ≤ Lr := by push_cast; linarith
    exact_mod_cast this
  -- the band of the reference rank
  have hWpos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hband : rankBand Lr = k := by
    have := (window_rank_band β hk1 hlo hhi hY hY' hy₀20 hLr hG (x := y₀ + Real.sqrt Y)
      ⟨by linarith, le_rfl⟩).2.2.2.2.2.2.2.2
    rwa [← hLr] at this
  -- the weights at the reference rank
  obtain ⟨w, hw, hwP⟩ := hI2 Lr (le_trans hL2k hkLr) (cornerDepth β Lr) hD4
  -- abbreviations
  have hX1 : 1 ≤ 1 + Real.logb 2 Lr := by have := logb_nat_nonneg Lr; linarith
  have hT : traceBound β Lr = (∏ a, 6 * ((1 + 1 / β a) * Real.sqrt (1 + 1 / β a))) *
      (1 + Real.logb 2 Lr) ^ ((5 / 2 : ℝ) * n) := traceBound_eq β Lr
  have hCT0 : 0 ≤ ∏ a, 6 * ((1 + 1 / β a) * Real.sqrt (1 + 1 / β a)) :=
    Finset.prod_nonneg fun a _ => by have := hβ a; positivity
  have hT0 : 0 ≤ traceBound β Lr := traceBound_nonneg hβ Lr
  have ht0 : (0 : ℝ) ≤ 2 ^ (-(k : ℝ)) := by positivity
  have ht1 : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have htk : 1 / (2 : ℝ) ^ k = 2 ^ (-(k : ℝ)) := (two_rpow_neg_nat k).symm
  have hy₀c' : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ 2 * (Lr : ℝ) ^ ((2 : ℝ) / 3) := le_trans hy₀B hy₀c
  have hL3k' : (L3 : ℝ) ≤ y₀ := by
    have : (L3 : ℝ) ≤ k := by exact_mod_cast hL3k
    linarith
  have hL1k' : (L1 : ℝ) ≤ y₀ := by
    have : (L1 : ℝ) ≤ k := by exact_mod_cast hL1k
    linarith
  -- `hPre`
  have hPre := window_hPre_DE C β hk1 hlo hhi hY hY' hy₀20 hLr hG (KX := KX) (AX := AX)
    (eX := |KX| * (1 + Real.logb 2 Lr) ^ |AX| * 2 ^ (-(k : ℝ)))
    (eL := traceBound β Lr * (1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3 * 2 ^ (-(k : ℝ)))
    w hw (fun a => hwP a k)
    (fun L hLLr hy₀L h4L => hI3 L Lr k (by
        have : (L3 : ℝ) ≤ L := le_trans hL3k' hy₀L
        exact_mod_cast this) hLLr hk1 (le_trans hy₀B hy₀L) h4L)
    (fun L hd a ha => hX L Lr (cornerDepth β Lr) k (le_trans hLXk hkLr) hD8 hd a
      (2 * MbandDE k) (by have := MbandDE_nonneg k; linarith) ha)
    (fun L h1 h2 h3 => hkX k hkX' L Lr hy₀c' h1 h2 h3)
    (fun L h1 h2 h3 => hkL k hkL' L Lr hy₀c' h1 h2 h3)
  -- I1′ on the window ranks
  have hbdx : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt Y), ∀ v : ℂ, ‖v‖ ≤ 2 →
      ‖cornerZDE C β (EdgeWindow.edgeRank x) v‖ ≤ |K1| * (1 + Real.logb 2 Lr) ^ |A1| := by
    intro x hx v hv
    obtain ⟨hy₀L, h1, -⟩ := window_rank_band β hk1 hlo hhi hY hY' hy₀20 hLr hG hx
    have hL1 : L1 ≤ EdgeWindow.edgeRank x := by
      have : (L1 : ℝ) ≤ EdgeWindow.edgeRank x := le_trans hL1k' hy₀L
      exact_mod_cast this
    refine (hI1 _ hL1 v hv).trans ?_
    have hLpos : (0 : ℝ) < EdgeWindow.edgeRank x := by linarith
    have hXL1 : 1 ≤ 1 + Real.logb 2 (EdgeWindow.edgeRank x) := by
      have := logb_nat_nonneg (EdgeWindow.edgeRank x); linarith
    have hXL : 1 + Real.logb 2 (EdgeWindow.edgeRank x) ≤ 1 + Real.logb 2 Lr := by
      have : Real.logb 2 (EdgeWindow.edgeRank x) ≤ Real.logb 2 Lr :=
        Real.logb_le_logb_of_le (by norm_num) hLpos (by exact_mod_cast h1)
      linarith
    calc K1 * (1 + Real.logb 2 (EdgeWindow.edgeRank x)) ^ A1
        ≤ |K1| * (1 + Real.logb 2 (EdgeWindow.edgeRank x)) ^ |A1| := le_abs_mul_rpow_abs hXL1
      _ ≤ |K1| * (1 + Real.logb 2 Lr) ^ |A1| := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) hXL (abs_nonneg _)) (abs_nonneg _)
  have hFA : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt Y), |cornerFDE C β (EdgeWindow.edgeRank x)| ≤
      |K1| * (1 + Real.logb 2 Lr) ^ |A1| := fun x hx =>
    (Complex.abs_re_le_norm _).trans (hbdx x hx 1 (by norm_num))
  -- I4, I5 at the reference rank
  have htaylor := hI4t Lr (le_trans hL4ak hkLr)
  have hsm := (hI4s Lr (le_trans hL4ck hkLr)).trans (le_abs_mul_rpow_abs hX1)
  have htail := (hI4r Lr (le_trans hL4bk hkLr)).trans (le_abs_mul_rpow_abs hX1)
  have h5 := hI5r Lr (le_trans hL5k hkLr)
  rw [hband] at h5
  have he_loc : 0 ≤ 1 / 2 ^ k + |KX| * (1 + Real.logb 2 Lr) ^ |AX| * 2 ^ (-(k : ℝ)) +
      traceBound β Lr * (1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3 * 2 ^ (-(k : ℝ)) := by
    positivity
  have hcore := window_core_DE C β hβ hk1 hY0 hy₀3 hy₀k hLr2 hD2 hband w (fun a => hwP a k)
    (relGrid (gridSizeDE β Lr)) he_loc (fun x hx _ => hbdx x hx) hPre hFA htaylor hsm htail h5
  refine hcore.trans ?_
  -- the pruned fraction
  have hρ1 : ∑ x₀ ∈ relGrid (gridSizeDE β Lr), prunedFractionDE k C Y y₀ x₀ ≤
      (gridSizeDE β Lr : ℝ) * (12 * 2 ^ (-(k : ℝ))) := by
    calc ∑ x₀ ∈ relGrid (gridSizeDE β Lr), prunedFractionDE k C Y y₀ x₀
        ≤ ∑ _x₀ ∈ relGrid (gridSizeDE β Lr), (12 * (2 : ℝ) ^ (-(k : ℝ))) :=
          Finset.sum_le_sum fun x₀ _ => by
            have h1 := prunedFractionDE_le_two k C hY0 y₀ x₀
            have h2 := hkP k hkP' (2 * Y) (by linarith) y₀ x₀
            linarith
      _ = ((relGrid (gridSizeDE β Lr)).card : ℝ) * (12 * 2 ^ (-(k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_relGrid_le _) (by positivity)
  have hN : (gridSizeDE β Lr : ℝ) ≤ (8 * |depthConst β| + 16) * (1 + Real.logb 2 Lr) ^ 3 := by
    unfold gridSizeDE
    push_cast
    have hG0 : 0 ≤ 4 * ((cornerDepth β Lr : ℝ) + 1) / (Lr : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have := Nat.ceil_lt_add_one hG0
    linarith [hGN]
  have hρ2 : ∑ x₀ ∈ relGrid (gridSizeDE β Lr), prunedFractionDE k C Y y₀ x₀ ≤
      12 * (8 * |depthConst β| + 16) * (1 + Real.logb 2 Lr) ^ 3 * 2 ^ (-(k : ℝ)) := by
    refine hρ1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right hN (by positivity)) ?_)
    ring
  have hρ0 : 0 ≤ ∑ x₀ ∈ relGrid (gridSizeDE β Lr), prunedFractionDE k C Y y₀ x₀ :=
    Finset.sum_nonneg fun _ _ => measureReal_nonneg
  obtain ⟨hW1', hW2', hW3', hW4'⟩ :=
    hkW k hkW' Lr (cornerDepth β Lr) w (traceBound β Lr) hT0 hw hD2' Y y₀ hy₀B hY'
  -- the rate
  have hr0 : 0 < min c (1 / 2) := lt_min hc (by norm_num)
  have hrc : min c (1 / 2) ≤ c := min_le_left _ _
  have hr2 : min c (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr1 : min c (1 / 2) * k ≤ k := by
    have := mul_le_mul_of_nonneg_right hr2 hk0; linarith
  have htE : (2 : ℝ) ^ (-(k : ℝ)) ≤ 2 ^ (-(min c (1 / 2) * k)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsqE : Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) ≤ 2 ^ (-(min c (1 / 2) * k)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_right hr2 hk0
    linarith
  have hcE : (2 : ℝ) ^ (-(c * k)) ≤ 2 ^ (-(min c (1 / 2) * k)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_right hrc hk0
    linarith
  have hD2pos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have hD2le : 1 / (2 : ℝ) ^ (k + 1) ≤ 2 ^ (-(k : ℝ)) := by
    rw [← htk]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
  exact window_numerics_DE hX1 (abs_nonneg _) hCT0 (by positivity) hT rfl ht0 ht1 (by positivity)
    htk hD2pos hD2le htE hsqE (by positivity) hcE hρ0 hρ2 hW1' hW2' hW3' hW4'

/-! ### From the band of a window to the centre `u` -/

/-- The smooth window `[edgeY (u - w), edgeY (u + w)]`, `w ≤ 1/2`, lies in `[Y/2, 2Y]`. -/
lemma smooth_window_mem {u w y₀ : ℝ} (hw : w ≤ 1 / 2) (h1 : edgeY (u - w) ≤ y₀)
    (h2 : y₀ ≤ edgeY (u + w)) : edgeY u / 2 ≤ y₀ ∧ y₀ ≤ 2 * edgeY u := by
  have hY0 : 0 < edgeY u := EdgeWindow.edgeY_pos u
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have e1 : edgeY (u - 1 / 2) ≤ edgeY (u - w) := EdgeWindow.edgeY_le_edgeY (by linarith)
    have e2 : edgeY u / 2 ≤ edgeY (u - 1 / 2) := by
      rw [sub_eq_add_neg, EdgeWindow.edgeY_add]
      have h3 : 1 / 2 ≤ Real.exp (2 * Real.log 2 / 3 * (-(1 / 2))) := by
        calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 hY0.le
      linarith
    linarith
  · have e1 : edgeY (u + w) ≤ edgeY (u + 1 / 2) := EdgeWindow.edgeY_le_edgeY (by linarith)
    have e2 : edgeY (u + 1 / 2) ≤ 2 * edgeY u := by
      rw [EdgeWindow.edgeY_add]
      have h3 : Real.exp (2 * Real.log 2 / 3 * (1 / 2)) ≤ 2 := by
        calc Real.exp (2 * Real.log 2 / 3 * (1 / 2)) ≤ Real.exp (Real.log 2) :=
              Real.exp_le_exp.2 (by linarith)
          _ = 2 := Real.exp_log (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left h3 hY0.le
      linarith
    linarith

/-- `e^{-a u} ≤ e^{-c u^{1/3}}` for `u ≥ max 1 ((c/a)^{3/2})`. -/
lemma exp_lin_le_exp_cbrt' {a c u : ℝ} (ha : 0 < a) (hc : 0 < c) (hu1 : 1 ≤ u)
    (hu : (c / a) ^ ((3 : ℝ) / 2) ≤ u) :
    Real.exp (-a * u) ≤ Real.exp (-c * u ^ ((1 : ℝ) / 3)) := by
  have hu0 : 0 < u := by linarith
  have h23 : c / a ≤ u ^ ((2 : ℝ) / 3) := by
    have := Real.rpow_le_rpow (by positivity) hu (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
      Real.rpow_one] at this
  have h13 : 0 ≤ u ^ ((1 : ℝ) / 3) := by positivity
  have e1 : a * (c / a) = c := by field_simp
  have e2 : a * u ^ ((2 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) = a * u := by
    rw [mul_assoc, ← Real.rpow_add hu0]; norm_num
  have key : c * u ^ ((1 : ℝ) / 3) ≤ a * u := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h23 ha.le) h13
    rw [e1, e2] at this
    exact this
  exact Real.exp_le_exp.2 (by linarith)

/-- `2^{513} ≤ edgeY u` for `u ≥ 770`. -/
lemma edgeY_ge_two_pow {u : ℝ} (hu : 770 ≤ u) : (2 : ℝ) ^ 513 ≤ edgeY u := by
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [EdgeWindow.edgeY_eq_exp, ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 513), Real.log_pow]
  have h1 : Real.exp (((513 : ℕ) : ℝ) * Real.log 2) ≤ Real.exp (2 * Real.log 2 / 3 * u) :=
    Real.exp_le_exp.2 (by push_cast; nlinarith)
  have h2 : 0 ≤ Real.exp (2 * Real.log 2 / 3 * u) := (Real.exp_pos _).le
  linarith

/-- `8/√y₀ ≤ 16 e^{-(log 2/3) u}` for `y₀ ≥ edgeY u / 2`. -/
lemma eight_div_sqrt_le {u y₀ : ℝ} (hy : edgeY u / 2 ≤ y₀) :
    8 / Real.sqrt y₀ ≤ 16 * Real.exp (-(Real.log 2 / 3) * u) := by
  set e := Real.exp (Real.log 2 / 3 * u) with he
  have he0 : 0 < e := Real.exp_pos _
  have hY : edgeY u = 3 / 2 * e ^ 2 := by
    rw [EdgeWindow.edgeY_eq_exp, he, sq, ← Real.exp_add]; ring_nf
  have hsq : e / 2 ≤ Real.sqrt y₀ := by
    rw [Real.le_sqrt (by positivity) (by nlinarith)]
    nlinarith
  have hs0 : 0 < Real.sqrt y₀ := lt_of_lt_of_le (by positivity) hsq
  rw [neg_mul, Real.exp_neg, ← he, div_le_iff₀ hs0]
  have : 16 * e⁻¹ * (e / 2) = 8 := by field_simp; norm_num
  nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 16 * e⁻¹)]

/-- Slow variation of `m` across one unit: `|m s - m u| ≤ |K| (3 + u)^p |s - u|`. -/
lemma slow_abs_le {m : ℝ → ℝ} {Ks : ℝ} {p : ℕ}
    (hslow : ∀ t u : ℝ, 1 ≤ t → t ≤ u → |m u - m t| ≤ Ks * (2 + u) ^ p * (u - t))
    {s u : ℝ} (hs : 1 ≤ s) (hu : 1 ≤ u) (hsu : |s - u| ≤ 1) :
    |m s - m u| ≤ |Ks| * (3 + u) ^ p * |s - u| := by
  rcases le_total s u with h | h
  · rw [abs_sub_comm (m s), abs_sub_comm s, abs_of_nonneg (by linarith : 0 ≤ u - s)]
    refine (hslow s u hs h).trans ?_
    have h1 : (2 + u) ^ p ≤ (3 + u) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
    have h2 : 0 ≤ u - s := by linarith
    calc Ks * (2 + u) ^ p * (u - s) ≤ |Ks| * (2 + u) ^ p * (u - s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
            (by positivity)) h2
      _ ≤ |Ks| * (3 + u) ^ p * (u - s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2
  · rw [abs_of_nonneg (by linarith : 0 ≤ s - u)]
    refine (hslow u s hu h).trans ?_
    have hs1 : s ≤ u + 1 := by have := (abs_le.mp hsu).2; linarith
    have h1 : (2 + s) ^ p ≤ (3 + u) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
    have h2 : 0 ≤ s - u := by linarith
    calc Ks * (2 + s) ^ p * (s - u) ≤ |Ks| * (2 + s) ^ p * (s - u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
            (by positivity)) h2
      _ ≤ |Ks| * (3 + u) ^ p * (s - u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2

/-- **The band rate at the centre**: for `k` the edge scale of `u` and `k ≤ k' + 1`,
`2^{-r k'} ≤ 4 e^{-r c₀ u^{1/3}}`, `c₀ = (log 2/8)(2/3)^{1/3}`, `0 ≤ r ≤ 1`. -/
lemma two_rpow_neg_rate_le {u r : ℝ} (hu : 0 ≤ u) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {k k' : ℕ}
    (h1 : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ edgeY u) (h2 : edgeY u < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3))
    (hkk : k ≤ k' + 1) :
    (2 : ℝ) ^ (-(r * k')) ≤
      4 * Real.exp (-(r * (Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3))) * u ^ ((1 : ℝ) / 3)) := by
  set c₀ := Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3)
  have h := two_rpow_neg_le_of_edgeScale hu h1 h2
  have hkk' : (k : ℝ) - 1 ≤ k' := by
    have : (k : ℝ) ≤ k' + 1 := by exact_mod_cast hkk
    linarith
  have hA : (2 : ℝ) ^ (-(r * k')) ≤ 2 ^ (-(r * ((k : ℝ) - 1))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hB : (2 : ℝ) ^ (-(r * ((k : ℝ) - 1))) = 2 ^ r * (2 ^ (-(k : ℝ))) ^ r := by
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    ring_nf
  have hC : (2 ^ (-(k : ℝ)) : ℝ) ^ r ≤ (2 * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3))) ^ r :=
    Real.rpow_le_rpow (by positivity) h hr0
  have hD : (2 * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3))) ^ r =
      2 ^ r * Real.exp (-(r * c₀) * u ^ ((1 : ℝ) / 3)) := by
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have h2r : (2 : ℝ) ^ r ≤ 2 := by
    calc (2 : ℝ) ^ r ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1
      _ = 2 := Real.rpow_one 2
  have h2r0 : (0 : ℝ) ≤ 2 ^ r := by positivity
  have hE0 : 0 ≤ Real.exp (-(r * c₀) * u ^ ((1 : ℝ) / 3)) := (Real.exp_pos _).le
  calc (2 : ℝ) ^ (-(r * k')) ≤ 2 ^ r * (2 ^ (-(k : ℝ))) ^ r := hA.trans hB.le
    _ ≤ 2 ^ r * (2 ^ r * Real.exp (-(r * c₀) * u ^ ((1 : ℝ) / 3))) :=
        mul_le_mul_of_nonneg_left (hC.trans hD.le) h2r0
    _ ≤ 2 * (2 * Real.exp (-(r * c₀) * u ^ ((1 : ℝ) / 3))) := by gcongr
    _ = 4 * Real.exp (-(r * c₀) * u ^ ((1 : ℝ) / 3)) := by ring

set_option maxHeartbeats 2000000 in
/-- **The per-window bounds at the centre `u`** (the hypothesis `hwin` of
`WhiteNoiseLimit.mellin_poles_of_window_bounds`), with rate `min(c,1/2) (log 2/8)(2/3)^{1/3}`:
off one exceptional interval of length `3√Y`, every window of the smooth window around `u` has
`|windowAvg F √Y y₀ - m_B(u)| ≤ K (1+u)^A e^{-rate u^{1/3}}`. -/
theorem window_bounds_u_DE (hPNT : Literature.PNTExplicitExponent) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : 0 < C) (hC32 : 32 ≤ C ^ 2) (hI4 : DEGaussI4 β) {c : ℝ}
    (hc : 0 < c) (hI5 : DEWhiteI5 β c) {f : ℤ → ℝ}
    (hA : AiryInputs (AiryExpansion.airyMomentB β) n f) {η : ℝ} (hη : 0 < η) :
    ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∃ c₁ : ℝ, ∀ y₀,
      edgeY (u - Real.exp (-η * u)) ≤ y₀ → y₀ ≤ edgeY (u + Real.exp (-η * u)) →
      y₀ ∉ Set.Icc c₁ (c₁ + 3 * Real.sqrt (edgeY u)) →
      |EdgeWindow.windowAvg (cornerStairDE C β) (Real.sqrt (edgeY u)) y₀ -
          AiryExpansion.airyMomentB β u| ≤
        K * (1 + u) ^ A * Real.exp (-(min c (1 / 2) *
          (Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3))) * u ^ ((1 : ℝ) / 3)) := by
  obtain ⟨Kw, Aw, kw, hW⟩ := window_bound_DE hPNT β hβ hC hC32 hI4 hc hI5
  obtain ⟨Ks, p, hslow⟩ := hA.slow
  have hr0 : 0 < min c (1 / 2) := lt_min hc (by norm_num)
  have hr1 : min c (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₀0 : 0 < Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  set rate := min c (1 / 2) * (Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3)) with hrate
  have hrate0 : 0 < rate := by positivity
  refine ⟨4 * |Kw| * 2 ^ |Aw| + 17 * |Ks| * 3 ^ p, |Aw| + p,
    max (max 770 (Real.log 2 / η)) (max ((3 / 2) * (8 * (((kw + 1 : ℕ) : ℝ) + 1)) ^ 3)
      (max ((rate / η) ^ ((3 : ℝ) / 2)) ((rate / (Real.log 2 / 3)) ^ ((3 : ℝ) / 2)))),
    fun u hu => ?_⟩
  have hu770 : 770 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have huη : Real.log 2 / η ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have huk : (3 / 2) * (8 * (((kw + 1 : ℕ) : ℝ) + 1)) ^ 3 ≤ u :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hur1 : (rate / η) ^ ((3 : ℝ) / 2) ≤ u :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hu
  have hur2 : (rate / (Real.log 2 / 3)) ^ ((3 : ℝ) / 2) ≤ u :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hY513 : (2 : ℝ) ^ 513 ≤ edgeY u := edgeY_ge_two_pow hu770
  have hw : Real.exp (-η * u) ≤ 1 / 2 := by
    have hlu : Real.log 2 ≤ η * u := by rw [div_le_iff₀ hη] at huη; linarith
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [← h2]
    exact Real.exp_le_exp.2 (by linarith)
  have hw0 : 0 < Real.exp (-η * u) := Real.exp_pos _
  obtain ⟨k, hk1, hk1', hk2'⟩ := exists_edgeScale (le_trans (two_pow_mono (by norm_num)) hY513)
  have hkw : kw + 1 ≤ k := le_edgeScale (kw + 1) huk hk1' hk2'
  obtain ⟨c₁, hc₁⟩ := exceptional_band_interval hY513 hw rfl hk1 hk1' hk2'
  clear hY513
  refine ⟨c₁, fun y₀ h1 h2 h3 => ?_⟩
  obtain ⟨hk'1, hlo, hhi, hkk'⟩ := hc₁ y₀ h1 h2 h3
  obtain ⟨hYy₀, hy₀Y⟩ := smooth_window_mem hw h1 h2
  have hkw' : kw ≤ CornerPhase.bandScale y₀ := by omega
  have hwin := hW (edgeY u) y₀ (CornerPhase.bandScale y₀) hkw' hlo hhi (by linarith) hy₀Y
  -- the reference rank and its logarithm
  obtain ⟨h20, -⟩ := cube_facts hk'1
  have hy₀20 : (2 : ℝ) ^ 20 ≤ y₀ :=
    le_trans (two_pow_mono h20) (le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hlo)
  have hy₀0 : 0 < y₀ := lt_of_lt_of_le (by positivity) hy₀20
  obtain ⟨Lr, hLr⟩ : ∃ Lr, Lr = EdgeWindow.edgeRank (y₀ + Real.sqrt (edgeY u)) := ⟨_, rfl⟩
  rw [← hLr] at hwin
  have hcentre := rankWindow_logb_centre hy₀20 (by linarith) hy₀Y rfl hLr
  have hU1 : u - Real.exp (-η * u) ≤ EdgeWindow.edgeU y₀ := by
    have := EdgeWindow.edgeU_le_edgeU (EdgeWindow.edgeY_pos _) h1
    rwa [EdgeWindow.edgeU_edgeY] at this
  have hU2 : EdgeWindow.edgeU y₀ ≤ u + Real.exp (-η * u) := by
    have := EdgeWindow.edgeU_le_edgeU hy₀0 h2
    rwa [EdgeWindow.edgeU_edgeY] at this
  have hsqy : 1024 ≤ Real.sqrt y₀ := by
    rw [Real.le_sqrt (by norm_num) hy₀0.le]
    calc (1024 : ℝ) ^ 2 = 2 ^ 20 := by norm_num
      _ ≤ y₀ := hy₀20
  have h8 : 8 / Real.sqrt y₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hdist : |Real.logb 2 Lr - u| ≤ 8 / Real.sqrt y₀ + Real.exp (-η * u) := by
    have := abs_sub_le (Real.logb 2 Lr) (EdgeWindow.edgeU y₀) u
    have : |EdgeWindow.edgeU y₀ - u| ≤ Real.exp (-η * u) := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hdist1 : |Real.logb 2 Lr - u| ≤ 1 := by linarith
  have hlogLr : u - 1 ≤ Real.logb 2 Lr := by linarith [(abs_le.mp hdist1).1]
  -- the rate
  set E := Real.exp (-rate * u ^ ((1 : ℝ) / 3)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hwE : Real.exp (-η * u) ≤ E := exp_lin_le_exp_cbrt' hη hrate0 hu1 hur1
  have h8E : 8 / Real.sqrt y₀ ≤ 16 * E := by
    refine (eight_div_sqrt_le hYy₀).trans ?_
    have := exp_lin_le_exp_cbrt' (a := Real.log 2 / 3) (by positivity) hrate0 hu1 hur2
    linarith
  have hdistE : |Real.logb 2 Lr - u| ≤ 17 * E := by linarith
  -- the Airy moment at `log₂ L_r` vs at `u`
  have hm := slow_abs_le hslow (by linarith) hu1 hdist1
  have h3u : (3 + u) ^ p ≤ 3 ^ p * (1 + u) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) p
  have hmE : |AiryExpansion.airyMomentB β (Real.logb 2 Lr) - AiryExpansion.airyMomentB β u| ≤
      17 * |Ks| * 3 ^ p * (1 + u) ^ p * E := by
    refine hm.trans ?_
    calc |Ks| * (3 + u) ^ p * |Real.logb 2 Lr - u| ≤ |Ks| * (3 ^ p * (1 + u) ^ p) * (17 * E) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3u (abs_nonneg _)) hdistE (abs_nonneg _)
            (by positivity)
      _ = 17 * |Ks| * 3 ^ p * (1 + u) ^ p * E := by ring
  -- the window bound at the centre
  have hX1 : 1 ≤ 1 + Real.logb 2 Lr := by linarith
  have hX2 : 1 + Real.logb 2 Lr ≤ 2 * (1 + u) := by linarith [(abs_le.mp hdist1).2]
  have hXA : (1 + Real.logb 2 Lr) ^ |Aw| ≤ 2 ^ |Aw| * (1 + u) ^ |Aw| := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) hX2 (abs_nonneg _)
  have hrateK := two_rpow_neg_rate_le hu0 hr0.le hr1 hk1' hk2' hkk'
  have hwinE : |EdgeWindow.windowAvg (cornerStairDE C β) (Real.sqrt (edgeY u)) y₀ -
      AiryExpansion.airyMomentB β (Real.logb 2 Lr)| ≤
      4 * |Kw| * 2 ^ |Aw| * (1 + u) ^ |Aw| * E := by
    refine hwin.trans ?_
    calc Kw * (1 + Real.logb 2 Lr) ^ Aw * (2 : ℝ) ^ (-(min c (1 / 2) * (CornerPhase.bandScale y₀)))
        ≤ |Kw| * (1 + Real.logb 2 Lr) ^ |Aw| * (4 * E) :=
          mul_le_mul (le_abs_mul_rpow_abs hX1) hrateK (by positivity) (by positivity)
      _ ≤ |Kw| * (2 ^ |Aw| * (1 + u) ^ |Aw|) * (4 * E) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXA (abs_nonneg _))
            (by positivity)
      _ = 4 * |Kw| * 2 ^ |Aw| * (1 + u) ^ |Aw| * E := by ring
  -- assembling
  have h1u : 1 ≤ 1 + u := by linarith
  have hp1 : (1 + u) ^ |Aw| ≤ (1 + u) ^ (|Aw| + p) :=
    Real.rpow_le_rpow_of_exponent_le h1u (by have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; linarith)
  have hp2 : (1 + u) ^ p ≤ (1 + u) ^ (|Aw| + p) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1u (by linarith [abs_nonneg Aw])
  have := abs_sub_le (EdgeWindow.windowAvg (cornerStairDE C β) (Real.sqrt (edgeY u)) y₀)
    (AiryExpansion.airyMomentB β (Real.logb 2 Lr)) (AiryExpansion.airyMomentB β u)
  have t1 : 4 * |Kw| * 2 ^ |Aw| * (1 + u) ^ |Aw| * E ≤
      4 * |Kw| * 2 ^ |Aw| * (1 + u) ^ (|Aw| + p) * E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by positivity)) hE0
  have t2 : 17 * |Ks| * 3 ^ p * (1 + u) ^ p * E ≤ 17 * |Ks| * 3 ^ p * (1 + u) ^ (|Aw| + p) * E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by positivity)) hE0
  have e : (4 * |Kw| * 2 ^ |Aw| + 17 * |Ks| * 3 ^ p) * (1 + u) ^ (|Aw| + p) * E =
      4 * |Kw| * 2 ^ |Aw| * (1 + u) ^ (|Aw| + p) * E +
        17 * |Ks| * 3 ^ p * (1 + u) ^ (|Aw| + p) * E := by ring
  rw [e]
  linarith

/-! ### The staircase -/

lemma measurable_cornerStairDE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) :
    Measurable (cornerStairDE C β) :=
  RankAverage.measurable_rankExtension _

/-- **Polynomial growth of the staircase** (I1′ at `v = 1` for large ranks, finitely many small
ranks). -/
theorem cornerStairDE_growth {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : -1 ≤ C) :
    ∃ K : ℝ, ∃ P : ℕ, ∀ v, |cornerStairDE C β v| ≤ K * (1 + |v|) ^ P := by
  obtain ⟨K1, A1, L1, hI1⟩ := (BondNoise.deCornerInputs β hβ hC).bound
  set B := ∑ j ∈ Finset.range L1, |cornerFDE C β j| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hFL : ∀ L : ℕ, 1 ≤ L → |cornerFDE C β L| ≤
      (|K1| + B) * (1 + Real.logb 2 L) ^ ⌈|A1|⌉₊ := by
    intro L hL
    have hX1 : 1 ≤ 1 + Real.logb 2 L := by have := logb_nat_nonneg L; linarith
    have hXp : 1 ≤ (1 + Real.logb 2 L) ^ ⌈|A1|⌉₊ := one_le_pow₀ hX1
    rcases lt_or_ge L L1 with h | h
    · have : |cornerFDE C β L| ≤ B :=
        Finset.single_le_sum (f := fun j => |cornerFDE C β j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr h)
      nlinarith [abs_nonneg K1]
    · have h1 : |cornerFDE C β L| ≤ K1 * (1 + Real.logb 2 L) ^ A1 :=
        (Complex.abs_re_le_norm _).trans (hI1 L h 1 (by norm_num))
      have h2 : K1 * (1 + Real.logb 2 L) ^ A1 ≤ |K1| * (1 + Real.logb 2 L) ^ |A1| :=
        le_abs_mul_rpow_abs hX1
      have h3 : (1 + Real.logb 2 L) ^ |A1| ≤ (1 + Real.logb 2 L) ^ ⌈|A1|⌉₊ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (Nat.le_ceil _)
      have h4 : |K1| * (1 + Real.logb 2 L) ^ |A1| ≤ |K1| * (1 + Real.logb 2 L) ^ ⌈|A1|⌉₊ :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      nlinarith
  exact ⟨_, _, rankExtension_growth hFL⟩

/-! ### The headline theorem -/

/-- **The Mellin poles of the deterministic tridiagonal matrix with site and bond noise**
(§4.2, eq:cl-abprime). For the corner staircase `F = cornerStairDE C β` of the matrix with pruned
prime site noise `V` and bond noise `W` (`C > 0`, `C² ≥ 32`), the explicit PNT exponent, the
inputs I4′ (`DEGaussI4`) and I5′ (`DEWhiteI5` with exponent `c > 0`) and the Airy expansion of
`m_B`:
* the smooth window average satisfies `F̄(u) = m_B(u) + O((1+u)^A e^{-rate u^{1/3}})`,
  `rate = min(c, 1/2) (log 2/8)(2/3)^{1/3}`;
* the Mellin transform of `F` has poles at `s = k ≥ -n` with `-Res_{s=k} = f_k`, to every order. -/
theorem tridiagDE_mellin_poles (hPNT : Literature.PNTExplicitExponent)
    {n : ℕ} (hn : 1 ≤ n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : 0 < C)
    (hC32 : 32 ≤ C ^ 2)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η) (hη6 : η < Real.log 2 / 6)
    (hI4 : DEGaussI4 β) {c : ℝ} (hc : 0 < c) (hI5 : DEWhiteI5 β c)
    {f : ℤ → ℝ} (hA : AiryInputs (AiryExpansion.airyMomentB β) n f) :
    (∃ K A U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η (cornerStairDE C β) u - AiryExpansion.airyMomentB β u| ≤
        K * (1 + u) ^ A * Real.exp (-(min c (1 / 2) * (Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3))) *
          u ^ ((1 : ℝ) / 3))) ∧
    ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -n →
        mellinOne (fun v => (cornerStairDE C β v : ℂ)) s =
          -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
        Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrate : 0 < min c (1 / 2) * (Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3)) :=
    mul_pos (lt_min hc (by norm_num)) (by positivity)
  exact mellin_poles_of_window_bounds hφ hη hη6 hA (measurable_cornerStairDE C β)
    (cornerStairDE_growth β hβ (by linarith)) hrate
    (window_bounds_u_DE hPNT β hβ hC hC32 hI4 hc hI5 hA hη)

end MellinAveraging.TridiagDE

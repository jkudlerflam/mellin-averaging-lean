import MellinAveraging.Defect.Mean.ModeExpansion
import MellinAveraging.Defect.Mean.Compare

/-!
# The finite-rank connected pair integral tends to the extended-Airy one at rate `L^{-1/3}`

`connFin_sub_pairConn`: for `μ, β₁, β₂ > 0`, `k = k_μ(L)`, `r = L - k`,
`|connFin β₁ β₂ r L - pairConn β₁ β₂ μ (log₂ L)| ≤ C (2 + log₂ L)^p L^{-1/3}` for all large `L`.

Chain (Finding 10, steps 1–3): `connFin` → truncated mode sum (`abs_connFin_sub_modeSum_le`,
coefficient tails `sum_minorUpperCoeff_tail_le`, `tsum_minorLowerCoeff_tail_le`, cutoff
`H = ⌈(64/μ) L^{1/3} log₂ L⌉`) → extended-Airy Riemann sum (`modeSum_sub_airySum`) →
`pairConn` (`airySum_sub_pairConn`). The separation `σ_L = μ (u/2)^{1/3}` grows with `u`; every
estimate is uniform in it. Input: `Literature.OlverUniformEdge` only.
-/

open Real
open MellinAveraging.Literature

noncomputable section

namespace MellinAveraging.Defect.Mean

namespace ConnectedAux

/-- `(1 + y)^m ≥ e^{m y/2}` for `0 ≤ y ≤ 1`. -/
theorem exp_le_one_add_pow {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (m : ℕ) :
    Real.exp (m * y / 2) ≤ (1 + y) ^ m := by
  have h1 : 0 < 1 + y := by linarith
  have hlog : y / 2 ≤ Real.log (1 + y) := by
    have := Real.one_sub_inv_le_log_of_pos h1
    have h2 : y / 2 ≤ 1 - (1 + y)⁻¹ := by
      rw [show 1 - (1 + y)⁻¹ = y / (1 + y) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) h1]; nlinarith
    linarith
  rw [← Real.exp_log (pow_pos h1 m), Real.log_pow]
  apply Real.exp_le_exp.2
  have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
  linarith

/-- `e^{-cu} ≤ L^{-c}` for `u = log₂ L`, `c ∈ ℕ`. -/
theorem exp_neg_mul_logb_le {L : ℕ} (hL : 1 ≤ L) (c : ℕ) :
    Real.exp (-(c * Real.logb 2 L)) ≤ 1 / (L : ℝ) ^ c := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog21 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hu : Real.log L ≤ Real.logb 2 L := by
    rw [Real.logb, le_div_iff₀ hlog2]
    nlinarith
  have hexp : (L : ℝ) ≤ Real.exp (Real.logb 2 L) := by
    calc (L : ℝ) = Real.exp (Real.log L) := (Real.exp_log hL0).symm
      _ ≤ _ := Real.exp_le_exp.2 hu
  rw [Real.exp_neg, Real.exp_nat_mul, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hL0.le hexp c)

/-- `16 ≤ ℓ³ → 4 ≤ ℓ²` for `ℓ ≥ 0`. -/
theorem four_le_sq_of_cube {ℓ : ℝ} (_h0 : 0 ≤ ℓ) (h : 16 ≤ ℓ ^ 3) : 4 ≤ ℓ ^ 2 := by
  nlinarith [sq_nonneg (ℓ - 2), sq_nonneg ℓ]

/-- The upper-coefficient tail at the cutoff. -/
theorem tail_q_le {S L k H u : ℝ} (hL0 : 0 < L) (hk1 : 1 ≤ k) (_hH0 : 0 ≤ H) (hu0 : 0 ≤ u)
    (hkH : 64 * u * L ≤ k * H)
    (hS : S ≤ 4 * L / k * Real.exp (-(k * (H + 1) / (2 * L)))) :
    S ≤ 4 * L * Real.exp (-(8 * u)) := by
  refine hS.trans ?_
  have hk0 : 0 < k := by linarith
  have h1 : 4 * L / k ≤ 4 * L := by
    rw [div_le_iff₀ hk0]; nlinarith
  have h2 : Real.exp (-(k * (H + 1) / (2 * L))) ≤ Real.exp (-(8 * u)) := by
    apply Real.exp_le_exp.2
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have : 0 ≤ u * L := by positivity
    linarith
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The lower-coefficient tail at the cutoff. -/
theorem tail_p_le {T L k H u : ℝ} {m : ℕ} (hL0 : 0 < L) (hH0 : 0 ≤ H) (_hu0 : 0 ≤ u)
    (hm2 : 2 ≤ m) (hmk : k / 4 ≤ (m : ℝ)) (hHL : H + 1 ≤ L) (hkH : 64 * u * L ≤ k * H)
    (hT : T ≤ (1 + (L + H + 1) / ((m : ℝ) - 1)) * (L / (L + H + 1)) ^ m) :
    T ≤ 4 * L * Real.exp (-(8 * u)) := by
  refine hT.trans ?_
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have h1 : 1 + (L + H + 1) / ((m : ℝ) - 1) ≤ 4 * L := by
    have : (L + H + 1) / ((m : ℝ) - 1) ≤ L + H + 1 := div_le_self (by positivity) hm1
    linarith
  set y := (H + 1) / L with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one hL0]; linarith
  have e : L / (L + H + 1) = (1 + y)⁻¹ := by
    rw [hy]; field_simp; ring
  have h2 : (L / (L + H + 1)) ^ m ≤ Real.exp (-(8 * u)) := by
    rw [e, inv_pow]
    have h3 := exp_le_one_add_pow hy0 hy1 m
    have h4 : 8 * u ≤ (m : ℝ) * y / 2 := by
      have h5 : k / 4 * (H / L) ≤ (m : ℝ) * y := by
        rw [hy]
        apply mul_le_mul hmk (div_le_div_of_nonneg_right (by linarith) hL0.le) (by positivity)
          (by positivity)
      have h6 : 16 * u ≤ k / 4 * (H / L) := by
        rw [show k / 4 * (H / L) = (k * H) / (4 * L) by ring, le_div_iff₀ (by positivity)]
        linarith
      linarith
    calc ((1 + y) ^ m)⁻¹ ≤ (Real.exp ((m : ℝ) * y / 2))⁻¹ := inv_anti₀ (Real.exp_pos _) h3
      _ = Real.exp (-((m : ℝ) * y / 2)) := (Real.exp_neg _).symm
      _ ≤ Real.exp (-(8 * u)) := Real.exp_le_exp.2 (by linarith)
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end ConnectedAux


open ConnectedAux CompareAux

set_option maxHeartbeats 1000000 in
/-- **The connected pair integral at finite rank → the extended-Airy one, rate `L^{-1/3}`.** -/
theorem connFin_sub_pairConn (hO : OlverUniformEdge) {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hμ : 0 < μ) :
    ∃ C : ℝ, ∃ p : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      |connFin β₁ β₂ (L - PlateauDefect.kMu μ L) L - pairConn β₁ β₂ μ (Real.logb 2 L)| ≤
        C * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  set D := 64 / μ with hDdef
  have hD : 0 < D := by positivity
  have hμD : μ * D = 64 := by rw [hDdef]; field_simp
  obtain ⟨C₀, hC₀, hME⟩ := abs_connFin_sub_modeSum_le
  obtain ⟨Cc, pc, Lc, hCc⟩ := modeSum_sub_airySum hO hβ₁ hβ₂ hμ hD
  obtain ⟨Ca, pa, La, hCa⟩ := airySum_sub_pairConn hβ₁ hβ₂ hμ (D := D) (by rw [hμD]; norm_num)
  obtain ⟨L₃, hL₃⟩ := Filter.eventually_atTop.1 (PlateauDefect.eventually_two_kMu_le hμ.le)
  obtain ⟨L₄, hL₄⟩ := ThermalMoments.polylog_window (K := 4 * (D + 1)) (by positivity)
    (δ := 2 / 3) (by norm_num)
  set U₀ := 4 + 2 / μ ^ 3 + 2 * β₁ ^ ((3 : ℝ) / 2) + 2 * β₂ ^ ((3 : ℝ) / 2) with hU₀
  set cτ := 1 + 1 / β₁ + 1 / β₂ with hcτ
  have hcτ0 : 0 ≤ cτ := by positivity
  refine ⟨|Cc| + |Ca| + 8 * C₀ * cτ ^ 4, pc + pa + 8,
    max (max (max Lc La) (max L₃ L₄)) (⌈(2 : ℝ) ^ U₀⌉₊ + 16), fun L hL => ?_⟩
  have hLc : Lc ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hL)
  have hLa : La ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hL)
  have hL3 : L₃ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hL)
  have hL4 : L₄ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hL)
  have hLU : ⌈(2 : ℝ) ^ U₀⌉₊ + 16 ≤ L := le_trans (le_max_right _ _) hL
  have hL16 : 16 ≤ L := by omega
  have hLR : (16 : ℝ) ≤ L := by exact_mod_cast hL16
  have hL0 : (0 : ℝ) < L := by linarith
  -- scales
  set u := Real.logb 2 L with hu
  have huU : U₀ ≤ u := by
    rw [hu, Real.le_logb_iff_rpow_le one_lt_two hL0]
    have := Nat.le_ceil ((2 : ℝ) ^ U₀)
    have h2 : ((⌈(2 : ℝ) ^ U₀⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : ⌈(2 : ℝ) ^ U₀⌉₊ ≤ L)
    linarith
  have hβ₁32 : 0 ≤ 2 * β₁ ^ ((3 : ℝ) / 2) := by positivity
  have hβ₂32 : 0 ≤ 2 * β₂ ^ ((3 : ℝ) / 2) := by positivity
  have hμ3 : 0 ≤ 2 / μ ^ 3 := by positivity
  have hu4 : 4 ≤ u := by linarith
  set w := 2 + u with hw
  have hw1 : 1 ≤ w := by linarith
  have huw : u ≤ w := by linarith
  obtain ⟨hLℓ, hL23, hhℓ, hℓ1⟩ := ell_facts (L := L) (by omega)
  set ℓ := (L : ℝ) ^ (1 / 3 : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  -- σ ≥ 1, s ≥ 1
  set s := (u / 2) ^ ((1 : ℝ) / 3) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs3 : s ^ 3 = u / 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hs1 : 1 ≤ s := by
    by_contra hcon; push Not at hcon
    have : s ^ 3 < 1 := pow_lt_one₀ hs0 hcon (by norm_num)
    linarith
  have hσ1 : 1 ≤ μ * s := by
    by_contra hcon; push Not at hcon
    have h1 : (μ * s) ^ 3 < 1 := pow_lt_one₀ (by positivity) hcon (by norm_num)
    rw [mul_pow, hs3] at h1
    have h2 : 1 / μ ^ 3 ≤ u / 2 := by
      have e : 2 / μ ^ 3 = 2 * (1 / μ ^ 3) := by ring
      have : 0 ≤ 1 / μ ^ 3 := by positivity
      rw [hU₀] at huU
      linarith
    have h3 : 1 ≤ μ ^ 3 * (u / 2) := by
      rw [div_le_iff₀ (by positivity)] at h2; linarith
    linarith
  have hsw : s ≤ w := (rpow_le_one_add (by positivity) (by norm_num) (by norm_num)).trans
    (by linarith)
  -- the separation
  set k := PlateauDefect.kMu μ L with hk
  have hk2 : 2 * k ≤ L := hL₃ L hL3
  have hkL : k ≤ L := by omega
  have hkx : (k : ℝ) = ⌊2 * (μ * s) * ℓ ^ 2⌋₊ := by
    rw [hk, PlateauDefect.kMu, PlateauDefect.uRank, ← hL23]
    congr 2; ring
  have hk_ge : 2 * (μ * s) * ℓ ^ 2 - 1 < k := by
    rw [hkx]; linarith [Nat.lt_floor_add_one (2 * (μ * s) * ℓ ^ 2)]
  have hℓ3 : 16 ≤ ℓ ^ 3 := by rw [← hLℓ]; exact hLR
  have hℓ2 : 4 ≤ ℓ ^ 2 := four_le_sq_of_cube hℓ0.le hℓ3
  have hσℓ : 4 ≤ (μ * s) * ℓ ^ 2 := by
    have := mul_le_mul hσ1 hℓ2 (by norm_num) (by positivity)
    linarith
  have hk_ge' : (μ * s) * ℓ ^ 2 ≤ k := by linarith
  have hk4 : 4 ≤ k := by
    have : (4 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk0 : (0 : ℝ) < k := by have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
                               linarith
  -- the cutoff
  set H := cutoff D L with hH
  have hHge : D * ℓ * u ≤ (H : ℝ) := by rw [hH, cutoff]; exact Nat.le_ceil _
  have hHlt : (H : ℝ) < D * ℓ * u + 1 := by
    rw [hH, cutoff]; exact Nat.ceil_lt_add_one (by positivity)
  have hHQ : (H : ℝ) ≤ (D + 1) * ℓ * w := by
    have : D * ℓ * u + 1 ≤ (D + 1) * ℓ * w := by
      have a := mul_le_mul_of_nonneg_left huw (by positivity : (0 : ℝ) ≤ D * ℓ)
      have b : 1 ≤ ℓ * w := one_le_mul_of_one_le_of_one_le hℓ1 hw1
      linarith
    linarith
  have hpoly := hL₄ L hL4
  rw [hL23, ← hu, ← hw] at hpoly
  have hwpoly : 4 * (D + 1) * w ≤ ℓ ^ 2 := by
    have hww : w ≤ w ^ 2 := le_self_pow₀ hw1 two_ne_zero
    have := mul_le_mul_of_nonneg_left hww (by positivity : (0 : ℝ) ≤ 4 * (D + 1))
    linarith
  have hQℓ : (D + 1) * ℓ * w ≤ ℓ ^ 3 / 4 := by
    have h := mul_le_mul_of_nonneg_left hwpoly hℓ0.le
    have e1 : ℓ * (4 * (D + 1) * w) = 4 * ((D + 1) * ℓ * w) := by ring
    have e2 : ℓ * ℓ ^ 2 = ℓ ^ 3 := by ring
    linarith
  have hH4 : (H : ℝ) + 1 ≤ L / 2 := by rw [hLℓ]; linarith
  -- the smaller rank
  set r := L - k with hr
  have hrR : (r : ℝ) = L - k := by rw [hr, Nat.cast_sub hkL]
  have hk2R : 2 * (k : ℝ) ≤ L := by exact_mod_cast hk2
  have hrk : r + k = L := by omega
  have hrkR : (r : ℝ) + k = L := by rw [hrR]; ring
  have hHr : H ≤ r := by
    have : (H : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hr1 : 1 ≤ r := by omega
  have hr4 : r + 4 ≤ L := by omega
  have hL2r : L ≤ 2 * r := by omega
  have hrL : r ≤ L := by omega
  clear_value r H k s ℓ w u cτ U₀ D
  -- the temperatures
  have hur : u - 1 ≤ Real.logb 2 r := by
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have h2r : (L : ℝ) ≤ 2 * r := by exact_mod_cast hL2r
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hL0 h2r
    rw [Real.logb_mul (by norm_num) hr0.ne', Real.logb_self_eq_one one_lt_two] at this
    linarith
  obtain ⟨hτ₁0, hτ₁1, -⟩ := paperTau_small hβ₁ (by omega : 2 ≤ L) (by linarith)
  obtain ⟨hτ₂0, hτ₂1, -⟩ := paperTau_small hβ₂ (by omega : 2 ≤ r) (by linarith)
  obtain ⟨-, -, hτL₁, -⟩ := MatrixElementAux.tau_facts hβ₁ (by omega : 4 ≤ L) (le_refl L)
    (by linarith)
  obtain ⟨hτ₂L0, hτ₂Lr, hτL₂, -⟩ := MatrixElementAux.tau_facts hβ₂ (by omega : 4 ≤ L)
    hrL (by rw [hrR]; linarith)
  have hinv₁ : (EdgeBounds.paperTau β₁ L)⁻¹ ≤ w ^ 2 / β₁ := by
    rw [← hu, ← hs] at hτL₁
    have : (EdgeBounds.paperTau β₁ L)⁻¹ = s ^ 2 / β₁ := by
      rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity)]; exact hτL₁
    rw [this]; gcongr
  have hinv₂ : (EdgeBounds.paperTau β₂ r)⁻¹ ≤ w ^ 2 / β₂ := by
    rw [← hu, ← hs] at hτL₂
    have h1 : (EdgeBounds.paperTau β₂ r)⁻¹ ≤ (EdgeBounds.paperTau β₂ L)⁻¹ :=
      inv_anti₀ hτ₂L0 hτ₂Lr
    have : (EdgeBounds.paperTau β₂ L)⁻¹ = s ^ 2 / β₂ := by
      rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity)]; exact hτL₂
    rw [this] at h1
    exact h1.trans (by gcongr)
  have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw1
  have hT : 1 + (EdgeBounds.paperTau β₁ L)⁻¹ + (EdgeBounds.paperTau β₂ r)⁻¹ ≤ cτ * w ^ 2 := by
    rw [hcτ]
    have : 1 ≤ w ^ 2 := hw2
    have e : (1 + 1 / β₁ + 1 / β₂) * w ^ 2 = w ^ 2 + w ^ 2 / β₁ + w ^ 2 / β₂ := by ring
    rw [e]; linarith
  have hT0 : 0 ≤ 1 + (EdgeBounds.paperTau β₁ L)⁻¹ + (EdgeBounds.paperTau β₂ r)⁻¹ := by
    have := inv_nonneg.2 hτ₁0.le; have := inv_nonneg.2 hτ₂0.le; linarith
  -- the coefficient tails
  have hkH : 64 * u * L ≤ (k : ℝ) * H := by
    have h1 : (μ * s) * ℓ ^ 2 * (D * ℓ * u) ≤ (k : ℝ) * H :=
      mul_le_mul hk_ge' hHge (by positivity) hk0.le
    have h2 : (μ * s) * ℓ ^ 2 * (D * ℓ * u) = (μ * D) * s * u * ℓ ^ 3 := by ring
    rw [h2, hμD, ← hLℓ] at h1
    have h3 : 64 * u * L ≤ 64 * s * u * L := by
      have : 0 ≤ u * L := by positivity
      have := mul_le_mul_of_nonneg_left hs1 this
      linarith
    linarith
  have hTq := sum_minorUpperCoeff_tail_le (r := r) (k := k) (by omega) H
  rw [hrk, hrkR] at hTq
  have hTp := tsum_minorLowerCoeff_tail_le (r := r) (k := k) hk4 H
  rw [hrk, hrkR] at hTp
  have hexpu := exp_neg_mul_logb_le (L := L) (by omega) 8
  rw [← hu, Nat.cast_ofNat] at hexpu
  have hu0 : 0 ≤ u := by linarith
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hTq' : ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r L q ≤ 4 * L * Real.exp (-(8 * u)) :=
    tail_q_le hL0 hk1 hH0 hu0 hkH hTq
  have hm2 : 2 ≤ k / 2 := by omega
  have hmk : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
    have h1 : k ≤ 2 * (k / 2) + 1 := by omega
    have h2 : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    have h3 : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith only [h2, h3]
  have hHL' : (H : ℝ) + 1 ≤ L := by linarith only [hH4, hL0]
  have hTp' : ∑' p : ℕ, minorLowerCoeff r L (p + (H + 1)) ≤ 4 * L * Real.exp (-(8 * u)) :=
    tail_p_le hL0 hH0 hu0 hm2 hmk hHL' hkH hTp
  -- assembling the three comparisons
  have h1 := hME β₁ β₂ r L H hr1 hr4 hL2r hHr hτ₁0 hτ₁1 hτ₂0 hτ₂1
  have h2 := hCc L hLc
  have h3 := hCa L hLa
  rw [← hk, ← hr, ← hH, ← hu, ← hw] at h2
  rw [← hH, ← hu, ← hw] at h3
  set e := Real.exp (-(8 * u)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  set h := (L : ℝ) ^ (-(1 / 3 : ℝ)) with hh
  clear_value e h
  have hh0 : 0 ≤ h := by rw [hhℓ]; positivity
  have hL5 : 1 / (L : ℝ) ^ 5 ≤ h := by
    rw [hhℓ, hLℓ, one_div]
    apply inv_anti₀ hℓ0
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ 15 := pow_le_pow_right₀ hℓ1 (by norm_num)
      _ = (ℓ ^ 3) ^ 5 := by ring
  have hHL : (H : ℝ) + 1 ≤ L := by linarith
  have hfirst : C₀ * (1 + (EdgeBounds.paperTau β₁ L)⁻¹ + (EdgeBounds.paperTau β₂ r)⁻¹) ^ 4 * L *
      ((H + 1) * ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r L q +
        ∑' p : ℕ, minorLowerCoeff r L (p + (H + 1))) ≤ 8 * C₀ * cτ ^ 4 * w ^ 8 * h := by
    have hb1 : (1 + (EdgeBounds.paperTau β₁ L)⁻¹ + (EdgeBounds.paperTau β₂ r)⁻¹) ^ 4 ≤
        cτ ^ 4 * w ^ 8 := by
      calc _ ≤ (cτ * w ^ 2) ^ 4 := pow_le_pow_left₀ hT0 hT 4
        _ = cτ ^ 4 * w ^ 8 := by ring
    have hTq0 : 0 ≤ ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r L q :=
      Finset.sum_nonneg fun q _ => Minors.minorUpperCoeff_nonneg _ _ _
    have hb2 : (L : ℝ) * (((H : ℝ) + 1) * ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r L q +
        ∑' p : ℕ, minorLowerCoeff r L (p + (H + 1))) ≤ 8 * L ^ 3 * e := by
      have : ((H : ℝ) + 1) * ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r L q ≤
          L * (4 * L * e) := mul_le_mul hHL hTq' hTq0 hL0.le
      have hL1 : (1 : ℝ) ≤ L := by linarith
      have a1 := mul_le_mul_of_nonneg_left this hL0.le
      have a2 := mul_le_mul_of_nonneg_left hTp' hL0.le
      have a3 : (L : ℝ) ^ 2 * e ≤ (L : ℝ) ^ 3 * e := by
        apply mul_le_mul_of_nonneg_right _ he0
        exact pow_le_pow_right₀ hL1 (by norm_num)
      have e1 : (L : ℝ) * (((H : ℝ) + 1) * ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r L q +
          ∑' p : ℕ, minorLowerCoeff r L (p + (H + 1))) =
          (L : ℝ) * (((H : ℝ) + 1) * ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r L q) +
          (L : ℝ) * ∑' p : ℕ, minorLowerCoeff r L (p + (H + 1)) := by ring
      rw [e1]
      linarith
    have hb3 : 8 * (L : ℝ) ^ 3 * e ≤ 8 * h := by
      have : (L : ℝ) ^ 3 * e ≤ 1 / (L : ℝ) ^ 5 := by
        have hx : (L : ℝ) ^ 3 * e ≤ (L : ℝ) ^ 3 * (1 / (L : ℝ) ^ 8) :=
          mul_le_mul_of_nonneg_left hexpu (by positivity)
        refine hx.trans (le_of_eq ?_)
        field_simp
      linarith
    calc C₀ * (1 + (EdgeBounds.paperTau β₁ L)⁻¹ + (EdgeBounds.paperTau β₂ r)⁻¹) ^ 4 * L *
          (((H : ℝ) + 1) * ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r L q +
            ∑' p : ℕ, minorLowerCoeff r L (p + (H + 1)))
        = C₀ * (1 + (EdgeBounds.paperTau β₁ L)⁻¹ + (EdgeBounds.paperTau β₂ r)⁻¹) ^ 4 *
          ((L : ℝ) * (((H : ℝ) + 1) * ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r L q +
            ∑' p : ℕ, minorLowerCoeff r L (p + (H + 1)))) := by ring
      _ ≤ C₀ * (cτ ^ 4 * w ^ 8) * (8 * h) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hb1 hC₀) (hb2.trans hb3) _ (by positivity)
          have : 0 ≤ ∑' p : ℕ, minorLowerCoeff r L (p + (H + 1)) :=
            tsum_nonneg fun p => Minors.minorLowerCoeff_nonneg _ _ _
          positivity
      _ = 8 * C₀ * cτ ^ 4 * w ^ 8 * h := by ring
  have hwp : ∀ a : ℕ, a ≤ pc + pa + 8 → w ^ a ≤ w ^ (pc + pa + 8) :=
    fun a ha => pow_le_pow_right₀ hw1 ha
  calc |connFin β₁ β₂ r L - pairConn β₁ β₂ μ u|
      ≤ |connFin β₁ β₂ r L - modeSum β₁ β₂ r L H| +
        |modeSum β₁ β₂ r L H - airySum (edgeTime β₁ u) (edgeTime β₂ u) (sigmaOf μ u) h H| +
        |airySum (edgeTime β₁ u) (edgeTime β₂ u) (sigmaOf μ u) h H - pairConn β₁ β₂ μ u| := by
        have := abs_sub_le (connFin β₁ β₂ r L) (modeSum β₁ β₂ r L H)
          (pairConn β₁ β₂ μ u)
        have := abs_sub_le (modeSum β₁ β₂ r L H)
          (airySum (edgeTime β₁ u) (edgeTime β₂ u) (sigmaOf μ u) h H) (pairConn β₁ β₂ μ u)
        linarith
    _ ≤ 8 * C₀ * cτ ^ 4 * w ^ 8 * h + Cc * w ^ pc * h + Ca * w ^ pa * h :=
        add_le_add (add_le_add (h1.trans hfirst) h2) h3
    _ ≤ (|Cc| + |Ca| + 8 * C₀ * cτ ^ 4) * w ^ (pc + pa + 8) * h := by
        have a1 : Cc * w ^ pc * h ≤ |Cc| * w ^ (pc + pa + 8) * h := by
          gcongr
          · exact le_abs_self _
          · omega
        have a2 : Ca * w ^ pa * h ≤ |Ca| * w ^ (pc + pa + 8) * h := by
          gcongr
          · exact le_abs_self _
          · omega
        have a3 : 8 * C₀ * cτ ^ 4 * w ^ 8 * h ≤ 8 * C₀ * cτ ^ 4 * w ^ (pc + pa + 8) * h := by
          gcongr
          omega
        linarith

end MellinAveraging.Defect.Mean

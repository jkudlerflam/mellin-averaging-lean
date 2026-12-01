import Mathlib
import MellinAveraging.PlateauDefect2
import MellinAveraging.Airy.PlateauBridge

/-!
# Plateau and defect, part 3: inputs reduced to GUE-type estimates (§5, §6)

Continues `PlateauDefect2.lean`.

## The Airy plateau with no Airy hypotheses (§5)
`typical_array_airy_plateau_poles`, `typical_array_airy_plateau_residues`: as in
`PlateauDefect2`, with the Airy moment `m^{(2)}_τ(u) = Airy.airySFF β (τu) u` the actual Airy
form factor (`Airy/PlateauBridge.lean` proves `eq:AiryDisk` and `eq:sffairy` for it). The only
input left is `GUEInputs μ F2 m^{(2)}_τ` along the temperature curve.

## A general mean rate (§3 argument, §6)
`GUEInputsRate μ F m c₀` is `GUEInputs` with the one-corner mean `eq:Amean` at rate
`O(u^A L^{-c₀})` for an arbitrary `c₀ > 0` instead of `L^{-2/3}`.  `ae_window_close_rate` reruns
the argument of `typical_array_mellin_poles` (variance `var_rankAverage_le`, bias, mesh/Borel–
Cantelli `RankAverage.ae_eventually_selfavg_rankExtension`): `L^{-c₀} = 2^{-c₀ u}` is still
exponentially small in `u`, and the exponent `c` of the self-averaging bound is taken
`< min(δ, η/2, c₀ log 2 /2)` (the conditions of the mesh argument only use `c ≤ δ`, `c < η`).
Consequence: `typical_array_hasMellinPoles_rate`.

## The defect pair from GUE-type inputs (§6)
`defect_genus_from_GUE`: the window estimates of `defect_genus_from_residues` are derived.
* `Z_L(β₁)`: `GUEInputs` (as in §3).
* `Z_{r_μ(L)}(β₂)`: from `GUEInputs` for the corners `Z_L(β₂)` (memLp, mean at every rank,
  growth) and a covariance envelope along the moving corner; the mean at rate `L^{-1/3}` is
  derived (`mean_shifted_corner`) from the one-corner mean at rank `r_μ(L)` and the coupling
  difference `u_L - u_{r_μ(L)} = O(u^{1/3} L^{-1/3})` (`coupling_diff_le`).
* The product `Z_L(β₁) Z_{r_μ(L)}(β₂)`: `GUEInputsRate` with any rate `c > 0` (the paper's
  `⟨F_{μ,L}⟩ = m_μ(u_L) + O(L^{-c})`, covariance envelope along the pair, growth).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace MellinAveraging.PlateauDefect

/-! ## §5 with the Airy ensemble itself -/

/-- The actual Airy form factor along `T = τu` has the all-genus expansion. -/
theorem airySFF_airyInputs {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    AiryInputs (fun u => Airy.airySFF β (τ * u) u) 1 (plateauLaurent β τ) :=
  airyInputs_congr (plateau_airyInputs hβ hτ)
    (fun u hu => Airy.airySFF_eq_m2Formula hβ (by linarith))

/-- **Late-time Mellin residues of one frozen GUE array, Airy inputs discharged.**
`F2 ω L = |Z_L(β + iτu_L)|²`; the only input is `GUEInputs` along the temperature curve with
the Airy form factor `m^{(2)}_τ(u) = ⟨|Z_Ai(β + iτu)|²⟩` at `e^{S₀} = u`. -/
theorem typical_array_airy_plateau_poles {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F2 : Ω → ℕ → ℝ} {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (hG : GUEInputs μ F2 (fun u => Airy.airySFF β (τ * u) u)) :
    ∃ P : ℕ, ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -1 →
        mellinOne (staircase fun L => (F2 ω L : ℂ)) s =
          -∑ k ∈ Finset.Icc (-1 : ℤ) N, (plateauLaurent β τ k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) *
            (-∑ j ∈ Finset.Icc (-1 : ℤ) N, (plateauLaurent β τ j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(plateauLaurent β τ k : ℂ))) := by
  obtain ⟨P, hP⟩ := typical_array_mellin_poles hφ hη hη6 hG (airySFF_airyInputs hβ hτ)
  refine ⟨P, ?_⟩
  filter_upwards [hP] with ω hω N
  obtain ⟨G, hG1, hG2, hG3⟩ := hω N
  refine ⟨G, hG1, fun s h1 h2 => ?_, ?_⟩
  · have := hG2 s h1 (by simpa using h2)
    simpa using this
  · simpa using hG3

/-- Coefficient form: `-Res_{s=-1,0,1,2,3} M_{F^{(2)}_τ} = plateauCoeff, 0, plateauCoeff1, 0,
plateauCoeff3` for a typical array, and `plateauLaurent β τ k` at every order. -/
theorem typical_array_airy_plateau_residues {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F2 : Ω → ℕ → ℝ} {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (hG : GUEInputs μ F2 (fun u => Airy.airySFF β (τ * u) u)) :
    ∀ᵐ ω ∂μ, (∀ N : ℕ, HasMellinPoles (mellinOne (staircase fun L => (F2 ω L : ℂ))) 1 N
        (fun k => (plateauLaurent β τ k : ℂ))) ∧
      ∀ (N : ℕ) (g : ℤ → ℂ),
        HasMellinPoles (mellinOne (staircase fun L => (F2 ω L : ℂ))) 1 N g →
        (∀ k ∈ Finset.Icc (-1 : ℤ) N, g k = plateauLaurent β τ k) ∧
        (3 ≤ N → g (-1) = plateauCoeff β τ ∧ g 0 = 0 ∧ g 1 = plateauCoeff1 β τ ∧ g 2 = 0 ∧
          g 3 = plateauCoeff3 β τ) := by
  filter_upwards [typical_array_hasMellinPoles hφ hη hη6 hG (airySFF_airyInputs hβ hτ)]
    with ω hω
  refine ⟨hω, fun N g hg => ?_⟩
  have hu := hg.unique (hω N)
  have hall : ∀ k ∈ Finset.Icc (-1 : ℤ) N, g k = plateauLaurent β τ k := by
    intro k hk
    exact hu k (by simpa using hk)
  refine ⟨hall, fun hN => ?_⟩
  have hN' : (3 : ℤ) ≤ N := by exact_mod_cast hN
  have mem : ∀ k : ℤ, -1 ≤ k → k ≤ 3 → k ∈ Finset.Icc (-1 : ℤ) N := fun k h1 h2 =>
    Finset.mem_Icc.2 ⟨h1, h2.trans hN'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hall _ (mem _ (by norm_num) (by norm_num)), plateauLaurent_neg_one hβ hτ]
  · rw [hall _ (mem _ (by norm_num) (by norm_num)), plateauLaurent_even _ _ (by norm_num)]
    simp
  · rw [hall _ (mem _ (by norm_num) (by norm_num)), plateauLaurent_one hβ hτ]
  · rw [hall _ (mem _ (by norm_num) (by norm_num)), plateauLaurent_even _ _ (by norm_num)]
    simp
  · rw [hall _ (mem _ (by norm_num) (by norm_num)), plateauLaurent_three hβ hτ]

/-! ## GUE inputs with a general mean rate -/

/-- `GUEInputs` (`Inputs.lean`) with the one-corner mean at rate `u^A L^{-c₀}` for a general
`c₀` (literature/paper input). -/
structure GUEInputsRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℕ → ℝ)
    (m : ℝ → ℝ) (c₀ : ℝ) : Prop where
  /-- Each `F_L` has a finite second moment. -/
  memLp : ∀ L, MemLp (fun ω => F ω L) 2 μ
  /-- The covariance envelope eq:cov, as in `GUEInputs`. -/
  cov : ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
    |cov[fun ω => F ω L, fun ω => F ω L'; μ]|
      ≤ A * (2 + Real.logb 2 L) ^ p *
        RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L')
  /-- The one-corner mean `⟨F_L⟩ = m(u_L) + O(u^A L^{-c₀})`. -/
  mean : ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
    |μ[fun ω => F ω L] - m (Real.logb 2 L)| ≤ A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-c₀)
  /-- Growth for a typical array (eq:ZdZbound). -/
  growth : ∃ p : ℕ, ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → |F ω L| ≤ K * (1 + Real.logb 2 L) ^ p

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `GUEInputs` is the case `c₀ = 2/3`. -/
theorem gueInputs_toRate {F : Ω → ℕ → ℝ} {m : ℝ → ℝ} (h : GUEInputs μ F m) :
    GUEInputsRate μ F m (2 / 3) where
  memLp := h.memLp
  cov := h.cov
  mean := by
    obtain ⟨A, p, hA⟩ := h.mean
    exact ⟨A, p, fun L hL => by convert hA L hL using 3; ring⟩
  growth := h.growth

/-- The covariance and growth data of `GUEInputsRate` form a `GUEInputs` for the auxiliary
moment `v ↦ ⟨F_{⌊2^v⌋}⟩` (for which the mean field is exact); used for the variance bound. -/
theorem GUEInputsRate.toGUEInputsAux {F : Ω → ℕ → ℝ} {m : ℝ → ℝ} {c₀ : ℝ}
    (h : GUEInputsRate μ F m c₀) :
    GUEInputs μ F (fun v => μ[fun ω => F ω ⌊(2 : ℝ) ^ v⌋₊]) where
  memLp := h.memLp
  cov := h.cov
  mean := ⟨0, 0, fun L hL => by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    rw [Real.rpow_logb (by norm_num) (by norm_num) hL0, Nat.floor_natCast]
    simp⟩
  growth := h.growth

/-- `L^{-c₀} ≤ e^{c₀ log 2/2} e^{-c₀ (log 2) t}` for `u_L ≥ t - 1/2`. -/
theorem rpow_neg_le_of_uRank {L : ℕ} (hL : 1 ≤ L) {t c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h : t - 1 / 2 ≤ RankAverage.uRank L) :
    (L : ℝ) ^ (-c₀) ≤ Real.exp (c₀ * Real.log 2 / 2) * Real.exp (-(c₀ * Real.log 2) * t) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog := Real.log_pos one_lt_two
  have hlogL : (t - 1 / 2) * Real.log 2 ≤ Real.log L := by
    have : RankAverage.uRank L = Real.log L / Real.log 2 := rfl
    rw [this, le_div_iff₀ hlog] at h
    exact h
  rw [Real.rpow_def_of_pos hL0, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- **eq:cl-meansplit at rate `L^{-c₀}`** (the analogue of `bias_rankAverage_le`). -/
theorem bias_rankAverage_le_rate {φ φ' : ℝ → ℝ} {Φ Φ' : ℝ} (hφ : Profile φ φ' Φ Φ') {η : ℝ}
    (hη : 0 < η) [IsProbabilityMeasure μ] {FL : Ω → ℕ → ℝ} {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ}
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hG : GUEInputsRate μ FL m c₀) (hA : AiryInputs m n f) :
    ∃ B : ℝ, ∃ P : ℕ, 0 ≤ B ∧ ∀ t, 2 ≤ t → windowSpread η t ≤ 1 / 2 →
      |μ[fun ω => RankAverage.smoothAvg φ η (RankAverage.rankExtension (FL ω)) t] - m t| ≤
        B * (3 + t) ^ P * (Real.exp (-(c₀ * Real.log 2) * t) + windowSpread η t) := by
  obtain ⟨A₁, p₁, hmean⟩ := hG.mean
  obtain ⟨K₂, p₂, hslow⟩ := hA.slow
  set E₀ := Real.exp (c₀ * Real.log 2 / 2) with hE₀
  have hE₀0 : 0 < E₀ := Real.exp_pos _
  refine ⟨E₀ * |A₁| + |K₂|, p₁ + p₂, by positivity, fun t ht hsp => ?_⟩
  set w := Real.exp (-η * t) with hw
  have hwpos : 0 < w := Real.exp_pos _
  set c : ℕ → ℝ := fun L => RankAverage.rankWeight φ t w L with hc
  set W := (Finset.Ico 1 (rankCut t + 1)).filter (fun L => c L ≠ 0) with hW
  have hmemW : ∀ L ∈ W, 1 ≤ L ∧ c L ≠ 0 := fun L hL => by
    rw [hW, Finset.mem_filter, Finset.mem_Ico] at hL
    exact ⟨hL.1.1, hL.2⟩
  have hX : (fun ω => RankAverage.smoothAvg φ η (RankAverage.rankExtension (FL ω)) t) =
      fun ω => ∑ L ∈ W, c L * FL ω L := by
    funext ω; exact smoothAvg_eq_window_sum hφ hη (FL ω) (by linarith)
  have hc1 : ∑ L ∈ W, c L = 1 := by
    rw [hW, Finset.sum_filter_ne_zero]
    exact RankAverage.sum_rankWeight_eq_one hφ.continuous hφ.supp hφ.one hwpos
      (by linarith [exp_neg_mul_le_one hη.le (by linarith : (0 : ℝ) ≤ t)])
      (by linarith [uRank_rankCut t, exp_neg_mul_le_one hη.le (by linarith : (0 : ℝ) ≤ t)])
  have hc0 : ∀ L ∈ W, 0 ≤ c L := fun L hL =>
    RankAverage.cellWeight_nonneg hφ.nonneg hwpos (uRank_le_succ (hmemW L hL).1)
  set e := Real.exp (-(c₀ * Real.log 2) * t) with he
  set sp := windowSpread η t with hsp_def
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hsp0 : 0 ≤ sp := by
    rw [hsp_def, windowSpread]; have := Real.log_pos one_lt_two; positivity
  have h3 : 1 ≤ 3 + t := by linarith
  have hbound : ∀ L ∈ W, |μ[fun ω => FL ω L] - m t| ≤
      (E₀ * |A₁| + |K₂|) * (3 + t) ^ (p₁ + p₂) * (e + sp) := by
    intro L hL
    obtain ⟨hL1, hcL⟩ := hmemW L hL
    obtain ⟨hlo, hhi⟩ := uRank_mem_of_spread hφ.supp hη (by linarith) hsp hL1 hcL
    have habs := abs_uRank_sub_le_spread hφ.supp hη (by linarith) hL1 hcL
    have hlogL : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast hL1)
    have hpow₁ : (2 + Real.logb 2 L) ^ p₁ ≤ (3 + t) ^ (p₁ + p₂) := by
      calc (2 + Real.logb 2 L) ^ p₁ ≤ (3 + t) ^ p₁ :=
            pow_le_pow_left₀ (by linarith) (by
              have : Real.logb 2 L ≤ t + 1 / 2 := hhi
              linarith) _
        _ ≤ (3 + t) ^ (p₁ + p₂) := pow_le_pow_right₀ h3 (by omega)
    have hm1 : |μ[fun ω => FL ω L] - m (RankAverage.uRank L)| ≤
        E₀ * |A₁| * (3 + t) ^ (p₁ + p₂) * e := by
      have h := hmean L hL1
      have hr := rpow_neg_le_of_uRank hL1 hc₀ hlo
      have hr0 : 0 ≤ (L : ℝ) ^ (-c₀) := by positivity
      calc |μ[fun ω => FL ω L] - m (RankAverage.uRank L)|
          ≤ A₁ * (2 + Real.logb 2 L) ^ p₁ * (L : ℝ) ^ (-c₀) := h
        _ ≤ |A₁| * (3 + t) ^ (p₁ + p₂) * (E₀ * e) := by
            have h0 : 0 ≤ (2 + Real.logb 2 L) ^ p₁ := by positivity
            calc A₁ * (2 + Real.logb 2 L) ^ p₁ * (L : ℝ) ^ (-c₀)
                ≤ |A₁| * (2 + Real.logb 2 L) ^ p₁ * (L : ℝ) ^ (-c₀) := by
                  gcongr; exact le_abs_self _
              _ ≤ |A₁| * (3 + t) ^ (p₁ + p₂) * (E₀ * e) := by gcongr
        _ = E₀ * |A₁| * (3 + t) ^ (p₁ + p₂) * e := by ring
    have hm2 : |m (RankAverage.uRank L) - m t| ≤ |K₂| * (3 + t) ^ (p₁ + p₂) * sp := by
      have hu1 : 1 ≤ RankAverage.uRank L := by linarith
      have hpow₂ : ∀ x, 0 ≤ x → x ≤ t + 1 / 2 → (2 + x) ^ p₂ ≤ (3 + t) ^ (p₁ + p₂) := by
        intro x hx0 hx
        calc (2 + x) ^ p₂ ≤ (3 + t) ^ p₂ := pow_le_pow_left₀ (by linarith) (by linarith) _
          _ ≤ (3 + t) ^ (p₁ + p₂) := pow_le_pow_right₀ h3 (by omega)
      rcases le_total (RankAverage.uRank L) t with h | h
      · have := hslow (RankAverage.uRank L) t hu1 h
        rw [abs_sub_comm]
        calc |m t - m (RankAverage.uRank L)| ≤ K₂ * (2 + t) ^ p₂ * (t - RankAverage.uRank L) :=
              this
          _ ≤ |K₂| * (3 + t) ^ (p₁ + p₂) * sp := by
              have hd : t - RankAverage.uRank L ≤ sp := by
                rw [abs_le] at habs; linarith [habs.1]
              have h0 : 0 ≤ (2 + t) ^ p₂ := by positivity
              have hd0 : 0 ≤ t - RankAverage.uRank L := by linarith
              calc K₂ * (2 + t) ^ p₂ * (t - RankAverage.uRank L)
                  ≤ |K₂| * (2 + t) ^ p₂ * (t - RankAverage.uRank L) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (le_abs_self K₂) h0) hd0
                _ ≤ |K₂| * (3 + t) ^ (p₁ + p₂) * sp :=
                    mul_le_mul (mul_le_mul_of_nonneg_left
                      (hpow₂ t (by linarith) (by linarith)) (abs_nonneg _)) hd hd0
                      (by positivity)
      · have := hslow t (RankAverage.uRank L) (by linarith) h
        calc |m (RankAverage.uRank L) - m t|
            ≤ K₂ * (2 + RankAverage.uRank L) ^ p₂ * (RankAverage.uRank L - t) := this
          _ ≤ |K₂| * (3 + t) ^ (p₁ + p₂) * sp := by
              have hd : RankAverage.uRank L - t ≤ sp := by
                rw [abs_le] at habs; linarith [habs.2]
              have h0 : 0 ≤ (2 + RankAverage.uRank L) ^ p₂ := by
                have : 0 ≤ RankAverage.uRank L := by linarith
                positivity
              have hd0 : 0 ≤ RankAverage.uRank L - t := by linarith
              calc K₂ * (2 + RankAverage.uRank L) ^ p₂ * (RankAverage.uRank L - t)
                  ≤ |K₂| * (2 + RankAverage.uRank L) ^ p₂ * (RankAverage.uRank L - t) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (le_abs_self K₂) h0) hd0
                _ ≤ |K₂| * (3 + t) ^ (p₁ + p₂) * sp :=
                    mul_le_mul (mul_le_mul_of_nonneg_left
                      (hpow₂ _ (by linarith) hhi) (abs_nonneg _)) hd hd0 (by positivity)
    have hP0 : 0 ≤ (3 + t) ^ (p₁ + p₂) := by positivity
    calc |μ[fun ω => FL ω L] - m t|
        ≤ |μ[fun ω => FL ω L] - m (RankAverage.uRank L)| + |m (RankAverage.uRank L) - m t| :=
          abs_sub_le _ _ _
      _ ≤ E₀ * |A₁| * (3 + t) ^ (p₁ + p₂) * e + |K₂| * (3 + t) ^ (p₁ + p₂) * sp :=
          add_le_add hm1 hm2
      _ ≤ (E₀ * |A₁| + |K₂|) * (3 + t) ^ (p₁ + p₂) * (e + sp) := by
          have : 0 ≤ E₀ * |A₁| * (3 + t) ^ (p₁ + p₂) := by positivity
          have : 0 ≤ |K₂| * (3 + t) ^ (p₁ + p₂) := by positivity
          nlinarith
  rw [hX, RankAverage.integral_weighted_sum W c (fun L ω => FL ω L)
    (fun L _ => (hG.memLp L).integrable one_le_two)]
  have hsplit : ∑ L ∈ W, c L * μ[fun ω => FL ω L] - m t =
      ∑ L ∈ W, c L * (μ[fun ω => FL ω L] - m t) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, one_mul]
  rw [hsplit]
  calc |∑ L ∈ W, c L * (μ[fun ω => FL ω L] - m t)|
      ≤ ∑ L ∈ W, |c L * (μ[fun ω => FL ω L] - m t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ L ∈ W, c L * ((E₀ * |A₁| + |K₂|) * (3 + t) ^ (p₁ + p₂) * (e + sp)) := by
        refine Finset.sum_le_sum fun L hL => ?_
        rw [abs_mul, abs_of_nonneg (hc0 L hL)]
        exact mul_le_mul_of_nonneg_left (hbound L hL) (hc0 L hL)
    _ = (E₀ * |A₁| + |K₂|) * (3 + t) ^ (p₁ + p₂) * (e + sp) := by
        rw [← Finset.sum_mul, hc1, one_mul]

/-- The bias bound at rate `e^{-at}` is eventually below `e^{-ct}/2` for `c < min(a, η)`
(`η ≤ log 2`). -/
theorem eventually_bias_small_rate {B : ℝ} {P : ℕ} (hB : 0 ≤ B) {η c a : ℝ}
    (hηl : η ≤ Real.log 2) (hcη : c < η) (hca : c < a) :
    ∃ T, ∀ t, T ≤ t →
      B * (3 + t) ^ P * (Real.exp (-a * t) + windowSpread η t) ≤ Real.exp (-c * t) / 2 := by
  have hlog := Real.log_pos one_lt_two
  set b := min a η with hb
  have hcb : c < b := lt_min hca hcη
  have hba : b ≤ a := min_le_left _ _
  have hbη : b ≤ η := min_le_right _ _
  set ε := (b - c) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set cε := (P.factorial / ε ^ P * Real.exp (2 * ε)) * Real.exp ε with hcε
  have hcε0 : 0 ≤ cε := by positivity
  set K := 2 * (B * cε * (2 + 4 / Real.log 2)) with hK
  obtain ⟨T, hT⟩ := eventually_mul_exp_neg_le (K := K) (a := ε) hε0 one_pos
  refine ⟨max T 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_of_max_le_right ht
  have hTt : T ≤ t := le_of_max_le_left ht
  have hpow : (3 + t) ^ P ≤ cε * Real.exp (ε * t) := by
    have := RankAverage.two_add_pow_le_exp hε0 P (u := t + 1) (by linarith)
    calc (3 + t) ^ P = (2 + (t + 1)) ^ P := by ring_nf
      _ ≤ (P.factorial / ε ^ P * Real.exp (2 * ε)) * Real.exp (ε * (t + 1)) := this
      _ = cε * Real.exp (ε * t) := by rw [hcε, mul_add, mul_one, Real.exp_add]; ring
  have he : Real.exp (-a * t) ≤ Real.exp (-b * t) := Real.exp_le_exp.2 (by nlinarith)
  have he1 : Real.exp (-η * t) ≤ Real.exp (-b * t) := Real.exp_le_exp.2 (by nlinarith)
  have he2 : Real.exp (-Real.log 2 * t) ≤ Real.exp (-b * t) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hsum : Real.exp (-a * t) + windowSpread η t ≤ (2 + 4 / Real.log 2) * Real.exp (-b * t) := by
    unfold windowSpread
    have : 4 / Real.log 2 * Real.exp (-Real.log 2 * t) ≤ 4 / Real.log 2 * Real.exp (-b * t) :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    linarith
  have hfinal := hT t hTt
  have hexp : Real.exp (ε * t) * Real.exp (-b * t) = Real.exp (-ε * t) * Real.exp (-c * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hε]; ring
  calc B * (3 + t) ^ P * (Real.exp (-a * t) + windowSpread η t)
      ≤ B * (cε * Real.exp (ε * t)) * ((2 + 4 / Real.log 2) * Real.exp (-b * t)) := by
        gcongr
        · have : 0 ≤ Real.exp (-a * t) := (Real.exp_pos _).le
          have : 0 ≤ windowSpread η t := by unfold windowSpread; positivity
          linarith
    _ = (K * Real.exp (-ε * t)) * Real.exp (-c * t) / 2 := by
        rw [hK]
        calc B * (cε * Real.exp (ε * t)) * ((2 + 4 / Real.log 2) * Real.exp (-b * t))
            = B * cε * (2 + 4 / Real.log 2) * (Real.exp (ε * t) * Real.exp (-b * t)) := by ring
          _ = _ := by rw [hexp]; ring
    _ ≤ 1 * Real.exp (-c * t) / 2 := by gcongr
    _ = Real.exp (-c * t) / 2 := by ring

/-- **Self-averaging at a general mean rate** (the argument of `typical_array_mellin_poles`):
for almost every array the window average is within `O(e^{-cu})` of the moment. -/
theorem ae_window_close_rate [IsProbabilityMeasure μ] {FL : Ω → ℕ → ℝ} {m : ℝ → ℝ} {n : ℕ}
    {f : ℤ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ}
    (hφ : Profile φ φ' Φ Φ') (hη : 0 < η) (hη6 : η < Real.log 2 / 6)
    (hG : GUEInputsRate μ FL m c₀) (hA : AiryInputs m n f) :
    ∀ᵐ ω ∂μ, ∃ c > 0, ∃ C U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η (RankAverage.rankExtension (FL ω)) u - m u| ≤
        C * Real.exp (-c * u) := by
  have hlog := Real.log_pos one_lt_two
  obtain ⟨P, hgrowth⟩ := hG.growth
  -- exponents
  set δ := (Real.log 2 / 3 - 2 * η) / 10 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set a := c₀ * Real.log 2 with ha
  have ha0 : 0 < a := by positivity
  set c := min δ (min (η / 2) (a / 2)) with hc
  have hc0 : 0 < c := lt_min hδ0 (lt_min (by linarith) (by linarith))
  have hcδ : c ≤ δ := min_le_left _ _
  have hcη : c < η := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hca : c < a := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  set c' := c / 2 with hc'
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound 0)
  -- variance
  obtain ⟨A₀, p, hA₀, hvar0⟩ := var_rankAverage_le hφ hη hG.toGUEInputsAux (μ := μ)
  obtain ⟨Cv, hCv, hrate⟩ := varBound_le_exp (p := p) hΦ hA₀ hη hδ0
  -- bias
  obtain ⟨B, Pb, hB, hbias0⟩ := bias_rankAverage_le_rate hφ hη hc₀.le hG hA (μ := μ)
  obtain ⟨Tb, hTb⟩ := eventually_bias_small_rate (P := Pb) hB (by linarith) hcη hca
  -- spread
  obtain ⟨Ts, hTs⟩ := eventually_atTop.1
    ((tendsto_windowSpread hη).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set T₀ := max (max 2 Tb) Ts with hT₀
  have hT₀2 : 2 ≤ T₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT₀b : Tb ≤ T₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT₀s : Ts ≤ T₀ := le_max_right _ _
  -- growth of m
  have hmLip : ∃ K, ∀ t u, T₀ ≤ t → t ≤ u → u ≤ t + 1 →
      |m u - m t| ≤ K * Real.exp ((η + δ) * u) * (u - t) := by
    obtain ⟨K₂, p₂, hslow⟩ := hA.slow
    refine ⟨|K₂| * (p₂.factorial / δ ^ p₂ * Real.exp (2 * δ)), fun t u ht htu _ => ?_⟩
    have hu0 : 0 ≤ u := by linarith
    have hpow := RankAverage.two_add_pow_le_exp hδ0 p₂ hu0
    have hexp : Real.exp (δ * u) ≤ Real.exp ((η + δ) * u) := Real.exp_le_exp.2 (by nlinarith)
    have hd : 0 ≤ u - t := by linarith
    calc |m u - m t| ≤ K₂ * (2 + u) ^ p₂ * (u - t) := hslow t u (by linarith) htu
      _ ≤ |K₂| * ((p₂.factorial / δ ^ p₂ * Real.exp (2 * δ)) * Real.exp ((η + δ) * u)) *
            (u - t) := by
          refine mul_le_mul_of_nonneg_right ?_ hd
          refine (mul_le_mul_of_nonneg_right (le_abs_self K₂) (by positivity)).trans ?_
          refine mul_le_mul_of_nonneg_left (hpow.trans ?_) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  -- growth of the staircase, almost surely
  have hgrowth' : ∀ᵐ ω ∂μ, ∃ K, ∀ v, |RankAverage.rankExtension (FL ω) v| ≤ K * (1 + |v|) ^ P := by
    filter_upwards [hgrowth] with ω hω
    obtain ⟨K, hK⟩ := hω
    exact ⟨_, rankExtension_growth hK⟩
  -- every large `u` at once
  have hae := RankAverage.ae_eventually_selfavg_rankExtension FL m (P := P) (T₀ := T₀)
    (C := Cv) (α₀ := Real.log 2 / 3 - η - δ) (c := c) (c' := c') (β := η + δ)
    (γ := η + 2 * δ + c') hφ.deriv hφ.bound hφ.deriv_bound hφ.supp hη.le (by linarith)
    (by linarith) hCv hc0.le (by rw [hc']; linarith) (by rw [hc']; linarith)
    (by rw [hc']; linarith) (by linarith)
    (fun t ht => (hvar0 t (by linarith) (hTs t (hT₀s.trans ht))).1)
    (fun t ht => ((hvar0 t (by linarith) (hTs t (hT₀s.trans ht))).2).trans (hrate t (by linarith)))
    (fun t ht => (hbias0 t (by linarith) (hTs t (hT₀s.trans ht))).trans (hTb t (hT₀b.trans ht)))
    hgrowth' hmLip
  filter_upwards [hae] with ω hω
  obtain ⟨U, hU⟩ := hω
  exact ⟨c', by rw [hc']; linarith, 2, U, fun u hu => hU u hu⟩

/-- **Mellin poles at a general mean rate.** -/
theorem typical_array_hasMellinPoles_rate [IsProbabilityMeasure μ] {FL : Ω → ℕ → ℝ}
    {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ}
    (hφ : Profile φ φ' Φ Φ') (hη : 0 < η) (hη6 : η < Real.log 2 / 6)
    (hG : GUEInputsRate μ FL m c₀) (hA : AiryInputs m n f) :
    ∀ᵐ ω ∂μ, ∀ N : ℕ,
      HasMellinPoles (mellinOne (staircase fun L => (FL ω L : ℂ))) n N (fun k => (f k : ℂ)) := by
  obtain ⟨P, hgrowth⟩ := hG.growth
  filter_upwards [ae_window_close_rate hc₀ hφ hη hη6 hG hA, hgrowth] with ω hω hgω N
  obtain ⟨K, hK⟩ := hgω
  exact hasMellinPoles_of_close hφ hη ⟨K, P, hK⟩ hω hA N


/-! ## §6: the defect pair from GUE-type inputs -/

/-- **Mean of the moving corner.** If the corners `G_L` have the one-corner mean `eq:Amean` at
rate `L^{-2/3}` and `m` is slowly varying (`AiryInputs`), then the moving corner
`G_{r_μ(L)}`, `r_μ(L) = L - k_μ(L)` (`eq:kmu(L)`), has `⟨G_{r_μ(L)}⟩ = m(u_L) + O(u^A L^{-1/3})`:
the corner's own bias at rank `r_μ(L) ≥ L/2` plus the coupling difference
`u_L - u_{r_μ(L)} = O(u^{1/3} L^{-1/3})` (`coupling_diff_le`). -/
theorem mean_shifted_corner {G : Ω → ℕ → ℝ} {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ} {μd : ℝ}
    (hμd : 0 ≤ μd)
    (hmean : ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |μ[fun ω => G ω L] - m (Real.logb 2 L)| ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3))
    (hA : AiryInputs m n f) :
    ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |μ[fun ω => G ω (L - kMu μd L)] - m (Real.logb 2 L)| ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨A, p, hAm⟩ := hmean
  obtain ⟨K, q, hK⟩ := hA.slow
  have hlog2 := Real.log_pos one_lt_two
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((coupling_diff_le hμd).and
    ((eventually_two_kMu_le hμd).and (eventually_ge_atTop 4)))
  set D := |A| * 2 ^ (2 / 3 : ℝ) + |K| * (2 ^ (5 / 3 : ℝ) * μd / Real.log 2) with hD
  set S := ∑ L ∈ Finset.range L₀,
    |μ[fun ω => G ω (L - kMu μd L)] - m (Real.logb 2 L)| * (L : ℝ) ^ (1 / 3 : ℝ) with hS
  refine ⟨D + S, p + q + 1, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hu0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast hL)
  have hpow1 : 1 ≤ (2 + Real.logb 2 L) ^ (p + q + 1) := one_le_pow₀ (by linarith)
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
  have hD0 : 0 ≤ D := by positivity
  have hLr : 0 < (L : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  rcases lt_or_ge L L₀ with hLL | hLL
  · -- finitely many small ranks
    have hterm := Finset.single_le_sum (f := fun L : ℕ =>
      |μ[fun ω => G ω (L - kMu μd L)] - m (Real.logb 2 L)| * (L : ℝ) ^ (1 / 3 : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.2 hLL)
    have e : |μ[fun ω => G ω (L - kMu μd L)] - m (Real.logb 2 L)| =
        (|μ[fun ω => G ω (L - kMu μd L)] - m (Real.logb 2 L)| * (L : ℝ) ^ (1 / 3 : ℝ)) *
          (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hL0]; norm_num
    rw [e]
    calc (|μ[fun ω => G ω (L - kMu μd L)] - m (Real.logb 2 L)| * (L : ℝ) ^ (1 / 3 : ℝ)) *
          (L : ℝ) ^ (-(1 / 3 : ℝ)) ≤ S * (L : ℝ) ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hterm hLr.le
      _ ≤ (D + S) * (2 + Real.logb 2 L) ^ (p + q + 1) * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
          gcongr
          nlinarith
  · -- large ranks
    obtain ⟨⟨-, hd⟩, hk, hL4⟩ := hL₀ L hLL
    set k := kMu μd L with hkdef
    have hkL : k ≤ L := by omega
    have hr2 : 2 ≤ L - k := by omega
    have hr1 : 1 ≤ L - k := by omega
    have hrR : (((L - k : ℕ)) : ℝ) = (L : ℝ) - k := Nat.cast_sub hkL
    have hr0 : (0 : ℝ) < ((L - k : ℕ) : ℝ) := by exact_mod_cast hr1
    have hrhalf : (L : ℝ) / 2 ≤ ((L - k : ℕ) : ℝ) := by
      rw [hrR]; have : (2 : ℝ) * k ≤ L := by exact_mod_cast hk
      linarith
    have hrle : ((L - k : ℕ) : ℝ) ≤ L := by
      rw [hrR]
      have : (0 : ℝ) ≤ k := by positivity
      linarith
    have hur1 : 1 ≤ Real.logb 2 ((L - k : ℕ) : ℝ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hr0]
      have : (2 : ℝ) ≤ ((L - k : ℕ) : ℝ) := by exact_mod_cast hr2
      simpa using this
    have hurL : Real.logb 2 ((L - k : ℕ) : ℝ) ≤ Real.logb 2 L :=
      Real.logb_le_logb_of_le (by norm_num) hr0 hrle
    have huL2 : 1 ≤ Real.logb 2 L := hur1.trans hurL
    -- the corner's own bias
    have h1 : |μ[fun ω => G ω (L - k)] - m (Real.logb 2 ((L - k : ℕ) : ℝ))| ≤
        |A| * 2 ^ (2 / 3 : ℝ) * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have h := hAm (L - k) hr1
      have hrpow : (((L - k : ℕ) : ℝ)) ^ (-(2 : ℝ) / 3) ≤ 2 ^ (2 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
        calc (((L - k : ℕ) : ℝ)) ^ (-(2 : ℝ) / 3) ≤ ((L : ℝ) / 2) ^ (-(2 : ℝ) / 3) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hrhalf (by norm_num)
          _ = 2 ^ (2 / 3 : ℝ) * (L : ℝ) ^ (-(2 : ℝ) / 3) := by
              rw [Real.div_rpow hL0.le (by norm_num), show (-(2 : ℝ) / 3) = -(2 / 3) by ring,
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              field_simp
          _ ≤ 2 ^ (2 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
              gcongr
              · exact_mod_cast hL
              · norm_num
      have hp : (2 + Real.logb 2 ((L - k : ℕ) : ℝ)) ^ p ≤ (2 + Real.logb 2 L) ^ p :=
        pow_le_pow_left₀ (by linarith) (by linarith) p
      calc |μ[fun ω => G ω (L - k)] - m (Real.logb 2 ((L - k : ℕ) : ℝ))|
          ≤ A * (2 + Real.logb 2 ((L - k : ℕ) : ℝ)) ^ p * (((L - k : ℕ) : ℝ)) ^ (-(2 : ℝ) / 3) := h
        _ ≤ |A| * (2 + Real.logb 2 L) ^ p * (2 ^ (2 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3 : ℝ))) := by
            have h0 : 0 ≤ (2 + Real.logb 2 ((L - k : ℕ) : ℝ)) ^ p := by positivity
            calc A * (2 + Real.logb 2 ((L - k : ℕ) : ℝ)) ^ p * (((L - k : ℕ) : ℝ)) ^ (-(2 : ℝ) / 3)
                ≤ |A| * (2 + Real.logb 2 ((L - k : ℕ) : ℝ)) ^ p *
                    (((L - k : ℕ) : ℝ)) ^ (-(2 : ℝ) / 3) := by
                  gcongr; exact le_abs_self _
              _ ≤ _ := by gcongr
        _ = _ := by ring
    -- the coupling difference
    have h2 : |m (Real.logb 2 ((L - k : ℕ) : ℝ)) - m (Real.logb 2 L)| ≤
        |K| * (2 ^ (5 / 3 : ℝ) * μd / Real.log 2) * (2 + Real.logb 2 L) ^ (q + 1) *
          (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have h := hK _ _ hur1 hurL
      rw [abs_sub_comm]
      have hd' : Real.logb 2 L - Real.logb 2 ((L - k : ℕ) : ℝ) ≤
          2 ^ (5 / 3 : ℝ) * μd * Real.logb 2 L ^ (1 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3) : ℝ) /
            Real.log 2 := hd
      have hd0 : 0 ≤ Real.logb 2 L - Real.logb 2 ((L - k : ℕ) : ℝ) := by linarith
      have hcube : Real.logb 2 L ^ (1 / 3 : ℝ) ≤ 2 + Real.logb 2 L := by
        calc Real.logb 2 L ^ (1 / 3 : ℝ) ≤ Real.logb 2 L ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le huL2 (by norm_num)
          _ ≤ 2 + Real.logb 2 L := by rw [Real.rpow_one]; linarith
      have hq0 : 0 ≤ (2 + Real.logb 2 L) ^ q := by positivity
      calc |m (Real.logb 2 L) - m (Real.logb 2 ((L - k : ℕ) : ℝ))|
          ≤ K * (2 + Real.logb 2 L) ^ q * (Real.logb 2 L - Real.logb 2 ((L - k : ℕ) : ℝ)) := h
        _ ≤ |K| * (2 + Real.logb 2 L) ^ q *
              (2 ^ (5 / 3 : ℝ) * μd * Real.logb 2 L ^ (1 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3) : ℝ) /
                Real.log 2) := by
            calc K * (2 + Real.logb 2 L) ^ q * (Real.logb 2 L - Real.logb 2 ((L - k : ℕ) : ℝ))
                ≤ |K| * (2 + Real.logb 2 L) ^ q *
                    (Real.logb 2 L - Real.logb 2 ((L - k : ℕ) : ℝ)) := by
                  gcongr; exact le_abs_self _
              _ ≤ _ := by gcongr
        _ ≤ |K| * (2 + Real.logb 2 L) ^ q *
              (2 ^ (5 / 3 : ℝ) * μd * (2 + Real.logb 2 L) * (L : ℝ) ^ (-(1 / 3) : ℝ) /
                Real.log 2) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    have hpp : (2 + Real.logb 2 L) ^ p ≤ (2 + Real.logb 2 L) ^ (p + q + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hqq : (2 + Real.logb 2 L) ^ (q + 1) ≤ (2 + Real.logb 2 L) ^ (p + q + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    calc |μ[fun ω => G ω (L - k)] - m (Real.logb 2 L)|
        ≤ |μ[fun ω => G ω (L - k)] - m (Real.logb 2 ((L - k : ℕ) : ℝ))| +
            |m (Real.logb 2 ((L - k : ℕ) : ℝ)) - m (Real.logb 2 L)| := abs_sub_le _ _ _
      _ ≤ |A| * 2 ^ (2 / 3 : ℝ) * (2 + Real.logb 2 L) ^ (p + q + 1) * (L : ℝ) ^ (-(1 / 3 : ℝ)) +
          |K| * (2 ^ (5 / 3 : ℝ) * μd / Real.log 2) * (2 + Real.logb 2 L) ^ (p + q + 1) *
            (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
          refine add_le_add (h1.trans ?_) (h2.trans ?_)
          · gcongr
          · gcongr
      _ = D * (2 + Real.logb 2 L) ^ (p + q + 1) * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hD]; ring
      _ ≤ (D + S) * (2 + Real.logb 2 L) ^ (p + q + 1) * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
          gcongr; linarith

/-- Growth of the moving corner from the growth of the corners. -/
theorem growth_shifted {G : Ω → ℕ → ℝ} (μd : ℝ)
    (hgr : ∃ p : ℕ, ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → |G ω L| ≤ K * (1 + Real.logb 2 L) ^ p) :
    ∃ p : ℕ, ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L →
      |G ω (L - kMu μd L)| ≤ K * (1 + Real.logb 2 L) ^ p := by
  obtain ⟨p, hp⟩ := hgr
  refine ⟨p, ?_⟩
  filter_upwards [hp] with ω hω
  obtain ⟨K, hK⟩ := hω
  refine ⟨|K| + |G ω 0|, fun L hL => ?_⟩
  have hlogL : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast hL)
  have h1 : 1 ≤ (1 + Real.logb 2 L) ^ p := one_le_pow₀ (by linarith)
  rcases Nat.eq_zero_or_pos (L - kMu μd L) with h0 | hpos
  · rw [h0]
    calc |G ω 0| ≤ (|K| + |G ω 0|) * 1 := by linarith [abs_nonneg K]
      _ ≤ (|K| + |G ω 0|) * (1 + Real.logb 2 L) ^ p := by gcongr
  · have hr0 : (0 : ℝ) < ((L - kMu μd L : ℕ) : ℝ) := by exact_mod_cast hpos
    have hrle : ((L - kMu μd L : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L _
    have hlogr : 0 ≤ Real.logb 2 ((L - kMu μd L : ℕ) : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hpos)
    have hlr : Real.logb 2 ((L - kMu μd L : ℕ) : ℝ) ≤ Real.logb 2 L :=
      Real.logb_le_logb_of_le (by norm_num) hr0 hrle
    have hp' : (1 + Real.logb 2 ((L - kMu μd L : ℕ) : ℝ)) ^ p ≤ (1 + Real.logb 2 L) ^ p :=
      pow_le_pow_left₀ (by linarith) (by linarith) p
    calc |G ω (L - kMu μd L)| ≤ K * (1 + Real.logb 2 ((L - kMu μd L : ℕ) : ℝ)) ^ p := hK _ hpos
      _ ≤ |K| * (1 + Real.logb 2 L) ^ p := by
          have : 0 ≤ (1 + Real.logb 2 ((L - kMu μd L : ℕ) : ℝ)) ^ p := by positivity
          calc K * (1 + Real.logb 2 ((L - kMu μd L : ℕ) : ℝ)) ^ p
              ≤ |K| * (1 + Real.logb 2 ((L - kMu μd L : ℕ) : ℝ)) ^ p := by
                gcongr; exact le_abs_self _
            _ ≤ _ := by gcongr
      _ ≤ (|K| + |G ω 0|) * (1 + Real.logb 2 L) ^ p := by
          have : 0 ≤ (1 + Real.logb 2 L) ^ p := by positivity
          nlinarith [abs_nonneg (G ω 0)]

/-- **§6 from GUE-type inputs.** `G₁ ω L = Z_L(β₁)`, `G₂ ω L = Z_L(β₂)` (corners of the array
`ω`), the moving corner `G₂ ω (r_μ(L))` and the product `G₁ ω L · G₂ ω (r_μ(L))`. Inputs:
* `hG₁`, `hG₂`: `GUEInputs` for the two corner sequences (as in §3);
* `hcov₂`: the covariance envelope along the moving corner (the paper: the covariance
  argument goes through with `L^{2/3}` replaced by `d_L ∼ u^{1/3} L^{2/3}`, a power of `u`);
* `hGμ`: `GUEInputsRate` for the product with some rate `c > 0` (extended-Airy limit of the
  minor kernel at `σ_L`, `⟨F_{μ,L}⟩ = m_μ(u_L) + O(L^{-c})`, covariance envelope, growth);
* Airy/extended-Airy expansions `hA₁`, `hA₂`, `hAμ` and the connected genus expansion `hZ`.
Then for almost every array the residue formula of `defect_genus_from_residues` holds. -/
theorem defect_genus_from_GUE [IsProbabilityMeasure μ] {G₁ G₂ : Ω → ℕ → ℝ}
    {m₁ m₂ mμ : ℝ → ℝ} {f₁ f₂ fμ Z : ℤ → ℝ} {μd c : ℝ} (hμd : 0 ≤ μd) (hc : 0 < c)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (hG₁ : GUEInputs μ G₁ m₁) (hG₂ : GUEInputs μ G₂ m₂)
    (hcov₂ : ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => G₂ ω (L - kMu μd L), fun ω => G₂ ω (L' - kMu μd L'); μ]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L'))
    (hGμ : GUEInputsRate μ (fun ω L => G₁ ω L * G₂ ω (L - kMu μd L)) mμ c)
    (hA₁ : AiryInputs m₁ 1 f₁) (hA₂ : AiryInputs m₂ 1 f₂) (hAμ : AiryInputs mμ 2 fμ)
    (hZ : ∀ N : ℕ, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |mμ u - m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, Z k * u ^ (-k)| ≤
        C * u ^ (-((N : ℝ) + 1))) :
    ∀ᵐ ω ∂μ,
      (∀ N : ℕ,
        HasMellinPoles (mellinOne (staircase fun L => (G₁ ω L : ℂ))) 1 N (fun k => (f₁ k : ℂ)) ∧
        HasMellinPoles (mellinOne (staircase fun L => (G₂ ω (L - kMu μd L) : ℂ))) 1 N
          (fun k => (f₂ k : ℂ)) ∧
        HasMellinPoles (mellinOne (staircase fun L => (G₁ ω L * G₂ ω (L - kMu μd L) : ℂ))) 2 N
          (fun k => (fμ k : ℂ))) ∧
      (∀ g : ℕ, Z (2 * g) = fμ (2 * g) - ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1),
          f₁ p * f₂ (2 * g - p)) ∧
      ∀ (g : ℕ) (g₁ g₂ gμ : ℤ → ℂ),
        HasMellinPoles (mellinOne (staircase fun L => (G₁ ω L : ℂ))) 1 (2 * g + 1) g₁ →
        HasMellinPoles (mellinOne (staircase fun L => (G₂ ω (L - kMu μd L) : ℂ))) 1
          (2 * g + 1) g₂ →
        HasMellinPoles (mellinOne (staircase fun L => (G₁ ω L * G₂ ω (L - kMu μd L) : ℂ))) 2
          (2 * g) gμ →
        (Z (2 * g) : ℂ) = gμ (2 * g) -
          ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1), g₁ p * g₂ (2 * g - p) := by
  have hR₁ := gueInputs_toRate hG₁
  have hR₂ : GUEInputsRate μ (fun ω L => G₂ ω (L - kMu μd L)) m₂ (1 / 3) :=
    ⟨fun L => hG₂.memLp _, hcov₂, mean_shifted_corner hμd hG₂.mean hA₂,
      growth_shifted μd hG₂.growth⟩
  obtain ⟨p₁, hp₁⟩ := hR₁.growth
  obtain ⟨p₂, hp₂⟩ := hR₂.growth
  obtain ⟨p₃, hp₃⟩ := hGμ.growth
  filter_upwards [ae_window_close_rate (by norm_num) hφ hη hη6 hR₁ hA₁,
    ae_window_close_rate (by norm_num) hφ hη hη6 hR₂ hA₂,
    ae_window_close_rate hc hφ hη hη6 hGμ hAμ, hp₁, hp₂, hp₃] with ω h1 h2 h3 g1 g2 g3
  obtain ⟨K₁, hK₁⟩ := g1
  obtain ⟨K₂, hK₂⟩ := g2
  obtain ⟨K₃, hK₃⟩ := g3
  have key := defect_genus_from_residues (F₁ := G₁ ω) (F₂ := fun L => G₂ ω (L - kMu μd L))
    (Fμ := fun L => G₁ ω L * G₂ ω (L - kMu μd L)) hφ hη ⟨K₁, p₁, hK₁⟩ ⟨K₂, p₂, hK₂⟩
    ⟨K₃, p₃, hK₃⟩ h1 h2 h3 hA₁ hA₂ hAμ hZ
  refine ⟨fun N => ?_, key.2.1, fun g g₁ g₂ gμ hg₁ hg₂ hgμ => key.2.2 g g₁ g₂ gμ hg₁ hg₂ ?_⟩
  · obtain ⟨a, b, d⟩ := key.1 N
    exact ⟨a, b, by simpa using d⟩
  · simpa using hgμ

end MellinAveraging.PlateauDefect

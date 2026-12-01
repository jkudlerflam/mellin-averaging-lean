import Mathlib
import MellinAveraging.PlateauLindeberg.SlotLindeberg
import MellinAveraging.PlateauLindeberg.Endpoints
import MellinAveraging.PlateauLindeberg.GUESide
import MellinAveraging.PlateauLindeberg.Mellin

/-!
# The zero mode of the prime-phase construction at plateau temperature (after eq:tL)

`PROOF.md` §4. For the dense prime-phase matrix of eq:Gij (`P_L = L³` phases per entry) and the
plateau coefficient `t_L = (β + iτu_L)(2/u_L)^{2/3} L^{1/6}` (eq:tL):

* `zeroMode_plateau_sub_gue_le`: for each `L` (under two smallness conditions), the exact
  Lindeberg bound `|Π₀F^ph - E_GUE F| ≤ N C₀(|t|K)⁴ e^{2 Re t K} e^{2N C₀ (Re t K)⁴ e^{2 Re t K}}
  E_GUE T_{Re t}²` with `N = #slots`, `K = 2/√P`.
* `zeroMode_plateau_sub_gue`: `|Π₀F^ph_τ(L) - E_GUE |Z_L(β + iτu_L)|²| ≤ C (2 + u_L)⁶ L^{-1/3}`
  for `L ≥ L₀` (the paper's `L²|t_L|⁴/P_L ~ L^{-1/3}` up to powers of `u_L`; the proof gives
  `u_L^{10/3}` with the `(2/u_L)^{2/3}` factors kept, `(2 + u_L)⁶` is a cruder bound).
* `zeroMode_plateau_airy`: with `GUESide.gue_plateau_mean`,
  `|Π₀F^ph_τ(L) - airySFF β (τu_L) u_L| ≤ A (2 + u_L)^p L^{-1/3}` for all `L ≥ 2`.
* `prime_phase_plateau_poles`: the Mellin poles of the prime-phase form factor along the clock
  trajectory are the Airy plateau coefficients `plateauLaurent β τ k`.
-/

open Matrix MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace MellinAveraging.PlateauLindeberg

theorem thermalCoeff_zero_eq_plateauT (β τ : ℝ) (L : ℕ) :
    QuasiRandom.thermalCoeff ![β, β] ![τ, -τ] L 0 = plateauT β τ L := by
  simp [QuasiRandom.thermalCoeff, plateauT]

theorem norm_plateauT_le (β τ : ℝ) {L : ℕ} (hL : 4 ≤ L) :
    ‖plateauT β τ L‖ ≤ 2 * (|β| + |τ|) * (L : ℝ) ^ (1 / 6 : ℝ) * Real.log L := by
  have := QuasiRandom.norm_thermalCoeff_le (fun _ : Unit => β) (fun _ => τ) hL ()
  rw [Real.rpow_one] at this
  exact this

/-- The zero mode as a phase-slot integral. -/
theorem zeroMode_eq_slot (β τ : ℝ) (L : ℕ) :
    ∫ θ, plateauObs β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) =
      ∫ z, sff (plateauT β τ L) (2 * Real.sqrt L) (slotMat (elemA L (L ^ 3)) (elemB L (L ^ 3)) z)
        ∂(Measure.pi fun _ => phaseLaw) := by
  rw [integral_phase_endpoint _ (continuous_sff _ _)]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  rw [plateauObs_eq_sff, thermalCoeff_zero_eq_plateauT]

/-- GUE expectations as Gaussian-slot integrals. -/
theorem gue_eq_slot {L : ℕ} (hL : 0 < L) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E]
    (G : Matrix (Fin L) (Fin L) ℂ → E) (hG : Continuous G) :
    ∫ M, G M ∂GUE.gue L =
      ∫ z, G (slotMat (elemA L (L ^ 3)) (elemB L (L ^ 3)) z) ∂(Measure.pi fun _ => gaussLaw) := by
  rw [← map_slotMat_gauss (P := L ^ 3) (pow_pos hL 3),
    integral_map (continuous_slotMat_gen _ _).aemeasurable hG.aestronglyMeasurable]

/-- **The plateau Lindeberg bound at fixed `L`** (explicit form). -/
theorem zeroMode_plateau_sub_gue_le {β τ : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 2 ≤ L)
    (h1 : ‖plateauT β τ L‖ * (2 / Real.sqrt ((L ^ 3 : ℕ) : ℝ)) ≤ 1)
    (h2 : swapConst * ((plateauT β τ L).re * (2 / Real.sqrt ((L ^ 3 : ℕ) : ℝ))) ^ 4 *
      Real.exp (2 * ((plateauT β τ L).re * (2 / Real.sqrt ((L ^ 3 : ℕ) : ℝ)))) ≤ 1 / 2) :
    ‖∫ θ, plateauObs β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
        ∫ G, sff (plateauT β τ L) (2 * Real.sqrt L) G ∂GUE.gue L‖ ≤
      Fintype.card (QuasiRandom.PhaseIdx L (L ^ 3)) *
        (swapConst * (‖plateauT β τ L‖ * (2 / Real.sqrt ((L ^ 3 : ℕ) : ℝ))) ^ 4 *
          Real.exp (2 * ((plateauT β τ L).re * (2 / Real.sqrt ((L ^ 3 : ℕ) : ℝ))))) *
        Real.exp (2 * Fintype.card (QuasiRandom.PhaseIdx L (L ^ 3)) *
          (swapConst * ((plateauT β τ L).re * (2 / Real.sqrt ((L ^ 3 : ℕ) : ℝ))) ^ 4 *
            Real.exp (2 * ((plateauT β τ L).re * (2 / Real.sqrt ((L ^ 3 : ℕ) : ℝ)))))) *
        ∫ G, ttr (plateauT β τ L).re (2 * Real.sqrt L) G ^ 2 ∂GUE.gue L := by
  have hL0 : 0 < L := by omega
  have hP : 0 < L ^ 3 := pow_pos hL0 3
  have hK : 0 < 2 / Real.sqrt ((L ^ 3 : ℕ) : ℝ) :=
    div_pos two_pos (Real.sqrt_pos.2 (by exact_mod_cast hP))
  have ht : 0 < (plateauT β τ L).re := by
    rw [plateauT_re]
    have hu : 0 < Real.logb 2 L := Real.logb_pos (by norm_num) (by exact_mod_cast hL)
    positivity
  rw [zeroMode_eq_slot, gue_eq_slot hL0 _ (continuous_sff _ _),
    gue_eq_slot hL0 (fun M => ttr (plateauT β τ L).re (2 * Real.sqrt L) M ^ 2)
      ((continuous_ttr _ _).pow 2)]
  exact slot_lindeberg (fun σ => slotDirs_elem hP σ) entrySum_elemA_le entrySum_elemB_le hK ht
    (2 * Real.sqrt L) h1 h2

/-! ## The asymptotics -/

/-- `q = L^{1/6}`: `q⁶ = L`, `√(L³) = q⁹`, `L^{-1/3} = 1/q²`. -/
theorem sixthRoot_facts {L : ℕ} (hL : 0 < L) :
    ((L : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = L ∧
      Real.sqrt ((L ^ 3 : ℕ) : ℝ) = ((L : ℝ) ^ (1 / 6 : ℝ)) ^ 9 ∧
      (L : ℝ) ^ (-(1 / 3 : ℝ)) = (((L : ℝ) ^ (1 / 6 : ℝ)) ^ 2)⁻¹ ∧
      (L : ℝ) ^ (1 / 3 : ℝ) = ((L : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by
  have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hpow : ∀ k : ℕ, ((L : ℝ) ^ (1 / 6 : ℝ)) ^ k = (L : ℝ) ^ ((k : ℝ) / 6) := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL']
    congr 1
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpow]
    norm_num
  · rw [hpow, Nat.cast_pow, show ((9 : ℕ) : ℝ) / 6 = 3 / 2 by norm_num, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hL']
    norm_num
  · rw [hpow, ← Real.rpow_neg hL']
    norm_num
  · rw [hpow]
    norm_num

set_option maxHeartbeats 1000000 in
/-- **Plateau-scale Lindeberg replacement** (the paragraph after eq:tL): the zero mode of the
prime-phase form factor equals the GUE form factor up to `O((2 + u_L)⁶ L^{-1/3})`. The only input
is the cited Weyl integration formula (used for the GUE real-temperature moment
eq:momentbound). -/
theorem zeroMode_plateau_sub_gue (hW : Literature.WeylGUEEigenvalueDensity) {β : ℝ} (hβ : 0 < β)
    (τ : ℝ) :
    ∃ (L0 : ℕ) (C : ℝ), ∀ L : ℕ, L0 ≤ L →
      ‖∫ θ, plateauObs β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
          ∫ G, sff (plateauT β τ L) (2 * Real.sqrt L) G ∂GUE.gue L‖ ≤
        C * (2 + Real.logb 2 L) ^ 6 * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨L1, C1, hC1⟩ := gue_ttr_sq_le hW hβ
  set B : ℝ := β + |τ| with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  set Q0 : ℝ := 4 * B + 4 * β + 32 * Real.exp 1 * swapConst * β ^ 4 + 1 with hQ0
  have hsc := swapConst_nonneg
  have hQ01 : 1 ≤ Q0 := by
    have h1 : 0 ≤ 32 * Real.exp 1 * swapConst * β ^ 4 := by positivity
    rw [hQ0]
    linarith
  refine ⟨max (max 4 L1) ⌈Q0 ^ 3⌉₊, 256 * Real.exp 1 ^ 2 * swapConst * B ^ 4 * max C1 0,
    fun L hL => ?_⟩
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hL1 : L1 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hLQ : Q0 ^ 3 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hL)
  have hL0 : 0 < L := by omega
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  obtain ⟨hq6, hsq, hm13, hp13⟩ := sixthRoot_facts hL0
  set q : ℝ := (L : ℝ) ^ (1 / 6 : ℝ) with hq
  have hq0 : 0 < q := by rw [hq]; positivity
  -- `q² ≥ Q0`
  have hQq : Q0 ≤ q ^ 2 := by
    rw [← hp13]
    calc Q0 = (Q0 ^ 3) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
      _ ≤ (L : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hLQ (by norm_num)
  have hQq' : 4 * B + 4 * β + 32 * Real.exp 1 * swapConst * β ^ 4 + 1 ≤ q ^ 2 := hQq
  have h32 : 0 ≤ 32 * Real.exp 1 * swapConst * β ^ 4 := by positivity
  have hq1 : 1 ≤ q := by nlinarith [hQ01, hQq, hq0]
  -- `u = log₂ L`
  set u : ℝ := Real.logb 2 L with hu
  have hu2 : 2 ≤ u := by
    rw [hu, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    norm_num
    linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlogu : Real.log L ≤ u := by
    rw [hu, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    have := Real.log_two_lt_d9
    nlinarith
  have hlogq : Real.log L ≤ q ^ 6 := by
    rw [hq6]
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L)]
  -- the coefficients
  set t := plateauT β τ L with ht
  set K : ℝ := 2 / Real.sqrt ((L ^ 3 : ℕ) : ℝ) with hK
  have hKq : K = 2 / q ^ 9 := by rw [hK, hsq]
  have hκ : (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by rw [div_le_one (by linarith)]; linarith) (by norm_num)
  have hb0 : 0 < t.re := by
    rw [ht, plateauT_re]
    have : 0 < Real.logb 2 L := by linarith
    positivity
  have hbq : t.re ≤ β * q := by
    rw [ht, plateauT_re]
    have h0 : 0 ≤ (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) := by positivity
    calc β * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 6 : ℝ)
        ≤ β * 1 * q := by
          rw [← hq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ hβ.le) hq0.le
      _ = β * q := by ring
  have htq : ‖t‖ ≤ 2 * B * q * Real.log L := by
    have := norm_plateauT_le β τ hL4
    rw [abs_of_pos hβ] at this
    rw [ht, hB]
    exact this
  have hq9 : 0 < q ^ 9 := by positivity
  have hq2 : 0 < q ^ 2 := by positivity
  -- `‖t‖ K ≤ 4B/q²`, `Re t · K ≤ 2β/q²`
  have htK : ‖t‖ * K ≤ 4 * B * Real.log L / q ^ 8 := by
    rw [hKq]
    calc ‖t‖ * (2 / q ^ 9) ≤ 2 * B * q * Real.log L * (2 / q ^ 9) :=
          mul_le_mul_of_nonneg_right htq (by positivity)
      _ = 4 * B * Real.log L / q ^ 8 := by field_simp; ring
  have htK' : ‖t‖ * K ≤ 4 * B / q ^ 2 := by
    refine htK.trans ?_
    rw [div_le_div_iff₀ (by positivity) hq2]
    have : 4 * B * Real.log L * q ^ 2 ≤ 4 * B * q ^ 6 * q ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogq (by positivity)) hq2.le
    calc 4 * B * Real.log L * q ^ 2 ≤ 4 * B * q ^ 6 * q ^ 2 := this
      _ = 4 * B * q ^ 8 := by ring
  have hbK : t.re * K ≤ 2 * β / q ^ 8 := by
    rw [hKq]
    calc t.re * (2 / q ^ 9) ≤ β * q * (2 / q ^ 9) := mul_le_mul_of_nonneg_right hbq (by positivity)
      _ = 2 * β / q ^ 8 := by field_simp
  have hq8 : q ^ 2 ≤ q ^ 8 := pow_le_pow_right₀ hq1 (by norm_num)
  have hbK' : t.re * K ≤ 2 * β / q ^ 2 :=
    hbK.trans (div_le_div_of_nonneg_left (by positivity) hq2 hq8)
  have hK0 : 0 < K := by rw [hKq]; positivity
  have hbK0 : 0 ≤ t.re * K := (mul_pos hb0 hK0).le
  -- smallness conditions
  have hc1 : ‖t‖ * K ≤ 1 := by
    refine htK'.trans ?_
    rw [div_le_one hq2]
    linarith
  have hexp : Real.exp (2 * (t.re * K)) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.2 ?_
    have : 2 * β / q ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ hq2]
      linarith
    linarith
  -- the number of slots
  set N : ℝ := ((Fintype.card (QuasiRandom.PhaseIdx L (L ^ 3)) : ℕ) : ℝ) with hN
  have hN30 : N ≤ q ^ 30 := by
    have h := QuasiRandom.card_phaseIdx_le L
    have : N ≤ (L : ℝ) ^ 5 := by rw [hN]; exact_mod_cast h
    calc N ≤ (L : ℝ) ^ 5 := this
      _ = q ^ 30 := by rw [← hq6, ← pow_mul]
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hNg : N * (t.re * K) ^ 4 ≤ 16 * β ^ 4 / q ^ 2 := by
    calc N * (t.re * K) ^ 4 ≤ q ^ 30 * (2 * β / q ^ 8) ^ 4 :=
          mul_le_mul hN30 (pow_le_pow_left₀ hbK0 hbK 4) (by positivity) (by positivity)
      _ = 16 * β ^ 4 / q ^ 2 := by field_simp; ring
  have hNf : N * (‖t‖ * K) ^ 4 ≤ 256 * B ^ 4 * Real.log L ^ 4 / q ^ 2 := by
    have h0 : 0 ≤ ‖t‖ * K := by positivity
    calc N * (‖t‖ * K) ^ 4 ≤ q ^ 30 * (4 * B * Real.log L / q ^ 8) ^ 4 :=
          mul_le_mul hN30 (pow_le_pow_left₀ h0 htK 4) (by positivity) (by positivity)
      _ = 256 * B ^ 4 * Real.log L ^ 4 / q ^ 2 := by field_simp; ring
  have hNεc : 2 * N * (swapConst * (t.re * K) ^ 4 * Real.exp (2 * (t.re * K))) ≤ 1 := by
    have h1 : 2 * N * (swapConst * (t.re * K) ^ 4 * Real.exp (2 * (t.re * K))) ≤
        2 * swapConst * Real.exp 1 * (N * (t.re * K) ^ 4) := by
      have : 2 * N * (swapConst * (t.re * K) ^ 4 * Real.exp (2 * (t.re * K))) =
          2 * swapConst * Real.exp (2 * (t.re * K)) * (N * (t.re * K) ^ 4) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
        (by positivity)
    refine h1.trans ?_
    calc 2 * swapConst * Real.exp 1 * (N * (t.re * K) ^ 4)
        ≤ 2 * swapConst * Real.exp 1 * (16 * β ^ 4 / q ^ 2) :=
          mul_le_mul_of_nonneg_left hNg (by positivity)
      _ = 32 * Real.exp 1 * swapConst * β ^ 4 / q ^ 2 := by ring
      _ ≤ 1 := by
          rw [div_le_one hq2]
          linarith
  have hN1 : 1 ≤ N := by
    rw [hN]
    have : 0 < Fintype.card (QuasiRandom.PhaseIdx L (L ^ 3)) := Fintype.card_pos_iff.2
      ⟨(⟨(⟨0, hL0⟩, ⟨0, hL0⟩), le_rfl⟩, ⟨0, pow_pos hL0 3⟩)⟩
    exact_mod_cast this
  have hεc : swapConst * (t.re * K) ^ 4 * Real.exp (2 * (t.re * K)) ≤ 1 / 2 := by
    have h0 : 0 ≤ swapConst * (t.re * K) ^ 4 * Real.exp (2 * (t.re * K)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hN1 h0
    linarith
  have key := zeroMode_plateau_sub_gue_le hβ (by omega : 2 ≤ L) hc1 hεc
  rw [← hN] at key
  -- the GUE moment
  obtain ⟨-, hGUE⟩ := hC1 L hL1
  have hre : (plateauT β 0 L).re = t.re := by rw [ht, plateauT_re, plateauT_re]
  rw [hre] at hGUE
  have hI0 : 0 ≤ ∫ G, ttr t.re (2 * Real.sqrt L) G ^ 2 ∂GUE.gue L :=
    integral_nonneg fun G => sq_nonneg _
  have hIC : ∫ G, ttr t.re (2 * Real.sqrt L) G ^ 2 ∂GUE.gue L ≤ max C1 0 * u ^ 2 :=
    hGUE.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  refine key.trans ?_
  have hE2 : Real.exp (2 * N * (swapConst * (t.re * K) ^ 4 * Real.exp (2 * (t.re * K)))) ≤
      Real.exp 1 := Real.exp_le_exp.2 hNεc
  have hA : N * (swapConst * (‖t‖ * K) ^ 4 * Real.exp (2 * (t.re * K))) ≤
      swapConst * Real.exp 1 * (256 * B ^ 4 * Real.log L ^ 4 / q ^ 2) := by
    have : N * (swapConst * (‖t‖ * K) ^ 4 * Real.exp (2 * (t.re * K))) =
        swapConst * Real.exp (2 * (t.re * K)) * (N * (‖t‖ * K) ^ 4) := by ring
    rw [this]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hsc) hNf (by positivity) (by positivity)
  have hlog4 : Real.log L ^ 4 * u ^ 2 ≤ (2 + u) ^ 6 := by
    have h1 : Real.log L ^ 4 ≤ (2 + u) ^ 4 := pow_le_pow_left₀ hlogL0 (by linarith) 4
    have h2 : u ^ 2 ≤ (2 + u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc Real.log L ^ 4 * u ^ 2 ≤ (2 + u) ^ 4 * (2 + u) ^ 2 :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = (2 + u) ^ 6 := by ring
  rw [hm13]
  have hC0 : 0 ≤ max C1 0 := le_max_right _ _
  calc N * (swapConst * (‖t‖ * K) ^ 4 * Real.exp (2 * (t.re * K))) *
        Real.exp (2 * N * (swapConst * (t.re * K) ^ 4 * Real.exp (2 * (t.re * K)))) *
        ∫ G, ttr t.re (2 * Real.sqrt L) G ^ 2 ∂GUE.gue L
      ≤ swapConst * Real.exp 1 * (256 * B ^ 4 * Real.log L ^ 4 / q ^ 2) * Real.exp 1 *
          (max C1 0 * u ^ 2) :=
        mul_le_mul (mul_le_mul hA hE2 (by positivity) (by positivity)) hIC hI0 (by positivity)
    _ = 256 * Real.exp 1 ^ 2 * swapConst * B ^ 4 * max C1 0 * (Real.log L ^ 4 * u ^ 2) *
          (q ^ 2)⁻¹ := by field_simp
    _ ≤ 256 * Real.exp 1 ^ 2 * swapConst * B ^ 4 * max C1 0 * (2 + u) ^ 6 * (q ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hlog4 (by positivity)


/-- **The zero mode at plateau temperature is the Airy form factor**: for all `L ≥ 1`,
`|Π₀F^ph_τ(L) - airySFF β (τu_L) u_L| ≤ A (2 + u_L)^p L^{-1/3}` (Lindeberg replacement, then the
GUE-to-Airy estimate eq:Amean along `T = τu_L`). -/
theorem zeroMode_plateau_airy (hO : Literature.OlverUniformEdge)
    (hW : Literature.WeylGUEEigenvalueDensity) {β : ℝ} (hβ : 0 < β) (τ : ℝ) :
    ∃ (A : ℝ) (p : ℕ), ∀ L : ℕ, 1 ≤ L →
      ‖∫ θ, plateauObs β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
          (Airy.airySFF β (τ * Real.logb 2 L) (Real.logb 2 L) : ℂ)‖ ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨L0, C, hC⟩ := zeroMode_plateau_sub_gue hW hβ τ
  obtain ⟨A, p, hA⟩ := gue_plateau_mean hO hW (τ := τ) hβ
  have hY : ∀ L : ℕ, 1 ≤ L → 0 < (2 + Real.logb 2 L) ^ (6 + p) * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
    intro L hL
    have h0 : 0 ≤ Real.logb 2 L := EdgeBounds.logb_two_nonneg L
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  have hbig : ∀ L : ℕ, max L0 2 ≤ L →
      |‖∫ θ, plateauObs β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
          (Airy.airySFF β (τ * Real.logb 2 L) (Real.logb 2 L) : ℂ)‖| ≤
        (|C| + |A|) * ((2 + Real.logb 2 L) ^ (6 + p) * (L : ℝ) ^ (-(1 / 3 : ℝ))) := by
    intro L hL
    have hL0 : L0 ≤ L := le_trans (le_max_left _ _) hL
    have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hL
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have h0 : 0 ≤ Real.logb 2 L := EdgeBounds.logb_two_nonneg L
    have hw1 : 1 ≤ 2 + Real.logb 2 L := by linarith
    have e1 := hC L hL0
    have e2 := hA L hL2
    have hm : (L : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (L : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hp6 : (2 + Real.logb 2 L) ^ 6 ≤ (2 + Real.logb 2 L) ^ (6 + p) :=
      pow_le_pow_right₀ hw1 (by omega)
    have hpp : (2 + Real.logb 2 L) ^ p ≤ (2 + Real.logb 2 L) ^ (6 + p) :=
      pow_le_pow_right₀ hw1 (by omega)
    have hr0 : 0 ≤ (L : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    have hr0' : 0 ≤ (L : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
    rw [abs_of_nonneg (norm_nonneg _)]
    calc _ ≤ ‖∫ θ, plateauObs β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
            ∫ G, sff (plateauT β τ L) (2 * Real.sqrt L) G ∂GUE.gue L‖ +
          ‖∫ G, sff (plateauT β τ L) (2 * Real.sqrt L) G ∂GUE.gue L -
            (Airy.airySFF β (τ * Real.logb 2 L) (Real.logb 2 L) : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * (2 + Real.logb 2 L) ^ 6 * (L : ℝ) ^ (-(1 / 3 : ℝ)) +
          A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ)) := add_le_add e1 e2
      _ ≤ |C| * ((2 + Real.logb 2 L) ^ (6 + p) * (L : ℝ) ^ (-(1 / 3 : ℝ))) +
          |A| * ((2 + Real.logb 2 L) ^ (6 + p) * (L : ℝ) ^ (-(1 / 3 : ℝ))) := by
          refine add_le_add ?_ ?_
          · calc C * (2 + Real.logb 2 L) ^ 6 * (L : ℝ) ^ (-(1 / 3 : ℝ))
                ≤ |C| * ((2 + Real.logb 2 L) ^ 6 * (L : ℝ) ^ (-(1 / 3 : ℝ))) := by
                  rw [← mul_assoc]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
                    (by positivity)) hr0
              _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp6 hr0)
                  (abs_nonneg C)
          · calc A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ))
                ≤ |A| * ((2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ))) := by
                  rw [← mul_assoc]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A)
                    (by positivity)) hr0'
              _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hpp hm hr0' (by positivity))
                  (abs_nonneg A)
      _ = _ := by ring
  obtain ⟨A', hA'⟩ := ThermalMoments.absorb_finite hY hbig
  refine ⟨A', 6 + p, fun L hL => ?_⟩
  have := hA' L hL
  rw [abs_of_nonneg (norm_nonneg _)] at this
  linarith

/-- **Late-time Mellin residues of the prime-phase construction** (§5, prime-phase case): along
the clock trajectory, the Mellin transform of the form factor `|Z_L(β + iτu_L)|²` (`plateauTraj`,
defined as the limit of the partial integrals over `[1, log₂(m+2)]`) has poles at `s = k ≥ -1`
with `-Res = plateauLaurent β τ k`, the Airy plateau coefficients, to every order.
Inputs: Olver's uniform edge asymptotics and the Weyl integration formula (published). -/
theorem prime_phase_plateau_poles (hO : Literature.OlverUniformEdge)
    (hW : Literature.WeylGUEEigenvalueDensity) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (N : ℕ) :
    ∃ G : ℂ → ℂ, ∃ σ : ℝ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < σ → Tendsto (fun m : ℕ => ∫ u in (1 : ℝ)..Real.logb 2 ((m : ℝ) + 2),
          (u : ℂ) ^ (s - 1) * plateauTraj β τ u) atTop
        (𝓝 (-∑ k ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ k : ℂ) / (s - k) +
          G s))) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc (-1 : ℤ) N,
            (PlateauDefect.plateauLaurent β τ j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(PlateauDefect.plateauLaurent β τ k : ℂ))) := by
  obtain ⟨A, p, hA⟩ := zeroMode_plateau_airy hO hW hβ τ
  exact prime_phase_plateau_poles_of_rate hβ hτ
    ⟨A, 1 / 3, p, by norm_num, fun L hL => hA L (by omega)⟩ N

end MellinAveraging.PlateauLindeberg

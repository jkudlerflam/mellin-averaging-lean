import MellinAveraging.NaturalLog.Objects
import MellinAveraging.NaturalLog.Tridiagonal

/-!
# The headline theorems in the convention `u_L = ln L` of the current paper

Each theorem below is the `ln`-convention version of the theorem of `MellinAveraging/Final.lean`
with the same name (without `_ln`), with **the same hypotheses** (published inputs, the modelling
hypothesis `CornerPairLaw`, data and parameters), except that the window exponent satisfies the
paper's `0 < η < 1/6` instead of `η < ln 2 / 6`. The conclusions are stated for the objects of
`NaturalLog/Objects.lean`, defined with `u_L = ln L` (`Real.log`):

* the Hamiltonians `H_L = (2/ln L)^{2/3} L^{1/6}(2√L − G_L)` (eq:HL) through `cZLn`,
  `gueThermalProductLn`, `plateauF2Ln`, `tcoefLn`, `phaseObsSeqLn`, `plateauObsLn`, `plateauTLn`;
* the staircase `F(u) = F_{⌊e^u⌋}` (`staircaseLn`) and its Mellin transform `mellinLn`
  (`∫_{ln 2}^∞ u^{s-1} F(u) du`, from the first rank `u_2 = ln 2` of eq:MFB(s));
* the Airy targets `m_B(u)`, `⟨|Z_Ai(β + iτu; u)|²⟩` at `e^{S₀} = u = ln L`, unchanged as functions;
* the clock `𝒯(u) = exp(e^{8u})` (`clockLn`, inside `oscFunLn`, `plateauTrajLn`).

Each is **derived** from the `log₂` theorem by `u = (ln 2) u′`
(`NaturalLog/Rescale.lean`, `NaturalLog/Objects.lean`): the `ln` objects at temperature `β` (and
`τ`) are the `log₂` ones at `c^{-2/3} β` (and `c^{1/3} τ`), `c = ln 2`; the Mellin transform picks
up `c^s`, which keeps every pole and multiplies the residue at `s = k` by `c^k`; this is exactly
the change of the `u^{-k}` coefficients of the Airy targets (`airyInputs_airyMomentB_ln`,
`plateauLaurent_ln`), and of the topological-gravity amplitudes (`topGravAmp_smul`).

* §3: `typical_array_mellin_poles_final_ln`, `cgn_topGrav_final_ln`.
* §5: `typical_array_airy_plateau_poles_final_ln`.
* §4.3: `prime_phase_and_zero_mode_final_ln`; §5 (prime phases): `prime_phase_plateau_final_ln`.
* §4.1–4.2: the generic transfer `tridiagonal_ln_of_log2` (`NaturalLog/Tridiagonal.lean`) and its
  application `tridiagonal_mellin_poles_final_JY_ln`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset

noncomputable section

namespace MellinAveraging.NaturalLog

/-! ## Bookkeeping -/

/-- `2 + log₂ L ≤ (ln 2)^{-1} (2 + ln L)`. -/
theorem two_add_logb_le (L : ℕ) : 2 + Real.logb 2 L ≤ lnTwo⁻¹ * (2 + Real.log L) := by
  have hci : 1 ≤ lnTwo⁻¹ := one_le_inv_iff₀.2 ⟨lnTwo_pos, lnTwo_le_one⟩
  rw [logb_two_eq, div_eq_inv_mul, mul_add]
  linarith

theorem two_add_logb_pow_le (L : ℕ) (p : ℕ) :
    (2 + Real.logb 2 L) ^ p ≤ lnTwo⁻¹ ^ p * (2 + Real.log L) ^ p := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith [EdgeBounds.logb_two_nonneg L]) (two_add_logb_le L) p

/-! ## §3: Mellin poles of a typical GUE array -/

/-- **§3 (final, `u_L = ln L`), Mellin poles of the thermal products of a typical GUE array.**
For almost every array, the Mellin transform (from `u_2 = ln 2`) of the staircase
`F(u) = F_{B,⌊e^u⌋}`, `F_{B,L} = ∏_{a∈B} Z_L(β_a)` with `H_L = (2/ln L)^{2/3}L^{1/6}(2√L − G_L)`,
has poles at `s = k ≥ -n` with `-Res = f_{B,k}`, the coefficients of the genus expansion of
`m_B(u)` in `1/u`, to every order.

Hypotheses: as `Final.typical_array_mellin_poles_final`, with `0 < η < 1/6`. -/
theorem typical_array_mellin_poles_final_ln (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge) (hJN : Literature.JohanssonNordenstamGUEMinors)
    (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < 1 / 6) :
    ∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f ∧
      ∃ p : ℕ, ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -p → s.re < -n →
          mellinLn (staircaseLn fun L => (gueThermalProductLn ev β ω L : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  have hβ' : ∀ a, 0 < lnTempScale * β a := fun a => mul_pos lnTempScale_pos (hβ a)
  obtain ⟨f', hf', p, hae⟩ := Final.typical_array_mellin_poles_final hGen hO hJN hW ev hev hpair
    (fun a => lnTempScale * β a) hβ' hφ (mul_pos hη lnTwo_pos) (eta_ln hη6)
  refine ⟨fun k => lnTwo ^ k * f' k, airyInputs_airyMomentB_ln hf', p, ?_⟩
  filter_upwards [hae] with ω hω N
  obtain ⟨G, hG, hM, -⟩ := hω N
  refine shape_ln (fun s => ?_) (by push_cast; exact le_rfl) (fun k _ => rfl) hG hM
  simp_rw [gueThermalProductLn_eq]
  exact mellinLn_staircaseLn _ s

/-- **§3 (final, `u_L = ln L`), eq:Cgn with the topological-gravity amplitudes.** For almost
every GUE array, any Mellin poles `g_B` of the observed `ln`-convention staircase transforms of
`F_B` (`B ⊆ [n]` nonempty) give, for every genus `γ` with `2γ + n - 2 ≤ K` and every `S₀`,
`residueCombination g (2γ+n-2) = e^{(2γ+n-2)S₀} Z_{γ,n}(β; e^{S₀})`, and
`residueCombination g k = 0` at the other `-n ≤ k ≤ K`.

Hypotheses: as `Final.cgn_topGrav_final`, with `0 < η < 1/6`. -/
theorem cgn_topGrav_final_ln (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge) (hWK : Literature.WittenKontsevichAiry)
    (hJN : Literature.JohanssonNordenstamGUEMinors) (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (hn : 0 < n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < 1 / 6) (K : ℕ) :
    ∀ᵐ ω ∂P, ∀ g : Finset (Fin n) → ℤ → ℂ,
      (∀ B : Finset (Fin n), B.Nonempty →
        HasMellinPoles (mellinLn (staircaseLn fun L =>
          (gueThermalProductLn ev (Literature.restrictTemps β B) ω L : ℂ))) B.card (K + n) (g B)) →
      (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≤ K → ∀ S₀ : ℝ,
        residueCombination g (K + n) (2 * γ + n - 2) =
          ((Real.exp ((2 * (γ : ℝ) + n - 2) * S₀) *
            Literature.topGravAmp γ (Real.exp S₀) β : ℝ) : ℂ)) ∧
      (∀ k ∈ Icc (-(n : ℤ)) K, (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≠ k) →
        residueCombination g (K + n) k = 0) := by
  have hβ' : ∀ a, 0 < lnTempScale * β a := fun a => mul_pos lnTempScale_pos (hβ a)
  have hae := Final.cgn_topGrav_final hGen hO hWK hJN hW ev hev hpair hn
    (fun a => lnTempScale * β a) hβ' hφ (mul_pos hη lnTwo_pos) (eta_ln hη6) K
  filter_upwards [hae] with ω hω g hg
  set r : ℂ := ((lnTwo⁻¹ : ℝ) : ℂ) with hr_def
  have hr : r ≠ 0 := by
    rw [hr_def]; exact_mod_cast (inv_pos.2 lnTwo_pos).ne'
  have hg' : ∀ B : Finset (Fin n), B.Nonempty →
      HasMellinPoles (mellinOne (staircase fun L => (gueThermalProduct ev
        (Literature.restrictTemps (fun a => lnTempScale * β a) B) ω L : ℂ))) B.card (K + n)
        (fun j => r ^ j * g B j) := by
    intro B hB
    have h := HasMellinPoles.scale (inv_pos.2 lnTwo_pos) (hg B hB)
      (M' := mellinOne (staircase fun L => (gueThermalProduct ev
        (Literature.restrictTemps (fun a => lnTempScale * β a) B) ω L : ℂ))) (fun s => by
        have e : mellinLn (staircaseLn fun L =>
            (gueThermalProductLn ev (Literature.restrictTemps β B) ω L : ℂ)) s =
            (lnTwo : ℂ) ^ s * mellinOne (staircase fun L => (gueThermalProduct ev
              (Literature.restrictTemps (fun a => lnTempScale * β a) B) ω L : ℂ)) s := by
          simp_rw [gueThermalProductLn_eq]
          exact mellinLn_staircaseLn _ s
        rw [e, ← mul_assoc, inv_cpow_mul_cpow lnTwo_pos, one_mul])
    simpa only [Complex.cpow_intCast] using h
  obtain ⟨h1, h2⟩ := hω (fun B j => r ^ j * g B j) hg'
  refine ⟨fun γ hγ S₀ => ?_, fun k hk hne => ?_⟩
  · have h := h1 γ hγ S₀
    rw [residueCombination_scale g _ _ hr,
      topGravAmp_smul γ hn (Real.exp S₀) hβ lnTempScale_pos, lnTempScale_rpow] at h
    have key : ((lnTwo⁻¹ ^ (2 * (γ : ℝ) + n - 2) : ℝ) : ℂ) = r ^ (2 * (γ : ℤ) + n - 2) := by
      rw [show (2 * (γ : ℝ) + n - 2) = ((2 * (γ : ℤ) + n - 2 : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_intCast, Complex.ofReal_zpow]
    have h' : ((Real.exp ((2 * (γ : ℝ) + n - 2) * S₀) *
        (lnTwo⁻¹ ^ (2 * (γ : ℝ) + n - 2) * Literature.topGravAmp γ (Real.exp S₀) β) : ℝ) : ℂ) =
        r ^ (2 * (γ : ℤ) + n - 2) * ((Real.exp ((2 * (γ : ℝ) + n - 2) * S₀) *
          Literature.topGravAmp γ (Real.exp S₀) β : ℝ) : ℂ) := by
      rw [← key]; push_cast; ring
    rw [h'] at h
    exact mul_left_cancel₀ (zpow_ne_zero _ hr) h
  · have h := h2 k hk hne
    rw [residueCombination_scale g _ _ hr] at h
    exact (mul_eq_zero.1 h).resolve_left (zpow_ne_zero _ hr)

/-! ## §5: the plateau of a typical GUE array -/

/-- **§5 (final, `u_L = ln L`), late-time Mellin residues of one frozen GUE array.** For almost
every array, the Mellin transform (from `u_2 = ln 2`) of the staircase of the form factor
`|Z_L(β + iτu_L)|²`, `u_L = ln L` (`plateauF2Ln`), has poles at `s = k ≥ -1` with
`-Res = plateauLaurent β τ k` (the coefficients of `⟨|Z_Ai(β + iτu; u)|²⟩` in `1/u`), to every
order.

Hypotheses: as `Final.typical_array_airy_plateau_poles_final`, with `0 < η < 1/6`. -/
theorem typical_array_airy_plateau_poles_final_ln (hO : Literature.OlverUniformEdge)
    (hJN : Literature.JohanssonNordenstamGUEMinors) (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw μ h (ev L') (ev L))
    {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < 1 / 6) :
    ∃ P : ℕ, ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -1 →
        mellinLn (staircaseLn fun L => (plateauF2Ln β τ ev ω L : ℂ)) s =
          -∑ k ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) *
            (-∑ j ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ j : ℂ) / (s - j)
              + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(PlateauDefect.plateauLaurent β τ k : ℂ))) := by
  have hβ' : 0 < lnTempScale * β := mul_pos lnTempScale_pos hβ
  have hτ' : 0 < lnTempScale * lnTwo * τ := mul_pos (mul_pos lnTempScale_pos lnTwo_pos) hτ
  obtain ⟨P, hae⟩ := Final.typical_array_airy_plateau_poles_final hO hJN hW ev hev hpair hβ' hτ'
    hφ (mul_pos hη lnTwo_pos) (eta_ln hη6)
  refine ⟨P, ?_⟩
  filter_upwards [hae] with ω hω N
  obtain ⟨G, hG, hM, -⟩ := hω N
  refine shape_ln (fun s => ?_) (by norm_num)
    (fun k hk => plateauLaurent_ln hβ hτ (Finset.mem_Icc.1 hk).1) hG hM
  simp_rw [plateauF2Ln_eq]
  exact mellinLn_staircaseLn _ s

/-! ## §4.3 and §5: the prime-phase construction -/

/-- The partial Mellin integrals of the `ln` convention are `c^s` times those of the `log₂` one:
`∫_{ln 2}^{ln (N+2)} u^{s-1} F(u/c) du = c^s ∫_1^{log₂ (N+2)} v^{s-1} F(v) dv`. -/
theorem partialMellin_ln (F : ℝ → ℂ) (s : ℂ) (N : ℕ) :
    ∫ u in (Real.log 2)..Real.log ((N : ℝ) + 2), (u : ℂ) ^ (s - 1) * F (u / lnTwo) =
      (lnTwo : ℂ) ^ s * ∫ v in (1 : ℝ)..Real.logb 2 ((N : ℝ) + 2), (v : ℂ) ^ (s - 1) * F v := by
  have h := intervalMellin_comp_div lnTwo_pos zero_le_one
    (Real.logb_nonneg one_lt_two (x := (N : ℝ) + 2)
      (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])) F s
  rw [mul_one, ← log_eq_mul_logb] at h
  exact h

open MellinAveraging.QuasiRandom MellinAveraging.PhaseWick MellinAveraging.GUE
  MellinAveraging.ZeroMode Matrix in
/-- **§4.3 (final, `u_L = ln L`), the prime-phase construction and its zero mode.**
1. (eq:MFph-MPiFph) The Mellin transform (from `u_2 = ln 2`) of `F^ph_B - Π₀F^ph_B` along the
   clock `𝒯(u) = exp(e^{8u})`, with `F^ph_B` built from `t_a(L) = β_a (2/ln L)^{2/3} L^{1/6}`,
   exists for every `s` (as the limit of the partial integrals) and is entire.
2. The zero mode is the GUE thermal moment up to `O((ln L)^K L^{-5/3})`.

Hypotheses: as `Final.prime_phase_and_zero_mode_final`. -/
theorem prime_phase_and_zero_mode_final_ln {K : ℕ} (β : Fin K → ℝ) (hβ : ∀ c, 0 < β c)
    (hW : Literature.WeylGUEEigenvalueDensity) :
    (∃ M : ℂ → ℂ, Differentiable ℂ M ∧
      ∀ s : ℂ, Tendsto (fun N : ℕ => ∫ u in (Real.log 2)..Real.log ((N : ℝ) + 2),
          (u : ℂ) ^ (s - 1) * oscFunLn (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
            (phaseObsSeqLn fun c => (β c : ℂ)) phasePrime u) atTop (𝓝 (M s))) ∧
    ∃ (L0 : ℕ) (C' : ℝ), ∀ L : ℕ, L0 ≤ L →
      ‖phaseThermal L (L ^ 3) (fun c => tcoefLn (β c) L) (2 * Real.sqrt L) -
        ∫ G, ∏ c, trace (NormedSpace.exp ((tcoefLn (β c) L : ℂ) •
          (G - ((2 * Real.sqrt L : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂gue L‖ ≤
        C' * Real.log L ^ (K : ℝ) * (L : ℝ) ^ (-(5 / 3 : ℝ)) := by
  have hβ' : ∀ c, 0 < lnTempScale * β c := fun c => mul_pos lnTempScale_pos (hβ c)
  obtain ⟨⟨hdiff, hlim⟩, L0, C', hC'⟩ :=
    Final.prime_phase_and_zero_mode_final (fun c => lnTempScale * β c) hβ' hW
  have hseq : (phaseObsSeqLn fun c => (β c : ℂ)) =
      phaseObsSeq fun c => ((lnTempScale * β c : ℝ) : ℂ) := by
    rw [phaseObsSeqLn_eq]
    congr 1
    funext c
    push_cast
    ring
  refine ⟨⟨fun s => (lnTwo : ℂ) ^ s * QuasiRandom.oscMellin
      (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
      (phaseObsSeq fun c => ((lnTempScale * β c : ℝ) : ℂ)) phasePrime s,
    (differentiable_cpow_base lnTwo_pos).mul hdiff, fun s => ?_⟩,
    L0, C' * lnTwo⁻¹ ^ (K : ℝ), fun L hL => ?_⟩
  · refine ((hlim s).const_mul ((lnTwo : ℂ) ^ s)).congr fun N => ?_
    rw [← partialMellin_ln]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hseq, oscFunLn_eq]
  · have h := hC' L hL
    simp_rw [← tcoefLn_eq] at h
    refine h.trans (le_of_eq ?_)
    rw [logb_two_eq, Real.div_rpow (Real.log_natCast_nonneg L) lnTwo_pos.le,
      Real.inv_rpow lnTwo_pos.le]
    ring

open MellinAveraging.PlateauLindeberg in
/-- **§5 for the prime-phase construction (final, `u_L = ln L`): plateau temperature
`β ± iτu_L`.** `plateauObsLn β τ L θ = |Tr e^{t_L(D(θ) - 2√L)}|²` with
`t_L = (β + iτ ln L)(2/ln L)^{2/3} L^{1/6}` (`plateauTLn`), and `plateauTrajLn` its value along the
clock `𝒯(u) = exp(e^{8u})`.
1. **Lindeberg replacement**: `|Π₀F^ph_τ(L) - E_GUE|Z_L(β + iτu_L)|²| ≤ C (2 + ln L)⁶ L^{-1/3}`.
2. The zero mode is the Airy form factor at `u = ln L`:
   `|Π₀F^ph_τ(L) - ⟨|Z_Ai(β + iτ ln L; ln L)|²⟩| ≤ A (2 + ln L)^p L^{-1/3}` for `L ≥ 1`.
3. **Plateau residues**: the Mellin transform (from `u_2 = ln 2`) of the prime-phase form factor
   along the clock has poles at `s = k ≥ -1` with `-Res = plateauLaurent β τ k`, to every order.

Hypotheses: as `Final.prime_phase_plateau_final`. -/
theorem prime_phase_plateau_final_ln (hO : Literature.OlverUniformEdge)
    (hW : Literature.WeylGUEEigenvalueDensity) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    (∃ (L0 : ℕ) (C : ℝ), ∀ L : ℕ, L0 ≤ L →
      ‖∫ θ, plateauObsLn β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
          ∫ G, sff (plateauTLn β τ L) (2 * Real.sqrt L) G ∂GUE.gue L‖ ≤
        C * (2 + Real.log L) ^ 6 * (L : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    (∃ (A : ℝ) (p : ℕ), ∀ L : ℕ, 1 ≤ L →
      ‖∫ θ, plateauObsLn β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
          (Airy.airySFF β (τ * Real.log L) (Real.log L) : ℂ)‖ ≤
        A * (2 + Real.log L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    ∀ N : ℕ, ∃ G : ℂ → ℂ, ∃ σ : ℝ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < σ → Tendsto (fun m : ℕ => ∫ u in (Real.log 2)..Real.log ((m : ℝ) + 2),
          (u : ℂ) ^ (s - 1) * plateauTrajLn β τ u) atTop
        (𝓝 (-∑ k ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ k : ℂ) / (s - k) +
          G s))) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc (-1 : ℤ) N,
            (PlateauDefect.plateauLaurent β τ j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(PlateauDefect.plateauLaurent β τ k : ℂ))) := by
  have hβ' : 0 < lnTempScale * β := mul_pos lnTempScale_pos hβ
  have hτ' : 0 < lnTempScale * lnTwo * τ := mul_pos (mul_pos lnTempScale_pos lnTwo_pos) hτ
  obtain ⟨⟨L0, C, hC⟩, ⟨A, p, hA⟩, hpoles⟩ := Final.prime_phase_plateau_final hO hW hβ' hτ'
  refine ⟨⟨L0, |C| * lnTwo⁻¹ ^ 6, fun L hL => ?_⟩, ⟨|A| * lnTwo⁻¹ ^ p, p, fun L hL => ?_⟩,
    fun N => ?_⟩
  · rw [plateauObsLn_eq]
    simp_rw [plateauTLn_eq]
    have hLp : 0 ≤ (L : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg L) _
    calc _ ≤ C * (2 + Real.logb 2 L) ^ 6 * (L : ℝ) ^ (-(1 / 3 : ℝ)) := hC L hL
      _ ≤ |C| * (lnTwo⁻¹ ^ 6 * (2 + Real.log L) ^ 6) * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hLp
          exact (mul_le_mul_of_nonneg_right (le_abs_self C)
            (pow_nonneg (by linarith [EdgeBounds.logb_two_nonneg L]) 6)).trans
            (mul_le_mul_of_nonneg_left (two_add_logb_pow_le L 6) (abs_nonneg C))
      _ = |C| * lnTwo⁻¹ ^ 6 * (2 + Real.log L) ^ 6 * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
  · rw [plateauObsLn_eq]
    have hsff : Airy.airySFF (lnTempScale * β) (lnTempScale * lnTwo * τ * Real.logb 2 L)
        (Real.logb 2 L) = Airy.airySFF β (τ * Real.log L) (Real.log L) := by
      have e1 : Real.logb 2 L = Real.log L / lnTwo := logb_two_eq _
      have e2 : lnTempScale * lnTwo * τ * (Real.log L / lnTwo) =
          lnTempScale * (τ * Real.log L) := by
        field_simp
      rw [e1, e2, airySFF_ln β _ (Real.log_natCast_nonneg L)]
    have hL0 : 0 ≤ (L : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg L) _
    have h := hA L hL
    rw [hsff] at h
    calc _ ≤ A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ)) := h
      _ ≤ |A| * (lnTwo⁻¹ ^ p * (2 + Real.log L) ^ p) * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hL0
          exact (mul_le_mul_of_nonneg_right (le_abs_self A)
            (pow_nonneg (by linarith [EdgeBounds.logb_two_nonneg L]) p)).trans
            (mul_le_mul_of_nonneg_left (two_add_logb_pow_le L p) (abs_nonneg A))
      _ = |A| * lnTwo⁻¹ ^ p * (2 + Real.log L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
  · obtain ⟨G, σ, hG, hlim, -⟩ := hpoles N
    set S := Finset.Icc (-1 : ℤ) N with hS
    have hSN : ∀ k ∈ S, k ≤ (N : ℤ) := fun k hk => (Finset.mem_Icc.1 hk).2
    have hG' := differentiableOn_scaleCorr lnTwo_pos S
      (fun k => (PlateauDefect.plateauLaurent (lnTempScale * β) (lnTempScale * lnTwo * τ) k : ℂ))
      hG
    refine ⟨_, min σ (-1), hG', fun s hs => ?_,
      fun k hk => tendsto_residue_of_differentiableOn hSN hG' hk⟩
    have hs1 : s.re < σ := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : s.re < -1 := lt_of_lt_of_le hs (min_le_right _ _)
    have hne : ∀ k ∈ S, s ≠ k := by
      intro k hk hsk
      have := (Finset.mem_Icc.1 hk).1
      rw [hsk, Complex.intCast_re] at hs2
      have : (-1 : ℝ) ≤ k := by exact_mod_cast this
      linarith
    have hlim' := (hlim s hs1).const_mul ((lnTwo : ℂ) ^ s)
    rw [scale_poles_eq lnTwo S _ G hne] at hlim'
    have hcoef : ∑ k ∈ S, (lnTwo : ℂ) ^ (k : ℂ) *
        (PlateauDefect.plateauLaurent (lnTempScale * β) (lnTempScale * lnTwo * τ) k : ℂ) /
          (s - k) = ∑ k ∈ S, (PlateauDefect.plateauLaurent β τ k : ℂ) / (s - k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [plateauLaurent_ln hβ hτ (Finset.mem_Icc.1 hk).1, Complex.ofReal_mul,
        ofReal_zpow_eq_cpow]
    rw [hcoef] at hlim'
    refine hlim'.congr fun m => ?_
    rw [← partialMellin_ln]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [plateauTrajLn_eq]

end MellinAveraging.NaturalLog

#print axioms MellinAveraging.NaturalLog.typical_array_mellin_poles_final_ln
#print axioms MellinAveraging.NaturalLog.cgn_topGrav_final_ln
#print axioms MellinAveraging.NaturalLog.typical_array_airy_plateau_poles_final_ln
#print axioms MellinAveraging.NaturalLog.prime_phase_and_zero_mode_final_ln
#print axioms MellinAveraging.NaturalLog.prime_phase_plateau_final_ln
#print axioms MellinAveraging.NaturalLog.tridiagonal_ln_of_log2
#print axioms MellinAveraging.NaturalLog.tridiagonal_ln_of_log2_airy
#print axioms MellinAveraging.NaturalLog.tridiagonal_mellin_poles_final_JY_ln

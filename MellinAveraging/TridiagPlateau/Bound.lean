import Mathlib
import MellinAveraging.TridiagPlateau.Plateau

/-!
# I1′ along `β + iT_L` for `T_L² ≤ Θ u_L^{1/3}`

The complex-temperature analogue of the field `bound` of `TridiagDE.DECornerInputs` for the
two-boundary product `𝔷_L(v) = Tr e^{-t(H₀+vN)} Tr e^{-t̄(H₀+vN)}`, `t = (β + iT)(2/u)^{2/3}`:

**`cornerDE_bound_complex`**: for `β > 0`, `Θ ≥ 0` there are `K`, `L₀` such that for all
`L ≥ L₀`, all real `T` with `T² ≤ Θ u^{1/3}` (`u = log₂ L`) and all complex `|v| ≤ 2`,

    |𝔷_L(v)| ≤ K (1 + u)^5.

So the bound of §4.2 on the thermal traces at complex noise strength, and with it the truncation
`A 2^{-m}`, holds uniformly for times up to `√Θ u^{1/6}`, in particular at every fixed complex
temperature. (`Plateau.preplateau_truncation` keeps the truncation, with a weaker rate, up to
`T ~ √β u^{1/3}`; at `T = τu` the exponent is `~ τ²u^{5/3}`, `Plateau.plateau_exponent_ge`.)

`PlateauScaleBound C β τ` is the same statement at `T = τ u_L`: the estimate §5 would need. It is
not proved and is expected to fail for `τ ≠ 0` (`notes/tridiag_plateau/PROOF.md` §3);
`plateauScaleBound_zero` is the case `τ = 0`.
-/

open Matrix NormedSpace Finset Filter

noncomputable section

namespace MellinAveraging.TridiagPlateau

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerInputs
  MellinAveraging.SAO MellinAveraging.TridiagDE MellinAveraging.BondNoise
  MellinAveraging.ThermalMoments

/-- `log₂ L ≤ L^{1/6}` for `L ≥ 2^{512}`. -/
lemma logb_le_rpow_sixth {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    Real.logb 2 L ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9; linarith
  have hℓ : 512 * Real.log 2 ≤ Real.log L := by
    have := Real.log_le_log (by positivity) hL
    rwa [Real.log_pow] at this
  set ℓ := Real.log L with hℓdef
  have hℓ0 : 0 < ℓ := by nlinarith
  have hexp := Real.quadratic_le_exp_of_nonneg (x := ℓ * (1 / 6)) (by positivity)
  rw [Real.rpow_def_of_pos hL0, Real.logb, div_le_iff₀ (by linarith)]
  have h1 : ℓ ≤ (ℓ * (1 / 6)) ^ 2 / 2 * Real.log 2 := by nlinarith
  have h2 : (ℓ * (1 / 6)) ^ 2 / 2 * Real.log 2 ≤ Real.exp (ℓ * (1 / 6)) * Real.log 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    nlinarith
  linarith

/-- The ratio `κ = |b|/β` for `b = β + iT`, `T² ≤ Θ u^{1/3}`: `κ ≥ 1`,
`κ² β² ≤ β² + Θ u^{1/3}` and `κ ≤ L^{1/6}` once `((β² + Θ)/β²)^6 ≤ L`. -/
lemma kappa_bounds {β : ℝ} (hβ : 0 < β) {Θ : ℝ} (hΘ : 0 ≤ Θ) {L : ℕ}
    (hL : (2 : ℝ) ^ 512 ≤ L) (hq : ((β ^ 2 + Θ) / β ^ 2) ^ 6 ≤ (L : ℝ)) {T : ℝ}
    (hT : T ^ 2 ≤ Θ * Real.logb 2 L ^ ((1 : ℝ) / 3)) :
    1 ≤ ‖(β : ℂ) + (T : ℂ) * Complex.I‖ / β ∧
      (‖(β : ℂ) + (T : ℂ) * Complex.I‖ / β) ^ 2 * β ^ 2 ≤
        β ^ 2 + Θ * Real.logb 2 L ^ ((1 : ℝ) / 3) ∧
      ‖(β : ℂ) + (T : ℂ) * Complex.I‖ / β ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by
  have hu := logb_ge_512 hL
  have hc1 : 1 ≤ Real.logb 2 L ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hcu : Real.logb 2 L ^ ((1 : ℝ) / 3) ≤ Real.logb 2 L := by
    have := Real.rpow_le_rpow_of_exponent_le (x := Real.logb 2 L) (by linarith)
      (by norm_num : (1 : ℝ) / 3 ≤ 1)
    rwa [Real.rpow_one] at this
  have hℓ0 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (Nat.cast_nonneg L) _
  have huℓ := logb_le_rpow_sixth hL
  have hq1 : 1 ≤ (β ^ 2 + Θ) / β ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hqℓ : (β ^ 2 + Θ) / β ^ 2 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by
    have h6 : ((L : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = (L : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg L)]
      norm_num
    have : ((β ^ 2 + Θ) / β ^ 2) ^ 6 ≤ ((L : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 := by rw [h6]; exact hq
    exact le_of_pow_le_pow_left₀ (by norm_num) hℓ0 this
  have hbsq : ‖(β : ℂ) + (T : ℂ) * Complex.I‖ ^ 2 = β ^ 2 + T ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hbβ : β ≤ ‖(β : ℂ) + (T : ℂ) * Complex.I‖ := by
    have := Complex.re_le_norm ((β : ℂ) + (T : ℂ) * Complex.I)
    simpa using this
  have h2 : (‖(β : ℂ) + (T : ℂ) * Complex.I‖ / β) ^ 2 * β ^ 2 ≤
      β ^ 2 + Θ * Real.logb 2 L ^ ((1 : ℝ) / 3) := by
    rw [div_pow, div_mul_cancel₀ _ (by positivity), hbsq]
    linarith
  have h1 : 1 ≤ ‖(β : ℂ) + (T : ℂ) * Complex.I‖ / β := by
    rw [le_div_iff₀ hβ]; linarith
  refine ⟨h1, h2, le_of_sq_le_sq ?_ hℓ0⟩
  have hβ2 : (0 : ℝ) < β ^ 2 := by positivity
  have h3 : (‖(β : ℂ) + (T : ℂ) * Complex.I‖ / β) ^ 2 ≤
      (β ^ 2 + Θ) / β ^ 2 * Real.logb 2 L ^ ((1 : ℝ) / 3) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ2]
    refine h2.trans ?_
    nlinarith [sq_nonneg β]
  calc (‖(β : ℂ) + (T : ℂ) * Complex.I‖ / β) ^ 2
      ≤ (β ^ 2 + Θ) / β ^ 2 * Real.logb 2 L ^ ((1 : ℝ) / 3) := h3
    _ ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * (L : ℝ) ^ ((1 : ℝ) / 6) :=
        mul_le_mul hqℓ (hcu.trans huℓ) (by linarith) hℓ0
    _ = ((L : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := (sq _).symm

/-- The exponent stays bounded: if `κ ≥ 1` and `κ² β² ≤ β² + Θ u^{1/3}`, then
`τ_L(β) · bondK(κ √2 Bmax) ≤ (β² + Θ) c₁(C)/(4β)`. -/
lemma exponent_le {C : ℝ} (hC : -1 ≤ C) {β : ℝ} (hβ : 0 < β) {Θ : ℝ} {L : ℕ}
    (hL : (2 : ℝ) ^ 512 ≤ L) {κ : ℝ} (hκ1 : 1 ≤ κ)
    (hκ : κ ^ 2 * β ^ 2 ≤ β ^ 2 + Θ * Real.logb 2 L ^ ((1 : ℝ) / 3)) :
    EdgeBounds.paperTau β L * bondK (κ * (√2 * Bmax C L)) ≤
      (β ^ 2 + Θ) * plateauKappa C / (4 * β) := by
  have hu := logb_ge_512 hL
  have hc1 : 1 ≤ Real.logb 2 L ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hp := plateauKappa_pos hC
  refine (re_mul_bondK_le hC hL hκ1 hβ.le).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : β ^ 2 + Θ * Real.logb 2 L ^ ((1 : ℝ) / 3) ≤
      (β ^ 2 + Θ) * Real.logb 2 L ^ ((1 : ℝ) / 3) := by nlinarith [sq_nonneg β]
  have h4 := mul_le_mul_of_nonneg_left (hκ.trans h2)
    (by positivity : (0 : ℝ) ≤ 4 * plateauKappa C)
  calc κ ^ 2 * β * plateauKappa C * (4 * β) = 4 * plateauKappa C * (κ ^ 2 * β ^ 2) := by ring
    _ ≤ 4 * plateauKappa C * ((β ^ 2 + Θ) * Real.logb 2 L ^ ((1 : ℝ) / 3)) := h4
    _ = (β ^ 2 + Θ) * plateauKappa C * (4 * Real.logb 2 L ^ ((1 : ℝ) / 3)) := by ring

/-- The free trace at `τ_L(β)/4` is polynomially bounded. -/
lemma freeTrace_quarter_le {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 2 ≤ L)
    (hcond : 4 * (freeE (β / 2) L + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3)) :
    trace (exp ((-(EdgeBounds.paperTau β L / 4)) • paperEdgeOp L)) ≤
      6 * ((1 + 2 / (β / 2)) * √(1 + 2 / (β / 2))) * (1 + Real.logb 2 L) ^ ((5 : ℝ) / 2) := by
  have hb2 : 0 < β / 2 := by linarith
  have e : EdgeBounds.paperTau β L / 4 = EdgeBounds.paperTau (β / 2) L / 2 := by
    unfold EdgeBounds.paperTau; ring
  rw [e]
  exact (free_trace_paperTau hb2 hL hcond).trans (freeE_poly hb2 (by omega))

/-- The bound at one rank. -/
lemma cornerDE_bound_complex_aux {C : ℝ} (hC : -1 ≤ C) {β : ℝ} (hβ : 0 < β) {Θ : ℝ}
    (hΘ : 0 ≤ Θ) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L)
    (hcond : 4 * (freeE (β / 2) L + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3))
    (hq : ((β ^ 2 + Θ) / β ^ 2) ^ 6 ≤ (L : ℝ)) {T : ℝ}
    (hT : T ^ 2 ≤ Θ * Real.logb 2 L ^ ((1 : ℝ) / 3)) {v : ℂ} (hv : ‖v‖ ≤ 2) :
    ‖plateauZ (paperEdgeOp L) (noiseMatDE C L)
        (paperTauC ((β : ℂ) + (T : ℂ) * Complex.I) (Real.logb 2 L)) v‖ ≤
      (Real.exp ((β ^ 2 + Θ) * plateauKappa C / (4 * β)) *
        (6 * ((1 + 2 / (β / 2)) * √(1 + 2 / (β / 2))))) ^ 2 *
          (1 + Real.logb 2 L) ^ (5 : ℕ) := by
  have h64 := two_pow_512_le_64 hL
  have hu := logb_ge_512 hL
  obtain ⟨hκ1, hκsq, hκℓ⟩ := kappa_bounds hβ hΘ hL hq hT
  set b : ℂ := (β : ℂ) + (T : ℂ) * Complex.I with hb
  have hbre : b.re = β := by simp [hb]
  set κ : ℝ := ‖b‖ / β with hκ
  have hκ0 : 0 < κ := by linarith
  set t := paperTauC b (Real.logb 2 L) with ht
  have htre : t.re = EdgeBounds.paperTau β L := by
    rw [ht, re_paperTauC_eq, hbre]
  have ht0 : 0 < t.re := by rw [htre]; exact paperTau_pos' hβ hL
  have hz : ‖t‖ * ‖v‖ ≤ 2 * κ * t.re := by
    have hk := kappaU_nonneg L
    rw [htre, ht, norm_paperTauC, hκ]
    unfold EdgeBounds.paperTau
    have e : 2 * (‖b‖ / β) * (β * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ)) =
        ‖b‖ * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * 2 := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hv (mul_nonneg (norm_nonneg _) hk)
  refine (norm_plateauZ_cornerDE_le hC hL ht0 v hκ0 hκℓ hz).trans ?_
  have hEle := exponent_le hC hβ hL hκ1 hκsq
  have htr := freeTrace_quarter_le hβ (by omega : 2 ≤ L) hcond
  have htr0 : 0 < trace (exp ((-(EdgeBounds.paperTau β L / 4)) • paperEdgeOp L)) :=
    trace_exp_paper_pos L (by omega) _
  have h1u : 0 ≤ 1 + Real.logb 2 L := by linarith
  have hTB : traceBoundC C L κ t.re ≤
      Real.exp ((β ^ 2 + Θ) * plateauKappa C / (4 * β)) *
        (6 * ((1 + 2 / (β / 2)) * √(1 + 2 / (β / 2)))) *
          (1 + Real.logb 2 L) ^ ((5 : ℝ) / 2) := by
    unfold traceBoundC
    rw [htre, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr hEle) htr htr0.le (Real.exp_pos _).le
  have hTB0 : 0 ≤ traceBoundC C L κ t.re := traceBoundC_nonneg C (by omega) κ _
  refine (pow_le_pow_left₀ hTB0 hTB 2).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast ((1 + Real.logb 2 L) ^ ((5 : ℝ) / 2)) 2,
    ← Real.rpow_mul h1u, ← Real.rpow_natCast (1 + Real.logb 2 L) 5]
  norm_num

/-- **I1′ at complex temperature, uniformly for `T² ≤ Θ u^{1/3}`.** For `β > 0`, `Θ ≥ 0` there
are `K`, `L₀` such that for all `L ≥ L₀`, all real `T` with `T² ≤ Θ (log₂ L)^{1/3}` and all
complex `|v| ≤ 2`: `|Tr e^{-t(H₀+vN)} Tr e^{-t̄(H₀+vN)}| ≤ K (1 + log₂ L)^5`,
`t = (β + iT)(2/log₂ L)^{2/3}`. -/
theorem cornerDE_bound_complex {C : ℝ} (hC : -1 ≤ C) {β : ℝ} (hβ : 0 < β) {Θ : ℝ}
    (hΘ : 0 ≤ Θ) :
    ∃ K : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ T : ℝ,
      T ^ 2 ≤ Θ * Real.logb 2 L ^ ((1 : ℝ) / 3) → ∀ v : ℂ, ‖v‖ ≤ 2 →
        ‖plateauZ (paperEdgeOp L) (noiseMatDE C L)
            (paperTauC ((β : ℂ) + (T : ℂ) * Complex.I) (Real.logb 2 L)) v‖ ≤
          K * (1 + Real.logb 2 L) ^ (5 : ℕ) := by
  have hev : ∀ᶠ L : ℕ in atTop, 4 * (freeE (β / 2) L + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3) :=
    eventually_free_trace_cond (by linarith)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hev
  obtain ⟨L₂, hL₂⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ 512) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨L₃, hL₃⟩ := exists_nat_ge (((β ^ 2 + Θ) / β ^ 2) ^ 6)
  refine ⟨_, max (max L₁ (2 ^ L₂)) L₃, fun L hL T hT v hv =>
    cornerDE_bound_complex_aux hC hβ hΘ ?_ (hL₁ L ?_) ?_ hT hv⟩
  · have h1 : (2 : ℝ) ^ 512 ≤ 2 ^ L₂ := hL₂.le
    have h2 : ((2 ^ L₂ : ℕ) : ℝ) ≤ L := by
      exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hL)
    push_cast at h2
    exact h1.trans h2
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  · exact hL₃.trans (by exact_mod_cast (le_max_right _ _).trans hL)

/-- **The estimate that §5 would need, in its literal form** (the field `bound` of
`TridiagDE.DECornerInputs` at the plateau temperature `β + iτu_L`): the two-boundary product
stays below a power of `u = log₂ L` for complex noise strength `|v| ≤ 2`.

This is *not* proved, and `notes/tridiag_plateau/PROOF.md` §3 explains why it is expected to
fail for every `τ ≠ 0`: the same statement with `β + iτu_L` replaced by `β + iT`,
`T² ≤ Θ u^{1/3}`, is `cornerDE_bound_complex`; at `T = τu` the bound of this module is
`exp(c τ² u^{5/3})` (`plateau_exponent_ge`), and already for two levels the left side is at least
`2cosh(4 Im t · a) - 2` (`norm_plateauZ_twoLevel_I`), `Im t = 2^{2/3} τ u^{1/3}`. -/
def PlateauScaleBound (C β τ : ℝ) : Prop :=
  ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ v : ℂ, ‖v‖ ≤ 2 →
    ‖plateauZ (paperEdgeOp L) (noiseMatDE C L)
        (paperTauC (plateauTemp β τ L) (Real.logb 2 L)) v‖ ≤ K * (1 + Real.logb 2 L) ^ A

/-- At `τ = 0` the plateau-scale bound is the real-temperature bound and holds. -/
theorem plateauScaleBound_zero {C : ℝ} (hC : -1 ≤ C) {β : ℝ} (hβ : 0 < β) :
    PlateauScaleBound C β 0 := by
  obtain ⟨K, L₀, h⟩ := cornerDE_bound_complex hC hβ (le_refl (0 : ℝ))
  refine ⟨K, 5, L₀, fun L hL v hv => ?_⟩
  have := h L hL 0 (by simp) v hv
  have e : plateauTemp β 0 L = (β : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
    simp [plateauTemp]
  rw [e, Real.rpow_ofNat]
  exact this

end MellinAveraging.TridiagPlateau

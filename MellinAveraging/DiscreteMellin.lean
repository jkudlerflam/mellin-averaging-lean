import MellinAveraging.Final
import MellinAveraging.DiscreteMellin.Riemann
import MellinAveraging.DiscreteMellin.Window

/-!
# The §3 headline results with the paper's discrete Mellin transform and window average

The current paper defines the Mellin transform of a rank sequence as the Riemann sum eq:MFB(s),
`M_{F_B}(s) = ∑_{L > 1} (u_{L+1} - u_L) u_L^{s-1} F_{B,L}` (`DiscreteMellin.riemannMellin`), and
its window average as the weighted sum eq:Fbar,
`F̄_{B,η}(u) = ∑_L c_L(u) F_{B,L}`, `c_L = ((u_{L+1} - u_L)/w_η(u)) φ((u_L - u)/w_η(u))`
(`DiscreteMellin.discreteAvg`). The headline theorems of `Final.lean` are stated for the staircase
Mellin integral `mellinOne (staircase F)` and the continuous window average
`RankAverage.smoothAvg`. Here they are restated for the paper's objects, in the rank convention of
`Final.lean` (`u_L = log₂ L`, `DiscreteMellin.log2Knots`; `0 < η < (log 2)/6`).

The two inputs are proved in `DiscreteMellin/Riemann.lean` and `DiscreteMellin/Window.lean`:
* `riemannMellin_sub_mellinOne_staircase`: for `|F_L| ≤ K (1 + u_L)^A`, eq:MFB(s) minus the
  staircase transform extends to an entire function, so both have the same poles and residues
  (`riemann_poles_of_staircase_poles`, `hasMellinPoles_riemannMellin_iff`);
* `abs_discreteAvg_sub_smoothAvg_le`: `|eq:Fbar - smoothAvg| ≤ K' (2 + u)^A e^{-(log 2 - η) u}`.

## Main results

* `typical_array_mellin_poles_final_riemann` (§3, `typical_array_mellin_poles_final` for
  eq:MFB(s)): for almost every GUE array, eq:MFB(s) of `F_{B,L}` has poles at `s = k ≥ -n` with
  `-Res = f_{B,k}`, the Airy genus coefficients, to every order.
* `typical_array_discrete_selfavg_final` (eq:Fbar=m): for almost every array,
  `F̄_{B,η}(u) = m_B(u) + O(e^{-cu})` with the discrete average eq:Fbar.
* `cgn_topGrav_final_riemann` (eq:Cgn with the residues of eq:MFB(s)): the Mellin-residue
  combination of the observed eq:MFB(s) transforms equals `e^{(2g+n-2)S₀} Z_{g,n}(β)`.

Hypotheses: exactly those of the corresponding theorems of `Final.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset

noncomputable section

namespace MellinAveraging.DiscreteMellin

/-! ### Poles and residues transfer between the two transforms -/

/-- A growth bound `|F_L| ≤ K (1 + log₂ L)^p` (`L ≥ 1`, as in `gueThermalProduct_growth`) in the
form used by `riemannMellin_sub_mellinOne_staircase`. -/
theorem norm_ofReal_le_of_growth {F : ℕ → ℝ} {K : ℝ} {p : ℕ}
    (h : ∀ L : ℕ, 1 ≤ L → |F L| ≤ K * (1 + Real.logb 2 L) ^ p) :
    ∀ L : ℕ, 2 ≤ L → ‖((F L : ℝ) : ℂ)‖ ≤ K * (1 + Real.logb 2 L) ^ (p : ℝ) := fun L hL => by
  rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_natCast]
  exact h L (by omega)

/-- **Poles of the staircase transform are poles of eq:MFB(s)**, with the same coefficients: if
`mellinOne (staircase F) = -∑_{k∈S} f_k/(s-k) + G` on `Re s < σ` with `G` holomorphic on
`Re s < N + 1`, then `riemannMellin log2Knots F = -∑_{k∈S} f_k/(s-k) + G'` on
`Re s < min(σ, -A)` with `G' = G + mellinCorrection log2Knots F` holomorphic on the same half plane. -/
theorem riemann_poles_of_staircase_poles {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + Real.logb 2 L) ^ A) {S : Finset ℤ} {f : ℤ → ℂ}
    {U : Set ℂ} {G : ℂ → ℂ} {σ : ℝ} (hG : DifferentiableOn ℂ G U)
    (hM : ∀ s : ℂ, s.re < σ → mellinOne (staircase F) s = -∑ k ∈ S, f k / (s - k) + G s) :
    DifferentiableOn ℂ (G + mellinCorrection log2Knots F) U ∧
      ∀ s : ℂ, s.re < σ → s.re < -A →
        riemannMellin log2Knots F s =
          -∑ k ∈ S, f k / (s - k) + (G + mellinCorrection log2Knots F) s := by
  obtain ⟨hE, hdiff⟩ := riemannMellin_sub_mellinOne_staircase hA hF
  refine ⟨hG.add hE.differentiableOn, fun s hsσ hsA => ?_⟩
  rw [Pi.add_apply]
  linear_combination hdiff s hsA + hM s hsσ

/-- **The Mellin poles of eq:MFB(s) and of the staircase transform coincide**: for a sequence of
polynomial growth, `HasMellinPoles` (poles at `-n ≤ k ≤ N` with coefficients `g_k`, remainder
holomorphic on `Re s < N + 1`) holds for one transform iff it holds for the other. -/
theorem hasMellinPoles_riemannMellin_iff {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + Real.logb 2 L) ^ A) {n N : ℕ} {g : ℤ → ℂ} :
    HasMellinPoles (riemannMellin log2Knots F) n N g ↔
      HasMellinPoles (mellinOne (staircase F)) n N g := by
  obtain ⟨hE, hdiff⟩ := riemannMellin_sub_mellinOne_staircase hA hF
  constructor
  · rintro ⟨G, σ, hG, hR⟩
    refine ⟨G - mellinCorrection log2Knots F, min σ (-A), hG.sub hE.differentiableOn,
      fun s hs => ?_⟩
    have h1 : s.re < σ := lt_of_lt_of_le hs (min_le_left _ _)
    have h2 : s.re < -A := lt_of_lt_of_le hs (min_le_right _ _)
    rw [Pi.sub_apply]
    linear_combination hR s h1 - hdiff s h2
  · rintro ⟨G, σ, hG, hM⟩
    refine ⟨G + mellinCorrection log2Knots F, min σ (-A), hG.add hE.differentiableOn,
      fun s hs => ?_⟩
    have h1 : s.re < σ := lt_of_lt_of_le hs (min_le_left _ _)
    have h2 : s.re < -A := lt_of_lt_of_le hs (min_le_right _ _)
    rw [Pi.add_apply]
    linear_combination hdiff s h2 + hM s h1

/-! ### Growth of the GUE products from the Weyl density -/

/-- eq:ZdZbound for the original array under the cited Weyl density and the array model
(`gueThermalProduct_growth` on the symmetrized array, `Symmetrize`). -/
theorem gueThermalProduct_growth_weyl (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ p : ℕ, ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L →
      |gueThermalProduct ev β ω L| ≤ K * (1 + Real.logb 2 L) ^ p := by
  obtain ⟨p, hp⟩ := gueThermalProduct_growth (Symmetrize.symEv ev)
    (Symmetrize.measurable_symEv hev) (Symmetrize.map_symEv_eq_gueEigLaw hW hev hpair) β hβ
  refine ⟨p, Symmetrize.ae_of_ae_ext ?_⟩
  simpa only [Symmetrize.gueThermalProduct_symEv] using hp

/-! ### §3 with eq:MFB(s) -/

/-- **§3, Mellin poles of the thermal products of a typical GUE array, with the paper's
Riemann-sum transform eq:MFB(s)** (`typical_array_mellin_poles_final` with
`riemannMellin log2Knots` in place of `mellinOne ∘ staircase`). For almost every array, eq:MFB(s)
of `F_{B,L} = ∏_{a∈B} Z_L(β_a)` has poles at `s = k ≥ -n` with `-Res = f_{B,k}`, the
coefficients of the Airy genus expansion, to every order.

Hypotheses: those of `Final.typical_array_mellin_poles_final` — published: `hGen` (Airy genus
expansion), `hO` (Olver), `hJN` (Johansson–Nordenstam), `hW` (Weyl); modelling: `hpair`
(`CornerPairLaw`); data `ev`, `hev`; parameters `β`, `hβ`, `hφ`, `hη`, `hη6`. -/
theorem typical_array_mellin_poles_final_riemann (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge) (hJN : Literature.JohanssonNordenstamGUEMinors)
    (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) :
    ∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f ∧
      ∃ p : ℕ, ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -p → s.re < -n →
          riemannMellin log2Knots (fun L => (gueThermalProduct ev β ω L : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  obtain ⟨f, hf, p₁, hae⟩ := Final.typical_array_mellin_poles_final hGen hO hJN hW ev hev hpair β
    hβ hφ hη hη6
  obtain ⟨p₂, hgr⟩ := gueThermalProduct_growth_weyl hW ev hev hpair β hβ
  refine ⟨f, hf, max p₁ p₂, ?_⟩
  filter_upwards [hae, hgr] with ω hω hgω
  obtain ⟨K, hK⟩ := hgω
  have hF := norm_ofReal_le_of_growth hK
  intro N
  obtain ⟨G, hG, hM, -⟩ := hω N
  have hp₁ : (p₁ : ℝ) ≤ (max p₁ p₂ : ℕ) := Nat.cast_le.2 (le_max_left _ _)
  have hp₂ : (p₂ : ℝ) ≤ (max p₁ p₂ : ℕ) := Nat.cast_le.2 (le_max_right _ _)
  obtain ⟨hG', hR⟩ := riemann_poles_of_staircase_poles (Nat.cast_nonneg p₂) hF
    (σ := min (-(p₁ : ℝ)) (-(n : ℝ))) hG
    (fun s hs => hM s (lt_of_lt_of_le hs (min_le_left _ _))
      (lt_of_lt_of_le hs (min_le_right _ _)))
  refine ⟨_, hG', fun s hsp hsn => hR s (lt_min (by linarith) hsn) (by linarith), fun k hk => ?_⟩
  refine tendsto_residue hk ?_
  refine (hG'.differentiableAt ?_).continuousAt
  refine (isOpen_lt Complex.continuous_re continuous_const).mem_nhds ?_
  have := (Finset.mem_Icc.1 hk).2
  simp only [Set.mem_ofPred_eq, Complex.intCast_re]
  have : (k : ℝ) ≤ N := by exact_mod_cast this
  linarith

/-! ### eq:Fbar=m with the discrete window average -/

/-- **eq:selfavg / eq:Fbar=m for the continuous window average**, extracted from the proof of
`typical_array_mellin_poles` (Main.lean): under `GUEInputs` and `AiryInputs`, for almost every
array the window average of the rank staircase is `m(u) + O(e^{-c u})`. -/
theorem typical_array_selfavg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {FL : Ω → ℕ → ℝ} {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ}
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) (hG : GUEInputs μ FL m) (hA : AiryInputs m n f) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᵐ ω ∂μ, ∃ U, ∀ u ≥ U,
      |RankAverage.smoothAvg φ η (RankAverage.rankExtension (FL ω)) u - m u| ≤
        2 * Real.exp (-c' * u) := by
  have hlog := Real.log_pos one_lt_two
  obtain ⟨P, hgrowth⟩ := hG.growth
  -- exponents
  set δ := (Real.log 2 / 3 - 2 * η) / 10 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set c := min δ (η / 2) with hc
  have hc0 : 0 < c := lt_min hδ0 (by linarith)
  have hcδ : c ≤ δ := min_le_left _ _
  have hcη : c < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set c' := c / 2 with hc'
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound 0)
  -- variance
  obtain ⟨A₀, p, hA₀, hvar0⟩ := var_rankAverage_le hφ hη hG (μ := μ)
  obtain ⟨Cv, hCv, hrate⟩ := varBound_le_exp (p := p) hΦ hA₀ hη hδ0
  -- bias
  obtain ⟨B, Pb, hB, hbias0⟩ := bias_rankAverage_le hφ hη hG hA (μ := μ)
  obtain ⟨Tb, hTb⟩ := eventually_bias_small (P := Pb) hB hη (by linarith) hcη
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
  exact ⟨c', by rw [hc']; linarith, hae⟩

/-- **eq:Fbar=m with the discrete window average eq:Fbar**, under `GUEInputs` and `AiryInputs`:
for almost every array, `∑_L c_L(u) F_L = m(u) + O(e^{-cu})` (`u_L = log₂ L`). -/
theorem typical_array_discrete_selfavg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {FL : Ω → ℕ → ℝ} {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ}
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) (hG : GUEInputs μ FL m) (hA : AiryInputs m n f) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂μ, ∃ C U : ℝ, ∀ u, U ≤ u →
      |discreteAvg φ η log2Knots (FL ω) u - m u| ≤ C * Real.exp (-c * u) := by
  have hlog := Real.log_pos one_lt_two
  obtain ⟨c', hc', hae⟩ := typical_array_selfavg hφ hη hη6 hG hA
  obtain ⟨P, hgrowth⟩ := hG.growth
  have hηκ : η < Real.log 2 := by linarith
  refine ⟨min c' ((Real.log 2 - η) / 2), lt_min hc' (by linarith), ?_⟩
  filter_upwards [hae, hgrowth] with ω hω hgω
  obtain ⟨U, hU⟩ := hω
  obtain ⟨K, hK⟩ := hgω
  have hF : ∀ L, 2 ≤ L → |FL ω L| ≤ K * (1 + log2Knots L) ^ (P : ℝ) := fun L hL => by
    rw [Real.rpow_natCast]; exact hK L (by omega)
  exact discreteAvg_exp_close_of_smoothAvg_exp_close knots_log2 hφ hη hηκ (Nat.cast_nonneg P) hF
    (fun L hL v hv => rankExtension_eq_log2 (FL ω) hL hv) (C₀ := 2) (U₀ := U)
    (fun u hu => hU u hu)

/-- **eq:Fbar=m for one frozen GUE array, with the paper's discrete window average eq:Fbar.**
For almost every array, `F̄_{B,η}(u) = ∑_L c_L(u) F_{B,L} = m_B(u) + O(e^{-cu})`, `m_B` the Airy
moment eq:mB (`u_L = log₂ L`, `0 < η < (log 2)/6`).

Hypotheses: those of `Final.typical_array_mellin_poles_final` (published: `hGen`, `hO`, `hJN`,
`hW`; modelling: `hpair`). -/
theorem typical_array_discrete_selfavg_final (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge) (hJN : Literature.JohanssonNordenstamGUEMinors)
    (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∃ C U : ℝ, ∀ u, U ≤ u →
      |discreteAvg φ η log2Knots (gueThermalProduct ev β ω) u -
          AiryExpansion.airyMomentB β u| ≤ C * Real.exp (-c * u) := by
  obtain ⟨f, hf⟩ := hGen.airyInputs hβ
  have hGI := gueInputs_of_far hO (Symmetrize.symEv ev) (Symmetrize.measurable_symEv hev)
    (Symmetrize.map_symEv_eq_gueEigLaw hW hev hpair) β hβ
    (Symmetrize.hfar_symEv_gueThermalProduct hJN hW ev hev hpair β hβ)
  obtain ⟨c, hc, hae⟩ := typical_array_discrete_selfavg hφ hη hη6 hGI hf
  refine ⟨c, hc, Symmetrize.ae_of_ae_ext ?_⟩
  have hsym : ∀ x : Symmetrize.Ext Ω,
      gueThermalProduct (Symmetrize.symEv ev) β x = gueThermalProduct ev β x.1 :=
    fun x => funext (Symmetrize.gueThermalProduct_symEv ev β x)
  simpa only [hsym] using hae

/-- **§3, headline with the paper's objects** (`typical_array_mellin_poles_final` read with
eq:MFB(s) and eq:Fbar). For almost every GUE array: (1) eq:MFB(s) of `F_{B,L}` has poles at
`s = k ≥ -n` with `-Res = f_{B,k}`, the Airy genus coefficients, to every order; (2) the discrete
window average eq:Fbar satisfies `F̄_{B,η}(u) = m_B(u) + O(e^{-cu})` (eq:Fbar=m).
Hypotheses: those of `Final.typical_array_mellin_poles_final`. -/
theorem typical_array_mellin_poles_final_discrete (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge) (hJN : Literature.JohanssonNordenstamGUEMinors)
    (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) :
    ∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f ∧
      ∃ p : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P,
        (∃ C U : ℝ, ∀ u, U ≤ u →
          |discreteAvg φ η log2Knots (gueThermalProduct ev β ω) u -
              AiryExpansion.airyMomentB β u| ≤ C * Real.exp (-c * u)) ∧
        ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
          (∀ s : ℂ, s.re < -p → s.re < -n →
            riemannMellin log2Knots (fun L => (gueThermalProduct ev β ω L : ℂ)) s =
              -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
          ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
            Tendsto (fun s : ℂ =>
                (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
              (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  obtain ⟨f, hf, p, hae⟩ := typical_array_mellin_poles_final_riemann hGen hO hJN hW ev hev hpair
    β hβ hφ hη hη6
  obtain ⟨c, hc, hae'⟩ := typical_array_discrete_selfavg_final hGen hO hJN hW ev hev hpair β hβ
    hφ hη hη6
  refine ⟨f, hf, p, c, hc, ?_⟩
  filter_upwards [hae, hae'] with ω h1 h2
  exact ⟨h2, h1⟩

/-! ### eq:Cgn with the residues of eq:MFB(s) -/

/-- **§3, eq:Cgn with the topological-gravity amplitudes, read off from eq:MFB(s).** For almost
every GUE array, any Mellin poles `g_B` of the observed Riemann-sum transforms eq:MFB(s) of `F_B`
(`B ⊆ [n]` nonempty) give, for every genus `γ` with `2γ + n - 2 ≤ K` and every `S₀`,
`residueCombination g (2γ+n-2) = e^{(2γ+n-2)S₀} Z_{γ,n}(β; e^{S₀})`, and
`residueCombination g k = 0` at the other `-n ≤ k ≤ K`.
Hypotheses: those of `Final.cgn_topGrav_final`. -/
theorem cgn_topGrav_final_riemann (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge) (hWK : Literature.WittenKontsevichAiry)
    (hJN : Literature.JohanssonNordenstamGUEMinors) (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (hn : 0 < n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) (K : ℕ) :
    ∀ᵐ ω ∂P, ∀ g : Finset (Fin n) → ℤ → ℂ,
      (∀ B : Finset (Fin n), B.Nonempty →
        HasMellinPoles (riemannMellin log2Knots (fun L =>
          (gueThermalProduct ev (Literature.restrictTemps β B) ω L : ℂ))) B.card (K + n) (g B)) →
      (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≤ K → ∀ S₀ : ℝ,
        residueCombination g (K + n) (2 * γ + n - 2) =
          ((Real.exp ((2 * (γ : ℝ) + n - 2) * S₀) *
            Literature.topGravAmp γ (Real.exp S₀) β : ℝ) : ℂ)) ∧
      (∀ k ∈ Icc (-(n : ℤ)) K, (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≠ k) →
        residueCombination g (K + n) k = 0) := by
  have hcgn := Final.cgn_topGrav_final hGen hO hWK hJN hW ev hev hpair hn β hβ hφ hη hη6 K
  have hgr : ∀ B : Finset (Fin n), ∃ p : ℕ, ∀ᵐ ω ∂P, ∃ K' : ℝ, ∀ L : ℕ, 1 ≤ L →
      |gueThermalProduct ev (Literature.restrictTemps β B) ω L| ≤
        K' * (1 + Real.logb 2 L) ^ p :=
    fun B => gueThermalProduct_growth_weyl hW ev hev hpair _ (fun _ => hβ _)
  choose p hp using hgr
  filter_upwards [hcgn, ae_all_iff.2 hp] with ω h1 h2
  intro g hg
  refine h1 g fun B hB => ?_
  obtain ⟨K', hK'⟩ := h2 B
  exact (hasMellinPoles_riemannMellin_iff (Nat.cast_nonneg (p B))
    (norm_ofReal_le_of_growth hK')).1 (hg B hB)

end MellinAveraging.DiscreteMellin

#print axioms MellinAveraging.DiscreteMellin.typical_array_mellin_poles_final_riemann
#print axioms MellinAveraging.DiscreteMellin.typical_array_discrete_selfavg_final
#print axioms MellinAveraging.DiscreteMellin.typical_array_mellin_poles_final_discrete
#print axioms MellinAveraging.DiscreteMellin.cgn_topGrav_final_riemann

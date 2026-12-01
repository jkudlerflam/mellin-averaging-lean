import MellinAveraging.ThermalMoments.TwoPoint
import MellinAveraging.ThermalMoments.EFBL
import MellinAveraging.EdgeBounds.Growth
import MellinAveraging.Minors.CovarianceBound
import MellinAveraging.PlateauDefect3

/-!
# The form factor of one GUE corner along `β + iτu_L` (§5): `GUEInputs` for `|Z_L|²`

`F2 ω L = |Z_L(β + iτu_L)|²` (`plateauF2`, with `Z_L = EdgeBounds.cZ`) and
`m^{(2)}_τ(u) = Airy.airySFF β (τu) u`. Fields of `GUEInputs μ F2 m^{(2)}_τ`:

* `mean` (`plateau_mean`): `|Z|² = Z(b) Z(b̄)` is a two-point thermal moment at the conjugate
  temperatures `b, b̄ = β ± iτu_L`. `gueThermalMoment_sub_airy_le` is uniform in `Im b` (all its
  constants, including the window and the tails, depend only on `Re b = β`), so it applies with
  the `L`-dependent `Im b = ±τu_L`; the Airy side is `Airy.airyPairMoment b b̄ = airySFF`
  (`kernelMoment_airy_pair`). Rate `L^{-2/3}` times a power of `u_L`.
* `memLp` (`plateau_memLp`): `|Z|⁴` is integrable (four-point thermal moment).
* `growth` (`plateau_growth`): `EdgeBounds.growth_of_dominated_uncond` (L-dependent complex `β`).
* `cov` (`plateau_cov`): reduced, by `Minors.cov_envelope_of_moment_and_far`, to the far-separation
  bound `hfar` (`k ≥ L^{2/3}`); the second-moment input is proved here (`plateau_moment`,
  `⟨|Z|⁴⟩ ≲ u_L^4` from `EdgeBounds/Tail.lean`).

`plateau_gueInputs` assembles them; `typical_array_airy_plateau_poles_of_far` feeds it to
`PlateauDefect.typical_array_airy_plateau_poles`.
-/

open MeasureTheory ProbabilityTheory Finset Set

noncomputable section

namespace MellinAveraging.ThermalMoments

open MellinAveraging.Hermite (edgeKernel)
open scoped ComplexConjugate

/-! ### Absorbing finitely many ranks -/

theorem absorb_finite {X Y : ℕ → ℝ} (hY : ∀ L, 1 ≤ L → 0 < Y L) {L₀ : ℕ} {A : ℝ}
    (h : ∀ L, L₀ ≤ L → |X L| ≤ A * Y L) : ∃ A' : ℝ, ∀ L, 1 ≤ L → |X L| ≤ A' * Y L := by
  set C : ℝ := ∑ L ∈ Finset.Ico 1 L₀, |X L| / Y L with hC
  have hC0 : 0 ≤ C := sum_nonneg fun L hL =>
    div_nonneg (abs_nonneg _) (hY L (Finset.mem_Ico.1 hL).1).le
  refine ⟨|A| + C, fun L hL => ?_⟩
  have hYL := hY L hL
  by_cases hbig : L₀ ≤ L
  · calc |X L| ≤ A * Y L := h L hbig
      _ ≤ (|A| + C) * Y L := mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) hYL.le
  · rw [not_le] at hbig
    have hmem : L ∈ Finset.Ico 1 L₀ := Finset.mem_Ico.2 ⟨hL, hbig⟩
    have hs : |X L| / Y L ≤ C := Finset.single_le_sum (f := fun L => |X L| / Y L)
      (fun L hL => div_nonneg (abs_nonneg _) (hY L (Finset.mem_Ico.1 hL).1).le) hmem
    calc |X L| = |X L| / Y L * Y L := by field_simp
      _ ≤ C * Y L := mul_le_mul_of_nonneg_right hs hYL.le
      _ ≤ (|A| + C) * Y L := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A]) hYL.le

/-! ### `Z_L` and the thermal traces -/

/-- `b_L = β + iτu_L`. -/
def plateauTemp (β τ : ℝ) (L : ℕ) : ℂ := (β : ℂ) + ((τ * Real.logb 2 L : ℝ) : ℂ) * Complex.I

theorem plateauTemp_re (β τ : ℝ) (L : ℕ) : (plateauTemp β τ L).re = β := by
  simp [plateauTemp]

theorem conj_plateauTemp_re (β τ : ℝ) (L : ℕ) : (conj (plateauTemp β τ L)).re = β := by
  simp [plateauTemp]

theorem cZ_eq_thermalTrace (L : ℕ) (b : ℂ) (x : Fin L → ℝ) :
    EdgeBounds.cZ L b x = thermalTrace L (paperTauC b (Real.logb 2 L)) x := by
  unfold EdgeBounds.cZ thermalTrace paperTauC EdgeBounds.kappa EdgeBounds.edgeCoord
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  ring

theorem cZ_conj (L : ℕ) (b : ℂ) (x : Fin L → ℝ) :
    EdgeBounds.cZ L (conj b) x = conj (EdgeBounds.cZ L b x) := by
  unfold EdgeBounds.cZ
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem norm_cZ_conj (L : ℕ) (b : ℂ) (x : Fin L → ℝ) :
    ‖EdgeBounds.cZ L (conj b) x‖ = ‖EdgeBounds.cZ L b x‖ := by
  rw [cZ_conj, Complex.norm_conj]

theorem measurable_thermalTrace (L : ℕ) (τ : ℂ) : Measurable (thermalTrace L τ) :=
  Finset.measurable_sum _ fun j _ => (measurable_gueF L τ).comp (measurable_pi_apply j)

theorem measurable_cZ (L : ℕ) (b : ℂ) : Measurable (EdgeBounds.cZ L b) := by
  have : EdgeBounds.cZ L b = thermalTrace L (paperTauC b (Real.logb 2 L)) :=
    funext (cZ_eq_thermalTrace L b)
  rw [this]; exact measurable_thermalTrace L _

theorem re_paperTauC_nonneg {b : ℂ} (hb : 0 ≤ b.re) (L : ℕ) :
    0 ≤ (paperTauC b (Real.logb 2 L)).re := by
  rw [re_paperTauC]
  exact mul_nonneg hb (Real.rpow_nonneg (div_nonneg (by norm_num)
    (EdgeBounds.logb_two_nonneg L)) _)

/-- `F^{(2)}_L(ω) = |Z_L(β + iτu_L)|²`. -/
def plateauF2 {Ω : Type*} (β τ : ℝ) (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (ω : Ω) (L : ℕ) : ℝ :=
  ‖EdgeBounds.cZ L (plateauTemp β τ L) (ev L ω)‖ ^ 2

/-! ### The mean -/

/-- `d · |Z(b)|²` as the two-point thermal-moment integrand at `b, b̄`. -/
theorem density_mul_normSq_cZ (L : ℕ) (b : ℂ) (x : Fin L → ℝ) :
    ((EdgeBounds.gueEigDensity L x * ‖EdgeBounds.cZ L b x‖ ^ 2 : ℝ) : ℂ) =
      (EdgeBounds.gueEigDensity L x : ℂ) *
        ∏ a : Fin 2, thermalTrace L ((fun a => paperTauC (![b, conj b] a) (Real.logb 2 L)) a) x := by
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [← cZ_eq_thermalTrace, ← cZ_eq_thermalTrace, cZ_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_plateauF2 (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, μ.map (ev L) = EdgeBounds.gueEigLaw L) (β τ : ℝ) (L : ℕ) :
    ((μ[fun ω => plateauF2 β τ ev ω L] : ℝ) : ℂ) =
      gueThermalMoment L (fun a => paperTauC (![plateauTemp β τ L, conj (plateauTemp β τ L)] a)
        (Real.logb 2 L)) := by
  have h := integral_comp_ev ev hev hlaw L (fun x => ‖EdgeBounds.cZ L (plateauTemp β τ L) x‖ ^ 2)
    ((measurable_cZ L _).norm.pow_const 2)
  rw [show (μ[fun ω => plateauF2 β τ ev ω L]) =
      ∫ ω, (fun x => ‖EdgeBounds.cZ L (plateauTemp β τ L) x‖ ^ 2) (ev L ω) ∂μ from rfl, h,
    ← integral_complex_ofReal]
  unfold gueThermalMoment
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact density_mul_normSq_cZ L _ x

theorem conj_plateauTemp (β τ : ℝ) (L : ℕ) :
    conj (plateauTemp β τ L) = (β : ℂ) - ((τ * Real.logb 2 L : ℝ) : ℂ) * Complex.I := by
  simp only [plateauTemp, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **The mean of `|Z_L(β + iτu_L)|²`** (`GUEInputs.mean` for the form factor). -/
theorem plateau_mean (hO : Literature.OlverUniformEdge) (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, μ.map (ev L) = EdgeBounds.gueEigLaw L)
    {β τ : ℝ} (hβ : 0 < β) :
    ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |μ[fun ω => plateauF2 β τ ev ω L] -
          (fun u => Airy.airySFF β (τ * u) u) (Real.logb 2 L)| ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3) := by
  obtain ⟨r₀, A, p, h⟩ := gueThermalMoment_sub_airy_le hO 2 hβ hβ.le
  have hexp : (-(2 : ℝ) / 3) = -(2 / 3 : ℝ) := by ring
  have hbig : ∀ L : ℕ, max r₀ 2 ≤ L →
      |μ[fun ω => plateauF2 β τ ev ω L] - Airy.airySFF β (τ * Real.logb 2 L) (Real.logb 2 L)| ≤
        A * ((2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ))) := by
    intro L hL
    have hr₀ : r₀ ≤ L := le_trans (le_max_left _ _) hL
    have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hL
    have hu : 0 < Real.logb 2 L := by
      have := EdgeBounds.one_le_logb_two hL2; linarith
    have hmain := h L hr₀ hL2 ![plateauTemp β τ L, conj (plateauTemp β τ L)] fun a => by
      fin_cases a
      · simp [plateauTemp_re]
      · simp [plateauTemp_re, conj_plateauTemp_re]
    have hpair := kernelMoment_airy_pair hu (b₁ := plateauTemp β τ L)
      (b₂ := conj (plateauTemp β τ L)) (by rw [plateauTemp_re]; exact hβ)
      (by rw [conj_plateauTemp_re]; exact hβ)
    rw [hpair, ← integral_plateauF2 ev hev hlaw β τ L] at hmain
    have hsff : Airy.airySFF β (τ * Real.logb 2 L) (Real.logb 2 L) =
        (Airy.airyPairMoment (plateauTemp β τ L) (conj (plateauTemp β τ L)) (Real.logb 2 L)).re := by
      rw [Airy.airySFF, conj_plateauTemp]
      rfl
    rw [hsff]
    calc |μ[fun ω => plateauF2 β τ ev ω L] -
          (Airy.airyPairMoment (plateauTemp β τ L) (conj (plateauTemp β τ L)) (Real.logb 2 L)).re|
        = |(((μ[fun ω => plateauF2 β τ ev ω L] : ℝ) : ℂ) -
            Airy.airyPairMoment (plateauTemp β τ L) (conj (plateauTemp β τ L))
              (Real.logb 2 L)).re| := by
          rw [Complex.sub_re, Complex.ofReal_re]
      _ ≤ ‖((μ[fun ω => plateauF2 β τ ev ω L] : ℝ) : ℂ) -
            Airy.airyPairMoment (plateauTemp β τ L) (conj (plateauTemp β τ L)) (Real.logb 2 L)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ _ := hmain
      _ = _ := by ring
  have hY : ∀ L : ℕ, 1 ≤ L → 0 < (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ)) := by
    intro L hL
    have : 0 ≤ Real.logb 2 L := EdgeBounds.logb_two_nonneg L
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  obtain ⟨A', hA'⟩ := absorb_finite hY hbig
  refine ⟨A', p, fun L hL => ?_⟩
  rw [hexp]
  have := hA' L hL
  simp only at this ⊢
  linarith

/-! ### `memLp` and the fourth moment -/

theorem integrable_density_mul_norm_cZ_pow_four (L : ℕ) {b : ℂ} (hb : 0 ≤ b.re) :
    Integrable (fun x : Fin L → ℝ => EdgeBounds.gueEigDensity L x *
      (‖EdgeBounds.cZ L b x‖ ^ 2) ^ 2) (Measure.pi fun _ => volume) := by
  set τs : Fin 4 → ℂ := ![paperTauC b (Real.logb 2 L), paperTauC (conj b) (Real.logb 2 L),
    paperTauC b (Real.logb 2 L), paperTauC (conj b) (Real.logb 2 L)] with hτs
  have hconj : 0 ≤ (conj b).re := by rw [Complex.conj_re]; exact hb
  have hτ : ∀ a, 0 ≤ (τs a).re := by
    intro a
    fin_cases a
    · exact re_paperTauC_nonneg hb L
    · exact re_paperTauC_nonneg hconj L
    · exact re_paperTauC_nonneg hb L
    · exact re_paperTauC_nonneg hconj L
  refine (integrable_gueThermalMoment L τs hτ).norm.congr (ae_of_all _ fun x => ?_)
  show ‖(EdgeBounds.gueEigDensity L x : ℂ) * ∏ a, thermalTrace L (τs a) x‖ = _
  have hnorm : ∀ a, ‖thermalTrace L (τs a) x‖ = ‖EdgeBounds.cZ L b x‖ := by
    intro a
    fin_cases a <;> simp [hτs, ← cZ_eq_thermalTrace, norm_cZ_conj]
  rw [norm_mul, norm_prod, Complex.norm_real,
    Real.norm_of_nonneg (EdgeBounds.gueEigDensity_nonneg L x),
    Finset.prod_congr rfl (fun a _ => hnorm a), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

theorem plateau_memLp (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, μ.map (ev L) = EdgeBounds.gueEigLaw L) {β : ℝ} (hβ : 0 < β) (τ : ℝ) (L : ℕ) :
    MemLp (fun ω => plateauF2 β τ ev ω L) 2 μ := by
  have hg : Measurable (fun x : Fin L → ℝ => ‖EdgeBounds.cZ L (plateauTemp β τ L) x‖ ^ 2) :=
    (measurable_cZ L _).norm.pow_const 2
  have hmeas : AEStronglyMeasurable (fun ω => plateauF2 β τ ev ω L) μ :=
    (hg.comp (hev L)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hg2 : Measurable (fun x : Fin L → ℝ => (‖EdgeBounds.cZ L (plateauTemp β τ L) x‖ ^ 2) ^ 2) :=
    hg.pow_const 2
  have := (integrable_map_measure (μ := μ) hg2.aestronglyMeasurable (hev L).aemeasurable).1
  refine this ?_
  rw [hlaw L, EdgeBounds.gueEigLaw]
  have e : (fun x => ENNReal.ofReal (EdgeBounds.gueEigDensity L x)) =
      fun x => ((EdgeBounds.gueEigDensity L x).toNNReal : ENNReal) := rfl
  rw [e, integrable_withDensity_iff_integrable_smul (measurable_gueEigDensity L).real_toNNReal]
  refine (integrable_density_mul_norm_cZ_pow_four L (b := plateauTemp β τ L)
    (by rw [plateauTemp_re]; exact hβ.le)).congr (ae_of_all _ fun x => ?_)
  simp only
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (EdgeBounds.gueEigDensity_nonneg L x)]

/-- Eventually `τ_L = β (2/u_L)^{2/3} ≤ 1` and `u_L ≥ 1`. -/
theorem eventually_paperTau_le_one {β : ℝ} (hβ : 0 < β) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → EdgeBounds.paperTau β L ≤ 1 ∧ 1 ≤ Real.logb 2 L := by
  set M : ℕ := ⌈2 * β ^ (3 / 2 : ℝ)⌉₊ + 1 with hM
  refine ⟨2 ^ M, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < L := by
    have : 0 < 2 ^ M := by positivity
    exact_mod_cast lt_of_lt_of_le this hL
  have hlog : (M : ℝ) ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hL0, Real.rpow_natCast]
    exact_mod_cast hL
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * β ^ (3 / 2 : ℝ)⌉₊]
  have hMβ : 2 * β ^ (3 / 2 : ℝ) ≤ M := by
    rw [hM]; push_cast; linarith [Nat.le_ceil (2 * β ^ (3 / 2 : ℝ))]
  refine ⟨?_, by linarith⟩
  set u := Real.logb 2 L with hu
  have hu0 : 0 < u := by linarith
  have hβ32 : 0 < β ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
  have h1 : 2 / u ≤ (β ^ (3 / 2 : ℝ))⁻¹ := by
    rw [div_le_iff₀ hu0]
    have : 2 * β ^ (3 / 2 : ℝ) ≤ u := by linarith
    calc (2 : ℝ) = (β ^ (3 / 2 : ℝ))⁻¹ * (2 * β ^ (3 / 2 : ℝ)) := by field_simp
      _ ≤ (β ^ (3 / 2 : ℝ))⁻¹ * u := mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : (2 / u) ^ (2 / 3 : ℝ) ≤ ((β ^ (3 / 2 : ℝ))⁻¹) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : ((β ^ (3 / 2 : ℝ))⁻¹) ^ (2 / 3 : ℝ) = β⁻¹ := by
    rw [Real.inv_rpow hβ32.le, ← Real.rpow_mul hβ.le]
    norm_num
  unfold EdgeBounds.paperTau
  rw [← hu]
  calc β * (2 / u) ^ (2 / 3 : ℝ) ≤ β * β⁻¹ := mul_le_mul_of_nonneg_left (h2.trans h3.le) hβ.le
    _ = 1 := mul_inv_cancel₀ hβ.ne'

/-- **eq:momentbound for `F^{(2)}`**: `⟨|Z_L(β + iτu_L)|⁴⟩ ≲ u_L^4`. -/
theorem plateau_moment (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, μ.map (ev L) = EdgeBounds.gueEigLaw L) {β : ℝ} (hβ : 0 < β) (τ : ℝ) :
    ∃ A₁ : ℝ, ∃ p₁ : ℕ, ∀ L : ℕ, 1 ≤ L →
      μ[(fun ω => plateauF2 β τ ev ω L) ^ 2] ≤ A₁ * (2 + Real.logb 2 L) ^ p₁ := by
  obtain ⟨L₀, hL₀⟩ := eventually_paperTau_le_one hβ
  set C : ℝ := (Nat.factorial 4 : ℝ) * Real.exp (Real.exp 1) *
    Real.exp (4 * ((4 : ℝ) ^ 3 / 4 + 3 * 4 / 4)) * (β ^ (-(3 / 2 : ℝ))) ^ 4 with hC
  have hbig : ∀ L : ℕ, L₀ ≤ L →
      |μ[(fun ω => plateauF2 β τ ev ω L) ^ 2]| ≤ C * (2 + Real.logb 2 L) ^ 4 := by
    intro L hL
    obtain ⟨hσ1, hu1⟩ := hL₀ L hL
    set σ := EdgeBounds.paperTau β L with hσ
    have hσ0 : 0 < σ := by
      obtain ⟨h, -⟩ := EdgeBounds.paperTau_facts hβ (le_refl (0 : ℝ)) hu1
      exact h
    have hσfact : σ ^ (-(3 / 2 : ℝ)) = β ^ (-(3 / 2 : ℝ)) * (Real.logb 2 L / 2) :=
      (EdgeBounds.paperTau_facts hβ (le_refl (0 : ℝ)) hu1).2.2.2.2.2
    have hint := integral_comp_ev ev hev hlaw L
      (fun x => (‖EdgeBounds.cZ L (plateauTemp β τ L) x‖ ^ 2) ^ 2)
      (((measurable_cZ L _).norm.pow_const 2).pow_const 2)
    have heq : μ[(fun ω => plateauF2 β τ ev ω L) ^ 2] =
        ∫ x, EdgeBounds.gueEigDensity L x * (‖EdgeBounds.cZ L (plateauTemp β τ L) x‖ ^ 2) ^ 2
          ∂(Measure.pi fun _ => volume) := hint
    have h0 : 0 ≤ μ[(fun ω => plateauF2 β τ ev ω L) ^ 2] := by
      rw [heq]; exact integral_nonneg fun x => mul_nonneg (EdgeBounds.gueEigDensity_nonneg L x)
        (by positivity)
    rw [abs_of_nonneg h0, heq]
    have hle : ∀ x : Fin L → ℝ, EdgeBounds.gueEigDensity L x *
        (‖EdgeBounds.cZ L (plateauTemp β τ L) x‖ ^ 2) ^ 2 ≤
        EdgeBounds.gueEigDensity L x * EdgeBounds.edgeTrace L σ x ^ 4 := by
      intro x
      apply mul_le_mul_of_nonneg_left _ (EdgeBounds.gueEigDensity_nonneg L x)
      have := EdgeBounds.norm_cZ_le L (plateauTemp β τ L) x
      rw [plateauTemp_re] at this
      rw [← pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) this 4
    calc ∫ x, EdgeBounds.gueEigDensity L x * (‖EdgeBounds.cZ L (plateauTemp β τ L) x‖ ^ 2) ^ 2
          ∂(Measure.pi fun _ => volume)
        ≤ ∫ x, EdgeBounds.gueEigDensity L x * EdgeBounds.edgeTrace L σ x ^ 4
          ∂(Measure.pi fun _ => volume) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg
            (EdgeBounds.gueEigDensity_nonneg L x) (by positivity))
            (integrable_gueEigDensity_mul_edgeTrace_pow L hσ0.le 4) (ae_of_all _ hle)
      _ ≤ _ := EdgeBounds.integral_gueEigDensity_mul_edgeTrace_pow_le L hσ0 hσ1 4
      _ = C * (Real.logb 2 L / 2) ^ 4 := by
          rw [hσfact, hC, mul_pow]; push_cast; ring
      _ ≤ C * (2 + Real.logb 2 L) ^ 4 := by
          have hC0 : 0 ≤ C := by rw [hC]; positivity
          apply mul_le_mul_of_nonneg_left _ hC0
          apply pow_le_pow_left₀ (by linarith) (by linarith)
  have hY : ∀ L : ℕ, 1 ≤ L → 0 < (2 + Real.logb 2 L) ^ 4 := by
    intro L _
    have : 0 ≤ Real.logb 2 L := EdgeBounds.logb_two_nonneg L
    positivity
  obtain ⟨A', hA'⟩ := absorb_finite hY hbig
  exact ⟨A', 4, fun L hL => (le_abs_self _).trans (hA' L hL)⟩

/-! ### Growth and covariance -/

theorem plateau_growth (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, μ.map (ev L) = EdgeBounds.gueEigLaw L) {β : ℝ} (hβ : 0 < β) (τ : ℝ) :
    ∃ p : ℕ, ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L →
      |plateauF2 β τ ev ω L| ≤ K * (1 + Real.logb 2 L) ^ p := by
  refine EdgeBounds.growth_of_dominated_uncond ev hev hlaw hβ le_rfl (n := 2)
    (fun a L => ![plateauTemp β τ L, conj (plateauTemp β τ L)] a) (fun a L => ?_)
    (plateauF2 β τ ev) (fun ω L => ?_)
  · fin_cases a
    · simp [plateauTemp_re]
    · simp [plateauTemp_re, conj_plateauTemp_re]
  · rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [plateauF2, abs_of_nonneg (sq_nonneg _), norm_cZ_conj, sq]
    exact mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) (by positivity)

/-- **The covariance envelope, reduced to the far-separation bound** (`Minors`). -/
theorem plateau_cov [IsProbabilityMeasure μ] (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, μ.map (ev L) = EdgeBounds.gueEigLaw L)
    {β : ℝ} (hβ : 0 < β) (τ : ℝ)
    (hfar : ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => plateauF2 β τ ev ω L, fun ω => plateauF2 β τ ev ω L'; μ]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2)) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => plateauF2 β τ ev ω L, fun ω => plateauF2 β τ ev ω L'; μ]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') :=
  Minors.cov_envelope_of_moment_and_far (plateauF2 β τ ev)
    (plateau_memLp ev hev hlaw hβ τ) (plateau_moment ev hev hlaw hβ τ) hfar

/-- **`GUEInputs` for the form factor along `β + iτu_L`**, from `Literature.OlverUniformEdge`, the
GUE law of each corner, and the far-separation covariance bound `hfar`. -/
theorem plateau_gueInputs [IsProbabilityMeasure μ] (hO : Literature.OlverUniformEdge)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, μ.map (ev L) = EdgeBounds.gueEigLaw L) {β : ℝ} (hβ : 0 < β) (τ : ℝ)
    (hfar : ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => plateauF2 β τ ev ω L, fun ω => plateauF2 β τ ev ω L'; μ]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2)) :
    GUEInputs μ (plateauF2 β τ ev) (fun u => Airy.airySFF β (τ * u) u) where
  memLp := plateau_memLp ev hev hlaw hβ τ
  cov := plateau_cov ev hev hlaw hβ τ hfar
  mean := plateau_mean hO ev hev hlaw hβ
  growth := plateau_growth ev hev hlaw hβ τ

end MellinAveraging.ThermalMoments

namespace MellinAveraging.PlateauDefect

open Filter Topology

/-- **Late-time Mellin residues of one frozen GUE array** (§5), with `GUEInputs` discharged by
`ThermalMoments.plateau_gueInputs`: the remaining inputs are `Literature.OlverUniformEdge`, the GUE
law of each corner, and the far-separation covariance bound `hfar` (`Minors`). -/
theorem typical_array_airy_plateau_poles_of_far {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hO : Literature.OlverUniformEdge)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, μ.map (ev L) = EdgeBounds.gueEigLaw L) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (hfar : ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => ThermalMoments.plateauF2 β τ ev ω L,
          fun ω => ThermalMoments.plateauF2 β τ ev ω L'; μ]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2)) :
    ∃ P : ℕ, ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -1 →
        mellinOne (staircase fun L => (ThermalMoments.plateauF2 β τ ev ω L : ℂ)) s =
          -∑ k ∈ Finset.Icc (-1 : ℤ) N, (plateauLaurent β τ k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) *
            (-∑ j ∈ Finset.Icc (-1 : ℤ) N, (plateauLaurent β τ j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(plateauLaurent β τ k : ℂ))) :=
  typical_array_airy_plateau_poles hβ hτ hφ hη hη6
    (ThermalMoments.plateau_gueInputs hO ev hev hlaw hβ τ hfar)

end MellinAveraging.PlateauDefect

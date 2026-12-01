import Mathlib
import MellinAveraging.MatrixAnalysis.FourthDerivative
import MellinAveraging.PlateauLindeberg.Spectral

/-!
# One Lindeberg swap (§2 of `notes/plateau_lindeberg/PROOF.md`)

`swap_bound`: replacing the phase law of one slot by its Gaussian law changes the expectation of
`G(H + x¹A + x²B)` by at most `swapConst · a⁴ · M`, provided every one-dimensional restriction
`w ↦ G(H + w V_φ)` (`V_φ = cos φ A + sin φ B`) is entire with
`‖G(H + w V_φ) - G(H)‖ ≤ 3 e^{4a‖w‖} M`, and `a ≤ 1`.

Proof: polar coordinates for `gaussLaw` (density `π⁻¹ e^{-|x|²}`), the angle average for
`phaseLaw`, symmetrization `x ↦ -x` (both laws are symmetric), Fubini, and per angle the even
Taylor bound `MatrixAnalysis.even_taylor_bound`: the zeroth and second order terms cancel because
`∫₀^∞ 2ρe^{-ρ²} dρ = ∫₀^∞ 2ρ³e^{-ρ²} dρ = 1`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace MellinAveraging.PlateauLindeberg

/-! ## Radial Gaussian moments -/

theorem integral_radial_moment (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-b * x ^ 2) =
      b ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ)) (b := b) two_pos
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith) hb
  have e : (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-b * x ^ (2 : ℝ))) =
      fun x => x ^ n * Real.exp (-b * x ^ 2) := by
    funext x
    rw [Real.rpow_natCast, Real.rpow_two]
  rw [e] at h
  exact h

theorem integrableOn_radial_moment (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := (n : ℝ)) (b := b)
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith) two_pos hb
  have e : (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-b * x ^ (2 : ℝ))) =
      fun x => x ^ n * Real.exp (-b * x ^ 2) := by
    funext x
    rw [Real.rpow_natCast, Real.rpow_two]
  rw [e] at h
  exact h

/-- The radial weight of `gaussLaw` in polar coordinates (after the angle average). -/
def radW (ρ : ℝ) : ℝ := 2 * ρ * Real.exp (-ρ ^ 2)

theorem radW_eq (ρ : ℝ) : radW ρ = 2 * (ρ ^ 1 * Real.exp (-1 * ρ ^ 2)) := by
  rw [radW, pow_one, neg_one_mul]
  ring

theorem integrableOn_radW : IntegrableOn radW (Ioi 0) := by
  have e : radW = fun ρ => 2 * (ρ ^ 1 * Real.exp (-1 * ρ ^ 2)) := funext radW_eq
  rw [e]
  exact (integrableOn_radial_moment 1 one_pos).const_mul 2

theorem integral_radW : ∫ ρ in Ioi (0 : ℝ), radW ρ = 1 := by
  simp_rw [radW_eq]
  rw [integral_const_mul, integral_radial_moment 1 one_pos]
  norm_num

theorem integrableOn_radW_sq : IntegrableOn (fun ρ => radW ρ * ρ ^ 2) (Ioi 0) := by
  have e : (fun ρ : ℝ => radW ρ * ρ ^ 2) = fun ρ => 2 * (ρ ^ 3 * Real.exp (-1 * ρ ^ 2)) := by
    funext ρ
    rw [radW, neg_one_mul]
    ring
  rw [e]
  exact (integrableOn_radial_moment 3 one_pos).const_mul 2

theorem integral_radW_sq : ∫ ρ in Ioi (0 : ℝ), radW ρ * ρ ^ 2 = 1 := by
  have e : (fun ρ : ℝ => radW ρ * ρ ^ 2) = fun ρ => 2 * (ρ ^ 3 * Real.exp (-1 * ρ ^ 2)) := by
    funext ρ
    rw [radW, neg_one_mul]
    ring
  rw [e, integral_const_mul, integral_radial_moment 3 one_pos]
  norm_num

theorem integral_radial_five :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ 5 * Real.exp (-(1 / 2) * ρ ^ 2) = 8 := by
  rw [integral_radial_moment 5 (by norm_num)]
  have h3 : ((5 : ℕ) : ℝ) + 1 = 6 := by norm_num
  rw [h3, show (6 : ℝ) / 2 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    show -(6 : ℝ) / 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  norm_num [Nat.factorial]

/-! ## The explicit constant and the radial estimate -/

/-- The constant of the swap lemma. -/
def swapConst : ℝ := 24 * Real.exp 4 * (Real.exp 4 + 16 * Real.exp 8)

theorem swapConst_nonneg : 0 ≤ swapConst := by
  unfold swapConst
  positivity

/-- **Radial estimate.** If `σ(ρ) = c + d ρ²/2 + O(a⁴ρ⁴e^{4a|ρ|}M)`, then the unit-circle value
and the Gaussian radial average of `σ` differ by `swapConst · a⁴ · M`. -/
theorem radial_bound {σ : ℝ → ℂ} (hσ : Continuous σ) {c d : ℂ} {a M : ℝ} (ha1 : a ≤ 1)
    (hM : 0 ≤ M)
    (hR : ∀ ρ : ℝ, ‖σ ρ - c - d * (ρ : ℂ) ^ 2 / 2‖ ≤
      24 * Real.exp 4 * a ^ 4 * ρ ^ 4 * Real.exp (4 * (a * |ρ|)) * M) :
    ‖σ 1 - ∫ ρ in Ioi 0, radW ρ • σ ρ‖ ≤ swapConst * a ^ 4 * M := by
  set R : ℝ → ℂ := fun ρ => σ ρ - c - d * (ρ : ℂ) ^ 2 / 2 with hRdef
  set K : ℝ := 24 * Real.exp 4 * a ^ 4 * M with hK
  have hK0 : 0 ≤ K := by positivity
  set g : ℝ → ℝ := fun ρ => 2 * K * Real.exp 8 * (ρ ^ 5 * Real.exp (-(1 / 2) * ρ ^ 2)) with hg
  have hgi : IntegrableOn g (Ioi 0) :=
    (integrableOn_radial_moment 5 (by norm_num)).const_mul _
  have hgint : ∫ ρ in Ioi (0 : ℝ), g ρ = 16 * K * Real.exp 8 := by
    rw [hg, integral_const_mul, integral_radial_five]
    ring
  have hwR : ∀ ρ ∈ Ioi (0 : ℝ), ‖radW ρ • R ρ‖ ≤ g ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ
    have hw0 : 0 ≤ radW ρ := by unfold radW; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
    have h1 := hR ρ
    rw [abs_of_pos hρ0] at h1
    have hexp : Real.exp (-ρ ^ 2) * Real.exp (4 * (a * ρ)) ≤
        Real.exp 8 * Real.exp (-(1 / 2) * ρ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg (ρ - 4), mul_le_mul_of_nonneg_right ha1 hρ0.le]
    calc radW ρ * ‖R ρ‖ ≤ radW ρ *
          (24 * Real.exp 4 * a ^ 4 * ρ ^ 4 * Real.exp (4 * (a * ρ)) * M) := by
          gcongr
      _ = 2 * K * ρ ^ 5 * (Real.exp (-ρ ^ 2) * Real.exp (4 * (a * ρ))) := by
          rw [radW, hK]
          ring
      _ ≤ 2 * K * ρ ^ 5 * (Real.exp 8 * Real.exp (-(1 / 2) * ρ ^ 2)) := by
          gcongr
      _ = g ρ := by
          rw [hg]
          ring
  have hRc : Continuous R := by
    rw [hRdef]
    fun_prop
  have hradWc : Continuous radW := by
    unfold radW
    fun_prop
  have hwRi : IntegrableOn (fun ρ => radW ρ • R ρ) (Ioi 0) := by
    refine Integrable.mono' hgi (hradWc.smul hRc).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hwR)
  have hdec : ∀ ρ : ℝ, radW ρ • σ ρ =
      radW ρ • c + (radW ρ * ρ ^ 2 / 2) • d + radW ρ • R ρ := by
    intro ρ
    simp only [hRdef, Complex.real_smul]
    push_cast
    ring
  have hi1 : IntegrableOn (fun ρ => radW ρ • c) (Ioi 0) := integrableOn_radW.smul_const c
  have hi2 : IntegrableOn (fun ρ => (radW ρ * ρ ^ 2 / 2) • d) (Ioi 0) :=
    (integrableOn_radW_sq.div_const 2).smul_const d
  have hint : ∫ ρ in Ioi 0, radW ρ • σ ρ = c + d / 2 + ∫ ρ in Ioi 0, radW ρ • R ρ := by
    have hi12 : IntegrableOn (fun ρ => radW ρ • c + (radW ρ * ρ ^ 2 / 2) • d) (Ioi 0) :=
      hi1.add hi2
    simp_rw [hdec]
    rw [integral_add hi12 hwRi, integral_add hi1 hi2, integral_smul_const,
      integral_smul_const, integral_div, integral_radW_sq, integral_radW]
    simp only [one_smul]
    rw [Complex.real_smul]
    push_cast
    ring
  have hσ1 : σ 1 = c + d / 2 + R 1 := by
    simp only [hRdef]
    push_cast
    ring
  have hR1 : ‖R 1‖ ≤ K * Real.exp 4 := by
    have h1 := hR 1
    have he : Real.exp (4 * (a * |(1 : ℝ)|)) ≤ Real.exp 4 := by
      apply Real.exp_le_exp.2
      rw [abs_one, mul_one]
      linarith
    calc ‖R 1‖ ≤ 24 * Real.exp 4 * a ^ 4 * 1 ^ 4 * Real.exp (4 * (a * |(1 : ℝ)|)) * M := h1
      _ = K * Real.exp (4 * (a * |(1 : ℝ)|)) := by rw [hK]; ring
      _ ≤ K * Real.exp 4 := by gcongr
  have hI : ‖∫ ρ in Ioi 0, radW ρ • R ρ‖ ≤ 16 * K * Real.exp 8 := by
    refine (norm_integral_le_of_norm_le hgi ?_).trans hgint.le
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hwR)
  rw [hint, hσ1]
  calc ‖c + d / 2 + R 1 - (c + d / 2 + ∫ ρ in Ioi 0, radW ρ • R ρ)‖
      = ‖R 1 - ∫ ρ in Ioi 0, radW ρ • R ρ‖ := by ring_nf
    _ ≤ ‖R 1‖ + ‖∫ ρ in Ioi 0, radW ρ • R ρ‖ := norm_sub_le _ _
    _ ≤ K * Real.exp 4 + 16 * K * Real.exp 8 := add_le_add hR1 hI
    _ = swapConst * a ^ 4 * M := by
      rw [hK, swapConst]
      ring

/-! ## The phase law: angle average -/

theorem periodic_circle (f : ℝ × ℝ → ℂ) :
    Function.Periodic (fun θ => f (Real.cos θ, Real.sin θ)) (2 * Real.pi) := by
  intro θ
  simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem integral_phaseLaw {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    ∫ x, f x ∂phaseLaw =
      (2 * Real.pi)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, f (Real.cos θ, Real.sin θ) := by
  unfold phaseLaw
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable, QuasiRandom.integral_phaseMeasure]
  congr 1
  have := (periodic_circle f).intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add] at this
  rw [this]
  congr 1
  ring

/-- The angle average is invariant under `x ↦ -x` (shift of the angle by `π`). -/
theorem intervalIntegral_circle_neg {f : ℝ × ℝ → ℂ} :
    ∫ θ in (-Real.pi)..Real.pi, f (-(Real.cos θ, Real.sin θ)) =
      ∫ θ in (-Real.pi)..Real.pi, f (Real.cos θ, Real.sin θ) := by
  set F : ℝ → ℂ := fun θ => f (Real.cos θ, Real.sin θ) with hF
  have e : ∀ θ, f (-(Real.cos θ, Real.sin θ)) = F (θ + Real.pi) := by
    intro θ
    simp only [hF, Real.cos_add_pi, Real.sin_add_pi, Prod.neg_mk]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_add_right F Real.pi]
  have := (periodic_circle f).intervalIntegral_add_eq (-Real.pi + Real.pi) (-Real.pi)
  rw [show -Real.pi + Real.pi + 2 * Real.pi = Real.pi + Real.pi by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
  exact this

/-! ## The Gaussian law in polar coordinates -/

/-- The density `π⁻¹ e^{-|x|²}` of `gaussLaw`. -/
def gaussDens (z : ℝ × ℝ) : ℝ := Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2))

theorem gaussDens_nonneg (z : ℝ × ℝ) : 0 ≤ gaussDens z := by
  unfold gaussDens
  have := Real.pi_pos
  positivity

theorem measurable_gaussDens : Measurable gaussDens := by
  unfold gaussDens
  fun_prop

theorem gaussLaw_eq_withDensity :
    gaussLaw = (volume : Measure (ℝ × ℝ)).withDensity fun z => ENNReal.ofReal (gaussDens z) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  unfold gaussLaw
  rw [gaussianReal_of_var_ne_zero 0 hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod]
  congr 1
  funext z
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, gaussDens]
  have h2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [h2]
  have hs : √(2 * Real.pi * (1 / 2)) = √Real.pi := by congr 1; ring
  rw [hs]
  have hpi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hne : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  calc (√Real.pi)⁻¹ * Real.exp (-(z.1 - 0) ^ 2 / (2 * (1 / 2))) *
        ((√Real.pi)⁻¹ * Real.exp (-(z.2 - 0) ^ 2 / (2 * (1 / 2))))
      = (√Real.pi * √Real.pi)⁻¹ *
        (Real.exp (-(z.1 - 0) ^ 2 / (2 * (1 / 2))) * Real.exp (-(z.2 - 0) ^ 2 / (2 * (1 / 2)))) := by
        rw [mul_inv]
        ring
    _ = Real.pi⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) := by
        rw [hpi, ← Real.exp_add]
        congr 2
        ring

theorem polar_weight (p : ℝ × ℝ) :
    p.1 * gaussDens (p.1 * Real.cos p.2, p.1 * Real.sin p.2) = (2 * Real.pi)⁻¹ * radW p.1 := by
  unfold gaussDens radW
  have h : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    have := Real.sin_sq_add_cos_sq p.2
    linear_combination p.1 ^ 2 * this
  simp only
  rw [h, mul_inv]
  ring

/-- **Polar coordinates for `gaussLaw`.** -/
theorem integral_gaussLaw_polar (f : ℝ × ℝ → ℂ) :
    ∫ x, f x ∂gaussLaw = (2 * Real.pi)⁻¹ • ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      radW p.1 • f (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
  rw [gaussLaw_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    measurable_gaussDens.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_comp_polarCoord_symm, polarCoord_target, ← integral_smul]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
  simp only [polarCoord_symm_apply, smul_smul]
  rw [ENNReal.toReal_ofReal (gaussDens_nonneg _), polar_weight]

/-- Integrability for `gaussLaw` from integrability in polar coordinates. -/
theorem integrable_gaussLaw_of_polar {f : ℝ × ℝ → ℂ}
    (h : IntegrableOn (fun p : ℝ × ℝ => radW p.1 • f (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi)) :
    Integrable f gaussLaw := by
  rw [gaussLaw_eq_withDensity, integrable_withDensity_iff_integrable_smul'
    measurable_gaussDens.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have key := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume)
    polarCoord.open_target.measurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn
    (fun x => (ENNReal.ofReal (gaussDens x)).toReal • f x)).2 ?_
  · rw [polarCoord.symm_image_target_eq_source] at key
    rw [← integrableOn_univ]
    exact key.congr_set_ae polarCoord_source_ae_eq_univ.symm
  · have h' := h.smul (2 * Real.pi)⁻¹
    rw [polarCoord_target]
    refine IntegrableOn.congr_fun h' (fun p hp => ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    have hp1 : 0 < p.1 := hp.1
    simp only [det_fderivPolarCoordSymm, polarCoord_symm_apply, abs_of_pos hp1, Pi.smul_apply]
    rw [ENNReal.toReal_ofReal (gaussDens_nonneg _)]
    simp only [smul_smul]
    rw [polar_weight]

/-- Integrability in polar coordinates from a pointwise bound `C + D e^{4ρ}`. -/
theorem integrableOn_polar {f : ℝ × ℝ → ℂ} (hf : Continuous f) {C D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ ρ θ : ℝ, 0 < ρ → ‖f (ρ * Real.cos θ, ρ * Real.sin θ)‖ ≤ C + D * Real.exp (4 * ρ)) :
    IntegrableOn (fun p : ℝ × ℝ => radW p.1 • f (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  set g : ℝ → ℝ := fun ρ => 2 * |C| * (ρ ^ 1 * Real.exp (-1 * ρ ^ 2)) +
    2 * D * Real.exp 8 * (ρ ^ 1 * Real.exp (-(1 / 2) * ρ ^ 2)) with hg
  have hgi : IntegrableOn g (Ioi 0) :=
    ((integrableOn_radial_moment 1 one_pos).const_mul _).add
      ((integrableOn_radial_moment 1 (by norm_num)).const_mul _)
  have hg2 : IntegrableOn (fun p : ℝ × ℝ => g p.1) (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
      (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have := Integrable.mul_prod hgi h1
    simpa using this
  refine Integrable.mono' hg2 ?_ ?_
  · exact Continuous.aestronglyMeasurable (by unfold radW; fun_prop)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hρ : 0 < p.1 := hp.1
    have hw0 : 0 ≤ radW p.1 := by unfold radW; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
    have h1 := hb p.1 p.2 hρ
    have hexp : Real.exp (-p.1 ^ 2) * Real.exp (4 * p.1) ≤
        Real.exp 8 * Real.exp (-(1 / 2) * p.1 ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg (p.1 - 4)]
    calc radW p.1 * ‖f (p.1 * Real.cos p.2, p.1 * Real.sin p.2)‖
        ≤ radW p.1 * (|C| + D * Real.exp (4 * p.1)) := by
          gcongr
          exact h1.trans (by gcongr; exact le_abs_self C)
      _ = 2 * |C| * (p.1 * Real.exp (-p.1 ^ 2)) +
          2 * D * p.1 * (Real.exp (-p.1 ^ 2) * Real.exp (4 * p.1)) := by
          rw [radW]; ring
      _ ≤ 2 * |C| * (p.1 * Real.exp (-p.1 ^ 2)) +
          2 * D * p.1 * (Real.exp 8 * Real.exp (-(1 / 2) * p.1 ^ 2)) := by
          gcongr
      _ = g p.1 := by
          simp only [hg, pow_one, neg_one_mul]
          ring

/-- `gaussLaw` is symmetric under `x ↦ -x`. -/
theorem integral_gaussLaw_neg {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    ∫ x, f (-x) ∂gaussLaw = ∫ x, f x ∂gaussLaw := by
  have hmap : gaussLaw.map (fun x : ℝ × ℝ => -x) = gaussLaw := by
    unfold gaussLaw
    have : (fun x : ℝ × ℝ => -x) = Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x) := by
      funext x
      rfl
    rw [this, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_neg,
      neg_zero]
  conv_rhs => rw [← hmap]
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]

/-! ## The swap -/

/-- **One Lindeberg swap** (§2). -/
theorem swap_bound {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ → ℂ} (hG : Continuous G)
    {H A B : Matrix (Fin n) (Fin n) ℂ} {a M : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hM : 0 ≤ M)
    (hent : ∀ φ : ℝ, Differentiable ℂ fun w : ℂ => G (H + w • slotDir A B (Real.cos φ, Real.sin φ)))
    (hb : ∀ (φ : ℝ) (w : ℂ), ‖G (H + w • slotDir A B (Real.cos φ, Real.sin φ)) - G H‖ ≤
      3 * Real.exp (4 * (a * ‖w‖)) * M) :
    ‖∫ x, G (H + slotDir A B x) ∂phaseLaw - ∫ x, G (H + slotDir A B x) ∂gaussLaw‖ ≤
      swapConst * a ^ 4 * M := by
  set V : ℝ → Matrix (Fin n) (Fin n) ℂ := fun θ => slotDir A B (Real.cos θ, Real.sin θ) with hV
  set h : ℝ × ℝ → ℂ := fun x => G (H + slotDir A B x) with hh
  -- the per-angle even part
  set σ : ℝ → ℝ → ℂ := fun θ ρ =>
    (G (H + (ρ : ℂ) • V θ) + G (H + (-(ρ : ℂ)) • V θ)) / 2 with hσ
  have hslot : Continuous (slotDir A B) := by
    unfold slotDir
    fun_prop
  have hVc : Continuous V := by
    rw [hV]
    exact hslot.comp (by fun_prop)
  have hcont : Continuous h := hG.comp (continuous_const.add hslot)
  have hpol : ∀ ρ θ : ℝ, h (ρ * Real.cos θ, ρ * Real.sin θ) = G (H + (ρ : ℂ) • V θ) := by
    intro ρ θ
    have e : ((ρ * Real.cos θ, ρ * Real.sin θ) : ℝ × ℝ) = ρ • (Real.cos θ, Real.sin θ) := by
      simp [Prod.smul_mk]
    simp only [hh, hV]
    rw [e, slotDir_smul]
  have hpol' : ∀ ρ θ : ℝ,
      h (-(ρ * Real.cos θ, ρ * Real.sin θ)) = G (H + (-(ρ : ℂ)) • V θ) := by
    intro ρ θ
    have e : -((ρ * Real.cos θ, ρ * Real.sin θ) : ℝ × ℝ) = (-ρ) • (Real.cos θ, Real.sin θ) := by
      simp [Prod.smul_mk]
    simp only [hh, hV]
    rw [e, slotDir_smul, Complex.ofReal_neg]
  -- growth bound
  have hgrow : ∀ θ (w : ℂ), ‖G (H + w • V θ)‖ ≤ ‖G H‖ + 3 * M * Real.exp (4 * ‖w‖) := by
    intro θ w
    have h1 := hb θ w
    have he : Real.exp (4 * (a * ‖w‖)) ≤ Real.exp (4 * ‖w‖) := by
      apply Real.exp_le_exp.2
      nlinarith [norm_nonneg w]
    calc ‖G (H + w • V θ)‖ = ‖G H + (G (H + w • V θ) - G H)‖ := by ring_nf
      _ ≤ ‖G H‖ + ‖G (H + w • V θ) - G H‖ := norm_add_le _ _
      _ ≤ ‖G H‖ + 3 * Real.exp (4 * (a * ‖w‖)) * M := by gcongr
      _ ≤ ‖G H‖ + 3 * M * Real.exp (4 * ‖w‖) := by
          have : 3 * Real.exp (4 * (a * ‖w‖)) * M ≤ 3 * Real.exp (4 * ‖w‖) * M := by gcongr
          linarith
  have hD : 0 ≤ 3 * M := by positivity
  have hbh : ∀ ρ θ : ℝ, 0 < ρ →
      ‖h (ρ * Real.cos θ, ρ * Real.sin θ)‖ ≤ ‖G H‖ + 3 * M * Real.exp (4 * ρ) := by
    intro ρ θ hρ
    rw [hpol]
    have := hgrow θ (ρ : ℂ)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at this
  have hbh' : ∀ ρ θ : ℝ, 0 < ρ →
      ‖(fun x => h (-x)) (ρ * Real.cos θ, ρ * Real.sin θ)‖ ≤
        ‖G H‖ + 3 * M * Real.exp (4 * ρ) := by
    intro ρ θ hρ
    simp only
    rw [hpol']
    have := hgrow θ (-(ρ : ℂ))
    rwa [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at this
  have hcont' : Continuous fun x : ℝ × ℝ => h (-x) := hcont.comp continuous_neg
  have hint : Integrable h gaussLaw := integrable_gaussLaw_of_polar (integrableOn_polar hcont hD hbh)
  have hint' : Integrable (fun x => h (-x)) gaussLaw :=
    integrable_gaussLaw_of_polar (integrableOn_polar hcont' hD hbh')
  -- the symmetrized function
  set hs : ℝ × ℝ → ℂ := fun x => (h x + h (-x)) / 2 with hhs
  have hscont : Continuous hs := (hcont.add hcont').div_const 2
  have hspol : ∀ ρ θ : ℝ, hs (ρ * Real.cos θ, ρ * Real.sin θ) = σ θ ρ := by
    intro ρ θ
    simp only [hhs, hσ]
    rw [hpol, hpol']
  have hbhs : ∀ ρ θ : ℝ, 0 < ρ →
      ‖hs (ρ * Real.cos θ, ρ * Real.sin θ)‖ ≤ ‖G H‖ + 3 * M * Real.exp (4 * ρ) := by
    intro ρ θ hρ
    simp only [hhs]
    rw [norm_div, Complex.norm_ofNat]
    have h1 := hbh ρ θ hρ
    have h2 := hbh' ρ θ hρ
    simp only at h2
    calc ‖h (ρ * Real.cos θ, ρ * Real.sin θ) + h (-(ρ * Real.cos θ, ρ * Real.sin θ))‖ / 2
        ≤ (‖h (ρ * Real.cos θ, ρ * Real.sin θ)‖ + ‖h (-(ρ * Real.cos θ, ρ * Real.sin θ))‖) / 2 := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ((‖G H‖ + 3 * M * Real.exp (4 * ρ)) + (‖G H‖ + 3 * M * Real.exp (4 * ρ))) / 2 := by
          gcongr
      _ = ‖G H‖ + 3 * M * Real.exp (4 * ρ) := by ring
  -- Gaussian side
  have hgauss_sym : ∫ x, h x ∂gaussLaw = ∫ x, hs x ∂gaussLaw := by
    simp only [hhs]
    rw [integral_div, integral_add hint hint', integral_gaussLaw_neg hcont]
    ring
  set T : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi with hT
  have hFint : IntegrableOn
      (fun p : ℝ × ℝ => radW p.1 • hs (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) T :=
    integrableOn_polar hscont hD hbhs
  have hFint' : Integrable
      (fun p : ℝ × ℝ => radW p.1 • hs (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hFint
  set J : ℝ → ℂ := fun θ => ∫ ρ in Ioi (0 : ℝ), radW ρ • σ θ ρ with hJ
  have hgauss : ∫ x, h x ∂gaussLaw = (2 * Real.pi)⁻¹ • ∫ θ in Ioo (-Real.pi) Real.pi, J θ := by
    rw [hgauss_sym, integral_gaussLaw_polar]
    congr 1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hFint']
    simp only [hspol, hJ]
  have hJint : IntegrableOn J (Ioo (-Real.pi) Real.pi) := by
    have := hFint'.integral_prod_right
    simp only [hspol] at this
    exact this
  -- phase side
  have hσc1 : Continuous fun θ => σ θ 1 := by
    simp only [hσ]
    fun_prop
  have hphase : ∫ x, h x ∂phaseLaw =
      (2 * Real.pi)⁻¹ • ∫ θ in Ioo (-Real.pi) Real.pi, σ θ 1 := by
    rw [integral_phaseLaw hcont]
    congr 1
    have e1 : ∫ θ in (-Real.pi)..Real.pi, h (Real.cos θ, Real.sin θ) =
        ∫ θ in (-Real.pi)..Real.pi, σ θ 1 := by
      have e2 : ∀ θ, σ θ 1 = (h (Real.cos θ, Real.sin θ) + h (-(Real.cos θ, Real.sin θ))) / 2 := by
        intro θ
        have := hspol 1 θ
        simp only [one_mul] at this
        rw [← this]
      simp_rw [e2]
      have hc1 : Continuous fun θ : ℝ => h (Real.cos θ, Real.sin θ) := by fun_prop
      have hc2 : Continuous fun θ : ℝ => h (-(Real.cos θ, Real.sin θ)) := by fun_prop
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral_circle_neg]
      ring
    rw [e1, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo]
  -- pointwise in the angle
  have hpt : ∀ θ : ℝ, ‖σ θ 1 - J θ‖ ≤ swapConst * a ^ 4 * M := by
    intro θ
    set φ : ℂ → ℂ := fun w => G (H + w • V θ) with hφ
    have hφ0 : φ 0 = G H := by simp [hφ]
    have hbφ : ∀ w : ℂ, ‖φ w - φ 0‖ ≤ 3 * Real.exp (4 * (a * ‖w‖)) * M := by
      intro w
      rw [hφ0]
      exact hb θ w
    have hT := MatrixAnalysis.even_taylor_bound (hent θ) ha hM hbφ
    have hσθc : Continuous (σ θ) := by
      simp only [hσ]
      fun_prop
    exact radial_bound hσθc ha1 hM hT
  -- assemble
  rw [hphase, hgauss, ← smul_sub, ← integral_sub (hσc1.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hJint, norm_smul]
  have hvol : volume.real (Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
    rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (-Real.pi) Real.pi)
    (f := fun θ => σ θ 1 - J θ) (C := swapConst * a ^ 4 * M) measure_Ioo_lt_top
    (fun θ _ => hpt θ)
  rw [hvol] at hle
  have hpi := Real.pi_pos
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in Ioo (-Real.pi) Real.pi, (σ θ 1 - J θ)‖
      ≤ (2 * Real.pi)⁻¹ * (swapConst * a ^ 4 * M * (2 * Real.pi)) := by gcongr
    _ = swapConst * a ^ 4 * M := by field_simp

end MellinAveraging.PlateauLindeberg

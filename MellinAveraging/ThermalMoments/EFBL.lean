import MellinAveraging.ThermalMoments.GUEMoment
import MellinAveraging.Inputs

/-!
# EFBL (`GUEInputs.mean`) and eq:momentbound for one GUE corner

* `gueInputs_mean`: for a random array `ev L : Ω → ℝ^L` whose rank-`L` corner has the GUE
  eigenvalue law (`P.map (ev L) = gueEigLaw L`), and real `β_a > 0`, the products of thermal traces
  `F_{B,L} = ∏_a Z_L(β_a)` (`EdgeBounds.edgeTrace` at `τ = β (2/log₂ L)^{2/3}`, the paper's eq:FBL)
  satisfy
    `|⟨F_{B,L}⟩ - m_B(log₂ L)| ≤ A (2 + log₂ L)^p L^{-2/3}` for all `L ≥ 1`,
  with `m_B = AiryExpansion.airyMomentB β` (paper eq:mB). This is verbatim the field
  `GUEInputs.mean` of `Inputs.lean` for this `F` and `m`.
* `gue_moment_bound`: eq:momentbound at complex temperature,
  `⟨|Z_N(τ)|^q⟩ ≤ q! e^e e^{q(q³+3q)/4} (Re τ)^{-3q/2}` for `0 < Re τ ≤ 1` (from
  `EdgeBounds.integral_gueEigDensity_mul_edgeTrace_pow_le` and `|Z(τ)| ≤ Z(Re τ)`).

Literature input: `Literature.OlverUniformEdge` only.
-/

open MeasureTheory ProbabilityTheory Finset Set

noncomputable section

namespace MellinAveraging.ThermalMoments

open MellinAveraging.Hermite (edgeKernel)

/-! ### Real temperatures: the project's Airy moment and GUE trace -/

theorem kernelMoment_airy_ofReal {n : ℕ} (τ : Fin n → ℝ) :
    kernelMoment Airy.airyKernel (fun a => (τ a : ℂ)) = (AiryExpansion.airyMoment τ : ℂ) := by
  unfold kernelMoment AiryExpansion.airyMoment
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold corrIntegralC AiryExpansion.corrIntegral
  rw [← integral_complex_ofReal, MeasureTheory.volume_pi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [kernelMatrix, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_exp,
    Complex.ofReal_sum]

theorem airyMomentB_eq_kernelMoment {n : ℕ} (β : Fin n → ℝ) (u : ℝ) :
    ((AiryExpansion.airyMomentB β u : ℝ) : ℂ) =
      kernelMoment Airy.airyKernel (fun a => paperTauC (β a) u) := by
  unfold AiryExpansion.airyMomentB
  rw [← kernelMoment_airy_ofReal]
  congr 1
  funext a
  simp [paperTauC]

theorem gueThermalMoment_ofReal (L : ℕ) {n : ℕ} (σ : Fin n → ℝ) :
    gueThermalMoment L (fun a => (σ a : ℂ)) =
      ((∫ x : Fin L → ℝ, EdgeBounds.gueEigDensity L x * ∏ a, EdgeBounds.edgeTrace L (σ a) x
        ∂(Measure.pi fun _ => volume) : ℝ) : ℂ) := by
  unfold gueThermalMoment
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [thermalTrace, EdgeBounds.edgeTrace, EdgeBounds.edgeWeight, Complex.ofReal_mul,
    Complex.ofReal_prod, Complex.ofReal_sum, Complex.ofReal_exp]
  congr 1
  refine prod_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  ring

theorem measurable_gueEigDensity (L : ℕ) : Measurable (EdgeBounds.gueEigDensity L) :=
  measurable_detDensity' (EdgeBounds.gueψ L) (EdgeBounds.gueψ_measurable L)

/-- Expectations over a GUE corner. -/
theorem integral_comp_ev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) (L : ℕ) (F : (Fin L → ℝ) → ℝ)
    (hF : Measurable F) :
    ∫ ω, F (ev L ω) ∂P = ∫ x, EdgeBounds.gueEigDensity L x * F x ∂(Measure.pi fun _ => volume) := by
  rw [← integral_map (hev L).aemeasurable hF.aestronglyMeasurable, hlaw L, EdgeBounds.gueEigLaw]
  have e : (fun x => ENNReal.ofReal (EdgeBounds.gueEigDensity L x)) =
      fun x => ((EdgeBounds.gueEigDensity L x).toNNReal : ENNReal) := rfl
  rw [e, integral_withDensity_eq_integral_smul (measurable_gueEigDensity L).real_toNNReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (EdgeBounds.gueEigDensity_nonneg L x)]

/-! ### EFBL -/

/-- **EFBL = eq:Amean = `GUEInputs.mean`.** -/
theorem gueInputs_mean (hO : Literature.OlverUniformEdge) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ a, 0 < β a) :
    ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => ∏ a, EdgeBounds.edgeTrace L (β a * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ)) (ev L ω)] -
          AiryExpansion.airyMomentB β (Real.logb 2 L)| ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3) := by
  -- temperature window
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = 1 / (1 + ∑ a, 1 / β a) := ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ a, 1 / β a := sum_nonneg fun a _ => (one_div_pos.2 (hβ a)).le
  have hb₀0 : 0 < b₀ := by rw [hb₀]; exact div_pos one_pos (by linarith)
  have hb₀le : ∀ a, b₀ ≤ β a := by
    intro a
    rw [hb₀, div_le_iff₀ (by linarith)]
    have h1 : 1 / β a ≤ ∑ a, 1 / β a :=
      Finset.single_le_sum (f := fun a => 1 / β a) (fun a _ => (one_div_pos.2 (hβ a)).le)
        (mem_univ a)
    have h2 : β a * (1 / β a) = 1 := mul_one_div_cancel (hβ a).ne'
    nlinarith [hβ a]
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = ∑ a, β a := ⟨_, rfl⟩
  have hb₁0 : 0 ≤ b₁ := by rw [hb₁]; exact sum_nonneg fun a _ => (hβ a).le
  have hb₁le : ∀ a, β a ≤ b₁ := fun a => by
    rw [hb₁]; exact Finset.single_le_sum (f := β) (fun a _ => (hβ a).le) (mem_univ a)
  obtain ⟨r₀, A, p, h⟩ := gueThermalMoment_sub_airy_le hO n hb₀0 hb₁0
  -- the moment and the Airy moment at rank `L`
  set E : ℕ → ℝ := fun L =>
    P[fun ω => ∏ a, EdgeBounds.edgeTrace L (β a * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ)) (ev L ω)]
    with hE
  set m : ℕ → ℝ := fun L => AiryExpansion.airyMomentB β (Real.logb 2 L) with hm
  set L₁ := max r₀ 2 with hL₁
  set Cfin : ℝ := ∑ L ∈ range L₁, |E L - m L| * (L : ℝ) ^ (2 / 3 : ℝ) with hCfin
  have hCfin0 : 0 ≤ Cfin := sum_nonneg fun L _ => mul_nonneg (abs_nonneg _) (by positivity)
  refine ⟨|A| + Cfin, p, fun L hL => ?_⟩
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hu0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hLR
  have hwp : 1 ≤ (2 + Real.logb 2 L) ^ p := one_le_pow₀ (by linarith)
  have hexp : (-(2 : ℝ) / 3) = -(2 / 3 : ℝ) := by ring
  rw [hexp]
  have hrp : 0 < (L : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  show |E L - m L| ≤ _
  by_cases hbig : L₁ ≤ L
  · have hr₀ : r₀ ≤ L := le_trans (le_max_left _ _) hbig
    have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hbig
    have hmain := h L hr₀ hL2 (fun a => (β a : ℂ)) fun a => by
      simp only [Complex.ofReal_re]; exact ⟨hb₀le a, hb₁le a⟩
    -- identify both sides
    have hEL : (E L : ℂ) = gueThermalMoment L (fun a => paperTauC (β a) (Real.logb 2 L)) := by
      have h1 : (fun a => paperTauC (β a) (Real.logb 2 L)) =
          fun a => ((β a * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) : ℝ) : ℂ) := by
        funext a; simp [paperTauC]
      rw [h1, gueThermalMoment_ofReal, hE]
      congr 1
      exact integral_comp_ev ev hev hlaw L _ (Finset.measurable_prod _ fun a _ =>
        EdgeBounds.measurable_edgeTrace L _)
    have hmL : (m L : ℂ) = kernelMoment Airy.airyKernel
        (fun a => paperTauC (β a) (Real.logb 2 L)) := airyMomentB_eq_kernelMoment β _
    have : |E L - m L| = ‖((E L : ℝ) : ℂ) - ((m L : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [this, hEL, hmL]
    refine hmain.trans ?_
    have hpos : 0 ≤ (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ)) :=
      mul_nonneg (by positivity) hrp.le
    calc A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ))
        = A * ((2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
      _ ≤ (|A| + Cfin) * ((2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) hpos
      _ = _ := by ring
  · -- finitely many small ranks
    rw [not_le] at hbig
    have hmem : L ∈ range L₁ := mem_range.2 hbig
    have hsingle : |E L - m L| * (L : ℝ) ^ (2 / 3 : ℝ) ≤ Cfin :=
      Finset.single_le_sum (f := fun L => |E L - m L| * (L : ℝ) ^ (2 / 3 : ℝ))
        (fun L _ => mul_nonneg (abs_nonneg _) (by positivity)) hmem
    have hinv : (L : ℝ) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hL0]; norm_num
    calc |E L - m L| = |E L - m L| * (L : ℝ) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (-(2 / 3 : ℝ)) := by
          rw [mul_assoc, hinv, mul_one]
      _ ≤ Cfin * (L : ℝ) ^ (-(2 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hsingle hrp.le
      _ ≤ (|A| + Cfin) * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hrp.le
          calc Cfin = Cfin * 1 := (mul_one _).symm
            _ ≤ (|A| + Cfin) * (2 + Real.logb 2 L) ^ p :=
                mul_le_mul (by linarith [abs_nonneg A]) hwp zero_le_one (by positivity)

/-! ### eq:momentbound at complex temperature -/

theorem norm_thermalTrace_le (N : ℕ) (τ : ℂ) (x : Fin N → ℝ) :
    ‖thermalTrace N τ x‖ ≤ EdgeBounds.edgeTrace N τ.re x := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.norm_exp, EdgeBounds.edgeWeight]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

theorem integrable_gueEigDensity_mul_edgeTrace_pow (N : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (q : ℕ) :
    Integrable (fun x => EdgeBounds.gueEigDensity N x * EdgeBounds.edgeTrace N σ x ^ q)
      (Measure.pi fun _ => volume) := by
  have h := (integrable_gueThermalMoment N (fun _ : Fin q => (σ : ℂ))
    (fun _ => by simpa using hσ)).norm
  refine h.congr (ae_of_all _ fun x => ?_)
  have hZ : thermalTrace N (σ : ℂ) x = ((EdgeBounds.edgeTrace N σ x : ℝ) : ℂ) := by
    simp only [thermalTrace, EdgeBounds.edgeTrace, EdgeBounds.edgeWeight, Complex.ofReal_sum,
      Complex.ofReal_exp]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring
  simp only [hZ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (EdgeBounds.gueEigDensity_nonneg N x),
    abs_of_nonneg (EdgeBounds.edgeTrace_nonneg N σ x)]

/-- **eq:momentbound for complex `τ`**: `⟨|Z_N(τ)|^q⟩ ≲ (Re τ)^{-3q/2}`, uniformly in `N` and
`Im τ`. -/
theorem gue_moment_bound (N : ℕ) (q : ℕ) (τ : ℂ) (hσ : 0 < τ.re) (hσ1 : τ.re ≤ 1) :
    ∫ x, EdgeBounds.gueEigDensity N x * ‖thermalTrace N τ x‖ ^ q ∂(Measure.pi fun _ => volume) ≤
      (q.factorial : ℝ) * Real.exp (Real.exp 1) * Real.exp (q * ((q : ℝ) ^ 3 / 4 + 3 * q / 4)) *
        (τ.re ^ (-(3 / 2 : ℝ))) ^ q := by
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg
    (EdgeBounds.gueEigDensity_nonneg N x) (by positivity))
    (integrable_gueEigDensity_mul_edgeTrace_pow N hσ.le q) (ae_of_all _ fun x => ?_)) ?_
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_thermalTrace_le N τ x) q)
      (EdgeBounds.gueEigDensity_nonneg N x)
  · exact EdgeBounds.integral_gueEigDensity_mul_edgeTrace_pow_le N hσ hσ1 q

end MellinAveraging.ThermalMoments

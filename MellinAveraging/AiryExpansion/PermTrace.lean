import MellinAveraging.Airy.TwoPoint

/-!
# Permutation traces of the Airy kernel as Gaussian integrals over the positive orthant

For a permutation `σ` of a finite index set `ι` and temperatures `τ_i > 0`, the permutation trace
`Tr_σ(τ) = ∫_{ℝ^ι} ∏_i e^{τ_i x_i} K(x_i, x_{σ i}) dx` (the term of `σ` in the determinantal
formula for the Airy correlation integrals) is

  `Tr_σ(τ) = (∏_i E(τ_i)) ∫_{t ∈ (0,∞)^ι} ∏_i P_{τ_i}(t_{σ⁻¹ i}, t_i) dt`,

with `E(τ) = e^{τ³/12}/(2√(πτ))` and `P_τ(a,b) = exp(−τ(a+b)/2 − (a−b)²/(4τ))`.
Proof: write `K(x_i, x_{σ i}) = ∫_0^∞ Ai(x_i + t_i) Ai(x_{σ i} + t_i) dt_i`, exchange the `x`- and
`t`-integrals (Fubini), and use the Laplace identity
`∫ e^{τx} Ai(x+a) Ai(x+b) dx = E(τ) P_τ(a,b)` in each coordinate `x_i`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real

namespace MellinAveraging.AiryExpansion

open MellinAveraging.Airy

/-- `E(τ) = e^{τ³/12} / (2 √(π τ))`. -/
def lapE (τ : ℝ) : ℝ := Real.exp (τ ^ 3 / 12) / (2 * √(π * τ))

/-- `P_τ(a, b) = exp(-τ (a + b)/2 - (a - b)²/(4τ))`. -/
def lapP (τ a b : ℝ) : ℝ := Real.exp (-(τ * (a + b) / 2) - (a - b) ^ 2 / (4 * τ))

theorem lapP_comm (τ a b : ℝ) : lapP τ a b = lapP τ b a := by
  unfold lapP; congr 1; ring

theorem lapE_pos {τ : ℝ} : 0 < lapE τ ∨ τ ≤ 0 := by
  rcases le_or_gt τ 0 with h | h
  · exact Or.inr h
  · left; unfold lapE; have : 0 < √(π * τ) := Real.sqrt_pos.mpr (by positivity)
    positivity

/-- **Laplace identity**: `∫ e^{τx} Ai(x+a) Ai(x+b) dx = E(τ) P_τ(a,b)` for `τ > 0`. -/
theorem integral_exp_mul_Ai_mul_Ai {τ : ℝ} (hτ : 0 < τ) (a b : ℝ) :
    ∫ x : ℝ, Real.exp (τ * x) * (Ai (x + a) * Ai (x + b)) = lapE τ * lapP τ a b := by
  have h := integral_exp_mul_Ai_shift hτ a (b - a)
  simp only [add_sub_cancel] at h
  rw [h]
  unfold lapE lapP
  rw [mul_div_assoc', div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

variable {ι : Type*} [Fintype ι]

/-- Integrand of the permutation trace `∫ ∏_i e^{τ_i x_i} K(x_i, x_{σ i}) dx`. -/
def permTraceIntegrand (σ : Equiv.Perm ι) (τ : ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∏ i, Real.exp (τ i * x i) * airyKernel (x i) (x (σ i))

/-- Permutation trace `Tr_σ(τ) = ∫_{ℝ^ι} ∏_i e^{τ_i x_i} K(x_i, x_{σ i}) dx`. -/
def permTrace (σ : Equiv.Perm ι) (τ : ι → ℝ) : ℝ := ∫ x, permTraceIntegrand σ τ x

/-- The Gaussian integrand on the orthant. -/
def orthantIntegrand (σ : Equiv.Perm ι) (τ : ι → ℝ) (t : ι → ℝ) : ℝ :=
  ∏ i, lapP (τ i) (t (σ.symm i)) (t i)

/-- The positive orthant `(0, ∞)^ι`. -/
def orthant (ι : Type*) : Set (ι → ℝ) := Set.univ.pi fun _ : ι => Ioi (0 : ℝ)

theorem measurableSet_orthant : MeasurableSet (orthant ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

/-- The joint integrand on `ℝ^ι × (0,∞)^ι`. -/
def jointIntegrand (σ : Equiv.Perm ι) (τ : ι → ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  ∏ i, Real.exp (τ i * p.1 i) * (Ai (p.1 i + p.2 i) * Ai (p.1 i + p.2 (σ.symm i)))

theorem continuous_jointIntegrand (σ : Equiv.Perm ι) (τ : ι → ℝ) :
    Continuous (jointIntegrand σ τ) := by
  unfold jointIntegrand
  refine continuous_finsetProd _ fun i _ => ?_
  have hA := continuous_Ai
  fun_prop

/-- Step 1: the kernel product as an orthant integral. -/
theorem permTraceIntegrand_eq (σ : Equiv.Perm ι) (τ : ι → ℝ) (x : ι → ℝ) :
    permTraceIntegrand σ τ x =
      ∫ t, jointIntegrand σ τ (x, t) ∂(volume.restrict (orthant ι)) := by
  have hμ : volume.restrict (orthant ι) = Measure.pi fun _ : ι => volume.restrict (Ioi (0:ℝ)) := by
    rw [orthant, volume_pi, Measure.restrict_pi_pi]
  rw [hμ]
  have e : ∀ t : ι → ℝ, jointIntegrand σ τ (x, t) =
      ∏ i, (Real.exp (τ i * x i) * (Ai (x i + t i) * Ai (x (σ i) + t i))) := by
    intro t
    unfold jointIntegrand
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
    congr 2
    exact (Equiv.prod_comp σ (fun j => Ai (x j + t (σ.symm j)))).symm.trans
      (by simp only [Equiv.symm_apply_apply])
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (f := fun i s => Real.exp (τ i * x i) *
    (Ai (x i + s) * Ai (x (σ i) + s)))]
  unfold permTraceIntegrand airyKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_const_mul]

/-- Step 2: the `x`-integral of the joint integrand. -/
theorem integral_jointIntegrand_fst (σ : Equiv.Perm ι) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    (t : ι → ℝ) :
    ∫ x, jointIntegrand σ τ (x, t) = (∏ i, lapE (τ i)) * orthantIntegrand σ τ t := by
  unfold jointIntegrand orthantIntegrand
  simp only
  rw [integral_fintype_prod_volume_eq_prod (f := fun i y => Real.exp (τ i * y) *
    (Ai (y + t i) * Ai (y + t (σ.symm i))))]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_exp_mul_Ai_mul_Ai (hτ i), lapP_comm]

/-- The dominating function `X(x) T(t)`. -/
theorem jointIntegrand_bound (σ : Equiv.Perm ι) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    ∃ B : ι → ℝ, (∀ i, 0 ≤ B i) ∧ ∀ (x t : ι → ℝ), (∀ i, 0 ≤ t i) →
      |jointIntegrand σ τ (x, t)| ≤
        (∏ i, B i * Real.exp (-(τ i / 2 * |x i|))) *
          ∏ i, Real.exp (-((τ i + τ (σ i)) / 4 * t i)) := by
  choose B hB0 hB using fun i => exp_mul_Ai_mul_Ai_bound (hτ i)
  refine ⟨B, hB0, fun x t ht => ?_⟩
  unfold jointIntegrand
  simp only
  rw [Finset.abs_prod]
  have h1 : ∀ i, |Real.exp (τ i * x i) * (Ai (x i + t i) * Ai (x i + t (σ.symm i)))| ≤
      (B i * Real.exp (-(τ i / 2 * |x i|))) *
        (Real.exp (-(τ i / 4 * t i)) * Real.exp (-(τ i / 4 * t (σ.symm i)))) := by
    intro i
    refine (hB i (x i) (t i) (t (σ.symm i)) (ht i) (ht _)).trans (le_of_eq ?_)
    rw [← Real.exp_add]; ring_nf
  calc ∏ i, |Real.exp (τ i * x i) * (Ai (x i + t i) * Ai (x i + t (σ.symm i)))|
      ≤ ∏ i, ((B i * Real.exp (-(τ i / 2 * |x i|))) *
          (Real.exp (-(τ i / 4 * t i)) * Real.exp (-(τ i / 4 * t (σ.symm i))))) :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => h1 i
    _ = (∏ i, B i * Real.exp (-(τ i / 2 * |x i|))) *
          ∏ i, Real.exp (-((τ i + τ (σ i)) / 4 * t i)) := by
        have hre : ∏ i, Real.exp (-(τ i / 4 * t (σ.symm i))) =
            ∏ i, Real.exp (-(τ (σ i) / 4 * t i)) := by
          rw [← Equiv.prod_comp σ (fun j => Real.exp (-(τ j / 4 * t (σ.symm j))))]
          simp only [Equiv.symm_apply_apply]
        have hT : ∏ i, (Real.exp (-(τ i / 4 * t i)) * Real.exp (-(τ i / 4 * t (σ.symm i)))) =
            ∏ i, Real.exp (-((τ i + τ (σ i)) / 4 * t i)) := by
          rw [Finset.prod_mul_distrib, hre, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Real.exp_add]; ring_nf
        rw [Finset.prod_mul_distrib, hT]

/-- **Fubini integrability** of the joint integrand on `ℝ^ι × (0,∞)^ι`. -/
theorem integrable_jointIntegrand (σ : Equiv.Perm ι) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    Integrable (jointIntegrand σ τ) (volume.prod (volume.restrict (orthant ι))) := by
  obtain ⟨B, hB0, hB⟩ := jointIntegrand_bound σ hτ
  have hX : Integrable (fun x : ι → ℝ => ∏ i, B i * Real.exp (-(τ i / 2 * |x i|))) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun i y => B i * Real.exp (-(τ i / 2 * |y|)))
      fun i => (integrable_exp_neg_mul_abs (by linarith [hτ i])).const_mul _
  have hT : Integrable (fun t : ι → ℝ => ∏ i, Real.exp (-((τ i + τ (σ i)) / 4 * t i)))
      (volume.restrict (orthant ι)) := by
    have hμ : volume.restrict (orthant ι) =
        Measure.pi fun _ : ι => volume.restrict (Ioi (0:ℝ)) := by
      rw [orthant, volume_pi, Measure.restrict_pi_pi]
    rw [hμ]
    refine Integrable.fintype_prod (f := fun i y => Real.exp (-((τ i + τ (σ i)) / 4 * y)))
      fun i => ?_
    have hc : 0 < (τ i + τ (σ i)) / 4 := by linarith [hτ i, hτ (σ i)]
    have := exp_neg_integrableOn_Ioi 0 hc
    simp only [neg_mul] at this
    exact this
  refine (hX.mul_prod hT).mono' (continuous_jointIntegrand σ τ).aestronglyMeasurable ?_
  have hae : ∀ᵐ p ∂((volume : Measure (ι → ℝ)).prod (volume.restrict (orthant ι))),
      p.2 ∈ orthant ι :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_orthant)
  filter_upwards [hae] with p hp
  rw [Real.norm_eq_abs]
  exact hB p.1 p.2 fun i => le_of_lt (hp i (Set.mem_univ i))

theorem integrable_permTraceIntegrand (σ : Equiv.Perm ι) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    Integrable (permTraceIntegrand σ τ) := by
  have h := (integrable_jointIntegrand σ hτ).integral_prod_left
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact (permTraceIntegrand_eq σ τ x).symm

theorem integrableOn_orthantIntegrand (σ : Equiv.Perm ι) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    IntegrableOn (orthantIntegrand σ τ) (orthant ι) := by
  have h := (integrable_jointIntegrand σ hτ).integral_prod_right
  have hC : 0 < ∏ i, lapE (τ i) := Finset.prod_pos fun i _ => by
    rcases lapE_pos (τ := τ i) with h | h
    · exact h
    · exact absurd (hτ i) (not_lt.mpr h)
  have h2 := h.const_mul (∏ i, lapE (τ i))⁻¹
  refine h2.congr (Eventually.of_forall fun t => ?_)
  simp only
  rw [integral_jointIntegrand_fst σ hτ t, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]

/-- **Permutation trace as an orthant Gaussian integral.** -/
theorem permTrace_eq_orthant (σ : Equiv.Perm ι) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    permTrace σ τ = (∏ i, lapE (τ i)) * ∫ t in orthant ι, orthantIntegrand σ τ t := by
  unfold permTrace
  simp_rw [permTraceIntegrand_eq σ τ]
  have hswap := integral_integral_swap (f := fun x t => jointIntegrand σ τ (x, t))
    (μ := volume) (ν := volume.restrict (orthant ι)) (integrable_jointIntegrand σ hτ)
  rw [hswap]
  simp_rw [integral_jointIntegrand_fst σ hτ]
  rw [integral_const_mul]

end MellinAveraging.AiryExpansion

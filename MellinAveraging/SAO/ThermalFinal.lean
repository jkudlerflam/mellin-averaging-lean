import Mathlib
import MellinAveraging.SAO.ThermalUI
import MellinAveraging.SAO.Weyl

/-!
# Thermal moments of the paper's matrix: final form

`tendsto_paper_thermal_final`: the thermal moments `E ∏_a Tr e^{-t_a L^{1/6}(2√L - G_L)}` of the
paper's matrix converge to `E ∏_a Tr U(2 t_a)`, using only the two Gorin–Shkolnikov citations
(`GSThermalCoupling`: GS Corollary 2.10 in coupling form; `GSEvenMomentBound`: GS Theorem 2.8 /
Remark 4.21). The former hypotheses are now proved:
* measurability of the eigenvalue maps — Weyl's inequality (`measurable_edgeEigen_comp`);
* integrability of the limit — Fatou with the uniform second-moment bound
  (`integrable_of_tendsto_ae_of_bdd`, `thermalProd_sq_bound`);
* uniform integrability — `thermalProd_sq_bound` (file `ThermalUI`).
`tendsto_paper_thermal_onePoint_final` adds the cited SAO₂ ↔ Airy identification
`E Tr U(2t) = e^{t³/12}/(2√π t^{3/2})` for the one-point value.
-/

open MeasureTheory Filter Finset Real
open scoped Topology

namespace MellinAveraging.SAO

noncomputable section

/-- **Fatou**: an a.e. limit of nonnegative functions whose integrals are eventually bounded is
integrable. -/
lemma integrable_of_tendsto_ae_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) (hXm : ∀ L, AEStronglyMeasurable (X L) P)
    (hX0 : ∀ L ω, 0 ≤ X L ω) (hconv : ∀ᵐ ω ∂P, Tendsto (fun L => X L ω) atTop (𝓝 (Y ω)))
    {B : ℝ} (hB : ∀ᶠ L in atTop, Integrable (X L) P ∧ ∫ ω, X L ω ∂P ≤ B) :
    Integrable Y P := by
  have hYm : AEStronglyMeasurable Y P := aestronglyMeasurable_of_tendsto_ae atTop hXm hconv
  have h1 := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1) hXm Y hYm hconv
  have hev : ∀ᶠ L in atTop, eLpNorm (X L) 1 P ≤ ENNReal.ofReal B := by
    filter_upwards [hB] with L hL
    rw [eLpNorm_one_eq_lintegral_enorm (hXm L), ← ofReal_integral_norm_eq_lintegral_enorm hL.1]
    apply ENNReal.ofReal_le_ofReal
    have : ∫ ω, ‖X L ω‖ ∂P = ∫ ω, X L ω ∂P := by
      congr 1; ext ω; rw [Real.norm_eq_abs, abs_of_nonneg (hX0 L ω)]
    rw [this]; exact hL.2
  have h2 : atTop.liminf (fun L => eLpNorm (X L) 1 P) ≤ ENNReal.ofReal B :=
    liminf_le_of_frequently_le' hev.frequently
  refine ⟨hYm, ?_⟩
  unfold HasFiniteIntegral
  rw [← eLpNorm_one_eq_lintegral_enorm hYm]
  exact lt_of_le_of_lt (h1.trans h2) ENNReal.ofReal_lt_top

/-- **Thermal moments of the paper's matrix converge to those of the stochastic Airy
semigroup**, from the two Gorin–Shkolnikov citations only:
`E ∏_a Tr e^{-t_a L^{1/6}(2√L - G_L)} → E ∏_a Tr U(2 t_a)` for all `t_a > 0`. -/
theorem tendsto_paper_thermal_final {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ∀ L : ℕ, Ω → (Fin L → ℝ)} {m : ℕ} {t : Fin m → ℝ}
    {Tr : Fin m → Ω → ℝ} (hGS : GSThermalCoupling P A t Tr) (hmom : GSEvenMomentBound P A)
    (ht : ∀ a, 0 < t a) :
    Tendsto (fun L => ∫ ω, thermalProd t (edgeEigen L (A L ω)) L ∂P) atTop
      (𝓝 (∫ ω, ∏ a, Tr a ω ∂P)) := by
  have hξm := measurable_edgeEigen_comp hGS.1
  have hmeasX : ∀ L, Measurable fun ω => thermalProd t (edgeEigen L (A L ω)) L := fun L =>
    Finset.measurable_prod _ fun a _ => measurable_thermalSum hξm (t a) L
  obtain ⟨K, hK⟩ := thermalProd_sq_bound hGS.1 hGS.2.1 hξm hmom t ht
  have hall : ∀ᵐ ω ∂P, ∀ a, Tendsto (fun L => thermalSum (t a) (edgeEigen L (A L ω)) L)
      atTop (𝓝 (Tr a ω)) := ae_all_iff.mpr hGS.2.2
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun L => thermalProd t (edgeEigen L (A L ω)) L) atTop
      (𝓝 (∏ a, Tr a ω)) := by
    filter_upwards [hall] with ω hω
    exact tendsto_finsetProd _ fun a _ => hω a
  have hint : Integrable (fun ω => ∏ a, Tr a ω) P := by
    refine integrable_of_tendsto_ae_of_bdd (fun L ω => thermalProd t (edgeEigen L (A L ω)) L)
      _ (fun L => (hmeasX L).aestronglyMeasurable) (fun L ω => thermalProd_nonneg _ _ _) hconv
      (B := K + 1) ?_
    filter_upwards [hK] with L hL
    obtain ⟨hX, hsq, hKL⟩ := hL
    refine ⟨hX, ?_⟩
    have hsq1 : Integrable (fun ω => thermalProd t (edgeEigen L (A L ω)) L ^ 2 + 1) P :=
      hsq.add (integrable_const 1)
    calc ∫ ω, thermalProd t (edgeEigen L (A L ω)) L ∂P
        ≤ ∫ ω, (thermalProd t (edgeEigen L (A L ω)) L ^ 2 + 1) ∂P :=
          integral_mono hX hsq1 fun ω => by
            nlinarith [sq_nonneg (thermalProd t (edgeEigen L (A L ω)) L - 1)]
      _ = ∫ ω, thermalProd t (edgeEigen L (A L ω)) L ^ 2 ∂P + 1 := by
          rw [integral_add hsq (integrable_const 1)]; simp
      _ ≤ K + 1 := by linarith
  exact tendsto_paper_thermal_GS' hGS hmom hξm ht hint

/-- **One-point thermal moment → Airy one-point Laplace transform.** From the Gorin–Shkolnikov
citations and the cited identification `E Tr U(2t) = e^{t³/12}/(2√π t^{3/2})` (β = 2: the SAO
spectrum is the Airy₂ point process with the sign flipped):
`E Tr e^{-t L^{1/6}(2√L - G_L)} → e^{t³/12}/(2√π t^{3/2})`. -/
theorem tendsto_paper_thermal_onePoint_final {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ∀ L : ℕ, Ω → (Fin L → ℝ)} {t : ℝ} {Tr : Ω → ℝ}
    (hGS : GSThermalCoupling P A (fun _ : Fin 1 => t) (fun _ => Tr))
    (hmom : GSEvenMomentBound P A) (ht : 0 < t)
    (hAiry : ∫ ω, Tr ω ∂P = airyOnePoint t) :
    Tendsto (fun L => ∫ ω, thermalSum t (edgeEigen L (A L ω)) L ∂P) atTop
      (𝓝 (airyOnePoint t)) := by
  have h := tendsto_paper_thermal_final hGS hmom (fun _ => ht)
  rw [← hAiry]
  simpa [thermalProd] using h

end

end MellinAveraging.SAO

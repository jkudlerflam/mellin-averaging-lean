import MellinAveraging.Defect.Mean.Defs
import MellinAveraging.AiryExpansion.OnePoint
import MellinAveraging.Airy.Cylinder
import MellinAveraging.PlateauDefect3

/-!
# The one-corner means entering the §6 pair: `Z_L(β₁)` and the moving corner `Z_{r_μ(L)}(β₂)`

* `airyMomentB_single`: `m_{\{β\}}(u) = airyMomentB ![β] u` is the Airy disk `airyDisk β u`
  (`= u/(4√π β^{3/2}) e^{β³/(3u²)}`, `Airy.airyDisk_eq`); hence `airyInputs_airyMomentB_single`.
* `abs_airyMomentB_single_le`: `|m_{\{β\}}(u)| ≤ C u` for `u ≥ 1`.
* `mean_corner`: `|⟨Z_L(β)⟩ - m_{\{β\}}(u_L)| ≤ A (2+u_L)^p L^{-2/3}` (EFBL, `ThermalMoments.gueInputs_mean`).
* `mean_moving_corner`: `|⟨Z_{L-k_μ(L)}(β)⟩ - m_{\{β\}}(u_L)| ≤ A (2+u_L)^p L^{-1/3}`
  (`PlateauDefect.mean_shifted_corner`).
Input: `Literature.OlverUniformEdge` and the GUE law of each corner.
-/

open MeasureTheory ProbabilityTheory Real
open MellinAveraging.Literature

noncomputable section

namespace MellinAveraging.Defect.Mean

/-- A one-point correlation integral of the Airy kernel. -/
theorem corrIntegral_unique {ι : Type*} [hF : Fintype ι] [DecidableEq ι] [Unique ι] (τ : ι → ℝ) :
    AiryExpansion.corrIntegral τ = ∫ x : ℝ, Real.exp (τ default * x) * Airy.airyKernel x x := by
  obtain rfl : hF = Unique.fintype := Subsingleton.elim _ _
  unfold AiryExpansion.corrIntegral
  have h := ((volume_preserving_funUnique ι ℝ).symm).integral_comp'
    (fun y : ι → ℝ => (∏ i, Real.exp (τ i * y i)) *
      (Matrix.of fun i j => Airy.airyKernel (y i) (y j)).det)
  refine Eq.trans h.symm ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [Matrix.det_unique]

/-- The one-boundary Airy moment is the Airy disk. -/
theorem airyMomentB_single (β u : ℝ) :
    AiryExpansion.airyMomentB ![β] u = Airy.airyDisk β u := by
  rw [Airy.airyDisk_eq_integral]
  unfold AiryExpansion.airyMomentB AiryExpansion.airyMoment
  have hat : IsAtom (Finset.univ : Finset (Fin 1)) := by
    rw [Finset.univ_unique]; exact Finset.isAtom_singleton _
  let _ : Unique (Finpartition (Finset.univ : Finset (Fin 1))) :=
    hat.uniqueFinpartition (P := Finpartition.indiscrete hat.1)
  rw [Fintype.sum_unique]
  set P₀ := (default : Finpartition (Finset.univ : Finset (Fin 1)))
  have hmem : Finset.univ ∈ P₀.parts := by
    obtain ⟨c, hc⟩ := P₀.parts_nonempty hat.1
    have := (hat.le_iff.mp (P₀.le hc)).resolve_left (P₀.ne_bot hc)
    rwa [this] at hc
  let _ : Unique {b // b ∈ P₀.parts} :=
    { default := ⟨Finset.univ, hmem⟩
      uniq := fun b => Subtype.ext ((hat.le_iff.mp (P₀.le b.2)).resolve_left (P₀.ne_bot b.2)) }
  rw [corrIntegral_unique]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hval : ((default : {b // b ∈ P₀.parts})).1 = Finset.univ := rfl
  simp only [hval, Fin.sum_univ_one, Matrix.cons_val_zero]

/-- `AiryInputs` for the one-boundary Airy moment. -/
theorem airyInputs_airyMomentB_single {β : ℝ} (hβ : 0 < β) :
    AiryInputs (AiryExpansion.airyMomentB ![β]) 1
      (AiryExpansion.expCoeff (AiryExpansion.diskPhi β) 1) :=
  PlateauDefect.airyInputs_congr (AiryExpansion.airyInputs_airyDisk hβ)
    (fun u _ => airyMomentB_single β u)

/-- `|m_{\{β\}}(u)| ≤ C u` for `u ≥ 1`. -/
theorem abs_airyMomentB_single_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u → |AiryExpansion.airyMomentB ![β] u| ≤ C * u := by
  refine ⟨1 / (4 * √π * β ^ ((3 : ℝ) / 2)) * Real.exp (β ^ 3 / 3), by positivity,
    fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  rw [airyMomentB_single, Airy.airyDisk_eq hβ hu0, abs_of_nonneg (by positivity)]
  have he : Real.exp (β ^ 3 / (3 * u ^ 2)) ≤ Real.exp (β ^ 3 / 3) := by
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    nlinarith
  calc u / (4 * √π * β ^ ((3 : ℝ) / 2)) * Real.exp (β ^ 3 / (3 * u ^ 2))
      ≤ u / (4 * √π * β ^ ((3 : ℝ) / 2)) * Real.exp (β ^ 3 / 3) := by gcongr
    _ = _ := by ring

/-- **EFBL for one thermal trace**: `|⟨Z_L(β)⟩ - m_{\{β\}}(u_L)| ≤ A (2+u_L)^p L^{-2/3}`. -/
theorem mean_corner (hO : OlverUniformEdge) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) {β : ℝ} (hβ : 0 < β) :
    ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => EdgeBounds.edgeTrace L (EdgeBounds.paperTau β L) (ev L ω)] -
          AiryExpansion.airyMomentB ![β] (Real.logb 2 L)| ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3) := by
  obtain ⟨A, p, h⟩ := ThermalMoments.gueInputs_mean hO ev hev hlaw ![β] (fun a => by
    fin_cases a; simpa using hβ)
  refine ⟨A, p, fun L hL => ?_⟩
  have := h L hL
  simpa [Fin.prod_univ_one, EdgeBounds.paperTau] using this

/-- **The moving corner**: `|⟨Z_{L-k_μ(L)}(β)⟩ - m_{\{β\}}(u_L)| ≤ A (2+u_L)^p L^{-1/3}`. -/
theorem mean_moving_corner (hO : OlverUniformEdge) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 ≤ μ) :
    ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => EdgeBounds.edgeTrace (L - PlateauDefect.kMu μ L)
            (EdgeBounds.paperTau β (L - PlateauDefect.kMu μ L)) (ev (L - PlateauDefect.kMu μ L) ω)] -
          AiryExpansion.airyMomentB ![β] (Real.logb 2 L)| ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ)) :=
  PlateauDefect.mean_shifted_corner (G := fun ω n =>
      EdgeBounds.edgeTrace n (EdgeBounds.paperTau β n) (ev n ω)) hμ
    (mean_corner hO ev hev hlaw hβ) (airyInputs_airyMomentB_single hβ)

end MellinAveraging.Defect.Mean

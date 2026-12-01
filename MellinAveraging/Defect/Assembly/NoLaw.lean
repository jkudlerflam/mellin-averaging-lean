import MellinAveraging.Audit.Quad.Headline
import MellinAveraging.Audit.Olver
import MellinAveraging.Defect.Mean.Pair
import MellinAveraging.Defect.Moment.GUE

/-!
# §6 assembly, step 1: the one-corner inputs and the mean (6.9) without `hlaw`

`Audit/Quad/NoLaw.lean` removes the exact one-level law `hlaw : P.map (ev L) = gueEigLaw L` from the
§6 *covariance* theorems. The remaining inputs of `Defect.defect_genus_from_GUE_explicit` are

* the one-corner inputs `hG₁`, `hG₂` (`GUEInputs` for `L ↦ Z_L(β_i)`, as in §3), and
* the moving-rank mean, paper eq. (6.9) (`Defect.Mean.mean_pair`),

both proved in the repository under `hlaw`. Here they are transferred to an arbitrary labelling of
the array by the same method as `NoLaw.lean`: `exists_gueArray_law` (from Weyl) gives one array
`(Ω₀, P₀, ev₀)` with `hlaw` and all pair laws; a measurable function of the eigenvalue vectors of
two corners that is symmetric in each vector has the same law under any two arrays with the pair
law (`Audit.Quad.map_pair_eq_of_symm`). Means and second moments depend only on the law
(`integral_eq_of_map_eq`, `memLp_two_of_map_eq`), covariances are transferred by
`Audit.Quad.cov_gueThermalProduct_eq`, and almost-sure growth by
`Audit.Quad.gueThermalProduct_growth_noLaw` (symmetrization).

## Results

* `gueInputs_noLaw`: `GUEInputs P (gueThermalProduct ev β) (airyMomentB β)` from Weyl, the
  two-level JN theorem, Olver (now proved, `Audit.olverUniformEdge`) and the pair laws.
* `mean_pair_noLaw`: eq. (6.9) for any labelling.
* `defect_genus_log2_cited`: `Defect.defect_genus_from_GUE_explicit` for the corners of a GUE array
  with **only** `AGZTheorem252GUE` and `JNTheorem13MultiSeries` as cited inputs and the array
  model (`CornerPairLaw`, `CornerQuadLaw`), in the `log₂` convention of the formalization.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MellinAveraging.Literature MellinAveraging.Minors MellinAveraging.PlateauDefect
open MellinAveraging.Defect.Cov MellinAveraging.Audit MellinAveraging.Audit.Quad

noncomputable section

namespace MellinAveraging.Defect.Assembly

/-! ## Laws, means and second moments of thermal products in two arrays -/

section Transfer

variable {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω}
  {P₀ : Measure Ω₀} {ev : (L : ℕ) → Ω → (Fin L → ℝ)} {ev₀ : (L : ℕ) → Ω₀ → (Fin L → ℝ)}

/-- Means depend only on the law. -/
theorem integral_eq_of_map_eq {X : Ω → ℝ} {X₀ : Ω₀ → ℝ} (hX : Measurable X)
    (hX₀ : Measurable X₀) (h : P.map X = P₀.map X₀) : ∫ ω, X ω ∂P = ∫ ω, X₀ ω ∂P₀ :=
  calc ∫ ω, X ω ∂P = ∫ y, y ∂(P.map X) :=
        (integral_map (f := fun y : ℝ => y) hX.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ y, y ∂(P₀.map X₀) := by rw [h]
    _ = ∫ ω, X₀ ω ∂P₀ := integral_map (f := fun y : ℝ => y) hX₀.aemeasurable aestronglyMeasurable_id

/-- Second moments depend only on the law. -/
theorem memLp_two_of_map_eq {X : Ω → ℝ} {X₀ : Ω₀ → ℝ} (hX : Measurable X)
    (hX₀ : Measurable X₀) (h : P.map X = P₀.map X₀) (h₀ : MemLp X₀ 2 P₀) : MemLp X 2 P := by
  have h1 : MemLp (fun y : ℝ => y) 2 (P₀.map X₀) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX₀.aemeasurable).2 h₀
  rw [← h] at h1
  exact (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).1 h1

/-- **One corner**: two arrays with the diagonal pair law give the thermal products of the rank-`L`
corner the same law. -/
theorem map_gueThermalProduct_eq (hev : ∀ L, Measurable (ev L)) (hev₀ : ∀ L, Measurable (ev₀ L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hpair₀ : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P₀ h (ev₀ L') (ev₀ L))
    {n : ℕ} (β : Fin n → ℝ) (L : ℕ) :
    P.map (fun ω => gueThermalProduct ev β ω L) =
      P₀.map (fun ω => gueThermalProduct ev₀ β ω L) :=
  map_pair_eq_of_symm le_rfl (hev L) (hev L) (hev₀ L) (hev₀ L) (hpair L L le_rfl)
    (hpair₀ L L le_rfl) (fun p : (Fin L → ℝ) × (Fin L → ℝ) => thermal β L p.2)
    ((measurable_thermal β L).comp measurable_snd)
    (fun x y σ τ => by simp only [thermal_comp_perm])

/-- **Two corners**: for `b ≤ a`, two arrays with the pair law at `(b, a)` give
`Z_a(β) Z_b(β')` the same law. -/
theorem map_mul_gueThermalProduct_eq (hev : ∀ L, Measurable (ev L))
    (hev₀ : ∀ L, Measurable (ev₀ L)) {a b : ℕ} (h : b ≤ a)
    (hP : CornerPairLaw P h (ev b) (ev a)) (hP₀ : CornerPairLaw P₀ h (ev₀ b) (ev₀ a))
    {n m : ℕ} (β : Fin n → ℝ) (β' : Fin m → ℝ) :
    P.map (fun ω => gueThermalProduct ev β ω a * gueThermalProduct ev β' ω b) =
      P₀.map (fun ω => gueThermalProduct ev₀ β ω a * gueThermalProduct ev₀ β' ω b) :=
  map_pair_eq_of_symm h (hev b) (hev a) (hev₀ b) (hev₀ a) hP hP₀
    (fun p : (Fin b → ℝ) × (Fin a → ℝ) => thermal β a p.2 * thermal β' b p.1)
    (((measurable_thermal β a).comp measurable_snd).mul
      ((measurable_thermal β' b).comp measurable_fst))
    (fun x y σ τ => by simp only [thermal_comp_perm])

end Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_gueThermalProduct {ev : (L : ℕ) → Ω → (Fin L → ℝ)}
    (hev : ∀ L, Measurable (ev L)) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) :
    Measurable fun ω => gueThermalProduct ev β ω L :=
  (measurable_thermal β L).comp (hev L)

/-! ## The one-corner inputs without `hlaw` -/

/-- **`GUEInputs` for `F_{B,L} = ∏_{a∈B} Z_L(β_a)` without `hlaw`** (§3 inputs `hG₁`, `hG₂` of
§6): from the Weyl formula, the two-level JN theorem, Olver's uniform edge asymptotics and the pair
laws of the array, for any measurable labelling `ev`. -/
theorem gueInputs_noLaw (hW : WeylGUEEigenvalueDensity) (hJN : JohanssonNordenstamGUEMinors)
    (hO : OlverUniformEdge) [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    GUEInputs P (gueThermalProduct ev β) (AiryExpansion.airyMomentB β) := by
  obtain ⟨Ω₀, _, P₀, hP₀, ev₀, hev₀, hlaw₀, hpair₀, -⟩ := exists_gueArray_law hW
  have h₀ : GUEInputs P₀ (gueThermalProduct ev₀ β) (AiryExpansion.airyMomentB β) :=
    gueInputs_of_far hO ev₀ hev₀ hlaw₀ β hβ
      (hfar_gueThermalProduct_of_JN hJN ev₀ hev₀ hlaw₀ hpair₀ β hβ)
  have hm := measurable_gueThermalProduct hev β
  have hm₀ := measurable_gueThermalProduct hev₀ β
  have hmap := map_gueThermalProduct_eq hev hev₀ hpair hpair₀ β
  refine ⟨fun L => memLp_two_of_map_eq (hm L) (hm₀ L) (hmap L) (h₀.memLp L), ?_, ?_,
    gueThermalProduct_growth_noLaw hW ev hev hpair β hβ⟩
  · obtain ⟨A, p, hA, h⟩ := h₀.cov
    refine ⟨A, p, hA, fun L L' h1 h2 h3 => ?_⟩
    rw [cov_gueThermalProduct_eq hev hev₀ hpair hpair₀ β β L L']
    exact h L L' h1 h2 h3
  · obtain ⟨A, p, h⟩ := h₀.mean
    refine ⟨A, p, fun L hL => ?_⟩
    rw [integral_eq_of_map_eq (hm L) (hm₀ L) (hmap L)]
    exact h L hL

/-- `fun _ : Fin 1 => β` is `![β]`. -/
theorem const_fin_one_eq (β : ℝ) : (fun _ : Fin 1 => β) = ![β] := by
  funext i; fin_cases i; rfl

/-- The one-corner input of §6 in the form taken by `Defect.defect_genus_from_GUE_explicit`. -/
theorem gueInputs_one_noLaw (hW : WeylGUEEigenvalueDensity) (hJN : JohanssonNordenstamGUEMinors)
    (hO : OlverUniformEdge) [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {β : ℝ} (hβ : 0 < β) :
    GUEInputs P (fun ω L => gueThermalProduct ev (fun _ : Fin 1 => β) ω L)
      (AiryExpansion.airyMomentB ![β]) := by
  have h := gueInputs_noLaw hW hJN hO ev hev hpair (fun _ : Fin 1 => β) (fun _ => hβ)
  rw [const_fin_one_eq β] at h ⊢
  exact h

/-! ## The moving-rank mean (6.9) without `hlaw` -/

/-- **Paper eq. (6.9) for any labelling of the array**:
`|⟨Z_L(β₁) Z_{L-k_μ(L)}(β₂)⟩ - m_μ(u_L)| ≤ A (2 + u_L)^p L^{-1/3}` (`u_L = log₂ L`,
`m_μ = pairMoment β₁ β₂ μ`), from Weyl, JN, Olver and the pair laws. -/
theorem mean_pair_noLaw (hW : WeylGUEEigenvalueDensity) (hJN : JohanssonNordenstamGUEMinors)
    (hO : OlverUniformEdge) [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 < μ) :
    ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
          gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L)] -
          pairMoment β₁ β₂ μ (Real.logb 2 L)|
        ≤ A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨Ω₀, _, P₀, hP₀, ev₀, hev₀, hlaw₀, hpair₀, -⟩ := exists_gueArray_law hW
  obtain ⟨A, p, h⟩ := Mean.mean_pair hJN hO ev₀ hev₀ hlaw₀ hpair₀ hβ₁ hβ₂ hμ
  refine ⟨A, p, fun L hL => ?_⟩
  have hb : L - kMu μ L ≤ L := Nat.sub_le _ _
  have hmap := map_mul_gueThermalProduct_eq hev hev₀ hb (hpair _ _ hb) (hpair₀ _ _ hb)
    (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂)
  have hX : Measurable fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
      gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L) :=
    (measurable_gueThermalProduct hev _ L).mul (measurable_gueThermalProduct hev _ _)
  have hX₀ : Measurable fun ω => gueThermalProduct ev₀ (fun _ : Fin 1 => β₁) ω L *
      gueThermalProduct ev₀ (fun _ : Fin 1 => β₂) ω (L - kMu μ L) :=
    (measurable_gueThermalProduct hev₀ _ L).mul (measurable_gueThermalProduct hev₀ _ _)
  rw [integral_eq_of_map_eq hX hX₀ hmap]
  simp only [gueThermalProduct_one, Zt]
  exact h L hL

/-! ## §6 in the `log₂` convention with cited inputs only -/

/-- **§6 (log₂ convention) with only AGZ Thm 2.5.2 and JN Thm 1.3 cited.**
`Defect.defect_genus_from_GUE_explicit` for the corners of a GUE array with any measurable
labelling: every GUE-type input is discharged (`gueInputs_one_noLaw`, `hcov₂_of_JN_noLaw`,
`mean_pair_noLaw`, `gueInputsRate_product_noLaw`), Olver is `Audit.olverUniformEdge` (proved),
Weyl is `weylGUEEigenvalueDensity_of_agz`, and the two- and four-level JN statements are
`johanssonNordenstamGUEMinors_of_JNMulti`, `johanssonNordenstamGUEMinors4_of_JNMulti`. -/
theorem defect_genus_log2_cited (hAGZ : AGZTheorem252GUE) (hJN : JNTheorem13MultiSeries)
    [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μd : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμd : 0 < μd)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) :
    ∀ᵐ ω ∂P,
      (∀ N : ℕ,
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L : ℂ))) 1 N
          (fun k => (AiryExpansion.expCoeff (AiryExpansion.diskPhi β₁) 1 k : ℂ)) ∧
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L) : ℂ))) 1 N
          (fun k => (AiryExpansion.expCoeff (AiryExpansion.diskPhi β₂) 1 k : ℂ)) ∧
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L) : ℂ))) 2 N
          (fun k => (pairLaurent μd β₁ β₂ k : ℂ))) ∧
      ∀ (g : ℕ) (g₁ g₂ gμ : ℤ → ℂ),
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L : ℂ))) 1 (2 * g + 1) g₁ →
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L) : ℂ))) 1
          (2 * g + 1) g₂ →
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L) : ℂ))) 2
          (2 * g) gμ →
        (defectGenus μd β₁ β₂ g : ℂ) = gμ (2 * g) -
          ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1), g₁ p * g₂ (2 * g - p) := by
  have hW := weylGUEEigenvalueDensity_of_agz hAGZ
  have hJN2 := johanssonNordenstamGUEMinors_of_JNMulti hJN
  have hJN4 := johanssonNordenstamGUEMinors4_of_JNMulti hJN
  exact defect_genus_from_GUE_explicit h₁ h₂ hμd (by norm_num : (0 : ℝ) < 1 / 3) hφ hη hη6
    (gueInputs_one_noLaw hW hJN2 olverUniformEdge ev hev hpair h₁)
    (gueInputs_one_noLaw hW hJN2 olverUniformEdge ev hev hpair h₂)
    (hcov₂_of_JN_noLaw hW hJN2 ev hev hpair h₂ hμd)
    (gueInputsRate_product_noLaw hW hJN2 hJN4 ev hev hpair hquad h₁ h₂ hμd.le
      (mean_pair_noLaw hW hJN2 olverUniformEdge ev hev hpair h₁ h₂ hμd))

end MellinAveraging.Defect.Assembly

#print axioms MellinAveraging.Defect.Assembly.gueInputs_noLaw
#print axioms MellinAveraging.Defect.Assembly.mean_pair_noLaw
#print axioms MellinAveraging.Defect.Assembly.defect_genus_log2_cited

import MellinAveraging.Audit.Quad.NoLaw
import MellinAveraging.Audit.Quad.JNMultiReduction
import MellinAveraging.Audit.Quad.ArrayModel

/-!
# The §6 theorems with verbatim published hypotheses only

`Defect.Cov.hcov₂_of_JN`, `Defect.Cov.productCov_of_JN` (and their `μ ≥ 0` versions) and
`Defect.Cov.defect_genus_from_GUE_of_JN`, restated with suffix `_cited`. Besides the data and the
hypotheses that are part of the statement itself (temperatures, `μ`, the smoothing profile, `η`,
and, for `defect_genus_from_GUE`, the one-corner inputs `hG₁`, `hG₂`, the moving-rank mean `hmean`
(eq. (6.9)) and the Airy expansions `hA₁`, `hA₂`, `hAμ`, `hZ`, exactly as in the original), their
hypotheses are:

* **published theorems, stated verbatim:**
  * `Audit.AGZTheorem252GUE` — Anderson–Guionnet–Zeitouni, *An Introduction to Random Matrices*
    (CUP 2010), Theorem 2.5.2 at `β = 2` (`Audit/Weyl.lean`); it gives
    `Literature.WeylGUEEigenvalueDensity` (`Audit.weylGUEEigenvalueDensity_of_agz`);
  * `Audit.Quad.JNTheorem13MultiSeries` — Johansson–Nordenstam, Electron. J. Probab. 11 (2006)
    no. 50, Theorem 1.3 (all correlation functions of the GUE minor process) with the kernel in the
    form (5.6)/(5.7), which the Erratum (Electron. J. Probab. 12 (2007) no. 37) states is correct
    (`Audit/Quad/JNMulti.lean`). It gives both `Defect.Cov.JohanssonNordenstamGUEMinors4`
    (`johanssonNordenstamGUEMinors4_of_JNMulti`) and the two-level
    `Literature.JohanssonNordenstamGUEMinors` (`johanssonNordenstamGUEMinors_of_JNMulti`, through
    `Audit.JNTheorem13Series`).
* **the array model:** `hpair` (`Minors.CornerPairLaw` for every pair of corners) and `hquad`
  (`Defect.Cov.CornerQuadLaw` for every four corners), with any measurable labelling `ev`. Both
  hold simultaneously for the infinite array of i.i.d. Gaussian coordinates
  (`Audit.Quad.exists_gueArray_pair_quad`, `Audit/Quad/ArrayModel.lean`).

The hypothesis `hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L` of the originals is **not** an
input here. It is a constraint on the labelling of the eigenvalues (`gueEigLaw` is the unordered,
symmetric law) that the sorted array violates; it is replaced by AGZ (via Weyl) through an
exchangeable-labelling model and symmetrization (`Audit/Quad/LawModel.lean`,
`Audit/Quad/NoLaw.lean`). All theorems below depend only on `propext`, `Classical.choice`,
`Quot.sound` (`#print axioms` at the end).
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MellinAveraging.Literature MellinAveraging.Minors MellinAveraging.PlateauDefect
open MellinAveraging.Defect.Cov

noncomputable section

namespace MellinAveraging.Audit.Quad

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **`Defect.Cov.hcov₂_of_JN` with verbatim published hypotheses only** (`μ > 0`): the
covariance envelope along the moving corner `L ↦ Z_{L-k_μ(L)}(β₂)`. -/
theorem hcov₂_of_JN_cited (hAGZ : AGZTheorem252GUE) (hJN : JNTheorem13MultiSeries)
    [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {β₂ μ : ℝ} (hβ₂ : 0 < β₂) (hμ : 0 < μ) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L),
          fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L' - kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') :=
  hcov₂_of_JN_noLaw (weylGUEEigenvalueDensity_of_agz hAGZ)
    (johanssonNordenstamGUEMinors_of_JNMulti hJN) ev hev hpair hβ₂ hμ

/-- **`Defect.Cov.hcov₂_of_JN'` with verbatim published hypotheses only** (`μ ≥ 0`). -/
theorem hcov₂_of_JN_cited' (hAGZ : AGZTheorem252GUE) (hJN : JNTheorem13MultiSeries)
    [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {β₂ μ : ℝ} (hβ₂ : 0 < β₂) (hμ : 0 ≤ μ) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L),
          fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L' - kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') :=
  hcov₂_of_JN_noLaw' (weylGUEEigenvalueDensity_of_agz hAGZ)
    (johanssonNordenstamGUEMinors_of_JNMulti hJN) ev hev hpair hβ₂ hμ

/-- **`Defect.Cov.productCov_of_JN` with verbatim published hypotheses only** (`μ > 0`): the
field `cov` of `GUEInputsRate` for `F_{μ,L} = Z_L(β₁) Z_{L-k_μ(L)}(β₂)` (eq. (6.10)). -/
theorem productCov_of_JN_cited (hAGZ : AGZTheorem252GUE) (hJN : JNTheorem13MultiSeries)
    [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 < μ) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L),
          fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L' *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L' - kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') :=
  productCov_of_JN_noLaw (weylGUEEigenvalueDensity_of_agz hAGZ)
    (johanssonNordenstamGUEMinors_of_JNMulti hJN) (johanssonNordenstamGUEMinors4_of_JNMulti hJN)
    ev hev hpair hquad hβ₁ hβ₂ hμ

/-- **`Defect.Cov.productCov_of_JN'` with verbatim published hypotheses only** (`μ ≥ 0`). -/
theorem productCov_of_JN_cited' (hAGZ : AGZTheorem252GUE) (hJN : JNTheorem13MultiSeries)
    [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 ≤ μ) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L),
          fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L' *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L' - kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') :=
  productCov_of_JN_noLaw' (weylGUEEigenvalueDensity_of_agz hAGZ)
    (johanssonNordenstamGUEMinors_of_JNMulti hJN) (johanssonNordenstamGUEMinors4_of_JNMulti hJN)
    ev hev hpair hquad hβ₁ hβ₂ hμ

/-- **§6, `Defect.Cov.defect_genus_from_GUE_of_JN` with verbatim published hypotheses only**:
`defect_genus_from_GUE` for the corners of a GUE array (any labelling) and any `μ ≥ 0`. The only
cited inputs are AGZ Theorem 2.5.2 and Johansson–Nordenstam Theorem 1.3 (kernel (5.6)/(5.7)); the
array model is `hpair`, `hquad`. The remaining hypotheses `hG₁`, `hG₂`, `hmean`, `hA₁`, `hA₂`,
`hAμ`, `hZ` are those of the original statement. -/
theorem defect_genus_from_GUE_of_JN_cited (hAGZ : AGZTheorem252GUE)
    (hJN : JNTheorem13MultiSeries) [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μd c : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμd : 0 ≤ μd) (hc : 0 < c)
    {m₁ m₂ mμ : ℝ → ℝ} {f₁ f₂ fμ Z : ℤ → ℝ}
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (hG₁ : GUEInputs P (fun ω L => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L) m₁)
    (hG₂ : GUEInputs P (fun ω L => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω L) m₂)
    (hmean : ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
          gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L)] - mμ (Real.logb 2 L)|
        ≤ A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-c))
    (hA₁ : AiryInputs m₁ 1 f₁) (hA₂ : AiryInputs m₂ 1 f₂) (hAμ : AiryInputs mμ 2 fμ)
    (hZ : ∀ N : ℕ, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |mμ u - m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, Z k * u ^ (-k)| ≤
        C * u ^ (-((N : ℝ) + 1))) :
    ∀ᵐ ω ∂P,
      (∀ N : ℕ,
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L : ℂ))) 1 N (fun k => (f₁ k : ℂ)) ∧
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L) : ℂ))) 1 N
          (fun k => (f₂ k : ℂ)) ∧
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L) : ℂ))) 2 N
          (fun k => (fμ k : ℂ))) ∧
      (∀ g : ℕ, Z (2 * g) = fμ (2 * g) - ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1),
          f₁ p * f₂ (2 * g - p)) ∧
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
        (Z (2 * g) : ℂ) = gμ (2 * g) -
          ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1), g₁ p * g₂ (2 * g - p) :=
  defect_genus_from_GUE_of_JN_noLaw (weylGUEEigenvalueDensity_of_agz hAGZ)
    (johanssonNordenstamGUEMinors_of_JNMulti hJN) (johanssonNordenstamGUEMinors4_of_JNMulti hJN)
    ev hev hpair hquad hβ₁ hβ₂ hμd hc hφ hη hη6 hG₁ hG₂ hmean hA₁ hA₂ hAμ hZ

end MellinAveraging.Audit.Quad

/-! ## Axiom check -/

#print axioms MellinAveraging.Audit.Quad.hcov₂_of_JN_cited
#print axioms MellinAveraging.Audit.Quad.hcov₂_of_JN_cited'
#print axioms MellinAveraging.Audit.Quad.productCov_of_JN_cited
#print axioms MellinAveraging.Audit.Quad.productCov_of_JN_cited'
#print axioms MellinAveraging.Audit.Quad.defect_genus_from_GUE_of_JN_cited
#print axioms MellinAveraging.Audit.Quad.johanssonNordenstamGUEMinors4_of_JNMulti
#print axioms MellinAveraging.Audit.Quad.exists_gueArray_pair_quad
#print axioms MellinAveraging.Audit.Quad.exists_gueArray_law

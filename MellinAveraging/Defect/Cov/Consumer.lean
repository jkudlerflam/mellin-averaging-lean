import MellinAveraging.Defect.Cov.Final
import MellinAveraging.PlateauDefect3
import MellinAveraging.Minors.GUEFarFinal

/-!
# Plugging the §6 covariance into `PlateauDefect.defect_genus_from_GUE`

* `gueInputsRate_product`: `GUEInputsRate` for `F_{μ,L} = Z_L(β₁) Z_{L-k_μ(L)}(β₂)` with every
  field proved except the moving-rank mean (eq. (6.9)), which is taken as the hypothesis `hmean`
  (`memLp`: moments; `cov`: `productCov_of_JN`; `growth`: `Main.gueThermalProduct_growth` and
  `PlateauDefect.growth_shifted`).
* `defect_genus_from_GUE_of_JN`: `defect_genus_from_GUE` with `hcov₂` and the covariance and growth
  of `hGμ` discharged, for the corners of a GUE array and `μ ≥ 0` (`μ = 0` is §3).
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MellinAveraging.Literature MellinAveraging.Minors MellinAveraging.PlateauDefect

noncomputable section

namespace MellinAveraging.Defect.Cov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## The case `μ = 0` (equal corners, §3) -/

lemma kMu_zero (L : ℕ) : kMu 0 L = 0 := by simp [kMu]

lemma gueThermalProduct_one_mul_one (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (β₁ β₂ : ℝ) (ω : Ω) (L : ℕ) :
    gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L * gueThermalProduct ev (fun _ : Fin 1 => β₂) ω L
      = gueThermalProduct ev ![β₁, β₂] ω L := by
  simp [gueThermalProduct, Fin.prod_univ_two]

/-- `hcov₂` for every `μ ≥ 0` (at `μ = 0` it is the §3 covariance, `gueThermalProduct_cov_of_JN`). -/
theorem hcov₂_of_JN' [IsProbabilityMeasure P] (hJN : JohanssonNordenstamGUEMinors)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {β₂ μ : ℝ} (hβ₂ : 0 < β₂) (hμ : 0 ≤ μ) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L),
          fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L' - kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
  rcases hμ.lt_or_eq with hμ | rfl
  · exact hcov₂_of_JN hJN ev hev hlaw hpair hβ₂ hμ
  · simp only [kMu_zero, Nat.sub_zero]
    exact gueThermalProduct_cov_of_JN hJN ev hev hlaw hpair (fun _ : Fin 1 => β₂) (fun _ => hβ₂)

/-- The product covariance for every `μ ≥ 0`. -/
theorem productCov_of_JN' [IsProbabilityMeasure P] (hJN : JohanssonNordenstamGUEMinors)
    (hJN4 : JohanssonNordenstamGUEMinors4)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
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
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
  rcases hμ.lt_or_eq with hμ | rfl
  · exact productCov_of_JN hJN hJN4 ev hev hlaw hpair hquad hβ₁ hβ₂ hμ
  · simp only [kMu_zero, Nat.sub_zero, gueThermalProduct_one_mul_one]
    exact gueThermalProduct_cov_of_JN hJN ev hev hlaw hpair ![β₁, β₂]
      (fun a => by fin_cases a <;> simpa)

/-- **`GUEInputsRate` for the defect pair**, the mean being the only input left. -/
theorem gueInputsRate_product [IsProbabilityMeasure P] (hJN : JohanssonNordenstamGUEMinors)
    (hJN4 : JohanssonNordenstamGUEMinors4)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 ≤ μ) {mμ : ℝ → ℝ} {c : ℝ}
    (hmean : ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
          gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L)] - mμ (Real.logb 2 L)|
        ≤ A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-c)) :
    GUEInputsRate P (fun ω L => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
      gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L)) mμ c where
  memLp L := by
    simp only [gueThermalProduct_one]
    exact memLp_two_of_sq_le ((measurable_Zt hev β₁ L).mul
      (measurable_Zt hev β₂ (L - kMu μ L))).aestronglyMeasurable
      (((integrable_const 1).add (integrable_Zt_pow hev hlaw β₁ L 8)).add
        (integrable_Zt_pow hev hlaw β₂ (L - kMu μ L) 8)) fun ω => sq_mul_le_pow8
  cov := productCov_of_JN' hJN hJN4 ev hev hlaw hpair hquad hβ₁ hβ₂ hμ
  mean := hmean
  growth := by
    obtain ⟨p₁, h₁⟩ := gueThermalProduct_growth ev hev hlaw (fun _ : Fin 1 => β₁) (fun _ => hβ₁)
    obtain ⟨p₂, h₂⟩ := growth_shifted μ
      (gueThermalProduct_growth ev hev hlaw (fun _ : Fin 1 => β₂) (fun _ => hβ₂))
    refine ⟨p₁ + p₂, ?_⟩
    filter_upwards [h₁, h₂] with ω hω₁ hω₂
    obtain ⟨K₁, hK₁⟩ := hω₁
    obtain ⟨K₂, hK₂⟩ := hω₂
    refine ⟨|K₁| * |K₂|, fun L hL => ?_⟩
    have hu : 0 ≤ (1 + Real.logb 2 L) ^ p₁ := by
      have := EdgeBounds.logb_two_nonneg L; positivity
    have hu' : 0 ≤ (1 + Real.logb 2 L) ^ p₂ := by
      have := EdgeBounds.logb_two_nonneg L; positivity
    have a1 : |gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L| ≤ |K₁| * (1 + Real.logb 2 L) ^ p₁ :=
      (hK₁ L hL).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hu)
    have a2 : |gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L)|
        ≤ |K₂| * (1 + Real.logb 2 L) ^ p₂ :=
      (hK₂ L hL).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hu')
    rw [abs_mul, pow_add]
    calc |gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L| *
          |gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L)|
        ≤ (|K₁| * (1 + Real.logb 2 L) ^ p₁) * (|K₂| * (1 + Real.logb 2 L) ^ p₂) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ = |K₁| * |K₂| * ((1 + Real.logb 2 L) ^ p₁ * (1 + Real.logb 2 L) ^ p₂) := by ring

/-- **§6 from the cited GUE-minor theorems**: `defect_genus_from_GUE` for the corners of a GUE
array and any `μ ≥ 0`, with the covariance inputs (`hcov₂`, the covariance and growth of `hGμ`)
discharged.
Remaining inputs: `hG₁`, `hG₂` (the §3 one-corner inputs), the moving-rank mean `hmean`
(eq. (6.9)), and the Airy/extended-Airy expansions `hA₁`, `hA₂`, `hAμ`, `hZ`. -/
theorem defect_genus_from_GUE_of_JN [IsProbabilityMeasure P] (hJN : JohanssonNordenstamGUEMinors)
    (hJN4 : JohanssonNordenstamGUEMinors4)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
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
  defect_genus_from_GUE (G₁ := fun ω L => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L)
    (G₂ := fun ω L => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω L) hμd hc hφ hη hη6 hG₁ hG₂
    (hcov₂_of_JN' hJN ev hev hlaw hpair hβ₂ hμd)
    (gueInputsRate_product hJN hJN4 ev hev hlaw hpair hquad hβ₁ hβ₂ hμd hmean) hA₁ hA₂ hAμ hZ

end MellinAveraging.Defect.Cov

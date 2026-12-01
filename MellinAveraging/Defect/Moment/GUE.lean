import MellinAveraging.Defect.Moment.Expansion
import MellinAveraging.PlateauDefect3

/-!
# §6: the defect amplitudes from the Mellin residues of one GUE array, Airy inputs discharged

`defect_genus_from_GUE_explicit` is `PlateauDefect.defect_genus_from_GUE` with all four Airy
hypotheses proved:
* `hA₁`, `hA₂`: `airyInputs_airyMomentB_one` (one-boundary genus expansion of `airyMomentB ![β_i]`);
* `hAμ`: `pairMoment_airyInputs` (`m_μ = pairMoment β₁ β₂ μ`, coefficients `pairLaurent`);
* `hZ`: `pairMoment_connected_expansion` with `Z = defectLaurent`, `Z (2g) = defectGenus g`
  (`Z 0 = defectCylinder`, odd and negative coefficients zero).

The remaining hypotheses are the GUE-type window inputs (`GUEInputs` for the two corner
sequences, the covariance envelope along the moving corner and `GUEInputsRate` for the product
`Z_L(β₁) Z_{r_μ(L)}(β₂)` with mean `pairMoment β₁ β₂ μ (u_L)`), as in `defect_genus_from_GUE`.
Conclusion: for almost every array, the three staircase Mellin transforms have the poles of the
Airy moments, and for every genus `g` the connected subtraction of residues (eq:defectconn
and the displayed formula after it) equals the explicit defect amplitude `defectGenus μ β₁ β₂ g`
(`= defectCylinder μ β₁ β₂` at `g = 0`, eq:cylinder).
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace MellinAveraging.Defect

open MellinAveraging.PlateauDefect

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Connected subtraction of coefficients** (uniqueness of large-`u` expansions, as in
`PlateauDefect.defect_genus_from_residues`): if `m₁, m₂` (one boundary), `mμ` (two boundaries) and
`mμ - m₁ m₂` have expansions `f₁, f₂, fμ, Z`, then `Z_k = fμ_k - ∑_p f₁_p f₂_{k-p}`. -/
theorem connected_coeff_eq {m₁ m₂ mμ : ℝ → ℝ} {f₁ f₂ fμ Z : ℤ → ℝ}
    (hA₁ : AiryInputs m₁ 1 f₁) (hA₂ : AiryInputs m₂ 1 f₂) (hAμ : AiryInputs mμ 2 fμ)
    (hZ : ∀ N : ℕ, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |mμ u - m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, Z k * u ^ (-k)| ≤
        C * u ^ (-((N : ℝ) + 1))) (N : ℕ) :
    Z N = fμ N - ∑ p ∈ Finset.Icc (-1 : ℤ) (N + 1), f₁ p * f₂ (N - p) := by
  have hmeas : AEStronglyMeasurable (fun u => mμ u - m₁ u * m₂ u)
      (volume.restrict (Set.Ioi 1)) :=
    (AiryInputs_aestronglyMeasurable hAμ).sub
      ((AiryInputs_aestronglyMeasurable hA₁).mul (AiryInputs_aestronglyMeasurable hA₂))
  have hder : ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |mμ u - m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N,
        (fμ k - cauchyCoeff f₁ f₂ (N + 1) k) * u ^ (-k)| ≤ C * u ^ (-((N : ℝ) + 1)) := by
    obtain ⟨C₁, hC₁⟩ := hAμ.expansion N
    obtain ⟨C₂, hC₂⟩ := expansion_mul hA₁.expansion hA₂.expansion N
    refine ⟨C₁ + C₂, fun u hu => ?_⟩
    have e : mμ u - m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N,
        (fμ k - cauchyCoeff f₁ f₂ (N + 1) k) * u ^ (-k) =
        (mμ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, fμ k * u ^ (-k)) -
        (m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N,
          cauchyCoeff f₁ f₂ (N + 1) k * u ^ (-k)) := by
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [e, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hC₁ u hu) (hC₂ u hu))
  have huniq := expansion_unique hmeas (hZ N) hder
  have hmem : (N : ℤ) ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N := by
    simp only [Finset.mem_Icc]; constructor <;> omega
  rw [huniq _ hmem, cauchyCoeff_eq f₁ f₂ (by push_cast; omega)]

/-- **The coefficient form of eq:defectconn and the formula after it**: the genus-`g` defect
amplitude is the connected subtraction of the Airy coefficients,
`Z_g = f_{μ,2g} - ∑_{p=-1}^{2g+1} f_{1,p} f_{2,2g-p}`. -/
theorem defectGenus_eq_connected {β₁ β₂ μ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ)
    (g : ℕ) :
    defectGenus μ β₁ β₂ g = pairLaurent μ β₁ β₂ (2 * g) -
      ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1),
        AiryExpansion.expCoeff (AiryExpansion.diskPhi β₁) 1 p *
          AiryExpansion.expCoeff (AiryExpansion.diskPhi β₂) 1 (2 * g - p) := by
  have h := connected_coeff_eq (airyInputs_airyMomentB_one h₁) (airyInputs_airyMomentB_one h₂)
    (pairMoment_airyInputs h₁ h₂ hμ) (pairMoment_connected_expansion h₁ h₂ hμ) (2 * g)
  push_cast at h
  rw [← defectLaurent_two_mul, h]

/-- **§6 from one GUE array, with every Airy input proved.** `defect_genus_from_GUE` at
`m_i = airyMomentB ![β_i]`, `m_μ = pairMoment β₁ β₂ μ`, `f_i = expCoeff (diskPhi β_i) 1`,
`f_μ = pairLaurent`, `Z = defectLaurent`: for almost every array, the staircase transforms of
`Z_L(β₁)`, `Z_{r_μ(L)}(β₂)` and of their product have the Mellin poles of the Airy moments, and for
every genus `g` the connected subtraction of residues is the explicit defect amplitude
`defectGenus μ β₁ β₂ g` (`= defectCylinder μ β₁ β₂` for `g = 0`). -/
theorem defect_genus_from_GUE_explicit [IsProbabilityMeasure P] {G₁ G₂ : Ω → ℕ → ℝ}
    {β₁ β₂ μd c : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμd : 0 < μd) (hc : 0 < c)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (hG₁ : GUEInputs P G₁ (AiryExpansion.airyMomentB ![β₁]))
    (hG₂ : GUEInputs P G₂ (AiryExpansion.airyMomentB ![β₂]))
    (hcov₂ : ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => G₂ ω (L - kMu μd L), fun ω => G₂ ω (L' - kMu μd L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L'))
    (hGμ : GUEInputsRate P (fun ω L => G₁ ω L * G₂ ω (L - kMu μd L)) (pairMoment β₁ β₂ μd) c) :
    ∀ᵐ ω ∂P,
      (∀ N : ℕ,
        HasMellinPoles (mellinOne (staircase fun L => (G₁ ω L : ℂ))) 1 N
          (fun k => (AiryExpansion.expCoeff (AiryExpansion.diskPhi β₁) 1 k : ℂ)) ∧
        HasMellinPoles (mellinOne (staircase fun L => (G₂ ω (L - kMu μd L) : ℂ))) 1 N
          (fun k => (AiryExpansion.expCoeff (AiryExpansion.diskPhi β₂) 1 k : ℂ)) ∧
        HasMellinPoles (mellinOne (staircase fun L => (G₁ ω L * G₂ ω (L - kMu μd L) : ℂ))) 2 N
          (fun k => (pairLaurent μd β₁ β₂ k : ℂ))) ∧
      ∀ (g : ℕ) (g₁ g₂ gμ : ℤ → ℂ),
        HasMellinPoles (mellinOne (staircase fun L => (G₁ ω L : ℂ))) 1 (2 * g + 1) g₁ →
        HasMellinPoles (mellinOne (staircase fun L => (G₂ ω (L - kMu μd L) : ℂ))) 1
          (2 * g + 1) g₂ →
        HasMellinPoles (mellinOne (staircase fun L => (G₁ ω L * G₂ ω (L - kMu μd L) : ℂ))) 2
          (2 * g) gμ →
        (defectGenus μd β₁ β₂ g : ℂ) = gμ (2 * g) -
          ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1), g₁ p * g₂ (2 * g - p) := by
  filter_upwards [defect_genus_from_GUE hμd.le hc hφ hη hη6 hG₁ hG₂ hcov₂ hGμ
    (airyInputs_airyMomentB_one h₁) (airyInputs_airyMomentB_one h₂)
    (pairMoment_airyInputs h₁ h₂ hμd) (pairMoment_connected_expansion h₁ h₂ hμd)] with ω hω
  refine ⟨hω.1, fun g g₁ g₂ gμ hg₁ hg₂ hgμ => ?_⟩
  have := hω.2.2 g g₁ g₂ gμ hg₁ hg₂ hgμ
  rwa [defectLaurent_two_mul] at this

end MellinAveraging.Defect

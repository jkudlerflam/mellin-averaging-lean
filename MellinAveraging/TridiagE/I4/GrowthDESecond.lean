import Mathlib
import MellinAveraging.TridiagE.I4.GrowthDEBound
import MellinAveraging.TridiagE.GaussInputs
import MellinAveraging.I4.GrowthDESecond

/-!
# `I4.GrowthDESecond` for the §4.1 matrix with `Ω = e^m` (shadowing `MellinAveraging.I4`)

`deGaussI4_second_moment`, `deCovWhiteS_of` and **`deGaussI4_of_cov`**:
`DECovWhite β λ → DECovWhiteS β λ' → TridiagE.DEGaussI4 β`, from the schedule-free
`I4.deSecond_moment_general`.
-/

open Matrix NormedSpace Finset MeasureTheory Filter

namespace MellinAveraging.TridiagE.I4

noncomputable section

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag
  MellinAveraging.TridiagDE MellinAveraging.WhiteNoiseLimit.CornerModel MellinAveraging.I4

/-- **`DEGaussI4.second_moment`** from the white covariance bound of the depth field. -/
theorem deGaussI4_second_moment {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {lam : ℝ}
    (hcov : DECovWhite β lam) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      ∫ g, taylorPolyDE β L (cornerDepth β L) (rankBand L)
          (refValDEG (rankBand L) L (cornerDepth β L) g) ^ 2
        ∂(CorrelatedDiag.stdGauss (primeWindowDE (rankBand L) × Bool)) ≤
      K * (1 + Real.logb 2 L) ^ A := by
  obtain ⟨K, A, L₁, hgen⟩ := deSecond_moment_general β hβ lam
  obtain ⟨L₂, hD⟩ := four_cornerDepth_le' β
  obtain ⟨L₃, hc⟩ := hcov
  refine ⟨K, A, max (max L₁ L₂) L₃, fun L hL => ?_⟩
  have h1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have h2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have h3 : L₃ ≤ L := le_trans (le_max_right _ _) hL
  exact hgen L h1 _ (hD L h2) _ _ (hc L h3) _

/-- `covQ` of the shifted model: `covQ refMDEs ℓ = covQ refMDE ℓ + 2δ (Σ_i ℓ_i)²`. -/
lemma covQ_refMDEs (k L D : ℕ) (ℓ : Fin (D + D) → ℝ) :
    covQ (refMDEs k L D) ℓ = covQ (refMDE k L D) ℓ + 2 * negPartDE k L D * (∑ i, ℓ i) ^ 2 := by
  unfold covQ
  simp_rw [cov_refMDEs, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The shifted covariance is white** when the band-limited one is and
`2δ_L · 2D ≤ c L^{1/3}`. -/
theorem deCovWhiteS_of {n : ℕ} (β : Fin n → ℝ) {lam c : ℝ} (hcov : DECovWhite β lam)
    (hδ : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      2 * negPartDE (rankBand L) L (cornerDepth β L) * ((cornerDepth β L + cornerDepth β L : ℕ) : ℝ)
        ≤ c * (L : ℝ) ^ ((1 : ℝ) / 3)) :
    DECovWhiteS β (lam + c) := by
  obtain ⟨L₁, h1⟩ := hcov
  obtain ⟨L₂, h2⟩ := hδ
  refine ⟨max L₁ L₂, fun L hL ℓ => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : L₂ ≤ L := le_trans (le_max_right _ _) hL
  rw [covQ_refMDEs]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := ℓ)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hδ0 := negPartDE_nonneg (rankBand L) L (cornerDepth β L)
  have hs : 0 ≤ ∑ i, ℓ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 := h2 L hL2
  have h4 : 2 * negPartDE (rankBand L) L (cornerDepth β L) * (∑ i, ℓ i) ^ 2 ≤
      c * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 := by
    calc 2 * negPartDE (rankBand L) L (cornerDepth β L) * (∑ i, ℓ i) ^ 2
        ≤ 2 * negPartDE (rankBand L) L (cornerDepth β L) *
            (((cornerDepth β L + cornerDepth β L : ℕ) : ℝ) * ∑ i, ℓ i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 2 * negPartDE (rankBand L) L (cornerDepth β L) *
            ((cornerDepth β L + cornerDepth β L : ℕ) : ℝ) * ∑ i, ℓ i ^ 2 := by ring
      _ ≤ c * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 := mul_le_mul_of_nonneg_right h3 hs
  have h5 := h1 L hL1 ℓ
  nlinarith

/-- **The named input `TridiagE.DEGaussI4 β`** from the white covariance bounds of the
band-limited and the shifted depth fields. -/
theorem deGaussI4_of_cov {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {lam lamS : ℝ}
    (hcov : DECovWhite β lam) (hcovS : DECovWhiteS β lamS) : TridiagE.DEGaussI4 β :=
  ⟨deGaussI4_taylor β (fun a => (hβ a).le), deGaussI4s_real_bound β hβ hcovS,
    deGaussI4_second_moment β hβ hcov⟩

end

end MellinAveraging.TridiagE.I4

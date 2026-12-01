import Mathlib
import MellinAveraging.TridiagDE.Inputs
import MellinAveraging.I4.GaussMatrix

/-!
# The fields `entire` and `taylor` of `TridiagDE.DEGaussI4` from the I4 exchange theorems

The band-limited Gaussian model `gaussZDE β k L D` is `gaussMatZ` (`I4/GaussMatrix.lean`) with
`A = paperEdgeOp L`, the noise matrices `B_l = nearNoiseDE L D (refMDE k L D · l)` (the noise
matrix is linear in the depth vector) and the temperatures `τ_L(β_a) = paperTau (β a) L`.

* `nearNoiseDE_refValDEG`: `nearNoiseDE L D (refValDEG k L D g) = Σ_l g_l B_l`.
* `gaussZDE_eq_gaussMatZ`.
* **`deGaussI4_entire`**, **`deGaussI4_taylor`**: the fields `entire` and `taylor` of
  `DEGaussI4 β` for `β ≥ 0`.
-/

open MeasureTheory Finset Matrix
open MellinAveraging.TridiagDE MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerModel

namespace MellinAveraging.I4

noncomputable section

/-- The noise matrices of the band-limited Gaussian model, one per Gaussian coordinate. -/
def deNoiseB (k L D : ℕ) (l : primeWindowDE k × Bool) : Matrix (Fin L) (Fin L) ℝ :=
  nearNoiseDE L D (fun i => refMDE k L D i l)

lemma nearNoiseDE_refValDEG (k L D : ℕ) (g : primeWindowDE k × Bool → ℝ) :
    nearNoiseDE L D (refValDEG k L D g) = noiseMat (deNoiseB k L D) g := by
  ext i j
  simp only [noiseMat, deNoiseB, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, nearNoiseDE,
    SAO.tridiag, refValDEG]
  split_ifs with hij
  · unfold depthSiteN
    split_ifs with h
    · simp only [refValDEG]; exact Finset.sum_congr rfl fun l _ => by ring
    · simp
  · unfold SAO.hopStep depthBondN
    split_ifs <;> simp [refValDEG, mul_comm]

lemma gaussZDE_eq_gaussMatZ {n : ℕ} (β : Fin n → ℝ) (k L D : ℕ) :
    gaussZDE β k L D =
      gaussMatZ (paperEdgeOp L) (deNoiseB k L D) (fun b => EdgeBounds.paperTau (β b) L) := by
  funext v
  unfold gaussZDE gaussMatZ nearZDE thermalZM matZ coupledMat
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only
  rw [nearNoiseDE_refValDEG]

lemma paperTau_nonneg' {b : ℝ} (hb : 0 ≤ b) {L : ℕ} (hL : 2 ≤ L) :
    0 ≤ EdgeBounds.paperTau b L := by
  unfold EdgeBounds.paperTau
  have h1 : (1 : ℝ) ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simp only [Real.rpow_one]; exact_mod_cast hL
  exact mul_nonneg hb (Real.rpow_nonneg (by positivity) _)

/-- **`DEGaussI4.entire`** (for `β ≥ 0`). -/
theorem deGaussI4_entire {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → Differentiable ℂ (gaussZDEr β L) := by
  refine ⟨2, fun L hL => ?_⟩
  unfold gaussZDEr
  rw [gaussZDE_eq_gaussMatZ]
  exact differentiable_gaussMatZ _ _ _ fun a => paperTau_nonneg' (hβ a) hL

/-- **`DEGaussI4.taylor`** (for `β ≥ 0`): the Taylor polynomial of the Gaussian model is the
Gaussian average of the Taylor polynomial of the corner at the Gaussian depth values. -/
theorem deGaussI4_taylor {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      (∑ j ∈ Finset.range (rankBand L + 1), PrimeNoise.taylorCoeff (gaussZDEr β L) j).re =
        ∫ g, taylorPolyDE β L (cornerDepth β L) (rankBand L)
            (refValDEG (rankBand L) L (cornerDepth β L) g)
          ∂(CorrelatedDiag.stdGauss (primeWindowDE (rankBand L) × Bool)) := by
  refine ⟨2, fun L hL => ?_⟩
  have ht : ∀ a, 0 ≤ EdgeBounds.paperTau (β a) L := fun a => paperTau_nonneg' (hβ a) hL
  unfold gaussZDEr
  rw [gaussZDE_eq_gaussMatZ, sum_taylorCoeff_gaussMatZ _ _ _ ht]
  have hint : Integrable (fun g => ∑ j ∈ Finset.range (rankBand L + 1),
      PrimeNoise.taylorCoeff (matZ (paperEdgeOp L) (deNoiseB (rankBand L) L (cornerDepth β L))
        (fun b => EdgeBounds.paperTau (β b) L) g) j)
      (CorrelatedDiag.stdGauss (primeWindowDE (rankBand L) × Bool)) := by
    refine integrable_finsetSum _ fun j _ => ?_
    refine (integrable_matMajorant (paperEdgeOp L) (deNoiseB (rankBand L) L (cornerDepth β L))
      (fun b => EdgeBounds.paperTau (β b) L) (2 * ‖(1 : ℂ)‖ + 1)).mono'
      (continuous_taylorCoeff_matZ _ _ _ j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    have := norm_coeff_mul_pow_le (paperEdgeOp L) (deNoiseB (rankBand L) L (cornerDepth β L))
      _ ht 1 ξ j
    rw [one_pow, mul_one] at this
    refine this.trans ?_
    have h0 : 0 ≤ matMajorant (paperEdgeOp L) (deNoiseB (rankBand L) L (cornerDepth β L))
        (fun b => EdgeBounds.paperTau (β b) L) (2 * ‖(1 : ℂ)‖ + 1) ξ := by
      unfold matMajorant; positivity
    exact mul_le_of_le_one_right h0 (pow_le_one₀ (by norm_num) (by norm_num))
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [Complex.reCLM_apply, taylorPolyDE, nearZDE, thermalZM]
  rw [nearNoiseDE_refValDEG]
  rfl

end

end MellinAveraging.I4

import Mathlib
import MellinAveraging.TridiagE.I4.DEInputs
import MellinAveraging.I4.PositivityDE

/-!
# `I4.PositivityDE` for the §4.1 matrix with `Ω = e^m` (shadowing `MellinAveraging.I4`)

`negPartDE`, the shifted model `gaussZDEs`/`gaussZDErs`, the domination of the Taylor coefficients
(`deGaussI4_coeff_dom`) and the truncation bound `deGauss_tail_dom`, for `TridiagE.Model`; the
proofs are those of `I4/PositivityDE.lean`.
-/

open MeasureTheory Finset Matrix
open MellinAveraging.TridiagDE MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerModel MellinAveraging.CorrelatedDiag MellinAveraging.I4
open MellinAveraging.PrimeNoise (taylorCoeff)

namespace MellinAveraging.TridiagE.I4

noncomputable section

lemma deNoiseB_eq_slotB (k L D : ℕ) : deNoiseB k L D = slotB (dirDE L D) (refMDE k L D) := by
  funext l
  exact nearNoiseDE_eq_sum L D _

lemma gaussZDE_eq_slot {n : ℕ} (β : Fin n → ℝ) (k L D : ℕ) :
    gaussZDE β k L D = gaussMatZ (paperEdgeOp L) (slotB (dirDE L D) (refMDE k L D))
      (fun b => EdgeBounds.paperTau (β b) L) := by
  rw [gaussZDE_eq_gaussMatZ, deNoiseB_eq_slotB]

/-- The largest negative part of the covariance of the Gaussian depth field,
`δ = max_{i,j} (−cov(i,j))₊` (`0` if the covariance is entrywise nonnegative). -/
def negPartDE (k L D : ℕ) : ℝ :=
  ⨆ p : Fin (D + D) × Fin (D + D), max 0 (-cov (refMDE k L D) p.1 p.2)

lemma negPartDE_nonneg (k L D : ℕ) : 0 ≤ negPartDE k L D :=
  Real.iSup_nonneg fun _ => le_max_left _ _

lemma neg_cov_le_negPartDE (k L D : ℕ) (i j : Fin (D + D)) :
    -cov (refMDE k L D) i j ≤ negPartDE k L D :=
  (le_max_right _ _).trans (le_ciSup (f := fun p : Fin (D + D) × Fin (D + D) =>
    max 0 (-cov (refMDE k L D) p.1 p.2)) (Set.finite_range _).bddAbove (i, j))

/-- The shifted Gaussian field: an extra standard Gaussian `γ` (the coordinate `none`) enters
every depth slot with weight `√(2δ)`. -/
def refMDEs (k L D : ℕ) (i : Fin (D + D)) (l : Option (primeWindowDE k × Bool)) : ℝ :=
  l.elim (√(2 * negPartDE k L D)) (refMDE k L D i)

lemma cov_refMDEs (k L D : ℕ) (i j : Fin (D + D)) :
    cov (refMDEs k L D) i j = cov (refMDE k L D) i j + 2 * negPartDE k L D := by
  unfold cov
  rw [Fintype.sum_option]
  simp only [refMDEs, Option.elim]
  rw [Real.mul_self_sqrt (by have := negPartDE_nonneg k L D; positivity)]
  ring

lemma abs_cov_refMDE_le (k L D : ℕ) (i j : Fin (D + D)) :
    |cov (refMDE k L D) i j| ≤ cov (refMDEs k L D) i j := by
  rw [cov_refMDEs]
  have h1 := neg_cov_le_negPartDE k L D i j
  have h2 := negPartDE_nonneg k L D
  rcases abs_cases (cov (refMDE k L D) i j) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- The shifted Gaussian model, covariance `cov(refMDE) + 2δ·𝟙𝟙ᵀ`. -/
def gaussZDEs {n : ℕ} (β : Fin n → ℝ) (k L D : ℕ) (v : ℂ) : ℂ :=
  ∫ g, nearZDE β L D (fun i => ∑ l, refMDEs k L D i l * g l) v
    ∂(stdGauss (Option (primeWindowDE k × Bool)))

/-- The shifted model at the rank `L` with its own band and depth. -/
def gaussZDErs {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℂ → ℂ :=
  gaussZDEs β (rankBand L) L (cornerDepth β L)

lemma gaussZDEs_eq_slot {n : ℕ} (β : Fin n → ℝ) (k L D : ℕ) :
    gaussZDEs β k L D = gaussMatZ (paperEdgeOp L) (slotB (dirDE L D) (refMDEs k L D))
      (fun b => EdgeBounds.paperTau (β b) L) := by
  funext v
  unfold gaussZDEs gaussMatZ nearZDE thermalZM matZ coupledMat
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only
  rw [noiseMat_slotB, ← nearNoiseDE_eq_sum]
  rfl

/-- **Domination of the Gaussian Taylor coefficients** (no sign assumption, `β ≥ 0`, `L ≥ 2`):
`‖taylorCoeff (gaussZDEr β L) j‖ ≤ taylorCoeff (gaussZDErs β L) j`, and the Taylor coefficients
of the shifted model are nonnegative reals. -/
theorem deGaussI4_coeff_dom {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a) (L : ℕ) (hL : 2 ≤ L)
    (j : ℕ) :
    ‖taylorCoeff (gaussZDEr β L) j‖ ≤ (taylorCoeff (gaussZDErs β L) j).re ∧
      taylorCoeff (gaussZDErs β L) j = ((taylorCoeff (gaussZDErs β L) j).re : ℂ) ∧
      0 ≤ (taylorCoeff (gaussZDErs β L) j).re := by
  have ht : ∀ a, 0 ≤ EdgeBounds.paperTau (β a) L := fun a => paperTau_nonneg' (hβ a) hL
  unfold gaussZDEr gaussZDErs
  rw [gaussZDE_eq_slot, gaussZDEs_eq_slot]
  have hdom := norm_taylorCoeff_gaussMatZ_slot_le (paperEdgeOp_offdiag' L) (dirDE_nonneg L _) ht
    (refMDE (rankBand L) L (cornerDepth β L)) (refMDEs (rankBand L) L (cornerDepth β L))
    (abs_cov_refMDE_le _ _ _) j
  obtain ⟨h0, h1⟩ := taylorCoeff_gaussMatZ_slot_nonneg (paperEdgeOp_offdiag' L)
    (dirDE_nonneg L _) ht (refMDEs (rankBand L) L (cornerDepth β L))
    (fun i i' => (abs_nonneg _).trans (abs_cov_refMDE_le _ _ _ i i')) j
  exact ⟨hdom, Complex.ext (by simp) (by simp [h1]), h0⟩

/-- **The truncation bound by domination**: for `β ≥ 0`, `L ≥ 2`, `R ≥ 1` and every degree `m`,
`|Z(1) - Σ_{k≤m} Z_k| ≤ Re Z^s(R) / R^{m+1}` with `Z = gaussZDEr β L`, `Z^s = gaussZDErs β L`. -/
theorem deGauss_tail_dom {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a) (L : ℕ) (hL : 2 ≤ L)
    {R : ℝ} (hR : 1 ≤ R) (m : ℕ) :
    ‖gaussZDEr β L 1 - ∑ k ∈ range (m + 1), taylorCoeff (gaussZDEr β L) k‖ ≤
      (gaussZDErs β L R).re / R ^ (m + 1) := by
  have ht : ∀ a, 0 ≤ EdgeBounds.paperTau (β a) L := fun a => paperTau_nonneg' (hβ a) hL
  have hf : Differentiable ℂ (gaussZDEr β L) := by
    unfold gaussZDEr; rw [gaussZDE_eq_slot]; exact differentiable_gaussMatZ _ _ _ ht
  have hF : Differentiable ℂ (gaussZDErs β L) := by
    unfold gaussZDErs; rw [gaussZDEs_eq_slot]; exact differentiable_gaussMatZ _ _ _ ht
  exact norm_sub_taylor_le_of_dom hf hF (fun j => (taylorCoeff (gaussZDErs β L) j).re)
    (fun j => (deGaussI4_coeff_dom β hβ L hL j).2.1) (fun j => (deGaussI4_coeff_dom β hβ L hL j).2.2)
    (fun j => (deGaussI4_coeff_dom β hβ L hL j).1) hR m

end

end MellinAveraging.TridiagE.I4

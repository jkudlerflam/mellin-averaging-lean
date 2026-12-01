import Mathlib
import MellinAveraging.I4.PositivityMain
import MellinAveraging.I4.DEInputs

/-!
# The field `coeff_nonneg` of `TridiagDE.DEGaussI4` (band-limited model, §4.2, eq:cl-abprime)

The noise matrix is linear in the depth vector with nonnegative slot directions:
`nearNoiseDE L D a = Σ_i a_i P_i`, `P_i = nearNoiseDE L D (e_i)` (`nearNoiseDE_eq_sum`,
`dirDE_nonneg`), so `gaussZDE β k L D = gaussMatZ (paperEdgeOp L) (slotB P (refMDE k L D)) τ`
(`gaussZDE_eq_slot`), and the general results of `I4/PositivityMain.lean` apply.

* **`deGaussI4_coeff_nonneg_of_cov`**: the field `coeff_nonneg` of `DEGaussI4 β` (for `β ≥ 0`),
  under the hypothesis that the covariance of the Gaussian depth field,
  `cov (refMDE k L D) i j = Σ_l refMDE(i,l) refMDE(j,l)`, is entrywise `≥ 0` (for `L ≥ L₀`).
* `negPartDE k L D`: the largest negative part `max_{i,j} (−cov(i,j))₊` of that covariance.
* `refMDEs`, `gaussZDEs`, `gaussZDErs`: the model with one extra independent standard Gaussian
  `γ` added to every depth slot with weight `√(2 δ)`, `δ = negPartDE`, i.e. covariance
  `cov + 2δ·𝟙𝟙ᵀ ≥ |cov|` entrywise (`abs_cov_refMDE_le`).
* **`deGaussI4_coeff_dom`** (no hypothesis): for `β ≥ 0` and `L ≥ 2`,
  `‖taylorCoeff (gaussZDEr β L) j‖ ≤ taylorCoeff (gaussZDErs β L) j`, and the latter are
  nonnegative reals.
* **`deGauss_tail_dom`**: the resulting truncation bound
  `|Z(1) - Σ_{k≤m} Z_k| ≤ Re Z^s(R) / R^{m+1}` (`Z = gaussZDEr β L`, `Z^s = gaussZDErs β L`,
  `R ≥ 1`), the replacement of the positivity-based tail bound.
-/

open MeasureTheory Finset Matrix
open MellinAveraging.TridiagDE MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerModel MellinAveraging.CorrelatedDiag
open MellinAveraging.PrimeNoise (taylorCoeff)

namespace MellinAveraging.I4

noncomputable section

/-! ### Slot directions of the depth vector -/

/-- The slot direction of the depth slot `i`: the noise matrix of the unit depth vector. -/
def dirDE (L D : ℕ) (i : Fin (D + D)) : Matrix (Fin L) (Fin L) ℝ :=
  nearNoiseDE L D (Pi.single i 1)

lemma depthSiteN_eq_sum (L D : ℕ) (a : Fin (D + D) → ℝ) (j : ℕ) :
    depthSiteN L D a j = ∑ i, a i * depthSiteN L D (Pi.single i 1) j := by
  unfold depthSiteN
  split_ifs with h
  · simp [Pi.single_apply]
  · simp

lemma depthBondN_eq_sum (L D : ℕ) (a : Fin (D + D) → ℝ) (j : ℕ) :
    depthBondN L D a j = ∑ i, a i * depthBondN L D (Pi.single i 1) j := by
  unfold depthBondN
  split_ifs with h
  · simp [Pi.single_apply]
  · simp

/-- The noise matrix is linear in the depth vector. -/
lemma nearNoiseDE_eq_sum (L D : ℕ) (a : Fin (D + D) → ℝ) :
    nearNoiseDE L D a = ∑ i, a i • dirDE L D i := by
  ext j k
  simp only [nearNoiseDE, dirDE, SAO.tridiag, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h1 : j = k
  · simp only [ite_eq_left h1]
    subst h1
    exact depthSiteN_eq_sum L D a j
  · simp only [ite_eq_right h1]
    unfold SAO.hopStep
    by_cases h2 : (k : ℕ) = j + 1
    · simp only [ite_eq_left h2]
      exact depthBondN_eq_sum L D a j
    · by_cases h3 : (j : ℕ) = k + 1
      · simp only [ite_eq_right h2, ite_eq_left h3]
        exact depthBondN_eq_sum L D a k
      · simp only [ite_eq_right h2, ite_eq_right h3, mul_zero, Finset.sum_const_zero]

lemma nearNoiseDE_nonneg (L D : ℕ) {a : Fin (D + D) → ℝ} (ha : ∀ i, 0 ≤ a i) (j k : Fin L) :
    0 ≤ nearNoiseDE L D a j k := by
  unfold nearNoiseDE SAO.tridiag SAO.hopStep depthSiteN depthBondN
  dsimp only
  split_ifs <;> first | exact le_rfl | exact ha _

lemma dirDE_nonneg (L D : ℕ) (i : Fin (D + D)) (j k : Fin L) : 0 ≤ dirDE L D i j k :=
  nearNoiseDE_nonneg L D (fun i' => by rw [Pi.single_apply]; split_ifs <;> norm_num) j k

lemma deNoiseB_eq_slotB (k L D : ℕ) : deNoiseB k L D = slotB (dirDE L D) (refMDE k L D) := by
  funext l
  exact nearNoiseDE_eq_sum L D _

lemma gaussZDE_eq_slot {n : ℕ} (β : Fin n → ℝ) (k L D : ℕ) :
    gaussZDE β k L D = gaussMatZ (paperEdgeOp L) (slotB (dirDE L D) (refMDE k L D))
      (fun b => EdgeBounds.paperTau (β b) L) := by
  rw [gaussZDE_eq_gaussMatZ, deNoiseB_eq_slotB]

lemma paperEdgeOp_offdiag' (L : ℕ) (j k : Fin L) (hjk : j ≠ k) : paperEdgeOp L j k ≤ 0 :=
  paperEdgeOp_offdiag L j.pos j k hjk

/-! ### Positivity under a nonnegative covariance -/

/-- The Taylor coefficients of the band-limited Gaussian model are nonnegative reals whenever the
covariance of its Gaussian depth field is entrywise nonnegative. -/
theorem taylorCoeff_gaussZDE_nonneg {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a) {k L D : ℕ}
    (hL : 2 ≤ L) (hcov : ∀ i j, 0 ≤ cov (refMDE k L D) i j) (m : ℕ) :
    taylorCoeff (gaussZDE β k L D) m = ((taylorCoeff (gaussZDE β k L D) m).re : ℂ) ∧
      0 ≤ (taylorCoeff (gaussZDE β k L D) m).re := by
  rw [gaussZDE_eq_slot]
  obtain ⟨h0, h1⟩ := taylorCoeff_gaussMatZ_slot_nonneg (paperEdgeOp_offdiag' L) (dirDE_nonneg L D)
    (fun a => paperTau_nonneg' (hβ a) hL) (refMDE k L D) hcov m
  exact ⟨Complex.ext (by simp) (by simp [h1]), h0⟩

/-- **`DEGaussI4.coeff_nonneg`, conditional on the sign of the covariance** (for `β ≥ 0`): if
for all large `L` the covariance of the Gaussian depth field is entrywise nonnegative, all Taylor
coefficients of `gaussZDEr β L` are nonnegative reals. -/
theorem deGaussI4_coeff_nonneg_of_cov {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a)
    (hcov : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ i j,
      0 ≤ cov (refMDE (rankBand L) L (cornerDepth β L)) i j) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ j,
      taylorCoeff (gaussZDEr β L) j = ((taylorCoeff (gaussZDEr β L) j).re : ℂ) ∧
        0 ≤ (taylorCoeff (gaussZDEr β L) j).re := by
  obtain ⟨L₀, hL₀⟩ := hcov
  refine ⟨max L₀ 2, fun L hL j => ?_⟩
  exact taylorCoeff_gaussZDE_nonneg β hβ (le_of_max_le_right hL)
    (hL₀ L (le_of_max_le_left hL)) j

/-! ### Domination without a sign assumption -/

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

end MellinAveraging.I4

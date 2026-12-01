import Mathlib
import MellinAveraging.BandWhite.SiteCompare
import MellinAveraging.I4.GrowthDESecond

/-!
# The covariance inputs of `TridiagDE.DEGaussI4` (I4 growth and positivity, band-limited model)

From the entrywise comparison of the band-limited depth covariance with the grid Fejér kernel
(`abs_cov_site_sub_le`, `abs_cov_bond_sub_le`, Johnston–Yang PNT) and the smallness of the
domination error at the rank's band (`sc_domErr_le_one`):

* **`negPartDE_le_entErr`**: `δ_L = negPartDE k L D ≤ entErr k L D` (`k ≥ 1`, `4D ≤ L`), hence
  `2 δ_L · 2D ≤ 4 domErr · L^{1/3}` (`two_negPartDE_mul_le`), and `domErr → 0`-type bounds give
  `δ_L · T² → 0` for any bounded `T`.
* **`deCovWhite`**: `I4.DECovWhite β 2`.
* **`deCovWhite_hδ`**: the δ condition of `I4.deCovWhiteS_of` with `c = 4`.
* **`deCovWhiteS`**: `I4.DECovWhiteS β 6`.
* **`deGaussI4`**: `TridiagDE.DEGaussI4 β` (via `I4.deGaussI4_of_cov`).
-/

open Real Finset

namespace MellinAveraging.BandWhite

open MellinAveraging.TridiagDE MellinAveraging.WhiteNoiseLimit.CornerModel

noncomputable section

/-- **The negative part of the band-limited depth covariance is at most the entry error.** -/
theorem negPartDE_le_entErr (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k)
    (hDL : 4 * D ≤ L) : I4.negPartDE k L D ≤ entErr k L D := by
  have hE := entErr_nonneg k L D
  have hLpos : ∀ (_ : Fin D), 0 < L := fun dd => by
    have := dd.isLt; omega
  have hθ0 : ∀ (_ : Fin D), 0 ≤ bandTheta k L := fun dd => (bandTheta_pos k (hLpos dd)).le
  have hT : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg L) _
  have key : ∀ i j : Fin (D + D), -CorrelatedDiag.cov (refMDE k L D) i j ≤ entErr k L D := by
    intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · have h := abs_cov_site_sub_le hPNT hk hDL a b
      have hφ := fejerGrid_nonneg (hθ0 a) ((a : ℤ) - (b : ℤ))
      have := (abs_le.mp h).1
      nlinarith [mul_nonneg hT hφ]
    · rw [cov_site_bond_eq_zero]; linarith
    · rw [cs_cov_comm, cov_site_bond_eq_zero]; linarith
    · have h := abs_cov_bond_sub_le hPNT hk hDL a b
      have hφ := fejerGrid_nonneg (hθ0 a) ((a : ℤ) - (b : ℤ))
      have := (abs_le.mp h).1
      nlinarith [mul_nonneg (div_nonneg hT (by norm_num : (0 : ℝ) ≤ 4)) hφ]
  unfold I4.negPartDE
  exact Real.iSup_le (fun p => max_le hE (key p.1 p.2)) hE

/-- `2 δ_L · 2D ≤ 4 domErr · L^{1/3}`: the form used by `I4.deCovWhiteS_of`. -/
theorem two_negPartDE_mul_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k)
    (hDL : 4 * D ≤ L) (hL : 1 ≤ L) :
    2 * I4.negPartDE k L D * ((D + D : ℕ) : ℝ) ≤
      4 * domErr k L D * (L : ℝ) ^ ((1 : ℝ) / 3) := by
  have h := negPartDE_le_entErr hPNT hk hDL
  have hT : 0 < (L : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < L)) _
  have hdom : domErr k L D * (L : ℝ) ^ ((1 : ℝ) / 3) = D * entErr k L D := by
    unfold domErr; field_simp
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h hD]

/-- The depth covariance quadratic form splits into the site and the bond blocks. -/
lemma covQ_refMDE_split (k L D : ℕ) (ℓ : Fin (D + D) → ℝ) :
    I4.covQ (refMDE k L D) ℓ =
      (∑ a : Fin D, ∑ b : Fin D, ℓ (Fin.castAdd D a) * ℓ (Fin.castAdd D b) *
          CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D a) (Fin.castAdd D b)) +
      ∑ a : Fin D, ∑ b : Fin D, ℓ (Fin.natAdd D a) * ℓ (Fin.natAdd D b) *
          CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D a) (Fin.natAdd D b) := by
  unfold I4.covQ
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, cov_site_bond_eq_zero, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_add_distrib, show (∑ a : Fin D, ∑ b : Fin D, ℓ (Fin.natAdd D a) * ℓ (Fin.castAdd D b) *
      CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D a) (Fin.castAdd D b)) = 0 from
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      rw [cs_cov_comm, cov_site_bond_eq_zero, mul_zero]]
  ring

/-- **The band-limited depth covariance is dominated by lattice white noise**:
`ℓᵀCℓ ≤ (1 + domErr) L^{1/3} Σ ℓ²`. -/
theorem covQ_refMDE_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * π) (hδ : 0 ≤ domErr k L D) (ℓ : Fin (D + D) → ℝ) :
    I4.covQ (refMDE k L D) ℓ ≤ (1 + domErr k L D) * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 := by
  rw [covQ_refMDE_split]
  have h1 := site_domination hPNT hk hDL hθ (fun a => ℓ (Fin.castAdd D a))
  have h2 := bond_domination hPNT hk hDL hθ (fun a => ℓ (Fin.natAdd D a))
  have hT : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hw : 0 ≤ ∑ a : Fin D, ℓ (Fin.natAdd D a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : (1 + domErr k L D) * ((L : ℝ) ^ ((1 : ℝ) / 3) / 4) * ∑ a : Fin D, ℓ (Fin.natAdd D a) ^ 2
      ≤ (1 + domErr k L D) * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ a : Fin D, ℓ (Fin.natAdd D a) ^ 2 := by
    have : 0 ≤ (1 + domErr k L D) * ((L : ℝ) ^ ((1 : ℝ) / 3)) * ∑ a : Fin D, ℓ (Fin.natAdd D a) ^ 2 :=
      by positivity
    nlinarith
  rw [Fin.sum_univ_add]
  nlinarith

/-- The band conditions and `domErr ≤ 1` for all large `L`. -/
lemma deCov_eventually {n : ℕ} (β : Fin n → ℝ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      1 ≤ rankBand L ∧ 4 * cornerDepth β L ≤ L ∧ bandTheta (rankBand L) L ≤ 2 * π ∧
        domErr (rankBand L) L (cornerDepth β L) ≤ 1 ∧ 1 ≤ L := by
  obtain ⟨L₁, h1⟩ := band_conditions β
  obtain ⟨L₂, h2⟩ := sc_domErr_le_one β
  refine ⟨max (max L₁ L₂) 1, fun L hL => ?_⟩
  obtain ⟨hk, hD, hθ⟩ := h1 L (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL)
  refine ⟨hk, hD, by linarith [Real.pi_pos], h2 L (le_trans (le_trans (le_max_right _ _)
    (le_max_left _ _)) hL), le_trans (le_max_right _ _) hL⟩

/-- **`I4.DECovWhite β 2`** (Johnston–Yang PNT). -/
theorem deCovWhite (hPNT : PNTJohnstonYang) {n : ℕ} (β : Fin n → ℝ) : I4.DECovWhite β 2 := by
  obtain ⟨L₀, h⟩ := deCov_eventually β
  refine ⟨L₀, fun L hL ℓ => ?_⟩
  obtain ⟨hk, hD, hθ, hδ1, _⟩ := h L hL
  have hδ0 : 0 ≤ domErr (rankBand L) L (cornerDepth β L) := cs_domErr_nonneg _ _ _
  refine (covQ_refMDE_le hPNT hk hD hθ hδ0 ℓ).trans ?_
  have hT : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith

/-- **The δ condition of `I4.deCovWhiteS_of`** with `c = 4`. -/
theorem deCovWhite_hδ (hPNT : PNTJohnstonYang) {n : ℕ} (β : Fin n → ℝ) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      2 * I4.negPartDE (rankBand L) L (cornerDepth β L) *
          ((cornerDepth β L + cornerDepth β L : ℕ) : ℝ) ≤ 4 * (L : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨L₀, h⟩ := deCov_eventually β
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨hk, hD, _, hδ1, hL1⟩ := h L hL
  have h2 := two_negPartDE_mul_le hPNT hk hD hL1
  have hT : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg L) _
  nlinarith

/-- **`I4.DECovWhiteS β 6`** (Johnston–Yang PNT). -/
theorem deCovWhiteS (hPNT : PNTJohnstonYang) {n : ℕ} (β : Fin n → ℝ) : I4.DECovWhiteS β 6 := by
  have h := I4.deCovWhiteS_of β (deCovWhite hPNT β) (deCovWhite_hδ hPNT β)
  norm_num at h
  exact h

/-- **`TridiagDE.DEGaussI4 β`** (Johnston–Yang PNT). -/
theorem deGaussI4 (hPNT : PNTJohnstonYang) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    TridiagDE.DEGaussI4 β :=
  I4.deGaussI4_of_cov β hβ (deCovWhite hPNT β) (deCovWhiteS hPNT β)

end

end MellinAveraging.BandWhite

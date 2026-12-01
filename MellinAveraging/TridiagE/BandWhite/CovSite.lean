import Mathlib
import MellinAveraging.BandWhite.CovSite
import MellinAveraging.TridiagE.BandWhite.SiteModels

/-!
# Site-level band covariances vs white, `Ω = e^k`

The analogue of `BandWhite.CovSite` for the model of `TridiagE.Model`: `C^B = cov (bandSite k L D)`
against `C^W = cov (whiteSite L)`. Every declaration below shadows the one of the same name in
`MellinAveraging.BandWhite`; the bilinear-form algebra (`cs_bil`, `cs_del`, `cs_sW`, `cs_bW`, …)
and the white-model facts are reused.

* `cs_cov_bandSite`, `cs_covQ_bandSite`: the band covariance in depth coordinates.
* `sum_bandU_sq_le`, `sum_bandB_sq_le`, `bandSite_eq_zero_of_deep`.
* **Domination** `covQ_bandSite_le`: `ℓᵀC^Bℓ ≤ (1 + δ) ℓᵀC^Wℓ`.
* `abs_cov_bandSite_le`, `rowsum_bandSite_le` and **`highpass_pathwise`**.
-/

open Real Finset

namespace MellinAveraging.TridiagE.BandWhite

open MellinAveraging.TridiagDE MellinAveraging.BandWhite

noncomputable section

lemma cs_domErr_nonneg (k L D : ℕ) : 0 ≤ domErr k L D := by
  unfold domErr
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (entErr_nonneg k L D))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma cs_bandTheta_nonneg (k L : ℕ) : 0 ≤ bandTheta k L := by
  unfold bandTheta
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The raw site covariance block `C_site(dd, dd')`. -/
def cs_Cs (k L D : ℕ) : Fin D → Fin D → ℝ := fun dd dd' =>
  CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd')

/-- The raw bond covariance block `C_bond(dd, dd')`. -/
def cs_Cb (k L D : ℕ) : Fin D → Fin D → ℝ := fun dd dd' =>
  CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd')

lemma cs_bandU_eq (k L D : ℕ) (j : Fin L) (l : primeWindowDE k × Bool) :
    bandU k L D j l = ∑ dd, cs_del D (L - 1 - j) dd * refMDE k L D (Fin.castAdd D dd) l := by
  rw [cs_sum_del]
  unfold bandU depthSiteN
  have hj := j.isLt
  by_cases h : L - 1 - (j : ℕ) < D
  · rw [dite_eq_left h, dite_eq_left ⟨h, hj⟩]
  · rw [dite_eq_right h, dite_eq_right (fun hh => h hh.1)]

lemma cs_bandB_eq (k L D : ℕ) (j : ℕ) (l : primeWindowDE k × Bool) :
    bandB k L D j l = (if j + 2 ≤ L then 1 else 0) *
      ∑ dd, cs_del D (L - 2 - j) dd * refMDE k L D (Fin.natAdd D dd) l := by
  rw [cs_sum_del]
  unfold bandB depthBondN
  by_cases h2 : j + 2 ≤ L
  · rw [ite_eq_left h2, one_mul]
    by_cases h : L - 2 - j < D
    · rw [dite_eq_left h, dite_eq_left ⟨h, h2⟩]
    · rw [dite_eq_right h, dite_eq_right (fun hh => h hh.1)]
  · rw [ite_eq_right h2, zero_mul, dite_eq_right (fun hh => h2 hh.2)]

lemma cs_bandSite_eq (k L D : ℕ) (i : Fin L) (l : primeWindowDE k × Bool) :
    bandSite k L D i l = ∑ dd, cs_sW L D i dd * refMDE k L D (Fin.castAdd D dd) l
      + ∑ dd, cs_bW L D i dd * refMDE k L D (Fin.natAdd D dd) l := by
  have hi := i.isLt
  rw [cs_sum_bW]
  simp only [bandSite, siteRed, siteReduce, cs_sW]
  rw [cs_bandU_eq]
  by_cases hi0 : (i : ℕ) = 0
  · rw [ite_eq_left hi0, cs_bandB_eq, ite_eq_right (by omega : ¬ 1 ≤ (i : ℕ))]
    ring
  · rw [ite_eq_right hi0, cs_bandB_eq, cs_bandB_eq, ite_eq_left (by omega : 1 ≤ (i : ℕ)),
      ite_eq_left (by omega : (i : ℕ) - 1 + 2 ≤ L),
      show L - 2 - ((i : ℕ) - 1) = L - 1 - i by omega]
    ring

/-- **The band site covariance in depth coordinates**: `C^B_{ij} = sW_iᵀ C_site sW_j +
bW_iᵀ C_bond bW_j` (the site–bond cross terms vanish). -/
theorem cs_cov_bandSite (k L D : ℕ) (i j : Fin L) :
    CorrelatedDiag.cov (bandSite k L D) i j =
      cs_bil (cs_Cs k L D) (cs_sW L D i) (cs_sW L D j)
        + cs_bil (cs_Cb k L D) (cs_bW L D i) (cs_bW L D j) := by
  have h0 : ∀ x y : Fin D → ℝ, cs_bil (fun a b => ∑ l, refMDE k L D (Fin.castAdd D a) l *
      refMDE k L D (Fin.natAdd D b) l) x y = 0 := by
    intro x y
    unfold cs_bil
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    show x a * y b * CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D a) (Fin.natAdd D b) = 0
    rw [cov_site_bond_eq_zero, mul_zero]
  have h0' : ∀ x y : Fin D → ℝ, cs_bil (fun a b => ∑ l, refMDE k L D (Fin.natAdd D a) l *
      refMDE k L D (Fin.castAdd D b) l) x y = 0 := by
    intro x y
    unfold cs_bil
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    show x a * y b * CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D a) (Fin.castAdd D b) = 0
    rw [cs_cov_comm, cov_site_bond_eq_zero, mul_zero]
  unfold CorrelatedDiag.cov
  simp_rw [cs_bandSite_eq, add_mul, mul_add, Finset.sum_add_distrib, cs_sum_lin_mul, h0, h0']
  simp only [add_zero, zero_add]
  rfl

/-- **The band quadratic form in depth coordinates.** -/
theorem cs_covQ_bandSite (k L D : ℕ) (ℓ : Fin L → ℝ) :
    I4.covQ (bandSite k L D) ℓ =
      cs_bil (cs_Cs k L D) (fun dd => ∑ i, ℓ i * cs_sW L D i dd)
          (fun dd => ∑ i, ℓ i * cs_sW L D i dd)
        + cs_bil (cs_Cb k L D) (fun dd => ∑ i, ℓ i * cs_bW L D i dd)
          (fun dd => ∑ i, ℓ i * cs_bW L D i dd) := by
  unfold I4.covQ
  simp_rw [cs_cov_bandSite, mul_add, Finset.sum_add_distrib]
  rw [cs_bil_quad, cs_bil_quad]

/-- **Site variances**: `Σ_l (U^B_{jl})² ≤ T φ(0) + entErr`. -/
theorem sum_bandU_sq_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (j : Fin L) :
    ∑ l, bandU k L D j l ^ 2 ≤
      (L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) 0 + entErr k L D := by
  by_cases h : L - 1 - (j : ℕ) < D ∧ (j : ℕ) < L
  · have hc := abs_cov_site_le hPNT hk hDL ⟨L - 1 - j, h.1⟩ ⟨L - 1 - j, h.1⟩
    rw [sub_self] at hc
    calc ∑ l, bandU k L D j l ^ 2
        = CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D ⟨L - 1 - j, h.1⟩)
            (Fin.castAdd D ⟨L - 1 - j, h.1⟩) := by
          unfold CorrelatedDiag.cov
          refine Finset.sum_congr rfl fun l _ => ?_
          unfold bandU depthSiteN
          rw [dite_eq_left h, sq]
      _ ≤ _ := (le_abs_self _).trans hc
  · have h0 : ∑ l, bandU k L D j l ^ 2 = 0 := Finset.sum_eq_zero fun l _ => by
      unfold bandU depthSiteN
      rw [dite_eq_right h]
      ring
    rw [h0]
    have := fejerGrid_nonneg (cs_bandTheta_nonneg k L) 0
    have := cs_T_nonneg L
    have := entErr_nonneg k L D
    positivity

/-- **Bond variances**: `Σ_l (B^B_{jl})² ≤ (T/4) φ(0) + entErr`. -/
theorem sum_bandB_sq_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (j : ℕ) :
    ∑ l, bandB k L D j l ^ 2 ≤
      (L : ℝ) ^ ((1 : ℝ) / 3) / 4 * fejerGrid (bandTheta k L) 0 + entErr k L D := by
  by_cases h : L - 2 - j < D ∧ j + 2 ≤ L
  · have hc := abs_cov_bond_le hPNT hk hDL ⟨L - 2 - j, h.1⟩ ⟨L - 2 - j, h.1⟩
    rw [sub_self] at hc
    calc ∑ l, bandB k L D j l ^ 2
        = CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D ⟨L - 2 - j, h.1⟩)
            (Fin.natAdd D ⟨L - 2 - j, h.1⟩) := by
          unfold CorrelatedDiag.cov
          refine Finset.sum_congr rfl fun l _ => ?_
          unfold bandB depthBondN
          rw [dite_eq_left h, sq]
      _ ≤ _ := (le_abs_self _).trans hc
  · have h0 : ∑ l, bandB k L D j l ^ 2 = 0 := Finset.sum_eq_zero fun l _ => by
      unfold bandB depthBondN
      rw [dite_eq_right h]
      ring
    rw [h0]
    have := fejerGrid_nonneg (cs_bandTheta_nonneg k L) 0
    have := cs_T_nonneg L
    have := entErr_nonneg k L D
    positivity

/-- Beyond the depth `D` the band site noise vanishes. -/
theorem bandSite_eq_zero_of_deep {k L D : ℕ} (i : Fin L) (hi : D < L - 1 - (i : ℕ))
    (l : primeWindowDE k × Bool) : bandSite k L D i l = 0 := by
  rw [cs_bandSite_eq, cs_sum_bW]
  simp only [cs_sW]
  rw [cs_sum_del, cs_sum_del, cs_sum_del,
    dite_eq_right (show ¬ (L - 1 - (i : ℕ) < D) by omega),
    dite_eq_right (show ¬ (L - 2 - (i : ℕ) < D) by omega),
    dite_eq_right (show ¬ (L - 1 - (i : ℕ) < D) by omega)]
  ring

/-- Beyond the depth `D` the band site covariances vanish. -/
theorem cov_bandSite_eq_zero_of_deep {k L D : ℕ} (i j : Fin L)
    (h : D < L - 1 - (i : ℕ) ∨ D < L - 1 - (j : ℕ)) :
    CorrelatedDiag.cov (bandSite k L D) i j = 0 := by
  unfold CorrelatedDiag.cov
  rcases h with h | h
  · simp [bandSite_eq_zero_of_deep i h]
  · simp [bandSite_eq_zero_of_deep j h]

/-- **Domination**: `ℓᵀ C^B ℓ ≤ (1 + δ) ℓᵀ C^W ℓ`. -/
theorem covQ_bandSite_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * π) (ℓ : Fin L → ℝ) :
    I4.covQ (bandSite k L D) ℓ ≤ (1 + domErr k L D) * I4.covQ (whiteSite L) ℓ := by
  have hT0 := cs_T_nonneg L
  have hδ := cs_domErr_nonneg k L D
  rw [cs_covQ_bandSite, covQ_whiteSite_eq]
  have h1 : cs_bil (cs_Cs k L D) (fun dd => ∑ i, ℓ i * cs_sW L D i dd)
      (fun dd => ∑ i, ℓ i * cs_sW L D i dd) ≤ (1 + domErr k L D) * (L : ℝ) ^ ((1 : ℝ) / 3) *
        ∑ dd, (∑ i, ℓ i * cs_sW L D i dd) ^ 2 :=
    site_domination hPNT hk hDL hθ _
  have h2 : cs_bil (cs_Cb k L D) (fun dd => ∑ i, ℓ i * cs_bW L D i dd)
      (fun dd => ∑ i, ℓ i * cs_bW L D i dd) ≤ (1 + domErr k L D) * ((L : ℝ) ^ ((1 : ℝ) / 3) / 4) *
        ∑ dd, (∑ i, ℓ i * cs_bW L D i dd) ^ 2 :=
    bond_domination hPNT hk hDL hθ _
  have h3 : ∑ dd : Fin D, (∑ i, ℓ i * cs_sW L D i dd) ^ 2 ≤ ∑ i, ℓ i ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun dd _ => by
      rw [cs_vS_eq (by omega)])) ?_
    refine cs_sum_comp_le (fun dd : Fin D => (⟨L - 1 - dd, by have := dd.isLt; omega⟩ : Fin L))
      (fun a b hab => ?_) (fun i => ℓ i ^ 2) (fun i => sq_nonneg _)
    simp only [Fin.mk.injEq] at hab
    have := a.isLt
    have := b.isLt
    exact Fin.ext (by omega)
  have h4 : ∑ dd : Fin D, (∑ i, ℓ i * cs_bW L D i dd) ^ 2 ≤
      ∑ j : Fin L, (if h : (j : ℕ) + 1 < L then (ℓ j + ℓ ⟨j + 1, h⟩) ^ 2 else 0) := by
    have hσ : ∀ dd : Fin D, L - 2 - (dd : ℕ) < L := fun dd => by have := dd.isLt; omega
    calc ∑ dd : Fin D, (∑ i, ℓ i * cs_bW L D i dd) ^ 2
        = ∑ dd : Fin D, (fun j : Fin L =>
            if h : (j : ℕ) + 1 < L then (ℓ j + ℓ ⟨j + 1, h⟩) ^ 2 else 0) ⟨L - 2 - dd, hσ dd⟩ := by
          refine Finset.sum_congr rfl fun dd _ => ?_
          have hdd := dd.isLt
          rw [cs_vB_eq (by omega)]
          show _ = if h : L - 2 - (dd : ℕ) + 1 < L then
            (ℓ ⟨L - 2 - dd, hσ dd⟩ + ℓ ⟨L - 2 - dd + 1, h⟩) ^ 2 else 0
          rw [dite_eq_left (by omega)]
          have e : (⟨L - 1 - (dd : ℕ), by omega⟩ : Fin L) = ⟨L - 2 - dd + 1, by omega⟩ :=
            Fin.ext (by show L - 1 - (dd : ℕ) = L - 2 - dd + 1; omega)
          rw [e]
      _ ≤ _ := by
          refine cs_sum_comp_le (fun dd : Fin D => (⟨L - 2 - dd, hσ dd⟩ : Fin L))
            (fun a b hab => ?_)
            (fun j : Fin L => if h : (j : ℕ) + 1 < L then (ℓ j + ℓ ⟨j + 1, h⟩) ^ 2 else 0)
            (fun j => by split_ifs <;> positivity)
          simp only [Fin.mk.injEq] at hab
          have := a.isLt
          have := b.isLt
          exact Fin.ext (by omega)
  have h5 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + domErr k L D) hT0)
  have h6 := mul_le_mul_of_nonneg_left h4
    (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + domErr k L D) (by positivity :
      (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) / 4))
  nlinarith

lemma cs_abs_bil_site (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (m m' : ℕ) :
    |cs_bil (cs_Cs k L D) (cs_del D m) (cs_del D m')| ≤
      (L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) ((m : ℤ) - m') + entErr k L D := by
  rw [cs_bil_del_del]
  split_ifs with h
  · exact abs_cov_site_le hPNT hk hDL ⟨m, h.1⟩ ⟨m', h.2⟩
  · rw [abs_zero]
    have := fejerGrid_nonneg (cs_bandTheta_nonneg k L) ((m : ℤ) - m')
    have := cs_T_nonneg L
    have := entErr_nonneg k L D
    positivity

lemma cs_abs_bil_bond (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (m m' : ℕ) :
    |cs_bil (cs_Cb k L D) (cs_del D m) (cs_del D m')| ≤
      (L : ℝ) ^ ((1 : ℝ) / 3) / 4 * fejerGrid (bandTheta k L) ((m : ℤ) - m') + entErr k L D := by
  rw [cs_bil_del_del]
  split_ifs with h
  · exact abs_cov_bond_le hPNT hk hDL ⟨m, h.1⟩ ⟨m', h.2⟩
  · rw [abs_zero]
    have := fejerGrid_nonneg (cs_bandTheta_nonneg k L) ((m : ℤ) - m')
    have := cs_T_nonneg L
    have := entErr_nonneg k L D
    positivity

/-- **Off-diagonal entries**: `|C^B_{ij}| ≤ kapEnv k L D i j`
(`T (φ(n) + (φ(n-1) + 2φ(n) + φ(n+1))/4) + 5 entErr`, `n = i - j`, for both depths `≤ D`;
`C^B_{ij} = 0` otherwise). The bound holds on the diagonal too. -/
theorem abs_cov_bandSite_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k)
    (hDL : 4 * D ≤ L) (i j : Fin L) (_hij : i ≠ j) :
    |CorrelatedDiag.cov (bandSite k L D) i j| ≤ kapEnv k L D i j := by
  have hi := i.isLt
  have hj := j.isLt
  have hT0 := cs_T_nonneg L
  have he0 := entErr_nonneg k L D
  have hθ0 := cs_bandTheta_nonneg k L
  unfold kapEnv
  split_ifs with hdep
  · rw [cs_cov_bandSite, cs_bil_bW_left, cs_bil_bW_right, cs_bil_bW_right]
    set φ := fejerGrid (bandTheta k L) with hφ
    set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hT
    set e := entErr k L D with he
    have hn := fejerGrid_nonneg hθ0 ((i : ℤ) - j)
    have hn1 := fejerGrid_nonneg hθ0 ((i : ℤ) - j + 1)
    have hn2 := fejerGrid_nonneg hθ0 ((i : ℤ) - j - 1)
    -- the site term
    have hS : |cs_bil (cs_Cs k L D) (cs_sW L D i) (cs_sW L D j)| ≤ T * φ ((i : ℤ) - j) + e := by
      have := cs_abs_bil_site hPNT hk hDL (L - 1 - i) (L - 1 - j)
      rwa [show ((L - 1 - (i : ℕ) : ℕ) : ℤ) - ((L - 1 - (j : ℕ) : ℕ) : ℤ) = -((i : ℤ) - j) by
        omega, fejerGrid_neg] at this
    -- the four bond terms
    have hB11 : |(if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 2 - j)))| ≤
        T / 4 * φ ((i : ℤ) - j) + e := by
      refine cs_abs_ite_mul_le (by positivity) fun h1 h2 => ?_
      have := cs_abs_bil_bond hPNT hk hDL (L - 2 - i) (L - 2 - j)
      rwa [show ((L - 2 - (i : ℕ) : ℕ) : ℤ) - ((L - 2 - (j : ℕ) : ℕ) : ℤ) = -((i : ℤ) - j) by
        omega, fejerGrid_neg] at this
    have hB12 : |(if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 1 - j)))| ≤
        T / 4 * φ ((i : ℤ) - j + 1) + e := by
      refine cs_abs_ite_mul_le (by positivity) fun h1 h2 => ?_
      have := cs_abs_bil_bond hPNT hk hDL (L - 2 - i) (L - 1 - j)
      rwa [show ((L - 2 - (i : ℕ) : ℕ) : ℤ) - ((L - 1 - (j : ℕ) : ℕ) : ℤ) = -((i : ℤ) - j + 1) by
        omega, fejerGrid_neg] at this
    have hB21 : |(if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 2 - j)))| ≤
        T / 4 * φ ((i : ℤ) - j - 1) + e := by
      refine cs_abs_ite_mul_le (by positivity) fun h1 h2 => ?_
      have := cs_abs_bil_bond hPNT hk hDL (L - 1 - i) (L - 2 - j)
      rwa [show ((L - 1 - (i : ℕ) : ℕ) : ℤ) - ((L - 2 - (j : ℕ) : ℕ) : ℤ) = -((i : ℤ) - j - 1) by
        omega, fejerGrid_neg] at this
    have hB22 : |(if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 1 - j)))| ≤
        T / 4 * φ ((i : ℤ) - j) + e := by
      refine cs_abs_ite_mul_le (by positivity) fun h1 h2 => ?_
      have := cs_abs_bil_bond hPNT hk hDL (L - 1 - i) (L - 1 - j)
      rwa [show ((L - 1 - (i : ℕ) : ℕ) : ℤ) - ((L - 1 - (j : ℕ) : ℕ) : ℤ) = -((i : ℤ) - j) by
        omega, fejerGrid_neg] at this
    rw [mul_add, mul_add]
    have t1 := abs_add_le (cs_bil (cs_Cs k L D) (cs_sW L D i) (cs_sW L D j))
      ((if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 2 - j))) +
       (if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 1 - j))) +
       ((if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 2 - j))) +
       (if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 1 - j)))))
    have t2 := abs_add_le
      ((if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 2 - j))) +
       (if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 1 - j))))
      ((if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 2 - j))) +
       (if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 1 - j))))
    have t3 := abs_add_le
      ((if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 2 - j))))
      ((if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 1 - j))))
    have t4 := abs_add_le
      ((if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 2 - j))))
      ((if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 1 - j))))
    linarith
  · rw [cov_bandSite_eq_zero_of_deep i j (by omega), abs_zero]

/-- **Row sums of the band covariance in depth coordinates**: `Σ_j C^B_{ij}` is the raw site
row sum at the depth of `i` plus twice the raw bond row sums of the bonds touching `i`. -/
theorem cs_rowsum_bandSite (k : ℕ) {L D : ℕ} (hDL : D + 1 ≤ L) (i : Fin L) :
    ∑ j, CorrelatedDiag.cov (bandSite k L D) i j =
      (if h : L - 1 - (i : ℕ) < D then cs_rs (cs_Cs k L D) ⟨L - 1 - i, h⟩ else 0)
        + 2 * ((if (i : ℕ) + 2 ≤ L then 1 else 0) *
                (if h : L - 2 - (i : ℕ) < D then cs_rs (cs_Cb k L D) ⟨L - 2 - i, h⟩ else 0)
              + (if 1 ≤ (i : ℕ) then 1 else 0) *
                (if h : L - 1 - (i : ℕ) < D then cs_rs (cs_Cb k L D) ⟨L - 1 - i, h⟩ else 0)) := by
  simp_rw [cs_cov_bandSite]
  rw [Finset.sum_add_distrib, cs_bil_sum_right', cs_bil_sum_right']
  have e1 : (fun dd => ∑ j : Fin L, cs_sW L D j dd) = fun _ => (1 : ℝ) :=
    funext fun dd => cs_sum_sW (by omega) dd
  have e2 : (fun dd => ∑ j : Fin L, cs_bW L D j dd) = fun _ => (2 : ℝ) :=
    funext fun dd => cs_sum_bW' hDL dd
  rw [e1, e2, cs_bil_const_right, cs_bil_const_right, one_mul, cs_sum_bW]
  simp only [cs_sW]
  rw [cs_sum_del, cs_sum_del, cs_sum_del]
  rfl

lemma cs_rs_site_ge_crude (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (dd : Fin D) : -(D * entErr k L D) ≤ cs_rs (cs_Cs k L D) dd := by
  have h1 : ∀ dd' : Fin D, -entErr k L D ≤ cs_Cs k L D dd dd' := by
    intro dd'
    have h := abs_cov_site_sub_le hPNT hk hDL dd dd'
    have := mul_nonneg (cs_T_nonneg L)
      (fejerGrid_nonneg (cs_bandTheta_nonneg k L) ((dd : ℤ) - dd'))
    rw [abs_le] at h
    show -entErr k L D ≤ CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd')
    linarith [h.1]
  calc -(D * entErr k L D) = ∑ dd' : Fin D, -entErr k L D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun dd' _ => h1 dd'

lemma cs_rs_bond_ge_crude (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (dd : Fin D) : -(D * entErr k L D / 4) ≤ cs_rs (cs_Cb k L D) dd := by
  have h1 : ∀ dd' : Fin D, -(entErr k L D / 4) ≤ cs_Cb k L D dd dd' := by
    intro dd'
    have h := abs_cov_bond_sub_le hPNT hk hDL dd dd'
    have := mul_nonneg (div_nonneg (cs_T_nonneg L) (by norm_num : (0 : ℝ) ≤ 4))
      (fejerGrid_nonneg (cs_bandTheta_nonneg k L) ((dd : ℤ) - dd'))
    rw [abs_le] at h
    show -(entErr k L D / 4) ≤
      CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd')
    linarith [h.1]
  calc -(D * entErr k L D / 4) = ∑ dd' : Fin D, -(entErr k L D / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun dd' _ => h1 dd'

/-- **Row sums**: `(1+δ) Σ_j C^W_{ij} - Σ_j C^B_{ij} ≤ rhoEnv k L D i`. -/
theorem rowsum_bandSite_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * π) (i : Fin L) :
    (1 + domErr k L D) * ∑ j, CorrelatedDiag.cov (whiteSite L) i j
      - ∑ j, CorrelatedDiag.cov (bandSite k L D) i j ≤ rhoEnv k L D i := by
  have hi := i.isLt
  have hT0 := cs_T_nonneg L
  have he0 := entErr_nonneg k L D
  have hδ0 := cs_domErr_nonneg k L D
  have hθ0 := cs_bandTheta_nonneg k L
  have hDe : 0 ≤ (D : ℝ) * entErr k L D := mul_nonneg (Nat.cast_nonneg _) he0
  rw [cs_rowsum_bandSite k (by omega) i]
  have cS : -(D * entErr k L D) ≤
      (if h : L - 1 - (i : ℕ) < D then cs_rs (cs_Cs k L D) ⟨L - 1 - i, h⟩ else 0) :=
    cs_dite_ge _ _ hDe (cs_rs_site_ge_crude hPNT hk hDL)
  have cB1 : -(D * entErr k L D / 4) ≤ (if (i : ℕ) + 2 ≤ L then 1 else 0) *
      (if h : L - 2 - (i : ℕ) < D then cs_rs (cs_Cb k L D) ⟨L - 2 - i, h⟩ else 0) :=
    cs_ite_mul_ge (by positivity) (cs_dite_ge _ _ (by positivity) (cs_rs_bond_ge_crude hPNT hk hDL))
  have cB2 : -(D * entErr k L D / 4) ≤ (if 1 ≤ (i : ℕ) then 1 else 0) *
      (if h : L - 1 - (i : ℕ) < D then cs_rs (cs_Cb k L D) ⟨L - 1 - i, h⟩ else 0) :=
    cs_ite_mul_ge (by positivity) (cs_dite_ge _ _ (by positivity) (cs_rs_bond_ge_crude hPNT hk hDL))
  have hW := sum_cov_whiteSite_le i
  unfold rhoEnv
  by_cases hdd : 2 * (L - 1 - (i : ℕ)) < D
  · -- near the edge: `2 dd < D`
    rw [ite_eq_left hdd]
    have hm : L - 1 - (i : ℕ) < D := by omega
    have hi1 : 1 ≤ (i : ℕ) := by omega
    have hθpos : 0 < bandTheta k L := bandTheta_pos k (by omega)
    obtain ⟨dd, hdd_eq⟩ : ∃ dd : Fin D, (dd : ℕ) = L - 1 - i := ⟨⟨L - 1 - i, hm⟩, rfl⟩
    have e_dd : (⟨L - 1 - (i : ℕ), hm⟩ : Fin D) = dd := Fin.ext hdd_eq.symm
    rw [dite_eq_left hm, dite_eq_left hm, e_dd, ite_eq_left hi1]
    have key_s : (L : ℝ) ^ ((1 : ℝ) / 3) *
          (1 - fejerTail (bandTheta k L) (min (dd : ℕ) (D - 1 - dd) + 1))
        - D * entErr k L D ≤ cs_rs (cs_Cs k L D) dd := rowsum_site_ge hPNT hk hDL hθ dd
    have key_b : (L : ℝ) ^ ((1 : ℝ) / 3) / 4 *
          (1 - fejerTail (bandTheta k L) (min (dd : ℕ) (D - 1 - dd) + 1))
        - D * entErr k L D / 4 ≤ cs_rs (cs_Cb k L D) dd := rowsum_bond_ge hPNT hk hDL hθ dd
    rw [show min (dd : ℕ) (D - 1 - dd) = dd by omega] at key_s key_b
    by_cases h0 : (dd : ℕ) = 0
    · -- the edge site `i = L - 1`
      rw [ite_eq_right (show ¬ ((i : ℕ) + 2 ≤ L) by omega),
        sum_cov_whiteSite_last (by omega) i (by omega),
        show max (L - 1 - (i : ℕ)) 1 = 1 by omega]
      rw [h0, zero_add] at key_s key_b
      have hF := cs_fejerTail_nonneg hθ0 1
      have h1 := mul_nonneg hT0 hF
      have h2 := mul_nonneg hδ0 hT0
      nlinarith
    · -- `1 ≤ dd`: two bonds
      have hdd1 : 1 ≤ (dd : ℕ) := by omega
      have hm1 : L - 2 - (i : ℕ) < D := by omega
      obtain ⟨dd1, hdd1_eq⟩ : ∃ dd1 : Fin D, (dd1 : ℕ) = L - 2 - i := ⟨⟨L - 2 - i, hm1⟩, rfl⟩
      have e_dd1 : (⟨L - 2 - (i : ℕ), hm1⟩ : Fin D) = dd1 := Fin.ext hdd1_eq.symm
      rw [ite_eq_left (show (i : ℕ) + 2 ≤ L by omega), dite_eq_left hm1, e_dd1,
        sum_cov_whiteSite_bulk i hi1 (by omega),
        show max (L - 1 - (i : ℕ)) 1 = dd by omega]
      have key_b1 : (L : ℝ) ^ ((1 : ℝ) / 3) / 4 *
            (1 - fejerTail (bandTheta k L) (min (dd1 : ℕ) (D - 1 - dd1) + 1))
          - D * entErr k L D / 4 ≤ cs_rs (cs_Cb k L D) dd1 := rowsum_bond_ge hPNT hk hDL hθ dd1
      rw [show min (dd1 : ℕ) (D - 1 - dd1) + 1 = dd by omega] at key_b1
      have hF := cs_fejerTail_succ_le hθpos hdd1
      have hF0 := cs_fejerTail_nonneg hθ0 (dd : ℕ)
      have hF1 := cs_fejerTail_nonneg hθ0 ((dd : ℕ) + 1)
      have h1 := mul_le_mul_of_nonneg_left hF hT0
      have h2 := mul_nonneg hδ0 hT0
      nlinarith
  · -- away from the edge: crude bounds
    rw [ite_eq_right hdd]
    have := mul_le_mul_of_nonneg_left hW (by linarith : (0 : ℝ) ≤ 1 + domErr k L D)
    linarith

/-- **The high-pass pathwise bound** (PROOF.md §6.4): with `Z = (1+δ)C^W - C^B`,
`½ ℓᵀZℓ ≤ ½ Σ_i ρ_i ℓ_i² + ¼ Σ_{ij} κ_{ij} (ℓ_i - ℓ_j)²`. -/
theorem highpass_pathwise (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * π) (ℓ : Fin L → ℝ) :
    (I4.covQ (fun j l => Real.sqrt (1 + domErr k L D) * whiteSite L j l) ℓ
        - I4.covQ (bandSite k L D) ℓ) / 2 ≤
      (1 / 2) * ∑ i, rhoEnv k L D i * ℓ i ^ 2
        + (1 / 4) * ∑ i, ∑ j, kapEnv k L D i j * (ℓ i - ℓ j) ^ 2 := by
  have hδ := cs_domErr_nonneg k L D
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin L → Fin L → ℝ, Z = fun i j =>
      (1 + domErr k L D) * CorrelatedDiag.cov (whiteSite L) i j
        - CorrelatedDiag.cov (bandSite k L D) i j := ⟨_, rfl⟩
  have hZij : ∀ i j, Z i j = (1 + domErr k L D) * CorrelatedDiag.cov (whiteSite L) i j
      - CorrelatedDiag.cov (bandSite k L D) i j := fun i j => by rw [hZ]
  have hcovQ : I4.covQ (fun j l => Real.sqrt (1 + domErr k L D) * whiteSite L j l) ℓ
      - I4.covQ (bandSite k L D) ℓ = ∑ i, ∑ j, ℓ i * ℓ j * Z i j := by
    unfold I4.covQ
    simp_rw [cs_cov_smul, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + domErr k L D)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hZij]; ring
  have hsym : ∀ i j, Z i j = Z j i := fun i j => by
    rw [hZij, hZij, cs_cov_comm (whiteSite L) i j, cs_cov_comm (bandSite k L D) i j]
  rw [hcovQ, cs_quad_identity Z hsym ℓ]
  have hr : ∑ i, (∑ j, Z i j) * ℓ i ^ 2 ≤ ∑ i, rhoEnv k L D i * ℓ i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := rowsum_bandSite_le hPNT hk hDL hθ i
    simp_rw [hZij]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact this
  have hk' : ∑ i, ∑ j, -(Z i j * (ℓ i - ℓ j) ^ 2) ≤
      ∑ i, ∑ j, kapEnv k L D i j * (ℓ i - ℓ j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · have h1 := abs_cov_bandSite_le hPNT hk hDL i j hij
      have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + domErr k L D)
        (cov_whiteSite_nonneg i j)
      have h3 := le_abs_self (CorrelatedDiag.cov (bandSite k L D) i j)
      have h4 : -Z i j ≤ kapEnv k L D i j := by
        rw [hZij]
        linarith
      have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (ℓ i - ℓ j))
      linarith
  have hneg : ∑ i, ∑ j, -(Z i j * (ℓ i - ℓ j) ^ 2) = -∑ i, ∑ j, Z i j * (ℓ i - ℓ j) ^ 2 := by
    simp only [Finset.sum_neg_distrib]
  linarith

end

end MellinAveraging.TridiagE.BandWhite

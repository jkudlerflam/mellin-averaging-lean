import Mathlib
import MellinAveraging.WhiteNoiseLimit.CornerModel

/-!
# `hPre` of the corner window from the site-polynomial form of cross-rank stability

`CornerLocalize.hPre_of_corner_at` takes the cross-rank comparison of the corner's word weights in
`ℓ¹` form (`hw`). Those weights are a `Classical.choose` (`cornerWeights`), fixed only up to
redistribution inside the permutation classes of words, so only the site polynomial they define
is canonical. The variants here take instead the comparison of the **site polynomials** on site
values bounded by `3 Mband k`,

  `|P_{w_L}(a) - P_{w_ref}(a)| ≤ Σ_{j≤d} δ_w(j) (3 Mband k)^j`,

which is the form of `CornerModel.CrossRankStability.poly`, and give the same conclusion (the same
`eLoc + crossErr`, so `crossErr_tiny` applies unchanged).

* `hPre_of_corner_at_poly`, `hPre_of_corner_poly`, `hPre_of_corner_unif_poly`.
-/

open MeasureTheory

noncomputable section

namespace MellinAveraging.CrossRank

open MellinAveraging.CornerPhase MellinAveraging.EdgeOperator MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerInputs MellinAveraging.CornerLocalize

/-- **`hPre` at one rank, site-polynomial form of the cross-rank input.** As
`CornerLocalize.hPre_of_corner_at`, with `hw` replaced by the comparison of the site polynomials
of the corner's depth weights and of `wref` on all site values bounded by `3 Mband k`. -/
theorem hPre_of_corner_at_poly {C : ℝ} (hC : -1 ≤ C) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ a, 0 ≤ β a) {k Lr D : ℕ} (wref : (j : ℕ) → (Fin j → Fin D) → ℝ) (d J₁ : ℕ) {L : ℕ}
    (hL : 64 ≤ L) (hD0 : 1 ≤ D) (hD : 4 * (D : ℝ) ≤ L) (hLr : 2 * |(L : ℝ) - Lr| ≤ L)
    (hJ₁ : L - D ≤ J₁) (hJ₁L : J₁ ≤ L)
    (hgood : ∀ dd : Fin D, bandScale (CorrelatedDiag.ySite (L - 1 - dd)) = k ∧
      GoodCell (V0band k) (Bband C k) ⌊CorrelatedDiag.ySite (L - 1 - dd)⌋)
    {δw : ℕ → ℝ}
    (hw : ∀ a : Fin D → ℝ, (∀ i, |a i| ≤ 3 * Mband k) →
      |sitePoly (depthWeights (cornerWeights β L) D) d a - sitePoly wref d a| ≤
        ∑ j ∈ Finset.range (d + 1), δw j * (3 * Mband k) ^ j) :
    |sitePoly wref d (refSite k Lr D (edgePhase k (EdgeWindow.rankEdge L))) -
        (∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) j).re| ≤
      eLoc β D J₁ d L + crossErr k Lr D d wref δw L := by
  have h4 : 4 * D ≤ L := by exact_mod_cast hD
  have hDL : D ≤ L := by omega
  set θ := edgePhase k (EdgeWindow.rankEdge L)
  have h1 := cornerZ_sitePoly_weights hC hL β hβ (L - D) J₁ (by omega) (by omega) hJ₁ hJ₁L d
  rw [sitePoly_nearPot_depth C hDL] at h1
  have h3 : (fun dd => nearPot C L (L - D) (siteOfDepth L D hDL dd)) = refSite k L D θ :=
    funext fun dd => nearPot_depth_eq_refSite C hDL dd (hgood dd).1 (hgood dd).2
  rw [h3] at h1
  have hsite : ∀ {L' : ℕ}, (∀ dd : Fin D, 2 * (dd : ℕ) < L') →
      ∀ dd : Fin D, |refSite k L' D θ dd| ≤ 3 * Mband k := by
    intro L' hL' dd
    obtain ⟨hp0, hp3⟩ := refPref_le_three (hL' dd)
    unfold refSite
    rw [abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul hp3 (abs_primeNoise_le_Mband k θ _) (abs_nonneg _) (by norm_num)
  have haL := hsite fun dd => (depth_bounds dd.isLt hD hLr).2.2.2.2.2.2.2.1
  have haR := hsite fun dd => (depth_bounds dd.isLt hD hLr).2.2.2.2.2.2.2.2
  have hδ : ∀ dd : Fin D, |refSite k Lr D θ dd - refSite k L D θ dd| ≤ siteErr k Lr D L :=
    fun dd => by rw [abs_sub_comm]; exact abs_refSite_sub_le_siteErr hD hLr θ dd
  have hA := abs_sitePoly_sub_le wref d haR haL hδ
  have hB := hw _ haL
  rw [abs_sub_comm] at hB
  have t1 := abs_sub_le (sitePoly wref d (refSite k Lr D θ)) (sitePoly wref d (refSite k L D θ))
    (∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) j).re
  have t2 := abs_sub_le (sitePoly wref d (refSite k L D θ))
    (sitePoly (depthWeights (cornerWeights β L) D) d (refSite k L D θ))
    (∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) j).re
  unfold eLoc crossErr
  linarith

/-- **`hPre`, pointwise form, site-polynomial cross-rank input** (`CornerLocalize.hPre_of_corner`
with `hw` in site-polynomial form). -/
theorem hPre_of_corner_poly {C : ℝ} (hC : -1 ≤ C) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a)
    {k Lr D : ℕ} (wref : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) (J₁ : ℕ → ℕ)
    {y y₀ : ℝ} (xs : Finset ℝ) {δw : ℕ → ℝ} (hD0 : 1 ≤ D)
    (hsize : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      64 ≤ EdgeWindow.edgeRank x ∧ 4 * (D : ℝ) ≤ EdgeWindow.edgeRank x ∧
      2 * |(EdgeWindow.edgeRank x : ℝ) - Lr| ≤ EdgeWindow.edgeRank x ∧
      EdgeWindow.edgeRank x - D ≤ J₁ (EdgeWindow.edgeRank x) ∧
      J₁ (EdgeWindow.edgeRank x) ≤ EdgeWindow.edgeRank x)
    (hgood : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs → ∀ dd : Fin D,
      bandScale (CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)) = k ∧
      GoodCell (V0band k) (Bband C k) ⌊CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)⌋)
    (hw : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      ∀ a : Fin D → ℝ, (∀ i, |a i| ≤ 3 * Mband k) →
        |sitePoly (depthWeights (cornerWeights β (EdgeWindow.edgeRank x)) D) d a -
          sitePoly wref d a| ≤ ∑ j ∈ Finset.range (d + 1), δw j * (3 * Mband k) ^ j) :
    ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      |sitePolyAt k Lr D wref d x - (∑ j ∈ Finset.range (d + 1),
        PrimeNoise.taylorCoeff (cornerZ C β (EdgeWindow.edgeRank x)) j).re| ≤
      eLoc β D (J₁ (EdgeWindow.edgeRank x)) d (EdgeWindow.edgeRank x) +
        crossErr k Lr D d wref δw (EdgeWindow.edgeRank x) := by
  intro x hx hxb
  obtain ⟨h64, hD, hLr, hJ, hJL⟩ := hsize x hx hxb
  exact hPre_of_corner_at_poly hC β hβ wref d _ h64 hD0 hD hLr hJ hJL (hgood x hx hxb)
    (hw x hx hxb)

/-- **`hPre` of `corner_localize_window`, uniform form, site-polynomial cross-rank input**
(`CornerLocalize.hPre_of_corner_unif` with `hw` in site-polynomial form). -/
theorem hPre_of_corner_unif_poly {C : ℝ} (hC : -1 ≤ C) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ a, 0 ≤ β a) {k Lr D : ℕ} (wref : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ)
    (J₁ : ℕ → ℕ) {y y₀ : ℝ} (xs : Finset ℝ) {δw : ℕ → ℝ} {e_loc : ℝ} (hD0 : 1 ≤ D)
    (hsize : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      64 ≤ EdgeWindow.edgeRank x ∧ 4 * (D : ℝ) ≤ EdgeWindow.edgeRank x ∧
      2 * |(EdgeWindow.edgeRank x : ℝ) - Lr| ≤ EdgeWindow.edgeRank x ∧
      EdgeWindow.edgeRank x - D ≤ J₁ (EdgeWindow.edgeRank x) ∧
      J₁ (EdgeWindow.edgeRank x) ≤ EdgeWindow.edgeRank x)
    (hgood : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs → ∀ dd : Fin D,
      bandScale (CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)) = k ∧
      GoodCell (V0band k) (Bband C k) ⌊CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)⌋)
    (hw : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      ∀ a : Fin D → ℝ, (∀ i, |a i| ≤ 3 * Mband k) →
        |sitePoly (depthWeights (cornerWeights β (EdgeWindow.edgeRank x)) D) d a -
          sitePoly wref d a| ≤ ∑ j ∈ Finset.range (d + 1), δw j * (3 * Mband k) ^ j)
    (he : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      eLoc β D (J₁ (EdgeWindow.edgeRank x)) d (EdgeWindow.edgeRank x) +
        crossErr k Lr D d wref δw (EdgeWindow.edgeRank x) ≤ e_loc) :
    ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      |sitePolyAt k Lr D wref d x - (∑ j ∈ Finset.range (d + 1),
        PrimeNoise.taylorCoeff (cornerZ C β (EdgeWindow.edgeRank x)) j).re| ≤ e_loc :=
  fun x hx hxb => (hPre_of_corner_poly hC β hβ wref d J₁ xs hD0 hsize hgood hw x hx hxb).trans
    (he x hx hxb)

end MellinAveraging.CrossRank

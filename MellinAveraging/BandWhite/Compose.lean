import Mathlib
import MellinAveraging.BandWhite.SiteCompare
import MellinAveraging.BandWhite.Reduce
import MellinAveraging.I4.PositivityDE
import MellinAveraging.I4.GrowthUniform
import MellinAveraging.I5Compare.ComposeI5
import MellinAveraging.TridiagDE.Inputs

/-!
# Step 3 assembled: band-limited Gaussian model → lattice-white model, and `DEWhiteI5`

* **`re_gaussZDEr_eq`**: the real part of the band-limited Gaussian model at the coupling `1` is
  the Gaussian average `E_g Π_a Tr e^{-τ_a (H₀ + tridiag(U^B g, B^B g))}`
  (`H₀ = paperEdgeOp L`, `τ_a = paperTau (β a) L`).
* **`band_white_step3`**: `|Re Z(1) - E_W Π_a Tr e^{τ_a L^{1/6}(G - 2√L)}| ≤ K (1 + log₂ L)^A
  2^{-γk}`, `γ = (1-ε)/(1+ε)`, `k = rankBand L`. Chain: tridiagonal → site reduction for the
  band model (`tridiag_site_reduce` with `bandU`, `bandB`), band vs white at the site level
  (`site_band_white`), site → tridiagonal for the white model (`tridiag_site_reduce` with
  `whiteU`, `whiteB`, and `white_thermProd_eq`). The reduction costs `L^{-1/6} ≤ 2^{-2k}`.
* **`deWhiteI5_of_JY`**: `TridiagDE.DEWhiteI5 β c` for `0 < c < 1`, from `band_white_step3` at
  `ε = (1-c)/(1+c)` (so `γ = c`) and I5′ (`I5Compare.latticeW_sub_airyMomentB`,
  `L^{-1/3} ≤ 2^{-4k}`).
-/

open MeasureTheory ProbabilityTheory Finset Matrix NormedSpace Filter

namespace MellinAveraging.BandWhite

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerModel
  MellinAveraging.TridiagDE

noncomputable section

/-! ### The band-limited model at the coupling `1` -/

/-- **The band-limited Gaussian model at `v = 1`**:
`Re Z(1) = E_g Π_a Tr e^{-τ_a (H₀ + tridiag(U^B g, B^B g))}`. -/
theorem re_gaussZDEr_eq {n : ℕ} (β : Fin n → ℝ) (L : ℕ) :
    (TridiagDE.gaussZDEr β L 1).re =
      ∫ g, ∏ a, Matrix.trace (NormedSpace.exp ((-(EdgeBounds.paperTau (β a) L)) •
          (paperEdgeOp L + tridiag (linComb (bandU (rankBand L) L (cornerDepth β L)) g)
            (linComb (bandB (rankBand L) L (cornerDepth β L)) g))))
        ∂CorrelatedDiag.stdGauss (primeWindowDE (rankBand L) × Bool) := by
  unfold TridiagDE.gaussZDEr
  rw [I4.gaussZDE_eq_slot]
  have h := I4.gaussMatZ_ofReal (paperEdgeOp L)
    (I4.slotB (I4.dirDE L (cornerDepth β L)) (refMDE (rankBand L) L (cornerDepth β L)))
    (fun b => EdgeBounds.paperTau (β b) L) 1
  rw [Complex.ofReal_one] at h
  rw [h, Complex.ofReal_re]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only
  rw [I4.noiseMat_slotB, ← I4.nearNoiseDE_eq_sum, one_smul,
    ← nearNoiseDE_refValDEG_eq_tridiag]
  rfl

/-! ### Rates -/

/-- `L^{-s} ≤ 2^{-γk}` for `γ ≤ 12 s` at the rank's band (`(2^k)^{12} ≤ L`, `L ≥ 4096`). -/
lemma cmp_rpow_neg_le {L : ℕ} (hL : 4096 ≤ L) {s γ : ℝ} (hs : 0 ≤ s) (hγ : γ ≤ 12 * s) :
    (L : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-(γ * (rankBand L : ℝ))) := by
  have h12 := hp_two_pow_rankBand_pow_twelve_le hL
  have e : ((2 : ℝ) ^ rankBand L) ^ 12 = (2 : ℝ) ^ (12 * (rankBand L : ℝ)) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    push_cast
    ring_nf
  rw [e] at h12
  have hpos : 0 < (2 : ℝ) ^ (12 * (rankBand L : ℝ)) := by positivity
  have hk0 : (0 : ℝ) ≤ rankBand L := Nat.cast_nonneg _
  calc (L : ℝ) ^ (-s) ≤ ((2 : ℝ) ^ (12 * (rankBand L : ℝ))) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hpos h12 (by linarith)
    _ = (2 : ℝ) ^ (-(12 * s * (rankBand L : ℝ))) := by
        rw [← Real.rpow_mul (by norm_num)]
        ring_nf
    _ ≤ (2 : ℝ) ^ (-(γ * (rankBand L : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

/-- `w^A ≤ w^B` for `w ≥ 1`, `A ≤ B`. -/
lemma cmp_rpow_le_rpow {w A B : ℝ} (hw : 1 ≤ w) (hAB : A ≤ B) : w ^ A ≤ w ^ B :=
  Real.rpow_le_rpow_of_exponent_le hw hAB

/-! ### The band variances -/

/-- The depth is at least `2`. -/
lemma cmp_two_le_cornerDepth {n : ℕ} (β : Fin n → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    2 ≤ cornerDepth β L := by
  have hκ : 0 < depthConst β := by
    unfold depthConst
    have h1 : 0 ≤ Real.log (1 + ∑ a, |β a|) :=
      Real.log_nonneg (by have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => abs_nonneg (β a)
                          linarith)
    have h2 : 0 ≤ ∑ a, |β a|⁻¹ := Finset.sum_nonneg fun a _ => inv_nonneg.mpr (abs_nonneg _)
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h4 := abs_nonneg (Real.log (1200 * (n : ℝ) ^ 2))
    positivity
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hu : 0 ≤ Real.logb 2 (L : ℝ) := Real.logb_nonneg one_lt_two hL'
  have hy : 0 < depthConst β * (1 + Real.logb 2 L) ^ 3 * (L : ℝ) ^ ((1 : ℝ) / 3) := by
    have : 0 < (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have := Nat.ceil_pos.mpr hy
  unfold cornerDepth
  omega

/-- `entErr ≤ T/2` once `domErr ≤ 1` (`D ≥ 2`). -/
lemma cmp_entErr_le {n : ℕ} (β : Fin n → ℝ) {L : ℕ} (hL : 1 ≤ L)
    (hδ : domErr (rankBand L) L (cornerDepth β L) ≤ 1) :
    entErr (rankBand L) L (cornerDepth β L) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) / 2 := by
  have hD : (2 : ℝ) ≤ cornerDepth β L := by exact_mod_cast cmp_two_le_cornerDepth β hL
  have hT : 0 < (L : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < L by omega)) _
  have he := entErr_nonneg (rankBand L) L (cornerDepth β L)
  unfold domErr at hδ
  rw [div_le_one hT] at hδ
  nlinarith

/-! ### Step 3 -/

/-- **Step 3: the band-limited Gaussian model is the lattice-white model** up to
`K (1 + log₂ L)^A 2^{-γk}`, `γ = (1-ε)/(1+ε)`, `k = rankBand L`. -/
theorem band_white_step3 (hPNT : PNTJohnstonYang) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      |(TridiagDE.gaussZDEr β L 1).re -
          ∫ x, I5Compare.thermProd (I5Compare.paperTauL β L) (2 * √(L : ℝ)) (I5Compare.randTri x)
            ∂(I5Compare.jointLaw (L := L) I5Compare.diagLaw I5Compare.bondLawW)| ≤
        K * (1 + Real.logb 2 L) ^ A * (2 : ℝ) ^ (-((1 - ε) / (1 + ε) * (rankBand L : ℝ))) := by
  obtain ⟨K₁, A₁, L₁, hR⟩ := tridiag_site_reduce I4.uniformGaussGrowth β hβ 4
  obtain ⟨K₂, A₂, L₂, hS⟩ := site_band_white hPNT β hβ hε0 hε1
  obtain ⟨L₃, hBC⟩ := band_conditions β
  obtain ⟨L₄, hδ1⟩ := sc_domErr_le_one β
  refine ⟨2 * |K₁| + |K₂|, max |A₁| |A₂|, max (max L₁ L₂) (max (max L₃ L₄) 4096),
    fun L hL => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL3 : L₃ ≤ L :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hL
  have hL4 : L₄ ≤ L :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hL
  have hL5 : 4096 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  obtain ⟨hk1, hDL, hθπ⟩ := hBC L hL3
  have hδ := hδ1 L hL4
  have hent := cmp_entErr_le β (by omega) hδ
  set k := rankBand L with hkdef
  set D := cornerDepth β L with hDdef
  set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hTdef
  have hT0 : 0 ≤ T := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hφ := fejerGrid_zero_le_half hθπ
  have hφ0 := fejerGrid_nonneg (cs_bandTheta_nonneg k L) 0
  -- the band hypotheses
  have hU : ∀ j, ∑ l, bandU k L D j l ^ 2 ≤ T := by
    intro j
    refine (sum_bandU_sq_le hPNT hk1 hDL j).trans ?_
    nlinarith
  have hB : ∀ j, ∑ l, bandB k L D j l ^ 2 ≤ T := by
    intro j
    refine (sum_bandB_sq_le hPNT hk1 hDL j).trans ?_
    nlinarith
  have hcovB : ∀ ℓ : Fin L → ℝ, I4.covQ (siteRed (bandU k L D) (bandB k L D)) ℓ ≤
      4 * T * ∑ i, ℓ i ^ 2 := by
    intro ℓ
    have h1 : I4.covQ (bandSite k L D) ℓ ≤ (1 + domErr k L D) * I4.covQ (whiteSite L) ℓ :=
      covQ_bandSite_le hPNT hk1 hDL (by linarith [Real.pi_pos]) ℓ
    have h2 := covQ_whiteSite_le (L := L) ℓ
    have h3 := cs_domErr_nonneg k L D
    have h4 : 0 ≤ T * ∑ i, ℓ i ^ 2 := mul_nonneg hT0 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have h5 : (1 + domErr k L D) * I4.covQ (whiteSite L) ℓ ≤
        (1 + domErr k L D) * (2 * T * ∑ i, ℓ i ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    show I4.covQ (bandSite k L D) ℓ ≤ _
    nlinarith
  -- the white hypotheses
  have hUW : ∀ j, ∑ l, whiteU L j l ^ 2 ≤ T := fun j => (sum_whiteU_sq j).le
  have hBW : ∀ j, ∑ l, whiteB L j l ^ 2 ≤ T := fun j => (sum_whiteB_sq_le j).trans (by linarith)
  have hcovW : ∀ ℓ : Fin L → ℝ, I4.covQ (siteRed (whiteU L) (whiteB L)) ℓ ≤
      4 * T * ∑ i, ℓ i ^ 2 := by
    intro ℓ
    have h2 := covQ_whiteSite_le (L := L) ℓ
    have h4 : 0 ≤ T * ∑ i, ℓ i ^ 2 := mul_nonneg hT0 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    show I4.covQ (whiteSite L) ℓ ≤ _
    linarith
  have hband := hR L hL1 (primeWindowDE k × Bool) (bandU k L D) (bandB k L D) (bandB_last k L D)
    hU hB hcovB
  have hwhite := hR L hL1 (Fin L ⊕ Fin L) (whiteU L) (whiteB L) (whiteB_last L) hUW hBW hcovW
  have hsite := hS L hL2
  rw [re_gaussZDEr_eq, white_thermProd_eq (by omega)]
  -- rates
  set w := 1 + Real.logb 2 L with hw
  have hw1 : 1 ≤ w := by
    have := Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ L by omega) : (1 : ℝ) ≤ L)
    linarith
  set γ := (1 - ε) / (1 + ε) with hγ
  have hγ2 : γ ≤ 2 := by
    rw [hγ, div_le_iff₀ (by linarith)]
    linarith
  set r := (2 : ℝ) ^ (-(γ * (k : ℝ))) with hr
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hη : (L : ℝ) ^ (-(1 / 6 : ℝ)) ≤ r :=
    cmp_rpow_neg_le hL5 (by norm_num) (by linarith)
  set Am := max |A₁| |A₂| with hAm
  have hwA : ∀ A : ℝ, A ≤ Am → |w ^ A| ≤ w ^ Am := fun A hA => by
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact cmp_rpow_le_rpow hw1 hA
  have hA1 := hwA A₁ ((le_abs_self _).trans (le_max_left _ _))
  have hA2 := hwA A₂ ((le_abs_self _).trans (le_max_right _ _))
  have hwAm0 : 0 ≤ w ^ Am := Real.rpow_nonneg (by linarith) _
  have hη0 : 0 ≤ (L : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have eb : ∀ x : ℝ, |K₁ * w ^ A₁ * x| ≤ |K₁| * w ^ Am * |x| := fun x => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA1 (abs_nonneg _))
      (abs_nonneg _)
  have hband' : |(∫ g, ∏ a, Matrix.trace (NormedSpace.exp ((-(EdgeBounds.paperTau (β a) L)) •
          (paperEdgeOp L + tridiag (linComb (bandU k L D) g) (linComb (bandB k L D) g))))
            ∂CorrelatedDiag.stdGauss (primeWindowDE k × Bool)) -
        ∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
          (I4.gaussPot (bandSite k L D) g) ∂CorrelatedDiag.stdGauss (primeWindowDE k × Bool)|
        ≤ |K₁| * w ^ Am * r := by
    refine hband.trans ?_
    calc K₁ * w ^ A₁ * (L : ℝ) ^ (-(1 / 6 : ℝ)) ≤ |K₁ * w ^ A₁ * (L : ℝ) ^ (-(1 / 6 : ℝ))| :=
          le_abs_self _
      _ ≤ |K₁| * w ^ Am * |(L : ℝ) ^ (-(1 / 6 : ℝ))| := eb _
      _ ≤ |K₁| * w ^ Am * r := by
          rw [abs_of_nonneg hη0]
          exact mul_le_mul_of_nonneg_left hη (mul_nonneg (abs_nonneg _) hwAm0)
  have hwhite' : |(∫ g, ∏ a, Matrix.trace (NormedSpace.exp ((-(EdgeBounds.paperTau (β a) L)) •
          (paperEdgeOp L + tridiag (linComb (whiteU L) g) (linComb (whiteB L) g))))
            ∂CorrelatedDiag.stdGauss (Fin L ⊕ Fin L)) -
        ∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
          (I4.gaussPot (whiteSite L) g) ∂CorrelatedDiag.stdGauss (Fin L ⊕ Fin L)|
        ≤ |K₁| * w ^ Am * r := by
    refine hwhite.trans ?_
    calc K₁ * w ^ A₁ * (L : ℝ) ^ (-(1 / 6 : ℝ)) ≤ |K₁ * w ^ A₁ * (L : ℝ) ^ (-(1 / 6 : ℝ))| :=
          le_abs_self _
      _ ≤ |K₁| * w ^ Am * |(L : ℝ) ^ (-(1 / 6 : ℝ))| := eb _
      _ ≤ |K₁| * w ^ Am * r := by
          rw [abs_of_nonneg hη0]
          exact mul_le_mul_of_nonneg_left hη (mul_nonneg (abs_nonneg _) hwAm0)
  have hsite' : |(∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
          (I4.gaussPot (whiteSite L) g) ∂CorrelatedDiag.stdGauss (Fin L ⊕ Fin L)) -
        ∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
          (I4.gaussPot (bandSite k L D) g) ∂CorrelatedDiag.stdGauss (primeWindowDE k × Bool)|
        ≤ |K₂| * w ^ Am * r := by
    refine hsite.trans ?_
    calc K₂ * w ^ A₂ * r ≤ |K₂ * w ^ A₂ * r| := le_abs_self _
      _ = |K₂| * |w ^ A₂| * r := by rw [abs_mul, abs_mul, abs_of_nonneg hr0]
      _ ≤ |K₂| * w ^ Am * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (abs_nonneg _)) hr0
  have hb := abs_le.mp hband'
  have hw' := abs_le.mp hwhite'
  have hs := abs_le.mp hsite'
  rw [abs_le]
  constructor <;> nlinarith [hb.1, hb.2, hw'.1, hw'.2, hs.1, hs.2]

/-! ### The named input `DEWhiteI5` -/

/-- **`TridiagDE.DEWhiteI5 β c` for every `0 < c < 1`** (steps 3–5): step 3
(`band_white_step3` at `ε = (1-c)/(1+c)`, so `(1-ε)/(1+ε) = c`) and I5′
(`I5Compare.latticeW_sub_airyMomentB`, rate `L^{-1/3} ≤ 2^{-4k} ≤ 2^{-ck}`). The growth input
`I4.UniformGaussGrowth` is discharged by `I4.uniformGaussGrowth`. -/
theorem deWhiteI5_of_JY (hPNT : PNTJohnstonYang) (hO : Literature.OlverUniformEdge)
    (hDE : Literature.DumitriuEdelmanGUE) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) : TridiagDE.DEWhiteI5 β c := by
  set ε := (1 - c) / (1 + c) with hε
  have hc' : (1 + c) ≠ 0 := by linarith
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (by linarith)]
    linarith
  have hγ : (1 - ε) / (1 + ε) = c := by
    rw [hε]
    field_simp
    ring
  obtain ⟨K₁, A₁, L₁, h1⟩ := band_white_step3 hPNT β hβ hε0 hε1
  obtain ⟨K₂, A₂, L₂, h2⟩ := I5Compare.latticeW_sub_airyMomentB hO hDE β hβ
  refine ⟨⟨|K₁| + |K₂|, max |A₁| (A₂ : ℝ), max (max L₁ L₂) 4096, fun L hL => ?_⟩⟩
  have hL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL5 : 4096 ≤ L := le_trans (le_max_right _ _) hL
  have e1 := h1 L hL1
  have e2 := h2 L hL2
  rw [hγ] at e1
  set w := 1 + Real.logb 2 L with hw
  have hw1 : 1 ≤ w := by
    have := Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ L by omega) : (1 : ℝ) ≤ L)
    linarith
  set r := (2 : ℝ) ^ (-(c * (rankBand L : ℝ))) with hr
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hη : (L : ℝ) ^ (-(1 / 3 : ℝ)) ≤ r := cmp_rpow_neg_le hL5 (by norm_num) (by linarith)
  have hη0 : 0 ≤ (L : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set Am := max |A₁| (A₂ : ℝ) with hAm
  have hwAm0 : 0 ≤ w ^ Am := Real.rpow_nonneg (by linarith) _
  have hA1 : |w ^ A₁| ≤ w ^ Am := by
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact cmp_rpow_le_rpow hw1 ((le_abs_self _).trans (le_max_left _ _))
  have hA2 : w ^ A₂ ≤ w ^ Am := by
    rw [← Real.rpow_natCast]
    exact cmp_rpow_le_rpow hw1 (le_max_right _ _)
  have hw0 : 0 ≤ w ^ A₂ := pow_nonneg (by linarith) _
  have f1 : |(TridiagDE.gaussZDEr β L 1).re -
        ∫ x, I5Compare.thermProd (I5Compare.paperTauL β L) (2 * √(L : ℝ)) (I5Compare.randTri x)
          ∂(I5Compare.jointLaw (L := L) I5Compare.diagLaw I5Compare.bondLawW)| ≤
      |K₁| * w ^ Am * r := by
    refine e1.trans ?_
    calc K₁ * w ^ A₁ * r ≤ |K₁ * w ^ A₁ * r| := le_abs_self _
      _ = |K₁| * |w ^ A₁| * r := by rw [abs_mul, abs_mul, abs_of_nonneg hr0]
      _ ≤ |K₁| * w ^ Am * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA1 (abs_nonneg _)) hr0
  have f2 : |(∫ y, I5Compare.thermProd (I5Compare.paperTauL β L) (2 * Real.sqrt L)
          (I5Compare.randTri (L := L) y)
          ∂(I5Compare.jointLaw I5Compare.diagLaw I5Compare.bondLawW)) -
        AiryExpansion.airyMomentB β (Real.logb 2 L)| ≤ |K₂| * w ^ Am * r := by
    refine e2.trans ?_
    calc K₂ * w ^ A₂ * (L : ℝ) ^ (-(1 / 3 : ℝ)) ≤ |K₂| * w ^ A₂ * (L : ℝ) ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hw0) hη0
      _ ≤ |K₂| * w ^ Am * r :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA2 (abs_nonneg _)) hη hη0
            (mul_nonneg (abs_nonneg _) hwAm0)
  have a1 := abs_le.mp f1
  have a2 := abs_le.mp f2
  rw [abs_le]
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

end

end MellinAveraging.BandWhite

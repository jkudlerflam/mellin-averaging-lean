import Mathlib
import MellinAveraging.I4.GrowthDEBound
import MellinAveraging.BondNoise.HermDomination
import MellinAveraging.TridiagDE.GaussInputs

/-!
# `DEGaussI4.second_moment` from `UniformGaussGrowth`

For a depth vector `a` the Taylor polynomial `P_d(a) = Re Σ_{j≤d} 𝔷_j(a)` of
`𝔷(v) = Π_a Tr e^{-τ_a(H₀ + v N(a))}` is bounded, by Cauchy's estimate on `|v| = 2`
(`abs_taylorPolyDE_le`), by `2 sup_{|v|≤2} |𝔷(v)|`, uniformly in the degree `d`. For complex `v`,
`|𝔷(v)| ≤ Π_a Tr e^{-τ_a(H₀ + Re(v) N)}` (`BondNoise.norm_thermalZM_le`, Schur
triangularization); the bond-to-site bound with bad bonds (`prod_trace_exp_le_bad`) and the
convexity of the real thermal product in the coupling (`thermalRe_smul_le`) give

    sup_{|v|≤2} |𝔷(v)| ≤ e^{8TC} (Y₊ + Y₋),     Y_± = 𝔷(H₀; τ/2; ±4ξ).

Hence `P_d² ≤ 8 e^{32TC} + 4Y₊⁴ + 4Y₋⁴`, and `E Y_±⁴` is `uniformGaussGrowth` with four copies of
the boundaries.

* **`deSecond_moment_general`**: for depth covariance `≤ λ L^{1/3}` (white), uniformly in
  `4D ≤ L` and in the degree, `E_g P_d(Mg)² ≤ K (1 + log₂ L)^A`.
* **`deGaussI4_second_moment`**: `DECovWhite β λ → DEGaussI4.second_moment`.
* `deCovWhiteS_of`: the shifted covariance `cov + 2δ_L 𝟙𝟙ᵀ` is white if `cov` is and
  `2δ_L · 2D ≤ c L^{1/3}`.
* **`deGaussI4_of_cov`**: `DECovWhite β λ → DECovWhiteS β λ' → TridiagDE.DEGaussI4 β`
  (fields `taylor` = `deGaussI4_taylor`, `real_bound` = `deGaussI4s_real_bound`,
  `second_moment` = `deGaussI4_second_moment`).
-/

open Matrix NormedSpace Finset MeasureTheory Filter

namespace MellinAveraging.I4

noncomputable section

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag
  MellinAveraging.TridiagDE MellinAveraging.WhiteNoiseLimit.CornerModel

/-- **Convexity in the coupling**: `𝔷(H₀; t; s x) ≤ 𝔷(H₀; t; S x) + 𝔷(H₀; t; -S x)` for `|s| ≤ S`. -/
lemma thermalRe_smul_le {N n : ℕ} {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin n → ℝ} (ht : ∀ a, 0 ≤ t a) (x : Fin N → ℝ)
    {s S : ℝ} (hs : |s| ≤ S) :
    thermalRe H₀ t (fun i => s * x i) ≤
      thermalRe H₀ t (fun i => S * x i) + thermalRe H₀ t (fun i => -S * x i) := by
  have hS0 : 0 ≤ S := (abs_nonneg s).trans hs
  have hm : ∀ m, trot H₀ t m (fun i => s * x i) ≤
      trot H₀ t m (fun i => S * x i) + trot H₀ t m (fun i => -S * x i) := by
    intro m
    rw [trot_eq_sum, trot_eq_sum, trot_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun P _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (fkW_nonneg hH ht m P)
    set c := ∑ j, fkL t m P j * x j with hc
    have e : ∀ r : ℝ, -∑ j, fkL t m P j * (r * x j) = -(r * c) := fun r => by
      rw [hc, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, e, e]
    have h1 : -(s * c) ≤ S * |c| := by
      calc -(s * c) ≤ |s * c| := neg_le_abs _
        _ = |s| * |c| := abs_mul _ _
        _ ≤ S * |c| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    have h2 : Real.exp (S * |c|) ≤ Real.exp (S * c) + Real.exp (-(S * c)) := by
      have := exp_abs_le_add (S * c)
      rwa [abs_mul, abs_of_nonneg hS0] at this
    have h3 : Real.exp (-(-S * c)) = Real.exp (S * c) := by ring_nf
    rw [h3]
    calc Real.exp (-(s * c)) ≤ Real.exp (S * |c|) := Real.exp_le_exp.mpr h1
      _ ≤ Real.exp (S * c) + Real.exp (-(S * c)) := h2
      _ = Real.exp (-(S * c)) + Real.exp (S * c) := add_comm _ _
  exact le_of_tendsto_of_tendsto' (tendsto_trot H₀ t _)
    ((tendsto_trot H₀ t _).add (tendsto_trot H₀ t _)) hm

lemma thermalZM_eq_matZ {N n : ℕ} (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : Fin n → ℝ) :
    thermalZM H₀ M t = matZ H₀ (fun _ : Unit => M) t (fun _ => 1) := by
  funext v
  simp only [thermalZM, matZ, coupledMat, noiseMat, Finset.univ_unique, Finset.sum_singleton,
    one_smul]

lemma differentiable_thermalZM {N n : ℕ} (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : Fin n → ℝ) :
    Differentiable ℂ (thermalZM H₀ M t) := by
  rw [thermalZM_eq_matZ]
  exact differentiable_matZ _ _ _ _

/-- Cauchy's estimate on the circle of radius `R`. -/
lemma norm_taylorCoeff_le_of_bound' {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R A : ℝ}
    (hR : 0 < R) (hA : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ A) (k : ℕ) :
    ‖PrimeNoise.taylorCoeff f k‖ ≤ A / R ^ k := by
  have hcl : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) := hf.diffContOnCl
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hcl
    (fun z hz => hA z (mem_sphere_zero_iff_norm.mp hz).le)
  rw [PrimeNoise.taylorCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖
      ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * A / R ^ k) := by gcongr
    _ = A / R ^ k := by field_simp

/-- **The Taylor polynomial by the disc bound**: `|P_d(a)| ≤ 2 sup_{|v|≤2} |𝔷(v)|`. -/
lemma abs_taylorPolyDE_le {n : ℕ} (β : Fin n → ℝ) (L D d : ℕ) (a : Fin (D + D) → ℝ) {A : ℝ}
    (hA : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖nearZDE β L D a z‖ ≤ A) :
    |taylorPolyDE β L D d a| ≤ 2 * A := by
  have hf : Differentiable ℂ (nearZDE β L D a) := differentiable_thermalZM _ _ _
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  unfold taylorPolyDE
  calc |(∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (nearZDE β L D a) j).re|
      ≤ ‖∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (nearZDE β L D a) j‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ j ∈ Finset.range (d + 1), ‖PrimeNoise.taylorCoeff (nearZDE β L D a) j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (d + 1), A * (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (norm_taylorCoeff_le_of_bound' hf (by norm_num) hA j).trans (le_of_eq ?_)
        rw [_root_.one_div_pow, mul_one_div]
    _ = A * ∑ j ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ A * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hA0
    _ = 2 * A := mul_comm _ _

/-- **The second moment** of the Taylor polynomials, for Gaussian site + bond noise with
covariance at most `λ` times lattice white noise, uniformly in `4D ≤ L` and in the degree. -/
theorem deSecond_moment_general {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) (lam : ℝ) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ D, 4 * D ≤ L →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (M : Fin (D + D) → Λ → ℝ),
      (∀ ℓ : Fin (D + D) → ℝ, covQ M ℓ ≤ lam * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2) →
      ∀ d : ℕ, ∫ g, taylorPolyDE β L D d (gaussPot M g) ^ 2 ∂(stdGauss Λ) ≤
        K * (1 + Real.logb 2 L) ^ A := by
  set lam' : ℝ := max lam 1 with hlam'
  have hlam'1 : 1 ≤ lam' := le_max_right _ _
  set βs : ℝ := ∑ a, β a with hβs
  have hβs0 : 0 ≤ βs := Finset.sum_nonneg fun a _ => (hβ a).le
  set β₄ : Fin ((n + n) + (n + n)) → ℝ := Fin.append (Fin.append β β) (Fin.append β β) with hβ₄def
  have hβ₂ : ∀ a, 0 < Fin.append β β a := fun a => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [Fin.append_left]; exact hβ i
    · rw [Fin.append_right]; exact hβ i
  have hβ₄ : ∀ a, 0 < β₄ a := fun a => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [hβ₄def, Fin.append_left]; exact hβ₂ i
    · rw [hβ₄def, Fin.append_right]; exact hβ₂ i
  obtain ⟨K₄, A₄, L₄, hG⟩ := uniformGaussGrowth β₄ hβ₄ (144 * lam')
  set c₁ : ℝ := (32 * βs + 1) ^ 2 * lam' / 2 with hc₁
  obtain ⟨L₃, hL₃⟩ := two_mul_exp_le_one c₁
  refine ⟨24 + 8 * |K₄|, |A₄|, max (max L₄ L₃) 4, fun L hL D hD Λ _ _ M hcov d => ?_⟩
  have hL4' : L₄ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL3 : L₃ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL4 : 4 ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  set u := Real.logb 2 L with hu
  have hu0 : 0 ≤ u := Real.logb_nonneg one_lt_two (by exact_mod_cast hLpos)
  set τ : Fin n → ℝ := fun a => EdgeBounds.paperTau (β a) L with hτ
  have hτ0 : ∀ a, 0 ≤ τ a := fun a => paperTau_nonneg' (hβ a).le (by omega)
  set T : ℝ := ∑ a, τ a with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => hτ0 a
  have hTβ : T ≤ βs := Finset.sum_le_sum fun a _ => paperTau_le_self (hβ a).le hL4
  set V : ℝ := lam' * (L : ℝ) ^ ((1 : ℝ) / 3) with hV
  have hL3pos : 0 < (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hLr _
  have hV0 : 0 ≤ V := by positivity
  have hcovV : ∀ ℓ : Fin (D + D) → ℝ, covQ M ℓ ≤ V * ∑ i, ℓ i ^ 2 := by
    intro ℓ
    refine (hcov ℓ).trans ?_
    have hs : 0 ≤ ∑ i, ℓ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL3pos.le) hs
  -- the two site fields `±4ξ`
  have hcovS : ∀ (r : ℝ), r ^ 2 = 16 → ∀ ℓ : Fin L → ℝ,
      covQ (fun j l => r * siteM L D M j l) ℓ ≤
        144 * lam' * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 := by
    intro r hr ℓ
    rw [covQ_smul_left, hr]
    have := covQ_siteM_le M hV0 hcovV ℓ
    have hs : 0 ≤ ∑ i, ℓ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    calc (16 : ℝ) * covQ (siteM L D M) ℓ ≤ 16 * (9 * V * ∑ j, ℓ j ^ 2) := by nlinarith
      _ = 144 * lam' * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 := by rw [hV]; ring
  set Mp : Fin L → Λ → ℝ := fun j l => 4 * siteM L D M j l with hMp
  set Mm : Fin L → Λ → ℝ := fun j l => (-4) * siteM L D M j l with hMm
  set th : Fin n → ℝ := fun a => τ a / 2 with hth
  set t₄ : Fin ((n + n) + (n + n)) → ℝ := Fin.append (Fin.append th th) (Fin.append th th)
    with ht₄
  have ht₄0 : ∀ a, 0 ≤ t₄ a := fun a => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
    · simp only [ht₄, Fin.append_left, Fin.append_right]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
      · simp only [Fin.append_left, Fin.append_right, hth]; have := hτ0 k; positivity
  have ht₄range : ∀ a, EdgeBounds.paperTau (β₄ a) L / 2 ≤ t₄ a ∧
      t₄ a ≤ 2 * EdgeBounds.paperTau (β₄ a) L := fun a => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
    · simp only [ht₄, hβ₄def, Fin.append_left, Fin.append_right]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
      · simp only [Fin.append_left, Fin.append_right, hth, hτ]
        have := hτ0 k; simp only [hτ] at this; constructor <;> linarith
  have hGp := hG L hL4' Λ Mp (hcovS 4 (by norm_num)) t₄ ht₄range
  have hGm := hG L hL4' Λ Mm (hcovS (-4) (by norm_num)) t₄ ht₄range
  have hY4 : ∀ x : Fin L → ℝ, thermalRe (paperEdgeOp L) t₄ x =
      (thermalRe (paperEdgeOp L) th x ^ 2) ^ 2 := fun x => by
    rw [ht₄, thermalRe_append_self, thermalRe_append_self]
  -- the bound in each draw
  set c₂ : ℝ := 32 * T + 1 with hc₂
  set σL : ℝ := edgeScale L with hσL
  set Sf : (Λ → ℝ) → ℝ := fun g => ∑ j ∈ range (L + 1), Real.exp (-(σL / 8)) *
      (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
        Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j)) with hSf
  have hPle : ∀ g, taylorPolyDE β L D d (gaussPot M g) ^ 2 ≤
      8 * (1 + Sf g) + 4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mp g) +
        4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mm g) := by
    intro g
    set a := gaussPot M g with ha
    set U : Fin L → ℝ := fun j => depthSiteN L D a j with hU
    set B : ℕ → ℝ := depthBondN L D a with hB
    have hN : nearNoiseDE L D a = tridiag U B := rfl
    set C := badMax L B with hC
    set ξ2 : Fin L → ℝ := fun i => 2 * siteRed U B i with hξ2
    have hpm : (fun i => 2 * ξ2 i) = gaussPot Mp g ∧ (fun i => -2 * ξ2 i) = gaussPot Mm g := by
      constructor <;>
      · funext i
        simp only [hξ2]
        rw [← gaussPot_siteM L D M g i]
        simp only [gaussPot, hMp, hMm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    set Yp := thermalRe (paperEdgeOp L) th (gaussPot Mp g) with hYp
    set Ym := thermalRe (paperEdgeOp L) th (gaussPot Mm g) with hYm
    have hYp0 : 0 ≤ Yp := thermalRe_nonneg (paperEdgeOp_offdiag L hLpos)
      (fun a => by simp only [hth]; have := hτ0 a; positivity) _
    have hYm0 : 0 ≤ Ym := thermalRe_nonneg (paperEdgeOp_offdiag L hLpos)
      (fun a => by simp only [hth]; have := hτ0 a; positivity) _
    -- the disc bound
    have hdisc : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖nearZDE β L D a z‖ ≤ Real.exp (8 * T * C) * (Yp + Ym) := by
      intro z hz
      have hre : |z.re| ≤ 2 := (Complex.abs_re_le_norm z).trans hz
      have h1 := BondNoise.norm_thermalZM_le (paperEdgeOp L) (nearNoiseDE L D a)
        (paperEdgeOp_isHermitian L) (isHermitian_tridiag' U B) τ z
      have h2 := prod_trace_exp_le_bad U B hre (badMax_nonneg L B)
        (fun j hj => badPart_le_badMax L B hj) τ hτ0
      have h3 := thermalRe_smul_le (paperEdgeOp_offdiag L hLpos) (t := th)
        (fun a => by simp only [hth]; have := hτ0 a; positivity) ξ2 hre
      have e : (fun i => 2 * z.re * siteRed U B i) = fun i => z.re * ξ2 i := by
        funext i; simp only [hξ2]; ring
      rw [← hT] at h2
      unfold nearZDE
      calc ‖thermalZM (paperEdgeOp L) (nearNoiseDE L D a) τ z‖
          ≤ ∏ b, trace (exp ((-(τ b)) • (paperEdgeOp L + z.re • nearNoiseDE L D a))) := h1
        _ = ∏ b, trace (exp ((-(τ b)) • (paperEdgeOp L + z.re • tridiag U B))) := rfl
        _ ≤ Real.exp (8 * T * C) * thermalRe (paperEdgeOp L) (fun b => τ b / 2)
              (fun i => 2 * z.re * siteRed U B i) := h2
        _ = Real.exp (8 * T * C) * thermalRe (paperEdgeOp L) th (fun i => z.re * ξ2 i) := by
            rw [e]
        _ ≤ Real.exp (8 * T * C) * (thermalRe (paperEdgeOp L) th (fun i => 2 * ξ2 i) +
              thermalRe (paperEdgeOp L) th (fun i => -2 * ξ2 i)) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = Real.exp (8 * T * C) * (Yp + Ym) := by rw [hpm.1, hpm.2]
    have hP := abs_taylorPolyDE_le β L D d a hdisc
    have hP2 : taylorPolyDE β L D d a ^ 2 ≤ (2 * (Real.exp (8 * T * C) * (Yp + Ym))) ^ 2 := by
      have h0 : 0 ≤ 2 * (Real.exp (8 * T * C) * (Yp + Ym)) := by positivity
      calc taylorPolyDE β L D d a ^ 2 = |taylorPolyDE β L D d a| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hP 2
    set E := Real.exp (8 * T * C) with hE
    have hE2 : E ^ 2 = Real.exp (16 * T * C) := by
      rw [hE, sq, ← Real.exp_add]; ring_nf
    have hE4 : E ^ 4 = Real.exp (32 * T * C) := by
      rw [hE, ← Real.exp_nat_mul]; ring_nf
    -- `(2E(Y₊+Y₋))² ≤ 8E⁴ + 4Y₊⁴ + 4Y₋⁴`
    have halg : (2 * (E * (Yp + Ym))) ^ 2 ≤ 8 * E ^ 4 + 4 * (Yp ^ 2) ^ 2 + 4 * (Ym ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (E ^ 2 - Yp ^ 2), sq_nonneg (E ^ 2 - Ym ^ 2), sq_nonneg (Yp - Ym),
        sq_nonneg E, mul_nonneg hYp0 hYm0]
    have hexp : Real.exp (32 * T * C) ≤ 1 + Sf g := by
      have h2 := exp_badMax_le L B (κ := 32 * T) (by positivity)
      refine h2.trans ?_
      simp only [hSf]
      gcongr with j hj
      have h3 := exp_badPart_sub_one_le (L := L) (B := B) (j := j) (κ := 32 * T) (by positivity)
        (fun hB0 => paperBond_ge_of_depthBondN_ne_zero hD hB0)
      rw [show -((32 * T + 1) * B j) = (-c₂) * B j by rw [hc₂]; ring] at h3
      exact h3
    rw [hY4, hY4]
    rw [← hYp, ← hYm]
    calc taylorPolyDE β L D d a ^ 2 ≤ (2 * (E * (Yp + Ym))) ^ 2 := hP2
      _ ≤ 8 * E ^ 4 + 4 * (Yp ^ 2) ^ 2 + 4 * (Ym ^ 2) ^ 2 := halg
      _ ≤ 8 * (1 + Sf g) + 4 * (Yp ^ 2) ^ 2 + 4 * (Ym ^ 2) ^ 2 := by rw [hE4]; linarith
  -- integrability and the means
  have hbond := fun (j : ℕ) (c : ℝ) => integral_exp_bond_le M hV0 hcovV (L := L) j c
  have hSint : ∀ j, Integrable (fun g => Real.exp (-(σL / 8)) *
      (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
        Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j))) (stdGauss Λ) := fun j =>
    ((hbond j c₂).1.add (hbond j (-c₂)).1).const_mul _
  have hSfint : Integrable Sf (stdGauss Λ) := integrable_finset_sum _ fun j _ => hSint j
  have hYint : ∀ M' : Fin L → Λ → ℝ,
      Integrable (fun g => thermalRe (paperEdgeOp L) t₄ (gaussPot M' g)) (stdGauss Λ) := by
    intro M'
    have := integrable_thermalRe_gauss (paperEdgeOp_offdiag L hLpos) ht₄0 M' 1
    simpa using this
  have hSmean : ∫ g, Sf g ∂(stdGauss Λ) ≤ 2 := by
    simp only [hSf]
    rw [integral_finset_sum _ fun j _ => hSint j]
    have hterm : ∀ j ∈ range (L + 1), ∫ g, Real.exp (-(σL / 8)) *
        (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
          Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j)) ∂(stdGauss Λ) ≤
        2 * Real.exp (-(σL / 8) + c₁ * (L : ℝ) ^ ((1 : ℝ) / 3)) := by
      intro j _
      rw [integral_const_mul, integral_add (hbond j c₂).1 (hbond j (-c₂)).1]
      have h1 := (hbond j c₂).2
      have h2 := (hbond j (-c₂)).2
      have hc2 : c₂ ^ 2 * V / 2 ≤ c₁ * (L : ℝ) ^ ((1 : ℝ) / 3) := by
        have hc2le : c₂ ^ 2 ≤ (32 * βs + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        rw [hc₁, hV]
        have := mul_le_mul_of_nonneg_right hc2le (mul_nonneg (by linarith : (0:ℝ) ≤ lam')
          hL3pos.le)
        nlinarith
      have h3 : Real.exp (c₂ ^ 2 * V / 2) ≤ Real.exp (c₁ * (L : ℝ) ^ ((1 : ℝ) / 3)) :=
        Real.exp_le_exp.mpr hc2
      rw [neg_sq] at h2
      calc Real.exp (-(σL / 8)) * (∫ g, Real.exp (c₂ * depthBondN L D (gaussPot M g) j)
            ∂(stdGauss Λ) + ∫ g, Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j) ∂(stdGauss Λ))
          ≤ Real.exp (-(σL / 8)) * (Real.exp (c₁ * (L : ℝ) ^ ((1 : ℝ) / 3)) +
              Real.exp (c₁ * (L : ℝ) ^ ((1 : ℝ) / 3))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 2 * Real.exp (-(σL / 8) + c₁ * (L : ℝ) ^ ((1 : ℝ) / 3)) := by
            rw [Real.exp_add]; ring
    calc ∑ j ∈ range (L + 1), ∫ g, Real.exp (-(σL / 8)) *
          (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
            Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j)) ∂(stdGauss Λ)
        ≤ ∑ j ∈ range (L + 1), 2 * Real.exp (-(σL / 8) + c₁ * (L : ℝ) ^ ((1 : ℝ) / 3)) :=
          Finset.sum_le_sum hterm
      _ = ((L : ℝ) + 1) * (2 * Real.exp (-(σL / 8) + c₁ * (L : ℝ) ^ ((1 : ℝ) / 3))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * (2 * (L : ℝ) * Real.exp (-(σL / 8) + c₁ * (L : ℝ) ^ ((1 : ℝ) / 3))) := by
          have := Real.exp_pos (-(σL / 8) + c₁ * (L : ℝ) ^ ((1 : ℝ) / 3))
          have : (1 : ℝ) ≤ L := by exact_mod_cast hLpos
          nlinarith
      _ ≤ 2 * 1 := by
          have := hL₃ L hL3
          rw [← hσL] at this
          linarith
      _ = 2 := by ring
  have hRint : Integrable (fun g => 8 * (1 + Sf g) +
      4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mp g) +
        4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mm g)) (stdGauss Λ) :=
    ((((integrable_const (1 : ℝ)).add hSfint).const_mul 8).add ((hYint Mp).const_mul 4)).add
      ((hYint Mm).const_mul 4)
  have hupow : 1 ≤ (1 + u) ^ |A₄| := Real.one_le_rpow (by linarith) (abs_nonneg _)
  have hA : (1 + u) ^ A₄ ≤ (1 + u) ^ |A₄| :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self _)
  have hupos : 0 < (1 + u) ^ A₄ := Real.rpow_pos_of_pos (by linarith) _
  have hKA : K₄ * (1 + u) ^ A₄ ≤ |K₄| * (1 + u) ^ |A₄| :=
    (mul_le_mul_of_nonneg_right (le_abs_self K₄) hupos.le).trans
      (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
  rw [← hu] at hGp hGm
  have e1 : ∫ g, (8 * (1 + Sf g) + 4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mp g) +
      4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mm g)) ∂(stdGauss Λ) =
      8 * (1 + ∫ g, Sf g ∂(stdGauss Λ)) +
        4 * ∫ g, thermalRe (paperEdgeOp L) t₄ (gaussPot Mp g) ∂(stdGauss Λ) +
        4 * ∫ g, thermalRe (paperEdgeOp L) t₄ (gaussPot Mm g) ∂(stdGauss Λ) := by
    have i1 : Integrable (fun g => 8 * (1 + Sf g)) (stdGauss Λ) :=
      ((integrable_const (1 : ℝ)).add hSfint).const_mul 8
    have i2 : Integrable (fun g => 4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mp g)) (stdGauss Λ) :=
      (hYint Mp).const_mul 4
    have i3 : Integrable (fun g => 4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mm g)) (stdGauss Λ) :=
      (hYint Mm).const_mul 4
    have f1 : ∫ g, (8 * (1 + Sf g) + 4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mp g) +
        4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mm g)) ∂(stdGauss Λ) =
        ∫ g, (8 * (1 + Sf g) + 4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mp g)) ∂(stdGauss Λ) +
        ∫ g, 4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mm g) ∂(stdGauss Λ) :=
      integral_add (i1.add i2) i3
    have f2 : ∫ g, (8 * (1 + Sf g) + 4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mp g))
        ∂(stdGauss Λ) = ∫ g, 8 * (1 + Sf g) ∂(stdGauss Λ) +
        ∫ g, 4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mp g) ∂(stdGauss Λ) :=
      integral_add i1 i2
    have f3 : ∫ g, (1 + Sf g) ∂(stdGauss Λ) = (∫ _g, (1 : ℝ) ∂(stdGauss Λ)) +
        ∫ g, Sf g ∂(stdGauss Λ) := integral_add (integrable_const (1 : ℝ)) hSfint
    rw [f1, f2, integral_const_mul, integral_const_mul, integral_const_mul, f3, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  calc ∫ g, taylorPolyDE β L D d (gaussPot M g) ^ 2 ∂(stdGauss Λ)
      ≤ ∫ g, (8 * (1 + Sf g) + 4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mp g) +
          4 * thermalRe (paperEdgeOp L) t₄ (gaussPot Mm g)) ∂(stdGauss Λ) :=
        integral_mono_of_nonneg (ae_of_all _ fun g => sq_nonneg _) hRint (ae_of_all _ hPle)
    _ = 8 * (1 + ∫ g, Sf g ∂(stdGauss Λ)) +
          4 * ∫ g, thermalRe (paperEdgeOp L) t₄ (gaussPot Mp g) ∂(stdGauss Λ) +
          4 * ∫ g, thermalRe (paperEdgeOp L) t₄ (gaussPot Mm g) ∂(stdGauss Λ) := e1
    _ ≤ 8 * (1 + 2) + 4 * (K₄ * (1 + u) ^ A₄) + 4 * (K₄ * (1 + u) ^ A₄) := by
        linarith
    _ ≤ (24 + 8 * |K₄|) * (1 + u) ^ |A₄| := by nlinarith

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

/-- **The named input `TridiagDE.DEGaussI4 β`** from the white covariance bounds of the
band-limited and the shifted depth fields. -/
theorem deGaussI4_of_cov {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {lam lamS : ℝ}
    (hcov : DECovWhite β lam) (hcovS : DECovWhiteS β lamS) : TridiagDE.DEGaussI4 β :=
  ⟨deGaussI4_taylor β (fun a => (hβ a).le), deGaussI4s_real_bound β hβ hcovS,
    deGaussI4_second_moment β hβ hcov⟩

end

end MellinAveraging.I4

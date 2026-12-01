import Mathlib
import MellinAveraging.I4.GrowthDE

/-!
# `DEGaussI4.real_bound` from `UniformGaussGrowth` (PROOF.md §F3)

* **`deReal_bound_general`**: for any Gaussian depth vector `a = M g` (`M : Fin (D+D) → Λ → ℝ`)
  whose covariance is at most `λ` times lattice white noise (`covQ M ℓ ≤ λ L^{1/3} |ℓ|²`), uniformly
  in `4D ≤ L`: `E_g Π_a Tr e^{-τ_a(H₀ + 2 N(a))} ≤ K (1 + log₂ L)^A`.

  Proof: pointwise `Π_a Tr e^{-τ_a(H₀+2N)} ≤ e^{8TC} Y ≤ ½(e^{16TC} + Y²)` with
  `Y = 𝔷(H₀; τ/2; 4ξ)` (`prod_trace_exp_le_bad`) and `C = badMax` the largest bad-bond excess;
  `e^{16TC} ≤ 1 + Σ_j e^{-σ_L/8}(e^{(16T+1)B_j} + e^{-(16T+1)B_j})`, whose mean is `≤ 3` for large
  `L` (`two_mul_exp_le_one`); `E Y² ≤ K' u^{A'}` is `uniformGaussGrowth` with the boundaries
  doubled and the site-reduced covariance `≤ 144 λ L^{1/3}` (`covQ_siteM_le`).
* `DECovWhite β λ`, `DECovWhiteS β λ`: the depth covariance of the band-limited model (`refMDE`)
  resp. of the shifted model (`refMDEs`, `PositivityDE`) is at most `λ` times lattice white noise.
* **`deGaussI4_real_bound`**: `DECovWhite β λ → DEGaussI4.real_bound` (for `gaussZDEr`).
* **`deGaussI4s_real_bound`**: `DECovWhiteS β λ →` the same bound for `gaussZDErs`.
-/

open Matrix NormedSpace Finset MeasureTheory Filter

namespace MellinAveraging.I4

noncomputable section

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag
  MellinAveraging.TridiagDE MellinAveraging.WhiteNoiseLimit.CornerModel

lemma thermalRe_append_self {N n : ℕ} (H₀ : Matrix (Fin N) (Fin N) ℝ) (t : Fin n → ℝ)
    (x : Fin N → ℝ) : thermalRe H₀ (Fin.append t t) x = thermalRe H₀ t x ^ 2 := by
  unfold thermalRe
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, sq]

/-- The largest bad-bond excess over the bonds `j ≤ L`. -/
def badMax (L : ℕ) (B : ℕ → ℝ) : ℝ :=
  (range (L + 1)).sup' Finset.nonempty_range_add_one (fun j => badPart L B j)

lemma badPart_le_badMax (L : ℕ) (B : ℕ → ℝ) {j : ℕ} (hj : j < L) : badPart L B j ≤ badMax L B :=
  Finset.le_sup' (fun j => badPart L B j) (Finset.mem_range.mpr (by omega))

lemma badMax_nonneg (L : ℕ) (B : ℕ → ℝ) : 0 ≤ badMax L B :=
  (badPart_nonneg L B 0).trans
    (Finset.le_sup' (fun j => badPart L B j) (Finset.mem_range.mpr (by omega)))

lemma exp_badMax_le (L : ℕ) (B : ℕ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.exp (κ * badMax L B) ≤ 1 + ∑ j ∈ range (L + 1), (Real.exp (κ * badPart L B j) - 1) := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun j => badPart L B j)
  unfold badMax
  rw [hmax]
  have h := Finset.single_le_sum (f := fun j => Real.exp (κ * badPart L B j) - 1)
    (fun i _ => by
      have := mul_nonneg hκ (badPart_nonneg L B i)
      linarith [Real.add_one_le_exp (κ * badPart L B i)]) hj
  linarith

/-- Gaussian exponential moments of one bond variable. -/
lemma integral_exp_bond_le {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {L D : ℕ}
    (M : Fin (D + D) → Λ → ℝ) {V : ℝ} (hV0 : 0 ≤ V)
    (hcov : ∀ ℓ : Fin (D + D) → ℝ, covQ M ℓ ≤ V * ∑ i, ℓ i ^ 2) (j : ℕ) (c : ℝ) :
    Integrable (fun g => Real.exp (c * depthBondN L D (gaussPot M g) j)) (stdGauss Λ) ∧
      ∫ g, Real.exp (c * depthBondN L D (gaussPot M g) j) ∂(stdGauss Λ) ≤
        Real.exp (c ^ 2 * V / 2) := by
  have e : (fun g => Real.exp (c * depthBondN L D (gaussPot M g) j)) = fun g =>
      Real.exp (c * ∑ l, (∑ i, depthBondN L D (Pi.single i 1) j * M i l) * g l) :=
    funext fun g => by rw [depthBondN_gaussPot]
  rw [e]
  refine ⟨integrable_exp_lin _ _, ?_⟩
  rw [integral_exp_lin]
  refine Real.exp_le_exp.mpr ?_
  rw [← Finset.sum_div]
  have := bond_variance_le (L := L) M hV0 hcov j
  have hc2 := sq_nonneg c
  have := mul_le_mul_of_nonneg_left this hc2
  linarith

lemma covQ_smul_left {N : ℕ} {Λ : Type*} [Fintype Λ] (s : ℝ) (M : Fin N → Λ → ℝ)
    (ℓ : Fin N → ℝ) : covQ (fun j l => s * M j l) ℓ = s ^ 2 * covQ M ℓ := by
  rw [covQ_eq_sumsq, covQ_eq_sumsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_pow, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma paperTau_le_self {b : ℝ} (hb : 0 ≤ b) {L : ℕ} (hL : 4 ≤ L) :
    EdgeBounds.paperTau b L ≤ b := by
  unfold EdgeBounds.paperTau
  have hu : 2 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : ((4 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    norm_num at this ⊢; linarith
  have h1 : 2 / Real.logb 2 L ≤ 1 := by rw [div_le_one (by linarith)]; exact hu
  have h0 : 0 ≤ 2 / Real.logb 2 L := by positivity
  have := Real.rpow_le_one h0 h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
  nlinarith

/-- **The real-coupling bound for Gaussian site + bond noise** with covariance at most `λ` times
lattice white noise, uniformly in the depth `4D ≤ L`. -/
theorem deReal_bound_general {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) (lam : ℝ) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ D, 4 * D ≤ L →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (M : Fin (D + D) → Λ → ℝ),
      (∀ ℓ : Fin (D + D) → ℝ, covQ M ℓ ≤ lam * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2) →
      ∫ g, ∏ a, trace (exp ((-(EdgeBounds.paperTau (β a) L)) •
          (paperEdgeOp L + (2 : ℝ) • nearNoiseDE L D (gaussPot M g)))) ∂(stdGauss Λ) ≤
        K * (1 + Real.logb 2 L) ^ A := by
  set lam' : ℝ := max lam 1 with hlam'
  have hlam'1 : 1 ≤ lam' := le_max_right _ _
  set βs : ℝ := ∑ a, β a with hβs
  have hβs0 : 0 ≤ βs := Finset.sum_nonneg fun a _ => (hβ a).le
  have hβ₂ : ∀ a, 0 < Fin.append β β a := fun a => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [Fin.append_left]; exact hβ i
    · rw [Fin.append_right]; exact hβ i
  obtain ⟨K₂, A₂, L₂, hG⟩ := uniformGaussGrowth (Fin.append β β) hβ₂ (144 * lam')
  set c₁ : ℝ := (16 * βs + 1) ^ 2 * lam' / 2 with hc₁
  obtain ⟨L₃, hL₃⟩ := two_mul_exp_le_one c₁
  refine ⟨2 + |K₂|, |A₂|, max (max L₂ L₃) 4, fun L hL D hD Λ _ _ M hcov => ?_⟩
  have hL2 : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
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
  -- the site-reduced field
  set M4 : Fin L → Λ → ℝ := fun j l => 4 * siteM L D M j l with hM4
  have hcov4 : ∀ ℓ : Fin L → ℝ, covQ M4 ℓ ≤ 144 * lam' * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 := by
    intro ℓ
    rw [hM4, covQ_smul_left]
    have := covQ_siteM_le M hV0 hcovV ℓ
    have hs : 0 ≤ ∑ i, ℓ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    calc (4 : ℝ) ^ 2 * covQ (siteM L D M) ℓ ≤ 16 * (9 * V * ∑ j, ℓ j ^ 2) := by nlinarith
      _ = 144 * lam' * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 := by rw [hV]; ring
  set t' : Fin (n + n) → ℝ := Fin.append (fun a => τ a / 2) (fun a => τ a / 2) with ht'
  have ht'0 : ∀ a, 0 ≤ t' a := fun a => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [ht', Fin.append_left]; have := hτ0 i; positivity
    · rw [ht', Fin.append_right]; have := hτ0 i; positivity
  have hGL := hG L hL2 Λ M4 hcov4 t' (fun a => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [ht', Fin.append_left, Fin.append_left]; have := hτ0 i; constructor <;> linarith
    · rw [ht', Fin.append_right, Fin.append_right]; have := hτ0 i; constructor <;> linarith)
  -- the bound in each draw
  set c₂ : ℝ := 16 * T + 1 with hc₂
  set σL : ℝ := edgeScale L with hσL
  set R : (Λ → ℝ) → ℝ := fun g => (1 / 2) * (1 + ∑ j ∈ range (L + 1),
      Real.exp (-(σL / 8)) * (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
        Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j)) +
      thermalRe (paperEdgeOp L) t' (gaussPot M4 g)) with hR
  have hFle : ∀ g, ∏ a, trace (exp ((-(EdgeBounds.paperTau (β a) L)) •
      (paperEdgeOp L + (2 : ℝ) • nearNoiseDE L D (gaussPot M g)))) ≤ R g := by
    intro g
    set a := gaussPot M g with ha
    set U : Fin L → ℝ := fun j => depthSiteN L D a j with hU
    set B : ℕ → ℝ := depthBondN L D a with hB
    have hN : nearNoiseDE L D a = tridiag U B := rfl
    have h1 := prod_trace_exp_le_bad U B (σ := 2) (by norm_num) (badMax_nonneg L B)
      (fun j hj => badPart_le_badMax L B hj) τ hτ0
    rw [← hT] at h1
    have hY : (fun i => 2 * 2 * siteRed U B i) = gaussPot M4 g := by
      funext i
      rw [← gaussPot_siteM L D M g i]
      simp only [gaussPot, hM4]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hY] at h1
    set Y := thermalRe (paperEdgeOp L) (fun a => τ a / 2) (gaussPot M4 g) with hYdef
    have hY2 : thermalRe (paperEdgeOp L) t' (gaussPot M4 g) = Y ^ 2 := by
      rw [ht', thermalRe_append_self]
    -- `e^{8TC} Y ≤ ½(e^{16TC} + Y²)`
    set C := badMax L B
    have hsq : Real.exp (8 * T * C) * Y ≤ (1 / 2) * (Real.exp (16 * T * C) + Y ^ 2) := by
      have e : Real.exp (16 * T * C) = Real.exp (8 * T * C) ^ 2 := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [e]; nlinarith [sq_nonneg (Real.exp (8 * T * C) - Y)]
    -- `e^{16TC} ≤ 1 + Σ_j e^{-σ/8}(…)`
    have hexp : Real.exp (16 * T * C) ≤ 1 + ∑ j ∈ range (L + 1), Real.exp (-(σL / 8)) *
        (Real.exp (c₂ * B j) + Real.exp ((-c₂) * B j)) := by
      have h2 := exp_badMax_le L B (κ := 16 * T) (by positivity)
      refine h2.trans ?_
      gcongr with j hj
      have h3 := exp_badPart_sub_one_le (L := L) (B := B) (j := j) (κ := 16 * T) (by positivity)
        (fun hB0 => paperBond_ge_of_depthBondN_ne_zero hD hB0)
      rw [show -((16 * T + 1) * B j) = (-c₂) * B j by rw [hc₂]; ring] at h3
      exact h3
    calc ∏ a, trace (exp ((-(EdgeBounds.paperTau (β a) L)) •
          (paperEdgeOp L + (2 : ℝ) • nearNoiseDE L D (gaussPot M g))))
        ≤ Real.exp (8 * T * C) * Y := h1
      _ ≤ (1 / 2) * (Real.exp (16 * T * C) + Y ^ 2) := hsq
      _ ≤ R g := by
          rw [hR]; simp only
          rw [hY2]
          have : Real.exp (16 * T * C) ≤ 1 + ∑ j ∈ range (L + 1), Real.exp (-(σL / 8)) *
              (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
                Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j)) := hexp
          linarith
  have hF0 : ∀ g, 0 ≤ ∏ a, trace (exp ((-(EdgeBounds.paperTau (β a) L)) •
      (paperEdgeOp L + (2 : ℝ) • nearNoiseDE L D (gaussPot M g)))) := fun g =>
    Finset.prod_nonneg fun a _ => trace_exp_nonneg
      (((paperEdgeOp_isHermitian L).add ((isHermitian_tridiag' _ _).smul
        (IsSelfAdjoint.all 2))).smul (IsSelfAdjoint.all _))
  -- integrability
  have hbond := fun (j : ℕ) (c : ℝ) => integral_exp_bond_le M hV0 hcovV (L := L) j c
  have hYint : Integrable (fun g => thermalRe (paperEdgeOp L) t' (gaussPot M4 g)) (stdGauss Λ) := by
    have := integrable_thermalRe_gauss (paperEdgeOp_offdiag L hLpos) ht'0 M4 1
    simpa using this
  have hSint : ∀ j, Integrable (fun g => Real.exp (-(σL / 8)) *
      (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
        Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j))) (stdGauss Λ) := fun j =>
    ((hbond j c₂).1.add (hbond j (-c₂)).1).const_mul _
  have hSsum : Integrable (fun g => ∑ j ∈ range (L + 1), Real.exp (-(σL / 8)) *
      (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
        Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j))) (stdGauss Λ) :=
    integrable_finset_sum _ fun j _ => hSint j
  have hRint : Integrable R (stdGauss Λ) :=
    (((integrable_const (1 : ℝ)).add hSsum).add hYint).const_mul _
  -- the mean of the rare-bond term
  have hSmean : ∫ g, ∑ j ∈ range (L + 1), Real.exp (-(σL / 8)) *
      (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
        Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j)) ∂(stdGauss Λ) ≤ 2 := by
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
        have hc2le : c₂ ^ 2 ≤ (16 * βs + 1) ^ 2 :=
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
  -- integrate
  have hupow : 1 ≤ (1 + u) ^ |A₂| := Real.one_le_rpow (by linarith) (abs_nonneg _)
  have hA : (1 + u) ^ A₂ ≤ (1 + u) ^ |A₂| :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self _)
  have hupos : 0 < (1 + u) ^ A₂ := Real.rpow_pos_of_pos (by linarith) _
  calc ∫ g, ∏ a, trace (exp ((-(EdgeBounds.paperTau (β a) L)) •
          (paperEdgeOp L + (2 : ℝ) • nearNoiseDE L D (gaussPot M g)))) ∂(stdGauss Λ)
      ≤ ∫ g, R g ∂(stdGauss Λ) :=
        integral_mono_of_nonneg (ae_of_all _ hF0) hRint (ae_of_all _ hFle)
    _ = (1 / 2) * (1 + ∫ g, ∑ j ∈ range (L + 1), Real.exp (-(σL / 8)) *
          (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
            Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j)) ∂(stdGauss Λ) +
          ∫ g, thermalRe (paperEdgeOp L) t' (gaussPot M4 g) ∂(stdGauss Λ)) := by
        have h1S : Integrable (fun g => 1 + ∑ j ∈ range (L + 1), Real.exp (-(σL / 8)) *
            (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
              Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j))) (stdGauss Λ) :=
          (integrable_const (1 : ℝ)).add hSsum
        have e1 : ∫ g, (1 + ∑ j ∈ range (L + 1), Real.exp (-(σL / 8)) *
            (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
              Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j)) +
            thermalRe (paperEdgeOp L) t' (gaussPot M4 g)) ∂(stdGauss Λ) =
            (∫ g, (1 + ∑ j ∈ range (L + 1), Real.exp (-(σL / 8)) *
              (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
                Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j))) ∂(stdGauss Λ)) +
            ∫ g, thermalRe (paperEdgeOp L) t' (gaussPot M4 g) ∂(stdGauss Λ) :=
          integral_add h1S hYint
        have e2 : ∫ g, (1 + ∑ j ∈ range (L + 1), Real.exp (-(σL / 8)) *
            (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
              Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j))) ∂(stdGauss Λ) =
            (∫ _g, (1 : ℝ) ∂(stdGauss Λ)) + ∫ g, ∑ j ∈ range (L + 1), Real.exp (-(σL / 8)) *
              (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
                Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j)) ∂(stdGauss Λ) :=
          integral_add (integrable_const (1 : ℝ)) hSsum
        have e3 : ∫ g, R g ∂(stdGauss Λ) = (1 / 2) * ∫ g, (1 + ∑ j ∈ range (L + 1),
            Real.exp (-(σL / 8)) * (Real.exp (c₂ * depthBondN L D (gaussPot M g) j) +
              Real.exp ((-c₂) * depthBondN L D (gaussPot M g) j)) +
            thermalRe (paperEdgeOp L) t' (gaussPot M4 g)) ∂(stdGauss Λ) :=
          integral_const_mul _ _
        rw [e3, e1, e2, integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ (1 / 2) * (1 + 2 + K₂ * (1 + u) ^ A₂) := by
        have := hGL
        rw [← hu] at this
        linarith
    _ ≤ (2 + |K₂|) * (1 + u) ^ |A₂| := by
        have h1 : K₂ * (1 + u) ^ A₂ ≤ |K₂| * (1 + u) ^ |A₂| :=
          (mul_le_mul_of_nonneg_right (le_abs_self K₂) hupos.le).trans
            (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
        have h2 : 0 ≤ |K₂| * (1 + u) ^ |A₂| := by positivity
        nlinarith

/-! ### The band-limited and the shifted models -/

/-- The real part of a slot model at the coupling `2` is the real thermal product average. -/
lemma re_gaussMatZ_slot_two {n : ℕ} (β : Fin n → ℝ) (L D : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (M : Fin (D + D) → Λ → ℝ) :
    (gaussMatZ (paperEdgeOp L) (slotB (dirDE L D) M)
        (fun b => EdgeBounds.paperTau (β b) L) 2).re =
      ∫ g, ∏ a, trace (exp ((-(EdgeBounds.paperTau (β a) L)) •
          (paperEdgeOp L + (2 : ℝ) • nearNoiseDE L D (gaussPot M g)))) ∂(stdGauss Λ) := by
  have h := gaussMatZ_ofReal (paperEdgeOp L) (slotB (dirDE L D) M)
    (fun b => EdgeBounds.paperTau (β b) L) 2
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [h2] at h
  rw [h, Complex.ofReal_re]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only
  rw [noiseMat_slotB, ← nearNoiseDE_eq_sum]
  rfl

/-- The depth covariance of the band-limited model is at most `λ` times lattice white noise. -/
def DECovWhite {n : ℕ} (β : Fin n → ℝ) (lam : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ ℓ : Fin (cornerDepth β L + cornerDepth β L) → ℝ,
    covQ (refMDE (rankBand L) L (cornerDepth β L)) ℓ ≤
      lam * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2

/-- The same for the shifted model `refMDEs` (`PositivityDE`). -/
def DECovWhiteS {n : ℕ} (β : Fin n → ℝ) (lam : ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ ℓ : Fin (cornerDepth β L + cornerDepth β L) → ℝ,
    covQ (refMDEs (rankBand L) L (cornerDepth β L)) ℓ ≤
      lam * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2

/-- **`DEGaussI4.real_bound`** from the white covariance bound of the depth field. -/
theorem deGaussI4_real_bound {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {lam : ℝ}
    (hcov : DECovWhite β lam) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      (gaussZDEr β L 2).re ≤ K * (1 + Real.logb 2 L) ^ A := by
  obtain ⟨K, A, L₁, hgen⟩ := deReal_bound_general β hβ lam
  obtain ⟨L₂, hD⟩ := four_cornerDepth_le' β
  obtain ⟨L₃, hc⟩ := hcov
  refine ⟨K, A, max (max L₁ L₂) L₃, fun L hL => ?_⟩
  have h1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have h2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have h3 : L₃ ≤ L := le_trans (le_max_right _ _) hL
  unfold gaussZDEr
  rw [gaussZDE_eq_slot, re_gaussMatZ_slot_two]
  exact hgen L h1 _ (hD L h2) _ _ (hc L h3)

/-- **The real-coupling bound for the shifted model** `gaussZDErs` (`PositivityDE`). -/
theorem deGaussI4s_real_bound {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {lam : ℝ}
    (hcov : DECovWhiteS β lam) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      (gaussZDErs β L 2).re ≤ K * (1 + Real.logb 2 L) ^ A := by
  obtain ⟨K, A, L₁, hgen⟩ := deReal_bound_general β hβ lam
  obtain ⟨L₂, hD⟩ := four_cornerDepth_le' β
  obtain ⟨L₃, hc⟩ := hcov
  refine ⟨K, A, max (max L₁ L₂) L₃, fun L hL => ?_⟩
  have h1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have h2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have h3 : L₃ ≤ L := le_trans (le_max_right _ _) hL
  unfold gaussZDErs
  rw [gaussZDEs_eq_slot, re_gaussMatZ_slot_two]
  exact hgen L h1 _ (hD L h2) _ _ (hc L h3)

end

end MellinAveraging.I4

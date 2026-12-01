import Mathlib
import MellinAveraging.TridiagE.Inputs
import MellinAveraging.TridiagDE.Wick

/-!
# Uniform phases versus the Gaussian model, §4.1 matrix with `Ω = e^m` (shadowing `TridiagDE.Wick`)

The schedule-dependent part of `TridiagDE.Wick` for `TridiagE.Model`: the slot amplitudes and
frequencies, the model covariance, the phase-vs-Gauss comparisons with the collision error
`wickErrDE`, and in the paper's setting (`Ω = e^k`, `Q = 2^{(8k)²}`)
`α_p² ≤ 2Ω(2 + 45k²)/(πQ)` (`ampDE_sq_le`) and
`wickErrDE ≤ 3^j j² j! (Ω(2+45k²)) 2^{-(8k)²} (6Ω(2+45k²))^j` (`wickErrDE_le`).
-/

open Finset MeasureTheory

noncomputable section

namespace MellinAveraging.TridiagE

open MellinAveraging.QuasiRandom MellinAveraging.PhaseWick MellinAveraging.TridiagDE

/-- The amplitude vector of the depth slot `i`: `ampV` on the sites, `ampW` on the bonds. -/
def slotAmp (k D : ℕ) : Fin (D + D) → primeWindowDE k → ℝ :=
  Fin.append (fun _ : Fin D => fun p : primeWindowDE k => ampV k p)
    (fun _ : Fin D => fun p : primeWindowDE k => ampW k p)

/-- The frequencies `ω_p` on the window. -/
def slotOmega (k : ℕ) : primeWindowDE k → ℝ := fun p => omegaDE k p

/-- `a_i(θ) = c_i V0_{α^{(i)}}(y_i)`. -/
lemma refValDE_eq (k Lr D : ℕ) (θ : primeWindowDE k → ℝ) (i : Fin (D + D)) :
    refValDE k Lr D θ i = slotPref Lr D i * V0 (slotAmp k D i) (slotOmega k) θ (slotPos Lr D i) := by
  induction i using Fin.addCases with
  | left dd =>
    simp only [refValDE, slotPref, slotPos, slotAmp, Fin.append_left]
    rfl
  | right dd =>
    simp only [refValDE, slotPref, slotPos, slotAmp, Fin.append_right]
    rfl

lemma refMDE_eq (k Lr D : ℕ) (i : Fin (D + D)) (l : primeWindowDE k × Bool) :
    refMDE k Lr D i l = slotPref Lr D i * (slotAmp k D i l.1 / √2) *
      (if l.2 then Real.sin (slotOmega k l.1 * slotPos Lr D i)
        else Real.cos (slotOmega k l.1 * slotPos Lr D i)) := by
  induction i using Fin.addCases with
  | left dd =>
    simp only [refMDE, slotPref, slotPos, slotAmp, Fin.append_left]
    rfl
  | right dd =>
    simp only [refMDE, slotPref, slotPos, slotAmp, Fin.append_right]
    rfl

lemma abs_slotAmp_le (k D : ℕ) (i : Fin (D + D)) (p : primeWindowDE k) :
    |slotAmp k D i p| ≤ |ampDE k p| := by
  induction i using Fin.addCases with
  | left dd =>
    simp only [slotAmp, Fin.append_left, ampV]
    split_ifs <;> simp
  | right dd =>
    simp only [slotAmp, Fin.append_right, ampW]
    split_ifs <;> simp

/-- **The covariance of the Gaussian model**: `C(a, b) = c_a c_b C_{α^{(a)} α^{(b)}}(y_a, y_b)`. -/
theorem cov_refMDE (k Lr D : ℕ) (a b : Fin (D + D)) :
    CorrelatedDiag.cov (refMDE k Lr D) a b = slotPref Lr D a * slotPref Lr D b *
      crossCov (slotAmp k D a) (slotAmp k D b) (slotOmega k) (slotPos Lr D a) (slotPos Lr D b) := by
  unfold CorrelatedDiag.cov crossCov
  simp only [refMDE_eq]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have h2 : (slotAmp k D a p / √2) * (slotAmp k D b p / √2) =
      slotAmp k D a p * slotAmp k D b p / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  set ω := slotOmega k p
  rw [mul_sub, Real.cos_sub]
  linear_combination (slotPref Lr D a * slotPref Lr D b *
    (Real.sin (ω * slotPos Lr D a) * Real.sin (ω * slotPos Lr D b) +
      Real.cos (ω * slotPos Lr D a) * Real.cos (ω * slotPos Lr D b))) * h2

/-- The Gaussian moment of the model depth vector is `(Π_r c_{z_r}) · crossWick`. -/
theorem matchSum_cov_refMDE (k Lr D : ℕ) {j : ℕ} (z : Fin j → Fin (D + D)) :
    CorrelatedDiag.matchSum (CorrelatedDiag.cov (refMDE k Lr D)) z =
      (∏ r, slotPref Lr D (z r)) *
        crossWick (fun r => slotAmp k D (z r)) (slotOmega k) (fun r => slotPos Lr D (z r)) := by
  unfold CorrelatedDiag.matchSum crossWick
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hπ' := mem_matchings.mp hπ
  rw [hπ'.prod_eq_prod_firsts (fun r => slotPref Lr D (z r)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [cov_refMDE]

variable {k Lr D : ℕ}

lemma continuous_refValDE (i : Fin (D + D)) :
    Continuous fun θ : primeWindowDE k → ℝ => refValDE k Lr D θ i := by
  have h : (fun θ : primeWindowDE k → ℝ => refValDE k Lr D θ i) =
      fun θ => slotPref Lr D i * V0 (slotAmp k D i) (slotOmega k) θ (slotPos Lr D i) :=
    funext fun θ => refValDE_eq k Lr D θ i
  rw [h]
  unfold V0
  fun_prop

lemma integrable_prod_refValDE {j : ℕ} (z : Fin j → Fin (D + D)) :
    Integrable (fun θ => ∏ r, refValDE k Lr D θ (z r))
      (Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure) := by
  refine Integrable.of_bound
    (continuous_finsetProd _ fun r _ => continuous_refValDE (z r)).aestronglyMeasurable
    (∏ r, |slotPref Lr D (z r)| * ∑ p, |slotAmp k D (z r) p|)
    (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) fun r _ => ?_
  rw [refValDE_eq, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_V0_le _ _ _ _) (abs_nonneg _)

lemma integrable_prod_refValDEG {j : ℕ} (z : Fin j → Fin (D + D)) :
    Integrable (fun g => ∏ r, refValDEG k Lr D g (z r))
      (CorrelatedDiag.stdGauss (primeWindowDE k × Bool)) :=
  CorrelatedDiag.integrable_prod_lin (refMDE k Lr D) z

/-- The collision error of one monomial of the depth vector (majorant `β = ampDE`). -/
def wickErrDE (k Lr D : ℕ) (A : ℝ) {j : ℕ} (z : Fin j → Fin (D + D)) : ℝ :=
  (∏ r, |slotPref Lr D (z r)|) * (((j / 2).choose 2 : ℝ) * #(PhaseWick.matchings j) *
    (A / 2) * (∑ p : primeWindowDE k, ampDE k p ^ 2 / 2) ^ (j / 2 - 1))

/-- **Uniform phases vs. the Gaussian model, one monomial of the depth vector.** -/
theorem abs_phase_sub_gauss_monomial_DE {A : ℝ}
    (hA : ∀ p : primeWindowDE k, ampDE k p ^ 2 ≤ A) {j : ℕ} (z : Fin j → Fin (D + D)) :
    |(∫ θ, ∏ r, refValDE k Lr D θ (z r)
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)) -
      ∫ g, ∏ r, refValDEG k Lr D g (z r)
        ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool))| ≤
      wickErrDE k Lr D A z := by
  rw [← WhiteNoiseLimit.phaseAvg_eq]
  have hg : ∫ g, ∏ r, refValDEG k Lr D g (z r)
      ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool)) =
        CorrelatedDiag.matchSum (CorrelatedDiag.cov (refMDE k Lr D)) z :=
    CorrelatedDiag.isserlis_matching (refMDE k Lr D) z
  rw [hg, matchSum_cov_refMDE]
  have hph : ∫ θ, ∏ r, refValDE k Lr D θ (z r) ∂(QuasiRandom.phaseAvg (primeWindowDE k)) =
      (∏ r, slotPref Lr D (z r)) *
        ∫ θ, ∏ r, V0 (slotAmp k D (z r)) (slotOmega k) θ (slotPos Lr D (z r))
          ∂(QuasiRandom.phaseAvg (primeWindowDE k)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [refValDE_eq]
    rw [Finset.prod_mul_distrib]
  rw [hph, ← mul_sub, abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    (V0_moment_sub_crossWick_le (fun r => slotAmp k D (z r)) (slotOmega k)
      (fun p : primeWindowDE k => ampDE k p) (fun r p => abs_slotAmp_le k D (z r) p) A hA
      (fun r => slotPos Lr D (z r)))
    (Finset.prod_nonneg fun r _ => abs_nonneg _)

/-- One monomial with a coefficient. -/
lemma abs_phase_sub_gauss_const_mul_DE {A : ℝ}
    (hA : ∀ p : primeWindowDE k, ampDE k p ^ 2 ≤ A) (c : ℝ) {j : ℕ}
    (z : Fin j → Fin (D + D)) :
    |(∫ θ, c * ∏ r, refValDE k Lr D θ (z r)
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)) -
      ∫ g, c * ∏ r, refValDEG k Lr D g (z r)
        ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool))| ≤
      |c| * wickErrDE k Lr D A z := by
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_phase_sub_gauss_monomial_DE hA z) (abs_nonneg _)

/-- **Uniform phases vs. the Gaussian model for a site polynomial of the depth vector.** -/
theorem abs_phase_sub_gauss_sitePoly_DE {A : ℝ}
    (hA : ∀ p : primeWindowDE k, ampDE k p ^ 2 ≤ A)
    (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) (d : ℕ) :
    |(∫ θ, WhiteNoiseLimit.sitePoly w d (refValDE k Lr D θ)
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)) -
      ∫ g, WhiteNoiseLimit.sitePoly w d (refValDEG k Lr D g)
        ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool))| ≤
      ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin (D + D), |w j z| * wickErrDE k Lr D A z := by
  unfold WhiteNoiseLimit.sitePoly
  refine WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun j _ => integrable_finsetSum _ fun z _ => (integrable_prod_refValDE z).const_mul _)
    (fun j _ => integrable_finsetSum _ fun z _ => (integrable_prod_refValDEG z).const_mul _)
    fun j _ => ?_
  exact WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun z _ => (integrable_prod_refValDE z).const_mul _)
    (fun z _ => (integrable_prod_refValDEG z).const_mul _)
    fun z _ => abs_phase_sub_gauss_const_mul_DE hA _ z

/-- **Uniform phases vs. the Gaussian model for the square of a site polynomial of the depth
vector** (second moments). -/
theorem abs_phase_sub_gauss_sitePoly_sq_DE {A : ℝ}
    (hA : ∀ p : primeWindowDE k, ampDE k p ^ 2 ≤ A)
    (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) (d : ℕ) :
    |(∫ θ, WhiteNoiseLimit.sitePoly w d (refValDE k Lr D θ) ^ 2
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)) -
      ∫ g, WhiteNoiseLimit.sitePoly w d (refValDEG k Lr D g) ^ 2
        ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool))| ≤
      ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1), ∑ z₁ : Fin j₁ → Fin (D + D),
        ∑ z₂ : Fin j₂ → Fin (D + D),
          |w j₁ z₁| * |w j₂ z₂| * wickErrDE k Lr D A (Fin.append z₁ z₂) := by
  simp only [WhiteNoiseLimit.CornerModel.sitePoly_sq_eq]
  refine WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun j₁ _ => integrable_finsetSum _ fun j₂ _ => integrable_finsetSum _ fun z₁ _ =>
      integrable_finsetSum _ fun z₂ _ =>
        (integrable_prod_refValDE (Fin.append z₁ z₂)).const_mul _)
    (fun j₁ _ => integrable_finsetSum _ fun j₂ _ => integrable_finsetSum _ fun z₁ _ =>
      integrable_finsetSum _ fun z₂ _ =>
        (integrable_prod_refValDEG (Fin.append z₁ z₂)).const_mul _)
    fun j₁ _ => ?_
  refine WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun j₂ _ => integrable_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refValDE (Fin.append z₁ z₂)).const_mul _)
    (fun j₂ _ => integrable_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refValDEG (Fin.append z₁ z₂)).const_mul _)
    fun j₂ _ => ?_
  refine WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refValDE (Fin.append z₁ z₂)).const_mul _)
    (fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refValDEG (Fin.append z₁ z₂)).const_mul _)
    fun z₁ _ => ?_
  refine WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun z₂ _ => (integrable_prod_refValDE (Fin.append z₁ z₂)).const_mul _)
    (fun z₂ _ => (integrable_prod_refValDEG (Fin.append z₁ z₂)).const_mul _)
    fun z₂ _ => ?_
  rw [← abs_mul]
  exact abs_phase_sub_gauss_const_mul_DE hA _ (Fin.append z₁ z₂)

/-- `α_p² ≤ 2Ω(2 + 45k²)/(πQ)` for `Ω = 2^k`, `Q = 2^{(8k)²}` and `p` a site or bond prime:
`α_p² ≤ 2Ω log p/(πp)` (`0 ≤ ω_p`), `Q < p ≤ 4eQ`, `log(4eQ) ≤ 2 + 45k²`. -/
theorem ampDE_sq_le {k : ℕ} (hk : 1 ≤ k) (p : primeWindowDE k) :
    ampDE k p ^ 2 ≤ 2 * Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) := by
  have hp := p.2
  have hbd : (2 : ℝ) ^ ((8 * k) ^ 2) < ((p : ℕ) : ℝ) ∧
      ((p : ℕ) : ℝ) ≤ 4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) ∧ 0 ≤ omegaDE k p := by
    by_cases hW : (p : ℕ) ∈ primeWindowW k
    · obtain ⟨h1, h2⟩ := wick_mem_primeWindowW_bounds hW
      have hQ : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
      refine ⟨by linarith, h2, ?_⟩
      simp only [omegaDE, hW, ↓reduceIte, PrimeNoise.omega]
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      rw [le_div_iff₀ (by positivity), one_mul]
      linarith
    · have hS : (p : ℕ) ∈ PrimeNoise.primeWindow k := by
        rcases Finset.mem_union.mp hp with h | h
        · exact h
        · exact absurd h hW
      obtain ⟨h1, h2⟩ := WhiteNoiseLimit.CornerInputs.mem_primeWindow_bounds hS
      have hQ : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
      have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      refine ⟨h1, by nlinarith, ?_⟩
      simp only [omegaDE, hW, ↓reduceIte, PrimeNoise.omega]
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      rw [le_div_iff₀ (by positivity), one_mul]
      linarith
  obtain ⟨hpQ, hp4, hω⟩ := hbd
  have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := le_trans (one_le_pow₀ (by norm_num)) hpQ.le
  have hlog0 : 0 ≤ Real.log ((p : ℕ) : ℝ) := Real.log_nonneg hp1
  have hlog : Real.log ((p : ℕ) : ℝ) ≤ 2 + 45 * (k : ℝ) ^ 2 := by
    have h1 : Real.log ((p : ℕ) : ℝ) ≤ Real.log (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) :=
      Real.log_le_log (by linarith) hp4
    have h2 : Real.log (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) =
        2 * Real.log 2 + 1 + (((8 * k) ^ 2 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_exp, Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h3 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3.le (sq_nonneg (k : ℝ))
    rw [h2] at h1
    push_cast at h1
    nlinarith
  have hX : 2 * Real.exp 1 ^ k * Real.log ((p : ℕ) : ℝ) / (Real.pi * ((p : ℕ) : ℝ)) *
      (1 - omegaDE k p / Real.exp 1 ^ k) ≤
      2 * Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) := by
    have h1 : 1 - omegaDE k p / Real.exp 1 ^ k ≤ 1 := by
      have : 0 ≤ omegaDE k p / Real.exp 1 ^ k := div_nonneg hω (by positivity)
      linarith
    have h0 : 0 ≤ 2 * Real.exp 1 ^ k * Real.log ((p : ℕ) : ℝ) / (Real.pi * ((p : ℕ) : ℝ)) :=
      div_nonneg (mul_nonneg (by positivity) hlog0) (by positivity)
    have hpQ' : (2 : ℝ) ^ ((8 * k) ^ 2) ≤ ((p : ℕ) : ℝ) := hpQ.le
    calc 2 * Real.exp 1 ^ k * Real.log ((p : ℕ) : ℝ) / (Real.pi * ((p : ℕ) : ℝ)) *
          (1 - omegaDE k p / Real.exp 1 ^ k)
        ≤ 2 * Real.exp 1 ^ k * Real.log ((p : ℕ) : ℝ) / (Real.pi * ((p : ℕ) : ℝ)) :=
          mul_le_of_le_one_right h0 h1
      _ ≤ _ := by gcongr
  have hR0 : 0 ≤ 2 * Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) := by
    positivity
  have hs : ampDE k p ≤
      Real.sqrt (2 * Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) :=
    Real.sqrt_le_sqrt hX
  calc ampDE k p ^ 2
      ≤ Real.sqrt (2 * Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    _ = _ := Real.sq_sqrt hR0

/-- **The collision error in the paper's setting**: for `2D + 2 < Lr` and
`A = 2·2^k(2+45k²)/(π 2^{(8k)²})`,
`wickErrDE ≤ 3^j j² j! (2^k(2+45k²)) 2^{-(8k)²} (6·2^k(2+45k²))^j`. -/
theorem wickErrDE_le {k Lr D j : ℕ} (hk : 1 ≤ k) (z : Fin j → Fin (D + D))
    (hLr : 2 * D + 2 < Lr) :
    wickErrDE k Lr D (2 * Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) z ≤
      3 ^ j * j ^ 2 * j.factorial * (Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2)) *
        (2 : ℝ) ^ (-((8 * k) ^ 2 : ℝ)) * (6 * Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2)) ^ j := by
  have hQ0 : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  have hB0 : (0 : ℝ) ≤ Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) := by positivity
  have hB1 : (1 : ℝ) ≤ Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 ^ k := one_le_pow₀ one_le_exp_one
    have h2 : (1 : ℝ) ≤ 2 + 45 * (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
    nlinarith
  have hQr : (2 : ℝ) ^ (-((8 * k) ^ 2 : ℝ)) = ((2 : ℝ) ^ ((8 * k) ^ 2))⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
    norm_cast
  -- the prefactors
  have hpref : ∏ r, |slotPref Lr D (z r)| ≤ (3 : ℝ) ^ j := by
    calc ∏ r, |slotPref Lr D (z r)| ≤ ∏ _r : Fin j, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) fun r _ => abs_slotPref_le hLr (z r)
      _ = 3 ^ j := by simp
  -- the combinatorial factors
  have hch : (((j / 2).choose 2 : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 := by
    have h1 : (j / 2).choose 2 ≤ j ^ 2 :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.div_le_self _ _) _)
    exact_mod_cast h1
  have hmat : (#(PhaseWick.matchings j) : ℝ) ≤ j.factorial := by
    have : #(PhaseWick.matchings j) ≤ j.factorial := by
      calc #(PhaseWick.matchings j) ≤ #(univ : Finset (Equiv.Perm (Fin j))) :=
            card_filter_le _ _
        _ = j.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast this
  -- the collision probability
  have hA2 : 2 * Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) / 2 ≤
      Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) * ((2 : ℝ) ^ ((8 * k) ^ 2))⁻¹ := by
    rw [div_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hQ0]
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have := mul_le_mul_of_nonneg_left hpi (mul_nonneg hB0 hQ0.le)
    nlinarith
  -- the variance `Σ_p α_p²/2`
  have hS0 : 0 ≤ ∑ p : primeWindowDE k, ampDE k p ^ 2 / 2 :=
    Finset.sum_nonneg fun p _ => by positivity
  have hS : ∑ p : primeWindowDE k, ampDE k p ^ 2 / 2 ≤
      6 * (Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2)) := by
    calc ∑ p : primeWindowDE k, ampDE k p ^ 2 / 2
        ≤ ∑ _p : primeWindowDE k,
            2 * Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) / 2 :=
          Finset.sum_le_sum fun p _ => by
            have := ampDE_sq_le hk p
            linarith
      _ = ((primeWindowDE k).card : ℝ) *
            (Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          ring
      _ ≤ (15 * 2 ^ ((8 * k) ^ 2)) *
            (Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) :=
          mul_le_mul_of_nonneg_right (wick_card_primeWindowDE_le k) (by positivity)
      _ = 15 * (Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2)) / Real.pi := by
          field_simp
      _ ≤ 6 * (Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2)) := by
          rw [div_le_iff₀ Real.pi_pos]
          nlinarith [Real.pi_gt_three]
  have hSpow : (∑ p : primeWindowDE k, ampDE k p ^ 2 / 2) ^ (j / 2 - 1) ≤
      (6 * (Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ j :=
    (pow_le_pow_left₀ hS0 hS _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have key : wickErrDE k Lr D
      (2 * Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) z ≤
      3 ^ j * ((j : ℝ) ^ 2 * j.factorial *
        (Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2) * ((2 : ℝ) ^ ((8 * k) ^ 2))⁻¹) *
        (6 * (Real.exp 1 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ j) := by
    unfold wickErrDE
    gcongr
  rw [hQr]
  refine key.trans (le_of_eq ?_)
  ring


end MellinAveraging.TridiagE

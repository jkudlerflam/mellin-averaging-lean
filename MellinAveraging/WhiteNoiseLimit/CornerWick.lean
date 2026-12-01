import Mathlib
import MellinAveraging.WhiteNoiseLimit.CornerModel
import MellinAveraging.WhiteNoiseLimit.Route
import MellinAveraging.WhiteNoiseLimit.CornerBounds

/-!
# Uniform phases versus the Gaussian model for the reference site values of the corner

The reference site values of the deterministic corner with independent uniform phases,
`a_dd(θ) = c'_dd V₀^θ(ŷ_dd)` (`CornerPhase.refSite`, prefactor `c'_dd = refPref Lr dd`, position
`ŷ_dd = refPos Lr dd`), against their Gaussian model `a^G_dd = Σ_l M(dd, l) g_l`
(`CornerModel.refSiteG`, same covariance). This is `CorrelatedDiag.PhaseLink` with the absolute
sites replaced by the depths below the edge of the reference rank; the comparison of
`MellinAveraging.PhaseWick.Process` holds for arbitrary positions.

* `cov_refM`, `matchSum_cov_refM`: the covariance of the model is `c'_a c'_b C(ŷ_a, ŷ_b)` and its
  Gaussian moments are `(Π_r c'_{z_r}) · gaussWick`.
* **`abs_phase_sub_gauss_monomial_ref`**: one monomial, error `wickErrRef`.
* **`abs_phase_sub_gauss_sitePoly_ref`**, **`abs_phase_sub_gauss_sitePoly_sq_ref`**: a site
  polynomial and its square (second moments).
* `amp_sq_le_paper`, **`wickErrRef_le`**: the paper's setting (`Ω = 2^k`, `Q = 2^{(8k)^2}`,
  depths `2 dd < Lr`): `wickErrRef ≤ 3^j j² j! (2^k(1+45k²)) 2^{-(8k)^2} (3·2^k(1+45k²))^j`.
-/

open Finset MeasureTheory

noncomputable section

namespace MellinAveraging.WhiteNoiseLimit.CornerModel

open MellinAveraging.CornerPhase MellinAveraging.CornerLocalize

/-- The collision error of one monomial of reference site values. -/
def wickErrRef (k Lr D : ℕ) (A : ℝ) {j : ℕ} (z : Fin j → Fin D) : ℝ :=
  (∏ r, |CornerPhase.refPref Lr (z r)|) * (((j / 2).choose 2 : ℝ) * #(PhaseWick.matchings j) *
    (A / 2) * (∑ p : PrimeNoise.primeWindow k, PrimeNoise.amp (2 ^ k) p ^ 2 / 2) ^ (j / 2 - 1))

/-! ### The reference site values as the process `V₀`, and the model covariance -/

/-- `a_dd(θ) = c'_dd V₀^θ(ŷ_dd)`. -/
lemma refSite_eq_V0 (k Lr D : ℕ) (θ : PrimeNoise.primeWindow k → ℝ) (dd : Fin D) :
    refSite k Lr D θ dd = refPref Lr dd *
      PhaseWick.V0 (fun p : PrimeNoise.primeWindow k => PrimeNoise.amp (2 ^ k) p)
        (fun p : PrimeNoise.primeWindow k => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p) θ
        (refPos Lr dd) := rfl

/-- **The covariance of the Gaussian model**: `C(a, b) = c'_a c'_b C_{V₀}(ŷ_a, ŷ_b)`. -/
theorem cov_refM (k Lr D : ℕ) (a b : Fin D) :
    CorrelatedDiag.cov (refM k Lr D) a b = refPref Lr a * refPref Lr b *
      PhaseWick.cov (fun p : PrimeNoise.primeWindow k => PrimeNoise.amp (2 ^ k) p)
        (fun p : PrimeNoise.primeWindow k => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p)
        (refPos Lr a) (refPos Lr b) := by
  unfold CorrelatedDiag.cov refM PhaseWick.cov
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have h2 : (PrimeNoise.amp (2 ^ k) p / √2) * (PrimeNoise.amp (2 ^ k) p / √2) =
      PrimeNoise.amp (2 ^ k) p ^ 2 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq]
  set ω := PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) (p : ℕ)
  rw [mul_sub, Real.cos_sub]
  linear_combination (refPref Lr a * refPref Lr b *
    (Real.sin (ω * refPos Lr a) * Real.sin (ω * refPos Lr b) +
      Real.cos (ω * refPos Lr a) * Real.cos (ω * refPos Lr b))) * h2

/-- The Gaussian moment of the model reference site values is `(Π_r c'_{z_r}) · gaussWick`. -/
theorem matchSum_cov_refM (k Lr D : ℕ) {j : ℕ} (z : Fin j → Fin D) :
    CorrelatedDiag.matchSum (CorrelatedDiag.cov (refM k Lr D)) z =
      (∏ r, refPref Lr (z r)) *
        PhaseWick.gaussWick (fun p : PrimeNoise.primeWindow k => PrimeNoise.amp (2 ^ k) p)
          (fun p : PrimeNoise.primeWindow k => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p)
          (fun r => refPos Lr (z r)) := by
  unfold CorrelatedDiag.matchSum PhaseWick.gaussWick
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hπ' := PhaseWick.mem_matchings.mp hπ
  rw [hπ'.prod_eq_prod_firsts (fun r => refPref Lr (z r)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [cov_refM]

/-! ### Integrability -/

variable {k Lr D : ℕ}

lemma continuous_refSite (dd : Fin D) :
    Continuous fun θ : PrimeNoise.primeWindow k → ℝ => refSite k Lr D θ dd := by
  unfold refSite primeNoise
  fun_prop

lemma integrable_prod_refSite {j : ℕ} (z : Fin j → Fin D) :
    Integrable (fun θ => ∏ r, refSite k Lr D θ (z r))
      (Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure) := by
  refine Integrable.of_bound
    (continuous_finsetProd _ fun r _ => continuous_refSite (z r)).aestronglyMeasurable
    (∏ r, |refPref Lr (z r)| * ∑ p : PrimeNoise.primeWindow k, |PrimeNoise.amp (2 ^ k) p|)
    (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) fun r _ => abs_refSite_le k Lr D θ (z r)

lemma integrable_prod_refSiteG {j : ℕ} (z : Fin j → Fin D) :
    Integrable (fun g => ∏ r, refSiteG k Lr D g (z r))
      (CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool)) :=
  CorrelatedDiag.integrable_prod_lin (refM k Lr D) z

/-- Difference of two integrals of finite sums, term by term. -/
lemma abs_integral_sum_sub_le {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (s : Finset ι) {F : ι → X → ℝ} {G : ι → Y → ℝ}
    (hF : ∀ i ∈ s, Integrable (F i) μ) (hG : ∀ i ∈ s, Integrable (G i) ν) {B : ι → ℝ}
    (hB : ∀ i ∈ s, |(∫ x, F i x ∂μ) - ∫ y, G i y ∂ν| ≤ B i) :
    |(∫ x, ∑ i ∈ s, F i x ∂μ) - ∫ y, ∑ i ∈ s, G i y ∂ν| ≤ ∑ i ∈ s, B i := by
  rw [integral_finsetSum s hF, integral_finsetSum s hG, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hB)

/-! ### Uniform phases vs. the Gaussian model -/

/-- **Uniform phases vs. the Gaussian model, one monomial of reference site values.** -/
theorem abs_phase_sub_gauss_monomial_ref {A : ℝ}
    (hA : ∀ p : PrimeNoise.primeWindow k, PrimeNoise.amp (2 ^ k) p ^ 2 ≤ A) {j : ℕ}
    (z : Fin j → Fin D) :
    |(∫ θ, ∏ r, CornerPhase.refSite k Lr D θ (z r)
          ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure)) -
      ∫ g, ∏ r, refSiteG k Lr D g (z r)
        ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool))| ≤
      wickErrRef k Lr D A z := by
  rw [← phaseAvg_eq]
  have hg : ∫ g, ∏ r, refSiteG k Lr D g (z r)
      ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool)) =
        CorrelatedDiag.matchSum (CorrelatedDiag.cov (refM k Lr D)) z :=
    CorrelatedDiag.isserlis_matching (refM k Lr D) z
  rw [hg, matchSum_cov_refM]
  have hph : ∫ θ, ∏ r, refSite k Lr D θ (z r) ∂(QuasiRandom.phaseAvg (PrimeNoise.primeWindow k)) =
      (∏ r, refPref Lr (z r)) *
        ∫ θ, ∏ r, PhaseWick.V0 (fun p : PrimeNoise.primeWindow k => PrimeNoise.amp (2 ^ k) p)
          (fun p : PrimeNoise.primeWindow k => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p) θ
          (refPos Lr (z r)) ∂(QuasiRandom.phaseAvg (PrimeNoise.primeWindow k)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [refSite_eq_V0]
    rw [Finset.prod_mul_distrib]
  rw [hph, ← mul_sub, abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    (PhaseWick.V0_moment_sub_gaussWick_le
      (fun p : PrimeNoise.primeWindow k => PrimeNoise.amp (2 ^ k) p)
      (fun p : PrimeNoise.primeWindow k => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p) A hA
      (fun r => refPos Lr (z r)))
    (Finset.prod_nonneg fun r _ => abs_nonneg _)

/-- One monomial with a coefficient. -/
lemma abs_phase_sub_gauss_const_mul_ref {A : ℝ}
    (hA : ∀ p : PrimeNoise.primeWindow k, PrimeNoise.amp (2 ^ k) p ^ 2 ≤ A) (c : ℝ) {j : ℕ}
    (z : Fin j → Fin D) :
    |(∫ θ, c * ∏ r, CornerPhase.refSite k Lr D θ (z r)
          ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure)) -
      ∫ g, c * ∏ r, refSiteG k Lr D g (z r)
        ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool))| ≤
      |c| * wickErrRef k Lr D A z := by
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_phase_sub_gauss_monomial_ref hA z) (abs_nonneg _)

/-- **Uniform phases vs. the Gaussian model for a site polynomial of the reference site
values.** -/
theorem abs_phase_sub_gauss_sitePoly_ref {A : ℝ}
    (hA : ∀ p : PrimeNoise.primeWindow k, PrimeNoise.amp (2 ^ k) p ^ 2 ≤ A)
    (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) :
    |(∫ θ, sitePoly w d (CornerPhase.refSite k Lr D θ)
          ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure)) -
      ∫ g, sitePoly w d (refSiteG k Lr D g)
        ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool))| ≤
      ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin D, |w j z| * wickErrRef k Lr D A z := by
  unfold sitePoly
  refine abs_integral_sum_sub_le _
    (fun j _ => integrable_finsetSum _ fun z _ => (integrable_prod_refSite z).const_mul _)
    (fun j _ => integrable_finsetSum _ fun z _ => (integrable_prod_refSiteG z).const_mul _)
    fun j _ => ?_
  exact abs_integral_sum_sub_le _ (fun z _ => (integrable_prod_refSite z).const_mul _)
    (fun z _ => (integrable_prod_refSiteG z).const_mul _)
    fun z _ => abs_phase_sub_gauss_const_mul_ref hA _ z

/-- The square of a site polynomial as a site polynomial of twice the degree. -/
lemma sitePoly_sq_eq {D : ℕ} (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) (a : Fin D → ℝ) :
    sitePoly w d a ^ 2 = ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1),
      ∑ z₁ : Fin j₁ → Fin D, ∑ z₂ : Fin j₂ → Fin D,
        w j₁ z₁ * w j₂ z₂ * ∏ r, a (Fin.append z₁ z₂ r) := by
  rw [sq, sitePoly, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

/-- **Uniform phases vs. the Gaussian model for the square of a site polynomial** (second
moments). -/
theorem abs_phase_sub_gauss_sitePoly_sq_ref {A : ℝ}
    (hA : ∀ p : PrimeNoise.primeWindow k, PrimeNoise.amp (2 ^ k) p ^ 2 ≤ A)
    (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) :
    |(∫ θ, sitePoly w d (CornerPhase.refSite k Lr D θ) ^ 2
          ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure)) -
      ∫ g, sitePoly w d (refSiteG k Lr D g) ^ 2
        ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool))| ≤
      ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1), ∑ z₁ : Fin j₁ → Fin D,
        ∑ z₂ : Fin j₂ → Fin D, |w j₁ z₁| * |w j₂ z₂| * wickErrRef k Lr D A (Fin.append z₁ z₂) := by
  simp only [sitePoly_sq_eq]
  refine abs_integral_sum_sub_le _
    (fun j₁ _ => integrable_finsetSum _ fun j₂ _ => integrable_finsetSum _ fun z₁ _ =>
      integrable_finsetSum _ fun z₂ _ =>
        (integrable_prod_refSite (Fin.append z₁ z₂)).const_mul _)
    (fun j₁ _ => integrable_finsetSum _ fun j₂ _ => integrable_finsetSum _ fun z₁ _ =>
      integrable_finsetSum _ fun z₂ _ =>
        (integrable_prod_refSiteG (Fin.append z₁ z₂)).const_mul _)
    fun j₁ _ => ?_
  refine abs_integral_sum_sub_le _
    (fun j₂ _ => integrable_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refSite (Fin.append z₁ z₂)).const_mul _)
    (fun j₂ _ => integrable_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refSiteG (Fin.append z₁ z₂)).const_mul _)
    fun j₂ _ => ?_
  refine abs_integral_sum_sub_le _
    (fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refSite (Fin.append z₁ z₂)).const_mul _)
    (fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refSiteG (Fin.append z₁ z₂)).const_mul _)
    fun z₁ _ => ?_
  refine abs_integral_sum_sub_le _
    (fun z₂ _ => (integrable_prod_refSite (Fin.append z₁ z₂)).const_mul _)
    (fun z₂ _ => (integrable_prod_refSiteG (Fin.append z₁ z₂)).const_mul _)
    fun z₂ _ => ?_
  rw [← abs_mul]
  exact abs_phase_sub_gauss_const_mul_ref hA _ (Fin.append z₁ z₂)

/-! ### The paper's setting -/

/-- `α_p² ≤ 2Ω(1 + 45k²)/(πQ)` for `Ω = 2^k`, `Q = 2^{(8k)^2}`, `Q < p ≤ eQ`
(`log Q = 64 k² log 2 ≤ 45 k²`). -/
theorem amp_sq_le_paper {k : ℕ} (_hk : 1 ≤ k) (p : PrimeNoise.primeWindow k) :
    PrimeNoise.amp (2 ^ k) p ^ 2 ≤
      2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) := by
  have hpw := PrimeNoise.mem_primeWindow p.2
  have ha := PrimeNoise.amp_le_of_mem (Ω := (2 : ℝ) ^ k) (Q := (2 : ℝ) ^ ((8 * k) ^ 2))
    (by positivity) (by positivity) (p := p) (by exact_mod_cast hpw.2.1.le) hpw.2.2
  have h0 : 0 ≤ PrimeNoise.amp (2 ^ k) p := Real.sqrt_nonneg _
  have hlog0 : 0 ≤ Real.log ((2 : ℝ) ^ ((8 * k) ^ 2)) :=
    Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hlog : Real.log ((2 : ℝ) ^ ((8 * k) ^ 2)) ≤ 45 * (k : ℝ) ^ 2 := by
    rw [Real.log_pow]
    push_cast
    have h2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (k : ℝ))]
  calc PrimeNoise.amp (2 ^ k) p ^ 2
      ≤ (Real.sqrt (2 * 2 ^ k * (1 + Real.log (2 ^ ((8 * k) ^ 2))) /
          (Real.pi * 2 ^ ((8 * k) ^ 2)))) ^ 2 := pow_le_pow_left₀ h0 ha 2
    _ = 2 * 2 ^ k * (1 + Real.log (2 ^ ((8 * k) ^ 2))) / (Real.pi * 2 ^ ((8 * k) ^ 2)) :=
        Real.sq_sqrt (by positivity)
    _ ≤ _ := by gcongr

/-- **The collision error in the paper's setting**: for depths `2 z_r < Lr` and
`A = 2·2^k(1+45k²)/(π 2^{(8k)^2})`,
`wickErrRef ≤ 3^j j² j! (2^k(1+45k²)) 2^{-(8k)^2} (3·2^k(1+45k²))^j`. -/
theorem wickErrRef_le {k Lr D j : ℕ} (hk : 1 ≤ k) (z : Fin j → Fin D)
    (hz : ∀ r, 2 * ((z r : ℕ)) < Lr) :
    wickErrRef k Lr D (2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) z ≤
      3 ^ j * j ^ 2 * j.factorial * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) *
        (2 : ℝ) ^ (-((8 * k) ^ 2 : ℝ)) * (3 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) ^ j := by
  have hQ0 : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  have hB0 : (0 : ℝ) ≤ 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) := by positivity
  have hB1 : (1 : ℝ) ≤ 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 1 + 45 * (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
    nlinarith
  have hQr : (2 : ℝ) ^ (-((8 * k) ^ 2 : ℝ)) = ((2 : ℝ) ^ ((8 * k) ^ 2))⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
    norm_cast
  -- the prefactors
  have hpref : ∏ r, |refPref Lr (z r)| ≤ (3 : ℝ) ^ j := by
    calc ∏ r, |refPref Lr (z r)| ≤ ∏ _r : Fin j, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) fun r _ => by
            have h := refPref_le_three (hz r)
            rw [abs_of_nonneg h.1]
            exact h.2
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
  have hA2 : 2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) / 2 ≤
      2 ^ k * (1 + 45 * (k : ℝ) ^ 2) * ((2 : ℝ) ^ ((8 * k) ^ 2))⁻¹ := by
    rw [div_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hQ0]
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have := mul_le_mul_of_nonneg_left hpi (mul_nonneg hB0 hQ0.le)
    nlinarith
  -- the variance `κ(0) = Σ_p α_p²/2`
  have hS0 : 0 ≤ ∑ p : PrimeNoise.primeWindow k, PrimeNoise.amp (2 ^ k) p ^ 2 / 2 :=
    Finset.sum_nonneg fun p _ => by positivity
  have hS : ∑ p : PrimeNoise.primeWindow k, PrimeNoise.amp (2 ^ k) p ^ 2 / 2 ≤
      3 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) := by
    calc ∑ p : PrimeNoise.primeWindow k, PrimeNoise.amp (2 ^ k) p ^ 2 / 2
        ≤ ∑ _p : PrimeNoise.primeWindow k,
            2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) / 2 :=
          Finset.sum_le_sum fun p _ => by
            have := amp_sq_le_paper hk p
            linarith
      _ = ((PrimeNoise.primeWindow k).card : ℝ) *
            (2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ (3 * 2 ^ ((8 * k) ^ 2)) *
            (2 ^ k * (1 + 45 * (k : ℝ) ^ 2) * ((2 : ℝ) ^ ((8 * k) ^ 2))⁻¹) :=
          mul_le_mul (CornerInputs.card_primeWindow_le k) hA2 (by positivity) (by positivity)
      _ = 3 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) := by
          field_simp
  have hSpow : (∑ p : PrimeNoise.primeWindow k, PrimeNoise.amp (2 ^ k) p ^ 2 / 2) ^ (j / 2 - 1) ≤
      (3 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ j :=
    (pow_le_pow_left₀ hS0 hS _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have key : wickErrRef k Lr D
      (2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) z ≤
      3 ^ j * ((j : ℝ) ^ 2 * j.factorial *
        (2 ^ k * (1 + 45 * (k : ℝ) ^ 2) * ((2 : ℝ) ^ ((8 * k) ^ 2))⁻¹) *
        (3 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ j) := by
    unfold wickErrRef
    gcongr
  rw [hQr]
  refine key.trans (le_of_eq ?_)
  ring

end MellinAveraging.WhiteNoiseLimit.CornerModel

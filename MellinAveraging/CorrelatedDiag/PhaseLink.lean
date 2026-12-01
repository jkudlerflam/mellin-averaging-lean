import Mathlib
import MellinAveraging.PhaseWick.Process
import MellinAveraging.CorrelatedDiag.PrimeKernel
import MellinAveraging.CorrelatedDiag.MatchingRec

/-!
# Uniform phases versus the Gaussian model, at the level of edge moments

Step (3): the paper's diagonal with independent uniform phases (`aQ`, phases distributed by
`QuasiRandom.phaseAvg`) against its Gaussian model (`primeM`, same covariance), path by path.

* `matchSum_cov_primeM`: the Gaussian moment of the model diagonal along a list of sites is
  `(Π_r c_{x_r}) · gaussWick` (the Wick sum of `MellinAveraging.PhaseWick.Process`).
* `integral_trace_aQ`: path expansion of the uniform-phase edge moment.
* **`phase_sub_gauss_trace_le`**: for every `k`,
  `|E_θ Tr G(a(θ))^k - E_g Tr G(a^G(g))^k| ≤ Σ_p |hopWt(p)| Π_r |c_{x_r(p)}| ·
     C(F_p/2, 2) · #matchings(F_p) · (A/2) · κ(0)^{F_p/2 - 1}`, `F_p` the number of flat steps,
  `A ≥ max_p α_p²`, `κ(0) = Σ_p α_p²/2`.
  The bound uses absolute values of the phase weights, so every pair of flat steps is charged
  `κ(0) ≈ Ω/π` instead of `κ(y_i - y_j)`; it is effective only for `F_p` up to order `m`
  (the degree issue).
* `phase_sub_gauss_trace_paper`: the same in the paper's setting (`Ω = 2^m`,
  `Q = 2^{(8m)^2}`, primes in `(Q, eQ]`), with `A/2 = Ω(1 + log Q)/(πQ)`.
-/

open Finset Matrix MeasureTheory
open MellinAveraging.SAO MellinAveraging.PrimeNoise
open MellinAveraging.PhaseWick (V0 gaussWick V0_moment_sub_gaussWick_le matchings firsts
  IsMatching mem_matchings)

namespace MellinAveraging.CorrelatedDiag

noncomputable section

variable (Ω Q : ℝ) (S : Finset ℕ) {L : ℕ}

/-- The paper's diagonal `a_i(θ) = c_i V₀(y_i)` with uniform phases `θ` (`QuasiRandom.phaseAvg`). -/
def aQ (θ : S → ℝ) (i : Fin L) : ℝ :=
  cSite i * V0 (fun p : S => amp Ω p) (fun p : S => omega Ω Q p) θ (ySite i)

lemma kappa_eq_cov (y y' : ℝ) :
    kappa Ω Q S (y - y') = PhaseWick.cov (fun p : S => amp Ω p) (fun p : S => omega Ω Q p) y y' := by
  unfold kappa PhaseWick.cov
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The Gaussian moment of the model diagonal is `(Π_r c_{x_r}) · gaussWick`. -/
theorem matchSum_cov_primeM {n : ℕ} (x : Fin n → Fin L) :
    matchSum (cov (primeM Ω Q S (L := L))) x =
      (∏ r, cSite (x r)) *
        gaussWick (fun p : S => amp Ω p) (fun p : S => omega Ω Q p) (fun r => ySite (x r)) := by
  unfold matchSum gaussWick
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hπ' := mem_matchings.mp hπ
  rw [hπ'.prod_eq_prod_firsts (fun r => cSite (x r)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [cov_primeM, kappa_eq_cov]

lemma abs_aQ_le (θ : S → ℝ) (i : Fin L) :
    |aQ Ω Q S θ i| ≤ |cSite i| * ∑ p : S, |amp Ω p| := by
  rw [aQ, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma continuous_aQ (i : Fin L) : Continuous fun θ : S → ℝ => aQ Ω Q S θ i := by
  unfold aQ V0
  fun_prop

lemma integrable_prod_aQ {n : ℕ} (x : Fin n → Fin L) :
    Integrable (fun θ : S → ℝ => ∏ r, aQ Ω Q S θ (x r)) (QuasiRandom.phaseAvg S) :=
  QuasiRandom.integrable_phaseAvg_of_continuous
    (continuous_finsetProd _ fun r _ => continuous_aQ Ω Q S (x r))
    (∏ r, |cSite (x r)| * ∑ p : S, |amp Ω p|) fun θ => by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) fun r _ => abs_aQ_le Ω Q S θ (x r)

/-- Path expansion of the uniform-phase edge moment. -/
theorem integral_trace_aQ (b : ℕ → ℝ) (k : ℕ) :
    ∫ θ, trace ((tridiag (aQ Ω Q S θ (L := L)) b) ^ k) ∂(QuasiRandom.phaseAvg S) =
      ∑ p ∈ closedMotzkin L k, hopWt b p *
        ∫ θ, ∏ r, aQ Ω Q S θ (flatSites p r) ∂(QuasiRandom.phaseAvg S) := by
  simp_rw [trace_tridiag_pow_eq, prod_pow_flatCount_eq]
  rw [integral_finsetSum _ fun p _ => (integrable_prod_aQ Ω Q S (flatSites p)).const_mul _]
  exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _

/-- **Uniform phases vs. the Gaussian model, one monomial at a time.** -/
theorem abs_phase_sub_gauss_monomial_le {A : ℝ} (hA : ∀ p : S, amp Ω p ^ 2 ≤ A) {n : ℕ}
    (x : Fin n → Fin L) :
    |(∫ θ, ∏ r, aQ Ω Q S θ (x r) ∂(QuasiRandom.phaseAvg S)) -
        ∫ g, ∏ r, (∑ l, primeM Ω Q S (L := L) (x r) l * g l) ∂(stdGauss (S × Bool))| ≤
      (∏ r, |cSite (x r)|) * (((n / 2).choose 2 : ℝ) * #(matchings n) * (A / 2) *
        (∑ p : S, amp Ω p ^ 2 / 2) ^ (n / 2 - 1)) := by
  rw [isserlis_matching, matchSum_cov_primeM]
  have hph : ∫ θ, ∏ r, aQ Ω Q S θ (x r) ∂(QuasiRandom.phaseAvg S) =
      (∏ r, cSite (x r)) * ∫ θ, ∏ r, V0 (fun p : S => amp Ω p) (fun p : S => omega Ω Q p) θ
        (ySite (x r)) ∂(QuasiRandom.phaseAvg S) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [aQ]
    rw [Finset.prod_mul_distrib]
  rw [hph, ← mul_sub, abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    (V0_moment_sub_gaussWick_le (fun p : S => amp Ω p) (fun p : S => omega Ω Q p) A hA
      (fun r => ySite (x r)))
    (Finset.prod_nonneg fun r _ => abs_nonneg _)

/-- **Uniform phases vs. the Gaussian model for the edge moment `E Tr G^k`** (any `k`): the
difference is bounded path by path by the collision bound of `MellinAveraging.PhaseWick`. -/
theorem phase_sub_gauss_trace_le {A : ℝ} (hA : ∀ p : S, amp Ω p ^ 2 ≤ A) (b : ℕ → ℝ) (k : ℕ) :
    |(∫ θ, trace ((tridiag (aQ Ω Q S θ (L := L)) b) ^ k) ∂(QuasiRandom.phaseAvg S)) -
        ∫ g, trace ((tridiag (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l) b) ^ k)
          ∂(stdGauss (S × Bool))| ≤
      ∑ p ∈ closedMotzkin L k, |hopWt b p| * ((∏ r, |cSite (flatSites p r)|) *
        (((nFlat p / 2).choose 2 : ℝ) * #(matchings (nFlat p)) * (A / 2) *
          (∑ q : S, amp Ω q ^ 2 / 2) ^ (nFlat p / 2 - 1))) := by
  rw [integral_trace_aQ, integral_trace_tridiag_pow_correlated, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
  rw [wickRec_eq_matchSum, ← isserlis_matching, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_phase_sub_gauss_monomial_le Ω Q S hA (flatSites p))
    (abs_nonneg _)

/-- **The paper's setting** (`Ω = 2^m`, `Q = 2^{(8m)^2}`, primes `Q < p ≤ eQ`): every
`α_p² ≤ 2Ω(1 + log Q)/(πQ)`, so the per-path collision bound carries the factor
`Ω (1 + log Q)/(π Q)` (the collision probability `ρ ≈ (1 + log Q)/Q` times `κ(0) ≈ Ω/π`). -/
theorem phase_sub_gauss_trace_paper (m : ℕ) (b : ℕ → ℝ) (k : ℕ) :
    |(∫ θ, trace ((tridiag (aQ (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) θ (L := L)) b) ^ k)
          ∂(QuasiRandom.phaseAvg (primeWindow m))) -
        ∫ g, trace ((tridiag (fun i => ∑ l, primeM (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m)
          (L := L) i l * g l) b) ^ k) ∂(stdGauss (primeWindow m × Bool))| ≤
      ∑ p ∈ closedMotzkin L k, |hopWt b p| * ((∏ r, |cSite (flatSites p r)|) *
        (((nFlat p / 2).choose 2 : ℝ) * #(matchings (nFlat p)) *
          ((2 : ℝ) ^ m * (1 + Real.log (2 ^ ((8 * m) ^ 2))) / (Real.pi * 2 ^ ((8 * m) ^ 2))) *
          (∑ q : primeWindow m, amp (2 ^ m) q ^ 2 / 2) ^ (nFlat p / 2 - 1))) := by
  set X : ℝ := 2 * 2 ^ m * (1 + Real.log (2 ^ ((8 * m) ^ 2))) / (Real.pi * 2 ^ ((8 * m) ^ 2))
    with hX
  have hA : ∀ p : primeWindow m, amp (2 ^ m) p ^ 2 ≤ X := by
    intro p
    have hpw := mem_primeWindow p.2
    have ha := amp_le_of_mem (Ω := (2 : ℝ) ^ m) (Q := (2 : ℝ) ^ ((8 * m) ^ 2)) (by positivity)
      (by positivity) (p := p) (by exact_mod_cast hpw.2.1.le) hpw.2.2
    have h0 : 0 ≤ amp (2 ^ m) p := Real.sqrt_nonneg _
    calc amp (2 ^ m) p ^ 2 ≤ (Real.sqrt X) ^ 2 := pow_le_pow_left₀ h0 ha 2
      _ = X := by
        have : 0 ≤ Real.log ((2 : ℝ) ^ ((8 * m) ^ 2)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
        rw [Real.sq_sqrt (by rw [hX]; positivity)]
  have h := phase_sub_gauss_trace_le (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) (L := L) hA b k
  refine h.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hX]
  ring

end

end MellinAveraging.CorrelatedDiag

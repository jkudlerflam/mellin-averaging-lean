import Mathlib
import MellinAveraging.I4.PositivityDE

/-!
# The covariance of the Gaussian depth field (§4.2, eq:cl-abprime): where the sign condition sits

For the Gaussian model `refMDE k Lr D` (independent `g_{p,cos}`, `g_{p,sin}`), the covariance of
the depth field is

* site–site: `prefS(dd) prefS(dd') κ_V(posS dd − posS dd')` (`cov_refMDE_site`),
* bond–bond: `prefB(dd) prefB(dd') κ_W(posB dd − posB dd')` (`cov_refMDE_bond`),
* site–bond: `0` (`cov_refMDE_cross`; the two prime windows are disjoint since `e < 4`),

with the finite prime cosine sums `κ_V(z) = Σ_p α_p^V²/2 · cos(ω_p z)` (`kappaV`) and
`κ_W(z) = Σ_p α_p^W²/2 · cos(ω_p z)` (`kappaW`). Their continuum limit is the Fejér kernel
`2 sin²(Ωz/2)/(πΩz²) ≥ 0`, which vanishes at `z = 2πn/Ω`. At such a zero the finite sum is pure
prime-number-theorem error (of either sign), and the realized lags `posS dd − posS dd'` (spacing
`≈ L^{-1/3}`, range `≈ D L^{-1/3} ≫ 2π/Ω`) come arbitrarily close to these zeros; so `cov ≥ 0`
entrywise is an arithmetic input that the Fejér taper alone does not provide. The unconditional
replacement is the domination `deGaussI4_coeff_dom` (`I4/PositivityDE.lean`).

* **`deGaussI4_coeff_nonneg_of_kappa`**: the field `coeff_nonneg` of `DEGaussI4 β` (for `β ≥ 0`)
  holds as soon as, for all large `L`, the depth is below the rank and `κ_V`, `κ_W` are `≥ 0` at
  all realized lags.
-/

open MeasureTheory Finset
open MellinAveraging.TridiagDE MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerModel MellinAveraging.CorrelatedDiag
open MellinAveraging.PrimeNoise (taylorCoeff)

namespace MellinAveraging.I4

noncomputable section

/-- The site prime cosine sum `κ_V(z) = Σ_p (α_p^V)²/2 · cos(ω_p z)`. -/
def kappaV (k : ℕ) (z : ℝ) : ℝ :=
  ∑ p : primeWindowDE k, ampV k p ^ 2 / 2 * Real.cos (omegaDE k p * z)

/-- The bond prime cosine sum `κ_W(z) = Σ_p (α_p^W)²/2 · cos(ω_p z)`. -/
def kappaW (k : ℕ) (z : ℝ) : ℝ :=
  ∑ p : primeWindowDE k, ampW k p ^ 2 / 2 * Real.cos (omegaDE k p * z)

lemma sum_bool_phase (c a b : ℝ) :
    (c * Real.sin a) * (c * Real.sin b) + (c * Real.cos a) * (c * Real.cos b) =
      c ^ 2 * Real.cos (a - b) := by
  rw [Real.cos_sub]
  ring

lemma sq_div_sqrt_two (x : ℝ) : (x / √2) ^ 2 = x ^ 2 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]

lemma cov_refMDE_site (k Lr D : ℕ) (dd dd' : Fin D) :
    cov (refMDE k Lr D) (Fin.castAdd D dd) (Fin.castAdd D dd') =
      prefS Lr dd * prefS Lr dd' * kappaV k (posS Lr dd - posS Lr dd') := by
  unfold cov refMDE kappaV
  simp only [Fin.append_left]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h := sum_bool_phase (ampV k p / √2) (omegaDE k p * posS Lr dd)
    (omegaDE k p * posS Lr dd')
  rw [sq_div_sqrt_two, ← mul_sub] at h
  linear_combination (prefS Lr dd * prefS Lr dd') * h

lemma cov_refMDE_bond (k Lr D : ℕ) (dd dd' : Fin D) :
    cov (refMDE k Lr D) (Fin.natAdd D dd) (Fin.natAdd D dd') =
      prefB Lr dd * prefB Lr dd' * kappaW k (posB Lr dd - posB Lr dd') := by
  unfold cov refMDE kappaW
  simp only [Fin.append_right]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h := sum_bool_phase (ampW k p / √2) (omegaDE k p * posB Lr dd)
    (omegaDE k p * posB Lr dd')
  rw [sq_div_sqrt_two, ← mul_sub] at h
  linear_combination (prefB Lr dd * prefB Lr dd') * h

/-- The site and bond prime windows are disjoint (`eQ < 4Q`). -/
lemma ampV_mul_ampW (k p : ℕ) : ampV k p * ampW k p = 0 := by
  unfold ampV ampW
  by_cases h1 : p ∈ PrimeNoise.primeWindow k
  · by_cases h2 : p ∈ primeWindowW k
    · exfalso
      unfold PrimeNoise.primeWindow at h1
      unfold primeWindowW at h2
      rw [Finset.mem_filter, Finset.mem_Ioc] at h1 h2
      set Q : ℝ := (2 : ℝ) ^ ((8 * k) ^ 2)
      have hQ : 0 < Q := by positivity
      have hp1 : (p : ℝ) ≤ Real.exp 1 * Q := by
        have := h1.1.2
        have h0 : 0 ≤ Real.exp 1 * Q := by positivity
        exact (Nat.cast_le.mpr this).trans (Nat.floor_le h0)
      have hp2 : 4 * Q < (p : ℝ) := by
        have := h2.1.1
        have : ((4 * 2 ^ ((8 * k) ^ 2) : ℕ) : ℝ) < p := by exact_mod_cast this
        simpa [Q] using this
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith
    · simp [h2]
  · simp [h1]

lemma cov_refMDE_cross (k Lr D : ℕ) (dd dd' : Fin D) :
    cov (refMDE k Lr D) (Fin.castAdd D dd) (Fin.natAdd D dd') = 0 := by
  unfold cov refMDE
  simp only [Fin.append_left, Fin.append_right]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h := ampV_mul_ampW k l.1
  have e : prefS Lr dd * (ampV k l.1 / √2) *
      (if l.2 then Real.sin (omegaDE k l.1 * posS Lr dd)
        else Real.cos (omegaDE k l.1 * posS Lr dd)) *
      (prefB Lr dd' * (ampW k l.1 / √2) *
        (if l.2 then Real.sin (omegaDE k l.1 * posB Lr dd')
          else Real.cos (omegaDE k l.1 * posB Lr dd'))) =
      (ampV k l.1 * ampW k l.1) * (prefS Lr dd * prefB Lr dd' / 2 *
        (if l.2 then Real.sin (omegaDE k l.1 * posS Lr dd)
          else Real.cos (omegaDE k l.1 * posS Lr dd)) *
        (if l.2 then Real.sin (omegaDE k l.1 * posB Lr dd')
          else Real.cos (omegaDE k l.1 * posB Lr dd'))) := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [e, h, zero_mul]

lemma cov_refMDE_symm (k Lr D : ℕ) (i j : Fin (D + D)) :
    cov (refMDE k Lr D) i j = cov (refMDE k Lr D) j i := by
  unfold cov
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

lemma prefS_pos {Lr D : ℕ} (hD : D < Lr) (dd : Fin D) : 0 < prefS Lr dd := by
  unfold prefS
  have h1 : (dd : ℝ) < Lr := by exact_mod_cast dd.2.trans hD
  have h2 : (0 : ℝ) < Lr := by exact_mod_cast (Nat.zero_le _).trans_lt (dd.2.trans hD)
  exact Real.rpow_pos_of_pos (div_pos h2 (by linarith)) _

lemma prefB_pos {Lr D : ℕ} (hD : D < Lr) (dd : Fin D) : 0 < prefB Lr dd := by
  unfold prefB
  have h1 : (dd : ℝ) + 1 < Lr := by
    have : (dd : ℕ) + 1 < Lr := by omega
    exact_mod_cast this
  have h2 : (0 : ℝ) < Lr := by exact_mod_cast (Nat.zero_le _).trans_lt (dd.2.trans hD)
  exact div_pos (Real.rpow_pos_of_pos (div_pos h2 (by linarith)) _) two_pos

/-- **The covariance is entrywise `≥ 0` iff the prime cosine sums are `≥ 0` at the realized lags**
(sufficiency): if `D < Lr`, `κ_V ≥ 0` at all site lags and `κ_W ≥ 0` at all bond lags, then
`cov (refMDE k Lr D) ≥ 0` entrywise. -/
lemma cov_refMDE_nonneg_of_kappa {k Lr D : ℕ} (hD : D < Lr)
    (hV : ∀ dd dd' : Fin D, 0 ≤ kappaV k (posS Lr dd - posS Lr dd'))
    (hW : ∀ dd dd' : Fin D, 0 ≤ kappaW k (posB Lr dd - posB Lr dd'))
    (i j : Fin (D + D)) : 0 ≤ cov (refMDE k Lr D) i j := by
  refine Fin.addCases (fun dd => ?_) (fun dd => ?_) i <;>
    refine Fin.addCases (fun dd' => ?_) (fun dd' => ?_) j
  · rw [cov_refMDE_site]
    exact mul_nonneg (mul_nonneg (prefS_pos hD dd).le (prefS_pos hD dd').le) (hV dd dd')
  · rw [cov_refMDE_cross]
  · rw [cov_refMDE_symm, cov_refMDE_cross]
  · rw [cov_refMDE_bond]
    exact mul_nonneg (mul_nonneg (prefB_pos hD dd).le (prefB_pos hD dd').le) (hW dd dd')

/-- **`DEGaussI4.coeff_nonneg` from the sign of the prime cosine sums** (for `β ≥ 0`): if for all
large `L` the depth `D = cornerDepth β L` is below `L` and `κ_V`, `κ_W` (band `k = rankBand L`)
are `≥ 0` at all realized site and bond lags, all Taylor coefficients of `gaussZDEr β L` are
nonnegative reals. -/
theorem deGaussI4_coeff_nonneg_of_kappa {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a)
    (hκ : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → cornerDepth β L < L ∧
      (∀ dd dd' : Fin (cornerDepth β L),
        0 ≤ kappaV (rankBand L) (posS L dd - posS L dd')) ∧
      (∀ dd dd' : Fin (cornerDepth β L),
        0 ≤ kappaW (rankBand L) (posB L dd - posB L dd'))) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ j,
      taylorCoeff (gaussZDEr β L) j = ((taylorCoeff (gaussZDEr β L) j).re : ℂ) ∧
        0 ≤ (taylorCoeff (gaussZDEr β L) j).re := by
  obtain ⟨L₀, hL₀⟩ := hκ
  refine deGaussI4_coeff_nonneg_of_cov β hβ ⟨L₀, fun L hL i j => ?_⟩
  obtain ⟨hD, hV, hW⟩ := hL₀ L hL
  exact cov_refMDE_nonneg_of_kappa hD hV hW i j

end

end MellinAveraging.I4

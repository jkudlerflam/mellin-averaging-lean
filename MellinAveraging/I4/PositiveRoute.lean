import Mathlib
import MellinAveraging.WhiteNoiseLimit.Route
import MellinAveraging.I4.PositiveTail

/-!
# The route step (3) from nonnegative Gaussian Taylor coefficients

Drop-in replacement for `WhiteNoiseLimit.airy_of_route_pow`: instead of a growth bound for
complex couplings, assume that the Taylor coefficients of `Z(v) = E_G 𝔷(v)` are nonnegative
reals (PROOF.md §F1) and use the value of `Z` at one real coupling `R ≥ 1`:

    |E_θ P - m_B| ≤ Σ_{k,x} |w_k(x)| wickErr_k(x) + Re Z(R) / R^{m+1} + e_white.

With `R = 2` and `d_u ≥ k` the middle term is `≤ Re Z_u(2) 2^{-(k+1)}`, so the route needs only
`Re Z_u(2) ≤ K u^A`.
-/

open Finset MeasureTheory
open MellinAveraging.SAO MellinAveraging.PrimeNoise MellinAveraging.CorrelatedDiag
open MellinAveraging.WhiteNoiseLimit

namespace MellinAveraging.I4

/-- **`airy_of_route` with nonnegative coefficients** (no complex growth bound). -/
theorem airy_of_route_pos {L : ℕ} (Ω Q : ℝ) (S : Finset ℕ) {A : ℝ} (hA : ∀ p : S, amp Ω p ^ 2 ≤ A)
    (w : (k : ℕ) → (Fin k → Fin L) → ℝ) (m : ℕ) (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z)
    (c : ℕ → ℝ) (hc : ∀ k, taylorCoeff Z k = c k) (hc0 : ∀ k, 0 ≤ c k) {R : ℝ} (hR : 1 ≤ R)
    (hZtaylor : (∑ k ∈ Finset.range (m + 1), taylorCoeff Z k).re =
      ∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l) ∂(stdGauss (S × Bool)))
    {mB e_white : ℝ} (hwhite : |(Z 1).re - mB| ≤ e_white) :
    |(∫ θ, sitePoly w m (aQ Ω Q S θ) ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure)) - mB| ≤
      (∑ k ∈ range (m + 1), ∑ x : Fin k → Fin L, |w k x| * wickErr Ω S A x) +
        (Z R).re / R ^ (m + 1) + e_white := by
  have h1 := phase_sub_gauss_sitePoly_le Ω Q S hA w m (L := L)
  have h2' := airy_tail_of_nonneg hZ c hc hc0 hR m
  rw [hZtaylor] at h2'
  have := abs_sub_le ((∫ θ, sitePoly w m (aQ Ω Q S θ)
    ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure)))
    (∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l)
      ∂(stdGauss (S × Bool))) mB
  have h3 := abs_sub_le (∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l)
      ∂(stdGauss (S × Bool))) (Z 1).re mB
  linarith

/-- The tail at `R = 2` with `k ≤ m`: `Re Z(2)/2^{m+1} ≤ Re Z(2) 2^{-k}`. -/
lemma tail_two_le {Z2 : ℝ} (hZ2 : 0 ≤ Z2) {k m : ℕ} (hkm : k ≤ m) :
    Z2 / 2 ^ (m + 1) ≤ Z2 * (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hZ2
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end MellinAveraging.I4

import Mathlib
import MellinAveraging.WhiteNoiseLimit.GaussianTail

/-!
# Taylor tails of power series with nonnegative coefficients

If the Taylor coefficients of an entire `Z` are real and nonnegative (as for the Gaussian
average `Z(v) = E_G 𝔷(v)` of the thermal product when the noise variables are independent and
each multiplies an entrywise nonnegative matrix, PROOF.md §E), the truncation error at `v = 1`
is controlled by the value at one real point `R ≥ 1`:

    |Z(1) - Σ_{k≤m} Z_k| = Σ_{k>m} Z_k ≤ Z(R) / R^{m+1}.

So no bound for complex `v` is needed, only the real-coupling value `Z(R)`.

* **`norm_sub_taylor_le_of_nonneg`**.
* `airy_tail_of_nonneg`: the form used by the route, `|Re Z(1) - Re Σ_{k≤m} Z_k| ≤ Re Z(R)/R^{m+1}`.
-/

open Finset Filter Topology
open MellinAveraging.PrimeNoise (taylorCoeff taylor_hasSum)

namespace MellinAveraging.I4

/-- **Tail bound from nonnegative coefficients**: if `taylorCoeff Z k = c_k ≥ 0` (real) then
for every real `R ≥ 1`, `|Z(1) - Σ_{k≤m} Z_k| ≤ Re Z(R) / R^{m+1}`. -/
theorem norm_sub_taylor_le_of_nonneg {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℕ → ℝ)
    (hc : ∀ k, taylorCoeff f k = c k) (hc0 : ∀ k, 0 ≤ c k) {R : ℝ} (hR : 1 ≤ R) (m : ℕ) :
    ‖f 1 - ∑ k ∈ range (m + 1), taylorCoeff f k‖ ≤ (f R).re / R ^ (m + 1) := by
  have hR0 : 0 < R := by linarith
  have hs : ∀ v : ℂ, HasSum (fun k => (c k : ℂ) * v ^ k) (f v) := fun v => by
    have h := taylor_hasSum (R := ‖v‖ + 1) hf.differentiableOn (v := v) (by linarith)
    simpa [hc] using h
  -- real series
  have h1 : HasSum (fun k => c k) (f 1).re := by
    have := (hs 1).mapL Complex.reCLM
    simpa using this
  have h1im : (f 1).im = 0 := by
    have := (hs 1).mapL Complex.imCLM
    simp at this
    exact this.unique hasSum_zero
  have hRs : HasSum (fun k => c k * R ^ k) (f R).re := by
    have := (hs (R : ℂ)).mapL Complex.reCLM
    simp only [Complex.reCLM_apply] at this
    convert this using 1
    funext k
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hf1 : f 1 = ((f 1).re : ℂ) := by
    apply Complex.ext <;> simp [h1im]
  have hsum : ∑ k ∈ range (m + 1), taylorCoeff f k = ((∑ k ∈ range (m + 1), c k : ℝ) : ℂ) := by
    push_cast; simp [hc]
  rw [hf1, hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- the tail
  have htail : HasSum (fun k => c (k + (m + 1))) ((f 1).re - ∑ k ∈ range (m + 1), c k) :=
    (hasSum_nat_add_iff' (m + 1)).mpr h1
  have htailR : HasSum (fun k => c (k + (m + 1)) * R ^ (k + (m + 1)))
      ((f R).re - ∑ k ∈ range (m + 1), c k * R ^ k) :=
    (hasSum_nat_add_iff' (m + 1)).mpr hRs
  have hnn : 0 ≤ (f 1).re - ∑ k ∈ range (m + 1), c k := htail.nonneg fun k => hc0 _
  rw [abs_of_nonneg hnn, le_div_iff₀ (pow_pos hR0 _)]
  have hle : (f 1).re - ∑ k ∈ range (m + 1), c k ≤
      ((f R).re - ∑ k ∈ range (m + 1), c k * R ^ k) / R ^ (m + 1) := by
    have h2 : HasSum (fun k => c (k + (m + 1)) * R ^ (k + (m + 1)) / R ^ (m + 1))
        (((f R).re - ∑ k ∈ range (m + 1), c k * R ^ k) / R ^ (m + 1)) := htailR.div_const _
    refine hasSum_le (fun k => ?_) htail h2
    rw [pow_add, mul_div_assoc, mul_div_cancel_right₀ _ (pow_pos hR0 _).ne']
    exact le_mul_of_one_le_right (hc0 _) (one_le_pow₀ hR)
  have hpart : 0 ≤ ∑ k ∈ range (m + 1), c k * R ^ k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (pow_nonneg hR0.le _)
  calc ((f 1).re - ∑ k ∈ range (m + 1), c k) * R ^ (m + 1)
      ≤ ((f R).re - ∑ k ∈ range (m + 1), c k * R ^ k) / R ^ (m + 1) * R ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hle (pow_nonneg hR0.le _)
    _ = (f R).re - ∑ k ∈ range (m + 1), c k * R ^ k := by
        field_simp
    _ ≤ (f R).re := by linarith

/-- The real-part form used by the route (`Route.airy_of_route` step (3)). -/
theorem airy_tail_of_nonneg {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℕ → ℝ)
    (hc : ∀ k, taylorCoeff f k = c k) (hc0 : ∀ k, 0 ≤ c k) {R : ℝ} (hR : 1 ≤ R) (m : ℕ) :
    |(∑ k ∈ range (m + 1), taylorCoeff f k).re - (f 1).re| ≤ (f R).re / R ^ (m + 1) := by
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← norm_neg, neg_sub]
  exact norm_sub_taylor_le_of_nonneg hf c hc hc0 hR m

end MellinAveraging.I4

import Mathlib
import MellinAveraging.WhiteNoiseLimit.Route

/-!
# Step (2a): rank average = uniform-phase average for polynomials in the site potentials

The Taylor polynomial `P = Σ_{k≤m} 𝔷_k` is a polynomial of degree `≤ m` in the site potentials
`a_i = c_i V₀(y_i)`, and each `a_i` is a polynomial of degree one in the phase factors. Hence `P`
is a polynomial of degree `≤ m` in the phase factors (`PrimeNoise.IsPhasePoly`), and its average
over a rank window of length `W` equals its uniform-phase average up to the explicit error of
`PrimeNoise.rank_average_phasePoly`.

* `IsPhasePoly.mono`, `.zero`, `.add`, `.const_mul`, `.sum`, `.prod_fin`: closure properties.
* `isPhasePoly_aQ`: `a_i(θ)` has degree `1` and `ℓ¹`-norm `Σ_p |c_i α_p|`.
* `isPhasePoly_sitePoly`: a site polynomial of degree `≤ m` has degree `≤ m` and `ℓ¹`-norm
  `≤ Σ_{k≤m} Σ_x |w_k(x)| Π_r Σ_p |c_{x_r} α_p|`.
* **`rank_sub_phase_sitePoly`**: rank average vs. uniform-phase average of a site polynomial.
* **`rank_sub_gauss_sitePoly`**: rank average vs. the Gaussian (prime-covariance) average —
  the full step (2), rank → uniform phases → Gaussian, with both explicit errors.
-/

open Finset MeasureTheory
open MellinAveraging.SAO MellinAveraging.PrimeNoise MellinAveraging.CorrelatedDiag

namespace MellinAveraging.WhiteNoiseLimit

noncomputable section

variable {S : Finset ℕ}

lemma IsPhasePoly.mono {f : (S → ℝ) → ℂ} {d d' : ℕ} {N N' : ℝ} (hf : IsPhasePoly S f d N)
    (hd : d ≤ d') (hN : N ≤ N') : IsPhasePoly S f d' N' := by
  obtain ⟨J, T, c, ν, h1, h2, h3⟩ := hf
  exact ⟨J, T, c, ν, fun j hj => (h1 j hj).trans hd, h2.trans hN, h3⟩

lemma IsPhasePoly.zero (S : Finset ℕ) : IsPhasePoly S (fun _ => 0) 0 0 := by
  refine ⟨Empty, ∅, fun _ => 0, fun _ _ => 0, fun j hj => absurd hj (Finset.notMem_empty j),
    by simp, fun θ => by simp [phasePoly]⟩

lemma IsPhasePoly.add {f g : (S → ℝ) → ℂ} {d₁ d₂ : ℕ} {N₁ N₂ : ℝ}
    (hf : IsPhasePoly S f d₁ N₁) (hg : IsPhasePoly S g d₂ N₂) :
    IsPhasePoly S (fun θ => f θ + g θ) (max d₁ d₂) (N₁ + N₂) := by
  obtain ⟨J₁, T₁, c₁, ν₁, hd₁, hN₁, hf⟩ := hf
  obtain ⟨J₂, T₂, c₂, ν₂, hd₂, hN₂, hg⟩ := hg
  refine ⟨J₁ ⊕ J₂, T₁.disjSum T₂, Sum.elim c₁ c₂, Sum.elim ν₁ ν₂, ?_, ?_, ?_⟩
  · intro j hj
    rcases j with j | j
    · rw [Finset.inl_mem_disjSum] at hj
      exact (hd₁ j hj).trans (le_max_left _ _)
    · rw [Finset.inr_mem_disjSum] at hj
      exact (hd₂ j hj).trans (le_max_right _ _)
  · rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    linarith
  · intro θ
    show f θ + g θ = _
    rw [hf, hg]
    unfold phasePoly
    rw [Finset.sum_disjSum]
    rfl

lemma IsPhasePoly.const_mul {f : (S → ℝ) → ℂ} {d : ℕ} {N : ℝ} (hf : IsPhasePoly S f d N)
    (a : ℂ) : IsPhasePoly S (fun θ => a * f θ) d (‖a‖ * N) := by
  obtain ⟨J, T, c, ν, hd, hN, hf⟩ := hf
  refine ⟨J, T, fun j => a * c j, ν, hd, ?_, ?_⟩
  · simp_rw [norm_mul]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hN (norm_nonneg _)
  · intro θ
    show a * f θ = _
    rw [hf]
    unfold phasePoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

lemma IsPhasePoly.sum {ι : Type*} (s : Finset ι) {f : ι → (S → ℝ) → ℂ} {d : ℕ} {N : ι → ℝ}
    (hf : ∀ i ∈ s, IsPhasePoly S (f i) d (N i)) :
    IsPhasePoly S (fun θ => ∑ i ∈ s, f i θ) d (∑ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPhasePoly.mono (IsPhasePoly.zero S) (Nat.zero_le d) le_rfl
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have := IsPhasePoly.add h1 h2
    rw [max_self] at this
    simp only [Finset.sum_insert hi]
    exact this

lemma IsPhasePoly.prod_fin : ∀ (k : ℕ) {f : Fin k → (S → ℝ) → ℂ} {N : Fin k → ℝ},
    (∀ r, IsPhasePoly S (f r) 1 (N r)) →
      IsPhasePoly S (fun θ => ∏ r, f r θ) k (∏ r, N r)
  | 0, f, N, _ => by simpa using IsPhasePoly.one S
  | k + 1, f, N, hf => by
    have h1 := hf 0
    have h2 := IsPhasePoly.prod_fin k (f := fun r => f r.succ) (N := fun r => N r.succ)
      fun r => hf r.succ
    have := PrimeNoise.IsPhasePoly.mul h1 h2
    simp only [Fin.prod_univ_succ]
    exact IsPhasePoly.mono this (by omega) le_rfl

variable (Ω Q : ℝ) (S) {L : ℕ}

lemma aQ_eq_cos_sum (θ : S → ℝ) (i : Fin L) :
    aQ Ω Q S θ i = ∑ p : S, (cSite i * amp Ω p) * Real.cos (θ p + omega Ω Q p * ySite i) := by
  unfold aQ PhaseWick.V0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [add_comm (omega Ω Q p * ySite i)]
  ring

/-- `a_i(θ)` is a polynomial of degree one in the phase factors. -/
lemma isPhasePoly_aQ (i : Fin L) :
    IsPhasePoly S (fun θ => ((aQ Ω Q S θ i : ℝ) : ℂ)) 1 (∑ p : S, |cSite i * amp Ω p|) := by
  have h := IsPhasePoly.cos_sum (S := S) (fun p => cSite i * amp Ω p)
    (fun p => omega Ω Q p * ySite i)
  refine (show (fun θ : S → ℝ => ((aQ Ω Q S θ i : ℝ) : ℂ)) = _ from ?_) ▸ h
  funext θ
  rw [aQ_eq_cos_sum]

/-- The `ℓ¹`-norm bound of a site polynomial in the phase factors. -/
def siteNorm (w : (k : ℕ) → (Fin k → Fin L) → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1), ∑ x : Fin k → Fin L, |w k x| * ∏ r, ∑ p : S, |cSite (x r) * amp Ω p|

/-- **A site polynomial of degree `≤ m` is a phase polynomial of degree `≤ m`.** -/
theorem isPhasePoly_sitePoly (w : (k : ℕ) → (Fin k → Fin L) → ℝ) (m : ℕ) :
    IsPhasePoly S (fun θ => ((sitePoly w m (aQ Ω Q S θ) : ℝ) : ℂ)) m (siteNorm S Ω w m) := by
  have hk : ∀ k ∈ range (m + 1), IsPhasePoly S
      (fun θ => ∑ x : Fin k → Fin L, ((w k x : ℝ) : ℂ) * ∏ r, ((aQ Ω Q S θ (x r) : ℝ) : ℂ)) m
      (∑ x : Fin k → Fin L, |w k x| * ∏ r, ∑ p : S, |cSite (x r) * amp Ω p|) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine IsPhasePoly.sum _ fun x _ => ?_
    have hprod := IsPhasePoly.prod_fin k (f := fun r θ => ((aQ Ω Q S θ (x r) : ℝ) : ℂ))
      (N := fun r => ∑ p : S, |cSite (x r) * amp Ω p|) fun r => isPhasePoly_aQ S Ω Q (x r)
    have := IsPhasePoly.const_mul hprod ((w k x : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact IsPhasePoly.mono this hkm le_rfl
  have := IsPhasePoly.sum (range (m + 1)) hk
  refine (show (fun θ : S → ℝ => ((sitePoly w m (aQ Ω Q S θ) : ℝ) : ℂ)) = _ from ?_) ▸ this
  funext θ
  unfold sitePoly
  push_cast
  rfl

/-- **Step (2a): rank average = uniform-phase average for a site polynomial.** For `Q = 2^k`,
primes in `(Q, eQ]`, a window of length `W > 0` and a site polynomial of degree `≤ m`, the rank
average (phases `θ_p = ω_p y'`) differs from the uniform-phase average by at most
`siteNorm · 4(eQ)^m/(WΩ)`. -/
theorem rank_sub_phase_sitePoly {Ω : ℝ} (hΩ : 0 < Ω) {k : ℕ} (hk : 1 ≤ k)
    (hS : ∀ p ∈ S, p.Prime) (hSQ : ∀ p ∈ S, 2 ^ k < p ∧ (p : ℝ) ≤ Real.exp 1 * 2 ^ k)
    (w : (k : ℕ) → (Fin k → Fin L) → ℝ) (m : ℕ) {W : ℝ} (hW : 0 < W) (y₀ : ℝ) :
    |W⁻¹ * (∫ y' in y₀..y₀ + W,
        sitePoly w m (aQ Ω (2 ^ k) S (fun p => omega Ω (2 ^ k) p * y'))) -
      ∫ θ, sitePoly w m (aQ Ω (2 ^ k) S θ) ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure)| ≤
      siteNorm S Ω w m * (4 * (Real.exp 1 * 2 ^ k) ^ m / (W * Ω)) := by
  obtain ⟨J, T, c, ν, hdeg, hN, hrep⟩ := isPhasePoly_sitePoly S Ω (2 ^ k) w m (L := L)
  have h := rank_average_phasePoly hΩ hk hS hSQ T c ν hdeg hW y₀
  simp_rw [← hrep] at h
  rw [intervalIntegral.integral_ofReal, integral_complex_ofReal] at h
  have h' : |W⁻¹ * (∫ y' in y₀..y₀ + W,
        sitePoly w m (aQ Ω (2 ^ k) S (fun p => omega Ω (2 ^ k) p * y'))) -
      ∫ θ, sitePoly w m (aQ Ω (2 ^ k) S θ) ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure)| ≤
      (∑ j ∈ T, ‖c j‖) * (4 * (Real.exp 1 * 2 ^ k) ^ m / (W * Ω)) := by
    refine le_of_eq_of_le ?_ h
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  exact h'.trans (mul_le_mul_of_nonneg_right hN (by positivity))

/-- **Step (2): rank average → uniform phases → Gaussian (prime covariance)**, for a site
polynomial of degree `≤ m`, with both explicit errors. -/
theorem rank_sub_gauss_sitePoly {Ω : ℝ} (hΩ : 0 < Ω) {k : ℕ} (hk : 1 ≤ k)
    (hS : ∀ p ∈ S, p.Prime) (hSQ : ∀ p ∈ S, 2 ^ k < p ∧ (p : ℝ) ≤ Real.exp 1 * 2 ^ k)
    {A : ℝ} (hA : ∀ p : S, amp Ω p ^ 2 ≤ A)
    (w : (k : ℕ) → (Fin k → Fin L) → ℝ) (m : ℕ) {W : ℝ} (hW : 0 < W) (y₀ : ℝ) :
    |W⁻¹ * (∫ y' in y₀..y₀ + W,
        sitePoly w m (aQ Ω (2 ^ k) S (fun p => omega Ω (2 ^ k) p * y'))) -
      ∫ g, sitePoly w m (fun i => ∑ l, primeM Ω (2 ^ k) S (L := L) i l * g l)
        ∂(stdGauss (S × Bool))| ≤
      siteNorm S Ω w m * (4 * (Real.exp 1 * 2 ^ k) ^ m / (W * Ω)) +
        ∑ j ∈ range (m + 1), ∑ x : Fin j → Fin L, |w j x| * wickErr Ω S A x := by
  have h1 := rank_sub_phase_sitePoly S hΩ hk hS hSQ w m hW y₀
  have h2 := phase_sub_gauss_sitePoly_le Ω (2 ^ k) S hA w m (L := L)
  have := abs_sub_le (W⁻¹ * (∫ y' in y₀..y₀ + W,
        sitePoly w m (aQ Ω (2 ^ k) S (fun p => omega Ω (2 ^ k) p * y'))))
    (∫ θ, sitePoly w m (aQ Ω (2 ^ k) S θ) ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure))
    (∫ g, sitePoly w m (fun i => ∑ l, primeM Ω (2 ^ k) S (L := L) i l * g l)
        ∂(stdGauss (S × Bool)))
  linarith

end

end MellinAveraging.WhiteNoiseLimit

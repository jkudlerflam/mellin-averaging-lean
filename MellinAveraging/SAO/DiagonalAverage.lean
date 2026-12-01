import Mathlib
import MellinAveraging.SAO.PathExpansion
import MellinAveraging.SAO.GaussianMoments

/-!
# Averaging the path expansion over an independent random diagonal

Step (2) of the moment-method route (§4.1: deterministic off-diagonal, random diagonal of mean
`0` and variance `2`).

* `mom`, `HasAllMoments`; `integral_prod_pow_pi` — moments of independent coordinates factorize.
* `integral_trace_tridiag_pow` — for independent diagonal entries `a_i ~ ν_i` (product measure)
  `E Tr G^k = ∑_{closed Motzkin p} hopWt(p) ∏_i E[a_i^{n_i(p)}]`, exactly.
* `integral_prod_trace_tridiag_pow` — `E ∏_c Tr G^{k_c}` likewise, with `n_i = ∑_c n_i(p_c)`.
* `integral_trace_tridiag_pow_of_iIndepFun` — the same for independent random variables on an
  arbitrary probability space.
* `integral_trace_tridiag_pow_joint` — for an arbitrary (dependent) joint law `P` of the diagonal,
  e.g. the phase average of the prime potential: `E_P Tr G^k = ∑_p hopWt(p) E_P[∏_i a_i^{n_i(p)}]`;
  `abs_integral_trace_tridiag_pow_sub_le` — two joint laws differ by at most
  `∑_p |hopWt(p)| |ΔE[a^{n(p)}]|`; `sum_flatCount_le`, `integral_trace_tridiag_pow_eq_of_joint_moments`
  — equal joint moments of total degree `≤ k` give equal `E Tr G^k`.
* `integral_trace_tridiag_pow_centered` — centred diagonal: paths with a single flat step at
  some site drop out.
* `integral_trace_tridiag_pow_even` — symmetric diagonal: only paths whose flat steps come in
  pairs at every site survive.
* `integral_trace_tridiag_pow_eq_of_moments` — two diagonal laws with equal moments up to order
  `k` give the same `E Tr G^k`.
* `integral_trace_tridiag_pow_gaussian` — Gaussian diagonal `N(0, v)`: a site with `2j` flat
  steps contributes `v^j (2j-1)!!` (moments from `MellinAveraging.SAO.GaussianMoments`).
-/

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Nat

namespace MellinAveraging.SAO

noncomputable section

variable {L : ℕ}

/-- The `n`-th moment `∫ x^n dν` of a law `ν` on `ℝ`. -/
def mom (ν : Measure ℝ) (n : ℕ) : ℝ := ∫ x, x ^ n ∂ν

/-- `ν` has finite moments of all orders. -/
def HasAllMoments (ν : Measure ℝ) : Prop := ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) ν

section Product

variable (ν : Fin L → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]

lemma integrable_prod_pow_pi (hν : ∀ i, HasAllMoments (ν i)) (n : Fin L → ℕ) :
    Integrable (fun a : Fin L → ℝ => ∏ i, a i ^ n i) (Measure.pi ν) :=
  Integrable.fintype_prod (f := fun i (x : ℝ) => x ^ n i) fun i => hν i (n i)

lemma integral_prod_pow_pi (n : Fin L → ℕ) :
    ∫ a, ∏ i, a i ^ n i ∂(Measure.pi ν) = ∏ i, mom (ν i) (n i) :=
  integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => x ^ n i)

/-- **Average of the path expansion** over independent diagonal entries `a_i ~ ν_i`:
`E Tr G^k = ∑_{closed Motzkin p} hopWt(p) ∏_i E[a_i^{n_i(p)}]`, with `n_i(p)` the number of flat
steps of `p` at the site `i`. -/
theorem integral_trace_tridiag_pow (hν : ∀ i, HasAllMoments (ν i)) (b : ℕ → ℝ) (k : ℕ) :
    ∫ a, trace ((tridiag a b) ^ k) ∂(Measure.pi ν) =
      ∑ p ∈ closedMotzkin L k, hopWt b p * ∏ i, mom (ν i) (flatCount p i) := by
  simp_rw [trace_tridiag_pow_eq]
  rw [integral_finsetSum _ fun p _ => (integrable_prod_pow_pi ν hν _).const_mul _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, integral_prod_pow_pi]

/-- **Average of a product of traces** (several boundaries): the flat counts of the loops add,
`E ∏_c Tr G^{k_c} = ∑_{(p_c)} (∏_c hopWt(p_c)) ∏_i E[a_i^{∑_c n_i(p_c)}]`. -/
theorem integral_prod_trace_tridiag_pow (hν : ∀ i, HasAllMoments (ν i)) (b : ℕ → ℝ) {m : ℕ}
    (k : Fin m → ℕ) :
    ∫ a, ∏ c, trace ((tridiag a b) ^ k c) ∂(Measure.pi ν) =
      ∑ P ∈ Fintype.piFinset fun c => closedMotzkin L (k c),
        (∏ c, hopWt b (P c)) * ∏ i, mom (ν i) (∑ c, flatCount (P c) i) := by
  simp_rw [prod_trace_tridiag_pow]
  rw [integral_finsetSum _ fun P _ => (integrable_prod_pow_pi ν hν _).const_mul _]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [integral_const_mul, integral_prod_pow_pi]

/-- **Centred diagonal**: paths with a single flat step at some site do not contribute. -/
theorem integral_trace_tridiag_pow_centered (hν : ∀ i, HasAllMoments (ν i))
    (hc : ∀ i, mom (ν i) 1 = 0) (b : ℕ → ℝ) (k : ℕ) :
    ∫ a, trace ((tridiag a b) ^ k) ∂(Measure.pi ν) =
      ∑ p ∈ (closedMotzkin L k).filter (fun p => ∀ i, flatCount p i ≠ 1),
        hopWt b p * ∏ i, mom (ν i) (flatCount p i) := by
  rw [integral_trace_tridiag_pow ν hν, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rfl
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hc]), mul_zero]

/-- **Symmetric diagonal** (all odd moments vanish, e.g. Gaussian): only paths whose flat steps
come in pairs at every site contribute. -/
theorem integral_trace_tridiag_pow_even (hν : ∀ i, HasAllMoments (ν i))
    (hodd : ∀ i j, mom (ν i) (2 * j + 1) = 0) (b : ℕ → ℝ) (k : ℕ) :
    ∫ a, trace ((tridiag a b) ^ k) ∂(Measure.pi ν) =
      ∑ p ∈ (closedMotzkin L k).filter (fun p => ∀ i, Even (flatCount p i)),
        hopWt b p * ∏ i, mom (ν i) (flatCount p i) := by
  rw [integral_trace_tridiag_pow ν hν, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rfl
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hj, hodd]), mul_zero]

/-- **Moment matching**: two diagonal laws with the same moments up to order `k` give the same
averaged trace `E Tr G^k` (a path of length `k` has at most `k` flat steps at a site). -/
theorem integral_trace_tridiag_pow_eq_of_moments (ν' : Fin L → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν' i)] (hν : ∀ i, HasAllMoments (ν i))
    (hν' : ∀ i, HasAllMoments (ν' i)) {k : ℕ} (hmom : ∀ i, ∀ n ≤ k, mom (ν i) n = mom (ν' i) n)
    (b : ℕ → ℝ) :
    ∫ a, trace ((tridiag a b) ^ k) ∂(Measure.pi ν) =
      ∫ a, trace ((tridiag a b) ^ k) ∂(Measure.pi ν') := by
  rw [integral_trace_tridiag_pow ν hν, integral_trace_tridiag_pow ν' hν']
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun i _ => hmom i _ (flatCount_le p i)

end Product



section JointLaw

/-- **Arbitrary joint law of the diagonal** (not necessarily independent, e.g. the uniform-phase
or rank average of the prime potential): `E Tr G^k = ∑_{closed Motzkin p} hopWt(p) E[∏_i a_i^{n_i(p)}]`,
so `E Tr G^k` only sees the joint moments of total degree `∑_i n_i(p) ≤ k`. -/
theorem integral_trace_tridiag_pow_joint (P : Measure (Fin L → ℝ))
    (hP : ∀ n : Fin L → ℕ, Integrable (fun a : Fin L → ℝ => ∏ i, a i ^ n i) P)
    (b : ℕ → ℝ) (k : ℕ) :
    ∫ a, trace ((tridiag a b) ^ k) ∂P =
      ∑ p ∈ closedMotzkin L k, hopWt b p * ∫ a, ∏ i, a i ^ flatCount p i ∂P := by
  simp_rw [trace_tridiag_pow_eq]
  rw [integral_finsetSum _ fun p _ => (hP _).const_mul _]
  exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _

/-- **Comparison of two diagonal laws through their joint moments**:
`|E_P Tr G^k - E_Q Tr G^k| ≤ ∑_p |hopWt(p)| |E_P[a^{n(p)}] - E_Q[a^{n(p)}]|`. -/
theorem abs_integral_trace_tridiag_pow_sub_le (P Q : Measure (Fin L → ℝ))
    (hP : ∀ n : Fin L → ℕ, Integrable (fun a : Fin L → ℝ => ∏ i, a i ^ n i) P)
    (hQ : ∀ n : Fin L → ℕ, Integrable (fun a : Fin L → ℝ => ∏ i, a i ^ n i) Q)
    (b : ℕ → ℝ) (k : ℕ) :
    |∫ a, trace ((tridiag a b) ^ k) ∂P - ∫ a, trace ((tridiag a b) ^ k) ∂Q| ≤
      ∑ p ∈ closedMotzkin L k, |hopWt b p| *
        |∫ a, ∏ i, a i ^ flatCount p i ∂P - ∫ a, ∏ i, a i ^ flatCount p i ∂Q| := by
  rw [integral_trace_tridiag_pow_joint P hP, integral_trace_tridiag_pow_joint Q hQ,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_sub, abs_mul]

/-- Total degree of the monomial attached to a path: the number of its flat steps, `≤ k`. -/
lemma sum_flatCount_le {k : ℕ} (p : Fin (k + 1) → Fin L) : ∑ i, flatCount p i ≤ k := by
  unfold flatCount
  calc ∑ i, #{t : Fin k | p t.castSucc = i ∧ p t.succ = i}
      ≤ ∑ i, #{t : Fin k | p t.castSucc = i} :=
        Finset.sum_le_sum fun i _ => Finset.card_le_card fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.1
    _ = k := by
        rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
        simp

/-- **Joint-moment matching**: if two joint laws of the diagonal have the same moments of total
degree `≤ k`, they give the same `E Tr G^k`. -/
theorem integral_trace_tridiag_pow_eq_of_joint_moments (P Q : Measure (Fin L → ℝ))
    (hP : ∀ n : Fin L → ℕ, Integrable (fun a : Fin L → ℝ => ∏ i, a i ^ n i) P)
    (hQ : ∀ n : Fin L → ℕ, Integrable (fun a : Fin L → ℝ => ∏ i, a i ^ n i) Q)
    {k : ℕ} (hmom : ∀ n : Fin L → ℕ, ∑ i, n i ≤ k →
      ∫ a, ∏ i, a i ^ n i ∂P = ∫ a, ∏ i, a i ^ n i ∂Q) (b : ℕ → ℝ) :
    ∫ a, trace ((tridiag a b) ^ k) ∂P = ∫ a, trace ((tridiag a b) ^ k) ∂Q := by
  rw [integral_trace_tridiag_pow_joint P hP, integral_trace_tridiag_pow_joint Q hQ]
  exact Finset.sum_congr rfl fun p _ => by rw [hmom _ (sum_flatCount_le p)]

end JointLaw

section RandomVariables

/-- **Average over independent random diagonal entries** on an arbitrary probability space:
for independent `X_i` with finite moments of all orders,
`E Tr G(X)^k = ∑_{closed Motzkin p} hopWt(p) ∏_i E[X_i^{n_i(p)}]`. -/
theorem integral_trace_tridiag_pow_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin L → Ω → ℝ} (hX : iIndepFun X μ)
    (hXm : ∀ i, AEMeasurable (X i) μ) (hmom : ∀ i (n : ℕ), Integrable (fun ω => X i ω ^ n) μ)
    (b : ℕ → ℝ) (k : ℕ) :
    ∫ ω, trace ((tridiag (fun i => X i ω) b) ^ k) ∂μ =
      ∑ p ∈ closedMotzkin L k, hopWt b p * ∏ i, ∫ ω, X i ω ^ flatCount p i ∂μ := by
  set Φ : Ω → (Fin L → ℝ) := fun ω i => X i ω with hΦdef
  have hΦ : AEMeasurable Φ μ := AEMeasurable.of_eval hXm
  have hmap : μ.map Φ = Measure.pi (fun i => μ.map (X i)) := hX.map_fun_eq_pi_map hXm
  set F : (Fin L → ℝ) → ℝ := fun a => trace ((tridiag a b) ^ k) with hFdef
  have hFeq : F = fun a => ∑ p ∈ closedMotzkin L k, hopWt b p * ∏ i, a i ^ flatCount p i :=
    funext fun a => trace_tridiag_pow_eq a b k
  have hF : Continuous F := by rw [hFeq]; fun_prop
  have h1 : ∫ ω, F (Φ ω) ∂μ = ∫ a, F a ∂(μ.map Φ) :=
    (integral_map hΦ hF.aestronglyMeasurable).symm
  have hcont : ∀ n : ℕ, Continuous fun x : ℝ => x ^ n := fun n => continuous_pow n
  have hν : ∀ i, HasAllMoments (μ.map (X i)) := fun i n =>
    (integrable_map_measure (hcont n).aestronglyMeasurable (hXm i)).mpr (hmom i n)
  have h2 : ∀ i n, mom (μ.map (X i)) n = ∫ ω, X i ω ^ n ∂μ := fun i n =>
    integral_map (hXm i) (hcont n).aestronglyMeasurable
  change ∫ ω, F (Φ ω) ∂μ = _
  rw [h1, hmap, hFdef, integral_trace_tridiag_pow _ hν]
  simp_rw [h2]

end RandomVariables

section Gaussian

lemma hasAllMoments_gaussianReal (v : ℝ≥0) : HasAllMoments (gaussianReal 0 v) :=
  integrable_pow_gaussianReal v

lemma mom_gaussianReal_odd (v : ℝ≥0) (j : ℕ) : mom (gaussianReal 0 v) (2 * j + 1) = 0 :=
  integral_pow_odd_gaussianReal v j

/-- Gaussian moment of an even order `n`: `v^{n/2} (n-1)!!`. -/
lemma mom_gaussianReal_of_even (v : ℝ≥0) {n : ℕ} (hn : Even n) :
    mom (gaussianReal 0 v) n = (v : ℝ) ^ (n / 2) * ((n - 1)‼ : ℕ) := by
  obtain ⟨j, rfl⟩ := hn
  rw [show j + j = 2 * j by ring, mom, integral_pow_even_gaussianReal]
  congr 2
  omega

/-- **Gaussian diagonal of variance `v`** (the paper takes `v = 2`): only paths whose flat steps
pair up at every site survive, and a site with `2j` flat steps contributes `v^j (2j-1)!!`
(the number of ways to pair them up, times `v^j`). -/
theorem integral_trace_tridiag_pow_gaussian (v : ℝ≥0) (b : ℕ → ℝ) (k : ℕ) :
    ∫ a, trace ((tridiag a b) ^ k) ∂(Measure.pi fun _ : Fin L => gaussianReal 0 v) =
      ∑ p ∈ (closedMotzkin L k).filter (fun p => ∀ i, Even (flatCount p i)),
        hopWt b p * ∏ i, (v : ℝ) ^ (flatCount p i / 2) * ((flatCount p i - 1)‼ : ℕ) := by
  rw [integral_trace_tridiag_pow_even _ (fun _ => hasAllMoments_gaussianReal v)
    (fun _ j => mom_gaussianReal_odd v j)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter] at hp
  congr 1
  exact Finset.prod_congr rfl fun i _ => mom_gaussianReal_of_even v (hp.2 i)

end Gaussian

end

end MellinAveraging.SAO

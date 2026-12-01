import Mathlib
import MellinAveraging.SAO.DiagonalAverage

/-!
# Random bonds: the exact path-sum form of `E Tr G^k` (input I5′, PROOF_I5prime.md §2)

For the tridiagonal matrix `G = tridiag(a; b)` with **independent random diagonal and bond
entries**, `E Tr G^k` (and `E Π_c Tr G^{k_c}`) is a sum over closed Motzkin paths `p` of
`Π_j E[b_j^{N_j(p)}] · Π_i E[a_i^{n_i(p)}]`, where `N_j(p)` is the number of steps of `p` across
the bond `j` (`bondCount`) and `n_i(p)` the number of flat steps at `i` (`flatCount`). Hence two
bond laws `ν, ν'` (same diagonal law) differ, path by path, only through the bond moments:

    E_ν Tr G^k - E_ν' Tr G^k = Σ_p Π_i E a_i^{n_i(p)} · (Π_j m_ν(j, N_j(p)) - Π_j m_ν'(j, N_j(p))).

This is the exact identity (2.2) behind the comparison of the Gaussian-bond model
(`b_j = μ_j + s_j r_j`) with the Dumitriu–Edelman model (`b_j = χ_{2j}/√2`), whose first two
moments agree, so `Π_j m_ν / Π_j m_ν' = Π_j ρ_j(N_j)` with `ρ_j(0) = ρ_j(1) = ρ_j(2) = 1`.

* `stepBond`, `bondCount`: the bond crossed by a non-flat step and the crossing counts.
* `hopWt_eq_prod_bondCount`: `hopWt b p = Π_j b_j^{N_j(p)}` on Motzkin paths.
* `extBond`: bond weights `Fin L → ℝ` extended by `0` to `ℕ`.
* **`integral_trace_tridiag_pow_randomBond`**, **`integral_prod_trace_tridiag_pow_randomBond`**.
* **`integral_prod_trace_sub_randomBond`**: the comparison identity.
-/

open Finset Matrix MeasureTheory

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

variable {L : ℕ}

/-- The bond crossed by the step `t` of `p` (meaningful for non-flat steps of Motzkin paths). -/
def stepBond {k : ℕ} (p : Fin (k + 1) → Fin L) (t : Fin k) : ℕ :=
  min (p t.castSucc : ℕ) (p t.succ)

lemma stepBond_lt {k : ℕ} (p : Fin (k + 1) → Fin L) (t : Fin k) : stepBond p t < L :=
  lt_of_le_of_lt (min_le_left _ _) (p t.castSucc).isLt

/-- Number of steps of `p` across the bond `j` (joining the sites `j` and `j+1`). -/
def bondCount {k : ℕ} (p : Fin (k + 1) → Fin L) (j : Fin L) : ℕ :=
  #{t : Fin k | p t.castSucc ≠ p t.succ ∧ stepBond p t = j}

/-- The indicator `1[j < x]` in `ZMod 2`. -/
def aboveInd (j : ℕ) (x : ℕ) : ZMod 2 := if j < x then 1 else 0

lemma crossing_indicator {k : ℕ} {p : Fin (k + 1) → Fin L} (hp : IsMotzkin p) (j : Fin L)
    (t : Fin k) :
    (if p t.castSucc ≠ p t.succ ∧ stepBond p t = j then (1 : ZMod 2) else 0) =
      aboveInd j (p t.succ) - aboveInd j (p t.castSucc) := by
  have h1 := hp t
  unfold aboveInd stepBond
  simp only [ne_eq, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **Closed paths cross every bond an even number of times** (Lemma 2.1). -/
theorem even_bondCount {k : ℕ} {p : Fin (k + 1) → Fin L} (hp : IsMotzkin p)
    (hclosed : p 0 = p (Fin.last k)) (j : Fin L) : Even (bondCount p j) := by
  rw [← ZMod.natCast_eq_zero_iff_even, bondCount, Finset.natCast_card_filter]
  simp_rw [crossing_indicator hp j]
  set q : ℕ → ZMod 2 := fun t => if h : t < k + 1 then aboveInd j (p ⟨t, h⟩) else 0 with hq
  have hsum : ∑ t : Fin k, (aboveInd j (p t.succ) - aboveInd j (p t.castSucc)) =
      ∑ t ∈ range k, (q (t + 1) - q t) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => q (t + 1) - q t) k]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : (t : ℕ) + 1 < k + 1 := by omega
    have h2 : (t : ℕ) < k + 1 := by omega
    simp only [hq, dif_pos h1, dif_pos h2]
    rfl
  rw [hsum, Finset.sum_range_sub]
  simp only [hq, dif_pos (Nat.lt_succ_self k), dif_pos (Nat.succ_pos k)]
  have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [this, ← hclosed]
  have : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
  rw [this, sub_self]

/-- Bond weights `Fin L → ℝ` extended by `0` to all of `ℕ`. -/
def extBond (b : Fin L → ℝ) (j : ℕ) : ℝ := if h : j < L then b ⟨j, h⟩ else 0

lemma hopStep_eq_stepBond {k : ℕ} {p : Fin (k + 1) → Fin L} (hp : IsMotzkin p) (b : Fin L → ℝ)
    (t : Fin k) (hne : p t.castSucc ≠ p t.succ) :
    hopStep (extBond b) (p t.castSucc) (p t.succ) = b ⟨stepBond p t, stepBond_lt p t⟩ := by
  have h1 := hp t
  have hne' : (p t.castSucc : ℕ) ≠ p t.succ := fun h => hne (Fin.ext h)
  unfold hopStep
  by_cases ha : (p t.succ : ℕ) = p t.castSucc + 1
  · rw [if_pos ha]
    unfold extBond
    rw [dif_pos (p t.castSucc).isLt]
    congr 1
    ext
    simp only [stepBond]
    omega
  · rw [if_neg ha]
    have hb : (p t.castSucc : ℕ) = p t.succ + 1 := by omega
    rw [if_pos hb]
    unfold extBond
    rw [dif_pos (p t.succ).isLt]
    congr 1
    ext
    simp only [stepBond]
    omega

/-- **Bond factorization of the hopping weight**: on a Motzkin path
`hopWt b p = Π_j b_j^{N_j(p)}`. -/
theorem hopWt_eq_prod_bondCount {k : ℕ} {p : Fin (k + 1) → Fin L} (hp : IsMotzkin p)
    (b : Fin L → ℝ) : hopWt (extBond b) p = ∏ j, b j ^ bondCount p j := by
  unfold hopWt
  have h1 : ∀ t : Fin k, (if p t.castSucc = p t.succ then (1 : ℝ) else
      hopStep (extBond b) (p t.castSucc) (p t.succ)) =
      if p t.castSucc ≠ p t.succ then b ⟨stepBond p t, stepBond_lt p t⟩ else 1 := by
    intro t
    by_cases h : p t.castSucc = p t.succ
    · simp [h]
    · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true]
      exact hopStep_eq_stepBond hp b t h
  simp_rw [h1]
  rw [← Finset.prod_filter]
  rw [← Finset.prod_fiberwise (s := ({t : Fin k | p t.castSucc ≠ p t.succ} : Finset (Fin k)))
    (g := fun t => (⟨stepBond p t, stepBond_lt p t⟩ : Fin L))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.filter_filter]
  have : ∀ t ∈ ({t : Fin k | p t.castSucc ≠ p t.succ ∧
      (⟨stepBond p t, stepBond_lt p t⟩ : Fin L) = j} : Finset (Fin k)),
      b ⟨stepBond p t, stepBond_lt p t⟩ = b j := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [ht.2]
  rw [Finset.prod_congr rfl this, Finset.prod_const]
  congr 1

/-- `Tr G^k` for bond weights `b : Fin L → ℝ`: a polynomial in the entries,
`Σ_p Π_j b_j^{N_j(p)} Π_i a_i^{n_i(p)}`. -/
theorem trace_tridiag_pow_bond (a b : Fin L → ℝ) (k : ℕ) :
    trace ((tridiag a (extBond b)) ^ k) =
      ∑ p ∈ closedMotzkin L k, (∏ j, b j ^ bondCount p j) * ∏ i, a i ^ flatCount p i := by
  rw [trace_tridiag_pow_eq]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hm : IsMotzkin p := (Finset.mem_filter.mp hp).2.2
  rw [hopWt_eq_prod_bondCount hm]

/-! ### Independent random diagonal and bonds -/

section Random

variable (η ν : Fin L → Measure ℝ) [∀ i, IsProbabilityMeasure (η i)]
  [∀ i, IsProbabilityMeasure (ν i)]

/-- The joint law of the diagonal (`Sum.inl`) and the bonds (`Sum.inr`), all independent. -/
noncomputable def jointLaw : Measure (Fin L ⊕ Fin L → ℝ) :=
  Measure.pi (Sum.elim η ν)

instance instProbSumElim (s : Fin L ⊕ Fin L) : IsProbabilityMeasure (Sum.elim η ν s) := by
  rcases s with i | i
  · simp only [Sum.elim_inl]; infer_instance
  · simp only [Sum.elim_inr]; infer_instance

instance : IsProbabilityMeasure (jointLaw η ν) := by
  unfold jointLaw
  infer_instance

/-- The diagonal and bond coordinates of a joint configuration. -/
def diagOf (x : Fin L ⊕ Fin L → ℝ) (i : Fin L) : ℝ := x (Sum.inl i)

/-- The bond coordinates of a joint configuration. -/
def bondOf (x : Fin L ⊕ Fin L → ℝ) (j : Fin L) : ℝ := x (Sum.inr j)

lemma prod_pow_split (x : Fin L ⊕ Fin L → ℝ) (n N : Fin L → ℕ) :
    (∏ j, bondOf x j ^ N j) * ∏ i, diagOf x i ^ n i =
      ∏ s : Fin L ⊕ Fin L, x s ^ (Sum.elim n N s) := by
  rw [Fintype.prod_sum_type, mul_comm]
  rfl

lemma integrable_prod_pow_joint (hη : ∀ i, HasAllMoments (η i)) (hν : ∀ i, HasAllMoments (ν i))
    (n N : Fin L → ℕ) :
    Integrable (fun x => (∏ j, bondOf x j ^ N j) * ∏ i, diagOf x i ^ n i) (jointLaw η ν) := by
  simp_rw [prod_pow_split]
  unfold jointLaw
  refine Integrable.fintype_prod (f := fun s (y : ℝ) => y ^ (Sum.elim n N s)) fun s => ?_
  rcases s with i | i
  · exact hη i (n i)
  · exact hν i (N i)

lemma integral_prod_pow_joint (n N : Fin L → ℕ) :
    ∫ x, (∏ j, bondOf x j ^ N j) * ∏ i, diagOf x i ^ n i ∂(jointLaw η ν) =
      (∏ j, mom (ν j) (N j)) * ∏ i, mom (η i) (n i) := by
  simp_rw [prod_pow_split]
  unfold jointLaw
  rw [integral_fintype_prod_eq_prod (f := fun s (y : ℝ) => y ^ (Sum.elim n N s)),
    Fintype.prod_sum_type, mul_comm]
  rfl

/-- **`E Tr G^k` with independent random diagonal and bonds**:
`Σ_p Π_j E[b_j^{N_j(p)}] Π_i E[a_i^{n_i(p)}]`. -/
theorem integral_trace_tridiag_pow_randomBond (hη : ∀ i, HasAllMoments (η i))
    (hν : ∀ i, HasAllMoments (ν i)) (k : ℕ) :
    ∫ x, trace ((tridiag (diagOf x) (extBond (bondOf x))) ^ k) ∂(jointLaw η ν) =
      ∑ p ∈ closedMotzkin L k,
        (∏ j, mom (ν j) (bondCount p j)) * ∏ i, mom (η i) (flatCount p i) := by
  simp_rw [trace_tridiag_pow_bond]
  rw [integral_finsetSum _ fun p _ => integrable_prod_pow_joint η ν hη hν _ _]
  exact Finset.sum_congr rfl fun p _ => integral_prod_pow_joint η ν _ _

/-- Products of traces: `Π_c Tr G^{k_c}` as a polynomial in the entries. -/
theorem prod_trace_tridiag_pow_bond (a b : Fin L → ℝ) {m : ℕ} (k : Fin m → ℕ) :
    ∏ c, trace ((tridiag a (extBond b)) ^ k c) =
      ∑ P ∈ Fintype.piFinset fun c => closedMotzkin L (k c),
        (∏ j, b j ^ (∑ c, bondCount (P c) j)) * ∏ i, a i ^ (∑ c, flatCount (P c) i) := by
  rw [prod_trace_tridiag_pow]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hm : ∀ c, IsMotzkin (P c) := fun c =>
    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hP c)).2.2
  simp_rw [hopWt_eq_prod_bondCount (hm _)]
  rw [Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]

/-- **`E Π_c Tr G^{k_c}` with independent random diagonal and bonds** (several boundaries):
crossing and flat counts of the loops add. -/
theorem integral_prod_trace_tridiag_pow_randomBond (hη : ∀ i, HasAllMoments (η i))
    (hν : ∀ i, HasAllMoments (ν i)) {m : ℕ} (k : Fin m → ℕ) :
    ∫ x, ∏ c, trace ((tridiag (diagOf x) (extBond (bondOf x))) ^ k c) ∂(jointLaw η ν) =
      ∑ P ∈ Fintype.piFinset fun c => closedMotzkin L (k c),
        (∏ j, mom (ν j) (∑ c, bondCount (P c) j)) *
          ∏ i, mom (η i) (∑ c, flatCount (P c) i) := by
  simp_rw [prod_trace_tridiag_pow_bond]
  rw [integral_finsetSum _ fun P _ => integrable_prod_pow_joint η ν hη hν _ _]
  exact Finset.sum_congr rfl fun P _ => integral_prod_pow_joint η ν _ _

end Random

/-- **The comparison identity** (PROOF_I5prime.md (2.2), at fixed powers): two bond laws with the
same diagonal law differ, path by path, only through the bond moments. -/
theorem integral_prod_trace_sub_randomBond (η ν ν' : Fin L → Measure ℝ)
    [∀ i, IsProbabilityMeasure (η i)] [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] (hη : ∀ i, HasAllMoments (η i))
    (hν : ∀ i, HasAllMoments (ν i)) (hν' : ∀ i, HasAllMoments (ν' i)) {m : ℕ} (k : Fin m → ℕ) :
    (∫ x, ∏ c, trace ((tridiag (diagOf x) (extBond (bondOf x))) ^ k c) ∂(jointLaw η ν)) -
      ∫ x, ∏ c, trace ((tridiag (diagOf x) (extBond (bondOf x))) ^ k c) ∂(jointLaw η ν') =
      ∑ P ∈ Fintype.piFinset fun c => closedMotzkin L (k c),
        ((∏ j, mom (ν j) (∑ c, bondCount (P c) j)) -
          ∏ j, mom (ν' j) (∑ c, bondCount (P c) j)) *
          ∏ i, mom (η i) (∑ c, flatCount (P c) i) := by
  rw [integral_prod_trace_tridiag_pow_randomBond η ν hη hν,
    integral_prod_trace_tridiag_pow_randomBond η ν' hη hν', ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun P _ => by ring

end MellinAveraging.I5Compare

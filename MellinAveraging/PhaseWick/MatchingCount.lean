import Mathlib
import MellinAveraging.PhaseWick.Matching

/-!
# The number of perfect matchings

`card_matchings`: `#matchings(2m) = (2m - 1)!!`, the number of Wick pairings of `2m` factors;
`card_matchings_odd`: there are none for an odd number of factors.  This makes the constants in
the comparison theorems explicit: e.g. `#matchings(n) ≤ (n - 1)!!`.

Method: a fixed-point-free involution of `Fin n` is a permutation of cycle type `(2, 2, …, 2)`
(`isMatching_iff_cycleType`), and Mathlib counts permutations of a given cycle type.
-/

open Finset

namespace MellinAveraging.PhaseWick

lemma isMatching_iff_cycleType {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsMatching π ↔ π.cycleType = Multiset.replicate (n / 2) 2 ∧ 2 * (n / 2) = n := by
  constructor
  · intro h
    have hsq : π ^ 2 = 1 := by
      ext r
      simp [sq, h.apply_apply]
    have hsupp : π.support = univ := by
      ext r
      simp [Equiv.Perm.mem_support, h.apply_ne r]
    have hall : ∀ c ∈ π.cycleType, c = 2 := by
      intro c hc
      have h1 := Equiv.Perm.two_le_of_mem_cycleType hc
      have h2 : c ∣ 2 :=
        (Equiv.Perm.dvd_of_mem_cycleType hc).trans (orderOf_dvd_of_pow_eq_one hsq)
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    have hrep : π.cycleType = Multiset.replicate (Multiset.card π.cycleType) 2 :=
      Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    have hsum : π.cycleType.sum = n := by
      rw [Equiv.Perm.sum_cycleType, hsupp, card_univ, Fintype.card_fin]
    rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    refine ⟨?_, by omega⟩
    rw [hrep]
    congr 1
    omega
  · rintro ⟨hc, hn⟩
    have hsum : π.cycleType.sum = n := by
      rw [hc, Multiset.sum_replicate, smul_eq_mul]
      omega
    rw [Equiv.Perm.sum_cycleType] at hsum
    have hsupp : π.support = univ :=
      eq_univ_of_card _ (by rw [hsum, Fintype.card_fin])
    have hord : π ^ 2 = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, hc, Multiset.lcm_dvd]
      intro b hb
      rw [Multiset.eq_of_mem_replicate hb]
    intro r
    refine ⟨?_, ?_⟩
    · have := congrArg (fun g : Equiv.Perm (Fin n) => g r) hord
      simpa [sq] using this
    · have : r ∈ π.support := by rw [hsupp]; exact mem_univ r
      exact Equiv.Perm.mem_support.mp this

/-- **`#matchings(2m) = (2m-1)!!`**. -/
theorem card_matchings (m : ℕ) : #(matchings (2 * m)) = (2 * m - 1).doubleFactorial := by
  have hset : matchings (2 * m) =
      ({g | g.cycleType = Multiset.replicate m 2} : Finset (Equiv.Perm (Fin (2 * m)))) := by
    ext π
    simp only [matchings, mem_filter, mem_univ, true_and, isMatching_iff_cycleType]
    have : 2 * m / 2 = m := by omega
    rw [this]
    simp
  rw [hset, Equiv.Perm.card_of_cycleType, if_pos]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp only [Fintype.card_fin, Multiset.sum_replicate, smul_eq_mul, Multiset.prod_replicate,
        Multiset.toFinset_replicate, Multiset.count_replicate_self]
      rw [if_neg hm.ne', prod_singleton, show m * 2 = 2 * m by ring, Nat.sub_self,
        Nat.factorial_zero, one_mul]
      have hf : (2 * m).factorial = 2 ^ m * m.factorial * (2 * m - 1).doubleFactorial := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
          show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul,
          show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      have hc : Multiset.count 2 (Multiset.replicate m 2) = m := by simp
      rw [hc, hf, Nat.mul_div_cancel_left _ (by positivity)]
  · refine ⟨?_, fun a ha => by rw [Multiset.eq_of_mem_replicate ha]⟩
    rw [Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin]
    omega

/-- There are no perfect matchings of an odd number of factors. -/
theorem card_matchings_odd (m : ℕ) : #(matchings (2 * m + 1)) = 0 := by
  rw [card_eq_zero, matchings, filter_eq_empty_iff]
  intro π _ hπ
  have := (isMatching_iff_cycleType π).mp hπ
  omega

/-- `#matchings(n) ≤ (n - 1)!!` for every `n`. -/
theorem card_matchings_le (n : ℕ) : #(matchings n) ≤ (n - 1).doubleFactorial := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [card_matchings]
  · rw [card_matchings_odd]
    exact Nat.zero_le _

end MellinAveraging.PhaseWick

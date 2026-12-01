import Mathlib
import MellinAveraging.PhaseWick.Matching
import MellinAveraging.CorrelatedDiag.Isserlis

/-!
# The recursive Wick sum is the sum over perfect matchings

`wickRec` (pair the first point with each other point and recurse) equals the sum over perfect
matchings `π` of `Fin n` (`PhaseWick.matchings`) of `Π_{pairs r < π r} C(x_r, x_{π r})`. This
identifies the Gaussian moments of `Isserlis.lean` with the Wick sums of `MellinAveraging.PhaseWick`.

* `Glue.glue s σ`: the matching of `Fin (n+2)` pairing `0` with `s+1` and acting as `σ` on the
  remaining points (through the order embedding `emb s`); `glue_isMatching`, `glue_injective`,
  `exists_glue` (every matching with `π 0 = s+1` is a glue), `firsts_glue`.
* `matchSum_add_two`: the recursion of the matching sum; `wickRec_eq_matchSum`;
  `isserlis_matching`: `E[Π_r X_{x_r}] = Σ_π Π_{pairs} C`.
-/

open Finset
open MellinAveraging.PhaseWick

namespace MellinAveraging.CorrelatedDiag

/-- The Wick sum over perfect matchings: `Σ_π Π_{r < π r} C(x_r, x_{π r})`. -/
def matchSum {ι : Type*} (C : ι → ι → ℝ) {n : ℕ} (x : Fin n → ι) : ℝ :=
  ∑ π ∈ matchings n, ∏ r ∈ firsts π, C (x r) (x (π r))

namespace Glue

variable {n : ℕ} (s : Fin (n + 1))

/-- The order embedding of `Fin n` onto `Fin (n+2) \ {0, s+1}`. -/
def emb (r : Fin n) : Fin (n + 2) := (s.succAbove r).succ

lemma emb_ne_zero (r : Fin n) : emb s r ≠ 0 := Fin.succ_ne_zero _

lemma emb_ne_succ (r : Fin n) : emb s r ≠ s.succ := fun h =>
  Fin.succAbove_ne s r (Fin.succ_injective _ h)

lemma emb_injective : Function.Injective (emb s) := fun _ _ h =>
  Fin.succAbove_right_injective (Fin.succ_injective _ h)

lemma emb_lt_emb {a b : Fin n} : emb s a < emb s b ↔ a < b := by
  unfold emb
  rw [Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff]

lemma exists_emb {j : Fin (n + 2)} (h0 : j ≠ 0) (hs : j ≠ s.succ) : ∃ r, emb s r = j := by
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr h0
  have hk : k ≠ s := fun h => hs (by rw [h])
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hk
  exact ⟨r, by rw [emb, hr]⟩

/-- `emb s` as an equivalence onto the complement of `{0, s+1}`. -/
noncomputable def fEq : Fin n ≃ {j : Fin (n + 2) // j ≠ 0 ∧ j ≠ s.succ} :=
  Equiv.ofBijective (fun r => ⟨emb s r, emb_ne_zero s r, emb_ne_succ s r⟩)
    ⟨fun a b h => emb_injective s (congrArg Subtype.val h), fun j => by
      obtain ⟨r, hr⟩ := exists_emb s j.2.1 j.2.2
      exact ⟨r, Subtype.ext hr⟩⟩

lemma fEq_apply (r : Fin n) : ((fEq s r : {j : Fin (n + 2) // j ≠ 0 ∧ j ≠ s.succ}) :
    Fin (n + 2)) = emb s r := rfl

/-- Pair `0` with `s + 1` and act by `σ` elsewhere. -/
noncomputable def glue (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap 0 s.succ * σ.extendDomain (fEq s)

lemma glue_zero (σ : Equiv.Perm (Fin n)) : glue s σ 0 = s.succ := by
  rw [glue, Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype _ _
    (by simp), Equiv.swap_apply_left]

lemma glue_succ (σ : Equiv.Perm (Fin n)) : glue s σ s.succ = 0 := by
  rw [glue, Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype _ _
    (by simp), Equiv.swap_apply_right]

lemma glue_emb (σ : Equiv.Perm (Fin n)) (r : Fin n) : glue s σ (emb s r) = emb s (σ r) := by
  rw [glue, Equiv.Perm.mul_apply, ← fEq_apply, Equiv.Perm.extendDomain_apply_image, fEq_apply,
    Equiv.swap_apply_of_ne_of_ne (emb_ne_zero s _) (emb_ne_succ s _)]

lemma cases_point (j : Fin (n + 2)) : j = 0 ∨ j = s.succ ∨ ∃ r, emb s r = j := by
  by_cases h0 : j = 0
  · exact Or.inl h0
  · by_cases hs : j = s.succ
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr (exists_emb s h0 hs))

lemma glue_isMatching {σ : Equiv.Perm (Fin n)} (hσ : IsMatching σ) : IsMatching (glue s σ) := by
  intro j
  rcases cases_point s j with rfl | rfl | ⟨r, rfl⟩
  · rw [glue_zero, glue_succ]
    exact ⟨rfl, (Fin.succ_ne_zero s)⟩
  · rw [glue_succ, glue_zero]
    exact ⟨rfl, fun h => Fin.succ_ne_zero s h.symm⟩
  · rw [glue_emb, glue_emb, hσ.apply_apply]
    exact ⟨rfl, fun h => hσ.apply_ne r (emb_injective s h)⟩

lemma glue_injective : Function.Injective (glue s (n := n)) := by
  intro σ σ' h
  ext r
  have := congrArg (fun π : Equiv.Perm (Fin (n + 2)) => π (emb s r)) h
  simp only [glue_emb] at this
  exact congrArg Fin.val (emb_injective s this)

lemma exists_glue {π : Equiv.Perm (Fin (n + 2))} (hπ : IsMatching π) (h0 : π 0 = s.succ) :
    ∃ σ, IsMatching σ ∧ glue s σ = π := by
  have hs : π s.succ = 0 := by rw [← h0, hπ.apply_apply]
  have hP : ∀ r, π (emb s r) ≠ 0 ∧ π (emb s r) ≠ s.succ := by
    intro r
    constructor
    · intro h
      have := congrArg π h
      rw [hπ.apply_apply, h0] at this
      exact emb_ne_succ s r this
    · intro h
      rw [← h0] at h
      exact emb_ne_zero s r (π.injective h)
  set σf : Fin n → Fin n := fun r => (fEq s).symm ⟨π (emb s r), hP r⟩ with hσf
  have hemb : ∀ r, emb s (σf r) = π (emb s r) := by
    intro r
    have := congrArg Subtype.val ((fEq s).apply_symm_apply ⟨π (emb s r), hP r⟩)
    rw [fEq_apply] at this
    exact this
  have hinv : Function.Involutive σf := by
    intro r
    apply emb_injective s
    rw [hemb, hemb, hπ.apply_apply]
  refine ⟨hinv.toPerm σf, fun r => ⟨hinv r, fun h => ?_⟩, ?_⟩
  · have h' : σf r = r := h
    have := hemb r
    rw [h'] at this
    exact hπ.apply_ne _ this.symm
  · ext j
    rcases cases_point s j with rfl | rfl | ⟨r, rfl⟩
    · rw [glue_zero, h0]
    · rw [glue_succ, hs]
    · rw [glue_emb]
      exact congrArg Fin.val (hemb r)

lemma firsts_glue (σ : Equiv.Perm (Fin n)) :
    firsts (glue s σ) = insert 0 ((firsts σ).map ⟨emb s, emb_injective s⟩) := by
  ext j
  simp only [mem_firsts, mem_insert, mem_map, Function.Embedding.coeFn_mk]
  rcases cases_point s j with rfl | rfl | ⟨r, rfl⟩
  · rw [glue_zero]
    simp [Fin.succ_pos]
  · rw [glue_succ]
    constructor
    · intro h; exact absurd h (Fin.not_lt_zero _)
    · rintro (h | ⟨r, _, hr⟩)
      · exact absurd h (Fin.succ_ne_zero s)
      · exact absurd hr (emb_ne_succ s r)
  · rw [glue_emb, emb_lt_emb]
    constructor
    · intro h; exact Or.inr ⟨r, h, rfl⟩
    · rintro (h | ⟨r', hr', he⟩)
      · exact absurd h (emb_ne_zero s r)
      · rw [← emb_injective s he]; exact hr'

end Glue

open Glue

/-- **Recursion of the matching sum**: pair `0` with each `s + 1`. -/
theorem matchSum_add_two {ι : Type*} (C : ι → ι → ℝ) {n : ℕ} (x : Fin (n + 2) → ι) :
    matchSum C x = ∑ s : Fin (n + 1), C (x 0) (x s.succ) * matchSum C (fun r => x (emb s r)) := by
  unfold matchSum
  rw [← Finset.sum_fiberwise (matchings (n + 2)) (fun π => π 0), Fin.sum_univ_succ]
  have hz : ∑ π ∈ matchings (n + 2) with π 0 = 0, ∏ r ∈ firsts π, C (x r) (x (π r)) = 0 := by
    refine Finset.sum_eq_zero fun π hπ => ?_
    rw [mem_filter, mem_matchings] at hπ
    exact absurd hπ.2 (hπ.1.apply_ne 0)
  rw [hz, zero_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun σ _ => glue s σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [mem_matchings] at hσ
    rw [mem_filter, mem_matchings]
    exact ⟨glue_isMatching s hσ, glue_zero s σ⟩
  · intro σ _ σ' _ h
    exact glue_injective s h
  · intro π hπ
    rw [mem_filter, mem_matchings] at hπ
    obtain ⟨σ, hσ, rfl⟩ := exists_glue s hπ.1 hπ.2
    exact ⟨σ, mem_matchings.mpr hσ, rfl⟩
  · intro σ hσ
    rw [mem_matchings] at hσ
    rw [firsts_glue s σ, Finset.prod_insert, Finset.prod_map, glue_zero]
    · congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      simp only [Function.Embedding.coeFn_mk, glue_emb]
    · simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro r _ h
      exact emb_ne_zero s r h

/-- **The recursive Wick sum is the matching sum.** -/
theorem wickRec_eq_matchSum {ι : Type*} (C : ι → ι → ℝ) :
    ∀ (n : ℕ) (x : Fin n → ι), wickRec C n x = matchSum C x
  | 0, x => by
    have : matchings 0 = univ :=
      Finset.eq_univ_of_forall fun π => mem_matchings.mpr fun r => r.elim0
    rw [wickRec, matchSum, this]
    have h1 : ∀ π : Equiv.Perm (Fin 0), ∏ r ∈ firsts π, C (x r) (x (π r)) = 1 := fun π => by
      rw [Finset.eq_empty_of_isEmpty (firsts π), Finset.prod_empty]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial_zero, nsmul_eq_mul, Nat.cast_one, mul_one]
  | 1, x => by
    have : matchings 1 = ∅ := by
      ext π
      simp only [mem_matchings, Finset.notMem_empty, iff_false]
      intro h
      exact h.apply_ne 0 (Fin.fin_one_eq_zero _)
    rw [wickRec, matchSum, this, Finset.sum_empty]
  | n + 2, x => by
    rw [wickRec, matchSum_add_two]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [wickRec_eq_matchSum C n]
    rfl

/-- **Isserlis' theorem in matching form**:
`E[Π_r X_{x_r}] = Σ_{perfect matchings π} Π_{pairs} C(x_r, x_{π r})`, `C = cov M`. -/
theorem isserlis_matching {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {ι : Type*}
    (M : ι → Λ → ℝ) {n : ℕ} (x : Fin n → ι) :
    ∫ g, ∏ r, (∑ l, M (x r) l * g l) ∂(stdGauss Λ) = matchSum (cov M) x := by
  rw [isserlis, wickRec_eq_matchSum]

end MellinAveraging.CorrelatedDiag

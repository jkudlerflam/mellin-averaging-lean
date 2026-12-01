import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Ribbon graphs as combinatorial maps

A *ribbon graph* (fat graph) with `n` labelled boundary components is encoded by a finite set
`H` of half-edges together with

* `σ₀ : Perm H` — the cyclic order of the half-edges around each vertex (vertices = cycles of `σ₀`);
* `σ₁ : Perm H` — a fixed-point-free involution (edges = cycles of `σ₁`, i.e. pairs of
  half-edges);
* faces = cycles of `σ₂ := σ₀⁻¹ * σ₁` (apply `σ₁`, then `σ₀⁻¹`), labelled bijectively by
  `Fin n` through `face : H → Fin n` (the labelling is part of the data).

We define vertex/edge counts (number of cycles of `σ₀`, `σ₁`), the Euler characteristic
`V - E + n`, the genus condition `V - E + n = 2 - 2g`, vertex degrees (cycle lengths of `σ₀`),
connectedness, isomorphisms and the automorphism group.

Main results:
* `numCycles_eq_sum`: the number of cycles of a permutation is `∑ₓ 1 / (cycle length of x)`.
* `card_eq_two_mul_numEdges`, `three_mul_numVertices_le`, `three_mul_numVertices_eq`.
* `card_eq_of_trivalent`: a trivalent ribbon graph of genus `g` with `n` faces has exactly
  `6 (2g - 2 + n)` half-edges; `card_le_of_degGeThree`: with all degrees `≥ 3`, at most that many.
* `numCycles_σ₂`: the number of faces is `n`.
* `Iso.*`: all invariants are preserved by isomorphisms; `Iso.autEquiv`.
* Computable (cheap) decision procedures for degree conditions and connectedness.
-/

set_option linter.unusedSectionVars false

namespace MellinAveraging.RibbonGraphs

open Equiv Equiv.Perm Finset Function

/-! ## Cycles of permutations -/

section Cycles

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The length of the cycle of `σ` through `x`. -/
def cycleLen (σ : Perm α) (x : α) : ℕ := (univ.filter (fun y => σ.SameCycle x y)).card

lemma minimalPeriod_pos_perm (σ : Perm α) (x : α) : 0 < minimalPeriod σ x :=
  minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)

lemma sameCycle_iff_exists_lt (σ : Perm α) (x y : α) :
    σ.SameCycle x y ↔ ∃ k < minimalPeriod σ x, σ^[k] x = y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    refine ⟨k % minimalPeriod σ x, Nat.mod_lt _ (minimalPeriod_pos_perm σ x), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]
    exact hk
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

lemma cycleLen_eq_minimalPeriod (σ : Perm α) (x : α) : cycleLen σ x = minimalPeriod σ x := by
  have hset : (univ.filter (fun y => σ.SameCycle x y)) =
      (range (minimalPeriod σ x)).image (fun k => σ^[k] x) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range, sameCycle_iff_exists_lt]
  rw [cycleLen, hset, card_image_of_injOn, card_range]
  intro a ha b hb hab
  exact iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) hab

lemma cycleLen_pos (σ : Perm α) (x : α) : 0 < cycleLen σ x := by
  rw [cycleLen_eq_minimalPeriod]; exact minimalPeriod_pos_perm σ x

private lemma apply_eq_iff_dvd (σ : Perm α) (x : α) (k : ℕ) :
    σ^[k] x = x ↔ minimalPeriod σ x ∣ k := by
  rw [← isPeriodicPt_iff_minimalPeriod_dvd]; rfl

lemma three_le_cycleLen_iff (σ : Perm α) (x : α) :
    3 ≤ cycleLen σ x ↔ σ x ≠ x ∧ σ (σ x) ≠ x := by
  have h1 : σ x = x ↔ minimalPeriod σ x ∣ 1 := apply_eq_iff_dvd σ x 1
  have h2 : σ (σ x) = x ↔ minimalPeriod σ x ∣ 2 := apply_eq_iff_dvd σ x 2
  rw [cycleLen_eq_minimalPeriod, ne_eq, ne_eq, h1, h2]
  have hpos := minimalPeriod_pos_perm σ x
  generalize minimalPeriod σ x = P at hpos ⊢
  constructor
  · intro h
    exact ⟨fun hd => absurd (Nat.le_of_dvd one_pos hd) (by omega),
      fun hd => absurd (Nat.le_of_dvd two_pos hd) (by omega)⟩
  · rintro ⟨h1', h2'⟩
    by_contra hlt
    have : P = 1 ∨ P = 2 := by omega
    rcases this with rfl | rfl
    · exact h1' dvd_rfl
    · exact h2' dvd_rfl

lemma cycleLen_eq_three_iff (σ : Perm α) (x : α) :
    cycleLen σ x = 3 ↔ σ x ≠ x ∧ σ (σ (σ x)) = x := by
  have h1 : σ x = x ↔ minimalPeriod σ x ∣ 1 := apply_eq_iff_dvd σ x 1
  have h3 : σ (σ (σ x)) = x ↔ minimalPeriod σ x ∣ 3 := apply_eq_iff_dvd σ x 3
  rw [cycleLen_eq_minimalPeriod, ne_eq, h1, h3]
  generalize minimalPeriod σ x = P
  constructor
  · rintro rfl; norm_num
  · rintro ⟨h1', h3'⟩
    rcases (Nat.dvd_prime Nat.prime_three).1 h3' with h | h
    · exact absurd (h ▸ dvd_rfl) h1'
    · exact h

lemma cycleLen_eq_two_of_invol {σ : Perm α} {x : α} (h2 : σ (σ x) = x) (h1 : σ x ≠ x) :
    cycleLen σ x = 2 := by
  have h1' : σ x = x ↔ minimalPeriod σ x ∣ 1 := apply_eq_iff_dvd σ x 1
  have h2' : σ (σ x) = x ↔ minimalPeriod σ x ∣ 2 := apply_eq_iff_dvd σ x 2
  rw [cycleLen_eq_minimalPeriod]
  rw [ne_eq, h1'] at h1
  rw [h2'] at h2
  rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
  · exact absurd (h ▸ dvd_rfl) h1
  · exact h

/-- Decidability of the cycle relation as a setoid relation (Mathlib's computable decision). -/
instance instDecidableRelSameCycleSetoid (σ : Perm α) : DecidableRel (SameCycle.setoid σ).r :=
  fun x y => (inferInstance : Decidable (σ.SameCycle x y))

instance instDecidableEqCycles (σ : Perm α) : DecidableEq (Quotient (SameCycle.setoid σ)) :=
  @Quotient.decidableEq α (SameCycle.setoid σ)
    (fun x y => (inferInstance : Decidable (σ.SameCycle x y)))

instance instFintypeCycles (σ : Perm α) : Fintype (Quotient (SameCycle.setoid σ)) :=
  @Quotient.fintype α _ (SameCycle.setoid σ)
    (fun x y => (inferInstance : Decidable (σ.SameCycle x y)))

/-- The number of cycles of a permutation (fixed points count as cycles of length one). -/
def numCycles (σ : Perm α) : ℕ := Fintype.card (Quotient (SameCycle.setoid σ))

/-- For a setoid on a finite type: `#classes = ∑ₓ 1 / #(class of x)`. -/
lemma card_quotient_eq_sum (s : Setoid α) [DecidableRel s.r] [Fintype (Quotient s)]
    [DecidableEq (Quotient s)] :
    (Fintype.card (Quotient s) : ℚ) =
      ∑ x, 1 / ((univ.filter (fun y => s.r x y)).card : ℚ) := by
  rw [← Fintype.sum_fiberwise (Quotient.mk s)
    (fun x => 1 / ((univ.filter (fun y => s.r x y)).card : ℚ))]
  rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcard : ∀ x : {x // Quotient.mk s x = c},
      (univ.filter (fun y => s.r x y)).card = Fintype.card {x // Quotient.mk s x = c} := by
    rintro ⟨x, rfl⟩
    rw [Fintype.card_subtype]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, Quotient.eq]
    exact ⟨fun h => Setoid.symm h, fun h => Setoid.symm h⟩
  have hpos : 0 < Fintype.card {x // Quotient.mk s x = c} :=
    Fintype.card_pos_iff.2 ⟨⟨c.out, c.out_eq⟩⟩
  simp_rw [hcard]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card {x // Quotient.mk s x = c} : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [mul_one_div_cancel this, Nat.cast_one]

/-- `numCycles σ = ∑ₓ 1 / cycleLen σ x`. -/
lemma numCycles_eq_sum (σ : Perm α) :
    (numCycles σ : ℚ) = ∑ x, 1 / (cycleLen σ x : ℚ) :=
  card_quotient_eq_sum (SameCycle.setoid σ)

/-- Transport of powers along an equivariant bijection. -/
lemma equiv_pow_apply {β : Type*} {σ : Perm α} {τ : Perm β} (e : α ≃ β)
    (he : ∀ x, e (σ x) = τ (e x)) (k : ℕ) (x : α) : e ((σ ^ k) x) = (τ ^ k) (e x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ, Perm.mul_apply, ih, he, pow_succ, Perm.mul_apply]

lemma equiv_sameCycle_iff {β : Type*} [Fintype β] {σ : Perm α} {τ : Perm β} (e : α ≃ β)
    (he : ∀ x, e (σ x) = τ (e x)) (x y : α) : τ.SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← equiv_pow_apply e he, e.apply_eq_iff_eq] at hk
    exact ⟨k, by rw [zpow_natCast]; exact hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, ← equiv_pow_apply e he, hk]⟩

lemma equiv_cycleLen {β : Type*} [Fintype β] [DecidableEq β] {σ : Perm α} {τ : Perm β}
    (e : α ≃ β) (he : ∀ x, e (σ x) = τ (e x)) (x : α) : cycleLen τ (e x) = cycleLen σ x := by
  unfold cycleLen
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [← equiv_sameCycle_iff e he, e.apply_symm_apply]
    exact hy
  · rintro ⟨z, hz, rfl⟩
    exact (equiv_sameCycle_iff e he x z).2 hz

lemma equiv_numCycles {β : Type*} [Fintype β] [DecidableEq β] {σ : Perm α} {τ : Perm β}
    (e : α ≃ β) (he : ∀ x, e (σ x) = τ (e x)) : numCycles τ = numCycles σ := by
  have h1 := numCycles_eq_sum τ
  have h2 := numCycles_eq_sum σ
  rw [← Equiv.sum_comp e] at h1
  simp_rw [equiv_cycleLen e he] at h1
  exact_mod_cast h1.trans h2.symm

end Cycles

/-! ## Reachability closure (a cheap decision procedure for connectedness) -/

section Reach

variable {H : Type*} [Fintype H] [DecidableEq H] (f g : H → H)

/-- The relation "one step along `f` or along `g`". -/
def StepRel (a b : H) : Prop := b = f a ∨ b = g a

/-- One closure step. -/
def reachStep (S : Finset H) : Finset H := S ∪ S.image f ∪ S.image g

/-- Points reachable from `x` in at most `k` steps. -/
def reachSet (x : H) : ℕ → Finset H
  | 0 => {x}
  | k + 1 => reachStep f g (reachSet x k)

lemma subset_reachStep (S : Finset H) : S ⊆ reachStep f g S := fun y hy => by
  simp [reachStep, hy]

lemma mem_reachSet_self (x : H) : ∀ k, x ∈ reachSet f g x k
  | 0 => by simp [reachSet]
  | k + 1 => subset_reachStep f g _ (mem_reachSet_self x k)

lemma reachSet_sound {x y : H} :
    ∀ {k}, y ∈ reachSet f g x k → Relation.ReflTransGen (StepRel f g) x y
  | 0, hy => by
    simp only [reachSet, mem_singleton] at hy
    subst hy; exact .refl
  | k + 1, hy => by
    simp only [reachSet, reachStep, mem_union, mem_image] at hy
    rcases hy with (hy | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · exact reachSet_sound hy
    · exact (reachSet_sound hz).tail (Or.inl rfl)
    · exact (reachSet_sound hz).tail (Or.inr rfl)

lemma reachSet_card_or_closed (x : H) : ∀ k,
    k + 1 ≤ (reachSet f g x k).card ∨ reachStep f g (reachSet f g x k) = reachSet f g x k
  | 0 => Or.inl (by simp [reachSet])
  | k + 1 => by
    by_cases hc : reachStep f g (reachSet f g x k) = reachSet f g x k
    · right
      show reachStep f g (reachStep f g (reachSet f g x k)) = reachStep f g (reachSet f g x k)
      rw [hc, hc]
    · left
      rcases reachSet_card_or_closed x k with h | h
      · have hss : reachSet f g x k ⊂ reachSet f g x (k + 1) := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨subset_reachStep f g _, fun h' => hc ?_⟩
          exact h'.symm
        have := Finset.card_lt_card hss
        omega
      · exact absurd h hc

lemma reachSet_complete {x y : H} (h : Relation.ReflTransGen (StepRel f g) x y) :
    y ∈ reachSet f g x (Fintype.card H) := by
  have hclosed : reachStep f g (reachSet f g x (Fintype.card H)) =
      reachSet f g x (Fintype.card H) := by
    rcases reachSet_card_or_closed f g x (Fintype.card H) with h | h
    · have := Finset.card_le_univ (reachSet f g x (Fintype.card H)); omega
    · exact h
  induction h with
  | refl => exact mem_reachSet_self f g x _
  | tail _ hbc ih =>
    rw [← hclosed]
    rcases hbc with rfl | rfl
    · simp only [reachStep, mem_union, mem_image]
      exact Or.inl (Or.inr ⟨_, ih, rfl⟩)
    · simp only [reachStep, mem_union, mem_image]
      exact Or.inr ⟨_, ih, rfl⟩

lemma forall_reachable_iff :
    (∀ x y, Relation.ReflTransGen (StepRel f g) x y) ↔
      ∀ x, reachSet f g x (Fintype.card H) = univ := by
  constructor
  · intro h x
    exact eq_univ_iff_forall.2 fun y => reachSet_complete f g (h x y)
  · intro h x y
    exact reachSet_sound f g (k := Fintype.card H) (by rw [h x]; exact mem_univ y)

end Reach

/-! ## Ribbon graphs -/

/-- A ribbon graph (combinatorial map) on the half-edge set `H` with `n` labelled faces.
Vertices are the cycles of `σ₀`, edges the cycles of the fixed-point-free involution `σ₁`,
faces the cycles of `σ₂ = σ₀⁻¹ * σ₁`; `face` labels the faces bijectively by `Fin n`. -/
structure RibbonGraph (H : Type*) (n : ℕ) where
  /-- cyclic order of half-edges at the vertices -/
  σ₀ : Perm H
  /-- the edge involution -/
  σ₁ : Perm H
  σ₁_invol : ∀ h, σ₁ (σ₁ h) = h
  σ₁_ne : ∀ h, σ₁ h ≠ h
  /-- the face labelling -/
  face : H → Fin n
  face_eq_iff : ∀ h h', face h = face h' ↔ (σ₀⁻¹ * σ₁).SameCycle h h'
  face_surj : Function.Surjective face

namespace RibbonGraph

variable {H : Type*} {n : ℕ} (Γ : RibbonGraph H n)

/-- The face permutation `σ₂ = σ₀⁻¹ σ₁`. -/
def σ₂ : Perm H := Γ.σ₀⁻¹ * Γ.σ₁

lemma σ₀_eq : Γ.σ₀ = Γ.σ₁ * Γ.σ₂⁻¹ := by
  simp [σ₂, mul_inv_rev, ← mul_assoc]

lemma face_σ₂ (h : H) : Γ.face (Γ.σ₂ h) = Γ.face h :=
  ((Γ.face_eq_iff _ _).2 (sameCycle_apply_right.2 (SameCycle.refl _ _))).symm

lemma face_eq_iff' (h h' : H) : Γ.face h = Γ.face h' ↔ Γ.σ₂.SameCycle h h' :=
  Γ.face_eq_iff h h'

/-- Adjacency of half-edges: one step along `σ₀` or `σ₁`. -/
def Adj : H → H → Prop := StepRel Γ.σ₀ Γ.σ₁

/-- Connectedness: every half-edge is reachable from every other by `σ₀`, `σ₁`. -/
def Connected : Prop := ∀ h h', Relation.ReflTransGen Γ.Adj h h'

variable [Fintype H] [DecidableEq H]

/-- The degree (valence) of the vertex containing the half-edge `h`. -/
def deg (h : H) : ℕ := cycleLen Γ.σ₀ h

/-- Number of vertices `V`. -/
def numVertices : ℕ := numCycles Γ.σ₀

/-- Number of edges `E`. -/
def numEdges : ℕ := numCycles Γ.σ₁

/-- Euler characteristic `V - E + F` (with `F = n`). -/
def eulerChar : ℤ := (Γ.numVertices : ℤ) - Γ.numEdges + n

/-- Genus `g`: `V - E + n = 2 - 2g`. -/
def HasGenus (g : ℕ) : Prop := Γ.eulerChar = 2 - 2 * (g : ℤ)

/-- All vertices have degree at least three. -/
def DegGeThree : Prop := ∀ h, 3 ≤ Γ.deg h

/-- All vertices are trivalent. -/
def Trivalent : Prop := ∀ h, Γ.deg h = 3

instance (g : ℕ) : Decidable (Γ.HasGenus g) := inferInstanceAs (Decidable (_ = _))

lemma degGeThree_iff : Γ.DegGeThree ↔ ∀ h, Γ.σ₀ h ≠ h ∧ Γ.σ₀ (Γ.σ₀ h) ≠ h :=
  forall_congr' fun _ => three_le_cycleLen_iff _ _

lemma trivalent_iff : Γ.Trivalent ↔ ∀ h, Γ.σ₀ h ≠ h ∧ Γ.σ₀ (Γ.σ₀ (Γ.σ₀ h)) = h :=
  forall_congr' fun _ => cycleLen_eq_three_iff _ _

lemma Trivalent.degGeThree {Γ : RibbonGraph H n} (hT : Γ.Trivalent) : Γ.DegGeThree :=
  fun h => (hT h).ge

instance : Decidable Γ.DegGeThree := decidable_of_iff _ Γ.degGeThree_iff.symm

instance : Decidable Γ.Trivalent := decidable_of_iff _ Γ.trivalent_iff.symm

lemma connected_iff_reach :
    Γ.Connected ↔ ∀ x, reachSet Γ.σ₀ Γ.σ₁ x (Fintype.card H) = univ :=
  forall_reachable_iff _ _

instance : Decidable Γ.Connected := decidable_of_iff _ Γ.connected_iff_reach.symm

lemma cycleLen_σ₁ (h : H) : cycleLen Γ.σ₁ h = 2 :=
  cycleLen_eq_two_of_invol (Γ.σ₁_invol h) (Γ.σ₁_ne h)

/-- `|H| = 2E`. -/
lemma card_eq_two_mul_numEdges : Fintype.card H = 2 * Γ.numEdges := by
  have h := numCycles_eq_sum Γ.σ₁
  simp only [cycleLen_σ₁, Finset.sum_const, card_univ, nsmul_eq_mul] at h
  have : (Fintype.card H : ℚ) = 2 * Γ.numEdges := by rw [numEdges, h]; ring
  exact_mod_cast this

/-- If all degrees are `≥ 3` then `3V ≤ |H|`. -/
lemma three_mul_numVertices_le (hD : Γ.DegGeThree) : 3 * Γ.numVertices ≤ Fintype.card H := by
  have h := numCycles_eq_sum Γ.σ₀
  have hle : ∑ x, 1 / (cycleLen Γ.σ₀ x : ℚ) ≤ ∑ _x : H, (1 / 3 : ℚ) :=
    Finset.sum_le_sum fun x _ =>
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hD x)
  rw [Finset.sum_const, card_univ, nsmul_eq_mul] at hle
  have : (3 * Γ.numVertices : ℚ) ≤ Fintype.card H := by
    rw [numVertices, h]; linarith
  exact_mod_cast this

/-- For a trivalent ribbon graph `3V = |H|`. -/
lemma three_mul_numVertices_eq (hT : Γ.Trivalent) : 3 * Γ.numVertices = Fintype.card H := by
  have h := numCycles_eq_sum Γ.σ₀
  have hT' : ∀ x, cycleLen Γ.σ₀ x = 3 := hT
  simp only [hT', Finset.sum_const, card_univ, nsmul_eq_mul] at h
  have : (3 * Γ.numVertices : ℚ) = Fintype.card H := by
    rw [numVertices, h]; push_cast; ring
  exact_mod_cast this

/-- A trivalent ribbon graph of genus `g` with `n` faces has `6(2g - 2 + n)` half-edges,
i.e. `E = 6g - 6 + 3n` edges and `V = 4g - 4 + 2n` vertices. -/
lemma card_eq_of_trivalent {g : ℕ} (hT : Γ.Trivalent) (hg : Γ.HasGenus g) :
    (Fintype.card H : ℤ) = 6 * (2 * g - 2 + n) := by
  have h1 := Γ.card_eq_two_mul_numEdges
  have h2 := Γ.three_mul_numVertices_eq hT
  unfold HasGenus eulerChar at hg
  omega

/-- With all degrees `≥ 3`, a genus `g` ribbon graph with `n` faces has at most
`6(2g - 2 + n)` half-edges. -/
lemma card_le_of_degGeThree {g : ℕ} (hD : Γ.DegGeThree) (hg : Γ.HasGenus g) :
    (Fintype.card H : ℤ) ≤ 6 * (2 * g - 2 + n) := by
  have h1 := Γ.card_eq_two_mul_numEdges
  have h2 := Γ.three_mul_numVertices_le hD
  unfold HasGenus eulerChar at hg
  omega

/-- The number of faces (cycles of `σ₂`) is `n`. -/
lemma numCycles_σ₂ : numCycles Γ.σ₂ = n := by
  unfold numCycles
  let F : Quotient (SameCycle.setoid Γ.σ₂) → Fin n :=
    Quotient.lift Γ.face (fun a b hab => (Γ.face_eq_iff' a b).2 hab)
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound ((Γ.face_eq_iff' _ _).1 hxy)
    · intro i
      obtain ⟨h, rfl⟩ := Γ.face_surj i
      exact ⟨Quotient.mk _ h, rfl⟩
  rw [Fintype.card_of_bijective hF, Fintype.card_fin]

lemma card_pos_of_neZero [NeZero n] (G : RibbonGraph H n) : 0 < Fintype.card H := by
  obtain ⟨h, -⟩ := G.face_surj 0
  exact Fintype.card_pos_iff.2 ⟨h⟩

/-! ### Isomorphisms and automorphisms -/

/-- An isomorphism of ribbon graphs with labelled faces. -/
structure Iso {H' : Type*} (Γ : RibbonGraph H n) (Γ' : RibbonGraph H' n) where
  toEquiv : H ≃ H'
  map_σ₀ : ∀ h, toEquiv (Γ.σ₀ h) = Γ'.σ₀ (toEquiv h)
  map_σ₁ : ∀ h, toEquiv (Γ.σ₁ h) = Γ'.σ₁ (toEquiv h)
  map_face : ∀ h, Γ'.face (toEquiv h) = Γ.face h

namespace Iso

variable {Γ} {H' H'' : Type*} {Γ' : RibbonGraph H' n} {Γ'' : RibbonGraph H'' n}

/-- The identity isomorphism. -/
def refl (Γ : RibbonGraph H n) : Iso Γ Γ := ⟨Equiv.refl H, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The inverse isomorphism. -/
def symm (e : Iso Γ Γ') : Iso Γ' Γ where
  toEquiv := e.toEquiv.symm
  map_σ₀ h := by
    rw [Equiv.symm_apply_eq, e.map_σ₀, Equiv.apply_symm_apply]
  map_σ₁ h := by
    rw [Equiv.symm_apply_eq, e.map_σ₁, Equiv.apply_symm_apply]
  map_face h := by
    rw [← e.map_face, Equiv.apply_symm_apply]

/-- Composition of isomorphisms. -/
def trans (e : Iso Γ Γ') (e' : Iso Γ' Γ'') : Iso Γ Γ'' where
  toEquiv := e.toEquiv.trans e'.toEquiv
  map_σ₀ h := by simp [e.map_σ₀, e'.map_σ₀]
  map_σ₁ h := by simp [e.map_σ₁, e'.map_σ₁]
  map_face h := by simp [e.map_face, e'.map_face]

lemma map_σ₂ (e : Iso Γ Γ') (h : H) : e.toEquiv (Γ.σ₂ h) = Γ'.σ₂ (e.toEquiv h) := by
  have h0 : ∀ x, e.toEquiv (Γ.σ₀⁻¹ x) = Γ'.σ₀⁻¹ (e.toEquiv x) := by
    intro x
    rw [eq_comm, Perm.inv_eq_iff_eq, ← e.map_σ₀]
    simp
  simp only [σ₂, Perm.mul_apply, h0, e.map_σ₁]

variable [Fintype H'] [DecidableEq H']

lemma card_eq (e : Iso Γ Γ') : Fintype.card H = Fintype.card H' :=
  Fintype.card_congr e.toEquiv

lemma deg_eq (e : Iso Γ Γ') (h : H) : Γ'.deg (e.toEquiv h) = Γ.deg h :=
  equiv_cycleLen e.toEquiv e.map_σ₀ h

lemma numVertices_eq (e : Iso Γ Γ') : Γ'.numVertices = Γ.numVertices :=
  equiv_numCycles e.toEquiv e.map_σ₀

lemma numEdges_eq (e : Iso Γ Γ') : Γ'.numEdges = Γ.numEdges :=
  equiv_numCycles e.toEquiv e.map_σ₁

lemma eulerChar_eq (e : Iso Γ Γ') : Γ'.eulerChar = Γ.eulerChar := by
  simp [eulerChar, e.numVertices_eq, e.numEdges_eq]

lemma hasGenus_iff (e : Iso Γ Γ') (g : ℕ) : Γ'.HasGenus g ↔ Γ.HasGenus g := by
  simp [HasGenus, e.eulerChar_eq]

lemma degGeThree_iff (e : Iso Γ Γ') : Γ'.DegGeThree ↔ Γ.DegGeThree := by
  constructor
  · intro h x; rw [← e.deg_eq]; exact h _
  · intro h x; rw [← e.toEquiv.apply_symm_apply x, e.deg_eq]; exact h _

lemma trivalent_iff (e : Iso Γ Γ') : Γ'.Trivalent ↔ Γ.Trivalent := by
  constructor
  · intro h x; rw [← e.deg_eq]; exact h _
  · intro h x; rw [← e.toEquiv.apply_symm_apply x, e.deg_eq]; exact h _

lemma connected_of (e : Iso Γ Γ') (hc : Γ.Connected) : Γ'.Connected := by
  intro x y
  have := hc (e.toEquiv.symm x) (e.toEquiv.symm y)
  have h' := Relation.ReflTransGen.lift e.toEquiv (r := Γ.Adj) (p := Γ'.Adj)
    (fun a b hab => by
      rcases hab with rfl | rfl
      · exact Or.inl (e.map_σ₀ a)
      · exact Or.inr (e.map_σ₁ a)) _ _ this
  simpa [Function.onFun] using h'

lemma connected_iff (e : Iso Γ Γ') : Γ'.Connected ↔ Γ.Connected :=
  ⟨e.symm.connected_of, e.connected_of⟩

end Iso

/-- The automorphism group of a ribbon graph with labelled faces. -/
def Aut : Subgroup (Perm H) where
  carrier := {φ | (∀ h, φ (Γ.σ₀ h) = Γ.σ₀ (φ h)) ∧ (∀ h, φ (Γ.σ₁ h) = Γ.σ₁ (φ h)) ∧
    ∀ h, Γ.face (φ h) = Γ.face h}
  mul_mem' := by
    rintro a b ⟨ha0, ha1, haf⟩ ⟨hb0, hb1, hbf⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp [hb0, ha0]
    · simp [hb1, ha1]
    · simp [haf, hbf]
  one_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  inv_mem' := by
    rintro a ⟨ha0, ha1, haf⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [Perm.inv_eq_iff_eq, ha0]; simp
    · rw [Perm.inv_eq_iff_eq, ha1]; simp
    · have := haf (a⁻¹ h)
      simp only [Perm.coe_inv, Equiv.apply_symm_apply] at this ⊢
      exact this.symm

lemma mem_Aut {φ : Perm H} : φ ∈ Γ.Aut ↔ (∀ h, φ (Γ.σ₀ h) = Γ.σ₀ (φ h)) ∧
    (∀ h, φ (Γ.σ₁ h) = Γ.σ₁ (φ h)) ∧ ∀ h, Γ.face (φ h) = Γ.face h := Iff.rfl

/-- Automorphisms are exactly self-isomorphisms. -/
def autEquivIso : Γ.Aut ≃ Iso Γ Γ where
  toFun φ := ⟨φ.1, φ.2.1, φ.2.2.1, φ.2.2.2⟩
  invFun e := ⟨e.toEquiv, e.map_σ₀, e.map_σ₁, e.map_face⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Conjugating self-isomorphisms by an isomorphism. -/
def Iso.conjIso {H' : Type*} {Γ' : RibbonGraph H' n} (e : Iso Γ Γ') : Iso Γ Γ ≃ Iso Γ' Γ' where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv φ := by
    cases φ; simp only [Iso.trans, Iso.symm]; congr 1; ext x; simp
  right_inv ψ := by
    cases ψ; simp only [Iso.trans, Iso.symm]; congr 1; ext x; simp

/-- Isomorphic ribbon graphs have isomorphic automorphism groups (as sets). -/
def Iso.autEquiv {H' : Type*} {Γ' : RibbonGraph H' n} (e : Iso Γ Γ') : Γ.Aut ≃ Γ'.Aut :=
  (Γ.autEquivIso.trans e.conjIso).trans Γ'.autEquivIso.symm

lemma Iso.card_aut_eq {H' : Type*} {Γ' : RibbonGraph H' n} (e : Iso Γ Γ') :
    Nat.card Γ'.Aut = Nat.card Γ.Aut :=
  (Nat.card_congr e.autEquiv).symm

end RibbonGraph

end MellinAveraging.RibbonGraphs

import Mathlib

/-!
# Grouping a product of sums by coincident indices

The algebraic first step of App. A.1 (thermal moments of a determinantal process): a product of
`|B|` sums over the same index set `X` is a sum over set partitions `π` of `B` (which summation
indices coincide) and over injective labellings `h : π ↪ X` of the blocks:

  `∏_{a ∈ B} ∑_{j ∈ X} F a j = ∑_{π} ∑_{h : π ↪ X} ∏_{b ∈ π} ∏_{a ∈ b} F a (h b)`
  (`prod_sum_eq_sum_finpartition`).

A map `g : B → X` corresponds to the partition of `B` into its nonempty fibres together with the
injective labelling of the fibres by their values.
-/

open Finset

namespace MellinAveraging.ThermalMoments

variable {B X : Type*} [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]

/-- The parts of a partition of `univ`, as a type. -/
abbrev Parts (π : Finpartition (univ : Finset B)) : Type _ := {b // b ∈ π.parts}

/-- The block of `a` in `π`. -/
def blockOf (π : Finpartition (univ : Finset B)) (a : B) : Parts π :=
  ⟨π.part a, π.part_mem.2 (mem_univ a)⟩

/-- A chosen element of a block. -/
noncomputable def rep {π : Finpartition (univ : Finset B)} (b : Parts π) : B :=
  (π.nonempty_of_mem_parts b.2).choose

theorem rep_mem {π : Finpartition (univ : Finset B)} (b : Parts π) : rep b ∈ b.1 :=
  (π.nonempty_of_mem_parts b.2).choose_spec

theorem blockOf_rep {π : Finpartition (univ : Finset B)} (b : Parts π) : blockOf π (rep b) = b :=
  Subtype.ext (π.part_eq_of_mem b.2 (rep_mem b))

theorem blockOf_eq_iff {π : Finpartition (univ : Finset B)} (a : B) (b : Parts π) :
    blockOf π a = b ↔ a ∈ b.1 := by
  rw [← π.part_eq_iff_mem b.2, blockOf, Subtype.ext_iff]

theorem parts_eq_image_part (P : Finpartition (univ : Finset B)) :
    P.parts = univ.image P.part := by
  ext t
  simp only [mem_image, mem_univ, true_and]
  constructor
  · intro ht
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts ht
    exact ⟨a, P.part_eq_of_mem ht ha⟩
  · rintro ⟨a, rfl⟩
    exact P.part_mem.2 (mem_univ a)

theorem finpartition_ext_part {P Q : Finpartition (univ : Finset B)}
    (h : ∀ a, P.part a = Q.part a) : P = Q := by
  ext1
  rw [parts_eq_image_part, parts_eq_image_part]
  congr 1
  funext a
  exact h a

instance decidableRelKer (g : B → X) : DecidableRel (Setoid.ker g).r :=
  fun a b => decidable_of_iff (g a = g b) Iff.rfl

/-- The partition of `B` into the fibres of `g`. -/
def fiberPartition (g : B → X) : Finpartition (univ : Finset B) :=
  Finpartition.ofSetoid (Setoid.ker g)

omit [Fintype X] in
theorem mem_part_fiberPartition (g : B → X) (a a' : B) :
    a' ∈ (fiberPartition g).part a ↔ g a = g a' := by
  rw [fiberPartition, Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

omit [Fintype X] in
theorem mem_part_of_fiberPartition_eq {π : Finpartition (univ : Finset B)} {g : B → X}
    (hg : fiberPartition g = π) (a a' : B) : a' ∈ π.part a ↔ g a = g a' := by
  subst hg
  exact mem_part_fiberPartition g a a'

omit [Fintype X] in
theorem fiberPartition_comp_blockOf (π : Finpartition (univ : Finset B)) (h : Parts π ↪ X) :
    fiberPartition (fun a => h (blockOf π a)) = π := by
  refine finpartition_ext_part fun a => ?_
  ext a'
  rw [mem_part_fiberPartition, h.injective.eq_iff,
    π.mem_part_iff_part_eq_part (mem_univ a') (mem_univ a), blockOf, blockOf, Subtype.mk.injEq]
  exact eq_comm

/-- The injective labelling of the blocks of `fiberPartition g` by the values of `g`. -/
noncomputable def labelling (π : Finpartition (univ : Finset B)) (g : B → X)
    (hg : fiberPartition g = π) : Parts π ↪ X where
  toFun b := g (rep b)
  inj' := by
    intro b b' hbb'
    have h1 : rep b' ∈ π.part (rep b) := (mem_part_of_fiberPartition_eq hg _ _).2 hbb'
    have h2 : π.part (rep b) = b.1 := π.part_eq_of_mem b.2 (rep_mem b)
    rw [h2] at h1
    have h3 : π.part (rep b') = b.1 := π.part_eq_of_mem b.2 h1
    have h4 : π.part (rep b') = b'.1 := π.part_eq_of_mem b'.2 (rep_mem b')
    exact Subtype.ext (h3.symm.trans h4)

omit [Fintype X] in
theorem labelling_blockOf (π : Finpartition (univ : Finset B)) (g : B → X)
    (hg : fiberPartition g = π) (a : B) : labelling π g hg (blockOf π a) = g a := by
  show g (rep (blockOf π a)) = g a
  have h1 : rep (blockOf π a) ∈ π.part a := rep_mem (blockOf π a)
  exact ((mem_part_of_fiberPartition_eq hg _ _).1 h1).symm

/-- A product over `B` regrouped along the blocks of `π`. -/
theorem prod_eq_prod_parts {R : Type*} [CommMonoid R] (π : Finpartition (univ : Finset B))
    (f : B → R) : ∏ a, f a = ∏ b : Parts π, ∏ a ∈ b.1, f a := by
  rw [← Finset.prod_fiberwise (s := univ) (g := blockOf π) (f := f)]
  refine Finset.prod_congr rfl fun b _ => ?_
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext a
  simp [blockOf_eq_iff]

/-- **Grouping by coincident indices.**
`∏_{a ∈ B} ∑_{j ∈ X} F a j = ∑_{π} ∑_{h : π ↪ X} ∏_{b ∈ π} ∏_{a ∈ b} F a (h b)`. -/
theorem prod_sum_eq_sum_finpartition {R : Type*} [CommSemiring R] (F : B → X → R) :
    ∏ a, ∑ j, F a j =
      ∑ π : Finpartition (univ : Finset B), ∑ h : Parts π ↪ X, ∏ b : Parts π, ∏ a ∈ b.1, F a (h b) := by
  rw [Fintype.prod_sum]
  rw [← Finset.sum_fiberwise (s := univ) (g := fiberPartition) (f := fun g : B → X => ∏ a, F a (g a))]
  refine Finset.sum_congr rfl fun π _ => ?_
  symm
  refine Finset.sum_bij' (fun h _ => fun a => h (blockOf π a))
    (fun g hg => labelling π g (mem_filter.1 hg).2) ?_ ?_ ?_ ?_ ?_
  · intro h _
    simp only [mem_filter, mem_univ, true_and]
    exact fiberPartition_comp_blockOf π h
  · intro g _
    exact mem_univ _
  · intro h _
    ext b
    show h (blockOf π (rep b)) = h b
    rw [blockOf_rep]
  · intro g hg
    funext a
    exact labelling_blockOf π g _ a
  · intro h _
    rw [prod_eq_prod_parts π]
    refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun a ha => ?_
    show F a (h b) = F a (h (blockOf π a))
    rw [(blockOf_eq_iff a b).2 ha]

end MellinAveraging.ThermalMoments

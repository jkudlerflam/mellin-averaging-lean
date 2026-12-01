import MellinAveraging.RibbonGraphs.Gluing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Metric ribbon graphs

For a ribbon graph `Γ` with `n` labelled faces, a metric is a positive length for each edge
(edge = cycle of `σ₁`). The perimeter of face `i` is the sum of the lengths of the half-edges
in face `i` (an edge with both sides on face `i` counts twice). For `b ∈ ℝⁿ`,

  `P_Γ(b) = {ℓ ∈ ℝ_{>0}^{E(Γ)} : perimeter_i(ℓ) = b_i}`.

Proved here: `polytope_eq` (`P_Γ(b)` = open positive orthant ∩ preimage of `b` under the linear
perimeter map), `isOpen_pos`, `convex_polytope`, `polytope_bounded`; the lattice-point set
`latticePoints` / `latticeCount` with `mem_latticePoints` and `mem_latticePoints_iff` (integer
points of `P_Γ(b)`); the dual-graph formula `perimeter_eq_sum_mult`; `dualCount_congr`,
`dualMS2_eq`, `dualMS_eq_of_dualMS2`.

Not proved (removed at wrap-up): surjectivity of the perimeter map / `dim P_Γ(b) = E - n`,
isomorphism invariance of lattice counts, and the quotient type `M^comb_{g,n}(b)`.
-/

set_option linter.unusedSectionVars false

namespace MellinAveraging.RibbonGraphs

open Equiv Equiv.Perm Finset Function

namespace RibbonGraph

variable {H : Type*} [Fintype H] [DecidableEq H] {n : ℕ} (Γ : RibbonGraph H n)

/-! ## Edges and perimeters -/

/-- Edges: the cycles of `σ₁` (pairs of half-edges). -/
abbrev Edge := Quotient (SameCycle.setoid Γ.σ₁)

/-- The edge containing a half-edge. -/
def edgeOf (h : H) : Γ.Edge := Quotient.mk _ h

lemma card_edge : Fintype.card Γ.Edge = Γ.numEdges := rfl

lemma sameCycle_σ₁_iff (h h' : H) : Γ.σ₁.SameCycle h h' ↔ h' = h ∨ h' = Γ.σ₁ h := by
  rw [sameCycle_iff_exists_lt, ← cycleLen_eq_minimalPeriod, Γ.cycleLen_σ₁]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩

lemma edgeOf_eq_iff (h h' : H) : Γ.edgeOf h = Γ.edgeOf h' ↔ h' = h ∨ h' = Γ.σ₁ h := by
  rw [edgeOf, edgeOf, Quotient.eq]
  exact Γ.sameCycle_σ₁_iff h h'

lemma edgeOf_σ₁ (h : H) : Γ.edgeOf (Γ.σ₁ h) = Γ.edgeOf h :=
  (Γ.edgeOf_eq_iff _ _).2 (Or.inr (Γ.σ₁_invol h).symm)

lemma edgeOf_surjective : Function.Surjective Γ.edgeOf := Quotient.mk_surjective

/-- The perimeter of face `i`: the sum of the lengths of the half-edges of face `i`. -/
def perimeter {R : Type*} [AddCommMonoid R] (ℓ : Γ.Edge → R) (i : Fin n) : R :=
  ∑ h ∈ univ.filter (fun h => Γ.face h = i), ℓ (Γ.edgeOf h)

/-- The two faces adjacent to an edge, as an ordered pair `(min, max)`. -/
def dualPair : Γ.Edge → Fin n × Fin n :=
  Quotient.lift (fun h => (min (Γ.face h) (Γ.face (Γ.σ₁ h)), max (Γ.face h) (Γ.face (Γ.σ₁ h))))
    (by
      intro a b hab
      rcases (Γ.sameCycle_σ₁_iff a b).1 hab with rfl | rfl
      · rfl
      · simp only [Γ.σ₁_invol, min_comm, max_comm])

/-- Multiplicity of face `i` among the two sides `p` of an edge. -/
def mult (i : Fin n) (p : Fin n × Fin n) : ℕ :=
  (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)

lemma filter_edgeOf_eq (h₀ : H) :
    univ.filter (fun h => Γ.edgeOf h = Γ.edgeOf h₀) = {h₀, Γ.σ₁ h₀} := by
  ext h
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  rw [eq_comm, Γ.edgeOf_eq_iff]

lemma card_fiber_face (h₀ : H) (i : Fin n) :
    (univ.filter (fun h => Γ.edgeOf h = Γ.edgeOf h₀ ∧ Γ.face h = i)).card =
      mult i (Γ.dualPair (Γ.edgeOf h₀)) := by
  have hset : univ.filter (fun h => Γ.edgeOf h = Γ.edgeOf h₀ ∧ Γ.face h = i) =
      ({h₀, Γ.σ₁ h₀} : Finset H).filter (fun h => Γ.face h = i) := by
    rw [← Γ.filter_edgeOf_eq, Finset.filter_filter]
  rw [hset, Finset.card_filter, Finset.sum_pair (Γ.σ₁_ne h₀).symm]
  simp only [dualPair, edgeOf, Quotient.lift_mk, mult]
  rcases le_total (Γ.face h₀) (Γ.face (Γ.σ₁ h₀)) with hle | hle
  · simp only [min_eq_left hle, max_eq_right hle]
  · simp only [min_eq_right hle, max_eq_left hle]; rw [add_comm]

/-- Perimeters in terms of the dual graph: `perimeter_i ℓ = ∑ₑ ℓₑ · mult_i(e)`. -/
lemma perimeter_eq_sum_mult {R : Type*} [CommSemiring R] (ℓ : Γ.Edge → R) (i : Fin n) :
    Γ.perimeter ℓ i = ∑ e, ℓ e * (mult i (Γ.dualPair e) : R) := by
  rw [perimeter, ← Finset.sum_fiberwise (univ.filter fun h => Γ.face h = i) Γ.edgeOf]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨h₀, rfl⟩ := Γ.edgeOf_surjective e
  rw [Finset.sum_congr rfl (g := fun _ => ℓ (Γ.edgeOf h₀)) (fun h hh => by
    simp only [mem_filter] at hh; rw [hh.2]), Finset.sum_const, nsmul_eq_mul, mul_comm,
    ← Γ.card_fiber_face h₀ i, Finset.filter_filter]
  congr 3
  ext h
  simp only [mem_filter, mem_univ, true_and]
  exact and_comm

/-- The perimeter map `ℝ^E → ℝⁿ`. -/
def perimeterMap : (Γ.Edge → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun ℓ := Γ.perimeter ℓ
  map_add' ℓ ℓ' := by
    funext i; simp [perimeter, Finset.sum_add_distrib]
  map_smul' c ℓ := by
    funext i; simp [perimeter, Finset.mul_sum]

@[simp] lemma perimeterMap_apply (ℓ : Γ.Edge → ℝ) : Γ.perimeterMap ℓ = Γ.perimeter ℓ := rfl

/-- The polytope `P_Γ(b)` of metrics with prescribed perimeters. -/
def polytope (b : Fin n → ℝ) : Set (Γ.Edge → ℝ) :=
  {ℓ | (∀ e, 0 < ℓ e) ∧ Γ.perimeter ℓ = b}

lemma polytope_eq (b : Fin n → ℝ) :
    Γ.polytope b = {ℓ | ∀ e, 0 < ℓ e} ∩ Γ.perimeterMap ⁻¹' {b} := by
  ext ℓ; simp [polytope]

lemma isOpen_pos : IsOpen {ℓ : Γ.Edge → ℝ | ∀ e, 0 < ℓ e} := by
  have : {ℓ : Γ.Edge → ℝ | ∀ e, 0 < ℓ e} = ⋂ e, {ℓ | 0 < ℓ e} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun e => isOpen_lt continuous_const (continuous_apply e)

lemma convex_polytope (b : Fin n → ℝ) : Convex ℝ (Γ.polytope b) := by
  rw [polytope_eq]
  refine Convex.inter ?_ ?_
  · intro ℓ hℓ ℓ' hℓ' a c ha hc hac e
    simp only [Set.mem_setOf_eq] at hℓ hℓ' ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.lt_or_eq with ha' | rfl
    · have := mul_pos ha' (hℓ e); nlinarith [hℓ' e]
    · simp only [zero_add] at hac; subst hac; simpa using hℓ' e
  · exact (convex_singleton b).linear_preimage _

lemma polytope_bounded {b : Fin n → ℝ} {ℓ : Γ.Edge → ℝ} (hℓ : ℓ ∈ Γ.polytope b) (e : Γ.Edge) :
    ℓ e ≤ ∑ i, b i := by
  obtain ⟨h₀, rfl⟩ := Γ.edgeOf_surjective e
  have hle : ℓ (Γ.edgeOf h₀) ≤ Γ.perimeter ℓ (Γ.face h₀) :=
    Finset.single_le_sum (f := fun h => ℓ (Γ.edgeOf h)) (fun h _ => (hℓ.1 _).le)
      (by simp)
  have hle2 : Γ.perimeter ℓ (Γ.face h₀) ≤ ∑ i, Γ.perimeter ℓ i :=
    Finset.single_le_sum (f := fun i => Γ.perimeter ℓ i)
      (fun i _ => Finset.sum_nonneg fun h _ => (hℓ.1 _).le) (mem_univ _)
  rw [hℓ.2] at hle hle2
  linarith

/-! ## Lattice points -/

/-- Integer points of `P_Γ(b)`: positive integer edge lengths with perimeters `b`. -/
def latticePoints (b : Fin n → ℕ) : Finset (Γ.Edge → ℕ) :=
  (Fintype.piFinset fun _ => Finset.Icc 1 (∑ i, b i)).filter
    (fun ℓ => ∀ i, Γ.perimeter ℓ i = b i)

/-- The number of integer points of `P_Γ(b)`. -/
def latticeCount (b : Fin n → ℕ) : ℕ := (Γ.latticePoints b).card

lemma mem_latticePoints {b : Fin n → ℕ} {ℓ : Γ.Edge → ℕ} :
    ℓ ∈ Γ.latticePoints b ↔ (∀ e, 0 < ℓ e) ∧ ∀ i, Γ.perimeter ℓ i = b i := by
  simp only [latticePoints, mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun e => (h1 e).1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => ⟨h1 e, ?_⟩, h2⟩
    obtain ⟨h₀, rfl⟩ := Γ.edgeOf_surjective e
    have hle : ℓ (Γ.edgeOf h₀) ≤ Γ.perimeter ℓ (Γ.face h₀) :=
      Finset.single_le_sum (f := fun h => ℓ (Γ.edgeOf h)) (fun _ _ => Nat.zero_le _) (by simp)
    have hle2 : Γ.perimeter ℓ (Γ.face h₀) ≤ ∑ i, Γ.perimeter ℓ i :=
      Finset.single_le_sum (f := fun i => Γ.perimeter ℓ i) (fun _ _ => Nat.zero_le _)
        (mem_univ _)
    have : ∑ i, Γ.perimeter ℓ i = ∑ i, b i := Finset.sum_congr rfl fun i _ => h2 i
    omega

/-- Lattice points are exactly the integer points of the real polytope. -/
lemma mem_latticePoints_iff {b : Fin n → ℕ} {ℓ : Γ.Edge → ℕ} :
    ℓ ∈ Γ.latticePoints b ↔ (fun e => (ℓ e : ℝ)) ∈ Γ.polytope (fun i => (b i : ℝ)) := by
  rw [mem_latticePoints]
  simp only [polytope, Set.mem_setOf_eq, Nat.cast_pos, funext_iff, perimeter, ← Nat.cast_sum,
    Nat.cast_inj]

/-! ## The dual-graph lattice count -/

/-- Number of positive integer solutions `x : ι → ℕ` of `∑ₖ xₖ · mult_i(d k) = bᵢ`. -/
def dualCount {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → Fin n × Fin n)
    (b : Fin n → ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : ι => Finset.Icc 1 (∑ i, b i)).filter
    (fun x => ∀ i, ∑ k, x k * mult i (d k) = b i)).card

lemma dualCount_congr {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (d : ι → Fin n × Fin n) (d' : ι' → Fin n × Fin n) (E : ι ≃ ι') (hE : ∀ k, d' (E k) = d k)
    (b : Fin n → ℕ) : dualCount d' b = dualCount d b := by
  unfold dualCount
  refine Finset.card_bij' (fun x _ => x ∘ E) (fun x _ => x ∘ E.symm) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun k => hx.1 _, fun i => ?_⟩
    rw [← hx.2 i, ← Equiv.sum_comp E]
    simp [hE]
  · intro x hx
    simp only [mem_filter, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun k => hx.1 _, fun i => ?_⟩
    rw [← hx.2 i, ← Equiv.sum_comp E]
    simp [hE]
  · intro x _; funext k; simp
  · intro x _; funext k; simp

/-- The lattice count of an explicit list of dual pairs. -/
def listCount (l : List (Fin n × Fin n)) (b : Fin n → ℕ) : ℕ :=
  dualCount (fun k : Fin l.length => l.get k) b

/-- The multiset of dual pairs of the edges. -/
def dualMS : Multiset (Fin n × Fin n) := (univ : Finset Γ.Edge).val.map Γ.dualPair

/-- Doubling: the multiset of dual pairs read off from half-edges is twice `dualMS`. -/
def dualMS2 : Multiset (Fin n × Fin n) :=
  (univ : Finset H).val.map fun h => (min (Γ.face h) (Γ.face (Γ.σ₁ h)),
    max (Γ.face h) (Γ.face (Γ.σ₁ h)))

lemma dualMS2_eq : Γ.dualMS2 = 2 • Γ.dualMS := by
  have h1 : Γ.dualMS2 = ((univ : Finset H).val.map Γ.edgeOf).map Γ.dualPair := by
    rw [Multiset.map_map]; rfl
  have h2 : (univ : Finset H).val.map Γ.edgeOf = 2 • (univ : Finset Γ.Edge).val := by
    ext E
    obtain ⟨h₀, rfl⟩ := Γ.edgeOf_surjective E
    rw [Multiset.count_map, Multiset.count_nsmul, Multiset.count_univ]
    have : (Finset.univ : Finset H).val.filter (fun a => Γ.edgeOf h₀ = Γ.edgeOf a) =
        (univ.filter (fun h => Γ.edgeOf h = Γ.edgeOf h₀)).val := by
      simp only [Finset.filter_val]
      congr 1
      ext a
      exact eq_comm
    rw [this, Γ.filter_edgeOf_eq, Finset.card_val, Finset.card_pair (Γ.σ₁_ne h₀).symm]
  rw [h1, h2, Multiset.map_nsmul, dualMS]

lemma dualMS_eq_of_dualMS2 {l : List (Fin n × Fin n)} (hl : Γ.dualMS2 = 2 • (l : Multiset _)) :
    Γ.dualMS = l := by
  rw [dualMS2_eq] at hl
  ext p
  have := congrArg (Multiset.count p) hl
  rw [Multiset.count_nsmul, Multiset.count_nsmul] at this
  omega

end RibbonGraph

end MellinAveraging.RibbonGraphs

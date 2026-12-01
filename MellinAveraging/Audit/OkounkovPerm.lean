import MellinAveraging.AiryExpansion.PermTrace
import MellinAveraging.AiryExpansion.GenusInput

/-!
# Audit (Okounkov): permutation traces of the Airy kernel

Analytic and permutation-group input for the reduction of the paper's
`Literature.WittenKontsevichAiry` to Okounkov's Theorem 1 (`Audit/Okounkov.lean`).

* `permTrace_relabel`: relabelling the index set of a permutation trace.
* `corrIntegral_eq_detSum`: the Leibniz expansion of the determinantal correlation integral,
  `∫ ∏ e^{y_i x_i} det[K(x_i,x_j)] dx = ∑_σ sgn σ · Tr_σ(y)`.
* `permTrace_subtypeCongr`: a permutation trace factorizes over invariant blocks of indices.
* `detSum_eq_sum_cycle`: the cycle expansion of `∑_σ sgn σ · Tr_σ` according to the cycle through
  a distinguished index.
-/

noncomputable section

open MeasureTheory Finset
open scoped Real

namespace MellinAveraging.Audit

open MellinAveraging.Airy MellinAveraging.AiryExpansion

theorem airyKernel_symm (a b : ℝ) : airyKernel a b = airyKernel b a := by
  unfold airyKernel
  simp_rw [mul_comm (Ai (a + _))]

/-! ## Relabelling -/

section Relabel

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Relabelling the indices of a permutation trace along `e : ι' ≃ ι`. -/
theorem permTrace_relabel (e : ι' ≃ ι) (σ : Equiv.Perm ι') (y : ι → ℝ) :
    permTrace (e.permCongr σ) y = permTrace σ (y ∘ e) := by
  unfold permTrace
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e
  rw [← hmp.integral_comp' (permTraceIntegrand (e.permCongr σ) y)]
  congr 1
  funext z
  unfold permTraceIntegrand
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Function.comp_apply,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

end Relabel

/-! ## The Leibniz expansion -/

section Leibniz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∑_σ sgn σ · Tr_σ(y)`. -/
def detSum (y : ι → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * permTrace σ y

/-- **Leibniz expansion** of the correlation integral. -/
theorem corrIntegral_eq_detSum (y : ι → ℝ) (hy : ∀ i, 0 < y i) :
    corrIntegral y = detSum y := by
  unfold corrIntegral detSum
  have h : ∀ x : ι → ℝ, (∏ i, Real.exp (y i * x i)) *
      (Matrix.of fun i j => airyKernel (x i) (x j)).det =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * permTraceIntegrand σ y x := by
    intro x
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold permTraceIntegrand
    rw [Finset.prod_mul_distrib]
    simp only [Matrix.of_apply]
    simp_rw [airyKernel_symm (x (σ _))]
    ring
  simp_rw [h]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul]
    rfl
  · intro σ _
    exact (integrable_permTraceIntegrand σ hy).const_mul _

/-- `detSum` is invariant under relabelling. -/
theorem detSum_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (y : ι → ℝ) : detSum (y ∘ e) = detSum y := by
  unfold detSum
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  rw [Equiv.Perm.sign_permCongr, permTrace_relabel]

end Leibniz

/-! ## Factorization over an invariant set of indices -/

section Factor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A permutation trace of `γ ⊕ σ'` (acting on `{p}` and `{¬p}`) is the product of the traces. -/
theorem permTrace_subtypeCongr (p : ι → Prop) [DecidablePred p] (γ : Equiv.Perm {i // p i})
    (σ' : Equiv.Perm {i // ¬ p i}) (y : ι → ℝ) :
    permTrace (γ.subtypeCongr σ') y =
      permTrace γ (fun i => y i) * permTrace σ' (fun i => y i) := by
  unfold permTrace
  have hmp := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  set G : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) → ℝ := fun z =>
    permTraceIntegrand γ (fun i => y i) z.1 * permTraceIntegrand σ' (fun i => y i) z.2 with hG
  have key : ∀ x : ι → ℝ, permTraceIntegrand (γ.subtypeCongr σ') y x =
      G (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p x) := by
    intro x
    simp only [hG]
    unfold permTraceIntegrand
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Equiv.Perm.subtypeCongr.left_apply_subtype]
      rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Equiv.Perm.subtypeCongr.right_apply_subtype]
      rfl
  simp_rw [key]
  rw [hmp.integral_comp' G]
  exact integral_prod_mul (μ := volume) (ν := volume) _ _

end Factor

/-! ## Full cycles -/

section Full

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A permutation with a single orbit (a cyclic permutation of all of `κ`). -/
def IsFull (γ : Equiv.Perm κ) : Prop := ∀ x y, γ.SameCycle x y

instance (γ : Equiv.Perm κ) : Decidable (IsFull γ) := by unfold IsFull; infer_instance

omit [DecidableEq κ] in
theorem IsFull.apply_ne {γ : Equiv.Perm κ} (h : IsFull γ) (h2 : 2 ≤ Fintype.card κ) (x : κ) :
    γ x ≠ x := by
  intro hx
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card h2 x
  exact hy ((h x y).eq_of_left hx).symm

omit [DecidableEq κ] in
theorem IsFull.isCycle {γ : Equiv.Perm κ} (h : IsFull γ) (h2 : 2 ≤ Fintype.card κ) :
    γ.IsCycle := by
  have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := hne
  exact ⟨x, h.apply_ne h2 x, fun y _ => h x y⟩

theorem IsFull.support_eq {γ : Equiv.Perm κ} (h : IsFull γ) (h2 : 2 ≤ Fintype.card κ) :
    γ.support = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun x => Equiv.Perm.mem_support.mpr (h.apply_ne h2 x)

/-- The sign of a full cycle of `ℓ ≥ 1` elements is `(-1)^(ℓ+1)`. -/
theorem IsFull.sign_eq {γ : Equiv.Perm κ} (h : IsFull γ) (hκ : 0 < Fintype.card κ) :
    ((Equiv.Perm.sign γ : ℤ) : ℝ) = (-1) ^ (Fintype.card κ + 1) := by
  rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
  · have h1 : Fintype.card κ = 1 := by omega
    have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp h1.le
    rw [Subsingleton.elim γ 1, h1]
    simp
  · rw [(h.isCycle h2).sign, h.support_eq h2, Finset.card_univ]
    push_cast
    ring

/-- `∑_{γ full cycle} sgn γ · Tr_γ(w)`. -/
def cycSum (w : κ → ℝ) : ℝ :=
  ∑ γ ∈ Finset.univ.filter (fun γ : Equiv.Perm κ => IsFull γ),
    ((Equiv.Perm.sign γ : ℤ) : ℝ) * permTrace γ w

omit [Fintype κ] [DecidableEq κ] in
theorem sameCycle_permCongr {κ' : Type*} (e : κ' ≃ κ) (γ : Equiv.Perm κ') (a b : κ') :
    (e.permCongr γ).SameCycle (e a) (e b) ↔ γ.SameCycle a b := by
  have hz : ∀ k : ℤ, (e.permCongr γ) ^ k = e.permCongr (γ ^ k) := fun k =>
    (map_zpow e.permCongrHom γ k).symm
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hz, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hk
    exact e.injective hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hk]

omit [Fintype κ] [DecidableEq κ] in
theorem isFull_permCongr_iff {κ' : Type*} (e : κ' ≃ κ) (γ : Equiv.Perm κ') :
    IsFull (e.permCongr γ) ↔ IsFull γ := by
  constructor
  · intro h a b
    exact (sameCycle_permCongr e γ a b).mp (h _ _)
  · intro h x y
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
    exact (sameCycle_permCongr e γ _ _).mpr (h _ _)

theorem cycSum_comp_equiv {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (e : κ' ≃ κ)
    (w : κ → ℝ) : cycSum (w ∘ e) = cycSum w := by
  unfold cycSum
  refine Finset.sum_equiv e.permCongr (fun γ => ?_) (fun γ _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isFull_permCongr_iff e γ).symm
  · rw [Equiv.Perm.sign_permCongr, permTrace_relabel]

end Full

/-! ## Cycle expansion -/

section CycleExpansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orbit of `i₀` under `σ`. -/
def orbitFinset (σ : Equiv.Perm ι) (i₀ : ι) : Finset ι :=
  Finset.univ.filter fun j => σ.SameCycle i₀ j

omit [Fintype ι] [DecidableEq ι] in
theorem subtypeCongr_zpow (p : ι → Prop) [DecidablePred p] (γ : Equiv.Perm {i // p i})
    (σ' : Equiv.Perm {i // ¬ p i}) (k : ℤ) :
    (γ.subtypeCongr σ') ^ k = (γ ^ k).subtypeCongr (σ' ^ k) := by
  have h := map_zpow (Equiv.Perm.subtypeCongrHom p) (γ, σ') k
  have hk : (γ, σ') ^ k = (γ ^ k, σ' ^ k) := rfl
  rw [hk] at h
  simpa using h.symm

theorem orbitFinset_subtypeCongr {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ S)
    (γ : Equiv.Perm {i // i ∈ S}) (σ' : Equiv.Perm {i // i ∉ S}) (hγ : IsFull γ) :
    orbitFinset (γ.subtypeCongr σ') i₀ = S := by
  ext j
  simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    rw [subtypeCongr_zpow, Equiv.Perm.subtypeCongr.left_apply _ _ hi₀] at hk
    rw [← hk]
    exact ((γ ^ k) ⟨i₀, hi₀⟩).2
  · intro hj
    obtain ⟨k, hk⟩ := hγ ⟨i₀, hi₀⟩ ⟨j, hj⟩
    refine ⟨k, ?_⟩
    rw [subtypeCongr_zpow, Equiv.Perm.subtypeCongr.left_apply _ _ hi₀, hk]

/-- **Cycle expansion**: group the permutations by the orbit `S` of `i₀`. -/
theorem detSum_eq_sum_cycle (i₀ : ι) (y : ι → ℝ) :
    detSum y = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i₀ ∈ S),
      cycSum (fun i : {i // i ∈ S} => y i) * detSum (fun i : {i // i ∉ S} => y i) := by
  unfold detSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.filter (fun S : Finset ι => i₀ ∈ S)) (g := fun σ => orbitFinset σ i₀)
    (by intro σ _; simp [orbitFinset, Equiv.Perm.SameCycle.refl])]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hi₀ : i₀ ∈ S := (Finset.mem_filter.mp hS).2
  unfold cycSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun q => q.1.subtypeCongr q.2) ?_ ?_ ?_ ?_
  · rintro ⟨γ, σ'⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact orbitFinset_subtypeCongr hi₀ γ σ' hq
  · intro q₁ _ q₂ _ h
    exact Equiv.Perm.subtypeCongrHom_injective (fun i => i ∈ S) h
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    have hS : ∀ j, σ j ∈ S ↔ j ∈ S := by
      intro j
      rw [← hσ]
      simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Equiv.Perm.sameCycle_apply_right
    have hS' : ∀ j, ¬ σ j ∈ S ↔ ¬ j ∈ S := fun j => not_congr (hS j)
    refine ⟨(σ.subtypePerm hS, σ.subtypePerm hS'), ?_, ?_⟩
    · simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
        Finset.coe_univ, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
      intro x y
      rw [Equiv.Perm.sameCycle_subtypePerm]
      have hx0 : (x : ι) ∈ orbitFinset σ i₀ := by rw [hσ]; exact x.2
      have hy0 : (y : ι) ∈ orbitFinset σ i₀ := by rw [hσ]; exact y.2
      have hx : σ.SameCycle i₀ x := by simpa [orbitFinset] using hx0
      have hy : σ.SameCycle i₀ y := by simpa [orbitFinset] using hy0
      exact hx.symm.trans hy
    · ext j
      by_cases hj : j ∈ S
      · simp [Equiv.Perm.subtypeCongr.left_apply _ _ hj]
      · simp [Equiv.Perm.subtypeCongr.right_apply _ _ hj]
  · rintro ⟨γ, σ'⟩ _
    simp only
    rw [Equiv.Perm.sign_subtypeCongr, permTrace_subtypeCongr (fun i => i ∈ S)]
    simp only [Units.val_mul, Int.cast_mul]
    rw [mul_mul_mul_comm]
    congr
    all_goals exact Subsingleton.elim _ _

end CycleExpansion

end MellinAveraging.Audit

import Mathlib

/-!
# Phase configurations, perfect matchings and the Wick sum

Combinatorial core of the comparison between uniform-phase averages and Gaussian (Wick)
averages: §4.3 of the paper (text after eq:Gij, the collision count before eq:degree) and §4.2
(the two-point function of `V_0` with uniform phases).

## Set-up
A *factor* is a trigonometric polynomial of degree one in independent phases `θ_ℓ`, `ℓ ∈ Λ`,
`Y_r(θ) = ∑_ℓ (w_r(ℓ,+) e^{iθ_ℓ} + w_r(ℓ,-) e^{-iθ_ℓ})`.
Its terms are labelled by *atoms* `a = (ℓ, s) ∈ Λ × Bool` (`true` is the sign `+`), and
`flipAtom (ℓ, s) = (ℓ, !s)` is the conjugate atom.  Expanding `Y_1 ⋯ Y_n` gives a sum over
*configurations* `c : Fin n → Λ × Bool` with weight `wt w c = ∏_r w_r(c_r)`.

* `Balanced c`: every atom occurs as often as its conjugate.  These are exactly the
  configurations surviving the phase average (`PhaseAverage.lean`), so the phase moment is
  `phaseSum w = ∑_{c balanced} wt w c`.
* `IsMatching π`, `matchings n`: perfect matchings of `Fin n` (fixed-point-free involutions);
  `firsts π` lists each pair once (as `r < π r`).
* `Compat π c`: `c` pairs every atom with its conjugate along `π`.
* `pairCov u v = ∑_a u(a) v(ā)`: the covariance `⟨Y Y'⟩` of two factors.
* `wick w = ∑_π ∏_{pairs} pairCov`: the Gaussian (Wick/Isserlis) sum with that covariance.
* `Collision c`: some phase label is used by three or more factors.

## Results
* `balanced_of_compat`, `exists_matching_of_balanced`, `matching_unique`: a configuration is
  balanced iff it is compatible with a matching, and without collisions that matching is unique.
* `sum_compat_eq_prod`: for a fixed matching, the configurations compatible with it factorize
  over the pairs (`wick_eq_sum_numMatch`: `wick w = ∑_c #{π compatible with c} · wt w c`).
* `wick_sub_phaseSum`: **the Wick sum and the phase sum differ only on configurations with a
  collision**.
* `sum_compat_collision_le`: for one matching, the collision configurations have total weight at
  most `C(m,2) ρ ∏_{pairs} pairCov`, if each single label carries at most the fraction `ρ` of
  each pair covariance.
* `norm_phaseSum_sub_wick_le`: `‖phaseSum w - wick w‖ ≤ C(n/2, 2) ρ wick |w|`;
  `phaseSum_le_wick`, `wick_sub_phaseSum_le`: for nonnegative weights,
  `0 ≤ wick w - phaseSum w ≤ C(n/2, 2) ρ wick w`.
-/

open Finset

namespace MellinAveraging.PhaseWick

/-! ## Atoms -/

section Atoms

variable {Λ : Type*}

/-- The conjugate atom: `e^{iθ_ℓ} ↔ e^{-iθ_ℓ}`. -/
def flipAtom (a : Λ × Bool) : Λ × Bool := (a.1, !a.2)

@[simp] lemma flipAtom_fst (a : Λ × Bool) : (flipAtom a).1 = a.1 := rfl

@[simp] lemma flipAtom_snd (a : Λ × Bool) : (flipAtom a).2 = !a.2 := rfl

@[simp] lemma flipAtom_mk (l : Λ) (b : Bool) : flipAtom (l, b) = (l, !b) := rfl

@[simp] lemma flipAtom_flipAtom (a : Λ × Bool) : flipAtom (flipAtom a) = a := by
  obtain ⟨l, b⟩ := a
  cases b <;> rfl

lemma flipAtom_ne (a : Λ × Bool) : flipAtom a ≠ a := by
  obtain ⟨l, b⟩ := a
  cases b <;> simp

lemma flipAtom_eq_iff {a b : Λ × Bool} : flipAtom a = b ↔ a = flipAtom b := by
  constructor <;> rintro rfl <;> simp

end Atoms

/-! ## Perfect matchings -/

section Matchings

variable {n : ℕ}

/-- A perfect matching of `Fin n`, as a fixed-point-free involution. -/
def IsMatching (π : Equiv.Perm (Fin n)) : Prop := ∀ r, π (π r) = r ∧ π r ≠ r

instance (π : Equiv.Perm (Fin n)) : Decidable (IsMatching π) := by
  unfold IsMatching; infer_instance

/-- All perfect matchings of `Fin n`. -/
def matchings (n : ℕ) : Finset (Equiv.Perm (Fin n)) := {π | IsMatching π}

@[simp] lemma mem_matchings {π : Equiv.Perm (Fin n)} : π ∈ matchings n ↔ IsMatching π := by
  simp [matchings]

/-- The first elements `r < π r` of the pairs `{r, π r}` of a matching. -/
def firsts (π : Equiv.Perm (Fin n)) : Finset (Fin n) := {r | r < π r}

@[simp] lemma mem_firsts {π : Equiv.Perm (Fin n)} {r : Fin n} : r ∈ firsts π ↔ r < π r := by
  simp [firsts]

namespace IsMatching

variable {π : Equiv.Perm (Fin n)}

lemma apply_apply (hπ : IsMatching π) (r : Fin n) : π (π r) = r := (hπ r).1

lemma apply_ne (hπ : IsMatching π) (r : Fin n) : π r ≠ r := (hπ r).2

lemma lt_of_not_lt (hπ : IsMatching π) {r : Fin n} (h : ¬ r < π r) : π r < π (π r) := by
  rw [hπ.apply_apply]
  exact lt_of_le_of_ne (not_lt.mp h) (hπ.apply_ne r)

lemma not_lt_of_lt (hπ : IsMatching π) {r : Fin n} (h : r < π r) : ¬ π r < π (π r) := by
  rw [hπ.apply_apply]
  exact not_lt.mpr h.le

/-- A matching of `Fin n` has `n / 2` pairs. -/
lemma card_firsts_mul_two (hπ : IsMatching π) : #(firsts π) * 2 = n := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun r => r < π r)
  have h2 : #({r ∈ (univ : Finset (Fin n)) | ¬ r < π r}) = #(firsts π) := by
    apply card_nbij' π π
    · intro r hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, firsts] at hr ⊢
      exact hπ.lt_of_not_lt hr
    · intro r hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, firsts] at hr ⊢
      exact hπ.not_lt_of_lt hr
    · intro r _; exact hπ.apply_apply r
    · intro r _; exact hπ.apply_apply r
  simp only [card_univ, Fintype.card_fin] at h1
  rw [h2] at h1
  have h3 : #(firsts π) + #(firsts π) = n := h1
  omega

lemma card_firsts (hπ : IsMatching π) : #(firsts π) = n / 2 := by
  have := hπ.card_firsts_mul_two
  omega

/-- A product over `Fin n` regrouped along the pairs of a matching. -/
lemma prod_eq_prod_firsts {M : Type*} [CommMonoid M] (hπ : IsMatching π) (F : Fin n → M) :
    ∏ r, F r = ∏ r ∈ firsts π, (F r * F (π r)) := by
  rw [prod_mul_distrib, ← prod_filter_mul_prod_filter_not univ (fun r => r < π r)]
  congr 1
  apply prod_nbij' π π
  · intro r hr
    simp only [mem_filter, mem_univ, true_and, mem_firsts] at hr ⊢
    exact hπ.lt_of_not_lt hr
  · intro r hr
    simp only [mem_filter, mem_univ, true_and, mem_firsts] at hr ⊢
    exact hπ.not_lt_of_lt hr
  · intro r _; exact hπ.apply_apply r
  · intro r _; exact hπ.apply_apply r
  · intro r _; rw [hπ.apply_apply]

end IsMatching

end Matchings

/-! ## Configurations -/

section Configurations

variable {Λ : Type*} [DecidableEq Λ] {n : ℕ}

/-- `c` pairs each atom with its conjugate along the matching `π`. -/
def Compat (π : Equiv.Perm (Fin n)) (c : Fin n → Λ × Bool) : Prop :=
  ∀ r, c (π r) = flipAtom (c r)

instance (π : Equiv.Perm (Fin n)) (c : Fin n → Λ × Bool) : Decidable (Compat π c) := by
  unfold Compat; infer_instance

/-- Every atom occurs in `c` as often as its conjugate. -/
def Balanced (c : Fin n → Λ × Bool) : Prop :=
  ∀ a, #{r | c r = a} = #{r | c r = flipAtom a}

instance [Fintype Λ] (c : Fin n → Λ × Bool) : Decidable (Balanced c) := by
  unfold Balanced; infer_instance

/-- Some phase label is used by three distinct factors. -/
def Collision (c : Fin n → Λ × Bool) : Prop :=
  ∃ r s t, r ≠ s ∧ s ≠ t ∧ r ≠ t ∧ (c r).1 = (c s).1 ∧ (c s).1 = (c t).1

instance (c : Fin n → Λ × Bool) : Decidable (Collision c) := by
  unfold Collision; infer_instance

/-- A configuration compatible with a matching is balanced. -/
theorem balanced_of_compat {π : Equiv.Perm (Fin n)} (hπ : IsMatching π) {c : Fin n → Λ × Bool}
    (hc : Compat π c) : Balanced c := by
  intro a
  apply card_nbij' π π
  · intro r hr
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    rw [hc, hr]
  · intro r hr
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    rw [hc, hr, flipAtom_flipAtom]
  · intro r _; exact hπ.apply_apply r
  · intro r _; exact hπ.apply_apply r

/-- A balanced configuration is compatible with some matching: pair each `+` atom with a `-`
atom of the same label. -/
theorem exists_matching_of_balanced [Fintype Λ] {c : Fin n → Λ × Bool} (hc : Balanced c) :
    ∃ π, IsMatching π ∧ Compat π c := by
  have hcard : ∀ a, Fintype.card {r // c r = a} = Fintype.card {r // flipAtom (c r) = a} := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp_rw [flipAtom_eq_iff]
    exact hc a
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n), ∀ r, c (τ r) = flipAtom (c r) := by
    refine ⟨Equiv.ofFiberEquiv (fun a => Fintype.equivOfCardEq (hcard a)), fun r => ?_⟩
    have := Equiv.ofFiberEquiv_map (fun a => Fintype.equivOfCardEq (hcard a)) r
    rw [← this, flipAtom_flipAtom]
  have hτs : ∀ r, c (τ.symm r) = flipAtom (c r) := by
    intro r
    have := hτ (τ.symm r)
    rw [Equiv.apply_symm_apply] at this
    rw [this, flipAtom_flipAtom]
  let f : Fin n → Fin n := fun r => if (c r).2 then τ r else τ.symm r
  have hf : ∀ r, c (f r) = flipAtom (c r) := by
    intro r
    simp only [f]
    split_ifs
    exacts [hτ r, hτs r]
  have hinv : Function.Involutive f := by
    intro r
    by_cases h : (c r).2
    · have h1 : f r = τ r := if_pos h
      have h2 : (c (τ r)).2 = false := by rw [hτ r]; simp [h]
      rw [h1]
      simp only [f, h2, Bool.false_eq_true, if_false, Equiv.symm_apply_apply]
    · have h1 : f r = τ.symm r := if_neg h
      have h2 : (c (τ.symm r)).2 = true := by rw [hτs r]; simpa using h
      rw [h1]
      simp only [f, h2, if_true, Equiv.apply_symm_apply]
  refine ⟨Function.Involutive.toPerm f hinv, fun r => ⟨hinv r, fun h => ?_⟩, hf⟩
  rw [Function.Involutive.coe_toPerm] at h
  have := hf r
  rw [h] at this
  exact flipAtom_ne _ this.symm

/-- Without collisions, the compatible matching is unique. -/
theorem matching_unique {c : Fin n → Λ × Bool} (hc : ¬ Collision c) {π π' : Equiv.Perm (Fin n)}
    (hπ : IsMatching π) (h : Compat π c) (hπ' : IsMatching π') (h' : Compat π' c) : π = π' := by
  refine Equiv.ext fun r => ?_
  by_contra hne
  refine hc ⟨r, π r, π' r, (hπ.apply_ne r).symm, hne, (hπ'.apply_ne r).symm, ?_, ?_⟩
  · rw [h r]; rfl
  · rw [h r, h' r]

/-! ### Factorization along a matching -/

variable {π : Equiv.Perm (Fin n)}

/-- Extend data on the first elements of the pairs to a compatible configuration. -/
def extend (hπ : IsMatching π) (d : {r // r < π r} → Λ × Bool) (r : Fin n) : Λ × Bool :=
  if h : r < π r then d ⟨r, h⟩ else flipAtom (d ⟨π r, hπ.lt_of_not_lt h⟩)

lemma extend_of_lt (hπ : IsMatching π) (d : {r // r < π r} → Λ × Bool) {r : Fin n}
    (h : r < π r) : extend hπ d r = d ⟨r, h⟩ := dif_pos h

lemma extend_of_not_lt (hπ : IsMatching π) (d : {r // r < π r} → Λ × Bool) {r : Fin n}
    (h : ¬ r < π r) : extend hπ d r = flipAtom (d ⟨π r, hπ.lt_of_not_lt h⟩) := dif_neg h

lemma compat_extend (hπ : IsMatching π) (d : {r // r < π r} → Λ × Bool) :
    Compat π (extend hπ d) := by
  intro r
  by_cases h : r < π r
  · rw [extend_of_not_lt hπ d (hπ.not_lt_of_lt h), extend_of_lt hπ d h]
    congr 2
    exact Subtype.ext (hπ.apply_apply r)
  · rw [extend_of_lt hπ d (hπ.lt_of_not_lt h), extend_of_not_lt hπ d h, flipAtom_flipAtom]

/-- Compatible configurations ↔ free choices of one atom per pair. -/
def compatEquiv (hπ : IsMatching π) :
    {c : Fin n → Λ × Bool // Compat π c} ≃ ({r // r < π r} → Λ × Bool) where
  toFun c x := c.1 x.1
  invFun d := ⟨extend hπ d, compat_extend hπ d⟩
  left_inv c := by
    obtain ⟨c, hc⟩ := c
    apply Subtype.ext
    funext r
    show extend hπ (fun x => c x.1) r = c r
    by_cases h : r < π r
    · exact extend_of_lt hπ (fun x => c x.1) h
    · rw [extend_of_not_lt hπ _ h, hc r, flipAtom_flipAtom]
  right_inv d := by
    funext x
    exact extend_of_lt hπ d x.2

lemma sum_compat_eq {M : Type*} [AddCommMonoid M] [Fintype Λ] (hπ : IsMatching π)
    (F : (Fin n → Λ × Bool) → M) :
    ∑ c with Compat π c, F c = ∑ d : {r // r < π r} → Λ × Bool, F (extend hπ d) := by
  rw [sum_subtype (p := fun c : Fin n → Λ × Bool => Compat π c) _ (fun c => by simp) F]
  exact Fintype.sum_equiv (compatEquiv hπ) _ _ (fun c => by
    obtain ⟨c, hc⟩ := c
    congr 1
    exact congrArg Subtype.val ((compatEquiv hπ).left_inv ⟨c, hc⟩).symm)

/-- The weight `∏_r w_r(c_r)` of a configuration. -/
def wt {R : Type*} [CommMonoid R] (w : Fin n → Λ × Bool → R) (c : Fin n → Λ × Bool) : R :=
  ∏ r, w r (c r)

lemma wt_extend {R : Type*} [CommMonoid R] (hπ : IsMatching π) (w : Fin n → Λ × Bool → R)
    (d : {r // r < π r} → Λ × Bool) :
    wt w (extend hπ d) = ∏ x : {r // r < π r}, (w x (d x) * w (π x) (flipAtom (d x))) := by
  rw [wt, hπ.prod_eq_prod_firsts]
  rw [prod_subtype (firsts π) (fun r => mem_firsts)]
  refine prod_congr rfl fun x _ => ?_
  rw [compat_extend hπ d, extend_of_lt hπ d x.2]

/-- The covariance `⟨Y Y'⟩ = ∑_a u(a) v(ā)` of two factors with weights `u`, `v`. -/
def pairCov [Fintype Λ] {R : Type*} [CommSemiring R] (u v : Λ × Bool → R) : R :=
  ∑ a, u a * v (flipAtom a)

/-- **Factorization**: the configurations compatible with a matching contribute
`∏_{pairs} pairCov`. -/
theorem sum_compat_eq_prod [Fintype Λ] {R : Type*} [CommSemiring R] (hπ : IsMatching π)
    (w : Fin n → Λ × Bool → R) :
    ∑ c with Compat π c, wt w c = ∏ r ∈ firsts π, pairCov (w r) (w (π r)) := by
  rw [sum_compat_eq hπ, prod_subtype (firsts π) (fun r => mem_firsts)]
  simp_rw [wt_extend hπ w]
  exact (Fintype.prod_sum
    (fun (x : {r // r < π r}) (a : Λ × Bool) => w x a * w (π x) (flipAtom a))).symm

/-! ### Wick sum and phase sum -/

/-- The Gaussian (Wick) sum `∑_π ∏_{pairs} ⟨Y_r Y_{π r}⟩`. -/
def wick [Fintype Λ] {R : Type*} [CommSemiring R] (w : Fin n → Λ × Bool → R) : R :=
  ∑ π ∈ matchings n, ∏ r ∈ firsts π, pairCov (w r) (w (π r))

/-- The uniform-phase moment, as a sum over balanced configurations. -/
def phaseSum [Fintype Λ] {R : Type*} [CommSemiring R] (w : Fin n → Λ × Bool → R) : R :=
  ∑ c with Balanced c, wt w c

/-- The number of matchings compatible with a configuration. -/
def numMatch (c : Fin n → Λ × Bool) : ℕ := #{π ∈ matchings n | Compat π c}

theorem wick_eq_sum_numMatch [Fintype Λ] {R : Type*} [CommSemiring R]
    (w : Fin n → Λ × Bool → R) : wick w = ∑ c, (numMatch c : R) * wt w c := by
  have : wick w = ∑ π ∈ matchings n, ∑ c with Compat π c, wt w c := by
    refine sum_congr rfl fun π hπ => ?_
    rw [sum_compat_eq_prod (mem_matchings.mp hπ)]
  rw [this]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, numMatch]

lemma numMatch_eq_zero [Fintype Λ] {c : Fin n → Λ × Bool} (hc : ¬ Balanced c) :
    numMatch c = 0 := by
  rw [numMatch, card_eq_zero, filter_eq_empty_iff]
  intro π hπ hcomp
  exact hc (balanced_of_compat (mem_matchings.mp hπ) hcomp)

lemma one_le_numMatch [Fintype Λ] {c : Fin n → Λ × Bool} (hc : Balanced c) :
    1 ≤ numMatch c := by
  obtain ⟨π, hπ, hcomp⟩ := exists_matching_of_balanced hc
  exact card_pos.mpr ⟨π, mem_filter.mpr ⟨mem_matchings.mpr hπ, hcomp⟩⟩

lemma numMatch_of_not_collision [Fintype Λ] {c : Fin n → Λ × Bool} (hcol : ¬ Collision c) :
    numMatch c = if Balanced c then 1 else 0 := by
  split_ifs with hc
  · obtain ⟨π, hπ, hcomp⟩ := exists_matching_of_balanced hc
    rw [numMatch, card_eq_one]
    refine ⟨π, ?_⟩
    ext π'
    simp only [mem_filter, mem_matchings, mem_singleton]
    constructor
    · rintro ⟨hπ', hcomp'⟩
      exact matching_unique hcol hπ' hcomp' hπ hcomp
    · rintro rfl
      exact ⟨hπ, hcomp⟩
  · exact numMatch_eq_zero hc

/-- **Wick sum minus phase sum is carried by collisions.** -/
theorem wick_sub_phaseSum [Fintype Λ] {R : Type*} [CommRing R] (w : Fin n → Λ × Bool → R) :
    wick w - phaseSum w =
      ∑ c with Collision c, ((numMatch c : R) - if Balanced c then 1 else 0) * wt w c := by
  rw [wick_eq_sum_numMatch, phaseSum, sum_filter (fun c => Balanced c), ← sum_sub_distrib,
    sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases hcol : Collision c
  · rw [if_pos hcol]; split_ifs <;> ring
  · rw [if_neg hcol, numMatch_of_not_collision hcol]
    split_ifs <;> push_cast <;> ring

/-! ### The collision bound for one matching -/

lemma collision_extend (hπ : IsMatching π) {d : {r // r < π r} → Λ × Bool}
    (h : Collision (extend hπ d)) :
    ∃ s ∈ powersetCard 2 (univ : Finset {r // r < π r}), ∃ l : Λ, ∀ x ∈ s, (d x).1 = l := by
  classical
  let rep : Fin n → {r // r < π r} := fun r =>
    if h : r < π r then ⟨r, h⟩ else ⟨π r, hπ.lt_of_not_lt h⟩
  have hlab : ∀ r, (extend hπ d r).1 = (d (rep r)).1 := by
    intro r
    by_cases h : r < π r
    · rw [extend_of_lt hπ d h]; simp only [rep, dif_pos h]
    · rw [extend_of_not_lt hπ d h, flipAtom_fst]; simp only [rep, dif_neg h]
  have hmem : ∀ r, r = (rep r).1 ∨ r = π (rep r).1 := by
    intro r
    by_cases h : r < π r
    · left; simp only [rep, dif_pos h]
    · right; simp only [rep, dif_neg h]; exact (hπ.apply_apply r).symm
  obtain ⟨r, s, t, hrs, hst, hrt, h1, h2⟩ := h
  have key : rep r ≠ rep s ∨ rep s ≠ rep t := by
    by_cases e1 : rep r = rep s
    · by_cases e2 : rep s = rep t
      · exfalso
        have hr := hmem r
        have hs := hmem s
        have ht := hmem t
        rw [e1, e2] at hr
        rw [e2] at hs
        generalize rep t = x at hr hs ht
        rcases hr with hr | hr <;> rcases hs with hs | hs <;> rcases ht with ht | ht <;>
          subst hr hs ht <;> first | exact hrs rfl | exact hst rfl | exact hrt rfl
      · exact Or.inr e2
    · exact Or.inl e1
  rcases key with k | k
  · refine ⟨{rep r, rep s}, ?_, (d (rep r)).1, ?_⟩
    · rw [mem_powersetCard]; exact ⟨subset_univ _, card_pair k⟩
    · intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · rfl
      · rw [← hlab, ← hlab, h1]
  · refine ⟨{rep s, rep t}, ?_, (d (rep s)).1, ?_⟩
    · rw [mem_powersetCard]; exact ⟨subset_univ _, card_pair k⟩
    · intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · rfl
      · rw [← hlab, ← hlab, h2]

lemma prod_ite_mem_compl {X M : Type*} [Fintype X] [DecidableEq X] [CommMonoid M]
    (s : Finset X) (f g : X → M) :
    ∏ x, (if x ∈ s then f x else g x) = (∏ x ∈ s, f x) * ∏ x ∈ sᶜ, g x := by
  rw [← prod_mul_prod_compl s]
  congr 1
  · exact prod_congr rfl fun x hx => if_pos hx
  · exact prod_congr rfl fun x hx => if_neg (mem_compl.mp hx)

omit [DecidableEq Λ] in
lemma sum_ite_fst [Fintype Λ] [DecidableEq Λ] (H : Λ × Bool → ℝ) (l : Λ) :
    ∑ a, (if a.1 = l then H a else 0) = ∑ b, H (l, b) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'; simp [hl']
  · simp

/-- Summing a product over free data with the constraint "the factors in `s` all carry the
label `l`". -/
lemma sum_indicator_prod {X A L : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [DecidableEq L] (lab : A → L) (G : X → A → ℝ) (s : Finset X) (l : L) :
    ∑ d : X → A, (∏ x ∈ s, if lab (d x) = l then (1 : ℝ) else 0) * ∏ x, G x (d x) =
      (∏ x ∈ s, ∑ a, if lab a = l then G x a else 0) * ∏ x ∈ sᶜ, ∑ a, G x a := by
  have hF : ∀ d : X → A, (∏ x ∈ s, if lab (d x) = l then (1 : ℝ) else 0) * ∏ x, G x (d x) =
      ∏ x, (if x ∈ s then (if lab (d x) = l then G x (d x) else 0) else G x (d x)) := by
    intro d
    rw [prod_ite_mem_compl, ← prod_mul_prod_compl s (fun x => G x (d x))]
    rw [show (∏ x ∈ s, if lab (d x) = l then G x (d x) else 0) =
        (∏ x ∈ s, if lab (d x) = l then (1 : ℝ) else 0) * ∏ x ∈ s, G x (d x) by
      rw [← prod_mul_distrib]; refine prod_congr rfl fun x _ => ?_; split_ifs <;> simp]
    ring
  simp_rw [hF]
  rw [← Fintype.prod_sum (fun x a => if x ∈ s then (if lab a = l then G x a else 0) else G x a)]
  rw [← prod_ite_mem_compl]
  refine prod_congr rfl fun x _ => ?_
  split_ifs <;> rfl

/-- The abstract collision bound: if a predicate `Q` on free data forces two distinct slots to
carry the same label, and each label carries at most the fraction `ρ` of each slot's weight, then
the weight of `Q` is at most `C(#slots, 2) ρ` times the total weight. -/
lemma collision_sum_le {X : Type*} [Fintype X] [DecidableEq X] [Fintype Λ]
    (G : X → Λ × Bool → ℝ) (hG : ∀ x a, 0 ≤ G x a) (ρ : ℝ)
    (hH : ∀ x l, ∑ b, G x (l, b) ≤ ρ * ∑ a, G x a)
    (Q : (X → Λ × Bool) → Prop) [DecidablePred Q]
    (hQ : ∀ d, Q d → ∃ s ∈ powersetCard 2 (univ : Finset X), ∃ l : Λ, ∀ x ∈ s, (d x).1 = l) :
    ∑ d : X → Λ × Bool, (if Q d then ∏ x, G x (d x) else 0) ≤
      ((Fintype.card X).choose 2 : ℝ) * ρ * ∏ x, ∑ a, G x a := by
  have hSnn : ∀ x, 0 ≤ ∑ a, G x a := fun x => sum_nonneg fun a _ => hG x a
  have hGlnn : ∀ x l, 0 ≤ ∑ b, G x (l, b) := fun x l => sum_nonneg fun b _ => hG x _
  have hind : ∀ (d : X → Λ × Bool) (s : Finset X) (l : Λ),
      0 ≤ ∏ x ∈ s, if (d x).1 = l then (1 : ℝ) else 0 :=
    fun d s l => prod_nonneg fun x _ => by split_ifs <;> norm_num
  have hC : ∀ d : X → Λ × Bool, (if Q d then ∏ x, G x (d x) else 0) ≤
      ∑ s ∈ powersetCard 2 (univ : Finset X), ∑ l,
        (∏ x ∈ s, if (d x).1 = l then (1 : ℝ) else 0) * ∏ x, G x (d x) := by
    intro d
    have hP : 0 ≤ ∏ x, G x (d x) := prod_nonneg fun x _ => hG x _
    split_ifs with hq
    · obtain ⟨s, hs, l, hl⟩ := hQ d hq
      have h1 : (∏ x ∈ s, if (d x).1 = l then (1 : ℝ) else 0) = 1 :=
        prod_eq_one fun x hx => if_pos (hl x hx)
      calc ∏ x, G x (d x)
          = (∏ x ∈ s, if (d x).1 = l then (1 : ℝ) else 0) * ∏ x, G x (d x) := by
            rw [h1, one_mul]
        _ ≤ ∑ l', (∏ x ∈ s, if (d x).1 = l' then (1 : ℝ) else 0) * ∏ x, G x (d x) :=
          single_le_sum
            (f := fun l' => (∏ x ∈ s, if (d x).1 = l' then (1 : ℝ) else 0) * ∏ x, G x (d x))
            (fun l' _ => mul_nonneg (hind _ _ _) hP) (mem_univ l)
        _ ≤ _ := single_le_sum (f := fun s' => ∑ l',
              (∏ x ∈ s', if (d x).1 = l' then (1 : ℝ) else 0) * ∏ x, G x (d x))
            (fun s' _ => sum_nonneg fun l' _ => mul_nonneg (hind _ _ _) hP) hs
    · exact sum_nonneg fun s _ => sum_nonneg fun l _ => mul_nonneg (hind _ _ _) hP
  refine (sum_le_sum fun d _ => hC d).trans ?_
  rw [sum_comm]
  have hD : ∀ s ∈ powersetCard 2 (univ : Finset X),
      ∑ d : X → Λ × Bool, ∑ l, (∏ x ∈ s, if (d x).1 = l then (1 : ℝ) else 0) *
        ∏ x, G x (d x) ≤ ρ * ∏ x, ∑ a, G x a := by
    intro s hs
    rw [mem_powersetCard] at hs
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hs.2
    rw [sum_comm]
    simp_rw [sum_indicator_prod Prod.fst G, prod_pair huv, sum_ite_fst]
    rw [← sum_mul]
    have hsum : ∑ l, (∑ b, G u (l, b)) * ∑ b, G v (l, b) ≤
        ρ * (∑ a, G u a) * ∑ a, G v a := by
      calc ∑ l, (∑ b, G u (l, b)) * ∑ b, G v (l, b)
          ≤ ∑ l, ρ * (∑ a, G u a) * ∑ b, G v (l, b) :=
            sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hH u l) (hGlnn v l)
        _ = ρ * (∑ a, G u a) * ∑ a, G v a := by rw [← mul_sum, Fintype.sum_prod_type (G v)]
    have hrest : 0 ≤ ∏ x ∈ ({u, v} : Finset X)ᶜ, ∑ a, G x a := prod_nonneg fun x _ => hSnn x
    calc (∑ l, (∑ b, G u (l, b)) * ∑ b, G v (l, b)) * ∏ x ∈ ({u, v} : Finset X)ᶜ, ∑ a, G x a
        ≤ ρ * (∑ a, G u a) * (∑ a, G v a) * ∏ x ∈ ({u, v} : Finset X)ᶜ, ∑ a, G x a :=
          mul_le_mul_of_nonneg_right hsum hrest
      _ = ρ * ∏ x, ∑ a, G x a := by
          rw [← prod_mul_prod_compl ({u, v} : Finset X) (fun x => ∑ a, G x a), prod_pair huv]
          ring
  refine (sum_le_sum hD).trans (le_of_eq ?_)
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  ring

/-- **Collision bound for one matching.**  If for each pair `{r, π r}` and each label `ℓ` the
part of the pair covariance carried by `ℓ` is at most `ρ` times the whole, then the compatible
configurations with a collision weigh at most `C(m, 2) ρ ∏_{pairs} pairCov`, `m` the number of
pairs. -/
theorem sum_compat_collision_le [Fintype Λ] (hπ : IsMatching π) (g : Fin n → Λ × Bool → ℝ)
    (hg : ∀ r a, 0 ≤ g r a) (ρ : ℝ)
    (hH : ∀ r l, ∑ b, g r (l, b) * g (π r) (l, !b) ≤ ρ * pairCov (g r) (g (π r))) :
    ∑ c with Compat π c ∧ Collision c, wt g c ≤
      ((#(firsts π)).choose 2 : ℝ) * ρ * ∏ r ∈ firsts π, pairCov (g r) (g (π r)) := by
  classical
  have hA : ∑ c with Compat π c ∧ Collision c, wt g c =
      ∑ d : {r // r < π r} → Λ × Bool, if Collision (extend hπ d) then
        ∏ x : {r // r < π r}, (g x (d x) * g (π x) (flipAtom (d x))) else 0 := by
    rw [← filter_filter, sum_filter, sum_compat_eq hπ]
    refine sum_congr rfl fun d _ => ?_
    rw [wt_extend hπ g d]
  rw [hA]
  have := collision_sum_le (fun (x : {r // r < π r}) a => g x a * g (π x) (flipAtom a))
    (fun x a => mul_nonneg (hg _ _) (hg _ _)) ρ (fun x l => hH x l)
    (fun d => Collision (extend hπ d)) (fun d hd => collision_extend hπ hd)
  refine this.trans (le_of_eq ?_)
  rw [prod_subtype (firsts π) (fun r => mem_firsts) (fun r => pairCov (g r) (g (π r)))]
  have hcard : Fintype.card {r // r < π r} = #(firsts π) := by
    rw [Fintype.card_subtype]; rfl
  rw [hcard]
  rfl

/-! ### Main comparison -/

lemma sum_collision_numMatch_le [Fintype Λ] (g : Fin n → Λ × Bool → ℝ) (hg : ∀ r a, 0 ≤ g r a)
    (ρ : ℝ)
    (hH : ∀ r s l, ∑ b, g r (l, b) * g s (l, !b) ≤ ρ * pairCov (g r) (g s)) :
    ∑ c with Collision c, (numMatch c : ℝ) * wt g c ≤ ((n / 2).choose 2 : ℝ) * ρ * wick g := by
  have : ∑ c with Collision c, (numMatch c : ℝ) * wt g c =
      ∑ π ∈ matchings n, ∑ c with Compat π c ∧ Collision c, wt g c := by
    simp_rw [numMatch, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_mul, one_mul]
    rw [sum_comm' (t' := matchings n) (s' := fun π => {c | Compat π c ∧ Collision c})]
    intro c π
    simp only [mem_filter, mem_univ, true_and]
    tauto
  rw [this, wick, mul_sum]
  refine sum_le_sum fun π hπ => ?_
  have hπ' := mem_matchings.mp hπ
  have := sum_compat_collision_le hπ' g hg ρ (fun r l => hH r (π r) l)
  rwa [hπ'.card_firsts] at this

/-- **Phase sum vs. Wick sum, general complex weights.** -/
theorem norm_phaseSum_sub_wick_le [Fintype Λ] (w : Fin n → Λ × Bool → ℂ) (ρ : ℝ)
    (hH : ∀ r s l, ∑ b, ‖w r (l, b)‖ * ‖w s (l, !b)‖ ≤
      ρ * pairCov (fun a => ‖w r a‖) (fun a => ‖w s a‖)) :
    ‖phaseSum w - wick w‖ ≤ ((n / 2).choose 2 : ℝ) * ρ * wick (fun r a => ‖w r a‖) := by
  rw [norm_sub_rev, wick_sub_phaseSum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_collision_numMatch_le (fun r a => ‖w r a‖)
    (fun r a => norm_nonneg _) ρ hH)
  refine sum_le_sum fun c _ => ?_
  rw [norm_mul]
  have hwt : ‖wt w c‖ = wt (fun r a => ‖w r a‖) c := by
    rw [wt, norm_prod]; rfl
  rw [hwt]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun r _ => norm_nonneg _)
  split_ifs with hb
  · have h1 := one_le_numMatch hb
    have h1' : (1 : ℝ) ≤ numMatch c := by exact_mod_cast h1
    rw [show ((numMatch c : ℂ) - 1) = (((numMatch c : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · rw [numMatch_eq_zero hb]; simp

/-- For nonnegative weights the phase sum never exceeds the Wick sum. -/
theorem phaseSum_le_wick [Fintype Λ] (v : Fin n → Λ × Bool → ℝ) (hv : ∀ r a, 0 ≤ v r a) :
    phaseSum v ≤ wick v := by
  rw [← sub_nonneg, wick_sub_phaseSum]
  refine sum_nonneg fun c _ => mul_nonneg ?_ (prod_nonneg fun r _ => hv _ _)
  split_ifs with hb
  · have := one_le_numMatch hb
    have h' : (1 : ℝ) ≤ numMatch c := by exact_mod_cast this
    linarith
  · simp

theorem phaseSum_nonneg [Fintype Λ] (v : Fin n → Λ × Bool → ℝ) (hv : ∀ r a, 0 ≤ v r a) :
    0 ≤ phaseSum v :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hv _ _

/-- **Phase sum vs. Wick sum, nonnegative weights**: `0 ≤ wick - phaseSum ≤ C(n/2,2) ρ wick`. -/
theorem wick_sub_phaseSum_le [Fintype Λ] (v : Fin n → Λ × Bool → ℝ) (hv : ∀ r a, 0 ≤ v r a)
    (ρ : ℝ)
    (hH : ∀ r s l, ∑ b, v r (l, b) * v s (l, !b) ≤ ρ * pairCov (v r) (v s)) :
    wick v - phaseSum v ≤ ((n / 2).choose 2 : ℝ) * ρ * wick v := by
  rw [wick_sub_phaseSum]
  refine le_trans ?_ (sum_collision_numMatch_le v hv ρ hH)
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun r _ => hv _ _)
  split_ifs <;> simp

end Configurations

end MellinAveraging.PhaseWick

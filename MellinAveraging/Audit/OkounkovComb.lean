import MellinAveraging.Audit.OkounkovCyc
import MellinAveraging.Cumulants

/-!
# Audit (Okounkov): the Airy moments are partition sums of Okounkov's `G`

The combinatorial bridge between the paper's Airy moments and Okounkov's function `G`
(Okounkov §2.4, "the diagrammatic interpretation"): with
`airyMoment τ = ∑_π ∫ ∏_b e^{τ_b x_b} det[K(x_b, x_b')] dx` (sum over set partitions `π` of the
boundaries, `τ_b` the block sums),

  `airyMoment τ = ∑_{ρ ∈ Π_n} ∏_{B ∈ ρ} G((τ_i)_{i ∈ B})`        (`airyMoment_eq_sum_okG`),

i.e. Okounkov's `G` is the connected part of the Airy moment. Proof: the Leibniz expansion
writes each correlation integral as a signed sum of permutation traces; the cycle through the block
containing a fixed boundary `a` splits off (`detSum_eq_sum_cycle`), and the blocks it visits form a
set `B ∋ a` of boundaries carrying a set partition `α` with a cyclic order of its blocks; this gives
the recursion `m(V) = ∑_{B ∋ a} C(B) m(V ∖ B)` with `C(B) = ∑_α (sgn of the cycle) ∑_{cycles} Tr`,
which is the recursion of `∑_ρ ∏_{B ∈ ρ} C(B)` (`MobiusAux.gexp_block`); and `C(B) = G(τ_B)` by
`cycSum_eq_okECyc`.
-/

noncomputable section

open MeasureTheory Finset
open scoped Real

namespace MellinAveraging.Audit

open MellinAveraging.Airy MellinAveraging.AiryExpansion

/-! ## Weighted determinant and cycle sums over a finset of blocks -/

section FinsetForm

variable {β : Type*} [DecidableEq β]

/-- `∑_σ sgn σ Tr_σ` over the permutations of a finset `P` of blocks with weights `w`. -/
def DF (w : β → ℝ) (P : Finset β) : ℝ := detSum (fun c : {c // c ∈ P} => w c)

/-- The signed full-cycle sum over a finset `P` of blocks with weights `w`. -/
def CF (w : β → ℝ) (P : Finset β) : ℝ := cycSum (fun c : {c // c ∈ P} => w c)

/-- The elements of `P` lying in `S ⊆ P`, relabelled as elements of `S.map val`. -/
def subEquiv {P : Finset β} (S : Finset {c // c ∈ P}) :
    {i : {c // c ∈ P} // i ∈ S} ≃ {c // c ∈ S.map (Function.Embedding.subtype _)} :=
  Equiv.ofBijective (fun x => ⟨x.1.1, Finset.mem_map_of_mem _ x.2⟩) (by
    constructor
    · intro x y h
      have h' := congrArg (fun z => z.1) h
      exact Subtype.ext (Subtype.ext h')
    · rintro ⟨c, hc⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hc
      exact ⟨⟨a, ha⟩, rfl⟩)

/-- The elements of `P` outside `S ⊆ P`, relabelled as elements of `P \ S.map val`. -/
def compEquiv {P : Finset β} (S : Finset {c // c ∈ P}) :
    {i : {c // c ∈ P} // i ∉ S} ≃ {c // c ∈ P \ S.map (Function.Embedding.subtype _)} :=
  Equiv.ofBijective (fun x => ⟨x.1.1, by
      refine Finset.mem_sdiff.mpr ⟨x.1.2, fun h => ?_⟩
      obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp h
      have : a = x.1 := Subtype.ext hax
      exact x.2 (this ▸ ha)⟩) (by
    constructor
    · intro x y h
      have h' := congrArg (fun z => z.1) h
      exact Subtype.ext (Subtype.ext h')
    · rintro ⟨c, hc⟩
      obtain ⟨hcP, hcS⟩ := Finset.mem_sdiff.mp hc
      refine ⟨⟨⟨c, hcP⟩, fun h => hcS (Finset.mem_map_of_mem _ h)⟩, rfl⟩)

/-- **Cycle expansion over a finset of blocks**: split off the cycle through `c₀`. -/
theorem DF_eq_sum (w : β → ℝ) {P : Finset β} {c₀ : β} (hc₀ : c₀ ∈ P) :
    DF w P = ∑ Q ∈ P.powerset.filter (fun Q => c₀ ∈ Q), CF w Q * DF w (P \ Q) := by
  unfold DF
  rw [detSum_eq_sum_cycle ⟨c₀, hc₀⟩]
  refine Finset.sum_nbij' (fun S => S.map (Function.Embedding.subtype _))
    (fun Q => (univ : Finset {c // c ∈ P}).filter (fun c => c.1 ∈ Q)) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun c hc => ?_, Finset.mem_map_of_mem _ hS⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hc
    exact a.2
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hQ.2
  · intro S _
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, ha, hax⟩
      rwa [← Subtype.ext hax]
    · intro hx
      exact ⟨x, hx, rfl⟩
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hQ
    ext c
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hc
      exact ⟨⟨c, hQ.1 hc⟩, hc, rfl⟩
  · intro S _
    unfold CF
    rw [← cycSum_comp_equiv (subEquiv S), ← detSum_comp_equiv (compEquiv S)]
    rfl

theorem detSum_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (y : ι → ℝ) :
    detSum y = 1 := by
  unfold detSum
  rw [Fintype.sum_unique]
  have h : permTraceIntegrand (default : Equiv.Perm ι) y = fun _ => 1 := by
    funext x
    simp [permTraceIntegrand]
  simp only [permTrace, h, integral_const, smul_eq_mul, mul_one]
  rw [volume_pi, Measure.pi_of_empty]
  simp

theorem DF_empty (w : β → ℝ) : DF w ∅ = 1 := by
  unfold DF
  have : IsEmpty {c // c ∈ (∅ : Finset β)} := ⟨fun c => Finset.notMem_empty _ c.2⟩
  exact detSum_of_isEmpty _

end FinsetForm

/-! ## Partitions as finsets of blocks -/

section PartSets

variable {α : Type*} [DecidableEq α]

/-- `P` is (the set of blocks of) a set partition of `V`. -/
def IsPartSet (V : Finset α) (P : Finset (Finset α)) : Prop :=
  (∀ c ∈ P, ∀ d ∈ P, c ≠ d → Disjoint c d) ∧ P.sup id = V ∧ ∅ ∉ P

instance (V : Finset α) : DecidablePred (IsPartSet V) := by
  intro P; unfold IsPartSet; infer_instance

/-- The finset of set partitions of `V`. -/
def PS (V : Finset α) : Finset (Finset (Finset α)) := V.powerset.powerset.filter (IsPartSet V)

theorem subset_of_mem_isPartSet {V : Finset α} {P : Finset (Finset α)} (hP : IsPartSet V P)
    {c : Finset α} (hc : c ∈ P) : c ⊆ V := by
  rw [← hP.2.1]
  exact Finset.le_sup (f := id) hc

theorem mem_PS {V : Finset α} {P : Finset (Finset α)} : P ∈ PS V ↔ IsPartSet V P := by
  unfold PS
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun c hc => ?_, h⟩⟩
  exact Finset.mem_powerset.mpr (subset_of_mem_isPartSet h hc)

theorem isPartSet_parts {V : Finset α} (pt : Finpartition V) : IsPartSet V pt.parts :=
  ⟨fun _ hc _ hd hcd => pt.disjoint hc hd hcd, pt.sup_parts, pt.bot_notMem⟩

/-- A set partition from its set of blocks. -/
def ofPartSet {V : Finset α} {P : Finset (Finset α)} (h : IsPartSet V P) : Finpartition V where
  parts := P
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hc _ hd hcd => h.1 _ hc _ hd hcd
  sup_parts := h.2.1
  bot_notMem := h.2.2

theorem sum_finpartition_eq (V : Finset α) (F : Finset (Finset α) → ℝ) :
    ∑ pt : Finpartition V, F pt.parts = ∑ P ∈ PS V, F P := by
  refine Finset.sum_nbij (fun pt => pt.parts) ?_ ?_ ?_ ?_
  · intro pt _
    exact mem_PS.mpr (isPartSet_parts pt)
  · intro p₁ _ p₂ _ h
    exact Finpartition.ext h
  · intro P hP
    exact ⟨ofPartSet (mem_PS.mp hP), Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro pt _
    rfl

theorem isPartSet_sub {V : Finset α} {P Q : Finset (Finset α)} (hP : IsPartSet V P)
    (hQ : Q ⊆ P) : IsPartSet (Q.sup id) Q :=
  ⟨fun c hc d hd hcd => hP.1 c (hQ hc) d (hQ hd) hcd, rfl, fun h => hP.2.2 (hQ h)⟩

theorem isPartSet_sdiff {V : Finset α} {P Q : Finset (Finset α)} (hP : IsPartSet V P)
    (hQ : Q ⊆ P) : IsPartSet (V \ Q.sup id) (P \ Q) := by
  refine ⟨fun c hc d hd hcd => hP.1 c (Finset.sdiff_subset hc) d (Finset.sdiff_subset hd) hcd,
    ?_, fun h => hP.2.2 (Finset.mem_sdiff.1 h).1⟩
  ext x
  simp only [Finset.mem_sup, id, Finset.mem_sdiff]
  constructor
  · rintro ⟨c, ⟨hcP, hcQ⟩, hxc⟩
    refine ⟨subset_of_mem_isPartSet hP hcP hxc, ?_⟩
    rintro ⟨d, hdQ, hxd⟩
    have hcd : c ≠ d := fun h => hcQ (h ▸ hdQ)
    exact Finset.disjoint_left.1 (hP.1 c hcP d (hQ hdQ) hcd) hxc hxd
  · rintro ⟨hxV, hxQ⟩
    rw [← hP.2.1] at hxV
    obtain ⟨c, hcP, hxc⟩ := Finset.mem_sup.1 hxV
    exact ⟨c, ⟨hcP, fun hcQ => hxQ ⟨c, hcQ, hxc⟩⟩, hxc⟩

theorem isPartSet_union {V b : Finset α} {Q R : Finset (Finset α)} (hb : b ⊆ V)
    (hQ : IsPartSet b Q) (hR : IsPartSet (V \ b) R) : IsPartSet V (Q ∪ R) := by
  have hdisj : ∀ c ∈ Q, ∀ d ∈ R, Disjoint c d := fun c hc d hd =>
    Finset.disjoint_of_subset_left (subset_of_mem_isPartSet hQ hc)
      (Finset.disjoint_of_subset_right (subset_of_mem_isPartSet hR hd) Finset.disjoint_sdiff)
  refine ⟨?_, ?_, ?_⟩
  · intro c hc d hd hcd
    rcases Finset.mem_union.1 hc with hc | hc <;> rcases Finset.mem_union.1 hd with hd | hd
    · exact hQ.1 c hc d hd hcd
    · exact hdisj c hc d hd
    · exact (hdisj d hd c hc).symm
    · exact hR.1 c hc d hd hcd
  · rw [Finset.sup_union, hQ.2.1, hR.2.1]
    exact Finset.union_sdiff_of_subset hb
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hQ.2.2 h
    · exact hR.2.2 h

theorem disjoint_of_isPartSet {V b : Finset α} {Q R : Finset (Finset α)}
    (hQ : IsPartSet b Q) (hR : IsPartSet (V \ b) R) : Disjoint Q R := by
  rw [Finset.disjoint_left]
  intro c hcQ hcR
  have h1 := subset_of_mem_isPartSet hQ hcQ
  have h2 := subset_of_mem_isPartSet hR hcR
  have hc : c = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    exact (Finset.mem_sdiff.1 (h2 hx)).2 (h1 hx)
  exact hQ.2.2 (hc ▸ hcQ)

/-- In a partition, a sub-collection of blocks contains the block of `a` iff its union
contains `a`. -/
theorem filter_mem_eq {V : Finset α} {P : Finset (Finset α)} (hP : IsPartSet V P) {a : α}
    {c₀ : Finset α} (hc₀ : c₀ ∈ P) (ha : a ∈ c₀) :
    P.powerset.filter (fun Q => c₀ ∈ Q) = P.powerset.filter (fun Q => a ∈ Q.sup id) := by
  ext Q
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_right fun hQ => ?_
  constructor
  · intro h
    exact Finset.mem_sup.2 ⟨c₀, h, ha⟩
  · intro h
    obtain ⟨c, hcQ, hac⟩ := Finset.mem_sup.1 h
    by_contra hne
    have hcc : c ≠ c₀ := fun h' => hne (h' ▸ hcQ)
    exact Finset.disjoint_left.1 (hP.1 c (hQ hcQ) c₀ hc₀ hcc) hac ha

end PartSets

/-! ## The moment recursion -/

section Moments

variable {α : Type*} [DecidableEq α]

/-- The weight `τ_c = ∑_{i ∈ c} τ_i` of a block. -/
def blockWt (τ : α → ℝ) (c : Finset α) : ℝ := ∑ i ∈ c, τ i

/-- The moment of the boundaries in `V` (Leibniz-expanded). -/
def momF (τ : α → ℝ) (V : Finset α) : ℝ := ∑ pt : Finpartition V, DF (blockWt τ) pt.parts

/-- The connected correlator of the boundaries in `V`: one cycle through all blocks. -/
def connF (τ : α → ℝ) (V : Finset α) : ℝ := ∑ pt : Finpartition V, CF (blockWt τ) pt.parts

/-- **The moment recursion**: `m(V) = ∑_{B ∋ a} C(B) m(V ∖ B)`. -/
theorem momF_rec (τ : α → ℝ) {V : Finset α} {a : α} (ha : a ∈ V) :
    momF τ V = ∑ b ∈ V.powerset.filter (fun b => a ∈ b), connF τ b * momF τ (V \ b) := by
  set w := blockWt τ
  have hL : momF τ V = ∑ x ∈ (PS V).sigma (fun P => P.powerset.filter (fun Q => a ∈ Q.sup id)),
      CF w x.2 * DF w (x.1 \ x.2) := by
    unfold momF
    rw [sum_finpartition_eq V (DF w), Finset.sum_sigma]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hP' := mem_PS.mp hP
    have haP : a ∈ P.sup id := by rw [hP'.2.1]; exact ha
    obtain ⟨c₀, hc₀, hac₀⟩ := Finset.mem_sup.1 haP
    rw [DF_eq_sum w hc₀, filter_mem_eq hP' hc₀ hac₀]
  have hR : ∑ b ∈ V.powerset.filter (fun b => a ∈ b), connF τ b * momF τ (V \ b) =
      ∑ y ∈ (V.powerset.filter (fun b => a ∈ b)).sigma (fun b => PS b ×ˢ PS (V \ b)),
        CF w y.2.1 * DF w y.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold connF momF
    rw [sum_finpartition_eq b (CF w), sum_finpartition_eq (V \ b) (DF w), Finset.sum_mul_sum,
      Finset.sum_product]
  rw [hL, hR]
  refine Finset.sum_nbij' (fun x => ⟨x.2.sup id, (x.2, x.1 \ x.2)⟩) (fun y => ⟨y.2.1 ∪ y.2.2, y.2.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P, Q⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx
    obtain ⟨hP, hQP, haQ⟩ := hx
    have hP' := mem_PS.mp hP
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.mem_product]
    refine ⟨⟨?_, haQ⟩, mem_PS.mpr (isPartSet_sub hP' hQP), mem_PS.mpr (isPartSet_sdiff hP' hQP)⟩
    rw [← hP'.2.1]
    exact Finset.sup_mono hQP
  · rintro ⟨b, Q, R⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.mem_product] at hy
    obtain ⟨⟨hbV, hab⟩, hQ, hR⟩ := hy
    have hQ' := mem_PS.mp hQ
    have hR' := mem_PS.mp hR
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨mem_PS.mpr (isPartSet_union hbV hQ' hR'), Finset.subset_union_left, ?_⟩
    rw [hQ'.2.1]
    exact hab
  · rintro ⟨P, Q⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx
    simp only [Finset.union_sdiff_of_subset hx.2.1]
  · rintro ⟨b, Q, R⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.mem_product] at hy
    obtain ⟨⟨hbV, hab⟩, hQ, hR⟩ := hy
    have hQ' := mem_PS.mp hQ
    have hR' := mem_PS.mp hR
    simp only [hQ'.2.1, Finset.union_sdiff_cancel_left (disjoint_of_isPartSet hQ' hR')]
  · intro x _
    rfl

theorem momF_empty (τ : α → ℝ) : momF τ ∅ = 1 := by
  unfold momF
  rw [MobiusAux.sum_finpartition_empty (DF (blockWt τ))]
  exact DF_empty _

/-- **The moments are partition sums of the connected correlators.** -/
theorem momF_eq_gexp (τ : α → ℝ) (V : Finset α) : momF τ V = MobiusAux.gexp (connF τ) V := by
  induction h : V.card using Nat.strong_induction_on generalizing V with
  | _ k ih =>
    rcases V.eq_empty_or_nonempty with hV | ⟨a, ha⟩
    · subst hV
      rw [momF_empty, MobiusAux.gexp_empty]
    · rw [momF_rec τ ha, MobiusAux.gexp_block ha]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hb
      congr 1
      refine ih _ ?_ _ rfl
      rw [← h]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hb.1 ⟨a, hb.2⟩)

end Moments

/-! ## The connected correlator is Okounkov's `G` -/

section Okounkov

/-- Sums over set partitions are invariant under transport along an embedding (general summand). -/
theorem sum_finpartition_map_parts {α γ : Type*} [DecidableEq α] [DecidableEq γ] (f : α ↪ γ)
    (s : Finset α) {t : Finset γ} (ht : s.map f = t) (X : Finset (Finset γ) → ℝ) :
    ∑ q : Finpartition s, X (q.parts.map (Finset.mapEmbedding f).toEmbedding) =
      ∑ q : Finpartition t, X q.parts := by
  subst ht
  refine Fintype.sum_equiv (Literature.finpartitionMapEquiv f s) _ _ (fun q => ?_)
  simp only [Literature.finpartitionMapEquiv, Equiv.coe_fn_mk, Literature.finpartitionMap_parts]

/-- The blocks of a partition `α` of `Fin |b|`, transported into `b ⊆ Fin n`, listed in the order
used by `blockSums`. -/
def blockEquiv {n : ℕ} (b : Finset (Fin n)) (α : Finpartition (univ : Finset (Fin b.card))) :
    Fin α.parts.card ≃
      {c // c ∈ α.parts.map (Finset.mapEmbedding (Literature.restrictEmb b)).toEmbedding} :=
  Equiv.ofBijective
    (fun j => ⟨(Finset.mapEmbedding (Literature.restrictEmb b)).toEmbedding
        (α.parts.equivFin.symm j).1, Finset.mem_map_of_mem _ (α.parts.equivFin.symm j).2⟩) (by
    constructor
    · intro j j' h
      have h' := congrArg (fun z => z.1) h
      simp only at h'
      have h'' := (Finset.mapEmbedding (Literature.restrictEmb b)).toEmbedding.injective h'
      exact α.parts.equivFin.symm.injective (Subtype.ext h'')
    · rintro ⟨c, hc⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hc
      refine ⟨α.parts.equivFin ⟨d, hd⟩, ?_⟩
      simp)

/-- **The connected correlator of the boundaries in `b` is Okounkov's `G`.** -/
theorem connF_eq_okG {n : ℕ} (τ : Fin n → ℝ) (hτ : ∀ i, 0 < τ i) {b : Finset (Fin n)}
    (hb : b.Nonempty) : connF τ b = okG (Literature.restrictTemps τ b) := by
  unfold connF okG
  rw [← sum_finpartition_map_parts (Literature.restrictEmb b) univ
    (Literature.map_univ_restrictEmb b) (CF (blockWt τ))]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hk : 0 < b.card := Finset.card_pos.mpr hb
  have hne : (univ : Finset (Fin b.card)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty]
    exact (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩).ne_empty
  have hℓ : 0 < α.parts.card := Finset.card_pos.mpr (α.parts_nonempty hne)
  have hpos : ∀ c : {c // c ∈ α.parts.map (Finset.mapEmbedding (Literature.restrictEmb b)).toEmbedding},
      0 < blockWt τ c.1 := by
    rintro ⟨c, hc⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hc
    refine Finset.sum_pos (fun i _ => hτ i) ?_
    simpa using α.nonempty_of_mem_parts hd
  unfold CF
  rw [cycSum_eq_okECyc hℓ (blockEquiv b α) _ hpos]
  congr 2
  funext j
  simp only [Function.comp_apply, blockEquiv, Equiv.ofBijective_apply, blockWt, blockSums,
    RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.sum_map]
  rfl

/-- **Okounkov's `G` is the connected part of the Airy moment**:
`airyMoment τ = ∑_{ρ ∈ Π_n} ∏_{B ∈ ρ} G(τ_B)`. -/
theorem airyMoment_eq_sum_okG {n : ℕ} (τ : Fin n → ℝ) (hτ : ∀ i, 0 < τ i) :
    airyMoment τ = ∑ ρ : Finpartition (univ : Finset (Fin n)),
      ∏ b ∈ ρ.parts, okG (Literature.restrictTemps τ b) := by
  have h1 : airyMoment τ = momF τ univ := by
    unfold airyMoment momF DF
    refine Finset.sum_congr rfl fun p _ => ?_
    exact corrIntegral_eq_detSum _
      (fun c => Finset.sum_pos (fun i _ => hτ i) (p.nonempty_of_mem_parts c.2))
  rw [h1, momF_eq_gexp, MobiusAux.gexp]
  refine Finset.sum_congr rfl fun ρ _ => Finset.prod_congr rfl fun b hb => ?_
  exact connF_eq_okG τ hτ (ρ.nonempty_of_mem_parts hb)

end Okounkov

end MellinAveraging.Audit

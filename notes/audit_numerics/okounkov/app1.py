p='MellinAveraging/Audit/OkounkovComb.lean'
s=open(p).read()
add = r'''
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
  simp [blockEquiv, blockWt, blockSums, Literature.restrictTemps, Literature.restrictEmb,
    Finset.sum_map]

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
'''
s = s.rstrip('\n')
assert s.endswith('end MellinAveraging.Audit')
s = s[:-len('end MellinAveraging.Audit')] + add.lstrip('\n')
open(p,'w').write(s)

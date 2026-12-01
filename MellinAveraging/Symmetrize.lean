import MellinAveraging.Minors.GUEFarFinal
import MellinAveraging.ZeroMode3
import MellinAveraging.ThermalMoments.Plateau

/-!
# From the Weyl integration formula to the eigenvalue law of each corner (symmetrization)

The cited `Literature.WeylGUEEigenvalueDensity` controls only *symmetric* functions of an
eigenvalue vector, while the downstream theorems take the exact law
`P.map (ev L) = EdgeBounds.gueEigLaw L`. All observables are symmetric in the eigenvalues, so we
symmetrize: on `Ext Ω = Ω × Π_L Perm(Fin L)` with `P ⊗ (⊗_L uniform)`, the relabelled eigenvalues
`symEv ev L (ω, π) = ev L ω ∘ π_L` have exactly the law `gueEigLaw L`
(`map_symEv_eq_gueEigLaw`), from Weyl and the diagonal case of `CornerPairLaw`. The observables
are unchanged (`cZ_symEv`), covariances and `L²` norms of functions of `ω` are unchanged
(`measurePreserving_fst`), and almost-sure statements about `ω` descend (`ae_of_ae_ext`).
-/

open MeasureTheory ProbabilityTheory Finset

namespace MellinAveraging.Symmetrize

/-! ## The enlarged space -/

/-- Labels for the permutations of `Fin L`. -/
abbrev PermIdx (L : ℕ) : Type := Fin (Fintype.card (Equiv.Perm (Fin L)))

/-- The permutation with a given label. -/
noncomputable def permOf (L : ℕ) : PermIdx L ≃ Equiv.Perm (Fin L) := (Fintype.equivFin _).symm

instance (L : ℕ) : Nonempty (PermIdx L) := ⟨(Fintype.equivFin _) 1⟩

/-- The uniform law of a random permutation of `Fin L`. -/
noncomputable def unifPerm (L : ℕ) : Measure (PermIdx L) :=
  ∑ k : PermIdx L, ((Fintype.card (PermIdx L) : ENNReal)⁻¹) • Measure.dirac k

instance (L : ℕ) : IsProbabilityMeasure (unifPerm L) := ⟨by
  simp only [unifPerm, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)⟩

/-- The enlarged sample space. -/
abbrev Ext (Ω : Type*) : Type _ := Ω × ((L : ℕ) → PermIdx L)

/-- `P ⊗ (⊗_L uniform)`. -/
noncomputable def extMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : Measure (Ext Ω) :=
  P.prod (Measure.infinitePi unifPerm)

instance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (extMeasure P) := by
  unfold extMeasure; infer_instance

/-- The relabelled eigenvalues `ev L ω ∘ π_L`. -/
noncomputable def symEv {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (L : ℕ) (x : Ext Ω) : Fin L → ℝ :=
  fun i => ev L x.1 (permOf L (x.2 L) i)

lemma symEv_eq {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (L : ℕ) (x : Ext Ω) :
    symEv ev L x = ev L x.1 ∘ permOf L (x.2 L) := rfl

lemma measurable_symEv {Ω : Type*} [MeasurableSpace Ω] {ev : (L : ℕ) → Ω → (Fin L → ℝ)}
    (hev : ∀ L, Measurable (ev L)) (L : ℕ) : Measurable (symEv ev L) := by
  refine measurable_pi_iff.2 fun i => ?_
  have hΦ : Measurable fun p : (Fin L → ℝ) × PermIdx L => p.1 (permOf L p.2 i) :=
    measurable_from_prod_countable_left fun k =>
      (measurable_pi_apply (permOf L k i) : Measurable fun y : Fin L → ℝ => y (permOf L k i))
  exact hΦ.comp (((hev L).comp measurable_fst).prodMk ((measurable_pi_apply L).comp measurable_snd))

lemma measurePreserving_fst_ext {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : MeasurePreserving (Prod.fst : Ext Ω → Ω) (extMeasure P) P :=
  measurePreserving_fst

/-! ## Uniform averages over permutations -/

lemma integral_unifPerm (L : ℕ) (h : PermIdx L → ℝ) :
    ∫ k, h k ∂unifPerm L = (∑ k, h k) / Fintype.card (PermIdx L) := by
  unfold unifPerm
  have hc : ((Fintype.card (PermIdx L) : ENNReal)⁻¹) ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp)
  rw [integral_finsetSum_measure (fun k _ => (Integrable.of_finite).smul_measure hc)]
  simp_rw [integral_smul_measure, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [← Finset.mul_sum, div_eq_inv_mul]

lemma sum_comp_perm (L : ℕ) (σ : Equiv.Perm (Fin L)) (F : Equiv.Perm (Fin L) → ℝ) :
    ∑ k : PermIdx L, F (σ * permOf L k) = ∑ k : PermIdx L, F (permOf L k) := by
  let e : PermIdx L ≃ PermIdx L := (permOf L).trans ((Equiv.mulLeft σ).trans (permOf L).symm)
  have he : ∀ k, permOf L (e k) = σ * permOf L k := fun k => by simp [e]
  conv_rhs => rw [← Equiv.sum_comp e]
  simp_rw [he]

/-- The permutation average of `f`: `(1/|S_L|) Σ_π f(y ∘ π)`. -/
noncomputable def symAvg {L : ℕ} (f : (Fin L → ℝ) → ℝ) (y : Fin L → ℝ) : ℝ :=
  (∑ k : PermIdx L, f (y ∘ permOf L k)) / Fintype.card (PermIdx L)

lemma symAvg_symm {L : ℕ} (f : (Fin L → ℝ) → ℝ) : Literature.IsSymmetricFun (symAvg f) := by
  intro σ y
  unfold symAvg
  congr 1
  have := sum_comp_perm L σ (fun τ => f (y ∘ τ))
  simpa [Equiv.Perm.coe_mul, Function.comp_assoc] using this

lemma measurable_comp_perm {L : ℕ} (σ : Equiv.Perm (Fin L)) :
    Measurable fun y : Fin L → ℝ => y ∘ σ :=
  measurable_pi_iff.2 fun i => measurable_pi_apply _

lemma measurable_symAvg {L : ℕ} {f : (Fin L → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (symAvg f) :=
  (Finset.measurable_sum _ fun k _ => hf.comp (measurable_comp_perm _)).div_const _

/-! ## `gueEigLaw` is permutation invariant -/

lemma gueEigDensity_comp_perm (N : ℕ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    EdgeBounds.gueEigDensity N (x ∘ σ) = EdgeBounds.gueEigDensity N x := by
  unfold EdgeBounds.gueEigDensity GUE.detDensity
  have e : (Matrix.of fun a b => EdgeBounds.gueψ N a ((x ∘ σ) b))
      = (Matrix.of fun a b => EdgeBounds.gueψ N a (x b)).submatrix id σ := by
    ext a b; rfl
  rw [e, Matrix.det_permute']
  congr 1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma integral_gueEigLaw_comp_perm (N : ℕ) (σ : Equiv.Perm (Fin N)) (F : (Fin N → ℝ) → ℝ) :
    ∫ y, F (y ∘ σ) ∂EdgeBounds.gueEigLaw N = ∫ y, F y ∂EdgeBounds.gueEigLaw N := by
  rw [integral_gueEigLaw, integral_gueEigLaw]
  have hmp := measurePreserving_arrowCongr' (fun _ : Fin N => (volume : Measure ℝ))
    (fun _ : Fin N => (volume : Measure ℝ)) σ.symm (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id _)
  have hcoe : ∀ y : Fin N → ℝ,
      (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)) y = y ∘ σ := fun y => rfl
  have := hmp.integral_comp' (fun y => EdgeBounds.gueEigDensity N y * F y)
  simp_rw [hcoe, gueEigDensity_comp_perm] at this
  exact this

lemma integral_symAvg_gueEigLaw {N : ℕ} (f : (Fin N → ℝ) → ℝ)
    (hf : Integrable f (EdgeBounds.gueEigLaw N)) :
    ∫ y, symAvg f y ∂EdgeBounds.gueEigLaw N = ∫ y, f y ∂EdgeBounds.gueEigLaw N := by
  unfold symAvg
  have hi : ∀ k : PermIdx N, Integrable (fun y => f (y ∘ permOf N k)) (EdgeBounds.gueEigLaw N) :=
    fun k => by
      have hmp := measurePreserving_arrowCongr' (fun _ : Fin N => (volume : Measure ℝ))
        (fun _ : Fin N => (volume : Measure ℝ)) (permOf N k).symm (MeasurableEquiv.refl ℝ)
        (fun _ => MeasurePreserving.id _)
      rw [integrable_gueEigLaw_iff] at hf ⊢
      have hcoe : ∀ y : Fin N → ℝ, (MeasurableEquiv.arrowCongr' (permOf N k).symm
          (MeasurableEquiv.refl ℝ)) y = y ∘ permOf N k := fun y => rfl
      have h2 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
      refine h2.congr (ae_of_all _ fun y => ?_)
      simp only [Function.comp_apply, hcoe, gueEigDensity_comp_perm]
  rw [integral_div, integral_finsetSum _ fun k _ => hi k]
  simp_rw [integral_gueEigLaw_comp_perm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card (PermIdx N) := by exact_mod_cast Fintype.card_pos
  field_simp

/-! ## The symmetric law from Weyl and `CornerPairLaw` -/

/-- **Weyl for the corners**: for symmetric bounded measurable `f`,
`E f(ev L) = ∫ f d(gueEigLaw L)`. -/
theorem integral_comp_ev_of_weyl (hW : Literature.WeylGUEEigenvalueDensity) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ev : (L : ℕ) → Ω → (Fin L → ℝ)} (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L)) (L : ℕ)
    {f : (Fin L → ℝ) → ℝ} (hf : Measurable f) (hb : Literature.IsBoundedFun f)
    (hs : Literature.IsSymmetricFun f) :
    ∫ ω, f (ev L ω) ∂P = ∫ y, f y ∂EdgeBounds.gueEigLaw L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hc : ∀ y : Fin 0 → ℝ, f y = f default := fun y => congrArg f (Subsingleton.elim _ _)
    rw [integral_congr_ae (ae_of_all _ fun ω => hc (ev 0 ω)),
      integral_congr_ae (ae_of_all _ fun y => hc y), integral_const, integral_const,
      probReal_univ, probReal_univ]
  obtain ⟨evc, evf, hevc, hevf, hc, hfe, hlawp⟩ := hpair L L le_rfl
  have hmarg : P.map (ev L) = (Literature.gaussCoordLaw L).map evf := by
    have h1 := congrArg (fun μ => μ.map Prod.snd) hlawp
    rwa [Measure.map_map measurable_snd ((hev L).prodMk (hev L)),
      Measure.map_map measurable_snd (hevc.prodMk hevf)] at h1
  have : IsProbabilityMeasure (Literature.gaussCoordLaw L) := by
    unfold Literature.gaussCoordLaw; infer_instance
  rw [← integral_map (hev L).aemeasurable hf.aestronglyMeasurable, hmarg,
    integral_map hevf.aemeasurable hf.aestronglyMeasurable,
    hW L hL f hf hb hs evf hevf hfe, ZeroMode.gueExpect_eq_integral, integral_gueEigLaw]
  simp_rw [mul_comm (f _)]

/-- **The symmetrized corners have the GUE eigenvalue law**, from Weyl and `CornerPairLaw`. -/
theorem map_symEv_eq_gueEigLaw (hW : Literature.WeylGUEEigenvalueDensity) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ev : (L : ℕ) → Ω → (Fin L → ℝ)} (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L)) (L : ℕ) :
    (extMeasure P).map (symEv ev L) = EdgeBounds.gueEigLaw L := by
  have hm := measurable_symEv hev L
  have : IsProbabilityMeasure ((extMeasure P).map (symEv ev L)) :=
    inferInstance
  refine Measure.ext fun A hA => ?_
  rw [← ofReal_measureReal (measure_ne_top _ A), ← ofReal_measureReal (measure_ne_top _ A)]
  congr 1
  rw [← integral_indicator_one hA, ← integral_indicator_one hA,
    integral_map hm.aemeasurable ((measurable_one.indicator hA).aestronglyMeasurable)]
  set g : (Fin L → ℝ) → ℝ := A.indicator 1 with hg
  have hgm : Measurable g := measurable_one.indicator hA
  have hgb : ∀ y, |g y| ≤ 1 := fun y => by
    rw [hg]; by_cases h : y ∈ A <;> simp [h]
  -- Fubini over the permutation labels
  have hint : Integrable (fun x : Ext Ω => g (symEv ev L x)) (extMeasure P) :=
    Integrable.of_bound (hgm.comp hm).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hgb _)
  unfold extMeasure at hint ⊢
  rw [integral_prod _ hint]
  have hinner : ∀ ω, ∫ κ, g (symEv ev L (ω, κ)) ∂Measure.infinitePi unifPerm
      = symAvg g (ev L ω) := fun ω => by
    set h : PermIdx L → ℝ := fun k => g (ev L ω ∘ permOf L k) with hh
    calc ∫ κ, g (symEv ev L (ω, κ)) ∂Measure.infinitePi unifPerm
        = ∫ κ : (L : ℕ) → PermIdx L, h (κ L) ∂Measure.infinitePi unifPerm := rfl
      _ = ∫ k, h k ∂(Measure.infinitePi unifPerm).map (fun κ : (L : ℕ) → PermIdx L => κ L) :=
          (integral_map (measurable_pi_apply L).aemeasurable
            (measurable_of_countable h).aestronglyMeasurable).symm
      _ = ∫ k, h k ∂unifPerm L := by rw [Measure.infinitePi_map_eval]
      _ = symAvg g (ev L ω) := by rw [integral_unifPerm]; rfl
  simp_rw [hinner]
  have hsb : Literature.IsBoundedFun (symAvg g) := ⟨1, fun y => by
    unfold symAvg
    have hc : (0 : ℝ) < Fintype.card (PermIdx L) := by exact_mod_cast Fintype.card_pos
    rw [abs_div, abs_of_pos hc, div_le_one hc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : PermIdx L, |g (y ∘ permOf L k)| ≤ ∑ _k : PermIdx L, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => hgb _
      _ = Fintype.card (PermIdx L) := by simp⟩
  rw [integral_comp_ev_of_weyl hW hev hpair L (measurable_symAvg hgm) hsb (symAvg_symm g),
    integral_symAvg_gueEigLaw g (Integrable.of_bound hgm.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hgb y))]

/-! ## Observables, covariances, `L²` norms and almost-sure statements descend -/

lemma cZ_symEv {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (L : ℕ) (b : ℂ) (x : Ext Ω) :
    EdgeBounds.cZ L b (symEv ev L x) = EdgeBounds.cZ L b (ev L x.1) := by
  unfold EdgeBounds.cZ symEv
  exact Equiv.sum_comp (permOf L (x.2 L))
    (fun i => Complex.exp (b * ((EdgeBounds.kappa L * EdgeBounds.edgeCoord L (ev L x.1 i) : ℝ) : ℂ)))

lemma edgeTrace_symEv {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (L : ℕ) (σ : ℝ) (x : Ext Ω) :
    EdgeBounds.edgeTrace L σ (symEv ev L x) = EdgeBounds.edgeTrace L σ (ev L x.1) := by
  unfold EdgeBounds.edgeTrace symEv
  exact Equiv.sum_comp (permOf L (x.2 L)) (fun i => EdgeBounds.edgeWeight L σ (ev L x.1 i))

lemma gueThermalProduct_symEv {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) {n : ℕ}
    (β : Fin n → ℝ) (x : Ext Ω) (L : ℕ) :
    gueThermalProduct (symEv ev) β x L = gueThermalProduct ev β x.1 L := by
  unfold gueThermalProduct
  simp_rw [cZ_symEv]

lemma plateauF2_symEv {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (β τ : ℝ) (x : Ext Ω)
    (L : ℕ) : ThermalMoments.plateauF2 β τ (symEv ev) x L = ThermalMoments.plateauF2 β τ ev x.1 L := by
  unfold ThermalMoments.plateauF2
  rw [cZ_symEv]

lemma map_fst_extMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    (extMeasure P).map Prod.fst = P := (measurePreserving_fst_ext P).map_eq

lemma covariance_ext {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    cov[fun x : Ext Ω => X x.1, fun x => Y x.1; extMeasure P] = cov[X, Y; P] := by
  have h := covariance_map_fun (μ := extMeasure P) (Z := Prod.fst)
    (X := X) (Y := Y) (by rw [map_fst_extMeasure]; exact hX.aestronglyMeasurable)
    (by rw [map_fst_extMeasure]; exact hY.aestronglyMeasurable) measurable_fst.aemeasurable
  rw [map_fst_extMeasure] at h
  exact h.symm

lemma memLp_of_ext {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (h : MemLp (fun x : Ext Ω => X x.1) 2 (extMeasure P)) :
    MemLp X 2 P := by
  have := (memLp_map_measure_iff (μ := extMeasure P) (f := Prod.fst) (g := X) (p := 2)
    (by rw [map_fst_extMeasure]; exact hX.aestronglyMeasurable) measurable_fst.aemeasurable).2 h
  rwa [map_fst_extMeasure] at this

lemma ae_of_ae_ext {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → Prop} (h : ∀ᵐ x ∂extMeasure P, Q x.1) : ∀ᵐ ω ∂P, Q ω := by
  unfold extMeasure at h
  have h2 := Measure.ae_ae_of_ae_prod h
  filter_upwards [h2] with ω hω
  exact (Filter.eventually_const).1 hω

/-! ## The far-separation bounds with the `L²` input explicit -/

/-- `hfar` for `F_{B,L}`, from JN, the array model and `L²` integrability. -/
theorem hfar_gueThermalProduct_of_JN_L2 (hJN : Literature.JohanssonNordenstamGUEMinors)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    (hL2 : ∀ L, MemLp (fun ω => gueThermalProduct ev β ω L) 2 P) :
    ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => gueThermalProduct ev β ω L, fun ω => gueThermalProduct ev β ω L'; P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) := by
  obtain ⟨βlo, hβlo, hβle⟩ := Minors.exists_pos_lower β hβ
  have hrepr : ∀ L, (fun ω => gueThermalProduct ev β ω L)
      = fun ω => ∏ a, EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) (ev L ω) :=
    fun L => funext fun ω => gueThermalProduct_eq ev β ω L
  have hL2' : ∀ L, MemLp (fun ω => ∏ a, EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L)
      (ev L ω)) 2 P := fun L => by rw [← hrepr L]; exact hL2 L
  obtain ⟨A₂, p₂, h⟩ := Minors.hfar_of_JN hJN ev hev β hL2' hpair le_rfl
    (fun L L' => Minors.cB L' (L - L')) (fun L L' => Minors.cB L' (L - L'))
    (fun L => Minors.thermalK βlo (∑ a, β a) * (2 + Real.logb 2 L) ^ 2)
    (A := Minors.thermalK βlo (∑ a, β a)) (p := 2)
    (fun L hL => ⟨Minors.one_le_thermalK_mul hβlo hL, le_rfl⟩)
    (fun L L' h1 h2 h3 h4 => Minors.minorEnvelope_far h1 h2 h3 h4 β hβlo hβle) Minors.hbc_far
  refine ⟨A₂, p₂, fun L L' h1 h2 h3 h4 => ?_⟩
  rw [hrepr L, hrepr L']
  exact h L L' h1 h2 h3 h4

/-- `hfar` for `|Z_L(b_L)|²`, `Re b_L = β > 0`, from JN, the array model and `L²` integrability of
`Z_L(β)²`. -/
theorem hfar_normSq_cZ_of_JN_L2 (hJN : Literature.JohanssonNordenstamGUEMinors) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {β : ℝ} (hβ : 0 < β) (bT : ℕ → ℂ) (hre : ∀ L, (bT L).re = β)
    (hL2 : ∀ L, MemLp (fun ω => EdgeBounds.edgeTrace L (EdgeBounds.paperTau β L) (ev L ω) ^ 2)
      2 P) :
    ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => ‖EdgeBounds.cZ L (bT L) (ev L ω)‖ ^ 2,
          fun ω => ‖EdgeBounds.cZ L' (bT L') (ev L' ω)‖ ^ 2; P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) := by
  have hβb : ∀ a : Fin 2, β ≤ (fun _ : Fin 2 => β) a := fun a => le_rfl
  exact Minors.hfar_normSq_cZ_of_JN hJN ev hev β bT hre hL2 hpair le_rfl
    (fun L L' => Minors.cB L' (L - L')) (fun L L' => Minors.cB L' (L - L'))
    (fun L => Minors.thermalK β (∑ _a : Fin 2, β) * (2 + Real.logb 2 L) ^ 2)
    (A := Minors.thermalK β (∑ _a : Fin 2, β)) (p := 2)
    (fun L hL => ⟨Minors.one_le_thermalK_mul hβ hL, le_rfl⟩)
    (fun L L' h1 h2 h3 h4 => Minors.minorEnvelope_far h1 h2 h3 h4 (fun _ : Fin 2 => β) hβ hβb)
    Minors.hbc_far

/-! ## The inputs of the downstream theorems on the symmetrized array -/

/-- On the symmetrized array: `hfar` for `F_{B,L}` from JN, Weyl and the array model. -/
theorem hfar_symEv_gueThermalProduct (hJN : Literature.JohanssonNordenstamGUEMinors)
    (hW : Literature.WeylGUEEigenvalueDensity) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun x => gueThermalProduct (symEv ev) β x L,
          fun x => gueThermalProduct (symEv ev) β x L'; extMeasure P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) := by
  have hlaw' := map_symEv_eq_gueEigLaw hW hev hpair
  have hev' := measurable_symEv hev
  have hm : ∀ L, Measurable fun ω => gueThermalProduct ev β ω L := fun L => by
    simp_rw [gueThermalProduct_eq]
    exact Finset.measurable_prod _ fun a _ => (EdgeBounds.measurable_edgeTrace L _).comp (hev L)
  have hL2 : ∀ L, MemLp (fun ω => gueThermalProduct ev β ω L) 2 P := fun L => by
    refine memLp_of_ext (hm L) ?_
    have := memLp_gueThermalProduct (symEv ev) hev' hlaw' β L
    simp_rw [gueThermalProduct_symEv] at this
    exact this
  obtain ⟨A₂, p₂, h⟩ := hfar_gueThermalProduct_of_JN_L2 hJN ev hev hpair β hβ hL2
  refine ⟨A₂, p₂, fun L L' h1 h2 h3 h4 => ?_⟩
  simp_rw [gueThermalProduct_symEv]
  rw [covariance_ext (hm L) (hm L')]
  exact h L L' h1 h2 h3 h4

/-- On the symmetrized array: `hfar` for the plateau form factor from JN, Weyl and the array
model. -/
theorem hfar_symEv_plateauF2 (hJN : Literature.JohanssonNordenstamGUEMinors)
    (hW : Literature.WeylGUEEigenvalueDensity) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {β : ℝ} (hβ : 0 < β) (τ : ℝ) :
    ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun x => ThermalMoments.plateauF2 β τ (symEv ev) x L,
          fun x => ThermalMoments.plateauF2 β τ (symEv ev) x L'; extMeasure P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) := by
  have hlaw' := map_symEv_eq_gueEigLaw hW hev hpair
  have hev' := measurable_symEv hev
  have hmZ : ∀ L, Measurable fun ω =>
      EdgeBounds.edgeTrace L (EdgeBounds.paperTau β L) (ev L ω) ^ 2 := fun L =>
    ((EdgeBounds.measurable_edgeTrace L _).comp (hev L)).pow_const 2
  have hL2 : ∀ L, MemLp (fun ω => EdgeBounds.edgeTrace L (EdgeBounds.paperTau β L) (ev L ω) ^ 2)
      2 P := fun L => by
    refine memLp_of_ext (hmZ L) ?_
    have hm' : Measurable fun x : Ext Ω =>
        EdgeBounds.edgeTrace L (EdgeBounds.paperTau β L) (symEv ev L x) ^ 2 :=
      ((EdgeBounds.measurable_edgeTrace L _).comp (hev' L)).pow_const 2
    rw [memLp_two_iff_integrable_sq (by simpa only [edgeTrace_symEv] using hm'.aestronglyMeasurable)]
    refine (integrable_comp_ev (symEv ev) hev' hlaw' L (EdgeBounds.paperTau β L) 4).congr
      (ae_of_all _ fun x => ?_)
    simp only [edgeTrace_symEv]
    ring
  have hmF : ∀ L, Measurable fun ω => ThermalMoments.plateauF2 β τ ev ω L := fun L =>
    ((ThermalMoments.measurable_cZ L _).comp (hev L)).norm.pow_const 2
  obtain ⟨A₂, p₂, h⟩ := hfar_normSq_cZ_of_JN_L2 hJN ev hev hpair hβ
    (ThermalMoments.plateauTemp β τ) (ThermalMoments.plateauTemp_re β τ) hL2
  refine ⟨A₂, p₂, fun L L' h1 h2 h3 h4 => ?_⟩
  simp_rw [plateauF2_symEv]
  rw [covariance_ext (hmF L) (hmF L')]
  exact h L L' h1 h2 h3 h4

end MellinAveraging.Symmetrize

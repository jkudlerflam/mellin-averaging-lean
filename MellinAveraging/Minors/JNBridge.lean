import MellinAveraging.Minors.Truncation
import MellinAveraging.Literature.RandomMatrix

/-!
# The cited Johansson–Nordenstam theorem in the form `TwoLevelCorrelation`

`Literature.JohanssonNordenstamGUEMinors` states the two-level correlation identity for the
eigenvalues of the corner `G_r` and of `G_{r'}` (`r + 2 ≤ r'`) of a GUE matrix, for bounded
measurable test functions on `ℝ^k × ℝ^l` with points indexed by `Fin k`, `Fin l`. This file
reindexes it to arbitrary finite index types and product test functions
(`twoLevelCorrelation_bdd_of_JN`), i.e. to `ContinuumCov.TwoLevelCorrelation … BddNonneg BddNonneg`
with the paper's kernel blocks (`Literature.minorBlockKernel` is `ContinuumCov.blockMat` with
`K₁₁ = K_r`, `K₁₂ = minorKernelUpper`, `K₂₁ = minorKernelLower`, `K₂₂ = K_{r'}`). Combined with
`Truncation.twoLevelCorrelation_of_bounded` it gives the identity for thermal weights as soon as
the kernel satisfies envelope bounds.
-/

open MeasureTheory Finset Matrix
open MellinAveraging.Literature

namespace MellinAveraging.Minors

/-- The block kernel of `Literature.minorBlockKernel` is `blockMat` with the GUE-minor blocks. -/
lemma minorBlockKernel_eq_blockMat (r r' : ℕ) {k l : ℕ} (x : Fin k → ℝ) (y : Fin l → ℝ) :
    minorBlockKernel r r' x y
      = blockMat (Hermite.gueKernel r) (minorKernelUpper r r') (minorKernelLower r r')
          (Hermite.gueKernel r') x y := rfl

/-- **Johansson–Nordenstam, reindexed.** From the cited black box: for the corner eigenvalues
`ev` (rank `r`) and the full eigenvalues `ev'` (rank `r'`, `r + 2 ≤ r'`) of the GUE matrix of
`gaussCoordLaw r'`, the two-level correlation identity holds for bounded nonnegative measurable
product test functions on arbitrary finite index types. -/
theorem twoLevelCorrelation_bdd_of_JN (hJN : JohanssonNordenstamGUEMinors) {r r' : ℕ}
    (hr : 1 ≤ r) (hrr : r + 2 ≤ r') (ev : GUECoord r' → (Fin r → ℝ))
    (ev' : GUECoord r' → (Fin r' → ℝ)) (hev : Measurable ev) (hev' : Measurable ev')
    (hevc : ∀ w, IsEigenvalueVector (corner r (by omega) (gueMatrix w)) (ev w))
    (hevf : ∀ w, IsEigenvalueVector (gueMatrix w) (ev' w)) :
    TwoLevelCorrelation (gaussCoordLaw r') ev ev' (Hermite.gueKernel r) (minorKernelUpper r r')
      (minorKernelLower r r') (Hermite.gueKernel r') BddNonneg BddNonneg := by
  intro ι κ _ _ _ _ F G hF hG
  have : IsProbabilityMeasure (gaussCoordLaw r') := by unfold gaussCoordLaw; infer_instance
  set k := Fintype.card ι
  set l := Fintype.card κ
  set e₁ : ι ≃ Fin k := Fintype.equivFin ι
  set e₂ : κ ≃ Fin l := Fintype.equivFin κ
  -- the test functions on `ℝ^k × ℝ^l`
  set f : (Fin k → ℝ) → ℝ := fun x => ∏ i, F i (x (e₁ i)) with hf
  set g : (Fin l → ℝ) → ℝ := fun y => ∏ j, G j (y (e₂ j)) with hg
  choose CF hCF using fun i => (hF i).2.2
  choose CG hCG using fun j => (hG j).2.2
  have hF0 : ∀ i t, 0 ≤ F i t := fun i => (hF i).2.1
  have hG0 : ∀ j t, 0 ≤ G j t := fun j => (hG j).2.1
  have hfm : Measurable f :=
    Finset.measurable_prod _ fun i _ => (hF i).1.comp (measurable_pi_apply (e₁ i))
  have hgm : Measurable g :=
    Finset.measurable_prod _ fun j _ => (hG j).1.comp (measurable_pi_apply (e₂ j))
  have hfb : IsBoundedFun f := ⟨∏ i, CF i, fun x => by
    rw [hf, abs_prod]
    exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
      rw [abs_of_nonneg (hF0 i _)]; exact hCF i _⟩
  have hgb : IsBoundedFun g := ⟨∏ j, CG j, fun y => by
    rw [hg, abs_prod]
    exact prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => by
      rw [abs_of_nonneg (hG0 j _)]; exact hCG j _⟩
  obtain ⟨-, hid⟩ := hJN r r' hr hrr (Fintype.card ι) (Fintype.card κ) f g hfm hgm hfb hgb ev ev'
    hev hev' hevc hevf
  -- the expectation side, reindexed
  have hsum : ∀ w, (∑ h : ι ↪ Fin r, ∑ h' : κ ↪ Fin r',
        (∏ i, F i (ev w (h i))) * ∏ j, G j (ev' w (h' j)))
      = ∑ a : Fin k ↪ Fin r, ∑ b : Fin l ↪ Fin r',
          f (fun c => ev w (a c)) * g (fun d => ev' w (b d)) := by
    intro w
    refine Fintype.sum_equiv (Equiv.embeddingCongr e₁ (Equiv.refl _)) _ _ fun h => ?_
    refine Fintype.sum_equiv (Equiv.embeddingCongr e₂ (Equiv.refl _)) _ _ fun h' => ?_
    simp [hf, hg, Equiv.embeddingCongr_apply]
  -- measurability and integrability of the expectation side (bounded)
  have hLm : Measurable fun w => ∑ h : ι ↪ Fin r, ∑ h' : κ ↪ Fin r',
      (∏ i, F i (ev w (h i))) * ∏ j, G j (ev' w (h' j)) :=
    Finset.measurable_sum _ fun h _ => Finset.measurable_sum _ fun h' _ =>
      (Finset.measurable_prod _ fun i _ =>
        (hF i).1.comp ((measurable_pi_apply (h i)).comp hev)).mul
      (Finset.measurable_prod _ fun j _ =>
        (hG j).1.comp ((measurable_pi_apply (h' j)).comp hev'))
  refine ⟨Integrable.of_bound hLm.aestronglyMeasurable
    ((Fintype.card (ι ↪ Fin r) : ℝ) * (Fintype.card (κ ↪ Fin r') : ℝ)
      * ((∏ i, CF i) * ∏ j, CG j)) (ae_of_all _ fun w => ?_), ?_⟩
  · rw [Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ (h : ι ↪ Fin r) (h' : κ ↪ Fin r'),
        |(∏ i, F i (ev w (h i))) * ∏ j, G j (ev' w (h' j))| ≤ (∏ i, CF i) * ∏ j, CG j := by
      intro h h'
      rw [abs_mul, abs_prod, abs_prod]
      exact mul_le_mul
        (prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
          rw [abs_of_nonneg (hF0 i _)]; exact hCF i _)
        (prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => by
          rw [abs_of_nonneg (hG0 j _)]; exact hCG j _)
        (prod_nonneg fun j _ => abs_nonneg _)
        (prod_nonneg fun i _ => (hF0 i 0).trans (hCF i 0))
    calc ∑ h : ι ↪ Fin r, |∑ h' : κ ↪ Fin r',
          (∏ i, F i (ev w (h i))) * ∏ j, G j (ev' w (h' j))|
        ≤ ∑ _h : ι ↪ Fin r, ∑ _h' : κ ↪ Fin r', (∏ i, CF i) * ∏ j, CG j :=
          sum_le_sum fun h _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h' _ => hterm h h')
      _ = _ := by
          rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul]; ring
  -- the identity, reindexed
  simp_rw [hsum]
  rw [hid]
  -- transport the integral over `ℝ^k × ℝ^l` to `ℝ^ι × ℝ^κ`
  set Φ : (ι → ℝ) × (κ → ℝ) ≃ᵐ (Fin k → ℝ) × (Fin l → ℝ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e₁)
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e₂) with hΦ
  have hΦmp : MeasurePreserving Φ volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e₁).prod
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e₂)
  rw [← hΦmp.integral_comp' (fun p => f p.1 * g p.2 * (minorBlockKernel r r' p.1 p.2).det)]
  congr 1
  funext q
  have h1 : ∀ i, (Φ q).1 (e₁ i) = q.1 i := fun i => by
    simp [hΦ, MeasurableEquiv.prodCongr, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply]
  have h2 : ∀ j, (Φ q).2 (e₂ j) = q.2 j := fun j => by
    simp [hΦ, MeasurableEquiv.prodCongr, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply]
  have hdet : (minorBlockKernel r r' (Φ q).1 (Φ q).2).det
      = (blockMat (Hermite.gueKernel r) (minorKernelUpper r r') (minorKernelLower r r')
          (Hermite.gueKernel r') q.1 q.2).det := by
    rw [← det_submatrix_equiv_self (Equiv.sumCongr e₁ e₂)]
    congr 1
    ext z w
    rcases z with i | j <;> rcases w with i' | j' <;>
      simp [minorBlockKernel, blockMat, crossMat, h1, h2]
  simp only [hf, hg, h1, h2, hdet]

/-- **Johansson–Nordenstam for thermal weights.** Under envelope bounds `|K| ≤ θ √m √m` for the
four blocks of the GUE-minor kernel (in the paper's gauge), the cited theorem and the truncation
limit give the two-level correlation identity for all nonnegative measurable test functions with
`∫ F m < ∞`, in particular for thermal weights. -/
theorem twoLevelCorrelation_env_of_JN (hJN : JohanssonNordenstamGUEMinors) {r r' : ℕ}
    (hr : 1 ≤ r) (hrr : r + 2 ≤ r') (ev : GUECoord r' → (Fin r → ℝ))
    (ev' : GUECoord r' → (Fin r' → ℝ)) (hev : Measurable ev) (hev' : Measurable ev')
    (hevc : ∀ w, IsEigenvalueVector (corner r (by omega) (gueMatrix w)) (ev w))
    (hevf : ∀ w, IsEigenvalueVector (gueMatrix w) (ev' w))
    (hK₁₁ : Measurable (Function.uncurry (Hermite.gueKernel r)))
    (hK₁₂ : Measurable (Function.uncurry (minorKernelUpper r r')))
    (hK₂₁ : Measurable (Function.uncurry (minorKernelLower r r')))
    (hK₂₂ : Measurable (Function.uncurry (Hermite.gueKernel r')))
    {m₁ m₂ : ℝ → ℝ} (hm₁ : ∀ t, 0 ≤ m₁ t) (hm₂ : ∀ t, 0 ≤ m₂ t) {θ : ℝ} (hθ : 0 ≤ θ)
    (e11 : ∀ s t, |Hermite.gueKernel r s t| ≤ θ * (√(m₁ s) * √(m₁ t)))
    (e12 : ∀ s t, |minorKernelUpper r r' s t| ≤ θ * (√(m₁ s) * √(m₂ t)))
    (e21 : ∀ t s, |minorKernelLower r r' t s| ≤ θ * (√(m₂ t) * √(m₁ s)))
    (e22 : ∀ s t, |Hermite.gueKernel r' s t| ≤ θ * (√(m₂ s) * √(m₂ t))) :
    TwoLevelCorrelation (gaussCoordLaw r') ev ev' (Hermite.gueKernel r) (minorKernelUpper r r')
      (minorKernelLower r r') (Hermite.gueKernel r') (EnvAdm m₁) (EnvAdm m₂) :=
  twoLevelCorrelation_of_bounded (fun i => (measurable_pi_apply i).comp hev)
    (fun j => (measurable_pi_apply j).comp hev') hK₁₁ hK₁₂ hK₂₁ hK₂₂ hm₁ hm₂ hθ e11 e12 e21 e22
    (twoLevelCorrelation_bdd_of_JN hJN hr hrr ev ev' hev hev' hevc hevf)

end MellinAveraging.Minors

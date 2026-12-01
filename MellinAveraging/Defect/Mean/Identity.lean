import MellinAveraging.Defect.Mean.Defs

/-!
# The mixed moment of two corners as one-point means plus the connected block integral

For the nested corners `r ≤ L` of one GUE array (`Minors.CornerPairLaw`, the cited
Johansson–Nordenstam theorem), in the far regime `L^{2/3} ≤ L - r ≤ L/2`:
`⟨Z_L(β₁) Z_r(β₂)⟩ = ⟨Z_L(β₁)⟩⟨Z_r(β₂)⟩ + connFin β₁ β₂ r L`.

Proof: the two-level correlation identity for thermal weights (JN → gauge `(C/R)^{1/4}` →
truncation → transfer to the array, as in `Minors.thermalTwoLevel_of_JN`, with the envelope data
of `Minors.minorEnvelope_thermal`) with one point at each level, and the one-level identities;
the `2 × 2` block determinant splits into the product of the diagonal entries (Fubini) and the
gauge-invariant crossing term `-K_{r,L}(x,y) K_{L,r}(y,x)`.
-/

open MeasureTheory ProbabilityTheory Real Set
open MellinAveraging.Literature

noncomputable section

namespace MellinAveraging.Defect.Mean

namespace IdentityAux

/-- A sum over embeddings of `Fin 1` is a sum over the image point. -/
lemma sum_embedding_fin_one {n : ℕ} (φ : Fin n → ℝ) :
    ∑ h : Fin 1 ↪ Fin n, φ (h 0) = ∑ i, φ i :=
  Fintype.sum_equiv Equiv.uniqueEmbeddingEquivResult _ _ (fun _ => rfl)

lemma sum_sum_embedding_fin_one {m n : ℕ} (φ : Fin m → ℝ) (ψ : Fin n → ℝ) :
    ∑ h : Fin 1 ↪ Fin m, ∑ h' : Fin 1 ↪ Fin n, φ (h 0) * ψ (h' 0)
      = (∑ i, φ i) * ∑ j, ψ j := by
  rw [← sum_embedding_fin_one φ, ← sum_embedding_fin_one ψ, Finset.sum_mul_sum]

/-- The `2 × 2` block determinant with one point at each level. -/
lemma det_blockMat_fin_one (K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ) (x y : Fin 1 → ℝ) :
    (Minors.blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y).det
      = K₁₁ (x 0) (x 0) * K₂₂ (y 0) (y 0) - K₁₂ (x 0) (y 0) * K₂₁ (y 0) (x 0) := by
  have e : (Minors.blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y).det
      = (Matrix.reindex (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) finSumFinEquiv
          (Minors.blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y)).det :=
    (Matrix.det_reindex_self _ _).symm
  rw [e, Matrix.det_fin_two]
  have h0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, h0, h1, Minors.blockMat,
    Minors.crossMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]

/-- `∫` over `Fin 1 → ℝ` is `∫` over `ℝ`. -/
lemma integral_fin_one (φ : ℝ → ℝ) : ∫ x : Fin 1 → ℝ, φ (x 0) = ∫ t, φ t :=
  (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' φ

/-- `∫` over `(Fin 1 → ℝ) × (Fin 1 → ℝ)` is `∫` over `ℝ × ℝ`. -/
lemma integral_fin_one_prod (Φ : ℝ × ℝ → ℝ) :
    ∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), Φ (p.1 0, p.2 0) = ∫ q : ℝ × ℝ, Φ q := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).prod (volume_preserving_funUnique (Fin 1) ℝ)
  have h' : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (MeasurableEquiv.funUnique (Fin 1) ℝ)) volume volume := h
  exact h'.integral_comp' Φ

lemma abs_le_of_sqrt {a m : ℝ} (hm : 0 ≤ m) (h : |a| ≤ 1 * (√m * √m)) : |a| ≤ m := by
  rwa [one_mul, Real.mul_self_sqrt hm] at h

lemma abs_mul_le_of_sqrt {a a' b c m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hb : 0 ≤ b)
    (h : |a| ≤ b * (√m₁ * √m₂)) (h' : |a'| ≤ c * (√m₂ * √m₁)) :
    |a * a'| ≤ b * c * (m₁ * m₂) := by
  rw [abs_mul]
  calc |a| * |a'| ≤ (b * (√m₁ * √m₂)) * (c * (√m₂ * √m₁)) :=
        mul_le_mul h h' (abs_nonneg _) (by positivity)
    _ = b * c * ((√m₁ * √m₁) * (√m₂ * √m₂)) := by ring
    _ = b * c * (m₁ * m₂) := by rw [Real.mul_self_sqrt hm₁, Real.mul_self_sqrt hm₂]

end IdentityAux

/-- **Mixed moment = product of means + connected block integral.** -/
theorem integral_mul_edgeTrace_eq (hJN : JohanssonNordenstamGUEMinors) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {r L : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ L)
    (h3 : 2 * (L - r) ≤ L) (h4 : (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - r : ℕ) : ℝ)) :
    ∫ ω, EdgeBounds.edgeTrace L (EdgeBounds.paperTau β₁ L) (ev L ω) *
        EdgeBounds.edgeTrace r (EdgeBounds.paperTau β₂ r) (ev r ω) ∂P =
      (∫ ω, EdgeBounds.edgeTrace L (EdgeBounds.paperTau β₁ L) (ev L ω) ∂P) *
        (∫ ω, EdgeBounds.edgeTrace r (EdgeBounds.paperTau β₂ r) (ev r ω) ∂P) +
      connFin β₁ β₂ r L := by
  /- far-regime arithmetic -/
  have hk4 : 4 ≤ L - r := Minors.four_le_of_edge (r := r) (k := L - r) h1 (by omega)
    (by rw [show r + (L - r) = L by omega]; exact h4)
  have hkr : L - r ≤ r := by omega
  have hk23 : (r : ℝ) ^ (2 / 3 : ℝ) ≤ ((L - r : ℕ) : ℝ) := by
    refine le_trans ?_ h4
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2) (by norm_num)
  have hrr : r + 2 ≤ L := by omega
  have hL : r + (L - r) = L := by omega
  /- envelope data (two temperature families, one weight at each level) -/
  have hlb₂ := fun (s : Finset (Fin 1)) (hs : s.Nonempty) =>
    Minors.levelBound_le_log (N := r) h1 (by omega) hkr le_rfl (by omega)
      (fun _ : Fin 1 => β₂) hβ₂ (fun _ => le_rfl) s hs
  have hlb₁ := fun (s : Finset (Fin 1)) (hs : s.Nonempty) =>
    Minors.levelBound_le_log (N := r + (L - r)) h1 (by omega) hkr (by omega) (by omega)
      (fun _ : Fin 1 => β₁) hβ₁ (fun _ => le_rfl) s hs
  have henv := Minors.minorEnvelope_thermal (r := r) (k := L - r) h1 hk4 hkr hk23
    (fun _ : Fin 1 => β₂) (fun _ : Fin 1 => β₁) (fun s hs => (hlb₂ s hs).1)
    (fun s hs => (hlb₁ s hs).1)
    (Λ := max (Minors.thermalK β₂ (∑ _a : Fin 1, β₂) * (Real.logb 2 (r : ℝ) / 2) ^ 2)
      (Minors.thermalK β₁ (∑ _a : Fin 1, β₁) *
        (Real.logb 2 ((r + (L - r) : ℕ) : ℝ) / 2) ^ 2))
    (fun s hs => (hlb₂ s hs).2.trans (le_max_left _ _))
    (fun s hs => (hlb₁ s hs).2.trans (le_max_right _ _))
  rw [hL] at henv
  /- the two-level identity for the gauged kernels, as in `Minors.thermalTwoLevel_of_JN` -/
  obtain ⟨evc, evf, hevc, hevf, hc, hf, hlaw⟩ := hpair L r h2
  obtain ⟨R₁, C₁, R₂, C₂, hR₁, hC₁, hR₂, hC₂, hR₁m, hC₁m, hR₂m, hC₂m, hθ, hb0, hbθ, hc0, hcθ,
    e11, e12, e21, e22, hI₁, hI₂⟩ := henv
  obtain ⟨hsum, -⟩ := hJN r L h1 hrr 0 0 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    measurable_const measurable_const ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ evc evf hevc
    hevf hc hf
  set h₁ := Minors.gaugeOf R₁ C₁ with hh₁
  set h₂ := Minors.gaugeOf R₂ C₂ with hh₂
  have hh₁0 : ∀ s, h₁ s ≠ 0 := fun s => (Minors.gaugeOf_pos hR₁ hC₁ s).ne'
  have hh₂0 : ∀ s, h₂ s ≠ 0 := fun s => (Minors.gaugeOf_pos hR₂ hC₂ s).ne'
  have hh₁m : Measurable h₁ := Minors.measurable_gaugeOf hR₁m hC₁m
  have hh₂m : Measurable h₂ := Minors.measurable_gaugeOf hR₂m hC₂m
  set m₁ := Minors.envOf R₁ C₁ with hm₁
  set m₂ := Minors.envOf R₂ C₂ with hm₂
  have hm₁0 : ∀ t, 0 ≤ m₁ t := fun t => Minors.envOf_nonneg _ _ t
  have hm₂0 : ∀ t, 0 ≤ m₂ t := fun t => Minors.envOf_nonneg _ _ t
  have g11 := Minors.abs_gaugeK_le hR₁ hC₁ hR₁ hC₁ e11
  have g12 := Minors.abs_gaugeK_le hR₁ hC₁ hR₂ hC₂ e12
  have g21 := Minors.abs_gaugeK_le hR₂ hC₂ hR₁ hC₁ e21
  have g22 := Minors.abs_gaugeK_le hR₂ hC₂ hR₂ hC₂ e22
  have hKup := Minors.measurable_minorKernelUpper r L
  have hKlo := Minors.measurable_minorKernelLower r L hsum
  have hK₁₁ := Minors.measurable_gaugeK (Minors.measurable_gueKernel r) hh₁m hh₁m
  have hK₁₂ := Minors.measurable_gaugeK hKup hh₁m hh₂m
  have hK₂₁ := Minors.measurable_gaugeK hKlo hh₂m hh₁m
  have hK₂₂ := Minors.measurable_gaugeK (Minors.measurable_gueKernel L) hh₂m hh₂m
  have hbdd := (Minors.twoLevelCorrelation_bdd_of_JN hJN h1 hrr evc evf hevc hevf hc hf).gauge
    h₁ h₂ hh₁0 hh₂0
  have hthermal := Minors.twoLevelCorrelation_of_bounded (m₁ := m₁) (m₂ := m₂)
    (fun i => (measurable_pi_apply i).comp hevc) (fun j => (measurable_pi_apply j).comp hevf)
    hK₁₁ hK₁₂ hK₂₁ hK₂₂ hm₁0 hm₂0 zero_le_one
    (fun s t => (g11 s t).trans (mul_le_mul_of_nonneg_right hθ (by positivity)))
    (fun s t => (g12 s t).trans (mul_le_mul_of_nonneg_right hbθ (by positivity)))
    (fun t s => (g21 t s).trans (mul_le_mul_of_nonneg_right hcθ (by positivity)))
    (fun s t => (g22 s t).trans (mul_le_mul_of_nonneg_right hθ (by positivity))) hbdd
  have h12 := hthermal.transfer (hev r) (hev L) hevc hevf hlaw (fun _ hh => hh.1)
    (fun _ hh => hh.1)
  have hone₁ := Minors.oneLevel₁_of_twoLevel h12
  have hone₂ := Minors.oneLevel₂_of_twoLevel h12
  /- the thermal weights are admissible -/
  have hw₂ : ∀ t, 0 < Minors.thermalWeight r β₂ t := fun t => EdgeBounds.edgeWeight_pos _ _ _
  have hw₁ : ∀ t, 0 < Minors.thermalWeight L β₁ t := fun t => EdgeBounds.edgeWeight_pos _ _ _
  have hFA : Minors.EnvAdm m₁ (Minors.thermalWeight r β₂) := by
    refine ⟨(EdgeBounds.continuous_edgeWeight _ _).measurable, fun t => (hw₂ t).le, ?_⟩
    refine (hI₁ Finset.univ Finset.univ_nonempty).1.congr (ae_of_all _ fun t => ?_)
    simp [Minors.blockProd, abs_of_pos (hw₂ t)]
  have hGA : Minors.EnvAdm m₂ (Minors.thermalWeight L β₁) := by
    refine ⟨(EdgeBounds.continuous_edgeWeight _ _).measurable, fun t => (hw₁ t).le, ?_⟩
    refine (hI₂ Finset.univ Finset.univ_nonempty).1.congr (ae_of_all _ fun t => ?_)
    simp [Minors.blockProd, abs_of_pos (hw₁ t)]
  obtain ⟨-, heq2⟩ := h12 (Fin 1) (Fin 1) (fun _ => Minors.thermalWeight r β₂)
    (fun _ => Minors.thermalWeight L β₁) (fun _ => hFA) (fun _ => hGA)
  obtain ⟨-, heq₁⟩ := hone₁ (Fin 1) (fun _ => Minors.thermalWeight r β₂) (fun _ => hFA)
  obtain ⟨-, heq₂⟩ := hone₂ (Fin 1) (fun _ => Minors.thermalWeight L β₁) (fun _ => hGA)
  /- the gauge cancels in the crossing term -/
  have hcancel : ∀ x y, Minors.gaugeK h₁ h₂ (minorKernelUpper r L) x y *
      Minors.gaugeK h₂ h₁ (minorKernelLower r L) y x
        = minorKernelUpper r L x y * minorKernelLower r L y x := by
    intro x y
    simp only [Minors.gaugeK]
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (hh₂0 y) (hh₁0 x))]
    ring
  /- one-point means -/
  have hZr : ∫ ω, EdgeBounds.edgeTrace r (EdgeBounds.paperTau β₂ r) (ev r ω) ∂P
      = ∫ x : ℝ, Minors.thermalWeight r β₂ x * Minors.gaugeK h₁ h₁ (Hermite.gueKernel r) x x := by
    refine Eq.trans ?_ (heq₁.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Fin.prod_univ_one]
      rw [IdentityAux.sum_embedding_fin_one (fun i => Minors.thermalWeight r β₂ (ev r ω i))]
      rfl
    · rw [← IdentityAux.integral_fin_one (fun x => Minors.thermalWeight r β₂ x *
        Minors.gaugeK h₁ h₁ (Hermite.gueKernel r) x x)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [Matrix.det_unique, Minors.crossMat]
  have hZL : ∫ ω, EdgeBounds.edgeTrace L (EdgeBounds.paperTau β₁ L) (ev L ω) ∂P
      = ∫ y : ℝ, Minors.thermalWeight L β₁ y * Minors.gaugeK h₂ h₂ (Hermite.gueKernel L) y y := by
    refine Eq.trans ?_ (heq₂.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Fin.prod_univ_one]
      rw [IdentityAux.sum_embedding_fin_one (fun i => Minors.thermalWeight L β₁ (ev L ω i))]
      rfl
    · rw [← IdentityAux.integral_fin_one (fun y => Minors.thermalWeight L β₁ y *
        Minors.gaugeK h₂ h₂ (Hermite.gueKernel L) y y)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [Matrix.det_unique, Minors.crossMat]
  /- the mixed moment -/
  have hZZ : ∫ ω, EdgeBounds.edgeTrace L (EdgeBounds.paperTau β₁ L) (ev L ω) *
        EdgeBounds.edgeTrace r (EdgeBounds.paperTau β₂ r) (ev r ω) ∂P
      = ∫ q : ℝ × ℝ, (Minors.thermalWeight r β₂ q.1 *
            Minors.gaugeK h₁ h₁ (Hermite.gueKernel r) q.1 q.1) *
          (Minors.thermalWeight L β₁ q.2 * Minors.gaugeK h₂ h₂ (Hermite.gueKernel L) q.2 q.2) +
        Minors.thermalWeight r β₂ q.1 * Minors.thermalWeight L β₁ q.2 *
          (-(minorKernelUpper r L q.1 q.2 * minorKernelLower r L q.2 q.1)) := by
    refine Eq.trans ?_ (heq2.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Fin.prod_univ_one]
      rw [IdentityAux.sum_sum_embedding_fin_one
        (fun i => Minors.thermalWeight r β₂ (ev r ω i))
        (fun j => Minors.thermalWeight L β₁ (ev L ω j))]
      exact mul_comm _ _
    · rw [← IdentityAux.integral_fin_one_prod (fun q : ℝ × ℝ => (Minors.thermalWeight r β₂ q.1 *
            Minors.gaugeK h₁ h₁ (Hermite.gueKernel r) q.1 q.1) *
          (Minors.thermalWeight L β₁ q.2 * Minors.gaugeK h₂ h₂ (Hermite.gueKernel L) q.2 q.2) +
        Minors.thermalWeight r β₂ q.1 * Minors.thermalWeight L β₁ q.2 *
          (-(minorKernelUpper r L q.1 q.2 * minorKernelLower r L q.2 q.1)))]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [Fin.prod_univ_one, IdentityAux.det_blockMat_fin_one]
      rw [← hcancel]
      ring
  /- integrability of the two pieces -/
  have hint11 : Integrable (fun x : ℝ => Minors.thermalWeight r β₂ x *
      Minors.gaugeK h₁ h₁ (Hermite.gueKernel r) x x) := by
    refine hFA.2.2.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (hFA.1.mul (hK₁₁.comp (measurable_id.prodMk measurable_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw₂ x)]
      exact mul_le_mul_of_nonneg_left (IdentityAux.abs_le_of_sqrt (hm₁0 x) (g11 x x))
        (hw₂ x).le
  have hint22 : Integrable (fun y : ℝ => Minors.thermalWeight L β₁ y *
      Minors.gaugeK h₂ h₂ (Hermite.gueKernel L) y y) := by
    refine hGA.2.2.mono' ?_ (ae_of_all _ fun y => ?_)
    · exact (hGA.1.mul (hK₂₂.comp (measurable_id.prodMk measurable_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw₁ y)]
      exact mul_le_mul_of_nonneg_left (IdentityAux.abs_le_of_sqrt (hm₂0 y) (g22 y y))
        (hw₁ y).le
  have hcross : Integrable (fun q : ℝ × ℝ => Minors.thermalWeight r β₂ q.1 *
      Minors.thermalWeight L β₁ q.2 *
        (-(minorKernelUpper r L q.1 q.2 * minorKernelLower r L q.2 q.1)))
      ((volume : Measure ℝ).prod volume) := by
    refine ((hFA.2.2.mul_prod hGA.2.2).const_mul
      (Minors.cB r (L - r) * Minors.cB r (L - r))).mono' ?_ (ae_of_all _ fun q => ?_)
    · exact (((hFA.1.comp measurable_fst).mul (hGA.1.comp measurable_snd)).mul
        (hKup.mul (hKlo.comp measurable_swap)).neg).aestronglyMeasurable
    · have hb : |minorKernelUpper r L q.1 q.2 * minorKernelLower r L q.2 q.1|
          ≤ Minors.cB r (L - r) * Minors.cB r (L - r) * (m₁ q.1 * m₂ q.2) := by
        rw [← hcancel]
        exact IdentityAux.abs_mul_le_of_sqrt (hm₁0 q.1) (hm₂0 q.2) hb0 (g12 q.1 q.2)
          (g21 q.2 q.1)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (mul_pos (hw₂ q.1) (hw₁ q.2))]
      calc Minors.thermalWeight r β₂ q.1 * Minors.thermalWeight L β₁ q.2 *
            |minorKernelUpper r L q.1 q.2 * minorKernelLower r L q.2 q.1|
          ≤ Minors.thermalWeight r β₂ q.1 * Minors.thermalWeight L β₁ q.2 *
            (Minors.cB r (L - r) * Minors.cB r (L - r) * (m₁ q.1 * m₂ q.2)) :=
            mul_le_mul_of_nonneg_left hb (mul_pos (hw₂ q.1) (hw₁ q.2)).le
        _ = Minors.cB r (L - r) * Minors.cB r (L - r) *
            ((Minors.thermalWeight r β₂ q.1 * m₁ q.1) *
              (Minors.thermalWeight L β₁ q.2 * m₂ q.2)) := by
            ring
  /- assembly -/
  rw [hZZ, hZr, hZL]
  unfold connFin
  rw [Measure.volume_eq_prod, integral_add (hint11.mul_prod hint22) hcross,
    integral_prod_mul (fun x => Minors.thermalWeight r β₂ x *
      Minors.gaugeK h₁ h₁ (Hermite.gueKernel r) x x)
      (fun y => Minors.thermalWeight L β₁ y * Minors.gaugeK h₂ h₂ (Hermite.gueKernel L) y y)]
  congr 1
  · exact mul_comm _ _

end MellinAveraging.Defect.Mean

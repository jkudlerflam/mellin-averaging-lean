import MellinAveraging.Minors.ContinuumCov

/-!
# From bounded to thermal test functions in the two-level correlation identity

`Literature.JohanssonNordenstamGUEMinors` gives the two-level correlation identity for bounded
measurable test functions. Thermal weights `e^{σ N^{1/6}(X - 2√N)}` are unbounded. This file
extends the identity (`ContinuumCov.TwoLevelCorrelation`) from bounded nonnegative test functions
to nonnegative test functions integrable against kernel envelopes, by truncation:
* the expectation side converges by monotone convergence (all weights `≥ 0`);
* the integral side converges by dominated convergence, with the envelope bound
  `|det(block)| ≤ N! θ^N ∏ m` as dominating function.

It also records the gauge invariance of the block determinant (`det_blockMat_gauge`): conjugating
the kernel by `h₁(x)`, `h₂(y)` (the "gauge transformation, which cancels in every correlation
function" of App. A.2) leaves every block determinant unchanged, so the identity may be used in
whichever gauge makes the envelope bounds hold.

## Main statements

* `BddNonneg`, `EnvAdm`: the bounded class and the envelope-integrable class.
* `twoLevelCorrelation_of_bounded`: `TwoLevelCorrelation … BddNonneg BddNonneg` and envelope bounds
  `|K| ≤ θ √m √m` on all four blocks imply `TwoLevelCorrelation … (EnvAdm m₁) (EnvAdm m₂)`.
* `det_blockMat_gauge`.
-/

open MeasureTheory Finset Matrix Filter Topology

namespace MellinAveraging.Minors

/-- Bounded nonnegative measurable test functions. -/
def BddNonneg (h : ℝ → ℝ) : Prop := Measurable h ∧ (∀ t, 0 ≤ h t) ∧ ∃ C : ℝ, ∀ t, h t ≤ C

/-- Nonnegative measurable test functions integrable against the envelope `m`. -/
def EnvAdm (m : ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  Measurable h ∧ (∀ t, 0 ≤ h t) ∧ Integrable (fun t => h t * m t)

/-- The truncation `min(h, n)`. -/
noncomputable def trunc (h : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := min (h t) n

lemma trunc_bddNonneg {h : ℝ → ℝ} (hm : Measurable h) (h0 : ∀ t, 0 ≤ h t) (n : ℕ) :
    BddNonneg (trunc h n) :=
  ⟨hm.min measurable_const, fun t => le_min (h0 t) (Nat.cast_nonneg n),
    ⟨n, fun _ => min_le_right _ _⟩⟩

lemma trunc_nonneg {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) (n : ℕ) (t : ℝ) : 0 ≤ trunc h n t :=
  le_min (h0 t) (Nat.cast_nonneg n)

lemma trunc_le {h : ℝ → ℝ} (n : ℕ) (t : ℝ) : trunc h n t ≤ h t := min_le_left _ _

lemma trunc_mono {h : ℝ → ℝ} (t : ℝ) : Monotone fun n : ℕ => trunc h n t := fun a b hab =>
  min_le_min le_rfl (by exact_mod_cast hab)

lemma trunc_eventually_eq (h : ℝ → ℝ) (t : ℝ) : ∀ᶠ n : ℕ in atTop, trunc h n t = h t := by
  filter_upwards [eventually_ge_atTop ⌈h t⌉₊] with n hn
  exact min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))

/-- Finite products of truncations are eventually the untruncated products. -/
lemma prod_trunc_eventually_eq {ι : Type*} [Fintype ι] (F : ι → ℝ → ℝ) (x : ι → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∏ i, trunc (F i) n (x i) = ∏ i, F i (x i) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, trunc (F i) n (x i) = F i (x i) :=
    eventually_all.2 fun i => trunc_eventually_eq (F i) (x i)
  filter_upwards [h] with n hn
  exact prod_congr rfl fun i _ => hn i

lemma prod_trunc_mono {ι : Type*} [Fintype ι] (F : ι → ℝ → ℝ) (hF : ∀ i t, 0 ≤ F i t)
    (x : ι → ℝ) : Monotone fun n : ℕ => ∏ i, trunc (F i) n (x i) := fun a _ hab =>
  prod_le_prod₀ (fun i _ => trunc_nonneg (hF i) a _) fun _ _ => trunc_mono _ hab

/-- **Gauge invariance of the block determinant.** -/
theorem det_blockMat_gauge {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ) (h₁ h₂ : ℝ → ℝ) (hh₁ : ∀ s, h₁ s ≠ 0) (hh₂ : ∀ s, h₂ s ≠ 0)
    (x : ι → ℝ) (y : κ → ℝ) :
    (blockMat (fun s t => h₁ s * K₁₁ s t / h₁ t) (fun s t => h₁ s * K₁₂ s t / h₂ t)
        (fun t s => h₂ t * K₂₁ t s / h₁ s) (fun s t => h₂ s * K₂₂ s t / h₂ t) x y).det
      = (blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y).det := by
  set H : ι ⊕ κ → ℝ := Sum.elim (fun i => h₁ (x i)) (fun j => h₂ (y j)) with hH
  have hH0 : ∀ z, H z ≠ 0 := fun z => by rcases z with i | j; exact hh₁ _; exact hh₂ _
  have hentry : ∀ z w, (blockMat (fun s t => h₁ s * K₁₁ s t / h₁ t)
      (fun s t => h₁ s * K₁₂ s t / h₂ t) (fun t s => h₂ t * K₂₁ t s / h₁ s)
      (fun s t => h₂ s * K₂₂ s t / h₂ t) x y) z w
      = H z * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y) z w / H w := fun z w => by
    rcases z with i | j <;> rcases w with i' | j' <;> simp [blockMat, crossMat, hH]
  rw [det_apply', det_apply']
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  simp_rw [hentry]
  rw [prod_div_distrib, prod_mul_distrib, Equiv.prod_comp σ H]
  have : ∏ z, H z ≠ 0 := prod_ne_zero_iff.2 fun z _ => hH0 z
  field_simp

/-- **Truncation limit.** If the two-level correlation identity holds for bounded nonnegative
measurable test functions and all four kernel blocks satisfy `|K| ≤ θ √m √m`, it holds for all
nonnegative measurable test functions `F` with `∫ F m < ∞` (in particular for thermal weights),
including the integrability of the expectation side. -/
theorem twoLevelCorrelation_of_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r r' : ℕ} {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ}
    (hlam : ∀ i, Measurable fun ω => lam ω i) (hlam' : ∀ j, Measurable fun ω => lam' ω j)
    {K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ}
    (hK₁₁ : Measurable (Function.uncurry K₁₁)) (hK₁₂ : Measurable (Function.uncurry K₁₂))
    (hK₂₁ : Measurable (Function.uncurry K₂₁)) (hK₂₂ : Measurable (Function.uncurry K₂₂))
    {m₁ m₂ : ℝ → ℝ} (hm₁ : ∀ t, 0 ≤ m₁ t) (hm₂ : ∀ t, 0 ≤ m₂ t) {θ : ℝ} (hθ : 0 ≤ θ)
    (e11 : ∀ s t, |K₁₁ s t| ≤ θ * (√(m₁ s) * √(m₁ t)))
    (e12 : ∀ s t, |K₁₂ s t| ≤ θ * (√(m₁ s) * √(m₂ t)))
    (e21 : ∀ t s, |K₂₁ t s| ≤ θ * (√(m₂ t) * √(m₁ s)))
    (e22 : ∀ s t, |K₂₂ s t| ≤ θ * (√(m₂ s) * √(m₂ t)))
    (hbdd : TwoLevelCorrelation μ lam lam' K₁₁ K₁₂ K₂₁ K₂₂ BddNonneg BddNonneg) :
    TwoLevelCorrelation μ lam lam' K₁₁ K₁₂ K₂₁ K₂₂ (EnvAdm m₁) (EnvAdm m₂) := by
  intro ι κ _ _ _ _ F G hF hG
  -- truncated families
  set Fn : ℕ → ι → ℝ → ℝ := fun n i => trunc (F i) n with hFn
  set Gn : ℕ → κ → ℝ → ℝ := fun n j => trunc (G j) n with hGn
  have hb := fun n => hbdd ι κ (Fn n) (Gn n) (fun i => trunc_bddNonneg (hF i).1 (hF i).2.1 n)
    (fun j => trunc_bddNonneg (hG j).1 (hG j).2.1 n)
  -- the two sides
  set Lhs : Ω → ℝ := fun ω => ∑ h : ι ↪ Fin r, ∑ h' : κ ↪ Fin r',
    (∏ i, F i (lam ω (h i))) * ∏ j, G j (lam' ω (h' j)) with hLhs
  set Lhsn : ℕ → Ω → ℝ := fun n ω => ∑ h : ι ↪ Fin r, ∑ h' : κ ↪ Fin r',
    (∏ i, Fn n i (lam ω (h i))) * ∏ j, Gn n j (lam' ω (h' j)) with hLhsn
  set Rhs : (ι → ℝ) × (κ → ℝ) → ℝ := fun p =>
    (∏ i, F i (p.1 i)) * (∏ j, G j (p.2 j)) * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det with hRhs
  set Rhsn : ℕ → (ι → ℝ) × (κ → ℝ) → ℝ := fun n p =>
    (∏ i, Fn n i (p.1 i)) * (∏ j, Gn n j (p.2 j)) * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det
    with hRhsn
  -- nonnegativity
  have hF0 : ∀ i t, 0 ≤ F i t := fun i => (hF i).2.1
  have hG0 : ∀ j t, 0 ≤ G j t := fun j => (hG j).2.1
  have hLhs0 : ∀ ω, 0 ≤ Lhs ω := fun ω => sum_nonneg fun h _ => sum_nonneg fun h' _ =>
    mul_nonneg (prod_nonneg fun i _ => hF0 i _) (prod_nonneg fun j _ => hG0 j _)
  have hLhsn0 : ∀ n ω, 0 ≤ Lhsn n ω := fun n ω => sum_nonneg fun h _ => sum_nonneg fun h' _ =>
    mul_nonneg (prod_nonneg fun i _ => trunc_nonneg (hF0 i) n _)
      (prod_nonneg fun j _ => trunc_nonneg (hG0 j) n _)
  -- the dominating function
  set D : (ι → ℝ) × (κ → ℝ) → ℝ := fun p =>
    (Fintype.card (ι ⊕ κ)).factorial * θ ^ Fintype.card (ι ⊕ κ) *
      ((∏ i, F i (p.1 i) * m₁ (p.1 i)) * ∏ j, G j (p.2 j) * m₂ (p.2 j)) with hD
  have hDint : Integrable D := by
    refine Integrable.const_mul ?_ _
    exact (Integrable.fintype_prod (μ := fun _ => volume) fun i => (hF i).2.2).mul_prod
      (Integrable.fintype_prod (μ := fun _ => volume) fun j => (hG j).2.2)
  have hdet : ∀ p : (ι → ℝ) × (κ → ℝ), |(blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det|
      ≤ (Fintype.card (ι ⊕ κ)).factorial * θ ^ Fintype.card (ι ⊕ κ) *
        ((∏ i, m₁ (p.1 i)) * ∏ j, m₂ (p.2 j)) := by
    intro p
    have h := abs_det_le_env (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2)
      (Sum.elim (fun i => θ * m₁ (p.1 i)) (fun j => θ * m₂ (p.2 j)))
      (fun z => by rcases z with i | j; exact mul_nonneg hθ (hm₁ _); exact mul_nonneg hθ (hm₂ _))
      (fun z w => by
        rcases z with i | j <;> rcases w with i' | j' <;>
          simp only [blockMat, crossMat, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
            fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Sum.elim_inl, Sum.elim_inr,
            sqrt_mul_sqrt_scale hθ]
        · exact e11 _ _
        · exact e12 _ _
        · exact e21 _ _
        · exact e22 _ _)
    rw [Fintype.prod_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, prod_const, card_univ] at h
    rw [Fintype.card_sum]
    calc |(blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det|
        ≤ ((Fintype.card (ι ⊕ κ)).factorial : ℝ) * (θ ^ Fintype.card ι * (∏ i, m₁ (p.1 i))
            * (θ ^ Fintype.card κ * ∏ j, m₂ (p.2 j))) := h
      _ = _ := by rw [Fintype.card_sum, pow_add]; ring
  have hbound : ∀ n p, |Rhsn n p| ≤ D p := by
    intro n p
    simp only [hRhsn, hD]
    rw [abs_mul, abs_mul, abs_of_nonneg (prod_nonneg fun i _ => trunc_nonneg (hF0 i) n _),
      abs_of_nonneg (prod_nonneg fun j _ => trunc_nonneg (hG0 j) n _)]
    have h1 : ∏ i, Fn n i (p.1 i) ≤ ∏ i, F i (p.1 i) :=
      prod_le_prod₀ (fun i _ => trunc_nonneg (hF0 i) n _) fun i _ => trunc_le n _
    have h2 : ∏ j, Gn n j (p.2 j) ≤ ∏ j, G j (p.2 j) :=
      prod_le_prod₀ (fun j _ => trunc_nonneg (hG0 j) n _) fun j _ => trunc_le n _
    have hP1 : 0 ≤ ∏ i, F i (p.1 i) := prod_nonneg fun i _ => hF0 i _
    have hP2 : 0 ≤ ∏ j, G j (p.2 j) := prod_nonneg fun j _ => hG0 j _
    calc (∏ i, Fn n i (p.1 i)) * (∏ j, Gn n j (p.2 j))
          * |(blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det|
        ≤ (∏ i, F i (p.1 i)) * (∏ j, G j (p.2 j))
          * ((Fintype.card (ι ⊕ κ)).factorial * θ ^ Fintype.card (ι ⊕ κ) *
            ((∏ i, m₁ (p.1 i)) * ∏ j, m₂ (p.2 j))) :=
          mul_le_mul (mul_le_mul h1 h2 (prod_nonneg fun j _ => trunc_nonneg (hG0 j) n _) hP1)
            (hdet p) (abs_nonneg _) (mul_nonneg hP1 hP2)
      _ = (Fintype.card (ι ⊕ κ)).factorial * θ ^ Fintype.card (ι ⊕ κ) *
            ((∏ i, F i (p.1 i) * m₁ (p.1 i)) * ∏ j, G j (p.2 j) * m₂ (p.2 j)) := by
          rw [prod_mul_distrib, prod_mul_distrib]; ring
  -- measurability
  have hPFn : ∀ n, Measurable fun x : ι → ℝ => ∏ i, Fn n i (x i) := fun n =>
    Finset.measurable_prod _ fun i _ =>
      (((hF i).1.min measurable_const).comp (measurable_pi_apply i))
  have hPGn : ∀ n, Measurable fun y : κ → ℝ => ∏ j, Gn n j (y j) := fun n =>
    Finset.measurable_prod _ fun j _ =>
      (((hG j).1.min measurable_const).comp (measurable_pi_apply j))
  have hRhsnm : ∀ n, Measurable (Rhsn n) := fun n =>
    (((hPFn n).comp measurable_fst).mul ((hPGn n).comp measurable_snd)).mul
      (measurable_blockMat_det hK₁₁ hK₁₂ hK₂₁ hK₂₂)
  -- the integral side converges
  have hRlim : Tendsto (fun n => ∫ p, Rhsn n p) atTop (𝓝 (∫ p, Rhs p)) := by
    refine tendsto_integral_of_dominated_convergence D (fun n => (hRhsnm n).aestronglyMeasurable)
      hDint (fun n => ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hbound n p)
      (ae_of_all _ fun p => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [prod_trunc_eventually_eq F p.1, prod_trunc_eventually_eq G p.2]
      with n h1 h2
    simp only [hRhsn, hRhs, hFn, hGn]
    rw [h1, h2]
  -- the expectation side: monotone convergence
  have hLm : ∀ n, Measurable (Lhsn n) := fun n =>
    Finset.measurable_sum _ fun h _ => Finset.measurable_sum _ fun h' _ =>
      (Finset.measurable_prod _ fun i _ =>
        ((hF i).1.min measurable_const).comp (hlam (h i))).mul
      (Finset.measurable_prod _ fun j _ =>
        ((hG j).1.min measurable_const).comp (hlam' (h' j)))
  have hLmeas : Measurable Lhs :=
    Finset.measurable_sum _ fun h _ => Finset.measurable_sum _ fun h' _ =>
      (Finset.measurable_prod _ fun i _ => (hF i).1.comp (hlam (h i))).mul
      (Finset.measurable_prod _ fun j _ => (hG j).1.comp (hlam' (h' j)))
  have hmono : ∀ ω, Monotone fun n => Lhsn n ω := fun ω a b hab =>
    sum_le_sum fun h _ => sum_le_sum fun h' _ =>
      mul_le_mul (prod_trunc_mono F hF0 _ hab) (prod_trunc_mono G hG0 _ hab)
        (prod_nonneg fun j _ => trunc_nonneg (hG0 j) a _)
        (prod_nonneg fun i _ => trunc_nonneg (hF0 i) b _)
  have hLlim : ∀ ω, Tendsto (fun n => Lhsn n ω) atTop (𝓝 (Lhs ω)) := fun ω => by
    refine tendsto_const_nhds.congr' ?_
    have hall : ∀ᶠ n : ℕ in atTop, ∀ h : ι ↪ Fin r, ∀ h' : κ ↪ Fin r',
        (∏ i, Fn n i (lam ω (h i))) * ∏ j, Gn n j (lam' ω (h' j))
          = (∏ i, F i (lam ω (h i))) * ∏ j, G j (lam' ω (h' j)) := by
      refine eventually_all.2 fun h => eventually_all.2 fun h' => ?_
      filter_upwards [prod_trunc_eventually_eq F (fun i => lam ω (h i)),
        prod_trunc_eventually_eq G (fun j => lam' ω (h' j))] with n h1 h2
      simp only [hFn, hGn]
      rw [h1, h2]
    filter_upwards [hall] with n hn
    simp only [hLhsn, hLhs]
    exact (sum_congr rfl fun h _ => sum_congr rfl fun h' _ => hn h h').symm
  have hlin : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (Lhsn n ω) ∂μ) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Lhs ω) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => (hLm n).ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun ω a b hab => ENNReal.ofReal_le_ofReal (hmono ω hab))
      (ae_of_all _ fun ω => (ENNReal.continuous_ofReal.tendsto _).comp (hLlim ω))
  have heq : ∀ n, ∫⁻ ω, ENNReal.ofReal (Lhsn n ω) ∂μ = ENNReal.ofReal (∫ p, Rhsn n p) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hb n).1 (ae_of_all _ fun ω => hLhsn0 n ω)]
    congr 1
    exact (hb n).2
  have hlin' : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (Lhsn n ω) ∂μ) atTop
      (𝓝 (ENNReal.ofReal (∫ p, Rhs p))) := by
    simp_rw [heq]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hRlim
  have hL : ∫⁻ ω, ENNReal.ofReal (Lhs ω) ∂μ = ENNReal.ofReal (∫ p, Rhs p) :=
    tendsto_nhds_unique hlin hlin'
  -- `∫ Rhs ≥ 0` as a limit of `∫ Lhsn ≥ 0`
  have hR0 : 0 ≤ ∫ p, Rhs p := by
    refine ge_of_tendsto hRlim (Eventually.of_forall fun n => ?_)
    rw [← (hb n).2]
    exact integral_nonneg fun ω => hLhsn0 n ω
  have hint : Integrable Lhs μ :=
    ⟨hLmeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hLhs0)).2 (by rw [hL]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hLhs0) hLmeas.aestronglyMeasurable, hL,
    ENNReal.toReal_ofReal hR0]

end MellinAveraging.Minors

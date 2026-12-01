import MellinAveraging.Minors.ContinuumCov
import MellinAveraging.Minors.CovarianceBound

/-!
# eq:cov2 from the continuum two-level structure: the field `GUEInputs.cov`

Assembly of App. A.2 for continuous point processes (no finite ground set is used):
* `ThermalTwoLevel μ X Y n n' b c θ Λ`: `X`, `Y` are products of `n`, `n'` linear statistics of the
  eigenvalues of two corners, which form a continuum two-level determinantal process
  (`ContinuumCov.TwoLevelCorrelation`, the shape of `Literature.JohanssonNordenstamGUEMinors`)
  with envelope-bounded kernel, off-diagonal factors `b, c ≤ θ` and one-point thermal integrals
  `≤ Λ`;
* `abs_cov_le_of_thermalTwoLevel`: then `|Cov(X,Y)| ≤ p(n) p(n') (n+n')! θ^{n+n'} Λ^{n+n'} b c`
  (`ContinuumCov.abs_cov_prod_linStat_le_uniform`);
* `hconn_of_thermalTwoLevel`: with `Λ ≲ u^p` this is the hypothesis `hconn` of
  `CovarianceBound.far_of_block_bounds`;
* `gueInputs_cov_of_thermalTwoLevel`: together with the moment bound eq:momentbound (small `k`)
  and block factors `b, c ≲ u^q L^{2/3}/k` (large `k`; cf. `EdgeBlocks.abs_minorUpper_le_edge_gue`
  for the sup bound), the conclusion is the field `GUEInputs.cov` of `Inputs.lean` verbatim.
-/

open MeasureTheory ProbabilityTheory Finset
open MellinAveraging.ThermalMoments (Parts)

namespace MellinAveraging.Minors

/-- **Continuum two-level thermal data for one pair of corners.** -/
def ThermalTwoLevel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) (n n' : ℕ)
    (b c θ Λ : ℝ) : Prop :=
  ∃ (r r' : ℕ) (lam : Ω → Fin r → ℝ) (lam' : Ω → Fin r' → ℝ) (K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ)
    (Adm₁ Adm₂ : (ℝ → ℝ) → Prop) (f : Fin n → ℝ → ℝ) (g : Fin n' → ℝ → ℝ) (m₁ m₂ : ℝ → ℝ),
    TwoLevelCorrelation μ lam lam' K₁₁ K₁₂ K₂₁ K₂₂ Adm₁ Adm₂ ∧
    OneLevelCorrelation μ lam K₁₁ Adm₁ ∧ OneLevelCorrelation μ lam' K₂₂ Adm₂ ∧
    (∀ s, s.Nonempty → Adm₁ (blockProd f s)) ∧ (∀ s, s.Nonempty → Adm₂ (blockProd g s)) ∧
    (∀ a, Measurable (f a)) ∧ (∀ a, Measurable (g a)) ∧
    (∀ t, 0 ≤ m₁ t) ∧ (∀ t, 0 ≤ m₂ t) ∧
    Measurable (Function.uncurry K₁₁) ∧ Measurable (Function.uncurry K₁₂) ∧
    Measurable (Function.uncurry K₂₁) ∧ Measurable (Function.uncurry K₂₂) ∧
    0 ≤ b ∧ b ≤ θ ∧ 0 ≤ c ∧ c ≤ θ ∧
    (∀ s t, |K₁₁ s t| ≤ √(m₁ s) * √(m₁ t)) ∧ (∀ s t, |K₂₂ s t| ≤ √(m₂ s) * √(m₂ t)) ∧
    (∀ s t, |K₁₂ s t| ≤ b * (√(m₁ s) * √(m₂ t))) ∧
    (∀ t s, |K₂₁ t s| ≤ c * (√(m₂ t) * √(m₁ s))) ∧
    (∀ s, s.Nonempty → Integrable (fun t => |blockProd f s t| * m₁ t)) ∧
    (∀ s, s.Nonempty → Integrable (fun t => |blockProd g s t| * m₂ t)) ∧
    (∀ s, s.Nonempty → ∫ t, |blockProd f s t| * m₁ t ≤ Λ) ∧
    (∀ s, s.Nonempty → ∫ t, |blockProd g s t| * m₂ t ≤ Λ) ∧
    X = (fun ω => ∏ a, ∑ i, f a (lam ω i)) ∧ Y = (fun ω => ∏ a, ∑ j, g a (lam' ω j))

/-- The covariance bound for one pair of corners. -/
theorem abs_cov_le_of_thermalTwoLevel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {n n' : ℕ} {b c θ Λ : ℝ}
    (h : ThermalTwoLevel μ X Y n n' b c θ Λ) (hθ : 1 ≤ θ) (hΛ : 1 ≤ Λ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]|
      ≤ (Fintype.card (Finpartition (univ : Finset (Fin n))))
          * (Fintype.card (Finpartition (univ : Finset (Fin n'))))
          * (n + n').factorial * θ ^ (n + n') * Λ ^ n * Λ ^ n' * (b * c) := by
  obtain ⟨r, r', lam, lam', K₁₁, K₁₂, K₂₁, K₂₂, Adm₁, Adm₂, f, g, m₁, m₂, h12, h1, h2, hfA, hgA,
    hfm, hgm, hm₁, hm₂, hK₁₁, hK₁₂, hK₂₁, hK₂₂, hb0, hbθ, hc0, hcθ, e11, e22, e12, e21, hint₁,
    hint₂, hΛ₁, hΛ₂, rfl, rfl⟩ := h
  exact abs_cov_prod_linStat_le_uniform h12 h1 h2 f g hfA hgA hfm hgm hm₁ hm₂ hK₁₁ hK₁₂ hK₂₁
    hK₂₂ hθ hb0 hbθ hc0 hcθ e11 e22 e12 e21 hint₁ hint₂ hΛ hΛ hΛ₁ hΛ₂ hX hY

lemma ThermalTwoLevel.nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    {n n' : ℕ} {b c θ Λ : ℝ} (h : ThermalTwoLevel μ X Y n n' b c θ Λ) : 0 ≤ b ∧ 0 ≤ c := by
  obtain ⟨r, r', lam, lam', K₁₁, K₁₂, K₂₁, K₂₂, Adm₁, Adm₂, f, g, m₁, m₂, h12, h1, h2, hfA, hgA,
    hfm, hgm, hm₁, hm₂, hK₁₁, hK₁₂, hK₂₁, hK₂₂, hb0, hbθ, hc0, hcθ, e11, e22, e12, e21, hint₁,
    hint₂, hΛ₁, hΛ₂, hXe, hYe⟩ := h
  exact ⟨hb0, hc0⟩

/-- **`hconn` from the continuum two-level structure.** If every pair of corners `L' < L` in the
large-separation regime carries `ThermalTwoLevel` data with a fixed number `n` of boundaries,
fixed `θ ≥ 1` and one-point integrals `1 ≤ Λ_L ≤ A u_L^p`, then
`|Cov(F_{B,L}, F_{B,L'})| ≤ C u_L^{2np} · b · c`. -/
theorem hconn_of_thermalTwoLevel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : Ω → ℕ → ℝ) (hL2 : ∀ L, MemLp (fun ω => F ω L) 2 μ)
    {n : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) (b c : ℕ → ℕ → ℝ) (Λ : ℕ → ℝ) {A : ℝ} {p : ℕ}
    (hΛ : ∀ L : ℕ, 1 ≤ L → 1 ≤ Λ L ∧ Λ L ≤ A * (2 + Real.logb 2 L) ^ p)
    (hdata : ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      ThermalTwoLevel μ (fun ω => F ω L') (fun ω => F ω L) n n (b L L') (c L L') θ (Λ L)) :
    ∃ C : ℝ, ∃ q : ℕ, 0 ≤ C ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => F ω L, fun ω => F ω L'; μ]| ≤ C * (2 + Real.logb 2 L) ^ q * (b L L' * c L L')
      := by
  set P : ℝ := ((Fintype.card (Finpartition (univ : Finset (Fin n))) : ℕ) : ℝ) with hP
  refine ⟨P * P * (n + n).factorial * θ ^ (n + n) * (max A 1) ^ (n + n), p * (n + n),
    by positivity, fun L L' h1 h2 h3 h4 => ?_⟩
  have hL : 1 ≤ L := h1.trans h2
  obtain ⟨hΛ1, hΛA⟩ := hΛ L hL
  have hu1 : (1 : ℝ) ≤ 2 + Real.logb 2 L := by
    have : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast hL)
    linarith
  obtain ⟨hb0, hc0⟩ := (hdata L L' h1 h2 h3 h4).nonneg
  rw [covariance_comm]
  refine (abs_cov_le_of_thermalTwoLevel (hdata L L' h1 h2 h3 h4) hθ hΛ1 (hL2 L') (hL2 L)).trans ?_
  have hΛmax : Λ L ≤ max A 1 * (2 + Real.logb 2 L) ^ p :=
    hΛA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpow : Λ L ^ n * Λ L ^ n ≤ (max A 1) ^ (n + n) * (2 + Real.logb 2 L) ^ (p * (n + n)) := by
    rw [← pow_add, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hΛmax _
  have hbc : 0 ≤ b L L' * c L L' := mul_nonneg hb0 hc0
  calc P * P * (n + n).factorial * θ ^ (n + n) * Λ L ^ n * Λ L ^ n * (b L L' * c L L')
      = P * P * (n + n).factorial * θ ^ (n + n) * (Λ L ^ n * Λ L ^ n) * (b L L' * c L L') := by
        ring
    _ ≤ P * P * (n + n).factorial * θ ^ (n + n)
          * ((max A 1) ^ (n + n) * (2 + Real.logb 2 L) ^ (p * (n + n))) * (b L L' * c L L') := by
        gcongr
    _ = P * P * (n + n).factorial * θ ^ (n + n) * (max A 1) ^ (n + n)
          * (2 + Real.logb 2 L) ^ (p * (n + n)) * (b L L' * c L L') := by ring

/-- **The field `GUEInputs.cov` from the continuum structure.** Hypotheses:
* `hmom`: eq:momentbound, `E F_{B,L}² ≲ u_L^{p₁}` (small separations);
* `hdata`: for `k = L - L' ≥ L^{2/3}`, continuum two-level thermal data
  (Johansson–Nordenstam correlation identities with envelope-bounded kernel), with `n` boundaries,
  fixed `θ ≥ 1` and one-point thermal integrals `1 ≤ Λ_L ≲ u_L^p`;
* `hbc`: the off-diagonal envelope factors are `≲ u_L^q L^{2/3}/k`.
The conclusion is the field `GUEInputs.cov` of `Inputs.lean` verbatim. -/
theorem gueInputs_cov_of_thermalTwoLevel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : Ω → ℕ → ℝ) (hL2 : ∀ L, MemLp (fun ω => F ω L) 2 μ)
    (hmom : ∃ A₁ : ℝ, ∃ p₁ : ℕ, ∀ L : ℕ, 1 ≤ L →
      μ[(fun ω => F ω L) ^ 2] ≤ A₁ * (2 + Real.logb 2 L) ^ p₁)
    {n : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) (b c : ℕ → ℕ → ℝ) (Λ : ℕ → ℝ) {A : ℝ} {p : ℕ}
    (hΛ : ∀ L : ℕ, 1 ≤ L → 1 ≤ Λ L ∧ Λ L ≤ A * (2 + Real.logb 2 L) ^ p)
    (hdata : ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      ThermalTwoLevel μ (fun ω => F ω L') (fun ω => F ω L) n n (b L L') (c L L') θ (Λ L))
    (hbc : ∃ B : ℝ, ∃ q : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      0 ≤ b L L' ∧ 0 ≤ c L L' ∧
      b L L' ≤ B * (2 + Real.logb 2 L) ^ q * ((L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ)) ∧
      c L L' ≤ B * (2 + Real.logb 2 L) ^ q * ((L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ))) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => F ω L, fun ω => F ω L'; μ]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') :=
  cov_envelope_of_moment_and_far F hL2 hmom
    (far_of_block_bounds F b c (hconn_of_thermalTwoLevel F hL2 hθ b c Λ hΛ hdata) hbc)

end MellinAveraging.Minors

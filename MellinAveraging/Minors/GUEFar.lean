import MellinAveraging.Minors.RowColumn
import MellinAveraging.EdgeBounds.Growth
import MellinAveraging.Minors.EdgeBlocks

/-!
# The large-separation covariance bound for the paper's `F_{B,L}` (`hfar` of `Main.lean`)

Assembly from the cited Johansson–Nordenstam theorem:
* kernel measurability, including the lower block (a convergent series; summability is part of
  `Literature.JohanssonNordenstamGUEMinors`): `measurable_gueKernel`,
  `measurable_minorKernelUpper`, `measurable_minorKernelLower`;
* `MinorEnvelope r r' f g b c θ Λ`: row/column envelopes of the four blocks of the GUE-minor
  kernel (paper's gauge) with off-diagonal factors `b`, `c` and thermal one-point integrals of the
  effective weights `√(R C)` at most `Λ` — the remaining analytic input (see the report);
* `thermalTwoLevel_of_JN`: JN (bounded test functions) → gauge `(C/R)^{1/4}` → truncation →
  transfer to the array along `CornerPairLaw` → `GUECov.ThermalTwoLevel` data;
* `hfar_of_JN`: the hypothesis `hfar` of `Main.cov_gueThermalProduct` for
  `F_{B,L}(ω) = ∏_a Z_L(β_a)` (`Z_L = EdgeBounds.edgeTrace L (paperTau β L)`), from JN, the array
  model, `MinorEnvelope` with `Λ_L ≲ u_L^p`, and off-diagonal factors `b, c ≲ u^q L^{2/3}/k`.
-/

open MeasureTheory ProbabilityTheory Finset
open MellinAveraging.Literature

namespace MellinAveraging.Minors

/-! ## Measurability of the GUE-minor kernel -/

lemma measurable_gueHermiteFun (j : ℕ) : Measurable (Hermite.gueHermiteFun j) :=
  (EdgeBounds.continuous_gueHermiteFun j).measurable

lemma measurable_gueKernel (r : ℕ) : Measurable (Function.uncurry (Hermite.gueKernel r)) := by
  have e : Function.uncurry (Hermite.gueKernel r) = fun p : ℝ × ℝ =>
      ∑ j ∈ Finset.range r, Hermite.gueHermiteFun j p.1 * Hermite.gueHermiteFun j p.2 := by
    funext p; rfl
  rw [e]
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_gueHermiteFun j).comp measurable_fst).mul
      ((measurable_gueHermiteFun j).comp measurable_snd)

lemma measurable_minorKernelUpper (r r' : ℕ) :
    Measurable (Function.uncurry (minorKernelUpper r r')) := by
  have e : Function.uncurry (minorKernelUpper r r') = fun p : ℝ × ℝ =>
      ∑ q ∈ Finset.Icc 1 r, minorUpperCoeff r r' q * Hermite.gueHermiteFun (r - q) p.1
        * Hermite.gueHermiteFun (r' - q) p.2 := by
    funext p; rfl
  rw [e]
  exact Finset.measurable_sum _ fun q _ =>
    (((measurable_gueHermiteFun _).comp measurable_fst).const_mul _).mul
      ((measurable_gueHermiteFun _).comp measurable_snd)

/-- The lower block is measurable: it is the pointwise limit of its partial sums. -/
lemma measurable_minorKernelLower (r r' : ℕ)
    (hs : ∀ X Y : ℝ, Summable fun p : ℕ =>
      minorLowerCoeff r r' p * Hermite.gueHermiteFun (r' + p) Y * Hermite.gueHermiteFun (r + p) X) :
    Measurable (Function.uncurry (minorKernelLower r r')) := by
  set term : ℕ → ℝ × ℝ → ℝ := fun p z =>
    minorLowerCoeff r r' p * Hermite.gueHermiteFun (r' + p) z.1 * Hermite.gueHermiteFun (r + p) z.2
    with hterm
  have hm : ∀ N, Measurable fun z : ℝ × ℝ => -∑ p ∈ Finset.range N, term p z := fun N =>
    (Finset.measurable_sum _ fun p _ =>
      (((measurable_gueHermiteFun _).comp measurable_fst).const_mul _).mul
        ((measurable_gueHermiteFun _).comp measurable_snd)).neg
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun z => ?_)
  have h := (hs z.2 z.1).hasSum.tendsto_sum_nat
  exact h.neg

/-! ## The remaining analytic input -/

/-- **Row/column envelopes of the GUE-minor kernel with thermal integrals.** For corners `r < r'`
there are positive measurable row and column envelopes `R₁, C₁` (level `r`) and `R₂, C₂`
(level `r'`) with
`|K_r(s,t)| ≤ √R₁(s)√C₁(t)`, `|K_{r,r'}(s,t)| ≤ b √R₁(s)√C₂(t)`,
`|K_{r',r}(t,s)| ≤ c √R₂(t)√C₁(s)`, `|K_{r'}(s,t)| ≤ √R₂(s)√C₂(t)`, `0 ≤ b, c ≤ θ`, `1 ≤ θ`,
and every product of thermal weights `f` (level `r`), `g` (level `r'`) has thermal integral
`∫ |f_s| √(R₁C₁) ≤ Λ`, `∫ |g_s| √(R₂C₂) ≤ Λ`. -/
def MinorEnvelope (r r' : ℕ) {n n' : ℕ} (f : Fin n → ℝ → ℝ) (g : Fin n' → ℝ → ℝ)
    (b c θ Λ : ℝ) : Prop :=
  ∃ R₁ C₁ R₂ C₂ : ℝ → ℝ, (∀ z, 0 < R₁ z) ∧ (∀ z, 0 < C₁ z) ∧ (∀ z, 0 < R₂ z) ∧
    (∀ z, 0 < C₂ z) ∧ Measurable R₁ ∧ Measurable C₁ ∧ Measurable R₂ ∧ Measurable C₂ ∧
    1 ≤ θ ∧ 0 ≤ b ∧ b ≤ θ ∧ 0 ≤ c ∧ c ≤ θ ∧
    (∀ s t, |Hermite.gueKernel r s t| ≤ 1 * (√(R₁ s) * √(C₁ t))) ∧
    (∀ s t, |minorKernelUpper r r' s t| ≤ b * (√(R₁ s) * √(C₂ t))) ∧
    (∀ t s, |minorKernelLower r r' t s| ≤ c * (√(R₂ t) * √(C₁ s))) ∧
    (∀ s t, |Hermite.gueKernel r' s t| ≤ 1 * (√(R₂ s) * √(C₂ t))) ∧
    (∀ s : Finset (Fin n), s.Nonempty →
      Integrable (fun t => |blockProd f s t| * envOf R₁ C₁ t) ∧
      ∫ t, |blockProd f s t| * envOf R₁ C₁ t ≤ Λ) ∧
    (∀ s : Finset (Fin n'), s.Nonempty →
      Integrable (fun t => |blockProd g s t| * envOf R₂ C₂ t) ∧
      ∫ t, |blockProd g s t| * envOf R₂ C₂ t ≤ Λ)

/-! ## Assembly -/

/-- **Two-level thermal data for one pair of corners of the array, from the cited JN theorem.** -/
theorem thermalTwoLevel_of_JN (hJN : JohanssonNordenstamGUEMinors) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {r r' : ℕ} (hr : 1 ≤ r) (hrr : r + 2 ≤ r')
    {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ} (hlam : Measurable lam)
    (hlam' : Measurable lam') (hpair : CornerPairLaw P (by omega) lam lam') {n n' : ℕ}
    (f : Fin n → ℝ → ℝ) (g : Fin n' → ℝ → ℝ) (hfm : ∀ a, Measurable (f a))
    (hgm : ∀ a, Measurable (g a)) (hf0 : ∀ a t, 0 ≤ f a t) (hg0 : ∀ a t, 0 ≤ g a t)
    {b c θ Λ : ℝ} (henv : MinorEnvelope r r' f g b c θ Λ) :
    ThermalTwoLevel P (fun ω => ∏ a, ∑ i, f a (lam ω i)) (fun ω => ∏ a, ∑ j, g a (lam' ω j))
      n n' b c θ Λ := by
  obtain ⟨evc, evf, hevc, hevf, hc, hf, hlaw⟩ := hpair
  obtain ⟨R₁, C₁, R₂, C₂, hR₁, hC₁, hR₂, hC₂, hR₁m, hC₁m, hR₂m, hC₂m, hθ, hb0, hbθ, hc0, hcθ,
    e11, e12, e21, e22, hI₁, hI₂⟩ := henv
  have hθ0 : 0 ≤ θ := by linarith
  -- summability of the lower block (part of the cited theorem)
  obtain ⟨hsum, -⟩ := hJN r r' hr hrr 0 0 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    measurable_const measurable_const ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ evc evf hevc
    hevf hc hf
  -- gauges and effective envelopes
  set h₁ := gaugeOf R₁ C₁ with hh₁
  set h₂ := gaugeOf R₂ C₂ with hh₂
  have hh₁0 : ∀ s, h₁ s ≠ 0 := fun s => (gaugeOf_pos hR₁ hC₁ s).ne'
  have hh₂0 : ∀ s, h₂ s ≠ 0 := fun s => (gaugeOf_pos hR₂ hC₂ s).ne'
  have hh₁m : Measurable h₁ := measurable_gaugeOf hR₁m hC₁m
  have hh₂m : Measurable h₂ := measurable_gaugeOf hR₂m hC₂m
  set m₁ := envOf R₁ C₁ with hm₁
  set m₂ := envOf R₂ C₂ with hm₂
  -- gauged kernels and their symmetric envelope bounds
  have g11 := abs_gaugeK_le hR₁ hC₁ hR₁ hC₁ e11
  have g12 := abs_gaugeK_le hR₁ hC₁ hR₂ hC₂ e12
  have g21 := abs_gaugeK_le hR₂ hC₂ hR₁ hC₁ e21
  have g22 := abs_gaugeK_le hR₂ hC₂ hR₂ hC₂ e22
  have hK₁₁ := measurable_gaugeK (measurable_gueKernel r) hh₁m hh₁m
  have hK₁₂ := measurable_gaugeK (measurable_minorKernelUpper r r') hh₁m hh₂m
  have hK₂₁ := measurable_gaugeK (measurable_minorKernelLower r r' hsum) hh₂m hh₁m
  have hK₂₂ := measurable_gaugeK (measurable_gueKernel r') hh₂m hh₂m
  -- the identity: JN → gauge → truncation → array
  have hbdd := (twoLevelCorrelation_bdd_of_JN hJN hr hrr evc evf hevc hevf hc hf).gauge h₁ h₂
    hh₁0 hh₂0
  have hthermal := twoLevelCorrelation_of_bounded (m₁ := m₁) (m₂ := m₂)
    (fun i => (measurable_pi_apply i).comp hevc) (fun j => (measurable_pi_apply j).comp hevf)
    hK₁₁ hK₁₂ hK₂₁ hK₂₂ (fun t => envOf_nonneg _ _ t) (fun t => envOf_nonneg _ _ t) hθ0
    (fun s t => (g11 s t).trans (mul_le_mul_of_nonneg_right hθ (by positivity)))
    (fun s t => (g12 s t).trans (mul_le_mul_of_nonneg_right hbθ (by positivity)))
    (fun t s => (g21 t s).trans (mul_le_mul_of_nonneg_right hcθ (by positivity)))
    (fun s t => (g22 s t).trans (mul_le_mul_of_nonneg_right hθ (by positivity))) hbdd
  have h12 := hthermal.transfer hlam hlam' hevc hevf hlaw (fun _ hh => hh.1) (fun _ hh => hh.1)
  have h1 := oneLevel₁_of_twoLevel h12
  have h2 := oneLevel₂_of_twoLevel h12
  -- block products
  have hbp0 : ∀ s t, 0 ≤ blockProd f s t := fun s t => prod_nonneg fun a _ => hf0 a t
  have hbq0 : ∀ s t, 0 ≤ blockProd g s t := fun s t => prod_nonneg fun a _ => hg0 a t
  have hfA : ∀ s, s.Nonempty → EnvAdm m₁ (blockProd f s) := fun s hs =>
    ⟨Finset.measurable_prod _ fun a _ => hfm a, hbp0 s,
      (hI₁ s hs).1.congr (ae_of_all _ fun t => by simp only [abs_of_nonneg (hbp0 s t)])⟩
  have hgA : ∀ s, s.Nonempty → EnvAdm m₂ (blockProd g s) := fun s hs =>
    ⟨Finset.measurable_prod _ fun a _ => hgm a, hbq0 s,
      (hI₂ s hs).1.congr (ae_of_all _ fun t => by simp only [abs_of_nonneg (hbq0 s t)])⟩
  refine ⟨r, r', lam, lam', gaugeK h₁ h₁ (Hermite.gueKernel r), gaugeK h₁ h₂ (minorKernelUpper r r'),
    gaugeK h₂ h₁ (minorKernelLower r r'), gaugeK h₂ h₂ (Hermite.gueKernel r'), EnvAdm m₁,
    EnvAdm m₂, f, g, m₁, m₂, h12, h1, h2, hfA, hgA, hfm, hgm, fun t => envOf_nonneg _ _ t,
    fun t => envOf_nonneg _ _ t, hK₁₁, hK₁₂, hK₂₁, hK₂₂, hb0, hbθ, hc0, hcθ,
    fun s t => (g11 s t).trans_eq (one_mul _), fun s t => (g22 s t).trans_eq (one_mul _),
    g12, g21, fun s hs => (hI₁ s hs).1, fun s hs => (hI₂ s hs).1, fun s hs => (hI₁ s hs).2,
    fun s hs => (hI₂ s hs).2,
    rfl, rfl⟩

/-- The paper's thermal weight at rank `L` and temperature `β`. -/
noncomputable def thermalWeight (L : ℕ) (β : ℝ) (X : ℝ) : ℝ :=
  EdgeBounds.edgeWeight L (EdgeBounds.paperTau β L) X

/-- **`hfar` of `Main.cov_gueThermalProduct` from the cited Johansson–Nordenstam theorem.** For
`F_{B,L}(ω) = ∏_a Z_L(β_a)` built from the eigenvalue maps `ev L` of the corners of one array
(`CornerPairLaw` for every pair in the far regime), the large-separation covariance bound
`|Cov(F_{B,L}, F_{B,L'})| ≲ u^p L^{4/3}/k²` (`k = L - L' ≥ L^{2/3}`) follows from
`MinorEnvelope` with thermal integrals `1 ≤ Λ_L ≲ u_L^p` and off-diagonal factors
`b, c ≲ u^q L^{2/3}/k`. -/
theorem hfar_of_JN (hJN : JohanssonNordenstamGUEMinors) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) {n : ℕ} (β : Fin n → ℝ)
    (hL2 : ∀ L, MemLp (fun ω => ∏ a, EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L)
      (ev L ω)) 2 P)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {θ : ℝ} (hθ : 1 ≤ θ) (b c : ℕ → ℕ → ℝ) (Λ : ℕ → ℝ) {A : ℝ} {p : ℕ}
    (hΛ : ∀ L : ℕ, 1 ≤ L → 1 ≤ Λ L ∧ Λ L ≤ A * (2 + Real.logb 2 L) ^ p)
    (henv : ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      MinorEnvelope L' L (fun a => thermalWeight L' (β a)) (fun a => thermalWeight L (β a))
        (b L L') (c L L') θ (Λ L))
    (hbc : ∃ B : ℝ, ∃ q : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      0 ≤ b L L' ∧ 0 ≤ c L L' ∧
      b L L' ≤ B * (2 + Real.logb 2 L) ^ q * ((L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ)) ∧
      c L L' ≤ B * (2 + Real.logb 2 L) ^ q * ((L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ))) :
    ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => ∏ a, EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) (ev L ω),
          fun ω => ∏ a, EdgeBounds.edgeTrace L' (EdgeBounds.paperTau (β a) L') (ev L' ω); P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) := by
  set F : Ω → ℕ → ℝ := fun ω L =>
    ∏ a, EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) (ev L ω) with hF
  have hdata : ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      ThermalTwoLevel P (fun ω => F ω L') (fun ω => F ω L) n n (b L L') (c L L') θ (Λ L) := by
    intro L L' h1 h2 h3 h4
    have hk4 : 4 ≤ L - L' := four_le_of_edge (r := L') (k := L - L') h1 (by omega)
      (by rw [show L' + (L - L') = L by omega]; exact h4)
    have hrr : L' + 2 ≤ L := by omega
    have := thermalTwoLevel_of_JN hJN h1 hrr (hev L') (hev L) (hpair L L' h2)
      (fun a => thermalWeight L' (β a)) (fun a => thermalWeight L (β a))
      (fun a => (EdgeBounds.continuous_edgeWeight _ _).measurable)
      (fun a => (EdgeBounds.continuous_edgeWeight _ _).measurable)
      (fun a t => (EdgeBounds.edgeWeight_pos _ _ _).le)
      (fun a t => (EdgeBounds.edgeWeight_pos _ _ _).le) (henv L L' h1 h2 h3 h4)
    exact this
  exact far_of_block_bounds F b c (hconn_of_thermalTwoLevel F hL2 hθ b c Λ hΛ hdata) hbc

end MellinAveraging.Minors

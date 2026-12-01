import Mathlib
import MellinAveraging.SAO.PathExpansion
import MellinAveraging.SAO.EdgeMoments

/-!
# Edge universality input and the thermal-moment glue

§4.1 (`sec:Tridiag`): the paper's matrix `G_L` (`eq:Jinfty`, off-diagonal `√i`, i.i.d. centred
Gaussian diagonal of variance `2`) has edge `L^{1/6}(2√L - G_L) → -∂² + x + √2 B'`, the stochastic
Airy operator (SAO) at `β = 2`, and its thermal traces converge to those of the SAO. The paper
cites the literature for the operator limit; here the literature inputs are stated as named
hypotheses (`RRVCoupling`, `GSThermalCoupling`, uniform-integrability bounds), and the paper's
own glue — from eigenvalue/trace convergence plus uniform bounds to convergence of the thermal
moments `E ∏_a Tr e^{-t_a L^{1/6}(2√L - G_L)}` — is proved.

## Which literature result applies (checked against the papers)
* Krishnapur–Rider–Virág (CPAM 2016), Theorem 1: Jacobi matrices of Dyson β-ensembles with
  uniformly convex polynomial potential (dependent entries). **Does not apply** to the paper's
  matrix, which is not a β-ensemble Jacobi matrix.
* Ramírez–Rider–Virág (JAMS 2011), Theorem 5.1 (= KRV Theorem 9(i)): general tridiagonal
  criterion (tightness/convergence of integrated potentials, growth/oscillation bounds).
  Applies (verification in the docstring of `RRVCoupling`); conclusion: convergence of each
  lowest eigenvalue/eigenvector (in law, equivalently a.s. under a coupling) — **no** statement
  about expectations, traces or Laplace transforms.
* Gorin–Shkolnikov (Ann. Probab. 2018), Theorem 2.8 / Corollary 2.10: independent `a(m)` and
  `b(m) = √m + ξ(m)` under their Assumption 2.1, which the paper's matrix satisfies exactly
  (`ξ ≡ 0`, `a ~ N(0,2)`, `s_a²/4 + s_ξ² = 1/2 = 1/β`). Conclusion: joint convergence **in
  distribution** of the thermal traces `∑_i e^{Tλ_i/2}`, and convergence in distribution and of
  moments of traces of large symmetrized powers. Convergence of the *expectations* of the
  thermal traces still needs uniform integrability (stated as a hypothesis below).

## Contents
* `thermalSum`, `thermalProd`, `thermalProdInf` and their elementary properties.
* `tendsto_thermal_of_coupling` — a.s. convergence of each edge eigenvalue + uniform
  integrability + uniform tail bound in the eigenvalue index ⇒ convergence of
  `E ∏_a ∑_k e^{-t_a ξ_k}` (truncation in index and in value, dominated convergence).
* `isHermitian_tridiag`, `edgeEigen` — ordered edge eigenvalues `L^{1/6}(2√L - λ_k)` of the
  paper's matrix (Mathlib's `eigenvalues₀`).
* `RRVCoupling` (cited), `tendsto_paper_thermal`, `tendsto_paper_thermal_onePoint` (with the
  cited identification `E Tr e^{-tH_SAO} = e^{t³/12}/(2√π t^{3/2})`), `integral_coupling_eq_model`.
* `tendsto_integral_of_ae_of_ui` (Vitali-type lemma), `GSThermalCoupling` (cited),
  `tendsto_paper_thermal_GS` — the Gorin–Shkolnikov route: joint convergence of the thermal
  traces + uniform integrability ⇒ convergence of the thermal moments.
-/

open MeasureTheory Filter Finset Real
open scoped Topology

namespace MellinAveraging.SAO

noncomputable section

/-! ### Thermal observables of an edge configuration -/

/-- Thermal sum `∑_{k<n} e^{-t ξ_k}` of the first `n` points of an edge configuration. -/
def thermalSum (t : ℝ) (ξ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, exp (-(t * ξ k))

/-- Multi-boundary thermal observable `∏_a ∑_{k<n} e^{-t_a ξ_k}`. -/
def thermalProd {m : ℕ} (t : Fin m → ℝ) (ξ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ a, thermalSum (t a) ξ n

/-- Its infinite-configuration version `∏_a ∑_k e^{-t_a Λ_k}` (traces of `e^{-t_a H}`). -/
def thermalProdInf {m : ℕ} (t : Fin m → ℝ) (Λ : ℕ → ℝ) : ℝ :=
  ∏ a, ∑' k, exp (-(t a * Λ k))

lemma thermalSum_nonneg (t : ℝ) (ξ : ℕ → ℝ) (n : ℕ) : 0 ≤ thermalSum t ξ n :=
  sum_nonneg fun _ _ => (exp_pos _).le

lemma thermalProd_nonneg {m : ℕ} (t : Fin m → ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    0 ≤ thermalProd t ξ n :=
  prod_nonneg fun _ _ => thermalSum_nonneg _ _ _

lemma thermalProd_mono {m : ℕ} (t : Fin m → ℝ) (ξ : ℕ → ℝ) {n n' : ℕ} (h : n ≤ n') :
    thermalProd t ξ n ≤ thermalProd t ξ n' :=
  prod_le_prod₀ (fun _ _ => thermalSum_nonneg _ _ _) fun _ _ =>
    sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => (exp_pos _).le

lemma thermalProd_le_inf {m : ℕ} (t : Fin m → ℝ) (Λ : ℕ → ℝ)
    (hs : ∀ a, Summable fun k => exp (-(t a * Λ k))) (n : ℕ) :
    thermalProd t Λ n ≤ thermalProdInf t Λ :=
  prod_le_prod₀ (fun _ _ => thermalSum_nonneg _ _ _) fun a _ =>
    (hs a).sum_le_tsum _ fun _ _ => (exp_pos _).le

lemma tendsto_thermalProd_inf {m : ℕ} (t : Fin m → ℝ) (Λ : ℕ → ℝ)
    (hs : ∀ a, Summable fun k => exp (-(t a * Λ k))) :
    Tendsto (fun n => thermalProd t Λ n) atTop (𝓝 (thermalProdInf t Λ)) :=
  tendsto_finsetProd _ fun a _ => (hs a).hasSum.tendsto_sum_nat

lemma continuous_thermalProd {m : ℕ} (t : Fin m → ℝ) (n : ℕ) :
    Continuous fun ξ : Fin n → ℝ => ∏ a, ∑ k : Fin n, exp (-(t a * ξ k)) := by
  fun_prop

/-- Finitely many points converging gives convergence of the truncated thermal product. -/
lemma tendsto_thermalProd_of_tendsto {m : ℕ} (t : Fin m → ℝ) {ξ : ℕ → ℕ → ℝ} {Λ : ℕ → ℝ}
    (n : ℕ) (h : ∀ k < n, Tendsto (fun L => ξ L k) atTop (𝓝 (Λ k))) :
    Tendsto (fun L => thermalProd t (ξ L) n) atTop (𝓝 (thermalProd t Λ n)) := by
  unfold thermalProd thermalSum
  refine tendsto_finsetProd _ fun a _ => tendsto_finsetSum _ fun k hk => ?_
  exact (Real.continuous_exp.tendsto _).comp
    (((h k (mem_range.mp hk)).const_mul (t a)).neg)

lemma max_sub_eq (x M : ℝ) : x - min x M = max (x - M) 0 := by
  rcases le_total x M with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]

/-! ### The glue: eigenvalue convergence + uniform bounds ⇒ thermal moments converge -/

/-- **Thermal moments from edge eigenvalue convergence.** On a probability space carrying, for
every `L`, the ordered edge eigenvalues `ξ^L_0 ≤ ξ^L_1 ≤ ⋯ ≤ ξ^L_{L-1}` (of
`L^{1/6}(2√L - G_L)`) and the limiting eigenvalues `Λ_0 ≤ Λ_1 ≤ ⋯` (of the stochastic Airy
operator), assume
* `hconv` (cited: Ramírez–Rider–Virág Thm 5.1 / Krishnapur–Rider–Virág Thm 9, coupling form):
  `ξ^L_k → Λ_k` almost surely, for every fixed `k`;
* `hsum`, `hint` (cited, limit side): `∑_k e^{-t_a Λ_k} < ∞` a.s. and the product of traces is
  integrable;
* `hUI` (cited uniform exponential-moment bound): the thermal products are uniformly integrable,
  `sup_L E (F_L - M)_+ → 0` as `M → ∞`;
* `htail` (cited edge-window tail bound plus the bulk): `sup_L E (F_L - F_L^{(K)}) → 0` as
  `K → ∞`, where `F_L^{(K)}` keeps only the lowest `K` eigenvalues.
Then `E ∏_a ∑_k e^{-t_a ξ^L_k} → E ∏_a ∑_k e^{-t_a Λ_k}`. -/
theorem tendsto_thermal_of_coupling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (t : Fin m → ℝ) (ξ : ℕ → ℕ → Ω → ℝ) (Λ : ℕ → Ω → ℝ)
    (hξm : ∀ L k, Measurable (ξ L k)) (hΛm : ∀ k, Measurable (Λ k))
    (hconv : ∀ k, ∀ᵐ ω ∂P, Tendsto (fun L => ξ L k ω) atTop (𝓝 (Λ k ω)))
    (hsum : ∀ᵐ ω ∂P, ∀ a, Summable fun k => exp (-(t a * Λ k ω)))
    (hint : Integrable (fun ω => thermalProdInf t (Λ · ω)) P)
    (hintL : ∀ L, Integrable (fun ω => thermalProd t (ξ L · ω) L) P)
    (hUI : ∀ ε > 0, ∃ M, ∀ L, ∫ ω, max (thermalProd t (ξ L · ω) L - M) 0 ∂P ≤ ε)
    (htail : ∀ ε > 0, ∃ K, ∀ L,
      ∫ ω, (thermalProd t (ξ L · ω) L - thermalProd t (ξ L · ω) (min K L)) ∂P ≤ ε) :
    Tendsto (fun L => ∫ ω, thermalProd t (ξ L · ω) L ∂P) atTop
      (𝓝 (∫ ω, thermalProdInf t (Λ · ω) ∂P)) := by
  -- measurability
  have hmeasξ : ∀ L n, Measurable fun ω => thermalProd t (ξ L · ω) n := by
    intro L n
    unfold thermalProd thermalSum
    exact Finset.measurable_prod _ fun a _ => Finset.measurable_sum _ fun k _ =>
      Real.measurable_exp.comp (((hξm L k).const_mul (t a)).neg)
  have hmeasΛ : ∀ n, Measurable fun ω => thermalProd t (Λ · ω) n := by
    intro n
    unfold thermalProd thermalSum
    exact Finset.measurable_prod _ fun a _ => Finset.measurable_sum _ fun k _ =>
      Real.measurable_exp.comp (((hΛm k).const_mul (t a)).neg)
  -- integrability of the truncations
  have hintG : ∀ K L, Integrable (fun ω => thermalProd t (ξ L · ω) (min K L)) P := by
    intro K L
    refine (hintL L).mono' (hmeasξ L _).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (thermalProd_nonneg _ _ _)]
    exact thermalProd_mono _ _ (min_le_right _ _)
  have hintH : ∀ K, Integrable (fun ω => thermalProd t (Λ · ω) K) P := by
    intro K
    refine hint.mono' (hmeasΛ K).aestronglyMeasurable ?_
    filter_upwards [hsum] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (thermalProd_nonneg _ _ _)]
    exact thermalProd_le_inf _ _ hω K
  -- (a) the limit side: truncation in the index
  have hH : Tendsto (fun K => ∫ ω, thermalProd t (Λ · ω) K ∂P) atTop
      (𝓝 (∫ ω, thermalProdInf t (Λ · ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => thermalProdInf t (Λ · ω))
      (fun K => (hmeasΛ K).aestronglyMeasurable) hint (fun K => ?_) ?_
    · filter_upwards [hsum] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (thermalProd_nonneg _ _ _)]
      exact thermalProd_le_inf _ _ hω K
    · filter_upwards [hsum] with ω hω
      exact tendsto_thermalProd_inf _ _ hω
  -- (e) the limit side: truncation in the value
  have hcut : Tendsto (fun M : ℕ => ∫ ω, max (thermalProdInf t (Λ · ω) - M) 0 ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F := fun (M : ℕ) ω =>
        max (thermalProdInf t (Λ · ω) - M) 0) (f := fun _ => (0 : ℝ))
      (fun ω => thermalProdInf t (Λ · ω))
      (fun M => (hint.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
        aestronglyMeasurable_const) hint ?_ ?_
    · simpa using this
    · intro M
      filter_upwards [hsum] with ω hω
      have h0 : 0 ≤ thermalProdInf t (Λ · ω) :=
        prod_nonneg fun _ _ => tsum_nonneg fun _ => (exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]) h0
    · refine ae_of_all _ fun ω => ?_
      have hev : ∀ᶠ M : ℕ in atTop, max (thermalProdInf t (Λ · ω) - M) 0 = 0 := by
        filter_upwards [eventually_ge_atTop ⌈thermalProdInf t (Λ · ω)⌉₊] with M hM
        have := Nat.le_ceil (thermalProdInf t (Λ · ω))
        have : (⌈thermalProdInf t (Λ · ω)⌉₊ : ℝ) ≤ M := by exact_mod_cast hM
        exact max_eq_right (by linarith)
      exact tendsto_const_nhds.congr' (hev.mono fun M h => h.symm)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε5 : 0 < ε / 5 := by positivity
  -- choose K
  obtain ⟨K₁, hK₁⟩ := htail (ε / 5) hε5
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hH) (ε / 5) hε5
  set K := max K₁ K₂ with hKdef
  -- choose M
  obtain ⟨M₁, hM₁⟩ := hUI (ε / 5) hε5
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp hcut) (ε / 5) hε5
  set M : ℝ := max (max M₁ (M₂ : ℝ)) 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  -- (c) for fixed `K, M`, dominated convergence in `L`
  have hc : Tendsto (fun L => ∫ ω, min (thermalProd t (ξ L · ω) (min K L)) M ∂P) atTop
      (𝓝 (∫ ω, min (thermalProd t (Λ · ω) K) M ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun L => ((hmeasξ L _).min measurable_const).aestronglyMeasurable)
      (integrable_const M) (fun L => ae_of_all _ fun ω => ?_) ?_
    · have h0 := thermalProd_nonneg t (ξ L · ω) (min K L)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min h0 hM0)]
      exact min_le_right _ _
    · have hall : ∀ᵐ ω ∂P, ∀ k, Tendsto (fun L => ξ L k ω) atTop (𝓝 (Λ k ω)) :=
        ae_all_iff.mpr hconv
      filter_upwards [hall] with ω hω
      have h1 := tendsto_thermalProd_of_tendsto t (ξ := fun L k => ξ L k ω) (Λ := (Λ · ω)) K
        (fun k _ => hω k)
      have h2 : Tendsto (fun L => thermalProd t (ξ L · ω) (min K L)) atTop
          (𝓝 (thermalProd t (Λ · ω) K)) := by
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop K] with L hL
        rw [min_eq_left hL]
      exact (continuous_min.tendsto _).comp (h2.prodMk_nhds tendsto_const_nhds)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) (ε / 5) hε5
  refine ⟨N, fun L hL => ?_⟩
  -- the five pieces
  set F := fun ω => thermalProd t (ξ L · ω) L with hF
  set G := fun ω => thermalProd t (ξ L · ω) (min K L) with hG
  set H := fun ω => thermalProd t (Λ · ω) K with hH'
  set Fi := fun ω => thermalProdInf t (Λ · ω) with hFi
  have iminG : Integrable (fun ω => min (G ω) M) P :=
    (hintG K L).mono' ((hmeasξ L _).min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        have h0 := thermalProd_nonneg t (ξ L · ω) (min K L)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min h0 hM0)]
        exact min_le_left _ _)
  have iminH : Integrable (fun ω => min (H ω) M) P :=
    (hintH K).mono' ((hmeasΛ K).min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        have h0 := thermalProd_nonneg t (Λ · ω) K
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min h0 hM0)]
        exact min_le_left _ _)
  -- piece 1: index truncation at finite `L`
  have hGF : ∀ ω, G ω ≤ F ω := fun ω => thermalProd_mono t (ξ L · ω) (min_le_right K L)
  have p1 : ∫ ω, F ω ∂P - ∫ ω, G ω ∂P ≤ ε / 5 := by
    rw [← integral_sub (hintL L) (hintG K L)]
    have i1 : Integrable (fun ω => F ω - thermalProd t (ξ L · ω) (min K₁ L)) P :=
      (hintL L).sub (hintG K₁ L)
    refine le_trans (integral_mono ((hintL L).sub (hintG K L)) i1 fun ω => ?_) (hK₁ L)
    have : thermalProd t (ξ L · ω) (min K₁ L) ≤ G ω :=
      thermalProd_mono t (ξ L · ω) (min_le_min_right L (le_max_left K₁ K₂))
    dsimp only [Pi.sub_apply]
    linarith
  have p1' : 0 ≤ ∫ ω, F ω ∂P - ∫ ω, G ω ∂P := by
    rw [← integral_sub (hintL L) (hintG K L)]
    exact integral_nonneg fun ω => by
      dsimp only [Pi.zero_apply]
      linarith [hGF ω]
  -- piece 2: value truncation at finite `L`
  have p2 : ∫ ω, G ω ∂P - ∫ ω, min (G ω) M ∂P ≤ ε / 5 := by
    rw [← integral_sub (hintG K L) iminG]
    have hmaxF : Integrable (fun ω => max (F ω - M) 0) P :=
      ((hintL L).sub (integrable_const M)).sup (integrable_const 0)
    have hmaxF₁ : Integrable (fun ω => max (F ω - M₁) 0) P :=
      ((hintL L).sub (integrable_const M₁)).sup (integrable_const 0)
    have hM₁M : M₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have i2 : Integrable (fun ω => G ω - min (G ω) M) P := (hintG K L).sub iminG
    calc ∫ ω, (G ω - min (G ω) M) ∂P ≤ ∫ ω, max (F ω - M) 0 ∂P :=
          integral_mono i2 hmaxF fun ω => by
            dsimp only
            rw [max_sub_eq]
            exact max_le_max (by linarith [hGF ω]) le_rfl
      _ ≤ ∫ ω, max (F ω - M₁) 0 ∂P :=
          integral_mono hmaxF hmaxF₁ fun ω => by
            dsimp only
            exact max_le_max (by linarith) le_rfl
      _ ≤ ε / 5 := hM₁ L
  have p2' : 0 ≤ ∫ ω, G ω ∂P - ∫ ω, min (G ω) M ∂P := by
    rw [← integral_sub (hintG K L) iminG]
    exact integral_nonneg fun ω => by
      dsimp only [Pi.zero_apply]
      linarith [min_le_left (G ω) M]
  -- piece 3: dominated convergence
  have p3 := hN L hL
  -- piece 4: value truncation on the limit side
  have p4 : ∫ ω, H ω ∂P - ∫ ω, min (H ω) M ∂P ≤ ε / 5 := by
    rw [← integral_sub (hintH K) iminH]
    have hmaxFi : Integrable (fun ω => max (Fi ω - (M₂ : ℝ)) 0) P :=
      (hint.sub (integrable_const _)).sup (integrable_const 0)
    have i4 : Integrable (fun ω => H ω - min (H ω) M) P := (hintH K).sub iminH
    have hle : ∫ ω, (H ω - min (H ω) M) ∂P ≤ ∫ ω, max (Fi ω - (M₂ : ℝ)) 0 ∂P := by
      refine integral_mono_ae i4 hmaxFi ?_
      filter_upwards [hsum] with ω hω
      have h1 : H ω ≤ Fi ω := thermalProd_le_inf t (Λ · ω) hω K
      have : (M₂ : ℝ) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      rw [max_sub_eq]
      exact max_le_max (by linarith) le_rfl
    have := hM₂ M₂ le_rfl
    rw [Real.dist_eq, sub_zero] at this
    exact hle.trans ((le_abs_self _).trans this.le)
  have p4' : 0 ≤ ∫ ω, H ω ∂P - ∫ ω, min (H ω) M ∂P := by
    rw [← integral_sub (hintH K) iminH]
    exact integral_nonneg fun ω => by
      dsimp only [Pi.zero_apply]
      linarith [min_le_left (H ω) M]
  -- piece 5: index truncation on the limit side
  have p5 := hK₂ K (le_max_right _ _)
  rw [Real.dist_eq] at p3 p5 ⊢
  have a3 := abs_lt.mp p3
  have a5 := abs_lt.mp p5
  rw [abs_lt]
  constructor <;> linarith


/-! ### The paper's matrix: edge eigenvalues and the cited universality input -/

lemma isHermitian_tridiag {L : ℕ} (a : Fin L → ℝ) (b : ℕ → ℝ) : (tridiag a b).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, tridiag_transpose]

/-- Ordered edge eigenvalues of the paper's matrix `G_L = tridiag a paperHop` (`eq:Jinfty`):
`ξ_k = L^{1/6}(2√L - λ_k)` with `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{L-1}` its eigenvalues, so
`ξ_0 ≤ ξ_1 ≤ ⋯`; set to `0` for `k ≥ L` (never used). -/
def edgeEigen (L : ℕ) (a : Fin L → ℝ) (k : ℕ) : ℝ :=
  if h : k < L then
    (L : ℝ) ^ ((1 : ℝ) / 6) *
      (2 * √(L : ℝ) - (isHermitian_tridiag a paperHop).eigenvalues₀
        ⟨k, by rw [Fintype.card_fin]; exact h⟩)
  else 0

/-- **Cited input (A′): edge universality for the paper's matrix, coupling form.**
The paper's matrices (`b_m = √(m+1)`, i.i.d. `N(0, 2)` diagonal) are realized as `A L` on one
probability space, and for every fixed `k` the `k`-th edge eigenvalue converges almost surely
to the `k`-th eigenvalue `Λ_k` of the stochastic Airy operator `-∂² + x + √2 B'` (β = 2).

Source: Ramírez–Rider–Virág, *Beta ensembles, stochastic Airy spectrum, and a diffusion*
(JAMS 2011), Theorem 5.1 — restated as Theorem 9(i) in Krishnapur–Rider–Virág, *Universality
of the stochastic Airy operator* (CPAM 2016) — whose conclusion is exactly this coupling
statement (equivalently, joint convergence in law of the lowest eigenvalues, and of the
eigenvectors). Krishnapur–Rider–Virág's own Theorem 1 does NOT apply: it concerns the Jacobi
matrices of Dyson β-ensembles with uniformly convex polynomial potential, whose entries are
dependent; the paper's matrix is not of that form. The general criterion applies with
`m_L = L^{1/3}`, `H_L = L^{1/6}(2√L - G_L)` read from the corner `i = L`:
`y_{L,1}(x) = -L^{-1/6} ∑_{k ≤ x L^{1/3}} a_{L+1-k} ⇒ √2 B(x)` and
`2 y_{L,2}(x) = 2 L^{-1/6} ∑_{k ≤ x L^{1/3}} (√L - √(L+1-k)) → x²/2`, so `y = x²/2 + √2 B`;
the growth/oscillation Assumption 2 holds with `η(x) = x/2` from
`η_{L,2}(x) = L^{1/6}(√L - √(L - x L^{1/3})) ∈ [x/2, x]` and the usual Brownian oscillation
bound for the Gaussian partial sums (the same verification as for the Dumitriu–Edelman
model in RRV §6). This verification is not written out in the literature for this exact
model. The conclusion is convergence of eigenvalues/eigenvectors only — NOT of expectations,
traces or Laplace transforms; those need the separate uniform bounds below. -/
def RRVCoupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ∀ L : ℕ, Ω → (Fin L → ℝ)) (Λ : ℕ → Ω → ℝ) : Prop :=
  (∀ L, Measurable (A L)) ∧
  (∀ L, P.map (A L) = Measure.pi fun _ : Fin L => ProbabilityTheory.gaussianReal 0 2) ∧
  ∀ k, ∀ᵐ ω ∂P, Tendsto (fun L => edgeEigen L (A L ω) k) atTop (𝓝 (Λ k ω))

/-- **Thermal moments of the paper's matrix converge to those of the stochastic Airy operator**,
given the cited coupling (A′) and cited uniform bounds: uniform integrability of the thermal
products and a uniform tail bound in the eigenvalue index (edge window plus bulk). -/
theorem tendsto_paper_thermal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ∀ L : ℕ, Ω → (Fin L → ℝ)} {Λ : ℕ → Ω → ℝ}
    (hRRV : RRVCoupling P A Λ) {m : ℕ} (t : Fin m → ℝ)
    (hξm : ∀ L k, Measurable fun ω => edgeEigen L (A L ω) k) (hΛm : ∀ k, Measurable (Λ k))
    (hsum : ∀ᵐ ω ∂P, ∀ a, Summable fun k => exp (-(t a * Λ k ω)))
    (hint : Integrable (fun ω => thermalProdInf t (Λ · ω)) P)
    (hintL : ∀ L, Integrable (fun ω => thermalProd t (edgeEigen L (A L ω)) L) P)
    (hUI : ∀ ε > 0, ∃ M, ∀ L, ∫ ω, max (thermalProd t (edgeEigen L (A L ω)) L - M) 0 ∂P ≤ ε)
    (htail : ∀ ε > 0, ∃ K, ∀ L, ∫ ω, (thermalProd t (edgeEigen L (A L ω)) L -
      thermalProd t (edgeEigen L (A L ω)) (min K L)) ∂P ≤ ε) :
    Tendsto (fun L => ∫ ω, thermalProd t (edgeEigen L (A L ω)) L ∂P) atTop
      (𝓝 (∫ ω, thermalProdInf t (Λ · ω) ∂P)) :=
  tendsto_thermal_of_coupling t (fun L k ω => edgeEigen L (A L ω) k) Λ hξm hΛm hRRV.2.2 hsum
    hint hintL hUI htail

/-- **One-point case, identified with the Airy formula**: if moreover the stochastic Airy
operator's one-point thermal trace equals the Airy one-point Laplace transform (cited: for
β = 2 the SAO spectrum is minus the Airy₂ point process), then
`E Tr e^{-t L^{1/6}(2√L - G_L)} → e^{t³/12}/(2√π t^{3/2})`. -/
theorem tendsto_paper_thermal_onePoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ∀ L : ℕ, Ω → (Fin L → ℝ)} {Λ : ℕ → Ω → ℝ}
    (hRRV : RRVCoupling P A Λ) {t : ℝ}
    (hξm : ∀ L k, Measurable fun ω => edgeEigen L (A L ω) k) (hΛm : ∀ k, Measurable (Λ k))
    (hsum : ∀ᵐ ω ∂P, Summable fun k => exp (-(t * Λ k ω)))
    (hint : Integrable (fun ω => ∑' k, exp (-(t * Λ k ω))) P)
    (hintL : ∀ L, Integrable (fun ω => thermalSum t (edgeEigen L (A L ω)) L) P)
    (hUI : ∀ ε > 0, ∃ M, ∀ L, ∫ ω, max (thermalSum t (edgeEigen L (A L ω)) L - M) 0 ∂P ≤ ε)
    (htail : ∀ ε > 0, ∃ K, ∀ L, ∫ ω, (thermalSum t (edgeEigen L (A L ω)) L -
      thermalSum t (edgeEigen L (A L ω)) (min K L)) ∂P ≤ ε)
    (hAiry : ∫ ω, ∑' k, exp (-(t * Λ k ω)) ∂P = airyOnePoint t) :
    Tendsto (fun L => ∫ ω, thermalSum t (edgeEigen L (A L ω)) L ∂P) atTop
      (𝓝 (airyOnePoint t)) := by
  have h := tendsto_paper_thermal hRRV (m := 1) (fun _ => t) hξm hΛm
    (by filter_upwards [hsum] with ω hω; exact fun _ => hω)
    (by simpa [thermalProdInf] using hint)
    (fun L => by simpa [thermalProd] using hintL L)
    (fun ε hε => by simpa [thermalProd] using hUI ε hε)
    (fun ε hε => by simpa [thermalProd] using htail ε hε)
  rw [← hAiry]
  simpa [thermalProd, thermalProdInf] using h

/-- **The thermal moment on the coupling space is the paper's thermal moment**: since `A L` has
the paper's law, `E_P[f(A L)] = ∫ f d(∏ N(0,2))` for any (a.e.-strongly) measurable observable. -/
theorem integral_coupling_eq_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ∀ L : ℕ, Ω → (Fin L → ℝ)} {Λ : ℕ → Ω → ℝ} (hRRV : RRVCoupling P A Λ) (L : ℕ)
    (f : (Fin L → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : Fin L => ProbabilityTheory.gaussianReal 0 2)) :
    ∫ ω, f (A L ω) ∂P =
      ∫ a, f a ∂(Measure.pi fun _ : Fin L => ProbabilityTheory.gaussianReal 0 2) := by
  rw [← hRRV.2.1 L] at hf ⊢
  exact (integral_map (hRRV.1 L).aemeasurable hf).symm


/-! ### The Gorin–Shkolnikov form: convergence of the thermal traces themselves -/

/-- **Vitali-type lemma**: nonnegative `X_L → X` a.s., uniformly integrable in the form
`sup_L E (X_L - M)_+ → 0`, with `X` integrable, implies `E X_L → E X`. -/
theorem tendsto_integral_of_ae_of_ui {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hXm : ∀ L, AEStronglyMeasurable (X L) P) (hX0 : ∀ L ω, 0 ≤ X L ω)
    (hY : Integrable Y P) (hXi : ∀ L, Integrable (X L) P)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun L => X L ω) atTop (𝓝 (Y ω)))
    (hUI : ∀ ε > 0, ∃ M, ∀ L, ∫ ω, max (X L ω - M) 0 ∂P ≤ ε) :
    Tendsto (fun L => ∫ ω, X L ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) := by
  have hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω := by
    filter_upwards [hconv] with ω hω
    exact ge_of_tendsto' hω fun L => hX0 L ω
  have hcut : Tendsto (fun M : ℕ => ∫ ω, max (Y ω - M) 0 ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F := fun (M : ℕ) ω => max (Y ω - M) 0)
      (f := fun _ => (0 : ℝ)) Y
      (fun M => (hY.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
        aestronglyMeasurable_const) hY ?_ ?_
    · simpa using this
    · intro M
      filter_upwards [hY0] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]) hω
    · refine ae_of_all _ fun ω => ?_
      have hev : ∀ᶠ M : ℕ in atTop, max (Y ω - M) 0 = 0 := by
        filter_upwards [eventually_ge_atTop ⌈Y ω⌉₊] with M hM
        have := Nat.le_ceil (Y ω)
        have : (⌈Y ω⌉₊ : ℝ) ≤ M := by exact_mod_cast hM
        exact max_eq_right (by linarith)
      exact tendsto_const_nhds.congr' (hev.mono fun M h => h.symm)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨M₁, hM₁⟩ := hUI (ε / 3) hε3
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp hcut) (ε / 3) hε3
  set M : ℝ := max (max M₁ (M₂ : ℝ)) 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hc : Tendsto (fun L => ∫ ω, min (X L ω) M ∂P) atTop (𝓝 (∫ ω, min (Y ω) M ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun L => (hXm L).inf aestronglyMeasurable_const) (integrable_const M)
      (fun L => ae_of_all _ fun ω => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hX0 L ω) hM0)]
      exact min_le_right _ _
    · filter_upwards [hconv] with ω hω
      exact (continuous_min.tendsto _).comp (hω.prodMk_nhds tendsto_const_nhds)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) (ε / 3) hε3
  refine ⟨N, fun L hL => ?_⟩
  have iminX : Integrable (fun ω => min (X L ω) M) P :=
    (hXi L).mono' ((hXm L).inf aestronglyMeasurable_const)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hX0 L ω) hM0)]
        exact min_le_left _ _)
  have iminY : Integrable (fun ω => min (Y ω) M) P :=
    hY.mono' (hY.aestronglyMeasurable.inf aestronglyMeasurable_const)
      (by filter_upwards [hY0] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min hω hM0)]
          exact min_le_left _ _)
  have p1 : ∫ ω, X L ω ∂P - ∫ ω, min (X L ω) M ∂P ≤ ε / 3 := by
    rw [← integral_sub (hXi L) iminX]
    have hmax : Integrable (fun ω => max (X L ω - M) 0) P :=
      ((hXi L).sub (integrable_const M)).sup (integrable_const 0)
    have hmax₁ : Integrable (fun ω => max (X L ω - M₁) 0) P :=
      ((hXi L).sub (integrable_const M₁)).sup (integrable_const 0)
    have hM₁M : M₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have i1 : Integrable (fun ω => X L ω - min (X L ω) M) P := (hXi L).sub iminX
    calc ∫ ω, (X L ω - min (X L ω) M) ∂P ≤ ∫ ω, max (X L ω - M₁) 0 ∂P :=
          integral_mono i1 hmax₁ fun ω => by
            try dsimp only
            rw [max_sub_eq]
            exact max_le_max (by linarith) le_rfl
      _ ≤ ε / 3 := hM₁ L
  have p1' : 0 ≤ ∫ ω, X L ω ∂P - ∫ ω, min (X L ω) M ∂P := by
    rw [← integral_sub (hXi L) iminX]
    exact integral_nonneg fun ω => by
      dsimp only [Pi.zero_apply]
      linarith [min_le_left (X L ω) M]
  have p3 : ∫ ω, Y ω ∂P - ∫ ω, min (Y ω) M ∂P ≤ ε / 3 := by
    rw [← integral_sub hY iminY]
    have hmaxY : Integrable (fun ω => max (Y ω - (M₂ : ℝ)) 0) P :=
      (hY.sub (integrable_const _)).sup (integrable_const 0)
    have i3 : Integrable (fun ω => Y ω - min (Y ω) M) P := hY.sub iminY
    have hle : ∫ ω, (Y ω - min (Y ω) M) ∂P ≤ ∫ ω, max (Y ω - (M₂ : ℝ)) 0 ∂P := by
      refine integral_mono i3 hmaxY fun ω => ?_
      have : (M₂ : ℝ) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      try dsimp only
      rw [max_sub_eq]
      exact max_le_max (by linarith) le_rfl
    have := hM₂ M₂ le_rfl
    rw [Real.dist_eq, sub_zero] at this
    exact hle.trans ((le_abs_self _).trans this.le)
  have p3' : 0 ≤ ∫ ω, Y ω ∂P - ∫ ω, min (Y ω) M ∂P := by
    rw [← integral_sub hY iminY]
    exact integral_nonneg_of_ae (by
      filter_upwards with ω
      dsimp only [Pi.zero_apply]
      linarith [min_le_left (Y ω) M])
  have p2 := hN L hL
  rw [Real.dist_eq] at p2 ⊢
  have a2 := abs_lt.mp p2
  rw [abs_lt]
  constructor <;> linarith

/-- **Cited input (Gorin–Shkolnikov form).** Gorin–Shkolnikov, *Stochastic Airy semigroup
through tridiagonal matrices* (Ann. Probab. 2018), Theorem 2.8 and Corollary 2.10, cover
`M_N` with independent diagonal `a(m)` and off-diagonal `b(m) = √m + ξ(m)` under their
Assumption 2.1: (a) `|E a(m)|, |E ξ(m)| = o(m^{-1/3})`; (b) `E a(m)² → s_a²`, `E ξ(m)² → s_ξ²`
with `s_a²/4 + s_ξ² = 1/β`; (c) `E|a(m)|^ℓ, E|ξ(m)|^ℓ ≤ C^ℓ ℓ^{γℓ}` with `γ < 2/3`. The paper's
matrix satisfies this exactly with `ξ ≡ 0`, `a(m) ~ N(0, 2)` (`s_a² = 2`, so `β = 2`; Gaussian
moments give `γ = 1/2`). Their Corollary 2.10 gives, jointly for finitely many times, the
convergence IN DISTRIBUTION of `∑_i e^{T λ_i/2}` (`λ_i = N^{1/6}(λ_i(M_N) - 2√N)`) to
`Trace U(T) = ∑_i e^{T η_i/2}`; Theorem 2.8(b) gives convergence in distribution AND of moments
of the traces of the symmetrized powers `½((M_N/2√N)^{⌊TN^{2/3}⌋} + (M_N/2√N)^{⌊TN^{2/3}⌋-1})`,
not of the exponential traces. Stated here in coupling (Skorokhod) form with `t = T/2`. -/
def GSThermalCoupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ∀ L : ℕ, Ω → (Fin L → ℝ)) {m : ℕ} (t : Fin m → ℝ) (Tr : Fin m → Ω → ℝ) : Prop :=
  (∀ L, Measurable (A L)) ∧
  (∀ L, P.map (A L) = Measure.pi fun _ : Fin L => ProbabilityTheory.gaussianReal 0 2) ∧
  ∀ a, ∀ᵐ ω ∂P, Tendsto (fun L => thermalSum (t a) (edgeEigen L (A L ω)) L) atTop
    (𝓝 (Tr a ω))

/-- **Thermal moments of the paper's matrix (Gorin–Shkolnikov route).** Given the cited joint
convergence of the thermal traces and a cited uniform-integrability bound for their products,
`E ∏_a Tr e^{-t_a L^{1/6}(2√L - G_L)} → E ∏_a Tr U(2 t_a)`. -/
theorem tendsto_paper_thermal_GS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ∀ L : ℕ, Ω → (Fin L → ℝ)} {m : ℕ} {t : Fin m → ℝ}
    {Tr : Fin m → Ω → ℝ} (hGS : GSThermalCoupling P A t Tr)
    (hξm : ∀ L k, Measurable fun ω => edgeEigen L (A L ω) k)
    (hint : Integrable (fun ω => ∏ a, Tr a ω) P)
    (hintL : ∀ L, Integrable (fun ω => thermalProd t (edgeEigen L (A L ω)) L) P)
    (hUI : ∀ ε > 0, ∃ M, ∀ L, ∫ ω, max (thermalProd t (edgeEigen L (A L ω)) L - M) 0 ∂P ≤ ε) :
    Tendsto (fun L => ∫ ω, thermalProd t (edgeEigen L (A L ω)) L ∂P) atTop
      (𝓝 (∫ ω, ∏ a, Tr a ω ∂P)) := by
  have hmeas : ∀ L, Measurable fun ω => thermalProd t (edgeEigen L (A L ω)) L := by
    intro L
    unfold thermalProd thermalSum
    exact Finset.measurable_prod _ fun a _ => Finset.measurable_sum _ fun k _ =>
      Real.measurable_exp.comp (((hξm L k).const_mul (t a)).neg)
  refine tendsto_integral_of_ae_of_ui _ _ (fun L => (hmeas L).aestronglyMeasurable)
    (fun L ω => thermalProd_nonneg _ _ _) hint hintL ?_ hUI
  have hall : ∀ᵐ ω ∂P, ∀ a, Tendsto (fun L => thermalSum (t a) (edgeEigen L (A L ω)) L)
      atTop (𝓝 (Tr a ω)) := ae_all_iff.mpr hGS.2.2
  filter_upwards [hall] with ω hω
  exact tendsto_finsetProd _ fun a _ => hω a

end

end MellinAveraging.SAO

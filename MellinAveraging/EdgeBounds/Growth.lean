import MellinAveraging.EdgeBounds.Tail
import MellinAveraging.RankAverage

/-!
# Growth of the thermal traces of one typical array (eq. ZdZbound, `GUEInputs.growth`)

Paper, App. A.1, last paragraph: for one typical array no corner among the `~L` of comparable
rank has an eigenvalue beyond `x ∼ (log L)^{2/3} = u^{2/3}` outside the edge, the level count
inside the edge follows its average, hence `|Z_L(β)| ≤ Z_L(Re β) ∼ u_L`, and likewise for
`∂_β Z_L`, uniformly in the imaginary parts of the temperatures.

## Cited inputs (stated as `Prop`s)
* `LedouxRiderUpperTail`: the upper tail of `λ_max` at the edge scale
  [M. Ledoux, B. Rider, *Small deviations for beta ensembles*, EJP 15 (2010), Thm 1].
* `DiskBound`: the one-point ("disk") bound `∫ K̂_N(x,x) e^{τx} dx ≲ τ^{-3/2}`, the middle
  expression of eq. (momentbound).
* `MomentBound`: eq. (momentbound), `⟨Z_N^q⟩ ≲ τ^{-3q/2}` (recorded for the other modules; the
  growth bound does not need it).
* `DeterminantalExpBound`: multiplicative statistics of a determinantal process with a Hermitian
  projection kernel, `E ∏(1 + h(λ_j)) ≤ exp ∫ K_N(x,x) h(x) dx`
  [Hough–Krishnapur–Peres–Virág, *Determinantal processes and independence*, Probab. Surveys 3
  (2006); here: Andréief + `det(1+A) ≤ e^{tr A}`]. This is the precise form of the paper's
  "the level count follows its average". It is needed: a bound uniform over `~L` corners requires
  failure probabilities `o(1/L)`, which polynomial moment bounds such as eq. (momentbound) cannot
  supply (independent `Z_L = u_L Y_L` with log-normal `Y_L` have all moments `≲ u_L^q` yet exceed
  every `u_L^P` infinitely often).

All four are **proved** in `Tail.lean`/`Determinantal.lean` (`ledouxRiderUpperTail_holds`,
`diskBound_holds`, `momentBound_holds`, `determinantalExpBound_holds`), so every theorem below
also holds unconditionally (`*_uncond`).

## Results (from the cited inputs)
* `ae_edgeTrace_le_linear`: for real `β > 0`, a.s. `∃ K, ∀ L, Z_L(β) ≤ K (1 + u_L)`.
* `ae_cZ_cdZ_le`: for `0 < b₀ ≤ b₁`, a.s. `∃ K` with, for all `L` and all complex `β` with
  `b₀ ≤ Re β ≤ b₁`, `|Z_L(β)| ≤ K (1 + u_L)` and `|∂_β Z_L(β)| ≤ K (1 + u_L)`.
* `growth_of_dominated`: the field `GUEInputs.growth` of `Inputs.lean`
  (`∃ p, ∀ᵐ ω, ∃ K, ∀ L ≥ 1, |F ω L| ≤ K (1 + log₂ L)^p`) for any `F_{B,L}` dominated by
  `∏_a (|Z_L(β_a)| + |∂_β Z_L(β_a)|)` with `Re β_a ∈ [b₀, b₁]`; the `β_a` may depend on `L`
  (e.g. `β ± iτu_L` for the form factor).
* `hgrowth_rankExtension`: the `hgrowth` hypothesis of `RankAverage` for real products.

The random array enters only through the marginal law of the eigenvalues of each corner,
`P.map (ev L) = gueEigLaw L`; Borel–Cantelli needs no information on the joint law.
-/

open MeasureTheory Finset Real Filter
open scoped Nat ENNReal
open MellinAveraging.Hermite MellinAveraging.GUE

namespace MellinAveraging.EdgeBounds

noncomputable section

/-! ### The cited inputs -/

/-- **Ledoux–Rider upper tail** [Ledoux–Rider 2010, Thm 1, `β = 2`]: there are `C, c > 0` with
`P(λ_max(G_N) ≥ 2√N + N^{-1/6} x) ≤ C e^{-c x^{3/2}}` for all `N ≥ 1`, `x ≥ 0`. -/
def LedouxRiderUpperTail : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ x : ℝ, 0 ≤ x →
    gueEigLaw N (tailSet N x) ≤ ENNReal.ofReal (C * Real.exp (-(c * √x ^ 3)))

/-- **Disk bound** (eq. (momentbound), middle expression): `∫ K_N(X,X) e^{σ N^{1/6}(X-2√N)} dX
≤ C_S σ^{-3/2}` for `0 < σ ≤ S`, uniformly in `N`. -/
def DiskBound : Prop :=
  ∀ S : ℝ, 0 < S → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ σ : ℝ, 0 < σ → σ ≤ S →
    ∫ X, gueKernel N X X * edgeWeight N σ X ≤ C * σ ^ (-(3 / 2 : ℝ))

/-- **eq. (momentbound)**: `⟨Z_σ^q⟩ ≤ C_q σ^{-3q/2}` for `0 < σ ≤ 1`, uniformly in `N`. -/
def MomentBound : Prop :=
  ∀ q : ℕ, ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    ∫ x, gueEigDensity N x * edgeTrace N σ x ^ q ∂(Measure.pi fun _ => volume)
      ≤ C * (σ ^ (-(3 / 2 : ℝ))) ^ q

/-- **Determinantal exponential bound** [Hough–Krishnapur–Peres–Virág 2006]: for bounded
measurable `h ≥ 0`, `E ∏_j (1 + h(λ_j)) ≤ exp ∫ K_N(X,X) h(X) dX`. -/
def DeterminantalExpBound : Prop :=
  ∀ N : ℕ, ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x) → (∃ B, ∀ x, h x ≤ B) →
    ∫ x, gueEigDensity N x * ∏ b, (1 + h (x b)) ∂(Measure.pi fun _ => volume)
      ≤ Real.exp (∫ X, gueKernel N X X * h X)

/-! ### The cited inputs are proved -/

theorem integrable_gueHermiteFun_mul_bdd (a b : ℕ) {h : ℝ → ℝ} (hm : Measurable h) {B : ℝ}
    (hB : ∀ x, |h x| ≤ B) :
    Integrable (fun x => gueHermiteFun a x * gueHermiteFun b x * h x) := by
  refine ((integrable_gueHermiteFun_mul a b).norm.const_mul B).mono'
    (((continuous_gueHermiteFun a).mul (continuous_gueHermiteFun b)).measurable.mul
      hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (h x), mul_comm]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

theorem ledouxRiderUpperTail_holds : LedouxRiderUpperTail := by
  refine ⟨Real.exp (1 / 2), 1 / 2, by norm_num, fun N hN x hx => ?_⟩
  refine (gueEigLaw_tail_le_sqrt hN hx).trans (le_of_eq ?_)
  congr 2
  ring_nf

theorem diskBound_holds : DiskBound := by
  intro S hS
  refine ⟨Real.exp (S ^ 3 / 4 + 3 * S / 4), fun N _ σ hσ hσS => ?_⟩
  refine (integral_gueKernel_edgeWeight_le N hσ).trans ?_
  rw [mul_comm (Real.exp (S ^ 3 / 4 + 3 * S / 4))]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have : σ ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hσ.le hσS 3
  linarith

theorem momentBound_holds : MomentBound := by
  intro q
  exact ⟨_, fun N _ σ hσ hσ1 => integral_gueEigDensity_mul_edgeTrace_pow_le N hσ hσ1 q⟩

theorem determinantalExpBound_holds : DeterminantalExpBound := by
  intro N h hm h0 ⟨B, hB⟩
  have hB' : ∀ x, |h x| ≤ B := fun x => by rw [abs_of_nonneg (h0 x)]; exact hB x
  have hH : ∀ a b : Fin N, Integrable (fun x => gueψ N a x * gueψ N b x * h x) :=
    fun a b => integrable_gueHermiteFun_mul_bdd a b hm hB'
  simp_rw [gueEigDensity_eq]
  refine (integral_detDensity_mul_prod_le (gueψ N) (gueψ_integrable N) (gueψ_orth N) h h0
    hH).trans (le_of_eq ?_)
  rw [sum_gueψ_sq N h fun j => (integrable_gueHermiteFun_mul_bdd j j hm hB').congr
    (ae_of_all _ fun x => by simp only; ring)]

/-! ### One corner: the event `Z ≥ M` -/

/-- The truncated weight `h(y) = (e^{θ w(y)} - 1) 1_{y < T}`. -/
def truncWeight (N : ℕ) (σ θ T : ℝ) (y : ℝ) : ℝ :=
  (Set.Iio T).indicator (fun y => Real.exp (θ * edgeWeight N σ y) - 1) y

theorem truncWeight_nonneg (N : ℕ) (σ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (T y : ℝ) :
    0 ≤ truncWeight N σ θ T y := by
  unfold truncWeight
  refine Set.indicator_nonneg (fun y _ => ?_) y
  have : 0 ≤ θ * edgeWeight N σ y := mul_nonneg hθ (edgeWeight_pos N σ y).le
  have := Real.one_le_exp this
  linarith

theorem measurable_truncWeight (N : ℕ) (σ θ T : ℝ) : Measurable (truncWeight N σ θ T) := by
  unfold truncWeight
  refine Measurable.indicator ?_ measurableSet_Iio
  exact ((continuous_edgeWeight N σ).const_mul θ).rexp.measurable.sub_const 1

/-- With `T = 2√N + N^{-1/6} X` and `θ = e^{-σX}`, `θ w ≤ 1` below `T`; hence `h ≤ 3θw`, `h ≤ 3`. -/
theorem truncWeight_le {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) (X y : ℝ) :
    truncWeight N σ (Real.exp (-(σ * X))) (2 * √N + (N : ℝ) ^ (-(1 / 6 : ℝ)) * X) y
      ≤ 3 * (Real.exp (-(σ * X)) * edgeWeight N σ y) ∧
    truncWeight N σ (Real.exp (-(σ * X))) (2 * √N + (N : ℝ) ^ (-(1 / 6 : ℝ)) * X) y ≤ 3 := by
  set θ := Real.exp (-(σ * X))
  have hθw : 0 ≤ θ * edgeWeight N σ y := mul_nonneg (Real.exp_pos _).le (edgeWeight_pos N σ y).le
  unfold truncWeight
  by_cases hy : y ∈ Set.Iio (2 * √N + (N : ℝ) ^ (-(1 / 6 : ℝ)) * X)
  · rw [Set.indicator_of_mem hy]
    have hle1 : θ * edgeWeight N σ y ≤ 1 := by
      rw [edgeWeight, ← Real.exp_add]
      refine Real.exp_le_one_iff.mpr ?_
      have hpos : 0 ≤ σ * (N : ℝ) ^ (1 / 6 : ℝ) := mul_nonneg hσ.le (by positivity)
      have h6 := rpow_sixth_mul_rpow_neg_sixth hN
      have hy' : y - 2 * √N ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) * X := by
        have := Set.mem_Iio.mp hy; linarith
      have := mul_le_mul_of_nonneg_left hy' hpos
      have e : σ * (N : ℝ) ^ (1 / 6 : ℝ) * ((N : ℝ) ^ (-(1 / 6 : ℝ)) * X) = σ * X := by
        linear_combination (σ * X) * h6
      linarith
    have h1 := exp_sub_one_le_mul_exp (θ * edgeWeight N σ y)
    have h2 : Real.exp (θ * edgeWeight N σ y) ≤ 3 := by
      calc Real.exp (θ * edgeWeight N σ y) ≤ Real.exp 1 := Real.exp_le_exp.mpr hle1
        _ ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    constructor
    · nlinarith
    · linarith
  · rw [Set.indicator_of_notMem hy]
    exact ⟨mul_nonneg (by norm_num) hθw, by norm_num⟩

theorem integrable_mul_truncWeight {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) (X : ℝ) (a b : ℕ) :
    Integrable (fun y => gueHermiteFun a y * gueHermiteFun b y *
      truncWeight N σ (Real.exp (-(σ * X))) (2 * √N + (N : ℝ) ^ (-(1 / 6 : ℝ)) * X) y) :=
  integrable_gueHermiteFun_mul_bdd a b (measurable_truncWeight N σ _ _) fun y => by
    rw [abs_of_nonneg (truncWeight_nonneg N σ (Real.exp_pos _).le _ y)]
    exact (truncWeight_le hN hσ X y).2

theorem gueKernel_diag_nonneg (N : ℕ) (X : ℝ) : 0 ≤ gueKernel N X X :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem integrable_gueKernel_mul {N : ℕ} {g : ℝ → ℝ}
    (hg : ∀ j : ℕ, Integrable (fun X => gueHermiteFun j X * gueHermiteFun j X * g X)) :
    Integrable (fun X => gueKernel N X X * g X) := by
  have e : (fun X => gueKernel N X X * g X)
      = fun X => ∑ j ∈ range N, gueHermiteFun j X * gueHermiteFun j X * g X := by
    funext X; unfold gueKernel; rw [Finset.sum_mul]
  rw [e]
  exact integrable_finsetSum _ fun j _ => hg j

/-- **One corner, from the determinantal bound**: if `∫ K_N w_σ ≤ D`, then for every `X`, `M`,
`P(Z_σ ≥ M) ≤ P(λ_max ≥ 2√N + N^{-1/6} X) + exp(-e^{-σX} (M - 3D))`. -/
theorem gueEigLaw_edgeTrace_ge_le (hDet : DeterminantalExpBound) {N : ℕ} (hN : 0 < N) {σ : ℝ}
    (hσ : 0 < σ) {D : ℝ} (hD : ∫ X, gueKernel N X X * edgeWeight N σ X ≤ D) (X M : ℝ) :
    gueEigLaw N {x | M ≤ edgeTrace N σ x}
      ≤ gueEigLaw N (tailSet N X) +
        ENNReal.ofReal (Real.exp (-(Real.exp (-(σ * X)) * (M - 3 * D)))) := by
  set θ := Real.exp (-(σ * X)) with hθdef
  have hθ : 0 < θ := Real.exp_pos _
  set T := 2 * √N + (N : ℝ) ^ (-(1 / 6 : ℝ)) * X with hT
  set h := truncWeight N σ θ T with hh
  set S2 := {x : Fin N → ℝ | Real.exp (θ * M) ≤ ∏ b, (1 + h (x b))} with hS2
  have hS2m : MeasurableSet S2 :=
    measurableSet_le measurable_const (Finset.measurable_prod _ fun b _ =>
      measurable_const.add ((measurable_truncWeight N σ θ T).comp (measurable_pi_apply b)))
  -- the event is covered by the tail event and `S2`
  have hsub : {x | M ≤ edgeTrace N σ x} ⊆ tailSet N X ∪ S2 := by
    intro x hx
    by_cases ht : x ∈ tailSet N X
    · exact Or.inl ht
    · right
      have hlt : ∀ b, x b < T := by
        intro b
        by_contra hb
        exact ht ⟨b, not_lt.mp hb⟩
      have hprod : ∏ b, (1 + h (x b)) = Real.exp (θ * edgeTrace N σ x) := by
        rw [edgeTrace, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun b _ => ?_
        simp only [hh, truncWeight, Set.indicator_of_mem (Set.mem_Iio.mpr (hlt b))]
        ring
      show Real.exp (θ * M) ≤ ∏ b, (1 + h (x b))
      rw [hprod]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hθ.le)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  -- Markov for `∏(1 + h)`
  have hH : ∀ a b : Fin N, Integrable (fun y => gueψ N a y * gueψ N b y * h y) :=
    fun a b => integrable_mul_truncWeight hN hσ X a b
  have hint : Integrable
      (fun x => gueEigDensity N x * (Real.exp (-(θ * M)) * ∏ b, (1 + h (x b))))
      (Measure.pi fun _ => volume) := by
    have := (integrable_detDensity_mul_prod (gueψ N) (gueψ_integrable N) h hH).const_mul
      (Real.exp (-(θ * M)))
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [gueEigDensity_eq]
    ring
  have h1pos : ∀ x : Fin N → ℝ, 0 ≤ ∏ b, (1 + h (x b)) := fun x =>
    Finset.prod_nonneg fun b _ => by
      have := truncWeight_nonneg N σ hθ.le T (x b); linarith
  refine (gueEigLaw_le_of_integral hS2m _ (fun x => mul_nonneg (Real.exp_pos _).le (h1pos x))
    (fun x hx => ?_) hint).trans (ENNReal.ofReal_le_ofReal ?_)
  · have hx' : Real.exp (θ * M) ≤ ∏ b, (1 + h (x b)) := hx
    have := mul_le_mul_of_nonneg_left hx' (Real.exp_pos (-(θ * M))).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  · have e : (fun x => gueEigDensity N x * (Real.exp (-(θ * M)) * ∏ b, (1 + h (x b))))
        = fun x => Real.exp (-(θ * M)) * (gueEigDensity N x * ∏ b, (1 + h (x b))) := by
      funext x; ring
    rw [e, integral_const_mul]
    have hbd : ∀ y, h y ≤ 3 := fun y => by
      have := (truncWeight_le hN hσ X y).2
      rwa [← hθdef, ← hT, ← hh] at this
    have hprod := hDet N h (measurable_truncWeight N σ θ T) (truncWeight_nonneg N σ hθ.le T)
      ⟨3, hbd⟩
    have htr : ∫ y, gueKernel N y y * h y ≤ 3 * θ * D := by
      calc ∫ y, gueKernel N y y * h y
          ≤ ∫ y, gueKernel N y y * (3 * θ * edgeWeight N σ y) := by
            refine integral_mono (integrable_gueKernel_mul fun j => integrable_mul_truncWeight
              hN hσ X j j) (integrable_gueKernel_mul fun j =>
                integrable_mul_edgeWeight j j N σ (3 * θ)) fun y => ?_
            refine mul_le_mul_of_nonneg_left ?_ (gueKernel_diag_nonneg N y)
            have := (truncWeight_le hN hσ X y).1
            rw [← hθdef, ← hT, ← hh] at this
            linarith
        _ = 3 * θ * ∫ y, gueKernel N y y * edgeWeight N σ y := by
            rw [← integral_const_mul]
            congr 1; funext y; ring
        _ ≤ 3 * θ * D := mul_le_mul_of_nonneg_left hD (by linarith)
    calc Real.exp (-(θ * M)) *
          ∫ x, gueEigDensity N x * ∏ b, (1 + h (x b)) ∂(Measure.pi fun _ => volume)
        ≤ Real.exp (-(θ * M)) * Real.exp (3 * θ * D) :=
          mul_le_mul_of_nonneg_left (hprod.trans (Real.exp_le_exp.mpr htr)) (Real.exp_pos _).le
      _ = Real.exp (-(θ * (M - 3 * D))) := by rw [← Real.exp_add]; ring_nf

/-! ### Borel–Cantelli over the ranks -/

/-- The paper's thermal scaling `τ_L = β (2/u_L)^{2/3}`, `u_L = log₂ L`. -/
def paperTau (β : ℝ) (L : ℕ) : ℝ := β * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ)

/-- The threshold `M_L = 3 |C_D| τ_L^{-3/2} + 2 e^{γ} log L`. -/
def growthBound (Cd γ β : ℝ) (L : ℕ) : ℝ :=
  3 * (|Cd| * paperTau β L ^ (-(3 / 2 : ℝ))) + 2 * Real.exp γ * Real.log L

theorem logb_two_ge_log {L : ℕ} (hL : 1 ≤ L) : Real.log L ≤ Real.logb 2 L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  rw [Real.logb, le_div_iff₀ h2]
  nlinarith

theorem one_le_logb_two {L : ℕ} (hL : 2 ≤ L) : 1 ≤ Real.logb 2 L := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  simp only [Real.rpow_one]
  exact_mod_cast hL

theorem logb_two_nonneg (L : ℕ) : 0 ≤ Real.logb 2 L := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · rw [hL]; simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hL)

/-- Rpow bookkeeping for `σ = β(2/u)^{2/3}`, `r = (κu)^{1/3}` at `u ≥ 1`. -/
theorem paperTau_facts {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) {u : ℝ} (hu : 1 ≤ u) :
    0 < β * (2 / u) ^ (2 / 3 : ℝ) ∧ β * (2 / u) ^ (2 / 3 : ℝ) ≤ 2 * β ∧
      0 ≤ (κ * u) ^ (1 / 3 : ℝ) ∧ ((κ * u) ^ (1 / 3 : ℝ)) ^ 3 = κ * u ∧
      β * (2 / u) ^ (2 / 3 : ℝ) * ((κ * u) ^ (1 / 3 : ℝ)) ^ 2 = β * (2 * κ) ^ (2 / 3 : ℝ) ∧
      (β * (2 / u) ^ (2 / 3 : ℝ)) ^ (-(3 / 2 : ℝ)) = β ^ (-(3 / 2 : ℝ)) * (u / 2) := by
  have hu0 : 0 < u := by linarith
  have h2u : 0 < 2 / u := by positivity
  have hκu : 0 ≤ κ * u := by positivity
  have hune : u ≠ 0 := hu0.ne'
  refine ⟨by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · have h1 : (2 / u) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow h2u.le (by rw [div_le_iff₀ hu0]; linarith) (by norm_num)
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2
    nlinarith
  · rw [← Real.rpow_mul_natCast hκu, show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  · have e : 2 / u * (κ * u) = 2 * κ := by field_simp
    rw [← Real.rpow_mul_natCast hκu, show (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 3 by norm_num,
      mul_assoc, ← Real.mul_rpow h2u.le hκu, e]
  · rw [Real.mul_rpow hβ.le (by positivity), ← Real.rpow_mul h2u.le,
      show (2 / 3 : ℝ) * (-(3 / 2)) = -1 by norm_num, Real.rpow_neg_one, inv_div]

/-- `M_L = O(u_L)`: for `L ≥ 2`, `M_L ≤ (3/2 |C_D| β^{-3/2} + 2e^γ) u_L`. -/
theorem growthBound_le (Cd γ : ℝ) {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 2 ≤ L) :
    growthBound Cd γ β L
      ≤ (3 / 2 * |Cd| * β ^ (-(3 / 2 : ℝ)) + 2 * Real.exp γ) * Real.logb 2 L := by
  have hu : 1 ≤ Real.logb 2 L := one_le_logb_two hL
  obtain ⟨-, -, -, -, -, hσp⟩ := paperTau_facts hβ (le_refl 0) hu
  have hlog : Real.log L ≤ Real.logb 2 L := logb_two_ge_log (by omega)
  unfold growthBound paperTau
  rw [hσp]
  have h2 : 2 * Real.exp γ * Real.log L ≤ 2 * Real.exp γ * Real.logb 2 L :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  nlinarith

/-- **One corner at the paper's scaling**, from the cited inputs: for `L ≥ 2`,
`P(Z_L(β) ≥ M_L) ≤ (|C_T| + 1)/L²`, with `X_L = (κ u_L)^{2/3}`, `κ = 2/c`, `γ = β(2κ)^{2/3}`. -/
theorem gueEigLaw_edgeTrace_ge_growthBound_le (hDet : DeterminantalExpBound) {CT c : ℝ}
    (hc : 0 < c) (hLR : ∀ N : ℕ, 1 ≤ N → ∀ x : ℝ, 0 ≤ x →
      gueEigLaw N (tailSet N x) ≤ ENNReal.ofReal (CT * Real.exp (-(c * √x ^ 3))))
    {β Cd : ℝ} (hβ : 0 < β)
    (hDisk : ∀ N : ℕ, 1 ≤ N → ∀ σ : ℝ, 0 < σ → σ ≤ 2 * β →
      ∫ X, gueKernel N X X * edgeWeight N σ X ≤ Cd * σ ^ (-(3 / 2 : ℝ)))
    {L : ℕ} (hL : 2 ≤ L) :
    gueEigLaw L {x | growthBound Cd (β * (2 * (2 / c)) ^ (2 / 3 : ℝ)) β L
        ≤ edgeTrace L (paperTau β L) x}
      ≤ ENNReal.ofReal ((|CT| + 1) / (L : ℝ) ^ 2) := by
  have hu : 1 ≤ Real.logb 2 L := one_le_logb_two hL
  have hL0 : 0 < L := by omega
  have hκ : 0 ≤ 2 / c := by positivity
  have hcne : c ≠ 0 := hc.ne'
  obtain ⟨hσ, hσ2, hr0, hr3, hσr, -⟩ := paperTau_facts hβ hκ hu
  have hσ' : 0 < paperTau β L := hσ
  set r := (2 / c * Real.logb 2 L) ^ (1 / 3 : ℝ) with hr
  set γ := β * (2 * (2 / c)) ^ (2 / 3 : ℝ) with hγ
  have hσr' : paperTau β L * r ^ 2 = γ := hσr
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL0
  have hlog : Real.log L ≤ Real.logb 2 L := logb_two_ge_log (by omega)
  have hexpL : Real.exp (-(2 * Real.log L)) = 1 / (L : ℝ) ^ 2 := by
    rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hLpos]
    norm_num
  have hD : ∫ X, gueKernel L X X * edgeWeight L (paperTau β L) X
      ≤ |Cd| * paperTau β L ^ (-(3 / 2 : ℝ)) :=
    (hDisk L (by omega) _ hσ' hσ2).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Cd) (Real.rpow_nonneg hσ'.le _))
  have ht := hLR L (by omega) (r ^ 2) (by positivity)
  rw [Real.sqrt_sq hr0] at ht
  have e1 : CT * Real.exp (-(c * r ^ 3)) ≤ |CT| * (1 / (L : ℝ) ^ 2) := by
    rw [hr3, ← hexpL]
    refine mul_le_mul (le_abs_self CT) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (abs_nonneg _)
    have : c * (2 / c * Real.logb 2 L) = 2 * Real.logb 2 L := by field_simp
    rw [this]; linarith
  have e2 : Real.exp (-(Real.exp (-(paperTau β L * r ^ 2)) *
      (growthBound Cd γ β L - 3 * (|Cd| * paperTau β L ^ (-(3 / 2 : ℝ))))))
      = 1 / (L : ℝ) ^ 2 := by
    rw [← hexpL, hσr', growthBound, add_sub_cancel_left]
    congr 1
    rw [Real.exp_neg]
    have := Real.exp_pos γ
    field_simp
  refine (gueEigLaw_edgeTrace_ge_le hDet hL0 hσ' hD (r ^ 2) _).trans ?_
  refine (add_le_add (ht.trans (ENNReal.ofReal_le_ofReal e1))
    (le_of_eq (congrArg ENNReal.ofReal e2))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **eq. (ZdZbound), real temperature, from the cited inputs.** Let `ev L : Ω → ℝ^L` be the
eigenvalues of the corner `G_L` of a random array, each with the GUE law (nothing is assumed on
the joint law of different corners). For every `β > 0`, almost surely `Z_L(β) ≤ K (1 + u_L)`
for all `L`. -/
theorem ae_edgeTrace_le_linear (hLR : LedouxRiderUpperTail) (hDisk : DiskBound)
    (hDet : DeterminantalExpBound)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = gueEigLaw L) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂P, ∃ K, ∀ L, edgeTrace L (paperTau β L) (ev L ω) ≤ K * (1 + Real.logb 2 L) := by
  obtain ⟨CT, c, hc, hT⟩ := hLR
  obtain ⟨Cd, hCd⟩ := hDisk (2 * β) (by linarith)
  set γ := β * (2 * (2 / c)) ^ (2 / 3 : ℝ)
  set s : ℕ → Set Ω := fun L =>
    if 2 ≤ L then {ω | growthBound Cd γ β L ≤ edgeTrace L (paperTau β L) (ev L ω)} else ∅
    with hs
  set c' := |CT| + 1
  have hPs : ∀ L, P (s L) ≤ ENNReal.ofReal (c' / (L : ℝ) ^ 2) := by
    intro L
    by_cases hL : 2 ≤ L
    · simp only [hs, hL, ↓reduceIte]
      have hmeas : MeasurableSet
          {x : Fin L → ℝ | growthBound Cd γ β L ≤ edgeTrace L (paperTau β L) x} :=
        measurableSet_le measurable_const (measurable_edgeTrace L _)
      have := Measure.map_apply (μ := P) (hev L) hmeas
      rw [hlaw L] at this
      rw [show {ω | growthBound Cd γ β L ≤ edgeTrace L (paperTau β L) (ev L ω)}
          = ev L ⁻¹' {x | growthBound Cd γ β L ≤ edgeTrace L (paperTau β L) x} from rfl, ← this]
      exact gueEigLaw_edgeTrace_ge_growthBound_le hDet hc hT hβ hCd hL
    · simp [hs, hL]
  have hsum : ∑' L, P (s L) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hPs)
    have hsm : Summable fun L : ℕ => c' / (L : ℝ) ^ 2 := by
      have := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left c'
      simpa [div_eq_mul_inv] using this
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun L => by positivity) hsm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hω
  have hK₀ : 0 ≤ 3 / 2 * |Cd| * β ^ (-(3 / 2 : ℝ)) + 2 * Real.exp γ := by positivity
  set K₀ := 3 / 2 * |Cd| * β ^ (-(3 / 2 : ℝ)) + 2 * Real.exp γ with hK₀def
  set K₁ := ∑ L ∈ Finset.range (L₀ + 2), edgeTrace L (paperTau β L) (ev L ω)
  refine ⟨K₀ + K₁, fun L => ?_⟩
  have hu0 := logb_two_nonneg L
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun L _ => edgeTrace_nonneg _ _ _
  by_cases hL : L₀ + 2 ≤ L
  · have hnot := hL₀ L (by omega)
    simp only [hs, show 2 ≤ L by omega, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnot
    have := growthBound_le Cd γ hβ (show 2 ≤ L by omega)
    rw [← hK₀def] at this
    nlinarith [mul_nonneg hK₁ hu0, mul_nonneg hK₀ hu0]
  · have hmem : L ∈ Finset.range (L₀ + 2) := Finset.mem_range.mpr (by omega)
    have h1 : edgeTrace L (paperTau β L) (ev L ω) ≤ K₁ :=
      Finset.single_le_sum (f := fun L => edgeTrace L (paperTau β L) (ev L ω))
        (fun L _ => edgeTrace_nonneg _ _ _) hmem
    nlinarith [mul_nonneg hK₁ hu0, mul_nonneg hK₀ hu0]

/-! ### Complex temperatures and the `β`-derivative -/

/-- `κ_L = (2/u_L)^{2/3}`. -/
def kappa (L : ℕ) : ℝ := (2 / Real.logb 2 L) ^ (2 / 3 : ℝ)

theorem kappa_nonneg (L : ℕ) : 0 ≤ kappa L :=
  Real.rpow_nonneg (div_nonneg (by norm_num) (logb_two_nonneg L)) _

/-- The outward edge coordinate `t = L^{1/6}(λ - 2√L)` (`= -ξ` of eq. (xi)). -/
def edgeCoord (L : ℕ) (X : ℝ) : ℝ := (L : ℝ) ^ (1 / 6 : ℝ) * (X - 2 * √L)

/-- The paper's thermal trace eq. (ZL) at complex `β`: `Z_L(β) = Σ_j e^{-β (2/u_L)^{2/3} ξ_j}`. -/
def cZ (L : ℕ) (β : ℂ) (x : Fin L → ℝ) : ℂ :=
  ∑ b, Complex.exp (β * ((kappa L * edgeCoord L (x b) : ℝ) : ℂ))

/-- Its `β`-derivative `∂_β Z_L(β) = -Σ_j (2/u_L)^{2/3} ξ_j e^{-β (2/u_L)^{2/3} ξ_j}`. -/
def cdZ (L : ℕ) (β : ℂ) (x : Fin L → ℝ) : ℂ :=
  ∑ b, ((kappa L * edgeCoord L (x b) : ℝ) : ℂ) *
    Complex.exp (β * ((kappa L * edgeCoord L (x b) : ℝ) : ℂ))

theorem hasDerivAt_cZ (L : ℕ) (x : Fin L → ℝ) (β : ℂ) :
    HasDerivAt (fun β => cZ L β x) (cdZ L β x) β := by
  unfold cZ cdZ
  refine HasDerivAt.fun_sum fun b _ => ?_
  have h := ((hasDerivAt_id β).mul_const ((kappa L * edgeCoord L (x b) : ℝ) : ℂ)).cexp
  simp only [id_eq, one_mul] at h
  exact h.congr_deriv (mul_comm _ _)

theorem edgeWeight_paperTau (b : ℝ) (L : ℕ) (X : ℝ) :
    edgeWeight L (paperTau b L) X = Real.exp (b * (kappa L * edgeCoord L X)) := by
  unfold edgeWeight paperTau kappa edgeCoord
  congr 1
  ring

/-- `|Z_L(β)| ≤ Z_L(Re β)`. -/
theorem norm_cZ_le (L : ℕ) (β : ℂ) (x : Fin L → ℝ) :
    ‖cZ L β x‖ ≤ edgeTrace L (paperTau β.re L) x := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.norm_exp, Complex.re_mul_ofReal, edgeWeight_paperTau]

/-- `κ|t| e^{bκt} ≤ (2/(e b)) (e^{(3b/2)κt} + e^{(b/2)κt})`. -/
theorem mul_abs_mul_exp_le {κ b t : ℝ} (hb : 0 < b) :
    κ * |t| * Real.exp (b * (κ * t)) ≤
      2 / (Real.exp 1 * b) * (Real.exp (3 * b / 2 * (κ * t)) + Real.exp (b / 2 * (κ * t))) := by
  have hb0 : b ≠ 0 := hb.ne'
  set y := b * κ * |t| / 2 with hy_def
  have hy : y ≤ Real.exp y / Real.exp 1 := by
    have := Real.add_one_le_exp (y - 1)
    rw [Real.exp_sub] at this
    linarith
  have h1 : κ * |t| ≤ 2 / (Real.exp 1 * b) * Real.exp y := by
    have e : κ * |t| = 2 / b * y := by rw [hy_def]; field_simp
    rw [e]
    calc 2 / b * y ≤ 2 / b * (Real.exp y / Real.exp 1) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = 2 / (Real.exp 1 * b) * Real.exp y := by field_simp
  have h2 : Real.exp y * Real.exp (b * (κ * t)) ≤
      Real.exp (3 * b / 2 * (κ * t)) + Real.exp (b / 2 * (κ * t)) := by
    rw [← Real.exp_add]
    rcases le_or_gt 0 t with ht | ht
    · have : y + b * (κ * t) = 3 * b / 2 * (κ * t) := by
        rw [hy_def, abs_of_nonneg ht]; ring
      rw [this]; linarith [Real.exp_pos (b / 2 * (κ * t))]
    · have : y + b * (κ * t) = b / 2 * (κ * t) := by
        rw [hy_def, abs_of_neg ht]; ring
      rw [this]; linarith [Real.exp_pos (3 * b / 2 * (κ * t))]
  calc κ * |t| * Real.exp (b * (κ * t))
      ≤ 2 / (Real.exp 1 * b) * Real.exp y * Real.exp (b * (κ * t)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 / (Real.exp 1 * b) * (Real.exp y * Real.exp (b * (κ * t))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `|∂_β Z_L(β)| ≤ (2/(e Re β)) (Z_L(3 Re β/2) + Z_L(Re β/2))`, uniformly in `Im β`. -/
theorem norm_cdZ_le (L : ℕ) {β : ℂ} (hβ : 0 < β.re) (x : Fin L → ℝ) :
    ‖cdZ L β x‖ ≤ 2 / (Real.exp 1 * β.re) *
      (edgeTrace L (paperTau (3 * β.re / 2) L) x + edgeTrace L (paperTau (β.re / 2) L) x) := by
  refine (norm_sum_le _ _).trans ?_
  rw [edgeTrace, edgeTrace, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.norm_real, Real.norm_eq_abs,
    edgeWeight_paperTau, edgeWeight_paperTau, abs_mul, abs_of_nonneg (kappa_nonneg L)]
  exact mul_abs_mul_exp_le hβ

/-- For `b₀ ≤ b ≤ b₁`, `Z_L(b) ≤ Z_L(b₀) + Z_L(b₁)`. -/
theorem edgeTrace_paperTau_le (L : ℕ) {b₀ b b₁ : ℝ} (h0 : b₀ ≤ b) (h1 : b ≤ b₁)
    (x : Fin L → ℝ) :
    edgeTrace L (paperTau b L) x ≤
      edgeTrace L (paperTau b₀ L) x + edgeTrace L (paperTau b₁ L) x := by
  rw [edgeTrace, edgeTrace, edgeTrace, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [edgeWeight_paperTau]
  rcases le_or_gt 0 (kappa L * edgeCoord L (x j)) with ht | ht
  · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 ht)
    linarith [Real.exp_pos (b₀ * (kappa L * edgeCoord L (x j)))]
  · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h0 ht.le)
    linarith [Real.exp_pos (b₁ * (kappa L * edgeCoord L (x j)))]

/-- **eq. (ZdZbound), complex temperatures and `∂_β`, from the cited inputs**: for
`0 < b₀ ≤ b₁`, almost surely there is `K` such that for every `L` and every complex `β` with
`b₀ ≤ Re β ≤ b₁`, `|Z_L(β)| ≤ K (1 + u_L)` and `|∂_β Z_L(β)| ≤ K (1 + u_L)`. -/
theorem ae_cZ_cdZ_le (hLR : LedouxRiderUpperTail) (hDisk : DiskBound)
    (hDet : DeterminantalExpBound)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = gueEigLaw L) {b₀ b₁ : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b₁) :
    ∀ᵐ ω ∂P, ∃ K, ∀ L, ∀ β : ℂ, b₀ ≤ β.re → β.re ≤ b₁ →
      ‖cZ L β (ev L ω)‖ ≤ K * (1 + Real.logb 2 L) ∧
      ‖cdZ L β (ev L ω)‖ ≤ K * (1 + Real.logb 2 L) := by
  have hb₁ : 0 < b₁ := by linarith
  have A := fun (b : ℝ) (hb : 0 < b) => ae_edgeTrace_le_linear hLR hDisk hDet ev hev hlaw hb
  filter_upwards [A b₀ hb₀, A b₁ hb₁, A (b₀ / 2) (by linarith), A (b₁ / 2) (by linarith),
    A (3 * b₀ / 2) (by linarith), A (3 * b₁ / 2) (by linarith)] with ω h1 h2 h3 h4 h5 h6
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  obtain ⟨K3, hK3⟩ := h3
  obtain ⟨K4, hK4⟩ := h4
  obtain ⟨K5, hK5⟩ := h5
  obtain ⟨K6, hK6⟩ := h6
  have hc₀ : 0 ≤ 2 / (Real.exp 1 * b₀) := by positivity
  set c₀ := 2 / (Real.exp 1 * b₀)
  refine ⟨K1 + K2 + c₀ * (K3 + K4 + K5 + K6), fun L β hβ0 hβ1 => ?_⟩
  have hu : 0 ≤ 1 + Real.logb 2 L := by have := logb_two_nonneg L; linarith
  have n1 := (edgeTrace_nonneg _ _ _).trans (hK1 L)
  have n2 := (edgeTrace_nonneg _ _ _).trans (hK2 L)
  have n3 := (edgeTrace_nonneg _ _ _).trans (hK3 L)
  have n4 := (edgeTrace_nonneg _ _ _).trans (hK4 L)
  have n5 := (edgeTrace_nonneg _ _ _).trans (hK5 L)
  have n6 := (edgeTrace_nonneg _ _ _).trans (hK6 L)
  have hK36 : 0 ≤ (K3 + K4 + K5 + K6) * (1 + Real.logb 2 L) := by nlinarith
  have hK12 : 0 ≤ (K1 + K2) * (1 + Real.logb 2 L) := by nlinarith
  constructor
  · have := (norm_cZ_le L β (ev L ω)).trans (edgeTrace_paperTau_le L hβ0 hβ1 (ev L ω))
    have h12 := add_le_add (hK1 L) (hK2 L)
    have : 0 ≤ c₀ * ((K3 + K4 + K5 + K6) * (1 + Real.logb 2 L)) := mul_nonneg hc₀ hK36
    nlinarith
  · have hβp : 0 < β.re := by linarith
    have hd := norm_cdZ_le L hβp (ev L ω)
    have e3 := edgeTrace_paperTau_le L (by linarith : 3 * b₀ / 2 ≤ 3 * β.re / 2)
      (by linarith : 3 * β.re / 2 ≤ 3 * b₁ / 2) (ev L ω)
    have e4 := edgeTrace_paperTau_le L (by linarith : b₀ / 2 ≤ β.re / 2)
      (by linarith : β.re / 2 ≤ b₁ / 2) (ev L ω)
    have hcβ : 2 / (Real.exp 1 * β.re) ≤ c₀ :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hβ0 (Real.exp_pos 1).le)
    have hS : 0 ≤ edgeTrace L (paperTau (3 * β.re / 2) L) (ev L ω) +
        edgeTrace L (paperTau (β.re / 2) L) (ev L ω) :=
      add_nonneg (edgeTrace_nonneg _ _ _) (edgeTrace_nonneg _ _ _)
    have hsum : edgeTrace L (paperTau (3 * β.re / 2) L) (ev L ω) +
        edgeTrace L (paperTau (β.re / 2) L) (ev L ω) ≤ (K3 + K4 + K5 + K6) * (1 + Real.logb 2 L) := by
      linarith [hK3 L, hK4 L, hK5 L, hK6 L]
    calc ‖cdZ L β (ev L ω)‖
        ≤ 2 / (Real.exp 1 * β.re) * (edgeTrace L (paperTau (3 * β.re / 2) L) (ev L ω) +
            edgeTrace L (paperTau (β.re / 2) L) (ev L ω)) := hd
      _ ≤ c₀ * ((K3 + K4 + K5 + K6) * (1 + Real.logb 2 L)) := mul_le_mul hcβ hsum hS hc₀
      _ ≤ (K1 + K2 + c₀ * (K3 + K4 + K5 + K6)) * (1 + Real.logb 2 L) := by nlinarith

/-- **`GUEInputs.growth`, from the cited inputs.** If `F_{B,L}(ω)` is dominated by
`∏_{a<n} (|Z_L(β_a(L))| + |∂_β Z_L(β_a(L))|)` with `b₀ ≤ Re β_a(L) ≤ b₁` (the `β_a` may depend
on `L`, e.g. `β ± iτu_L`), then `∃ p, ∀ᵐ ω, ∃ K, ∀ L ≥ 1, |F ω L| ≤ K (1 + log₂ L)^p` (`p = n`):
exactly the field `MellinAveraging.GUEInputs.growth`. -/
theorem growth_of_dominated (hLR : LedouxRiderUpperTail) (hDisk : DiskBound)
    (hDet : DeterminantalExpBound)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = gueEigLaw L) {b₀ b₁ : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b₁)
    {n : ℕ} (β : Fin n → ℕ → ℂ) (hβ : ∀ a L, b₀ ≤ (β a L).re ∧ (β a L).re ≤ b₁)
    (F : Ω → ℕ → ℝ)
    (hF : ∀ ω L, |F ω L| ≤ ∏ a, (‖cZ L (β a L) (ev L ω)‖ + ‖cdZ L (β a L) (ev L ω)‖)) :
    ∃ p : ℕ, ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → |F ω L| ≤ K * (1 + Real.logb 2 L) ^ p := by
  refine ⟨n, ?_⟩
  filter_upwards [ae_cZ_cdZ_le hLR hDisk hDet ev hev hlaw hb₀ hb] with ω hω
  obtain ⟨K, hK⟩ := hω
  refine ⟨(2 * max K 0) ^ n, fun L _ => ?_⟩
  have hu : 0 ≤ 1 + Real.logb 2 L := by have := logb_two_nonneg L; linarith
  refine (hF ω L).trans ?_
  calc ∏ a, (‖cZ L (β a L) (ev L ω)‖ + ‖cdZ L (β a L) (ev L ω)‖)
      ≤ ∏ _a : Fin n, (2 * max K 0 * (1 + Real.logb 2 L)) := by
        refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
        obtain ⟨h1, h2⟩ := hK L (β a L) (hβ a L).1 (hβ a L).2
        have hm : K * (1 + Real.logb 2 L) ≤ max K 0 * (1 + Real.logb 2 L) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hu
        linarith
    _ = (2 * max K 0) ^ n * (1 + Real.logb 2 L) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]

/-! ### Unconditional versions -/

/-- eq. (ZdZbound) for real `β > 0`, with all inputs proved. -/
theorem ae_edgeTrace_le_linear_uncond (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, P.map (ev L) = gueEigLaw L) {β : ℝ}
    (hβ : 0 < β) :
    ∀ᵐ ω ∂P, ∃ K, ∀ L, edgeTrace L (paperTau β L) (ev L ω) ≤ K * (1 + Real.logb 2 L) :=
  ae_edgeTrace_le_linear ledouxRiderUpperTail_holds diskBound_holds determinantalExpBound_holds
    ev hev hlaw hβ

/-- eq. (ZdZbound) for complex `β` and `∂_β`, uniformly in `Im β`, with all inputs proved. -/
theorem ae_cZ_cdZ_le_uncond (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = gueEigLaw L) {b₀ b₁ : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b₁) :
    ∀ᵐ ω ∂P, ∃ K, ∀ L, ∀ β : ℂ, b₀ ≤ β.re → β.re ≤ b₁ →
      ‖cZ L β (ev L ω)‖ ≤ K * (1 + Real.logb 2 L) ∧
      ‖cdZ L β (ev L ω)‖ ≤ K * (1 + Real.logb 2 L) :=
  ae_cZ_cdZ_le ledouxRiderUpperTail_holds diskBound_holds determinantalExpBound_holds
    ev hev hlaw hb₀ hb

/-- `GUEInputs.growth` with all inputs proved. -/
theorem growth_of_dominated_uncond (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, P.map (ev L) = gueEigLaw L) {b₀ b₁ : ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b₁) {n : ℕ} (β : Fin n → ℕ → ℂ)
    (hβ : ∀ a L, b₀ ≤ (β a L).re ∧ (β a L).re ≤ b₁) (F : Ω → ℕ → ℝ)
    (hF : ∀ ω L, |F ω L| ≤ ∏ a, (‖cZ L (β a L) (ev L ω)‖ + ‖cdZ L (β a L) (ev L ω)‖)) :
    ∃ p : ℕ, ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → |F ω L| ≤ K * (1 + Real.logb 2 L) ^ p :=
  growth_of_dominated ledouxRiderUpperTail_holds diskBound_holds determinantalExpBound_holds
    ev hev hlaw hb₀ hb β hβ F hF

/-- **The `hgrowth` hypothesis of `RankAverage`**, discharged: for real `β_a > 0` (`a < n`), the
products `F_{B,L} = ∏_a Z_L(β_a)` of one typical array satisfy, almost surely,
`|F_B(v)| ≤ K (1 + |v|)^n` for the staircase extension `F_B(v) = F_{B,⌊2^v⌋}`. -/
theorem hgrowth_rankExtension (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = gueEigLaw L) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∀ᵐ ω ∂P, ∃ K, ∀ v, |MellinAveraging.RankAverage.rankExtension
      (fun L => ∏ a, edgeTrace L (paperTau (β a) L) (ev L ω)) v| ≤ K * (1 + |v|) ^ n := by
  have hall : ∀ᵐ ω ∂P, ∀ a, ∃ K, ∀ L,
      edgeTrace L (paperTau (β a) L) (ev L ω) ≤ K * (1 + Real.logb 2 L) :=
    ae_all_iff.mpr fun a => ae_edgeTrace_le_linear_uncond ev hev hlaw (hβ a)
  filter_upwards [hall] with ω hω
  choose K hK using hω
  refine ⟨∏ a, max (K a) 0, fun v => ?_⟩
  set L := ⌊(2 : ℝ) ^ v⌋₊
  have hu : 1 + Real.logb 2 L ≤ 1 + |v| := by
    rcases Nat.eq_zero_or_pos L with hL0 | hL0
    · rw [hL0]; simp
    · have hLv : (L : ℝ) ≤ (2 : ℝ) ^ v := Nat.floor_le (by positivity)
      have : Real.logb 2 L ≤ v := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hL0)]
        exact hLv
      linarith [le_abs_self v]
  have hu0 : 0 ≤ 1 + Real.logb 2 L := by have := logb_two_nonneg L; linarith
  show |∏ a, edgeTrace L (paperTau (β a) L) (ev L ω)| ≤ _
  rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => edgeTrace_nonneg _ _ _)]
  calc ∏ a, edgeTrace L (paperTau (β a) L) (ev L ω)
      ≤ ∏ a, (max (K a) 0 * (1 + |v|)) := by
        refine Finset.prod_le_prod₀ (fun a _ => edgeTrace_nonneg _ _ _) fun a _ => ?_
        refine (hK a L).trans ?_
        exact mul_le_mul (le_max_left _ _) hu hu0 (le_max_right _ _)
    _ = (∏ a, max (K a) 0) * (1 + |v|) ^ n := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end

end MellinAveraging.EdgeBounds

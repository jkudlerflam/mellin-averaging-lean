import MellinAveraging.EdgeBounds.Determinantal
import MellinAveraging.EdgeBounds.Laguerre
import MellinAveraging.EdgeBounds.MGFBound

/-!
# GUE edge bounds: thermal trace moments and the largest-eigenvalue upper tail

Paper, App. A.1, eq. (momentbound) and the tail input of eq. (ZdZbound). GUE in the paper's
normalization `⟨G_ii²⟩ = ⟨|G_ij|²⟩ = 1` (edge at `2√N`); its eigenvalue density is
`gueEigDensity N = det[φ_a(x_b)]²/N!` (`∝ Δ(x)² e^{-Σ x²/2}`, `φ_j = gueHermiteFun j`), which equals
`MellinAveraging.GUE.gueDensity N` (`GUEBridge.lean`).

The edge-scaled thermal trace at `τ = σ` (the paper's `τ = β (2/u)^{2/3}`, `Z_r(β)` of eq. (ZL)):

  `Z_σ(x) = Σ_b exp(σ N^{1/6} (x_b - 2√N)) = Tr e^{τ N^{1/6}(G - 2√N)}`   (`edgeTrace`).

Main results (all uniform in `N ≥ 1`):
* `integral_gueEigDensity_mul_edgeTrace_le`: `E Z_σ ≤ σ^{-3/2} e^{σ³/4 + 3σ/4}` for all `σ > 0`.
* `integral_gueEigDensity_mul_edgeTrace_pow_le`: for `0 < σ ≤ 1` and every `q`,
  `E Z_σ^q ≤ q! e^e e^{q(q³+3q)/4} (σ^{-3/2})^q`  — eq. (momentbound), `⟨Z^q⟩ ≲ τ^{-3q/2}`.
* `gueEigLaw_tail_le`: `P(λ_max ≥ 2√N + N^{-1/6} x) ≤ σ^{-3/2} e^{σ³/4 + 3σ/4 - σ x}` for all
  `σ > 0`, and `gueEigLaw_tail_le_sqrt`: `P(λ_max ≥ 2√N + N^{-1/6} x) ≤ e^{1/2} e^{-x^{3/2}/2}`
  for `x ≥ 0` (Ledoux–Rider upper tail with `C = e^{1/2}`, `c = 1/2`).

Route: the exact Laguerre formula for `∫ K_N(X,X) e^{sX}` (`Laguerre.lean`), its uniform edge
bound (`MGFBound.lean`), and the determinantal bound `E ∏(1+h(x_b)) ≤ exp ∫ K_N h`
(`Determinantal.lean`), which replaces the Hadamard step of the paper.
-/

open MeasureTheory Finset Real
open scoped Nat
open MellinAveraging.Hermite MellinAveraging.GUE

namespace MellinAveraging.EdgeBounds

noncomputable section

/-! ### The GUE eigenvalue density as a determinantal density -/

/-- The family `φ_a`, `a < N`, as functions indexed by `Fin N`. -/
abbrev gueψ (N : ℕ) : Fin N → ℝ → ℝ := fun a => gueHermiteFun a

/-- The GUE eigenvalue density `p_N(x) = det[φ_a(x_b)]²/N! ∝ Δ(x)² e^{-Σ x²/2}` (equal to
`MellinAveraging.GUE.gueDensity N`, see `GUEBridge.lean`). -/
def gueEigDensity (N : ℕ) (x : Fin N → ℝ) : ℝ := detDensity (gueψ N) x

theorem gueEigDensity_eq (N : ℕ) (x : Fin N → ℝ) :
    gueEigDensity N x = detDensity (gueψ N) x := rfl

theorem gueEigDensity_nonneg (N : ℕ) (x : Fin N → ℝ) : 0 ≤ gueEigDensity N x :=
  detDensity_nonneg _ x

theorem gueψ_measurable (N : ℕ) (a : Fin N) : Measurable (gueψ N a) :=
  (continuous_gueHermiteFun a).measurable

theorem gueψ_integrable (N : ℕ) (a b : Fin N) :
    Integrable (fun x => gueψ N a x * gueψ N b x) :=
  integrable_gueHermiteFun_mul a b

theorem gueψ_orth (N : ℕ) (a b : Fin N) :
    ∫ x, gueψ N a x * gueψ N b x = if a = b then 1 else 0 := by
  simp only [gueψ]
  rw [integral_gueHermiteFun_mul]
  simp [Fin.val_inj]

theorem sum_gueψ_sq (N : ℕ) (g : ℝ → ℝ)
    (hg : ∀ j : ℕ, Integrable (fun x => gueHermiteFun j x ^ 2 * g x)) :
    ∑ a : Fin N, ∫ x, gueψ N a x ^ 2 * g x = ∫ x, gueKernel N x x * g x := by
  have e : (fun x => gueKernel N x x * g x)
      = fun x => ∑ j ∈ range N, gueHermiteFun j x ^ 2 * g x := by
    funext x
    unfold gueKernel
    rw [Finset.sum_mul]
    simp [sq]
  rw [e, integral_finsetSum _ fun j _ => hg j]
  exact Fin.sum_univ_eq_sum_range (fun j => ∫ x, gueHermiteFun j x ^ 2 * g x) N

/-- The law of the (unordered) GUE eigenvalues on `ℝ^N`. -/
def gueEigLaw (N : ℕ) : Measure (Fin N → ℝ) :=
  (Measure.pi fun _ => volume).withDensity fun x => ENNReal.ofReal (gueEigDensity N x)

theorem integrable_gueEigDensity (N : ℕ) :
    Integrable (gueEigDensity N) (Measure.pi fun _ => volume) := by
  have := integrable_detDensity_mul_prod (gueψ N) (gueψ_integrable N) (fun _ => 0)
    (fun a b => by simp)
  simp only [add_zero, Finset.prod_const_one, mul_one] at this
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [gueEigDensity_eq]

instance (N : ℕ) : IsProbabilityMeasure (gueEigLaw N) := by
  constructor
  rw [gueEigLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gueEigDensity N)
      (ae_of_all _ fun x => gueEigDensity_nonneg N x)]
  have := integral_detDensity (μ := volume) (gueψ N) (gueψ_integrable N) (gueψ_orth N)
  rw [show (fun x => gueEigDensity N x) = detDensity (gueψ N) from rfl, this, ENNReal.ofReal_one]

/-- To bound `P(S)`, integrate any `F ≥ 1_S`, `F ≥ 0`, against the density. -/
theorem gueEigLaw_le_of_integral {N : ℕ} {S : Set (Fin N → ℝ)} (hS : MeasurableSet S)
    (F : (Fin N → ℝ) → ℝ) (hF0 : ∀ x, 0 ≤ F x) (hFS : ∀ x ∈ S, 1 ≤ F x)
    (hint : Integrable (fun x => gueEigDensity N x * F x) (Measure.pi fun _ => volume)) :
    gueEigLaw N S ≤ ENNReal.ofReal (∫ x, gueEigDensity N x * F x ∂(Measure.pi fun _ => volume)) := by
  rw [gueEigLaw, withDensity_apply _ hS, ← lintegral_indicator hS,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => mul_nonneg (gueEigDensity_nonneg N x) (hF0 x))]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    refine ENNReal.ofReal_le_ofReal ?_
    have := gueEigDensity_nonneg N x
    nlinarith [hFS x hx]
  · rw [Set.indicator_of_notMem hx]
    exact bot_le

/-! ### The edge weight and the edge-scaled thermal trace -/

/-- `exp(σ N^{1/6} (X - 2√N))`: the thermal weight `e^{τ x}` in the outward edge coordinate
`x = N^{1/6}(X - 2√N)`. -/
def edgeWeight (N : ℕ) (σ X : ℝ) : ℝ := Real.exp (σ * (N : ℝ) ^ (1 / 6 : ℝ) * (X - 2 * √N))

/-- The edge-scaled thermal trace `Z_σ = Σ_b e^{σ N^{1/6}(x_b - 2√N)} = Tr e^{τ N^{1/6}(G-2√N)}`.
With `σ = τ = β(2/u_N)^{2/3}` this is the paper's `Z_N(β)` of eq. (ZL). -/
def edgeTrace (N : ℕ) (σ : ℝ) (x : Fin N → ℝ) : ℝ := ∑ b, edgeWeight N σ (x b)

theorem edgeWeight_pos (N : ℕ) (σ X : ℝ) : 0 < edgeWeight N σ X := Real.exp_pos _

theorem edgeTrace_nonneg (N : ℕ) (σ : ℝ) (x : Fin N → ℝ) : 0 ≤ edgeTrace N σ x :=
  Finset.sum_nonneg fun _ _ => (edgeWeight_pos N σ _).le

theorem continuous_edgeWeight (N : ℕ) (σ : ℝ) : Continuous (edgeWeight N σ) := by
  unfold edgeWeight; fun_prop

theorem measurable_edgeTrace (N : ℕ) (σ : ℝ) : Measurable (edgeTrace N σ) :=
  Finset.measurable_sum _ fun b _ =>
    (continuous_edgeWeight N σ).measurable.comp (measurable_pi_apply b)

theorem edgeWeight_eq (N : ℕ) (σ X : ℝ) :
    edgeWeight N σ X = Real.exp (-(2 * √N * (σ * (N : ℝ) ^ (1 / 6 : ℝ)))) *
      Real.exp ((σ * (N : ℝ) ^ (1 / 6 : ℝ)) * X) := by
  rw [edgeWeight, ← Real.exp_add]
  congr 1
  ring

theorem edgeWeight_pow (N : ℕ) (σ X : ℝ) (k : ℕ) :
    edgeWeight N σ X ^ k = edgeWeight N (k * σ) X := by
  rw [edgeWeight, edgeWeight, ← Real.exp_nat_mul]
  congr 1
  ring

theorem integrable_mul_edgeWeight (a b : ℕ) (N : ℕ) (σ c : ℝ) :
    Integrable (fun X => gueHermiteFun a X * gueHermiteFun b X * (c * edgeWeight N σ X)) := by
  have := (integrable_gueHermiteFun_mul_mul_exp a b (σ * (N : ℝ) ^ (1 / 6 : ℝ))).const_mul
    (c * Real.exp (-(2 * √N * (σ * (N : ℝ) ^ (1 / 6 : ℝ)))))
  refine this.congr (ae_of_all _ fun X => ?_)
  simp only
  rw [edgeWeight_eq]
  ring

/-- **Uniform edge bound for the one-point function** (Haagerup–Thorbjørnsen formula +
`laguerre_mgf_edge_le`): `∫ K_N(X,X) e^{σ N^{1/6}(X-2√N)} dX ≤ σ^{-3/2} e^{σ³/4 + 3σ/4}`. -/
theorem integral_gueKernel_edgeWeight_le (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ X, gueKernel N X X * edgeWeight N σ X ≤ σ ^ (-(3 / 2 : ℝ)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [gueKernel, Finset.range_zero, Finset.sum_empty, zero_mul, integral_zero]
    positivity
  have e : (fun X => gueKernel N X X * edgeWeight N σ X) = fun X =>
      Real.exp (-(2 * √N * (σ * (N : ℝ) ^ (1 / 6 : ℝ)))) *
        (gueKernel N X X * Real.exp ((σ * (N : ℝ) ^ (1 / 6 : ℝ)) * X)) := by
    funext X
    rw [edgeWeight_eq]
    ring
  rw [e, integral_const_mul, integral_gueKernel_diag_mul_exp]
  exact laguerre_mgf_edge_le hN hσ

theorem sum_gueψ_sq_edgeWeight_le (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∑ a : Fin N, ∫ x, gueψ N a x ^ 2 * edgeWeight N σ x
      ≤ σ ^ (-(3 / 2 : ℝ)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4) := by
  rw [sum_gueψ_sq N _ fun j => by
    have := integrable_mul_edgeWeight j j N σ 1
    refine this.congr (ae_of_all _ fun X => ?_)
    simp only
    ring]
  exact integral_gueKernel_edgeWeight_le N hσ

/-! ### First moment and the upper tail of `λ_max` -/

/-- **First moment of the edge thermal trace** (eq. (momentbound), `q = 1`):
`⟨Z_σ⟩ ≤ σ^{-3/2} e^{σ³/4 + 3σ/4}`, uniformly in `N`. -/
theorem integral_gueEigDensity_mul_edgeTrace_le (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, gueEigDensity N x * edgeTrace N σ x ∂(Measure.pi fun _ => volume)
      ≤ σ ^ (-(3 / 2 : ℝ)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4) := by
  simp_rw [gueEigDensity_eq]
  refine le_trans ?_ (sum_gueψ_sq_edgeWeight_le N hσ)
  refine integral_detDensity_mul_sum_le (gueψ N) (gueψ_measurable N) (gueψ_integrable N)
    (gueψ_orth N) (edgeWeight N σ) (continuous_edgeWeight N σ).measurable
    (fun x => (edgeWeight_pos N σ x).le) fun a b => ?_
  have := integrable_mul_edgeWeight a b N σ 1
  refine this.congr (ae_of_all _ fun X => ?_)
  simp only [gueψ]
  ring

theorem integrable_gueEigDensity_mul_edgeTrace (N : ℕ) (σ : ℝ) :
    Integrable (fun x => gueEigDensity N x * edgeTrace N σ x) (Measure.pi fun _ => volume) := by
  have hH : ∀ a b : Fin N, Integrable (fun x => gueψ N a x * gueψ N b x * edgeWeight N σ x) :=
    fun a b => by
      have := integrable_mul_edgeWeight a b N σ 1
      refine this.congr (ae_of_all _ fun X => ?_)
      simp only [gueψ]
      ring
  have := integrable_detDensity_mul_of_le (gueψ N) (gueψ_measurable N) (gueψ_integrable N)
    (edgeWeight N σ) hH (edgeTrace N σ) (measurable_edgeTrace N σ) (edgeTrace_nonneg N σ)
    (fun x => by
      have := one_add_sum_le_prod_one_add Finset.univ (f := fun b => edgeWeight N σ (x b))
        (fun b _ => (edgeWeight_pos N σ _).le)
      unfold edgeTrace
      linarith)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [gueEigDensity_eq]

theorem rpow_sixth_mul_rpow_neg_sixth {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) = 1 := by
  rw [← Real.rpow_add (by exact_mod_cast hN)]
  norm_num

/-- The upper-tail event `λ_max ≥ 2√N + N^{-1/6} x`. -/
def tailSet (N : ℕ) (x : ℝ) : Set (Fin N → ℝ) :=
  {y | ∃ b, 2 * √N + (N : ℝ) ^ (-(1 / 6 : ℝ)) * x ≤ y b}

theorem measurableSet_tailSet (N : ℕ) (x : ℝ) : MeasurableSet (tailSet N x) := by
  have : tailSet N x = ⋃ b, {y : Fin N → ℝ | 2 * √N + (N : ℝ) ^ (-(1 / 6 : ℝ)) * x ≤ y b} := by
    ext y; simp [tailSet]
  rw [this]
  exact MeasurableSet.iUnion fun b => measurableSet_le measurable_const (measurable_pi_apply b)

/-- On the tail event, `1 ≤ e^{-σx} Z_σ`. -/
theorem one_le_exp_mul_edgeTrace_of_mem_tailSet {N : ℕ} (hN : 0 < N) {σ x : ℝ} (hσ : 0 ≤ σ)
    {y : Fin N → ℝ} (hy : y ∈ tailSet N x) :
    1 ≤ Real.exp (-(σ * x)) * edgeTrace N σ y := by
  obtain ⟨b, hb⟩ := hy
  have h1 : 1 ≤ Real.exp (-(σ * x)) * edgeWeight N σ (y b) := by
    rw [edgeWeight, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have hpos : 0 ≤ σ * (N : ℝ) ^ (1 / 6 : ℝ) := mul_nonneg hσ (by positivity)
    have := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hb) hpos
    have e : σ * (N : ℝ) ^ (1 / 6 : ℝ) * (y b - (2 * √N + (N : ℝ) ^ (-(1 / 6 : ℝ)) * x))
        = -(σ * x) + σ * (N : ℝ) ^ (1 / 6 : ℝ) * (y b - 2 * √N) := by
      have h6 := rpow_sixth_mul_rpow_neg_sixth hN
      linear_combination (-(σ * x)) * h6
    linarith
  have h2 : edgeWeight N σ (y b) ≤ edgeTrace N σ y :=
    Finset.single_le_sum (fun c _ => (edgeWeight_pos N σ (y c)).le) (Finset.mem_univ b)
  have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(σ * x))).le
  linarith

/-- **Upper tail of the largest GUE eigenvalue** (exponential Chebyshev):
for every `σ > 0` and `x`, `P(λ_max ≥ 2√N + N^{-1/6} x) ≤ σ^{-3/2} e^{σ³/4 + 3σ/4 - σx}`. -/
theorem gueEigLaw_tail_le {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gueEigLaw N (tailSet N x)
      ≤ ENNReal.ofReal (σ ^ (-(3 / 2 : ℝ)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4 - σ * x)) := by
  refine (gueEigLaw_le_of_integral (measurableSet_tailSet N x)
    (fun y => Real.exp (-(σ * x)) * edgeTrace N σ y)
    (fun y => mul_nonneg (Real.exp_pos _).le (edgeTrace_nonneg N σ y))
    (fun y hy => one_le_exp_mul_edgeTrace_of_mem_tailSet hN hσ.le hy)
    ((integrable_gueEigDensity_mul_edgeTrace N σ).const_mul (Real.exp (-(σ * x))) |>.congr
      (ae_of_all _ fun y => by simp only; ring))).trans (ENNReal.ofReal_le_ofReal ?_)
  have e : (fun y => gueEigDensity N y * (Real.exp (-(σ * x)) * edgeTrace N σ y))
      = fun y => Real.exp (-(σ * x)) * (gueEigDensity N y * edgeTrace N σ y) := by
    funext y; ring
  rw [e, integral_const_mul]
  have h := integral_gueEigDensity_mul_edgeTrace_le N hσ
  have hexp : Real.exp (σ ^ 3 / 4 + 3 * σ / 4 - σ * x)
      = Real.exp (-(σ * x)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  calc Real.exp (-(σ * x)) * ∫ y, gueEigDensity N y * edgeTrace N σ y ∂(Measure.pi fun _ => volume)
      ≤ Real.exp (-(σ * x)) * (σ ^ (-(3 / 2 : ℝ)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = σ ^ (-(3 / 2 : ℝ)) * (Real.exp (-(σ * x)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4)) := by ring

/-- **Ledoux–Rider upper tail, explicit constants**: for `r ≥ 0`,
`P(λ_max ≥ 2√N + N^{-1/6} r²) ≤ exp((1 - r³)/2)`, uniformly in `N ≥ 1`. -/
theorem gueEigLaw_tail_le_cube {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) :
    gueEigLaw N (tailSet N (r ^ 2)) ≤ ENNReal.ofReal (Real.exp ((1 - r ^ 3) / 2)) := by
  rcases le_or_gt r 1 with h1 | h1
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have : r ^ 3 ≤ 1 := pow_le_one₀ hr h1
    linarith
  · refine (gueEigLaw_tail_le hN (by linarith : (0 : ℝ) < r) (r ^ 2)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hrp : r ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1.le (by norm_num)
    have hexp : Real.exp (r ^ 3 / 4 + 3 * r / 4 - r * r ^ 2) ≤ Real.exp ((1 - r ^ 3) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg (r - 1), mul_nonneg (sq_nonneg (r - 1)) (by linarith : (0 : ℝ) ≤ r + 2)]
    calc r ^ (-(3 / 2 : ℝ)) * Real.exp (r ^ 3 / 4 + 3 * r / 4 - r * r ^ 2)
        ≤ 1 * Real.exp ((1 - r ^ 3) / 2) :=
          mul_le_mul hrp hexp (Real.exp_pos _).le zero_le_one
      _ = Real.exp ((1 - r ^ 3) / 2) := one_mul _

/-- **Ledoux–Rider upper tail** in the paper's form: for `x ≥ 0`,
`P(λ_max ≥ 2√N + N^{-1/6} x) ≤ e^{1/2} e^{-x^{3/2}/2}` (here `x^{3/2} = (√x)³`). -/
theorem gueEigLaw_tail_le_sqrt {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    gueEigLaw N (tailSet N x)
      ≤ ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-(√x ^ 3) / 2)) := by
  have h := gueEigLaw_tail_le_cube hN (Real.sqrt_nonneg x)
  rw [Real.sq_sqrt hx] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [← Real.exp_add]
  ring_nf

/-! ### Higher moments: eq. (momentbound) -/

/-- `(Σ y_i)^r / r! ≤ ∏_i Σ_{k ≤ q} y_i^k / k!` for `y ≥ 0` and `r ≤ q`. -/
theorem pow_sum_div_factorial_le_prod {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    (hy : ∀ i, 0 ≤ y i) (q : ℕ) :
    ∀ r ≤ q, (∑ i ∈ s, y i) ^ r / (r ! : ℝ)
      ≤ ∏ i ∈ s, ∑ k ∈ range (q + 1), y i ^ k / (k ! : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r _
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · simp [zero_pow hr.ne']
  | insert a s ha ih =>
    intro r hr
    rw [Finset.sum_insert ha, Finset.prod_insert ha, add_pow]
    set P := ∏ i ∈ s, ∑ k ∈ range (q + 1), y i ^ k / (k ! : ℝ)
    have hP : 0 ≤ P := Finset.prod_nonneg fun i _ =>
      Finset.sum_nonneg fun k _ => div_nonneg (pow_nonneg (hy i) _) (by positivity)
    rw [Finset.sum_div]
    calc ∑ m ∈ range (r + 1), y a ^ m * (∑ i ∈ s, y i) ^ (r - m) * (r.choose m : ℝ) / (r ! : ℝ)
        = ∑ m ∈ range (r + 1), y a ^ m / (m ! : ℝ) *
            ((∑ i ∈ s, y i) ^ (r - m) / ((r - m) ! : ℝ)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hc : (r.choose m : ℝ) * (m ! : ℝ) * ((r - m) ! : ℝ) = (r ! : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmr
          have h1 : (m ! : ℝ) ≠ 0 := by positivity
          have h2 : ((r - m) ! : ℝ) ≠ 0 := by positivity
          have h3 : (r.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmr).ne'
          rw [← hc]
          field_simp
      _ ≤ ∑ m ∈ range (r + 1), y a ^ m / (m ! : ℝ) * P := by
          refine Finset.sum_le_sum fun m hm => ?_
          refine mul_le_mul_of_nonneg_left (ih (r - m) (le_trans (Nat.sub_le r m) hr)) ?_
          exact div_nonneg (pow_nonneg (hy a) _) (by positivity)
      _ = (∑ m ∈ range (r + 1), y a ^ m / (m ! : ℝ)) * P := by rw [Finset.sum_mul]
      _ ≤ (∑ k ∈ range (q + 1), y a ^ k / (k ! : ℝ)) * P := by
          refine mul_le_mul_of_nonneg_right ?_ hP
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.mpr (by omega)) fun k _ _ => ?_
          exact div_nonneg (pow_nonneg (hy a) _) (by positivity)

/-- The weight `h_θ(X) = Σ_{k<q} (θ w(X))^{k+1}/(k+1)!` with `w` the edge weight. -/
def momentWeight (N : ℕ) (σ θ : ℝ) (q : ℕ) (X : ℝ) : ℝ :=
  ∑ k ∈ range q, (θ * edgeWeight N σ X) ^ (k + 1) / ((k + 1) ! : ℝ)

theorem momentWeight_nonneg (N : ℕ) (σ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (q : ℕ) (X : ℝ) :
    0 ≤ momentWeight N σ θ q X :=
  Finset.sum_nonneg fun k _ =>
    div_nonneg (pow_nonneg (mul_nonneg hθ (edgeWeight_pos N σ X).le) _) (by positivity)

theorem momentWeight_eq (N : ℕ) (σ θ : ℝ) (q : ℕ) (X : ℝ) :
    momentWeight N σ θ q X =
      ∑ k ∈ range q, θ ^ (k + 1) / ((k + 1) ! : ℝ) * edgeWeight N ((k + 1 : ℕ) * σ) X := by
  unfold momentWeight
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, edgeWeight_pow]
  ring

theorem integrable_mul_momentWeight (N : ℕ) (σ θ : ℝ) (q : ℕ) (a b : ℕ) :
    Integrable (fun X => gueHermiteFun a X * gueHermiteFun b X * momentWeight N σ θ q X) := by
  simp_rw [momentWeight_eq, Finset.mul_sum]
  exact integrable_finsetSum _ fun k _ =>
    integrable_mul_edgeWeight a b N _ (θ ^ (k + 1) / ((k + 1) ! : ℝ))

/-- Pointwise: `θ^q Z_σ^q ≤ q! ∏_b (1 + h_θ(x_b))`. -/
theorem pow_edgeTrace_le_prod (N : ℕ) (σ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (q : ℕ) (x : Fin N → ℝ) :
    θ ^ q * edgeTrace N σ x ^ q ≤ (q ! : ℝ) * ∏ b, (1 + momentWeight N σ θ q (x b)) := by
  have h := pow_sum_div_factorial_le_prod Finset.univ (fun b => θ * edgeWeight N σ (x b))
    (fun b => mul_nonneg hθ (edgeWeight_pos N σ _).le) q q le_rfl
  have e1 : (∑ b, θ * edgeWeight N σ (x b)) ^ q = θ ^ q * edgeTrace N σ x ^ q := by
    rw [← Finset.mul_sum, mul_pow]; rfl
  have e2 : ∀ b, ∑ k ∈ range (q + 1), (θ * edgeWeight N σ (x b)) ^ k / (k ! : ℝ)
      = 1 + momentWeight N σ θ q (x b) := by
    intro b
    rw [Finset.sum_range_succ', momentWeight]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  simp_rw [e1, e2] at h
  have hq : (0 : ℝ) < q ! := by positivity
  rw [div_le_iff₀ hq] at h
  linarith

/-- **Moment bound eq. (momentbound)**: for `0 < σ ≤ 1` and every `q`, uniformly in `N`,
`⟨Z_σ^q⟩ ≤ q! e^e e^{q(q³+3q)/4} (σ^{-3/2})^q`, i.e. `⟨|Z_r(β)|^q⟩ ≤ C_q τ^{-3q/2}`. -/
theorem integral_gueEigDensity_mul_edgeTrace_pow_le (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (q : ℕ) :
    ∫ x, gueEigDensity N x * edgeTrace N σ x ^ q ∂(Measure.pi fun _ => volume)
      ≤ (q ! : ℝ) * Real.exp (Real.exp 1) * Real.exp (q * ((q : ℝ) ^ 3 / 4 + 3 * q / 4)) *
          (σ ^ (-(3 / 2 : ℝ))) ^ q := by
  set A := σ ^ (-(3 / 2 : ℝ)) * Real.exp ((q : ℝ) ^ 3 / 4 + 3 * q / 4) with hA
  have hσp : 1 ≤ σ ^ (-(3 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ hσ1 (by norm_num)
  have hA1 : 1 ≤ A := by
    rw [hA]
    have : 1 ≤ Real.exp ((q : ℝ) ^ 3 / 4 + 3 * q / 4) := Real.one_le_exp (by positivity)
    nlinarith
  have hA0 : 0 < A := by linarith
  set θ := A⁻¹ with hθ
  have hθ0 : 0 < θ := inv_pos.mpr hA0
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ hA1
  -- each edge MGF up to order q is at most A
  have hk : ∀ k ∈ range q, ∑ a : Fin N, ∫ X, gueψ N a X ^ 2 * edgeWeight N ((k + 1 : ℕ) * σ) X
      ≤ A := by
    intro k hk
    have hkq : ((k + 1 : ℕ) : ℝ) ≤ q := by
      have := Finset.mem_range.mp hk; exact_mod_cast Nat.succ_le_of_lt this
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
    have hσk : 0 < ((k + 1 : ℕ) : ℝ) * σ := by positivity
    refine (sum_gueψ_sq_edgeWeight_le N hσk).trans ?_
    rw [hA]
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    · exact Real.rpow_le_rpow_of_nonpos hσ (le_mul_of_one_le_left hσ.le hk1) (by norm_num)
    · have h1 : ((k + 1 : ℕ) : ℝ) * σ ≤ q := by nlinarith
      have h2 : (((k + 1 : ℕ) : ℝ) * σ) ^ 3 ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ hσk.le h1 3
      linarith
  -- trace of the overlap matrix
  have htr : ∑ a : Fin N, ∫ X, gueψ N a X ^ 2 * momentWeight N σ θ q X ≤ Real.exp 1 := by
    have e : ∀ a : Fin N, ∫ X, gueψ N a X ^ 2 * momentWeight N σ θ q X
        = ∑ k ∈ range q, θ ^ (k + 1) / ((k + 1) ! : ℝ) *
            ∫ X, gueψ N a X ^ 2 * edgeWeight N ((k + 1 : ℕ) * σ) X := by
      intro a
      simp_rw [momentWeight_eq, Finset.mul_sum]
      rw [integral_finsetSum _ fun k _ => (integrable_mul_edgeWeight a a N _
        (θ ^ (k + 1) / ((k + 1) ! : ℝ))).congr (ae_of_all _ fun X => by simp only [gueψ]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← integral_const_mul]
      congr 1; funext X; ring
    simp_rw [e]
    rw [Finset.sum_comm]
    calc ∑ k ∈ range q, ∑ a : Fin N, θ ^ (k + 1) / ((k + 1) ! : ℝ) *
          ∫ X, gueψ N a X ^ 2 * edgeWeight N ((k + 1 : ℕ) * σ) X
        = ∑ k ∈ range q, θ ^ (k + 1) / ((k + 1) ! : ℝ) *
          ∑ a : Fin N, ∫ X, gueψ N a X ^ 2 * edgeWeight N ((k + 1 : ℕ) * σ) X := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ range q, θ ^ (k + 1) / ((k + 1) ! : ℝ) * A :=
          Finset.sum_le_sum fun k hk' => mul_le_mul_of_nonneg_left (hk k hk') (by positivity)
      _ = A * ∑ k ∈ range q, θ ^ (k + 1) / ((k + 1) ! : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ A * (Real.exp θ - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hA0.le
          have := Real.sum_le_exp_of_nonneg hθ0.le (q + 1)
          rw [Finset.sum_range_succ'] at this
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at this
          linarith
      _ ≤ A * (θ * Real.exp θ) :=
          mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp θ) hA0.le
      _ = Real.exp θ := by rw [hθ, ← mul_assoc, mul_inv_cancel₀ hA0.ne', one_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hθ1
  -- integrate the pointwise bound
  have hH : ∀ a b : Fin N, Integrable (fun X => gueψ N a X * gueψ N b X * momentWeight N σ θ q X) :=
    fun a b => integrable_mul_momentWeight N σ θ q a b
  have hprod := integral_detDensity_mul_prod_le (gueψ N) (gueψ_integrable N) (gueψ_orth N)
    (momentWeight N σ θ q) (momentWeight_nonneg N σ hθ0.le q) hH
  have hint := integrable_detDensity_mul_prod (gueψ N) (gueψ_integrable N) _ hH
  simp_rw [gueEigDensity_eq]
  have hle : ∀ x, detDensity (gueψ N) x * edgeTrace N σ x ^ q
      ≤ (q ! : ℝ) * A ^ q * (detDensity (gueψ N) x * ∏ b, (1 + momentWeight N σ θ q (x b))) := by
    intro x
    have h := pow_edgeTrace_le_prod N σ hθ0.le q x
    have hp := detDensity_nonneg (gueψ N) x
    have hAq : A ^ q * θ ^ q = 1 := by rw [← mul_pow, hθ, mul_inv_cancel₀ hA0.ne', one_pow]
    calc detDensity (gueψ N) x * edgeTrace N σ x ^ q
        = A ^ q * (detDensity (gueψ N) x * (θ ^ q * edgeTrace N σ x ^ q)) := by
          linear_combination (detDensity (gueψ N) x * edgeTrace N σ x ^ q) * (-hAq)
      _ ≤ A ^ q * (detDensity (gueψ N) x * ((q ! : ℝ) * ∏ b, (1 + momentWeight N σ θ q (x b)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hp) (by positivity)
      _ = (q ! : ℝ) * A ^ q * (detDensity (gueψ N) x * ∏ b, (1 + momentWeight N σ θ q (x b))) := by
          ring
  have hintq : Integrable (fun x => detDensity (gueψ N) x * edgeTrace N σ x ^ q)
      (Measure.pi fun _ => volume) := by
    refine (hint.const_mul ((q ! : ℝ) * A ^ q)).mono'
      ((measurable_detDensity (gueψ N) (gueψ_measurable N)).mul
        ((measurable_edgeTrace N σ).pow_const q)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (detDensity_nonneg _ x)
      (pow_nonneg (edgeTrace_nonneg N σ x) q))]
    exact hle x
  calc ∫ x, detDensity (gueψ N) x * edgeTrace N σ x ^ q ∂(Measure.pi fun _ => volume)
      ≤ ∫ x, (q ! : ℝ) * A ^ q * (detDensity (gueψ N) x * ∏ b, (1 + momentWeight N σ θ q (x b)))
          ∂(Measure.pi fun _ => volume) :=
        integral_mono hintq (hint.const_mul _) hle
    _ = (q ! : ℝ) * A ^ q * ∫ x, detDensity (gueψ N) x * ∏ b, (1 + momentWeight N σ θ q (x b))
          ∂(Measure.pi fun _ => volume) := integral_const_mul _ _
    _ ≤ (q ! : ℝ) * A ^ q * Real.exp (Real.exp 1) := by
        refine mul_le_mul_of_nonneg_left (hprod.trans (Real.exp_le_exp.mpr ?_)) (by positivity)
        exact htr
    _ = (q ! : ℝ) * Real.exp (Real.exp 1) * Real.exp (q * ((q : ℝ) ^ 3 / 4 + 3 * q / 4)) *
          (σ ^ (-(3 / 2 : ℝ))) ^ q := by
        rw [hA, mul_pow, ← Real.exp_nat_mul]
        ring

end

end MellinAveraging.EdgeBounds

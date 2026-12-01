import MellinAveraging.Defect.Cov.SupBounds

/-!
# Truncated thermal traces and the tail comparison (App. A.2, "restricting to `J_u`")

App. A.2 restricts the thermal integrals to `x ≤ D u^{2/3} log u` (edge units) and absorbs the
discarded tails, which are `O(L^{-Q})`. Here:

* `tw N σ x₀ = edgeWeight N σ · 1_{X ≤ X₀}`, `X₀ = 2√N + N^{-1/6} x₀`: a **bounded** thermal weight
  (`tw ≤ e^{σ x₀}`), so the cited correlation identities (bounded test functions) apply to it
  directly; `∫ tw = e^{σ x₀}/(σ N^{1/6})` (`integral_tw`).
* `tTrace N σ x₀ y = ∑_b tw(y_b) ≤ edgeTrace N σ y`, with equality unless some eigenvalue lies in
  the tail `tailSet N x₀` (`tTrace_eq_of_not_mem`).
* `abs_cov_sub_cov_le`: if `0 ≤ X' ≤ X`, `0 ≤ Y' ≤ Y` and `(X', Y') = (X, Y)` off a set `T`, then
  for every `ε > 0`
  `|Cov(X,Y) - Cov(X',Y')| ≤ ½(ε E(XY)² + P(T)/ε) + ½(ε EX² + P(T)/ε) EY + EX ½(ε EY² + P(T)/ε)`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open MellinAveraging.Literature

noncomputable section

namespace MellinAveraging.Defect.Cov

/-! ## Truncated weights -/

/-- The cutoff `X₀ = 2√N + N^{-1/6} x₀` (edge coordinate `x₀`). -/
def cutoff (N : ℕ) (x₀ : ℝ) : ℝ := Hermite.paperEdgePoint N x₀

/-- The truncated thermal weight `edgeWeight N σ · 1_{(-∞, X₀]}`. -/
def tw (N : ℕ) (σ x₀ : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Iic (cutoff N x₀)) (EdgeBounds.edgeWeight N σ)

/-- The truncated thermal trace `∑_b tw(y_b)`. -/
def tTrace (N : ℕ) (σ x₀ : ℝ) (y : Fin N → ℝ) : ℝ := ∑ b, tw N σ x₀ (y b)

lemma tw_nonneg (N : ℕ) (σ x₀ X : ℝ) : 0 ≤ tw N σ x₀ X :=
  Set.indicator_nonneg (fun _ _ => (EdgeBounds.edgeWeight_pos _ _ _).le) _

lemma tw_le_edgeWeight (N : ℕ) (σ x₀ X : ℝ) : tw N σ x₀ X ≤ EdgeBounds.edgeWeight N σ X :=
  Set.indicator_le_self' (fun _ _ => (EdgeBounds.edgeWeight_pos _ _ _).le) X

lemma measurable_tw (N : ℕ) (σ x₀ : ℝ) : Measurable (tw N σ x₀) :=
  (EdgeBounds.continuous_edgeWeight N σ).measurable.indicator measurableSet_Iic

/-- `N^{1/6} (X₀ - 2√N) = x₀`. -/
lemma rpow_mul_cutoff_sub {N : ℕ} (hN : 1 ≤ N) (x₀ : ℝ) :
    (N : ℝ) ^ (1 / 6 : ℝ) * (cutoff N x₀ - 2 * √(N : ℝ)) = x₀ := by
  unfold cutoff Hermite.paperEdgePoint
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have : (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) = 1 := by
    rw [← Real.rpow_add hN0]; norm_num
  calc (N : ℝ) ^ (1 / 6 : ℝ) * (2 * √(N : ℝ) + (N : ℝ) ^ (-(1 / 6 : ℝ)) * x₀ - 2 * √(N : ℝ))
      = ((N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ))) * x₀ := by ring
    _ = x₀ := by rw [this, one_mul]

/-- The truncated weight is bounded by `e^{σ x₀}`. -/
lemma tw_le_exp {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 ≤ σ) (x₀ X : ℝ) :
    tw N σ x₀ X ≤ Real.exp (σ * x₀) := by
  unfold tw
  by_cases hX : X ∈ Set.Iic (cutoff N x₀)
  · rw [Set.indicator_of_mem hX]
    unfold EdgeBounds.edgeWeight
    apply Real.exp_le_exp.2
    have h := rpow_mul_cutoff_sub hN x₀
    have hX' : X ≤ cutoff N x₀ := hX
    have h6 : 0 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by positivity
    calc σ * (N : ℝ) ^ (1 / 6 : ℝ) * (X - 2 * √(N : ℝ))
        ≤ σ * (N : ℝ) ^ (1 / 6 : ℝ) * (cutoff N x₀ - 2 * √(N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = σ * x₀ := by rw [mul_assoc, h]
  · rw [Set.indicator_of_notMem hX]; exact (Real.exp_pos _).le

lemma isBoundedFun_tw {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 ≤ σ) (x₀ : ℝ) :
    IsBoundedFun (tw N σ x₀) :=
  ⟨Real.exp (σ * x₀), fun X => by
    rw [abs_of_nonneg (tw_nonneg _ _ _ _)]; exact tw_le_exp hN hσ x₀ X⟩

/-- `∫ tw = e^{σ x₀} / (σ N^{1/6})`. -/
lemma integral_tw {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) (x₀ : ℝ) :
    ∫ X, tw N σ x₀ X = Real.exp (σ * x₀) / (σ * (N : ℝ) ^ (1 / 6 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 < σ * (N : ℝ) ^ (1 / 6 : ℝ) := by positivity
  unfold tw
  rw [integral_indicator measurableSet_Iic]
  have e : ∀ X, EdgeBounds.edgeWeight N σ X = Real.exp (-(2 * √(N : ℝ) * (σ * (N : ℝ) ^ (1 / 6 : ℝ))))
      * Real.exp ((σ * (N : ℝ) ^ (1 / 6 : ℝ)) * X) := EdgeBounds.edgeWeight_eq N σ
  simp_rw [e]
  rw [integral_const_mul, integral_exp_mul_Iic ha, mul_div_assoc', ← Real.exp_add]
  congr 2
  have h := rpow_mul_cutoff_sub hN x₀
  calc -(2 * √(N : ℝ) * (σ * (N : ℝ) ^ (1 / 6 : ℝ))) + σ * (N : ℝ) ^ (1 / 6 : ℝ) * cutoff N x₀
      = σ * ((N : ℝ) ^ (1 / 6 : ℝ) * (cutoff N x₀ - 2 * √(N : ℝ))) := by ring
    _ = σ * x₀ := by rw [h]

lemma integrable_tw {N : ℕ} {σ : ℝ} (hσ : 0 < σ) (hN : 1 ≤ N) (x₀ : ℝ) :
    Integrable (tw N σ x₀) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 < σ * (N : ℝ) ^ (1 / 6 : ℝ) := by positivity
  unfold tw
  rw [integrable_indicator_iff measurableSet_Iic]
  have e : EdgeBounds.edgeWeight N σ = fun X =>
      Real.exp (-(2 * √(N : ℝ) * (σ * (N : ℝ) ^ (1 / 6 : ℝ))))
        * Real.exp ((σ * (N : ℝ) ^ (1 / 6 : ℝ)) * X) := funext (EdgeBounds.edgeWeight_eq N σ)
  rw [e]
  exact (integrableOn_exp_mul_Iic ha _).const_mul _

lemma integrable_tw_mul_gueKernel (N : ℕ) (σ x₀ : ℝ) :
    Integrable (fun X => tw N σ x₀ X * Hermite.gueKernel N X X) := by
  refine (Minors.integrable_gueKernel_edgeWeight N σ).mono
    ((measurable_tw N σ x₀).mul ?_).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  · exact (Minors.measurable_diagEnv N)
  · have hK : 0 ≤ Hermite.gueKernel N X X := Minors.diagEnv_nonneg N X
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tw_nonneg _ _ _ _) hK),
      abs_of_nonneg (mul_nonneg hK (EdgeBounds.edgeWeight_pos _ _ _).le), mul_comm]
    exact mul_le_mul_of_nonneg_left (tw_le_edgeWeight _ _ _ _) hK

lemma integral_tw_mul_gueKernel_le (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (x₀ : ℝ) :
    ∫ X, tw N σ x₀ X * Hermite.gueKernel N X X
      ≤ σ ^ (-(3 / 2 : ℝ)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4) := by
  refine le_trans (integral_mono (integrable_tw_mul_gueKernel N σ x₀)
    (Minors.integrable_gueKernel_edgeWeight N σ) fun X => ?_)
    (EdgeBounds.integral_gueKernel_edgeWeight_le N hσ)
  have hK : 0 ≤ Hermite.gueKernel N X X := Minors.diagEnv_nonneg N X
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (tw_le_edgeWeight _ _ _ _) hK

/-! ## Truncated traces -/

lemma tTrace_nonneg (N : ℕ) (σ x₀ : ℝ) (y : Fin N → ℝ) : 0 ≤ tTrace N σ x₀ y :=
  sum_nonneg fun _ _ => tw_nonneg _ _ _ _

lemma tTrace_le_edgeTrace (N : ℕ) (σ x₀ : ℝ) (y : Fin N → ℝ) :
    tTrace N σ x₀ y ≤ EdgeBounds.edgeTrace N σ y :=
  sum_le_sum fun _ _ => tw_le_edgeWeight _ _ _ _

lemma measurable_tTrace (N : ℕ) (σ x₀ : ℝ) : Measurable (tTrace N σ x₀) :=
  Finset.measurable_sum _ fun b _ => (measurable_tw N σ x₀).comp (measurable_pi_apply b)

lemma tTrace_le {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 ≤ σ) (x₀ : ℝ) (y : Fin N → ℝ) :
    tTrace N σ x₀ y ≤ N * Real.exp (σ * x₀) := by
  unfold tTrace
  calc ∑ b, tw N σ x₀ (y b) ≤ ∑ _b : Fin N, Real.exp (σ * x₀) :=
        sum_le_sum fun b _ => tw_le_exp hN hσ x₀ _
    _ = N * Real.exp (σ * x₀) := by simp

/-- Off the tail event the truncated trace is the trace. -/
lemma tTrace_eq_of_not_mem {N : ℕ} (σ x₀ : ℝ) {y : Fin N → ℝ}
    (hy : y ∉ EdgeBounds.tailSet N x₀) : tTrace N σ x₀ y = EdgeBounds.edgeTrace N σ y := by
  unfold tTrace EdgeBounds.edgeTrace
  refine sum_congr rfl fun b _ => ?_
  unfold tw
  rw [Set.indicator_of_mem]
  show y b ≤ cutoff N x₀
  by_contra h
  push Not at h
  exact hy ⟨b, h.le⟩

/-! ## The tail comparison for covariances -/

section TailCov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `Z 1_T ≤ ½ (ε Z² + 1_T/ε)` for `Z ≥ 0`, `ε > 0`. -/
lemma indicator_le_amgm {Z : Ω → ℝ} {T : Set Ω} {ε : ℝ} (hε : 0 < ε) (ω : Ω) :
    T.indicator Z ω ≤ (ε * Z ω ^ 2 + T.indicator (fun _ => (1 : ℝ)) ω / ε) / 2 := by
  by_cases hω : ω ∈ T
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
    have h := sq_nonneg (ε * Z ω - 1)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : ε * (ε * Z ω ^ 2 + 1 / ε) = (ε * Z ω) ^ 2 + 1 := by field_simp
    nlinarith [this]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    have := sq_nonneg (Z ω)
    positivity

/-- `E[Z 1_T] ≤ ½(ε E Z² + P(T)/ε)` for `Z ≥ 0` in `L²`. -/
lemma integral_indicator_le_amgm [IsProbabilityMeasure P] {Z : Ω → ℝ} {T : Set Ω}
    (hT : MeasurableSet T) (hZ : MemLp Z 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, T.indicator Z ω ∂P ≤ (ε * ∫ ω, Z ω ^ 2 ∂P + P.real T / ε) / 2 := by
  have hZ1 : Integrable Z P := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω => Z ω ^ 2) P := hZ.integrable_sq
  have hI : Integrable (fun ω => (ε * Z ω ^ 2 + T.indicator (fun _ => (1 : ℝ)) ω / ε) / 2) P :=
    ((hZ2.const_mul ε).add ((integrable_const (1 : ℝ)).indicator hT |>.div_const ε)).div_const 2
  calc ∫ ω, T.indicator Z ω ∂P
      ≤ ∫ ω, (ε * Z ω ^ 2 + T.indicator (fun _ => (1 : ℝ)) ω / ε) / 2 ∂P :=
        integral_mono (hZ1.indicator hT) hI fun ω => indicator_le_amgm hε ω
    _ = (ε * ∫ ω, Z ω ^ 2 ∂P + P.real T / ε) / 2 := by
        rw [integral_div, integral_add (hZ2.const_mul ε)
          (((integrable_const (1 : ℝ)).indicator hT).div_const ε), integral_const_mul,
          integral_div]
        congr 3
        exact integral_indicator_one hT

/-- **Tail comparison of covariances.** -/
theorem abs_cov_sub_cov_le [IsProbabilityMeasure P] {X X' Y Y' : Ω → ℝ} {T : Set Ω}
    (hT : MeasurableSet T) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : MemLp (X * Y) 2 P)
    (hX' : MemLp X' 2 P) (hY' : MemLp Y' 2 P)
    (hX0 : ∀ ω, 0 ≤ X' ω) (hXX : ∀ ω, X' ω ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y' ω) (hYY : ∀ ω, Y' ω ≤ Y ω)
    (hoff : ∀ ω, ω ∉ T → X' ω = X ω ∧ Y' ω = Y ω) {ε : ℝ} (hε : 0 < ε) :
    |cov[X, Y; P] - cov[X', Y'; P]|
      ≤ (ε * ∫ ω, (X ω * Y ω) ^ 2 ∂P + P.real T / ε) / 2
        + (ε * ∫ ω, X ω ^ 2 ∂P + P.real T / ε) / 2 * ∫ ω, Y ω ∂P
        + (∫ ω, X ω ∂P) * ((ε * ∫ ω, Y ω ^ 2 ∂P + P.real T / ε) / 2) := by
  rw [covariance_eq_sub hX hY, covariance_eq_sub hX' hY']
  have iXY := hX.integrable_mul hY
  have iXY' := hX'.integrable_mul hY'
  have iX := hX.integrable one_le_two
  have iY := hY.integrable one_le_two
  have iX' := hX'.integrable one_le_two
  have iY' := hY'.integrable one_le_two
  -- the three differences
  have d1 : ∀ ω, 0 ≤ (X * Y) ω - (X' * Y') ω ∧
      (X * Y) ω - (X' * Y') ω ≤ T.indicator (X * Y) ω := by
    intro ω
    simp only [Pi.mul_apply]
    have h1 : X' ω * Y' ω ≤ X ω * Y ω :=
      mul_le_mul (hXX ω) (hYY ω) (hY0 ω) ((hX0 ω).trans (hXX ω))
    refine ⟨by linarith, ?_⟩
    by_cases hω : ω ∈ T
    · rw [Set.indicator_of_mem hω]
      have := mul_nonneg (hX0 ω) (hY0 ω)
      simp only [Pi.mul_apply]; linarith
    · rw [Set.indicator_of_notMem hω, (hoff ω hω).1, (hoff ω hω).2]; simp
  have d2 : ∀ ω, 0 ≤ X ω - X' ω ∧ X ω - X' ω ≤ T.indicator X ω := by
    intro ω
    refine ⟨by linarith [hXX ω], ?_⟩
    by_cases hω : ω ∈ T
    · rw [Set.indicator_of_mem hω]; linarith [hX0 ω]
    · rw [Set.indicator_of_notMem hω, (hoff ω hω).1]; simp
  have d3 : ∀ ω, 0 ≤ Y ω - Y' ω ∧ Y ω - Y' ω ≤ T.indicator Y ω := by
    intro ω
    refine ⟨by linarith [hYY ω], ?_⟩
    by_cases hω : ω ∈ T
    · rw [Set.indicator_of_mem hω]; linarith [hY0 ω]
    · rw [Set.indicator_of_notMem hω, (hoff ω hω).2]; simp
  have hXYn : 0 ≤ ∫ ω, X ω * Y ω ∂P := integral_nonneg fun ω =>
    mul_nonneg ((hX0 ω).trans (hXX ω)) ((hY0 ω).trans (hYY ω))
  -- integrals of the differences
  have e1 : P[X * Y] - P[X' * Y'] = ∫ ω, ((X * Y) ω - (X' * Y') ω) ∂P :=
    (integral_sub iXY iXY').symm
  have e2 : P[X] - P[X'] = ∫ ω, (X ω - X' ω) ∂P := (integral_sub iX iX').symm
  have e3 : P[Y] - P[Y'] = ∫ ω, (Y ω - Y' ω) ∂P := (integral_sub iY iY').symm
  have b1 : 0 ≤ P[X * Y] - P[X' * Y'] ∧
      P[X * Y] - P[X' * Y'] ≤ (ε * ∫ ω, (X ω * Y ω) ^ 2 ∂P + P.real T / ε) / 2 := by
    rw [e1]
    refine ⟨integral_nonneg fun ω => (d1 ω).1, ?_⟩
    refine (integral_mono (iXY.sub iXY') (iXY.indicator hT) fun ω => (d1 ω).2).trans ?_
    have := integral_indicator_le_amgm hT hXY hε
    simpa only [Pi.mul_apply] using this
  have b2 : 0 ≤ P[X] - P[X'] ∧ P[X] - P[X'] ≤ (ε * ∫ ω, X ω ^ 2 ∂P + P.real T / ε) / 2 := by
    rw [e2]
    exact ⟨integral_nonneg fun ω => (d2 ω).1,
      (integral_mono (iX.sub iX') (iX.indicator hT) fun ω => (d2 ω).2).trans
        (integral_indicator_le_amgm hT hX hε)⟩
  have b3 : 0 ≤ P[Y] - P[Y'] ∧ P[Y] - P[Y'] ≤ (ε * ∫ ω, Y ω ^ 2 ∂P + P.real T / ε) / 2 := by
    rw [e3]
    exact ⟨integral_nonneg fun ω => (d3 ω).1,
      (integral_mono (iY.sub iY') (iY.indicator hT) fun ω => (d3 ω).2).trans
        (integral_indicator_le_amgm hT hY hε)⟩
  have hX'0 : 0 ≤ P[X'] := integral_nonneg hX0
  have hY0' : 0 ≤ P[Y] := integral_nonneg fun ω => (hY0 ω).trans (hYY ω)
  have hXX' : P[X'] ≤ P[X] := by linarith [b2.1]
  -- assemble
  have hprod : P[X] * P[Y] - P[X'] * P[Y'] = (P[X] - P[X']) * P[Y] + P[X'] * (P[Y] - P[Y']) := by
    ring
  have hp0 : 0 ≤ P[X] * P[Y] - P[X'] * P[Y'] := by
    rw [hprod]; have := b2.1; have := b3.1; positivity
  have hp1 : P[X] * P[Y] - P[X'] * P[Y'] ≤ (ε * ∫ ω, X ω ^ 2 ∂P + P.real T / ε) / 2 * P[Y]
      + P[X] * ((ε * ∫ ω, Y ω ^ 2 ∂P + P.real T / ε) / 2) := by
    rw [hprod]
    have h1 := mul_le_mul_of_nonneg_right b2.2 hY0'
    have h2 : P[X'] * (P[Y] - P[Y']) ≤ P[X] * ((ε * ∫ ω, Y ω ^ 2 ∂P + P.real T / ε) / 2) :=
      mul_le_mul hXX' b3.2 b3.1 (hX'0.trans hXX')
    linarith
  have hq0 : 0 ≤ (ε * ∫ ω, X ω ^ 2 ∂P + P.real T / ε) / 2 * P[Y]
      + P[X] * ((ε * ∫ ω, Y ω ^ 2 ∂P + P.real T / ε) / 2) := hp0.trans hp1
  rw [abs_le]
  constructor <;> nlinarith [b1.1, b1.2]

end TailCov

end MellinAveraging.Defect.Cov

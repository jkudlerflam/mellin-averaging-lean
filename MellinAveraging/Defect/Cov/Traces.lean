import MellinAveraging.Defect.Cov.FarBound
import MellinAveraging.Defect.Cov.KMu
import MellinAveraging.Defect.Cov.Assembly
import MellinAveraging.Main

/-!
# Thermal traces of the array: moments, tails and the truncation level

`Zt ev β N ω = Z_N(β) = edgeTrace N (paperTau β N) (ev N ω)` (`= gueThermalProduct ev ![β] ω N`).

* `moment8`: `E Z_N(β)^8 ≤ A (2 + u_N)^p` for all `N` (eq. (A.2), from
  `Main.moment_gueThermalProduct`);
* pointwise AM–GM inequalities and `L²` membership of the products of traces;
* `x0 L = (16 u_L)^{2/3}`: the truncation level (edge units), `J_u` of App. A.1. The tail of any
  corner is `P(λ_max ≥ X₀) ≤ e^{1/2} e^{-8 u_L} ≤ e^{1/2} L^{-8}` (`tail_le`), while
  `σ_N x₀ ≤ 16 β` for `u_L ≤ 2 u_N` (`paperTau_mul_x0_le`), so truncation costs only constants;
* `integral_tw_envM_le`: `∫ tw · envM ≤ C(β) (2 + u_N)`;
* `abs_cov_sub_cov_le_M`: the tail comparison with uniform moment bounds.
-/

open MeasureTheory ProbabilityTheory Finset Real
open MellinAveraging.Literature MellinAveraging.Minors

noncomputable section

namespace MellinAveraging.Defect.Cov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The thermal trace `Z_N(β)` of the corner of rank `N`. -/
def Zt (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (β : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  EdgeBounds.edgeTrace N (EdgeBounds.paperTau β N) (ev N ω)

lemma gueThermalProduct_one (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (β : ℝ) (ω : Ω) (N : ℕ) :
    gueThermalProduct ev (fun _ : Fin 1 => β) ω N = Zt ev β N ω := by
  rw [gueThermalProduct_eq]; simp [Zt]

lemma Zt_nonneg (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (β : ℝ) (N : ℕ) (ω : Ω) : 0 ≤ Zt ev β N ω :=
  EdgeBounds.edgeTrace_nonneg _ _ _

lemma measurable_Zt {ev : (L : ℕ) → Ω → (Fin L → ℝ)} (hev : ∀ L, Measurable (ev L)) (β : ℝ)
    (N : ℕ) : Measurable (Zt ev β N) :=
  (EdgeBounds.measurable_edgeTrace N _).comp (hev N)

/-! ## Moments -/

/-- **eq. (A.2) at order 8.** -/
theorem moment8 [IsProbabilityMeasure P] (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) {β : ℝ}
    (hβ : 0 < β) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ N : ℕ, ∫ ω, Zt ev β N ω ^ 8 ∂P ≤ A * (2 + Real.logb 2 N) ^ p := by
  obtain ⟨A₁, p₁, h⟩ := moment_gueThermalProduct ev hev hlaw (fun _ : Fin 4 => β) (fun _ => hβ)
  refine ⟨max A₁ 0, p₁, le_max_right _ _, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : ∀ ω, Zt ev β 0 ω = 0 := fun ω => by simp [Zt, EdgeBounds.edgeTrace]
    simp only [this]
    have := EdgeBounds.logb_two_nonneg 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  · have e : ∀ ω, (gueThermalProduct ev (fun _ : Fin 4 => β) ω N) ^ 2 = Zt ev β N ω ^ 8 := by
      intro ω; rw [gueThermalProduct_eq]; simp only [Fin.prod_univ_four]; simp only [Zt]; ring
    have h1 := h N hN
    simp only [Pi.pow_apply, e] at h1
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (by have := EdgeBounds.logb_two_nonneg N; linarith) _)

lemma integrable_Zt_pow [IsProbabilityMeasure P] {ev : (L : ℕ) → Ω → (Fin L → ℝ)}
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) (β : ℝ)
    (N q : ℕ) : Integrable (fun ω => Zt ev β N ω ^ q) P :=
  integrable_comp_ev ev hev hlaw N _ q

/-! ## Pointwise inequalities -/

lemma sq_le_one_add_pow8 {a : ℝ} : a ^ 2 ≤ 1 + a ^ 8 := by
  nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (a ^ 4 - 1), sq_nonneg a, sq_nonneg (a ^ 4)]

lemma le_one_add_sq {x : ℝ} : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]

lemma sq_mul_le_pow8 {a b : ℝ} : (a * b) ^ 2 ≤ 1 + a ^ 8 + b ^ 8 := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 4 - 1), sq_nonneg (b ^ 4 - 1),
    sq_nonneg (a ^ 2), sq_nonneg (b ^ 2)]

lemma sq_mul4_le_pow8 {a b c d : ℝ} :
    (a * b * c * d) ^ 2 ≤ a ^ 8 + b ^ 8 + c ^ 8 + d ^ 8 := by
  have h1 : (a * b * c * d) ^ 2 ≤ ((a ^ 2 * b ^ 2) ^ 2 + (c ^ 2 * d ^ 2) ^ 2) / 2 := by
    nlinarith [sq_nonneg (a ^ 2 * b ^ 2 - c ^ 2 * d ^ 2)]
  have h2 : (a ^ 2 * b ^ 2) ^ 2 ≤ (a ^ 8 + b ^ 8) / 2 := by nlinarith [sq_nonneg (a ^ 4 - b ^ 4)]
  have h3 : (c ^ 2 * d ^ 2) ^ 2 ≤ (c ^ 8 + d ^ 8) / 2 := by nlinarith [sq_nonneg (c ^ 4 - d ^ 4)]
  nlinarith [sq_nonneg (a ^ 4), sq_nonneg (b ^ 4), sq_nonneg (c ^ 4), sq_nonneg (d ^ 4)]

/-! ## `L²` membership -/

lemma memLp_two_of_sq_le [IsFiniteMeasure P] {X B : Ω → ℝ} (hm : AEStronglyMeasurable X P)
    (hB : Integrable B P) (h : ∀ ω, X ω ^ 2 ≤ B ω) : MemLp X 2 P :=
  (memLp_two_iff_integrable_sq hm).2 (hB.mono' (hm.pow 2) (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h ω))

/-! ## The truncation level -/

/-- The truncation level `x₀ = (16 u_L)^{2/3}` (edge units). -/
def x0 (L : ℕ) : ℝ := (16 * Real.logb 2 L) ^ ((2 : ℝ) / 3)

lemma x0_nonneg (L : ℕ) : 0 ≤ x0 L := by unfold x0; have := EdgeBounds.logb_two_nonneg L; positivity

lemma sqrt_x0_cube (L : ℕ) : √(x0 L) ^ 3 = 16 * Real.logb 2 L := by
  have h0 : 0 ≤ 16 * Real.logb 2 L := by have := EdgeBounds.logb_two_nonneg L; positivity
  unfold x0
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- `e^{-8 u_L} ≤ L^{-8}`. -/
lemma exp_neg_eight_logb_le {L : ℕ} (hL : 1 ≤ L) :
    Real.exp (-(√(x0 L) ^ 3) / 2) ≤ ((L : ℝ) ^ 8)⁻¹ := by
  rw [sqrt_x0_cube]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : Real.log L ≤ Real.logb 2 L := by
    rw [Real.logb, le_div_iff₀ hl20]; nlinarith
  rw [← Real.exp_log (pow_pos hL0 8), ← Real.exp_neg, Real.log_pow]
  apply Real.exp_le_exp.2
  push_cast
  linarith

/-- **Tail of one corner** (Ledoux–Rider type bound, proved in `EdgeBounds`). -/
lemma tail_le (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    P.real ((ev N) ⁻¹' EdgeBounds.tailSet N (x0 L)) ≤ Real.exp (1 / 2) * ((L : ℝ) ^ 8)⁻¹ := by
  have h := EdgeBounds.gueEigLaw_tail_le_sqrt (by omega : 0 < N) (x0_nonneg L)
  rw [← hlaw N, Measure.map_apply (hev N) (EdgeBounds.measurableSet_tailSet N _)] at h
  rw [measureReal_def]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_neg_eight_logb_le hL) (by positivity)

/-- `σ_N x₀ ≤ 16 β` when `u_L ≤ 2 u_N`. -/
lemma paperTau_mul_x0_le {β : ℝ} (hβ : 0 < β) {N L : ℕ} (hN : 2 ≤ N)
    (hNL : Real.logb 2 L ≤ 2 * Real.logb 2 N) :
    EdgeBounds.paperTau β N * x0 L ≤ 16 * β := by
  have huN : 1 ≤ Real.logb 2 N := EdgeBounds.one_le_logb_two hN
  have huL : 0 ≤ Real.logb 2 L := EdgeBounds.logb_two_nonneg L
  unfold EdgeBounds.paperTau x0
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  have h64 : 2 / Real.logb 2 N * (16 * Real.logb 2 L) ≤ 64 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have h16 : (64 : ℝ) ^ ((2 : ℝ) / 3) = 16 := by
    rw [show (64 : ℝ) = 4 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc β * (2 / Real.logb 2 N * (16 * Real.logb 2 L)) ^ ((2 : ℝ) / 3)
      ≤ β * (64 : ℝ) ^ ((2 : ℝ) / 3) := by
        gcongr
      _ = 16 * β := by rw [h16]; ring

/-! ## Truncated weights at the paper's temperatures -/

lemma bddNonneg_tw {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 ≤ σ) (x₀ : ℝ) : BddNonneg (tw N σ x₀) :=
  ⟨measurable_tw N σ x₀, tw_nonneg N σ x₀, Real.exp (σ * x₀), tw_le_exp hN hσ x₀⟩

lemma integrable_tw_envM {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) (x₀ : ℝ) :
    Integrable (fun X => tw N σ x₀ X * envM N X) := by
  have e : (fun X => tw N σ x₀ X * envM N X) = fun X =>
      tw N σ x₀ X * Hermite.gueKernel N X X + ((N : ℝ) ^ (1 / 6 : ℝ) * blkC) * tw N σ x₀ X := by
    funext X; unfold envM; ring
  rw [e]
  exact (integrable_tw_mul_gueKernel N σ x₀).add ((integrable_tw hσ hN x₀).const_mul _)

/-- The constant of `integral_tw_envM_le`. -/
def Cenv (β : ℝ) : ℝ :=
  β ^ (-(3 / 2 : ℝ)) * Real.exp (2 * β ^ 3 + 3 * β / 2) +
    blkC * Real.exp (16 * β) * (1 + β ^ (-(3 / 2 : ℝ)))

lemma Cenv_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ Cenv β := by
  unfold Cenv; have := blkC_pos; positivity

/-- `∫ tw · envM ≤ C(β) (2 + u_N)` at the paper's temperature, for `σ x₀ ≤ 16 β`. -/
lemma integral_tw_envM_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) {x₀ : ℝ}
    (hx : EdgeBounds.paperTau β N * x₀ ≤ 16 * β) :
    ∫ X, tw N (EdgeBounds.paperTau β N) x₀ X * envM N X ≤ Cenv β * (2 + Real.logb 2 N) := by
  have hu := EdgeBounds.one_le_logb_two hN
  obtain ⟨hσ0, hσ2, -, -, -, hσp⟩ := EdgeBounds.paperTau_facts hβ (le_refl 0) hu
  set σ := EdgeBounds.paperTau β N with hσdef
  have hσeq : σ = β * (2 / Real.logb 2 N) ^ (2 / 3 : ℝ) := rfl
  rw [← hσeq] at hσ0 hσ2 hσp
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  set u := Real.logb 2 N with hudef
  have e : (fun X => tw N σ x₀ X * envM N X) = fun X =>
      tw N σ x₀ X * Hermite.gueKernel N X X + ((N : ℝ) ^ (1 / 6 : ℝ) * blkC) * tw N σ x₀ X := by
    funext X; unfold envM; ring
  rw [e, integral_add (integrable_tw_mul_gueKernel N σ x₀)
    ((integrable_tw hσ0 hN1 x₀).const_mul _), integral_const_mul, integral_tw hN1 hσ0]
  have hC := blkC_pos
  have hb32 : 0 < β ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ _
  -- the diagonal part
  have h1 : ∫ X, tw N σ x₀ X * Hermite.gueKernel N X X
      ≤ β ^ (-(3 / 2 : ℝ)) * (u / 2) * Real.exp (2 * β ^ 3 + 3 * β / 2) := by
    refine (integral_tw_mul_gueKernel_le N hσ0 x₀).trans ?_
    rw [hσp]
    have hE : Real.exp (σ ^ 3 / 4 + 3 * σ / 4) ≤ Real.exp (2 * β ^ 3 + 3 * β / 2) := by
      apply Real.exp_le_exp.2
      have : σ ^ 3 ≤ (2 * β) ^ 3 := pow_le_pow_left₀ hσ0.le hσ2 3
      nlinarith
    have : 0 ≤ β ^ (-(3 / 2 : ℝ)) * (u / 2) := by positivity
    exact mul_le_mul_of_nonneg_left hE this
  -- the constant part
  have hinvσ : 1 / σ ≤ 1 + β ^ (-(3 / 2 : ℝ)) * (u / 2) := by
    rw [← hσp]
    rcases le_or_gt 1 σ with h | h
    · have : 1 / σ ≤ 1 := by rw [div_le_one hσ0]; exact h
      have : 0 ≤ σ ^ (-(3 / 2 : ℝ)) := by positivity
      linarith
    · have : σ ^ (-(1 : ℝ)) ≤ σ ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hσ0 h.le (by norm_num)
      rw [Real.rpow_neg_one] at this
      rw [one_div]; linarith
  have h2 : (N : ℝ) ^ (1 / 6 : ℝ) * blkC * (Real.exp (σ * x₀) / (σ * (N : ℝ) ^ (1 / 6 : ℝ)))
      ≤ blkC * Real.exp (16 * β) * (1 + β ^ (-(3 / 2 : ℝ)) * (u / 2)) := by
    have hN6 : 0 < (N : ℝ) ^ (1 / 6 : ℝ) := by positivity
    have e2 : (N : ℝ) ^ (1 / 6 : ℝ) * blkC * (Real.exp (σ * x₀) / (σ * (N : ℝ) ^ (1 / 6 : ℝ)))
        = blkC * Real.exp (σ * x₀) * (1 / σ) := by field_simp
    rw [e2]
    have hE : Real.exp (σ * x₀) ≤ Real.exp (16 * β) := Real.exp_le_exp.2 hx
    have : 0 ≤ 1 / σ := by positivity
    calc blkC * Real.exp (σ * x₀) * (1 / σ) ≤ blkC * Real.exp (16 * β) * (1 / σ) := by gcongr
      _ ≤ blkC * Real.exp (16 * β) * (1 + β ^ (-(3 / 2 : ℝ)) * (u / 2)) := by gcongr
  have hu2 : u / 2 ≤ 2 + u := by linarith
  have hu1 : 1 ≤ 2 + u := by linarith
  simp only [Cenv]
  have hE1 := Real.exp_pos (2 * β ^ 3 + 3 * β / 2)
  have hE2 := Real.exp_pos (16 * β)
  nlinarith [mul_le_mul_of_nonneg_left hu2 (le_of_lt (mul_pos hb32 hE1)),
    mul_le_mul_of_nonneg_left hu1 (le_of_lt (mul_pos hC hE2)),
    mul_le_mul_of_nonneg_left hu2 (le_of_lt (mul_pos (mul_pos hC hE2) hb32))]

/-! ## Tail comparison with uniform moment bounds -/

theorem abs_cov_sub_cov_le_M [IsProbabilityMeasure P] {X X' Y Y' : Ω → ℝ} {T : Set Ω}
    (hT : MeasurableSet T) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : MemLp (X * Y) 2 P)
    (hX' : MemLp X' 2 P) (hY' : MemLp Y' 2 P)
    (hX0 : ∀ ω, 0 ≤ X' ω) (hXX : ∀ ω, X' ω ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y' ω) (hYY : ∀ ω, Y' ω ≤ Y ω)
    (hoff : ∀ ω, ω ∉ T → X' ω = X ω ∧ Y' ω = Y ω) {ε M : ℝ} (hε : 0 < ε)
    (h1 : ∫ ω, (X ω * Y ω) ^ 2 ∂P ≤ M) (h2 : ∫ ω, X ω ^ 2 ∂P ≤ M) (h3 : ∫ ω, Y ω ^ 2 ∂P ≤ M)
    (h4 : ∫ ω, X ω ∂P ≤ M) (h5 : ∫ ω, Y ω ∂P ≤ M) :
    |cov[X, Y; P] - cov[X', Y'; P]| ≤ (ε * M + P.real T / ε) * (1 + 2 * M) / 2 := by
  refine (abs_cov_sub_cov_le hT hX hY hXY hX' hY' hX0 hXX hY0 hYY hoff hε).trans ?_
  have hτ : 0 ≤ P.real T / ε := div_nonneg measureReal_nonneg hε.le
  have hEX : 0 ≤ ∫ ω, X ω ∂P := integral_nonneg fun ω => (hX0 ω).trans (hXX ω)
  have hEY : 0 ≤ ∫ ω, Y ω ∂P := integral_nonneg fun ω => (hY0 ω).trans (hYY ω)
  have hM0 : 0 ≤ M := hEX.trans h4
  have a1 : (ε * ∫ ω, (X ω * Y ω) ^ 2 ∂P + P.real T / ε) / 2 ≤ (ε * M + P.real T / ε) / 2 := by
    gcongr
  have a2 : (ε * ∫ ω, X ω ^ 2 ∂P + P.real T / ε) / 2 * ∫ ω, Y ω ∂P
      ≤ (ε * M + P.real T / ε) / 2 * M := by
    have : 0 ≤ (ε * ∫ ω, X ω ^ 2 ∂P + P.real T / ε) / 2 := by
      have : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
      positivity
    calc (ε * ∫ ω, X ω ^ 2 ∂P + P.real T / ε) / 2 * ∫ ω, Y ω ∂P
        ≤ (ε * M + P.real T / ε) / 2 * ∫ ω, Y ω ∂P := by gcongr
      _ ≤ (ε * M + P.real T / ε) / 2 * M := by
          have : 0 ≤ (ε * M + P.real T / ε) / 2 := by positivity
          exact mul_le_mul_of_nonneg_left h5 this
  have a3 : (∫ ω, X ω ∂P) * ((ε * ∫ ω, Y ω ^ 2 ∂P + P.real T / ε) / 2)
      ≤ M * ((ε * M + P.real T / ε) / 2) := by
    have : 0 ≤ (ε * ∫ ω, Y ω ^ 2 ∂P + P.real T / ε) / 2 := by
      have : 0 ≤ ∫ ω, Y ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
      positivity
    exact mul_le_mul h4 (by gcongr) this hM0
  nlinarith

end MellinAveraging.Defect.Cov

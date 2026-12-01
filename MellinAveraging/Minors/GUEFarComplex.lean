import MellinAveraging.Minors.GUEFar

/-!
# `hfar` at complex temperatures: `F2 = |Z_L(b_L)|²` with `Re b_L = β`

The consumer is `ThermalMoments.Plateau` (`plateau_gueInputs`, `F2 ω L = ‖cZ L (β + iτu_L) (ev L ω)‖²`).
The covariance mechanism only sees `|test function|`, and `|e^{b κ ξ}| = e^{(Re b) κ ξ}`, so the
envelope input is the same `MinorEnvelope` as for real temperature `β = Re b`.

To stay inside the nonnegative-test-function setting of `thermalTwoLevel_of_JN` (truncation by
monotone convergence), write `cos y = (1 + cos y) - 1`, `sin y = (1 + sin y) - 1`: with the three
nonnegative test functions `w`, `w (1 + cos(T κ ξ))`, `w (1 + sin(T κ ξ))` (`phaseTest`, all
`≤ 2 w`, `w = thermalWeight L β`, `T = Im b_L`) and their linear statistics `S₀, S₁, S₂`,
`Re Z = S₁ - S₀`, `Im Z = S₂ - S₀`, so
`|Z|² = ∑_{k,l} M_{kl} S_k S_l` with `M = a aᵀ + a' a'ᵀ`, `a = (-1,1,0)`, `a' = (-1,0,1)`
(`normSq_cZ_eq`). Bilinearity of the covariance and the two-family far bound
`abs_cov_far_of_JN` for each pair `(S_k S_l, S'_{k'} S'_{l'})` (with `MinorEnvelope.mono`,
domination constant `2`) give `hfar_normSq_cZ_of_JN`.

* `MinorEnvelope.mono`: an envelope for `f'` is one for any measurable `f` with `|f| ≤ C f'`,
  with `Λ` replaced by `C^{n+n'} Λ`.
* `abs_cov_far_of_JN`: the covariance bound for one pair of corners and two (possibly different)
  families of nonnegative test functions.
* `hfar_normSq_cZ_of_JN`: the `hfar` shape taken by `Minors.cov_envelope_of_moment_and_far`, for
  `F2 ω L = ‖cZ L (bT L) (ev L ω)‖²` with `(bT L).re = β` for all `L` (`Im (bT L)` arbitrary,
  `L`-dependent); for `plateauF2 β τ ev` take `bT = plateauTemp β τ` (then `F2` is
  `plateauF2 β τ ev` by `rfl`).
-/

open MeasureTheory ProbabilityTheory Finset
open MellinAveraging.Literature

namespace MellinAveraging.Minors

/-! ## Monotonicity of `MinorEnvelope` -/

lemma abs_blockProd_le {n : ℕ} {f f' : Fin n → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a t, |f a t| ≤ C * f' a t) (s : Finset (Fin n)) (t : ℝ) :
    |blockProd f s t| ≤ C ^ s.card * |blockProd f' s t| := by
  unfold blockProd
  rw [Finset.abs_prod, Finset.abs_prod]
  calc ∏ a ∈ s, |f a t| ≤ ∏ a ∈ s, (C * |f' a t|) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun a _ => (hf a t).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC))
    _ = C ^ s.card * ∏ a ∈ s, |f' a t| := by rw [Finset.prod_mul_distrib, Finset.prod_const]

lemma blockEnv_dom {n : ℕ} {f f' : Fin n → ℝ → ℝ} {C : ℝ} (hC : 1 ≤ C) {n' : ℕ}
    (hfm : ∀ a, Measurable (f a)) (hf : ∀ a t, |f a t| ≤ C * f' a t) {R Cc : ℝ → ℝ}
    (hRm : Measurable R) (hCm : Measurable Cc) {Λ : ℝ} (s : Finset (Fin n))
    (hI : Integrable (fun t => |blockProd f' s t| * envOf R Cc t) ∧
      ∫ t, |blockProd f' s t| * envOf R Cc t ≤ Λ) :
    Integrable (fun t => |blockProd f s t| * envOf R Cc t) ∧
      ∫ t, |blockProd f s t| * envOf R Cc t ≤ C ^ (n + n') * Λ := by
  obtain ⟨hint, hle⟩ := hI
  have hC0 : 0 ≤ C := by linarith
  have hm : Measurable fun t => |blockProd f s t| * envOf R Cc t :=
    (continuous_abs.measurable.comp (Finset.measurable_prod _ fun a _ => hfm a)).mul
      ((hRm.mul hCm).sqrt)
  have hdom : ∀ t, |blockProd f s t| * envOf R Cc t
      ≤ C ^ s.card * (|blockProd f' s t| * envOf R Cc t) := fun t => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_blockProd_le hC0 hf s t) (envOf_nonneg _ _ t)
  have hint' : Integrable (fun t => |blockProd f s t| * envOf R Cc t) :=
    (hint.const_mul (C ^ s.card)).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (envOf_nonneg _ _ t))]
      exact hdom t)
  refine ⟨hint', ?_⟩
  have hΛ0 : 0 ≤ Λ :=
    (integral_nonneg fun t => mul_nonneg (abs_nonneg _) (envOf_nonneg _ _ t)).trans hle
  have hcard : s.card ≤ n + n' :=
    ((Finset.card_le_univ s).trans_eq (Fintype.card_fin n)).trans (Nat.le_add_right _ _)
  calc ∫ t, |blockProd f s t| * envOf R Cc t
        ≤ ∫ t, C ^ s.card * (|blockProd f' s t| * envOf R Cc t) :=
          integral_mono hint' (hint.const_mul _) hdom
    _ = C ^ s.card * ∫ t, |blockProd f' s t| * envOf R Cc t := integral_const_mul _ _
    _ ≤ C ^ s.card * Λ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ C ^ (n + n') * Λ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hcard) hΛ0

/-- **Monotonicity in the test functions.** -/
theorem MinorEnvelope.mono {r r' n n' : ℕ} {f f' : Fin n → ℝ → ℝ} {g g' : Fin n' → ℝ → ℝ}
    {b c θ Λ C : ℝ} (hC : 1 ≤ C) (hfm : ∀ a, Measurable (f a)) (hgm : ∀ a, Measurable (g a))
    (hf : ∀ a t, |f a t| ≤ C * f' a t) (hg : ∀ a t, |g a t| ≤ C * g' a t)
    (h : MinorEnvelope r r' f' g' b c θ Λ) :
    MinorEnvelope r r' f g b c θ (C ^ (n + n') * Λ) := by
  obtain ⟨R₁, C₁, R₂, C₂, hR₁, hC₁, hR₂, hC₂, hR₁m, hC₁m, hR₂m, hC₂m, hθ, hb0, hbθ, hc0, hcθ,
    e11, e12, e21, e22, hI₁, hI₂⟩ := h
  refine ⟨R₁, C₁, R₂, C₂, hR₁, hC₁, hR₂, hC₂, hR₁m, hC₁m, hR₂m, hC₂m, hθ, hb0, hbθ, hc0, hcθ,
    e11, e12, e21, e22, fun s hs => blockEnv_dom hC hfm hf hR₁m hC₁m s (hI₁ s hs),
    fun s hs => ?_⟩
  rw [add_comm n n']
  exact blockEnv_dom hC hgm hg hR₂m hC₂m s (hI₂ s hs)

/-! ## One pair of corners, two families of test functions -/

/-- **The covariance bound for one pair of corners** `L' < L` in the far regime, for products of
linear statistics of two families `f` (level `L`) and `g` (level `L'`) of nonnegative test
functions, from the cited JN theorem and an envelope `MinorEnvelope L' L g f`. -/
theorem abs_cov_far_of_JN (hJN : JohanssonNordenstamGUEMinors) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) {L L' : ℕ} (h1 : 1 ≤ L') (hLL : L' ≤ L)
    (h3 : 2 * (L - L') ≤ L) (h4 : (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ))
    (hpair : CornerPairLaw P hLL (ev L') (ev L)) {n : ℕ} (f g : Fin n → ℝ → ℝ)
    (hfm : ∀ a, Measurable (f a)) (hgm : ∀ a, Measurable (g a)) (hf0 : ∀ a t, 0 ≤ f a t)
    (hg0 : ∀ a t, 0 ≤ g a t)
    (hX : MemLp (fun ω => ∏ a, ∑ i, f a (ev L ω i)) 2 P)
    (hY : MemLp (fun ω => ∏ a, ∑ j, g a (ev L' ω j)) 2 P) {b c θ Λ : ℝ} (hθ : 1 ≤ θ)
    (hΛ : 1 ≤ Λ) (henv : MinorEnvelope L' L g f b c θ Λ) :
    |cov[fun ω => ∏ a, ∑ i, f a (ev L ω i), fun ω => ∏ a, ∑ j, g a (ev L' ω j); P]|
      ≤ (Fintype.card (Finpartition (univ : Finset (Fin n))))
          * (Fintype.card (Finpartition (univ : Finset (Fin n))))
          * (n + n).factorial * θ ^ (n + n) * Λ ^ n * Λ ^ n * (b * c) := by
  have hk4 : 4 ≤ L - L' := four_le_of_edge (r := L') (k := L - L') h1 (by omega)
    (by rw [show L' + (L - L') = L by omega]; exact h4)
  have hrr : L' + 2 ≤ L := by omega
  have hT := thermalTwoLevel_of_JN hJN h1 hrr (hev L') (hev L) hpair g f hgm hfm hg0 hf0 henv
  rw [covariance_comm]
  exact abs_cov_le_of_thermalTwoLevel hT hθ hΛ hY hX

/-! ## Real and imaginary parts of `Z_L(b)` as nonnegative linear statistics -/

/-- The phase factors `1, 1 + cos y, 1 + sin y`. -/
noncomputable def phaseFactor (k : Fin 3) (y : ℝ) : ℝ := ![1, 1 + Real.cos y, 1 + Real.sin y] k

/-- Coefficients of `cos` in the phase factors: `cos y = -1 + (1 + cos y)`. -/
def reCoeff : Fin 3 → ℝ := ![-1, 1, 0]

/-- Coefficients of `sin` in the phase factors: `sin y = -1 + (1 + sin y)`. -/
def imCoeff : Fin 3 → ℝ := ![-1, 0, 1]

/-- `M_{kl} = a_k a_l + a'_k a'_l`. -/
def phaseCoeff (kl : Fin 3 × Fin 3) : ℝ :=
  reCoeff kl.1 * reCoeff kl.2 + imCoeff kl.1 * imCoeff kl.2

lemma phaseFactor_nonneg (k : Fin 3) (y : ℝ) : 0 ≤ phaseFactor k y := by
  fin_cases k <;> simp [phaseFactor] <;> linarith [Real.neg_one_le_cos y, Real.neg_one_le_sin y]

lemma phaseFactor_le_two (k : Fin 3) (y : ℝ) : phaseFactor k y ≤ 2 := by
  fin_cases k <;> simp [phaseFactor] <;> linarith [Real.cos_le_one y, Real.sin_le_one y]

lemma continuous_phaseFactor (k : Fin 3) : Continuous (phaseFactor k) := by
  show Continuous fun y => phaseFactor k y
  fin_cases k <;> simp [phaseFactor] <;> fun_prop

lemma cos_eq_sum_phase (y : ℝ) : Real.cos y = ∑ k, reCoeff k * phaseFactor k y := by
  simp [Fin.sum_univ_three, reCoeff, phaseFactor]

lemma sin_eq_sum_phase (y : ℝ) : Real.sin y = ∑ k, imCoeff k * phaseFactor k y := by
  simp [Fin.sum_univ_three, imCoeff, phaseFactor]

lemma abs_phaseCoeff_le (kl : Fin 3 × Fin 3) : |phaseCoeff kl| ≤ 2 := by
  obtain ⟨k, l⟩ := kl
  fin_cases k <;> fin_cases l <;> norm_num [phaseCoeff, reCoeff, imCoeff]

/-- The test functions `w · phaseFactor_k(T κ_L ξ_L)`, `w = thermalWeight L β`. -/
noncomputable def phaseTest (L : ℕ) (β T : ℝ) (k : Fin 3) (X : ℝ) : ℝ :=
  thermalWeight L β X * phaseFactor k (T * (EdgeBounds.kappa L * EdgeBounds.edgeCoord L X))

/-- Their linear statistics `S_k`. -/
noncomputable def phaseStat (L : ℕ) (β T : ℝ) (k : Fin 3) (x : Fin L → ℝ) : ℝ :=
  ∑ i, phaseTest L β T k (x i)

/-- The pair of test functions `(phaseTest k, phaseTest l)` indexed by `Fin 2`. -/
noncomputable def pairTest (L : ℕ) (β T : ℝ) (kl : Fin 3 × Fin 3) (a : Fin 2) : ℝ → ℝ :=
  phaseTest L β T (![kl.1, kl.2] a)

/-- The product statistic `S_k S_l = ∏_{a<2} ∑_i pairTest_a(x_i)`. -/
noncomputable def pairStat (L : ℕ) (β T : ℝ) (kl : Fin 3 × Fin 3) (x : Fin L → ℝ) : ℝ :=
  ∏ a, ∑ i, pairTest L β T kl a (x i)

lemma phaseTest_nonneg (L : ℕ) (β T : ℝ) (k : Fin 3) (X : ℝ) : 0 ≤ phaseTest L β T k X :=
  mul_nonneg (EdgeBounds.edgeWeight_pos _ _ _).le (phaseFactor_nonneg _ _)

lemma phaseTest_le (L : ℕ) (β T : ℝ) (k : Fin 3) (X : ℝ) :
    phaseTest L β T k X ≤ 2 * thermalWeight L β X := by
  unfold phaseTest
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (phaseFactor_le_two _ _) (EdgeBounds.edgeWeight_pos _ _ _).le

lemma continuous_phaseTest (L : ℕ) (β T : ℝ) (k : Fin 3) : Continuous (phaseTest L β T k) := by
  unfold phaseTest
  refine (EdgeBounds.continuous_edgeWeight _ _).mul ((continuous_phaseFactor k).comp ?_)
  unfold EdgeBounds.edgeCoord
  fun_prop

lemma pairStat_eq (L : ℕ) (β T : ℝ) (kl : Fin 3 × Fin 3) (x : Fin L → ℝ) :
    pairStat L β T kl x = phaseStat L β T kl.1 x * phaseStat L β T kl.2 x := by
  simp [pairStat, pairTest, phaseStat, Fin.prod_univ_two]

lemma measurable_pairStat (L : ℕ) (β T : ℝ) (kl : Fin 3 × Fin 3) :
    Measurable (pairStat L β T kl) :=
  Finset.measurable_prod _ fun a _ => Finset.measurable_sum _ fun i _ =>
    (continuous_phaseTest L β T _).measurable.comp (measurable_pi_apply i)

lemma abs_pairStat_le (L : ℕ) (β T : ℝ) (kl : Fin 3 × Fin 3) (x : Fin L → ℝ) :
    |pairStat L β T kl x| ≤ 4 * EdgeBounds.edgeTrace L (EdgeBounds.paperTau β L) x ^ 2 := by
  have hS : ∀ k, 0 ≤ phaseStat L β T k x ∧
      phaseStat L β T k x ≤ 2 * EdgeBounds.edgeTrace L (EdgeBounds.paperTau β L) x := fun k => by
    refine ⟨sum_nonneg fun i _ => phaseTest_nonneg _ _ _ _ _, ?_⟩
    unfold phaseStat EdgeBounds.edgeTrace
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => phaseTest_le _ _ _ _ _
  rw [pairStat_eq, abs_of_nonneg (mul_nonneg (hS _).1 (hS _).1)]
  obtain ⟨h1, h1'⟩ := hS kl.1
  obtain ⟨h2, h2'⟩ := hS kl.2
  nlinarith

/-- `Re Z_L(b) = ∑_k a_k S_k` at `β = Re b`, `T = Im b`. -/
lemma re_cZ_eq (L : ℕ) (b : ℂ) (x : Fin L → ℝ) :
    (EdgeBounds.cZ L b x).re = ∑ k, reCoeff k * phaseStat L b.re b.im k x := by
  calc (EdgeBounds.cZ L b x).re
      = ∑ i, thermalWeight L b.re (x i)
          * Real.cos (b.im * (EdgeBounds.kappa L * EdgeBounds.edgeCoord L (x i))) := by
        unfold EdgeBounds.cZ
        rw [Complex.re_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Complex.exp_re, Complex.re_mul_ofReal, Complex.im_mul_ofReal, thermalWeight,
          EdgeBounds.edgeWeight_paperTau]
    _ = ∑ k, reCoeff k * phaseStat L b.re b.im k x := by
        unfold phaseStat phaseTest
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [cos_eq_sum_phase, Finset.mul_sum]
        exact sum_congr rfl fun k _ => by ring

/-- `Im Z_L(b) = ∑_k a'_k S_k`. -/
lemma im_cZ_eq (L : ℕ) (b : ℂ) (x : Fin L → ℝ) :
    (EdgeBounds.cZ L b x).im = ∑ k, imCoeff k * phaseStat L b.re b.im k x := by
  calc (EdgeBounds.cZ L b x).im
      = ∑ i, thermalWeight L b.re (x i)
          * Real.sin (b.im * (EdgeBounds.kappa L * EdgeBounds.edgeCoord L (x i))) := by
        unfold EdgeBounds.cZ
        rw [Complex.im_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Complex.exp_im, Complex.re_mul_ofReal, Complex.im_mul_ofReal, thermalWeight,
          EdgeBounds.edgeWeight_paperTau]
    _ = ∑ k, imCoeff k * phaseStat L b.re b.im k x := by
        unfold phaseStat phaseTest
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sin_eq_sum_phase, Finset.mul_sum]
        exact sum_congr rfl fun k _ => by ring

/-- **`|Z_L(b)|² = ∑_{k,l} M_{kl} S_k S_l`.** -/
theorem normSq_cZ_eq (L : ℕ) (b : ℂ) (x : Fin L → ℝ) :
    ‖EdgeBounds.cZ L b x‖ ^ 2 = ∑ kl : Fin 3 × Fin 3, phaseCoeff kl * pairStat L b.re b.im kl x := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_cZ_eq, im_cZ_eq, Fintype.sum_prod_type]
  simp only [pairStat_eq, phaseCoeff, Fin.sum_univ_three]
  ring

/-! ## `hfar` for `|Z_L(b_L)|²` -/

/-- **`hfar` for `F2 ω L = ‖cZ L (bT L) (ev L ω)‖²` with `Re (bT L) = β`, from the cited JN
theorem.** Inputs: the JN theorem, the array model (`CornerPairLaw` for every pair of corners),
`L²` integrability of `Z_L(β)²` (the real-temperature trace), and the *real-temperature* envelope
`MinorEnvelope` at `β` (two boundaries) with `1 ≤ Λ_L ≲ u_L^p` and `b, c ≲ u^q L^{2/3}/k` — the
same inputs as `hfar_of_JN` at `n = 2`, `β_a = β`. The imaginary parts `Im (bT L)` are arbitrary
(and may depend on `L`). The conclusion is the `hfar` hypothesis of
`Minors.cov_envelope_of_moment_and_far` for `F2`. -/
theorem hfar_normSq_cZ_of_JN (hJN : JohanssonNordenstamGUEMinors) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L)) (β : ℝ) (bT : ℕ → ℂ)
    (hre : ∀ L, (bT L).re = β)
    (hL2 : ∀ L, MemLp (fun ω => EdgeBounds.edgeTrace L (EdgeBounds.paperTau β L) (ev L ω) ^ 2)
      2 P)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {θ : ℝ} (hθ : 1 ≤ θ) (b c : ℕ → ℕ → ℝ) (Λ : ℕ → ℝ) {A : ℝ} {p : ℕ}
    (hΛ : ∀ L : ℕ, 1 ≤ L → 1 ≤ Λ L ∧ Λ L ≤ A * (2 + Real.logb 2 L) ^ p)
    (henv : ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      MinorEnvelope L' L (fun _ : Fin 2 => thermalWeight L' β) (fun _ : Fin 2 => thermalWeight L β)
        (b L L') (c L L') θ (Λ L))
    (hbc : ∃ B : ℝ, ∃ q : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      0 ≤ b L L' ∧ 0 ≤ c L L' ∧
      b L L' ≤ B * (2 + Real.logb 2 L) ^ q * ((L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ)) ∧
      c L L' ≤ B * (2 + Real.logb 2 L) ^ q * ((L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ))) :
    ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => ‖EdgeBounds.cZ L (bT L) (ev L ω)‖ ^ 2,
          fun ω => ‖EdgeBounds.cZ L' (bT L') (ev L' ω)‖ ^ 2; P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) := by
  set F : Ω → ℕ → ℝ := fun ω L => ‖EdgeBounds.cZ L (bT L) (ev L ω)‖ ^ 2 with hF
  -- the summands
  set X : ℕ → Fin 3 × Fin 3 → Ω → ℝ := fun L kl ω =>
    phaseCoeff kl * pairStat L β (bT L).im kl (ev L ω) with hX
  have hFX : ∀ L, (fun ω => F ω L) = fun ω => ∑ kl, X L kl ω := fun L => by
    funext ω
    simp only [hF, hX]
    rw [normSq_cZ_eq, hre]
  have hPm : ∀ L kl, MemLp (fun ω => pairStat L β (bT L).im kl (ev L ω)) 2 P := fun L kl =>
    ((hL2 L).const_mul 4).of_le ((measurable_pairStat _ _ _ _).comp (hev L)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        refine (abs_pairStat_le _ _ _ _ _).trans (le_abs_self _))
  have hXm : ∀ L kl, MemLp (X L kl) 2 P := fun L kl => (hPm L kl).const_mul _
  set K₀ : ℝ := (Fintype.card (Finpartition (univ : Finset (Fin 2))))
      * (Fintype.card (Finpartition (univ : Finset (Fin 2)))) * (2 + 2).factorial
      * θ ^ (2 + 2) with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have : 0 ≤ θ := by linarith
    positivity
  refine far_of_block_bounds F b c ⟨324 * K₀ * (2 ^ (2 + 2)) ^ (2 + 2) * (max A 1) ^ (2 + 2),
    p * (2 + 2), by positivity, fun L L' h1 h2 h3 h4 => ?_⟩ hbc
  have hL : 1 ≤ L := h1.trans h2
  obtain ⟨hΛ1, hΛA⟩ := hΛ L hL
  obtain ⟨B, q, hB⟩ := hbc
  obtain ⟨hb0, hc0, -, -⟩ := hB L L' h1 h2 h3 h4
  have hbc0 : 0 ≤ b L L' * c L L' := mul_nonneg hb0 hc0
  have hu1 : (1 : ℝ) ≤ 2 + Real.logb 2 L := by
    have : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast hL)
    linarith
  -- the per-pair bound
  set Λ' : ℝ := 2 ^ (2 + 2) * Λ L with hΛ'
  have hΛ'1 : 1 ≤ Λ' := by
    have : (1 : ℝ) ≤ 2 ^ (2 + 2) := by norm_num
    nlinarith
  have hpairBd : ∀ kl kl' : Fin 3 × Fin 3,
      |cov[fun ω => pairStat L β (bT L).im kl (ev L ω),
          fun ω => pairStat L' β (bT L').im kl' (ev L' ω); P]|
        ≤ K₀ * Λ' ^ 2 * Λ' ^ 2 * (b L L' * c L L') := fun kl kl' => by
    have henv' := (henv L L' h1 h2 h3 h4).mono (f := pairTest L' β (bT L').im kl')
      (g := pairTest L β (bT L).im kl) (C := 2) (by norm_num)
      (fun a => (continuous_phaseTest _ _ _ _).measurable)
      (fun a => (continuous_phaseTest _ _ _ _).measurable)
      (fun a t => by
        unfold pairTest
        rw [abs_of_nonneg (phaseTest_nonneg _ _ _ _ _)]; exact phaseTest_le _ _ _ _ _)
      (fun a t => by
        unfold pairTest
        rw [abs_of_nonneg (phaseTest_nonneg _ _ _ _ _)]; exact phaseTest_le _ _ _ _ _)
    have := abs_cov_far_of_JN hJN ev hev h1 h2 h3 h4 (hpair L L' h2)
      (pairTest L β (bT L).im kl) (pairTest L' β (bT L').im kl')
      (fun a => (continuous_phaseTest _ _ _ _).measurable)
      (fun a => (continuous_phaseTest _ _ _ _).measurable)
      (fun a t => phaseTest_nonneg _ _ _ _ _) (fun a t => phaseTest_nonneg _ _ _ _ _)
      (hPm L kl) (hPm L' kl') hθ hΛ'1 henv'
    refine this.trans (le_of_eq ?_)
    simp only [hK₀]
  -- bilinear expansion
  rw [hFX L, hFX L', covariance_fun_sum_fun_sum (hXm L) (hXm L')]
  have hterm : ∀ kl kl' : Fin 3 × Fin 3, |cov[X L kl, X L' kl'; P]|
      ≤ 4 * (K₀ * Λ' ^ 2 * Λ' ^ 2 * (b L L' * c L L')) := fun kl kl' => by
    simp only [hX]
    rw [covariance_const_mul_left, covariance_const_mul_right, abs_mul, abs_mul]
    have h0 : 0 ≤ K₀ * Λ' ^ 2 * Λ' ^ 2 * (b L L' * c L L') := by positivity
    calc |phaseCoeff kl| * (|phaseCoeff kl'| * |cov[fun ω => pairStat L β (bT L).im kl (ev L ω),
          fun ω => pairStat L' β (bT L').im kl' (ev L' ω); P]|)
        ≤ 2 * (2 * (K₀ * Λ' ^ 2 * Λ' ^ 2 * (b L L' * c L L'))) := by
          gcongr
          · exact abs_phaseCoeff_le kl
          · exact abs_phaseCoeff_le kl'
          · exact hpairBd kl kl'
      _ = 4 * (K₀ * Λ' ^ 2 * Λ' ^ 2 * (b L L' * c L L')) := by ring
  have hsum : |∑ kl : Fin 3 × Fin 3, ∑ kl' : Fin 3 × Fin 3, cov[X L kl, X L' kl'; P]|
      ≤ 81 * (4 * (K₀ * Λ' ^ 2 * Λ' ^ 2 * (b L L' * c L L'))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun kl _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun kl _ => Finset.sum_le_sum fun kl' _ => hterm kl kl').trans
      (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
    ring
  refine hsum.trans ?_
  have hΛmax : Λ L ≤ max A 1 * (2 + Real.logb 2 L) ^ p :=
    hΛA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpow : Λ L ^ 2 * Λ L ^ 2 ≤ (max A 1) ^ (2 + 2) * (2 + Real.logb 2 L) ^ (p * (2 + 2)) := by
    rw [← pow_add, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hΛmax _
  calc 81 * (4 * (K₀ * Λ' ^ 2 * Λ' ^ 2 * (b L L' * c L L')))
      = 324 * K₀ * (2 ^ (2 + 2)) ^ (2 + 2) * (Λ L ^ 2 * Λ L ^ 2) * (b L L' * c L L') := by
        simp only [hΛ']; ring
    _ ≤ 324 * K₀ * (2 ^ (2 + 2)) ^ (2 + 2)
          * ((max A 1) ^ (2 + 2) * (2 + Real.logb 2 L) ^ (p * (2 + 2))) * (b L L' * c L L') := by
        gcongr
    _ = 324 * K₀ * (2 ^ (2 + 2)) ^ (2 + 2) * (max A 1) ^ (2 + 2)
          * (2 + Real.logb 2 L) ^ (p * (2 + 2)) * (b L L' * c L L') := by ring

end MellinAveraging.Minors

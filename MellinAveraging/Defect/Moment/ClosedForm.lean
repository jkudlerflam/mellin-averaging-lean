import MellinAveraging.Defect.Contract
import MellinAveraging.AiryExpansion.PermTrace
import MellinAveraging.AiryBounds.KernelBounds

/-!
# §6: closed form of the connected extended-Airy pair moment (eq:Aiintegral → eq:Airy2correlator)

For `β₁, β₂, μ, u > 0` we prove (`pairConn_eq`)

  `pairConn β₁ β₂ μ u = ∫₀^∞ ℓ Z_tr(β₁,ℓ) Z_tr(β₂,ℓ) e^{-μℓ} e^{(β₁³+β₂³)/(3u²)}
      sinh((β₁+β₂)ℓ/u) / ((β₁+β₂)ℓ/u) dℓ`,

which is eq:Airy2correlator at `e^{S₀} = u`, with `Z_tr = PlateauDefect.trumpet`. The route is
the paper's (6.5)–(6.8):

1. `neg_extAiry_mul`: `-(K⁺ K⁻)(x,y) = ∫_{a>0} ∫_{b>0} e^{-σa} Ai(x+a)Ai(y+a) · e^{-σb} Ai(y-b)Ai(x-b)`
   (eq:rhoc, with the unoccupied mode written as `-b`).
2. `integrable_fourIntegrand`: the four-variable integrand is absolutely integrable on
   `ℝ² × (0,∞)²` for `t₁, t₂, σ > 0` (from `|e^{tx}Ai(x+a)| ≤ A e^{-ta/2} e^{-t|x|/2}` for `a ≥ 0`
   and the global bound on `Ai`), so the `x, y` integrals can be done first (Fubini).
3. `integral_pair_eq_modeIntegral`: each `x`/`y` integral is the bilateral Laplace transform
   eq:Aiintegral (`AiryExpansion.integral_exp_mul_Ai_mul_Ai`), giving `modeFn`.
4. `modeFn_eq`: the product of the two Gaussians is `E(t₁)E(t₂) V(a+b) e^{-κ(a-b)}` with
   `V(s) = e^{-σs - (1/(4t₁)+1/(4t₂))s²}`, `κ = (t₁+t₂)/2`.
5. `integral_Ioi_Ioi_eq_sinh`: for fixed `s = a+b` the mode `a` ranges over `(0,s)` and
   `∫₀^s e^{-κ(2a-s)} da = s · sinh(κs)/(κs)` (the gluing measure and the dressing).
6. `pairConn_eq`: rescale `s = (2/u)^{1/3} ℓ` (the paper's `a = (2e^{-S₀})^{1/3} v`).

`integrableOn_pairConn_integrand`, `integrable_pairConn_xy`: integrability of the `ℓ`-integrand and
of the `(x,y)`-integrand of `pairConn`.

Conventions check (`Contract.lean`): `-(extAiryUpper σ x y * extAiryLower σ x y)` is exactly the
integrand of eq:rhoc (the two directed blocks have opposite signs), and it is symmetric in
`x ↔ y`, so attaching `β₂` to `x` and `β₁` to `y` (the paper attaches `β₁` to `x`) changes
nothing. The result is symmetric in `β₁ ↔ β₂`.
-/

noncomputable section

open MeasureTheory Set Filter
open MellinAveraging.Airy MellinAveraging.AiryExpansion MellinAveraging.Literature
open MellinAveraging.PlateauDefect

namespace MellinAveraging.Defect

/-! ### Elementary one-dimensional integrals -/

lemma integral_Ioi_comp_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c a : ℝ) (f : ℝ → E) : ∫ x in Ioi c, f (x + a) = ∫ x in Ioi (c + a), f x := by
  have A : MeasurableEmbedding fun x : ℝ => x + a :=
    (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
  have h := (measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb A f
    (Ioi (c + a))
  rw [preimage_add_const_Ioi, add_sub_cancel_right] at h
  exact h

lemma integral_Iio_zero_eq (g : ℝ → ℝ) : ∫ b in Iio 0, g b = ∫ b in Ioi 0, g (-b) := by
  rw [integral_comp_neg_Ioi, neg_zero, integral_Iic_eq_integral_Iio]

/-! ### Bounds on the Airy function -/

/-- `|e^{tx} Ai(x+a)| ≤ A e^{-ta/2} e^{-t|x|/2}` for `t > 0`, `a ≥ 0`. -/
lemma exp_mul_Ai_add_le {t : ℝ} (ht : 0 < t) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x a : ℝ, 0 ≤ a →
      |Real.exp (t * x) * Ai (x + a)| ≤
        A * Real.exp (-(t / 2 * a)) * Real.exp (-(t / 2 * |x|)) := by
  obtain ⟨A, hA⟩ := exp_mul_Ai_bound ht
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine ⟨A, hA0, fun x a ha => ?_⟩
  have e : Real.exp (t * x) * Ai (x + a) =
      Real.exp (-(t * a)) * (Real.exp (t * (x + a)) * Ai (x + a)) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := hA (x + a)
  have h2 : |x| ≤ |x + a| + a := by
    have := abs_sub_abs_le_abs_sub x (-a)
    rw [abs_neg, abs_of_nonneg ha, sub_neg_eq_add] at this
    linarith
  have h3 : Real.exp (-(t / 2 * |x + a|)) ≤ Real.exp (t / 2 * a) * Real.exp (-(t / 2 * |x|)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc Real.exp (-(t * a)) * |Real.exp (t * (x + a)) * Ai (x + a)|
      ≤ Real.exp (-(t * a)) * (A * (Real.exp (t / 2 * a) * Real.exp (-(t / 2 * |x|)))) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h3 hA0)
    _ = A * (Real.exp (-(t * a)) * Real.exp (t / 2 * a)) * Real.exp (-(t / 2 * |x|)) := by ring
    _ = A * Real.exp (-(t / 2 * a)) * Real.exp (-(t / 2 * |x|)) := by
        rw [← Real.exp_add]; congr 3; ring

/-- `Ai` is bounded on `ℝ`. -/
lemma abs_Ai_le_const : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |Ai x| ≤ M := by
  obtain ⟨C, hC, h⟩ := AiryBounds.abs_Ai_le_rpow
  refine ⟨C, hC, fun x => (h x).trans ?_⟩
  have : (1 + |x|) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) (by norm_num)
  exact mul_le_of_le_one_right hC this

/-! ### The four-variable integrand and Fubini -/

/-- The mode measure `da db` on `(0,∞)²`. -/
abbrev modeMeasure : Measure (ℝ × ℝ) := (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))

/-- The integrand of `pairConn` with both extended-Airy mode integrals unfolded: `q = (x, y)`
(edge coordinates at the smaller and larger rank), `p = (a, b)` with `a > 0` an occupied mode and
`-b < 0` an unoccupied one. -/
def fourIntegrand (t₁ t₂ σ : ℝ) (q p : ℝ × ℝ) : ℝ :=
  Real.exp (t₂ * q.1) * Real.exp (t₁ * q.2) *
    ((Real.exp (-(σ * p.1)) * (Ai (q.1 + p.1) * Ai (q.2 + p.1))) *
      (Real.exp (σ * -p.2) * (Ai (q.2 + -p.2) * Ai (q.1 + -p.2))))

/-- eq:rhoc: the connected extended-Airy density as an integral over the occupied mode `a > 0`
and the unoccupied mode `-b < 0`. -/
lemma neg_extAiry_mul (σ x y : ℝ) :
    -(extAiryUpper σ x y * extAiryLower σ x y) =
      ∫ p, (Real.exp (-(σ * p.1)) * (Ai (x + p.1) * Ai (y + p.1))) *
        (Real.exp (σ * -p.2) * (Ai (y + -p.2) * Ai (x + -p.2))) ∂modeMeasure := by
  rw [integral_prod_mul (f := fun a => Real.exp (-(σ * a)) * (Ai (x + a) * Ai (y + a)))
    (g := fun b => Real.exp (σ * -b) * (Ai (y + -b) * Ai (x + -b)))]
  unfold extAiryUpper extAiryLower
  rw [integral_Iio_zero_eq]
  ring

theorem integrable_fourIntegrand {t₁ t₂ σ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (hσ : 0 < σ) :
    Integrable (Function.uncurry (fourIntegrand t₁ t₂ σ))
      ((volume : Measure (ℝ × ℝ)).prod modeMeasure) := by
  obtain ⟨A₁, hA₁, hb₁⟩ := exp_mul_Ai_add_le h₁
  obtain ⟨A₂, hA₂, hb₂⟩ := exp_mul_Ai_add_le h₂
  obtain ⟨M, hM, hAi⟩ := abs_Ai_le_const
  set c := t₁ / 2 + t₂ / 2 + σ with hc_def
  have hc : 0 < c := by positivity
  have hX : Integrable (fun q : ℝ × ℝ => (A₂ * M * Real.exp (-(t₂ / 2 * |q.1|))) *
      (A₁ * M * Real.exp (-(t₁ / 2 * |q.2|)))) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_exp_neg_mul_abs (by positivity)).const_mul _).mul_prod
      ((integrable_exp_neg_mul_abs (by positivity)).const_mul _)
  have hP : Integrable (fun p : ℝ × ℝ => Real.exp (-c * p.1) * Real.exp (-σ * p.2))
      modeMeasure :=
    (exp_neg_integrableOn_Ioi 0 hc).mul_prod (exp_neg_integrableOn_Ioi 0 hσ)
  have hcont : Continuous (Function.uncurry (fourIntegrand t₁ t₂ σ)) := by
    have := continuous_Ai
    unfold fourIntegrand Function.uncurry
    fun_prop
  refine (hX.mul_prod hP).mono' hcont.aestronglyMeasurable ?_
  have h1 : ∀ᵐ p ∂modeMeasure, p.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have h2 : ∀ᵐ z ∂((volume : Measure (ℝ × ℝ)).prod modeMeasure), z.2.1 ∈ Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae h1
  filter_upwards [h2] with z hz
  obtain ⟨⟨x, y⟩, ⟨a, b⟩⟩ := z
  dsimp only at hz ⊢
  have ha : 0 ≤ a := le_of_lt hz
  have e : Function.uncurry (fourIntegrand t₁ t₂ σ) ((x, y), (a, b)) =
      (Real.exp (t₂ * x) * Ai (x + a)) * (Real.exp (t₁ * y) * Ai (y + a)) *
        (Ai (y + -b) * Ai (x + -b)) * (Real.exp (-(σ * a)) * Real.exp (σ * -b)) := by
    simp only [Function.uncurry, fourIntegrand]; ring
  have hca : Real.exp (-c * a) =
      Real.exp (-(t₂ / 2 * a)) * Real.exp (-(t₁ / 2 * a)) * Real.exp (-(σ * a)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hc_def]; ring
  have hsb : Real.exp (-σ * b) = Real.exp (σ * -b) := by congr 1; ring
  rw [Real.norm_eq_abs, e, abs_mul, abs_mul, abs_mul,
    abs_of_pos (mul_pos (Real.exp_pos (-(σ * a))) (Real.exp_pos (σ * -b)))]
  calc |Real.exp (t₂ * x) * Ai (x + a)| * |Real.exp (t₁ * y) * Ai (y + a)| *
        |Ai (y + -b) * Ai (x + -b)| * (Real.exp (-(σ * a)) * Real.exp (σ * -b))
      ≤ (A₂ * Real.exp (-(t₂ / 2 * a)) * Real.exp (-(t₂ / 2 * |x|))) *
          (A₁ * Real.exp (-(t₁ / 2 * a)) * Real.exp (-(t₁ / 2 * |y|))) * (M * M) *
          (Real.exp (-(σ * a)) * Real.exp (σ * -b)) := by
        gcongr ?_ * ?_ * ?_ * _
        · exact hb₂ x a ha
        · exact hb₁ y a ha
        · rw [abs_mul]; exact mul_le_mul (hAi _) (hAi _) (abs_nonneg _) hM
    _ = (A₂ * M * Real.exp (-(t₂ / 2 * |x|))) * (A₁ * M * Real.exp (-(t₁ / 2 * |y|))) *
          (Real.exp (-c * a) * Real.exp (-σ * b)) := by
        rw [hca, hsb]; ring

/-- The `(a, b)` integrand after the `x` and `y` integrals (eq:Aiintegral twice). -/
def modeFn (t₁ t₂ σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (lapE t₂ * lapP t₂ p.1 (-p.2)) * (lapE t₁ * lapP t₁ p.1 (-p.2)) *
    (Real.exp (-(σ * p.1)) * Real.exp (σ * -p.2))

lemma integral_fourIntegrand_fst {t₁ t₂ σ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (p : ℝ × ℝ) :
    ∫ q, fourIntegrand t₁ t₂ σ q p = modeFn t₁ t₂ σ p := by
  have e : ∀ q : ℝ × ℝ, fourIntegrand t₁ t₂ σ q p =
      (Real.exp (t₂ * q.1) * (Ai (q.1 + p.1) * Ai (q.1 + -p.2))) *
        (Real.exp (t₁ * q.2) * (Ai (q.2 + p.1) * Ai (q.2 + -p.2))) *
        (Real.exp (-(σ * p.1)) * Real.exp (σ * -p.2)) := by
    intro q; simp only [fourIntegrand]; ring
  simp_rw [e]
  rw [integral_mul_const, Measure.volume_eq_prod,
    integral_prod_mul (f := fun x => Real.exp (t₂ * x) * (Ai (x + p.1) * Ai (x + -p.2)))
      (g := fun y => Real.exp (t₁ * y) * (Ai (y + p.1) * Ai (y + -p.2))),
    integral_exp_mul_Ai_mul_Ai h₂, integral_exp_mul_Ai_mul_Ai h₁]
  rfl

/-- **Fubini step**: the `x, y` integrals of the connected extended-Airy density are done
first. -/
theorem integral_pair_eq_modeIntegral {t₁ t₂ σ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (hσ : 0 < σ) :
    ∫ x : ℝ, ∫ y : ℝ, Real.exp (t₂ * x) * Real.exp (t₁ * y) *
        (-(extAiryUpper σ x y * extAiryLower σ x y)) =
      ∫ p, modeFn t₁ t₂ σ p ∂modeMeasure := by
  have hF := integrable_fourIntegrand h₁ h₂ hσ
  have hG : Integrable (fun q : ℝ × ℝ => ∫ p, fourIntegrand t₁ t₂ σ q p ∂modeMeasure)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hF.integral_prod_left
  calc ∫ x : ℝ, ∫ y : ℝ, Real.exp (t₂ * x) * Real.exp (t₁ * y) *
          (-(extAiryUpper σ x y * extAiryLower σ x y))
      = ∫ x : ℝ, ∫ y : ℝ, ∫ p, fourIntegrand t₁ t₂ σ (x, y) p ∂modeMeasure := by
        refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
        simp only
        rw [neg_extAiry_mul, ← integral_const_mul]
        rfl
    _ = ∫ q : ℝ × ℝ, ∫ p, fourIntegrand t₁ t₂ σ q p ∂modeMeasure := by
        rw [Measure.volume_eq_prod, integral_prod _ hG]
    _ = ∫ p, (∫ q : ℝ × ℝ, fourIntegrand t₁ t₂ σ q p) ∂modeMeasure :=
        integral_integral_swap hF
    _ = ∫ p, modeFn t₁ t₂ σ p ∂modeMeasure := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        exact integral_fourIntegrand_fst h₁ h₂ p

theorem integrable_modeFn {t₁ t₂ σ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (hσ : 0 < σ) :
    Integrable (modeFn t₁ t₂ σ) modeMeasure := by
  have h := (integrable_fourIntegrand h₁ h₂ hσ).integral_prod_right
  refine h.congr (ae_of_all _ fun p => ?_)
  exact integral_fourIntegrand_fst h₁ h₂ p

/-- Integrability of the `(x, y)` integrand of `pairConn`. -/
theorem integrable_pair_xy {t₁ t₂ σ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (hσ : 0 < σ) :
    Integrable (fun q : ℝ × ℝ => Real.exp (t₂ * q.1) * Real.exp (t₁ * q.2) *
      (-(extAiryUpper σ q.1 q.2 * extAiryLower σ q.1 q.2))) := by
  have h := (integrable_fourIntegrand h₁ h₂ hσ).integral_prod_left
  refine h.congr (ae_of_all _ fun q => ?_)
  simp only [Function.uncurry]
  rw [neg_extAiry_mul, ← integral_const_mul]
  rfl

/-! ### The Gaussian form of the mode integrand -/

/-- `V(s) = e^{-σs - (1/(4t₁) + 1/(4t₂)) s²}`: the product of the two Gaussians of eq:Aiintegral at
total mode gap `s = a + b`, with the separation weight `e^{-σ s}`. -/
def gaussV (t₁ t₂ σ s : ℝ) : ℝ := Real.exp (-(σ * s) - (1 / (4 * t₁) + 1 / (4 * t₂)) * s ^ 2)

lemma exp_combine (c₁ c₂ x₁ x₂ y₁ y₂ z₁ z₂ : ℝ) (h : x₂ + x₁ + (y₁ + y₂) = z₁ + z₂) :
    (c₂ * Real.exp x₂) * (c₁ * Real.exp x₁) * (Real.exp y₁ * Real.exp y₂) =
      c₁ * c₂ * (Real.exp z₁ * Real.exp z₂) := by
  rw [← Real.exp_add z₁, ← h, Real.exp_add, Real.exp_add, Real.exp_add]; ring

/-- The mode integrand is `E(t₁) E(t₂) V(a+b) e^{-κ(a-b)}`, `κ = (t₁+t₂)/2`. -/
lemma modeFn_eq (t₁ t₂ σ a b : ℝ) :
    modeFn t₁ t₂ σ (a, b) = lapE t₁ * lapE t₂ *
      (gaussV t₁ t₂ σ (a + b) * Real.exp (-((t₁ + t₂) / 2) * (a - b))) := by
  unfold modeFn lapP gaussV
  exact exp_combine _ _ _ _ _ _ _ _ (by ring)

/-! ### Integrability lemmas in `ℓ` -/

/-- `s^k e^{-K s² + A s}` is integrable on `(0, ∞)` for `K > 0`. -/
lemma integrableOn_pow_mul_exp_quad (k : ℕ) {K : ℝ} (hK : 0 < K) (A : ℝ) :
    IntegrableOn (fun s : ℝ => s ^ k * Real.exp (-(K * s ^ 2) + A * s)) (Ioi 0) := by
  have hI := (integrableOn_pow_mul_exp_neg_mul k one_pos).const_mul
    (Real.exp ((A + 1) ^ 2 / (4 * K)))
  refine hI.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := le_of_lt hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs0 k), abs_of_pos (Real.exp_pos _)]
  have hle : Real.exp (-(K * s ^ 2) + A * s) ≤
      Real.exp ((A + 1) ^ 2 / (4 * K)) * Real.exp (-(1 * s)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← sub_nonneg]
    have e : (A + 1) ^ 2 / (4 * K) + -(1 * s) - (-(K * s ^ 2) + A * s) =
        (2 * K * s - (A + 1)) ^ 2 / (4 * K) := by
      field_simp; ring
    rw [e]; positivity
  calc s ^ k * Real.exp (-(K * s ^ 2) + A * s)
      ≤ s ^ k * (Real.exp ((A + 1) ^ 2 / (4 * K)) * Real.exp (-(1 * s))) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg hs0 k)
    _ = Real.exp ((A + 1) ^ 2 / (4 * K)) * (s ^ k * Real.exp (-(1 * s))) := by ring

/-- The two trumpets: `Z_tr(β₁,ℓ) Z_tr(β₂,ℓ) e^{Aℓ} = C e^{-Kℓ² + Aℓ}`. -/
lemma trumpet_mul_trumpet_mul_exp (β₁ β₂ A ℓ : ℝ) :
    trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (A * ℓ) =
      ((√(4 * Real.pi * β₁))⁻¹ * (√(4 * Real.pi * β₂))⁻¹) *
        Real.exp (-((1 / (4 * β₁) + 1 / (4 * β₂)) * ℓ ^ 2) + A * ℓ) := by
  unfold trumpet
  rw [Real.exp_add, show -((1 / (4 * β₁) + 1 / (4 * β₂)) * ℓ ^ 2) =
    -ℓ ^ 2 / (4 * β₁) + -ℓ ^ 2 / (4 * β₂) by ring, Real.exp_add]
  ring

/-- `ℓ^k Z_tr(β₁,ℓ) Z_tr(β₂,ℓ) e^{Aℓ}` is integrable on `(0,∞)` for `β₁, β₂ > 0`, any `A`. -/
theorem integrableOn_pow_mul_trumpets {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (k : ℕ) (A : ℝ) :
    IntegrableOn (fun ℓ => ℓ ^ k * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (A * ℓ)) (Ioi 0) := by
  have hK : 0 < 1 / (4 * β₁) + 1 / (4 * β₂) := by positivity
  refine IntegrableOn.congr_fun ((integrableOn_pow_mul_exp_quad k hK A).const_mul
    ((√(4 * Real.pi * β₁))⁻¹ * (√(4 * Real.pi * β₂))⁻¹)) (fun ℓ _ => ?_) measurableSet_Ioi
  show _ * (ℓ ^ k * _) = ℓ ^ k * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (A * ℓ)
  rw [show ℓ ^ k * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (A * ℓ) =
    ℓ ^ k * (trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (A * ℓ)) by ring, trumpet_mul_trumpet_mul_exp]
  ring

/-- `0 ≤ sinh z / z ≤ e^z` for `z > 0`. -/
lemma sinh_div_self_le_exp {z : ℝ} (hz : 0 < z) :
    0 ≤ Real.sinh z / z ∧ Real.sinh z / z ≤ Real.exp z := by
  have hs : 0 ≤ Real.sinh z := Real.sinh_nonneg_iff.mpr hz.le
  refine ⟨div_nonneg hs hz.le, ?_⟩
  rw [div_le_iff₀ hz, Real.sinh_eq]
  have h1 := Real.add_one_le_exp (-2 * z)
  have h2 : Real.exp (-z) = Real.exp z * Real.exp (-2 * z) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.exp_pos z
  rw [h2]
  nlinarith

/-! ### The triangle: gluing measure and dressing -/

/-- **eq:cylinder / eq:Airy2correlator, the `v + v'` integral.** For fixed total gap `s = a + b`
the occupied mode `a` ranges over `(0, s)`, and `∫₀^s e^{-κ(2a - s)} da = s sinh(κs)/(κs)`. -/
theorem integral_Ioi_Ioi_eq_sinh {V : ℝ → ℝ} (hV : Continuous V) {κ : ℝ} (hκ : 0 < κ)
    (hint : IntegrableOn (fun s => |V s| * Real.exp ((κ + 1) * s)) (Ioi 0)) :
    ∫ a in Ioi 0, ∫ b in Ioi 0, V (a + b) * Real.exp (-κ * (a - b)) =
      ∫ s in Ioi 0, V s * (s * (Real.sinh (κ * s) / (κ * s))) := by
  set G : ℝ → ℝ → ℝ := fun a s => if a < s then V s * Real.exp (-κ * (2 * a - s)) else 0
    with hG
  have h1 : ∀ a ∈ Ioi (0 : ℝ), ∫ b in Ioi 0, V (a + b) * Real.exp (-κ * (a - b)) =
      ∫ s in Ioi 0, G a s := by
    intro a ha
    have hsh := integral_Ioi_comp_add_right 0 a (fun s => V s * Real.exp (-κ * (2 * a - s)))
    rw [zero_add] at hsh
    have hind : G a = (Ioi a).indicator (fun s => V s * Real.exp (-κ * (2 * a - s))) := by
      funext s; simp only [hG, Set.indicator, mem_Ioi]
    rw [hind, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      sup_eq_right.mpr (le_of_lt (mem_Ioi.mp ha)), ← hsh]
    refine setIntegral_congr_fun measurableSet_Ioi (fun b _ => ?_)
    show V (a + b) * Real.exp (-κ * (a - b)) = V (b + a) * Real.exp (-κ * (2 * a - (b + a)))
    rw [add_comm a b]; congr 2; ring
  have hGint : Integrable (Function.uncurry G) modeMeasure := by
    have hD : Integrable (fun p : ℝ × ℝ => Real.exp (-1 * p.1) *
        (|V p.2| * Real.exp ((κ + 1) * p.2))) modeMeasure :=
      (exp_neg_integrableOn_Ioi 0 one_pos).mul_prod hint
    have hmeas : Measurable (Function.uncurry G) := by
      have hc : Continuous fun p : ℝ × ℝ => V p.2 * Real.exp (-κ * (2 * p.1 - p.2)) := by
        fun_prop
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hc.measurable
        measurable_const
    refine hD.mono' hmeas.aestronglyMeasurable ?_
    have h1 : ∀ᵐ p ∂modeMeasure, p.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h1] with p hp
    obtain ⟨a, s⟩ := p
    have ha : 0 < a := hp
    simp only [Function.uncurry, hG]
    split_ifs with has
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (-κ * (2 * a - s)) ≤ Real.exp (-1 * a) * Real.exp ((κ + 1) * s) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [mul_pos hκ ha]
      calc |V s| * Real.exp (-κ * (2 * a - s))
          ≤ |V s| * (Real.exp (-1 * a) * Real.exp ((κ + 1) * s)) := by gcongr
        _ = Real.exp (-1 * a) * (|V s| * Real.exp ((κ + 1) * s)) := by ring
    · rw [norm_zero]; positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun a ha => h1 a ha)]
  rw [integral_integral_swap hGint]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  have hs0 : 0 < s := hs
  have hind : (fun a => G a s) =
      (Iio s).indicator (fun a => V s * Real.exp (-κ * (2 * a - s))) := by
    funext a; simp only [hG, Set.indicator, mem_Iio]
  rw [hind, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hs0),
    integral_dressing_sinh hκ.ne' (ne_of_gt hs0)]

/-! ### The closed form -/

lemma cubeRoot_pow_three {u : ℝ} (hu : 0 < u) : ((2 / u) ^ ((1 : ℝ) / 3)) ^ 3 = 2 / u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

lemma two_thirds_eq_sq {u : ℝ} (hu : 0 < u) :
    (2 / u) ^ ((2 : ℝ) / 3) = ((2 / u) ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

lemma cubeRoot_inv {u : ℝ} (hu : 0 < u) :
    (u / 2) ^ ((1 : ℝ) / 3) = ((2 / u) ^ ((1 : ℝ) / 3))⁻¹ := by
  rw [← Real.inv_rpow (by positivity), inv_div]

lemma sqrt_pi_mul_sq {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c) :
    √(Real.pi * (β * c ^ 2)) = √Real.pi * √β * c := by
  rw [show Real.pi * (β * c ^ 2) = (Real.pi * β) * c ^ 2 by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hc, Real.sqrt_mul Real.pi_pos.le]

/-- The pointwise identity behind the rescaling `s = (2/u)^{1/3} ℓ` (the paper's
`a = (2e^{-S₀})^{1/3} v`): the rescaled measure and the two Laplace prefactors give the two trumpets,
`e^{-σ s} = e^{-μℓ}`, and the cubic exponents give `e^{(β₁³+β₂³)/(3u²)}`. -/
lemma rescaled_prefactor {β₁ β₂ μ u c ℓ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hc : 0 < c)
    (hu' : u⁻¹ = c ^ 3 / 2) :
    lapE (β₁ * c ^ 2) * lapE (β₂ * c ^ 2) *
        (c * (gaussV (β₁ * c ^ 2) (β₂ * c ^ 2) (μ / c) (c * ℓ) * (c * ℓ))) =
      ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
        Real.exp (u⁻¹ ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3) := by
  unfold lapE gaussV trumpet
  rw [sqrt_pi_mul_sq h₁.le hc.le, sqrt_pi_mul_sq h₂.le hc.le, sqrt_four_pi_mul, sqrt_four_pi_mul,
    hu']
  have hs1 : 0 < √β₁ := Real.sqrt_pos.mpr h₁
  have hs2 : 0 < √β₂ := Real.sqrt_pos.mpr h₂
  have hsp : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hL : ∀ A B G : ℝ, Real.exp A / (2 * (√Real.pi * √β₁ * c)) *
      (Real.exp B / (2 * (√Real.pi * √β₂ * c))) * (c * (Real.exp G * (c * ℓ))) =
      ℓ * ((2 * √Real.pi * √β₁)⁻¹ * (2 * √Real.pi * √β₂)⁻¹) * Real.exp (A + B + G) := by
    intro A B G; rw [Real.exp_add, Real.exp_add]; field_simp
  have hR : ∀ P Q R S : ℝ, ℓ * ((2 * √Real.pi * √β₁)⁻¹ * Real.exp P) *
      ((2 * √Real.pi * √β₂)⁻¹ * Real.exp Q) * Real.exp R * Real.exp S =
      ℓ * ((2 * √Real.pi * √β₁)⁻¹ * (2 * √Real.pi * √β₂)⁻¹) * Real.exp (P + Q + R + S) := by
    intro P Q R S; rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [hL, hR]
  congr 2
  field_simp
  ring

/-- **eq:Airy2correlator (closed form of the connected pair moment).** For `β₁, β₂, μ, u > 0`,
the connected extended-Airy pair moment of `Contract.lean` is the dressed trumpet gluing with the
defect weight `e^{-μℓ}`:
`∫₀^∞ ℓ dℓ Z_tr(β₁,ℓ) Z_tr(β₂,ℓ) e^{-μℓ} e^{e^{-2S₀}(β₁³+β₂³)/3} sinh(e^{-S₀}(β₁+β₂)ℓ)/(e^{-S₀}(β₁+β₂)ℓ)`
at `e^{S₀} = u`. -/
theorem pairConn_eq {β₁ β₂ μ u : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ) (hu : 0 < u) :
    pairConn β₁ β₂ μ u = ∫ ℓ in Ioi 0, ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
      Real.exp (u⁻¹ ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3) *
        (Real.sinh (u⁻¹ * (β₁ + β₂) * ℓ) / (u⁻¹ * (β₁ + β₂) * ℓ)) := by
  set c : ℝ := (2 / u) ^ ((1 : ℝ) / 3) with hc_def
  have hc : 0 < c := by positivity
  have hc3 : c ^ 3 = 2 / u := cubeRoot_pow_three hu
  have hu' : u⁻¹ = c ^ 3 / 2 := by rw [hc3]; field_simp
  have ht : ∀ β, edgeTime β u = β * c ^ 2 := fun β => by
    unfold edgeTime; rw [two_thirds_eq_sq hu]
  have hσ : sigmaOf μ u = μ / c := by
    unfold sigmaOf; rw [cubeRoot_inv hu, ← hc_def, div_eq_mul_inv]
  have ht₁ : 0 < β₁ * c ^ 2 := by positivity
  have ht₂ : 0 < β₂ * c ^ 2 := by positivity
  have hσ0 : 0 < μ / c := by positivity
  have hκ : 0 < (β₁ * c ^ 2 + β₂ * c ^ 2) / 2 := by positivity
  have hK : 0 < 1 / (4 * (β₁ * c ^ 2)) + 1 / (4 * (β₂ * c ^ 2)) := by positivity
  have hint : IntegrableOn (fun s => |gaussV (β₁ * c ^ 2) (β₂ * c ^ 2) (μ / c) s| *
      Real.exp (((β₁ * c ^ 2 + β₂ * c ^ 2) / 2 + 1) * s)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (integrableOn_pow_mul_exp_quad 0 hK
      ((β₁ * c ^ 2 + β₂ * c ^ 2) / 2 + 1 - μ / c)) (fun s _ => ?_) measurableSet_Ioi
    simp only [gaussV, pow_zero, one_mul]
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]; congr 1; ring
  have hV : Continuous (gaussV (β₁ * c ^ 2) (β₂ * c ^ 2) (μ / c)) := by
    unfold gaussV; fun_prop
  unfold pairConn
  rw [ht, ht, hσ, integral_pair_eq_modeIntegral ht₁ ht₂ hσ0,
    integral_prod _ (integrable_modeFn ht₁ ht₂ hσ0)]
  simp_rw [modeFn_eq, integral_const_mul]
  rw [integral_Ioi_Ioi_eq_sinh hV hκ hint]
  have hres := integral_comp_mul_left_Ioi (fun s => gaussV (β₁ * c ^ 2) (β₂ * c ^ 2) (μ / c) s *
    (s * (Real.sinh ((β₁ * c ^ 2 + β₂ * c ^ 2) / 2 * s) /
      ((β₁ * c ^ 2 + β₂ * c ^ 2) / 2 * s)))) 0 hc
  rw [mul_zero, smul_eq_mul] at hres
  have hres' : ∫ s in Ioi 0, gaussV (β₁ * c ^ 2) (β₂ * c ^ 2) (μ / c) s *
      (s * (Real.sinh ((β₁ * c ^ 2 + β₂ * c ^ 2) / 2 * s) /
        ((β₁ * c ^ 2 + β₂ * c ^ 2) / 2 * s))) =
      c * ∫ ℓ in Ioi 0, gaussV (β₁ * c ^ 2) (β₂ * c ^ 2) (μ / c) (c * ℓ) *
        (c * ℓ * (Real.sinh ((β₁ * c ^ 2 + β₂ * c ^ 2) / 2 * (c * ℓ)) /
          ((β₁ * c ^ 2 + β₂ * c ^ 2) / 2 * (c * ℓ)))) := by
    rw [hres, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hres', ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun ℓ _ => ?_)
  have harg : (β₁ * c ^ 2 + β₂ * c ^ 2) / 2 * (c * ℓ) = u⁻¹ * (β₁ + β₂) * ℓ := by
    rw [hu']; ring
  rw [harg]
  have key := rescaled_prefactor (μ := μ) (ℓ := ℓ) h₁ h₂ hc hu'
  linear_combination (Real.sinh (u⁻¹ * (β₁ + β₂) * ℓ) / (u⁻¹ * (β₁ + β₂) * ℓ)) * key

/-- Integrability of the `ℓ`-integrand of eq:Airy2correlator (at `w = e^{-S₀} = 1/u`, and for every
`w > 0`). -/
theorem integrableOn_dressed {β₁ β₂ μ w : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hw : 0 < w) :
    IntegrableOn (fun ℓ => ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
      Real.exp (w ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3) *
        (Real.sinh (w * (β₁ + β₂) * ℓ) / (w * (β₁ + β₂) * ℓ))) (Ioi 0) := by
  have hI := (integrableOn_pow_mul_trumpets h₁ h₂ 1 (w * (β₁ + β₂) - μ)).const_mul
    (Real.exp (w ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3))
  have hmeas : Measurable fun ℓ : ℝ => ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
      Real.exp (w ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3) *
        (Real.sinh (w * (β₁ + β₂) * ℓ) / (w * (β₁ + β₂) * ℓ)) := by
    unfold trumpet; fun_prop
  refine hI.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ℓ hℓ
  have hℓ0 : 0 < ℓ := hℓ
  have hz : 0 < w * (β₁ + β₂) * ℓ := by positivity
  obtain ⟨hs0, hs1⟩ := sinh_div_self_le_exp hz
  have htr : ∀ β, 0 ≤ trumpet β ℓ := fun β => by unfold trumpet; positivity
  have hW : 0 ≤ ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
      Real.exp (w ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3) := by
    have := htr β₁; have := htr β₂; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW hs0)]
  have hexp : Real.exp (-μ * ℓ) * Real.exp (w * (β₁ + β₂) * ℓ) =
      Real.exp ((w * (β₁ + β₂) - μ) * ℓ) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
        Real.exp (w ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3) *
        (Real.sinh (w * (β₁ + β₂) * ℓ) / (w * (β₁ + β₂) * ℓ))
      ≤ ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
        Real.exp (w ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3) * Real.exp (w * (β₁ + β₂) * ℓ) :=
        mul_le_mul_of_nonneg_left hs1 hW
    _ = Real.exp (w ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3) * (ℓ ^ 1 * trumpet β₁ ℓ * trumpet β₂ ℓ *
          Real.exp ((w * (β₁ + β₂) - μ) * ℓ)) := by
        rw [← hexp]; ring

lemma edgeTime_pos {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) : 0 < edgeTime β u := by
  unfold edgeTime; positivity

lemma sigmaOf_pos {μ u : ℝ} (hμ : 0 < μ) (hu : 0 < u) : 0 < sigmaOf μ u := by
  unfold sigmaOf; positivity

/-- Integrability of the `(x, y)` integrand of `pairConn` (so `pairConn` is a genuine
two-dimensional Lebesgue integral, equal to the iterated one). -/
theorem integrable_pairConn_integrand {β₁ β₂ μ u : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ)
    (hu : 0 < u) :
    Integrable (fun q : ℝ × ℝ => Real.exp (edgeTime β₂ u * q.1) * Real.exp (edgeTime β₁ u * q.2) *
      (-(extAiryUpper (sigmaOf μ u) q.1 q.2 * extAiryLower (sigmaOf μ u) q.1 q.2))) :=
  integrable_pair_xy (edgeTime_pos h₁ hu) (edgeTime_pos h₂ hu) (sigmaOf_pos hμ hu)

end MellinAveraging.Defect

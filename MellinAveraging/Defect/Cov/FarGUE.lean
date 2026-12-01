import MellinAveraging.Defect.Cov.Traces

/-!
# The far-separation covariance of the thermal traces themselves

Truncate at `x₀ = (16 u_L)^{2/3}` (edge units), apply the far bound for truncated statistics
(`abs_cov_two_trunc_le`, `abs_cov_four_trunc_le`) and absorb the tails with the moment bound and
`P(tail) ≤ e^{1/2} L^{-8}` (`abs_cov_sub_cov_le_M`, `ε = L^{-4}`):

* `far_two_GUE`: `|Cov(Z_a(β_a), Z_b(β_b))| ≤ 2β² C_a C_b (2+u_L)² + L^{-4} R`,
* `far_four_GUE`: `|Cov(Z_{r₄}Z_{r₃}, Z_{r₂}Z_{r₁})| ≤ 24 β² ∏ C (2+u_L)⁴ + L^{-4} R`,

with `R = ½ (𝓜 + 4e^{1/2})(1 + 2𝓜)`, `𝓜 = 2 + Σ A (2+u_L)^p` from the eighth moments.
-/

open MeasureTheory ProbabilityTheory Finset Real
open MellinAveraging.Literature MellinAveraging.Minors

noncomputable section

namespace MellinAveraging.Defect.Cov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma logb_mono_nat {N L : ℕ} (h : N ≤ L) : Real.logb 2 N ≤ Real.logb 2 L := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, Real.logb_zero]; exact EdgeBounds.logb_two_nonneg L
  · exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hN) (by exact_mod_cast h)

lemma pow_two_add_logb_mono {N L : ℕ} (h : N ≤ L) (p : ℕ) :
    (2 + Real.logb 2 N) ^ p ≤ (2 + Real.logb 2 L) ^ p :=
  pow_le_pow_left₀ (by have := EdgeBounds.logb_two_nonneg N; linarith)
    (by linarith [logb_mono_nat h]) p

/-- The eighth moment at a rank `N ≤ L`, bounded at `L`. -/
lemma moment8_le {ev : (L : ℕ) → Ω → (Fin L → ℝ)} {β A : ℝ} {p : ℕ} (hA : 0 ≤ A)
    (hm : ∀ N : ℕ, ∫ ω, Zt ev β N ω ^ 8 ∂P ≤ A * (2 + Real.logb 2 N) ^ p) {N L : ℕ} (h : N ≤ L) :
    ∫ ω, Zt ev β N ω ^ 8 ∂P ≤ A * (2 + Real.logb 2 L) ^ p :=
  (hm N).trans (mul_le_mul_of_nonneg_left (pow_two_add_logb_mono h p) hA)

lemma integral_pow8_nonneg (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (β : ℝ) (N : ℕ) :
    0 ≤ ∫ ω, Zt ev β N ω ^ 8 ∂P :=
  integral_nonneg fun ω => by positivity

/-- The truncated trace as a sum of truncated weights. -/
lemma tTrace_Zt (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (σ x₀ : ℝ) (N : ℕ) (ω : Ω) :
    tTrace N σ x₀ (ev N ω) = ∑ i, tw N σ x₀ (ev N ω i) := rfl

/-- `E X² ≤ E B` and `E X ≤ 1 + E B` from `X² ≤ B`. -/
lemma int_sq_int_le [IsProbabilityMeasure P] {X B : Ω → ℝ} (hX : Measurable X)
    (hB : Integrable B P) (hXB : ∀ ω, X ω ^ 2 ≤ B ω) :
    Integrable (fun ω => X ω ^ 2) P ∧ Integrable X P ∧
      ∫ ω, X ω ^ 2 ∂P ≤ ∫ ω, B ω ∂P ∧ ∫ ω, X ω ∂P ≤ 1 + ∫ ω, B ω ∂P := by
  have i2 : Integrable (fun ω => X ω ^ 2) P := hB.mono' (hX.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hXB ω)
  have i1 : Integrable X P := ((integrable_const 1).add i2).mono' hX.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      have := le_one_add_sq (x := |X ω|)
      rw [sq_abs] at this; exact this)
  have h2 : ∫ ω, X ω ^ 2 ∂P ≤ ∫ ω, B ω ∂P := integral_mono i2 hB hXB
  refine ⟨i2, i1, h2, ?_⟩
  have : ∫ ω, X ω ∂P ≤ ∫ ω, (1 + X ω ^ 2) ∂P :=
    integral_mono i1 ((integrable_const 1).add i2) fun ω => le_one_add_sq
  rw [integral_add (integrable_const 1) i2] at this
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  linarith

/-- Off the tail event the truncated trace of the array is the trace. -/
lemma trunc_eq_off (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (β x₀ : ℝ) (N : ℕ) {ω : Ω}
    (h : ω ∉ (ev N) ⁻¹' EdgeBounds.tailSet N x₀) :
    (∑ i, tw N (EdgeBounds.paperTau β N) x₀ (ev N ω i)) = Zt ev β N ω :=
  tTrace_eq_of_not_mem _ x₀ h

lemma trunc_le (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (β x₀ : ℝ) (N : ℕ) (ω : Ω) :
    (∑ i, tw N (EdgeBounds.paperTau β N) x₀ (ev N ω i)) ≤ Zt ev β N ω :=
  tTrace_le_edgeTrace _ _ x₀ _

lemma trunc_nonneg (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (β x₀ : ℝ) (N : ℕ) (ω : Ω) :
    0 ≤ ∑ i, tw N (EdgeBounds.paperTau β N) x₀ (ev N ω i) :=
  tTrace_nonneg _ _ x₀ _

/-- The tail term with `ε = L^{-4}`. -/
lemma tail_term_le {L : ℕ} (hL : 1 ≤ L) {τ M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hτ : τ ≤ c * ((L : ℝ) ^ 8)⁻¹) :
    (((L : ℝ) ^ 4)⁻¹ * M + τ / ((L : ℝ) ^ 4)⁻¹) * (1 + 2 * M) / 2
      ≤ ((L : ℝ) ^ 4)⁻¹ * ((M + c) * (1 + 2 * M) / 2) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  have e : τ / ((L : ℝ) ^ 4)⁻¹ = τ * (L : ℝ) ^ 4 := by rw [div_inv_eq_mul]
  have e8 : c * ((L : ℝ) ^ 8)⁻¹ * (L : ℝ) ^ 4 = c * ((L : ℝ) ^ 4)⁻¹ := by
    field_simp
  have hτ' : τ * (L : ℝ) ^ 4 ≤ c * ((L : ℝ) ^ 4)⁻¹ := by
    rw [← e8]; exact mul_le_mul_of_nonneg_right hτ h4.le
  rw [e]
  have h12 : 0 ≤ (1 + 2 * M) / 2 := by positivity
  calc (((L : ℝ) ^ 4)⁻¹ * M + τ * (L : ℝ) ^ 4) * (1 + 2 * M) / 2
      = (((L : ℝ) ^ 4)⁻¹ * M + τ * (L : ℝ) ^ 4) * ((1 + 2 * M) / 2) := by ring
    _ ≤ (((L : ℝ) ^ 4)⁻¹ * M + c * ((L : ℝ) ^ 4)⁻¹) * ((1 + 2 * M) / 2) := by gcongr
    _ = ((L : ℝ) ^ 4)⁻¹ * ((M + c) * (1 + 2 * M) / 2) := by ring

/-- **Two corners, far regime, for the thermal traces.** -/
theorem far_two_GUE [IsProbabilityMeasure P] (hJN : JohanssonNordenstamGUEMinors)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    {a b L : ℕ} (ha : 2 ≤ a) (hbL : b ≤ L) (hlog : Real.logb 2 L ≤ 2 * Real.logb 2 a)
    {β : ℝ} (hβ1 : β ≤ 1) (hab : PairOK a b β)
    (hpair : CornerPairLaw P (by have := hab.2.1; omega) (ev a) (ev b))
    {βa βb A : ℝ} {p : ℕ} (hβa : 0 < βa) (hβb : 0 < βb) (hA : 0 ≤ A)
    (hma : ∀ N : ℕ, ∫ ω, Zt ev βa N ω ^ 8 ∂P ≤ A * (2 + Real.logb 2 N) ^ p)
    (hmb : ∀ N : ℕ, ∫ ω, Zt ev βb N ω ^ 8 ∂P ≤ A * (2 + Real.logb 2 N) ^ p) :
    |cov[Zt ev βa a, Zt ev βb b; P]|
      ≤ 2 * β ^ 2 * (Cenv βa * Cenv βb * (2 + Real.logb 2 L) ^ 2)
        + ((L : ℝ) ^ 4)⁻¹ * ((2 + 2 * A * (2 + Real.logb 2 L) ^ p + 4 * Real.exp (1 / 2)) *
            (1 + 2 * (2 + 2 * A * (2 + Real.logb 2 L) ^ p)) / 2) := by
  have hab4 := hab.2.1
  have hb2 : 2 ≤ b := by omega
  have haL : a ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hβ0 : 0 ≤ β := le_trans (by positivity) hab.2.2.2.2
  set x₀ := x0 L with hx₀
  set σa := EdgeBounds.paperTau βa a with hσa
  set σb := EdgeBounds.paperTau βb b with hσb
  have hσa0 : 0 < σa := (EdgeBounds.paperTau_facts hβa (le_refl 0)
    (EdgeBounds.one_le_logb_two ha)).1
  have hσb0 : 0 < σb := (EdgeBounds.paperTau_facts hβb (le_refl 0)
    (EdgeBounds.one_le_logb_two hb2)).1
  have hloga : Real.logb 2 L ≤ 2 * Real.logb 2 b :=
    hlog.trans (by linarith [logb_mono_nat (show a ≤ b by omega)])
  -- truncated statistics
  set Sa : Ω → ℝ := fun ω => ∑ i, tw a σa x₀ (ev a ω i) with hSa
  set Sb : Ω → ℝ := fun ω => ∑ i, tw b σb x₀ (ev b ω i) with hSb
  have hfa := bddNonneg_tw (by omega : 1 ≤ a) hσa0.le x₀
  have hfb := bddNonneg_tw (by omega : 1 ≤ b) hσb0.le x₀
  have htr := abs_cov_two_trunc_le hJN hab.1 hab.2.1 hab.2.2.1 hab.2.2.2.1 hab.2.2.2.2 hβ1
    (hev a) (hev b) hpair hfa hfb (integrable_tw_envM (by omega) hσa0 x₀)
    (integrable_tw_envM (by omega) hσb0 x₀)
  have hIa := integral_tw_envM_le ha hβa (paperTau_mul_x0_le hβa ha hlog)
  have hIb := integral_tw_envM_le hb2 hβb (paperTau_mul_x0_le hβb hb2 hloga)
  have hIa0 : 0 ≤ ∫ X, tw a σa x₀ X * envM a X :=
    integral_nonneg fun X => mul_nonneg (tw_nonneg _ _ _ _) (envM_nonneg _ _)
  have hIb0 : 0 ≤ ∫ X, tw b σb x₀ X * envM b X :=
    integral_nonneg fun X => mul_nonneg (tw_nonneg _ _ _ _) (envM_nonneg _ _)
  have hu := pow_two_add_logb_mono haL 1
  have hu' := pow_two_add_logb_mono hbL 1
  simp only [pow_one] at hu hu'
  have hCa := Cenv_nonneg hβa
  have hCb := Cenv_nonneg hβb
  have htr' : |cov[Sa, Sb; P]| ≤ 2 * β ^ 2 * (Cenv βa * Cenv βb * (2 + Real.logb 2 L) ^ 2) := by
    refine htr.trans ?_
    have e1 : ∫ X, tw a σa x₀ X * envM a X ≤ Cenv βa * (2 + Real.logb 2 L) :=
      hIa.trans (mul_le_mul_of_nonneg_left hu hCa)
    have e2 : ∫ X, tw b σb x₀ X * envM b X ≤ Cenv βb * (2 + Real.logb 2 L) :=
      hIb.trans (mul_le_mul_of_nonneg_left hu' hCb)
    have : (∫ X, tw a σa x₀ X * envM a X) * ∫ X, tw b σb x₀ X * envM b X
        ≤ Cenv βa * (2 + Real.logb 2 L) * (Cenv βb * (2 + Real.logb 2 L)) :=
      mul_le_mul e1 e2 hIb0 (by have := EdgeBounds.logb_two_nonneg L; positivity)
    calc 2 * β ^ 2 * ((∫ X, tw a σa x₀ X * envM a X) * ∫ X, tw b σb x₀ X * envM b X)
        ≤ 2 * β ^ 2 * (Cenv βa * (2 + Real.logb 2 L) * (Cenv βb * (2 + Real.logb 2 L))) := by
          gcongr
      _ = 2 * β ^ 2 * (Cenv βa * Cenv βb * (2 + Real.logb 2 L) ^ 2) := by ring
  -- the tail comparison
  set T : Set Ω := (ev a) ⁻¹' EdgeBounds.tailSet a x₀ ∪ (ev b) ⁻¹' EdgeBounds.tailSet b x₀ with hT
  have hTm : MeasurableSet T :=
    ((hev a) (EdgeBounds.measurableSet_tailSet a x₀)).union
      ((hev b) (EdgeBounds.measurableSet_tailSet b x₀))
  have hτ : P.real T ≤ 2 * (Real.exp (1 / 2) * ((L : ℝ) ^ 8)⁻¹) := by
    refine (measureReal_union_le _ _).trans ?_
    have := tail_le ev hev hlaw (by omega : 1 ≤ a) hL1
    have := tail_le ev hev hlaw (by omega : 1 ≤ b) hL1
    linarith
  have ia8 := integrable_Zt_pow hev hlaw βa a 8
  have ib8 := integrable_Zt_pow hev hlaw βb b 8
  have ma := moment8_le hA hma haL
  have mb := moment8_le hA hmb hbL
  set m := A * (2 + Real.logb 2 L) ^ p with hmdef
  have hm0 : 0 ≤ m := by have := EdgeBounds.logb_two_nonneg L; positivity
  have iA : Integrable (fun ω => 1 + Zt ev βa a ω ^ 8) P := (integrable_const 1).add ia8
  have iB : Integrable (fun ω => 1 + Zt ev βb b ω ^ 8) P := (integrable_const 1).add ib8
  have iAB : Integrable (fun ω => 1 + Zt ev βa a ω ^ 8 + Zt ev βb b ω ^ 8) P :=
    ((integrable_const 1).add ia8).add ib8
  have hX : MemLp (Zt ev βa a) 2 P := memLp_two_of_sq_le
    (measurable_Zt hev βa a).aestronglyMeasurable iA fun ω => sq_le_one_add_pow8
  have hY : MemLp (Zt ev βb b) 2 P := memLp_two_of_sq_le
    (measurable_Zt hev βb b).aestronglyMeasurable iB fun ω => sq_le_one_add_pow8
  have hXY : MemLp (Zt ev βa a * Zt ev βb b) 2 P := memLp_two_of_sq_le
    ((measurable_Zt hev βa a).mul (measurable_Zt hev βb b)).aestronglyMeasurable
    iAB fun ω => sq_mul_le_pow8
  have e1a : ∫ ω, (1 + Zt ev βa a ω ^ 8) ∂P ≤ 1 + m := by
    rw [integral_add (integrable_const 1) ia8]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith
  have e1b : ∫ ω, (1 + Zt ev βb b ω ^ 8) ∂P ≤ 1 + m := by
    rw [integral_add (integrable_const 1) ib8]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith
  have e1ab : ∫ ω, (1 + Zt ev βa a ω ^ 8 + Zt ev βb b ω ^ 8) ∂P ≤ 1 + 2 * m := by
    rw [integral_add iA ib8, integral_add (integrable_const 1) ia8]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith
  have hm1 : ∫ ω, (Zt ev βa a ω * Zt ev βb b ω) ^ 2 ∂P ≤ 2 + 2 * m :=
    ((integral_mono hXY.integrable_sq iAB fun ω => sq_mul_le_pow8).trans e1ab).trans
      (by linarith)
  obtain ⟨-, -, hXsq, hXint⟩ := int_sq_int_le (measurable_Zt hev βa a) iA
    (fun ω => sq_le_one_add_pow8)
  obtain ⟨-, -, hYsq, hYint⟩ := int_sq_int_le (measurable_Zt hev βb b) iB
    (fun ω => sq_le_one_add_pow8)
  have hΔ := abs_cov_sub_cov_le_M (P := P) (X := Zt ev βa a) (X' := Sa) (Y := Zt ev βb b)
    (Y' := Sb) hTm hX hY hXY (memLp_sum_of_bddNonneg (hev a) hfa)
    (memLp_sum_of_bddNonneg (hev b) hfb) (fun ω => trunc_nonneg ev βa x₀ a ω)
    (fun ω => trunc_le ev βa x₀ a ω) (fun ω => trunc_nonneg ev βb x₀ b ω)
    (fun ω => trunc_le ev βb x₀ b ω)
    (fun ω hω => ⟨trunc_eq_off ev βa x₀ a (fun h => hω (Or.inl h)),
      trunc_eq_off ev βb x₀ b (fun h => hω (Or.inr h))⟩)
    (ε := ((L : ℝ) ^ 4)⁻¹) (M := 2 + 2 * m) (by positivity)
    hm1 (hXsq.trans (e1a.trans (by linarith))) (hYsq.trans (e1b.trans (by linarith)))
    (hXint.trans (by linarith)) (hYint.trans (by linarith))
  have hτ' : P.real T ≤ (2 * Real.exp (1 / 2)) * ((L : ℝ) ^ 8)⁻¹ := by linarith
  have htail := tail_term_le hL1 (by positivity : (0 : ℝ) ≤ 2 + 2 * m)
    (by positivity : (0 : ℝ) ≤ 2 * Real.exp (1 / 2)) hτ'
  have hfin : |cov[Zt ev βa a, Zt ev βb b; P]| ≤ |cov[Sa, Sb; P]| +
      ((L : ℝ) ^ 4)⁻¹ * ((2 + 2 * m + 2 * Real.exp (1 / 2)) * (1 + 2 * (2 + 2 * m)) / 2) := by
    have := abs_sub_abs_le_abs_sub (cov[Zt ev βa a, Zt ev βb b; P]) (cov[Sa, Sb; P])
    linarith
  refine hfin.trans ?_
  have hL4 : 0 ≤ ((L : ℝ) ^ 4)⁻¹ := by positivity
  have hE : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  have hmono : ((L : ℝ) ^ 4)⁻¹ * ((2 + 2 * m + 2 * Real.exp (1 / 2)) * (1 + 2 * (2 + 2 * m)) / 2)
      ≤ ((L : ℝ) ^ 4)⁻¹ * ((2 + 2 * A * (2 + Real.logb 2 L) ^ p + 4 * Real.exp (1 / 2)) *
            (1 + 2 * (2 + 2 * A * (2 + Real.logb 2 L) ^ p)) / 2) := by
    apply mul_le_mul_of_nonneg_left _ hL4
    rw [hmdef]
    have : 0 ≤ (1 + 2 * (2 + 2 * (A * (2 + Real.logb 2 L) ^ p))) := by positivity
    have h2 : 2 + 2 * (A * (2 + Real.logb 2 L) ^ p) + 2 * Real.exp (1 / 2)
        ≤ 2 + 2 * A * (2 + Real.logb 2 L) ^ p + 4 * Real.exp (1 / 2) := by nlinarith
    have := mul_le_mul_of_nonneg_right h2 this
    have e : 2 + 2 * A * (2 + Real.logb 2 L) ^ p = 2 + 2 * (A * (2 + Real.logb 2 L) ^ p) := by ring
    rw [e]
    linarith
  linarith

/-- **Four corners, far regime, for the thermal traces** (eq. (6.10)). The pairs are
`(r₃, r₄) = (L - k, L)` at temperatures `(β₂, β₁)` and `(r₁, r₂) = (L' - k', L')`. -/
theorem far_four_GUE [IsProbabilityMeasure P] (hJN : JohanssonNordenstamGUEMinors)
    (hJN4 : JohanssonNordenstamGUEMinors4)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    {r₁ r₂ r₃ r₄ L : ℕ} (hr₁ : 2 ≤ r₁) (hr₄L : r₄ ≤ L)
    (hlog : Real.logb 2 L ≤ 2 * Real.logb 2 r₁) {β : ℝ} (hβ1 : β ≤ 1)
    (h₁₂ : PairOK r₁ r₂ 1) (h₃₄ : PairOK r₃ r₄ 1) (h₁₃ : PairOK r₁ r₃ β)
    (h₁₄ : PairOK r₁ r₄ β) (h₂₃ : PairOK r₂ r₃ β) (h₂₄ : PairOK r₂ r₄ β)
    (hp₁₂ : CornerPairLaw P (by have := h₁₂.2.1; omega) (ev r₁) (ev r₂))
    (hp₃₄ : CornerPairLaw P (by have := h₃₄.2.1; omega) (ev r₃) (ev r₄))
    (hquad : CornerQuadLaw P (by have := h₁₄.2.1; omega) (by have := h₂₄.2.1; omega)
      (by have := h₃₄.2.1; omega) (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ A : ℝ} {p : ℕ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hA : 0 ≤ A)
    (hm₁ : ∀ N : ℕ, ∫ ω, Zt ev β₁ N ω ^ 8 ∂P ≤ A * (2 + Real.logb 2 N) ^ p)
    (hm₂ : ∀ N : ℕ, ∫ ω, Zt ev β₂ N ω ^ 8 ∂P ≤ A * (2 + Real.logb 2 N) ^ p) :
    |cov[fun ω => Zt ev β₁ r₄ ω * Zt ev β₂ r₃ ω, fun ω => Zt ev β₁ r₂ ω * Zt ev β₂ r₁ ω; P]|
      ≤ 24 * β ^ 2 * ((Cenv β₁ * Cenv β₂) ^ 2 * (2 + Real.logb 2 L) ^ 4)
        + ((L : ℝ) ^ 4)⁻¹ * ((2 + 4 * (A * (2 + Real.logb 2 L) ^ p) + 4 * Real.exp (1 / 2)) *
            (1 + 2 * (2 + 4 * (A * (2 + Real.logb 2 L) ^ p))) / 2) := by
  have g₁₂ := h₁₂.2.1
  have g₂₃ := h₂₃.2.1
  have g₃₄ := h₃₄.2.1
  have hL1 : 1 ≤ L := by omega
  have hβ0 : 0 ≤ β := le_trans (by positivity) h₁₃.2.2.2.2
  have hle : ∀ {N : ℕ}, r₁ ≤ N → N ≤ L → 2 ≤ N ∧ Real.logb 2 L ≤ 2 * Real.logb 2 N :=
    fun {N} h1 h2 => ⟨by omega, hlog.trans (by linarith [logb_mono_nat h1])⟩
  set x₀ := x0 L with hx₀
  set σ₁ := EdgeBounds.paperTau β₂ r₁ with hσ₁
  set σ₂ := EdgeBounds.paperTau β₁ r₂ with hσ₂
  set σ₃ := EdgeBounds.paperTau β₂ r₃ with hσ₃
  set σ₄ := EdgeBounds.paperTau β₁ r₄ with hσ₄
  have hσpos : ∀ {β' : ℝ} {N : ℕ}, 0 < β' → 2 ≤ N → 0 < EdgeBounds.paperTau β' N :=
    fun {β'} {N} hb hN => (EdgeBounds.paperTau_facts hb (le_refl 0)
      (EdgeBounds.one_le_logb_two hN)).1
  have hσ₁0 : 0 < σ₁ := hσpos hβ₂ (by omega)
  have hσ₂0 : 0 < σ₂ := hσpos hβ₁ (by omega)
  have hσ₃0 : 0 < σ₃ := hσpos hβ₂ (by omega)
  have hσ₄0 : 0 < σ₄ := hσpos hβ₁ (by omega)
  have hf₁ := bddNonneg_tw (by omega : 1 ≤ r₁) hσ₁0.le x₀
  have hf₂ := bddNonneg_tw (by omega : 1 ≤ r₂) hσ₂0.le x₀
  have hf₃ := bddNonneg_tw (by omega : 1 ≤ r₃) hσ₃0.le x₀
  have hf₄ := bddNonneg_tw (by omega : 1 ≤ r₄) hσ₄0.le x₀
  have htr := abs_cov_four_trunc_le hJN hJN4 hβ0 hβ1 h₁₂ h₃₄ h₁₃ h₁₄ h₂₃ h₂₄ (hev r₁) (hev r₂)
    (hev r₃) (hev r₄) hp₁₂ hp₃₄ hquad hf₁ hf₂ hf₃ hf₄ (integrable_tw_envM (by omega) hσ₁0 x₀)
    (integrable_tw_envM (by omega) hσ₂0 x₀) (integrable_tw_envM (by omega) hσ₃0 x₀)
    (integrable_tw_envM (by omega) hσ₄0 x₀)
  -- the four thermal envelope integrals
  have hIle : ∀ {β' : ℝ} {N : ℕ}, 0 < β' → r₁ ≤ N → N ≤ L →
      ∫ X, tw N (EdgeBounds.paperTau β' N) x₀ X * envM N X ≤ Cenv β' * (2 + Real.logb 2 L) ∧
      0 ≤ ∫ X, tw N (EdgeBounds.paperTau β' N) x₀ X * envM N X := by
    intro β' N hb h1 h2
    obtain ⟨hN2, hlg⟩ := hle h1 h2
    refine ⟨(integral_tw_envM_le hN2 hb (paperTau_mul_x0_le hb hN2 hlg)).trans
      (mul_le_mul_of_nonneg_left (by linarith [logb_mono_nat h2]) (Cenv_nonneg hb)),
      integral_nonneg fun X => mul_nonneg (tw_nonneg _ _ _ _) (envM_nonneg _ _)⟩
  obtain ⟨I₁, I₁0⟩ := hIle hβ₂ le_rfl (by omega)
  obtain ⟨I₂, I₂0⟩ := hIle (N := r₂) hβ₁ (by omega) (by omega)
  obtain ⟨I₃, I₃0⟩ := hIle (N := r₃) hβ₂ (by omega) (by omega)
  obtain ⟨I₄, I₄0⟩ := hIle hβ₁ (by omega) hr₄L
  have hu0 : 0 ≤ 2 + Real.logb 2 L := by have := EdgeBounds.logb_two_nonneg L; linarith
  have hC₁ := Cenv_nonneg hβ₁
  have hC₂ := Cenv_nonneg hβ₂
  have htr' : |cov[fun ω => (∑ i, tw r₄ σ₄ x₀ (ev r₄ ω i)) * (∑ i, tw r₃ σ₃ x₀ (ev r₃ ω i)),
      fun ω => (∑ i, tw r₂ σ₂ x₀ (ev r₂ ω i)) * (∑ i, tw r₁ σ₁ x₀ (ev r₁ ω i)); P]|
      ≤ 24 * β ^ 2 * ((Cenv β₁ * Cenv β₂) ^ 2 * (2 + Real.logb 2 L) ^ 4) := by
    refine htr.trans ?_
    have c₂ : 0 ≤ Cenv β₂ * (2 + Real.logb 2 L) := mul_nonneg hC₂ hu0
    have c₁ : 0 ≤ Cenv β₁ * (2 + Real.logb 2 L) := mul_nonneg hC₁ hu0
    have h12 := mul_le_mul I₁ I₂ I₂0 c₂
    have h34 := mul_le_mul I₃ I₄ I₄0 c₂
    have := mul_le_mul h12 h34 (mul_nonneg I₃0 I₄0) (mul_nonneg c₂ c₁)
    calc 24 * β ^ 2 * (((∫ t, tw r₁ σ₁ x₀ t * envM r₁ t) * ∫ t, tw r₂ σ₂ x₀ t * envM r₂ t) *
          ((∫ t, tw r₃ σ₃ x₀ t * envM r₃ t) * ∫ t, tw r₄ σ₄ x₀ t * envM r₄ t))
        ≤ 24 * β ^ 2 * ((Cenv β₂ * (2 + Real.logb 2 L) * (Cenv β₁ * (2 + Real.logb 2 L))) *
          (Cenv β₂ * (2 + Real.logb 2 L) * (Cenv β₁ * (2 + Real.logb 2 L)))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 24 * β ^ 2 * ((Cenv β₁ * Cenv β₂) ^ 2 * (2 + Real.logb 2 L) ^ 4) := by ring
  -- tails
  set T : Set Ω := ((ev r₁) ⁻¹' EdgeBounds.tailSet r₁ x₀ ∪ (ev r₂) ⁻¹' EdgeBounds.tailSet r₂ x₀) ∪
    ((ev r₃) ⁻¹' EdgeBounds.tailSet r₃ x₀ ∪ (ev r₄) ⁻¹' EdgeBounds.tailSet r₄ x₀) with hT
  have hTm : MeasurableSet T :=
    (((hev r₁) (EdgeBounds.measurableSet_tailSet r₁ x₀)).union
      ((hev r₂) (EdgeBounds.measurableSet_tailSet r₂ x₀))).union
    (((hev r₃) (EdgeBounds.measurableSet_tailSet r₃ x₀)).union
      ((hev r₄) (EdgeBounds.measurableSet_tailSet r₄ x₀)))
  have hτ : P.real T ≤ (4 * Real.exp (1 / 2)) * ((L : ℝ) ^ 8)⁻¹ := by
    have t1 := tail_le ev hev hlaw (by omega : 1 ≤ r₁) hL1
    have t2 := tail_le ev hev hlaw (by omega : 1 ≤ r₂) hL1
    have t3 := tail_le ev hev hlaw (by omega : 1 ≤ r₃) hL1
    have t4 := tail_le ev hev hlaw (by omega : 1 ≤ r₄) hL1
    have u1 := measureReal_union_le (μ := P)
      ((ev r₁) ⁻¹' EdgeBounds.tailSet r₁ x₀ ∪ (ev r₂) ⁻¹' EdgeBounds.tailSet r₂ x₀)
      ((ev r₃) ⁻¹' EdgeBounds.tailSet r₃ x₀ ∪ (ev r₄) ⁻¹' EdgeBounds.tailSet r₄ x₀)
    have u2 := measureReal_union_le (μ := P) ((ev r₁) ⁻¹' EdgeBounds.tailSet r₁ x₀)
      ((ev r₂) ⁻¹' EdgeBounds.tailSet r₂ x₀)
    have u3 := measureReal_union_le (μ := P) ((ev r₃) ⁻¹' EdgeBounds.tailSet r₃ x₀)
      ((ev r₄) ⁻¹' EdgeBounds.tailSet r₄ x₀)
    linarith
  set m := A * (2 + Real.logb 2 L) ^ p with hmdef
  have hm0 : 0 ≤ m := by positivity
  have i8 : ∀ (β' : ℝ) (N : ℕ), Integrable (fun ω => Zt ev β' N ω ^ 8) P :=
    fun β' N => integrable_Zt_pow hev hlaw β' N 8
  have m₁ := moment8_le hA hm₂ (show r₁ ≤ L by omega)
  have m₂ := moment8_le hA hm₁ (show r₂ ≤ L by omega)
  have m₃ := moment8_le hA hm₂ (show r₃ ≤ L by omega)
  have m₄ := moment8_le hA hm₁ hr₄L
  set Z₁ := Zt ev β₂ r₁ with hZ₁
  set Z₂ := Zt ev β₁ r₂ with hZ₂
  set Z₃ := Zt ev β₂ r₃ with hZ₃
  set Z₄ := Zt ev β₁ r₄ with hZ₄
  have i8₁ : Integrable (fun ω => Z₁ ω ^ 8) P := i8 β₂ r₁
  have i8₂ : Integrable (fun ω => Z₂ ω ^ 8) P := i8 β₁ r₂
  have i8₃ : Integrable (fun ω => Z₃ ω ^ 8) P := i8 β₂ r₃
  have i8₄ : Integrable (fun ω => Z₄ ω ^ 8) P := i8 β₁ r₄
  have iX4 : Integrable (fun ω => 1 + Z₄ ω ^ 8) P := (integrable_const 1).add i8₄
  have iY2 : Integrable (fun ω => 1 + Z₂ ω ^ 8) P := (integrable_const 1).add i8₂
  have i43 : Integrable (fun ω => Z₄ ω ^ 8 + Z₃ ω ^ 8) P := i8₄.add i8₃
  have i432 : Integrable (fun ω => Z₄ ω ^ 8 + Z₃ ω ^ 8 + Z₂ ω ^ 8) P := i43.add i8₂
  have iX : Integrable (fun ω => 1 + Z₄ ω ^ 8 + Z₃ ω ^ 8) P :=
    ((integrable_const 1).add (i8 β₁ r₄)).add (i8 β₂ r₃)
  have iY : Integrable (fun ω => 1 + Z₂ ω ^ 8 + Z₁ ω ^ 8) P :=
    ((integrable_const 1).add (i8 β₁ r₂)).add (i8 β₂ r₁)
  have iXY : Integrable (fun ω => Z₄ ω ^ 8 + Z₃ ω ^ 8 + Z₂ ω ^ 8 + Z₁ ω ^ 8) P :=
    (((i8 β₁ r₄).add (i8 β₂ r₃)).add (i8 β₁ r₂)).add (i8 β₂ r₁)
  have mX : Measurable fun ω => Z₄ ω * Z₃ ω := (measurable_Zt hev β₁ r₄).mul (measurable_Zt hev β₂ r₃)
  have mY : Measurable fun ω => Z₂ ω * Z₁ ω := (measurable_Zt hev β₁ r₂).mul (measurable_Zt hev β₂ r₁)
  have hXB : ∀ ω, (Z₄ ω * Z₃ ω) ^ 2 ≤ 1 + Z₄ ω ^ 8 + Z₃ ω ^ 8 := fun ω => sq_mul_le_pow8
  have hYB : ∀ ω, (Z₂ ω * Z₁ ω) ^ 2 ≤ 1 + Z₂ ω ^ 8 + Z₁ ω ^ 8 := fun ω => sq_mul_le_pow8
  have hXYB : ∀ ω, (Z₄ ω * Z₃ ω * (Z₂ ω * Z₁ ω)) ^ 2 ≤ Z₄ ω ^ 8 + Z₃ ω ^ 8 + Z₂ ω ^ 8 + Z₁ ω ^ 8 :=
    fun ω => by
      have := sq_mul4_le_pow8 (a := Z₄ ω) (b := Z₃ ω) (c := Z₂ ω) (d := Z₁ ω)
      calc (Z₄ ω * Z₃ ω * (Z₂ ω * Z₁ ω)) ^ 2 = (Z₄ ω * Z₃ ω * Z₂ ω * Z₁ ω) ^ 2 := by ring
        _ ≤ _ := this
  have hX : MemLp (fun ω => Z₄ ω * Z₃ ω) 2 P := memLp_two_of_sq_le mX.aestronglyMeasurable iX hXB
  have hY : MemLp (fun ω => Z₂ ω * Z₁ ω) 2 P := memLp_two_of_sq_le mY.aestronglyMeasurable iY hYB
  have hXY : MemLp ((fun ω => Z₄ ω * Z₃ ω) * (fun ω => Z₂ ω * Z₁ ω)) 2 P :=
    memLp_two_of_sq_le (mX.mul mY).aestronglyMeasurable iXY hXYB
  have eX : ∫ ω, (1 + Z₄ ω ^ 8 + Z₃ ω ^ 8) ∂P ≤ 1 + 2 * m := by
    rw [integral_add iX4 i8₃, integral_add (integrable_const 1) i8₄]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith
  have eY : ∫ ω, (1 + Z₂ ω ^ 8 + Z₁ ω ^ 8) ∂P ≤ 1 + 2 * m := by
    rw [integral_add iY2 i8₁, integral_add (integrable_const 1) i8₂]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith
  have eXY : ∫ ω, (Z₄ ω ^ 8 + Z₃ ω ^ 8 + Z₂ ω ^ 8 + Z₁ ω ^ 8) ∂P ≤ 4 * m := by
    rw [integral_add i432 i8₁, integral_add i43 i8₂, integral_add i8₄ i8₃]
    linarith
  obtain ⟨-, -, hXsq, hXint⟩ := int_sq_int_le mX iX hXB
  obtain ⟨-, -, hYsq, hYint⟩ := int_sq_int_le mY iY hYB
  have hm1 : ∫ ω, ((Z₄ ω * Z₃ ω) * (Z₂ ω * Z₁ ω)) ^ 2 ∂P ≤ 2 + 4 * m :=
    ((integral_mono hXY.integrable_sq iXY hXYB).trans eXY).trans (by linarith)
  have hS : ∀ (β' : ℝ) (N : ℕ), (fun ω => ∑ i, tw N (EdgeBounds.paperTau β' N) x₀ (ev N ω i))
      = fun ω => tTrace N (EdgeBounds.paperTau β' N) x₀ (ev N ω) := fun β' N => rfl
  have hX' : MemLp (fun ω => (∑ i, tw r₄ σ₄ x₀ (ev r₄ ω i)) * (∑ i, tw r₃ σ₃ x₀ (ev r₃ ω i))) 2 P :=
    memLp_mul_sum_of_bddNonneg (hev r₄) (hev r₃) hf₄ hf₃
  have hY' : MemLp (fun ω => (∑ i, tw r₂ σ₂ x₀ (ev r₂ ω i)) * (∑ i, tw r₁ σ₁ x₀ (ev r₁ ω i))) 2 P :=
    memLp_mul_sum_of_bddNonneg (hev r₂) (hev r₁) hf₂ hf₁
  have hΔ := abs_cov_sub_cov_le_M (P := P) (X := fun ω => Z₄ ω * Z₃ ω)
    (X' := fun ω => (∑ i, tw r₄ σ₄ x₀ (ev r₄ ω i)) * (∑ i, tw r₃ σ₃ x₀ (ev r₃ ω i)))
    (Y := fun ω => Z₂ ω * Z₁ ω)
    (Y' := fun ω => (∑ i, tw r₂ σ₂ x₀ (ev r₂ ω i)) * (∑ i, tw r₁ σ₁ x₀ (ev r₁ ω i)))
    hTm hX hY hXY hX' hY'
    (fun ω => mul_nonneg (trunc_nonneg ev β₁ x₀ r₄ ω) (trunc_nonneg ev β₂ x₀ r₃ ω))
    (fun ω => mul_le_mul (trunc_le ev β₁ x₀ r₄ ω) (trunc_le ev β₂ x₀ r₃ ω)
      (trunc_nonneg ev β₂ x₀ r₃ ω) (Zt_nonneg ev β₁ r₄ ω))
    (fun ω => mul_nonneg (trunc_nonneg ev β₁ x₀ r₂ ω) (trunc_nonneg ev β₂ x₀ r₁ ω))
    (fun ω => mul_le_mul (trunc_le ev β₁ x₀ r₂ ω) (trunc_le ev β₂ x₀ r₁ ω)
      (trunc_nonneg ev β₂ x₀ r₁ ω) (Zt_nonneg ev β₁ r₂ ω))
    (fun ω hω => ⟨by
        rw [trunc_eq_off ev β₁ x₀ r₄ (fun h => hω (Or.inr (Or.inr h))),
          trunc_eq_off ev β₂ x₀ r₃ (fun h => hω (Or.inr (Or.inl h)))],
      by
        rw [trunc_eq_off ev β₁ x₀ r₂ (fun h => hω (Or.inl (Or.inr h))),
          trunc_eq_off ev β₂ x₀ r₁ (fun h => hω (Or.inl (Or.inl h)))]⟩)
    (ε := ((L : ℝ) ^ 4)⁻¹) (M := 2 + 4 * m) (by positivity)
    hm1 (hXsq.trans (eX.trans (by linarith))) (hYsq.trans (eY.trans (by linarith)))
    (hXint.trans (by linarith)) (hYint.trans (by linarith))
  have htail := tail_term_le hL1 (by positivity : (0 : ℝ) ≤ 2 + 4 * m)
    (by positivity : (0 : ℝ) ≤ 4 * Real.exp (1 / 2)) hτ
  have := abs_sub_abs_le_abs_sub (cov[fun ω => Z₄ ω * Z₃ ω, fun ω => Z₂ ω * Z₁ ω; P])
    (cov[fun ω => (∑ i, tw r₄ σ₄ x₀ (ev r₄ ω i)) * (∑ i, tw r₃ σ₃ x₀ (ev r₃ ω i)),
      fun ω => (∑ i, tw r₂ σ₂ x₀ (ev r₂ ω i)) * (∑ i, tw r₁ σ₁ x₀ (ev r₁ ω i)); P])
  have e2 : 2 + 4 * m + 4 * Real.exp (1 / 2)
      = 2 + 4 * (A * (2 + Real.logb 2 L) ^ p) + 4 * Real.exp (1 / 2) := by rw [hmdef]
  linarith

end MellinAveraging.Defect.Cov

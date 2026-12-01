import MellinAveraging.I5Compare.I5Prime

/-!
# The χ facts for the Dumitriu–Edelman bond laws

`GUE.chiLaw J` is the law of `b = √Y`, `Y = (Σ_{i<2J} xᵢ²)/2` with `x ~ N(0,1)^{2J}`, so
`Y ~ Gamma(J,1)`. We prove:

* `integral_exp_mul_sq_chiLaw`: `E e^{θ b²} = (1-θ)^{-J}` for `θ < 1` (the Gamma mgf);
* `mom_chiLaw_even`: `E b^{2m} = J(J+1)⋯(J+m-1)` (`dePoch J m`), from the derivatives of the mgf;
* `hasExpMoments_chiLaw`, `mom_chiLaw_pos`, `ae_nonneg_chiLaw`;
* `integral_exp_mul_abs_sub_sqrt_chiLaw_le`: `E e^{s|b-√J|} ≤ 3 e^{4s²}` for `J ≥ 1`, `s ≥ 0`;
* `chiFacts`: the structure `ChiFacts L` of `I5Prime.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

noncomputable section

/-! ### One coordinate -/

lemma gaussianPDFReal_mul_exp_sq (θ x : ℝ) :
    gaussianPDFReal 0 1 x * rexp (θ * (x ^ 2 / 2)) =
      (√(2 * π))⁻¹ * rexp (-((1 - θ) / 2) * x ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma integrable_exp_mul_sq_half_gaussianReal {θ : ℝ} (hθ : θ < 1) :
    Integrable (fun x => rexp (θ * (x ^ 2 / 2))) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_mul_exp_sq]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

lemma integral_exp_mul_sq_half_gaussianReal_sq {θ : ℝ} (hθ : θ < 1) :
    (∫ x, rexp (θ * (x ^ 2 / 2)) ∂(gaussianReal 0 1)) ^ 2 = (1 - θ)⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussianPDFReal_mul_exp_sq]
  have h1 : 0 < 1 - θ := by linarith
  rw [integral_const_mul, integral_gaussian, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

/-! ### The Gaussian vector and `Y = Σ xᵢ²/2` -/

/-- The Gaussian vector behind `GUE.chiLaw J`. -/
abbrev chiGauss (J : ℕ) : Measure (Fin J ⊕ Fin J → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- `Y = (Σ xᵢ²)/2`, so that `GUE.chiLaw J` is the law of `√Y`. -/
def chiY (J : ℕ) (x : Fin J ⊕ Fin J → ℝ) : ℝ := (∑ i, x i ^ 2) / 2

lemma chiY_nonneg {J : ℕ} (x : Fin J ⊕ Fin J → ℝ) : 0 ≤ chiY J x := by
  unfold chiY; positivity

lemma continuous_chiY (J : ℕ) : Continuous (chiY J) := by
  unfold chiY; fun_prop

lemma measurable_sqrt_chiY (J : ℕ) : Measurable fun x => √(chiY J x) :=
  (continuous_chiY J).measurable.sqrt

lemma chiLaw_eq (J : ℕ) : GUE.chiLaw J = (chiGauss J).map fun x => √(chiY J x) := rfl

lemma exp_mul_chiY (J : ℕ) (θ : ℝ) (x : Fin J ⊕ Fin J → ℝ) :
    rexp (θ * chiY J x) = ∏ i, rexp (θ * (x i ^ 2 / 2)) := by
  rw [chiY, ← Real.exp_sum, Finset.sum_div, Finset.mul_sum]

lemma integrable_exp_mul_chiY (J : ℕ) {θ : ℝ} (hθ : θ < 1) :
    Integrable (fun x => rexp (θ * chiY J x)) (chiGauss J) := by
  simp_rw [exp_mul_chiY]
  exact Integrable.fintype_prod (f := fun _ y => rexp (θ * (y ^ 2 / 2)))
    fun _ => integrable_exp_mul_sq_half_gaussianReal hθ

lemma integral_exp_mul_chiY (J : ℕ) {θ : ℝ} (hθ : θ < 1) :
    ∫ x, rexp (θ * chiY J x) ∂(chiGauss J) = ((1 - θ) ^ J)⁻¹ := by
  simp_rw [exp_mul_chiY]
  rw [integral_fintype_prod_eq_pow (fun y => rexp (θ * (y ^ 2 / 2))), Fintype.card_sum,
    Fintype.card_fin, ← two_mul, pow_mul, integral_exp_mul_sq_half_gaussianReal_sq hθ, inv_pow]

/-! ### Item 2 and item 4 -/

/-- `b ≥ 0` almost surely. -/
theorem ae_nonneg_chiLaw (J : ℕ) : ∀ᵐ y ∂(GUE.chiLaw J), 0 ≤ y := by
  rw [chiLaw_eq, ae_map_iff (p := fun y : ℝ => 0 ≤ y) (measurable_sqrt_chiY J).aemeasurable
    measurableSet_Ici]
  exact ae_of_all _ fun x => Real.sqrt_nonneg _

theorem integrable_exp_mul_sq_chiLaw {J : ℕ} {θ : ℝ} (hθ : θ < 1) :
    Integrable (fun y => rexp (θ * y ^ 2)) (GUE.chiLaw J) := by
  rw [chiLaw_eq, integrable_map_measure (by fun_prop) (measurable_sqrt_chiY J).aemeasurable]
  refine (integrable_exp_mul_chiY J hθ).congr (ae_of_all _ fun x => ?_)
  simp [Real.sq_sqrt (chiY_nonneg x)]

/-- **The Gamma(J) mgf**: `E e^{θ b²} = (1-θ)^{-J}` for `θ < 1`. -/
theorem integral_exp_mul_sq_chiLaw {J : ℕ} {θ : ℝ} (hθ : θ < 1) :
    ∫ y, rexp (θ * y ^ 2) ∂(GUE.chiLaw J) = ((1 - θ) ^ J)⁻¹ := by
  rw [chiLaw_eq, integral_map (measurable_sqrt_chiY J).aemeasurable (by fun_prop)]
  simp_rw [Real.sq_sqrt (chiY_nonneg _)]
  exact integral_exp_mul_chiY J hθ

/-! ### Moments -/

lemma mom_chiLaw_two_mul (J m : ℕ) :
    mom (GUE.chiLaw J) (2 * m) = ∫ x, chiY J x ^ m ∂(chiGauss J) := by
  rw [mom, chiLaw_eq, integral_map (measurable_sqrt_chiY J).aemeasurable (by fun_prop)]
  simp_rw [pow_mul, Real.sq_sqrt (chiY_nonneg _)]

lemma zero_mem_interior_integrableExpSet_chiY (J : ℕ) :
    (0 : ℝ) ∈ interior (integrableExpSet (chiY J) (chiGauss J)) := by
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (Iio_mem_nhds one_pos) fun t ht => integrable_exp_mul_chiY J ht

lemma iteratedDeriv_inv_one_sub_pow (J m : ℕ) {t : ℝ} (ht : t < 1) :
    iteratedDeriv m (fun t : ℝ => ((1 - t) ^ J)⁻¹) t = dePoch J m * ((1 - t) ^ (J + m))⁻¹ := by
  induction m generalizing t with
  | zero => simp [dePoch]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m (fun t : ℝ => ((1 - t) ^ J)⁻¹) =ᶠ[𝓝 t]
        fun u => dePoch J m * ((1 - u) ^ (J + m))⁻¹ :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun u hu => ih hu
    have h1 : 0 < 1 - t := by linarith
    have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h3 : HasDerivAt (fun u : ℝ => dePoch J m * ((1 - u) ^ (J + m))⁻¹)
        (dePoch J m * (-(↑(J + m) * (1 - t) ^ (J + m - 1) * -1) / ((1 - t) ^ (J + m)) ^ 2)) t :=
      ((h2.fun_pow (J + m)).inv (pow_ne_zero _ h1.ne')).const_mul (dePoch J m)
    have hd : dePoch J (m + 1) = dePoch J m * (J + m) := Finset.prod_range_succ _ _
    rw [heq.deriv_eq, h3.deriv, hd, ← add_assoc]
    rcases Nat.eq_zero_or_pos (J + m) with h0 | h0
    · have hJ : (J : ℝ) + m = 0 := by exact_mod_cast h0
      simp [h0, hJ]
    · obtain ⟨k, hk⟩ : ∃ k, J + m = k + 1 := ⟨J + m - 1, by omega⟩
      have hk' : (J : ℝ) + m = k + 1 := by exact_mod_cast hk
      rw [hk, hk', Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/-- **Even moments**: `E b^{2m} = E Y^m = J(J+1)⋯(J+m-1)`. -/
theorem mom_chiLaw_even (J m : ℕ) : mom (GUE.chiLaw J) (2 * m) = dePoch J m := by
  have h := iteratedDeriv_mgf_zero (zero_mem_interior_integrableExpSet_chiY J) m
  simp only [Pi.pow_apply] at h
  rw [mom_chiLaw_two_mul, ← h]
  have heq : mgf (chiY J) (chiGauss J) =ᶠ[𝓝 0] fun t => ((1 - t) ^ J)⁻¹ :=
    Filter.eventually_of_mem (Iio_mem_nhds one_pos) fun t ht => integral_exp_mul_chiY J ht
  rw [heq.iteratedDeriv_eq, iteratedDeriv_inv_one_sub_pow J m one_pos]
  simp

/-- Exponential moments of all orders. -/
theorem hasExpMoments_chiLaw (J : ℕ) : HasExpMoments (GUE.chiLaw J) := by
  intro s _
  refine ((integrable_exp_mul_sq_chiLaw (J := J) (θ := 1 / 4) (by norm_num)).const_mul
    (rexp (s ^ 2))).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (|y| / 2 - s), sq_abs y]

lemma integrable_pow_chiLaw (J r : ℕ) : Integrable (fun y => y ^ r) (GUE.chiLaw J) :=
  hasExpMoments_hasAllMoments (hasExpMoments_chiLaw J) r

/-- All moments are positive (`J ≥ 1`). -/
theorem mom_chiLaw_pos {J : ℕ} (hJ : 1 ≤ J) (r : ℕ) : 0 < mom (GUE.chiLaw J) r := by
  have h0 : 0 ≤ᵐ[GUE.chiLaw J] fun y => y ^ r :=
    (ae_nonneg_chiLaw J).mono fun y hy => pow_nonneg hy r
  refine (integral_nonneg_of_ae h0).lt_of_ne fun h => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae h0 (integrable_pow_chiLaw J r)).mp h.symm
  have h2 : mom (GUE.chiLaw J) (2 * 1) = 0 := by
    rw [mom]
    refine integral_eq_zero_of_ae (hz.mono fun y hy => ?_)
    simp only [Pi.zero_apply] at hy ⊢
    rw [eq_zero_of_pow_eq_zero hy]
    simp
  rw [mom_chiLaw_even] at h2
  simp [dePoch] at h2
  omega

/-- **The χ facts** for the Dumitriu–Edelman bond laws. -/
theorem chiFacts (L : ℕ) : ChiFacts L where
  expMoments j := hasExpMoments_chiLaw _
  pos j r := mom_chiLaw_pos (by omega) r
  even j m := by
    rw [bondLawDE, mom_chiLaw_even]
    push_cast
    rfl

/-! ### Concentration of `b` around `√J` -/

lemma inv_pow_le_exp_mul {u c : ℝ} (hu : 0 < u) (h : 1 ≤ u * rexp c) (J : ℕ) :
    (u ^ J)⁻¹ ≤ rexp (J * c) := by
  rw [inv_le_iff_one_le_mul₀' (pow_pos hu J), Real.exp_nat_mul, ← mul_pow]
  exact one_le_pow₀ h

/-- Domination by `c₀ + c₁ e^{θ₁ y²} + c₂ e^{θ₂ y²}` (`θᵢ < 1`) on `y ≥ 0` gives integrability
under `chiLaw J` and the bound `c₀ + c₁ (1-θ₁)^{-J} + c₂ (1-θ₂)^{-J}`. -/
lemma chiLaw_dom (J : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    {c₀ c₁ c₂ θ₁ θ₂ : ℝ} (h1 : θ₁ < 1) (h2 : θ₂ < 1)
    (hb : ∀ y, 0 ≤ y → f y ≤ c₀ + c₁ * rexp (θ₁ * y ^ 2) + c₂ * rexp (θ₂ * y ^ 2)) :
    Integrable f (GUE.chiLaw J) ∧
      ∫ y, f y ∂(GUE.chiLaw J) ≤ c₀ + c₁ * ((1 - θ₁) ^ J)⁻¹ + c₂ * ((1 - θ₂) ^ J)⁻¹ := by
  have hi1 := (integrable_exp_mul_sq_chiLaw (J := J) h1).const_mul c₁
  have hi2 := (integrable_exp_mul_sq_chiLaw (J := J) h2).const_mul c₂
  have hg1 : Integrable (fun y => c₀ + c₁ * rexp (θ₁ * y ^ 2)) (GUE.chiLaw J) :=
    (integrable_const c₀).add hi1
  have hg : Integrable (fun y => c₀ + c₁ * rexp (θ₁ * y ^ 2) + c₂ * rexp (θ₂ * y ^ 2))
      (GUE.chiLaw J) := hg1.add hi2
  have hfi : Integrable f (GUE.chiLaw J) :=
    hg.mono' hf.aestronglyMeasurable ((ae_nonneg_chiLaw J).mono fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]; exact hb y hy)
  refine ⟨hfi, (integral_mono_ae hfi hg ((ae_nonneg_chiLaw J).mono fun y hy => hb y hy)).trans_eq
    ?_⟩
  rw [integral_add hg1 hi2, integral_add (integrable_const c₀) hi1,
    integral_const, integral_const_mul, integral_const_mul, integral_exp_mul_sq_chiLaw h1,
    integral_exp_mul_sq_chiLaw h2]
  simp

/-- Integrability of `e^{s|b - c|}`. -/
theorem integrable_exp_mul_abs_sub_chiLaw (J : ℕ) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    Integrable (fun y => rexp (s * |y - c|)) (GUE.chiLaw J) := by
  refine ((hasExpMoments_chiLaw J s hs).const_mul (rexp (s * |c|))).mono' (by fun_prop)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have : |y - c| ≤ |y| + |c| := abs_sub _ _
  nlinarith

theorem integrable_exp_mul_abs_sub_sqrt_chiLaw (J : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y => rexp (s * |y - √J|)) (GUE.chiLaw J) :=
  integrable_exp_mul_abs_sub_chiLaw J hs _

/-- **Sub-Gaussian concentration of `b` around `√J`**: `E e^{s|b-√J|} ≤ 3 e^{4s²}`. -/
theorem integral_exp_mul_abs_sub_sqrt_chiLaw_le {J : ℕ} (hJ : 1 ≤ J) {s : ℝ} (hs : 0 ≤ s) :
    ∫ y, rexp (s * |y - √J|) ∂(GUE.chiLaw J) ≤ 3 * rexp (4 * s ^ 2) := by
  have ha : 0 < √(J : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hJ)
  have haJ : (J : ℝ) = √(J : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg J)).symm
  generalize √(J : ℝ) = a at ha haJ ⊢
  have hcont : Continuous fun y : ℝ => rexp (s * |y - a|) := by fun_prop
  have hf0 : ∀ y, 0 ≤ rexp (s * |y - a|) := fun y => (Real.exp_pos _).le
  have hsplit : ∀ y, rexp (s * |y - a|) ≤ rexp (s * (y - a)) + rexp (s * (a - y)) := by
    intro y
    rcases le_total y a with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      linarith [Real.exp_pos (s * (y - a))]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [Real.exp_pos (s * (a - y))]
  -- the lower tail: `√J - b ≤ (J - b²)/√J` when `b ≤ √J`
  have hA : ∀ y, 0 ≤ y → rexp (s * (a - y)) ≤ 1 + rexp (s * a) * rexp (-(s / a) * y ^ 2) := by
    intro y hy
    rw [← Real.exp_add]
    rcases le_total y a with h | h
    · have key : s * a + -(s / a) * y ^ 2 - s * (a - y) = s * y * (a - y) / a := by
        field_simp; ring
      have : 0 ≤ s * y * (a - y) / a :=
        div_nonneg (mul_nonneg (mul_nonneg hs hy) (sub_nonneg.mpr h)) ha.le
      have := Real.exp_le_exp.mpr (show s * (a - y) ≤ s * a + -(s / a) * y ^ 2 by linarith)
      linarith
    · have : rexp (s * (a - y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h))
      linarith [Real.exp_pos (s * a + -(s / a) * y ^ 2)]
  have hx : 0 ≤ s / a := div_nonneg hs ha.le
  have hC : rexp (s * a) * ((1 - -(s / a)) ^ J)⁻¹ ≤ rexp (s ^ 2) := by
    have h := inv_pow_le_exp_mul (u := 1 - -(s / a)) (c := (s / a) ^ 2 - s / a) (by linarith)
      (by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((s / a) ^ 2 - s / a))
          (show (0 : ℝ) ≤ 1 - -(s / a) by linarith)
        nlinarith [pow_nonneg hx 3]) J
    calc rexp (s * a) * ((1 - -(s / a)) ^ J)⁻¹
        ≤ rexp (s * a) * rexp (J * ((s / a) ^ 2 - s / a)) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = rexp (s ^ 2) := by
          rw [← Real.exp_add]; congr 1; rw [haJ]; field_simp; ring
  have e2 : rexp (s ^ 2) ≤ rexp (4 * s ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  have e3 : 1 ≤ rexp (4 * s ^ 2) := Real.one_le_exp (by positivity)
  rcases le_or_gt s a with hsa | hsa
  · -- upper tail, `s ≤ √J`: `b - √J ≤ (b² - J)/(2√J)`
    have hθ0 : 0 ≤ s / (2 * a) := by positivity
    have hθ : s / (2 * a) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hb : ∀ y, 0 ≤ y → rexp (s * |y - a|) ≤ 1 + rexp (-(s * a / 2)) *
        rexp (s / (2 * a) * y ^ 2) + rexp (s * a) * rexp (-(s / a) * y ^ 2) := by
      intro y hy
      have hB : rexp (s * (y - a)) ≤ rexp (-(s * a / 2)) * rexp (s / (2 * a) * y ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have key : -(s * a / 2) + s / (2 * a) * y ^ 2 - s * (y - a) = s * (y - a) ^ 2 / (2 * a) := by
          field_simp; ring
        have : 0 ≤ s * (y - a) ^ 2 / (2 * a) := by positivity
        linarith
      linarith [hsplit y, hA y hy]
    obtain ⟨-, hI⟩ := chiLaw_dom J hcont hf0 (by linarith) (by linarith) hb
    refine hI.trans ?_
    set θ := s / (2 * a) with hθ_def
    have h := inv_pow_le_exp_mul (u := 1 - θ) (c := θ + 2 * θ ^ 2) (by linarith)
      (by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (θ + 2 * θ ^ 2))
          (show (0 : ℝ) ≤ 1 - θ by linarith)
        nlinarith [mul_nonneg (sq_nonneg θ) (show (0 : ℝ) ≤ 1 - 2 * θ by linarith)]) J
    have hB : rexp (-(s * a / 2)) * ((1 - θ) ^ J)⁻¹ ≤ rexp (s ^ 2 / 2) := by
      calc rexp (-(s * a / 2)) * ((1 - θ) ^ J)⁻¹
          ≤ rexp (-(s * a / 2)) * rexp (J * (θ + 2 * θ ^ 2)) :=
            mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ = rexp (s ^ 2 / 2) := by
            rw [← Real.exp_add]; congr 1; rw [haJ, hθ_def]; field_simp; ring
    have e1 : rexp (s ^ 2 / 2) ≤ rexp (4 * s ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  · -- upper tail, `s > √J`: `s b ≤ b²/2 + s²/2`
    have hb : ∀ y, 0 ≤ y → rexp (s * |y - a|) ≤ 1 + rexp (s ^ 2 / 2) *
        rexp (1 / 2 * y ^ 2) + rexp (s * a) * rexp (-(s / a) * y ^ 2) := by
      intro y hy
      have hB : rexp (s * (y - a)) ≤ rexp (s ^ 2 / 2) * rexp (1 / 2 * y ^ 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s - y), mul_nonneg hs ha.le])
      linarith [hsplit y, hA y hy]
    obtain ⟨-, hI⟩ := chiLaw_dom J hcont hf0 (by norm_num) (by linarith) hb
    refine hI.trans ?_
    have h := inv_pow_le_exp_mul (u := 1 - 1 / 2) (c := 1) (by norm_num)
      (by linarith [Real.add_one_le_exp 1]) J
    have hB : rexp (s ^ 2 / 2) * ((1 - 1 / 2) ^ J)⁻¹ ≤ rexp (4 * s ^ 2) := by
      calc rexp (s ^ 2 / 2) * ((1 - 1 / 2) ^ J)⁻¹ ≤ rexp (s ^ 2 / 2) * rexp (J * 1) :=
            mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ ≤ rexp (4 * s ^ 2) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            rw [haJ]
            nlinarith
    linarith

end

end MellinAveraging.I5Compare

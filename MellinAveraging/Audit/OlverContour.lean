import MellinAveraging.Audit.OlverExpansion

/-!
# The edge contour on a general vertical line `Re τ = c`

The vertical-line representation `HermiteEdgeB.lineInt_eq` holds on *every* vertical line. Taking
the line `a = T³ + c T` (instead of `a = T³ + T`) and rescaling gives the edge integrand on the
line `τ = c + i u` (`edgeIntegrandC`), whose integral does not depend on `c`
(`integral_edgeIntegrandC_eq`). For `0 < c ≤ 1` the integrand is dominated by
`exp(c³/3 - c ξ - c u²/4)` (`norm_edgeIntegrandC_le`) and has the second-order expansion

  `edgeIntegrandC = kern c ξ u · (1 - ε τ⁴/4) + O(ε² (2+|u|)^{10} exp(c³/3 - c ξ - c u²/4))`

(`norm_edgeIntegrandC_sub_le`), exactly as on the line `c = 1` (`OlverExpansion.lean`).
Integrating, with the Gaussian integral `∫ (2+|u|)^{10} e^{-c u²/4} du ≤ c^{-11} · const`
(`bndInt_le`), and choosing `c = (1 + |ξ|)⁻¹` (so that `e^{-c ξ} ≤ e`) gives the expansion of
`J_N` with an error *polynomial* in `|ξ|`, uniformly on the whole real line
(`norm_edgeJ_sub_le_poly`):

  `|J_N(ξ) - (Ai(ξ) - (ε/4) Ai''''(ξ))| ≤ C ε² (1 + |ξ|)^{11}`.
-/

open Complex MeasureTheory Filter Set
open scoped Real

noncomputable section

namespace MellinAveraging.Audit.OlverEdge

open MellinAveraging.Hermite MellinAveraging.Airy MellinAveraging.HermiteEdgeB

/-! ## The integrand on the line `τ = c + i u` -/

/-- The edge integrand `(1 + τ/T²)^N exp(T²τ²/2 - T⁴τ - ξτ)` on the line `τ = c + i u`. -/
def edgeIntegrandC (N : ℕ) (c ξ u : ℝ) : ℂ :=
  (1 + ((c : ℂ) + u * I) / (edgeT N : ℂ) ^ 2) ^ N *
    cexp ((edgeT N : ℂ) ^ 2 * ((c : ℂ) + u * I) ^ 2 / 2 -
      (edgeT N : ℂ) ^ 4 * ((c : ℂ) + u * I) - ξ * ((c : ℂ) + u * I))

/-- `(2π)⁻¹ ∫ edgeIntegrandC N c ξ u du`. -/
def edgeJC (N : ℕ) (c ξ : ℝ) : ℂ := (2 * π : ℂ)⁻¹ * ∫ u : ℝ, edgeIntegrandC N c ξ u

lemma edgeIntegrandC_one (N : ℕ) (ξ u : ℝ) : edgeIntegrandC N 1 ξ u = edgeIntegrand N ξ u := by
  simp only [edgeIntegrandC, edgeIntegrand, Complex.ofReal_one]

lemma lineInt_edgeC {N : ℕ} (hN : 0 < N) (c ξ : ℝ) :
    lineInt N (edgeT N ^ 3 + c * edgeT N) (2 * edgeT N ^ 3 + ξ / edgeT N) =
      ((edgeT N ^ (3 * N + 1) * Real.exp (edgeT N ^ 6 / 2 + edgeT N ^ 2 * ξ +
        ξ ^ 2 / (2 * edgeT N ^ 2)) : ℝ) : ℂ) * ∫ u : ℝ, edgeIntegrandC N c ξ u := by
  have hT0 : 0 < edgeT N := edgeT_pos hN
  set T := edgeT N with hT
  set g : ℝ → ℂ := fun s => (((T ^ 3 + c * T : ℝ) : ℂ) + s * I) ^ N *
    gaussLine ((T ^ 3 + c * T) - (2 * T ^ 3 + ξ / T)) s with hg
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  have key : ∀ u : ℝ, g (T * u) = ((T ^ (3 * N) * Real.exp (T ^ 6 / 2 + T ^ 2 * ξ +
      ξ ^ 2 / (2 * T ^ 2)) : ℝ) : ℂ) * edgeIntegrandC N c ξ u := by
    intro u
    have e1 : (((T ^ 3 + c * T : ℝ) : ℂ) + ((T * u : ℝ) : ℂ) * I) =
        (T : ℂ) ^ 3 * (1 + ((c : ℂ) + u * I) / (T : ℂ) ^ 2) := by
      push_cast; field_simp; ring
    have e2 : ((((T ^ 3 + c * T) - (2 * T ^ 3 + ξ / T) : ℝ) : ℂ) + ((T * u : ℝ) : ℂ) * I) ^ 2 / 2 =
        ((T ^ 6 / 2 + T ^ 2 * ξ + ξ ^ 2 / (2 * T ^ 2) : ℝ) : ℂ) +
        ((T : ℂ) ^ 2 * ((c : ℂ) + u * I) ^ 2 / 2 - (T : ℂ) ^ 4 * ((c : ℂ) + u * I) -
          ξ * ((c : ℂ) + u * I)) := by
      push_cast; field_simp; ring
    simp only [hg, gaussLine]
    rw [e1, e2, Complex.exp_add, mul_pow, edgeIntegrandC, ← hT]
    push_cast
    rw [← pow_mul]
    ring
  have hsub := Measure.integral_comp_mul_left g T
  rw [abs_inv, abs_of_pos hT0] at hsub
  have hint : lineInt N (T ^ 3 + c * T) (2 * T ^ 3 + ξ / T) = (T : ℂ) * ∫ u : ℝ, g (T * u) := by
    rw [hsub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hT0.ne',
      Complex.ofReal_one, one_mul]
    rfl
  rw [hint]
  simp_rw [key]
  rw [integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  ring

/-- The edge integral does not depend on the vertical line. -/
theorem integral_edgeIntegrandC_eq {N : ℕ} (hN : 0 < N) (c ξ : ℝ) :
    ∫ u : ℝ, edgeIntegrandC N c ξ u = ∫ u : ℝ, edgeIntegrand N ξ u := by
  have hT0 : 0 < edgeT N := edgeT_pos hN
  have h1 := lineInt_edgeC hN c ξ
  have h2 := lineInt_edgeC hN 1 ξ
  rw [lineInt_eq] at h1 h2
  have hpos : (0 : ℝ) < edgeT N ^ (3 * N + 1) * Real.exp (edgeT N ^ 6 / 2 + edgeT N ^ 2 * ξ +
      ξ ^ 2 / (2 * edgeT N ^ 2)) := by positivity
  have hne : ((edgeT N ^ (3 * N + 1) * Real.exp (edgeT N ^ 6 / 2 + edgeT N ^ 2 * ξ +
      ξ ^ 2 / (2 * edgeT N ^ 2)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have h3 := mul_left_cancel₀ hne (h1.symm.trans h2)
  rw [h3]
  simp_rw [edgeIntegrandC_one]

theorem edgeJC_eq {N : ℕ} (hN : 0 < N) (c ξ : ℝ) : edgeJC N c ξ = edgeJ N ξ := by
  rw [edgeJC, edgeJ, integral_edgeIntegrandC_eq hN]

/-! ## Gaussian domination on the line `Re τ = c` -/

theorem norm_edgeIntegrandC_le {N : ℕ} (hN : 0 < N) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ξ u : ℝ) :
    ‖edgeIntegrandC N c ξ u‖ ≤ Real.exp (c ^ 3 / 3 - c * ξ - c * u ^ 2 / 4) := by
  have hT0 := edgeT_pos hN
  have hT1 := one_le_edgeT hN
  have h6 : (N : ℝ) = edgeT N ^ 6 := (edgeT_pow_six N).symm
  set T := edgeT N with hT
  set ε : ℝ := (T ^ 2)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hTε : T ^ 2 * ε = 1 := by rw [hε]; field_simp
  have hε1 : ε ≤ 1 := by rw [hε]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hT1)
  have hcε0 : 0 ≤ c * ε := by positivity
  have hcε1 : c * ε ≤ 1 := by nlinarith
  have hz : (1 : ℂ) + ((c : ℂ) + u * I) / (T : ℂ) ^ 2 =
      ((1 + c * ε : ℝ) : ℂ) + ((ε * u : ℝ) : ℂ) * I := by
    rw [hε]; push_cast; ring
  have h1cε : (1 + c * ε) ^ 2 ≠ 0 := by positivity
  have hnz : ‖(1 : ℂ) + ((c : ℂ) + u * I) / (T : ℂ) ^ 2‖ ≤
      (1 + c * ε) * Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2)) := by
    have hB : 0 ≤ (1 + c * ε) * Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2)) := by
      positivity
    refine le_of_pow_le_pow_left₀ two_ne_zero hB ?_
    have hexp := Real.add_one_le_exp (ε ^ 2 * u ^ 2 / (1 + c * ε) ^ 2)
    have e : ((2 : ℕ) : ℝ) * (ε ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2)) =
        ε ^ 2 * u ^ 2 / (1 + c * ε) ^ 2 := by
      push_cast; field_simp
    have hsq : ((1 + c * ε) * Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2))) ^ 2 =
        (1 + c * ε) ^ 2 * Real.exp (ε ^ 2 * u ^ 2 / (1 + c * ε) ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul, e]
    rw [hz, Complex.sq_norm, Complex.normSq_add_mul_I, hsq]
    have e2 : (1 + c * ε) ^ 2 + (ε * u) ^ 2 =
        (1 + c * ε) ^ 2 * (ε ^ 2 * u ^ 2 / (1 + c * ε) ^ 2 + 1) := by
      field_simp; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hpowN : ‖(1 : ℂ) + ((c : ℂ) + u * I) / (T : ℂ) ^ 2‖ ^ N ≤
      Real.exp (N * (c * ε - (c * ε) ^ 2 / 2 + (c * ε) ^ 3 / 3)) *
        Real.exp (N * (ε ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2))) := by
    calc ‖(1 : ℂ) + ((c : ℂ) + u * I) / (T : ℂ) ^ 2‖ ^ N
        ≤ ((1 + c * ε) * Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2))) ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) hnz N
      _ = (1 + c * ε) ^ N * Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2)) ^ N := mul_pow _ _ _
      _ ≤ Real.exp (c * ε - (c * ε) ^ 2 / 2 + (c * ε) ^ 3 / 3) ^ N *
            Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2)) ^ N := by
          gcongr; exact one_add_le_exp_cubic hcε0
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hexp : ‖cexp ((T : ℂ) ^ 2 * ((c : ℂ) + u * I) ^ 2 / 2 - (T : ℂ) ^ 4 * ((c : ℂ) + u * I) -
      ξ * ((c : ℂ) + u * I))‖ = Real.exp (T ^ 2 * (c ^ 2 - u ^ 2) / 2 - T ^ 4 * c - ξ * c) := by
    rw [Complex.norm_exp]; congr 1
    have : (T : ℂ) ^ 2 * ((c : ℂ) + u * I) ^ 2 / 2 - (T : ℂ) ^ 4 * ((c : ℂ) + u * I) -
        ξ * ((c : ℂ) + u * I) =
        ((T ^ 2 * (c ^ 2 - u ^ 2) / 2 - T ^ 4 * c - ξ * c : ℝ) : ℂ) +
          ((T ^ 2 * c * u - T ^ 4 * u - ξ * u : ℝ) : ℂ) * I := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [this, re_ofReal_add_ofReal_mul_I]
  have hNε1 : (N : ℝ) * ε = T ^ 4 := by
    rw [h6, show T ^ 6 * ε = T ^ 4 * (T ^ 2 * ε) by ring, hTε, mul_one]
  have hNε2 : (N : ℝ) * ε ^ 2 = T ^ 2 := by
    rw [h6, show T ^ 6 * ε ^ 2 = T ^ 2 * (T ^ 2 * ε) ^ 2 by ring, hTε]; ring
  have hNε3 : (N : ℝ) * ε ^ 3 = 1 := by
    rw [h6, show T ^ 6 * ε ^ 3 = (T ^ 2 * ε) ^ 3 by ring, hTε]; ring
  have hkey : T ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2) ≤ T ^ 2 * u ^ 2 / 2 - c * u ^ 2 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have e : (T ^ 2 * u ^ 2 / 2 - c * u ^ 2 / 4) * (2 * (1 + c * ε) ^ 2) =
        T ^ 2 * u ^ 2 + c * u ^ 2 * (3 - (c * ε) ^ 2) / 2 := by
      linear_combination (2 * c * u ^ 2 + c ^ 2 * ε * u ^ 2) * hTε
    have h3 : 0 ≤ c * u ^ 2 * (3 - (c * ε) ^ 2) / 2 := by
      have : (c * ε) ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ 3 - (c * ε) ^ 2 := by linarith
      positivity
    linarith [e, h3]
  calc ‖edgeIntegrandC N c ξ u‖
      = ‖(1 : ℂ) + ((c : ℂ) + u * I) / (T : ℂ) ^ 2‖ ^ N *
          ‖cexp ((T : ℂ) ^ 2 * ((c : ℂ) + u * I) ^ 2 / 2 - (T : ℂ) ^ 4 * ((c : ℂ) + u * I) -
            ξ * ((c : ℂ) + u * I))‖ := by
        rw [edgeIntegrandC, norm_mul, norm_pow]
    _ ≤ (Real.exp (N * (c * ε - (c * ε) ^ 2 / 2 + (c * ε) ^ 3 / 3)) *
          Real.exp (N * (ε ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2)))) *
          Real.exp (T ^ 2 * (c ^ 2 - u ^ 2) / 2 - T ^ 4 * c - ξ * c) := by
        rw [hexp]; exact mul_le_mul_of_nonneg_right hpowN (Real.exp_pos _).le
    _ = Real.exp (N * (c * ε - (c * ε) ^ 2 / 2 + (c * ε) ^ 3 / 3) +
          N * (ε ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2)) +
          (T ^ 2 * (c ^ 2 - u ^ 2) / 2 - T ^ 4 * c - ξ * c)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (c ^ 3 / 3 - c * ξ - c * u ^ 2 / 4) := by
        apply Real.exp_le_exp.2
        have f1 : (N : ℝ) * (c * ε - (c * ε) ^ 2 / 2 + (c * ε) ^ 3 / 3) =
            c * T ^ 4 - c ^ 2 * T ^ 2 / 2 + c ^ 3 / 3 := by
          linear_combination c * hNε1 - c ^ 2 / 2 * hNε2 + c ^ 3 / 3 * hNε3
        have f2 : (N : ℝ) * (ε ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2)) =
            T ^ 2 * u ^ 2 / (2 * (1 + c * ε) ^ 2) := by
          rw [← hNε2]; ring
        rw [f1, f2]
        linarith [hkey]

theorem continuous_edgeIntegrandC (N : ℕ) (c ξ : ℝ) : Continuous (edgeIntegrandC N c ξ) := by
  unfold edgeIntegrandC; fun_prop

theorem integrable_edgeIntegrandC {N : ℕ} (hN : 0 < N) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ξ : ℝ) : Integrable (edgeIntegrandC N c ξ) := by
  refine (integrable_exp_quad (a := c / 4) (by positivity) (c ^ 3 / 3 - c * ξ) 0).mono'
    (continuous_edgeIntegrandC N c ξ).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  refine (norm_edgeIntegrandC_le hN hc0 hc1 ξ u).trans (le_of_eq ?_)
  congr 1; ring

theorem norm_kern_le_C {c : ℝ} (hc : 0 ≤ c) (ξ u : ℝ) :
    ‖kern c ξ u‖ ≤ Real.exp (c ^ 3 / 3 - c * ξ - c * u ^ 2 / 4) := by
  rw [norm_kern]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  apply Real.exp_le_exp.2
  nlinarith [mul_nonneg hc (sq_nonneg u)]

/-! ## Second-order pointwise expansion on the line `Re τ = c` -/

/-- `|edgeIntegrandC - kern·(1 - ε τ⁴/4)| ≤ 16 ε² (2+|u|)^{10} exp(c³/3 - cξ - cu²/4)`. -/
theorem norm_edgeIntegrandC_sub_le {N : ℕ} (hN : 0 < N) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ξ u : ℝ) :
    ‖edgeIntegrandC N c ξ u -
        kern c ξ u * (1 - (edgeEps N : ℂ) / 4 * ((c : ℂ) + u * I) ^ 4)‖ ≤
      16 * edgeEps N ^ 2 * (2 + |u|) ^ 10 * Real.exp (c ^ 3 / 3 - c * ξ - c * u ^ 2 / 4) := by
  have hT0 := edgeT_pos hN
  have hT1 := one_le_edgeT hN
  have h6 : (N : ℝ) = edgeT N ^ 6 := (edgeT_pow_six N).symm
  have hε0 := edgeEps_pos hN
  have hε1 := edgeEps_le_one hN
  set T := edgeT N with hT
  set ε := edgeEps N with hε
  have hεT : ε = (T ^ 2)⁻¹ := rfl
  have hTε : T ^ 2 * ε = 1 := by rw [hεT]; field_simp
  have hNε3 : (N : ℝ) * ε ^ 3 = 1 := by
    rw [h6, show T ^ 6 * ε ^ 3 = (T ^ 2 * ε) ^ 3 by ring, hTε]; ring
  set D := Real.exp (c ^ 3 / 3 - c * ξ - c * u ^ 2 / 4) with hD
  have hD0 : 0 < D := Real.exp_pos _
  set τ : ℂ := (c : ℂ) + u * I with hτ
  set r := ‖τ‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hru : 1 + r ≤ 2 + |u| := by
    have h1 := norm_ctr_le c u
    rw [abs_of_pos hc0] at h1
    linarith
  have hI := norm_edgeIntegrandC_le hN hc0 hc1 ξ u
  have hK := norm_kern_le_C hc0.le ξ u
  rw [← hD] at hI hK
  set w : ℂ := τ / (T : ℂ) ^ 2 with hw
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  have hnw : ‖w‖ = ε * r := by
    rw [hw, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0, hεT, hr]
    ring
  suffices hmain : ‖edgeIntegrandC N c ξ u - kern c ξ u * (1 - (ε : ℂ) / 4 * τ ^ 4)‖ ≤
      16 * ε ^ 2 * (1 + r) ^ 10 * D by
    refine hmain.trans ?_
    have : 0 ≤ 16 * ε ^ 2 := by positivity
    have hpow10 : (1 + r) ^ 10 ≤ (2 + |u|) ^ 10 := pow_le_pow_left₀ (by linarith) hru 10
    calc 16 * ε ^ 2 * (1 + r) ^ 10 * D ≤ 16 * ε ^ 2 * (2 + |u|) ^ 10 * D := by gcongr
      _ = _ := rfl
  have hτ4 : ‖(ε : ℂ) / 4 * τ ^ 4‖ = ε / 4 * r ^ 4 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0, norm_pow, hr]
    norm_num
  rcases le_or_gt ‖w‖ (1 / 2) with hsmall | hbig
  · -- small `w`: Taylor expansion of `log (1 + w)`
    have hw1 : ‖w‖ < 1 := by linarith
    have h1w : (1 : ℂ) + w ≠ 0 := by
      intro h
      have : w = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at hw1
      exact lt_irrefl _ hw1
    set L := Complex.log (1 + w) with hL
    set ρ : ℂ := (N : ℂ) * (L - (w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4)) with hρ
    have hlogb := Complex.norm_log_sub_logTaylor_le 4 hw1
    rw [show (4 : ℕ) + 1 = 5 from rfl, logTaylor_five, ← hL] at hlogb
    have hρb : ‖ρ‖ ≤ ε ^ 2 * r ^ 5 := by
      have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h5 : ‖L - (w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4)‖ ≤ ‖w‖ ^ 5 * 2 / 5 := by
        refine hlogb.trans ?_
        push_cast
        have := mul_le_mul_of_nonneg_left hinv (pow_nonneg (norm_nonneg w) 5)
        linarith
      rw [hρ, norm_mul, Complex.norm_natCast]
      calc (N : ℝ) * ‖L - (w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4)‖ ≤ N * (‖w‖ ^ 5 * 2 / 5) :=
            mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg N)
        _ = (N * ε ^ 3) * ε ^ 2 * r ^ 5 * (2 / 5) := by rw [hnw]; ring
        _ ≤ ε ^ 2 * r ^ 5 := by
            rw [hNε3]; nlinarith [pow_nonneg hr0 5, sq_nonneg ε]
    set a : ℂ := -((ε : ℂ) / 4 * τ ^ 4) + ρ with ha
    have hident : edgeIntegrandC N c ξ u = kern c ξ u * cexp a := by
      have hpow : (1 + τ / (T : ℂ) ^ 2) ^ N = cexp ((N : ℂ) * L) := by
        rw [Complex.exp_nat_mul, hL, Complex.exp_log h1w]
      have hNc : (N : ℂ) = (T : ℂ) ^ 6 := by exact_mod_cast h6
      have hεc : (ε : ℂ) = ((T : ℂ) ^ 2)⁻¹ := by rw [hεT]; push_cast; ring
      rw [edgeIntegrandC, ← hT, ← hτ, hpow, kern, ← hτ, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [ha, hρ, hw, hNc, hεc]
      field_simp
      ring
    have hE : edgeIntegrandC N c ξ u - kern c ξ u * (1 - (ε : ℂ) / 4 * τ ^ 4) =
        kern c ξ u * ((cexp a - 1 - a) + ρ) := by
      rw [hident, ha]; ring
    have hka : ‖kern c ξ u‖ * ‖cexp a‖ ≤ D := by
      rw [← norm_mul, ← hident]; exact hI
    have hab : ‖a‖ ≤ 2 * ε * (1 + r) ^ 5 := by
      have h1 : ‖a‖ ≤ ε / 4 * r ^ 4 + ε ^ 2 * r ^ 5 := by
        rw [ha]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, hτ4]; linarith
      have h2 : r ^ 4 ≤ (1 + r) ^ 5 := (pow_le_pow_left₀ hr0 (by linarith) 4).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num))
      have h3 : r ^ 5 ≤ (1 + r) ^ 5 := pow_le_pow_left₀ hr0 (by linarith) 5
      have h5 : ε ^ 2 * r ^ 5 ≤ ε * (1 + r) ^ 5 :=
        mul_le_mul (by nlinarith) h3 (pow_nonneg hr0 5) hε0.le
      have h6' : ε / 4 * r ^ 4 ≤ ε / 4 * (1 + r) ^ 5 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h7 : 0 ≤ ε * (1 + r) ^ 5 := by positivity
      linarith
    have ha2 : ‖a‖ ^ 2 ≤ 4 * (ε ^ 2 * (1 + r) ^ 10) := by
      calc ‖a‖ ^ 2 ≤ (2 * ε * (1 + r) ^ 5) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
        _ = 4 * (ε ^ 2 * (1 + r) ^ 10) := by ring
    have hρ2 : ‖ρ‖ ≤ ε ^ 2 * (1 + r) ^ 10 :=
      hρb.trans (mul_le_mul_of_nonneg_left (pow_le_one_add_pow_ten hr0 (by norm_num))
        (sq_nonneg ε))
    rw [hE, norm_mul]
    have hb1 : ‖(cexp a - 1 - a) + ρ‖ ≤ (2 + ‖cexp a‖) * ‖a‖ ^ 2 + ‖ρ‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_exp_sub_one_sub_le a)
    have hk0 : 0 ≤ ‖kern c ξ u‖ := norm_nonneg _
    calc ‖kern c ξ u‖ * ‖(cexp a - 1 - a) + ρ‖
        ≤ ‖kern c ξ u‖ * ((2 + ‖cexp a‖) * ‖a‖ ^ 2 + ‖ρ‖) :=
          mul_le_mul_of_nonneg_left hb1 hk0
      _ = (2 * ‖kern c ξ u‖ + ‖kern c ξ u‖ * ‖cexp a‖) * ‖a‖ ^ 2 + ‖kern c ξ u‖ * ‖ρ‖ := by
          ring
      _ ≤ (2 * D + D) * (4 * (ε ^ 2 * (1 + r) ^ 10)) + D * (ε ^ 2 * (1 + r) ^ 10) := by
          gcongr
      _ ≤ 16 * ε ^ 2 * (1 + r) ^ 10 * D := by
          have : 0 ≤ ε ^ 2 * (1 + r) ^ 10 * D := by positivity
          linarith
  · -- large `w`: crude bound, `1 ≤ 4 ε² r²`
    have h4 : 1 ≤ 4 * ε ^ 2 * r ^ 2 := by
      rw [hnw] at hbig; nlinarith
    have hb : ‖edgeIntegrandC N c ξ u - kern c ξ u * (1 - (ε : ℂ) / 4 * τ ^ 4)‖ ≤
        D * (2 + r ^ 4) := by
      calc _ ≤ ‖edgeIntegrandC N c ξ u‖ + ‖kern c ξ u‖ * ‖1 - (ε : ℂ) / 4 * τ ^ 4‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ D + D * (1 + ε / 4 * r ^ 4) := by
            gcongr
            refine (norm_sub_le _ _).trans ?_
            rw [norm_one, hτ4]
        _ ≤ D * (2 + r ^ 4) := by
            nlinarith [mul_nonneg (mul_nonneg hD0.le (pow_nonneg hr0 4))
              (by linarith : (0 : ℝ) ≤ 1 - ε / 4)]
    refine hb.trans ?_
    have e1 : r ^ 2 ≤ (1 + r) ^ 10 := pow_le_one_add_pow_ten hr0 (by norm_num)
    have e2 : r ^ 6 ≤ (1 + r) ^ 10 := pow_le_one_add_pow_ten hr0 (by norm_num)
    have e3 : 2 + r ^ 4 ≤ 4 * ε ^ 2 * r ^ 2 * (2 + r ^ 4) := by
      have h := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 2 + r ^ 4)
      linarith
    have e4 : 4 * ε ^ 2 * r ^ 2 * (2 + r ^ 4) ≤ 12 * ε ^ 2 * (1 + r) ^ 10 := by
      have h7 : r ^ 2 * (2 + r ^ 4) ≤ 3 * (1 + r) ^ 10 := by
        have : r ^ 2 * (2 + r ^ 4) = 2 * r ^ 2 + r ^ 6 := by ring
        rw [this]; linarith
      have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 4 * ε ^ 2)
      linarith
    have e5 : 0 ≤ ε ^ 2 * (1 + r) ^ 10 := by positivity
    calc D * (2 + r ^ 4) ≤ D * (16 * ε ^ 2 * (1 + r) ^ 10) :=
          mul_le_mul_of_nonneg_left (by linarith [e3.trans e4]) hD0.le
      _ = 16 * ε ^ 2 * (1 + r) ^ 10 * D := by ring

/-! ## The Gaussian moment integral -/

/-- `∫ 16 (2+|u|)^{10} e^{-c u²/4} du`. -/
def bndInt (c : ℝ) : ℝ := ∫ u : ℝ, 16 * (2 + |u|) ^ 10 * Real.exp (-(c * u ^ 2 / 4))

theorem integrable_bnd {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => 16 * (2 + |u|) ^ 10 * Real.exp (-(c * u ^ 2 / 4))) := by
  refine ((integrable_exp_quad (a := c / 4) (by positivity) 2 1).const_mul
    (16 * (Nat.factorial 10 : ℝ))).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  have hf : (0 : ℝ) < Nat.factorial 10 := by positivity
  have h1 := Real.pow_div_factorial_le_exp (2 + |u|) (by positivity) 10
  rw [div_le_iff₀ hf] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc 16 * (2 + |u|) ^ 10 * Real.exp (-(c * u ^ 2 / 4))
      ≤ 16 * (Real.exp (2 + |u|) * Nat.factorial 10) * Real.exp (-(c * u ^ 2 / 4)) := by
        gcongr
    _ = 16 * (Nat.factorial 10 : ℝ) * Real.exp (2 + 1 * |u| - c / 4 * u ^ 2) := by
        rw [mul_comm (Real.exp _) _, mul_assoc, mul_assoc, ← Real.exp_add]
        ring_nf

theorem bndInt_nonneg (c : ℝ) : 0 ≤ bndInt c :=
  integral_nonneg fun u => by positivity

/-- Scaling: `∫ (2+|u|)^{10} e^{-c u²/4} ≤ c^{-11} ∫ (2+|u|)^{10} e^{-u²/4}` for `0 < c ≤ 1`. -/
theorem bndInt_le {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) : bndInt c ≤ c⁻¹ ^ 11 * bndInt 1 := by
  set s := √c with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hc0
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hc1
  have hss : s ^ 2 = c := Real.sq_sqrt hc0.le
  have hcs : c ≤ s := by
    rw [hs, Real.le_sqrt hc0.le hc0.le]; nlinarith
  set G : ℝ → ℝ := fun v => 16 * (2 + |v|) ^ 10 * Real.exp (-(1 * v ^ 2 / 4)) with hG
  have hGi : Integrable G := integrable_bnd one_pos
  have hGs : Integrable (fun u : ℝ => G (s * u)) := hGi.comp_mul_left' hs0.ne'
  have hpt : ∀ u : ℝ, 16 * (2 + |u|) ^ 10 * Real.exp (-(c * u ^ 2 / 4)) ≤
      s⁻¹ ^ 10 * G (s * u) := by
    intro u
    simp only [hG]
    have he : -(1 * (s * u) ^ 2 / 4) = -(c * u ^ 2 / 4) := by rw [mul_pow, hss]; ring
    rw [he, abs_mul, abs_of_pos hs0]
    have h1 : 2 + |u| ≤ s⁻¹ * (2 + s * |u|) := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
      have : 1 ≤ s⁻¹ := one_le_inv_iff₀.2 ⟨hs0, hs1⟩
      linarith
    have h2 : (2 + |u|) ^ 10 ≤ (s⁻¹ * (2 + s * |u|)) ^ 10 :=
      pow_le_pow_left₀ (by positivity) h1 10
    rw [mul_pow] at h2
    have h3 : 0 ≤ Real.exp (-(c * u ^ 2 / 4)) := (Real.exp_pos _).le
    calc 16 * (2 + |u|) ^ 10 * Real.exp (-(c * u ^ 2 / 4))
        ≤ 16 * (s⁻¹ ^ 10 * (2 + s * |u|) ^ 10) * Real.exp (-(c * u ^ 2 / 4)) := by gcongr
      _ = s⁻¹ ^ 10 * (16 * (2 + s * |u|) ^ 10 * Real.exp (-(c * u ^ 2 / 4))) := by ring
  have hmono := integral_mono (integrable_bnd hc0) (hGs.const_mul (s⁻¹ ^ 10)) hpt
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_inv, abs_of_pos hs0,
    smul_eq_mul] at hmono
  have hb1 : bndInt 1 = ∫ v : ℝ, G v := rfl
  rw [← hb1] at hmono
  rw [bndInt]
  have hinv : s⁻¹ ≤ c⁻¹ := inv_anti₀ hc0 hcs
  have hs10 : s⁻¹ ^ 11 ≤ c⁻¹ ^ 11 := pow_le_pow_left₀ (by positivity) hinv 11
  calc ∫ u : ℝ, 16 * (2 + |u|) ^ 10 * Real.exp (-(c * u ^ 2 / 4))
      ≤ s⁻¹ ^ 10 * (s⁻¹ * bndInt 1) := hmono
    _ = s⁻¹ ^ 11 * bndInt 1 := by ring
    _ ≤ c⁻¹ ^ 11 * bndInt 1 := by gcongr; exact bndInt_nonneg 1

/-! ## The integrated expansion with a polynomial error -/

/-- **Integrated expansion on the line `Re τ = c`.** -/
theorem norm_edgeJC_sub_le {N : ℕ} (hN : 0 < N) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (ξ : ℝ) :
    ‖edgeJC N c ξ - (Gk 0 c ξ - (edgeEps N : ℂ) / 4 * Gk 4 c ξ)‖ ≤
      edgeEps N ^ 2 * Real.exp (c ^ 3 / 3 - c * ξ) * ((2 * π)⁻¹ * bndInt c) := by
  set ε := edgeEps N with hε
  have hi0 := integrable_pow_mul_kern 0 hc0 (ξ : ℂ)
  have hi4 := integrable_pow_mul_kern 4 hc0 (ξ : ℂ)
  have hiE := integrable_edgeIntegrandC hN hc0 hc1 ξ
  have hsplit : edgeJC N c ξ - (Gk 0 c ξ - (ε : ℂ) / 4 * Gk 4 c ξ) =
      (2 * π : ℂ)⁻¹ * ∫ u : ℝ, (edgeIntegrandC N c ξ u -
        kern c ξ u * (1 - (ε : ℂ) / 4 * ((c : ℂ) + u * I) ^ 4)) := by
    have e : ∀ u : ℝ, edgeIntegrandC N c ξ u -
        kern c ξ u * (1 - (ε : ℂ) / 4 * ((c : ℂ) + u * I) ^ 4) =
        edgeIntegrandC N c ξ u - (-((c : ℂ) + u * I)) ^ 0 * kern c ξ u +
          (ε : ℂ) / 4 * ((-((c : ℂ) + u * I)) ^ 4 * kern c ξ u) := by
      intro u; ring
    simp_rw [e]
    have j1 : Integrable (fun u : ℝ =>
        edgeIntegrandC N c ξ u - (-((c : ℂ) + u * I)) ^ 0 * kern c ξ u) := hiE.sub hi0
    have j2 : Integrable (fun u : ℝ =>
        (ε : ℂ) / 4 * ((-((c : ℂ) + u * I)) ^ 4 * kern c ξ u)) := hi4.const_mul _
    rw [integral_add j1 j2, integral_sub hiE hi0, integral_const_mul, edgeJC, Gk, Gk]
    ring
  rw [hsplit, norm_mul]
  have hg : Integrable (fun u : ℝ => ε ^ 2 * Real.exp (c ^ 3 / 3 - c * ξ) *
      (16 * (2 + |u|) ^ 10 * Real.exp (-(c * u ^ 2 / 4)))) :=
    (integrable_bnd hc0).const_mul _
  have hb := norm_integral_le_of_norm_le hg (Eventually.of_forall fun u => by
    have := norm_edgeIntegrandC_sub_le hN hc0 hc1 ξ u
    refine this.trans (le_of_eq ?_)
    rw [show c ^ 3 / 3 - c * ξ - c * u ^ 2 / 4 = (c ^ 3 / 3 - c * ξ) + -(c * u ^ 2 / 4) by ring,
      Real.exp_add]
    ring)
  rw [integral_const_mul] at hb
  rw [norm_two_pi_inv, bndInt]
  have hpos : 0 ≤ (2 * π)⁻¹ := by positivity
  calc (2 * π)⁻¹ * ‖∫ u : ℝ, (edgeIntegrandC N c ξ u -
        kern c ξ u * (1 - (ε : ℂ) / 4 * ((c : ℂ) + u * I) ^ 4))‖
      ≤ (2 * π)⁻¹ * (ε ^ 2 * Real.exp (c ^ 3 / 3 - c * ξ) *
          ∫ u : ℝ, 16 * (2 + |u|) ^ 10 * Real.exp (-(c * u ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left hb hpos
    _ = _ := by ring

/-- The constant `(2π)⁻¹ e^{4/3} ∫ 16 (2+|u|)^{10} e^{-u²/4} du`. -/
def polyCst : ℝ := (2 * π)⁻¹ * Real.exp (4 / 3) * bndInt 1

theorem polyCst_nonneg : 0 ≤ polyCst := by
  unfold polyCst
  have := bndInt_nonneg 1
  positivity

/-- **Global expansion of the edge integral, polynomial error**: for every real `ξ`,
`‖J_N(ξ) - (Ai(ξ) - (ε/4) Ai''''(ξ))‖ ≤ C ε² (1+|ξ|)^{11}`. Proof: move the contour to
`Re τ = c = (1+|ξ|)⁻¹`. -/
theorem norm_edgeJ_sub_le_poly {N : ℕ} (hN : 0 < N) (ξ : ℝ) :
    ‖edgeJ N ξ - (AiC ξ - (edgeEps N : ℂ) / 4 * Gk 4 1 ξ)‖ ≤
      polyCst * (1 + |ξ|) ^ 11 * edgeEps N ^ 2 := by
  set c : ℝ := (1 + |ξ|)⁻¹ with hc
  have hP : 1 ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ hP
  have h := norm_edgeJC_sub_le hN hc0 hc1 ξ
  rw [edgeJC_eq hN, Gk_indep 0 hc0, Gk_indep 4 hc0] at h
  rw [AiC]
  refine h.trans ?_
  have hexp : Real.exp (c ^ 3 / 3 - c * ξ) ≤ Real.exp (4 / 3) := by
    apply Real.exp_le_exp.2
    have h1 : c ^ 3 ≤ 1 := pow_le_one₀ hc0.le hc1
    have h2 : -(c * ξ) ≤ c * |ξ| := by
      have := mul_le_mul_of_nonneg_left (neg_le_abs ξ) hc0.le
      linarith
    have h3 : c * |ξ| ≤ 1 := by
      rw [hc, inv_mul_le_iff₀ (by positivity)]; linarith
    linarith
  have hB := bndInt_le hc0 hc1
  have hcinv : c⁻¹ = 1 + |ξ| := by rw [hc, inv_inv]
  rw [hcinv] at hB
  have hε2 : 0 ≤ edgeEps N ^ 2 := sq_nonneg _
  have hb0 : 0 ≤ bndInt c := bndInt_nonneg c
  have hb1 : 0 ≤ bndInt 1 := bndInt_nonneg 1
  have hpi : 0 ≤ (2 * π)⁻¹ := by positivity
  calc edgeEps N ^ 2 * Real.exp (c ^ 3 / 3 - c * ξ) * ((2 * π)⁻¹ * bndInt c)
      ≤ edgeEps N ^ 2 * Real.exp (4 / 3) * ((2 * π)⁻¹ * ((1 + |ξ|) ^ 11 * bndInt 1)) := by
        gcongr
    _ = polyCst * (1 + |ξ|) ^ 11 * edgeEps N ^ 2 := by rw [polyCst]; ring

end MellinAveraging.Audit.OlverEdge

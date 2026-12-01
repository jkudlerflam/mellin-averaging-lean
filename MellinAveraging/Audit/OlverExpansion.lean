import MellinAveraging.HermiteEdgeB.Representation

/-!
# Second-order expansion of the edge integral

(Restored from git commit `01a3820`, `HermiteEdgeB/Expansion.lean`, for the Olver audit.)

On the line `τ = 1 + i u` the edge integrand `(1 + τ/T²)^N exp(T²τ²/2 - T⁴τ - ξτ)` is

* dominated, uniformly in `N ≥ 1`, by the Gaussian `exp(1/3 - ξ - u²/4)`
  (`norm_edgeIntegrand_le`);
* equal to `exp(τ³/3 - ξτ) (1 - ε τ⁴/4) + O(ε² (2+|u|)^{10} exp(1/3 - ξ - u²/4))`,
  `ε = N^{-1/3}` (`norm_edgeIntegrand_sub_le`), from the Taylor expansion of `log(1 + w)`.

Integrating (`norm_edgeJ_sub_le`):

  `J_N(ξ) = Ai(ξ) - (ε/4) Ai''''(ξ) + O(ε² e^{-ξ})`,   `Ai'''' = 2 Ai' + ξ² Ai`
  (`Gk_four`).
-/

open Complex MeasureTheory Filter Set
open scoped Real

noncomputable section

namespace MellinAveraging.Audit.OlverEdge

open MellinAveraging.Hermite MellinAveraging.Airy MellinAveraging.HermiteEdgeB

/-! ## Elementary inequalities -/

theorem log_one_add_le_cubic {v : ℝ} (hv : 0 ≤ v) :
    Real.log (1 + v) ≤ v - v ^ 2 / 2 + v ^ 3 / 3 := by
  set g : ℝ → ℝ := fun v => v - v ^ 2 / 2 + v ^ 3 / 3 - Real.log (1 + v) with hg
  have hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (x ^ 3 / (1 + x)) x := by
    intro x hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by positivity
    have h1 : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_id' x).const_add 1).log hx1
      simpa using this
    have h2 := (((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub h1
    convert h2 using 1
    rw [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl, pow_one]
    field_simp
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x (le_of_lt hx)).deriv]
      have : 0 < x := hx
      positivity
  have h := hmono (Set.mem_Ici.2 (le_refl (0 : ℝ))) hv hv
  simp only [hg] at h
  norm_num at h
  linarith

theorem one_add_le_exp_cubic {v : ℝ} (hv : 0 ≤ v) :
    1 + v ≤ Real.exp (v - v ^ 2 / 2 + v ^ 3 / 3) := by
  calc 1 + v = Real.exp (Real.log (1 + v)) := (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.2 (log_one_add_le_cubic hv)

theorem norm_exp_sub_one_sub_le (a : ℂ) : ‖cexp a - 1 - a‖ ≤ (2 + ‖cexp a‖) * ‖a‖ ^ 2 := by
  rcases le_or_gt ‖a‖ 1 with h | h
  · calc ‖cexp a - 1 - a‖ ≤ ‖a‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le h
      _ ≤ (2 + ‖cexp a‖) * ‖a‖ ^ 2 := by nlinarith [norm_nonneg (cexp a), sq_nonneg ‖a‖]
  · have h2 : ‖a‖ ≤ ‖a‖ ^ 2 := by nlinarith
    have h1 : 1 ≤ ‖a‖ ^ 2 := by nlinarith
    calc ‖cexp a - 1 - a‖ ≤ ‖cexp a - 1‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ ‖cexp a‖ + ‖(1 : ℂ)‖ + ‖a‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖cexp a‖ + 1 + ‖a‖ := by rw [norm_one]
      _ ≤ (2 + ‖cexp a‖) * ‖a‖ ^ 2 := by nlinarith [norm_nonneg (cexp a)]

theorem abs_exp_sub_one_sub_le (t : ℝ) : |Real.exp t - 1 - t| ≤ (2 + Real.exp t) * t ^ 2 := by
  rcases le_or_gt |t| 1 with h | h
  · calc |Real.exp t - 1 - t| ≤ t ^ 2 := Real.abs_exp_sub_one_sub_id_le h
      _ ≤ (2 + Real.exp t) * t ^ 2 := by nlinarith [Real.exp_pos t, sq_nonneg t]
  · have ht2 : |t| ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    have h1 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    calc |Real.exp t - 1 - t| ≤ |Real.exp t| + |1| + |t| := by
          refine (abs_sub _ _).trans ?_; gcongr; exact abs_sub _ _
      _ = Real.exp t + 1 + |t| := by rw [abs_one, abs_of_pos (Real.exp_pos t)]
      _ ≤ (2 + Real.exp t) * t ^ 2 := by nlinarith [Real.exp_pos t]

lemma pow_le_one_add_pow_ten {r : ℝ} (hr : 0 ≤ r) {k : ℕ} (hk : k ≤ 10) :
    r ^ k ≤ (1 + r) ^ 10 :=
  (pow_le_pow_left₀ hr (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hk)

lemma logTaylor_five (w : ℂ) : logTaylor 5 w = w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 := by
  norm_num [logTaylor, Finset.sum_range_succ]
  ring

lemma norm_tau_le (u : ℝ) : ‖(1 : ℂ) + u * I‖ ≤ 1 + |u| := by
  simpa using norm_ctr_le 1 u

lemma re_ofReal_add_ofReal_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem norm_kern_one (ξ u : ℝ) : ‖kern 1 ξ u‖ = Real.exp (1 / 3 - u ^ 2 - ξ) := by
  rw [norm_kern]; congr 1
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem norm_kern_one_le (ξ u : ℝ) : ‖kern 1 ξ u‖ ≤ Real.exp (1 / 3 - ξ - u ^ 2 / 4) := by
  rw [norm_kern_one]
  exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg u])

/-! ## Gaussian domination of the edge integrand -/

theorem norm_edgeIntegrand_le {N : ℕ} (hN : 0 < N) (ξ u : ℝ) :
    ‖edgeIntegrand N ξ u‖ ≤ Real.exp (1 / 3 - ξ - u ^ 2 / 4) := by
  have hT0 := edgeT_pos hN
  have hT1 := one_le_edgeT hN
  have h6 : (N : ℝ) = edgeT N ^ 6 := (edgeT_pow_six N).symm
  set T := edgeT N with hT
  set ε : ℝ := (T ^ 2)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hTε : T ^ 2 * ε = 1 := by rw [hε]; field_simp
  have hε1 : ε ≤ 1 := by rw [hε]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hT1)
  have hz : (1 : ℂ) + (1 + u * I) / (T : ℂ) ^ 2 =
      ((1 + ε : ℝ) : ℂ) + ((ε * u : ℝ) : ℂ) * I := by
    rw [hε]; push_cast; ring
  have hnz : ‖(1 : ℂ) + (1 + u * I) / (T : ℂ) ^ 2‖ ≤
      (1 + ε) * Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2)) := by
    have hB : 0 ≤ (1 + ε) * Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2)) := by positivity
    refine le_of_pow_le_pow_left₀ two_ne_zero hB ?_
    have hexp := Real.add_one_le_exp (ε ^ 2 * u ^ 2 / (1 + ε) ^ 2)
    have e : ((2 : ℕ) : ℝ) * (ε ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2)) =
        ε ^ 2 * u ^ 2 / (1 + ε) ^ 2 := by
      have h1 : (1 + ε) ^ 2 ≠ 0 := by positivity
      push_cast; field_simp
    have hsq : ((1 + ε) * Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2))) ^ 2 =
        (1 + ε) ^ 2 * Real.exp (ε ^ 2 * u ^ 2 / (1 + ε) ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul, e]
    rw [hz, Complex.sq_norm, Complex.normSq_add_mul_I, hsq]
    calc (1 + ε) ^ 2 + (ε * u) ^ 2 = (1 + ε) ^ 2 * (ε ^ 2 * u ^ 2 / (1 + ε) ^ 2 + 1) := by
          field_simp; ring
      _ ≤ (1 + ε) ^ 2 * Real.exp (ε ^ 2 * u ^ 2 / (1 + ε) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hpowN : ‖(1 : ℂ) + (1 + u * I) / (T : ℂ) ^ 2‖ ^ N ≤
      Real.exp (N * (ε - ε ^ 2 / 2 + ε ^ 3 / 3)) *
        Real.exp (N * (ε ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2))) := by
    calc ‖(1 : ℂ) + (1 + u * I) / (T : ℂ) ^ 2‖ ^ N
        ≤ ((1 + ε) * Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2))) ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) hnz N
      _ = (1 + ε) ^ N * Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2)) ^ N := mul_pow _ _ _
      _ ≤ Real.exp (ε - ε ^ 2 / 2 + ε ^ 3 / 3) ^ N *
            Real.exp (ε ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2)) ^ N := by
          gcongr; exact one_add_le_exp_cubic hε0.le
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hexp : ‖cexp ((T : ℂ) ^ 2 * (1 + u * I) ^ 2 / 2 - (T : ℂ) ^ 4 * (1 + u * I) -
      ξ * (1 + u * I))‖ = Real.exp (T ^ 2 * (1 - u ^ 2) / 2 - T ^ 4 - ξ) := by
    rw [Complex.norm_exp]; congr 1
    have : (T : ℂ) ^ 2 * (1 + u * I) ^ 2 / 2 - (T : ℂ) ^ 4 * (1 + u * I) - ξ * (1 + u * I) =
        ((T ^ 2 * (1 - u ^ 2) / 2 - T ^ 4 - ξ : ℝ) : ℂ) +
          ((T ^ 2 * u - T ^ 4 * u - ξ * u : ℝ) : ℂ) * I := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [this, re_ofReal_add_ofReal_mul_I]
  have hNε1 : (N : ℝ) * ε = T ^ 4 := by
    rw [h6, show T ^ 6 * ε = T ^ 4 * (T ^ 2 * ε) by ring, hTε, mul_one]
  have hNε2 : (N : ℝ) * ε ^ 2 = T ^ 2 := by
    rw [h6, show T ^ 6 * ε ^ 2 = T ^ 2 * (T ^ 2 * ε) ^ 2 by ring, hTε]; ring
  have hNε3 : (N : ℝ) * ε ^ 3 = 1 := by
    rw [h6, show T ^ 6 * ε ^ 3 = (T ^ 2 * ε) ^ 3 by ring, hTε]; ring
  have hkey : T ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2) ≤ T ^ 2 * u ^ 2 / 2 - u ^ 2 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : T ^ 2 * ε * u ^ 2 = u ^ 2 := by rw [hTε, one_mul]
    have e2 : T ^ 2 * ε ^ 2 * u ^ 2 = ε * u ^ 2 := by
      rw [show T ^ 2 * ε ^ 2 * u ^ 2 = (T ^ 2 * ε) * ε * u ^ 2 by ring, hTε, one_mul]
    have h3 : 0 ≤ u ^ 2 * (3 - ε ^ 2) := mul_nonneg (sq_nonneg u) (by nlinarith)
    nlinarith [e1, e2, h3]
  calc ‖edgeIntegrand N ξ u‖
      = ‖(1 : ℂ) + (1 + u * I) / (T : ℂ) ^ 2‖ ^ N *
          ‖cexp ((T : ℂ) ^ 2 * (1 + u * I) ^ 2 / 2 - (T : ℂ) ^ 4 * (1 + u * I) -
            ξ * (1 + u * I))‖ := by
        rw [edgeIntegrand, norm_mul, norm_pow]
    _ ≤ (Real.exp (N * (ε - ε ^ 2 / 2 + ε ^ 3 / 3)) *
          Real.exp (N * (ε ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2)))) *
          Real.exp (T ^ 2 * (1 - u ^ 2) / 2 - T ^ 4 - ξ) := by
        rw [hexp]; exact mul_le_mul_of_nonneg_right hpowN (Real.exp_pos _).le
    _ = Real.exp (N * (ε - ε ^ 2 / 2 + ε ^ 3 / 3) + N * (ε ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2)) +
          (T ^ 2 * (1 - u ^ 2) / 2 - T ^ 4 - ξ)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (1 / 3 - ξ - u ^ 2 / 4) := by
        apply Real.exp_le_exp.2
        have f1 : (N : ℝ) * (ε - ε ^ 2 / 2 + ε ^ 3 / 3) = T ^ 4 - T ^ 2 / 2 + 1 / 3 := by
          linear_combination hNε1 - hNε2 / 2 + hNε3 / 3
        have f2 : (N : ℝ) * (ε ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2)) =
            T ^ 2 * u ^ 2 / (2 * (1 + ε) ^ 2) := by
          rw [← hNε2]; ring
        rw [f1, f2]
        nlinarith [hkey]

theorem continuous_edgeIntegrand (N : ℕ) (ξ : ℝ) : Continuous (edgeIntegrand N ξ) := by
  unfold edgeIntegrand; fun_prop

theorem integrable_edgeIntegrand {N : ℕ} (hN : 0 < N) (ξ : ℝ) :
    Integrable (edgeIntegrand N ξ) := by
  refine (integrable_exp_quad (a := 1 / 4) (by norm_num) (1 / 3 - ξ) 0).mono'
    (continuous_edgeIntegrand N ξ).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  refine (norm_edgeIntegrand_le hN ξ u).trans (le_of_eq ?_)
  congr 1; ring

/-! ## Second-order pointwise expansion -/

/-- `|edgeIntegrand - kern·(1 - ε τ⁴/4)| ≤ 16 ε² (2+|u|)^{10} exp(1/3 - ξ - u²/4)`. -/
theorem norm_edgeIntegrand_sub_le {N : ℕ} (hN : 0 < N) (ξ u : ℝ) :
    ‖edgeIntegrand N ξ u - kern 1 ξ u * (1 - (edgeEps N : ℂ) / 4 * (1 + u * I) ^ 4)‖ ≤
      16 * edgeEps N ^ 2 * (2 + |u|) ^ 10 * Real.exp (1 / 3 - ξ - u ^ 2 / 4) := by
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
  set D := Real.exp (1 / 3 - ξ - u ^ 2 / 4) with hD
  have hD0 : 0 < D := Real.exp_pos _
  set τ : ℂ := 1 + u * I with hτ
  set r := ‖τ‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hru : 1 + r ≤ 2 + |u| := by linarith [norm_tau_le u]
  have hpow10 : (1 + r) ^ 10 ≤ (2 + |u|) ^ 10 := pow_le_pow_left₀ (by linarith) hru 10
  have hI := norm_edgeIntegrand_le hN ξ u
  have hK := norm_kern_one_le ξ u
  rw [← hD] at hI hK
  set w : ℂ := τ / (T : ℂ) ^ 2 with hw
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  have hnw : ‖w‖ = ε * r := by
    rw [hw, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0, hεT, hr]
    ring
  -- target bound in the form `8 ε² (1+r)^10 D`
  suffices hmain : ‖edgeIntegrand N ξ u - kern 1 ξ u * (1 - (ε : ℂ) / 4 * τ ^ 4)‖ ≤
      16 * ε ^ 2 * (1 + r) ^ 10 * D by
    refine hmain.trans ?_
    have : 0 ≤ 16 * ε ^ 2 := by positivity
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
    have hident : edgeIntegrand N ξ u = kern 1 ξ u * cexp a := by
      have hpow : (1 + τ / (T : ℂ) ^ 2) ^ N = cexp ((N : ℂ) * L) := by
        rw [Complex.exp_nat_mul, hL, Complex.exp_log h1w]
      have hNc : (N : ℂ) = (T : ℂ) ^ 6 := by exact_mod_cast h6
      have hεc : (ε : ℂ) = ((T : ℂ) ^ 2)⁻¹ := by rw [hεT]; push_cast; ring
      rw [edgeIntegrand, ← hT, ← hτ, hpow, kern, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [ha, hρ, hw, hNc, hεc]
      push_cast
      field_simp
      ring
    have hE : edgeIntegrand N ξ u - kern 1 ξ u * (1 - (ε : ℂ) / 4 * τ ^ 4) =
        kern 1 ξ u * ((cexp a - 1 - a) + ρ) := by
      rw [hident, ha]; ring
    have hka : ‖kern 1 ξ u‖ * ‖cexp a‖ ≤ D := by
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
    have hk0 : 0 ≤ ‖kern 1 ξ u‖ := norm_nonneg _
    calc ‖kern 1 ξ u‖ * ‖(cexp a - 1 - a) + ρ‖
        ≤ ‖kern 1 ξ u‖ * ((2 + ‖cexp a‖) * ‖a‖ ^ 2 + ‖ρ‖) :=
          mul_le_mul_of_nonneg_left hb1 hk0
      _ = (2 * ‖kern 1 ξ u‖ + ‖kern 1 ξ u‖ * ‖cexp a‖) * ‖a‖ ^ 2 + ‖kern 1 ξ u‖ * ‖ρ‖ := by
          ring
      _ ≤ (2 * D + D) * (4 * (ε ^ 2 * (1 + r) ^ 10)) + D * (ε ^ 2 * (1 + r) ^ 10) := by
          gcongr
      _ ≤ 16 * ε ^ 2 * (1 + r) ^ 10 * D := by
          have : 0 ≤ ε ^ 2 * (1 + r) ^ 10 * D := by positivity
          linarith
  · -- large `w`: crude bound, `1 ≤ 4 ε² r²`
    have h4 : 1 ≤ 4 * ε ^ 2 * r ^ 2 := by
      rw [hnw] at hbig; nlinarith
    have hb : ‖edgeIntegrand N ξ u - kern 1 ξ u * (1 - (ε : ℂ) / 4 * τ ^ 4)‖ ≤
        D * (2 + r ^ 4) := by
      calc _ ≤ ‖edgeIntegrand N ξ u‖ + ‖kern 1 ξ u‖ * ‖1 - (ε : ℂ) / 4 * τ ^ 4‖ := by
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

/-! ## `Ai'''' = 2 Ai' + ξ² Ai` -/

theorem Gk_three (z : ℂ) : Gk 3 1 z = Gk 0 1 z + z * Gk 1 1 z := by
  have h2 : Gk 2 1 = fun z => z * Gk 0 1 z := funext (Gk_two one_pos)
  have hd := hasDerivAt_Gk 2 one_pos z
  rw [h2] at hd
  have hd' := (hasDerivAt_id' z).mul (hasDerivAt_Gk 0 one_pos z)
  have := hd.unique hd'
  rw [this]; ring

theorem Gk_four (z : ℂ) : Gk 4 1 z = 2 * Gk 1 1 z + z ^ 2 * Gk 0 1 z := by
  have h3 : Gk 3 1 = fun z => Gk 0 1 z + z * Gk 1 1 z := funext Gk_three
  have hd := hasDerivAt_Gk 3 one_pos z
  rw [h3] at hd
  have hd' := (hasDerivAt_Gk 0 one_pos z).add ((hasDerivAt_id' z).mul (hasDerivAt_Gk 1 one_pos z))
  have := hd.unique hd'
  rw [this, Gk_two one_pos]; ring

/-! ## The integrated expansion -/

/-- The constant `(2π)⁻¹ ∫ 16 (2+|u|)^{10} exp(1/3 - u²/4) du`. -/
def expCst : ℝ := (2 * π)⁻¹ * ∫ u : ℝ, 16 * (2 + |u|) ^ 10 * Real.exp (1 / 3 - u ^ 2 / 4)

theorem integrable_expBound :
    Integrable (fun u : ℝ => 16 * (2 + |u|) ^ 10 * Real.exp (1 / 3 - u ^ 2 / 4)) := by
  refine ((integrable_exp_quad (a := 1 / 4) (by norm_num) (7 / 3) 1).const_mul
    (16 * (Nat.factorial 10 : ℝ))).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  have hf : (0 : ℝ) < Nat.factorial 10 := by positivity
  have h1 := Real.pow_div_factorial_le_exp (2 + |u|) (by positivity) 10
  rw [div_le_iff₀ hf] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc 16 * (2 + |u|) ^ 10 * Real.exp (1 / 3 - u ^ 2 / 4)
      ≤ 16 * (Real.exp (2 + |u|) * Nat.factorial 10) * Real.exp (1 / 3 - u ^ 2 / 4) := by
        gcongr
    _ = 16 * (Nat.factorial 10 : ℝ) * Real.exp (7 / 3 + 1 * |u| - 1 / 4 * u ^ 2) := by
        rw [mul_comm (Real.exp _) _, mul_assoc, mul_assoc, ← Real.exp_add]
        ring_nf

/-- **Integrated expansion**: `‖J_N(ξ) - (Ai(ξ) - (ε/4) Ai''''(ξ))‖ ≤ ε² e^{-ξ} C`. -/
theorem norm_edgeJ_sub_le {N : ℕ} (hN : 0 < N) (ξ : ℝ) :
    ‖edgeJ N ξ - (AiC ξ - (edgeEps N : ℂ) / 4 * Gk 4 1 ξ)‖ ≤
      edgeEps N ^ 2 * Real.exp (-ξ) * expCst := by
  set ε := edgeEps N with hε
  have hi0 := integrable_pow_mul_kern 0 one_pos (ξ : ℂ)
  have hi4 := integrable_pow_mul_kern 4 one_pos (ξ : ℂ)
  have hiE := integrable_edgeIntegrand hN ξ
  have hsplit : edgeJ N ξ - (AiC ξ - (ε : ℂ) / 4 * Gk 4 1 ξ) =
      (2 * π : ℂ)⁻¹ * ∫ u : ℝ, (edgeIntegrand N ξ u -
        kern 1 ξ u * (1 - (ε : ℂ) / 4 * (1 + u * I) ^ 4)) := by
    have e : ∀ u : ℝ, edgeIntegrand N ξ u - kern 1 ξ u * (1 - (ε : ℂ) / 4 * (1 + u * I) ^ 4) =
        edgeIntegrand N ξ u - (-(((1 : ℝ) : ℂ) + u * I)) ^ 0 * kern 1 ξ u +
          (ε : ℂ) / 4 * ((-(((1 : ℝ) : ℂ) + u * I)) ^ 4 * kern 1 ξ u) := by
      intro u; push_cast; ring
    simp_rw [e]
    have j1 : Integrable (fun u : ℝ =>
        edgeIntegrand N ξ u - (-(((1 : ℝ) : ℂ) + u * I)) ^ 0 * kern 1 ξ u) := hiE.sub hi0
    have j2 : Integrable (fun u : ℝ =>
        (ε : ℂ) / 4 * ((-(((1 : ℝ) : ℂ) + u * I)) ^ 4 * kern 1 ξ u)) := hi4.const_mul _
    rw [integral_add j1 j2, integral_sub hiE hi0, integral_const_mul,
      edgeJ, AiC, Gk, Gk]
    ring
  rw [hsplit, norm_mul]
  have hg : Integrable (fun u : ℝ =>
      ε ^ 2 * Real.exp (-ξ) * (16 * (2 + |u|) ^ 10 * Real.exp (1 / 3 - u ^ 2 / 4))) :=
    integrable_expBound.const_mul _
  have hb := norm_integral_le_of_norm_le hg (Eventually.of_forall fun u => by
    have := norm_edgeIntegrand_sub_le hN ξ u
    refine this.trans (le_of_eq ?_)
    rw [show (1 : ℝ) / 3 - ξ - u ^ 2 / 4 = -ξ + (1 / 3 - u ^ 2 / 4) by ring, Real.exp_add]
    ring)
  rw [integral_const_mul] at hb
  have h2pi : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := norm_two_pi_inv
  rw [h2pi, expCst]
  have hpos : 0 ≤ (2 * π)⁻¹ := by positivity
  calc (2 * π)⁻¹ * ‖∫ u : ℝ, (edgeIntegrand N ξ u -
        kern 1 ξ u * (1 - (ε : ℂ) / 4 * (1 + u * I) ^ 4))‖
      ≤ (2 * π)⁻¹ * (ε ^ 2 * Real.exp (-ξ) *
          ∫ u : ℝ, 16 * (2 + |u|) ^ 10 * Real.exp (1 / 3 - u ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left hb hpos
    _ = _ := by ring

end MellinAveraging.Audit.OlverEdge

import MellinAveraging.I5Compare.CouplingDefs
import MellinAveraging.I5Compare.GammaGaussStirling
import MellinAveraging.I5Compare.GammaGaussElem
import MellinAveraging.I5Compare.GammaGaussCdf

/-!
# The Gamma–Gauss CDF window (PROOF_I5prime.md §7, Lemma 7.1)

We prove `gammaGaussWindow : GammaGaussWindow` with `κ = 4`, `c = 1`, `J₀ = 200`; in fact the two
inequalities hold for **all** `r ∈ ℝ` once `J ≥ 200`.

Method: four explicit monotone couplings `T(t)` for which the pushed-forward Gamma density
`g_J(T(t)) T'(t)` is pointwise on one side of the normal density `φ(t)` on a whole half-line
(`GammaGaussElem` + Stirling in `GammaGaussStirling`).  Then `H(t) = G_J(T(t)) - Φ(t)` is monotone on
that half-line and has limit `0` at the far end, which gives the sign of `H`:

* `r ≥ 0`, upper: `T = J + √J t + (1 + t²)/2`  (`H' ≤ 0` on `[0,∞)`, `H(∞) = 0` ⇒ `H ≥ 0`);
* `r ≥ 0`, lower: `T = J + √J t - 1`           (`H' ≥ 0` on `[0,∞)`, `H(∞) = 0` ⇒ `H ≤ 0`);
* `r ≤ 0`, upper: `T = J exp((1 + 1/J) t/√J)`  (`H' ≥ 0` on `(-∞,0]`, `H(-∞) = 0` ⇒ `H ≥ 0`);
* `r ≤ 0`, lower: `T = J + √J t - 4`           (`H' ≤ 0` where `T > 0`, `H = -Φ ≤ 0` where `T = 0`).
-/

open MeasureTheory ProbabilityTheory Real Filter Topology Set

namespace MellinAveraging.I5Compare

/-- Upper inequality for `r ≥ 0`: `Φ(r) ≤ G_J(J + √J r + (1 + r²)/2)`, all `J ≥ 1`. -/
theorem gaussCdf_le_gammaCdf_of_nonneg (J : ℕ) (hJ : 1 ≤ J) {r : ℝ} (hr : 0 ≤ r) :
    cdf (gaussianReal 0 1) r ≤ cdf (gammaMeasure J 1) (J + √(J : ℝ) * r + (1 + r ^ 2) / 2) := by
  have hx : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hx0 : (0 : ℝ) < J := by linarith
  have hs : 0 < √(J : ℝ) := Real.sqrt_pos.2 hx0
  have hTpos : ∀ t : ℝ, 0 ≤ t → 0 < (J : ℝ) + √(J : ℝ) * t + (1 + t ^ 2) / 2 :=
    fun t ht => by positivity
  have hTd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (J : ℝ) + √(J : ℝ) * t + (1 + t ^ 2) / 2)
      (√(J : ℝ) + t) t := fun t =>
    ((((hasDerivAt_id t).const_mul (√(J : ℝ))).const_add (J : ℝ)).add
      (((hasDerivAt_pow 2 t).const_add 1).div_const 2)).congr_deriv (by simp)
  have hHd : ∀ t : ℝ, 0 ≤ t → HasDerivAt
      (fun t : ℝ => cdf (gammaMeasure J 1) ((J : ℝ) + √(J : ℝ) * t + (1 + t ^ 2) / 2)
        - cdf (gaussianReal 0 1) t)
      (gammaPDFReal J 1 ((J : ℝ) + √(J : ℝ) * t + (1 + t ^ 2) / 2) * (√(J : ℝ) + t)
        - gaussianPDFReal 0 1 t) t :=
    fun t ht => ((hasDerivAt_cdf_gamma hx0 (hTpos t ht)).comp t (hTd t)).sub
      (hasDerivAt_cdf_gauss t)
  have hanti := antitoneOn_Ici_of_hasDerivAt hHd fun t ht => sub_nonpos.2
    (gammaPDF_mul_le_gaussPDF hJ (hTpos t ht.le) (by positivity) (elem_UR hx ht.le))
  have hTtop : Tendsto (fun t : ℝ => (J : ℝ) + √(J : ℝ) * t + (1 + t ^ 2) / 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with t ht
    have : 0 ≤ √(J : ℝ) * t := by positivity
    simp only [id]
    nlinarith [sq_nonneg (t - 1)]
  have hlim : Tendsto (fun t : ℝ =>
      cdf (gammaMeasure J 1) ((J : ℝ) + √(J : ℝ) * t + (1 + t ^ 2) / 2) - 1) atTop (𝓝 0) := by
    have := ((tendsto_cdf_atTop (gammaMeasure J 1)).comp hTtop).sub_const 1
    simpa using this
  have key : 0 ≤ cdf (gammaMeasure J 1) ((J : ℝ) + √(J : ℝ) * r + (1 + r ^ 2) / 2)
      - cdf (gaussianReal 0 1) r := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop r] with t ht
    have h1 := hanti (mem_Ici.2 hr) (mem_Ici.2 (hr.trans ht)) ht
    have h2 := cdf_le_one (gaussianReal 0 1) t
    simp only at h1
    linarith
  linarith

/-- Lower inequality for `r ≥ 0`: `G_J(J + √J r - 1) ≤ Φ(r)`, all `J ≥ 5`. -/
theorem gammaCdf_le_gaussCdf_of_nonneg (J : ℕ) (hJ : 5 ≤ J) {r : ℝ} (hr : 0 ≤ r) :
    cdf (gammaMeasure J 1) (J + √(J : ℝ) * r - 1) ≤ cdf (gaussianReal 0 1) r := by
  have hJ1 : 1 ≤ J := by omega
  have hx : (5 : ℝ) ≤ J := by exact_mod_cast hJ
  have hx0 : (0 : ℝ) < J := by linarith
  have hs : 0 < √(J : ℝ) := Real.sqrt_pos.2 hx0
  have hTpos : ∀ t : ℝ, 0 ≤ t → 0 < (J : ℝ) + √(J : ℝ) * t - 1 := fun t ht => by
    have : 0 ≤ √(J : ℝ) * t := by positivity
    linarith
  have hTd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (J : ℝ) + √(J : ℝ) * t - 1) (√(J : ℝ)) t :=
    fun t => ((((hasDerivAt_id t).const_mul (√(J : ℝ))).const_add (J : ℝ)).sub_const 1).congr_deriv
      (by simp)
  have hHd : ∀ t : ℝ, 0 ≤ t → HasDerivAt
      (fun t : ℝ => cdf (gammaMeasure J 1) ((J : ℝ) + √(J : ℝ) * t - 1)
        - cdf (gaussianReal 0 1) t)
      (gammaPDFReal J 1 ((J : ℝ) + √(J : ℝ) * t - 1) * √(J : ℝ) - gaussianPDFReal 0 1 t) t :=
    fun t ht => ((hasDerivAt_cdf_gamma hx0 (hTpos t ht)).comp t (hTd t)).sub
      (hasDerivAt_cdf_gauss t)
  have hmono := monotoneOn_Ici_of_hasDerivAt hHd fun t ht => sub_nonneg.2
    (gaussPDF_le_gammaPDF_mul hJ1 (hTpos t ht.le) hs (elem_LR hx ht.le))
  have hlim : Tendsto (fun t : ℝ => 1 - cdf (gaussianReal 0 1) t) atTop (𝓝 0) := by
    have := (tendsto_cdf_atTop (gaussianReal 0 1)).const_sub 1
    simpa using this
  have key : cdf (gammaMeasure J 1) ((J : ℝ) + √(J : ℝ) * r - 1)
      - cdf (gaussianReal 0 1) r ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop r] with t ht
    have h1 := hmono (mem_Ici.2 hr) (mem_Ici.2 (hr.trans ht)) ht
    have h2 := cdf_le_one (gammaMeasure J 1) ((J : ℝ) + √(J : ℝ) * t - 1)
    simp only at h1
    linarith
  linarith

/-- Upper inequality for `r ≤ 0`: `Φ(r) ≤ G_J(J exp((1 + 1/J) r/√J))`, all `J ≥ 200`. -/
theorem gaussCdf_le_gammaCdf_of_nonpos (J : ℕ) (hJ : 200 ≤ J) {r : ℝ} (hr : r ≤ 0) :
    cdf (gaussianReal 0 1) r ≤
      cdf (gammaMeasure J 1) (J * Real.exp ((1 + 1 / (J : ℝ)) * r / √(J : ℝ))) := by
  have hJ1 : 1 ≤ J := by omega
  have hx : (200 : ℝ) ≤ J := by exact_mod_cast hJ
  have hx0 : (0 : ℝ) < J := by linarith
  have hs : 0 < √(J : ℝ) := Real.sqrt_pos.2 hx0
  have hTpos : ∀ t : ℝ, 0 < (J : ℝ) * Real.exp ((1 + 1 / (J : ℝ)) * t / √(J : ℝ)) :=
    fun t => by positivity
  have hTd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => (J : ℝ) * Real.exp ((1 + 1 / (J : ℝ)) * t / √(J : ℝ)))
      ((J : ℝ) * Real.exp ((1 + 1 / (J : ℝ)) * t / √(J : ℝ)) * ((1 + 1 / (J : ℝ)) / √(J : ℝ))) t :=
    fun t => ((((hasDerivAt_id t).const_mul (1 + 1 / (J : ℝ))).div_const
      (√(J : ℝ))).exp.const_mul (J : ℝ)).congr_deriv (by simp; ring)
  have hHd : ∀ t : ℝ, t ≤ 0 → HasDerivAt
      (fun t : ℝ => cdf (gammaMeasure J 1) ((J : ℝ) * Real.exp ((1 + 1 / (J : ℝ)) * t / √(J : ℝ)))
        - cdf (gaussianReal 0 1) t)
      (gammaPDFReal J 1 ((J : ℝ) * Real.exp ((1 + 1 / (J : ℝ)) * t / √(J : ℝ)))
        * ((J : ℝ) * Real.exp ((1 + 1 / (J : ℝ)) * t / √(J : ℝ)) * ((1 + 1 / (J : ℝ)) / √(J : ℝ)))
        - gaussianPDFReal 0 1 t) t :=
    fun t _ => ((hasDerivAt_cdf_gamma hx0 (hTpos t)).comp t (hTd t)).sub (hasDerivAt_cdf_gauss t)
  have hmono := monotoneOn_Iic_of_hasDerivAt hHd fun t ht => sub_nonneg.2
    (gaussPDF_le_gammaPDF_mul hJ1 (hTpos t) (by positivity) (elem_UL hx ht.le))
  have hlim : Tendsto (fun t : ℝ => -cdf (gaussianReal 0 1) t) atBot (𝓝 0) := by
    simpa using (tendsto_cdf_atBot (gaussianReal 0 1)).neg
  have key : 0 ≤ cdf (gammaMeasure J 1) ((J : ℝ) * Real.exp ((1 + 1 / (J : ℝ)) * r / √(J : ℝ)))
      - cdf (gaussianReal 0 1) r := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_le_atBot r] with t ht
    have h1 := hmono (mem_Iic.2 (ht.trans hr)) (mem_Iic.2 hr) ht
    have h2 := cdf_nonneg (gammaMeasure J 1)
      ((J : ℝ) * Real.exp ((1 + 1 / (J : ℝ)) * t / √(J : ℝ)))
    simp only at h1
    linarith
  linarith

/-- Lower inequality for `r ≤ 0`: `G_J(J + √J r - 4) ≤ Φ(r)`, all `J ≥ 4`. -/
theorem gammaCdf_le_gaussCdf_of_nonpos (J : ℕ) (hJ : 4 ≤ J) {r : ℝ} (hr : r ≤ 0) :
    cdf (gammaMeasure J 1) (J + √(J : ℝ) * r - 4) ≤ cdf (gaussianReal 0 1) r := by
  have hJ1 : 1 ≤ J := by omega
  have hx : (4 : ℝ) ≤ J := by exact_mod_cast hJ
  have hx1 : (1 : ℝ) ≤ J := by linarith
  have hx0 : (0 : ℝ) < J := by linarith
  have hs : 0 < √(J : ℝ) := Real.sqrt_pos.2 hx0
  by_cases hT : (J : ℝ) + √(J : ℝ) * r - 4 ≤ 0
  · rw [cdf_gamma_eq_zero_of_nonpos hx0 hT]; exact cdf_nonneg _ _
  replace hT := not_le.mp hT
  set t₀ : ℝ := (4 - J) / √(J : ℝ) with ht₀_def
  have hTt₀ : (J : ℝ) + √(J : ℝ) * t₀ - 4 = 0 := by
    rw [ht₀_def]; field_simp; ring
  have hlt : ∀ t : ℝ, t₀ < t → 0 < (J : ℝ) + √(J : ℝ) * t - 4 := fun t ht => by
    have := mul_lt_mul_of_pos_left ht hs
    linarith
  have hrt₀ : t₀ ≤ r := by
    by_contra h
    replace h := not_le.mp h
    have := mul_lt_mul_of_pos_left h hs
    linarith
  have ht₀0 : t₀ ≤ 0 := by
    rw [ht₀_def]; exact div_nonpos_iff.2 (Or.inr ⟨by linarith, hs.le⟩)
  have hTd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (J : ℝ) + √(J : ℝ) * t - 4) (√(J : ℝ)) t :=
    fun t => ((((hasDerivAt_id t).const_mul (√(J : ℝ))).const_add (J : ℝ)).sub_const 4).congr_deriv
      (by simp)
  let H : ℝ → ℝ := fun t =>
    cdf (gammaMeasure J 1) ((J : ℝ) + √(J : ℝ) * t - 4) - cdf (gaussianReal 0 1) t
  have hHd : ∀ t : ℝ, t₀ < t → HasDerivAt H
      (gammaPDFReal J 1 ((J : ℝ) + √(J : ℝ) * t - 4) * √(J : ℝ) - gaussianPDFReal 0 1 t) t :=
    fun t ht => ((hasDerivAt_cdf_gamma hx0 (hlt t ht)).comp t (hTd t)).sub
      (hasDerivAt_cdf_gauss t)
  have hHc : Continuous H :=
    ((continuous_cdf_gamma hx0).comp (by fun_prop)).sub continuous_cdf_gauss
  have hanti : AntitoneOn H (Icc t₀ 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ 0) hHc.continuousOn
    · rw [interior_Icc]
      exact fun t ht => (hHd t ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hHd t ht.1).deriv, sub_nonpos]
      exact gammaPDF_mul_le_gaussPDF hJ1 (hlt t ht.1) hs (elem_LL hx1 ht.2.le (hlt t ht.1))
  have h1 := hanti (mem_Icc.2 ⟨le_rfl, ht₀0⟩) (mem_Icc.2 ⟨hrt₀, hr⟩) hrt₀
  have h2 : H t₀ ≤ 0 := by
    simp only [H]
    rw [cdf_gamma_eq_zero_of_nonpos hx0 hTt₀.le]
    linarith [cdf_nonneg (gaussianReal 0 1) t₀]
  have : H r ≤ 0 := h1.trans h2
  simp only [H] at this
  linarith

/-- **Lemma 7.1 (Gamma–Gauss CDF window).** With `κ = 4`, `c = 1`, `J₀ = 200`. -/
theorem gammaGaussWindow : GammaGaussWindow := by
  refine ⟨4, 1, one_pos, 200, fun J hJ r _ => ?_⟩
  have hx : (200 : ℝ) ≤ J := by exact_mod_cast hJ
  have hx0 : (0 : ℝ) < J := by linarith
  have hs : 0 < √(J : ℝ) := Real.sqrt_pos.2 hx0
  have hs2 : √(J : ℝ) ^ 2 = J := Real.sq_sqrt hx0.le
  rcases le_total 0 r with hr | hr
  · constructor
    · refine (gaussCdf_le_gammaCdf_of_nonneg J (by omega) hr).trans (monotone_cdf _ ?_)
      nlinarith [sq_nonneg r]
    · refine (monotone_cdf _ ?_).trans (gammaCdf_le_gaussCdf_of_nonneg J (by omega) hr)
      nlinarith [sq_nonneg r]
  · constructor
    · refine (gaussCdf_le_gammaCdf_of_nonpos J hJ hr).trans (monotone_cdf _ ?_)
      -- `J e^w ≤ J (1 + w + w²)` with `w = (1 + 1/J) r/√J ≤ 0`
      set w := (1 + 1 / (J : ℝ)) * r / √(J : ℝ) with hw_def
      have hw : w ≤ 0 := div_nonpos_iff.2
        (Or.inr ⟨mul_nonpos_iff.2 (Or.inl ⟨by positivity, hr⟩), hs.le⟩)
      have hexp := exp_le_one_add_add_sq_of_nonpos hw
      have hJw : (J : ℝ) * w = √(J : ℝ) * r + r / √(J : ℝ) := by
        rw [hw_def]; field_simp; rw [hs2]; ring
      have hJw2 : (J : ℝ) * w ^ 2 = (1 + 1 / (J : ℝ)) ^ 2 * r ^ 2 := by
        rw [hw_def, div_pow, mul_pow, hs2]; field_simp
      have h1 : r / √(J : ℝ) ≤ 0 := div_nonpos_iff.2 (Or.inr ⟨hr, hs.le⟩)
      have h2 : (1 + 1 / (J : ℝ)) ^ 2 ≤ 4 := by
        have : 1 / (J : ℝ) ≤ 1 := by rw [div_le_one hx0]; linarith
        have : 0 ≤ 1 / (J : ℝ) := by positivity
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left hexp hx0.le
      have h4 : (1 + 1 / (J : ℝ)) ^ 2 * r ^ 2 ≤ 4 * r ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg r)
      nlinarith [sq_nonneg r]
    · refine (monotone_cdf _ ?_).trans (gammaCdf_le_gaussCdf_of_nonpos J (by omega) hr)
      nlinarith [sq_nonneg r]

end MellinAveraging.I5Compare

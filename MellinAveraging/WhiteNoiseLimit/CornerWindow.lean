import Mathlib
import MellinAveraging.WhiteNoiseLimit.CornerWick
import MellinAveraging.WhiteNoiseLimit.CornerGood

/-!
# One rank window of the deterministic corner (§4.2): from the staircase to the Airy moment

For one rank window `(y₀, y₀ + √y]` of the corner staircase `F = cornerStair C β`, with a
reference rank `L_r`, band `k`, depth `D` and the reference site polynomial
`P(θ) = Σ_{j≤d} Σ_z w_j(z) Π_r a_{z_r}(θ)` (`a = refSite k L_r D θ`, `w` the Duhamel weights of the
rank `L_r` on the depths `< D`):

* `stair_phase_le`: staircase phases + rank average → uniform phases, for any phase polynomial of
  degree `≤ 2k` (`EdgeWindow.norm_rankStairPoly_sub_rankAvgPoly_le`, `rank_average_phasePoly`),
  error `N · stairErr`.
* `window_phase_le`: `CornerPhase.corner_localize_window` + `stair_phase_le`: the window average
  of `F` is `E_θ P` up to `A 2^{-d} + e_loc + A ρ + √M √ρ + N · stairErr`.
* `window_second_moment_le`: the window second moment of `P` is the Gaussian second moment up to
  `N² stairErr(2d) + wickSumSq`.
* `phase_airy_le`: `E_θ P` is `m_B(log₂ L_r)` up to `wickSum + 2 K e^{256 c₄} 4^{-(d+1)} + e₅`
  (inputs I4 at `L_r`, I5 at `L_r`).
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.WhiteNoiseLimit.CornerModel

open MellinAveraging.CornerPhase MellinAveraging.CornerLocalize
  MellinAveraging.WhiteNoiseLimit.CornerInputs

/-! ### Error quantities -/

/-- The `ℓ¹` norm of the reference site polynomial in the phase factors. -/
def refNorm (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin D, |w j z| *
    ∏ r, ∑ p : PrimeNoise.primeWindow k, |refPref Lr (z r) * PrimeNoise.amp (2 ^ k) p|

/-- The staircase + rank-average error factor at degree `d`. -/
def stairErr (k d : ℕ) (y y₀ : ℝ) : ℝ :=
  (2 * k * 2 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) +
    4 * (Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d / (Real.sqrt y * 2 ^ k)

/-- The amplitude bound of the paper's setting. -/
def ampBound (k : ℕ) : ℝ := 2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))

/-- The Wick (collision) budget of the reference site polynomial. -/
def wickSum (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin D, |w j z| * wickErrRef k Lr D (ampBound k) z

/-- The Wick budget of its square. -/
def wickSumSq (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) : ℝ :=
  ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1), ∑ z₁ : Fin j₁ → Fin D,
    ∑ z₂ : Fin j₂ → Fin D, |w j₁ z₁| * |w j₂ z₂| * wickErrRef k Lr D (ampBound k) (Fin.append z₁ z₂)

/-! ### Staircase + rank average → uniform phases -/

/-- **Staircase phases and rank average → uniform phases**, for a real phase polynomial `f` of
degree `d ≤ 2k` and `ℓ¹` norm `N`. -/
theorem stair_phase_le {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 * k)
    {f : (PrimeNoise.primeWindow k → ℝ) → ℝ} {N : ℝ}
    (hf : PrimeNoise.IsPhasePoly (PrimeNoise.primeWindow k) (fun θ => (f θ : ℂ)) d N)
    {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀) :
    |(Real.sqrt y)⁻¹ * (∫ y' in y₀..y₀ + Real.sqrt y,
        f (edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')))) -
      ∫ θ, f θ ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure)| ≤
      N * stairErr k d y y₀ := by
  obtain ⟨T, c, ν, hdeg, hN, hrep⟩ := exists_nat_phasePoly hf
  have hdeg2 : ∀ j ∈ T, ∑ p ∈ PrimeNoise.primeWindow k, (ν j p).natAbs ≤ 2 * k :=
    fun j hj => (hdeg j hj).trans hd
  have hW : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 := EdgeWindow.norm_rankStairPoly_sub_rankAvgPoly_le (c := c) hdeg2 hy hy₀
  have hk' : 1 ≤ (8 * k) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 := PrimeNoise.rank_average_phasePoly (Ω := 2 ^ k) (by positivity) hk'
    (fun p hp => (PrimeNoise.mem_primeWindow hp).1)
    (fun p hp => ⟨(PrimeNoise.mem_primeWindow hp).2.1, (PrimeNoise.mem_primeWindow hp).2.2⟩)
    T c ν hdeg hW y₀
  have estair : EdgeWindow.rankStairPoly k T c ν y y₀ =
      (((Real.sqrt y)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
        f (edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y'))) : ℝ) : ℂ) := by
    unfold EdgeWindow.rankStairPoly
    simp_rw [← hrep]
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_inv]
    rfl
  have eavg : rankAvgPoly k T c ν y y₀ =
      (Real.sqrt y : ℂ)⁻¹ * (∫ y' in y₀..y₀ + Real.sqrt y,
        PrimeNoise.phasePoly (S := PrimeNoise.primeWindow k) T c ν
          (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * y')) := rfl
  have ephase : ∫ θ, PrimeNoise.phasePoly (S := PrimeNoise.primeWindow k) T c ν θ
      ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure) =
      ((∫ θ, f θ ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure) : ℝ) :
        ℂ) := by
    simp_rw [← hrep]
    exact integral_complex_ofReal
  rw [estair] at h1
  rw [← eavg, ephase] at h2
  set X := (Real.sqrt y)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
    f (edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')))
  set Y := ∫ θ, f θ ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure)
  have hN0 : 0 ≤ N := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hN
  calc |X - Y| = ‖((X : ℂ) - rankAvgPoly k T c ν y y₀) + (rankAvgPoly k T c ν y y₀ - (Y : ℂ))‖ := by
        rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(X : ℂ) - rankAvgPoly k T c ν y y₀‖ + ‖rankAvgPoly k T c ν y y₀ - (Y : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ (∑ j ∈ T, ‖c j‖) * (2 * k * 2 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) +
        (∑ j ∈ T, ‖c j‖) * (4 * (Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d / (Real.sqrt y * 2 ^ k)) :=
        add_le_add h1 h2
    _ ≤ N * stairErr k d y y₀ := by
        unfold stairErr
        have hs0 : 0 ≤ (2 * (k : ℝ) * 2 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) := by
          have : 0 ≤ (2 * y₀ / 3) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
          positivity
        have hs1 : 0 ≤ 4 * (Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d / (Real.sqrt y * 2 ^ k) := by
          positivity
        rw [mul_add, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hN hs0) (mul_le_mul_of_nonneg_right hN hs1)

/-! ### The window average of the staircase -/

/-- **One rank window, staircase → uniform phases**: `corner_localize_window` and
`stair_phase_le`. -/
theorem window_phase_le (C : ℝ) {n : ℕ} (β : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀) (hy₀k : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * y₀ / 3)
    (Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) (hd : d ≤ 2 * k) (xs : Finset ℝ)
    {A e_loc M : ℝ} (he : 0 ≤ e_loc)
    (hbd : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs → ∀ v : ℂ, ‖v‖ ≤ 2 →
      ‖cornerZ C β (EdgeWindow.edgeRank x) v‖ ≤ A)
    (hPre : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      |sitePolyAt k Lr D w d x - (∑ j ∈ Finset.range (d + 1),
        PrimeNoise.taylorCoeff (cornerZ C β (EdgeWindow.edgeRank x)) j).re| ≤ e_loc)
    (hFA : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), |cornerF C β (EdgeWindow.edgeRank x)| ≤ A)
    (hM : (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, sitePolyAt k Lr D w d x ^ 2 ≤ M) :
    |EdgeWindow.windowAvg (cornerStair C β) (Real.sqrt y) y₀ -
        ∫ θ, sitePoly w d (refSite k Lr D θ)
          ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure)| ≤
      A / 2 ^ d + e_loc + A * (∑ x₀ ∈ xs, prunedFraction k C y y₀ x₀) +
        Real.sqrt M * Real.sqrt (∑ x₀ ∈ xs, prunedFraction k C y y₀ x₀) +
        refNorm k Lr D w d * stairErr k d y y₀ := by
  have h1 := corner_localize_window C β hk hy hy₀ hy₀k Lr D w d xs he hbd hPre hFA hM
  have h2 := stair_phase_le (f := fun θ => sitePoly w d (refSite k Lr D θ)) hk hd
    (isPhasePoly_sitePoly_ref k Lr D w d) hy hy₀
  have e : (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, sitePolyAt k Lr D w d x =
      (Real.sqrt y)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
        sitePoly w d (refSite k Lr D (edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')))) :=
    rfl
  rw [e] at h1
  have := abs_sub_le (EdgeWindow.windowAvg (cornerStair C β) (Real.sqrt y) y₀)
    ((Real.sqrt y)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
        sitePoly w d (refSite k Lr D (edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')))))
    (∫ θ, sitePoly w d (refSite k Lr D θ)
          ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure))
  unfold refNorm
  linarith

/-- **The window second moment of the reference site polynomial** is its Gaussian second
moment up to `N² stairErr(2d) + wickSumSq`. -/
theorem window_second_moment_le {k : ℕ} (hk : 1 ≤ k) {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀)
    (Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) (hd : d ≤ k) :
    (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, sitePolyAt k Lr D w d x ^ 2 ≤
      (∫ g, sitePoly w d (refSiteG k Lr D g) ^ 2
          ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool))) +
        refNorm k Lr D w d ^ 2 * stairErr k (d + d) y y₀ + wickSumSq k Lr D w d := by
  have hP := isPhasePoly_sitePoly_ref k Lr D w d
  have hP2 := PrimeNoise.IsPhasePoly.mul hP hP
  have hP2' : PrimeNoise.IsPhasePoly (PrimeNoise.primeWindow k)
      (fun θ => ((sitePoly w d (refSite k Lr D θ) ^ 2 : ℝ) : ℂ)) (d + d)
      (refNorm k Lr D w d ^ 2) := by
    refine (show (fun θ : PrimeNoise.primeWindow k → ℝ =>
      ((sitePoly w d (refSite k Lr D θ) ^ 2 : ℝ) : ℂ)) = _ from ?_) ▸ (by
        rw [sq]; exact hP2)
    funext θ
    push_cast
    ring
  have h1 := stair_phase_le (f := fun θ => sitePoly w d (refSite k Lr D θ) ^ 2) hk (by omega)
    hP2' hy hy₀
  have h2 := abs_phase_sub_gauss_sitePoly_sq_ref (k := k) (Lr := Lr) (D := D)
    (A := ampBound k) (fun p => amp_sq_le_paper hk p) w d
  have e : (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, sitePolyAt k Lr D w d x ^ 2 =
      (Real.sqrt y)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
        sitePoly w d (refSite k Lr D (edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')))) ^ 2 :=
    rfl
  rw [e]
  have a1 := (abs_le.mp h1).2
  have a2 := (abs_le.mp h2).2
  unfold wickSumSq
  unfold ampBound at a2 ⊢
  linarith

/-! ### Uniform phases → Gaussian model → Airy moment -/

/-- **Uniform phases → Airy moment** at the reference rank: the Wick comparison
(`abs_phase_sub_gauss_sitePoly_ref`), the Taylor identity and quartic growth of the Gaussian model
(I4, `truncation_of_power_growth` at `R = 4`) and the white-noise rate (I5). -/
theorem phase_airy_le {k Lr D : ℕ} (hk : 1 ≤ k) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ)
    (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z) {Kg c₄ : ℝ}
    (hZb : ∀ v, ‖Z v‖ ≤ Kg * Real.exp (c₄ * ‖v‖ ^ 4))
    (hZt : (∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff Z j).re =
      ∫ g, sitePoly w d (refSiteG k Lr D g)
        ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool)))
    {mB e₅ : ℝ} (h5 : |(Z 1).re - mB| ≤ e₅) :
    |(∫ θ, sitePoly w d (refSite k Lr D θ)
          ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure)) - mB| ≤
      wickSum k Lr D w d + 2 * Kg * Real.exp (c₄ * 4 ^ 4) / 4 ^ (d + 1) + e₅ := by
  have h1 := abs_phase_sub_gauss_sitePoly_ref (k := k) (Lr := Lr) (D := D)
    (A := ampBound k) (fun p => amp_sq_le_paper hk p) w d
  have h2 := truncation_of_power_growth hZ hZb (R := 4) (by norm_num) d
  have h2' : |(∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff Z j).re - (Z 1).re| ≤
      2 * Kg * Real.exp (c₄ * 4 ^ 4) / 4 ^ (d + 1) := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← norm_neg, neg_sub]
    exact h2
  rw [hZt] at h2'
  have a1 := abs_sub_le (∫ θ, sitePoly w d (refSite k Lr D θ)
          ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure))
    (∫ g, sitePoly w d (refSiteG k Lr D g)
        ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool))) mB
  have a2 := abs_sub_le (∫ g, sitePoly w d (refSiteG k Lr D g)
        ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool))) (Z 1).re mB
  unfold wickSum
  unfold ampBound at h1 ⊢
  linarith

end MellinAveraging.WhiteNoiseLimit.CornerModel

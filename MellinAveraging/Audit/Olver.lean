import MellinAveraging.Audit.OlverContour
import MellinAveraging.Audit.OlverPR
import MellinAveraging.AiryBounds.KernelBounds
import MellinAveraging.Literature.SpecialFunctions

/-!
# Audit: Olver's uniform edge asymptotics of Hermite functions (proved)

`Literature.OlverUniformEdge` (`MellinAveraging/Literature/SpecialFunctions.lean`) is the
consequence of Olver's uniform Airy-type expansion of parabolic cylinder functions (Olver 1959;
DLMF 12.10.35) used in `ThermalMoments/UniformEdge.lean`:

  `|2^{-1/4} N^{1/12} ψ_N(√(2N+1) + 2^{-1/2} N^{-1/6} t) - Ai(t)| ≤ C N^{-2/3} (1+|t|)^K`

for `N ≥ 1`, `|t| ≤ N^δ`. We prove it here with `δ = 1/6` and `K = 11`, without hypotheses
(`olverUniformEdge`), and without Olver's `ζ`-map: the route is the steepest-descent contour of
`HermiteEdgeB` (an exact vertical-line integral for `ψ_N`, `HermiteEdgeB/Representation.lean`).

1. `OlverExpansion.lean`, `OlverPR.lean`: the second-order expansion of the edge integral on the
   line `Re τ = 1` and the Plancherel–Rotach statement on compacts (restored from git `01a3820`).
2. `OlverContour.lean`: the same expansion on the line `Re τ = c`, any `0 < c ≤ 1`; with
   `c = (1+|ξ|)⁻¹` the error of `J_N(ξ) = Ai(ξ) - (ε/4) Ai''''(ξ) + O(·)` becomes
   `O(ε² (1+|ξ|)^{11})` uniformly in real `ξ` (`norm_edgeJ_sub_le_poly`).
3. Here: assembly with Stirling (`|K_N - 1| ≤ ε²/12`) and `e^{εξ²/4} = 1 + εξ²/4 + O(ε²ξ⁴)`
   for `εξ² ≤ 9` (`edgeFun_expansion_poly`), then the shift to the classical centre `√(2N+1)`
   (which removes the `O(ε)` term) with polynomial Airy bounds (`olverUniformEdge_aux`).
-/

open Complex MeasureTheory Filter Set
open scoped Real

noncomputable section

namespace MellinAveraging.Audit

namespace OlverEdge

open MellinAveraging.Hermite MellinAveraging.Airy MellinAveraging.HermiteEdgeB

/-- Polynomial bookkeeping for the assembly constant. -/
lemma assembly_poly {R A₃ M₀ : ℝ} (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀) :
    2 * 27 * (A₃ * (1 + R) ^ 11) + (1 / 12 * 27 + (2 + 27) * (R ^ 4 / 16)) *
        (M₀ * (1 + R) + (2 * (M₀ * (1 + R)) + R ^ 2 * (M₀ * (1 + R))) / 4) +
      R ^ 2 * (2 * (M₀ * (1 + R)) + R ^ 2 * (M₀ * (1 + R))) / 16 ≤
    (54 * A₃ + 8 * M₀) * (1 + R) ^ 11 := by
  set P := 1 + R with hP
  have hP1 : 1 ≤ P := by linarith
  have hRP : R ≤ P := by linarith
  have q0 : P ≤ P ^ 11 := by
    simpa using pow_le_pow_right₀ hP1 (by norm_num : 1 ≤ 11)
  have qk : ∀ k : ℕ, k ≤ 6 → R ^ k * P ≤ P ^ 11 := by
    intro k hk
    calc R ^ k * P ≤ P ^ k * P := by gcongr
      _ = P ^ (k + 1) := by ring
      _ ≤ P ^ 11 := pow_le_pow_right₀ hP1 (by omega)
  have q2 := qk 2 (by norm_num)
  have q4 := qk 4 (by norm_num)
  have q6 := qk 6 (by norm_num)
  have hQ : (1 / 12 * 27 + (2 + 27) * (R ^ 4 / 16)) * (P + (2 * P + R ^ 2 * P) / 4) +
      R ^ 2 * (2 * P + R ^ 2 * P) / 16 ≤ 8 * P ^ 11 := by
    have e : (1 / 12 * 27 + (2 + 27) * (R ^ 4 / 16)) * (P + (2 * P + R ^ 2 * P) / 4) +
        R ^ 2 * (2 * P + R ^ 2 * P) / 16 =
        27 / 8 * P + 11 / 16 * (R ^ 2 * P) + 89 / 32 * (R ^ 4 * P) + 29 / 64 * (R ^ 6 * P) := by
      ring
    rw [e]
    linarith
  have e2 : 2 * 27 * (A₃ * P ^ 11) + (1 / 12 * 27 + (2 + 27) * (R ^ 4 / 16)) *
        (M₀ * P + (2 * (M₀ * P) + R ^ 2 * (M₀ * P)) / 4) +
      R ^ 2 * (2 * (M₀ * P) + R ^ 2 * (M₀ * P)) / 16 =
      54 * A₃ * P ^ 11 + M₀ * ((1 / 12 * 27 + (2 + 27) * (R ^ 4 / 16)) *
        (P + (2 * P + R ^ 2 * P) / 4) + R ^ 2 * (2 * P + R ^ 2 * P) / 16) := by
    ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left hQ hM₀
  nlinarith

/-- Polynomial bounds on `Ai`, `Ai'` on the whole line. -/
theorem airy_poly_bounds :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x : ℝ, |Ai x| ≤ M₀ * (1 + |x|) ∧ |Ai' x| ≤ M₀ * (1 + |x|) := by
  obtain ⟨C₁, hC₁, hA⟩ := AiryBounds.abs_Ai_le_rpow
  obtain ⟨C₂, hC₂, hB⟩ := AiryBounds.abs_Ai'_le_rpow
  refine ⟨C₁ + C₂, by positivity, fun x => ⟨?_, ?_⟩⟩
  · have hx : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
    have h1 : (1 + |x|) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    calc |Ai x| ≤ C₁ * (1 + |x|) ^ (-(1 / 4 : ℝ)) := hA x
      _ ≤ C₁ * 1 := by gcongr
      _ ≤ (C₁ + C₂) * (1 + |x|) := by nlinarith
  · have hx : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
    have h1 : (1 + |x|) ^ (1 / 4 : ℝ) ≤ 1 + |x| := by
      calc (1 + |x|) ^ (1 / 4 : ℝ) ≤ (1 + |x|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
        _ = 1 + |x| := Real.rpow_one _
    calc |Ai' x| ≤ C₂ * (1 + |x|) ^ (1 / 4 : ℝ) := hB x
      _ ≤ C₂ * (1 + |x|) := by gcongr
      _ ≤ (C₁ + C₂) * (1 + |x|) := by nlinarith

/-- **Edge expansion with polynomial error**: for `ε ξ² ≤ 9` (`ε = N^{-1/3}`),
`u_N(ξ) = Ai(ξ) - (ε/2) Ai'(ξ) + O(ε² (1+|ξ|)^{11})`. -/
theorem edgeFun_expansion_poly :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ ξ : ℝ, edgeEps N * ξ ^ 2 ≤ 9 →
      |edgeFun N ξ - (Ai ξ - edgeEps N / 2 * Ai' ξ)| ≤ C * (1 + |ξ|) ^ 11 * edgeEps N ^ 2 := by
  obtain ⟨M₀, hM₀, hM⟩ := airy_poly_bounds
  have hA₃ := polyCst_nonneg
  refine ⟨54 * polyCst + 8 * M₀, by positivity, fun N hN ξ hξ => ?_⟩
  have hε0 := edgeEps_pos hN
  have hε1 := edgeEps_le_one hN
  set ε := edgeEps N with hε
  set R := |ξ| with hR
  have hR0 : 0 ≤ R := abs_nonneg ξ
  set t := ε * ξ ^ 2 / 4 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht94 : t ≤ 9 / 4 := by rw [ht]; linarith
  have hexpt : Real.exp t ≤ 27 := by
    have h3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    calc Real.exp t ≤ Real.exp 3 := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 3 := by gcongr
      _ = 27 := by norm_num
  have hexpe : ξ ^ 2 / (4 * edgeT N ^ 2) = t := by
    rw [ht, hε, edgeEps]; field_simp
  have hF := edgeFun_eq_integral hN ξ
  rw [hexpe] at hF
  push_cast at hF
  have hJ := norm_edgeJ_sub_le_poly hN ξ
  rw [Gk_four, ← AiC, show Gk 1 1 (ξ : ℂ) = AiC' ξ from rfl, AiC_ofReal, AiC'_ofReal] at hJ
  have hres := assemble (F := (edgeFun N ξ : ℂ)) (K := (edgeConst N : ℂ))
    (e := (Real.exp t : ℂ)) (J := edgeJ N ξ) (A := (Ai ξ : ℂ)) (B := (Ai' ξ : ℂ))
    (ε := ε) (x := ξ) (c₁ := 1 / 12) (c₂ := (2 + 27) * (R ^ 4 / 16))
    (c₃ := polyCst * (1 + R) ^ 11) (M := M₀ * (1 + R)) (R := R) (E₀ := 27)
    (K₀ := 2) (by rw [hF, Complex.ofReal_exp]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ le_rfl hε0.le hε1
  · have e1 : (edgeFun N ξ : ℂ) - ((Ai ξ : ℂ) - (ε : ℂ) / 2 * (Ai' ξ : ℂ)) =
        ((edgeFun N ξ - (Ai ξ - ε / 2 * Ai' ξ) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs] at hres
    refine hres.trans ?_
    have hp := assembly_poly (A₃ := polyCst) hR0 hM₀
    calc _ ≤ (54 * polyCst + 8 * M₀) * (1 + R) ^ 11 * ε ^ 2 :=
          mul_le_mul_of_nonneg_right hp (sq_nonneg ε)
      _ = _ := rfl
  · -- `K`
    have := abs_edgeConst_sub_one_le hN
    rw [show (edgeConst N : ℂ) - 1 = ((edgeConst N - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    linarith
  · have := abs_edgeConst_sub_one_le hN
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have := (abs_le.1 this).2
    rw [abs_of_pos (edgeConst_pos hN)]
    linarith
  · -- `e`
    rw [show (Real.exp t : ℂ) - 1 - (ε : ℂ) * (ξ : ℂ) ^ 2 / 4 =
        ((Real.exp t - 1 - t : ℝ) : ℂ) by rw [ht]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    refine (abs_exp_sub_one_sub_le t).trans ?_
    have h2 : t ^ 2 = ε ^ 2 * (R ^ 4 / 16) := by
      have : R ^ 4 = ξ ^ 4 := by rw [hR, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
      rw [ht, this]; ring
    rw [h2]
    have : 0 ≤ ε ^ 2 * (R ^ 4 / 16) := by positivity
    calc (2 + Real.exp t) * (ε ^ 2 * (R ^ 4 / 16)) ≤ (2 + 27) * (ε ^ 2 * (R ^ 4 / 16)) := by
          gcongr
      _ = (2 + 27) * (R ^ 4 / 16) * ε ^ 2 := by ring
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    exact hexpt
  · -- `J`
    exact hJ
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact (hM ξ).1
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact (hM ξ).2

/-- **Uniform edge asymptotics at the classical centre**: for `|t| ≤ N^{1/6}`,
`|λ_N ψ_N(√(2N+1) + σ_N t) - Ai(t)| ≤ C (1+|t|)^{11} N^{-2/3}`. -/
theorem olverUniformEdge_aux :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ t : ℝ, |t| ≤ edgeT N →
      |edgeNorm N * hermiteFun N (classicalPoint N t) - Ai t| ≤
        C * (1 + |t|) ^ 11 * edgeEps N ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := edgeFun_expansion_poly
  obtain ⟨M₀, hM₀, hM⟩ := airy_poly_bounds
  refine ⟨C * (5 / 2) ^ 11 + 12 * M₀, fun N hN t ht => ?_⟩
  have hT0 := edgeT_pos hN
  have hT1 := one_le_edgeT hN
  have hε0 := edgeEps_pos hN
  have hε1 := edgeEps_le_one hN
  set ε := edgeEps N with hε
  have hεT : ε * edgeT N ^ 2 = 1 := by rw [hε, edgeEps]; field_simp
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  set d := edgeShiftCorr N with hd_def
  have hd : |d| ≤ ε ^ 2 := abs_edgeShiftCorr_le hN
  set h := d + ε / 2 with hh
  have hhabs : |h| ≤ 3 / 2 * ε := by
    calc |h| ≤ |d| + |ε / 2| := abs_add_le _ _
      _ ≤ ε ^ 2 + ε / 2 := by rw [abs_of_pos (by linarith : 0 < ε / 2)]; linarith
      _ ≤ 3 / 2 * ε := by linarith
  have hh32 : |h| ≤ 3 / 2 := by linarith
  have hval : edgeNorm N * hermiteFun N (classicalPoint N t) = edgeFun N (t + h) := by
    rw [edgeNorm_mul_hermiteFun_classicalPoint hN, edgeFunShift, hh, ← hd_def]
    congr 1; ring
  rw [hval]
  set P := 1 + |t| with hP
  have hP1 : 1 ≤ P := by linarith [abs_nonneg t]
  have hξabs : |t + h| ≤ |t| + 3 / 2 := (abs_add_le _ _).trans (by linarith)
  have hξP : 1 + |t + h| ≤ 5 / 2 * P := by linarith
  -- the window: `ε (t+h)² ≤ 9`
  have hξ9 : ε * (t + h) ^ 2 ≤ 9 := by
    have h1 : |t + h| ≤ 5 / 2 * edgeT N := by linarith
    have h2 : (t + h) ^ 2 ≤ (5 / 2 * edgeT N) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc ε * (t + h) ^ 2 ≤ ε * (5 / 2 * edgeT N) ^ 2 := by gcongr
      _ = 25 / 4 * (ε * edgeT N ^ 2) := by ring
      _ ≤ 9 := by rw [hεT]; norm_num
  have h1 := hC N hN (t + h) hξ9
  -- second-order Taylor bound for `Ai` around `t`
  have hR2 : |Ai (t + h) - h * Ai' (t + h) - Ai t| ≤ 15 / 4 * M₀ * P ^ 2 * |h| * |h| := by
    set g : ℝ → ℝ := fun s => Ai (t + s) - s * Ai' (t + s) with hg
    have hgd : ∀ s, HasDerivAt g (-(s * ((t + s) * Ai (t + s)))) s := by
      intro s
      have hA1 : HasDerivAt (fun s => Ai (t + s)) (Ai' (t + s)) s :=
        HasDerivAt.comp_const_add t s (hasDerivAt_Ai (t + s))
      have hA2 : HasDerivAt (fun s => Ai' (t + s)) ((t + s) * Ai (t + s)) s :=
        HasDerivAt.comp_const_add t s (hasDerivAt_Ai' (t + s))
      have := hA1.sub ((hasDerivAt_id' s).mul hA2)
      have e : Ai' (t + s) - (1 * Ai' (t + s) + s * ((t + s) * Ai (t + s))) =
          -(s * ((t + s) * Ai (t + s))) := by ring
      rw [e] at this
      exact this
    have hb : ∀ s ∈ Icc (-|h|) (|h|),
        ‖-(s * ((t + s) * Ai (t + s)))‖ ≤ 15 / 4 * M₀ * P ^ 2 * |h| := by
      intro s hs
      have hs1 : |s| ≤ |h| := abs_le.2 ⟨hs.1, hs.2⟩
      have hts : |t + s| ≤ 3 / 2 * P := by
        have := abs_add_le t s
        linarith
      have hts' : 1 + |t + s| ≤ 5 / 2 * P := by linarith
      have hA : |Ai (t + s)| ≤ M₀ * (5 / 2 * P) :=
        (hM (t + s)).1.trans (mul_le_mul_of_nonneg_left hts' hM₀)
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul]
      have h2 : |t + s| * |Ai (t + s)| ≤ 3 / 2 * P * (M₀ * (5 / 2 * P)) :=
        mul_le_mul hts hA (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul hs1 h2 (by positivity) (abs_nonneg h)
      nlinarith
    have h0mem : (0 : ℝ) ∈ Icc (-|h|) (|h|) := ⟨by linarith [abs_nonneg h], abs_nonneg h⟩
    have hhmem : h ∈ Icc (-|h|) (|h|) := ⟨neg_abs_le h, le_abs_self h⟩
    have hcvx := (convex_Icc (-|h|) (|h|)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hgd s).hasDerivWithinAt) hb h0mem hhmem
    simp only [hg, Real.norm_eq_abs, sub_zero, add_zero, zero_mul] at hcvx
    exact hcvx
  have hsplit : edgeFun N (t + h) - Ai t =
      (edgeFun N (t + h) - (Ai (t + h) - ε / 2 * Ai' (t + h))) +
        (Ai (t + h) - h * Ai' (t + h) - Ai t) + d * Ai' (t + h) := by
    rw [hh]; ring
  rw [hsplit]
  have hdA : |d * Ai' (t + h)| ≤ ε ^ 2 * (M₀ * (5 / 2 * P)) := by
    rw [abs_mul]
    exact mul_le_mul hd ((hM (t + h)).2.trans (mul_le_mul_of_nonneg_left hξP hM₀))
      (abs_nonneg _) (sq_nonneg _)
  have hh2 : |h| * |h| ≤ 9 / 4 * ε ^ 2 := by
    have := mul_le_mul hhabs hhabs (abs_nonneg h) (by positivity)
    linarith
  have hT1' : (1 + |t + h|) ^ 11 ≤ (5 / 2) ^ 11 * P ^ 11 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hξP 11
  have hP2 : P ^ 2 ≤ P ^ 11 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP11 : P ≤ P ^ 11 := by simpa using pow_le_pow_right₀ hP1 (by norm_num : 1 ≤ 11)
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have t1 : |edgeFun N (t + h) - (Ai (t + h) - ε / 2 * Ai' (t + h))| ≤
      C * (5 / 2) ^ 11 * P ^ 11 * ε ^ 2 := by
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left hT1' hC0
    have := mul_le_mul_of_nonneg_right this hε2
    linarith
  have t2 : |Ai (t + h) - h * Ai' (t + h) - Ai t| ≤ 9 * M₀ * P ^ 11 * ε ^ 2 := by
    refine hR2.trans ?_
    have hMP : 0 ≤ 15 / 4 * M₀ * P ^ 2 := by positivity
    have a1 := mul_le_mul_of_nonneg_left hh2 hMP
    have a2 : 15 / 4 * M₀ * P ^ 2 * (9 / 4 * ε ^ 2) ≤ 15 / 4 * M₀ * P ^ 11 * (9 / 4 * ε ^ 2) := by
      gcongr
    have a3 : 0 ≤ M₀ * P ^ 11 * ε ^ 2 := by positivity
    linarith
  have t3 : |d * Ai' (t + h)| ≤ 3 * M₀ * P ^ 11 * ε ^ 2 := by
    refine hdA.trans ?_
    have : M₀ * P * ε ^ 2 ≤ M₀ * P ^ 11 * ε ^ 2 := by gcongr
    have a3 : 0 ≤ M₀ * P ^ 11 * ε ^ 2 := by positivity
    linarith
  calc |(edgeFun N (t + h) - (Ai (t + h) - ε / 2 * Ai' (t + h))) +
        (Ai (t + h) - h * Ai' (t + h) - Ai t) + d * Ai' (t + h)|
      ≤ |edgeFun N (t + h) - (Ai (t + h) - ε / 2 * Ai' (t + h))| +
          |Ai (t + h) - h * Ai' (t + h) - Ai t| + |d * Ai' (t + h)| := abs_add_three _ _ _
    _ ≤ C * (5 / 2) ^ 11 * P ^ 11 * ε ^ 2 + 9 * M₀ * P ^ 11 * ε ^ 2 +
          3 * M₀ * P ^ 11 * ε ^ 2 := by linarith
    _ = (C * (5 / 2) ^ 11 + 12 * M₀) * P ^ 11 * ε ^ 2 := by ring

end OlverEdge

open MellinAveraging.Hermite MellinAveraging.Airy

/-- **Olver's uniform edge asymptotics (`Literature.OlverUniformEdge`), proved**: with `δ = 1/6`,
`K = 11`, for all `N ≥ 1` and `|t| ≤ N^{1/6}`,
`|2^{-1/4} N^{1/12} ψ_N(√(2N+1) + 2^{-1/2} N^{-1/6} t) - Ai(t)| ≤ C N^{-2/3} (1+|t|)^{11}`. -/
theorem olverUniformEdge : MellinAveraging.Literature.OlverUniformEdge := by
  obtain ⟨C, hC⟩ := OlverEdge.olverUniformEdge_aux
  refine ⟨1 / 6, by norm_num, 11, C, fun N hN t ht => ?_⟩
  have hN0 : 0 < N := hN
  have key := hC N hN0 t ht
  rw [Literature.edgeNorm_eq, classicalPoint, Hermite.edgeScale_eq, edgeEps_sq_eq] at key
  have hK : (1 + |t|) ^ (11 : ℝ) = (1 + |t|) ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [hK]
  refine key.trans (le_of_eq ?_)
  ring

end MellinAveraging.Audit

#print axioms MellinAveraging.Audit.olverUniformEdge

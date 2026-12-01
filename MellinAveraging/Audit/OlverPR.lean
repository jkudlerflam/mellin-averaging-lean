import MellinAveraging.HermiteEdgeB.Stirling
import MellinAveraging.Audit.OlverExpansion
import MellinAveraging.Hermite.AiryEdge

/-!
# Plancherel–Rotach asymptotics at the soft edge (unconditional)

(Restored from git commit `01a3820`, `HermiteEdgeB/PlancherelRotach.lean`, for the Olver audit.)

From the exact contour formula `u_N(ξ) = K_N e^{εξ²/4} J_N(ξ)` (`edgeFun_eq_integral`), Stirling
(`abs_edgeConst_sub_one_le`) and the second-order expansion of `J_N` (`norm_edgeJ_sub_le`,
`Gk_four`) we get, uniformly on compacts (`edgeFun_expansion`),

  `u_N(ξ) = Ai(ξ) - (ε_N/2) Ai'(ξ) + O(N^{-2/3})`,   `ε_N = N^{-1/3}`.

Shifting to the classical centre `√(2N+1)` removes the `O(ε_N)` term, which proves the classical
Plancherel–Rotach statement `ClassicalPlancherelRotach` of `MellinAveraging/Hermite/AiryEdge.lean`
(`classicalPlancherelRotach`). Consequently the Hermite-to-Airy edge limit
(`hermite_edge_limit`, `paper_hermite_edge_limit`) holds with no remaining hypothesis
(`hermite_edge_limit_unconditional`, `paper_hermite_edge_limit_unconditional`).
-/

open Complex MeasureTheory Filter Set
open scoped Real

noncomputable section

namespace MellinAveraging.Audit.OlverEdge

open MellinAveraging.Hermite MellinAveraging.Airy MellinAveraging.HermiteEdgeB

/-- Algebra of the assembly: `F = K e J` with `K = 1 + O(ε²)`, `e = 1 + εx²/4 + O(ε²)`,
`J = A - (ε/4)(2B + x²A) + O(ε²)` gives `F = A - (ε/2) B + O(ε²)`. -/
theorem assemble {F K e J A B : ℂ} {ε x c₁ c₂ c₃ M R E₀ K₀ : ℝ}
    (hF : F = K * e * J) (hK : ‖K - 1‖ ≤ c₁ * ε ^ 2) (hK1 : ‖K‖ ≤ K₀)
    (he : ‖e - 1 - (ε : ℂ) * (x : ℂ) ^ 2 / 4‖ ≤ c₂ * ε ^ 2) (he0 : ‖e‖ ≤ E₀)
    (hJ : ‖J - (A - (ε : ℂ) / 4 * (2 * B + (x : ℂ) ^ 2 * A))‖ ≤ c₃ * ε ^ 2)
    (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (hx : |x| ≤ R) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖F - (A - (ε : ℂ) / 2 * B)‖ ≤
      (K₀ * E₀ * c₃ + (c₁ * E₀ + c₂) * (M + (2 * M + R ^ 2 * M) / 4) +
        R ^ 2 * (2 * M + R ^ 2 * M) / 16) * ε ^ 2 := by
  set J₀ := A - (ε : ℂ) / 4 * (2 * B + (x : ℂ) ^ 2 * A) with hJ₀
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  have hE₀ : 0 ≤ E₀ := (norm_nonneg _).trans he0
  have hK₀ : 0 ≤ K₀ := (norm_nonneg _).trans hK1
  have hc₁ : 0 ≤ c₁ * ε ^ 2 := (norm_nonneg _).trans hK
  have hc₂ : 0 ≤ c₂ * ε ^ 2 := (norm_nonneg _).trans he
  have hR0 : 0 ≤ R := (abs_nonneg x).trans hx
  have hx2 : ‖(x : ℂ) ^ 2‖ ≤ R ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hεn : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0]
  have hBA : ‖2 * B + (x : ℂ) ^ 2 * A‖ ≤ 2 * M + R ^ 2 * M := by
    calc ‖2 * B + (x : ℂ) ^ 2 * A‖ ≤ ‖2 * B‖ + ‖(x : ℂ) ^ 2 * A‖ := norm_add_le _ _
      _ = 2 * ‖B‖ + ‖(x : ℂ) ^ 2‖ * ‖A‖ := by rw [norm_mul, norm_mul]; norm_num
      _ ≤ 2 * M + R ^ 2 * M := by gcongr
  set MJ := M + (2 * M + R ^ 2 * M) / 4 with hMJ
  have hJ₀b : ‖J₀‖ ≤ MJ := by
    calc ‖J₀‖ ≤ ‖A‖ + ‖(ε : ℂ) / 4 * (2 * B + (x : ℂ) ^ 2 * A)‖ := norm_sub_le _ _
      _ = ‖A‖ + ε / 4 * ‖2 * B + (x : ℂ) ^ 2 * A‖ := by
          rw [norm_mul, norm_div, hεn]; norm_num
      _ ≤ M + 1 / 4 * (2 * M + R ^ 2 * M) := by
          gcongr
      _ = MJ := by rw [hMJ]; ring
  have hdecomp : F - (A - (ε : ℂ) / 2 * B) = K * e * (J - J₀) + (K - 1) * e * J₀ +
      (e - 1 - (ε : ℂ) * (x : ℂ) ^ 2 / 4) * J₀ -
      (ε : ℂ) ^ 2 * (x : ℂ) ^ 2 / 16 * (2 * B + (x : ℂ) ^ 2 * A) := by
    rw [hF, hJ₀]; ring
  have t1 : ‖K * e * (J - J₀)‖ ≤ K₀ * E₀ * (c₃ * ε ^ 2) := by
    rw [norm_mul, norm_mul]; gcongr
  have t2 : ‖(K - 1) * e * J₀‖ ≤ c₁ * ε ^ 2 * E₀ * MJ := by
    rw [norm_mul, norm_mul]; gcongr
  have t3 : ‖(e - 1 - (ε : ℂ) * (x : ℂ) ^ 2 / 4) * J₀‖ ≤ c₂ * ε ^ 2 * MJ := by
    rw [norm_mul]; gcongr
  have t4 : ‖(ε : ℂ) ^ 2 * (x : ℂ) ^ 2 / 16 * (2 * B + (x : ℂ) ^ 2 * A)‖ ≤
      ε ^ 2 * R ^ 2 / 16 * (2 * M + R ^ 2 * M) := by
    rw [norm_mul, norm_div, norm_mul, norm_pow, hεn, show ‖(16 : ℂ)‖ = 16 by norm_num]
    gcongr
  rw [hdecomp]
  calc _ ≤ ‖K * e * (J - J₀) + (K - 1) * e * J₀ + (e - 1 - (ε : ℂ) * (x : ℂ) ^ 2 / 4) * J₀‖ +
        ‖(ε : ℂ) ^ 2 * (x : ℂ) ^ 2 / 16 * (2 * B + (x : ℂ) ^ 2 * A)‖ := norm_sub_le _ _
    _ ≤ ‖K * e * (J - J₀)‖ + ‖(K - 1) * e * J₀‖ + ‖(e - 1 - (ε : ℂ) * (x : ℂ) ^ 2 / 4) * J₀‖ +
        ‖(ε : ℂ) ^ 2 * (x : ℂ) ^ 2 / 16 * (2 * B + (x : ℂ) ^ 2 * A)‖ := by
        gcongr
        exact norm_add₃_le
    _ ≤ K₀ * E₀ * (c₃ * ε ^ 2) + c₁ * ε ^ 2 * E₀ * MJ + c₂ * ε ^ 2 * MJ +
        ε ^ 2 * R ^ 2 / 16 * (2 * M + R ^ 2 * M) := by linarith
    _ = _ := by rw [hMJ]; ring

theorem expCst_nonneg : 0 ≤ expCst := by
  unfold expCst
  have : 0 ≤ ∫ u : ℝ, 16 * (2 + |u|) ^ 10 * Real.exp (1 / 3 - u ^ 2 / 4) :=
    integral_nonneg fun u => by positivity
  positivity

/-- **Edge expansion of the rescaled Hermite function**: on `[-R, R]`,
`u_N(ξ) = Ai(ξ) - (ε_N/2) Ai'(ξ) + O(ε_N²)`, `ε_N = N^{-1/3}`. -/
theorem edgeFun_expansion {R : ℝ} (_hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ ξ ∈ Icc (-R) R,
      |edgeFun N ξ - (Ai ξ - edgeEps N / 2 * Ai' ξ)| ≤ C * edgeEps N ^ 2 := by
  obtain ⟨M₁, hM₁⟩ := exists_bound_Icc continuous_Ai R
  obtain ⟨M₂, hM₂⟩ := exists_bound_Icc continuous_Ai' R
  set M := max M₁ M₂
  set E₀ := Real.exp (R ^ 2 / 4)
  set c₂ := (2 + E₀) * (R ^ 4 / 16)
  set c₃ := Real.exp R * expCst
  refine ⟨2 * E₀ * c₃ + (1 / 12 * E₀ + c₂) * (M + (2 * M + R ^ 2 * M) / 4) +
    R ^ 2 * (2 * M + R ^ 2 * M) / 16, fun N hN ξ hξ => ?_⟩
  have hε0 := edgeEps_pos hN
  have hε1 := edgeEps_le_one hN
  set ε := edgeEps N with hε
  have hξR : |ξ| ≤ R := abs_le.2 hξ
  have hξ2 : ξ ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg ξ) hξR 2
  -- exponential factor
  set t := ε * ξ ^ 2 / 4 with ht
  have ht0 : 0 ≤ t := by positivity
  have htR : t ≤ ε * (R ^ 2 / 4) := by rw [ht]; nlinarith
  have htR' : t ≤ R ^ 2 / 4 := htR.trans (by nlinarith [sq_nonneg R])
  have hexpe : ξ ^ 2 / (4 * edgeT N ^ 2) = t := by
    rw [ht, hε, edgeEps]; field_simp
  have hF := edgeFun_eq_integral hN ξ
  rw [hexpe] at hF
  push_cast at hF
  have hJ := norm_edgeJ_sub_le hN ξ
  rw [Gk_four, ← AiC, show Gk 1 1 (ξ : ℂ) = AiC' ξ from rfl, AiC_ofReal, AiC'_ofReal] at hJ
  have hres := assemble (F := (edgeFun N ξ : ℂ)) (K := (edgeConst N : ℂ))
    (e := (Real.exp t : ℂ)) (J := edgeJ N ξ) (A := (Ai ξ : ℂ)) (B := (Ai' ξ : ℂ))
    (ε := ε) (x := ξ) (c₁ := 1 / 12) (c₂ := c₂) (c₃ := c₃) (M := M) (R := R) (E₀ := E₀)
    (K₀ := 2) (by rw [hF, Complex.ofReal_exp]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hξR hε0.le hε1
  · have e1 : (edgeFun N ξ : ℂ) - ((Ai ξ : ℂ) - (ε : ℂ) / 2 * (Ai' ξ : ℂ)) =
        ((edgeFun N ξ - (Ai ξ - ε / 2 * Ai' ξ) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs] at hres
    exact hres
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
    have h1 : Real.exp t ≤ E₀ := Real.exp_le_exp.2 htR'
    have h2 : t ^ 2 ≤ ε ^ 2 * (R ^ 4 / 16) := by
      calc t ^ 2 ≤ (ε * (R ^ 2 / 4)) ^ 2 := pow_le_pow_left₀ ht0 htR 2
        _ = ε ^ 2 * (R ^ 4 / 16) := by ring
    calc (2 + Real.exp t) * t ^ 2 ≤ (2 + E₀) * (ε ^ 2 * (R ^ 4 / 16)) := by gcongr
      _ = c₂ * ε ^ 2 := by ring
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    exact Real.exp_le_exp.2 htR'
  · -- `J`
    refine hJ.trans ?_
    have h1 : Real.exp (-ξ) ≤ Real.exp R := Real.exp_le_exp.2 (by linarith [hξ.1])
    have := mul_le_mul_of_nonneg_right h1 expCst_nonneg
    calc ε ^ 2 * Real.exp (-ξ) * expCst = ε ^ 2 * (Real.exp (-ξ) * expCst) := by ring
      _ ≤ ε ^ 2 * (Real.exp R * expCst) := mul_le_mul_of_nonneg_left this (sq_nonneg ε)
      _ = c₃ * ε ^ 2 := by ring
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact (hM₁ ξ hξ).trans (le_max_left _ _)
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact (hM₂ ξ hξ).trans (le_max_right _ _)

/-- **Classical Plancherel–Rotach asymptotics at the soft edge** (proved):
`|2^{-1/4} N^{1/12} ψ_N(√(2N+1) + 2^{-1/2} N^{-1/6} t) - Ai(t)| ≤ C N^{-2/3}` for
`t ∈ [0, 1/16]`. -/
theorem classicalPlancherelRotach : ClassicalPlancherelRotach := by
  obtain ⟨C, hC⟩ := edgeFun_expansion (R := 2) (by norm_num)
  obtain ⟨M₁, hM₁⟩ := exists_bound_Icc continuous_Ai 2
  obtain ⟨M₂, hM₂⟩ := exists_bound_Icc continuous_Ai' 2
  set M := max M₁ M₂
  have hM : ∀ s ∈ Icc (-2 : ℝ) 2, |Ai s| ≤ M ∧ |Ai' s| ≤ M := fun s hs =>
    ⟨(hM₁ s hs).trans (le_max_left _ _), (hM₂ s hs).trans (le_max_right _ _)⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩).1
  refine ⟨C + 6 * M, fun N hN t ht => ?_⟩
  have hε0 := edgeEps_pos hN
  have hε1 := edgeEps_le_one hN
  set ε := edgeEps N with hε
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
  have hξ : t + h ∈ Icc (-2 : ℝ) 2 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hh32
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 := hC N hN (t + h) hξ
  -- second-order Taylor bound for `Ai` around `t`
  have hR2 : |Ai (t + h) - h * Ai' (t + h) - Ai t| ≤ 2 * M * |h| * |h| := by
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
    have hmem : ∀ s ∈ Icc (-|h|) |h|, |s| ≤ |h| ∧ t + s ∈ Icc (-2 : ℝ) 2 := by
      intro s hs
      refine ⟨abs_le.2 ⟨hs.1, hs.2⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hb : ∀ s ∈ Icc (-|h|) |h|, ‖-(s * ((t + s) * Ai (t + s)))‖ ≤ 2 * M * |h| := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := hmem s hs
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul]
      have hts : |t + s| ≤ 2 := abs_le.2 ⟨hs2.1, hs2.2⟩
      have hA := (hM (t + s) hs2).1
      have h2 : |t + s| * |Ai (t + s)| ≤ 2 * M := by
        have := mul_le_mul hts hA (abs_nonneg _) (by norm_num)
        linarith
      have h3 := mul_le_mul hs1 h2 (by positivity) (abs_nonneg h)
      linarith
    have h0mem : (0 : ℝ) ∈ Icc (-|h|) |h| := ⟨by linarith [abs_nonneg h], abs_nonneg h⟩
    have hhmem : h ∈ Icc (-|h|) |h| := ⟨neg_abs_le h, le_abs_self h⟩
    have hcvx := (convex_Icc (-|h|) (|h|)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hgd s).hasDerivWithinAt) hb h0mem hhmem
    simp only [hg, Real.norm_eq_abs, sub_zero, add_zero, zero_mul] at hcvx
    exact hcvx
  have hsplit : edgeFun N (t + h) - Ai t =
      (edgeFun N (t + h) - (Ai (t + h) - ε / 2 * Ai' (t + h))) +
        (Ai (t + h) - h * Ai' (t + h) - Ai t) + d * Ai' (t + h) := by
    rw [hh]; ring
  rw [hsplit]
  have hdA : |d * Ai' (t + h)| ≤ ε ^ 2 * M := by
    rw [abs_mul]; exact mul_le_mul hd (hM _ hξ).2 (abs_nonneg _) (sq_nonneg _)
  have hh2 : |h| * |h| ≤ 9 / 4 * ε ^ 2 := by
    have := mul_le_mul hhabs hhabs (abs_nonneg h) (by positivity)
    linarith
  calc |(edgeFun N (t + h) - (Ai (t + h) - ε / 2 * Ai' (t + h))) +
        (Ai (t + h) - h * Ai' (t + h) - Ai t) + d * Ai' (t + h)|
      ≤ |edgeFun N (t + h) - (Ai (t + h) - ε / 2 * Ai' (t + h))| +
          |Ai (t + h) - h * Ai' (t + h) - Ai t| + |d * Ai' (t + h)| := abs_add_three _ _ _
    _ ≤ C * ε ^ 2 + 2 * M * |h| * |h| + ε ^ 2 * M := by gcongr
    _ ≤ (C + 6 * M) * ε ^ 2 := by nlinarith

/-- **Hermite-to-Airy edge limit, unconditional** (physicists' variables): on `[-S, S]`,
`ũ_N = Ai + O(N^{-2/3})` in `C¹`, `u_N = Ai + O(N^{-1/3})`, and the rescaled kernel
`σ_N K_N = K_Ai + O(N^{-2/3})` (`edgeEps N = N^{-1/3}`). -/
theorem hermite_edge_limit_unconditional {S : ℝ} (hS : 0 ≤ S) :
    ∃ C' : ℝ, ∀ N : ℕ, 0 < N →
      (∀ s ∈ Icc (-S) S, |edgeFunShift N s - Ai s| ≤ C' * edgeEps N ^ 2 ∧
        |edgeFunShiftDeriv N s - Ai' s| ≤ C' * edgeEps N ^ 2) ∧
      (∀ s ∈ Icc (-S) S, |edgeFun N s - Ai s| ≤ C' * edgeEps N) ∧
      (∀ ξ ∈ Icc (-S) S, ∀ η ∈ Icc (-S) S,
        |edgeKernel N ξ η - airyKernel ξ η| ≤ C' * edgeEps N ^ 2) :=
  hermite_edge_limit classicalPlancherelRotach hS

/-- **Hermite-to-Airy edge limit in the paper's variables, unconditional**: with
`φ_r(X) = He_r(X) e^{-X²/4}/((2π)^{1/4}√(r!))` and `X_r(x) = 2√r + r^{-1/6} x`, uniformly on
`[-S, S]`:
* `r^{1/12} φ_r(X_r(x)) = Ai(x - r^{-1/3}/2) + O(r^{-2/3})`,
* `r^{1/12} φ_r(X_r(x)) = Ai(x) + O(r^{-1/3})`,
* `r^{-1/6} K_r(X_r(x), X_r(y)) = K_Ai(x,y) + O(r^{-2/3})`. -/
theorem paper_hermite_edge_limit_unconditional {S : ℝ} (hS : 0 ≤ S) :
    ∃ C' : ℝ, ∀ r : ℕ, 0 < r →
      (∀ x ∈ Icc (-S) S,
        |(r : ℝ) ^ (1 / 12 : ℝ) * gueHermiteFun r (paperEdgePoint r x) -
          Ai (x - (r : ℝ) ^ (-(1 / 3 : ℝ)) / 2)| ≤ C' * (r : ℝ) ^ (-(2 / 3 : ℝ))) ∧
      (∀ x ∈ Icc (-S) S,
        |(r : ℝ) ^ (1 / 12 : ℝ) * gueHermiteFun r (paperEdgePoint r x) - Ai x| ≤
          C' * (r : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      (∀ x ∈ Icc (-S) S, ∀ y ∈ Icc (-S) S,
        |(r : ℝ) ^ (-(1 / 6 : ℝ)) * gueKernel r (paperEdgePoint r x) (paperEdgePoint r y) -
          airyKernel x y| ≤ C' * (r : ℝ) ^ (-(2 / 3 : ℝ))) :=
  paper_hermite_edge_limit classicalPlancherelRotach hS

end MellinAveraging.Audit.OlverEdge

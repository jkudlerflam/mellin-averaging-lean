import Mathlib
import MellinAveraging.TridiagE.Localize
import MellinAveraging.TridiagE.I4.PositivityDE
import MellinAveraging.TridiagDE.Window

/-!
# One rank window, §4.1 matrix with `Ω = e^m` (shadowing `TridiagDE.Window`)

As `TridiagDE.Window`, for `TridiagE.Model`; the windows sit inside the bands of the new
schedule (`e^{(8k)³} + √Y ≤ y₀`, `y₀ + 2√Y < e^{(8(k+1))³}`), and the Lipschitz error carries
`Ω = e^k ≤ 2^{2k}`.
-/

open MeasureTheory Set

noncomputable section

namespace MellinAveraging.TridiagE

open MellinAveraging.CornerPhase MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerInputs MellinAveraging.WhiteNoiseLimit.CornerModel
  MellinAveraging.TridiagDE

/-- **The cross-rank error is eventually `≤ |K| (1 + log₂ L_r)^{|A|} 2^{-k}`** across one rank
window (`L ≤ L_r ≤ 2L`, `L_r - L ≤ 4 L_r^{2/3}`) whose band satisfies `2^{(8k)³} ≤ 2 L_r^{2/3}`. -/
theorem cross_tiny_DE' {n : ℕ} (β : Fin n → ℝ) (KX AX : ℝ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ L Lr : ℕ, (2 : ℝ) ^ ((8 * k) ^ 3) ≤ 2 * (Lr : ℝ) ^ ((2 : ℝ) / 3) →
      L ≤ Lr → (Lr : ℝ) ≤ 2 * L → (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3) →
      crossDE β KX AX k L Lr ≤ |KX| * (1 + Real.logb 2 Lr) ^ |AX| * (2 : ℝ) ^ (-(k : ℝ)) := by
  have hS' : 0 ≤ ∑ a, |β a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  obtain ⟨k₁, hk₁⟩ := eventually_poly_geom_le (2 * (1 + ∑ a, |β a|)) (by positivity) 1
  refine ⟨max 1 k₁, fun k hk L Lr hkLr hLLr _hLr2 hLLr4 => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨hk1, hkk₁⟩ := hk
  rw [two_rpow_neg_nat]
  have hLr0 : 0 < Lr := pos_of_two_pow_le_rpow' hkLr
  have hk3 := k_le_cube k
  have hk23 := sq_le_cube hk1
  have hk12 := k_le_sq k
  have hM := MbandDE_le hk1
  have hM0 := MbandDE_nonneg k
  have hMb1 : (1 : ℝ) ≤ 2 ^ (32 * k ^ 2 + 3 * k + 6) := one_le_pow₀ (by norm_num)
  have hu0 := logb_nat_nonneg Lr
  have hZ0 : 0 ≤ |KX| * (1 + Real.logb 2 Lr) ^ |AX| :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hKA : KX * (1 + Real.logb 2 Lr) ^ AX ≤ |KX| * (1 + Real.logb 2 Lr) ^ |AX| := by
    have h0 : 0 ≤ (1 + Real.logb 2 Lr) ^ AX := Real.rpow_nonneg (by linarith) _
    calc KX * (1 + Real.logb 2 Lr) ^ AX ≤ |KX| * (1 + Real.logb 2 Lr) ^ AX :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |KX| * (1 + Real.logb 2 Lr) ^ |AX| :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self _)) (abs_nonneg _)
  have hρ := rho_quarter_le' hLLr hLr0 hkLr hLLr4
  have hρ0 : 0 ≤ (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
  -- the geometric sum
  have hbase : (1 + ∑ b, |β b|) * (2 * MbandDE k) ≤
      2 * (1 + ∑ b, |β b|) * 2 ^ (32 * k ^ 2 + 3 * k + 6) := by
    nlinarith [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 2 * (1 + ∑ b, |β b|))]
  have hterm : ∀ j ∈ Finset.range (k + 1), ((1 + ∑ b, |β b|) * (2 * MbandDE k)) ^ j ≤
      (2 * (1 + ∑ b, |β b|)) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hbase j).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) hMb1) hjk)
  have hsum : ∑ j ∈ Finset.range (k + 1), ((1 + ∑ b, |β b|) * (2 * MbandDE k)) ^ j ≤
      ((k : ℝ) + 1) * ((2 * (1 + ∑ b, |β b|)) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k) := by
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range (k + 1), ((1 + ∑ b, |β b|) * (2 * MbandDE k)) ^ j :=
    Finset.sum_nonneg fun j _ => by positivity
  have h4 := hk₁ k hkk₁
  unfold crossDE
  calc KX * (1 + Real.logb 2 Lr) ^ AX * (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) *
        ∑ j ∈ Finset.range (k + 1), ((1 + ∑ b, |β b|) * (2 * MbandDE k)) ^ j
      = (KX * (1 + Real.logb 2 Lr) ^ AX) * ((|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) *
        ∑ j ∈ Finset.range (k + 1), ((1 + ∑ b, |β b|) * (2 * MbandDE k)) ^ j) := by ring
    _ ≤ (|KX| * (1 + Real.logb 2 Lr) ^ |AX|) * ((2 / 2 ^ (64 * k ^ 3)) *
        (((k : ℝ) + 1) * ((2 * (1 + ∑ b, |β b|)) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k))) :=
        mul_le_mul hKA (mul_le_mul hρ hsum hsum0 (by positivity)) (mul_nonneg hρ0 hsum0) hZ0
    _ = 2 * ((((k : ℝ) + 1) ^ 1 * (2 * (1 + ∑ b, |β b|)) ^ k) *
          (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k) / 2 ^ (64 * k ^ 3) *
          (|KX| * (1 + Real.logb 2 Lr) ^ |AX|) := by ring
    _ ≤ 2 * (2 ^ (k * k) * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k) / 2 ^ (64 * k ^ 3) *
          (|KX| * (1 + Real.logb 2 Lr) ^ |AX|) := by gcongr
    _ ≤ _ := by
        rw [← pow_mul, ← pow_add, ← pow_succ']
        exact pow_div_le hZ0 (by nlinarith)


/-- **The Lipschitz error of the reference depth vectors is eventually
`≤ T (1 + |κ_β|)(1 + log₂ L_r)³ 2^{-k}`** across one rank window. -/
theorem lip_tiny_DE' {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ L Lr : ℕ,
      (2 : ℝ) ^ ((8 * k) ^ 3) ≤ 2 * (Lr : ℝ) ^ ((2 : ℝ) / 3) → L ≤ Lr → (Lr : ℝ) ≤ 2 * L →
      (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3) →
      lipDE β k Lr * siteErrDE k Lr (cornerDepth β Lr) L ≤
        traceBound β Lr * (1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3 *
          (2 : ℝ) ^ (-(k : ℝ)) := by
  have hS : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  obtain ⟨k₁, hk₁⟩ :=
    eventually_poly_geom_le ((1 + 3 * ∑ a, β a) * (1 + 6 * ∑ a, β a)) (by positivity) 1
  refine ⟨max 1 k₁, fun k hk L Lr hkLr hLLr hLr2 hLLr4 => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨hk1, hkk₁⟩ := hk
  rw [two_rpow_neg_nat]
  have hLr1 : 1 ≤ Lr := pos_of_two_pow_le_rpow' hkLr
  have hk3 := k_le_cube k
  have hk23 := sq_le_cube hk1
  have hk12 := k_le_sq k
  have hk13 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hM := MbandDE_le hk1
  have hM0 := MbandDE_nonneg k
  have hu0 := logb_nat_nonneg Lr
  have hT := traceBound_nonneg hβ Lr
  have hc := window_cbrt_ge' hkLr
  have hLip := lipDE_le hβ k Lr
  have hsite := siteErrDE_cornerDepth_le β (k := k) hLLr hLr1 hLr2 hLLr4
  have hL0 : (0 : ℝ) < L := by
    have h1 : (1 : ℝ) ≤ Lr := by exact_mod_cast hLr1
    linarith only [h1, hLr2]
  have hsite0 : 0 ≤ siteErrDE k Lr (cornerDepth β Lr) L := by
    unfold siteErrDE
    have := Real.rpow_nonneg hL0.le (-(4 : ℝ) / 3)
    positivity
  have hW0 : 0 ≤ (1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3 := by
    have := abs_nonneg (depthConst β)
    have : 0 ≤ 1 + Real.logb 2 Lr := by linarith
    positivity
  have hTW : 0 ≤ traceBound β Lr * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) :=
    mul_nonneg hT hW0
  have h1 : 1 + 3 * (∑ a, β a) * (2 * MbandDE k) ≤
      (1 + 6 * ∑ a, β a) * 2 ^ (32 * k ^ 2 + 3 * k + 6) := by
    have : (1 : ℝ) ≤ 2 ^ (32 * k ^ 2 + 3 * k + 6) := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 6 * ∑ a, β a)]
  have h2 : (1 + 3 * (∑ a, β a) * (2 * MbandDE k)) ^ k ≤
      (1 + 6 * ∑ a, β a) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 k
  have h3 : 1 + 3 * ∑ a, β a ≤ (1 + 3 * ∑ a, β a) ^ k := le_self_pow₀ (by linarith) (by omega)
  have h4 := hk₁ k hkk₁
  have hek := ePow_le_two_pow_two_mul k
  calc lipDE β k Lr * siteErrDE k Lr (cornerDepth β Lr) L
      ≤ ((k + 1) * (1 + 3 * ∑ a, β a) * (1 + 3 * (∑ a, β a) * (2 * MbandDE k)) ^ k *
            traceBound β Lr) *
          (8192 * Real.exp 1 ^ k * MbandDE k * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) /
            (Lr : ℝ) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul hLip hsite hsite0 (by positivity)
    _ ≤ ((k + 1) * (1 + 3 * ∑ a, β a) ^ k *
            ((1 + 6 * ∑ a, β a) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k) * traceBound β Lr) *
          (8192 * 2 ^ (2 * k) * 2 ^ (32 * k ^ 2 + 3 * k + 6) *
            ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) / (Lr : ℝ) ^ ((1 : ℝ) / 3)) := by
        gcongr
    _ = 2 ^ 14 * 2 ^ (2 * k) * ((((k : ℝ) + 1) ^ 1 *
            ((1 + 3 * ∑ a, β a) * (1 + 6 * ∑ a, β a)) ^ k)) *
          (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k * 2 ^ (32 * k ^ 2 + 3 * k + 6) /
          (2 * (Lr : ℝ) ^ ((1 : ℝ) / 3)) *
          (traceBound β Lr * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3)) := by
        rw [mul_pow]; ring
    _ ≤ 2 ^ 14 * 2 ^ (2 * k) * 2 ^ (k * k) *
          (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k * 2 ^ (32 * k ^ 2 + 3 * k + 6) /
          2 ^ (256 * k ^ 3) *
          (traceBound β Lr * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3)) := by
        gcongr
    _ ≤ traceBound β Lr * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) * (1 / 2 ^ k) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        exact pow_div_le hTW (by nlinarith)
    _ = _ := by ring


lemma measurable_sitePoly_refValDE (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ)
    (d : ℕ) :
    Measurable fun x : ℝ => sitePoly w d
      (refValDE k Lr D (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)))) :=
  (measurable_from_nat (f := fun m : ℕ => sitePoly w d
    (refValDE k Lr D (edgePhaseDE k (EdgeWindow.rankEdge m))))).comp EdgeWindow.measurable_edgeRank

/-- **One rank window, staircase → uniform phases**: `corner_localize_window_DE` and
`stair_sitePoly_le_DE`. -/
theorem window_phase_DE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀) (hy₀k : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * y₀ / 3)
    {Lr D : ℕ} (hLrD : 2 * D + 2 ≤ Lr) (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ)
    (xs : Finset ℝ) {A e_loc M : ℝ} (he : 0 ≤ e_loc)
    (hbd : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBadDE k C xs → ∀ v : ℂ, ‖v‖ ≤ 2 →
      ‖cornerZDE C β (EdgeWindow.edgeRank x) v‖ ≤ A)
    (hPre : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBadDE k C xs →
      |sitePoly w k (refValDE k Lr D (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)))) -
        (∑ j ∈ Finset.range (k + 1),
          PrimeNoise.taylorCoeff (cornerZDE C β (EdgeWindow.edgeRank x)) j).re| ≤ e_loc)
    (hFA : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), |cornerFDE C β (EdgeWindow.edgeRank x)| ≤ A)
    (hM : (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, sitePoly w k
      (refValDE k Lr D (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)))) ^ 2 ≤ M) :
    |EdgeWindow.windowAvg (cornerStairDE C β) (Real.sqrt y) y₀ -
        ∫ θ, sitePoly w k (refValDE k Lr D θ)
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)| ≤
      A / 2 ^ k + e_loc + A * (∑ x₀ ∈ xs, prunedFractionDE k C y y₀ x₀) +
        Real.sqrt M * Real.sqrt (∑ x₀ ∈ xs, prunedFractionDE k C y y₀ x₀) +
        refNormDE k Lr D w k * stairErrDE k k y y₀ := by
  have hb : ∀ x, |sitePoly w k
      (refValDE k Lr D (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x))))| ≤
      ∑ j ∈ Finset.range (k + 1), ∑ z : Fin j → Fin (D + D), |w j z| *
        ∏ _r : Fin j, (2 * MbandDE k) :=
    fun x => CornerPhase.abs_sitePoly_le w k (c := fun _ => 2 * MbandDE k)
      (fun i => abs_refValDE_le hLrD _ i)
  have h1 := corner_localize_window_DE C β hk hy hy₀ hy₀k _ (measurable_sitePoly_refValDE k Lr D w k)
    hb k xs he hbd hPre hFA hM
  have h2 := stair_sitePoly_le_DE hk (by omega : k ≤ 2 * k) Lr D w hy hy₀
  have := abs_sub_le (EdgeWindow.windowAvg (cornerStairDE C β) (Real.sqrt y) y₀)
    ((Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, sitePoly w k
      (refValDE k Lr D (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)))))
    (∫ θ, sitePoly w k (refValDE k Lr D θ)
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure))
  linarith

/-- **The window second moment of the reference polynomial** is its Gaussian second moment up to
`refNormDE² stairErrDE(2k) + wickSumSqDE`. -/
theorem window_second_moment_DE {k : ℕ} (hk : 1 ≤ k) {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀)
    (Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) :
    (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, sitePoly w k
        (refValDE k Lr D (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)))) ^ 2 ≤
      (∫ g, sitePoly w k (refValDEG k Lr D g) ^ 2
          ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool))) +
        refNormDE k Lr D w k ^ 2 * stairErrDE k (k + k) y y₀ + wickSumSqDE k Lr D w k := by
  have hP := isPhasePoly_sitePoly_refDE k Lr D w k
  have hP2 := PrimeNoise.IsPhasePoly.mul hP hP
  have hP2' : PrimeNoise.IsPhasePoly (primeWindowDE k)
      (fun θ => ((sitePoly w k (refValDE k Lr D θ) ^ 2 : ℝ) : ℂ)) (k + k)
      (refNormDE k Lr D w k ^ 2) := by
    refine (show (fun θ : primeWindowDE k → ℝ =>
      ((sitePoly w k (refValDE k Lr D θ) ^ 2 : ℝ) : ℂ)) = _ from ?_) ▸ (by
        rw [sq]; exact hP2)
    funext θ
    push_cast
    ring
  have h1 := stair_phase_le_DE (f := fun θ => sitePoly w k (refValDE k Lr D θ) ^ 2) hk
    (by omega) hP2' hy hy₀
  have h2 := abs_phase_sub_gauss_sitePoly_sq_DE (k := k) (Lr := Lr) (D := D)
    (A := ampBoundDE k) (fun p => by unfold ampBoundDE; exact ampDE_sq_le hk p) w k
  have a1 := (abs_le.mp h1).2
  have a2 := (abs_le.mp h2).2
  unfold wickSumSqDE
  linarith

/-- The Gaussian second moment of the site polynomial is that of the Taylor polynomial. -/
lemma gauss_second_moment_DE {n : ℕ} (β : Fin n → ℝ) {k Lr : ℕ} (hband : rankBand Lr = k)
    (w : (j : ℕ) → (Fin j → Fin (cornerDepth β Lr + cornerDepth β Lr)) → ℝ)
    (hwP : ∀ a, taylorPolyDE β Lr (cornerDepth β Lr) k a = sitePoly w k a) {B : ℝ}
    (hsm : ∫ g, taylorPolyDE β Lr (cornerDepth β Lr) (rankBand Lr)
          (refValDEG (rankBand Lr) Lr (cornerDepth β Lr) g) ^ 2
        ∂(CorrelatedDiag.stdGauss (primeWindowDE (rankBand Lr) × Bool)) ≤ B) :
    ∫ g, sitePoly w k (refValDEG k Lr (cornerDepth β Lr) g) ^ 2
        ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool)) ≤ B := by
  subst hband
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun g => ?_)) hsm
  simp only [hwP]

/-- **Uniform phases → Airy moment** at the reference rank: Wick comparison
(`abs_phase_sub_gauss_sitePoly_DE`), the Taylor identity (`DEGaussI4.taylor`), the tail bound
`I4.deGauss_tail_dom` at `R = 2` with `Re Z^s(2) ≤ B₄`, and the white-noise rate (`e₅`). -/
theorem phase_airy_DE {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {k Lr : ℕ} (hk : 1 ≤ k)
    (hLr2 : 2 ≤ Lr) (hband : rankBand Lr = k)
    (w : (j : ℕ) → (Fin j → Fin (cornerDepth β Lr + cornerDepth β Lr)) → ℝ)
    (hwP : ∀ a, taylorPolyDE β Lr (cornerDepth β Lr) k a = sitePoly w k a)
    (htaylor : (∑ j ∈ Finset.range (rankBand Lr + 1),
        PrimeNoise.taylorCoeff (gaussZDEr β Lr) j).re =
      ∫ g, taylorPolyDE β Lr (cornerDepth β Lr) (rankBand Lr)
          (refValDEG (rankBand Lr) Lr (cornerDepth β Lr) g)
        ∂(CorrelatedDiag.stdGauss (primeWindowDE (rankBand Lr) × Bool)))
    {B4 mB e5 : ℝ} (htail : (I4.gaussZDErs β Lr 2).re ≤ B4)
    (h5 : |(gaussZDEr β Lr 1).re - mB| ≤ e5) :
    |(∫ θ, sitePoly w k (refValDE k Lr (cornerDepth β Lr) θ)
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)) - mB| ≤
      wickSumDE k Lr (cornerDepth β Lr) w k + B4 / 2 ^ (k + 1) + e5 := by
  subst hband
  have h1 := abs_phase_sub_gauss_sitePoly_DE (k := rankBand Lr) (Lr := Lr) (D := cornerDepth β Lr)
    (A := ampBoundDE (rankBand Lr)) (fun p => by unfold ampBoundDE; exact ampDE_sq_le hk p) w
      (rankBand Lr)
  have hG : ∫ g, sitePoly w (rankBand Lr) (refValDEG (rankBand Lr) Lr (cornerDepth β Lr) g)
      ∂(CorrelatedDiag.stdGauss (primeWindowDE (rankBand Lr) × Bool)) =
      (∑ j ∈ Finset.range (rankBand Lr + 1),
        PrimeNoise.taylorCoeff (gaussZDEr β Lr) j).re := by
    rw [htaylor]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    exact (hwP _).symm
  rw [hG] at h1
  have h2 := I4.deGauss_tail_dom β (fun a => (hβ a).le) Lr hLr2 (R := 2) (by norm_num)
    (rankBand Lr)
  have h2' : |(∑ j ∈ Finset.range (rankBand Lr + 1),
      PrimeNoise.taylorCoeff (gaussZDEr β Lr) j).re -
      (gaussZDEr β Lr 1).re| ≤ B4 / 2 ^ (rankBand Lr + 1) := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← norm_neg, neg_sub]
    refine h2.trans ?_
    exact div_le_div_of_nonneg_right htail (by positivity)
  have a1 := abs_sub_le (∫ θ, sitePoly w (rankBand Lr)
          (refValDE (rankBand Lr) Lr (cornerDepth β Lr) θ)
          ∂(Measure.pi fun _ : primeWindowDE (rankBand Lr) => PrimeNoise.phaseMeasure))
    (∑ j ∈ Finset.range (rankBand Lr + 1), PrimeNoise.taylorCoeff (gaussZDEr β Lr) j).re mB
  have a2 := abs_sub_le
    (∑ j ∈ Finset.range (rankBand Lr + 1), PrimeNoise.taylorCoeff (gaussZDEr β Lr) j).re
    (gaussZDEr β Lr 1).re mB
  unfold wickSumDE
  linarith

/-- **One rank window, explicit form**: the window average of the staircase is the Airy value
`m_B` up to the localization, staircase, Wick, tail and white-noise errors. -/
theorem window_core_DE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {k : ℕ} (hk : 1 ≤ k)
    {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀) (hy₀k : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * y₀ / 3)
    {Lr : ℕ} (hLr2 : 2 ≤ Lr) (hLrD : 2 * cornerDepth β Lr + 2 ≤ Lr) (hband : rankBand Lr = k)
    (w : (j : ℕ) → (Fin j → Fin (cornerDepth β Lr + cornerDepth β Lr)) → ℝ)
    (hwP : ∀ a, taylorPolyDE β Lr (cornerDepth β Lr) k a = sitePoly w k a)
    (xs : Finset ℝ) {A e_loc B2 B4 mB e5 : ℝ} (he : 0 ≤ e_loc)
    (hbd : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBadDE k C xs → ∀ v : ℂ, ‖v‖ ≤ 2 →
      ‖cornerZDE C β (EdgeWindow.edgeRank x) v‖ ≤ A)
    (hPre : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBadDE k C xs →
      |refPolyDE β k Lr (cornerDepth β Lr)
          (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x))) -
        (∑ j ∈ Finset.range (k + 1),
          PrimeNoise.taylorCoeff (cornerZDE C β (EdgeWindow.edgeRank x)) j).re| ≤ e_loc)
    (hFA : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), |cornerFDE C β (EdgeWindow.edgeRank x)| ≤ A)
    (htaylor : (∑ j ∈ Finset.range (rankBand Lr + 1),
        PrimeNoise.taylorCoeff (gaussZDEr β Lr) j).re =
      ∫ g, taylorPolyDE β Lr (cornerDepth β Lr) (rankBand Lr)
          (refValDEG (rankBand Lr) Lr (cornerDepth β Lr) g)
        ∂(CorrelatedDiag.stdGauss (primeWindowDE (rankBand Lr) × Bool)))
    (hsm : ∫ g, taylorPolyDE β Lr (cornerDepth β Lr) (rankBand Lr)
          (refValDEG (rankBand Lr) Lr (cornerDepth β Lr) g) ^ 2
        ∂(CorrelatedDiag.stdGauss (primeWindowDE (rankBand Lr) × Bool)) ≤ B2)
    (htail : (I4.gaussZDErs β Lr 2).re ≤ B4)
    (h5 : |(gaussZDEr β Lr 1).re - mB| ≤ e5) :
    |EdgeWindow.windowAvg (cornerStairDE C β) (Real.sqrt y) y₀ - mB| ≤
      A / 2 ^ k + e_loc + A * (∑ x₀ ∈ xs, prunedFractionDE k C y y₀ x₀) +
        Real.sqrt (B2 + refNormDE k Lr (cornerDepth β Lr) w k ^ 2 * stairErrDE k (k + k) y y₀ +
          wickSumSqDE k Lr (cornerDepth β Lr) w k) *
          Real.sqrt (∑ x₀ ∈ xs, prunedFractionDE k C y y₀ x₀) +
        refNormDE k Lr (cornerDepth β Lr) w k * stairErrDE k k y y₀ +
        (wickSumDE k Lr (cornerDepth β Lr) w k + B4 / 2 ^ (k + 1) + e5) := by
  have hPre' : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBadDE k C xs →
      |sitePoly w k (refValDE k Lr (cornerDepth β Lr)
          (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)))) -
        (∑ j ∈ Finset.range (k + 1),
          PrimeNoise.taylorCoeff (cornerZDE C β (EdgeWindow.edgeRank x)) j).re| ≤ e_loc := by
    intro x hx hxb
    rw [← hwP]
    exact hPre x hx hxb
  have hG2 := gauss_second_moment_DE β hband w hwP hsm
  have hM0 := window_second_moment_DE hk hy hy₀ Lr (cornerDepth β Lr) w
  have hM : (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, sitePoly w k
      (refValDE k Lr (cornerDepth β Lr)
        (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)))) ^ 2 ≤
      B2 + refNormDE k Lr (cornerDepth β Lr) w k ^ 2 * stairErrDE k (k + k) y y₀ +
          wickSumSqDE k Lr (cornerDepth β Lr) w k := by linarith
  have h1 := window_phase_DE C β hk hy hy₀ hy₀k hLrD w xs he hbd hPre' hFA hM
  have h2 := phase_airy_DE β hβ hk hLr2 hband w hwP htaylor htail h5
  have := abs_sub_le (EdgeWindow.windowAvg (cornerStairDE C β) (Real.sqrt y) y₀)
    (∫ θ, sitePoly w k (refValDE k Lr (cornerDepth β Lr) θ)
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)) mB
  linarith


set_option maxHeartbeats 1000000 in
/-- **The ranks of a window inside one band** (`L_r` large): every window rank `L = edgeRank x`
has `y₀ ≤ L ≤ L_r ≤ 2L`, `L_r - L ≤ 4 L_r^{2/3}`, `4(D+1) ≤ L`, `2|L - L_r| ≤ L`, its edge region
of depth `D + 1` is covered by `relGrid (gridSizeDE β L_r)`, its near sites lie in the band `k`,
and `rankBand L = k`. -/
theorem window_rank_band {n : ℕ} (β : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) {Y y₀ : ℝ}
    (hlo : Real.exp 1 ^ ((8 * k) ^ 3) + Real.sqrt Y ≤ y₀)
    (hhi : y₀ + 2 * Real.sqrt Y < Real.exp 1 ^ ((8 * (k + 1)) ^ 3)) (hY : Y ≤ 2 * y₀)
    (hY' : y₀ ≤ 2 * Y) (hy₀ : (2 : ℝ) ^ 20 ≤ y₀) {Lr : ℕ}
    (hLr : Lr = EdgeWindow.edgeRank (y₀ + Real.sqrt Y))
    (hG : (32 * |depthConst β| + 48) * (1 + Real.logb 2 Lr) ^ 3 ≤ (Lr : ℝ) ^ ((1 : ℝ) / 3))
    {x : ℝ} (hx : x ∈ Ioc y₀ (y₀ + Real.sqrt Y)) :
    y₀ ≤ EdgeWindow.edgeRank x ∧ EdgeWindow.edgeRank x ≤ Lr ∧
      (Lr : ℝ) ≤ 2 * EdgeWindow.edgeRank x ∧
      (Lr : ℝ) - EdgeWindow.edgeRank x ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3) ∧
      4 * ((cornerDepth β Lr : ℝ) + 1) ≤ EdgeWindow.edgeRank x ∧
      2 * |(EdgeWindow.edgeRank x : ℝ) - Lr| ≤ EdgeWindow.edgeRank x ∧
      EdgeWindow.rankEdge (EdgeWindow.edgeRank x) -
          CorrelatedDiag.ySite (EdgeWindow.edgeRank x - (cornerDepth β Lr + 1)) + 3 ≤
        (gridSizeDE β Lr : ℝ) ∧
      (∀ dd : Fin (cornerDepth β Lr + 1),
        Real.exp 1 ^ ((8 * k) ^ 3) ≤ CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd) ∧
        CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd) + 1 <
          Real.exp 1 ^ ((8 * (k + 1)) ^ 3)) ∧
      rankBand (EdgeWindow.edgeRank x) = k := by
  have hy₀' : (1048576 : ℝ) ≤ y₀ := by norm_num at hy₀; linarith
  have hY0 : 0 < Y := by linarith
  set W := Real.sqrt Y with hW
  set L := EdgeWindow.edgeRank x with hLdef
  set D := cornerDepth β Lr with hDdef
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := rankWindow_ranks hy₀ hY hY' hW hLr hx hLdef
  obtain ⟨hc2W, -, -⟩ := rankWindow_top hy₀ hY hY'
  rw [← hW, ← hLr] at hc2W
  have hy₀L : y₀ ≤ L := le_rank_of_window hy₀ h6
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hLr1 : 1 ≤ Lr := le_trans hL1 h1
  obtain ⟨hD16, hc48, hGc, -⟩ := depth_window_facts β hLr1 hG
  rw [← hDdef] at hD16 hGc
  have hD4 : 4 * ((D : ℝ) + 1) ≤ L := by linarith
  have hD4n : 4 * (D + 1) ≤ L := by
    have : ((4 * (D + 1) : ℕ) : ℝ) ≤ L := by push_cast; linarith
    exact_mod_cast this
  have hdist := rank_dist_le h1 h2 h3 (by linarith)
  -- the edge region of depth `D + 1`
  have hreg := rankEdge_sub_ySite_le (L := L) (D := D + 1) (by omega) hD4n
  have hneg := rpow_neg_third_le_two_div (L := L) (Lr := Lr) (by omega) (by omega) h2
  have hc0 : 0 < (Lr : ℝ) ^ ((1 : ℝ) / 3) := by linarith
  have hregG : EdgeWindow.rankEdge L - CorrelatedDiag.ySite (L - (D + 1)) ≤
      4 * ((D : ℝ) + 1) / (Lr : ℝ) ^ ((1 : ℝ) / 3) := by
    refine hreg.trans ?_
    push_cast
    calc 2 * ((D : ℝ) + 1) * (L : ℝ) ^ (-(1 : ℝ) / 3)
        ≤ 2 * ((D : ℝ) + 1) * (2 / (Lr : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hneg (by positivity)
      _ = 4 * ((D : ℝ) + 1) / (Lr : ℝ) ^ ((1 : ℝ) / 3) := by ring
  have hW1 : 2 ≤ W := by
    rw [hW, show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hedge : EdgeWindow.rankEdge L - CorrelatedDiag.ySite (L - (D + 1)) ≤ W := by linarith
  obtain ⟨hband, hrb⟩ := rankWindow_band hk hlo hhi hW1 h4 h5 (by omega) hedge
  refine ⟨hy₀L, h1, h2, h3, hD4, hdist, ?_, hband, hrb⟩
  have hceil := Nat.le_ceil (4 * ((D : ℝ) + 1) / (Lr : ℝ) ^ ((1 : ℝ) / 3))
  unfold gridSizeDE
  push_cast
  linarith

/-- **`hPre` on a window inside one band**: for every window position `x` off
`cornerBadDE k C (relGrid (gridSizeDE β L_r))`, the reference polynomial at the rank-edge phases
of `x` is the Taylor polynomial of `𝔷_{edgeRank x}` up to `2^{-k} + e_X + e_L`, given the I3′
localization `hloc`, the cross-rank stability `hcross`, the I2′ weights `w` at `L_r`, and the
numerical bounds `e_X`, `e_L` of the cross-rank and Lipschitz errors. -/
theorem window_hPre_DE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) {Y y₀ : ℝ}
    (hlo : Real.exp 1 ^ ((8 * k) ^ 3) + Real.sqrt Y ≤ y₀)
    (hhi : y₀ + 2 * Real.sqrt Y < Real.exp 1 ^ ((8 * (k + 1)) ^ 3)) (hY : Y ≤ 2 * y₀)
    (hY' : y₀ ≤ 2 * Y) (hy₀ : (2 : ℝ) ^ 20 ≤ y₀) {Lr : ℕ}
    (hLr : Lr = EdgeWindow.edgeRank (y₀ + Real.sqrt Y))
    (hG : (32 * |depthConst β| + 48) * (1 + Real.logb 2 Lr) ^ 3 ≤ (Lr : ℝ) ^ ((1 : ℝ) / 3))
    {KX AX eX eL : ℝ}
    (w : (j : ℕ) → (Fin j → Fin (cornerDepth β Lr + cornerDepth β Lr)) → ℝ)
    (hw : ∀ j, ∑ z, |w j z| ≤ (3 * ∑ a, β a) ^ j / j.factorial * traceBound β Lr)
    (hwP : ∀ a, taylorPolyDE β Lr (cornerDepth β Lr) k a = sitePoly w k a)
    (hloc : ∀ L : ℕ, L ≤ Lr → y₀ ≤ L → 4 * cornerDepth β Lr ≤ L →
      ‖∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff (cornerZDE C β L) j -
        ∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff
          (nearZDE β L (cornerDepth β Lr) (nearValsDE C L (cornerDepth β Lr))) j‖ ≤ 1 / 2 ^ k)
    (hcross : ∀ L : ℕ, 2 * |(L : ℝ) - Lr| ≤ Lr →
      ∀ a : Fin (cornerDepth β Lr + cornerDepth β Lr) → ℝ, (∀ i, |a i| ≤ 2 * MbandDE k) →
      |taylorPolyDE β L (cornerDepth β Lr) k a - taylorPolyDE β Lr (cornerDepth β Lr) k a| ≤
        crossDE β KX AX k L Lr)
    (htX : ∀ L : ℕ, L ≤ Lr → (Lr : ℝ) ≤ 2 * L → (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3) →
      crossDE β KX AX k L Lr ≤ eX)
    (htL : ∀ L : ℕ, L ≤ Lr → (Lr : ℝ) ≤ 2 * L → (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3) →
      lipDE β k Lr * siteErrDE k Lr (cornerDepth β Lr) L ≤ eL) :
    ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt Y), x ∉ cornerBadDE k C (relGrid (gridSizeDE β Lr)) →
      |refPolyDE β k Lr (cornerDepth β Lr)
          (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x))) -
        (∑ j ∈ Finset.range (k + 1),
          PrimeNoise.taylorCoeff (cornerZDE C β (EdgeWindow.edgeRank x)) j).re| ≤
      1 / 2 ^ k + eX + eL := by
  intro x hx hxb
  obtain ⟨hy₀L, h1, h2, h3, hD4, hdist, hN, hband, -⟩ :=
    window_rank_band β hk hlo hhi hY hY' hy₀ hLr hG hx
  set L := EdgeWindow.edgeRank x with hLdef
  have hD4n : 4 * cornerDepth β Lr ≤ L := by
    have : ((4 * cornerDepth β Lr : ℕ) : ℝ) ≤ L := by push_cast; linarith
    exact_mod_cast this
  have hDL : cornerDepth β Lr + 1 ≤ L := by
    have : ((cornerDepth β Lr + 1 : ℕ) : ℝ) ≤ L := by push_cast; linarith
    exact_mod_cast this
  have hgood := hgoodDE_of_not_cornerBadDE (C := C) (k := k) (D := cornerDepth β Lr + 1) hDL hN
    hband hk hxb
  have hLL : (L : ℝ) ≤ Lr := by exact_mod_cast h1
  have hdistLr : 2 * |(L : ℝ) - Lr| ≤ Lr := by linarith
  have hP := hPre_DE_at β (hloc L h1 hy₀L hD4n) (hcross L hdistLr) w hw hwP hD4 hdist h1 hgood
  have hX := htX L h1 h2 h3
  have hL' := htL L h1 h2 h3
  linarith


end MellinAveraging.TridiagE

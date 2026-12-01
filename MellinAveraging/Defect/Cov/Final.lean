import MellinAveraging.Defect.Cov.FarGUE

/-!
# §6: the covariance inputs of `PlateauDefect.defect_genus_from_GUE`

For the frozen GUE array (`ev`, Weyl law `hlaw`, pair law `hpair`, four-corner law `hquad`),
fixed `μ > 0`, `β₁, β₂ > 0` and `k(L) = kMu μ L`:

* `hcov₂_of_JN`: the hypothesis `hcov₂` of `defect_genus_from_GUE` for
  `G₂ ω L = Z_L(β₂) = gueThermalProduct ev ![β₂] ω L` — the covariance envelope along the moving
  corner `L ↦ Z_{L-k(L)}(β₂)`;
* `productCov_of_JN`: the field `cov` of `GUEInputsRate` for the product
  `F_L = Z_L(β₁) Z_{L-k(L)}(β₂)` (eq. (6.10)).

Both have the form `|Cov| ≤ A (2 + u_L)^p covEnvelope(L^{2/3}, L - L')` for `1 ≤ L' ≤ L`,
`2(L - L') ≤ L`. The proof follows §6/App. A.2: moments for `j = L - L' < θ(L) =
2k(L) + 4L^{2/3}` (`θ(L) ≲ u L^{2/3}`, absorbed by one more power of `u` in the envelope, as
in the paper's `d_L = O(u^{1/3} L^{2/3})`), and for `j ≥ θ(L)` the four corners
`L' - k(L') < L' < L - k(L) < L` are in the far regime: every cross-group rank gap is at least
`j - k(L) ≥ j/2`, within-group gaps are `k ≥ L^{2/3}` (`kMu_bounds_eventually`), so
`far_four_GUE` gives `≲ u^p L^{4/3}/j²`. No monotonicity of `L ↦ L - k(L)` is needed: in the far
regime the cross gaps are bounded below by `j - k(L)` directly, so the floor in `kMu` plays no role.
-/

open MeasureTheory ProbabilityTheory Finset Real
open MellinAveraging.Literature MellinAveraging.Minors MellinAveraging.PlateauDefect

noncomputable section

namespace MellinAveraging.Defect.Cov

/-! ## Numerical bookkeeping -/

lemma pairOK_mk {r s : ℕ} {β M G : ℝ} (hr : 1 ≤ r) (h4 : r + 4 ≤ s) (h3 : s ≤ 3 * r)
    (hsM : (s : ℝ) ^ ((2 : ℝ) / 3) ≤ M) (hMG : M ≤ G) (hG : 0 < G)
    (hGg : G ≤ ((s - r : ℕ) : ℝ)) (hβ : M / G ≤ β) : PairOK r s β := by
  have hs0 : 0 ≤ (s : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  exact ⟨hr, h4, h3, hsM.trans (hMG.trans hGg),
    (div_le_div₀ (hs0.trans hsM) hsM hG hGg).trans hβ⟩

lemma logb_le_two_logb {N L : ℕ} (hN : 1 ≤ N) (h : L ≤ N ^ 2) :
    Real.logb 2 L ≤ 2 * Real.logb 2 N := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [Nat.cast_zero, Real.logb_zero]
    have := Real.logb_nonneg one_lt_two (show (1 : ℝ) ≤ N by exact_mod_cast hN); linarith
  · have : Real.logb 2 L ≤ Real.logb 2 ((N : ℝ) ^ 2) :=
      Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hL) (by exact_mod_cast h)
    rw [Real.logb_pow] at this; push_cast at this; linarith

lemma rpow_two_thirds_ge_sixteen {L : ℕ} (hL : 64 ≤ L) : (16 : ℝ) ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := by
  calc (16 : ℝ) = (64 : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [show (64 : ℝ) = 4 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hL)
        (by norm_num)

/-- `(L^4)⁻¹ ≤ L^{4/3}/j²` for `1 ≤ j ≤ L`. -/
lemma inv_pow_four_le_env {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) :
    ((L : ℝ) ^ 4)⁻¹ ≤ ((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (j : ℝ) ^ 2 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hj.trans hjL
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hM1 : 1 ≤ ((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 :=
    one_le_pow₀ (Real.one_le_rpow hL1 (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  have hjL' : (j : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := by
    have : (j : ℝ) ≤ L := by exact_mod_cast hjL
    calc (j : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ hj0.le this 2
      _ ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have h4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  calc ((L : ℝ) ^ 4)⁻¹ * (j : ℝ) ^ 2 ≤ ((L : ℝ) ^ 4)⁻¹ * (L : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hjL' (by positivity)
    _ = 1 := inv_mul_cancel₀ h4.ne'
    _ ≤ _ := hM1

/-- **The far regime for the four corners.** -/
theorem far_setup {μ : ℝ} {N₀ : ℕ} (hN₀ : 8 ≤ N₀)
    (hk : ∀ N : ℕ, N₀ ≤ N → 4 ≤ kMu μ N ∧ (N : ℝ) ^ ((2 : ℝ) / 3) ≤ kMu μ N ∧ 6 * kMu μ N ≤ N)
    {L L' : ℕ} (hL : max (2 * N₀) 64 ≤ L) (h2 : L' ≤ L) (h3 : 2 * (L - L') ≤ L)
    (hθ : 2 * (kMu μ L : ℝ) + 4 * (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ)) :
    let β := 2 * (L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ)
    PairOK (L' - kMu μ L') L' 1 ∧ PairOK (L - kMu μ L) L 1 ∧
      PairOK (L' - kMu μ L') (L - kMu μ L) β ∧ PairOK (L' - kMu μ L') L β ∧
      PairOK L' (L - kMu μ L) β ∧ PairOK L' L β ∧
      2 ≤ L' - kMu μ L' ∧ Real.logb 2 L ≤ 2 * Real.logb 2 (L' - kMu μ L' : ℕ) ∧
      0 ≤ β ∧ β ≤ 1 ∧ 1 ≤ L - L' := by
  intro β
  have hL64 : 64 ≤ L := le_trans (le_max_right _ _) hL
  have hL2N : 2 * N₀ ≤ L := le_trans (le_max_left _ _) hL
  have hN₀L : N₀ ≤ L := by omega
  have hN₀L' : N₀ ≤ L' := by omega
  obtain ⟨hk4, hk23, hk6⟩ := hk L hN₀L
  obtain ⟨hk4', hk23', hk6'⟩ := hk L' hN₀L'
  set k := kMu μ L with hkdef
  set k' := kMu μ L' with hk'def
  set j := L - L' with hjdef
  have hM16 := rpow_two_thirds_ge_sixteen hL64
  set M : ℝ := (L : ℝ) ^ ((2 : ℝ) / 3) with hMdef
  have hjR : 2 * (k : ℝ) + 64 ≤ (j : ℝ) := by linarith
  have hjN : 2 * k + 64 ≤ j := by exact_mod_cast hjR
  have hj0 : (0 : ℝ) < j := by
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  -- ranks
  have hr₁ : 5 * L ≤ 12 * (L' - k') := by omega
  have hL'eq : L' + j = L := by omega
  -- the within-pair conditions
  have hw : ∀ {N kk : ℕ}, 4 ≤ kk → (N : ℝ) ^ ((2 : ℝ) / 3) ≤ kk → 6 * kk ≤ N →
      PairOK (N - kk) N 1 := by
    intro N kk h4 h23 h6
    have hsub : ((N - (N - kk) : ℕ) : ℝ) = kk := by
      rw [show N - (N - kk) = kk by omega]
    have hk0 : (0 : ℝ) < kk := by exact_mod_cast (by omega : 0 < kk)
    refine pairOK_mk (M := (N : ℝ) ^ ((2 : ℝ) / 3)) (G := kk) (by omega) (by omega) (by omega)
      le_rfl h23 hk0 (by rw [hsub]) ?_
    rw [div_le_one hk0]; exact h23
  refine ⟨hw hk4' hk23' hk6', hw hk4 hk23 hk6, ?_⟩
  -- cross pairs
  have hG : 0 < (j : ℝ) / 2 := by positivity
  have hMG : M ≤ (j : ℝ) / 2 := by
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have hβeq : M / ((j : ℝ) / 2) = β := by
    show M / ((j : ℝ) / 2) = 2 * M / (j : ℝ)
    field_simp
  have hcross : ∀ {a b : ℕ}, L' - k' ≤ a → a + 4 ≤ b → b ≤ L → (j : ℝ) - k ≤ ((b - a : ℕ) : ℝ) →
      PairOK a b β := by
    intro a b ha hab hb hgap
    have hsM : (b : ℝ) ^ ((2 : ℝ) / 3) ≤ M :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb) (by norm_num)
    refine pairOK_mk (M := M) (G := (j : ℝ) / 2) (by omega) hab (by omega) hsM hMG hG ?_
      (le_of_eq hβeq)
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have hkR : (0 : ℝ) ≤ k' := by positivity
  have hsq : L ≤ (L' - k') ^ 2 := by
    obtain ⟨t, ht⟩ : ∃ t, t = L' - k' := ⟨_, rfl⟩
    rw [← ht]
    have h5 : 5 * L ≤ 12 * t := ht ▸ hr₁
    have h3' : 3 ≤ t := by omega
    nlinarith
  refine ⟨hcross le_rfl (by omega) (by omega) ?_, hcross le_rfl (by omega) le_rfl ?_,
    hcross (by omega) (by omega) (by omega) ?_, hcross (by omega) (by omega) le_rfl ?_, by omega,
    logb_le_two_logb (by omega) hsq, by positivity, ?_, by omega⟩
  · rw [show L - k - (L' - k') = (j - k) + k' by omega, Nat.cast_add,
      Nat.cast_sub (show k ≤ j by omega)]
    linarith
  · rw [show L - (L' - k') = j + k' by omega, Nat.cast_add]; linarith
  · have e : ((L - k - L' : ℕ) : ℝ) = (j : ℝ) - k := by
      rw [show L - k - L' = j - k by omega, Nat.cast_sub (show k ≤ j by omega)]
    exact e.symm.le
  · rw [show L - L' = j by omega]; have : (0 : ℝ) ≤ k := by positivity
    linarith
  · show 2 * M / (j : ℝ) ≤ 1
    rw [div_le_one hj0]
    have : (0 : ℝ) ≤ k := by positivity
    linarith

/-- Conversion of a far bound `a β² X + L^{-4} R`, `β = 2M/j`, into `C U M²/j²`. -/
lemma far_final {c a X R M j Linv C₁ C₂ U : ℝ} (hj : 0 < j) (ha : 0 ≤ a)
    (hc : |c| ≤ a * (2 * M / j) ^ 2 * X + Linv * R) (hLinv : Linv ≤ M ^ 2 / j ^ 2)
    (hR0 : 0 ≤ R) (hXU : X ≤ C₁ * U) (hRU : R ≤ C₂ * U) :
    |c| ≤ (4 * a * C₁ + C₂) * U * (M ^ 2 / j ^ 2) := by
  have e : a * (2 * M / j) ^ 2 * X = 4 * a * X * (M ^ 2 / j ^ 2) := by field_simp; ring
  have hMj : 0 ≤ M ^ 2 / j ^ 2 := by positivity
  have h1 : 4 * a * X * (M ^ 2 / j ^ 2) ≤ 4 * a * (C₁ * U) * (M ^ 2 / j ^ 2) := by
    gcongr
  have h2 : Linv * R ≤ M ^ 2 / j ^ 2 * (C₂ * U) :=
    mul_le_mul hLinv hRU hR0 hMj
  rw [e] at hc
  nlinarith

lemma pow_le_pow_of_le_add {u : ℝ} (hu : 1 ≤ u) {a b : ℕ} (h : a ≤ b) : u ^ a ≤ u ^ b :=
  pow_le_pow_right₀ hu h

/-- `(2 + 2AV + 4e)(1 + 2(2 + 2AV))/2 ≤ C V²` and the four-corner analogue. -/
lemma tail_poly_le {A V c : ℝ} (hA : 0 ≤ A) (hV : 1 ≤ V) (hc : 0 ≤ c) (n : ℝ) (hn : 0 ≤ n) :
    (2 + n * (A * V) + c) * (1 + 2 * (2 + n * (A * V))) / 2
      ≤ ((2 + n * A + c) * (5 + 2 * n * A) / 2) * V ^ 2 := by
  have h1 : 2 + n * (A * V) + c ≤ (2 + n * A + c) * V := by nlinarith
  have h2 : 1 + 2 * (2 + n * (A * V)) ≤ (5 + 2 * n * A) * V := by nlinarith
  have h0 : 0 ≤ 1 + 2 * (2 + n * (A * V)) := by positivity
  have := mul_le_mul h1 h2 h0 (by positivity)
  nlinarith

/-- The moment regime for a covariance of two traces/products, `|Cov(X,Y)| ≤ (EX² + EY²)/2`. -/
lemma abs_cov_le_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y BX BY : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hBX : Integrable BX P)
    (hBY : Integrable BY P) (hXB : ∀ ω, X ω ^ 2 ≤ BX ω) (hYB : ∀ ω, Y ω ^ 2 ≤ BY ω) {b : ℝ}
    (hbX : ∫ ω, BX ω ∂P ≤ b) (hbY : ∫ ω, BY ω ∂P ≤ b) : |cov[X, Y; P]| ≤ b := by
  have mX := memLp_two_of_sq_le hX.aestronglyMeasurable hBX hXB
  have mY := memLp_two_of_sq_le hY.aestronglyMeasurable hBY hYB
  refine (abs_covariance_le_moment mX mY).trans ?_
  obtain ⟨-, -, h1, -⟩ := int_sq_int_le hX hBX hXB
  obtain ⟨-, -, h2, -⟩ := int_sq_int_le hY hBY hYB
  have e1 : P[X ^ 2] = ∫ ω, X ω ^ 2 ∂P := rfl
  have e2 : P[Y ^ 2] = ∫ ω, Y ω ^ 2 ∂P := rfl
  rw [e1, e2]; linarith

/-- **The hypothesis `hcov₂` of `defect_genus_from_GUE`**: covariance envelope along the moving
corner `L ↦ Z_{L - k_μ(L)}(β₂)`. -/
theorem hcov₂_of_JN (hJN : JohanssonNordenstamGUEMinors) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {β₂ μ : ℝ} (hβ₂ : 0 < β₂) (hμ : 0 < μ) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L),
          fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L' - kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
  simp only [gueThermalProduct_one]
  obtain ⟨A, p, hA, hm⟩ := moment8 ev hev hlaw hβ₂
  obtain ⟨N₀, hN₀, hk⟩ := kMu_bounds_eventually hμ
  have i8 : ∀ N : ℕ, Integrable (fun ω => 1 + Zt ev β₂ N ω ^ 8) P := fun N =>
    (integrable_const 1).add (integrable_Zt_pow hev hlaw β₂ N 8)
  have hm1 : ∀ N L : ℕ, N ≤ L → ∫ ω, (1 + Zt ev β₂ N ω ^ 8) ∂P ≤ (1 + A) * (2 + Real.logb 2 L) ^ p := by
    intro N L hNL
    rw [integral_add (integrable_const 1) (integrable_Zt_pow hev hlaw β₂ N 8)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have := moment8_le hA hm hNL
    have h1 : 1 ≤ (2 + Real.logb 2 L) ^ p :=
      one_le_pow₀ (by have := EdgeBounds.logb_two_nonneg L; linarith)
    nlinarith
  refine cov_envelope_of_regimes (fun L L' => cov[Zt ev β₂ (L - kMu μ L), Zt ev β₂ (L' - kMu μ L'); P])
    (fun L => 2 * (kMu μ L : ℝ) + 4 * (L : ℝ) ^ ((2 : ℝ) / 3)) (K := 4 * μ + 4) (by linarith)
    (fun L hL => ?_) (fun L hL => ?_) ⟨1 + A, p, fun L L' h1 h2 => ?_⟩ ?_
  · have := kMu_le_near hμ.le L
    have hu : 1 ≤ 2 + Real.logb 2 L := by have := EdgeBounds.logb_two_nonneg L; linarith
    have hM : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    nlinarith
  · have : (0 : ℝ) ≤ kMu μ L := by positivity
    have hM : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    linarith
  · exact abs_cov_le_of_sq_le (measurable_Zt hev β₂ _) (measurable_Zt hev β₂ _) (i8 _) (i8 _)
      (fun ω => sq_le_one_add_pow8) (fun ω => sq_le_one_add_pow8)
      (hm1 _ _ (by omega)) (hm1 _ _ (by omega))
  · refine ⟨max (2 * N₀) 64, 8 * Cenv β₂ ^ 2 + (2 + 2 * A + 4 * Real.exp (1 / 2)) *
      (5 + 2 * 2 * A) / 2, 2 + 2 * p, fun L L' hL h1 h2 h3 hθ => ?_⟩
    obtain ⟨-, -, hab, -, -, -, ha2, hlog, hβ0, hβ1, hj1⟩ := far_setup hN₀ hk hL h2 h3 hθ
    have hfar := far_two_GUE hJN ev hev hlaw ha2 (by omega : L - kMu μ L ≤ L) hlog hβ1 hab
      (hpair (L - kMu μ L) (L' - kMu μ L') (by have := hab.2.1; omega)) hβ₂ hβ₂ hA hm hm
    rw [covariance_comm] at hfar
    have hu1 : 1 ≤ 2 + Real.logb 2 L := by have := EdgeBounds.logb_two_nonneg L; linarith
    have hV : 1 ≤ (2 + Real.logb 2 L) ^ p := one_le_pow₀ hu1
    have hj0 : (0 : ℝ) < ((L - L' : ℕ) : ℝ) := by exact_mod_cast hj1
    have hC := Cenv_nonneg hβ₂
    refine (far_final (a := 2) (X := Cenv β₂ * Cenv β₂ * (2 + Real.logb 2 L) ^ 2) hj0
      (by norm_num) hfar (inv_pow_four_le_env hj1 (by omega))
      (by positivity) (C₁ := Cenv β₂ ^ 2) (C₂ := (2 + 2 * A + 4 * Real.exp (1 / 2)) *
      (5 + 2 * 2 * A) / 2) (U := (2 + Real.logb 2 L) ^ (2 + 2 * p)) ?_ ?_).trans (le_of_eq ?_)
    · rw [← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega)) (by positivity)
    · have := tail_poly_le hA hV (by positivity : (0 : ℝ) ≤ 4 * Real.exp (1 / 2)) 2 (by norm_num)
      have e : 2 + 2 * A * (2 + Real.logb 2 L) ^ p = 2 + 2 * (A * (2 + Real.logb 2 L) ^ p) := by
        ring
      rw [e]
      refine this.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by omega)
    · ring

/-- **The field `cov` of `GUEInputsRate` for `F_{μ,L} = Z_L(β₁) Z_{L-k_μ(L)}(β₂)`** (eq. (6.10)). -/
theorem productCov_of_JN (hJN : JohanssonNordenstamGUEMinors)
    (hJN4 : JohanssonNordenstamGUEMinors4) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 < μ) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L),
          fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L' *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L' - kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
  simp only [gueThermalProduct_one]
  obtain ⟨A₁, p₁, hA₁, hm₁'⟩ := moment8 ev hev hlaw hβ₁
  obtain ⟨A₂, p₂, hA₂, hm₂'⟩ := moment8 ev hev hlaw hβ₂
  set A := max A₁ A₂ with hAdef
  set p := max p₁ p₂ with hpdef
  have hA : 0 ≤ A := le_max_of_le_left hA₁
  have hweak : ∀ {Ai : ℝ} {pi : ℕ}, Ai ≤ A → pi ≤ p → 0 ≤ Ai → ∀ N : ℕ,
      Ai * (2 + Real.logb 2 N) ^ pi ≤ A * (2 + Real.logb 2 N) ^ p := by
    intro Ai pi hAi hpi hAi0 N
    have hu1 : 1 ≤ 2 + Real.logb 2 N := by have := EdgeBounds.logb_two_nonneg N; linarith
    exact mul_le_mul hAi (pow_le_pow_right₀ hu1 hpi) (by positivity) hA
  have hm₁ : ∀ N : ℕ, ∫ ω, Zt ev β₁ N ω ^ 8 ∂P ≤ A * (2 + Real.logb 2 N) ^ p := fun N =>
    (hm₁' N).trans (hweak (le_max_left _ _) (le_max_left _ _) hA₁ N)
  have hm₂ : ∀ N : ℕ, ∫ ω, Zt ev β₂ N ω ^ 8 ∂P ≤ A * (2 + Real.logb 2 N) ^ p := fun N =>
    (hm₂' N).trans (hweak (le_max_right _ _) (le_max_right _ _) hA₂ N)
  obtain ⟨N₀, hN₀, hk⟩ := kMu_bounds_eventually hμ
  have i8 : ∀ (β : ℝ) (N : ℕ), Integrable (fun ω => Zt ev β N ω ^ 8) P := fun β N =>
    integrable_Zt_pow hev hlaw β N 8
  have iB : ∀ M N : ℕ, Integrable (fun ω => 1 + Zt ev β₁ M ω ^ 8 + Zt ev β₂ N ω ^ 8) P :=
    fun M N => ((integrable_const 1).add (i8 β₁ M)).add (i8 β₂ N)
  have hmB : ∀ M N L : ℕ, M ≤ L → N ≤ L →
      ∫ ω, (1 + Zt ev β₁ M ω ^ 8 + Zt ev β₂ N ω ^ 8) ∂P ≤ (1 + 2 * A) * (2 + Real.logb 2 L) ^ p := by
    intro M N L hM hN
    have i1 : Integrable (fun ω => 1 + Zt ev β₁ M ω ^ 8) P := (integrable_const 1).add (i8 β₁ M)
    rw [integral_add i1 (i8 β₂ N), integral_add (integrable_const 1) (i8 β₁ M)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have := moment8_le hA hm₁ hM
    have := moment8_le hA hm₂ hN
    have h1 : 1 ≤ (2 + Real.logb 2 L) ^ p :=
      one_le_pow₀ (by have := EdgeBounds.logb_two_nonneg L; linarith)
    nlinarith
  refine cov_envelope_of_regimes
    (fun L L' => cov[fun ω => Zt ev β₁ L ω * Zt ev β₂ (L - kMu μ L) ω,
      fun ω => Zt ev β₁ L' ω * Zt ev β₂ (L' - kMu μ L') ω; P])
    (fun L => 2 * (kMu μ L : ℝ) + 4 * (L : ℝ) ^ ((2 : ℝ) / 3)) (K := 4 * μ + 4) (by linarith)
    (fun L hL => ?_) (fun L hL => ?_) ⟨1 + 2 * A, p, fun L L' h1 h2 => ?_⟩ ?_
  · have := kMu_le_near hμ.le L
    have hu : 1 ≤ 2 + Real.logb 2 L := by have := EdgeBounds.logb_two_nonneg L; linarith
    have hM : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    nlinarith
  · have : (0 : ℝ) ≤ kMu μ L := by positivity
    have hM : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    linarith
  · exact abs_cov_le_of_sq_le ((measurable_Zt hev β₁ _).mul (measurable_Zt hev β₂ _))
      ((measurable_Zt hev β₁ _).mul (measurable_Zt hev β₂ _)) (iB _ _) (iB _ _)
      (fun ω => sq_mul_le_pow8) (fun ω => sq_mul_le_pow8)
      (hmB _ _ _ le_rfl (by omega)) (hmB _ _ _ h2 (by omega))
  · refine ⟨max (2 * N₀) 64, 24 * 4 * (Cenv β₁ * Cenv β₂) ^ 2 +
      (2 + 4 * A + 4 * Real.exp (1 / 2)) * (5 + 2 * 4 * A) / 2, 4 + 2 * p,
      fun L L' hL h1 h2 h3 hθ => ?_⟩
    obtain ⟨h₁₂, h₃₄, h₁₃, h₁₄, h₂₃, h₂₄, ha2, hlog, hβ0, hβ1, hj1⟩ :=
      far_setup hN₀ hk hL h2 h3 hθ
    have hfar := far_four_GUE hJN hJN4 ev hev hlaw ha2 le_rfl hlog hβ1 h₁₂ h₃₄ h₁₃ h₁₄ h₂₃ h₂₄
      (hpair L' (L' - kMu μ L') (by omega)) (hpair L (L - kMu μ L) (by omega))
      (hquad (L' - kMu μ L') L' (L - kMu μ L) L (by omega) (by omega) (by omega))
      hβ₁ hβ₂ hA hm₁ hm₂
    have hu1 : 1 ≤ 2 + Real.logb 2 L := by have := EdgeBounds.logb_two_nonneg L; linarith
    have hV : 1 ≤ (2 + Real.logb 2 L) ^ p := one_le_pow₀ hu1
    have hj0 : (0 : ℝ) < ((L - L' : ℕ) : ℝ) := by exact_mod_cast hj1
    have hC₁ := Cenv_nonneg hβ₁
    have hC₂ := Cenv_nonneg hβ₂
    have hfar' : |cov[fun ω => Zt ev β₁ L ω * Zt ev β₂ (L - kMu μ L) ω,
        fun ω => Zt ev β₁ L' ω * Zt ev β₂ (L' - kMu μ L') ω; P]|
        ≤ 24 * (2 * (L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ)) ^ 2 *
            ((Cenv β₁ * Cenv β₂) ^ 2 * (2 + Real.logb 2 L) ^ 4) +
          ((L : ℝ) ^ 4)⁻¹ * ((2 + 4 * (A * (2 + Real.logb 2 L) ^ p) + 4 * Real.exp (1 / 2)) *
            (1 + 2 * (2 + 4 * (A * (2 + Real.logb 2 L) ^ p))) / 2) := by
      convert hfar using 2
    refine (far_final (a := 24) hj0 (by norm_num) hfar' (inv_pow_four_le_env hj1 (by omega))
      (by positivity) (C₁ := (Cenv β₁ * Cenv β₂) ^ 2)
      (C₂ := (2 + 4 * A + 4 * Real.exp (1 / 2)) * (5 + 2 * 4 * A) / 2)
      (U := (2 + Real.logb 2 L) ^ (4 + 2 * p)) ?_ ?_).trans (le_of_eq ?_)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega)) (by positivity)
    · have := tail_poly_le hA hV (by positivity : (0 : ℝ) ≤ 4 * Real.exp (1 / 2)) 4 (by norm_num)
      refine this.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by omega)
    · ring

end MellinAveraging.Defect.Cov

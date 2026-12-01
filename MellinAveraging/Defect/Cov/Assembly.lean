import MellinAveraging.RankAverage

/-!
# From the three regimes to the covariance envelope (`GUEInputsRate.cov` form)

The paper's argument for eq. (6.10): pairs with `j = L - L' ≲ d_L ∼ u^{1/3} L^{2/3}` are bounded
by moments, pairs farther apart decorrelate like `L^{4/3}/j²`. Since `d_L/L^{2/3}` is a power of
`u`, the polynomial factor absorbs the longer correlation scale:
`min(1, L^{4/3}/j²) ≥ 1/(K(2+u))²` for `j < K (2+u) L^{2/3}`.

`cov_envelope_of_regimes`: from
* a moment bound `|c L L'| ≤ A₀ (2+u_L)^{p₀}` for all pairs,
* a far bound `|c L L'| ≤ A₁ (2+u_L)^{p₁} L^{4/3}/j²` for `L ≥ L₀`, `j ≥ θ(L)`, where
  `L^{2/3} ≤ θ(L) ≤ K (2+u_L) L^{2/3}`,
it gives `|c L L'| ≤ A (2+u_L)^p covEnvelope(L^{2/3}, L - L')` for `1 ≤ L' ≤ L`, `2(L-L') ≤ L`.
-/

open Real

noncomputable section

namespace MellinAveraging.Defect.Cov

/-- `covEnvelope (L^{2/3}) j ≥ L^{-2/3}` for `j ≤ L`. -/
lemma covEnvelope_ge_crude {L j : ℕ} (hL : 1 ≤ L) (hj : j ≤ L) :
    (L : ℝ) ^ (-((2 : ℝ) / 3)) ≤ RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) j := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hle1 : (L : ℝ) ^ (-((2 : ℝ) / 3)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  unfold RankAverage.covEnvelope
  split_ifs with h0
  · exact hle1
  · refine le_min hle1 ?_
    have hj0 : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hjL : (j : ℝ) ≤ L := by exact_mod_cast hj
    rw [le_div_iff₀ (by positivity)]
    have e : ((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (L : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have e2 : (L : ℝ) ^ (-((2 : ℝ) / 3)) * (L : ℝ) ^ (2 : ℕ) = (L : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hL0]; norm_num
    rw [e]
    calc (L : ℝ) ^ (-((2 : ℝ) / 3)) * (j : ℝ) ^ 2 ≤ (L : ℝ) ^ (-((2 : ℝ) / 3)) * (L : ℝ) ^ 2 := by
          gcongr
      _ = (L : ℝ) ^ ((4 : ℝ) / 3) := by rw [← e2]

/-- `covEnvelope (L^{2/3}) j ≥ 1/T²` for `j < T L^{2/3}`, `T ≥ 1`. -/
lemma covEnvelope_ge_near {L j : ℕ} (hL : 1 ≤ L) {T : ℝ} (hT : 1 ≤ T)
    (hj : (j : ℝ) < T * (L : ℝ) ^ ((2 : ℝ) / 3)) :
    1 / T ^ 2 ≤ RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) j := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hT0 : 0 < T := by linarith
  have hle1 : 1 / T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  unfold RankAverage.covEnvelope
  split_ifs with h0
  · exact hle1
  · refine le_min hle1 ?_
    have hj0 : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hM : 0 < (L : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : (j : ℝ) ^ 2 ≤ (T * (L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 :=
      pow_le_pow_left₀ hj0.le hj.le 2
    nlinarith

/-- In the far regime `L^{2/3} ≤ j` the envelope is `L^{4/3}/j²`. -/
lemma covEnvelope_eq_far {L j : ℕ} (hL : 1 ≤ L) (hj : (L : ℝ) ^ ((2 : ℝ) / 3) ≤ j) :
    RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) j = ((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (j : ℝ) ^ 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hM : 0 < (L : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hj0 : (0 : ℝ) < j := lt_of_lt_of_le hM hj
  unfold RankAverage.covEnvelope
  rw [if_neg (by exact_mod_cast hj0.ne' : ¬ (j = 0)), min_eq_right]
  rw [div_le_one (by positivity)]
  exact pow_le_pow_left₀ hM.le hj 2

/-- **Assembly of the three regimes.** -/
theorem cov_envelope_of_regimes (c : ℕ → ℕ → ℝ) (θ : ℕ → ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hθ : ∀ L : ℕ, 1 ≤ L → θ L ≤ K * (2 + Real.logb 2 L) * (L : ℝ) ^ ((2 : ℝ) / 3))
    (hθ' : ∀ L : ℕ, 1 ≤ L → (L : ℝ) ^ ((2 : ℝ) / 3) ≤ θ L)
    (hall : ∃ A₀ : ℝ, ∃ p₀ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L →
      |c L L'| ≤ A₀ * (2 + Real.logb 2 L) ^ p₀)
    (hfar : ∃ L₀ : ℕ, ∃ A₁ : ℝ, ∃ p₁ : ℕ, ∀ L L' : ℕ, L₀ ≤ L → 1 ≤ L' → L' ≤ L →
      2 * (L - L') ≤ L → θ L ≤ ((L - L' : ℕ) : ℝ) →
      |c L L'| ≤ A₁ * (2 + Real.logb 2 L) ^ p₁ *
        (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2)) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |c L L'| ≤ A * (2 + Real.logb 2 L) ^ p *
        RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
  obtain ⟨A₀, p₀, h0⟩ := hall
  obtain ⟨L₀, A₁, p₁, h1⟩ := hfar
  set A₀' := max A₀ 0 with hA₀'
  set A₁' := max A₁ 0 with hA₁'
  set D : ℝ := ((max L₀ 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) with hD
  have hD1 : 1 ≤ D := Real.one_le_rpow (by exact_mod_cast le_max_right L₀ 1) (by norm_num)
  refine ⟨A₀' * D * K ^ 2 + A₁', p₀ + 2 + p₁, by positivity, fun L L' h1L h2L h3L => ?_⟩
  have hL : 1 ≤ L := h1L.trans h2L
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set u := 2 + Real.logb 2 L with hu
  have hu1 : 1 ≤ u := by
    have := Real.logb_nonneg one_lt_two (show (1 : ℝ) ≤ L by exact_mod_cast hL); linarith
  have hE0 := RankAverage.covEnvelope_nonneg ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L')
  have hpow : ∀ a b : ℕ, a ≤ b → u ^ a ≤ u ^ b := fun a b h => pow_le_pow_right₀ hu1 h
  have hmom : |c L L'| ≤ A₀' * u ^ p₀ := (h0 L L' h1L h2L).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- target factor
  have hT : A₀' * D * K ^ 2 * u ^ (p₀ + 2 + p₁) ≤ (A₀' * D * K ^ 2 + A₁') * u ^ (p₀ + 2 + p₁) := by
    have : 0 ≤ A₁' * u ^ (p₀ + 2 + p₁) := by positivity
    nlinarith
  by_cases hsmall : L < L₀
  · -- finitely many ranks: crude bound
    have hcr := covEnvelope_ge_crude hL (show L - L' ≤ L by omega)
    have hLD : (L : ℝ) ^ ((2 : ℝ) / 3) ≤ D :=
      Real.rpow_le_rpow hL0.le (by exact_mod_cast (le_max_of_le_left hsmall.le)) (by norm_num)
    have hinv : (L : ℝ) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ (-((2 : ℝ) / 3)) = 1 := by
      rw [← Real.rpow_add hL0]; norm_num
    have h1E : 1 ≤ D * RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
      calc (1 : ℝ) = (L : ℝ) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ (-((2 : ℝ) / 3)) := hinv.symm
        _ ≤ D * RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') :=
            mul_le_mul hLD hcr (by positivity) (by linarith)
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    calc |c L L'| ≤ A₀' * u ^ p₀ := hmom
      _ ≤ A₀' * u ^ p₀ * (D * RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L')) * K ^ 2 := by
          have : 0 ≤ A₀' * u ^ p₀ := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h1E this]
      _ ≤ A₀' * D * K ^ 2 * u ^ (p₀ + 2 + p₁) *
            RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
          have := hpow p₀ (p₀ + 2 + p₁) (by omega)
          have : 0 ≤ A₀' * D * K ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left (hpow p₀ (p₀ + 2 + p₁) (by omega))
            (mul_nonneg this hE0)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hT hE0
  push Not at hsmall
  by_cases hfarc : θ L ≤ ((L - L' : ℕ) : ℝ)
  · -- far regime
    have hθL := hθ' L hL
    rw [covEnvelope_eq_far hL (hθL.trans hfarc)]
    have hr0 : 0 ≤ ((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2 := by positivity
    calc |c L L'| ≤ A₁ * u ^ p₁ * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) :=
          h1 L L' hsmall h1L h2L h3L hfarc
      _ ≤ A₁' * u ^ (p₀ + 2 + p₁) * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hr0
          exact mul_le_mul (le_max_left _ _) (hpow _ _ (by omega)) (by positivity)
            (le_max_right _ _)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hr0
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ A₀' * D * K ^ 2 := by positivity
          linarith
  · -- near regime
    push Not at hfarc
    have hnear : ((L - L' : ℕ) : ℝ) < (K * u) * (L : ℝ) ^ ((2 : ℝ) / 3) := by
      have := hθ L hL; rw [hu]; linarith
    have hKu : 1 ≤ K * u := by nlinarith
    have hne := covEnvelope_ge_near hL hKu hnear
    have h1E : 1 ≤ (K * u) ^ 2 * RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
      have hpos : 0 < (K * u) ^ 2 := by positivity
      calc (1 : ℝ) = (K * u) ^ 2 * (1 / (K * u) ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hne hpos.le
    have hD1' : 0 ≤ A₀' * u ^ p₀ := by positivity
    calc |c L L'| ≤ A₀' * u ^ p₀ := hmom
      _ ≤ A₀' * u ^ p₀ * ((K * u) ^ 2 *
            RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L')) := by
          nlinarith [mul_le_mul_of_nonneg_left h1E hD1']
      _ = A₀' * K ^ 2 * u ^ (p₀ + 2) *
            RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by ring
      _ ≤ A₀' * D * K ^ 2 * u ^ (p₀ + 2 + p₁) *
            RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
          have h2 := hpow (p₀ + 2) (p₀ + 2 + p₁) (by omega)
          have : A₀' * K ^ 2 * u ^ (p₀ + 2) ≤ A₀' * D * K ^ 2 * u ^ (p₀ + 2 + p₁) := by
            have hAK : 0 ≤ A₀' * K ^ 2 := by positivity
            calc A₀' * K ^ 2 * u ^ (p₀ + 2) ≤ A₀' * K ^ 2 * u ^ (p₀ + 2 + p₁) :=
                  mul_le_mul_of_nonneg_left h2 hAK
              _ ≤ A₀' * D * K ^ 2 * u ^ (p₀ + 2 + p₁) := by
                  have : 0 ≤ A₀' * K ^ 2 * u ^ (p₀ + 2 + p₁) := by positivity
                  nlinarith
          exact mul_le_mul_of_nonneg_right this hE0
      _ ≤ _ := mul_le_mul_of_nonneg_right hT hE0

end MellinAveraging.Defect.Cov

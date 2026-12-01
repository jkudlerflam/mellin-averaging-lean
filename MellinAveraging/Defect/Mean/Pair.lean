import MellinAveraging.Defect.Mean.Identity
import MellinAveraging.Defect.Mean.Connected
import MellinAveraging.Defect.Mean.CornerMeans

/-!
# §6, paper eq. (6.9): the moving-rank mixed mean, and `GUEInputsRate` for the defect pair

For the frozen GUE array (`ev L` the eigenvalues of the rank-`L` corner, `hlaw` the GUE law of
each corner, `hpair` the joint law of every pair of corners), `μ, β₁, β₂ > 0`, `k = k_μ(L)`:

* `mean_pair`: `|⟨Z_L(β₁) Z_{L-k}(β₂)⟩ - pairMoment β₁ β₂ μ (log₂ L)| ≤ A (2 + log₂ L)^p L^{-1/3}`
  for all `L ≥ 1` (paper eq. (6.9), rate `c = 1/3`);
* `gueInputsRate_defectPair`: `PlateauDefect.GUEInputsRate` for the product sequence
  `F_L = Z_L(β₁) Z_{L-k_μ(L)}(β₂)` (written with `gueThermalProduct`, as `defect_genus_from_GUE`
  takes it) with `m = pairMoment β₁ β₂ μ`, `c = 1/3`, from the covariance envelope `hcov`
  (the field `cov`, proved elsewhere) — `memLp`, `mean`, `growth` are proved here.

Literature inputs: `Literature.JohanssonNordenstamGUEMinors` (two-level determinantal structure),
`Literature.OlverUniformEdge` (uniform Hermite → Airy). The GUE corner law `hlaw` and the array
model `hpair` are as in `Final.lean`.
-/

open MeasureTheory ProbabilityTheory Real
open MellinAveraging.Literature

noncomputable section

namespace MellinAveraging.Defect.Mean

/-- From a bound for `L ≥ L₀` to a bound for all `L ≥ 1` (finitely many ranks). -/
theorem extend_rate {f : ℕ → ℝ} {c C : ℝ} {p L₀ : ℕ}
    (h : ∀ L : ℕ, L₀ ≤ L → |f L| ≤ C * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-c)) :
    ∃ A : ℝ, ∀ L : ℕ, 1 ≤ L → |f L| ≤ A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-c) := by
  set S := ∑ L ∈ Finset.range L₀, |f L| * (L : ℝ) ^ c with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun L _ => by positivity
  refine ⟨|C| + S, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hu : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast hL)
  have hp1 : 1 ≤ (2 + Real.logb 2 L) ^ p := one_le_pow₀ (by linarith)
  have hr0 : 0 < (L : ℝ) ^ (-c) := Real.rpow_pos_of_pos hL0 _
  rcases le_or_gt L₀ L with hLL | hLL
  · refine (h L hLL).trans ?_
    have : C ≤ |C| + S := by linarith [le_abs_self C]
    gcongr
  · have hmem : L ∈ Finset.range L₀ := Finset.mem_range.2 hLL
    have hsingle : |f L| * (L : ℝ) ^ c ≤ S :=
      Finset.single_le_sum (f := fun L : ℕ => |f L| * (L : ℝ) ^ c)
        (fun L _ => by positivity) hmem
    have hinv : (L : ℝ) ^ c * (L : ℝ) ^ (-c) = 1 := by
      rw [← Real.rpow_add hL0]; simp
    calc |f L| = |f L| * (L : ℝ) ^ c * (L : ℝ) ^ (-c) := by rw [mul_assoc, hinv, mul_one]
      _ ≤ S * (L : ℝ) ^ (-c) := mul_le_mul_of_nonneg_right hsingle hr0.le
      _ ≤ (|C| + S) * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-c) := by
          rw [mul_assoc]
          apply mul_le_mul _ _ hr0.le (by positivity)
          · linarith [abs_nonneg C]
          · nlinarith

/-- Eventually `k_μ(L) ≥ L^{2/3}` (`μ > 0`). -/
theorem eventually_rpow_le_kMu {μ : ℝ} (hμ : 0 < μ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → (L : ℝ) ^ ((2 : ℝ) / 3) ≤ PlateauDefect.kMu μ L := by
  set U := 2 / μ ^ 3 + 2 with hU
  refine ⟨⌈(2 : ℝ) ^ U⌉₊ + 2, fun L hL => ?_⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  set u := Real.logb 2 L with hu
  have huU : U ≤ u := by
    rw [hu, Real.le_logb_iff_rpow_le one_lt_two hL0]
    have := Nat.le_ceil ((2 : ℝ) ^ U)
    have h2 : ((⌈(2 : ℝ) ^ U⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : ⌈(2 : ℝ) ^ U⌉₊ ≤ L)
    linarith
  have hμ3 : 0 ≤ 2 / μ ^ 3 := by positivity
  have hu0 : 0 ≤ u := by linarith
  set s := (u / 2) ^ ((1 : ℝ) / 3) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by linarith) _
  have hs3 : s ^ 3 = u / 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hσ1 : 1 ≤ μ * s := by
    by_contra hcon; push Not at hcon
    have h1 : (μ * s) ^ 3 < 1 := pow_lt_one₀ (by positivity) hcon (by norm_num)
    rw [mul_pow, hs3] at h1
    have h2 : 1 / μ ^ 3 ≤ u / 2 := by
      have e : 2 / μ ^ 3 = 2 * (1 / μ ^ 3) := by ring
      have : 0 ≤ 1 / μ ^ 3 := by positivity
      rw [hU] at huU
      linarith
    have h3 : 1 ≤ μ ^ 3 * (u / 2) := by
      rw [div_le_iff₀ (by positivity)] at h2; linarith
    linarith
  have hx : (1 : ℝ) ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hk := Nat.lt_floor_add_one (2 * μ * (PlateauDefect.uRank L / 2) ^ (1 / 3 : ℝ) *
    (L : ℝ) ^ (2 / 3 : ℝ))
  rw [PlateauDefect.kMu]
  have e : 2 * μ * (PlateauDefect.uRank L / 2) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ) =
      2 * (μ * s) * (L : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [PlateauDefect.uRank]; ring
  rw [e] at hk ⊢
  nlinarith

/-- **Paper eq. (6.9): the moving-rank mixed mean at rate `L^{-1/3}`.** -/
theorem mean_pair (hJN : JohanssonNordenstamGUEMinors) (hO : OlverUniformEdge) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 < μ) :
    ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => EdgeBounds.edgeTrace L (EdgeBounds.paperTau β₁ L) (ev L ω) *
            EdgeBounds.edgeTrace (L - PlateauDefect.kMu μ L)
              (EdgeBounds.paperTau β₂ (L - PlateauDefect.kMu μ L))
              (ev (L - PlateauDefect.kMu μ L) ω)] -
          pairMoment β₁ β₂ μ (Real.logb 2 L)| ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨Cn, pn, Ln, hconn⟩ := connFin_sub_pairConn hO hβ₁ hβ₂ hμ
  obtain ⟨A₁, p₁, hm₁⟩ := mean_corner hO ev hev hlaw hβ₁
  obtain ⟨A₂, p₂, hm₂⟩ := mean_moving_corner hO ev hev hlaw hβ₂ hμ.le
  obtain ⟨M₁, hM₁0, hM₁⟩ := abs_airyMomentB_single_le hβ₁
  obtain ⟨M₂, hM₂0, hM₂⟩ := abs_airyMomentB_single_le hβ₂
  obtain ⟨L₃, hL₃⟩ := Filter.eventually_atTop.1 (PlateauDefect.eventually_two_kMu_le hμ.le)
  obtain ⟨L₄, hL₄⟩ := eventually_rpow_le_kMu hμ
  set P' := pn + p₁ + p₂ + 1 with hP'
  set K := |Cn| + |A₁| * (M₂ + |A₂|) + M₁ * |A₂| with hK
  suffices hsuff : ∀ L : ℕ, max (max Ln L₃) (max L₄ 2) ≤ L →
      |P[fun ω => EdgeBounds.edgeTrace L (EdgeBounds.paperTau β₁ L) (ev L ω) *
            EdgeBounds.edgeTrace (L - PlateauDefect.kMu μ L)
              (EdgeBounds.paperTau β₂ (L - PlateauDefect.kMu μ L))
              (ev (L - PlateauDefect.kMu μ L) ω)] -
          pairMoment β₁ β₂ μ (Real.logb 2 L)| ≤
        K * (2 + Real.logb 2 L) ^ P' * (L : ℝ) ^ (-(1 / 3 : ℝ)) by
    obtain ⟨A, hA⟩ := extend_rate hsuff
    exact ⟨A, P', hA⟩
  intro L hL
  have hLn : Ln ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL3 : L₃ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL4 : L₄ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hconnL := hconn L hLn
  have hm₁L := hm₁ L (by omega)
  have hm₂L := hm₂ L (by omega)
  set k := PlateauDefect.kMu μ L with hk
  set r := L - k with hr
  have hk2 : 2 * k ≤ L := hL₃ L hL3
  have hkL : k ≤ L := by omega
  have hLr : L - r = k := by omega
  have hk23 := hL₄ L hL4
  -- the identity
  have hid := integral_mul_edgeTrace_eq hJN ev hev hpair hβ₁ hβ₂ (r := r) (L := L) (by omega)
    (Nat.sub_le _ _) (by omega) (by rw [hLr]; exact hk23)
  -- scales
  set u := Real.logb 2 L with hu
  have hu1 : 1 ≤ u := by
    rw [hu, Real.le_logb_iff_rpow_le one_lt_two hL0]
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
    simpa using this
  set w := 2 + u with hw
  have hw1 : 1 ≤ w := by linarith
  set h := (L : ℝ) ^ (-(1 / 3 : ℝ)) with hh
  have hh0 : 0 ≤ h := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hL23 : (L : ℝ) ^ (-(2 : ℝ) / 3) ≤ h :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  -- the pieces
  set EZ₁ := P[fun ω => EdgeBounds.edgeTrace L (EdgeBounds.paperTau β₁ L) (ev L ω)] with hEZ₁
  set EZ₂ := P[fun ω => EdgeBounds.edgeTrace r (EdgeBounds.paperTau β₂ r) (ev r ω)] with hEZ₂
  set m₁ := AiryExpansion.airyMomentB ![β₁] u with hm₁def
  set m₂ := AiryExpansion.airyMomentB ![β₂] u with hm₂def
  have e₁ : |EZ₁ - m₁| ≤ |A₁| * w ^ p₁ * h := by
    refine hm₁L.trans ?_
    calc A₁ * w ^ p₁ * (L : ℝ) ^ (-(2 : ℝ) / 3) ≤ |A₁| * w ^ p₁ * (L : ℝ) ^ (-(2 : ℝ) / 3) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |A₁| * w ^ p₁ * h := mul_le_mul_of_nonneg_left hL23 (by positivity)
  have e₂ : |EZ₂ - m₂| ≤ |A₂| * w ^ p₂ * h := by
    refine hm₂L.trans ?_
    apply mul_le_mul_of_nonneg_right _ hh0
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hm₁b : |m₁| ≤ M₁ * w := (hM₁ u hu1).trans
    (mul_le_mul_of_nonneg_left (by linarith) hM₁0)
  have hwp : ∀ a : ℕ, a ≤ P' → w ^ a ≤ w ^ P' := fun a ha => pow_le_pow_right₀ hw1 ha
  -- combining
  have hF : P[fun ω => EdgeBounds.edgeTrace L (EdgeBounds.paperTau β₁ L) (ev L ω) *
      EdgeBounds.edgeTrace r (EdgeBounds.paperTau β₂ r) (ev r ω)] -
      pairMoment β₁ β₂ μ u = (EZ₁ * EZ₂ - m₁ * m₂) + (connFin β₁ β₂ r L - pairConn β₁ β₂ μ u) := by
    rw [hid, pairMoment]; ring
  rw [hF]
  have hQ : p₁ + p₂ + 1 ≤ P' := by omega
  have hprod : |EZ₁ * EZ₂ - m₁ * m₂| ≤ (|A₁| * (M₂ + |A₂|) + M₁ * |A₂|) * w ^ P' * h := by
    have hEZ₂b : |EZ₂| ≤ (M₂ + |A₂|) * w ^ (p₂ + 1) := by
      have h1 : |EZ₂| ≤ |m₂| + |EZ₂ - m₂| := by
        have := abs_add_le m₂ (EZ₂ - m₂); simp only [add_sub_cancel] at this; linarith
      have hm₂b : |m₂| ≤ M₂ * w ^ (p₂ + 1) := (hM₂ u hu1).trans (by
        apply mul_le_mul_of_nonneg_left _ hM₂0
        have : u ≤ w := by linarith
        exact this.trans ((pow_one w).symm.le.trans (pow_le_pow_right₀ hw1 (by omega))))
      have h2 : |A₂| * w ^ p₂ * h ≤ |A₂| * w ^ (p₂ + 1) := by
        calc |A₂| * w ^ p₂ * h ≤ |A₂| * w ^ p₂ * 1 := by gcongr
          _ ≤ |A₂| * w ^ (p₂ + 1) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by omega)) (abs_nonneg _)
      linarith
    have e : EZ₁ * EZ₂ - m₁ * m₂ = (EZ₁ - m₁) * EZ₂ + m₁ * (EZ₂ - m₂) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |EZ₁ - m₁| * |EZ₂| ≤ (|A₁| * w ^ p₁ * h) * ((M₂ + |A₂|) * w ^ (p₂ + 1)) :=
      mul_le_mul e₁ hEZ₂b (abs_nonneg _) (by positivity)
    have t2 : |m₁| * |EZ₂ - m₂| ≤ (M₁ * w) * (|A₂| * w ^ p₂ * h) :=
      mul_le_mul hm₁b e₂ (abs_nonneg _) (by positivity)
    have hp1 : w ^ p₁ * w ^ (p₂ + 1) ≤ w ^ P' := by
      rw [← pow_add]; exact hwp _ (by omega)
    have hp2 : w * w ^ p₂ ≤ w ^ P' := by
      rw [← pow_succ']; exact hwp _ (by omega)
    have t1' : (|A₁| * w ^ p₁ * h) * ((M₂ + |A₂|) * w ^ (p₂ + 1)) ≤
        |A₁| * (M₂ + |A₂|) * w ^ P' * h := by
      calc (|A₁| * w ^ p₁ * h) * ((M₂ + |A₂|) * w ^ (p₂ + 1))
          = |A₁| * (M₂ + |A₂|) * (w ^ p₁ * w ^ (p₂ + 1)) * h := by ring
        _ ≤ |A₁| * (M₂ + |A₂|) * w ^ P' * h := by gcongr
    have t2' : (M₁ * w) * (|A₂| * w ^ p₂ * h) ≤ M₁ * |A₂| * w ^ P' * h := by
      calc (M₁ * w) * (|A₂| * w ^ p₂ * h) = M₁ * |A₂| * (w * w ^ p₂) * h := by ring
        _ ≤ M₁ * |A₂| * w ^ P' * h := by gcongr
    nlinarith
  have hconn' : |connFin β₁ β₂ r L - pairConn β₁ β₂ μ u| ≤ |Cn| * w ^ P' * h := by
    refine hconnL.trans ?_
    apply mul_le_mul_of_nonneg_right _ hh0
    exact mul_le_mul (le_abs_self _) (hwp _ (by omega)) (by positivity) (abs_nonneg _)
  calc |EZ₁ * EZ₂ - m₁ * m₂ + (connFin β₁ β₂ r L - pairConn β₁ β₂ μ u)|
      ≤ |EZ₁ * EZ₂ - m₁ * m₂| + |connFin β₁ β₂ r L - pairConn β₁ β₂ μ u| := abs_add_le _ _
    _ ≤ (|A₁| * (M₂ + |A₂|) + M₁ * |A₂|) * w ^ P' * h + |Cn| * w ^ P' * h :=
        add_le_add hprod hconn'
    _ = K * w ^ P' * h := by rw [hK]; ring

/-- `Z_n(β)` in the `gueThermalProduct` form. -/
theorem gueThermalProduct_single {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (β : ℝ) (ω : Ω)
    (n : ℕ) : gueThermalProduct ev ![β] ω n =
      EdgeBounds.edgeTrace n (EdgeBounds.paperTau β n) (ev n ω) := by
  rw [gueThermalProduct_eq, Fin.prod_univ_one]; rfl

/-- **`GUEInputsRate` for the defect pair `F_L = Z_L(β₁) Z_{L-k_μ(L)}(β₂)`** (`c = 1/3`,
`m = pairMoment β₁ β₂ μ`), given the covariance envelope `hcov` (the field `cov`). The fields
`memLp`, `mean` (paper eq. (6.9)) and `growth` are proved. -/
theorem gueInputsRate_defectPair (hJN : JohanssonNordenstamGUEMinors) (hO : OlverUniformEdge)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 < μ)
    (hcov : ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev ![β₁] ω L *
            gueThermalProduct ev ![β₂] ω (L - PlateauDefect.kMu μ L),
          fun ω => gueThermalProduct ev ![β₁] ω L' *
            gueThermalProduct ev ![β₂] ω (L' - PlateauDefect.kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L')) :
    PlateauDefect.GUEInputsRate P
      (fun ω L => gueThermalProduct ev ![β₁] ω L *
        gueThermalProduct ev ![β₂] ω (L - PlateauDefect.kMu μ L))
      (pairMoment β₁ β₂ μ) (1 / 3) where
  memLp L := by
    simp only [gueThermalProduct_single]
    set r := L - PlateauDefect.kMu μ L
    have hm : Measurable fun ω => EdgeBounds.edgeTrace L (EdgeBounds.paperTau β₁ L) (ev L ω) *
        EdgeBounds.edgeTrace r (EdgeBounds.paperTau β₂ r) (ev r ω) :=
      ((EdgeBounds.measurable_edgeTrace L _).comp (hev L)).mul
        ((EdgeBounds.measurable_edgeTrace r _).comp (hev r))
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    have h1 := integrable_comp_ev ev hev hlaw L (EdgeBounds.paperTau β₁ L) 4
    have h2 := integrable_comp_ev ev hev hlaw r (EdgeBounds.paperTau β₂ r) 4
    refine (h1.add h2).mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    set a := EdgeBounds.edgeTrace L (EdgeBounds.paperTau β₁ L) (ev L ω)
    set b := EdgeBounds.edgeTrace r (EdgeBounds.paperTau β₂ r) (ev r ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg a, sq_nonneg b]
  cov := hcov
  mean := by
    obtain ⟨A, p, hA⟩ := mean_pair hJN hO ev hev hlaw hpair hβ₁ hβ₂ hμ
    refine ⟨A, p, fun L hL => ?_⟩
    simp only [gueThermalProduct_single]
    exact hA L hL
  growth := by
    obtain ⟨p₁, h₁⟩ := gueThermalProduct_growth ev hev hlaw ![β₁] (fun a => by
      fin_cases a; simpa using hβ₁)
    obtain ⟨p₂, h₂⟩ := PlateauDefect.growth_shifted μ
      (gueThermalProduct_growth ev hev hlaw ![β₂] (fun a => by fin_cases a; simpa using hβ₂))
    refine ⟨p₁ + p₂, ?_⟩
    filter_upwards [h₁, h₂] with ω hω₁ hω₂
    obtain ⟨K₁, hK₁⟩ := hω₁
    obtain ⟨K₂, hK₂⟩ := hω₂
    refine ⟨|K₁| * |K₂|, fun L hL => ?_⟩
    have hu : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast hL)
    have hX : 0 ≤ (1 + Real.logb 2 L) := by linarith
    have a1 : |gueThermalProduct ev ![β₁] ω L| ≤ |K₁| * (1 + Real.logb 2 L) ^ p₁ :=
      (hK₁ L hL).trans (by gcongr; exact le_abs_self _)
    have a2 : |gueThermalProduct ev ![β₂] ω (L - PlateauDefect.kMu μ L)| ≤
        |K₂| * (1 + Real.logb 2 L) ^ p₂ :=
      (hK₂ L hL).trans (by gcongr; exact le_abs_self _)
    rw [abs_mul]
    calc _ ≤ (|K₁| * (1 + Real.logb 2 L) ^ p₁) * (|K₂| * (1 + Real.logb 2 L) ^ p₂) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ = |K₁| * |K₂| * (1 + Real.logb 2 L) ^ (p₁ + p₂) := by rw [pow_add]; ring

end MellinAveraging.Defect.Mean

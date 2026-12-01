import Mathlib

/-!
# Rank averaging over nested corners (§3.1–3.3, Appendix A.3)

Elementary and probabilistic steps behind the self-averaging of the rank average of a single
frozen Gaussian array, the connected two-boundary coefficients, and the double trumpet / ramp.
Equation labels are those of the paper.

The two genuinely random-matrix inputs of §3 are not proved here; they enter as explicit
hypotheses:
* eq:cov (= eq:cov2, decay of corner covariances from the GUE-minor kernel): hypothesis `hcov`
  of `variance_rankAverage_le` and `prob_rankAverage_dev_le`;
* EFBL (one-corner mean from the Hermite-to-Airy limit): hypothesis `hmean` of
  `prob_rankAverage_dev_le`.
In `coeff_zero_connected_two` the absence of a `u⁰` term in the one-boundary Airy expansion
(only odd powers `u^{1-2g}`) is the hypothesis `h₀`.

## Main statements

* eq:cl-du: `uRank_sub_eq` (`Δu = -log₂(1 - k/L)`), `uRank_sub_linear_bounds`,
  `abs_uRank_sub_sub_le` (`|Δu - k/(L log 2)| ≤ 3k²/L²` for `k ≤ L/2`); cell width
  `uRank_succ_sub_le` (`u_{L+1} - u_L ≤ 1/(L log 2)`).
* eq:cl-covsum: `sum_Icc_min_one_sq_div_le` (`∑_{k=1}^N min(1, M²/k²) ≤ 2M`),
  `sum_covEnvelope_le` (`∑_{k=0}^N ≤ 2M + 1`), `sum_covEnvelope_rank_le` (the paper's form with
  `M = L^{2/3}`), `sum_covEnvelope_natAbs_le` (two-sided row sums `≤ 4M + 1`).
* eq:Neff, eq:var, eq:window: `rpow_two_thirds_div_eq_exp`, `rpow_one_third_mul_eq_exp`,
  `eta_window_admissible` (`η = 1/10 < (log 2)/6 < (log 2)/3`).
* eq:cl-ncorners: `abs_uRank_sub_le_iff`, `rankWindow_length_bounds`.
* eq:cL (App. A.3): `cellWeight`, `cellWeight_nonneg`, `cellWeight_rank_le` (`c_L ≲ 1/(Lw)`),
  `cellWeight_eq_zero_of_far`, `abs_sub_le_of_cellWeight_ne_zero` (support within `w` plus one
  cell). For the rank weights `rankWeight` (cells `[u_L, u_{L+1}]`, `L ≥ 1`):
  `sum_rankWeight_eq_one` (`∑_L c_L(u) = ∫ φ = 1`), `rankWeight_le`, `rankWeight_bound_eq`,
  `abs_uRank_sub_le_of_rankWeight_ne_zero`; the downstream bounds with all weight conditions
  discharged: `variance_rankAverage_le_of_profile`, `prob_rankAverage_dev_le_of_profile`.
* eq:cl-varsum: `abs_quadForm_le`, `variance_weighted_sum`, `variance_weighted_sum_le`;
  with eq:cov as hypothesis, `variance_rankAverage_le` (`Var ≤ κ A (4M + 1)`) and
  `varianceBound_le_exp` (eq:var, `≤ 5 K₀ A e^{-((log 2)/3 - η) u}`).
* Chebyshev / eq:selfavg: `prob_abs_sub_ge_le`, `prob_typical_le`.
* eq:selfavg at every large `u` at once (App. A.3, mesh + Borel–Cantelli): `meshCount`,
  `meshPoint`, `meshBad`, `measure_meshBad_le`, `tsum_measure_meshBad_ne_top`,
  `exists_meshPoint`, `eventually_abs_le_of_mesh`, `ae_eventually_abs_sub_le`,
  `ae_eventually_selfavg`; exponent conditions `exists_meshExponent_iff`,
  `eta_lt_of_meshCondition` (this is where `η < (log 2)/6` enters), `meshCondition_eta_tenth`.
* Growth of the window average in its centre (derives the growth hypothesis `hXLip`):
  `smoothKernel`, `smoothAvg` (eq:Fbar; `smoothAvg_eq_Fbar`), `abs_smoothKernel_sub_le`,
  `abs_smoothAvg_le`, `abs_smoothAvg_sub_le`, `abs_smoothAvg_sub_le_exp` (any `β > η`);
  eq:FB: `rankExtension`, `rankExtension_eq`, `measurable_rankExtension`,
  `intervalIntegrable_of_growth`; every-`u` statements `ae_eventually_selfavg_of_growth`,
  `ae_eventually_selfavg_rankExtension`.
* eq:cl-meansplit: `abs_weighted_mean_sub_le`, `integral_weighted_sum`; combined with the
  variance bound in `prob_rankAverage_dev_le` (eq:selfavg at a fixed centre `u`).
* eq:cumulant, eq:Cgn (`n = 2`): `coeff_mul_eq_sum`, `coeff_mul_eq_sum_Icc`,
  `coeff_connected_two`, `coeff_zero_connected_two` (the `Z_{0,2}` formula), `evalExpansion`,
  `evalExpansion_connected`.
* eq:windowcov: `weighted_sum_mul_sub_eq`.
* eq:cl-dtgluing, eq:doubletrumpet: `trumpet`, `integral_doubleTrumpet`.
* eq:ramp: `cylinder`, `cylinder_ofReal`, `sff_temps_mul`, `sff_temps_add`, `cylinder_sff`,
  `abs_ramp_sub_linear_le`, `tendsto_ramp_div_linear`; directly from gluing at complex
  temperature: `trumpetC`, `integral_doubleTrumpet_sff`, `integral_doubleTrumpet_sff_eq_cylinder`.

## Conventions

Expansions in `1/u` are elements `p` of `AddMonoidAlgebra ℝ ℤ` (Laurent polynomials in
`e^{-S_0} = 1/u`), with `p.coeff k` the coefficient `f_{B,k}` of `u^{-k}`. Covariance envelopes
use `covEnvelope M k = min(1, M²/k²)` for `k ≥ 1` and `1` at `k = 0`.
-/

open Real Finset

namespace MellinAveraging.RankAverage

/-! ## Rank shifts in the logarithmic coordinate (eq:cl-du) -/

/-- The logarithmic rank coordinate `u_L = log₂ L` (eq:uhbar). -/
noncomputable def uRank (L : ℝ) : ℝ := Real.logb 2 L

/-- eq:cl-du, exact form: `u_L - u_{L-k} = -log₂(1 - k/L)` for `0 < L`, `k < L`. -/
theorem uRank_sub_eq {L k : ℝ} (hL : 0 < L) (hk : k < L) :
    uRank L - uRank (L - k) = -Real.logb 2 (1 - k / L) := by
  have h1 : 1 - k / L = (L - k) / L := by field_simp
  rw [h1, Real.logb_div (by linarith) hL.ne', uRank, uRank]
  ring

/-- Elementary two-sided bound `x ≤ -log(1-x) ≤ x + 2x²` for `x ≤ 1/2`. -/
lemma neg_log_one_sub_bounds {x : ℝ} (hx : x ≤ 1 / 2) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : 0 < 1 - x := by linarith
  constructor
  · have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' hpos]
      nlinarith
    linarith

/-- eq:cl-du, linearization: for `0 ≤ k ≤ L/2`,
`0 ≤ Δu - k/(L log 2) ≤ (2/log 2) (k/L)²`, where `Δu = u_L - u_{L-k}`. -/
theorem uRank_sub_linear_bounds {L k : ℝ} (hL : 0 < L) (hk0 : 0 ≤ k) (hk : k ≤ L / 2) :
    0 ≤ uRank L - uRank (L - k) - k / (L * Real.log 2) ∧
      uRank L - uRank (L - k) - k / (L * Real.log 2) ≤ 2 / Real.log 2 * (k / L) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx0 : 0 ≤ k / L := div_nonneg hk0 hL.le
  have hx : k / L ≤ 1 / 2 := by rw [div_le_iff₀ hL]; linarith
  obtain ⟨h1, h2⟩ := neg_log_one_sub_bounds hx
  have hkL : k < L := by linarith
  have key : uRank L - uRank (L - k) - k / (L * Real.log 2)
      = (-Real.log (1 - k / L) - k / L) / Real.log 2 := by
    rw [uRank_sub_eq hL hkL, Real.logb]
    field_simp
  rw [key]
  constructor
  · exact div_nonneg (by linarith) hlog2.le
  · calc (-Real.log (1 - k / L) - k / L) / Real.log 2 ≤ (2 * (k / L) ^ 2) / Real.log 2 := by
          gcongr; linarith
      _ = 2 / Real.log 2 * (k / L) ^ 2 := by ring

/-- eq:cl-du with an explicit numerical constant:
`|Δu - k/(L log 2)| ≤ 3 k²/L²` for `0 ≤ k ≤ L/2`. -/
theorem abs_uRank_sub_sub_le {L k : ℝ} (hL : 0 < L) (hk0 : 0 ≤ k) (hk : k ≤ L / 2) :
    |uRank L - uRank (L - k) - k / (L * Real.log 2)| ≤ 3 * k ^ 2 / L ^ 2 := by
  obtain ⟨h1, h2⟩ := uRank_sub_linear_bounds hL hk0 hk
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hc : 2 / Real.log 2 ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  rw [abs_of_nonneg h1]
  calc _ ≤ 2 / Real.log 2 * (k / L) ^ 2 := h2
    _ ≤ 3 * (k / L) ^ 2 := by gcongr
    _ = 3 * k ^ 2 / L ^ 2 := by rw [div_pow]; ring

/-- Width of one rank cell (used below eq:cl-meansplit):
`0 ≤ u_{L+1} - u_L ≤ 1/(L log 2)`. -/
theorem uRank_succ_sub_le {L : ℝ} (hL : 0 < L) :
    0 ≤ uRank (L + 1) - uRank L ∧ uRank (L + 1) - uRank L ≤ 1 / (L * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e : uRank (L + 1) - uRank L = Real.log (1 + 1 / L) / Real.log 2 := by
    rw [uRank, uRank, Real.logb, Real.logb, ← sub_div, ← Real.log_div (by linarith) hL.ne']
    congr 2
    field_simp
  rw [e]
  have hpos : 0 < 1 + 1 / L := by positivity
  constructor
  · have : 0 ≤ 1 / L := by positivity
    exact div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  · have := Real.log_le_sub_one_of_pos hpos
    calc Real.log (1 + 1 / L) / Real.log 2 ≤ (1 / L) / Real.log 2 := by gcongr; linarith
      _ = 1 / (L * Real.log 2) := by rw [div_div]

/-! ## Splitting the covariance sum (eq:cl-covsum) -/

/-- Telescoping tail bound `∑_{k=m}^{m+n-1} 1/k² ≤ 2/(2m-1) - 2/(2(m+n)-1)`. -/
lemma sum_Ico_one_div_sq_le (m n : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico m (m + n), (1 : ℝ) / (k : ℝ) ^ 2
      ≤ 2 / (2 * (m : ℝ) - 1) - 2 / (2 * ((m + n : ℕ) : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have hmn : (1 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + n)
    have step : (1 : ℝ) / ((m + n : ℕ) : ℝ) ^ 2 ≤
        2 / (2 * ((m + n : ℕ) : ℝ) - 1) - 2 / (2 * ((m + n + 1 : ℕ) : ℝ) - 1) := by
      push_cast
      set y : ℝ := ((m : ℝ) + n) with hy
      have hy1 : 1 ≤ y := by simpa [hy] using hmn
      rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity)
        (by nlinarith)]
      nlinarith
    linarith

/-- Tail bound `∑_{k=m}^{N} 1/k² ≤ 2/(2m-1)` for `m ≥ 1`. -/
lemma sum_Icc_one_div_sq_le (m N : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc m N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (2 * (m : ℝ) - 1) := by
  have hsub : Finset.Icc m N ⊆ Finset.Ico m (m + N) := by
    intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega
  calc _ ≤ ∑ k ∈ Finset.Ico m (m + N), (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / (2 * (m : ℝ) - 1) - 2 / (2 * ((m + N : ℕ) : ℝ) - 1) := sum_Ico_one_div_sq_le m N hm
    _ ≤ 2 / (2 * (m : ℝ) - 1) := by
        have : (1 : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + N)
        have : 0 ≤ 2 / (2 * ((m + N : ℕ) : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
        linarith

/-- eq:cl-covsum, general form, `k ≥ 1` part: for every `M ≥ 0` and every cutoff `N`,
`∑_{k=1}^{N} min(1, M²/k²) ≤ 2M`. The split is at `k = ⌊M⌋`. -/
theorem sum_Icc_min_one_sq_div_le {M : ℝ} (hM : 0 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, min 1 (M ^ 2 / (k : ℝ) ^ 2) ≤ 2 * M := by
  set n := ⌊M⌋₊ with hn
  have hnM : (n : ℝ) ≤ M := Nat.floor_le hM
  have hMn : M < n + 1 := Nat.lt_floor_add_one M
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun k => k ≤ n)]
  have h1 : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k ≤ n), min 1 (M ^ 2 / (k : ℝ) ^ 2)
      ≤ n := by
    calc _ ≤ ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k ≤ n), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => min_le_left _ _
      _ = (((Finset.Icc 1 N).filter (fun k => k ≤ n)).card : ℝ) := by simp
      _ ≤ n := by
          have hsub : (Finset.Icc 1 N).filter (fun k => k ≤ n) ⊆ Finset.Icc 1 n := by
            intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
          have := Finset.card_le_card hsub
          simp only [Nat.card_Icc, add_tsub_cancel_right] at this
          exact_mod_cast this
  have h2 : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ k ≤ n), min 1 (M ^ 2 / (k : ℝ) ^ 2)
      ≤ M ^ 2 * (2 / (2 * ((n + 1 : ℕ) : ℝ) - 1)) := by
    calc _ ≤ ∑ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ k ≤ n), M ^ 2 * (1 / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k _ => by rw [mul_one_div]; exact min_le_right _ _
      _ ≤ ∑ k ∈ Finset.Icc (n + 1) N, M ^ 2 * (1 / (k : ℝ) ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
          · intros; positivity
      _ = M ^ 2 * ∑ k ∈ Finset.Icc (n + 1) N, (1 / (k : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ _ := by gcongr; exact sum_Icc_one_div_sq_le _ _ (by omega)
  have h3 : M ^ 2 * (2 / (2 * ((n + 1 : ℕ) : ℝ) - 1)) ≤ 2 * M - n := by
    push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hnM) (sub_nonneg.2 hMn.le)]
  linarith

/-- The covariance envelope `min(1, M²/k²)` of eq:cov, with `M = L^{2/3}`, and with the `k = 0`
term set to `1` (the paper's convention; Lean's `x / 0 = 0` would otherwise give `0`). -/
noncomputable def covEnvelope (M : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else min 1 (M ^ 2 / (k : ℝ) ^ 2)

lemma covEnvelope_nonneg (M : ℝ) (k : ℕ) : 0 ≤ covEnvelope M k := by
  unfold covEnvelope; split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (by positivity)

/-- eq:cl-covsum, general form: `∑_{k=0}^{N} min(1, M²/k²) ≤ 2M + 1` for every `M ≥ 0`
(the `k = 0` term contributes `1`). -/
theorem sum_covEnvelope_le {M : ℝ} (hM : 0 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), covEnvelope M k ≤ 2 * M + 1 := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have h := sum_Icc_min_one_sq_div_le hM N
  have e : ∑ k ∈ Finset.Ico (0 + 1) (N + 1), covEnvelope M k
      = ∑ k ∈ Finset.Icc 1 N, min 1 (M ^ 2 / (k : ℝ) ^ 2) := by
    apply Finset.sum_congr (by ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simp [covEnvelope, show k ≠ 0 by omega]
  rw [e, show covEnvelope M 0 = 1 by simp [covEnvelope]]
  linarith

/-- eq:cl-covsum as written in the paper: with `M = L^{2/3}`,
`∑_{k=0}^{⌊L/2⌋} min(1, L^{4/3}/k²) ≤ 2 L^{2/3} + 1`. -/
theorem sum_covEnvelope_rank_le {L : ℝ} (hL : 0 ≤ L) :
    ∑ k ∈ Finset.range (⌊L / 2⌋₊ + 1),
        (if k = 0 then 1 else min 1 (L ^ ((4 : ℝ) / 3) / (k : ℝ) ^ 2))
      ≤ 2 * L ^ ((2 : ℝ) / 3) + 1 := by
  have e : ∀ k : ℕ, (if k = 0 then 1 else min 1 (L ^ ((4 : ℝ) / 3) / (k : ℝ) ^ 2))
      = covEnvelope (L ^ ((2 : ℝ) / 3)) k := by
    intro k
    rw [covEnvelope, ← Real.rpow_natCast (L ^ ((2 : ℝ) / 3)) 2, ← Real.rpow_mul hL]
    norm_num
  simp_rw [e]
  exact sum_covEnvelope_le (by positivity) _

/-! ## Exponents (eq:Neff, eq:var) -/

/-- eq:var, exact arithmetic: with `L = 2^u` and `w = e^{-η u}`,
`L^{2/3}/(L w) = e^{-((log 2)/3 - η) u}`. -/
theorem rpow_two_thirds_div_eq_exp (u η : ℝ) :
    ((2 : ℝ) ^ u) ^ ((2 : ℝ) / 3) / ((2 : ℝ) ^ u * Real.exp (-η * u))
      = Real.exp (-(Real.log 2 / 3 - η) * u) := by
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

/-- eq:Neff, exact arithmetic: with `L = 2^u`, `L^{1/3} w = e^{((log 2)/3 - η) u}`. -/
theorem rpow_one_third_mul_eq_exp (u η : ℝ) :
    ((2 : ℝ) ^ u) ^ ((1 : ℝ) / 3) * Real.exp (-η * u) = Real.exp ((Real.log 2 / 3 - η) * u) := by
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

/-- The window exponent of eq:window is admissible: `η = 1/10 < (log 2)/6 < (log 2)/3`
(the second is what eq:var needs; the first is the stronger condition of App. A.3). -/
theorem eta_window_admissible :
    (1 : ℝ) / 10 < Real.log 2 / 6 ∧ Real.log 2 / 6 < Real.log 2 / 3 := by
  have := Real.log_two_gt_d9
  constructor
  · norm_num at this ⊢; linarith
  · have : 0 < Real.log 2 := by linarith
    linarith

/-! ## The rank window (eq:cl-ncorners) and its weights (eq:cL) -/

/-- The rank window of eq:cl-ncorners: for `L > 0`, `|u_L - u| ≤ w ↔ 2^{u-w} ≤ L ≤ 2^{u+w}`. -/
theorem abs_uRank_sub_le_iff {L u w : ℝ} (hL : 0 < L) :
    |uRank L - u| ≤ w ↔ (2 : ℝ) ^ (u - w) ≤ L ∧ L ≤ (2 : ℝ) ^ (u + w) := by
  rw [abs_sub_le_iff, uRank, ← Real.le_logb_iff_rpow_le one_lt_two hL,
    ← Real.logb_le_iff_le_rpow one_lt_two hL]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- eq:cl-ncorners, size of the window: for `w ≥ 0`, the rank interval `[2^{u-w}, 2^{u+w}]` has
length between `2 log 2 · 2^u w` and `2 log 2 · 2^u w · 2^w`, i.e. `≃ 2 log 2 · L w`. -/
theorem rankWindow_length_bounds {u w : ℝ} (hw : 0 ≤ w) :
    2 * Real.log 2 * w * (2 : ℝ) ^ u ≤ (2 : ℝ) ^ (u + w) - (2 : ℝ) ^ (u - w) ∧
      (2 : ℝ) ^ (u + w) - (2 : ℝ) ^ (u - w) ≤ 2 * Real.log 2 * w * (2 : ℝ) ^ u * (2 : ℝ) ^ w := by
  set x : ℝ := Real.log 2 * w with hx
  have hx0 : 0 ≤ x := mul_nonneg (Real.log_nonneg one_le_two) hw
  have h2w : (2 : ℝ) ^ w = Real.exp x := by rw [Real.rpow_def_of_pos two_pos]
  have hdiff : (2 : ℝ) ^ (u + w) - (2 : ℝ) ^ (u - w)
      = (2 : ℝ) ^ u * (Real.exp x - Real.exp (-x)) := by
    rw [Real.rpow_add two_pos, Real.rpow_sub two_pos, h2w, Real.exp_neg]
    field_simp
  have hu : 0 < (2 : ℝ) ^ u := by positivity
  rw [hdiff, h2w]
  constructor
  · have hs := Real.self_le_sinh_iff.2 hx0
    rw [Real.sinh_eq] at hs
    have : 2 * Real.log 2 * w = 2 * x := by rw [hx]; ring
    rw [this]
    nlinarith
  · -- `e^x - e^{-x} = e^{-x}(e^{2x} - 1) ≤ e^{-x} · 2x e^{2x} = 2x e^x`
    have h1 : 1 - 2 * x ≤ Real.exp (-(2 * x)) := by
      have := Real.add_one_le_exp (-(2 * x)); linarith
    have h2 : Real.exp (2 * x) - 1 ≤ 2 * x * Real.exp (2 * x) := by
      have hpos := Real.exp_pos (2 * x)
      have hmul : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have h3 : Real.exp x - Real.exp (-x) = Real.exp (-x) * (Real.exp (2 * x) - 1) := by
      rw [mul_sub, ← Real.exp_add, mul_one]; ring_nf
    have h4 : Real.exp (-x) * (2 * x * Real.exp (2 * x)) = 2 * x * Real.exp x := by
      rw [show Real.exp (-x) * (2 * x * Real.exp (2 * x))
          = 2 * x * (Real.exp (-x) * Real.exp (2 * x)) by ring, ← Real.exp_add]
      ring_nf
    have h5 : Real.exp x - Real.exp (-x) ≤ 2 * x * Real.exp x := by
      rw [h3, ← h4]
      exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have : 2 * Real.log 2 * w * (2 : ℝ) ^ u * Real.exp x = (2 : ℝ) ^ u * (2 * x * Real.exp x) := by
      rw [hx]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h5 hu.le

/-- The weight of eq:cL attached to a rank cell `[a, b] = [u_L, u_{L+1}]`:
`c = ∫_a^b φ((v - u)/w) dv / w`. -/
noncomputable def cellWeight (φ : ℝ → ℝ) (u w a b : ℝ) : ℝ :=
  ∫ v in a..b, φ ((v - u) / w) / w

/-- eq:cL: the weights are nonnegative. -/
theorem cellWeight_nonneg {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) {u w a b : ℝ} (hw : 0 < w)
    (hab : a ≤ b) : 0 ≤ cellWeight φ u w a b :=
  intervalIntegral.integral_nonneg hab fun _ _ => div_nonneg (hφ _) hw.le

/-- eq:cL: a weight is at most `sup φ · (cell width)/w`. -/
theorem cellWeight_le {φ : ℝ → ℝ} {Φ : ℝ} (hφ : ∀ x, |φ x| ≤ Φ) {u w a b : ℝ} (hw : 0 < w) :
    |cellWeight φ u w a b| ≤ Φ / w * |b - a| := by
  rw [← Real.norm_eq_abs, cellWeight]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hw]
  exact div_le_div_of_nonneg_right (hφ _) hw.le

/-- eq:cL, "each with weight `c_L ≲ 1/(L w)`": for the cell `[u_L, u_{L+1}]` of rank `L > 0`,
`c_L ≤ (sup|φ| / log 2) / (L w)`. -/
theorem cellWeight_rank_le {φ : ℝ → ℝ} {Φ : ℝ} (hφ : ∀ x, |φ x| ≤ Φ) {u w L : ℝ}
    (hw : 0 < w) (hL : 0 < L) :
    cellWeight φ u w (uRank L) (uRank (L + 1)) ≤ Φ / Real.log 2 / (L * w) := by
  obtain ⟨h0, h1⟩ := uRank_succ_sub_le hL
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ 0)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc cellWeight φ u w (uRank L) (uRank (L + 1))
      ≤ |cellWeight φ u w (uRank L) (uRank (L + 1))| := le_abs_self _
    _ ≤ Φ / w * |uRank (L + 1) - uRank L| := cellWeight_le hφ hw
    _ ≤ Φ / w * (1 / (L * Real.log 2)) := by
        rw [abs_of_nonneg h0]; gcongr
    _ = Φ / Real.log 2 / (L * w) := by field_simp

/-- eq:cL: a cell lying entirely outside the window `[u - w, u + w]` gets zero weight
(for a profile `φ` vanishing outside `[-1, 1]`). -/
theorem cellWeight_eq_zero_of_far {φ : ℝ → ℝ} (hφ : ∀ x, 1 < |x| → φ x = 0) {u w a b : ℝ}
    (hw : 0 < w) (hab : a ≤ b) (hfar : b < u - w ∨ u + w < a) : cellWeight φ u w a b = 0 := by
  unfold cellWeight
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro v hv
  rw [Set.uIcc_of_le hab] at hv
  simp only
  rw [hφ, zero_div]
  rcases hfar with h | h
  · have : (v - u) / w < -1 := by rw [div_lt_iff₀ hw]; linarith [hv.2]
    rw [abs_of_neg (by linarith)]; linarith
  · have : 1 < (v - u) / w := by rw [lt_div_iff₀ hw]; linarith [hv.1]
    rw [abs_of_pos (by linarith)]; exact this

/-- eq:cL and the support condition used in eq:cl-meansplit: a cell `[u_L, u_{L+1}]` with
nonzero weight has `|u_L - u| ≤ w + (u_{L+1} - u_L)` (window plus one cell width). -/
theorem abs_sub_le_of_cellWeight_ne_zero {φ : ℝ → ℝ} (hφ : ∀ x, 1 < |x| → φ x = 0)
    {u w a b : ℝ} (hw : 0 < w) (hab : a ≤ b) (hne : cellWeight φ u w a b ≠ 0) :
    |a - u| ≤ w + (b - a) := by
  by_contra hcon
  push Not at hcon
  apply hne
  apply cellWeight_eq_zero_of_far hφ hw hab
  rcases le_or_gt 0 (a - u) with h | h
  · rw [abs_of_nonneg h] at hcon; right; linarith
  · rw [abs_of_neg h] at hcon; left; linarith

/-! ## Variance of a weighted average (eq:cl-varsum) -/

/-- eq:cl-varsum, quadratic-form step: for weights `0 ≤ c_i ≤ κ` summing to one and any real
matrix `C` whose absolute row sums are at most `R`,
`|∑_{i,j} c_i c_j C_{ij}| ≤ κ R`, i.e. `(max c) · max_i ∑_j |C_{ij}|`. -/
theorem abs_quadForm_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (C : ι → ι → ℝ)
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1) {κ R : ℝ}
    (hκ : ∀ i ∈ s, c i ≤ κ) (hR : ∀ i ∈ s, ∑ j ∈ s, |C i j| ≤ R) :
    |∑ i ∈ s, ∑ j ∈ s, c i * c j * C i j| ≤ κ * R := by
  calc |∑ i ∈ s, ∑ j ∈ s, c i * c j * C i j|
      ≤ ∑ i ∈ s, |∑ j ∈ s, c i * c j * C i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, |c i * c j * C i j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, c i * (κ * R) := by
        apply Finset.sum_le_sum
        intro i hi
        have hκ0 : 0 ≤ κ := (hc0 i hi).trans (hκ i hi)
        calc ∑ j ∈ s, |c i * c j * C i j| = c i * ∑ j ∈ s, c j * |C i j| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (hc0 i hi), abs_of_nonneg (hc0 j hj)]
              ring
          _ ≤ c i * ∑ j ∈ s, κ * |C i j| := by
              gcongr with j hj
              · exact hc0 i hi
              · exact hκ j hj
          _ ≤ c i * (κ * R) := by
              rw [← Finset.mul_sum]
              gcongr
              · exact hc0 i hi
              · exact hR i hi
    _ = κ * R := by rw [← Finset.sum_mul, hc1, one_mul]

open MeasureTheory ProbabilityTheory

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The variance of a weighted sum is the weighted double sum of covariances
(first line of eq:cl-varsum). -/
theorem variance_weighted_sum [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → Ω → ℝ) (hF : ∀ i ∈ s, MemLp (F i) 2 μ) :
    Var[fun ω => ∑ i ∈ s, c i * F i ω; μ]
      = ∑ i ∈ s, ∑ j ∈ s, c i * c j * cov[F i, F j; μ] := by
  rw [variance_fun_sum' (X := fun i ω => c i * F i ω) (fun i hi => (hF i hi).const_mul (c i))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- eq:cl-varsum: `Var(∑ c_L F_L) ≤ (max c) · max_L ∑_{L'} |Cov(F_L, F_{L'})|` for weights
`0 ≤ c_L ≤ κ` summing to one. -/
theorem variance_weighted_sum_le [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → Ω → ℝ) (hF : ∀ i ∈ s, MemLp (F i) 2 μ)
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1) {κ R : ℝ}
    (hκ : ∀ i ∈ s, c i ≤ κ) (hR : ∀ i ∈ s, ∑ j ∈ s, |cov[F i, F j; μ]| ≤ R) :
    Var[fun ω => ∑ i ∈ s, c i * F i ω; μ] ≤ κ * R := by
  rw [variance_weighted_sum s c F hF]
  exact (le_abs_self _).trans (abs_quadForm_le s c (fun i j => cov[F i, F j; μ]) hc0 hc1 hκ hR)

end Probability

/-! ## Banded covariance: row sums of the envelope -/

/-- Row sums of the covariance envelope of eq:cov: for any finite set `S` of ranks and any
rank `L`, `∑_{L' ∈ S} min(1, M²/|L - L'|²) ≤ 4M + 1` (both sides `L' < L`, `L' > L` of
eq:cl-covsum, plus the diagonal). -/
theorem sum_covEnvelope_natAbs_le {M : ℝ} (hM : 0 ≤ M) (S : Finset ℕ) (L : ℕ) :
    ∑ L' ∈ S, covEnvelope M ((L : ℤ) - L').natAbs ≤ 4 * M + 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun L' => L' ≤ L)]
  -- ranks below `L`: `L' ↦ L - L'` is injective into `{0, …, L}`
  have hlow : ∑ L' ∈ S.filter (fun L' => L' ≤ L), covEnvelope M ((L : ℤ) - L').natAbs
      ≤ 2 * M + 1 := by
    have e : ∑ L' ∈ S.filter (fun L' => L' ≤ L), covEnvelope M ((L : ℤ) - L').natAbs
        = ∑ k ∈ (S.filter (fun L' => L' ≤ L)).image (fun L' => L - L'), covEnvelope M k := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun L' hL' => ?_
        simp only [Finset.mem_filter] at hL'
        congr 1
        omega
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        simp only at hxy
        omega
    rw [e]
    calc _ ≤ ∑ k ∈ Finset.range (L + 1), covEnvelope M k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_image, Finset.mem_filter] at hk
            obtain ⟨x, _, rfl⟩ := hk
            simp only [Finset.mem_range]
            omega
          · intros; exact covEnvelope_nonneg _ _
      _ ≤ 2 * M + 1 := sum_covEnvelope_le hM L
  -- ranks above `L`: `L' ↦ L' - L` is injective into `{1, …, max S}`
  have hhigh : ∑ L' ∈ S.filter (fun L' => ¬ L' ≤ L), covEnvelope M ((L : ℤ) - L').natAbs
      ≤ 2 * M := by
    have e : ∑ L' ∈ S.filter (fun L' => ¬ L' ≤ L), covEnvelope M ((L : ℤ) - L').natAbs
        = ∑ k ∈ (S.filter (fun L' => ¬ L' ≤ L)).image (fun L' => L' - L), covEnvelope M k := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun L' hL' => ?_
        simp only [Finset.mem_filter] at hL'
        congr 1
        omega
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        simp only at hxy
        omega
    rw [e]
    calc _ ≤ ∑ k ∈ Finset.Icc 1 (S.sup id), covEnvelope M k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_image, Finset.mem_filter] at hk
            obtain ⟨x, ⟨hxS, hx⟩, rfl⟩ := hk
            have : x ≤ S.sup id := Finset.le_sup (f := id) hxS
            simp only [Finset.mem_Icc]
            omega
          · intros; exact covEnvelope_nonneg _ _
      _ = ∑ k ∈ Finset.Icc 1 (S.sup id), min 1 (M ^ 2 / (k : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          simp [covEnvelope, show k ≠ 0 by omega]
      _ ≤ 2 * M := sum_Icc_min_one_sq_div_le hM _
  linarith

/-- eq:cl-covsum + eq:cl-varsum: if the covariances of the corners in a rank window obey the
envelope of eq:cov, `|Cov(F_L, F_{L'})| ≤ A · min(1, M²/|L-L'|²)`, then the variance of any
weighted average with weights `0 ≤ c_L ≤ κ` summing to one is at most `κ A (4M + 1)`.
(eq:cov itself is a literature input, entered here as the hypothesis `hcov`.) -/
theorem variance_rankAverage_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (S : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → Ω → ℝ)
    (hF : ∀ L ∈ S, MemLp (F L) 2 μ) (hc0 : ∀ L ∈ S, 0 ≤ c L) (hc1 : ∑ L ∈ S, c L = 1)
    {κ A M : ℝ} (hκ : ∀ L ∈ S, c L ≤ κ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hcov : ∀ L ∈ S, ∀ L' ∈ S,
      |cov[F L, F L'; μ]| ≤ A * covEnvelope M ((L : ℤ) - L').natAbs) :
    Var[fun ω => ∑ L ∈ S, c L * F L ω; μ] ≤ κ * (A * (4 * M + 1)) := by
  apply variance_weighted_sum_le S c F hF hc0 hc1 hκ
  intro L hL
  calc ∑ L' ∈ S, |cov[F L, F L'; μ]|
      ≤ ∑ L' ∈ S, A * covEnvelope M ((L : ℤ) - L').natAbs :=
        Finset.sum_le_sum fun L' hL' => hcov L hL L' hL'
    _ = A * ∑ L' ∈ S, covEnvelope M ((L : ℤ) - L').natAbs := by rw [Finset.mul_sum]
    _ ≤ A * (4 * M + 1) := by gcongr; exact sum_covEnvelope_natAbs_le hM S L

/-- eq:var, explicit constants: at `L = 2^u ≥ 1` with `M = L^{2/3}`, window `w = e^{-η u}`
and maximal weight `κ ≤ K₀/(L w)`, the bound of `variance_rankAverage_le` is
`≤ 5 K₀ A e^{-((log 2)/3 - η) u}`. -/
theorem varianceBound_le_exp {u η κ K₀ A : ℝ} (hu : 0 ≤ u) (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A)
    (hκ : κ ≤ K₀ / ((2 : ℝ) ^ u * Real.exp (-η * u))) :
    κ * (A * (4 * ((2 : ℝ) ^ u) ^ ((2 : ℝ) / 3) + 1))
      ≤ 5 * K₀ * A * Real.exp (-(Real.log 2 / 3 - η) * u) := by
  set L : ℝ := (2 : ℝ) ^ u with hLdef
  have hL1 : 1 ≤ L := Real.one_le_rpow (by norm_num) hu
  have hM1 : 1 ≤ L ^ ((2 : ℝ) / 3) := Real.one_le_rpow hL1 (by norm_num)
  have hden : 0 < L * Real.exp (-η * u) := by positivity
  have hAM : 0 ≤ A * (4 * L ^ ((2 : ℝ) / 3) + 1) := by positivity
  calc κ * (A * (4 * L ^ ((2 : ℝ) / 3) + 1))
      ≤ K₀ / (L * Real.exp (-η * u)) * (A * (4 * L ^ ((2 : ℝ) / 3) + 1)) := by gcongr
    _ ≤ K₀ / (L * Real.exp (-η * u)) * (A * (5 * L ^ ((2 : ℝ) / 3))) := by
        gcongr; linarith
    _ = 5 * K₀ * A * (L ^ ((2 : ℝ) / 3) / (L * Real.exp (-η * u))) := by ring
    _ = 5 * K₀ * A * Real.exp (-(Real.log 2 / 3 - η) * u) := by
        rw [hLdef, rpow_two_thirds_div_eq_exp]

/-! ## Chebyshev step and the typical array (eq:selfavg) -/

section Chebyshev

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Chebyshev with a bias: if `|E X - m| ≤ b < δ`, then
`P(|X - m| ≥ δ) ≤ Var X / (δ - b)²`. -/
theorem prob_abs_sub_ge_le [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {m b δ : ℝ}
    (hb : |μ[X] - m| ≤ b) (hδ : b < δ) :
    μ {ω | δ ≤ |X ω - m|} ≤ ENNReal.ofReal (Var[X; μ] / (δ - b) ^ 2) := by
  refine (measure_mono ?_).trans (meas_ge_le_variance_div_sq hX (sub_pos.2 hδ))
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have := abs_sub_le (X ω) (μ[X]) m
  linarith

/-- The typical-array statement behind eq:selfavg: if `Var X ≤ C e^{-α u}` and the bias obeys
`|E X - m| ≤ e^{-c u}/2`, then `P(|X - m| ≥ e^{-c u}) ≤ 4 C e^{-(α - 2c) u}`, which is
exponentially small in `u` whenever `2c < α`. -/
theorem prob_typical_le [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {m C α c u : ℝ}
    (hvar : Var[X; μ] ≤ C * Real.exp (-α * u))
    (hbias : |μ[X] - m| ≤ Real.exp (-c * u) / 2) :
    μ {ω | Real.exp (-c * u) ≤ |X ω - m|}
      ≤ ENNReal.ofReal (4 * C * Real.exp (-(α - 2 * c) * u)) := by
  have hpos : 0 < Real.exp (-c * u) := Real.exp_pos _
  refine (prob_abs_sub_ge_le hX hbias (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : Real.exp (-c * u) - Real.exp (-c * u) / 2 = Real.exp (-c * u) / 2 := by ring
  have e3 : Real.exp (-α * u) = Real.exp (-c * u) ^ 2 * Real.exp (-(α - 2 * c) * u) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have e2 : (Real.exp (-c * u) / 2) ^ 2 = Real.exp (-α * u) / (4 * Real.exp (-(α - 2 * c) * u))
      := by
    rw [e3]; field_simp; ring
  rw [e1, e2, div_div_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
  calc Var[X; μ] * (4 * Real.exp (-(α - 2 * c) * u))
      ≤ C * Real.exp (-α * u) * (4 * Real.exp (-(α - 2 * c) * u)) := by gcongr
    _ = 4 * C * Real.exp (-(α - 2 * c) * u) * Real.exp (-α * u) := by ring

end Chebyshev

/-! ## The mean of the rank average (eq:cl-meansplit) -/

/-- eq:cl-meansplit: if each corner mean is close to the smooth moment at its own coupling,
`|E F_L - m(u_L)| ≤ a`, `m` is `K`-Lipschitz, and the weights are supported on
`|u_L - u| ≤ w + δ` (window plus one rank cell), then `|∑ c_L E F_L - m(u)| ≤ a + K(w + δ)`. -/
theorem abs_weighted_mean_sub_le {ι : Type*} (s : Finset ι) (c EF uL : ι → ℝ) (m : ℝ → ℝ)
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1) {a K w δ u : ℝ} (hK : 0 ≤ K)
    (ha : ∀ i ∈ s, |EF i - m (uL i)| ≤ a) (hm : ∀ x y, |m x - m y| ≤ K * |x - y|)
    (hsupp : ∀ i ∈ s, c i ≠ 0 → |uL i - u| ≤ w + δ) :
    |∑ i ∈ s, c i * EF i - m u| ≤ a + K * (w + δ) := by
  have e : ∑ i ∈ s, c i * EF i - m u = ∑ i ∈ s, c i * (EF i - m u) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, one_mul]
  rw [e]
  calc |∑ i ∈ s, c i * (EF i - m u)| ≤ ∑ i ∈ s, |c i * (EF i - m u)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, c i * (a + K * (w + δ)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hc0 i hi)]
        by_cases hci : c i = 0
        · simp [hci]
        · gcongr
          · exact hc0 i hi
          · calc |EF i - m u| ≤ |EF i - m (uL i)| + |m (uL i) - m u| := abs_sub_le _ _ _
              _ ≤ a + K * |uL i - u| := add_le_add (ha i hi) (hm _ _)
              _ ≤ a + K * (w + δ) := by gcongr; exact hsupp i hi hci
    _ = a + K * (w + δ) := by rw [← Finset.sum_mul, hc1, one_mul]

/-- The mean of a weighted rank average is the weighted average of the means. -/
theorem integral_weighted_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (F : ι → Ω → ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    μ[fun ω => ∑ i ∈ s, c i * F i ω] = ∑ i ∈ s, c i * μ[F i] := by
  rw [integral_finsetSum s (fun i hi => (hF i hi).const_mul (c i))]
  simp_rw [integral_const_mul]

/-- eq:selfavg at a fixed centre `u`, conditional on the literature inputs eq:cov (covariance
envelope, hypothesis `hcov`) and EFBL (one-corner mean, hypothesis `hmean`): for every `t > 0`,
`P(|∑ c_L F_L - m(u)| ≥ a + K(w + δ) + t) ≤ κ A (4M + 1) / t²`. -/
theorem prob_rankAverage_dev_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (S : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → Ω → ℝ) (uL : ℕ → ℝ) (m : ℝ → ℝ)
    (hF : ∀ L ∈ S, MemLp (F L) 2 μ) (hc0 : ∀ L ∈ S, 0 ≤ c L) (hc1 : ∑ L ∈ S, c L = 1)
    {κ A M a K w δ u t : ℝ} (hκ : ∀ L ∈ S, c L ≤ κ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ht : 0 < t)
    (hcov : ∀ L ∈ S, ∀ L' ∈ S,
      |cov[F L, F L'; μ]| ≤ A * covEnvelope M ((L : ℤ) - L').natAbs)
    (hmean : ∀ L ∈ S, |μ[F L] - m (uL L)| ≤ a)
    (hm : ∀ x y, |m x - m y| ≤ K * |x - y|)
    (hsupp : ∀ L ∈ S, c L ≠ 0 → |uL L - u| ≤ w + δ) :
    μ {ω | a + K * (w + δ) + t ≤ |∑ L ∈ S, c L * F L ω - m u|}
      ≤ ENNReal.ofReal (κ * (A * (4 * M + 1)) / t ^ 2) := by
  have hX : MemLp (fun ω => ∑ L ∈ S, c L * F L ω) 2 μ :=
    memLp_finsetSum S (fun L hL => (hF L hL).const_mul (c L))
  have hbias : |μ[fun ω => ∑ L ∈ S, c L * F L ω] - m u| ≤ a + K * (w + δ) := by
    rw [integral_weighted_sum S c F
      (fun L hL => (hF L hL).integrable (by norm_num))]
    exact abs_weighted_mean_sub_le S c (fun L => μ[F L]) uL m hc0 hc1 hK hmean hm hsupp
  refine (prob_abs_sub_ge_le hX hbias (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_sub_cancel_left]
  gcongr
  exact variance_rankAverage_le S c F hF hc0 hc1 hκ hA hM hcov

/-! ## The eq:cL weights: normalization and the concrete rank average -/

/-- A continuous profile vanishing outside `[-1, 1]` also vanishes at `±1`. -/
lemma profile_eq_zero_of_one_le_abs {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφs : ∀ x, 1 < |x| → φ x = 0) {x : ℝ} (hx : 1 ≤ |x|) : φ x = 0 := by
  have hZ : IsClosed {y : ℝ | φ y = 0} := isClosed_eq hφc continuous_const
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    have hsub : Set.Ioi (1 : ℝ) ⊆ {y | φ y = 0} := by
      intro y hy
      have hy' : (1 : ℝ) < y := hy
      exact hφs y (by rw [abs_of_pos (by linarith)]; exact hy')
    have h := hZ.closure_subset_iff.2 hsub
    rw [closure_Ioi] at h
    exact h hx
  · rw [abs_of_neg h0] at hx
    have hsub : Set.Iio (-1 : ℝ) ⊆ {y | φ y = 0} := by
      intro y hy
      have hy' : y < -1 := hy
      exact hφs y (by rw [abs_of_neg (by linarith)]; linarith)
    have h := hZ.closure_subset_iff.2 hsub
    rw [closure_Iio] at h
    exact h (show x ≤ -1 by linarith)

/-- Change of variables in the window: if `[a, b]` contains `[u - w, u + w]`, then
`∫_a^b φ((v - u)/w) dv / w = ∫ φ`. -/
lemma integral_window_eq {φ : ℝ → ℝ} (hφc : Continuous φ) (hφs : ∀ x, 1 < |x| → φ x = 0)
    {u w a b : ℝ} (hw : 0 < w) (ha : a ≤ u - w) (hb : u + w ≤ b) :
    ∫ v in a..b, φ ((v - u) / w) / w = ∫ x, φ x := by
  rw [intervalIntegral.integral_div]
  have h1 : ∫ v in a..b, φ ((v - u) / w) = ∫ y in (a - u)..(b - u), φ (y / w) :=
    intervalIntegral.integral_comp_sub_right (fun y => φ (y / w)) u
  have hle : (a - u) / w ≤ (b - u) / w := by
    apply div_le_div_of_nonneg_right _ hw.le; linarith
  rw [h1, intervalIntegral.integral_comp_div (f := φ) hw.ne', smul_eq_mul,
    intervalIntegral.integral_of_le hle, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · field_simp
  · intro x hx
    apply profile_eq_zero_of_one_le_abs hφc hφs
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · have : (a - u) / w ≤ -1 := by rw [div_le_iff₀ hw]; linarith
      rw [abs_of_neg (by linarith)]; linarith
    · have : 1 ≤ (b - u) / w := by rw [le_div_iff₀ hw]; linarith
      rw [abs_of_pos (by linarith)]; linarith

/-- The weight `c_L(u)` of eq:cL of the rank-`L` cell `[u_L, u_{L+1}]`. -/
noncomputable def rankWeight (φ : ℝ → ℝ) (u w : ℝ) (L : ℕ) : ℝ :=
  cellWeight φ u w (uRank L) (uRank ((L : ℝ) + 1))

/-- eq:cL, the weights sum to one: the cells `[u_L, u_{L+1}]`, `L = 1, …, n`, tile
`[0, log₂(n+1)]`, and if this interval contains the window `[u - w, u + w]` then
`∑_{L=1}^{n} c_L(u) = ∫ φ = 1`. -/
theorem sum_rankWeight_eq_one {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφs : ∀ x, 1 < |x| → φ x = 0) (hφ1 : ∫ x, φ x = 1) {u w : ℝ} (hw : 0 < w)
    (hwu : w ≤ u) {n : ℕ} (hn : u + w ≤ uRank ((n : ℝ) + 1)) :
    ∑ L ∈ Finset.Ico 1 (n + 1), rankWeight φ u w L = 1 := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hint : ∀ k < n, IntervalIntegrable (fun v => φ ((v - u) / w) / w) MeasureTheory.volume
      ((fun j : ℕ => uRank ((j : ℝ) + 1)) k) ((fun j : ℕ => uRank ((j : ℝ) + 1)) (k + 1)) :=
    fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _
  have key := intervalIntegral.sum_integral_adjacent_intervals hint
  have e : ∀ k ∈ Finset.range n, rankWeight φ u w (1 + k)
      = ∫ v in uRank ((k : ℝ) + 1)..uRank (((k + 1 : ℕ) : ℝ) + 1), φ ((v - u) / w) / w := by
    intro k _
    simp only [rankWeight, cellWeight]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl e, key, integral_window_eq hφc hφs hw _ hn, hφ1]
  simp [uRank]
  linarith

/-- A rank with nonzero weight lies in the window up to one cell: `2^{u-w} ≤ 2L`. -/
lemma rank_ge_of_rankWeight_ne_zero {φ : ℝ → ℝ} (hφs : ∀ x, 1 < |x| → φ x = 0) {u w : ℝ}
    (hw : 0 < w) {L : ℕ} (hL : 1 ≤ L) (hne : rankWeight φ u w L ≠ 0) :
    (2 : ℝ) ^ (u - w) ≤ 2 * L := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hab : uRank L ≤ uRank ((L : ℝ) + 1) := by
    have := (uRank_succ_sub_le hL0).1; linarith
  have h : ¬ uRank ((L : ℝ) + 1) < u - w := fun h =>
    hne (cellWeight_eq_zero_of_far hφs hw hab (Or.inl h))
  push Not at h
  rw [uRank, Real.le_logb_iff_rpow_le one_lt_two (by positivity)] at h
  linarith

/-- eq:cL, uniform weight bound on every rank `L ≥ 1`:
`c_L(u) ≤ 2Φ/(log 2 · 2^{u-w} w)`, where `|φ| ≤ Φ`. -/
theorem rankWeight_le {φ : ℝ → ℝ} {Φ : ℝ} (hφ : ∀ x, |φ x| ≤ Φ)
    (hφs : ∀ x, 1 < |x| → φ x = 0) {u w : ℝ} (hw : 0 < w) {L : ℕ} (hL : 1 ≤ L) :
    rankWeight φ u w L ≤ 2 * Φ / (Real.log 2 * ((2 : ℝ) ^ (u - w) * w)) := by
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ 0)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hne : rankWeight φ u w L = 0
  · rw [hne]; positivity
  · have h2 := rank_ge_of_rankWeight_ne_zero hφs hw hL hne
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    calc rankWeight φ u w L ≤ Φ / Real.log 2 / (L * w) := cellWeight_rank_le hφ hw hL0
      _ ≤ 2 * Φ / (Real.log 2 * ((2 : ℝ) ^ (u - w) * w)) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Φ * Real.log 2 * w)
        calc Φ * (Real.log 2 * ((2 : ℝ) ^ (u - w) * w))
            = Φ * Real.log 2 * w * (2 : ℝ) ^ (u - w) := by ring
          _ ≤ Φ * Real.log 2 * w * (2 * L) := this
          _ = 2 * Φ * (Real.log 2 * (L * w)) := by ring

/-- The maximal weight of `rankWeight_le` in the form `K₀/(L w)` used by `varianceBound_le_exp`:
`2Φ/(log 2 · 2^{u-w} w) = (2 · 2^w Φ / log 2)/(2^u w)`. -/
theorem rankWeight_bound_eq (Φ u w : ℝ) :
    2 * Φ / (Real.log 2 * ((2 : ℝ) ^ (u - w) * w))
      = 2 * (2 : ℝ) ^ w * Φ / Real.log 2 / ((2 : ℝ) ^ u * w) := by
  rw [Real.rpow_sub two_pos]
  have : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  rcases eq_or_ne w 0 with hw | hw
  · subst hw; simp
  · have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h2u : (2 : ℝ) ^ u ≠ 0 := by positivity
    field_simp

/-- eq:cL, support: a rank with nonzero weight has
`|u_L - u| ≤ w + 2/(log 2 · 2^{u-w})` (window plus one cell width). -/
theorem abs_uRank_sub_le_of_rankWeight_ne_zero {φ : ℝ → ℝ}
    (hφs : ∀ x, 1 < |x| → φ x = 0) {u w : ℝ} (hw : 0 < w) {L : ℕ} (hL : 1 ≤ L)
    (hne : rankWeight φ u w L ≠ 0) :
    |uRank L - u| ≤ w + 2 / (Real.log 2 * (2 : ℝ) ^ (u - w)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨h0, h1⟩ := uRank_succ_sub_le hL0
  have hab : uRank L ≤ uRank ((L : ℝ) + 1) := by linarith
  have h2 := rank_ge_of_rankWeight_ne_zero hφs hw hL hne
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcell : 1 / (L * Real.log 2) ≤ 2 / (Real.log 2 * (2 : ℝ) ^ (u - w)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have := abs_sub_le_of_cellWeight_ne_zero hφs hw hab hne
  linarith

/-- eq:cl-varsum and eq:var for the actual weights of eq:cL (no normalization hypothesis):
for a continuous profile `0 ≤ φ ≤ Φ` supported in `[-1, 1]` with `∫ φ = 1`, a window
`[u - w, u + w] ⊆ [0, log₂(n+1)]`, and corners obeying the envelope eq:cov,
`Var(∑_{L=1}^{n} c_L F_L) ≤ 2Φ/(log 2 · 2^{u-w} w) · A (4M + 1)`. -/
theorem variance_rankAverage_le_of_profile {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : ℝ → ℝ} {Φ : ℝ} (hφc : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφb : ∀ x, |φ x| ≤ Φ) (hφs : ∀ x, 1 < |x| → φ x = 0) (hφ1 : ∫ x, φ x = 1)
    {u w : ℝ} (hw : 0 < w) (hwu : w ≤ u) {n : ℕ} (hn : u + w ≤ uRank ((n : ℝ) + 1))
    (F : ℕ → Ω → ℝ) (hF : ∀ L ∈ Finset.Ico 1 (n + 1), MemLp (F L) 2 μ)
    {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hcov : ∀ L ∈ Finset.Ico 1 (n + 1), ∀ L' ∈ Finset.Ico 1 (n + 1),
      |cov[F L, F L'; μ]| ≤ A * covEnvelope M ((L : ℤ) - L').natAbs) :
    Var[fun ω => ∑ L ∈ Finset.Ico 1 (n + 1), rankWeight φ u w L * F L ω; μ]
      ≤ 2 * Φ / (Real.log 2 * ((2 : ℝ) ^ (u - w) * w)) * (A * (4 * M + 1)) := by
  apply variance_rankAverage_le _ _ F hF _ (sum_rankWeight_eq_one hφc hφs hφ1 hw hwu hn) _ hA hM
    hcov
  · intro L hL
    have hL1 : 1 ≤ L := (Finset.mem_Ico.1 hL).1
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
    have := (uRank_succ_sub_le hL0).1
    exact cellWeight_nonneg hφ0 hw (by linarith)
  · intro L hL
    exact rankWeight_le hφb hφs hw (Finset.mem_Ico.1 hL).1

/-- eq:selfavg at a fixed centre `u` for the actual weights of eq:cL (the normalization,
positivity, maximal-weight and support conditions of `prob_rankAverage_dev_le` are discharged):
`P(|∑_L c_L F_L - m(u)| ≥ a + K(w + δ_u) + t) ≤ κ_u A (4M + 1)/t²` with
`δ_u = 2/(log 2 · 2^{u-w})` and `κ_u = 2Φ/(log 2 · 2^{u-w} w)`. The literature inputs eq:cov
(`hcov`) and EFBL (`hmean`) remain hypotheses. -/
theorem prob_rankAverage_dev_le_of_profile {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : ℝ → ℝ} {Φ : ℝ} (hφc : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφb : ∀ x, |φ x| ≤ Φ) (hφs : ∀ x, 1 < |x| → φ x = 0) (hφ1 : ∫ x, φ x = 1)
    {u w : ℝ} (hw : 0 < w) (hwu : w ≤ u) {n : ℕ} (hn : u + w ≤ uRank ((n : ℝ) + 1))
    (F : ℕ → Ω → ℝ) (m : ℝ → ℝ) (hF : ∀ L ∈ Finset.Ico 1 (n + 1), MemLp (F L) 2 μ)
    {A M a K t : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (ht : 0 < t)
    (hcov : ∀ L ∈ Finset.Ico 1 (n + 1), ∀ L' ∈ Finset.Ico 1 (n + 1),
      |cov[F L, F L'; μ]| ≤ A * covEnvelope M ((L : ℤ) - L').natAbs)
    (hmean : ∀ L ∈ Finset.Ico 1 (n + 1), |μ[F L] - m (uRank L)| ≤ a)
    (hm : ∀ x y, |m x - m y| ≤ K * |x - y|) :
    μ {ω | a + K * (w + 2 / (Real.log 2 * (2 : ℝ) ^ (u - w))) + t
        ≤ |∑ L ∈ Finset.Ico 1 (n + 1), rankWeight φ u w L * F L ω - m u|}
      ≤ ENNReal.ofReal
          (2 * Φ / (Real.log 2 * ((2 : ℝ) ^ (u - w) * w)) * (A * (4 * M + 1)) / t ^ 2) := by
  apply prob_rankAverage_dev_le _ _ F (fun L => uRank L) m hF _
    (sum_rankWeight_eq_one hφc hφs hφ1 hw hwu hn) _ hA hM hK ht hcov hmean hm
  · intro L hL hne
    exact abs_uRank_sub_le_of_rankWeight_ne_zero hφs hw (Finset.mem_Ico.1 hL).1 hne
  · intro L hL
    have hL1 : 1 ≤ L := (Finset.mem_Ico.1 hL).1
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
    have := (uRank_succ_sub_le hL0).1
    exact cellWeight_nonneg hφ0 hw (by linarith)
  · intro L hL
    exact rankWeight_le hφb hφs hw (Finset.mem_Ico.1 hL).1

/-! ## Every large `u` at once: mesh and Borel–Cantelli (App. A.3)

The block `[n, n+1)` is covered by `N_n = ⌈e^{γ n}⌉` mesh points `n + i/N_n` of spacing
`≤ e^{-γ n}`. With failure probability `≤ C e^{-α t}` at each mesh point, block `n` fails with
probability `≤ 2C e^{(γ-α) n}`, summable for `γ < α`. Between mesh points, a growth bound
`|X(u) - X(t)| ≤ K e^{β u}(u - t)` costs `≲ e^{(β-γ) u}`, which is `≤ e^{-c' u}` for
`β + c' < γ`. So the conditions are `β + c' < γ < α` and `c' < c`. -/

/-- Number of mesh points in the block `[n, n+1)`: `N_n = ⌈e^{γ n}⌉`. -/
noncomputable def meshCount (γ : ℝ) (n : ℕ) : ℕ := ⌈Real.exp (γ * n)⌉₊

/-- The mesh points `n + i/N_n` of the block `[n, n+1)`. -/
noncomputable def meshPoint (γ : ℝ) (n i : ℕ) : ℝ := n + i / meshCount γ n

lemma meshCount_pos (γ : ℝ) (n : ℕ) : 0 < meshCount γ n :=
  Nat.ceil_pos.2 (Real.exp_pos _)

lemma exp_le_meshCount (γ : ℝ) (n : ℕ) : Real.exp (γ * n) ≤ meshCount γ n :=
  Nat.le_ceil _

lemma meshCount_le {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    (meshCount γ n : ℝ) ≤ 2 * Real.exp (γ * n) := by
  have h1 := Nat.ceil_lt_add_one (Real.exp_pos (γ * n)).le
  have h2 := Real.one_le_exp (by positivity : 0 ≤ γ * n)
  unfold meshCount
  linarith

/-- The bad event of block `n`: some mesh point `t` of `[n, n+1)` (with `n ≥ T₀`) has
`|X(t) - m(t)| ≥ e^{-c t}`. -/
def meshBad {Ω : Type*} (X : ℝ → Ω → ℝ) (m : ℝ → ℝ) (T₀ c γ : ℝ) (n : ℕ) : Set Ω :=
  ⋃ i ∈ Finset.range (meshCount γ n),
    {ω | T₀ ≤ (n : ℝ) ∧
      Real.exp (-c * meshPoint γ n i) ≤ |X (meshPoint γ n i) ω - m (meshPoint γ n i)|}

lemma le_meshPoint (γ : ℝ) (n i : ℕ) : (n : ℝ) ≤ meshPoint γ n i := by
  unfold meshPoint
  have : (0 : ℝ) ≤ i / meshCount γ n := by positivity
  linarith

/-- Union bound over one block: `P(block n bad) ≤ 2C e^{(γ - α) n}`. -/
lemma measure_meshBad_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℝ → Ω → ℝ) (m : ℝ → ℝ) {T₀ C α c γ : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hγ0 : 0 ≤ γ)
    (hprob : ∀ t, T₀ ≤ t →
      μ {ω | Real.exp (-c * t) ≤ |X t ω - m t|} ≤ ENNReal.ofReal (C * Real.exp (-α * t)))
    (n : ℕ) :
    μ (meshBad X m T₀ c γ n) ≤ ENNReal.ofReal (2 * C * Real.exp ((γ - α) * n)) := by
  have hterm : ∀ i ∈ Finset.range (meshCount γ n),
      μ {ω | T₀ ≤ (n : ℝ) ∧ Real.exp (-c * meshPoint γ n i)
        ≤ |X (meshPoint γ n i) ω - m (meshPoint γ n i)|}
        ≤ ENNReal.ofReal (C * Real.exp (-α * n)) := by
    intro i _
    by_cases hn : T₀ ≤ (n : ℝ)
    · simp only [hn, true_and]
      refine (hprob _ (hn.trans (le_meshPoint γ n i))).trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_le_exp.2
      have := le_meshPoint γ n i
      nlinarith
    · simp [hn]
  calc μ (meshBad X m T₀ c γ n)
      ≤ ∑ i ∈ Finset.range (meshCount γ n), μ {ω | T₀ ≤ (n : ℝ) ∧
          Real.exp (-c * meshPoint γ n i) ≤ |X (meshPoint γ n i) ω - m (meshPoint γ n i)|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range (meshCount γ n), ENNReal.ofReal (C * Real.exp (-α * n)) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((meshCount γ n : ℝ) * (C * Real.exp (-α * n))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * Real.exp (γ * n) * (C * Real.exp (-α * n))) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (meshCount_le hγ0 n) (by positivity)
    _ = ENNReal.ofReal (2 * C * Real.exp ((γ - α) * n)) := by
        congr 1
        rw [show (γ - α) * (n : ℝ) = γ * n + -α * n by ring, Real.exp_add]
        ring

/-- The block failure probabilities are summable when `γ < α`. -/
lemma tsum_measure_meshBad_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℝ → Ω → ℝ) (m : ℝ → ℝ) {T₀ C α c γ : ℝ} (hC : 0 ≤ C) (hγ0 : 0 ≤ γ) (hγα : γ < α)
    (hprob : ∀ t, T₀ ≤ t →
      μ {ω | Real.exp (-c * t) ≤ |X t ω - m t|} ≤ ENNReal.ofReal (C * Real.exp (-α * t))) :
    ∑' n, μ (meshBad X m T₀ c γ n) ≠ ⊤ := by
  have hsumm : Summable (fun n : ℕ => 2 * C * Real.exp ((γ - α) * n)) := by
    have e : (fun n : ℕ => 2 * C * Real.exp ((γ - α) * n))
        = fun n : ℕ => 2 * C * Real.exp (γ - α) ^ n := by
      funext n; rw [← Real.exp_nat_mul, mul_comm (n : ℝ)]
    rw [e]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
  refine ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum (measure_meshBad_le X m hC (by linarith) hγ0 hprob))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
  exact ENNReal.ofReal_ne_top

/-- Every `u ≥ 0` lies within `e^{-γ⌊u⌋}` above a mesh point of its block. -/
lemma exists_meshPoint {γ u : ℝ} (hu0 : 0 ≤ u) :
    ∃ i < meshCount γ ⌊u⌋₊, meshPoint γ ⌊u⌋₊ i ≤ u ∧
      u - meshPoint γ ⌊u⌋₊ i ≤ Real.exp (-(γ * ⌊u⌋₊)) := by
  set n := ⌊u⌋₊
  have hn_le : (n : ℝ) ≤ u := Nat.floor_le hu0
  have hn_lt : u < n + 1 := Nat.lt_floor_add_one u
  set N := meshCount γ n
  have hNpos : (0 : ℝ) < N := by exact_mod_cast meshCount_pos γ n
  have hx0 : 0 ≤ (u - n) * N := mul_nonneg (by linarith) hNpos.le
  refine ⟨⌊(u - n) * N⌋₊, (Nat.floor_lt hx0).2 (by nlinarith), ?_, ?_⟩
  · have hi_le : ((⌊(u - n) * N⌋₊ : ℕ) : ℝ) ≤ (u - n) * N := Nat.floor_le hx0
    show (n : ℝ) + (⌊(u - n) * N⌋₊ : ℕ) / N ≤ u
    have : ((⌊(u - n) * N⌋₊ : ℕ) : ℝ) / N ≤ u - n := by rw [div_le_iff₀ hNpos]; exact hi_le
    linarith
  · have hi_lt : (u - n) * N < (⌊(u - n) * N⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
    have h1 : u - n ≤ (((⌊(u - n) * N⌋₊ : ℕ) : ℝ) + 1) / N := by
      rw [le_div_iff₀ hNpos]; linarith
    have hgap1 : u - meshPoint γ n ⌊(u - n) * N⌋₊ ≤ 1 / N := by
      show u - ((n : ℝ) + (⌊(u - n) * N⌋₊ : ℕ) / N) ≤ 1 / N
      have : (((⌊(u - n) * N⌋₊ : ℕ) : ℝ) + 1) / N - ((⌊(u - n) * N⌋₊ : ℕ) : ℝ) / N = 1 / N := by
        ring
      linarith
    refine hgap1.trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (exp_le_meshCount γ n)

/-- The deterministic interpolation step: if `|D(t)| < e^{-c t}` at every mesh point of every
block `n ≥ n₀` and `|D(u) - D(t)| ≤ K e^{β u}(u - t)` for `T₀ ≤ t ≤ u ≤ t + 1`, then
`|D(u)| ≤ 2 e^{-c' u}` for all large `u`, provided `0 ≤ c`, `c' < c`, `0 ≤ γ`, `β + c' < γ`. -/
lemma eventually_abs_le_of_mesh (D : ℝ → ℝ) {T₀ K c c' β γ : ℝ} {n₀ : ℕ}
    (hc : 0 ≤ c) (hc'c : c' < c) (hγ0 : 0 ≤ γ) (hβγ : β + c' < γ) (hK : 0 ≤ K)
    (hgood : ∀ n ≥ n₀, T₀ ≤ (n : ℝ) → ∀ i < meshCount γ n,
      |D (meshPoint γ n i)| < Real.exp (-c * meshPoint γ n i))
    (hLip : ∀ t u, T₀ ≤ t → t ≤ u → u ≤ t + 1 → |D u - D t| ≤ K * Real.exp (β * u) * (u - t)) :
    ∃ U, ∀ u ≥ U, |D u| ≤ 2 * Real.exp (-c' * u) := by
  have ev2 : ∀ᶠ u in Filter.atTop, Real.exp c * Real.exp (-c * u) ≤ Real.exp (-c' * u) := by
    filter_upwards [Filter.eventually_ge_atTop (c / (c - c'))] with u hu
    rw [← Real.exp_add, Real.exp_le_exp]
    rw [div_le_iff₀ (by linarith)] at hu
    nlinarith
  have ev3 : ∀ᶠ u in Filter.atTop,
      K * Real.exp γ * Real.exp ((β - γ) * u) ≤ Real.exp (-c' * u) := by
    have hlim : Filter.Tendsto (fun u : ℝ => K * Real.exp γ * Real.exp (-((γ - β - c') * u)))
        Filter.atTop (nhds 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop (show 0 < γ - β - c' by linarith))
      have h' := h.const_mul (K * Real.exp γ)
      rw [mul_zero] at h'
      exact h'
    filter_upwards [hlim.eventually (Iic_mem_nhds zero_lt_one)] with u hu
    have e : K * Real.exp γ * Real.exp ((β - γ) * u)
        = K * Real.exp γ * Real.exp (-((γ - β - c') * u)) * Real.exp (-c' * u) := by
      rw [mul_assoc (K * Real.exp γ), ← Real.exp_add]; ring_nf
    rw [e]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hu
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_ge_atTop (0 : ℝ)).and ((Filter.eventually_ge_atTop ((n₀ : ℝ) + 1)).and
      ((Filter.eventually_ge_atTop (T₀ + 1)).and (ev2.and ev3))))
  refine ⟨U, fun u hu => ?_⟩
  obtain ⟨hu0, hun₀, huT₀, hu2, hu3⟩ := hU u hu
  obtain ⟨i, hiN, ht_le, hgap⟩ := exists_meshPoint (γ := γ) hu0
  have hn_le : ((⌊u⌋₊ : ℕ) : ℝ) ≤ u := Nat.floor_le hu0
  have hn_lt : u < ((⌊u⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one u
  have hnn₀ : n₀ ≤ ⌊u⌋₊ := Nat.le_floor (by linarith)
  have hnT₀ : T₀ ≤ ((⌊u⌋₊ : ℕ) : ℝ) := by linarith
  set t := meshPoint γ ⌊u⌋₊ i with ht
  have hT₀t : T₀ ≤ t := hnT₀.trans (le_meshPoint γ _ i)
  have hexp1 : Real.exp (-(γ * ⌊u⌋₊)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ γ * (⌊u⌋₊ : ℝ) := by positivity
    linarith)
  have hut1 : u ≤ t + 1 := by linarith
  have hg := hgood ⌊u⌋₊ hnn₀ hnT₀ i hiN
  have hL := hLip t u hT₀t ht_le hut1
  have hmeshdev : Real.exp (-c * t) ≤ Real.exp c * Real.exp (-c * u) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  have h2 : Real.exp (-(γ * ⌊u⌋₊)) ≤ Real.exp γ * Real.exp (-(γ * u)) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  have hinterp : K * Real.exp (β * u) * (u - t) ≤ K * Real.exp γ * Real.exp ((β - γ) * u) := by
    calc K * Real.exp (β * u) * (u - t)
        ≤ K * Real.exp (β * u) * (Real.exp γ * Real.exp (-(γ * u))) :=
          mul_le_mul_of_nonneg_left (hgap.trans h2) (by positivity)
      _ = K * Real.exp γ * (Real.exp (β * u) * Real.exp (-(γ * u))) := by ring
      _ = K * Real.exp γ * Real.exp ((β - γ) * u) := by rw [← Real.exp_add]; ring_nf
  have htri : |D u| ≤ |D t| + |D u - D t| := by
    have := abs_add_le (D t) (D u - D t)
    rwa [add_sub_cancel] at this
  linarith

/-- Every large `u` at once (the "standard step" of App. A.3), in Borel–Cantelli form.
Hypotheses, for `u, t ≥ T₀`:
* the fixed-`u` bound `P(|X(t) - m(t)| ≥ e^{-c t}) ≤ C e^{-α t}` (e.g. from `prob_typical_le`);
* almost surely, a growth bound `|X(u) - X(t)| ≤ K e^{β u} (u - t)` for `t ≤ u ≤ t + 1`, with a
  random constant `K` (the paper obtains it from eq:ZdZbound), and the same bound for `m`;
* exponents `c' < c`, `0 ≤ c`, and a mesh exponent `0 ≤ γ` with `β + c' < γ < α`.
Conclusion: almost surely there is `U` with `|X(u) - m(u)| ≤ 2 e^{-c' u}` for all `u ≥ U`. -/
theorem ae_eventually_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℝ → Ω → ℝ) (m : ℝ → ℝ) {T₀ C α c c' β γ : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hc'c : c' < c) (hγ0 : 0 ≤ γ) (hγα : γ < α)
    (hβγ : β + c' < γ)
    (hprob : ∀ t, T₀ ≤ t →
      μ {ω | Real.exp (-c * t) ≤ |X t ω - m t|} ≤ ENNReal.ofReal (C * Real.exp (-α * t)))
    (hXLip : ∀ᵐ ω ∂μ, ∃ K, ∀ t u, T₀ ≤ t → t ≤ u → u ≤ t + 1 →
      |X u ω - X t ω| ≤ K * Real.exp (β * u) * (u - t))
    (hmLip : ∃ K, ∀ t u, T₀ ≤ t → t ≤ u → u ≤ t + 1 →
      |m u - m t| ≤ K * Real.exp (β * u) * (u - t)) :
    ∀ᵐ ω ∂μ, ∃ U, ∀ u ≥ U, |X u ω - m u| ≤ 2 * Real.exp (-c' * u) := by
  obtain ⟨Km, hKm⟩ := hmLip
  filter_upwards [ae_eventually_notMem (tsum_measure_meshBad_ne_top X m hC hγ0 hγα hprob),
    hXLip] with ω hω hK
  obtain ⟨K, hK⟩ := hK
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hω
  apply eventually_abs_le_of_mesh (fun u => X u ω - m u) (T₀ := T₀) (K := |K| + |Km|)
    (n₀ := n₀) hc hc'c hγ0 hβγ (by positivity)
  · intro n hn hnT₀ i hi
    by_contra hbad
    push Not at hbad
    apply hn₀ n hn
    simp only [meshBad, Set.mem_iUnion]
    exact ⟨i, Finset.mem_range.2 hi, hnT₀, hbad⟩
  · intro t u ht htu hut
    have h1 := hK t u ht htu hut
    have h2 := hKm t u ht htu hut
    have hut0 : 0 ≤ u - t := by linarith
    have e : X u ω - m u - (X t ω - m t) = (X u ω - X t ω) - (m u - m t) := by ring
    rw [e]
    have h3 : |(X u ω - X t ω) - (m u - m t)| ≤ |X u ω - X t ω| + |m u - m t| := by
      have := abs_add_le (X u ω - X t ω) (-(m u - m t))
      rwa [abs_neg, ← sub_eq_add_neg] at this
    have hK1 : K * Real.exp (β * u) * (u - t) ≤ |K| * Real.exp (β * u) * (u - t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le) hut0
    have hK2 : Km * Real.exp (β * u) * (u - t) ≤ |Km| * Real.exp (β * u) * (u - t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self Km) (Real.exp_pos _).le) hut0
    calc _ ≤ |X u ω - X t ω| + |m u - m t| := h3
      _ ≤ |K| * Real.exp (β * u) * (u - t) + |Km| * Real.exp (β * u) * (u - t) := by linarith
      _ = (|K| + |Km|) * Real.exp (β * u) * (u - t) := by ring

/-- eq:selfavg for every large `u` at once, from a variance bound: if for `t ≥ T₀`
`Var X(t) ≤ C e^{-α₀ t}` and `|E X(t) - m(t)| ≤ e^{-c t}/2`, and the growth bounds of
`ae_eventually_abs_sub_le` hold, then for `0 ≤ γ` with `β + c' < γ < α₀ - 2c` (and `0 ≤ c`,
`c' < c`), almost surely `|X(u) - m(u)| ≤ 2 e^{-c' u}` for all large `u`. For the rank average,
`α₀ = (log 2)/3 - η` (eq:var) and `β = η`; see `exists_meshExponent_iff`. -/
theorem ae_eventually_selfavg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (X : ℝ → Ω → ℝ) (m : ℝ → ℝ) {T₀ C α₀ c c' β γ : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hc'c : c' < c) (hγ0 : 0 ≤ γ) (hγα : γ < α₀ - 2 * c)
    (hβγ : β + c' < γ)
    (hL2 : ∀ t, T₀ ≤ t → MemLp (X t) 2 μ)
    (hvar : ∀ t, T₀ ≤ t → Var[X t; μ] ≤ C * Real.exp (-α₀ * t))
    (hbias : ∀ t, T₀ ≤ t → |μ[X t] - m t| ≤ Real.exp (-c * t) / 2)
    (hXLip : ∀ᵐ ω ∂μ, ∃ K, ∀ t u, T₀ ≤ t → t ≤ u → u ≤ t + 1 →
      |X u ω - X t ω| ≤ K * Real.exp (β * u) * (u - t))
    (hmLip : ∃ K, ∀ t u, T₀ ≤ t → t ≤ u → u ≤ t + 1 →
      |m u - m t| ≤ K * Real.exp (β * u) * (u - t)) :
    ∀ᵐ ω ∂μ, ∃ U, ∀ u ≥ U, |X u ω - m u| ≤ 2 * Real.exp (-c' * u) :=
  ae_eventually_abs_sub_le X m (C := 4 * C) (α := α₀ - 2 * c) (by positivity) hc hc'c hγ0 hγα
    hβγ (fun t ht => prob_typical_le (hL2 t ht) (hvar t ht) (hbias t ht)) hXLip hmLip

/-- The exponent bookkeeping for the paper's parameters: the Chebyshev rate at deviation
`e^{-c u}` is `α = (log 2)/3 - η - 2c` (eq:var with `prob_typical_le`), and the window
average moves at rate `β = η` (its `u`-derivative carries `1/w = e^{η u}`; polynomial factors are
absorbed by any strictly larger `β`). A mesh exponent with `β + c' < γ < α` exists iff
`2η + 2c + c' < (log 2)/3`. -/
theorem exists_meshExponent_iff (η c c' : ℝ) :
    (∃ γ, η + c' < γ ∧ γ < Real.log 2 / 3 - η - 2 * c) ↔
      2 * η + 2 * c + c' < Real.log 2 / 3 := by
  constructor
  · rintro ⟨γ, h1, h2⟩; linarith
  · intro h
    exact ⟨(η + c' + (Real.log 2 / 3 - η - 2 * c)) / 2, by linarith, by linarith⟩

/-- This is where `η < (log 2)/6` enters: the mesh condition with `c, c' ≥ 0` forces it. -/
theorem eta_lt_of_meshCondition {η c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (h : 2 * η + 2 * c + c' < Real.log 2 / 3) : η < Real.log 2 / 6 := by
  linarith

/-- The paper's window `η = 1/10` passes the mesh condition, e.g. with `c = 1/100` and
`c' = 1/200 < c`. -/
theorem meshCondition_eta_tenth :
    2 * (1 / 10 : ℝ) + 2 * (1 / 100) + 1 / 200 < Real.log 2 / 3 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

/-! ## Growth of the window average in its centre (replacing the hypothesis `hXLip`)

With `w(u) = e^{-η u}`, eq:Fbar reads `F̄(u) = ∫ F(v) k_u(v) dv`, `k_u(v) = φ((v-u)/w)/w`.
The kernel is `C¹` in `u` with `|∂_u k_u(v)| ≲ e^{2η u}`; on a short step `u - t < w(u)` it moves
on a set of length `≲ w(u)`, giving `|F̄(u) - F̄(t)| ≲ sup|F| e^{η u}(u - t)`; on a longer step
the trivial bound `|F̄| ≤ 2 sup|φ| sup|F|` already gives the same. Polynomial growth of `F`
is absorbed by any `β > η`. -/

/-- The smoothing kernel of eq:Fbar in the `v` variable,
`k_u(v) = φ((v - u)/w(u))/w(u) = φ((v - u) e^{η u}) e^{η u}`. -/
noncomputable def smoothKernel (φ : ℝ → ℝ) (η u v : ℝ) : ℝ :=
  φ ((v - u) * Real.exp (η * u)) * Real.exp (η * u)

/-- The window average of eq:Fbar, `F̄(u) = ∫ F(v) k_u(v) dv`. -/
noncomputable def smoothAvg (φ : ℝ → ℝ) (η : ℝ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v, F v * smoothKernel φ η u v

/-- `smoothAvg` is the paper's eq:Fbar, `F̄(u) = ∫ φ(x) F(u + x w(u)) dx` with `w = e^{-η u}`. -/
theorem smoothAvg_eq_Fbar (φ : ℝ → ℝ) (η : ℝ) (F : ℝ → ℝ) (u : ℝ) :
    smoothAvg φ η F u = ∫ x, φ x * F (u + x * Real.exp (-η * u)) := by
  set E := Real.exp (η * u) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hw : Real.exp (-η * u) = E⁻¹ := by rw [hE, ← Real.exp_neg]; ring_nf
  set h : ℝ → ℝ := fun v => F v * smoothKernel φ η u v with hh
  have step1 : ∫ x, φ x * F (u + x * Real.exp (-η * u)) = E⁻¹ * ∫ x, h (u + E⁻¹ * x) := by
    rw [← integral_const_mul]
    congr 1; funext x
    simp only [hh, smoothKernel, hw]
    rw [← hE, show (u + E⁻¹ * x - u) * E = x by field_simp; ring]
    rw [show u + x * E⁻¹ = u + E⁻¹ * x by ring]
    field_simp
  have step2 : ∫ x, h (u + E⁻¹ * x) = |E| * ∫ y, h (u + y) :=
    MeasureTheory.Measure.integral_comp_inv_mul_left (fun y => h (u + y)) E
  have step3 : ∫ y, h (u + y) = ∫ v, h v := MeasureTheory.integral_add_left_eq_self h u
  rw [step1, step2, step3, abs_of_pos hEpos, ← mul_assoc, inv_mul_cancel₀ hEpos.ne', one_mul]
  rfl

/-- The derivative of a `C¹` profile vanishing outside `[-1, 1]` vanishes outside `[-1, 1]`. -/
lemma profile_deriv_eq_zero {φ φ' : ℝ → ℝ} (hφd : ∀ x, HasDerivAt φ (φ' x) x)
    (hφs : ∀ x, 1 < |x| → φ x = 0) {x : ℝ} (hx : 1 < |x|) : φ' x = 0 := by
  have hopen : IsOpen {y : ℝ | 1 < |y|} := isOpen_lt continuous_const continuous_abs
  have hev : φ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy using hφs y hy
  exact (hφd x).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev)

lemma abs_smoothKernel_le {φ : ℝ → ℝ} {Φ : ℝ} (hφb : ∀ x, |φ x| ≤ Φ) (η u v : ℝ) :
    |smoothKernel φ η u v| ≤ Φ * Real.exp (η * u) := by
  rw [smoothKernel, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hφb _) (Real.exp_pos _).le

/-- The kernel vanishes off the window `(u - w(u), u + w(u))`. -/
lemma smoothKernel_eq_zero {φ : ℝ → ℝ} (hφc : Continuous φ) (hφs : ∀ x, 1 < |x| → φ x = 0)
    {η u v : ℝ} (hv : v ≤ u - Real.exp (-(η * u)) ∨ u + Real.exp (-(η * u)) ≤ v) :
    smoothKernel φ η u v = 0 := by
  rw [smoothKernel, profile_eq_zero_of_one_le_abs hφc hφs, zero_mul]
  have hE : 0 < Real.exp (η * u) := Real.exp_pos _
  have hinv : Real.exp (-(η * u)) * Real.exp (η * u) = 1 := by
    rw [← Real.exp_add]; simp
  rcases hv with hv | hv
  · have : (v - u) * Real.exp (η * u) ≤ -1 := by nlinarith
    rw [abs_of_neg (by linarith)]; linarith
  · have : 1 ≤ (v - u) * Real.exp (η * u) := by nlinarith
    rw [abs_of_pos (by linarith)]; exact this

/-- The window average as an integral over any interval containing the window. -/
lemma smoothAvg_eq_intervalIntegral {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφs : ∀ x, 1 < |x| → φ x = 0) (η : ℝ) (F : ℝ → ℝ) {u a b : ℝ}
    (ha : a ≤ u - Real.exp (-(η * u))) (hb : u + Real.exp (-(η * u)) ≤ b) :
    smoothAvg φ η F u = ∫ v in a..b, F v * smoothKernel φ η u v := by
  have hab : a ≤ b := by have := Real.exp_pos (-(η * u)); linarith
  rw [intervalIntegral.integral_of_le hab, smoothAvg,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro v hv
  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
  rw [smoothKernel_eq_zero hφc hφs, mul_zero]
  rcases hv with hv | hv
  · left; linarith
  · right; linarith

/-- Kernel derivative in the centre: `|∂_s k_s(v)| ≤ (Φ'(1+η) + ηΦ) e^{2ηs}` for `η, s ≥ 0`,
so `|k_u(v) - k_t(v)| ≤ (Φ'(1+η) + ηΦ) e^{2ηu}(u - t)` for `0 ≤ t ≤ u`. -/
lemma abs_smoothKernel_sub_le {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφd : ∀ x, HasDerivAt φ (φ' x) x)
    (hφb : ∀ x, |φ x| ≤ Φ) (hφ'b : ∀ x, |φ' x| ≤ Φ') (hφs : ∀ x, 1 < |x| → φ x = 0)
    (hη : 0 ≤ η) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (v : ℝ) :
    |smoothKernel φ η u v - smoothKernel φ η t v|
      ≤ (Φ' * (1 + η) + η * Φ) * Real.exp (2 * η * u) * (u - t) := by
  have hΦ' : 0 ≤ Φ' := (abs_nonneg _).trans (hφ'b 0)
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφb 0)
  -- the derivative in `s`
  set D : ℝ → ℝ := fun s =>
    φ' ((v - s) * Real.exp (η * s)) * (-1 * Real.exp (η * s) + (v - s) * (Real.exp (η * s) * η))
        * Real.exp (η * s)
      + φ ((v - s) * Real.exp (η * s)) * (Real.exp (η * s) * η) with hD
  have hderiv : ∀ s, HasDerivAt (fun s => smoothKernel φ η s v) (D s) s := by
    intro s
    have hE : HasDerivAt (fun s => Real.exp (η * s)) (Real.exp (η * s) * η) s := by
      simpa using ((hasDerivAt_id s).const_mul η).exp
    have hy : HasDerivAt (fun s => (v - s) * Real.exp (η * s))
        (-1 * Real.exp (η * s) + (v - s) * (Real.exp (η * s) * η)) s :=
      ((hasDerivAt_id s).const_sub v).mul hE
    exact ((hφd _).comp s hy).mul hE
  -- bound on the derivative
  have hbound : ∀ s, 0 ≤ s → s ≤ u → |D s| ≤ (Φ' * (1 + η) + η * Φ) * Real.exp (2 * η * u) := by
    intro s hs0 hsu
    set E := Real.exp (η * s) with hE
    set y := (v - s) * E with hy
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have hE2 : E * E ≤ Real.exp (2 * η * u) := by
      rw [hE, ← Real.exp_add, Real.exp_le_exp]; nlinarith
    have hφ'y : |φ' y * y| ≤ Φ' := by
      rcases le_or_gt |y| 1 with h | h
      · rw [abs_mul]
        calc |φ' y| * |y| ≤ Φ' * 1 :=
              mul_le_mul (hφ'b y) h (abs_nonneg _) hΦ'
          _ = Φ' := mul_one _
      · rw [profile_deriv_eq_zero hφd hφs h, zero_mul, abs_zero]; exact hΦ'
    have eD : D s = φ' y * (-(E * E)) + η * (φ' y * y) * E + η * φ y * E := by
      simp only [hD, hy, hE]; ring
    rw [eD]
    have hEpos : 0 < E := by rw [hE]; exact Real.exp_pos _
    have hEE : E ≤ E * E := by nlinarith
    have h1 : |φ' y * (-(E * E))| ≤ Φ' * (E * E) := by
      rw [abs_mul, abs_neg, abs_of_pos (mul_pos hEpos hEpos)]
      exact mul_le_mul_of_nonneg_right (hφ'b y) (mul_pos hEpos hEpos).le
    have h2 : |η * (φ' y * y) * E| ≤ η * Φ' * (E * E) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hη, abs_of_pos (by positivity : (0 : ℝ) < E)]
      have : η * |φ' y * y| * E ≤ η * Φ' * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ'y hη) hEpos.le
      have : η * Φ' * E ≤ η * Φ' * (E * E) := mul_le_mul_of_nonneg_left hEE (mul_nonneg hη hΦ')
      linarith
    have h3 : |η * φ y * E| ≤ η * Φ * (E * E) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hη, abs_of_pos (by positivity : (0 : ℝ) < E)]
      have : η * |φ y| * E ≤ η * Φ * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφb y) hη) hEpos.le
      have : η * Φ * E ≤ η * Φ * (E * E) := mul_le_mul_of_nonneg_left hEE (mul_nonneg hη hΦ)
      linarith
    have hsum : |φ' y * (-(E * E)) + η * (φ' y * y) * E + η * φ y * E|
        ≤ (Φ' * (1 + η) + η * Φ) * (E * E) := by
      have := abs_add_le (φ' y * (-(E * E)) + η * (φ' y * y) * E) (η * φ y * E)
      have := abs_add_le (φ' y * (-(E * E))) (η * (φ' y * y) * E)
      nlinarith
    calc _ ≤ (Φ' * (1 + η) + η * Φ) * (E * E) := hsum
      _ ≤ (Φ' * (1 + η) + η * Φ) * Real.exp (2 * η * u) :=
          mul_le_mul_of_nonneg_left hE2 (by positivity)
  -- mean value theorem on `[t, u]`
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => smoothKernel φ η s v)
    (f' := D) (a := t) (b := u)
    (C := (Φ' * (1 + η) + η * Φ) * Real.exp (2 * η * u))
    (fun s _ => (hderiv s).hasDerivWithinAt)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      exact hbound s (ht.trans hs.1) hs.2.le) u ⟨htu, le_rfl⟩
  simpa [Real.norm_eq_abs] using hmvt

/-- `|F̄(s)| ≤ 2Φ K (2 + s)^P` for `s ≥ 0`, when `|F(v)| ≤ K(1 + |v|)^P`. -/
lemma abs_smoothAvg_le {φ : ℝ → ℝ} {Φ η K : ℝ} {P : ℕ} (hφc : Continuous φ)
    (hφb : ∀ x, |φ x| ≤ Φ) (hφs : ∀ x, 1 < |x| → φ x = 0) (hη : 0 ≤ η) {F : ℝ → ℝ}
    (hF : ∀ v, |F v| ≤ K * (1 + |v|) ^ P) {s : ℝ} (hs : 0 ≤ s) :
    |smoothAvg φ η F s| ≤ 2 * Φ * (K * (2 + s) ^ P) := by
  have hw1 : Real.exp (-(η * s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hwpos : 0 < Real.exp (-(η * s)) := Real.exp_pos _
  rw [smoothAvg_eq_intervalIntegral hφc hφs η F le_rfl le_rfl, ← Real.norm_eq_abs]
  have hbd : ∀ v ∈ Set.uIoc (s - Real.exp (-(η * s))) (s + Real.exp (-(η * s))),
      ‖F v * smoothKernel φ η s v‖ ≤ K * (2 + s) ^ P * (Φ * Real.exp (η * s)) := by
    intro v hv
    rw [Set.uIoc_of_le (by linarith)] at hv
    have hvabs : |v| ≤ 1 + s := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
    have hFv : |F v| ≤ K * (2 + s) ^ P := by
      refine (hF v).trans ?_
      have hK : 0 ≤ K := by have := hF 0; simp at this; linarith [abs_nonneg (F 0)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) P) hK
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hFv (abs_smoothKernel_le hφb η s v) (abs_nonneg _)
      ((abs_nonneg _).trans hFv)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans (le_of_eq ?_)
  have hinv : Real.exp (η * s) * Real.exp (-(η * s)) = 1 := by rw [← Real.exp_add]; simp
  rw [show s + Real.exp (-(η * s)) - (s - Real.exp (-(η * s))) = 2 * Real.exp (-(η * s)) by ring,
    abs_of_pos (by positivity)]
  calc K * (2 + s) ^ P * (Φ * Real.exp (η * s)) * (2 * Real.exp (-(η * s)))
      = 2 * Φ * (K * (2 + s) ^ P) * (Real.exp (η * s) * Real.exp (-(η * s))) := by ring
    _ = 2 * Φ * (K * (2 + s) ^ P) := by rw [hinv, mul_one]

/-- Growth of the window average in its centre: for `0 ≤ t ≤ u ≤ t + 1` and
`|F(v)| ≤ K(1 + |v|)^P` (with `F` locally integrable),
`|F̄(u) - F̄(t)| ≤ C_φ K (2 + u)^P e^{η u} (u - t)`, where
`C_φ = (Φ'(1+η) + ηΦ)(1 + 2e^η) + 4Φ`. -/
theorem abs_smoothAvg_sub_le {φ φ' : ℝ → ℝ} {Φ Φ' η K : ℝ} {P : ℕ}
    (hφd : ∀ x, HasDerivAt φ (φ' x) x) (hφb : ∀ x, |φ x| ≤ Φ) (hφ'b : ∀ x, |φ' x| ≤ Φ')
    (hφs : ∀ x, 1 < |x| → φ x = 0) (hη : 0 ≤ η) {F : ℝ → ℝ}
    (hFint : ∀ a b, IntervalIntegrable F MeasureTheory.volume a b)
    (hF : ∀ v, |F v| ≤ K * (1 + |v|) ^ P) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hut : u ≤ t + 1) :
    |smoothAvg φ η F u - smoothAvg φ η F t|
      ≤ ((Φ' * (1 + η) + η * Φ) * (1 + 2 * Real.exp η) + 4 * Φ)
          * (K * (2 + u) ^ P) * Real.exp (η * u) * (u - t) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφd x).continuousAt
  have hΦ' : 0 ≤ Φ' := (abs_nonneg _).trans (hφ'b 0)
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφb 0)
  have hK : 0 ≤ K := by have := hF 0; simp at this; linarith [abs_nonneg (F 0)]
  have hu : 0 ≤ u := ht.trans htu
  have hKu : 0 ≤ K * (2 + u) ^ P := by positivity
  set Ck := Φ' * (1 + η) + η * Φ with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  have hEu : 0 < Real.exp (η * u) := Real.exp_pos _
  have hwu : 0 < Real.exp (-(η * u)) := Real.exp_pos _
  have hinvu : Real.exp (η * u) * Real.exp (-(η * u)) = 1 := by rw [← Real.exp_add]; simp
  have hwt_le : Real.exp (-(η * t)) ≤ Real.exp η * Real.exp (-(η * u)) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  have hwu_le : Real.exp (-(η * u)) ≤ Real.exp (-(η * t)) := Real.exp_le_exp.2 (by nlinarith)
  have hwt1 : Real.exp (-(η * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rcases le_or_gt (Real.exp (-(η * u))) (u - t) with hlong | hshort
  · -- long step: trivial bound
    have h1 := abs_smoothAvg_le hφc hφb hφs hη hF hu
    have h2 := abs_smoothAvg_le hφc hφb hφs hη hF ht
    have h3 : K * (2 + t) ^ P ≤ K * (2 + u) ^ P := by gcongr
    have hlong' : 1 ≤ Real.exp (η * u) * (u - t) := by
      calc (1 : ℝ) = Real.exp (η * u) * Real.exp (-(η * u)) := hinvu.symm
        _ ≤ Real.exp (η * u) * (u - t) := mul_le_mul_of_nonneg_left hlong hEu.le
    have htri : |smoothAvg φ η F u - smoothAvg φ η F t|
        ≤ |smoothAvg φ η F u| + |smoothAvg φ η F t| := abs_sub _ _
    have h4 : |smoothAvg φ η F u - smoothAvg φ η F t| ≤ 4 * Φ * (K * (2 + u) ^ P) := by
      nlinarith
    calc |smoothAvg φ η F u - smoothAvg φ η F t| ≤ 4 * Φ * (K * (2 + u) ^ P) * 1 := by
          rw [mul_one]; exact h4
      _ ≤ 4 * Φ * (K * (2 + u) ^ P) * (Real.exp (η * u) * (u - t)) :=
          mul_le_mul_of_nonneg_left hlong' (by positivity)
      _ ≤ (Ck * (1 + 2 * Real.exp η) + 4 * Φ) * (K * (2 + u) ^ P) * Real.exp (η * u)
            * (u - t) := by
          have : 0 ≤ Ck * (1 + 2 * Real.exp η) * (K * (2 + u) ^ P) * Real.exp (η * u)
              * (u - t) := by
            have : 0 ≤ u - t := by linarith
            positivity
          nlinarith
  · -- short step: both averages over the same interval, kernel difference bounded
    set a := t - Real.exp (-(η * t)) with ha
    set b := u + Real.exp (-(η * t)) with hb
    have hAu := smoothAvg_eq_intervalIntegral hφc hφs η F (u := u) (a := a) (b := b)
      (by rw [ha]; linarith) (by rw [hb]; linarith)
    have hAt := smoothAvg_eq_intervalIntegral hφc hφs η F (u := t) (a := a) (b := b)
      (by rw [ha]) (by rw [hb]; linarith)
    have hab : a ≤ b := by rw [ha, hb]; linarith [Real.exp_pos (-(η * t))]
    have hcont : ∀ s, Continuous fun v => smoothKernel φ η s v := fun s => by
      unfold smoothKernel; fun_prop
    rw [hAu, hAt, ← intervalIntegral.integral_sub
      ((hFint a b).mul_continuousOn (hcont u).continuousOn)
      ((hFint a b).mul_continuousOn (hcont t).continuousOn), ← Real.norm_eq_abs]
    have hbd : ∀ v ∈ Set.uIoc a b,
        ‖F v * smoothKernel φ η u v - F v * smoothKernel φ η t v‖
          ≤ K * (2 + u) ^ P * (Ck * Real.exp (2 * η * u) * (u - t)) := by
      intro v hv
      rw [Set.uIoc_of_le hab] at hv
      have hvabs : |v| ≤ 1 + u := by
        rw [abs_le]; constructor
        · have := hv.1; rw [ha] at this; linarith
        · have := hv.2; rw [hb] at this; linarith
      have hFv : |F v| ≤ K * (2 + u) ^ P := (hF v).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) P) hK)
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_mul hFv (abs_smoothKernel_sub_le hφd hφb hφ'b hφs hη ht htu v)
        (abs_nonneg _) hKu
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans ?_
    have hlen : |b - a| ≤ (1 + 2 * Real.exp η) * Real.exp (-(η * u)) := by
      rw [abs_of_nonneg (by linarith), hb, ha]
      nlinarith
    have hE2 : Real.exp (2 * η * u) * Real.exp (-(η * u)) = Real.exp (η * u) := by
      rw [← Real.exp_add]; ring_nf
    calc K * (2 + u) ^ P * (Ck * Real.exp (2 * η * u) * (u - t)) * |b - a|
        ≤ K * (2 + u) ^ P * (Ck * Real.exp (2 * η * u) * (u - t))
            * ((1 + 2 * Real.exp η) * Real.exp (-(η * u))) :=
          mul_le_mul_of_nonneg_left hlen (by
            have : 0 ≤ u - t := by linarith
            positivity)
      _ = Ck * (1 + 2 * Real.exp η) * (K * (2 + u) ^ P)
            * (Real.exp (2 * η * u) * Real.exp (-(η * u))) * (u - t) := by ring
      _ = Ck * (1 + 2 * Real.exp η) * (K * (2 + u) ^ P) * Real.exp (η * u) * (u - t) := by
          rw [hE2]
      _ ≤ (Ck * (1 + 2 * Real.exp η) + 4 * Φ) * (K * (2 + u) ^ P) * Real.exp (η * u) * (u - t) := by
          have : 0 ≤ 4 * Φ * (K * (2 + u) ^ P) * Real.exp (η * u) * (u - t) := by
            have : 0 ≤ u - t := by linarith
            positivity
          nlinarith

/-- Polynomial factors are absorbed by an exponential: `(2 + u)^P ≤ P! ε^{-P} e^{2ε} e^{ε u}`. -/
lemma two_add_pow_le_exp {ε : ℝ} (hε : 0 < ε) (P : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (2 + u) ^ P ≤ (P.factorial / ε ^ P * Real.exp (2 * ε)) * Real.exp (ε * u) := by
  have h := Real.pow_div_factorial_le_exp (ε * (2 + u)) (by positivity) P
  have hfac : (0 : ℝ) < P.factorial := by exact_mod_cast Nat.factorial_pos P
  rw [div_le_iff₀ hfac, mul_pow] at h
  have hεP : 0 < ε ^ P := by positivity
  rw [show (P.factorial / ε ^ P * Real.exp (2 * ε)) * Real.exp (ε * u)
      = P.factorial * Real.exp (ε * (2 + u)) / ε ^ P by
    rw [show ε * (2 + u) = 2 * ε + ε * u by ring, Real.exp_add]; ring]
  rw [le_div_iff₀ hεP]
  linarith

/-- The growth bound in the form used by `ae_eventually_abs_sub_le`: for any `β > η`,
`|F̄(u) - F̄(t)| ≤ K' e^{β u}(u - t)` for `0 ≤ t ≤ u ≤ t + 1`, with
`K' = C_φ K P! (β-η)^{-P} e^{2(β-η)}`. -/
theorem abs_smoothAvg_sub_le_exp {φ φ' : ℝ → ℝ} {Φ Φ' η β K : ℝ} {P : ℕ}
    (hφd : ∀ x, HasDerivAt φ (φ' x) x) (hφb : ∀ x, |φ x| ≤ Φ) (hφ'b : ∀ x, |φ' x| ≤ Φ')
    (hφs : ∀ x, 1 < |x| → φ x = 0) (hη : 0 ≤ η) (hηβ : η < β) {F : ℝ → ℝ}
    (hFint : ∀ a b, IntervalIntegrable F MeasureTheory.volume a b)
    (hF : ∀ v, |F v| ≤ K * (1 + |v|) ^ P) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hut : u ≤ t + 1) :
    |smoothAvg φ η F u - smoothAvg φ η F t|
      ≤ ((Φ' * (1 + η) + η * Φ) * (1 + 2 * Real.exp η) + 4 * Φ) * K
          * (P.factorial / (β - η) ^ P * Real.exp (2 * (β - η))) * Real.exp (β * u) * (u - t) := by
  have hΦ' : 0 ≤ Φ' := (abs_nonneg _).trans (hφ'b 0)
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφb 0)
  have hK : 0 ≤ K := by have := hF 0; simp at this; linarith [abs_nonneg (F 0)]
  have hu : 0 ≤ u := ht.trans htu
  have hpow := two_add_pow_le_exp (sub_pos.2 hηβ) P hu
  have hC : 0 ≤ (Φ' * (1 + η) + η * Φ) * (1 + 2 * Real.exp η) + 4 * Φ := by positivity
  have hut0 : 0 ≤ u - t := by linarith
  refine (abs_smoothAvg_sub_le hφd hφb hφ'b hφs hη hFint hF ht htu hut).trans ?_
  have hexp : Real.exp ((β - η) * u) * Real.exp (η * u) = Real.exp (β * u) := by
    rw [← Real.exp_add]; ring_nf
  calc ((Φ' * (1 + η) + η * Φ) * (1 + 2 * Real.exp η) + 4 * Φ) * (K * (2 + u) ^ P)
        * Real.exp (η * u) * (u - t)
      ≤ ((Φ' * (1 + η) + η * Φ) * (1 + 2 * Real.exp η) + 4 * Φ)
          * (K * ((P.factorial / (β - η) ^ P * Real.exp (2 * (β - η)))
            * Real.exp ((β - η) * u))) * Real.exp (η * u) * (u - t) := by gcongr
    _ = ((Φ' * (1 + η) + η * Φ) * (1 + 2 * Real.exp η) + 4 * Φ) * K
          * (P.factorial / (β - η) ^ P * Real.exp (2 * (β - η)))
          * (Real.exp ((β - η) * u) * Real.exp (η * u)) * (u - t) := by ring
    _ = _ := by rw [hexp]

/-- eq:selfavg at every large `u` at once, with the growth hypothesis on the window average
derived rather than assumed: `X(u) = F̄_ω(u)` is the window average eq:Fbar (`smoothAvg`) of a
locally integrable `F_ω` with, almost surely, `|F_ω(v)| ≤ K_ω (1 + |v|)^P` (the paper's
eq:ZdZbound for a typical array), and `φ` is `C¹` with `|φ| ≤ Φ`, `|φ'| ≤ Φ'`, supported in
`[-1, 1]`. Any `β > η` is admissible in the mesh condition `β + c' < γ < α₀ - 2c`. -/
theorem ae_eventually_selfavg_of_growth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (F : Ω → ℝ → ℝ) (m : ℝ → ℝ) {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} {P : ℕ}
    {T₀ C α₀ c c' β γ : ℝ}
    (hφd : ∀ x, HasDerivAt φ (φ' x) x) (hφb : ∀ x, |φ x| ≤ Φ) (hφ'b : ∀ x, |φ' x| ≤ Φ')
    (hφs : ∀ x, 1 < |x| → φ x = 0) (hη : 0 ≤ η) (hηβ : η < β) (hT₀ : 0 ≤ T₀)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hc'c : c' < c) (hγ0 : 0 ≤ γ) (hγα : γ < α₀ - 2 * c)
    (hβγ : β + c' < γ)
    (hL2 : ∀ t, T₀ ≤ t → MemLp (fun ω => smoothAvg φ η (F ω) t) 2 μ)
    (hvar : ∀ t, T₀ ≤ t → Var[fun ω => smoothAvg φ η (F ω) t; μ] ≤ C * Real.exp (-α₀ * t))
    (hbias : ∀ t, T₀ ≤ t →
      |μ[fun ω => smoothAvg φ η (F ω) t] - m t| ≤ Real.exp (-c * t) / 2)
    (hFint : ∀ ω a b, IntervalIntegrable (F ω) MeasureTheory.volume a b)
    (hgrowth : ∀ᵐ ω ∂μ, ∃ K, ∀ v, |F ω v| ≤ K * (1 + |v|) ^ P)
    (hmLip : ∃ K, ∀ t u, T₀ ≤ t → t ≤ u → u ≤ t + 1 →
      |m u - m t| ≤ K * Real.exp (β * u) * (u - t)) :
    ∀ᵐ ω ∂μ, ∃ U, ∀ u ≥ U, |smoothAvg φ η (F ω) u - m u| ≤ 2 * Real.exp (-c' * u) := by
  refine ae_eventually_selfavg (fun u ω => smoothAvg φ η (F ω) u) m hC hc hc'c hγ0 hγα hβγ
    hL2 hvar hbias ?_ hmLip
  filter_upwards [hgrowth] with ω hω
  obtain ⟨K, hK⟩ := hω
  exact ⟨_, fun t u ht htu hut =>
    abs_smoothAvg_sub_le_exp hφd hφb hφ'b hφs hη hηβ (hFint ω) hK (hT₀.trans ht) htu hut⟩

/-- The piecewise-constant extension eq:FB of a rank sequence, `F(v) = F_{⌊2^v⌋}`. -/
noncomputable def rankExtension (FL : ℕ → ℝ) (v : ℝ) : ℝ := FL ⌊(2 : ℝ) ^ v⌋₊

/-- eq:FB: `F(v) = F_L` for `u_L ≤ v < u_{L+1}`. -/
theorem rankExtension_eq (FL : ℕ → ℝ) {L : ℕ} (hL : 1 ≤ L) {v : ℝ} (hv1 : uRank L ≤ v)
    (hv2 : v < uRank ((L : ℝ) + 1)) : rankExtension FL v = FL L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  unfold rankExtension
  congr 1
  rw [Nat.floor_eq_iff (by positivity)]
  rw [uRank, Real.logb_le_iff_le_rpow one_lt_two hL0] at hv1
  rw [uRank, Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)] at hv2
  exact ⟨hv1, hv2⟩

theorem measurable_rankExtension (FL : ℕ → ℝ) : Measurable (rankExtension FL) :=
  measurable_from_nat.comp (Measurable.nat_floor (measurable_const.pow measurable_id))

/-- A measurable `F` with polynomial growth is locally integrable. -/
theorem intervalIntegrable_of_growth {F : ℝ → ℝ} (hFm : Measurable F) {K : ℝ} {P : ℕ}
    (hF : ∀ v, |F v| ≤ K * (1 + |v|) ^ P) (a b : ℝ) :
    IntervalIntegrable F MeasureTheory.volume a b := by
  have hK : 0 ≤ K := by have := hF 0; simp at this; linarith [abs_nonneg (F 0)]
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := K * (1 + (|a| + |b|)) ^ P) ?_
    hFm.aestronglyMeasurable ?_
  · exact ((measure_mono Set.uIoc_subset_uIcc).trans_lt measure_Icc_lt_top).ne
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [Real.norm_eq_abs]
    refine (hF v).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ P) hK)
    have ha := abs_le.1 (le_refl |a|)
    have hb := abs_le.1 (le_refl |b|)
    have hv' : |v| ≤ |a| + |b| := by
      rw [Set.mem_uIoc] at hv
      rw [abs_le]
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    linarith

/-- `ae_eventually_selfavg_of_growth` for the piecewise-constant extension of eq:FB: if the rank
sequence `F_{ω,L}` of a typical array extends to `F_ω(v) = F_{ω,⌊2^v⌋}` with
`|F_ω(v)| ≤ K_ω (1 + |v|)^P`, then almost surely `|F̄_ω(u) - m(u)| ≤ 2e^{-c'u}` for all large
`u`. -/
theorem ae_eventually_selfavg_rankExtension {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (FL : Ω → ℕ → ℝ) (m : ℝ → ℝ) {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} {P : ℕ}
    {T₀ C α₀ c c' β γ : ℝ}
    (hφd : ∀ x, HasDerivAt φ (φ' x) x) (hφb : ∀ x, |φ x| ≤ Φ) (hφ'b : ∀ x, |φ' x| ≤ Φ')
    (hφs : ∀ x, 1 < |x| → φ x = 0) (hη : 0 ≤ η) (hηβ : η < β) (hT₀ : 0 ≤ T₀)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hc'c : c' < c) (hγ0 : 0 ≤ γ) (hγα : γ < α₀ - 2 * c)
    (hβγ : β + c' < γ)
    (hL2 : ∀ t, T₀ ≤ t → MemLp (fun ω => smoothAvg φ η (rankExtension (FL ω)) t) 2 μ)
    (hvar : ∀ t, T₀ ≤ t →
      Var[fun ω => smoothAvg φ η (rankExtension (FL ω)) t; μ] ≤ C * Real.exp (-α₀ * t))
    (hbias : ∀ t, T₀ ≤ t →
      |μ[fun ω => smoothAvg φ η (rankExtension (FL ω)) t] - m t| ≤ Real.exp (-c * t) / 2)
    (hgrowth : ∀ᵐ ω ∂μ, ∃ K, ∀ v, |rankExtension (FL ω) v| ≤ K * (1 + |v|) ^ P)
    (hmLip : ∃ K, ∀ t u, T₀ ≤ t → t ≤ u → u ≤ t + 1 →
      |m u - m t| ≤ K * Real.exp (β * u) * (u - t)) :
    ∀ᵐ ω ∂μ, ∃ U, ∀ u ≥ U,
      |smoothAvg φ η (rankExtension (FL ω)) u - m u| ≤ 2 * Real.exp (-c' * u) := by
  refine ae_eventually_selfavg (fun u ω => smoothAvg φ η (rankExtension (FL ω)) u) m hC hc
    hc'c hγ0 hγα hβγ hL2 hvar hbias ?_ hmLip
  filter_upwards [hgrowth] with ω hω
  obtain ⟨K, hK⟩ := hω
  exact ⟨_, fun t u ht htu hut =>
    abs_smoothAvg_sub_le_exp hφd hφb hφ'b hφs hη hηβ
      (intervalIntegrable_of_growth (measurable_rankExtension (FL ω)) hK) hK
      (hT₀.trans ht) htu hut⟩

/-! ## Connected two-boundary coefficients (eq:cumulant, eq:Cgn for n = 2) -/

/-- Coefficient of a product of truncated `1/u` expansions. An element `p` of
`AddMonoidAlgebra ℝ ℤ` (the Laurent polynomials `LaurentPolynomial ℝ` in `e^{-S_0} = 1/u`)
stands for `∑_k p.coeff k · u^{-k}`; the coefficient of `u^{-k}` in a product is the convolution
`∑_j p_j q_{k-j}`. -/
theorem coeff_mul_eq_sum (p q : AddMonoidAlgebra ℝ ℤ) (k : ℤ) :
    (p * q).coeff k = ∑ j ∈ p.coeff.support, p.coeff j * q.coeff (k - j) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_add_eq_sub]

/-- If `p` starts at order `u^{n₁}` and `q` at order `u^{n₂}` (coefficients vanish below
`-n₁`, `-n₂`), the coefficient of `u^{-k}` in `p q` is the finite sum over
`k₁ + k₂ = k`, `k₁ ≥ -n₁`, `k₂ ≥ -n₂` that appears in eq:Cgn. -/
theorem coeff_mul_eq_sum_Icc (p q : AddMonoidAlgebra ℝ ℤ) {n₁ n₂ : ℤ}
    (hp : ∀ j < -n₁, p.coeff j = 0) (hq : ∀ j < -n₂, q.coeff j = 0) (k : ℤ) :
    (p * q).coeff k = ∑ j ∈ Finset.Icc (-n₁) (k + n₂), p.coeff j * q.coeff (k - j) := by
  classical
  rw [coeff_mul_eq_sum]
  set f : ℤ → ℝ := fun j => p.coeff j * q.coeff (k - j)
  have hvanish : ∀ j, j ∉ Finset.Icc (-n₁) (k + n₂) → f j = 0 := by
    intro j hj
    simp only [Finset.mem_Icc, not_and_or, not_le] at hj
    rcases hj with hj | hj
    · simp [f, hp j hj]
    · simp [f, hq (k - j) (by omega)]
  have h1 : ∑ j ∈ p.coeff.support, f j
      = ∑ j ∈ p.coeff.support ∩ Finset.Icc (-n₁) (k + n₂), f j := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro j hj hj'
    apply hvanish
    intro hI
    exact hj' (Finset.mem_inter.2 ⟨hj, hI⟩)
  have h2 : ∑ j ∈ Finset.Icc (-n₁) (k + n₂), f j
      = ∑ j ∈ p.coeff.support ∩ Finset.Icc (-n₁) (k + n₂), f j := by
    symm
    apply Finset.sum_subset Finset.inter_subset_right
    intro j hj hj'
    have : j ∉ p.coeff.support := fun hs => hj' (Finset.mem_inter.2 ⟨hs, hj⟩)
    simp [f, Finsupp.notMem_support_iff.1 this]
  exact h1.trans h2.symm

/-- eq:cumulant and eq:Cgn for `n = 2` boundaries. If the one-boundary expansions start at the
disk order `u^{+1}` (`k_B ≥ -|B| = -1`), the coefficient of `u^{-k}` in the connected two-boundary
function `F_{12} - F_1 F_2` is `f_{12,k} - ∑_{k₁ = -1}^{k+1} f_{1,k₁} f_{2,k-k₁}`; at `k = 2g` this
is `Z_{g,2}` stripped of its coupling factor. -/
theorem coeff_connected_two (p₁₂ p₁ p₂ : AddMonoidAlgebra ℝ ℤ)
    (h₁ : ∀ j < -1, p₁.coeff j = 0) (h₂ : ∀ j < -1, p₂.coeff j = 0) (k : ℤ) :
    (p₁₂ - p₁ * p₂).coeff k
      = p₁₂.coeff k - ∑ j ∈ Finset.Icc (-1) (k + 1), p₁.coeff j * p₂.coeff (k - j) := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_mul_eq_sum_Icc p₁ p₂ h₁ h₂ k]

/-- The cylinder formula below eq:cumulant:
`Z_{0,2} = f_{12,0} - f_{1,-1} f_{2,1} - f_{1,1} f_{2,-1}`. The middle term `f_{1,0} f_{2,0}` of the
convolution drops out because the one-boundary expansions have no `u^0` term (they contain only
odd powers `u^{1-2g}`); this enters as the hypothesis `h₀`. -/
theorem coeff_zero_connected_two (p₁₂ p₁ p₂ : AddMonoidAlgebra ℝ ℤ)
    (h₁ : ∀ j < -1, p₁.coeff j = 0) (h₂ : ∀ j < -1, p₂.coeff j = 0)
    (h₀ : p₁.coeff 0 * p₂.coeff 0 = 0) :
    (p₁₂ - p₁ * p₂).coeff 0
      = p₁₂.coeff 0 - p₁.coeff (-1) * p₂.coeff 1 - p₁.coeff 1 * p₂.coeff (-1) := by
  rw [coeff_connected_two p₁₂ p₁ p₂ h₁ h₂ 0]
  have hI : Finset.Icc (-1 : ℤ) (0 + 1) = {-1, 0, 1} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num
  rw [h₀]
  ring

/-- Evaluation of a truncated expansion at coupling `u ≠ 0`, `p ↦ ∑_k p_k u^{-k}`, as an algebra
homomorphism. -/
noncomputable def evalExpansion (u : ℝ) (hu : u ≠ 0) : AddMonoidAlgebra ℝ ℤ →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ ℤ
    { toFun := fun k => u ^ (-(Multiplicative.toAdd k))
      map_one' := by simp
      map_mul' := fun a b => by rw [toAdd_mul, neg_add, zpow_add₀ hu] }

theorem evalExpansion_apply (u : ℝ) (hu : u ≠ 0) (p : AddMonoidAlgebra ℝ ℤ) :
    evalExpansion u hu p = ∑ k ∈ p.coeff.support, p.coeff k * u ^ (-k) := by
  rw [evalExpansion, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  simp [smul_eq_mul]

/-- The connected combination of eq:cumulant commutes with evaluation: the function
`F_{12}(u) - F_1(u) F_2(u)` built from truncated expansions is the evaluation of
`p₁₂ - p₁ p₂`, whose coefficients are given by `coeff_connected_two`. -/
theorem evalExpansion_connected (u : ℝ) (hu : u ≠ 0) (p₁₂ p₁ p₂ : AddMonoidAlgebra ℝ ℤ) :
    evalExpansion u hu (p₁₂ - p₁ * p₂)
      = evalExpansion u hu p₁₂ - evalExpansion u hu p₁ * evalExpansion u hu p₂ := by
  rw [map_sub, map_mul]

/-! ## Window covariance (eq:windowcov) -/

/-- eq:windowcov with the weights of eq:cL: at each rank the two-boundary observable factorizes,
`F_{12,L} = x_L y_L`, yet the rank average of the product differs from the product of the
averages by the weighted covariance along the rank sequence,
`∑ c_L x_L y_L - x̄ ȳ = ∑ c_L (x_L - x̄)(y_L - ȳ)` (weights summing to one). -/
theorem weighted_sum_mul_sub_eq {ι : Type*} (s : Finset ι) (c x y : ι → ℝ)
    (hc1 : ∑ i ∈ s, c i = 1) :
    ∑ i ∈ s, c i * (x i * y i) - (∑ i ∈ s, c i * x i) * (∑ i ∈ s, c i * y i)
      = ∑ i ∈ s, c i * ((x i - ∑ j ∈ s, c j * x j) * (y i - ∑ j ∈ s, c j * y j)) := by
  set X := ∑ j ∈ s, c j * x j
  set Y := ∑ j ∈ s, c j * y j
  symm
  calc ∑ i ∈ s, c i * ((x i - X) * (y i - Y))
      = ∑ i ∈ s, (c i * (x i * y i) - Y * (c i * x i) - X * (c i * y i) + X * Y * c i) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ s, c i * (x i * y i) - Y * X - X * Y + X * Y * 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hc1]
    _ = ∑ i ∈ s, c i * (x i * y i) - X * Y := by ring

/-! ## The double trumpet (eq:cl-dtgluing, eq:doubletrumpet) -/

/-- The trumpet path integral of §2, `Z_tr(β, b) = (4πβ)^{-1/2} e^{-b²/(4β)}`. -/
noncomputable def trumpet (β b : ℝ) : ℝ :=
  (Real.sqrt (4 * π * β))⁻¹ * Real.exp (-b ^ 2 / (4 * β))

/-- The half-line Gaussian moment `∫_0^∞ b e^{-a b²} db = 1/(2a)`. -/
lemma integral_Ioi_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ b in Set.Ioi (0 : ℝ), b * Real.exp (-a * b ^ 2) = 1 / (2 * a) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := a) (by norm_num)
    (by norm_num) ha
  have e : ∫ x in Set.Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-a * x ^ (2 : ℝ))
      = ∫ b in Set.Ioi (0 : ℝ), b * Real.exp (-a * b ^ 2) := by
    simp only [Real.rpow_one, Real.rpow_two]
  rw [← e, h]
  norm_num [Real.Gamma_one, Real.rpow_neg_one]

/-- eq:cl-dtgluing and eq:doubletrumpet: gluing two trumpets along a geodesic of length `b`,
`∫_0^∞ b Z_tr(β₁,b) Z_tr(β₂,b) db = √(β₁β₂) / (2π(β₁+β₂))`. -/
theorem integral_doubleTrumpet {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) :
    ∫ b in Set.Ioi (0 : ℝ), b * trumpet β₁ b * trumpet β₂ b
      = Real.sqrt (β₁ * β₂) / (2 * π * (β₁ + β₂)) := by
  set a : ℝ := (β₁ + β₂) / (4 * β₁ * β₂) with ha
  have hapos : 0 < a := by positivity
  have hfun : ∀ b : ℝ, b * trumpet β₁ b * trumpet β₂ b
      = ((Real.sqrt (4 * π * β₁))⁻¹ * (Real.sqrt (4 * π * β₂))⁻¹)
          * (b * Real.exp (-a * b ^ 2)) := by
    intro b
    have hexp : Real.exp (-b ^ 2 / (4 * β₁)) * Real.exp (-b ^ 2 / (4 * β₂))
        = Real.exp (-a * b ^ 2) := by
      rw [← Real.exp_add, ha]
      congr 1
      field_simp
      ring
    simp only [trumpet]
    rw [← hexp]
    ring
  simp_rw [hfun]
  rw [integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq hapos]
  have hs : Real.sqrt (4 * π * β₁) * Real.sqrt (4 * π * β₂) = 4 * π * Real.sqrt (β₁ * β₂) := by
    rw [← Real.sqrt_mul (by positivity),
      show 4 * π * β₁ * (4 * π * β₂) = (4 * π) ^ 2 * (β₁ * β₂) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsq : Real.sqrt (β₁ * β₂) ^ 2 = β₁ * β₂ := Real.sq_sqrt (by positivity)
  have hpos : 0 < Real.sqrt (β₁ * β₂) := Real.sqrt_pos.2 (by positivity)
  rw [← mul_inv, hs, ha]
  field_simp
  rw [hsq]

/-! ## The ramp (eq:ramp) -/

/-- The cylinder amplitude eq:doubletrumpet continued to complex temperatures with the
principal square root, `Z_{0,2}(β₁, β₂) = (β₁β₂)^{1/2} / (2π(β₁+β₂))`. -/
noncomputable def cylinder (β₁ β₂ : ℂ) : ℂ :=
  (β₁ * β₂) ^ (1 / 2 : ℂ) / (2 * π * (β₁ + β₂))

/-- For positive real temperatures, `cylinder` is the real double-trumpet value. -/
theorem cylinder_ofReal {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) :
    cylinder β₁ β₂ = ((Real.sqrt (β₁ * β₂) / (2 * π * (β₁ + β₂)) : ℝ) : ℂ) := by
  rw [cylinder, Real.sqrt_eq_rpow, Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
  push_cast
  ring_nf

/-- Spectral-form-factor temperatures: `(β+iT)(β-iT) = β² + T²`. -/
theorem sff_temps_mul (β T : ℝ) :
    ((β : ℂ) + T * Complex.I) * ((β : ℂ) - T * Complex.I) = ((β ^ 2 + T ^ 2 : ℝ) : ℂ) := by
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Spectral-form-factor temperatures: `(β+iT) + (β-iT) = 2β`. -/
theorem sff_temps_add (β T : ℝ) :
    ((β : ℂ) + T * Complex.I) + ((β : ℂ) - T * Complex.I) = ((2 * β : ℝ) : ℂ) := by
  push_cast
  ring

/-- eq:ramp: `Z_{0,2}(β ± iT) = √(β² + T²) / (4πβ)`. -/
theorem cylinder_sff (β T : ℝ) :
    cylinder ((β : ℂ) + T * Complex.I) ((β : ℂ) - T * Complex.I)
      = ((Real.sqrt (β ^ 2 + T ^ 2) / (4 * π * β) : ℝ) : ℂ) := by
  rw [cylinder, sff_temps_mul, sff_temps_add, Real.sqrt_eq_rpow, Complex.ofReal_div,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  ring_nf

/-- The ramp is linear up to a bounded error: `|√(β²+T²)/(4πβ) - |T|/(4πβ)| ≤ 1/(4π)`. -/
theorem abs_ramp_sub_linear_le {β : ℝ} (hβ : 0 < β) (T : ℝ) :
    |Real.sqrt (β ^ 2 + T ^ 2) / (4 * π * β) - |T| / (4 * π * β)| ≤ 1 / (4 * π) := by
  have hlow : |T| ≤ Real.sqrt (β ^ 2 + T ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hup : Real.sqrt (β ^ 2 + T ^ 2) ≤ β + |T| := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs T, abs_nonneg T]
  rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

/-- eq:ramp, linear growth: `Z_{0,2}(β ± iT) / (|T|/(4πβ)) → 1` as `|T| → ∞`. -/
theorem tendsto_ramp_div_linear {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun T : ℝ => (Real.sqrt (β ^ 2 + T ^ 2) / (4 * π * β)) / (|T| / (4 * π * β)))
      (Filter.comap (fun T : ℝ => |T|) Filter.atTop) (nhds 1) := by
  have hc : (0 : ℝ) < 4 * π * β := by positivity
  have hpos : ∀ᶠ T in Filter.comap (fun T : ℝ => |T|) Filter.atTop, 0 < |T| :=
    Filter.tendsto_comap.eventually (Filter.eventually_gt_atTop 0)
  have hup : Filter.Tendsto (fun T : ℝ => 1 + β / |T|)
      (Filter.comap (fun T : ℝ => |T|) Filter.atTop) (nhds 1) := by
    have h := ((tendsto_const_nhds (x := β)).div_atTop
      (Filter.tendsto_comap (f := fun T : ℝ => |T|) (x := Filter.atTop))).const_add 1
    rwa [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hpos] with T hT
    rw [div_div_div_cancel_right₀ hc.ne', le_div_iff₀ hT, one_mul, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · filter_upwards [hpos] with T hT
    rw [div_div_div_cancel_right₀ hc.ne', div_le_iff₀ hT, add_mul, one_mul,
      div_mul_cancel₀ _ hT.ne']
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs T, abs_nonneg T]

/-! ## The ramp from gluing at complex temperature -/

/-- The trumpet at complex inverse temperature, `Z_tr(β, b) = (4πβ)^{-1/2} e^{-b²/(4β)}`
(principal branch of the square root). -/
noncomputable def trumpetC (β : ℂ) (b : ℝ) : ℂ :=
  (4 * π * β) ^ (-(1 / 2 : ℂ)) * Complex.exp (-(b : ℂ) ^ 2 / (4 * β))

/-- The trumpet prefactors at `β ± iT` multiply to `1/|4π(β+iT)| = 1/(4π√(β²+T²))`. -/
lemma trumpetC_prefactor_sff {β : ℝ} (hβ : 0 < β) (T : ℝ) :
    (4 * π * ((β : ℂ) + T * Complex.I)) ^ (-(1 / 2 : ℂ))
        * (4 * π * ((β : ℂ) - T * Complex.I)) ^ (-(1 / 2 : ℂ))
      = (((4 * π * Real.sqrt (β ^ 2 + T ^ 2))⁻¹ : ℝ) : ℂ) := by
  set z : ℂ := 4 * π * ((β : ℂ) + T * Complex.I) with hz
  have hconj : 4 * π * ((β : ℂ) - T * Complex.I) = (starRingEnd ℂ) z := by
    simp only [hz, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  have hre : z.re = 4 * π * β := by simp [hz]
  have him : z.im = 4 * π * T := by simp [hz]
  have hrepos : 0 < z.re := by rw [hre]; positivity
  have hz0 : z ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hrepos; exact lt_irrefl _ hrepos
  have harg : z.arg ≠ π := by
    rw [Ne, Complex.arg_eq_pi_iff]; intro h; linarith [h.1]
  have hn : (starRingEnd ℂ) (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
    simp [map_neg, map_ofNat]
  have hnorm : ‖z‖ = 4 * π * Real.sqrt (β ^ 2 + T ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him,
      show (4 * π * β) ^ 2 + (4 * π * T) ^ 2 = (4 * π) ^ 2 * (β ^ 2 + T ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hconj, Complex.conj_cpow z _ harg, hn, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.norm_cpow_of_ne_zero hz0]
  have hre' : (-(1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
  have him' : (-(1 / 2 : ℂ)).im = 0 := by norm_num
  rw [hre', him', mul_zero, Real.exp_zero, div_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _), hnorm]
  norm_num [Real.rpow_neg_one]

/-- The Gaussian factors at `β ± iT` combine into a real Gaussian of width
`(β²+T²)/β`: `e^{-b²/(4(β+iT))} e^{-b²/(4(β-iT))} = e^{-β b²/(2(β²+T²))}`. -/
lemma trumpetC_exp_sff {β : ℝ} (hβ : 0 < β) (T b : ℝ) :
    Complex.exp (-(b : ℂ) ^ 2 / (4 * ((β : ℂ) + T * Complex.I)))
        * Complex.exp (-(b : ℂ) ^ 2 / (4 * ((β : ℂ) - T * Complex.I)))
      = ((Real.exp (-(β / (2 * (β ^ 2 + T ^ 2))) * b ^ 2) : ℝ) : ℂ) := by
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  have h1 : (β : ℂ) + T * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (β : ℂ) - T * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hD : ((β : ℂ) ^ 2 + (T : ℂ) ^ 2) ≠ 0 := by
    have : (β ^ 2 + T ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  calc -(b : ℂ) ^ 2 / (4 * ((β : ℂ) + T * Complex.I))
        + -(b : ℂ) ^ 2 / (4 * ((β : ℂ) - T * Complex.I))
      = -(b : ℂ) ^ 2 * (((β : ℂ) + T * Complex.I) + ((β : ℂ) - T * Complex.I))
          / (4 * (((β : ℂ) + T * Complex.I) * ((β : ℂ) - T * Complex.I))) := by
        field_simp
        ring
    _ = -(b : ℂ) ^ 2 * ((2 * β : ℝ) : ℂ) / (4 * ((β ^ 2 + T ^ 2 : ℝ) : ℂ)) := by
        rw [sff_temps_add, sff_temps_mul]
    _ = ((-(β / (2 * (β ^ 2 + T ^ 2))) * b ^ 2 : ℝ) : ℂ) := by
        push_cast
        field_simp
        ring

/-- eq:ramp derived directly from trumpet gluing at complex temperatures `β ± iT`:
`∫_0^∞ b Z_tr(β+iT, b) Z_tr(β-iT, b) db = √(β²+T²)/(4πβ)`, which equals the continued cylinder
amplitude `cylinder (β+iT) (β-iT)` (see `cylinder_sff`). -/
theorem integral_doubleTrumpet_sff {β : ℝ} (hβ : 0 < β) (T : ℝ) :
    ∫ b in Set.Ioi (0 : ℝ),
        (b : ℂ) * trumpetC ((β : ℂ) + T * Complex.I) b * trumpetC ((β : ℂ) - T * Complex.I) b
      = ((Real.sqrt (β ^ 2 + T ^ 2) / (4 * π * β) : ℝ) : ℂ) := by
  set a : ℝ := β / (2 * (β ^ 2 + T ^ 2)) with ha
  have hD : 0 < β ^ 2 + T ^ 2 := by positivity
  have hapos : 0 < a := by positivity
  set C : ℝ := (4 * π * Real.sqrt (β ^ 2 + T ^ 2))⁻¹ with hC
  have hfun : ∀ b : ℝ,
      (b : ℂ) * trumpetC ((β : ℂ) + T * Complex.I) b * trumpetC ((β : ℂ) - T * Complex.I) b
        = ((C * (b * Real.exp (-a * b ^ 2)) : ℝ) : ℂ) := by
    intro b
    simp only [trumpetC]
    rw [hC, ha]
    rw [show ∀ x p₁ e₁ p₂ e₂ : ℂ, x * (p₁ * e₁) * (p₂ * e₂) = (p₁ * p₂) * (x * (e₁ * e₂)) by
        intros; ring,
      trumpetC_prefactor_sff hβ T, trumpetC_exp_sff hβ T b]
    push_cast
    ring
  simp_rw [hfun]
  rw [integral_complex_ofReal, integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq hapos]
  congr 1
  have hs : 0 < Real.sqrt (β ^ 2 + T ^ 2) := Real.sqrt_pos.2 hD
  have hsq : Real.sqrt (β ^ 2 + T ^ 2) ^ 2 = β ^ 2 + T ^ 2 := Real.sq_sqrt hD.le
  rw [hC, ha]
  field_simp
  rw [hsq]

/-- eq:ramp, consistency of the two routes: gluing trumpets at `β ± iT` reproduces the analytic
continuation of the real double trumpet. -/
theorem integral_doubleTrumpet_sff_eq_cylinder {β : ℝ} (hβ : 0 < β) (T : ℝ) :
    ∫ b in Set.Ioi (0 : ℝ),
        (b : ℂ) * trumpetC ((β : ℂ) + T * Complex.I) b * trumpetC ((β : ℂ) - T * Complex.I) b
      = cylinder ((β : ℂ) + T * Complex.I) ((β : ℂ) - T * Complex.I) := by
  rw [integral_doubleTrumpet_sff hβ T, cylinder_sff]

end MellinAveraging.RankAverage

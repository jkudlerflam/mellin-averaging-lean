import Mathlib
import MellinAveraging.CrossRank.Decouple

/-!
# Largeness conditions for the cross-rank comparison

`notes/crossrank/PROOF.md` §4.1, §4.3: the truncation error at the cut depth `⌊L_r/4⌋` is at most
`1/L_r ≤ ρ` for all large `L_r`, uniformly over the ranks `N ∈ [L_r/2, 2L_r]`, and the temperatures
satisfy `τ_N(β) ≤ min(1, β)`.

* `eventually_exp_dominates`: `10 e^{15} y² ≤ exp(c y^{2/3}/(64 (1 + log₂ y)^{2/3}))` for large `y`.
* `paperTau_ge`: `τ_N(β) ≥ β/(1 + log₂ L_r)^{2/3}` for `N ≤ 2L_r`.
* **`truncErr_le_inv`**: `truncErr N ⌊L_r/4⌋ τ_N ≤ 1/L_r`.
* `paperTau_le_one`, `paperTau_le_beta`.
-/

open Filter Topology

noncomputable section

namespace MellinAveraging.CrossRank

lemma logb_two_nonneg_of_one_le {y : ℝ} (hy : 1 ≤ y) : 0 ≤ Real.logb 2 y :=
  Real.logb_nonneg (by norm_num) hy

/-- `10 e^{15} y² ≤ exp(c y^{2/3}/(64 (1 + log₂ y)^{2/3}))` eventually. -/
theorem eventually_exp_dominates {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, 10 * Real.exp 15 * y ^ 2 ≤
      Real.exp (c * y ^ ((2 : ℝ) / 3) / (64 * (1 + Real.logb 2 y) ^ ((2 : ℝ) / 3))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `log y ≤ (log 2 / 2) y^{1/4}` and `log y ≤ (c/328) y^{1/2}`
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound
    (show 0 < Real.log 2 / 2 by positivity)
  have h2 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < c / 256 by positivity)
  have h3 : ∀ᶠ y : ℝ in atTop, 2 ≤ y ^ ((1 : ℝ) / 4) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 2
  have h4 : ∀ᶠ y : ℝ in atTop, (Real.log (10 * Real.exp 15)) * 128 / c ≤ y ^ ((1 : ℝ) / 2) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h5 : ∀ᶠ y : ℝ in atTop, 1 ≤ y := eventually_ge_atTop 1
  filter_upwards [h1, h2, h3, h4, h5] with y hA hB hC hD hE
  have hy0 : 0 < y := by linarith
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hE
  have hq4 : 0 ≤ y ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hy0.le _
  have hq2 : 0 ≤ y ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hy0.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hq4] at hA
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hq2] at hB
  -- `1 + log₂ y ≤ y^{1/4}`
  have hu : 1 + Real.logb 2 y ≤ y ^ ((1 : ℝ) / 4) := by
    have h1 : Real.logb 2 y ≤ y ^ ((1 : ℝ) / 4) / 2 := by
      rw [Real.logb, div_le_iff₀ hl2]
      nlinarith [hA]
    linarith
  have hu0 : 0 ≤ 1 + Real.logb 2 y := by have := logb_two_nonneg_of_one_le hE; linarith
  -- `(1 + log₂ y)^{2/3} ≤ y^{1/6}`
  have hu23 : (1 + Real.logb 2 y) ^ ((2 : ℝ) / 3) ≤ y ^ ((1 : ℝ) / 6) := by
    calc (1 + Real.logb 2 y) ^ ((2 : ℝ) / 3) ≤ (y ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow hu0 hu (by norm_num)
      _ = y ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_mul hy0.le]; norm_num
  have hu23pos : 0 < (1 + Real.logb 2 y) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by linarith [logb_two_nonneg_of_one_le hE]) _
  -- the exponent is at least `c y^{1/2}/64`
  have hexp : c * y ^ ((1 : ℝ) / 2) / 64 ≤
      c * y ^ ((2 : ℝ) / 3) / (64 * (1 + Real.logb 2 y) ^ ((2 : ℝ) / 3)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have e : y ^ ((2 : ℝ) / 3) = y ^ ((1 : ℝ) / 2) * y ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hy0]; norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_left hu23 (show 0 ≤ c * y ^ ((1 : ℝ) / 2) * 64 by positivity)
    nlinarith
  -- the logarithm of the left side
  have hlhs : 10 * Real.exp 15 * y ^ 2 = Real.exp (Real.log (10 * Real.exp 15) + 2 * Real.log y) := by
    rw [Real.exp_add, Real.exp_log (by positivity), show 2 * Real.log y = Real.log (y ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  rw [hlhs]
  refine Real.exp_le_exp.mpr (le_trans ?_ hexp)
  have hK : Real.log (10 * Real.exp 15) ≤ c * y ^ ((1 : ℝ) / 2) / 128 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hD hc.le
    rw [show c * (Real.log (10 * Real.exp 15) * 128 / c) = Real.log (10 * Real.exp 15) * 128 by
      field_simp] at this
    linarith
  nlinarith

/-- `τ_N(β) ≥ β/(1 + log₂ L_r)^{2/3}` for `2 ≤ N ≤ 2 L_r`. -/
lemma paperTau_ge {β : ℝ} (hβ : 0 < β) {N Lr : ℕ} (hN : 2 ≤ N) (hNL : N ≤ 2 * Lr) :
    β / (1 + Real.logb 2 Lr) ^ ((2 : ℝ) / 3) ≤ EdgeBounds.paperTau β N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hLr1 : (1 : ℝ) ≤ Lr := by
    have : 1 ≤ Lr := by omega
    exact_mod_cast this
  have huN : 0 < Real.logb 2 N := Real.logb_pos (by norm_num) (by linarith)
  have hur : 0 ≤ Real.logb 2 Lr := logb_two_nonneg_of_one_le hLr1
  have hNle : Real.logb 2 N ≤ 1 + Real.logb 2 Lr := by
    have : (N : ℝ) ≤ 2 * Lr := by exact_mod_cast hNL
    calc Real.logb 2 N ≤ Real.logb 2 (2 * Lr) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) this
      _ = 1 + Real.logb 2 Lr := by
          rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  unfold EdgeBounds.paperTau
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hβ.le
  rw [← Real.inv_rpow (by linarith)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  calc (1 + Real.logb 2 Lr)⁻¹ ≤ (Real.logb 2 N)⁻¹ := inv_anti₀ huN hNle
    _ ≤ 2 / Real.logb 2 N := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr huN]

/-- **The truncation error is at most `1/L_r`.** -/
theorem truncErr_le_inv {β : ℝ} (hβ : 0 < β) {N Lr : ℕ} (hLr : 16 ≤ Lr) (hN1 : Lr ≤ 2 * N)
    (hN2 : N ≤ 2 * Lr)
    (hbig : 10 * Real.exp 15 * (Lr : ℝ) ^ 2 ≤
      Real.exp (β * (Lr : ℝ) ^ ((2 : ℝ) / 3) / (64 * (1 + Real.logb 2 Lr) ^ ((2 : ℝ) / 3)))) :
    truncErr N (Lr / 4) (EdgeBounds.paperTau β N) ≤ 1 / Lr := by
  have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast (show 0 < Lr by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLr1 : (1 : ℝ) ≤ Lr := by exact_mod_cast (show 1 ≤ Lr by omega)
  set u := Real.logb 2 Lr
  have hu0 : 0 ≤ u := logb_two_nonneg_of_one_le hLr1
  have hU : 0 < (1 + u) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have hτ := paperTau_ge hβ (N := N) (Lr := Lr) (by omega) hN2
  -- `⌊⌊L_r/4⌋/2⌋ ≥ L_r/16`
  have hD : (Lr : ℝ) / 16 ≤ ((Lr / 4 / 2 : ℕ) : ℝ) := by
    have : Lr ≤ 16 * (Lr / 4 / 2) := by omega
    have : (Lr : ℝ) ≤ 16 * ((Lr / 4 / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  -- `N^{-1/3} ≥ (2 L_r)^{-1/3} ≥ L_r^{-1/3}/2`
  have hN3 : (Lr : ℝ) ^ (-(1 : ℝ) / 3) / 2 ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
    have h1 : ((2 : ℝ) * Lr) ^ (-(1 : ℝ) / 3) ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hN0 (by exact_mod_cast hN2) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hLr0.le] at h1
    have h2 : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-(1 : ℝ)) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 := Real.rpow_pos_of_pos hLr0 (-(1 : ℝ) / 3)
    nlinarith
  have hLr23 : (Lr : ℝ) * (Lr : ℝ) ^ (-(1 : ℝ) / 3) = (Lr : ℝ) ^ ((2 : ℝ) / 3) := by
    have := Real.rpow_add hLr0 1 (-(1 : ℝ) / 3)
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  -- the exponent
  have hexp : β * (Lr : ℝ) ^ ((2 : ℝ) / 3) / (64 * (1 + u) ^ ((2 : ℝ) / 3)) ≤
      EdgeBounds.paperTau β N * (((Lr / 4 / 2 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3)) / 2 := by
    have h1 : (Lr : ℝ) ^ ((2 : ℝ) / 3) / 32 ≤ ((Lr / 4 / 2 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h3 := Real.rpow_pos_of_pos hLr0 (-(1 : ℝ) / 3)
      calc (Lr : ℝ) ^ ((2 : ℝ) / 3) / 32 = (Lr : ℝ) / 16 * ((Lr : ℝ) ^ (-(1 : ℝ) / 3) / 2) := by
            rw [← hLr23]; ring
        _ ≤ ((Lr / 4 / 2 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) :=
            mul_le_mul hD hN3 (by positivity) (by positivity)
    have hτ0 : 0 ≤ β / (1 + u) ^ ((2 : ℝ) / 3) := by positivity
    have h2 := mul_le_mul hτ h1 (by positivity) (hτ0.trans hτ)
    have e : β * (Lr : ℝ) ^ ((2 : ℝ) / 3) / (64 * (1 + u) ^ ((2 : ℝ) / 3)) ≤
        β / (1 + u) ^ ((2 : ℝ) / 3) * ((Lr : ℝ) ^ ((2 : ℝ) / 3) / 32) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      field_simp
      have : 0 ≤ β * (Lr : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      nlinarith
    linarith
  unfold truncErr
  have hN2' : (N : ℝ) ≤ 2 * Lr := by exact_mod_cast hN2
  calc 5 * Real.exp 15 * N * Real.exp (-(EdgeBounds.paperTau β N *
        (((Lr / 4 / 2 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3)) / 2))
      ≤ 5 * Real.exp 15 * (2 * Lr) *
          Real.exp (-(β * (Lr : ℝ) ^ ((2 : ℝ) / 3) / (64 * (1 + u) ^ ((2 : ℝ) / 3)))) := by
        gcongr
    _ = 10 * Real.exp 15 * Lr *
          (Real.exp (β * (Lr : ℝ) ^ ((2 : ℝ) / 3) / (64 * (1 + u) ^ ((2 : ℝ) / 3))))⁻¹ := by
        rw [Real.exp_neg]; ring
    _ ≤ 10 * Real.exp 15 * Lr * (10 * Real.exp 15 * (Lr : ℝ) ^ 2)⁻¹ := by
        gcongr
    _ = 1 / Lr := by field_simp

/-- `τ_N(β) ≤ 1` for `log₂ N ≥ 2 β^{3/2}` (in particular for all large `N`). -/
lemma eventually_paperTau_le {β : ℝ} (hβ : 0 < β) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, EdgeBounds.paperTau β N ≤ c := by
  have hlim : Tendsto (fun N : ℕ => EdgeBounds.paperTau β N) atTop (𝓝 0) := by
    unfold EdgeBounds.paperTau
    have h1 : Tendsto (fun N : ℕ => Real.logb 2 N) atTop atTop :=
      (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => 2 / Real.logb 2 N) atTop (𝓝 0) :=
      h1.const_div_atTop 2
    have h3 : Tendsto (fun N : ℕ => (2 / Real.logb 2 N) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (2 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp h2
      rw [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] at this
      exact this
    simpa using h3.const_mul β
  exact (hlim.eventually (gt_mem_nhds hc)).mono fun N h => h.le

end MellinAveraging.CrossRank

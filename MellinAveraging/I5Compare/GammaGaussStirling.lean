import MellinAveraging.I5Compare.CouplingDefs

/-!
# Stirling bounds and the Gamma/Gauss density comparison

Helper file for `GammaGauss.lean`.

* `log_stirlingSeq_sub_log_sqrt_pi_le`: Robbins' telescoped bound `log s(n) - log √π ≤ 1/(12 n)`.
* `log_Gamma_nat_bounds`: for `J ≥ 1`,
  `(J - 1/2) log J - J + log(2π)/2 ≤ log Γ(J) ≤ (J - 1/2) log J - J + log(2π)/2 + 1/(12 J)`.
* `gammaPDF_mul_le_gaussPDF`, `gaussPDF_le_gammaPDF_mul`: pointwise comparison of the pushed-forward
  Gamma density `g_J(y) d` with the standard normal density `φ(t)` through the explicit quantity
  `Λ = (J-1) log y - y + log d - (J - 1/2) log J + J + t²/2`
  (`Λ ≤ 0 ⇒ g_J(y) d ≤ φ(t)`, `Λ ≥ 1/(12 J) ⇒ φ(t) ≤ g_J(y) d`).
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace MellinAveraging.I5Compare

/-- Robbins' telescoped Stirling bound: `log s(n) - log √π ≤ 1/(12 n)`. -/
lemma log_stirlingSeq_sub_log_sqrt_pi_le (n : ℕ) (hn : n ≠ 0) :
    Real.log (Stirling.stirlingSeq n) - Real.log (√π) ≤ 1 / (12 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have key : ∀ k : ℕ, Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (k + n))
      ≤ 1 / (12 * (n : ℝ)) - 1 / (12 * ((k : ℝ) + n)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := Stirling.log_stirlingSeq_sdiff_le (k + n)
      rw [show k + 1 + n = k + n + 1 by omega]
      have hkn : (0 : ℝ) < (k : ℝ) + n := by positivity
      have e : (1 : ℝ) / (12 * ((k : ℝ) + n) * ((k : ℝ) + n + 1)) =
          1 / (12 * ((k : ℝ) + n)) - 1 / (12 * ((k : ℝ) + 1 + n)) := by
        field_simp; ring
      push_cast at h ⊢
      linarith
  have hpi : (0 : ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
  have hlim : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq (k + n))) atTop
      (𝓝 (Real.log √π)) :=
    ((Real.continuousAt_log hpi.ne').tendsto).comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n))
  refine le_of_tendsto' ((tendsto_const_nhds
    (x := Real.log (Stirling.stirlingSeq n))).sub hlim) (fun k => ?_)
  have h1 := key k
  have h2 : (0 : ℝ) ≤ 1 / (12 * ((k : ℝ) + n)) := by positivity
  linarith

/-- Two-sided Stirling bound for `log Γ(J)`, `J ≥ 1` a natural number. -/
lemma log_Gamma_nat_bounds (J : ℕ) (hJ : 1 ≤ J) :
    ((J : ℝ) - 1 / 2) * Real.log J - J + Real.log (2 * π) / 2 ≤ Real.log (Real.Gamma J) ∧
    Real.log (Real.Gamma J) ≤
      ((J : ℝ) - 1 / 2) * Real.log J - J + Real.log (2 * π) / 2 + 1 / (12 * J) := by
  obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := ⟨J - 1, by omega⟩
  have hG : Real.Gamma ((m + 1 : ℕ) : ℝ) = (Nat.factorial m : ℝ) := by
    rw [Nat.cast_add_one]; exact Real.Gamma_nat_eq_factorial m
  have hf := Stirling.log_stirlingSeq_formula (m + 1)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfact : Real.log ((Nat.factorial (m + 1) : ℕ) : ℝ) = Real.log ((m : ℝ) + 1) + Real.log (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast; ring
  have hlog2 : Real.log (2 * ((m : ℝ) + 1)) = Real.log 2 + Real.log ((m : ℝ) + 1) :=
    Real.log_mul (by norm_num) hm.ne'
  have hlogdiv : Real.log (((m : ℝ) + 1) / Real.exp 1) = Real.log ((m : ℝ) + 1) - 1 := by
    rw [Real.log_div hm.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hpi : Real.log (2 * π) = Real.log 2 + Real.log π := Real.log_mul (by norm_num) Real.pi_pos.ne'
  have hsqrt : Real.log √π = Real.log π / 2 := Real.log_sqrt Real.pi_pos.le
  have hlow := Stirling.sqrt_pi_le_stirlingSeq (Nat.succ_ne_zero m)
  have hlow' : Real.log √π ≤ Real.log (Stirling.stirlingSeq (m + 1)) :=
    Real.log_le_log (Real.sqrt_pos.2 Real.pi_pos) hlow
  have hup := log_stirlingSeq_sub_log_sqrt_pi_le (m + 1) (Nat.succ_ne_zero m)
  rw [hG]
  push_cast at hf hfact hlog2 hlogdiv hup ⊢
  rw [hfact, hlog2, hlogdiv] at hf
  constructor <;> nlinarith

/-- `log g_J(y)` for the `Gamma(J, 1)` density, `y > 0`. -/
lemma log_gammaPDFReal_nat {J : ℕ} (hJ : 1 ≤ J) {y : ℝ} (hy : 0 < y) :
    Real.log (gammaPDFReal J 1 y) = ((J : ℝ) - 1) * Real.log y - y - Real.log (Real.Gamma J) := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hG : 0 < Real.Gamma J := Real.Gamma_pos_of_pos hJ'
  simp only [gammaPDFReal, hy.le, ↓reduceIte]
  rw [Real.one_rpow,
    Real.log_mul (mul_ne_zero (div_pos one_pos hG).ne' (Real.rpow_pos_of_pos hy _).ne')
      (Real.exp_pos _).ne',
    Real.log_mul (div_pos one_pos hG).ne' (Real.rpow_pos_of_pos hy _).ne',
    Real.log_div one_ne_zero hG.ne', Real.log_one, Real.log_rpow hy, Real.log_exp]
  ring

/-- `log φ(t)` for the standard normal density. -/
lemma log_gaussianPDFReal_std (t : ℝ) :
    Real.log (gaussianPDFReal 0 1 t) = -Real.log (2 * π) / 2 - t ^ 2 / 2 := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_exp]
  ring

/-- If `Λ ≤ 0` then `g_J(y) d ≤ φ(t)`. -/
lemma gammaPDF_mul_le_gaussPDF {J : ℕ} (hJ : 1 ≤ J) {y d t : ℝ} (hy : 0 < y) (hd : 0 < d)
    (h : ((J : ℝ) - 1) * Real.log y - y + Real.log d - ((J : ℝ) - 1 / 2) * Real.log J + J
      + t ^ 2 / 2 ≤ 0) :
    gammaPDFReal J 1 y * d ≤ gaussianPDFReal 0 1 t := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h1 : 0 < gammaPDFReal J 1 y := gammaPDFReal_pos hJ' one_pos hy
  rw [← Real.log_le_log_iff (mul_pos h1 hd) (gaussianPDFReal_pos _ _ _ one_ne_zero),
    Real.log_mul h1.ne' hd.ne', log_gammaPDFReal_nat hJ hy, log_gaussianPDFReal_std]
  have := (log_Gamma_nat_bounds J hJ).1
  linarith

/-- If `Λ ≥ 1/(12 J)` then `φ(t) ≤ g_J(y) d`. -/
lemma gaussPDF_le_gammaPDF_mul {J : ℕ} (hJ : 1 ≤ J) {y d t : ℝ} (hy : 0 < y) (hd : 0 < d)
    (h : 1 / (12 * (J : ℝ)) ≤ ((J : ℝ) - 1) * Real.log y - y + Real.log d
      - ((J : ℝ) - 1 / 2) * Real.log J + J + t ^ 2 / 2) :
    gaussianPDFReal 0 1 t ≤ gammaPDFReal J 1 y * d := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h1 : 0 < gammaPDFReal J 1 y := gammaPDFReal_pos hJ' one_pos hy
  rw [← Real.log_le_log_iff (gaussianPDFReal_pos _ _ _ one_ne_zero) (mul_pos h1 hd),
    Real.log_mul h1.ne' hd.ne', log_gammaPDFReal_nat hJ hy, log_gaussianPDFReal_std]
  have := (log_Gamma_nat_bounds J hJ).2
  linarith

end MellinAveraging.I5Compare

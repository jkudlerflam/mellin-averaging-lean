import Mathlib
import MellinAveraging.PrimeNoise
import MellinAveraging.Literature.NumberTheory

/-!
# The explicit prime number theorem of Johnston–Yang (band-limited vs white noise, §3)

Literature input: D. R. Johnston and A. Yang, *Some explicit estimates for the error term in the
prime number theorem*, arXiv:2204.01980, Corollary 1.2 with Table 1 (row `X = log 2`):
`|θ(x) - x| ≤ A₁ x (log x)^{1.515} exp(-0.8274 √(log x))` for `x ≥ 2`, with `A₁ = 9.39`; we
state it with `A₁ = 9.40` (one unit of rounding in the last digit).

Consequences proved here:
* `pntErrorTerm_jy`: the explicit bound `PrimeNoise.PNTErrorTerm jyK (4/5)` with the explicit
  constant `jyK = 9.40 (1 + 24/0.0274⁴)` (absorb `(log x)^{1.515} ≤ (1 + 24/0.0274⁴) e^{0.0274√log x}`);
* `pntErrorTerm_of_johnstonYang`: `∃ K, PNTErrorTerm K (4/5)`;
* `pntExplicitExponent_of_johnstonYang`: cross-check, it implies the project's literature input
  `Literature.PNTExplicitExponent` (exponent `1/5`).

Labels: `notes/band_white/PROOF.md` §3.
-/

open Real

noncomputable section

namespace MellinAveraging.BandWhite

/-- Johnston–Yang (arXiv:2204.01980, Cor. 1.2 with Table 1, row X = log 2; A₁ = A + 0.01 = 9.40). -/
def PNTJohnstonYang : Prop := ∀ x : ℝ, 2 ≤ x →
  |Chebyshev.theta x - x| ≤ 9.40 * x * Real.log x ^ (1.515 : ℝ) * Real.exp (-0.8274 * Real.sqrt (Real.log x))

/-- The explicit constant: `jyK = 9.40 (1 + 24/0.0274⁴)`. -/
def jyK : ℝ := 9.40 * (1 + 24 / 0.0274 ^ 4)

lemma jyK_nonneg : 0 ≤ jyK := by unfold jyK; positivity

/-- `s^{3.03} ≤ (1 + 24/0.0274⁴) e^{0.0274 s}` for `s ≥ 0`. -/
lemma rpow_303_le_exp {s : ℝ} (hs : 0 ≤ s) :
    s ^ (3.03 : ℝ) ≤ (1 + 24 / 0.0274 ^ 4) * Real.exp (0.0274 * s) := by
  have h1 : s ^ (3.03 : ℝ) ≤ 1 + s ^ 4 := by
    rcases le_or_gt s 1 with h | h
    · have : s ^ (3.03 : ℝ) ≤ 1 := Real.rpow_le_one hs h (by norm_num)
      have : 0 ≤ s ^ 4 := by positivity
      linarith
    · have : s ^ (3.03 : ℝ) ≤ s ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      linarith
  have h2 : (0.0274 * s) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (0.0274 * s) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 4
  have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4, mul_pow, div_le_iff₀ (by norm_num)] at h2
  have he : 1 ≤ Real.exp (0.0274 * s) := Real.one_le_exp (by positivity)
  have h5 : s ^ 4 ≤ 24 / 0.0274 ^ 4 * Real.exp (0.0274 * s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    nlinarith
  nlinarith

/-- **Johnston–Yang in the project's form**, with an explicit constant:
`PNTErrorTerm jyK (4/5)`. -/
theorem pntErrorTerm_jy (h : PNTJohnstonYang) : PrimeNoise.PNTErrorTerm jyK (4 / 5) := by
  intro x hx
  refine le_trans (h x hx) ?_
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set s := Real.sqrt (Real.log x) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hls : Real.log x = s ^ 2 := (Real.sq_sqrt hlog).symm
  have hpow : Real.log x ^ (1.515 : ℝ) = s ^ (3.03 : ℝ) := by
    rw [hls, ← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  rw [hpow]
  have hb := rpow_303_le_exp hs0
  have hexp : Real.exp (0.0274 * s) * Real.exp (-0.8274 * s) = Real.exp (-(4 / 5) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 9.40 * x * s ^ (3.03 : ℝ) * Real.exp (-0.8274 * s)
      ≤ 9.40 * x * ((1 + 24 / 0.0274 ^ 4) * Real.exp (0.0274 * s)) * Real.exp (-0.8274 * s) := by
        gcongr
    _ = jyK * x * (Real.exp (0.0274 * s) * Real.exp (-0.8274 * s)) := by unfold jyK; ring
    _ = jyK * x * Real.exp (-(4 / 5) * s) := by rw [hexp]

/-- **Johnston–Yang gives the PNT error term with exponent `4/5`.** -/
theorem pntErrorTerm_of_johnstonYang (h : PNTJohnstonYang) : ∃ K, PrimeNoise.PNTErrorTerm K (4/5) :=
  ⟨jyK, pntErrorTerm_jy h⟩

/-- Cross-check: Johnston–Yang implies the project's literature input
`Literature.PNTExplicitExponent` (exponent `1/5`). -/
theorem pntExplicitExponent_of_johnstonYang (h : PNTJohnstonYang) :
    Literature.PNTExplicitExponent := by
  refine ⟨jyK, fun x hx => le_trans (pntErrorTerm_jy h x hx) ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hs : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  have : Real.exp (-(4 / 5) * Real.sqrt (Real.log x))
      ≤ Real.exp (-(1 / 5) * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hK := jyK_nonneg
  exact mul_le_mul_of_nonneg_left this (by positivity)

end MellinAveraging.BandWhite

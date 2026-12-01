import MellinAveraging.Hermite.Conventions
import MellinAveraging.HermiteBounds.Uniform

/-!
# The Hermite bounds in the paper's GUE normalisation

The paper's functions are `φ_j(X) = He_j(X) e^{-X²/4} / ((2π)^{1/4} √(j!)) = 2^{-1/4} ψ_j(X/√2)`
(`gueHermiteFun_eq`). The turning point `X = √2 · √(2j+1) = √(4j+2)` is the GUE edge `≈ 2√j`.

* `abs_gueHermiteFun_le`: `|φ_j(X)| ≤ 2^{-1/4} √7 (2j+1)^{-1/12}`;
* `abs_gueHermiteFun_le_nat`: `|φ_j(X)| ≤ √7 j^{-1/12}` for `j ≥ 1` (the bound the paper cites
  from Krasikov 2004, with an explicit constant);
* `abs_gueHermiteFun_le_turning`: `|φ_j(X)| ≤ |φ_j(√(4j+2))|` for `|X| ≥ √(4j+2)`;
* `abs_gueHermiteFun_le_airy_decay`: for `X ≥ √2 a`, `a = √(2j+1)`,
  `|φ_j(X)| ≤ |φ_j(√2 a)| exp(-(2/3) √(2a) (X/√2 - a)^{3/2})`.
-/

open Real

noncomputable section

namespace MellinAveraging.HermiteBounds

open MellinAveraging.Hermite

theorem two_rpow_neg_quarter_pos : (0 : ℝ) < 2 ^ (-(1 / 4 : ℝ)) := by positivity

theorem two_rpow_neg_quarter_le_one : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)

/-- `|φ_j(X)| ≤ 2^{-1/4} √7 (2j+1)^{-1/12}` for all `j`, `X`. -/
theorem abs_gueHermiteFun_le (j : ℕ) (X : ℝ) :
    |gueHermiteFun j X| ≤ 2 ^ (-(1 / 4 : ℝ)) * (√7 * (2 * (j : ℝ) + 1) ^ (-(1 / 12 : ℝ))) := by
  rw [gueHermiteFun_eq, abs_mul, abs_of_pos two_rpow_neg_quarter_pos]
  exact mul_le_mul_of_nonneg_left (abs_hermiteFun_le j _) two_rpow_neg_quarter_pos.le

/-- **Krasikov-type bound in the paper's normalisation**: `|φ_j(X)| ≤ √7 j^{-1/12}`, `j ≥ 1`. -/
theorem abs_gueHermiteFun_le_nat {j : ℕ} (hj : 1 ≤ j) (X : ℝ) :
    |gueHermiteFun j X| ≤ √7 * (j : ℝ) ^ (-(1 / 12 : ℝ)) := by
  rw [gueHermiteFun_eq, abs_mul, abs_of_pos two_rpow_neg_quarter_pos]
  calc 2 ^ (-(1 / 4 : ℝ)) * |hermiteFun j (X / √2)| ≤ 1 * (√7 * (j : ℝ) ^ (-(1 / 12 : ℝ))) :=
        mul_le_mul two_rpow_neg_quarter_le_one (abs_hermiteFun_le_nat hj _) (abs_nonneg _)
          zero_le_one
    _ = √7 * (j : ℝ) ^ (-(1 / 12 : ℝ)) := one_mul _

/-- Beyond the turning point `√2 · √(2j+1)` the function `|φ_j|` is bounded by its value there. -/
theorem abs_gueHermiteFun_le_turning (j : ℕ) {X : ℝ} (hX : √2 * turningPoint j ≤ |X|) :
    |gueHermiteFun j X| ≤ |gueHermiteFun j (√2 * turningPoint j)| := by
  have hs : (0 : ℝ) < √2 := by positivity
  rw [gueHermiteFun_eq, gueHermiteFun_eq, abs_mul, abs_mul,
    abs_of_pos two_rpow_neg_quarter_pos, mul_div_cancel_left₀ _ hs.ne']
  refine mul_le_mul_of_nonneg_left ?_ two_rpow_neg_quarter_pos.le
  have hx : turningPoint j ≤ |X / √2| := by
    rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]; linarith
  exact sq_le_sq.1 (hermiteFun_sq_le_turning_abs j hx)

/-- **Airy-type decay in the paper's normalisation**: for `X ≥ √2 a`, `a = √(2j+1)`,
`|φ_j(X)| ≤ |φ_j(√2 a)| exp(-(2/3) √(2a) (X/√2 - a)^{3/2})`. -/
theorem abs_gueHermiteFun_le_airy_decay (j : ℕ) {X : ℝ} (hX : √2 * turningPoint j ≤ X) :
    |gueHermiteFun j X| ≤ |gueHermiteFun j (√2 * turningPoint j)| *
      Real.exp (-airyPhase (turningPoint j) (X / √2)) := by
  have hs : (0 : ℝ) < √2 := by positivity
  rw [gueHermiteFun_eq, gueHermiteFun_eq, abs_mul, abs_mul,
    abs_of_pos two_rpow_neg_quarter_pos, mul_div_cancel_left₀ _ hs.ne', mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ two_rpow_neg_quarter_pos.le
  have hx : turningPoint j ≤ X / √2 := by rw [le_div_iff₀ hs]; linarith
  exact abs_hermiteFun_le_airy_decay j hx

end MellinAveraging.HermiteBounds

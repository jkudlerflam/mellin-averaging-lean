import Mathlib
import MellinAveraging.PhaseWick.Entries
import MellinAveraging.PhaseWick.Trace
import MellinAveraging.PhaseWick.Process
import MellinAveraging.PhaseWick.MatchingCount

/-!
# Uniform phases vs. Gaussian Wick sums: the statements with explicit constants

Collects the main results of `MellinAveraging/PhaseWick/` with the number of Wick pairings
bounded by `#matchings(n) ≤ (n-1)!!` (`MatchingCount.lean`).

1. Entries (§4.3, text after eq:Gij), `Entries.lean`:
   * complex: `cMoment_bounds`, `norm_cMoment_sub_cWick_le`, `norm_cMoment_sub_cWick_le'`
     (`|⟨∏ X ∏ X̄⟩ - W| ≤ C(q,2)/P · W ≤ C(q,2) q!/P`), `integral_cMoment_eq_zero`;
   * real: `rMoment_bounds` (`(1 - C(n/2,2)/P) rWick ≤ ⟨∏ D⟩ ≤ rWick`) and
     `rMoment_sub_rWick_le_explicit` below (`≤ C(n/2,2) (n-1)!!/P`).
2. Traces (§4.3, eq:degree), `Trace.lean`: `traceWord_bounds`, `trace_pow_phase_vs_gue`,
   `prod_trace_pow_phase_vs_gue`, and `trace_pow_phase_vs_gue_explicit` below
   (`|E_θ Tr D^q - E_GUE Tr G^q| ≤ C(⌊q/2⌋,2) (q-1)!! L^{⌊q/2⌋+1} / P`).
3. The process `V_0` (§4.2), `Process.lean`: `V0_moment_sub_gaussWick_le` and
   `V0_moment_sub_gaussWick_le_explicit` below
   (`≤ C(⌊n/2⌋,2) (n-1)!! (A/2) (∑_p α_p²/2)^{⌊n/2⌋-1}`).
-/

open Finset MeasureTheory Matrix

noncomputable section

namespace MellinAveraging.PhaseWick

open MellinAveraging.QuasiRandom

/-- **Real entries, explicit constant**:
`0 ≤ rWick - ⟨D_{j_1} ⋯ D_{j_n}⟩ ≤ C(n/2,2) (n-1)!! / P`. -/
theorem rMoment_sub_rWick_le_explicit {J : Type*} [Fintype J] [DecidableEq J] {P n : ℕ}
    (hP : 0 < P) (j : Fin n → J) :
    0 ≤ (rWick j : ℝ) - ∫ θ, ∏ r, rEntry P (j r) θ ∂phaseAvg (J × Fin P) ∧
      (rWick j : ℝ) - ∫ θ, ∏ r, rEntry P (j r) θ ∂phaseAvg (J × Fin P) ≤
        ((n / 2).choose 2 : ℝ) * (n - 1).doubleFactorial / P := by
  obtain ⟨h1, h2⟩ := rMoment_bounds hP j
  refine ⟨by linarith, h2.trans ?_⟩
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hW : (rWick j : ℝ) ≤ (n - 1).doubleFactorial := by
    have : rWick j ≤ (n - 1).doubleFactorial :=
      (card_filter_le _ _).trans (card_matchings_le n)
    exact_mod_cast this
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hP']
  exact mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)

/-- **Thermal traces, explicit constant**: for the phase matrix of eq:Gij and `q = m + 1`,
`|E_θ Tr D^q - E_GUE Tr G^q| ≤ C(⌊q/2⌋, 2) · (q-1)!! · L^{⌊q/2⌋+1} / P`. -/
theorem trace_pow_phase_vs_gue_explicit {L P : ℕ} (hP : 0 < P) (hL : 0 < L) (m : ℕ) :
    ‖(∫ θ, trace (phaseMatrix P θ ^ (m + 1)) ∂phaseAvg (MLab L P)) -
        gueWick L (finRotate (m + 1))‖ ≤
      (((m + 1) / 2).choose 2 : ℝ) * m.doubleFactorial * (L : ℝ) ^ ((m + 1) / 2 + 1) / P := by
  refine (norm_trace_pow_phase_sub_gue_le hP hL m).trans ?_
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hM : (#(matchings (m + 1)) : ℝ) ≤ m.doubleFactorial := by
    have := card_matchings_le (m + 1)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  rw [div_le_div_iff_of_pos_right hP']
  have hC : (0 : ℝ) ≤ (((m + 1) / 2).choose 2 : ℝ) := Nat.cast_nonneg _
  have hLp : (0 : ℝ) ≤ (L : ℝ) ^ ((m + 1) / 2 + 1) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hC) hLp

/-- **The process `V_0`, explicit constant**: if `α_p² ≤ A` for all `p`, then
`|⟨V_0(y_1) ⋯ V_0(y_n)⟩_θ - ∑_π ∏ C(y_r, y_{π r})|
  ≤ C(⌊n/2⌋, 2) · (n-1)!! · (A/2) · (∑_p α_p²/2)^{⌊n/2⌋-1}`. -/
theorem V0_moment_sub_gaussWick_le_explicit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α ω : ι → ℝ) (A : ℝ) (hA : ∀ p, α p ^ 2 ≤ A) {n : ℕ} (y : Fin n → ℝ) :
    |(∫ θ, ∏ r, V0 α ω θ (y r) ∂phaseAvg ι) - gaussWick α ω y| ≤
      ((n / 2).choose 2 : ℝ) * (n - 1).doubleFactorial * (A / 2) *
        (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1) := by
  refine (V0_moment_sub_gaussWick_le α ω A hA y).trans ?_
  have hM : (#(matchings n) : ℝ) ≤ (n - 1).doubleFactorial := by
    exact_mod_cast card_matchings_le n
  have hA0 : 0 ≤ A ∨ IsEmpty ι := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact Or.inr h
    · obtain ⟨p⟩ := h
      exact Or.inl ((sq_nonneg _).trans (hA p))
  rcases hA0 with hA0 | hι
  · have hV : 0 ≤ (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1) :=
      pow_nonneg (sum_nonneg fun p _ => by positivity) _
    have h2 : 0 ≤ ((n / 2).choose 2 : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hM h2
    have h3 : 0 ≤ A / 2 * (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1) := mul_nonneg (by linarith) hV
    calc ((n / 2).choose 2 : ℝ) * #(matchings n) * (A / 2) * (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1)
        = ((n / 2).choose 2 * #(matchings n) : ℝ) *
            (A / 2 * (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1)) := by ring
      _ ≤ ((n / 2).choose 2 * (n - 1).doubleFactorial : ℝ) *
            (A / 2 * (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1)) :=
          mul_le_mul_of_nonneg_right this h3
      _ = _ := by ring
  · have hV : (∑ p, α p ^ 2 / 2) = 0 := by simp
    rcases Nat.lt_or_ge (n / 2) 2 with hm | hm
    · rw [Nat.choose_eq_zero_of_lt hm]; simp
    · rw [hV, zero_pow (by omega)]; simp

end MellinAveraging.PhaseWick

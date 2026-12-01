import Mathlib
import MellinAveraging.PhaseWick.Summary
import MellinAveraging.PhaseWick.GUEWick
import MellinAveraging.PhaseWick.ProcessWick

/-!
# Uniform phases vs. actual Gaussian ensembles

The combinatorial Wick sums of `Entries.lean`, `Trace.lean`, `Process.lean` are identified with
expectations under actual Gaussian measures (`GaussWick.lean`, `GUEWick.lean`,
`ProcessWick.lean`), giving the comparisons directly against the Gaussian ensembles:

* `rMoment_vs_gaussian`: real phase entries vs. independent `N(0,1)` entries;
* `trace_pow_phase_vs_GUE`: `|E_θ Tr D^q - E_GUE Tr G^q| ≤ C(⌊q/2⌋,2) (q-1)!! L^{⌊q/2⌋+1} / P`
  (`q = m + 1`), for `gue L` of `GUE/Householder.lean`;
* `prod_trace_pow_phase_vs_GUE`: for `∏_c Tr D^{k_c+1}` (total degree `N`, `K` traces),
  `|E_θ - E_GUE| ≤ C(⌊N/2⌋,2)/P · E_GUE ∏_c Tr G^{k_c+1}
    ≤ C(⌊N/2⌋,2) (N-1)!! L^{⌊N/2⌋+K} / P`;
* `V0_phase_vs_gaussProc`: the uniform-phase `V_0` vs. the Gaussian process with covariance `C`.
-/

open Finset MeasureTheory ProbabilityTheory Matrix
open MellinAveraging.GUE MellinAveraging.QuasiRandom

noncomputable section

namespace MellinAveraging.PhaseWick

/-- The real Wick count is the moment of independent standard Gaussians. -/
theorem rWick_eq_integral {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ} (j : Fin n → J) :
    (rWick j : ℝ) = ∫ g, ∏ r, g (j r) ∂(Measure.pi fun _ : J => gaussianReal 0 1) :=
  (integral_prod_coord j).symm

/-- **Real entries vs. Gaussian entries**:
`0 ≤ E[g_{j_1}⋯g_{j_n}] - ⟨D_{j_1}⋯D_{j_n}⟩_θ ≤ C(⌊n/2⌋,2)/P · E[g_{j_1}⋯g_{j_n}]`. -/
theorem rMoment_vs_gaussian {J : Type*} [Fintype J] [DecidableEq J] {P n : ℕ} (hP : 0 < P)
    (j : Fin n → J) :
    (∫ θ, ∏ r, rEntry P (j r) θ ∂phaseAvg (J × Fin P)) ≤
        ∫ g, ∏ r, g (j r) ∂(Measure.pi fun _ : J => gaussianReal 0 1) ∧
      (∫ g, ∏ r, g (j r) ∂(Measure.pi fun _ : J => gaussianReal 0 1)) -
          ∫ θ, ∏ r, rEntry P (j r) θ ∂phaseAvg (J × Fin P) ≤
        ((n / 2).choose 2 : ℝ) / P * ∫ g, ∏ r, g (j r) ∂(Measure.pi fun _ : J => gaussianReal 0 1) := by
  rw [← rWick_eq_integral]
  exact rMoment_bounds hP j

/-- **Thermal traces vs. the GUE**: for `q = m + 1`,
`|E_θ Tr D^q - E_GUE Tr G^q| ≤ C(⌊q/2⌋, 2) · (q-1)!! · L^{⌊q/2⌋+1} / P`. -/
theorem trace_pow_phase_vs_GUE {L P : ℕ} (hP : 0 < P) (hL : 0 < L) (m : ℕ) :
    ‖(∫ θ, trace (phaseMatrix P θ ^ (m + 1)) ∂phaseAvg (MLab L P)) -
        ∫ G, trace (G ^ (m + 1)) ∂gue L‖ ≤
      (((m + 1) / 2).choose 2 : ℝ) * m.doubleFactorial * (L : ℝ) ^ ((m + 1) / 2 + 1) / P := by
  rw [integral_gue_trace_pow]
  exact trace_pow_phase_vs_gue_explicit hP hL m

/-- **Thermal traces vs. the GUE, relative form**:
`|E_θ Tr D^q - E_GUE Tr G^q| ≤ C(⌊q/2⌋, 2)/P · E_GUE Tr G^q`. -/
theorem trace_pow_phase_vs_GUE_rel {L P : ℕ} (hP : 0 < P) (m : ℕ) :
    ‖(∫ θ, trace (phaseMatrix P θ ^ (m + 1)) ∂phaseAvg (MLab L P)) -
        ∫ G, trace (G ^ (m + 1)) ∂gue L‖ ≤
      (((m + 1) / 2).choose 2 : ℝ) / P * ‖∫ G, trace (G ^ (m + 1)) ∂gue L‖ := by
  rw [integral_gue_trace_pow, Complex.norm_natCast]
  simp_rw [trace_pow_eq_traceWord]
  exact norm_integral_traceWord_sub_gueWick_le hP _

/-- **Products of traces vs. the GUE**: with `N = ∑_c (k_c + 1)` and `K` traces,
`|E_θ ∏_c Tr D^{k_c+1} - E_GUE ∏_c Tr G^{k_c+1}| ≤ C(⌊N/2⌋,2)/P · E_GUE ∏_c Tr G^{k_c+1}
  ≤ C(⌊N/2⌋,2) · (N-1)!! · L^{⌊N/2⌋+K} / P`. -/
theorem prod_trace_pow_phase_vs_GUE {L P : ℕ} (hP : 0 < P) (hL : 0 < L) {K : ℕ}
    (k : Fin K → ℕ) :
    ‖(∫ θ, ∏ c, trace (phaseMatrix P θ ^ (k c + 1)) ∂phaseAvg (MLab L P)) -
        ∫ G, ∏ c, trace (G ^ (k c + 1)) ∂gue L‖ ≤
      (((∑ c, (k c + 1)) / 2).choose 2 : ℝ) / P * ‖∫ G, ∏ c, trace (G ^ (k c + 1)) ∂gue L‖ ∧
    ‖(∫ θ, ∏ c, trace (phaseMatrix P θ ^ (k c + 1)) ∂phaseAvg (MLab L P)) -
        ∫ G, ∏ c, trace (G ^ (k c + 1)) ∂gue L‖ ≤
      (((∑ c, (k c + 1)) / 2).choose 2 : ℝ) * (∑ c, (k c + 1) - 1).doubleFactorial *
        (L : ℝ) ^ ((∑ c, (k c + 1)) / 2 + K) / P := by
  rw [integral_gue_prod_trace_pow, Complex.norm_natCast]
  have h1 := prod_trace_pow_phase_vs_gue (L := L) hP k
  refine ⟨h1, h1.trans ?_⟩
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hW : (gueWick L (prodRot k) : ℝ) ≤
      (∑ c, (k c + 1) - 1).doubleFactorial * (L : ℝ) ^ ((∑ c, (k c + 1)) / 2 + K) := by
    have h2 := gueWick_prodRot_le' hL k
    have h3 := card_matchings_le (∑ c, (k c + 1))
    have : gueWick L (prodRot k) ≤
        (∑ c, (k c + 1) - 1).doubleFactorial * L ^ ((∑ c, (k c + 1)) / 2 + K) :=
      h2.trans (Nat.mul_le_mul_right _ h3)
    exact_mod_cast this
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hP', mul_assoc]
  exact mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)

/-- **The uniform-phase `V_0` vs. the Gaussian process with covariance `C`**: if `α_p² ≤ A`,
`|⟨V_0(y_1)⋯V_0(y_n)⟩_θ - E[V(y_1)⋯V(y_n)]| ≤ C(⌊n/2⌋,2) (n-1)!! (A/2) (∑_p α_p²/2)^{⌊n/2⌋-1}`,
where `V = gaussProc α ω` has `E[V(y)V(y')] = C(y,y')` (`integral_gaussProc_mul`). -/
theorem V0_phase_vs_gaussProc {ι : Type*} [Fintype ι] [DecidableEq ι] (α ω : ι → ℝ) (A : ℝ)
    (hA : ∀ p, α p ^ 2 ≤ A) {n : ℕ} (y : Fin n → ℝ) :
    |(∫ θ, ∏ r, V0 α ω θ (y r) ∂phaseAvg ι) -
        ∫ c, ∏ r, gaussProc α ω c (y r) ∂(Measure.pi fun _ : ι ⊕ ι => gaussianReal 0 1)| ≤
      ((n / 2).choose 2 : ℝ) * (n - 1).doubleFactorial * (A / 2) *
        (∑ p, α p ^ 2 / 2) ^ (n / 2 - 1) := by
  rw [integral_gaussProc]
  exact V0_moment_sub_gaussWick_le_explicit α ω A hA y

end MellinAveraging.PhaseWick

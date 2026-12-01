import Mathlib
import MellinAveraging.I5Compare.BondMoments

/-!
# Lemma 3.1 for the paper's bonds `√j + r/2` (PROOF_I5prime.md §3, variant)

The paper's lattice-white model has bond `j` (paper numbering) equal to `√j + r_j/2`, i.e.
`μ = √j`, `σ = ¼`, so `E b² = j + ¼` (one quarter more than `E(χ²_{2j}/2) = j`). With
`j' = j + ¼` the moment-matched Lemma 3.1(b) applies to `D_{j'}`, and
`0 ≤ log(D_{j'}(m)/D_j(m)) ≤ m/(4j)`:

* `abs_log_ratio_paper_le`: `|log(G(√j,¼;m)/D_j(m))| ≤ 8m³/j² + m/(4j)` for `m² ≤ j`;
* `abs_log_ratio_paper_global`: `|log(G(√j,¼;m)/D_j(m))| ≤ m²/(2j)` for all `m`.
-/

open Finset Real

namespace MellinAveraging.I5Compare

lemma log_dePoch_shift {j : ℝ} (hj : 0 < j) (m : ℕ) :
    0 ≤ Real.log (dePoch (j + 1 / 4) m) - Real.log (dePoch j m) ∧
    Real.log (dePoch (j + 1 / 4) m) - Real.log (dePoch j m) ≤ m / (4 * j) := by
  have hpos : ∀ x : ℝ, 0 < x → ∀ k ∈ range m, 0 < x + k := fun x hx k _ => by positivity
  unfold dePoch
  rw [Real.log_prod (fun k hk => (hpos _ (by linarith) k hk).ne'),
    Real.log_prod (fun k hk => (hpos _ hj k hk).ne'), ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ range m, 0 ≤ Real.log (j + 1 / 4 + k) - Real.log (j + k) ∧
      Real.log (j + 1 / 4 + k) - Real.log (j + k) ≤ 1 / (4 * j) := by
    intro k hk
    have h0 : 0 < j + k := hpos _ hj k hk
    rw [← Real.log_div (by linarith) h0.ne']
    have e : (j + 1 / 4 + k) / (j + k) = 1 + 1 / (4 * (j + k)) := by field_simp; ring
    rw [e]
    constructor
    · exact Real.log_nonneg (by have : 0 ≤ 1 / (4 * (j + k)) := by positivity
                                linarith)
    · refine (log_one_add_le (by positivity)).trans ?_
      have : (j : ℝ) ≤ j + k := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      gcongr
  constructor
  · exact Finset.sum_nonneg fun k hk => (hterm k hk).1
  · calc ∑ k ∈ range m, (Real.log (j + 1 / 4 + k) - Real.log (j + k))
        ≤ ∑ _k ∈ range m, 1 / (4 * j) := Finset.sum_le_sum fun k hk => (hterm k hk).2
      _ = m / (4 * j) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring

lemma gaussEvenMom_pos {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 ≤ σ) (m : ℕ) : 0 < gaussEvenMom μ σ m :=
  lt_of_lt_of_le (by positivity) (pow_le_gaussEvenMom hσ m)

lemma dePoch_pos {j : ℝ} (hj : 0 < j) (m : ℕ) : 0 < dePoch j m :=
  lt_of_lt_of_le (by positivity) (pow_le_dePoch hj.le m)

/-- **Lemma 3.1(b) for the paper's bonds**: `|log ρ_j(m)| ≤ 8m³/j² + m/(4j)` for `m² ≤ j`. -/
theorem abs_log_ratio_paper_le {j : ℝ} (hj : 1 ≤ j) {m : ℕ} (hmj : (m : ℝ) ^ 2 ≤ j) :
    |Real.log (gaussEvenMom (√j) (1 / 4) m / dePoch j m)| ≤ 8 * (m : ℝ) ^ 3 / j ^ 2 + m / (4 * j) := by
  have hj0 : 0 < j := by linarith
  have hsq : 0 < √j := Real.sqrt_pos.mpr hj0
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp
    · rw [gaussEvenMom_one, dePoch_one, Real.sq_sqrt hj0.le]
      have e : (j + 1 / 4) / j = 1 + 1 / (4 * j) := by field_simp
      rw [e, abs_of_nonneg (Real.log_nonneg (by
        have : 0 ≤ 1 / (4 * j) := by positivity
        linarith))]
      have := log_one_add_le (by positivity : (0:ℝ) ≤ 1 / (4 * j))
      push_cast
      have : 0 ≤ 8 * (1 : ℝ) ^ 3 / j ^ 2 := by positivity
      linarith
  · have hj' : 1 ≤ j + 1 / 4 := by linarith
    have h := abs_log_ratio_le (j := j + 1 / 4) (σ := 1 / 4) (μ := √j) hj' hsq
      (by rw [Real.sq_sqrt hj0.le]; ring)
      (by have : 0 ≤ 1 / (16 * (j + 1 / 4)) := by positivity
          linarith) le_rfl hm (by linarith)
    obtain ⟨s0, s1⟩ := log_dePoch_shift hj0 m
    have hG := gaussEvenMom_pos hsq (by norm_num : (0:ℝ) ≤ 1 / 4) m
    have hD := dePoch_pos hj0 m
    have hD' := dePoch_pos (by linarith : (0:ℝ) < j + 1 / 4) m
    rw [Real.log_div hG.ne' hD'.ne'] at h
    rw [Real.log_div hG.ne' hD.ne']
    have hc : 8 * (m : ℝ) ^ 3 / (j + 1 / 4) ^ 2 ≤ 8 * (m : ℝ) ^ 3 / j ^ 2 := by
      gcongr; linarith
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]

/-- The global bound `|log ρ_j(m)| ≤ m²/(2j)` for the paper's bonds, all `m`. -/
theorem abs_log_ratio_paper_global {j : ℝ} (hj : 0 < j) (m : ℕ) :
    |Real.log (gaussEvenMom (√j) (1 / 4) m / dePoch j m)| ≤ (m : ℝ) ^ 2 / (2 * j) := by
  have hsq : 0 < √j := Real.sqrt_pos.mpr hj
  have hG := gaussEvenMom_pos hsq (by norm_num : (0:ℝ) ≤ 1 / 4) m
  have hD := dePoch_pos hj m
  rw [Real.log_div hG.ne' hD.ne']
  have hGl : Real.log (j ^ m) ≤ Real.log (gaussEvenMom (√j) (1 / 4) m) := by
    refine Real.log_le_log (by positivity) ?_
    have := pow_le_gaussEvenMom (μ := √j) (by norm_num : (0:ℝ) ≤ 1 / 4) m
    rw [Real.sq_sqrt hj.le] at this
    exact le_trans (pow_le_pow_left₀ hj.le (by linarith) m) this
  have hGu : Real.log (gaussEvenMom (√j) (1 / 4) m) ≤ Real.log (j ^ m) + (m : ℝ) ^ 2 / (2 * j) := by
    have h := gaussEvenMom_le hsq (by norm_num : (0:ℝ) ≤ 1 / 4) m
    rw [pow_mul, Real.sq_sqrt hj.le] at h
    have h2 := Real.log_le_log hG h
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
    have : 2 * (m : ℝ) ^ 2 * (1 / 4 / j) = (m : ℝ) ^ 2 / (2 * j) := by field_simp; ring
    linarith
  obtain ⟨hDl, hDu⟩ := log_dePoch_bounds hj m
  rw [Real.log_pow] at hGl hGu
  have hmm : (m : ℝ) * (m - 1) / (2 * j) ≤ (m : ℝ) ^ 2 / (2 * j) := by
    gcongr; nlinarith
  have hmm0 : 0 ≤ (m : ℝ) ^ 3 / (3 * j ^ 2) := by positivity
  have hD0 : (m : ℝ) * Real.log j ≤ Real.log (dePoch j m) := by
    have := Real.log_le_log (by positivity) (pow_le_dePoch hj.le m)
    rwa [Real.log_pow] at this
  rw [abs_le]
  constructor <;> linarith

end MellinAveraging.I5Compare

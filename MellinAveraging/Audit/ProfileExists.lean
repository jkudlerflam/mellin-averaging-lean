import MellinAveraging.Main

/-!
# Audit: the smoothing-profile hypotheses are satisfiable

Every headline theorem takes a smoothing profile `Profile φ φ' Φ Φ'` (differentiable, bounded with
bounded derivative, nonnegative, supported in `[-1, 1]`, unit integral); the tridiagonal one also
asks `φ = 0` outside `[-ln 2, ln 2]`. These are conditions on data, not inputs. Here we check that
they are not vacuous: a normalized smooth bump supported in `(-ln 2, ln 2)` satisfies all of them
(`exists_profile`).
-/

open MeasureTheory Set

noncomputable section

namespace MellinAveraging.Audit

/-- The bump with inner radius `ln 2 / 2` and outer radius `ln 2`, centred at `0`. -/
def auditBump : ContDiffBump (0 : ℝ) where
  rIn := Real.log 2 / 2
  rOut := Real.log 2
  rIn_pos := by have := Real.log_pos one_lt_two; positivity
  rIn_lt_rOut := by have := Real.log_pos one_lt_two; linarith

/-- The normalized profile. -/
def auditProfile : ℝ → ℝ := auditBump.normed volume

theorem auditProfile_eq_zero {y : ℝ} (hy : Real.log 2 ≤ |y|) : auditProfile y = 0 := by
  by_contra h
  have hmem : y ∈ Function.support auditProfile := h
  rw [auditProfile, ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  exact absurd hmem (not_lt.2 hy)

/-- **A smoothing profile exists**, supported in `[-ln 2, ln 2] ⊂ [-1, 1]`. -/
theorem exists_profile : ∃ (φ φ' : ℝ → ℝ) (Φ Φ' : ℝ), Profile φ φ' Φ Φ' ∧
    ∀ y, Real.log 2 < |y| → φ y = 0 := by
  have hcd : ContDiff ℝ 2 auditProfile := auditBump.contDiff_normed
  have hdiff : Differentiable ℝ auditProfile := hcd.differentiable (by norm_num)
  have hcs : HasCompactSupport auditProfile := auditBump.hasCompactSupport_normed
  obtain ⟨Φ, hΦ⟩ := auditBump.continuous_normed.bounded_above_of_compact_support hcs
  have hd1 : ContDiff ℝ 1 (deriv auditProfile) := hcd.iterate_deriv' 1 1
  obtain ⟨Φ', hΦ'⟩ := hd1.continuous.bounded_above_of_compact_support hcs.deriv
  have hlog1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  refine ⟨auditProfile, deriv auditProfile, Φ, Φ',
    { deriv := fun x => (hdiff x).hasDerivAt
      bound := fun x => by simpa [Real.norm_eq_abs, auditProfile] using hΦ x
      deriv_bound := fun x => by simpa [Real.norm_eq_abs] using hΦ' x
      nonneg := fun x => auditBump.nonneg_normed x
      supp := fun x hx => auditProfile_eq_zero (by linarith)
      one := auditBump.integral_normed }, fun y hy => auditProfile_eq_zero hy.le⟩

end MellinAveraging.Audit

#print axioms MellinAveraging.Audit.exists_profile

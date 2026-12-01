import MellinAveraging.MinorsDensity.OneStep

/-!
# The GUE-corners process: telescoping of the transition densities

The spectra `λ^(1), λ^(2), …, λ^(N)` of the nested corners of a GUE matrix form a Markov chain
whose transitions are the Dixon–Anderson laws of `OneStep.lean`,
`p(λ^(k+1) | λ^(k)) = (2π)^{-1/2} Δ(λ^(k+1))/Δ(λ^(k)) e^{-(|λ^(k+1)|² - |λ^(k)|²)/2}`
on the interlacing chamber. Along an interlacing (Gelfand–Tsetlin) pattern the product of the
transition densities telescopes: the joint density of the whole pattern is
`(2π)^{-N/2} Δ(λ^(N)) e^{-|λ^(N)|²/2}`
times the indicator of interlacing (Baryshnikov 2001; Johansson–Nordenstam 2006). In particular
it depends on the lower levels only through the interlacing constraint: given the top row, the
pattern is uniform on the Gelfand–Tsetlin polytope.

Also: the first level is `N(0,1)` (`stepLaw_zero`).
-/

open MeasureTheory ProbabilityTheory Finset

namespace MellinAveraging.MinorsDensity

noncomputable section

/-- A pattern of levels `λ^(k) ∈ ℝ^k`, `k = 0, 1, 2, …`, is interlacing up to depth `N` if
`λ^(k+1)` lies in the open interlacing chamber of `λ^(k)` for every `k < N`. -/
def IsGTPattern (levels : (k : ℕ) → Fin k → ℝ) (N : ℕ) : Prop :=
  ∀ k < N, levels (k + 1) ∈ chamber (levels k)

lemma vdm_fin_zero (x : Fin 0 → ℝ) : vdm x = 1 := by simp [vdm]

lemma vdm_fin_one (x : Fin 1 → ℝ) : vdm x = 1 := by
  rw [vdm, Fin.prod_univ_one]
  exact Finset.prod_eq_one fun j hj => by
    rw [Subsingleton.elim j 0] at hj
    simp at hj

/-- **Telescoping of the corner transitions.** Along an interlacing pattern,
`∏_{k<N} p(λ^(k+1) | λ^(k)) = (2π)^{-N/2} Δ(λ^(N)) e^{-|λ^(N)|²/2}`. -/
theorem prod_stepDensity_eq (levels : (k : ℕ) → Fin k → ℝ) {N : ℕ}
    (hGT : IsGTPattern levels N) :
    ∏ k ∈ range N, stepDensity (levels k) (levels (k + 1)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ N * vdm (levels N) *
        Real.exp (-(∑ j, levels N j ^ 2) / 2) := by
  induction N with
  | zero => simp [vdm_fin_zero]
  | succ N ih =>
    have hGT' : IsGTPattern levels N := fun k hk => hGT k (Nat.lt_succ_of_lt hk)
    rw [prod_range_succ, ih hGT', stepDensity]
    have hne : vdm (levels N) ≠ 0 := by
      rcases N with _ | N
      · simp [vdm_fin_zero]
      · exact vdm_ne_zero (strictMono_of_mem_chamber (hGT' N (Nat.lt_succ_self N))).injective
    have hexp : Real.exp (-(∑ j, levels N j ^ 2) / 2) *
        Real.exp (-(∑ j, levels (N + 1) j ^ 2 - ∑ i, levels N i ^ 2) / 2) =
        Real.exp (-(∑ j, levels (N + 1) j ^ 2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [pow_succ, ← hexp]
    field_simp

/-- **The GUE-corners density.** For an interlacing pattern of depth `N`, the joint density of
the corner spectra, `∏_{k<N} p(λ^(k+1) | λ^(k))`, equals `(2π)^{-N/2} Δ(λ^(N)) e^{-|λ^(N)|²/2}`;
it depends on the levels below the top only through the interlacing constraint. -/
theorem prod_stepDensity_eq_of_top (levels levels' : (k : ℕ) → Fin k → ℝ) {N : ℕ}
    (hGT : IsGTPattern levels N) (hGT' : IsGTPattern levels' N)
    (htop : levels N = levels' N) :
    ∏ k ∈ range N, stepDensity (levels k) (levels (k + 1)) =
      ∏ k ∈ range N, stepDensity (levels' k) (levels' (k + 1)) := by
  rw [prod_stepDensity_eq levels hGT, prod_stepDensity_eq levels' hGT', htop]

/-- The first level: for `r = 0` the chamber is all of `ℝ` and the transition law is `N(0,1)`. -/
theorem stepDensity_zero (μ : Fin 0 → ℝ) (lam : Fin 1 → ℝ) :
    stepDensity μ lam = gaussianPDFReal 0 1 (lam 0) := by
  simp [stepDensity, vdm_fin_zero, vdm_fin_one, gaussianPDFReal]
  try ring_nf

lemma chamber_zero (μ : Fin 0 → ℝ) : chamber μ = Set.univ := by
  ext lam; simp [chamber]

end

end MellinAveraging.MinorsDensity

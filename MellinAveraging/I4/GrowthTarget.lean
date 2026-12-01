import Mathlib
import MellinAveraging.I4.FKBound
import MellinAveraging.WhiteNoiseLimit.PaperOperator
import MellinAveraging.EdgeBounds.Growth

/-!
# The shared uniform growth estimate (statement only)

The estimate needed both by `DEGaussI4.real_bound` (real coupling `2`, `λ = 4`) and by the
band→white comparison (`DEWhiteI5`): for Gaussian *site* noise `U = M g` on the rank-`L` free edge
operator `H₀ = paperEdgeOp L` with covariance at most `λ` times lattice white noise
(`Var` of lattice white noise at the edge scale is `L^{1/3}` per site), and temperatures
`t'_a ∈ [τ_a/2, 2τ_a]`, `τ_a = paperTau (β a) L`,

    E_g Π_a Tr e^{-t'_a (H₀ + diag(U))} ≤ K (1 + log₂ L)^A    uniformly in L.

Proof route (PROOF.md §C, §F3): `I4.integral_thermalRe_le` (proved) reduces the left side to
rank-one Trotter products with `μ' > λ L^{1/3} T/2`; the rank-one renewal bounds, the heat kernel
bound `[e^{-τH₀}]_{jj} ≤ C L^{-1/3} τ^{-1/2}` and `free_trace_le_log` then give `K u^A`. Bond noise
reduces to site noise with `λ ≤ 4` by the bond-to-site operator inequality (§F3 step 1).
-/

open MeasureTheory

namespace MellinAveraging.I4

/-- **The uniform Gaussian growth estimate** (statement; not yet proved). -/
def UniformGaussGrowth : Prop :=
  ∀ {n : ℕ} (β : Fin n → ℝ), (∀ a, 0 < β a) → ∀ lam : ℝ, ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (M : Fin L → Λ → ℝ),
      (∀ ℓ : Fin L → ℝ, covQ M ℓ ≤ lam * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2) →
      ∀ t' : Fin n → ℝ, (∀ a, EdgeBounds.paperTau (β a) L / 2 ≤ t' a ∧
          t' a ≤ 2 * EdgeBounds.paperTau (β a) L) →
      ∫ g, thermalRe (WhiteNoiseLimit.paperEdgeOp L) t' (gaussPot M g) ∂(CorrelatedDiag.stdGauss Λ) ≤
        K * (1 + Real.logb 2 L) ^ A

end MellinAveraging.I4

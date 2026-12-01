import MellinAveraging.Hermite.ClassicalMatching
import MellinAveraging.Airy.Function

/-!
# Hermite-to-Airy edge limit for `Ai`

Specialisation of the edge theorems of `EdgeLimit.lean`, `Conventions.lean` and
`ClassicalMatching.lean` to the Airy function `Ai` of `MellinAveraging/Airy/Function.lean`
(which satisfies `Ai'' = x Ai`), with the Airy kernel
`K_Ai(x,y) = (Ai(x)Ai'(y) - Ai'(x)Ai(y))/(x-y)`, `K_Ai(x,x) = Ai'(x)² - x Ai(x)²`.

The one remaining literature input is `ClassicalPlancherelRotach`: the textbook edge asymptotics
of Hermite functions (Plancherel–Rotach; Szegő Thm 8.22.9; Olver Ch. 11)

  `2^{-1/4} N^{1/12} ψ_N(√(2N+1) + 2^{-1/2} N^{-1/6} t) = Ai(t) + O(N^{-2/3})`,

needed only for the values at `t ∈ [0, 1/16]`. Everything else — the derivative, the shape on
every compact, the half-step relation to the paper's centring `2√r`, and the
`O(r^{-2/3})` convergence of the rescaled kernel to `K_Ai` — is proved.
-/

open Real Set

noncomputable section

namespace MellinAveraging.Hermite

open MellinAveraging.Airy

/-- The Airy kernel. -/
def airyKernel (x y : ℝ) : ℝ := airyTypeKernel Ai Ai' x y

/-- **Literature input** (classical Plancherel–Rotach at the soft edge, values only, rate
`N^{-2/3}`, on `t ∈ [0, 1/16]`):
`|2^{-1/4} N^{1/12} ψ_N(√(2N+1) + 2^{-1/2} N^{-1/6} t) - Ai(t)| ≤ C N^{-2/3}`. -/
def ClassicalPlancherelRotach : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ t ∈ Icc (0 : ℝ) (1 / 16),
    |edgeNorm N * hermiteFun N (classicalPoint N t) - Ai t| ≤ C * edgeEps N ^ 2

/-- **Hermite-to-Airy edge limit** (physicists' variables), given `ClassicalPlancherelRotach`:
on `[-S, S]`, `ũ_N = Ai + O(N^{-2/3})` in `C¹`, `u_N = Ai + O(N^{-1/3})`, and the rescaled
kernel `σ_N K_N = K_Ai + O(N^{-2/3})` (`edgeEps N = N^{-1/3}`). -/
theorem hermite_edge_limit (h : ClassicalPlancherelRotach) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C' : ℝ, ∀ N : ℕ, 0 < N →
      (∀ s ∈ Icc (-S) S, |edgeFunShift N s - Ai s| ≤ C' * edgeEps N ^ 2 ∧
        |edgeFunShiftDeriv N s - Ai' s| ≤ C' * edgeEps N ^ 2) ∧
      (∀ s ∈ Icc (-S) S, |edgeFun N s - Ai s| ≤ C' * edgeEps N) ∧
      (∀ ξ ∈ Icc (-S) S, ∀ η ∈ Icc (-S) S,
        |edgeKernel N ξ η - airyKernel ξ η| ≤ C' * edgeEps N ^ 2) := by
  obtain ⟨C, hcl⟩ := h
  exact edge_limit_of_classical hasDerivAt_Ai hasDerivAt_Ai' hcl hS

/-- **Hermite-to-Airy edge limit in the paper's variables**, given `ClassicalPlancherelRotach`:
with `φ_r(X) = He_r(X) e^{-X²/4}/((2π)^{1/4}√(r!))` and `X_r(x) = 2√r + r^{-1/6} x`,
* `r^{1/12} φ_r(X_r(x)) = Ai(x - r^{-1/3}/2) + O(r^{-2/3})`,
* `r^{1/12} φ_r(X_r(x)) = Ai(x) + O(r^{-1/3})`,
* `\widehat K_r(x,y) = r^{-1/6} K_r(X_r(x), X_r(y)) = K_Ai(x,y) + O(r^{-2/3})`,
uniformly on `[-S, S]`. -/
theorem paper_hermite_edge_limit (h : ClassicalPlancherelRotach) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C' : ℝ, ∀ r : ℕ, 0 < r →
      (∀ x ∈ Icc (-S) S,
        |(r : ℝ) ^ (1 / 12 : ℝ) * gueHermiteFun r (paperEdgePoint r x) -
          Ai (x - (r : ℝ) ^ (-(1 / 3 : ℝ)) / 2)| ≤ C' * (r : ℝ) ^ (-(2 / 3 : ℝ))) ∧
      (∀ x ∈ Icc (-S) S,
        |(r : ℝ) ^ (1 / 12 : ℝ) * gueHermiteFun r (paperEdgePoint r x) - Ai x| ≤
          C' * (r : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      (∀ x ∈ Icc (-S) S, ∀ y ∈ Icc (-S) S,
        |(r : ℝ) ^ (-(1 / 6 : ℝ)) * gueKernel r (paperEdgePoint r x) (paperEdgePoint r y) -
          airyKernel x y| ≤ C' * (r : ℝ) ^ (-(2 / 3 : ℝ))) := by
  obtain ⟨C, hcl⟩ := h
  exact paper_edge_limit_of_classical hasDerivAt_Ai hasDerivAt_Ai' hcl hS

end MellinAveraging.Hermite

import Mathlib

/-!
# Shared statement for the χ–Gauss quantile coupling (PROOF_I5prime.md §7, Lemma 7.1)

`GammaGaussWindow`: the Cornish–Fisher window for the `Gamma(J, 1)` CDF `G_J` against the standard
normal CDF `Φ`: for `J ≥ J₀` and `|r| ≤ c√J`,

    G_J(J + √J r - κ(1 + r²)) ≤ Φ(r) ≤ G_J(J + √J r + κ(1 + r²)).

Equivalently the quantile coupling `Q_J = G_J⁻¹ ∘ Φ` satisfies `|Q_J(r) - J - √J r| ≤ κ(1 + r²)`
on the window. (Numerically `κ = 1/2` works for all `J ≥ 1` and `|r| ≤ 1.5√J`.)
-/

open MeasureTheory ProbabilityTheory

namespace MellinAveraging.I5Compare

/-- **The Gamma–Gauss CDF window** (statement). -/
def GammaGaussWindow : Prop :=
  ∃ κ c : ℝ, 0 < c ∧ ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ r : ℝ, |r| ≤ c * Real.sqrt J →
    cdf (gaussianReal 0 1) r ≤ cdf (gammaMeasure J 1) (J + Real.sqrt J * r + κ * (1 + r ^ 2)) ∧
    cdf (gammaMeasure J 1) (J + Real.sqrt J * r - κ * (1 + r ^ 2)) ≤ cdf (gaussianReal 0 1) r

end MellinAveraging.I5Compare

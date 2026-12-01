import MellinAveraging.Inputs
import MellinAveraging.Airy.Kernel

/-!
# The Airy-ensemble genus expansion as a cited input

The Airy moments `m_B(u)` of paper eq:mB, for an arbitrary set `B` of thermal boundaries, are
defined here from the determinantal structure of the Airy point process (`airyMomentB`). Their
large-`u` (genus) expansion is a published theorem (Okounkov, "Generating functions for
intersection numbers on moduli spaces of curves"; Brézin–Hikami; Witten–Kontsevich), which this
project does not re-prove: it enters as the hypothesis `AiryGenusExpansion`, whose `expansion`
field is, for each `B`, verbatim the field `AiryInputs.expansion` of `MellinAveraging/Inputs.lean`
with `m = m_B`, `n = |B|`. `AiryGenusExpansion.airyInputs` turns it into `AiryInputs`.

The one- and two-boundary cases are proved, not assumed, in `OnePoint.lean` and `Cylinder.lean`.

## Definitions
The Airy point process has correlation functions `ρ_k(x) = det[K(x_i, x_j)]_{i,j ≤ k}` with
`K = airyKernel`. For `Z(τ) = ∑_j e^{τ x_j}`, expanding `∏_{a ∈ B} ∑_j` according to which summation
indices coincide gives

  `⟨∏_{a ∈ B} Z(τ_a)⟩ = ∑_{π set partition of B} ∫_{ℝ^π} ∏_{b ∈ π} e^{τ_b x_b} ρ_{|π|}(x) dx`,
  `τ_b = ∑_{a ∈ b} τ_a`.

At the paper's coupling `Z_Ai(β; u) = ∑_j e^{-β (2/u)^{2/3} ξ_j}` with `ξ = -x`, `u = e^{S₀}`,
one has `τ_a = β_a (2/u)^{2/3}`.
-/

noncomputable section

open MeasureTheory

namespace MellinAveraging.AiryExpansion

open MellinAveraging.Airy

/-- The `|ι|`-point correlation integral `∫_{ℝ^ι} ∏_i e^{τ_i x_i} det[K(x_i, x_j)] dx`. -/
def corrIntegral {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι → ℝ) : ℝ :=
  ∫ x : ι → ℝ, (∏ i, Real.exp (τ i * x i)) * (Matrix.of fun i j => airyKernel (x i) (x j)).det

/-- The Airy moment `⟨∏_a Z(τ_a)⟩`: sum over set partitions `π` of the boundaries of the
`|π|`-point correlation integrals at the block temperatures `τ_b = ∑_{a ∈ b} τ_a`. -/
def airyMoment {n : ℕ} (τ : Fin n → ℝ) : ℝ :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
    corrIntegral (ι := {b // b ∈ π.parts}) (fun b => ∑ a ∈ b.1, τ a)

/-- **Paper eq:mB**: `m_B(u) = ⟨∏_{a ∈ B} Z_Ai(β_a; u)⟩` for `B = Fin n` with inverse
temperatures `β_a`, at coupling `e^{S₀} = u`. -/
def airyMomentB {n : ℕ} (β : Fin n → ℝ) (u : ℝ) : ℝ :=
  airyMoment (fun a => β a * (2 / u) ^ ((2 : ℝ) / 3))

/-- **Cited input: the genus expansion of the Airy moments** (Okounkov; Brézin–Hikami;
Witten–Kontsevich). For every set `B` of `n` thermal boundaries at positive temperatures:
* `expansion`: `m_B(u) = ∑_{-n ≤ k ≤ N} f_{B,k} u^{-k} + O(u^{-N-1})` on `u ≥ 1`, for every `N`
  (verbatim `AiryInputs.expansion` with `m = m_B`);
* `slow`: `|m_B(u) - m_B(t)| ≤ K (2+u)^p (u - t)` for `1 ≤ t ≤ u` (verbatim `AiryInputs.slow`;
  it follows from the same representation, whose `u`-derivative is again of the same form). -/
structure AiryGenusExpansion : Prop where
  expansion : ∀ (n : ℕ) (β : Fin n → ℝ), (∀ a, 0 < β a) → ∃ f : ℤ → ℝ, ∀ N : ℕ, ∃ C : ℝ,
    ∀ u : ℝ, 1 ≤ u →
      |airyMomentB β u - ∑ k ∈ Finset.Icc (-(n : ℤ)) N, f k * u ^ (-k)| ≤
        C * u ^ (-((N : ℝ) + 1))
  slow : ∀ (n : ℕ) (β : Fin n → ℝ), (∀ a, 0 < β a) → ∃ K : ℝ, ∃ p : ℕ, ∀ t u : ℝ, 1 ≤ t →
    t ≤ u → |airyMomentB β u - airyMomentB β t| ≤ K * (2 + u) ^ p * (u - t)

/-- The cited genus expansion supplies the literature input `AiryInputs` for every `m_B`. -/
theorem AiryGenusExpansion.airyInputs (h : AiryGenusExpansion) {n : ℕ} {β : Fin n → ℝ}
    (hβ : ∀ a, 0 < β a) : ∃ f : ℤ → ℝ, AiryInputs (airyMomentB β) n f := by
  obtain ⟨f, hf⟩ := h.expansion n β hβ
  exact ⟨f, ⟨hf, h.slow n β hβ⟩⟩

end MellinAveraging.AiryExpansion

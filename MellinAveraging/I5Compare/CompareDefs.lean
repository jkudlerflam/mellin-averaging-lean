import MellinAveraging.I5Compare.I5Prime
import MellinAveraging.I5Compare.ChiCoupling
import MellinAveraging.EdgeBounds.Growth

/-!
# Shared definitions of the coupling comparison (PROOF_I5prime.md §7)

* Temperatures in matrix units: `paperTauL β L a = paperTau (β a) L · L^{1/6}` (so that
  `e^{τ(G - 2√L)} = e^{-t H}`, `H = L^{1/6}(2√L - G)`).
* Edge block `{x ≥ ⌊L/4⌋}` (`edgeCut`, `edgeInd`), compression `edgeComp G = P G P`, and the
  localization error `deepErr τ c G = |𝔷(G) - 𝔷(P G P)|`.
* The coupling space: `couplingLaw L` = i.i.d. `N(0,1)` coordinates (`inl`: diagonal, `inr`: bond
  noises `r_j`); lattice-white bond `bondW j r = √(j+1) + r/2`, Dumitriu–Edelman bond
  `bondD j r = chiQuant (j+1) r` (quantile coupling), `couplingDelta x j = bondW - bondD`,
  `wMap`, `dMap` the two joint configurations.
* `edgeDev a x = a + Σ_{j ≥ ⌊L/4⌋} (|Δ_j| - a)⁺ ≥ |Δ_j|` on edge bonds.
-/

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

namespace MellinAveraging.I5Compare

/-- Temperatures in matrix units: `τ_a = paperTau(β_a, L) · L^{1/6}`. -/
def paperTauL {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : Fin n → ℝ :=
  fun a => EdgeBounds.paperTau (β a) L * (L : ℝ) ^ (1 / 6 : ℝ)

/-- The edge cut `x₀ = ⌊L/4⌋`. -/
def edgeCut (L : ℕ) : ℕ := L / 4

/-- Indicator of the edge block `{x ≥ x₀}`. -/
def edgeInd {L : ℕ} (x : Fin L) : ℝ := if edgeCut L ≤ (x : ℕ) then 1 else 0

/-- Compression `P G P` to the edge block. -/
def edgeComp {L : ℕ} (G : Matrix (Fin L) (Fin L) ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j => edgeInd i * G i j * edgeInd j

/-- The localization error `|𝔷(G) - 𝔷(P G P)|`. -/
def deepErr {L n : ℕ} (τ : Fin n → ℝ) (c : ℝ) (G : Matrix (Fin L) (Fin L) ℝ) : ℝ :=
  |thermProd τ c G - thermProd τ c (edgeComp G)|

/-- The coupling space: i.i.d. standard Gaussian coordinates. -/
def couplingLaw (L : ℕ) : Measure (Fin L ⊕ Fin L → ℝ) :=
  jointLaw (diagLaw (L := L)) fun _ => gaussianReal 0 1

/-- The lattice-white bond `√(j+1) + r/2`. -/
def bondW {L : ℕ} (j : Fin L) (r : ℝ) : ℝ := Real.sqrt ((j : ℝ) + 1) + r / 2

/-- The Dumitriu–Edelman bond `χ_{2(j+1)}/√2`, quantile-coupled to `r`. -/
def bondD {L : ℕ} (j : Fin L) (r : ℝ) : ℝ := chiQuant ((j : ℕ) + 1) r

/-- The lattice-white configuration of a coupling point. -/
def wMap {L : ℕ} (x : Fin L ⊕ Fin L → ℝ) : Fin L ⊕ Fin L → ℝ :=
  Sum.elim (diagOf x) fun j => bondW j (bondOf x j)

/-- The Dumitriu–Edelman configuration of a coupling point. -/
def dMap {L : ℕ} (x : Fin L ⊕ Fin L → ℝ) : Fin L ⊕ Fin L → ℝ :=
  Sum.elim (diagOf x) fun j => bondD j (bondOf x j)

/-- The bond difference `Δ_j = bondW - bondD`. -/
def couplingDelta {L : ℕ} (x : Fin L ⊕ Fin L → ℝ) (j : Fin L) : ℝ :=
  bondW j (bondOf x j) - bondD j (bondOf x j)

/-- `D = a + Σ_{j ≥ x₀} (|Δ_j| - a)⁺`, an upper bound of every edge `|Δ_j|`. -/
def edgeDev {L : ℕ} (a : ℝ) (x : Fin L ⊕ Fin L → ℝ) : ℝ :=
  a + ∑ j : Fin L, (if edgeCut L ≤ (j : ℕ) then max (|couplingDelta x j| - a) 0 else 0)

end MellinAveraging.I5Compare

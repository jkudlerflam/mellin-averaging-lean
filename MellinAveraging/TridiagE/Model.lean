import Mathlib
import MellinAveraging.TridiagE.Band
import MellinAveraging.TridiagDE.Model

/-!
# The deterministic tridiagonal matrix of §4.1 with `Ω = e^m` (eq:cl-abprime, current version)

The same matrix as `TridiagDE.Model` (one infinite real symmetric tridiagonal matrix, nested
corners `G_L`, diagonal `a_i = -i^{-1/6} V(y_i)`, off-diagonal `b_i = √i - ½ i^{-1/6} W(y_i)`,
`y_i = (3/2) i^{2/3}`), with the current schedule of §4.1: at the band `m = m(y)`
(`TridiagE.bandScale`, threshold `e^{(8m)³}`), the band limit is `Ω = e^m` and `Q = 2^{(8m)²}`:
* `V₀(y) = Σ_{Q<p≤eQ} α_p cos(ω_p y)`, `ω_p = Ω log(p/Q)`;
* `W₀(y) = Σ_{4Q<p≤4eQ} α_p cos(ω_p y)`, `ω_p = Ω log(p/4Q)`;
* `α_p = √((2Ω log p/(πp))(1 - ω_p/Ω))`; `V`, `W` are `V₀`, `W₀` pruned separately on unit cells
  at the threshold `36(C+1)√m`.

`Ω` is written `Real.exp 1 ^ m` (`= Real.exp m`, `ePow_eq_exp`). The prime windows
(`PrimeNoise.primeWindow`, `TridiagDE.primeWindowW`, `TridiagDE.primeWindowDE`), the depth-vector
machinery (`nearNoiseDE`, `nearZDE`, `taylorPolyDE`, `prefS`, `posS`, …) and `cornerDepth` do not
involve the schedule and are reused. Every declaration below shadows the one of the same name in
`TridiagDE.Model`.
-/

open MeasureTheory Matrix Finset NormedSpace

noncomputable section

namespace MellinAveraging.TridiagE

open MellinAveraging.CornerPhase MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerInputs MellinAveraging.WhiteNoiseLimit.CornerModel
  MellinAveraging.TridiagDE

/-! ### Frequencies, amplitudes -/

/-- The frequencies: `Ω log(p/4Q)` on the bond primes, `Ω log(p/Q)` otherwise, `Ω = e^m`. -/
def omegaDE (m p : ℕ) : ℝ :=
  if p ∈ primeWindowW m then PrimeNoise.omega (Real.exp 1 ^ m) (4 * 2 ^ ((8 * m) ^ 2)) p
  else PrimeNoise.omega (Real.exp 1 ^ m) (2 ^ ((8 * m) ^ 2)) p

/-- The (Fejér) weights `α_p = √((2Ω log p/(πp)) (1 - ω_p/Ω))`, `Ω = e^m`. -/
def ampDE (m p : ℕ) : ℝ :=
  Real.sqrt (2 * Real.exp 1 ^ m * Real.log p / (Real.pi * p) * (1 - omegaDE m p / Real.exp 1 ^ m))

/-- The site amplitudes `α_p 1[p site prime]`. -/
def ampV (m p : ℕ) : ℝ := if p ∈ PrimeNoise.primeWindow m then ampDE m p else 0

/-- The bond amplitudes `α_p 1[p bond prime]`. -/
def ampW (m p : ℕ) : ℝ := if p ∈ primeWindowW m then ampDE m p else 0

/-- `V₀^θ(y) = Σ_p α^V_p cos(ω_p y + θ_p)`. -/
def noiseV (m : ℕ) (θ : primeWindowDE m → ℝ) (y : ℝ) : ℝ :=
  ∑ p : primeWindowDE m, ampV m p * Real.cos (omegaDE m p * y + θ p)

/-- `W₀^θ(y) = Σ_p α^W_p cos(ω_p y + θ_p)`. -/
def noiseW (m : ℕ) (θ : primeWindowDE m → ℝ) (y : ℝ) : ℝ :=
  ∑ p : primeWindowDE m, ampW m p * Real.cos (omegaDE m p * y + θ p)

/-- The phases of the edge `e`: `θ_p = ω_p e`. -/
def edgePhaseDE (m : ℕ) (e : ℝ) : primeWindowDE m → ℝ := fun p => omegaDE m p * e

/-- The unpruned site sum `V₀` of band `m`. -/
def V0DE (m : ℕ) : ℝ → ℝ := noiseV m 0

/-- The unpruned bond sum `W₀` of band `m`. -/
def W0DE (m : ℕ) : ℝ → ℝ := noiseW m 0

/-! ### The corner -/

/-- The pruned site potential `V` (band of `y`, threshold `36(C+1)√m`). -/
def paperVDE (C y : ℝ) : ℝ :=
  EdgeOperator.prune (V0DE (bandScale y)) (Bband C (bandScale y)) y

/-- The pruned bond potential `W`. -/
def paperWDE (C y : ℝ) : ℝ :=
  EdgeOperator.prune (W0DE (bandScale y)) (Bband C (bandScale y)) y

/-- The site coupling `U_j = -L^{1/6} a_{j+1} = (L/(j+1))^{1/6} V(y_{j+1})`. -/
def siteCoupDE (C : ℝ) (L j : ℕ) : ℝ :=
  ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) * paperVDE C (CorrelatedDiag.ySite j)

/-- The bond coupling `B_j = -L^{1/6} (b_{j+1} - √(j+1)) = ½ (L/(j+1))^{1/6} W(y_{j+1})`. -/
def bondCoupDE (C : ℝ) (L j : ℕ) : ℝ :=
  ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 * paperWDE C (CorrelatedDiag.ySite j)

/-- **The rank-`L` corner `G_L`** of eq:cl-abprime (current schedule): diagonal
`a_{j+1} = -(j+1)^{-1/6} V(y_{j+1})`, off-diagonal `b_{j+1} = √(j+1) - ½ (j+1)^{-1/6} W(y_{j+1})`. -/
def cornerMatDE (C : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  SAO.tridiag (fun j : Fin L => -(((j : ℝ) + 1) ^ (-(1 : ℝ) / 6)) * paperVDE C (CorrelatedDiag.ySite j))
    (fun j => √((j : ℝ) + 1) -
      ((j : ℝ) + 1) ^ (-(1 : ℝ) / 6) / 2 * paperWDE C (CorrelatedDiag.ySite j))

/-- The noise matrix in edge units, `N = tridiag(U, B)`. -/
def noiseMatDE (C : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  SAO.tridiag (fun j : Fin L => siteCoupDE C L j) (bondCoupDE C L)

/-- The thermal product of the rank-`L` corner, `𝔷_L(v)`, `τ_a = τ_L(β_a)`. -/
def cornerZDE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℂ → ℂ :=
  thermalZM (paperEdgeOp L) (noiseMatDE C L) (fun a => EdgeBounds.paperTau (β a) L)

/-- `F_L = Re 𝔷_L(1) = Π_a Tr e^{-τ_a L^{1/6}(2√L - G_L)}`. -/
def cornerFDE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℝ := (cornerZDE C β L 1).re

/-- The staircase `F(v) = F_{⌊2^v⌋}`. -/
def cornerStairDE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) : ℝ → ℝ :=
  RankAverage.rankExtension (cornerFDE C β)

/-! ### Depth vectors, reference values, the Gaussian model -/

/-- The depth vector of the rank-`L` corner. -/
def nearValsDE (C : ℝ) (L D : ℕ) : Fin (D + D) → ℝ :=
  Fin.append (fun dd : Fin D => siteCoupDE C L (L - 1 - dd))
    (fun dd : Fin D => if (dd : ℕ) + 2 ≤ L then bondCoupDE C L (L - 2 - dd) else 0)

/-- The reference depth vector of the rank `Lr` at the phases `θ` (unpruned `V₀`, `W₀`). -/
def refValDE (k Lr D : ℕ) (θ : primeWindowDE k → ℝ) : Fin (D + D) → ℝ :=
  Fin.append (fun dd : Fin D => prefS Lr dd * noiseV k θ (posS Lr dd))
    (fun dd : Fin D => prefB Lr dd * noiseW k θ (posB Lr dd))

/-- The Gaussian model coefficients: `a^G_i = Σ_l M(i, l) g_l`, `l = (p, cos/sin)`. -/
def refMDE (k Lr D : ℕ) (i : Fin (D + D)) (l : primeWindowDE k × Bool) : ℝ :=
  Fin.append
    (fun dd : Fin D => prefS Lr dd * (ampV k l.1 / √2) *
      (if l.2 then Real.sin (omegaDE k l.1 * posS Lr dd)
        else Real.cos (omegaDE k l.1 * posS Lr dd)))
    (fun dd : Fin D => prefB Lr dd * (ampW k l.1 / √2) *
      (if l.2 then Real.sin (omegaDE k l.1 * posB Lr dd)
        else Real.cos (omegaDE k l.1 * posB Lr dd))) i

/-- The Gaussian model of the reference depth vector. -/
def refValDEG (k Lr D : ℕ) (g : primeWindowDE k × Bool → ℝ) : Fin (D + D) → ℝ :=
  fun i => ∑ l, refMDE k Lr D i l * g l

/-- **The band-limited Gaussian model** of the rank-`L` corner near its edge. -/
def gaussZDE {n : ℕ} (β : Fin n → ℝ) (k L D : ℕ) (v : ℂ) : ℂ :=
  ∫ g, nearZDE β L D (refValDEG k L D g) v
    ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool))

/-- The Gaussian model at the rank `L` with its own band and depth. -/
def gaussZDEr {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℂ → ℂ :=
  gaussZDE β (rankBand L) L (cornerDepth β L)

end MellinAveraging.TridiagE

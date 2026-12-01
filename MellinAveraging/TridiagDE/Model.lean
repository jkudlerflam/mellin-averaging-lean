import Mathlib
import MellinAveraging.WhiteNoiseLimit.CornerSize

/-!
# The deterministic tridiagonal matrix with site and bond noise (§4.2, eq:cl-abprime)

One infinite real symmetric tridiagonal matrix, nested top-left corners `G_L`, with
* diagonal `a_i = -i^{-1/6} V(y_i)`,
* off-diagonal `b_i = √i - ½ i^{-1/6} W(y_i)` (between the sites `i` and `i+1`), `y_i = (3/2) i^{2/3}`,

where at the prime band `m = m(y)` (`CornerPhase.bandScale`), `Ω = 2^m`, `Q = 2^{(8m)²}`:
* `V₀(y) = Σ_{Q<p≤eQ} α_p cos(ω_p y)`, `ω_p = Ω log(p/Q)`;
* `W₀(y) = Σ_{4Q<p≤4eQ} α_p cos(ω_p y)`, `ω_p = Ω log(p/4Q)`;
* `α_p = √((2Ω log p/(πp))(1 - ω_p/Ω))` (Fejér weights: the phase-averaged two-point function is
  `2 sin²(Ωz/2)/(πΩz²) ≥ 0`, total mass `1`); `V`, `W` are `V₀`, `W₀` pruned separately on unit cells at the
  threshold `36(C+1)√m` (`EdgeOperator.prune`, as for the √2·V model).

Since `e < 4` the two prime windows are disjoint (`primeWindowDE = primeWindow ∪ primeWindowW`);
all frequencies are `Ω log(p/Q_p)`, `Q_p ∈ {Q, 4Q}` a power of two (`omegaDE`).

In edge units `L^{1/6}(2√L - G_L) = H₀ + N`, `H₀ = paperEdgeOp L`, with the noise matrix
`N = tridiag(U, B)` (`noiseMatDE`): `U_j = (L/(j+1))^{1/6} V(y_{j+1})` on the site `j`,
`B_j = ½ (L/(j+1))^{1/6} W(y_{j+1})` on the bond `(j, j+1)` (`edgeOp_eq`). The thermal product at
coupling `v` is `𝔷_L(v) = Π_a Tr e^{-τ_a (H₀ + v N)}` (`cornerZDE`), `F_L = Re 𝔷_L(1)`, and the
staircase is `F(v) = F_{⌊2^v⌋}` (`cornerStairDE`).

## Depth vectors
Near the edge the noise is described by a **depth vector** `a : Fin (D + D) → ℝ`: the first `D`
entries are the site values at the depths `dd < D` (site `L-1-dd`), the last `D` the bond values
at the depths `dd < D` (bond `(L-2-dd, L-1-dd)`). `nearNoiseDE L D a` is the noise matrix of a
depth vector (zero beyond the depth `D`), `nearValsDE C L D` the depth vector of the corner, and
`nearZDE β L D a` the thermal product of `H₀ + v · nearNoiseDE L D a`; `taylorPolyDE β L D d a` is
the real part of its Taylor polynomial of degree `d` at `v = 1`, a function of the depth vector.

## Phases and the Gaussian model
`refValDE k Lr D θ` is the depth vector with the unpruned `V₀`, `W₀` at the relative positions of
the reference rank `Lr` and phases `θ : primeWindowDE k → ℝ` (`θ_p = ω_p y_{L+1}` for the rank
`L`); `refValDEG k Lr D g` is its Gaussian model (independent standard Gaussians `g_{p,cos/sin}`,
same covariance; the site and bond fields are independent since their primes are disjoint), and
`gaussZDE β k L D v = E_G nearZDE β L D (refValDEG k L D g) v`.
-/

open MeasureTheory Matrix Finset NormedSpace

noncomputable section

namespace MellinAveraging.TridiagDE

open MellinAveraging.CornerPhase MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerInputs MellinAveraging.WhiteNoiseLimit.CornerModel

/-! ### Prime windows, frequencies, amplitudes -/

/-- The bond primes of band `m`: `4Q < p ≤ 4eQ`, `Q = 2^{(8m)²}`. -/
def primeWindowW (m : ℕ) : Finset ℕ :=
  Finset.filter Nat.Prime
    (Finset.Ioc (4 * 2 ^ ((8 * m) ^ 2)) ⌊4 * Real.exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊)

/-- All primes of band `m` (site primes `(Q, eQ]` and bond primes `(4Q, 4eQ]`). -/
def primeWindowDE (m : ℕ) : Finset ℕ := PrimeNoise.primeWindow m ∪ primeWindowW m

/-- The frequencies: `Ω log(p/4Q)` on the bond primes, `Ω log(p/Q)` otherwise. -/
def omegaDE (m p : ℕ) : ℝ :=
  if p ∈ primeWindowW m then PrimeNoise.omega (2 ^ m) (4 * 2 ^ ((8 * m) ^ 2)) p
  else PrimeNoise.omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p

/-- The (Fejér) weights `α_p = √((2Ω log p/(πp)) (1 - ω_p/Ω))`, `Ω = 2^m`: after phase averaging
the two-point function is `2 sin²(Ωz/2)/(πΩz²) ≥ 0`, of total mass `1`. -/
def ampDE (m p : ℕ) : ℝ :=
  Real.sqrt (2 * 2 ^ m * Real.log p / (Real.pi * p) * (1 - omegaDE m p / 2 ^ m))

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

/-- The bond coupling `B_j = -L^{1/6} (b_{j+1} - √(j+1)) = ½ (L/(j+1))^{1/6} W(y_{j+1})` on the
bond `(j, j+1)`. -/
def bondCoupDE (C : ℝ) (L j : ℕ) : ℝ :=
  ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 * paperWDE C (CorrelatedDiag.ySite j)

/-- The rank-`L` corner `G_L` of eq:cl-abprime: diagonal `a_{j+1} = -(j+1)^{-1/6} V(y_{j+1})`,
off-diagonal `b_{j+1} = √(j+1) - ½ (j+1)^{-1/6} W(y_{j+1})`. -/
def cornerMatDE (C : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  SAO.tridiag (fun j : Fin L => -(((j : ℝ) + 1) ^ (-(1 : ℝ) / 6)) * paperVDE C (CorrelatedDiag.ySite j))
    (fun j => √((j : ℝ) + 1) -
      ((j : ℝ) + 1) ^ (-(1 : ℝ) / 6) / 2 * paperWDE C (CorrelatedDiag.ySite j))

/-- The noise matrix in edge units, `N = tridiag(U, B)`. -/
def noiseMatDE (C : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  SAO.tridiag (fun j : Fin L => siteCoupDE C L j) (bondCoupDE C L)

/-- The thermal product of `H₀ + z M` at complex coupling `z`:
`Π_a Tr e^{-t_a (H₀ + z M)}`. -/
def thermalZM {N n : ℕ} (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∏ a, trace (exp ((-(t a : ℂ)) • (H₀.map (fun x : ℝ => (x : ℂ)) +
    z • M.map (fun x : ℝ => (x : ℂ)))))

/-- The thermal product of the rank-`L` corner, `𝔷_L(v)`, `τ_a = τ_L(β_a)`. -/
def cornerZDE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℂ → ℂ :=
  thermalZM (paperEdgeOp L) (noiseMatDE C L) (fun a => EdgeBounds.paperTau (β a) L)

/-- `F_L = Re 𝔷_L(1) = Π_a Tr e^{-τ_a L^{1/6}(2√L - G_L)}`. -/
def cornerFDE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℝ := (cornerZDE C β L 1).re

/-- The staircase `F(v) = F_{⌊2^v⌋}`. -/
def cornerStairDE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) : ℝ → ℝ :=
  RankAverage.rankExtension (cornerFDE C β)

/-! ### Depth vectors -/

/-- The site part of a depth vector, placed at the sites `L-1-dd`. -/
def depthSiteN (L D : ℕ) (a : Fin (D + D) → ℝ) (j : ℕ) : ℝ :=
  if h : L - 1 - j < D ∧ j < L then a (Fin.castAdd D ⟨L - 1 - j, h.1⟩) else 0

/-- The bond part of a depth vector, placed at the bonds `(L-2-dd, L-1-dd)`. -/
def depthBondN (L D : ℕ) (a : Fin (D + D) → ℝ) (j : ℕ) : ℝ :=
  if h : L - 2 - j < D ∧ j + 2 ≤ L then a (Fin.natAdd D ⟨L - 2 - j, h.1⟩) else 0

/-- The noise matrix of a depth vector (zero beyond the depth `D`). -/
def nearNoiseDE (L D : ℕ) (a : Fin (D + D) → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  SAO.tridiag (fun j : Fin L => depthSiteN L D a j) (depthBondN L D a)

/-- The depth vector of the rank-`L` corner: `U` at the sites `L-1-dd`, `B` at the bonds
`(L-2-dd, L-1-dd)`, `dd < D`. -/
def nearValsDE (C : ℝ) (L D : ℕ) : Fin (D + D) → ℝ :=
  Fin.append (fun dd : Fin D => siteCoupDE C L (L - 1 - dd))
    (fun dd : Fin D => if (dd : ℕ) + 2 ≤ L then bondCoupDE C L (L - 2 - dd) else 0)

/-- The thermal product of `H₀ + v · nearNoiseDE L D a` at the temperatures `τ_L(β_a)`. -/
def nearZDE {n : ℕ} (β : Fin n → ℝ) (L D : ℕ) (a : Fin (D + D) → ℝ) : ℂ → ℂ :=
  thermalZM (paperEdgeOp L) (nearNoiseDE L D a) (fun b => EdgeBounds.paperTau (β b) L)

/-- The real part of the Taylor polynomial of degree `d` of `nearZDE` at `v = 1`. -/
def taylorPolyDE {n : ℕ} (β : Fin n → ℝ) (L D d : ℕ) (a : Fin (D + D) → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (nearZDE β L D a) j).re

/-! ### Reference values, phases and the Gaussian model -/

/-- The site prefactor at depth `dd` of the rank `Lr`: `(Lr/(Lr-dd))^{1/6}` (site `Lr-1-dd`). -/
def prefS (Lr dd : ℕ) : ℝ := ((Lr : ℝ) / ((Lr : ℝ) - dd)) ^ ((1 : ℝ) / 6)

/-- The bond prefactor at depth `dd`: `½ (Lr/(Lr-1-dd))^{1/6}` (bond `(Lr-2-dd, Lr-1-dd)`). -/
def prefB (Lr dd : ℕ) : ℝ := ((Lr : ℝ) / ((Lr : ℝ) - dd - 1)) ^ ((1 : ℝ) / 6) / 2

/-- The edge-relative position of the site of depth `dd`: `y_{Lr-dd} - y_{Lr+1}`. -/
def posS (Lr dd : ℕ) : ℝ := CorrelatedDiag.ySite (Lr - 1 - dd) - EdgeWindow.rankEdge Lr

/-- The edge-relative position of the bond of depth `dd`: `y_{Lr-1-dd} - y_{Lr+1}`. -/
def posB (Lr dd : ℕ) : ℝ := CorrelatedDiag.ySite (Lr - 2 - dd) - EdgeWindow.rankEdge Lr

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

/-- **The band-limited Gaussian model** of the rank-`L` corner near its edge:
`Z(v) = E_G Π_a Tr e^{-τ_a (H₀ + v N^G)}`, `N^G` the Gaussian site and bond fields at the depths
`< D`. -/
def gaussZDE {n : ℕ} (β : Fin n → ℝ) (k L D : ℕ) (v : ℂ) : ℂ :=
  ∫ g, nearZDE β L D (refValDEG k L D g) v
    ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool))

/-- The Gaussian model at the rank `L` with its own band and depth. -/
def gaussZDEr {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℂ → ℂ :=
  gaussZDE β (rankBand L) L (cornerDepth β L)

end MellinAveraging.TridiagDE

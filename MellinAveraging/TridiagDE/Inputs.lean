import Mathlib
import MellinAveraging.TridiagDE.Model

/-!
# Named inputs of the site + bond noise construction (§4.2, eq:cl-abprime)

The headline theorem for the deterministic tridiagonal matrix with site and bond noise takes,
besides the published inputs, the following structures (each a statement about concrete objects of
`TridiagDE.Model`; each is discharged in its own module):

* `DECornerInputs β C` — the analytic inputs I1′–I3′ for the corner with bond noise:
  `bound` (I1′: `|𝔷_L(v)| ≤ K u^A` for `|v| ≤ 2`; complex coupling with bond noise via
  `|Tr e^{-t(A + iτN)}| ≤ Tr e^{-tA}` and the bond–site identity in the energy bound),
  `weights` (I2′: the Duhamel word expansion of the near thermal product in the depth vector, with
  its `ℓ¹` bound) and `localize` (I3′: Dirichlet decoupling at the corner depth: the Taylor
  polynomial of `𝔷_L` is that of the near thermal product of the corner's own depth vector, up to
  `2^{-k}`). Module: `MellinAveraging/BondNoise/`.
* `DECrossRank β` — cross-rank stability: the Taylor polynomials `taylorPolyDE` of two ranks `L`,
  `L_r` of one rank window agree on bounded depth vectors up to
  `K u^A (|L - L_r|/L_r)^{1/4} Σ_j ((1+Σβ) M)^j`. Not discussed in the paper. Module:
  `MellinAveraging/CrossRank/`.
* `DEGaussI4 β` (in `TridiagDE/GaussInputs.lean`, which imports `I4/PositivityDE.lean`) — I4′
  for the band-limited Gaussian model: the exchange of `E_G` with the Taylor expansion, the
  real-coupling bound for the shifted model `Z^s(2) ≤ K u^A` (the Taylor tail of `Z` is dominated
  by `Z^s(R)/R^{m+1}`, `I4.deGauss_tail_dom`), and the Gaussian second moment of the truncated
  Taylor polynomial. Module: `MellinAveraging/I4/`.
* `DEWhiteI5 β c` — steps 3–5 of the identification chain: the band-limited Gaussian model is the
  Airy moment `m_B(log₂ L)` up to `K u^A 2^{-c k}` (band-limited → lattice-white `O(u^A Ω^{-1})`,
  lattice-white → Dumitriu–Edelman `L^{-1/2}`, DE corners = GUE_L, EFBL `L^{-2/3}`). Modules:
  `I5Compare/` and the band-limited → lattice-white comparison.
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.TridiagDE

open MellinAveraging.CornerPhase MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerInputs MellinAveraging.WhiteNoiseLimit.CornerModel

/-- **I1′–I3′ for the corner with site and bond noise.**
* `bound` (I1′): for `L ≥ L₀` and `|v| ≤ 2`, `‖𝔷_L(v)‖ ≤ K (1 + log₂ L)^A`.
* `weights` (I2′): for `L ≥ L₀` and `4D ≤ L` there are word weights `w_j(z)`, `z : Fin j → depth
  slots` (sites and bonds), with `Σ_z |w_j(z)| ≤ (3 Σ_a β_a)^j/j! · traceBound β L`, such that for
  every depth vector `a` and degree `d`, `taylorPolyDE β L D d a = Σ_{j≤d} Σ_z w_j(z) Π_r a_{z_r}`.
* `localize` (I3′): for `L₀ ≤ L ≤ L_r`, band `k ≥ 1` with `2^{(8k)³} ≤ L` and `4 D ≤ L`,
  `D = cornerDepth β L_r`, the Taylor polynomial of degree `k` of `𝔷_L` is that of the near
  thermal product of the corner's own depth vector up to `2^{-k}`. -/
structure DECornerInputs {n : ℕ} (β : Fin n → ℝ) (C : ℝ) : Prop where
  bound : ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ v : ℂ, ‖v‖ ≤ 2 →
    ‖cornerZDE C β L v‖ ≤ K * (1 + Real.logb 2 L) ^ A
  weights : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ D, 4 * D ≤ L →
    ∃ w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ,
      (∀ j, ∑ z : Fin j → Fin (D + D), |w j z| ≤
        (3 * ∑ a, β a) ^ j / j.factorial * traceBound β L) ∧
      ∀ (a : Fin (D + D) → ℝ) (d : ℕ), taylorPolyDE β L D d a = sitePoly w d a
  localize : ∃ L₀ : ℕ, ∀ L Lr k : ℕ, L₀ ≤ L → L ≤ Lr → 1 ≤ k →
    (2 : ℝ) ^ ((8 * k) ^ 3) ≤ L → 4 * cornerDepth β Lr ≤ L →
    ‖∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff (cornerZDE C β L) j -
      ∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff
        (nearZDE β L (cornerDepth β Lr) (nearValsDE C L (cornerDepth β Lr))) j‖ ≤ 1 / 2 ^ k

/-- **Cross-rank stability** for the site + bond noise corner (a step the paper does not
discuss): the Taylor polynomials of the near thermal products of two ranks `L`, `L_r`
(`2|L - L_r| ≤ L_r`, `8D ≤ L_r`), as functions of the depth vector, agree on depth vectors bounded
by `M ≥ 0` up to `K (1 + log₂ L_r)^A (|L - L_r|/L_r)^{1/4} Σ_{j≤d} ((1 + Σ_a|β_a|) M)^j`. -/
structure DECrossRank {n : ℕ} (β : Fin n → ℝ) : Prop where
  poly : ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L Lr D d : ℕ, L₀ ≤ Lr → 8 * D ≤ Lr →
    2 * |(L : ℝ) - Lr| ≤ Lr → ∀ (a : Fin (D + D) → ℝ) (M : ℝ), 0 ≤ M → (∀ i, |a i| ≤ M) →
      |taylorPolyDE β L D d a - taylorPolyDE β Lr D d a| ≤
        K * (1 + Real.logb 2 Lr) ^ A * (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) *
          ∑ j ∈ Finset.range (d + 1), ((1 + ∑ b, |β b|) * M) ^ j

/-- **(I5′ chain) The band-limited Gaussian model is the Airy moment**, with rate exponent `c`:
`|Re Z(1) - m_B(log₂ L)| ≤ K (1 + log₂ L)^A 2^{-c k}`, `k = rankBand L` (`2^{-k} = Ω^{-1}`). -/
structure DEWhiteI5 {n : ℕ} (β : Fin n → ℝ) (c : ℝ) : Prop where
  rate : ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
    |(gaussZDEr β L 1).re - AiryExpansion.airyMomentB β (Real.logb 2 L)| ≤
      K * (1 + Real.logb 2 L) ^ A * (2 : ℝ) ^ (-(c * rankBand L))

end MellinAveraging.TridiagDE

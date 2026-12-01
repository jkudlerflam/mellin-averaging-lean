import Mathlib
import MellinAveraging.CornerLocalize

/-!
# The Gaussian model of the corner, and the named inputs I4, I5 and cross-rank stability (§4.2)

For the deterministic tridiagonal construction, the rank average over one rank window is compared
(through uniform phases, `CornerWick`) with a **Gaussian model at a reference rank `L`**: the free
edge operator `paperEdgeOp L` at the temperatures `τ_L(β_a)`, with the potential of the corner
replaced, at the depths `dd < D` below the edge, by the Gaussian field with the covariance of the
prime noise,
`a^G_dd = c'_dd Σ_p (α_p/√2) (g_{p,0} cos(ω_p ŷ_dd) + g_{p,1} sin(ω_p ŷ_dd))`
(`refSiteG`; same prefactors `c'` and edge-relative positions `ŷ` as `CornerPhase.refSite`),
and `0` beyond the depth `D` (`depthEmbed`). `gaussZ β k L D v = E_G Π_a Tr e^{-τ_a(H₀ + v U^G)}`.

## Named inputs (structures; their fields are hypotheses of the headline theorem)
* `GaussianGrowthI4` (I4): `gaussZ` is entire, grows at most like `u^A e^{c|v|⁴}`, its Taylor
  polynomial of degree `d` is the Gaussian average of the site polynomial (the Duhamel weights of
  the reference rank), and that site polynomial has a second moment `≤ u^A`.
* `WhiteNoiseRateI5 β c` (I5): `|Re gaussZ(1) - m_B(log₂ L)| ≤ K (1 + log₂ L)^A 2^{-c k}`, `k` the
  prime band of the rank. **Not in the literature** (stochastic Airy operator with a rate).
* `CrossRankStability` (not discussed in the paper): the Duhamel word weights of the free edge
  operators of two ranks `L`, `L_r` of one rank window, reindexed by depth below the edge, are
  close. The paper treats the edge operator `-∂² + x` as rank independent; for the discrete
  `L^{1/6}(2√L - G_L)` the rank dependence across a window (`|L - L_r| ~ L^{2/3}`) is a relative
  `O(L^{-1/3})` perturbation of its kinetic part.

The depth `cornerDepth β L = 2 ⌈κ_β (1 + log₂ L)³ L^{1/3}⌉` (edge region `X ~ u³` in the
continuum variable; any `X ≳ u^{8/3}` would do) and the band `rankBand L` are fixed here so that
the inputs are statements about concrete objects.
-/

open MeasureTheory Matrix Finset

noncomputable section

namespace MellinAveraging.WhiteNoiseLimit.CornerModel

open MellinAveraging.CornerPhase MellinAveraging.CornerLocalize
  MellinAveraging.WhiteNoiseLimit.CornerInputs

/-! ### The Gaussian model of the reference site values -/

/-- The coefficient matrix of the Gaussian model: `a^G_dd = Σ_l M(dd, l) g_l`,
`l = (p, cos/sin)`. -/
def refM (k Lr D : ℕ) (dd : Fin D) (l : PrimeNoise.primeWindow k × Bool) : ℝ :=
  refPref Lr dd * (PrimeNoise.amp (2 ^ k) l.1 / √2) *
    (if l.2 then Real.sin (PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) l.1 * refPos Lr dd)
      else Real.cos (PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) l.1 * refPos Lr dd))

/-- The Gaussian model of the reference site values (`CornerPhase.refSite` with independent
standard Gaussians in place of the uniform phases; same covariance). -/
def refSiteG (k Lr D : ℕ) (g : PrimeNoise.primeWindow k × Bool → ℝ) (dd : Fin D) : ℝ :=
  ∑ l, refM k Lr D dd l * g l

/-- The values at depths `dd < D` placed at the sites `L - 1 - dd` of `Fin L`, `0` elsewhere. -/
def depthEmbed (L D : ℕ) (a : Fin D → ℝ) (j : Fin L) : ℝ :=
  if h : L - 1 - (j : ℕ) < D then a ⟨L - 1 - (j : ℕ), h⟩ else 0

/-- The Gaussian model of the rank-`L` corner at coupling `v` (one draw `g`). -/
def modelZ {n : ℕ} (β : Fin n → ℝ) (k L D : ℕ) (g : PrimeNoise.primeWindow k × Bool → ℝ) :
    ℂ → ℂ :=
  thermalZ (paperEdgeOp L) (depthEmbed L D (refSiteG k L D g))
    (fun a => EdgeBounds.paperTau (β a) L)

/-- **The Gaussian average** `Z(v) = E_G 𝔷^G(v)` of the model thermal product. -/
def gaussZ {n : ℕ} (β : Fin n → ℝ) (k L D : ℕ) (v : ℂ) : ℂ :=
  ∫ g, modelZ β k L D g v ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool))

/-- The Duhamel word weights of the rank-`L` corner on the depths `dd < D`. -/
def refWeights {n : ℕ} (β : Fin n → ℝ) (L D : ℕ) : (j : ℕ) → (Fin j → Fin D) → ℝ :=
  depthWeights (cornerWeights β L) D

/-- The prime band of the rank `L`: the band of its edge `y_{L+1}`. -/
def rankBand (L : ℕ) : ℕ := bandScale (EdgeWindow.rankEdge L)

/-- The depth constant `κ_β = 4 (log(1200 n²) + n + 4 + log(1 + Σβ)) (1 + Σ 1/β_a)`. -/
def depthConst {n : ℕ} (β : Fin n → ℝ) : ℝ :=
  4 * (|Real.log (1200 * (n : ℝ) ^ 2)| + n + 4 + Real.log (1 + ∑ a, |β a|)) *
    (1 + ∑ a, |β a|⁻¹)

/-- The depth of the edge region of the rank `L`: `2 ⌈κ_β (1 + log₂ L)³ L^{1/3}⌉`. -/
def cornerDepth {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℕ :=
  2 * ⌈depthConst β * (1 + Real.logb 2 L) ^ 3 * (L : ℝ) ^ ((1 : ℝ) / 3)⌉₊

/-- The Gaussian model at the rank `L` with its own band and depth. -/
def gaussZr {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℂ → ℂ :=
  gaussZ β (rankBand L) L (cornerDepth β L)

/-! ### The named inputs -/

/-- **(I4) Gaussian growth of the model.** For every rank `L ≥ L₀` (band `k = rankBand L`, depth
`D = cornerDepth β L`, Taylor degree `k`):
* `entire`: `v ↦ E_G 𝔷^G(v)` is entire;
* `growth`: `|E_G 𝔷^G(v)| ≤ K (1 + log₂ L)^A e^{c₄|v|⁴}` (quartic: local-time exponential moments);
* `taylor`: the real part of its Taylor polynomial of degree `k` is the Gaussian average of the
  site polynomial `Σ_{j≤k} Σ_z w_j(z) Π_r a^G_{z_r}` with the Duhamel weights of the rank `L`
  (exchange of `E_G` and the Taylor expansion);
* `second_moment`: the Gaussian second moment of that site polynomial is `≤ K (1 + log₂ L)^A`
  (needed for the `√(ε M)` bad-rank bound). -/
structure GaussianGrowthI4 {n : ℕ} (β : Fin n → ℝ) : Prop where
  entire : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → Differentiable ℂ (gaussZr β L)
  growth : ∃ K A c₄ : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ v : ℂ,
    ‖gaussZr β L v‖ ≤ K * (1 + Real.logb 2 L) ^ A * Real.exp (c₄ * ‖v‖ ^ 4)
  taylor : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
    (∑ j ∈ Finset.range (rankBand L + 1), PrimeNoise.taylorCoeff (gaussZr β L) j).re =
      ∫ g, sitePoly (refWeights β L (cornerDepth β L)) (rankBand L)
          (refSiteG (rankBand L) L (cornerDepth β L) g)
        ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow (rankBand L) × Bool))
  second_moment : ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
    ∫ g, sitePoly (refWeights β L (cornerDepth β L)) (rankBand L)
          (refSiteG (rankBand L) L (cornerDepth β L) g) ^ 2
        ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow (rankBand L) × Bool)) ≤
      K * (1 + Real.logb 2 L) ^ A

/-- **(I5) The white-noise rate, with rate exponent `c`.** For every rank `L ≥ L₀`, the Gaussian
model thermal product at coupling `1` is the Airy moment at `u_L = log₂ L` up to
`K (1 + u_L)^A 2^{-c k}`, `k = rankBand L` the prime scale (`2^{-k} ≈ e^{-c₀ u^{1/3}}`). The paper
asserts this with `c = 1` ("which by the variance above is the average over white noise, the Airy
moment"); it is not in the literature. -/
structure WhiteNoiseRateI5 {n : ℕ} (β : Fin n → ℝ) (c : ℝ) : Prop where
  rate : ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
    |(gaussZr β L 1).re - AiryExpansion.airyMomentB β (Real.logb 2 L)| ≤
      K * (1 + Real.logb 2 L) ^ A * (2 : ℝ) ^ (-(c * rankBand L))

/-- **Cross-rank stability of the free edge operator** (a step the paper does not discuss): the
Duhamel site polynomials of the corners of two ranks `L`, `L_r` with `2|L - L_r| ≤ L_r`, written on
the depths below the edge (`dd ↦` site `L - 1 - dd`, resp. `L_r - 1 - dd`), `8D ≤ L_r`, agree on
depth vectors bounded by `M ≥ 0` up to `Σ_{j≤d} δ_j M^j`,
`δ_j = K (1 + log₂ L_r)^A (|L - L_r|/L_r)^{1/4} (1 + Σ_a|β_a|)^j`. (Site-polynomial form: the word
weights `cornerWeights` are a choice, fixed only up to permutations within a word class. The
expected size is `(|L - L_r|/L_r) · poly(u) (Στ)^j/j!`; across one rank window
`|L - L_r|/L_r ~ L^{-1/3}`.) -/
structure CrossRankStability {n : ℕ} (β : Fin n → ℝ) : Prop where
  poly : ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L Lr D d : ℕ, L₀ ≤ Lr → 8 * D ≤ Lr →
    2 * |(L : ℝ) - Lr| ≤ Lr → ∀ (a : Fin D → ℝ) (M : ℝ), 0 ≤ M → (∀ i, |a i| ≤ M) →
      |sitePoly (refWeights β L D) d a - sitePoly (refWeights β Lr D) d a| ≤
        ∑ j ∈ Finset.range (d + 1), K * (1 + Real.logb 2 Lr) ^ A *
          (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) * (1 + ∑ a, |β a|) ^ j * M ^ j

/-! ### Basic facts -/

lemma depthEmbed_siteOfDepth {L D : ℕ} (h : D ≤ L) (a : Fin D → ℝ) (dd : Fin D) :
    depthEmbed L D a (siteOfDepth L D h dd) = a dd := by
  have hdd := dd.isLt
  have e : L - 1 - (L - 1 - (dd : ℕ)) = dd := by omega
  unfold depthEmbed siteOfDepth
  simp only [e, dd.isLt, ↓reduceDIte]

lemma depthEmbed_of_lt {L D : ℕ} (a : Fin D → ℝ) (j : Fin L) (hj : (j : ℕ) < L - D) :
    depthEmbed L D a j = 0 := by
  unfold depthEmbed
  have : ¬ (L - 1 - (j : ℕ) < D) := by omega
  simp only [this, ↓reduceDIte]

/-- The site polynomial of the embedded depth values is the depth-weight site polynomial. -/
theorem sitePoly_depthEmbed {L D : ℕ} (h : D ≤ L) (w : (j : ℕ) → (Fin j → Fin L) → ℝ) (d : ℕ)
    (a : Fin D → ℝ) :
    sitePoly w d (depthEmbed L D a) = sitePoly (depthWeights w D) d a := by
  rw [sitePoly_depth h w d (depthEmbed L D a) fun i hi => depthEmbed_of_lt a i hi]
  congr 1
  funext dd
  exact depthEmbed_siteOfDepth h a dd

/-- For each draw, the Taylor polynomial of the model is the depth-weight site polynomial of the
Gaussian site values (`cornerWeights_spec` + depth reindexing). -/
theorem modelZ_taylor {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a) {k L D : ℕ} (hL : 0 < L)
    (hD : D ≤ L) (g : PrimeNoise.primeWindow k × Bool → ℝ) (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (modelZ β k L D g) j =
      ((sitePoly (refWeights β L D) d (refSiteG k L D g) : ℝ) : ℂ) := by
  unfold modelZ refWeights
  rw [(cornerWeights_spec β hβ hL).2, sitePoly_depthEmbed hD]

end MellinAveraging.WhiteNoiseLimit.CornerModel

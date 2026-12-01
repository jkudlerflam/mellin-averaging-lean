import Mathlib
import MellinAveraging.RankAverage
import MellinAveraging.PrimeNoise

/-!
# Literature inputs

Every result that the paper imports from the literature (or that rests on such a result and is
not yet formalized) is collected here as a field of an explicit structure. `Main.lean` proves the
paper's main theorems from these fields together with the finished modules. Each field is a
precise statement that a literature theorem, or a later module, has to discharge.

* `AiryInputs m n f`: the Airy moment `m_B(u)` (eq:mB) of a set `B` of `n` thermal boundaries has
  the large-`u` (genus) expansion `m_B(u) ∼ ∑_{k ≥ -n} f_{B,k} u^{-k}`, and `m_B'` grows at most
  like a power of `u` (App. A.1, after eq:Amean).
* `GUEInputs μ F m`: for the rank sequence `F_{B,L}` (eq:FBL) of the nested corners of one GUE
  array, the covariance envelope eq:cov (= eq:cov2, App. A.2, from the GUE-minor kernel), the
  one-corner mean EFBL (= eq:Amean, from the Hermite-to-Airy limit), and the growth bound
  eq:ZdZbound for a typical array.
* `TridiagonalInputs φ η F m`: for the deterministic tridiagonal matrix eq:Jinfty with the
  pruned prime potential of §4.2, split into its constituents. At each centre `u` with prime scale
  `m` the data are a polynomial `P_u` of degree `≤ 2m` in the phase factors (the Taylor truncation
  `∑_{k ≤ m} 𝔷_k` of the thermal product) and a rank window. The fields are
  (a) `airy`: the uniform-phase average of `P_u` is the Airy moment up to `u^A 2^{-m}` (white noise
      with the prime covariance → stochastic Airy operator → Airy moment);
  (b) `localize`: the window average `F̄(u)` is the rank average of `P_u` up to `u^A 2^{-m}` plus
      the pruned fraction of the edge region (truncation, edge-region localization, pruned ranks);
      `growth` (thermal products at most a power of `u`);
  (a), (b) and `growth` are the paper's own claims (§4.2), not literature results; they are being
  formalized in `SAO/` and `CorrelatedDiag/`. The rank-average = uniform-phase-average step
  (`PrimeNoise.rank_average_eq_phase_average`) and the pruned fraction
  (`PrimeNoise.rank_prune_max_fraction`) are proved, in `TridiagonalInputs.phase_average`
  (`Main.lean`), from the cited explicit-constant prime number theorem
  `Literature.PNTExplicitExponent`, which the theorems take as a hypothesis.
* The `n`-th prime bound of §4.3 is proved (`QuasiRandom.nth_prime_le`), so the prime-phase
  result needs no input from this file.

Conventions: `u_L = log₂ L`; expansions in `1/u` use integer powers `u^{-k}` (`zpow`).
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace MellinAveraging

/-- **Airy moments** (eq:mB). `m : ℝ → ℝ` is the Airy moment `m_B(u)` of a set of `n` thermal
boundaries at fixed positive temperatures, and `f k = f_{B,k}`. -/
structure AiryInputs (m : ℝ → ℝ) (n : ℕ) (f : ℤ → ℝ) : Prop where
  /-- The genus expansion `m_B(u) ∼ ∑_{k ≥ -n} f_{B,k} u^{-k}` (text after eq:Cgn and before
  eq:f_B,k): truncated after `u^{-N}`, the error is `O(u^{-N-1})` on `u ≥ 1`. -/
  expansion : ∀ N : ℕ, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
    |m u - ∑ k ∈ Finset.Icc (-(n : ℤ)) N, f k * u ^ (-k)| ≤ C * u ^ (-((N : ℝ) + 1))
  /-- `m_B'` grows at most like a power of `u` (App. A.1, after eq:Amean). -/
  slow : ∃ K : ℝ, ∃ p : ℕ, ∀ t u : ℝ, 1 ≤ t → t ≤ u → |m u - m t| ≤ K * (2 + u) ^ p * (u - t)

/-- **One frozen GUE array** (§3, App. A). `F ω L = F_{B,L}(ω)` is the product of thermal traces
eq:FBL of the rank-`L` corner of the array `ω`, and `m = m_B`. Polynomial factors in
`u_L = log₂ L`, which the paper suppresses in `≲`, are kept explicitly. -/
structure GUEInputs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℕ → ℝ)
    (m : ℝ → ℝ) : Prop where
  /-- Each `F_{B,L}` has a finite second moment. -/
  memLp : ∀ L, MemLp (fun ω => F ω L) 2 μ
  /-- eq:cov (= eq:cov2): `|Cov(F_{B,L}, F_{B,L-k})| ≲ min(1, L^{4/3}/k²)` for `0 ≤ k ≤ L/2`,
  up to a power of `u_L`. (`covEnvelope M k = min(1, M²/k²)`, `= 1` at `k = 0`.) -/
  cov : ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
    |cov[fun ω => F ω L, fun ω => F ω L'; μ]|
      ≤ A * (2 + Real.logb 2 L) ^ p *
        RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L')
  /-- EFBL (= eq:Amean): `⟨F_{B,L}⟩ = m_B(u_L) + O(L^{-2/3})`, up to a power of `u_L`. -/
  mean : ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
    |μ[fun ω => F ω L] - m (Real.logb 2 L)| ≤ A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3)
  /-- eq:ZdZbound: for a typical array the thermal products grow at most like a power of
  `u_L` (the exponent is uniform, the constant may depend on the array). -/
  growth : ∃ p : ℕ, ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → |F ω L| ≤ K * (1 + Real.logb 2 L) ^ p

/-- The edge coordinate `y_{L+1} ≃ (3/2) L^{2/3}` of §4.2 at `L = 2^u`. -/
def edgeY (u : ℝ) : ℝ := (3 / 2) * ((2 : ℝ) ^ u) ^ ((2 : ℝ) / 3)

/-- `k` is the prime scale `m` of §4.2 at centre `u`: `m ≥ 1` and
`2^{(8m)^3} ≤ y < 2^{(8(m+1))^3}` at the edge `y = (3/2)L^{2/3}`, `L = 2^u`. -/
def IsEdgeScale (u : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ (2 : ℝ) ^ ((8 * k) ^ 3) ≤ edgeY u ∧ edgeY u < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3)

/-- The rank-averaged fraction of positions `y'` in the window `(y₀, y₀ + √y]` at which the unit
interval `[x₀, x₀+1]` is pruned at threshold `18 C √m` (the quantity bounded by
`PrimeNoise.rank_prune_max_fraction`). -/
def prunedFraction (k : ℕ) (C y y₀ x₀ : ℝ) : ℝ :=
  (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real
    {y' | ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
      18 * C * Real.sqrt k < |PrimeNoise.intervalNoise (2 ^ k) (2 ^ ((8 * k) ^ 2))
        (PrimeNoise.primeWindow k) s t
        (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * y')|}

/-- The rank average `(1/√y) ∫_{y₀}^{y₀+√y} P(ω y') dy'` of a polynomial in the phase factors
at prime scale `k`. -/
def rankAvgPoly (k : ℕ) (T : Finset ℕ) (c : ℕ → ℂ) (ν : ℕ → ℕ → ℤ) (y y₀ : ℝ) : ℂ :=
  (Real.sqrt y : ℂ)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
    PrimeNoise.phasePoly (S := PrimeNoise.primeWindow k) T c ν
      (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * y')

/-- The average of the same polynomial over independent uniform phases. -/
def phaseAvgPoly (k : ℕ) (T : Finset ℕ) (c : ℕ → ℂ) (ν : ℕ → ℕ → ℤ) : ℂ :=
  ∫ θ, PrimeNoise.phasePoly (S := PrimeNoise.primeWindow k) T c ν θ
    ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure)

/-! ### Rank windows inside the smooth window (§4.2)

The smooth window `F̄(u)` (width `w = e^{-ηu}` in `u`) is a superposition of rank windows
`(y₀, y₀ + √y]` in the edge coordinate `y = (3/2) L^{2/3}`; on each, the corners of rank `L` sit
at the edges `y_{L+1}`. -/

namespace EdgeWindow

/-- The centre `u = log₂ L` at edge coordinate `y = (3/2) L^{2/3}` (the inverse of `edgeY`). -/
def edgeU (y : ℝ) : ℝ := (3 / 2) * Real.logb 2 (2 * y / 3)

/-- The edge `y_{L+1} = (3/2)(L+1)^{2/3}` of the rank-`L` corner. -/
def rankEdge (L : ℕ) : ℝ := (3 / 2) * ((L : ℝ) + 1) ^ ((2 : ℝ) / 3)

/-- The rank `L` whose cell `[y_L, y_{L+1})` contains `y`. -/
def edgeRank (y : ℝ) : ℕ := ⌊(2 * y / 3) ^ ((3 : ℝ) / 2)⌋₊

/-- The average of `F` (a function of the centre `u`) over the edge window `(y₀, y₀ + W]`. -/
def windowAvg (F : ℝ → ℝ) (W y₀ : ℝ) : ℝ := W⁻¹ * ∫ y in y₀..y₀ + W, F (edgeU y)

/-- The rank-window average of a phase polynomial at the phases of the rank edges,
`θ_p = ω_p y_{L+1}`, over the window `(y₀, y₀ + √y]`. -/
def rankStairPoly (k : ℕ) (T : Finset ℕ) (c : ℕ → ℂ) (ν : ℕ → ℕ → ℤ) (y y₀ : ℝ) : ℂ :=
  (Real.sqrt y : ℂ)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
    PrimeNoise.phasePoly (S := PrimeNoise.primeWindow k) T c ν
      (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * rankEdge (edgeRank y'))

end EdgeWindow

/-- **The deterministic tridiagonal matrix** (§4.1–4.2). `F : ℝ → ℝ` is the staircase eq:FB of
the products of thermal traces eq:FBL of the corners `G_L` of eq:Jinfty with the pruned prime
potential (pruning threshold `C`), `φ`, `η` the window profile and width of eq:Fbar, eq:window,
and `m = m_B`. The data fields `T, c, ν` give, at each centre `u`, the polynomial `P_u` in the
phase factors used in §4.2. -/
structure TridiagonalInputs (φ : ℝ → ℝ) (η : ℝ) (F : ℝ → ℝ) (m : ℝ → ℝ) where
  /-- Index set of the monomials of `P_u`. -/
  T : ℝ → Finset ℕ
  /-- Coefficients of `P_u`. -/
  c : ℝ → ℕ → ℂ
  /-- Exponents (`P_u = ∑_j c_j e^{i ∑_p ν_j(p) θ_p}`). -/
  ν : ℝ → ℕ → ℕ → ℤ
  /-- The pruning threshold of the potential (`C = 64` in the paper). -/
  C : ℝ
  /-- The pruning threshold is large: `C² ≥ 32` (the paper takes `C = 64`). -/
  threshold : 0 < C ∧ 32 ≤ C ^ 2
  /-- The staircase is measurable. -/
  meas : Measurable F
  /-- (b) Thermal products are at most a power of `u` (the paper's claim after the energy bound;
  the quadratic-form bound for the pruned potential is `EdgeOperator.energy_bound_pruned`, the
  step from it to the traces of the corners is not formalized). -/
  growth : ∃ K : ℝ, ∃ P : ℕ, ∀ v, |F v| ≤ K * (1 + |v|) ^ P
  /-- `P_u` has degree `≤ 2m` in the phase factors. -/
  degree : ∀ u k, IsEdgeScale u k →
    ∀ j ∈ T u, ∑ p ∈ PrimeNoise.primeWindow k, (ν u j p).natAbs ≤ 2 * k
  /-- The coefficients of `P_u` grow at most like a power of `u`. -/
  coeffs : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∑ j ∈ T u, ‖c u j‖ ≤ K * (1 + u) ^ A
  /-- (b) **The paper's own claim** (§4.2, not a literature result), in the corrected `√ε` form,
  **per rank window**. For every rank window `(y₀, y₀ + √y]` of the smooth window (`y = edgeY u`,
  `|edgeU y₀ - u| ≤ 1`), the average of the staircase over the window equals the average of
  `P_u` at the phases of the rank edges `θ_p = ω_p y_{L+1}` (`EdgeWindow.rankStairPoly`), up to the
  Cauchy truncation error `u^A 2^{-m}` and the pruned ranks, whose fraction in the window is
  `ρ = ∑_{x₀} ε(x₀)` over the unit intervals `[x₀, x₀+1]` of the edge region (at most a power of
  `u` of them): `|⟨F⟩_{y₀} - ⟨P_u⟩_{y₀}| ≤ u^A (2^{-m} + ρ + √ρ)`. The `√ρ` (rather than the
  paper's linear `(X+1) ε A`) is forced because the unpruned Taylor polynomial `P_u` can be large
  on the pruned ranks (`WhiteNoiseLimit.bad_rank_bound`: `δ + Aρ + √(ρ M)` with `M = E P_u²`).
  This is the conclusion of `WhiteNoiseLimit.localize_of_route` on the window (uniform measure in
  `y'`) from its inputs (I1) analytic bound on the good ranks (reduced to a real-coupling trace
  bound by `WhiteNoiseLimit.ComplexCoupling`), (I3) edge-region localization and `E P_u² ≤ u^A`.
  The superposition of the windows into `F̄(u)` (`EdgeWindow.abs_smoothAvg_sub_le_of_windows`) and
  the staircase-vs-continuous phases (`EdgeWindow.norm_rankStairPoly_sub_rankAvgPoly_le`) are
  proved in `Main`. -/
  localize : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k → ∀ y₀ : ℝ, 0 < y₀ →
    |EdgeWindow.edgeU y₀ - u| ≤ 1 → ∃ xs : Finset ℝ,
    (xs.card : ℝ) ≤ K * (1 + u) ^ A ∧
    |EdgeWindow.windowAvg F (Real.sqrt (edgeY u)) y₀ -
        (EdgeWindow.rankStairPoly k (T u) (c u) (ν u) (edgeY u) y₀).re| ≤
      K * (1 + u) ^ A * ((2 : ℝ) ^ (-(k : ℝ)) +
        ∑ x₀ ∈ xs, prunedFraction k C (edgeY u) y₀ x₀ +
        Real.sqrt (∑ x₀ ∈ xs, prunedFraction k C (edgeY u) y₀ x₀))
  /-- (a) **The paper's own claim** (§4.2, not a literature result). Uniform phases → white
  noise → stochastic Airy operator → Airy moment: the uniform-phase average of `P_u` is `m_B(u)`
  up to `u^A 2^{-m}`. This is the conclusion of `WhiteNoiseLimit.airy_of_route_pow` (at `p = 4`)
  from its inputs (I2) the site-polynomial (Duhamel) representation of `P_u`, (I4) quartic growth
  `|E_G 𝔷(v)| ≤ C e^{c|v|⁴}` of `v ↦ E_G 𝔷(v)`, and (I5) the rate
  `|E_G 𝔷(1) - m_B(u)| ≤ u^A 2^{-m}` of the finite-`L`
  sinc-correlated Gaussian thermal product to the Airy moment — **a genuine open gap** (the
  stochastic Airy operator literature, `Literature.StochasticAiryUniversality`, gives the limit
  but no rate). Derived from these named inputs in `Main.TridiagonalRouteInputs.airy_tri`. -/
  airy : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k →
    |(phaseAvgPoly k (T u) (c u) (ν u)).re - m u| ≤ K * (1 + u) ^ A * (2 : ℝ) ^ (-(k : ℝ))

end MellinAveraging

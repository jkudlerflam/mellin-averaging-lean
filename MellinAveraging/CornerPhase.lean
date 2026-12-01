import Mathlib
import MellinAveraging.Main
import MellinAveraging.WhiteNoiseLimit.PaperOperator
import MellinAveraging.EdgeOperator

/-! # The rank-L corner of the deterministic tridiagonal matrix as a function of the phases (§4.2)

The paper's corner of rank `L`: the diagonal is `-√2 i^{-1/6} V(y_i)` with the pruned prime
potential `V` (the prime sum at scale `m(y)`, pruned on unit cells at threshold `36 (C+1) √m`),
the edge operator is the free edge operator plus `diag U`, and `F_L` is the real part of the
thermal product at coupling `1`; the staircase is `F(v) = F_{⌊2^v⌋}`.

## The site polynomial `P_u`
The Taylor polynomial of the corner is a polynomial in the near-site values
`U_j = √2 (L/(j+1))^{1/6} V(y_{j+1})` (`WhiteNoiseLimit.CornerInputs.cornerZ_sitePoly`), and on good
cells `U_j = √2 (L/(j+1))^{1/6} V₀^{θ}(y_{j+1} - e)` with the phases `θ_p = ω_p e` of the edge
`e = y_{L+1}` (`nearPot_of_good`): only edge-relative positions enter. `P_u` is therefore built from
*depth-indexed reference site values* of a reference rank `Lr` (depth `d` = site `Lr - 1 - d`):
* `refPos Lr d = y_{Lr-d} - y_{Lr+1}`, the edge-relative position of depth `d`;
* `refPref Lr d = √2 (Lr/(Lr-d))^{1/6}`, the prefactor of depth `d`;
* `refSite k Lr D θ d = refPref Lr d · Σ_p α_p cos(ω_p ŷ_d + θ_p)`, `d < D`;
* `sitePolyAt k Lr D w d x = Σ_{j≤d} Σ_z w_j(z) Π_r refSite(θ_x)(z_r)`, with the phases
  `θ_x = ω_p y_{L+1}` of the rank edge of `x` (`L = edgeRank x`).
`isPhasePoly_refSite`, `isPhasePoly_sitePoly_ref`: in the phases these are polynomials of degree
`1` resp. `≤ d` in the phase factors, and `rank_sub_phase_sitePoly_ref` is the rank average vs.
uniform-phase average of `P_u` (the analogue of `WhiteNoiseLimit.rank_sub_phase_sitePoly`).

## Main results
* `primeNoise_shift`: the potential depends on the position only through the phases `ω_p e`.
* `cornerStair_edgeU`: at the centre `edgeU y` the staircase is the thermal product of the rank
  `edgeRank y`.
* `abs_intervalNoise_sub_le`, `intervalNoise_margin`: the interval integrals of the noise at the
  phases of the rank edge and of the position differ by at most `18 √k`.
* `measureReal_cornerBad_le`: the ranks with a bad edge interval (threshold `18 (C+1) √k`, phases
  of the rank edge) have window fraction at most the sum of the pruned fractions (threshold
  `18 C √k`, continuous phases).
* `corner_localize_window`: `WhiteNoiseLimit.localize_of_route` on one rank window, with the
  Cauchy–Schwarz weight optimized (`√M √ρ`), and `corner_localize`, its form as the `localize`
  field of `TridiagonalRouteInputs` (with `F = cornerStair C β`).

## Named inputs (hypotheses of `corner_localize`, not proved here)
* (I1) on the good ranks of each window, `|𝔷_L(v)| ≤ K u^a` for `|v| ≤ 2` (the energy bound;
  `WhiteNoiseLimit.cauchy_truncation_paper` reduces it to the decomposition of the site potential);
* (I2)+(I3) on the good ranks, the Taylor polynomial of `𝔷_L` of degree `d_u` is the site
  polynomial `P_u` (reference site values of the reference rank `Lr u`, depths `< D u`) at the
  rank-edge phases up to `K u^a 2^{-m}` (Duhamel representation and edge-region localization;
  this is also where the edge region `[y_{L+1} - X, y_{L+1}]` is covered by the relative unit
  intervals `xs`: a cell of the absolute grid pruned at `36 (C+1) √m` contains a relative unit
  interval that is bad at `18 (C+1) √m`). `MellinAveraging.CornerLocalize.hPre_of_corner` reduces
  it to the goodness of the near cells and the cross-rank comparison of the word weights;
* the thermal products of the window's ranks and the second moment of `P_u` are `≤ K u^a`.
The margin step (rank-edge vs continuous phases in the pruning indicator) is proved:
`measureReal_cornerBad_le`.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace MellinAveraging.CornerPhase

/-! ### Definitions -/

/-- The prime noise at scale `m` with phases `θ`: `V₀^θ(y) = Σ_p α_p cos(ω_p y + θ_p)`,
`Ω = 2^m`, `Q = 2^{(8m)^2}`. -/
def primeNoise (m : ℕ) (θ : PrimeNoise.primeWindow m → ℝ) (y : ℝ) : ℝ :=
  ∑ p : PrimeNoise.primeWindow m, PrimeNoise.amp (2 ^ m) p *
    Real.cos (PrimeNoise.omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p * y + θ p)

/-- The phases of the edge `e`: `θ_p = ω_p e`. -/
def edgePhase (m : ℕ) (e : ℝ) : PrimeNoise.primeWindow m → ℝ :=
  fun p => PrimeNoise.omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p * e

/-- The prime scale `m(y)`: the largest `m ≤ ⌊y⌋` with `2^{(8m)^3} ≤ y`, and at least `1`. -/
def bandScale (y : ℝ) : ℕ := by
  classical
  exact max 1 (Nat.findGreatest (fun m => (2 : ℝ) ^ ((8 * m) ^ 3) ≤ y) ⌊y⌋₊)

/-- The paper's pruned prime potential: on the band of scale `m = m(y)` it is the prime sum
`V₀(y) = Σ_p α_p cos(ω_p y)`, pruned on the unit cells at threshold `36 (C+1) √m`. -/
def paperV (C : ℝ) (y : ℝ) : ℝ :=
  EdgeOperator.prune (primeNoise (bandScale y) 0) (36 * (C + 1) * Real.sqrt (bandScale y)) y

/-- The diagonal of the rank-`L` corner, `a_i = -√2 i^{-1/6} V(y_i)` (`i = j + 1`). -/
def cornerDiag (C : ℝ) (L : ℕ) (j : Fin L) : ℝ :=
  CorrelatedDiag.cSite j * paperV C (CorrelatedDiag.ySite j)

/-- The coupling of the edge operator: `L^{1/6}(2√L - G_L) = H₀ + diag U`, `U = -L^{1/6} a`. -/
def cornerCoupling (C : ℝ) (L : ℕ) (j : Fin L) : ℝ :=
  -((L : ℝ) ^ ((1 : ℝ) / 6)) * cornerDiag C L j

/-- The thermal product of the rank-`L` corner at coupling `v`:
`𝔷_L(v) = Π_a Tr e^{-t_a(H₀ + v U)}`, `t_a = τ_L(β_a)`. -/
def cornerZ (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℂ → ℂ :=
  WhiteNoiseLimit.thermalZ (WhiteNoiseLimit.paperEdgeOp L) (cornerCoupling C L)
    (fun a => EdgeBounds.paperTau (β a) L)

/-- The products of thermal traces `F_L = 𝔷_L(1)` of the paper's corners. -/
def cornerF (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℝ := (cornerZ C β L 1).re

/-- The staircase `F(v) = F_{⌊2^v⌋}`. -/
def cornerStair (C : ℝ) {n : ℕ} (β : Fin n → ℝ) : ℝ → ℝ :=
  RankAverage.rankExtension (cornerF C β)

/-- Edge-relative position of depth `d` below the edge of a reference rank `Lr`:
`ŷ_d = y_{Lr-d} - y_{Lr+1}` (site `j = Lr - 1 - d`). -/
def refPos (Lr d : ℕ) : ℝ := CorrelatedDiag.ySite (Lr - 1 - d) - EdgeWindow.rankEdge Lr

/-- Prefactor `c'_d = √2 (Lr/(Lr-d))^{1/6}` of depth `d` (the `√2 (L/(j+1))^{1/6}` of `U_j`). -/
def refPref (Lr d : ℕ) : ℝ := √2 * ((Lr : ℝ) / ((Lr : ℝ) - d)) ^ ((1 : ℝ) / 6)

/-- The reference site values at depth `d < D` with phases `θ`:
`a_d(θ) = c'_d Σ_p α_p cos(ω_p ŷ_d + θ_p)`. -/
def refSite (k Lr D : ℕ) (θ : PrimeNoise.primeWindow k → ℝ) (dd : Fin D) : ℝ :=
  refPref Lr dd * primeNoise k θ (refPos Lr dd)

/-- The site polynomial `P_u`: a polynomial in the reference site values (depths `0, …, D-1`
below the edge of the reference rank `Lr`), at the phases of the rank edge of `x`. -/
def sitePolyAt (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  WhiteNoiseLimit.sitePoly w d
    (refSite k Lr D (edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x))))

/-- Window positions whose rank has a bad edge interval `[x₀, x₀+1]`, `x₀ ∈ xs`, at the
corner threshold `18 (C+1) √k`, at the phases of the rank edge. -/
def cornerBad (k : ℕ) (C : ℝ) (xs : Finset ℝ) : Set ℝ :=
  {x | ∃ x₀ ∈ xs, ∃ s ∈ Icc x₀ (x₀ + 1), ∃ t ∈ Icc x₀ (x₀ + 1),
    18 * (C + 1) * Real.sqrt k < |PrimeNoise.intervalNoise (2 ^ k) (2 ^ ((8 * k) ^ 2))
      (PrimeNoise.primeWindow k) s t (edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)))|}

/-! ### The potential and the staircase as functions of the phases -/

/-- Moving the position by the edge `e` moves `e` into the phases. -/
theorem primeNoise_shift (m : ℕ) (e y : ℝ) :
    primeNoise m 0 y = primeNoise m (edgePhase m e) (y - e) := by
  unfold primeNoise edgePhase
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Pi.zero_apply, add_zero]
  congr 2
  ring

/-- `2^{edgeU y} = (2y/3)^{3/2}`. -/
lemma two_rpow_edgeU {y : ℝ} (hy : 0 < y) :
    (2 : ℝ) ^ EdgeWindow.edgeU y = (2 * y / 3) ^ ((3 : ℝ) / 2) := by
  unfold EdgeWindow.edgeU
  rw [show 3 / 2 * Real.logb 2 (2 * y / 3) = Real.logb 2 (2 * y / 3) * (3 / 2) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

/-- The staircase at the centre `edgeU y` is the thermal product of the rank `edgeRank y`. -/
theorem cornerStair_edgeU (C : ℝ) {n : ℕ} (β : Fin n → ℝ) {y : ℝ} (hy : 0 < y) :
    cornerStair C β (EdgeWindow.edgeU y) = cornerF C β (EdgeWindow.edgeRank y) := by
  unfold cornerStair RankAverage.rankExtension EdgeWindow.edgeRank
  rw [two_rpow_edgeU hy]

/-- `𝔷_L` is entire. -/
lemma differentiable_cornerZ (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) :
    Differentiable ℂ (cornerZ C β L) :=
  WhiteNoiseLimit.differentiable_thermalZ _ _ _

/-! ### The pruning margin -/

/-- The interval integral of the noise is Lipschitz in the phases. -/
theorem abs_intervalNoise_sub_le (Ω Q : ℝ) (S : Finset ℕ) (s t : ℝ) (θ θ' : S → ℝ) :
    |PrimeNoise.intervalNoise Ω Q S s t θ - PrimeNoise.intervalNoise Ω Q S s t θ'| ≤
      |t - s| * ∑ p : S, |PrimeNoise.amp Ω p| * |θ p - θ' p| := by
  unfold PrimeNoise.intervalNoise
  have hc : ∀ φ : S → ℝ, Continuous fun y => ∑ p : S, PrimeNoise.amp Ω p *
      Real.cos (PrimeNoise.omega Ω Q p * y + φ p) := fun φ => by fun_prop
  rw [← intervalIntegral.integral_sub ((hc θ).intervalIntegrable _ _)
    ((hc θ').intervalIntegrable _ _), ← Real.norm_eq_abs]
  have hb : ∀ y ∈ Set.uIoc s t,
      ‖(∑ p : S, PrimeNoise.amp Ω p * Real.cos (PrimeNoise.omega Ω Q p * y + θ p)) -
        ∑ p : S, PrimeNoise.amp Ω p * Real.cos (PrimeNoise.omega Ω Q p * y + θ' p)‖ ≤
      ∑ p : S, |PrimeNoise.amp Ω p| * |θ p - θ' p| := by
    intro y _
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_))
      (abs_nonneg _)
    congr 1
    ring
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq (mul_comm _ _)

/-- A crude amplitude bound on the prime window: `0 ≤ α_p ≤ 2^{k+1}`. -/
lemma amp_le_two_pow {k p : ℕ} (hp : p ∈ PrimeNoise.primeWindow k) :
    0 ≤ PrimeNoise.amp (2 ^ k) p ∧ PrimeNoise.amp (2 ^ k) p ≤ 2 ^ (k + 1) := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  obtain ⟨hpr, -, -⟩ := PrimeNoise.mem_primeWindow hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : Real.log p ≤ p := (Real.log_le_sub_one_of_pos hp0).trans (by linarith)
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hle : Real.log p ≤ Real.pi * p := by nlinarith
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  unfold PrimeNoise.amp
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : 2 * (2 : ℝ) ^ k * Real.log p / (Real.pi * p) ≤ 2 * 2 ^ k := by
    rw [div_le_iff₀ (by positivity)]
    calc 2 * (2 : ℝ) ^ k * Real.log p ≤ 2 * 2 ^ k * (Real.pi * p) := by gcongr
      _ = 2 * 2 ^ k * (Real.pi * p) := rfl
  have h2 : (2 : ℝ) * 2 ^ k ≤ (2 ^ (k + 1)) ^ 2 := by
    rw [show (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k by ring]
    nlinarith
  linarith

/-- **Margin**: at a position `x` of the rank window, the interval integral of the noise over an
interval of length `≤ 1` changes by at most `18 √k` between the phases of the rank edge and the
phases of `x`. -/
theorem intervalNoise_margin {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx3 : 3 ≤ x)
    (hxk : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * x / 3) {s t : ℝ} (hst : |t - s| ≤ 1) :
    |PrimeNoise.intervalNoise (2 ^ k) (2 ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) s t
        (edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x))) -
      PrimeNoise.intervalNoise (2 ^ k) (2 ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) s t
        (edgePhase k x)| ≤ 18 * Real.sqrt k := by
  obtain ⟨hlo, hhi⟩ := EdgeWindow.rankEdge_edgeRank_sub_le hx3
  have hu0 : 0 < 2 * x / 3 := by linarith
  set D : ℝ := 2 * (2 * x / 3) ^ (-(1 : ℝ) / 2) with hD
  have hD0 : 0 ≤ D := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  have hterm : ∀ p : PrimeNoise.primeWindow k, |PrimeNoise.amp (2 ^ k) p| *
      |edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)) p - edgePhase k x p| ≤
      2 ^ (k + 1) * (2 ^ k * D) := by
    intro p
    obtain ⟨ha0, ha1⟩ := amp_le_two_pow p.2
    obtain ⟨hω0, hω1⟩ := EdgeWindow.omega_nonneg_le p.2
    unfold edgePhase
    rw [← mul_sub, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hω0, abs_of_nonneg hlo]
    exact mul_le_mul ha1 (mul_le_mul hω1 hhi hlo (by positivity)) (mul_nonneg hω0 hlo)
      (by positivity)
  have hsum : ∑ p : PrimeNoise.primeWindow k, |PrimeNoise.amp (2 ^ k) p| *
      |edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)) p - edgePhase k x p| ≤
      ((PrimeNoise.primeWindow k).card : ℝ) * (2 ^ (k + 1) * (2 ^ k * D)) := by
    calc _ ≤ ∑ _p : PrimeNoise.primeWindow k, (2 : ℝ) ^ (k + 1) * (2 ^ k * D) :=
          Finset.sum_le_sum fun p _ => hterm p
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hcard : ((PrimeNoise.primeWindow k).card : ℝ) ≤ 3 * (2 : ℝ) ^ ((8 * k) ^ 2) :=
    (PrimeNoise.card_primeWindow_le k).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity))
  -- the numerical bound
  have hexp : 2 * (8 * k) ^ 2 + 4 * k + 8 ≤ (8 * k) ^ 3 - 2 := by
    have e2 : (8 * k) ^ 2 = 64 * k ^ 2 := by ring
    have e3 : (8 * k) ^ 3 = 512 * k ^ 3 := by ring
    have h1 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
    have h2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    rw [e2, e3]
    generalize k ^ 2 = a at h1 h2 ⊢
    generalize k ^ 3 = b at h1 h2 ⊢
    omega
  have hnat : (3 * 2 ^ ((8 * k) ^ 2) * 2 ^ (k + 1) * 2 ^ k * 2) ^ 2 ≤ 2 ^ ((8 * k) ^ 3 - 2) := by
    calc (3 * 2 ^ ((8 * k) ^ 2) * 2 ^ (k + 1) * 2 ^ k * 2) ^ 2
          = 9 * 2 ^ (2 * (8 * k) ^ 2 + 4 * k + 4) := by ring
      _ ≤ 16 * 2 ^ (2 * (8 * k) ^ 2 + 4 * k + 4) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (2 * (8 * k) ^ 2 + 4 * k + 8) := by ring
      _ ≤ 2 ^ ((8 * k) ^ 3 - 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have hreal : ((3 : ℝ) * 2 ^ ((8 * k) ^ 2) * 2 ^ (k + 1) * 2 ^ k * 2) ^ 2 ≤ 2 * x / 3 := by
    have h' : ((3 : ℝ) * 2 ^ ((8 * k) ^ 2) * 2 ^ (k + 1) * 2 ^ k * 2) ^ 2 ≤
        2 ^ ((8 * k) ^ 3 - 2) := by exact_mod_cast hnat
    exact h'.trans hxk
  have hsq : (3 : ℝ) * 2 ^ ((8 * k) ^ 2) * 2 ^ (k + 1) * 2 ^ k * 2 ≤ Real.sqrt (2 * x / 3) :=
    Real.le_sqrt_of_sq_le hreal
  have hs0 : 0 < Real.sqrt (2 * x / 3) := Real.sqrt_pos.mpr hu0
  have hD' : D = 2 * (Real.sqrt (2 * x / 3))⁻¹ := by
    rw [hD, neg_div, Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
  have hnum : 3 * (2 : ℝ) ^ ((8 * k) ^ 2) * (2 ^ (k + 1) * (2 ^ k * D)) ≤ 1 := by
    rw [hD', show 3 * (2 : ℝ) ^ ((8 * k) ^ 2) * (2 ^ (k + 1) * (2 ^ k *
        (2 * (Real.sqrt (2 * x / 3))⁻¹))) = (3 * 2 ^ ((8 * k) ^ 2) * 2 ^ (k + 1) * 2 ^ k * 2) /
        Real.sqrt (2 * x / 3) by ring, div_le_one hs0]
    exact hsq
  have h18 : (1 : ℝ) ≤ 18 * Real.sqrt k := by
    have : (1 : ℝ) ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
    linarith
  have hS0 : 0 ≤ ∑ p : PrimeNoise.primeWindow k, |PrimeNoise.amp (2 ^ k) p| *
      |edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)) p - edgePhase k x p| :=
    Finset.sum_nonneg fun p _ => by positivity
  calc _ ≤ |t - s| * ∑ p : PrimeNoise.primeWindow k, |PrimeNoise.amp (2 ^ k) p| *
        |edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)) p - edgePhase k x p| :=
        abs_intervalNoise_sub_le _ _ _ _ _ _ _
    _ ≤ 1 * (3 * (2 : ℝ) ^ ((8 * k) ^ 2) * (2 ^ (k + 1) * (2 ^ k * D))) := by
        refine mul_le_mul hst (hsum.trans ?_) hS0 zero_le_one
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity)
          (mul_nonneg (by positivity) hD0))
    _ ≤ 1 := by rw [one_mul]; exact hnum
    _ ≤ 18 * Real.sqrt k := h18

/-- `cornerBad` is a preimage under the measurable `edgeRank`. -/
theorem measurableSet_cornerBad (k : ℕ) (C : ℝ) (xs : Finset ℝ) :
    MeasurableSet (cornerBad k C xs) := by
  have h : cornerBad k C xs = EdgeWindow.edgeRank ⁻¹' {L : ℕ | ∃ x₀ ∈ xs,
      ∃ s ∈ Icc x₀ (x₀ + 1), ∃ t ∈ Icc x₀ (x₀ + 1),
      18 * (C + 1) * Real.sqrt k < |PrimeNoise.intervalNoise (2 ^ k) (2 ^ ((8 * k) ^ 2))
        (PrimeNoise.primeWindow k) s t (edgePhase k (EdgeWindow.rankEdge L))|} := rfl
  rw [h]
  exact EdgeWindow.measurable_edgeRank (Set.to_countable _).measurableSet

/-- The rank measure does not charge the complement of its window. -/
lemma rankMeasure_compl_window (y₀ W : ℝ) :
    (PrimeNoise.rankMeasure y₀ W).real (Ioc y₀ (y₀ + W))ᶜ = 0 := by
  rw [measureReal_def, PrimeNoise.rankMeasure, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty, smul_zero,
    ENNReal.toReal_zero]

/-- **The bad ranks of the corner are pruned**: the window fraction of the positions whose rank
has a bad edge interval at threshold `18 (C+1) √k` (phases of the rank edge) is at most the sum of
the pruned fractions at threshold `18 C √k` (phases of the position). -/
theorem measureReal_cornerBad_le {k : ℕ} (hk : 1 ≤ k) {C y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀)
    (hy₀k : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * y₀ / 3) (xs : Finset ℝ) :
    (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (cornerBad k C xs) ≤
      ∑ x₀ ∈ xs, prunedFraction k C y y₀ x₀ := by
  have : IsProbabilityMeasure (PrimeNoise.rankMeasure y₀ (Real.sqrt y)) :=
    PrimeNoise.rankMeasure_isProbability (Real.sqrt_pos.mpr hy)
  let E : ℝ → Set ℝ := fun x₀ => {y' | ∃ s ∈ Icc x₀ (x₀ + 1), ∃ t ∈ Icc x₀ (x₀ + 1),
      18 * C * Real.sqrt k < |PrimeNoise.intervalNoise (2 ^ k) (2 ^ ((8 * k) ^ 2))
        (PrimeNoise.primeWindow k) s t
        (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * y')|}
  have hsub : cornerBad k C xs ⊆ (⋃ x₀ ∈ xs, E x₀) ∪ (Ioc y₀ (y₀ + Real.sqrt y))ᶜ := by
    intro x hx
    by_cases hxw : x ∈ Ioc y₀ (y₀ + Real.sqrt y)
    · left
      obtain ⟨x₀, hx₀, s, hs, t, ht, hbad⟩ := hx
      rw [Set.mem_iUnion₂]
      refine ⟨x₀, hx₀, s, hs, t, ht, ?_⟩
      have hx3 : 3 ≤ x := by linarith [hxw.1]
      have hxk : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * x / 3 := by linarith [hxw.1]
      have hst : |t - s| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      have hm := intervalNoise_margin hk hx3 hxk hst
      have key := abs_sub_abs_le_abs_sub
        (PrimeNoise.intervalNoise (2 ^ k) (2 ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) s t
          (edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x))))
        (PrimeNoise.intervalNoise (2 ^ k) (2 ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) s t
          (edgePhase k x))
      change 18 * C * Real.sqrt k < |PrimeNoise.intervalNoise (2 ^ k) (2 ^ ((8 * k) ^ 2))
        (PrimeNoise.primeWindow k) s t (edgePhase k x)|
      linarith
    · right; exact hxw
  calc (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (cornerBad k C xs)
        ≤ (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real
            ((⋃ x₀ ∈ xs, E x₀) ∪ (Ioc y₀ (y₀ + Real.sqrt y))ᶜ) := measureReal_mono hsub
    _ ≤ (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (⋃ x₀ ∈ xs, E x₀) +
          (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (Ioc y₀ (y₀ + Real.sqrt y))ᶜ :=
        measureReal_union_le _ _
    _ = (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (⋃ x₀ ∈ xs, E x₀) := by
        rw [rankMeasure_compl_window, add_zero]
    _ ≤ ∑ x₀ ∈ xs, (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (E x₀) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ x₀ ∈ xs, prunedFraction k C y y₀ x₀ := rfl

/-! ### Per-window localization -/

/-- `|V₀^θ(y)| ≤ Σ_p |α_p|`. -/
lemma abs_primeNoise_le (k : ℕ) (θ : PrimeNoise.primeWindow k → ℝ) (y : ℝ) :
    |primeNoise k θ y| ≤ ∑ p : PrimeNoise.primeWindow k, |PrimeNoise.amp (2 ^ k) p| := by
  unfold primeNoise
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- `|a_d(θ)| ≤ |c'_d| Σ_p |α_p|`. -/
lemma abs_refSite_le (k Lr D : ℕ) (θ : PrimeNoise.primeWindow k → ℝ) (dd : Fin D) :
    |refSite k Lr D θ dd| ≤
      |refPref Lr dd| * ∑ p : PrimeNoise.primeWindow k, |PrimeNoise.amp (2 ^ k) p| := by
  unfold refSite
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_primeNoise_le k θ _) (abs_nonneg _)

/-- A site polynomial is bounded by its coefficients and bounds on the site values. -/
lemma abs_sitePoly_le {L : ℕ} (w : (j : ℕ) → (Fin j → Fin L) → ℝ) (d : ℕ) {a c : Fin L → ℝ}
    (ha : ∀ i, |a i| ≤ c i) :
    |WhiteNoiseLimit.sitePoly w d a| ≤
      ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin L, |w j z| * ∏ r, c (z r) := by
  unfold WhiteNoiseLimit.sitePoly
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) (fun r _ => ha _)) (abs_nonneg _)

/-- A uniform bound on the site polynomial at the rank-edge phases:
`|a_d| ≤ |c'_d| Σ_p |α_p|` in every monomial. -/
lemma abs_sitePolyAt_le (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) (x : ℝ) :
    |sitePolyAt k Lr D w d x| ≤ ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin D, |w j z| *
      ∏ r, (|refPref Lr (z r)| *
        ∑ p : PrimeNoise.primeWindow k, |PrimeNoise.amp (2 ^ k) p|) := by
  unfold sitePolyAt
  exact abs_sitePoly_le w d (c := fun i => |refPref Lr i| *
    ∑ p : PrimeNoise.primeWindow k, |PrimeNoise.amp (2 ^ k) p|)
    (fun i => abs_refSite_le k Lr D _ i)

lemma measurable_sitePolyAt (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) :
    Measurable (sitePolyAt k Lr D w d) :=
  (measurable_from_nat (f := fun n : ℕ => WhiteNoiseLimit.sitePoly w d
    (refSite k Lr D (edgePhase k (EdgeWindow.rankEdge n))))).comp EdgeWindow.measurable_edgeRank

/-! ### The reference site polynomial as a polynomial in the phase factors -/

lemma refSite_eq_cos_sum (k Lr D : ℕ) (θ : PrimeNoise.primeWindow k → ℝ) (dd : Fin D) :
    refSite k Lr D θ dd = ∑ p : PrimeNoise.primeWindow k,
      (refPref Lr dd * PrimeNoise.amp (2 ^ k) p) *
        Real.cos (θ p + PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * refPos Lr dd) := by
  unfold refSite primeNoise
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [add_comm (θ p)]
  ring

/-- The reference site value is a phase polynomial of degree one. -/
lemma isPhasePoly_refSite (k Lr D : ℕ) (dd : Fin D) :
    PrimeNoise.IsPhasePoly (PrimeNoise.primeWindow k) (fun θ => ((refSite k Lr D θ dd : ℝ) : ℂ)) 1
      (∑ p : PrimeNoise.primeWindow k, |refPref Lr dd * PrimeNoise.amp (2 ^ k) p|) := by
  have h := PrimeNoise.IsPhasePoly.cos_sum (S := PrimeNoise.primeWindow k)
    (fun p => refPref Lr dd * PrimeNoise.amp (2 ^ k) p)
    (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * refPos Lr dd)
  refine (show (fun θ : PrimeNoise.primeWindow k → ℝ => ((refSite k Lr D θ dd : ℝ) : ℂ)) = _
    from ?_) ▸ h
  funext θ
  rw [refSite_eq_cos_sum]

/-- A site polynomial of degree `≤ d` in the reference site values is a phase polynomial of degree
`≤ d` (only the amplitudes and frequencies enter). -/
theorem isPhasePoly_sitePoly_ref (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) :
    PrimeNoise.IsPhasePoly (PrimeNoise.primeWindow k)
      (fun θ => ((WhiteNoiseLimit.sitePoly w d (refSite k Lr D θ) : ℝ) : ℂ)) d
      (∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin D, |w j z| *
        ∏ r, ∑ p : PrimeNoise.primeWindow k, |refPref Lr (z r) * PrimeNoise.amp (2 ^ k) p|) := by
  have hk : ∀ j ∈ Finset.range (d + 1), PrimeNoise.IsPhasePoly (PrimeNoise.primeWindow k)
      (fun θ => ∑ z : Fin j → Fin D, ((w j z : ℝ) : ℂ) * ∏ r, ((refSite k Lr D θ (z r) : ℝ) : ℂ))
      d (∑ z : Fin j → Fin D, |w j z| *
        ∏ r, ∑ p : PrimeNoise.primeWindow k, |refPref Lr (z r) * PrimeNoise.amp (2 ^ k) p|) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine WhiteNoiseLimit.IsPhasePoly.sum _ fun z _ => ?_
    have hprod := WhiteNoiseLimit.IsPhasePoly.prod_fin j
      (f := fun r θ => ((refSite k Lr D θ (z r) : ℝ) : ℂ))
      (N := fun r => ∑ p : PrimeNoise.primeWindow k,
        |refPref Lr (z r) * PrimeNoise.amp (2 ^ k) p|)
      fun r => isPhasePoly_refSite k Lr D (z r)
    have := WhiteNoiseLimit.IsPhasePoly.const_mul hprod ((w j z : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact WhiteNoiseLimit.IsPhasePoly.mono this hjd le_rfl
  have := WhiteNoiseLimit.IsPhasePoly.sum (Finset.range (d + 1)) hk
  refine (show (fun θ : PrimeNoise.primeWindow k → ℝ =>
    ((WhiteNoiseLimit.sitePoly w d (refSite k Lr D θ) : ℝ) : ℂ)) = _ from ?_) ▸ this
  funext θ
  unfold WhiteNoiseLimit.sitePoly
  push_cast
  rfl

/-- **Rank average = uniform-phase average for the reference site polynomial**: for a window of
length `W > 0`, the rank average (phases `θ_p = ω_p y'`) of a site polynomial of degree `≤ d` in the
reference site values differs from its uniform-phase average by at most
`N · 4(eQ)^d/(WΩ)`, `Ω = 2^k`, `Q = 2^{(8k)^2}`, `N` the `ℓ¹`-norm of `isPhasePoly_sitePoly_ref`. -/
theorem rank_sub_phase_sitePoly_ref {k : ℕ} (hk : 1 ≤ k) (Lr D : ℕ)
    (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) {W : ℝ} (hW : 0 < W) (y₀ : ℝ) :
    |W⁻¹ * (∫ y' in y₀..y₀ + W, WhiteNoiseLimit.sitePoly w d (refSite k Lr D (edgePhase k y'))) -
      ∫ θ, WhiteNoiseLimit.sitePoly w d (refSite k Lr D θ)
        ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure)| ≤
      (∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin D, |w j z| *
        ∏ r, ∑ p : PrimeNoise.primeWindow k, |refPref Lr (z r) * PrimeNoise.amp (2 ^ k) p|) *
      (4 * (Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d / (W * 2 ^ k)) := by
  obtain ⟨J, T, c, ν, hdeg, hN, hrep⟩ := isPhasePoly_sitePoly_ref k Lr D w d
  have hk' : 1 ≤ (8 * k) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h := PrimeNoise.rank_average_phasePoly (Ω := 2 ^ k) (by positivity) hk'
    (fun p hp => (PrimeNoise.mem_primeWindow hp).1)
    (fun p hp => ⟨(PrimeNoise.mem_primeWindow hp).2.1, (PrimeNoise.mem_primeWindow hp).2.2⟩)
    T c ν hdeg hW y₀
  simp_rw [← hrep] at h
  rw [intervalIntegral.integral_ofReal, integral_complex_ofReal] at h
  have h' : |W⁻¹ * (∫ y' in y₀..y₀ + W,
        WhiteNoiseLimit.sitePoly w d (refSite k Lr D (edgePhase k y'))) -
      ∫ θ, WhiteNoiseLimit.sitePoly w d (refSite k Lr D θ)
        ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure)| ≤
      (∑ j ∈ T, ‖c j‖) * (4 * (Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d / (W * 2 ^ k)) := by
    refine le_of_eq_of_le ?_ h
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  exact h'.trans (mul_le_mul_of_nonneg_right hN (by positivity))

/-- Optimizing the Cauchy–Schwarz weight: if `X ≤ a + (λ S + M/λ)/2` for all `λ > 0`, then
`X ≤ a + √M √S`. -/
lemma le_add_sqrt_mul_sqrt_of_forall {X a S M : ℝ} (hS : 0 ≤ S) (hM : 0 ≤ M)
    (h : ∀ lam : ℝ, 0 < lam → X ≤ a + (lam * S + M / lam) / 2) :
    X ≤ a + Real.sqrt M * Real.sqrt S := by
  rcases hS.eq_or_lt with hS0 | hS0
  · subst hS0
    rw [Real.sqrt_zero, mul_zero, add_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := h ((M + 1) / ε) (by positivity)
    rw [mul_zero, zero_add] at h1
    have h2 : M / ((M + 1) / ε) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have : ε * ((M + 1) / ε) = M + 1 := by field_simp
      linarith
    linarith
  · rcases hM.eq_or_lt with hM0 | hM0
    · subst hM0
      rw [Real.sqrt_zero, zero_mul, add_zero]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := h (ε / S) (by positivity)
      have e1 : ε / S * S = ε := by field_simp
      rw [zero_div, add_zero, e1] at h1
      linarith
    · have hs := Real.sqrt_pos.mpr hS0
      have hm := Real.sqrt_pos.mpr hM0
      have hs' : Real.sqrt S ≠ 0 := hs.ne'
      have hm' : Real.sqrt M ≠ 0 := hm.ne'
      have h1 := h (Real.sqrt M / Real.sqrt S) (by positivity)
      have e1 : Real.sqrt M / Real.sqrt S * S = Real.sqrt M * Real.sqrt S := by
        calc Real.sqrt M / Real.sqrt S * S
            = Real.sqrt M / Real.sqrt S * (Real.sqrt S * Real.sqrt S) := by
              rw [Real.mul_self_sqrt hS]
          _ = Real.sqrt M * Real.sqrt S := by field_simp
      have e2 : M / (Real.sqrt M / Real.sqrt S) = Real.sqrt M * Real.sqrt S := by
        calc M / (Real.sqrt M / Real.sqrt S)
            = (Real.sqrt M * Real.sqrt M) / (Real.sqrt M / Real.sqrt S) := by
              rw [Real.mul_self_sqrt hM]
          _ = Real.sqrt M * Real.sqrt S := by field_simp
      rw [e1, e2] at h1
      linarith

/-- **Per-window localization** (`WhiteNoiseLimit.localize_of_route` on the rank window
`(y₀, y₀ + √y]`): the window average of the staircase is the window average of the site
polynomial at the rank-edge phases, up to the Cauchy truncation error `A/2^d`, the edge-region
error `e_loc`, and the bad ranks of total fraction `ρ = Σ_{x₀} ε(x₀)`: `A ρ + √(M ρ)`. -/
theorem corner_localize_window (C : ℝ) {n : ℕ} (β : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀) (hy₀k : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * y₀ / 3)
    (Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) (xs : Finset ℝ) {A e_loc M : ℝ}
    (he : 0 ≤ e_loc)
    -- (I1) the analytic bound on the good ranks of the window
    (hbd : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs → ∀ v : ℂ, ‖v‖ ≤ 2 →
      ‖cornerZ C β (EdgeWindow.edgeRank x) v‖ ≤ A)
    -- (I2)+(I3) the Taylor polynomial is the site polynomial, up to the edge-region error
    (hPre : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      |sitePolyAt k Lr D w d x - (∑ j ∈ Finset.range (d + 1),
        PrimeNoise.taylorCoeff (cornerZ C β (EdgeWindow.edgeRank x)) j).re| ≤ e_loc)
    -- the thermal products of the window's ranks are at most `A`
    (hFA : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), |cornerF C β (EdgeWindow.edgeRank x)| ≤ A)
    -- the second moment of `P_u` over the window
    (hM : (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, sitePolyAt k Lr D w d x ^ 2 ≤ M) :
    |EdgeWindow.windowAvg (cornerStair C β) (Real.sqrt y) y₀ -
        (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, sitePolyAt k Lr D w d x| ≤
      A / 2 ^ d + e_loc + A * (∑ x₀ ∈ xs, prunedFraction k C y y₀ x₀) +
        Real.sqrt M * Real.sqrt (∑ x₀ ∈ xs, prunedFraction k C y y₀ x₀) := by
  have hW : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have : IsProbabilityMeasure (PrimeNoise.rankMeasure y₀ (Real.sqrt y)) :=
    PrimeNoise.rankMeasure_isProbability hW
  have hend : y₀ + Real.sqrt y ∈ Ioc y₀ (y₀ + Real.sqrt y) := ⟨by linarith, le_rfl⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hFA _ hend)
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, F = (Ioc y₀ (y₀ + Real.sqrt y)).indicator
      fun x => cornerF C β (EdgeWindow.edgeRank x) := ⟨_, rfl⟩
  have hFb : ∀ x, |F x| ≤ A := by
    intro x
    by_cases hx : x ∈ Ioc y₀ (y₀ + Real.sqrt y)
    · rw [hFdef, Set.indicator_of_mem hx]; exact hFA x hx
    · rw [hFdef, Set.indicator_of_notMem hx, abs_zero]; exact hA0
  have hFm : Measurable F := by
    rw [hFdef]
    exact ((measurable_from_nat (f := cornerF C β)).comp
      EdgeWindow.measurable_edgeRank).indicator measurableSet_Ioc
  have hPm := measurable_sitePolyAt k Lr D w d
  have hPb := abs_sitePolyAt_le k Lr D w d
  have hFi : Integrable F (PrimeNoise.rankMeasure y₀ (Real.sqrt y)) :=
    Integrable.of_bound hFm.aestronglyMeasurable A
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFb x)
  have hPi : Integrable (sitePolyAt k Lr D w d) (PrimeNoise.rankMeasure y₀ (Real.sqrt y)) :=
    Integrable.of_bound hPm.aestronglyMeasurable _
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hPb x)
  have hP2i : Integrable (fun x => sitePolyAt k Lr D w d x ^ 2)
      (PrimeNoise.rankMeasure y₀ (Real.sqrt y)) :=
    Integrable.of_bound (hPm.pow_const 2).aestronglyMeasurable _
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hPb x) 2)
  have hBm : MeasurableSet (cornerBad k C xs ∪ (Ioc y₀ (y₀ + Real.sqrt y))ᶜ) :=
    (measurableSet_cornerBad k C xs).union measurableSet_Ioc.compl
  have hnotB : ∀ x ∉ cornerBad k C xs ∪ (Ioc y₀ (y₀ + Real.sqrt y))ᶜ,
      x ∈ Ioc y₀ (y₀ + Real.sqrt y) ∧ x ∉ cornerBad k C xs := by
    intro x hx
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hx
    exact ⟨hx.2, hx.1⟩
  have hFint : ∫ x, F x ∂(PrimeNoise.rankMeasure y₀ (Real.sqrt y)) =
      EdgeWindow.windowAvg (cornerStair C β) (Real.sqrt y) y₀ := by
    rw [PrimeNoise.integral_rankMeasure hW, EdgeWindow.windowAvg]
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [hFdef, Set.indicator_of_mem hx, cornerStair_edgeU C β (by linarith [hx.1])]
  have hPint : ∫ x, sitePolyAt k Lr D w d x ∂(PrimeNoise.rankMeasure y₀ (Real.sqrt y)) =
      (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, sitePolyAt k Lr D w d x :=
    PrimeNoise.integral_rankMeasure hW _
  have hM' : ∫ x, sitePolyAt k Lr D w d x ^ 2 ∂(PrimeNoise.rankMeasure y₀ (Real.sqrt y)) ≤ M := by
    rw [PrimeNoise.integral_rankMeasure hW (fun x => sitePolyAt k Lr D w d x ^ 2)]
    exact hM
  have hM0 : 0 ≤ M := (integral_nonneg fun x => sq_nonneg (sitePolyAt k Lr D w d x)).trans hM'
  have hBS : (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real
      (cornerBad k C xs ∪ (Ioc y₀ (y₀ + Real.sqrt y))ᶜ) ≤
      ∑ x₀ ∈ xs, prunedFraction k C y y₀ x₀ := by
    calc _ ≤ (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (cornerBad k C xs) +
          (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (Ioc y₀ (y₀ + Real.sqrt y))ᶜ :=
          measureReal_union_le _ _
      _ = (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (cornerBad k C xs) := by
          rw [rankMeasure_compl_window, add_zero]
      _ ≤ _ := measureReal_cornerBad_le hk hy hy₀ hy₀k xs
  have hS0 : 0 ≤ ∑ x₀ ∈ xs, prunedFraction k C y y₀ x₀ := measureReal_nonneg.trans hBS
  refine le_add_sqrt_mul_sqrt_of_forall hS0 hM0 fun lam hlam => ?_
  have h := WhiteNoiseLimit.localize_of_route (ρ := PrimeNoise.rankMeasure y₀ (Real.sqrt y))
    (fun x => cornerZ C β (EdgeWindow.edgeRank x)) d hFi hPi hP2i hBm (R' := 3) (by norm_num) he
    (fun x _ => (differentiable_cornerZ C β _).differentiableOn)
    (fun x hx => hbd x (hnotB x hx).1 (hnotB x hx).2)
    (fun x hx => by rw [hFdef, Set.indicator_of_mem (hnotB x hx).1]; rfl)
    (fun x hx => hPre x (hnotB x hx).1 (hnotB x hx).2)
    hFb hM' hlam
  rw [hFint, hPint] at h
  refine h.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hBS hA0
  have h2 := mul_le_mul_of_nonneg_left hBS hlam.le
  linarith

/-- The arithmetic of the field form: `d₁ + B t + B S + √B √S ≤ (2|K| + 1) P (t + S + √S)` when
`d₁ ≤ B t`, `0 ≤ B ≤ |K| P` and `1 ≤ P`. -/
lemma field_arith {B P K t S d₁ : ℝ} (hB0 : 0 ≤ B) (hBle : B ≤ |K| * P) (hP1 : 1 ≤ P)
    (ht0 : 0 ≤ t) (hS0 : 0 ≤ S) (hd : d₁ ≤ B * t) :
    d₁ + B * t + B * S + Real.sqrt B * Real.sqrt S ≤
      (2 * |K| + 1) * P * (t + S + Real.sqrt S) := by
  have hK0 := abs_nonneg K
  have hP0 : 0 ≤ P := by linarith
  have hsS := Real.sqrt_nonneg S
  have hsqB : Real.sqrt B ≤ 1 + B :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have e1 : B * t ≤ |K| * P * t := mul_le_mul_of_nonneg_right hBle ht0
  have e2 : B * S ≤ |K| * P * S := mul_le_mul_of_nonneg_right hBle hS0
  have e3 : Real.sqrt B * Real.sqrt S ≤ (1 + |K| * P) * Real.sqrt S :=
    mul_le_mul_of_nonneg_right (hsqB.trans (by linarith)) hsS
  have e4 : Real.sqrt S ≤ P * Real.sqrt S := le_mul_of_one_le_left hsS hP1
  have f1 : 0 ≤ P * t := mul_nonneg hP0 ht0
  have f2 : 0 ≤ |K| * P * S := mul_nonneg (mul_nonneg hK0 hP0) hS0
  have f3 : 0 ≤ P * S := mul_nonneg hP0 hS0
  have f4 : 0 ≤ |K| * P * Real.sqrt S := mul_nonneg (mul_nonneg hK0 hP0) hsS
  linarith

/-- **The `localize` field of `TridiagonalRouteInputs`** for the paper's corners, from the
per-window inputs (I1)–(I3), the size of the edge region and the second moment of `P_u`. -/
theorem corner_localize (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (Lr D : ℝ → ℕ)
    (w : (u : ℝ) → (j : ℕ) → (Fin j → Fin (D u)) → ℝ) (d : ℝ → ℕ)
    (xs : ℝ → ℕ → ℝ → Finset ℝ) {K a U₀ : ℝ}
    (hdeg : ∀ u k, IsEdgeScale u k → k ≤ d u)
    (hxs : ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k → ∀ y₀, ((xs u k y₀).card : ℝ) ≤ K * (1 + u) ^ a)
    (hbd : ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k → ∀ y₀ : ℝ, 0 < y₀ →
      |EdgeWindow.edgeU y₀ - u| ≤ 1 →
      ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt (edgeY u)), x ∉ cornerBad k C (xs u k y₀) →
      ∀ v : ℂ, ‖v‖ ≤ 2 → ‖cornerZ C β (EdgeWindow.edgeRank x) v‖ ≤ K * (1 + u) ^ a)
    (hPre : ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k → ∀ y₀ : ℝ, 0 < y₀ →
      |EdgeWindow.edgeU y₀ - u| ≤ 1 →
      ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt (edgeY u)), x ∉ cornerBad k C (xs u k y₀) →
      |sitePolyAt k (Lr u) (D u) (w u) (d u) x - (∑ j ∈ Finset.range (d u + 1),
        PrimeNoise.taylorCoeff (cornerZ C β (EdgeWindow.edgeRank x)) j).re| ≤
        K * (1 + u) ^ a * (2 : ℝ) ^ (-(k : ℝ)))
    (hFA : ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k → ∀ y₀ : ℝ, 0 < y₀ →
      |EdgeWindow.edgeU y₀ - u| ≤ 1 →
      ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt (edgeY u)),
        |cornerF C β (EdgeWindow.edgeRank x)| ≤ K * (1 + u) ^ a)
    (hM : ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k → ∀ y₀ : ℝ, 0 < y₀ →
      |EdgeWindow.edgeU y₀ - u| ≤ 1 →
      (Real.sqrt (edgeY u))⁻¹ * ∫ x in y₀..y₀ + Real.sqrt (edgeY u),
        sitePolyAt k (Lr u) (D u) (w u) (d u) x ^ 2 ≤ K * (1 + u) ^ a) :
    ∃ K' A' U₀' : ℝ, ∀ u, U₀' ≤ u → ∀ k, IsEdgeScale u k → ∀ y₀ : ℝ, 0 < y₀ →
      |EdgeWindow.edgeU y₀ - u| ≤ 1 → ∃ xs' : Finset ℝ,
      (xs'.card : ℝ) ≤ K' * (1 + u) ^ A' ∧
      |EdgeWindow.windowAvg (cornerStair C β) (Real.sqrt (edgeY u)) y₀ -
          (Real.sqrt (edgeY u))⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt (edgeY u),
            WhiteNoiseLimit.sitePoly (w u) (d u) (refSite k (Lr u) (D u)
              (edgePhase k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y'))))| ≤
        K' * (1 + u) ^ A' * ((2 : ℝ) ^ (-(k : ℝ)) +
          ∑ x₀ ∈ xs', prunedFraction k C (edgeY u) y₀ x₀ +
          Real.sqrt (∑ x₀ ∈ xs', prunedFraction k C (edgeY u) y₀ x₀)) := by
  refine ⟨2 * |K| + 1, |a|, max U₀ 0, fun u hu k hk y₀ hy₀ hyu => ?_⟩
  have hU₀ : U₀ ≤ u := le_trans (le_max_left _ _) hu
  have hu0 : 0 ≤ u := le_trans (le_max_right _ _) hu
  have hk1 : 1 ≤ k := hk.1
  have hk2 : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ edgeY u := hk.2.1
  have hY := EdgeWindow.edgeY_pos u
  obtain ⟨hy₀3, hy₀k⟩ := EdgeWindow.window_bounds hk1 hy₀ hyu hk2
  have h1u : 1 ≤ 1 + u := by linarith
  have hP1 : 1 ≤ (1 + u) ^ |a| := Real.one_le_rpow h1u (abs_nonneg a)
  have hBle : K * (1 + u) ^ a ≤ |K| * (1 + u) ^ |a| := by
    calc K * (1 + u) ^ a ≤ |K| * (1 + u) ^ a :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg (by linarith) _)
      _ ≤ |K| * (1 + u) ^ |a| :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1u (le_abs_self a))
            (abs_nonneg K)
  have hend : y₀ + Real.sqrt (edgeY u) ∈ Ioc y₀ (y₀ + Real.sqrt (edgeY u)) :=
    ⟨by linarith [Real.sqrt_pos.mpr hY], le_rfl⟩
  have hB0 : 0 ≤ K * (1 + u) ^ a :=
    (abs_nonneg _).trans (hFA u hU₀ k hk y₀ hy₀ hyu _ hend)
  have ht0 : (0 : ℝ) ≤ 2 ^ (-(k : ℝ)) := by positivity
  have he : 0 ≤ K * (1 + u) ^ a * (2 : ℝ) ^ (-(k : ℝ)) := mul_nonneg hB0 ht0
  refine ⟨xs u k y₀, ?_, ?_⟩
  · have hK0 := abs_nonneg K
    have hP0 : 0 ≤ (1 + u) ^ |a| := by linarith
    have := mul_nonneg (add_nonneg hK0 zero_le_one) hP0
    calc ((xs u k y₀).card : ℝ) ≤ K * (1 + u) ^ a := hxs u hU₀ k hk y₀
      _ ≤ |K| * (1 + u) ^ |a| := hBle
      _ ≤ (2 * |K| + 1) * (1 + u) ^ |a| := by nlinarith
  · have hw := corner_localize_window C β hk1 hY hy₀3 hy₀k (Lr u) (D u) (w u) (d u) (xs u k y₀) he
      (hbd u hU₀ k hk y₀ hy₀ hyu) (hPre u hU₀ k hk y₀ hy₀ hyu) (hFA u hU₀ k hk y₀ hy₀ hyu)
      (hM u hU₀ k hk y₀ hy₀ hyu)
    have hS0 : 0 ≤ ∑ x₀ ∈ xs u k y₀, prunedFraction k C (edgeY u) y₀ x₀ :=
      Finset.sum_nonneg fun _ _ => measureReal_nonneg
    have h2k : (2 : ℝ) ^ (-(k : ℝ)) = 1 / 2 ^ k := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    have hd : K * (1 + u) ^ a / 2 ^ d u ≤ K * (1 + u) ^ a * 2 ^ (-(k : ℝ)) := by
      rw [h2k, mul_one_div]
      exact div_le_div_of_nonneg_left hB0 (by positivity)
        (pow_le_pow_right₀ (by norm_num) (hdeg u k hk))
    exact hw.trans (field_arith hB0 hBle hP1 ht0 hS0 hd)

end MellinAveraging.CornerPhase

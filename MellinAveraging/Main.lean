import Mathlib
import MellinAveraging.Inputs
import MellinAveraging.Mellin
import MellinAveraging.RankAverage
import MellinAveraging.PrimeNoise
import MellinAveraging.QuasiRandom
import MellinAveraging.EdgeBounds.Growth
import MellinAveraging.Literature.NumberTheory
import MellinAveraging.AiryExpansion.GenusInput
import MellinAveraging.Minors.CovarianceBound
import MellinAveraging.ThermalMoments.EFBL
import MellinAveraging.WhiteNoiseLimit.RankSite

/-!
# Main theorems

The paper's main results, proved from the finished modules (`Mellin`, `RankAverage`, `PrimeNoise`)
and the literature inputs collected as structure fields in `Inputs.lean`. Equation labels refer to
the paper.

## Main results

1. **One frozen GUE array** (§3: eq:selfavg, eq:MFB(s), eq:f_B,k):
   `typical_array_mellin_poles`. Under `GUEInputs` (eq:cov, EFBL, eq:ZdZbound) and `AiryInputs`,
   with a `C¹` profile and `0 < η < (log 2)/6`, for almost every array and every order `N` the
   Mellin transform of the unaveraged staircase `F_B` is `-∑_{-n ≤ k ≤ N} f_{B,k}/(s-k)` plus a
   function holomorphic on `Re s < N + 1`, and `(s - k) M_{F_B}(s) → -f_{B,k}`.
   For the paper's `F_{B,L}` (`gueThermalProduct`, built from `EdgeBounds.cZ`) the growth field
   of `GUEInputs` is proved (`gueThermalProduct_growth`), as are `memLp`
   (`memLp_gueThermalProduct`) and the moment part of `cov` (`moment_gueThermalProduct`,
   `cov_gueThermalProduct` via `Minors.cov_envelope_of_moment_and_far`), given the GUE
   eigenvalue law of each corner: `gueInputs_of_far_mean`. EFBL (eq:Amean) is
   `mean_gueThermalProduct`, from `ThermalMoments.gueInputs_mean` and the cited
   `Literature.OlverUniformEdge`; together: `gueInputs_of_far`, which needs only the
   large-separation covariance bound.
   For the paper's objects (true Airy moments `AiryExpansion.airyMomentB`, cited genus expansion):
   `typical_array_mellin_poles_paper`.
   Coefficient form: `typical_array_hasMellinPoles`; the coefficients are intrinsic to the
   transform (`HasMellinPoles.unique`). The chain of the proof:
   * eq:cL: `smoothAvg_rankExtension`, `smoothAvg_eq_window_sum`;
   * eq:var from eq:cov: `var_rankAverage_le`, `varBound_le_exp` (rate `(log 2)/3 - η - ε`);
   * eq:cl-meansplit from EFBL: `bias_rankAverage_le`, `eventually_bias_small`;
   * every large `u` at once (App. A.3): `RankAverage.ae_eventually_selfavg_rankExtension`, with
     the exponents chosen in the proof (this is where `η < (log 2)/6` is used);
   * `|F̄ - m_B| ≤ 2e^{-c'u}` gives the expansion of `F̄` to every order:
     `two_mul_exp_neg_le_rpow`, `mellin_poles_of_windowAvg_close`;
   * the window does not move the Mellin poles: `WindowHyp.mellin_expansion_of_windowAvg`.
2. **The cylinder from residues** (eq:cumulant, eq:Cgn for `n = 2`): `cylinder_from_residues`.
   For almost every array, any Mellin poles read off from the three observed staircase transforms
   (`{1}`, `{2}`, `{1,2}`) give
   `-Res₀ M_{F_{12}} - Res₋₁ M_{F_1} Res₁ M_{F_2} - Res₁ M_{F_1} Res₋₁ M_{F_2}`
   `= Z_{0,2} = f_{12,0} - f_{1,-1} f_{2,1} - f_{1,1} f_{2,-1}`, the `u⁰` coefficient of the
   connected expansion `m_{12} - m_1 m_2` (`connected_coeff_zero`). The general-`n` form of
   eq:Cgn is `cgn_main` in `Cumulants.lean`.
3. **The deterministic tridiagonal matrix** (§4.1–4.2): `tridiagonal_mellin_poles`
   (`0 < η < (log 2)/6`). The smooth window is a superposition of rank windows
   `(y₀, y₀ + √y]` (`EdgeWindow.abs_smoothAvg_sub_le_of_windows`: change of variables `u ↦ y`,
   splitting into windows, kernel variation `O(w^{-2} y^{-1/2})` across a window), and on each
   window the staircase phases `ω_p y_{L+1}` of the ranks give the continuous phases `ω_p y'` up
   to `(∑|c|) 2m 2^m · 2(2y/3)^{-1/2}` (`EdgeWindow.norm_rankStairPoly_sub_rankAvgPoly_le`,
   first-order Euler–Maclaurin). The error budget `TridiagonalInputs.window_average` (one window)
   and `TridiagonalInputs.smooth_average` combine the constituents of `TridiagonalInputs`
   ((a) `airy`, (b) `localize` per rank window, `growth`: the paper's own claims) and the cited
   explicit-constant prime number theorem `Literature.PNTExplicitExponent` with the proved steps
   `PrimeNoise.rank_average_eq_phase_average` (rank average = uniform-phase average up to
   `Q^{-m}`) and `PrimeNoise.rank_prune_max_fraction` (pruned fraction `≤ 3 · 2^{-m}`,
   `prunedFraction_le`), giving `F̄_B = m_B + O(u^A 2^{-m/2})` (the `√ε` of the corrected
   localization step, `WhiteNoiseLimit.bad_rank_bound`); the prime-scale arithmetic
   (`exists_edgeScale`, `two_rpow_neg_le_of_edgeScale`, `PrimeNoise.m_bounds_edge`) turns this
   into `O(u^A e^{-c₁ u^{1/3}})`, `c₁ = (log 2/16)(2/3)^{1/3}`; hence the same Mellin poles and
   residues `f_{B,k}`. `tridiagonal_mellin_poles_route` replaces the `airy` claim by the named
   inputs of the white-noise route (`TridiagonalRouteInputs`: (I2) `P_u` is the site polynomial
   `WhiteNoiseLimit.sitePoly`, a phase polynomial of degree `≤ 2m` by
   `WhiteNoiseLimit.isPhasePoly_sitePoly`; the step-(2b) collision budget; (I4) the Gaussian
   average with quartic growth, `WhiteNoiseLimit.airy_of_route_pow` at `p = 4`; (I5) the
   white-noise rate, open).
4. **Prime phases** (§4.3, eq:MFph-MPiFph): `prime_phase_mellin_entire`. For the paper's
   observable (`phaseObsSeq`, thermal coefficients `phaseTemp`, primes `phasePrime`), the Mellin
   transform of `F^ph_B - Π₀F^ph_B` (limit of `∫_1^{log₂(N+2)}`) exists for every `s` and is
   entire, unconditionally: `QuasiRandom.oscMellin_phaseObs` with its hypotheses checked
   (`phasePmax_le` from `QuasiRandom.nth_prime_le`, `norm_phaseTemp_le`).

## Not covered here

* In §4.3, the identification of the zero mode `Π₀F^ph_B` with the Gaussian thermal moments
  (Wick pairings with `O(q²/P_L)` collisions).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace MellinAveraging

/-! ## The window profile -/

/-- The window profile `φ` of eq:Fbar: `C¹`, bounded with bounded derivative, nonnegative,
vanishing outside `[-1, 1]`, with `∫ φ = 1`. -/
structure Profile (φ φ' : ℝ → ℝ) (Φ Φ' : ℝ) : Prop where
  /-- `φ` is differentiable with derivative `φ'`. -/
  deriv : ∀ x, HasDerivAt φ (φ' x) x
  /-- `|φ| ≤ Φ`. -/
  bound : ∀ x, |φ x| ≤ Φ
  /-- `|φ'| ≤ Φ'`. -/
  deriv_bound : ∀ x, |φ' x| ≤ Φ'
  /-- `φ ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ φ x
  /-- `φ` vanishes outside `[-1, 1]`. -/
  supp : ∀ x, 1 < |x| → φ x = 0
  /-- `∫ φ = 1`. -/
  one : ∫ x, φ x = 1

namespace Profile

variable {φ φ' : ℝ → ℝ} {Φ Φ' : ℝ}

theorem continuous (h : Profile φ φ' Φ Φ') : Continuous φ :=
  continuous_iff_continuousAt.2 fun x => (h.deriv x).continuousAt

theorem integrable (h : Profile φ φ' Φ Φ') : Integrable φ := by
  refine h.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) ?_)
  intro x hx
  apply h.supp
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; exact hx

/-- A profile, a window `η > 0`, and a measurable `F` of polynomial growth satisfy the
hypotheses of the Mellin window comparison (`WindowHyp`). -/
theorem windowHyp (h : Profile φ φ' Φ Φ') {η : ℝ} (hη : 0 < η) {F : ℝ → ℝ} (hFm : Measurable F)
    {K : ℝ} {P : ℕ} (hF : ∀ v, |F v| ≤ K * (1 + |v|) ^ P) :
    WindowHyp φ η (fun v => (F v : ℂ)) P K where
  eta_pos := hη
  phi_meas := h.continuous.measurable
  phi_int := h.integrable
  phi_supp := fun x hx => by
    by_contra hlt
    exact hx (h.supp x (lt_of_not_ge hlt))
  phi_one := h.one
  F_meas := Complex.measurable_ofReal.comp hFm
  A_nonneg := Nat.cast_nonneg P
  F_bound := fun v hv => by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_natCast]
    simpa [abs_of_nonneg hv] using hF v

end Profile

/-- The complex window average of a real function is the real window average `smoothAvg`. -/
theorem windowAvg_ofReal (φ : ℝ → ℝ) (η : ℝ) (F : ℝ → ℝ) (u : ℝ) :
    windowAvg φ η (fun v => (F v : ℂ)) u = (RankAverage.smoothAvg φ η F u : ℂ) := by
  rw [RankAverage.smoothAvg_eq_Fbar, ← integral_complex_ofReal]
  unfold windowAvg window
  congr 1; funext x; push_cast; ring

/-- `u^{-k}` as a complex power. -/
theorem cpow_neg_intCast (u : ℝ) (k : ℤ) :
    (u : ℂ) ^ (-(k : ℂ)) = ((u ^ (-k) : ℝ) : ℂ) := by
  rw [show -(k : ℂ) = ((-k : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast,
    Complex.ofReal_zpow]

/-- Exponential decay beats every power: `2 e^{-c u} ≤ (2 N!/c^N) u^{-N}` for `u > 0`. -/
theorem two_mul_exp_neg_le_rpow {c : ℝ} (hc : 0 < c) (N : ℕ) {u : ℝ} (hu : 0 < u) :
    2 * Real.exp (-c * u) ≤ (2 * N.factorial / c ^ N) * u ^ (-(N : ℝ)) := by
  have h := Real.pow_div_factorial_le_exp (x := c * u) (by positivity) N
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hcu : 0 < (c * u) ^ N := by positivity
  rw [Real.rpow_neg hu.le, Real.rpow_natCast, neg_mul, Real.exp_neg]
  rw [div_le_iff₀ hfac] at h
  rw [mul_pow] at h hcu
  have : (Real.exp (c * u))⁻¹ ≤ N.factorial / (c ^ N * u ^ N) := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div, div_le_iff₀ hfac]
    linarith
  calc 2 * (Real.exp (c * u))⁻¹ ≤ 2 * (N.factorial / (c ^ N * u ^ N)) := by gcongr
    _ = 2 * N.factorial / c ^ N * (u ^ N)⁻¹ := by field_simp

/-! ## From closeness to the Airy moment to the Mellin poles -/

/-- **Mellin poles from closeness to the Airy moment.** If the window average `F̄` of a real
`F` is within `O(u^{-N})` of `m_B(u)` for every `N`, and `m_B` has the expansion
`∑_{k ≥ -n} f_k u^{-k}`, then for every order `N` the Mellin transform of `F` itself is
`-∑_{-n ≤ k ≤ N} f_k/(s - k)` plus a function holomorphic on `Re s < N + 1`, on the half plane where
the integral converges. -/
theorem mellin_poles_of_windowAvg_close {φ : ℝ → ℝ} {η : ℝ} {F : ℝ → ℝ} {A K : ℝ}
    (hW : WindowHyp φ η (fun v => (F v : ℂ)) A K) {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ}
    (hm : ∀ N : ℕ, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |m u - ∑ k ∈ Finset.Icc (-(n : ℤ)) N, f k * u ^ (-k)| ≤ C * u ^ (-((N : ℝ) + 1)))
    (hclose : ∀ N : ℕ, ∃ C U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η F u - m u| ≤ C * u ^ (-(N : ℝ)))
    (N : ℕ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      ∀ s : ℂ, s.re < -A → s.re < -n →
        mellinOne (fun v => (F v : ℂ)) s =
          -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s := by
  set S := Finset.Icc (-(n : ℤ)) N with hS
  obtain ⟨C₁, hC₁⟩ := hm N
  obtain ⟨C₂, U, hU⟩ := hclose (N + 1)
  set U' := max U 1 with hU'
  have hU'1 : 1 ≤ U' := le_max_right _ _
  set B₀ := (∫ x, |φ x|) * (K * 3 ^ A * U' ^ A) + (∑ k ∈ S, |f k|) * U' ^ n with hB₀
  have hR : ∀ u : ℝ, 1 < u → ‖expansionRemainder (windowAvg φ η (fun v => (F v : ℂ))) S
      (fun k => (f k : ℂ)) u‖ ≤ (|C₁| + |C₂| + |B₀| * U' ^ ((N : ℝ) + 1)) *
        u ^ (-(((N : ℤ) : ℝ) + 1)) := by
    intro u hu
    have hu0 : 0 < u := by linarith
    have hcast : (((N : ℤ) : ℝ) + 1) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have heq : expansionRemainder (windowAvg φ η (fun v => (F v : ℂ))) S (fun k => (f k : ℂ)) u
        = ((RankAverage.smoothAvg φ η F u - ∑ k ∈ S, f k * u ^ (-k) : ℝ) : ℂ) := by
      unfold expansionRemainder
      rw [windowAvg_ofReal]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cpow_neg_intCast]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < u ^ (-((N : ℝ) + 1)) := Real.rpow_pos_of_pos hu0 _
    by_cases huU : U' ≤ u
    · have h1 := hC₁ u hu.le
      have h2 := hU u ((le_max_left _ _).trans huU)
      have h2' : u ^ (-((N + 1 : ℕ) : ℝ)) = u ^ (-((N : ℝ) + 1)) := by push_cast; ring_nf
      rw [h2'] at h2
      calc |RankAverage.smoothAvg φ η F u - ∑ k ∈ S, f k * u ^ (-k)|
          ≤ |RankAverage.smoothAvg φ η F u - m u| + |m u - ∑ k ∈ S, f k * u ^ (-k)| :=
            abs_sub_le _ _ _
        _ ≤ C₂ * u ^ (-((N : ℝ) + 1)) + C₁ * u ^ (-((N : ℝ) + 1)) := add_le_add h2 h1
        _ ≤ (|C₁| + |C₂| + |B₀| * U' ^ ((N : ℝ) + 1)) * u ^ (-((N : ℝ) + 1)) := by
            have : 0 ≤ |B₀| * U' ^ ((N : ℝ) + 1) * u ^ (-((N : ℝ) + 1)) := by positivity
            nlinarith [le_abs_self C₁, le_abs_self C₂]
    · push Not at huU
      have hbar : |RankAverage.smoothAvg φ η F u| ≤ (∫ x, |φ x|) * (K * 3 ^ A * U' ^ A) := by
        have := hW.windowAvg_bound hu.le
        rw [windowAvg_ofReal, Complex.norm_real, Real.norm_eq_abs] at this
        refine this.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => abs_nonneg _))
        have hK : 0 ≤ K * 3 ^ A := mul_nonneg hW.C_nonneg (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le huU.le hW.A_nonneg) hK
      have hsum : |∑ k ∈ S, f k * u ^ (-k)| ≤ (∑ k ∈ S, |f k|) * U' ^ n := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hk := (Finset.mem_Icc.1 hk).1
        rw [abs_of_pos (zpow_pos hu0 _)]
        calc u ^ (-k) ≤ u ^ (n : ℤ) := zpow_le_zpow_right₀ hu.le (by omega)
          _ = u ^ n := zpow_natCast u n
          _ ≤ U' ^ n := pow_le_pow_left₀ hu0.le huU.le n
      have htot : |RankAverage.smoothAvg φ η F u - ∑ k ∈ S, f k * u ^ (-k)| ≤ |B₀| := by
        refine (abs_sub _ _).trans ?_
        rw [hB₀]
        refine le_trans ?_ (le_abs_self _)
        exact add_le_add hbar hsum
      have hge : 1 ≤ U' ^ ((N : ℝ) + 1) * u ^ (-((N : ℝ) + 1)) := by
        rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hu0 _)]
        exact Real.rpow_le_rpow hu0.le huU.le (by positivity)
      calc |RankAverage.smoothAvg φ η F u - ∑ k ∈ S, f k * u ^ (-k)| ≤ |B₀| := htot
        _ ≤ |B₀| * (U' ^ ((N : ℝ) + 1) * u ^ (-((N : ℝ) + 1))) := le_mul_of_one_le_right
            (abs_nonneg _) hge
        _ ≤ (|C₁| + |C₂| + |B₀| * U' ^ ((N : ℝ) + 1)) * u ^ (-((N : ℝ) + 1)) := by
            have : 0 ≤ (|C₁| + |C₂|) * u ^ (-((N : ℝ) + 1)) := by positivity
            nlinarith
  obtain ⟨G, hG, hMG⟩ := hW.mellin_expansion_of_windowAvg (S := S) (f := fun k => (f k : ℂ))
    (N := (N : ℤ)) hR
  refine ⟨G, ?_, fun s hsA hsn => ?_⟩
  · convert hG using 3
  · refine hMG s hsA (fun k hk => ?_) ?_
    · have := (Finset.mem_Icc.1 hk).1
      have : (-(n : ℝ)) ≤ k := by exact_mod_cast this
      linarith
    · have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-! ## eq:cL for the rank staircase -/

/-- The kernel of `smoothAvg` is the integrand of `cellWeight` with `w = e^{-η u}`. -/
theorem smoothKernel_eq_cell (φ : ℝ → ℝ) (η u v : ℝ) :
    RankAverage.smoothKernel φ η u v = φ ((v - u) / Real.exp (-η * u)) / Real.exp (-η * u) := by
  unfold RankAverage.smoothKernel
  have h : Real.exp (-η * u) = (Real.exp (η * u))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h, div_inv_eq_mul, div_inv_eq_mul]

theorem uRank_le_succ {L : ℕ} (hL : 1 ≤ L) :
    RankAverage.uRank (L : ℝ) ≤ RankAverage.uRank ((L : ℝ) + 1) :=
  Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hL) (by linarith)

theorem intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : EqOn f g (Ioo a b)) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h]

theorem intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : EqOn f g (Ioo a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]
    at hg ⊢
  exact hg.congr_fun h.symm measurableSet_Ioo

/-- **eq:cL.** The window average of the rank staircase eq:FB is the weighted sum of the corners,
`F̄(u) = ∑_{L=1}^{n} c_L(u) F_L`, whenever the window lies in `[0, log₂(n+1)]`. -/
theorem smoothAvg_rankExtension {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφs : ∀ x, 1 < |x| → φ x = 0) (η : ℝ) (FL : ℕ → ℝ) {u : ℝ} {n : ℕ}
    (hwu : Real.exp (-η * u) ≤ u)
    (hn : u + Real.exp (-η * u) ≤ RankAverage.uRank ((n : ℝ) + 1)) :
    RankAverage.smoothAvg φ η (RankAverage.rankExtension FL) u =
      ∑ L ∈ Finset.Ico 1 (n + 1), RankAverage.rankWeight φ u (Real.exp (-η * u)) L * FL L := by
  set w := Real.exp (-η * u) with hw
  have hw' : Real.exp (-(η * u)) = w := by rw [hw]; ring_nf
  set a : ℕ → ℝ := fun L => RankAverage.uRank (L : ℝ) with ha
  have ha1 : a 1 = 0 := by simp [ha, RankAverage.uRank]
  have han : a (n + 1) = RankAverage.uRank ((n : ℝ) + 1) := by simp [ha]
  have hsucc : ∀ L : ℕ, a (L + 1) = RankAverage.uRank ((L : ℝ) + 1) := fun L => by simp [ha]
  have hcell : ∀ L, 1 ≤ L → EqOn
      (fun v => RankAverage.rankExtension FL v * RankAverage.smoothKernel φ η u v)
      (fun v => FL L * (φ ((v - u) / w) / w)) (Ioo (a L) (a (L + 1))) := by
    intro L hL v hv
    have h2 : v < RankAverage.uRank ((L : ℝ) + 1) := by rw [← hsucc]; exact hv.2
    simp only
    rw [RankAverage.rankExtension_eq FL hL hv.1.le h2, smoothKernel_eq_cell]
  have hle : ∀ L, 1 ≤ L → a L ≤ a (L + 1) := fun L hL => by
    rw [hsucc]; exact uRank_le_succ hL
  have hint : ∀ L ∈ Set.Ico 1 (n + 1), IntervalIntegrable
      (fun v => RankAverage.rankExtension FL v * RankAverage.smoothKernel φ η u v) volume
      (a L) (a (L + 1)) :=
    fun L hL => intervalIntegrable_congr_Ioo (hle L hL.1) (hcell L hL.1)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [RankAverage.smoothAvg_eq_intervalIntegral hφc hφs η _ (a := a 1) (b := a (n + 1))
      (by rw [ha1, hw']; linarith) (by rw [han, hw']; exact hn),
    ← intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega : 1 ≤ n + 1) hint]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hL1 := (Finset.mem_Ico.1 hL).1
  rw [intervalIntegral_congr_Ioo (hle L hL1) (hcell L hL1), intervalIntegral.integral_const_mul,
    mul_comm, hsucc]
  rfl

/-! ## Per-centre variance and bias from the GUE inputs (eq:var, eq:cl-meansplit) -/

/-- The window plus one rank cell at centre `t`: `e^{-ηt} + (4/log 2) e^{-t log 2}`. -/
def windowSpread (η t : ℝ) : ℝ :=
  Real.exp (-η * t) + 4 / Real.log 2 * Real.exp (-Real.log 2 * t)

/-- Number of ranks used at centre `t`: `n_t = ⌈2^{t+1}⌉`. -/
def rankCut (t : ℝ) : ℕ := ⌈(2 : ℝ) ^ (t + 1)⌉₊

theorem uRank_rankCut (t : ℝ) : t + 1 ≤ RankAverage.uRank ((rankCut t : ℝ) + 1) := by
  unfold RankAverage.uRank rankCut
  rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
  have := Nat.le_ceil ((2 : ℝ) ^ (t + 1))
  linarith

theorem exp_neg_mul_le_one {η t : ℝ} (hη : 0 ≤ η) (ht : 0 ≤ t) : Real.exp (-η * t) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith)

/-- `2^{t - w} ≥ 2^t/2` for `w ≤ 1`, in exponential form. -/
theorem two_rpow_sub_ge {t w : ℝ} (hw : w ≤ 1) :
    Real.exp (Real.log 2 * t) / 2 ≤ (2 : ℝ) ^ (t - w) := by
  rw [Real.rpow_def_of_pos two_pos]
  have hlog := Real.log_pos one_lt_two
  have h1 : Real.log 2 * t - Real.log 2 ≤ Real.log 2 * (t - w) := by nlinarith
  calc Real.exp (Real.log 2 * t) / 2 = Real.exp (Real.log 2 * t - Real.log 2) := by
        rw [Real.exp_sub, Real.exp_log two_pos]
    _ ≤ Real.exp (Real.log 2 * (t - w)) := Real.exp_le_exp.2 h1

/-- Support of the eq:cL weights: a rank with nonzero weight at centre `t ≥ 0` has
`|u_L - t| ≤ windowSpread η t`. -/
theorem abs_uRank_sub_le_spread {φ : ℝ → ℝ} (hφs : ∀ x, 1 < |x| → φ x = 0) {η t : ℝ}
    (hη : 0 < η) (ht : 0 ≤ t) {L : ℕ} (hL : 1 ≤ L)
    (hne : RankAverage.rankWeight φ t (Real.exp (-η * t)) L ≠ 0) :
    |RankAverage.uRank L - t| ≤ windowSpread η t := by
  have h := RankAverage.abs_uRank_sub_le_of_rankWeight_ne_zero hφs (Real.exp_pos _) hL hne
  refine h.trans ?_
  show _ ≤ Real.exp (-η * t) + 4 / Real.log 2 * Real.exp (-Real.log 2 * t)
  refine add_le_add le_rfl ?_
  have hlog := Real.log_pos one_lt_two
  have h2 := two_rpow_sub_ge (t := t) (exp_neg_mul_le_one hη.le ht)
  have hE := Real.exp_pos (Real.log 2 * t)
  calc 2 / (Real.log 2 * (2 : ℝ) ^ (t - Real.exp (-η * t)))
      ≤ 2 / (Real.log 2 * (Real.exp (Real.log 2 * t) / 2)) := by gcongr
    _ = 4 / Real.log 2 * Real.exp (-Real.log 2 * t) := by
        rw [neg_mul, Real.exp_neg]; field_simp; ring

theorem tendsto_windowSpread {η : ℝ} (hη : 0 < η) :
    Tendsto (windowSpread η) atTop (𝓝 0) := by
  have hlog := Real.log_pos one_lt_two
  have h1 : Tendsto (fun t => Real.exp (-η * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη)
    refine this.congr fun t => ?_
    simp [neg_mul]
  have h2 : Tendsto (fun t => Real.exp (-Real.log 2 * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlog)
    refine this.congr fun t => ?_
    simp [neg_mul]
  have := h1.add (h2.const_mul (4 / Real.log 2))
  rw [mul_zero, add_zero] at this
  exact this.congr (fun t => by simp [windowSpread, neg_mul])

theorem covEnvelope_mono {M₁ M₂ : ℝ} (h0 : 0 ≤ M₁) (h : M₁ ≤ M₂) (k : ℕ) :
    RankAverage.covEnvelope M₁ k ≤ RankAverage.covEnvelope M₂ k := by
  unfold RankAverage.covEnvelope
  split_ifs
  · exact le_rfl
  · exact min_le_min_left _ (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h 2) (by positivity))

/-- Ranks in the window: `t - 1/2 ≤ u_L ≤ t + 1/2` once the spread is at most `1/2`. -/
theorem uRank_mem_of_spread {φ : ℝ → ℝ} (hφs : ∀ x, 1 < |x| → φ x = 0) {η t : ℝ}
    (hη : 0 < η) (ht : 0 ≤ t) (hsp : windowSpread η t ≤ 1 / 2) {L : ℕ} (hL : 1 ≤ L)
    (hne : RankAverage.rankWeight φ t (Real.exp (-η * t)) L ≠ 0) :
    t - 1 / 2 ≤ RankAverage.uRank L ∧ RankAverage.uRank L ≤ t + 1 / 2 := by
  have := (abs_uRank_sub_le_spread hφs hη ht hL hne).trans hsp
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]

/-- `L^{2/3} ≤ 2 e^{(2/3) t log 2}` for `u_L ≤ t + 1/2`. -/
theorem rpow_two_thirds_le {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (h : RankAverage.uRank L ≤ t + 1 / 2) :
    (L : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 * Real.exp (2 / 3 * Real.log 2 * t) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog := Real.log_pos one_lt_two
  have hlogL : Real.log L ≤ (t + 1 / 2) * Real.log 2 := by
    have : RankAverage.uRank L = Real.log L / Real.log 2 := rfl
    rw [this, div_le_iff₀ hlog] at h
    exact h
  rw [Real.rpow_def_of_pos hL0]
  calc Real.exp (Real.log L * (2 / 3)) ≤ Real.exp (1 / 3 * Real.log 2 + 2 / 3 * Real.log 2 * t) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (1 / 3 * Real.log 2) * Real.exp (2 / 3 * Real.log 2 * t) := Real.exp_add _ _
    _ ≤ 2 * Real.exp (2 / 3 * Real.log 2 * t) := by
        gcongr
        calc Real.exp (1 / 3 * Real.log 2) ≤ Real.exp (Real.log 2) :=
              Real.exp_le_exp.2 (by nlinarith)
          _ = 2 := Real.exp_log two_pos

/-- `L^{-2/3} ≤ 2 e^{-(2/3) t log 2}` for `u_L ≥ t - 1/2`. -/
theorem rpow_neg_two_thirds_le {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (h : t - 1 / 2 ≤ RankAverage.uRank L) :
    (L : ℝ) ^ (-(2 : ℝ) / 3) ≤ 2 * Real.exp (-(2 / 3 * Real.log 2) * t) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog := Real.log_pos one_lt_two
  have hlogL : (t - 1 / 2) * Real.log 2 ≤ Real.log L := by
    have : RankAverage.uRank L = Real.log L / Real.log 2 := rfl
    rw [this, le_div_iff₀ hlog] at h
    exact h
  rw [Real.rpow_def_of_pos hL0]
  calc Real.exp (Real.log L * (-2 / 3))
      ≤ Real.exp (1 / 3 * Real.log 2 + -(2 / 3 * Real.log 2) * t) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (1 / 3 * Real.log 2) * Real.exp (-(2 / 3 * Real.log 2) * t) := Real.exp_add _ _
    _ ≤ 2 * Real.exp (-(2 / 3 * Real.log 2) * t) := by
        gcongr
        calc Real.exp (1 / 3 * Real.log 2) ≤ Real.exp (Real.log 2) :=
              Real.exp_le_exp.2 (by nlinarith)
          _ = 2 := Real.exp_log two_pos

section GUE

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The rank average at centre `t` as a finite weighted sum over the window ranks
(eq:cL restricted to the ranks with nonzero weight). -/
theorem smoothAvg_eq_window_sum {φ φ' : ℝ → ℝ} {Φ Φ' : ℝ} (hφ : Profile φ φ' Φ Φ') {η : ℝ}
    (hη : 0 < η) (FL : ℕ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    RankAverage.smoothAvg φ η (RankAverage.rankExtension FL) t =
      ∑ L ∈ (Finset.Ico 1 (rankCut t + 1)).filter
          (fun L => RankAverage.rankWeight φ t (Real.exp (-η * t)) L ≠ 0),
        RankAverage.rankWeight φ t (Real.exp (-η * t)) L * FL L := by
  have hw1 := exp_neg_mul_le_one hη.le (by linarith : (0 : ℝ) ≤ t)
  rw [smoothAvg_rankExtension hφ.continuous hφ.supp η FL (by linarith)
    (by linarith [uRank_rankCut t])]
  refine (Finset.sum_filter_of_ne fun L _ h => ?_).symm
  exact left_ne_zero_of_mul h

/-- **eq:var from eq:cov.** At every centre `t ≥ 1` whose window spread is at most `1/2`, the
rank average of a GUE array is square integrable and
`Var F̄(t) ≤ κ_t · A₀ (3+t)^p (4M_t + 1)`, with the maximal weight
`κ_t = 2Φ/(log 2 · 2^{t-w} w)` (`w = e^{-ηt}`) and `M_t = 2 e^{(2/3) t log 2} ≥ L^{2/3}`. -/
theorem var_rankAverage_le {φ φ' : ℝ → ℝ} {Φ Φ' : ℝ} (hφ : Profile φ φ' Φ Φ') {η : ℝ}
    (hη : 0 < η) [IsFiniteMeasure μ] {FL : Ω → ℕ → ℝ} {m : ℝ → ℝ} (hG : GUEInputs μ FL m) :
    ∃ A₀ : ℝ, ∃ p : ℕ, 0 ≤ A₀ ∧ ∀ t, 1 ≤ t → windowSpread η t ≤ 1 / 2 →
      MemLp (fun ω => RankAverage.smoothAvg φ η (RankAverage.rankExtension (FL ω)) t) 2 μ ∧
      Var[fun ω => RankAverage.smoothAvg φ η (RankAverage.rankExtension (FL ω)) t; μ] ≤
        2 * Φ / (Real.log 2 * ((2 : ℝ) ^ (t - Real.exp (-η * t)) * Real.exp (-η * t))) *
          (A₀ * (3 + t) ^ p * (4 * (2 * Real.exp (2 / 3 * Real.log 2 * t)) + 1)) := by
  obtain ⟨A₀, p, hA₀, hcov⟩ := hG.cov
  refine ⟨A₀, p, hA₀, fun t ht hsp => ?_⟩
  set w := Real.exp (-η * t) with hw
  have hwpos : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := exp_neg_mul_le_one hη.le (by linarith)
  set c : ℕ → ℝ := fun L => RankAverage.rankWeight φ t w L with hc
  set W := (Finset.Ico 1 (rankCut t + 1)).filter (fun L => c L ≠ 0) with hW
  have hX : (fun ω => RankAverage.smoothAvg φ η (RankAverage.rankExtension (FL ω)) t) =
      fun ω => ∑ L ∈ W, c L * FL ω L := by
    funext ω; exact smoothAvg_eq_window_sum hφ hη (FL ω) ht
  have hmemW : ∀ L ∈ W, 1 ≤ L ∧ c L ≠ 0 := fun L hL => by
    rw [hW, Finset.mem_filter, Finset.mem_Ico] at hL
    exact ⟨hL.1.1, hL.2⟩
  have hF : ∀ L ∈ W, MemLp (fun ω => FL ω L) 2 μ := fun L _ => hG.memLp L
  rw [hX]
  refine ⟨memLp_finsetSum W (fun L hL => (hF L hL).const_mul (c L)), ?_⟩
  set M := 2 * Real.exp (2 / 3 * Real.log 2 * t) with hM
  have hM0 : 0 ≤ M := by positivity
  have hrange : ∀ L ∈ W, t - 1 / 2 ≤ RankAverage.uRank L ∧ RankAverage.uRank L ≤ t + 1 / 2 :=
    fun L hL => uRank_mem_of_spread hφ.supp hη (by linarith) hsp (hmemW L hL).1 (hmemW L hL).2
  -- the covariance envelope inside the window, for `L' ≤ L`
  have key : ∀ L ∈ W, ∀ L' ∈ W, L' ≤ L →
      |cov[fun ω => FL ω L, fun ω => FL ω L'; μ]| ≤
        A₀ * (3 + t) ^ p * RankAverage.covEnvelope M ((L : ℤ) - L').natAbs := by
    intro L hL L' hL' hle
    have hL1 := (hmemW L hL).1
    have hL'1 := (hmemW L' hL').1
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
    have hL'0 : (0 : ℝ) < L' := by exact_mod_cast hL'1
    obtain ⟨h1, h2⟩ := hrange L hL
    obtain ⟨h1', h2'⟩ := hrange L' hL'
    have hratio : (L : ℝ) ≤ 2 * L' := by
      have hd : RankAverage.uRank L ≤ RankAverage.uRank L' + 1 := by linarith
      unfold RankAverage.uRank at hd
      have : Real.logb 2 L' + 1 = Real.logb 2 (2 * L') := by
        rw [Real.logb_mul (by norm_num) hL'0.ne', Real.logb_self_eq_one one_lt_two]; ring
      rw [this, Real.logb_le_logb one_lt_two hL0 (by positivity)] at hd
      exact hd
    have hratio' : L ≤ 2 * L' := by exact_mod_cast hratio
    have h2L : 2 * (L - L') ≤ L := by omega
    have hc0 := hcov L L' hL'1 hle h2L
    have hnat : ((L : ℤ) - L').natAbs = L - L' := by omega
    rw [hnat]
    refine hc0.trans ?_
    have hlogL : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast hL1)
    have hp : (2 + Real.logb 2 L) ^ p ≤ (3 + t) ^ p := by
      apply pow_le_pow_left₀ (by linarith)
      have : Real.logb 2 L ≤ t + 1 / 2 := h2
      linarith
    have hE : RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') ≤
        RankAverage.covEnvelope M (L - L') :=
      covEnvelope_mono (by positivity) (rpow_two_thirds_le hL1 h2) _
    have hE0 := RankAverage.covEnvelope_nonneg ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L')
    calc A₀ * (2 + Real.logb 2 L) ^ p * RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L')
        ≤ A₀ * (3 + t) ^ p * RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
          gcongr
      _ ≤ A₀ * (3 + t) ^ p * RankAverage.covEnvelope M (L - L') := by gcongr
  have hcovW : ∀ L ∈ W, ∀ L' ∈ W,
      |cov[fun ω => FL ω L, fun ω => FL ω L'; μ]| ≤
        A₀ * (3 + t) ^ p * RankAverage.covEnvelope M ((L : ℤ) - L').natAbs := by
    intro L hL L' hL'
    rcases le_total L' L with h | h
    · exact key L hL L' hL' h
    · rw [covariance_comm, show ((L : ℤ) - L').natAbs = ((L' : ℤ) - L).natAbs by omega]
      exact key L' hL' L hL h
  have hc1 : ∑ L ∈ W, c L = 1 := by
    rw [hW, Finset.sum_filter_ne_zero]
    exact RankAverage.sum_rankWeight_eq_one hφ.continuous hφ.supp hφ.one hwpos (by linarith)
      (by linarith [uRank_rankCut t])
  refine RankAverage.variance_rankAverage_le W c (fun L ω => FL ω L) hF (fun L hL => ?_) hc1
    (fun L hL => RankAverage.rankWeight_le hφ.bound hφ.supp hwpos (hmemW L hL).1)
    (by positivity) hM0 hcovW
  exact RankAverage.cellWeight_nonneg hφ.nonneg hwpos (uRank_le_succ (hmemW L hL).1)

end GUE

/-- eq:var with explicit rate: the bound of `var_rankAverage_le` is
`≤ C e^{-((log 2)/3 - η - ε) t}` for any `ε > 0` (the power of `t` is absorbed by `e^{εt}`). -/
theorem varBound_le_exp {Φ A₀ η ε : ℝ} {p : ℕ} (hΦ : 0 ≤ Φ) (hA₀ : 0 ≤ A₀) (hη : 0 < η)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 1 ≤ t →
      2 * Φ / (Real.log 2 * ((2 : ℝ) ^ (t - Real.exp (-η * t)) * Real.exp (-η * t))) *
        (A₀ * (3 + t) ^ p * (4 * (2 * Real.exp (2 / 3 * Real.log 2 * t)) + 1)) ≤
      C * Real.exp (-(Real.log 2 / 3 - η - ε) * t) := by
  have hlog := Real.log_pos one_lt_two
  set cε := (p.factorial / ε ^ p * Real.exp (2 * ε)) * Real.exp ε with hcε
  have hcε0 : 0 ≤ cε := by positivity
  refine ⟨4 * Φ / Real.log 2 * (A₀ * cε) * 9, by positivity, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have hw1 : Real.exp (-η * t) ≤ 1 := exp_neg_mul_le_one hη.le ht0
  have hwpos : 0 < Real.exp (-η * t) := Real.exp_pos _
  have hκ : 2 * Φ / (Real.log 2 * ((2 : ℝ) ^ (t - Real.exp (-η * t)) * Real.exp (-η * t))) ≤
      4 * Φ / Real.log 2 * (Real.exp (-Real.log 2 * t) * Real.exp (η * t)) := by
    have h2 := two_rpow_sub_ge (t := t) hw1
    have hE := Real.exp_pos (Real.log 2 * t)
    calc 2 * Φ / (Real.log 2 * ((2 : ℝ) ^ (t - Real.exp (-η * t)) * Real.exp (-η * t)))
        ≤ 2 * Φ / (Real.log 2 * (Real.exp (Real.log 2 * t) / 2 * Real.exp (-η * t))) := by
          gcongr
      _ = 4 * Φ / Real.log 2 * (Real.exp (-Real.log 2 * t) * Real.exp (η * t)) := by
          have e1 : Real.exp (-η * t) = (Real.exp (η * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf
          rw [e1, neg_mul, Real.exp_neg]
          field_simp
          ring
  have hA : (3 + t) ^ p ≤ cε * Real.exp (ε * t) := by
    have := RankAverage.two_add_pow_le_exp hε p (u := t + 1) (by linarith)
    calc (3 + t) ^ p = (2 + (t + 1)) ^ p := by ring_nf
      _ ≤ (p.factorial / ε ^ p * Real.exp (2 * ε)) * Real.exp (ε * (t + 1)) := this
      _ = cε * Real.exp (ε * t) := by rw [hcε, mul_add, mul_one, Real.exp_add]; ring
  set E := Real.exp (2 / 3 * Real.log 2 * t) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hM : 4 * (2 * E) + 1 ≤ 9 * E := by linarith
  have h3 : 0 ≤ (3 + t) ^ p := by positivity
  calc 2 * Φ / (Real.log 2 * ((2 : ℝ) ^ (t - Real.exp (-η * t)) * Real.exp (-η * t))) *
        (A₀ * (3 + t) ^ p * (4 * (2 * E) + 1))
      ≤ (4 * Φ / Real.log 2 * (Real.exp (-Real.log 2 * t) * Real.exp (η * t))) *
          (A₀ * (cε * Real.exp (ε * t)) * (9 * E)) := by
        gcongr
    _ = 4 * Φ / Real.log 2 * (A₀ * cε) * 9 *
          (Real.exp (-Real.log 2 * t) * Real.exp (η * t) * Real.exp (ε * t) * E) := by ring
    _ = _ := by
        rw [hEdef, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

section GUE2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **eq:cl-meansplit from EFBL.** At every centre `t ≥ 2` whose window spread is at most `1/2`,
`|⟨F̄(t)⟩ - m_B(t)| ≤ B (3+t)^P (e^{-(2/3) t log 2} + spread)`: the one-corner bias `L^{-2/3}`
plus the variation of `m_B` across the window. -/
theorem bias_rankAverage_le {φ φ' : ℝ → ℝ} {Φ Φ' : ℝ} (hφ : Profile φ φ' Φ Φ') {η : ℝ}
    (hη : 0 < η) [IsProbabilityMeasure μ] {FL : Ω → ℕ → ℝ} {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ}
    (hG : GUEInputs μ FL m) (hA : AiryInputs m n f) :
    ∃ B : ℝ, ∃ P : ℕ, 0 ≤ B ∧ ∀ t, 2 ≤ t → windowSpread η t ≤ 1 / 2 →
      |μ[fun ω => RankAverage.smoothAvg φ η (RankAverage.rankExtension (FL ω)) t] - m t| ≤
        B * (3 + t) ^ P * (Real.exp (-(2 / 3 * Real.log 2) * t) + windowSpread η t) := by
  obtain ⟨A₁, p₁, hmean⟩ := hG.mean
  obtain ⟨K₂, p₂, hslow⟩ := hA.slow
  refine ⟨2 * |A₁| + |K₂|, p₁ + p₂, by positivity, fun t ht hsp => ?_⟩
  set w := Real.exp (-η * t) with hw
  have hwpos : 0 < w := Real.exp_pos _
  set c : ℕ → ℝ := fun L => RankAverage.rankWeight φ t w L with hc
  set W := (Finset.Ico 1 (rankCut t + 1)).filter (fun L => c L ≠ 0) with hW
  have hmemW : ∀ L ∈ W, 1 ≤ L ∧ c L ≠ 0 := fun L hL => by
    rw [hW, Finset.mem_filter, Finset.mem_Ico] at hL
    exact ⟨hL.1.1, hL.2⟩
  have hX : (fun ω => RankAverage.smoothAvg φ η (RankAverage.rankExtension (FL ω)) t) =
      fun ω => ∑ L ∈ W, c L * FL ω L := by
    funext ω; exact smoothAvg_eq_window_sum hφ hη (FL ω) (by linarith)
  have hc1 : ∑ L ∈ W, c L = 1 := by
    rw [hW, Finset.sum_filter_ne_zero]
    exact RankAverage.sum_rankWeight_eq_one hφ.continuous hφ.supp hφ.one hwpos
      (by linarith [exp_neg_mul_le_one hη.le (by linarith : (0 : ℝ) ≤ t)])
      (by linarith [uRank_rankCut t, exp_neg_mul_le_one hη.le (by linarith : (0 : ℝ) ≤ t)])
  have hc0 : ∀ L ∈ W, 0 ≤ c L := fun L hL =>
    RankAverage.cellWeight_nonneg hφ.nonneg hwpos (uRank_le_succ (hmemW L hL).1)
  set e := Real.exp (-(2 / 3 * Real.log 2) * t) with he
  set sp := windowSpread η t with hsp_def
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hsp0 : 0 ≤ sp := by
    rw [hsp_def, windowSpread]; have := Real.log_pos one_lt_two; positivity
  have h3 : 1 ≤ 3 + t := by linarith
  have hbound : ∀ L ∈ W, |μ[fun ω => FL ω L] - m t| ≤
      (2 * |A₁| + |K₂|) * (3 + t) ^ (p₁ + p₂) * (e + sp) := by
    intro L hL
    obtain ⟨hL1, hcL⟩ := hmemW L hL
    obtain ⟨hlo, hhi⟩ := uRank_mem_of_spread hφ.supp hη (by linarith) hsp hL1 hcL
    have habs := abs_uRank_sub_le_spread hφ.supp hη (by linarith) hL1 hcL
    have hlogL : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast hL1)
    have hpow₁ : (2 + Real.logb 2 L) ^ p₁ ≤ (3 + t) ^ (p₁ + p₂) := by
      calc (2 + Real.logb 2 L) ^ p₁ ≤ (3 + t) ^ p₁ :=
            pow_le_pow_left₀ (by linarith) (by
              have : Real.logb 2 L ≤ t + 1 / 2 := hhi
              linarith) _
        _ ≤ (3 + t) ^ (p₁ + p₂) := pow_le_pow_right₀ h3 (by omega)
    have hm1 : |μ[fun ω => FL ω L] - m (RankAverage.uRank L)| ≤ 2 * |A₁| * (3 + t) ^ (p₁ + p₂) * e := by
      have h := hmean L hL1
      have hr := rpow_neg_two_thirds_le hL1 hlo
      have hr0 : 0 ≤ (L : ℝ) ^ (-(2 : ℝ) / 3) := by positivity
      calc |μ[fun ω => FL ω L] - m (RankAverage.uRank L)|
          ≤ A₁ * (2 + Real.logb 2 L) ^ p₁ * (L : ℝ) ^ (-(2 : ℝ) / 3) := h
        _ ≤ |A₁| * (3 + t) ^ (p₁ + p₂) * (2 * e) := by
            have h0 : 0 ≤ (2 + Real.logb 2 L) ^ p₁ := by positivity
            calc A₁ * (2 + Real.logb 2 L) ^ p₁ * (L : ℝ) ^ (-(2 : ℝ) / 3)
                ≤ |A₁| * (2 + Real.logb 2 L) ^ p₁ * (L : ℝ) ^ (-(2 : ℝ) / 3) := by
                  gcongr; exact le_abs_self _
              _ ≤ |A₁| * (3 + t) ^ (p₁ + p₂) * (2 * e) := by gcongr
        _ = 2 * |A₁| * (3 + t) ^ (p₁ + p₂) * e := by ring
    have hm2 : |m (RankAverage.uRank L) - m t| ≤ |K₂| * (3 + t) ^ (p₁ + p₂) * sp := by
      have hu1 : 1 ≤ RankAverage.uRank L := by linarith
      have hpow₂ : ∀ x, 0 ≤ x → x ≤ t + 1 / 2 → (2 + x) ^ p₂ ≤ (3 + t) ^ (p₁ + p₂) := by
        intro x hx0 hx
        calc (2 + x) ^ p₂ ≤ (3 + t) ^ p₂ := pow_le_pow_left₀ (by linarith) (by linarith) _
          _ ≤ (3 + t) ^ (p₁ + p₂) := pow_le_pow_right₀ h3 (by omega)
      rcases le_total (RankAverage.uRank L) t with h | h
      · have := hslow (RankAverage.uRank L) t hu1 h
        rw [abs_sub_comm]
        calc |m t - m (RankAverage.uRank L)| ≤ K₂ * (2 + t) ^ p₂ * (t - RankAverage.uRank L) := this
          _ ≤ |K₂| * (3 + t) ^ (p₁ + p₂) * sp := by
              have hd : t - RankAverage.uRank L ≤ sp := by
                rw [abs_le] at habs; linarith [habs.1]
              have h0 : 0 ≤ (2 + t) ^ p₂ := by positivity
              have hd0 : 0 ≤ t - RankAverage.uRank L := by linarith
              calc K₂ * (2 + t) ^ p₂ * (t - RankAverage.uRank L)
                  ≤ |K₂| * (2 + t) ^ p₂ * (t - RankAverage.uRank L) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (le_abs_self K₂) h0) hd0
                _ ≤ |K₂| * (3 + t) ^ (p₁ + p₂) * sp :=
                    mul_le_mul (mul_le_mul_of_nonneg_left
                      (hpow₂ t (by linarith) (by linarith)) (abs_nonneg _)) hd hd0
                      (by positivity)
      · have := hslow t (RankAverage.uRank L) (by linarith) h
        calc |m (RankAverage.uRank L) - m t|
            ≤ K₂ * (2 + RankAverage.uRank L) ^ p₂ * (RankAverage.uRank L - t) := this
          _ ≤ |K₂| * (3 + t) ^ (p₁ + p₂) * sp := by
              have hd : RankAverage.uRank L - t ≤ sp := by
                rw [abs_le] at habs; linarith [habs.2]
              have h0 : 0 ≤ (2 + RankAverage.uRank L) ^ p₂ := by
                have : 0 ≤ RankAverage.uRank L := by linarith
                positivity
              have hd0 : 0 ≤ RankAverage.uRank L - t := by linarith
              calc K₂ * (2 + RankAverage.uRank L) ^ p₂ * (RankAverage.uRank L - t)
                  ≤ |K₂| * (2 + RankAverage.uRank L) ^ p₂ * (RankAverage.uRank L - t) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (le_abs_self K₂) h0) hd0
                _ ≤ |K₂| * (3 + t) ^ (p₁ + p₂) * sp :=
                    mul_le_mul (mul_le_mul_of_nonneg_left
                      (hpow₂ _ (by linarith) hhi) (abs_nonneg _)) hd hd0 (by positivity)
    have hP0 : 0 ≤ (3 + t) ^ (p₁ + p₂) := by positivity
    calc |μ[fun ω => FL ω L] - m t|
        ≤ |μ[fun ω => FL ω L] - m (RankAverage.uRank L)| + |m (RankAverage.uRank L) - m t| :=
          abs_sub_le _ _ _
      _ ≤ 2 * |A₁| * (3 + t) ^ (p₁ + p₂) * e + |K₂| * (3 + t) ^ (p₁ + p₂) * sp := add_le_add hm1 hm2
      _ ≤ (2 * |A₁| + |K₂|) * (3 + t) ^ (p₁ + p₂) * (e + sp) := by
          have : 0 ≤ |A₁| * (3 + t) ^ (p₁ + p₂) := by positivity
          have : 0 ≤ |K₂| * (3 + t) ^ (p₁ + p₂) := by positivity
          nlinarith
  rw [hX, RankAverage.integral_weighted_sum W c (fun L ω => FL ω L)
    (fun L _ => (hG.memLp L).integrable one_le_two)]
  have hsplit : ∑ L ∈ W, c L * μ[fun ω => FL ω L] - m t =
      ∑ L ∈ W, c L * (μ[fun ω => FL ω L] - m t) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, one_mul]
  rw [hsplit]
  calc |∑ L ∈ W, c L * (μ[fun ω => FL ω L] - m t)|
      ≤ ∑ L ∈ W, |c L * (μ[fun ω => FL ω L] - m t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ L ∈ W, c L * ((2 * |A₁| + |K₂|) * (3 + t) ^ (p₁ + p₂) * (e + sp)) := by
        refine Finset.sum_le_sum fun L hL => ?_
        rw [abs_mul, abs_of_nonneg (hc0 L hL)]
        exact mul_le_mul_of_nonneg_left (hbound L hL) (hc0 L hL)
    _ = (2 * |A₁| + |K₂|) * (3 + t) ^ (p₁ + p₂) * (e + sp) := by
        rw [← Finset.sum_mul, hc1, one_mul]

end GUE2

/-- `K e^{-a t} → 0`: eventually `≤ δ`. -/
theorem eventually_mul_exp_neg_le {K a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ T, ∀ t, T ≤ t → K * Real.exp (-a * t) ≤ δ := by
  have h : Tendsto (fun t => K * Real.exp (-a * t)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).const_mul K
    rw [mul_zero] at this
    exact this.congr fun t => by simp [neg_mul]
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.eventually (Iic_mem_nhds hδ))
  exact ⟨T, hT⟩

/-- The bias bound of `bias_rankAverage_le` is eventually below `e^{-ct}/2` for any `c < η`
(using `η ≤ (2/3) log 2`). -/
theorem eventually_bias_small {B : ℝ} {P : ℕ} (hB : 0 ≤ B) {η c : ℝ} (hη : 0 < η)
    (hη2 : η ≤ 2 / 3 * Real.log 2) (hc : c < η) :
    ∃ T, ∀ t, T ≤ t →
      B * (3 + t) ^ P * (Real.exp (-(2 / 3 * Real.log 2) * t) + windowSpread η t) ≤
        Real.exp (-c * t) / 2 := by
  have hlog := Real.log_pos one_lt_two
  set ε := (η - c) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set cε := (P.factorial / ε ^ P * Real.exp (2 * ε)) * Real.exp ε with hcε
  have hcε0 : 0 ≤ cε := by positivity
  set K := 2 * (B * cε * (2 + 4 / Real.log 2)) with hK
  obtain ⟨T, hT⟩ := eventually_mul_exp_neg_le (K := K) (a := ε) hε0 one_pos
  refine ⟨max T 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_of_max_le_right ht
  have hTt : T ≤ t := le_of_max_le_left ht
  have hpow : (3 + t) ^ P ≤ cε * Real.exp (ε * t) := by
    have := RankAverage.two_add_pow_le_exp hε0 P (u := t + 1) (by linarith)
    calc (3 + t) ^ P = (2 + (t + 1)) ^ P := by ring_nf
      _ ≤ (P.factorial / ε ^ P * Real.exp (2 * ε)) * Real.exp (ε * (t + 1)) := this
      _ = cε * Real.exp (ε * t) := by rw [hcε, mul_add, mul_one, Real.exp_add]; ring
  have he : Real.exp (-(2 / 3 * Real.log 2) * t) ≤ Real.exp (-η * t) :=
    Real.exp_le_exp.2 (by nlinarith)
  have he2 : Real.exp (-Real.log 2 * t) ≤ Real.exp (-η * t) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hsum : Real.exp (-(2 / 3 * Real.log 2) * t) + windowSpread η t ≤
      (2 + 4 / Real.log 2) * Real.exp (-η * t) := by
    unfold windowSpread
    have : 4 / Real.log 2 * Real.exp (-Real.log 2 * t) ≤ 4 / Real.log 2 * Real.exp (-η * t) :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    linarith
  have hfinal := hT t hTt
  have hexp : Real.exp (ε * t) * Real.exp (-η * t) = Real.exp (-ε * t) * Real.exp (-c * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hε]; ring
  calc B * (3 + t) ^ P * (Real.exp (-(2 / 3 * Real.log 2) * t) + windowSpread η t)
      ≤ B * (cε * Real.exp (ε * t)) * ((2 + 4 / Real.log 2) * Real.exp (-η * t)) := by
        gcongr
        · have : 0 ≤ Real.exp (-(2 / 3 * Real.log 2) * t) := (Real.exp_pos _).le
          have : 0 ≤ windowSpread η t := by unfold windowSpread; positivity
          linarith
    _ = (K * Real.exp (-ε * t)) * Real.exp (-c * t) / 2 := by
        rw [hK]
        have : Real.exp (ε * t) * Real.exp (-η * t) = Real.exp (-ε * t) * Real.exp (-c * t) := hexp
        calc B * (cε * Real.exp (ε * t)) * ((2 + 4 / Real.log 2) * Real.exp (-η * t))
            = B * cε * (2 + 4 / Real.log 2) * (Real.exp (ε * t) * Real.exp (-η * t)) := by ring
          _ = _ := by rw [this]; ring
    _ ≤ 1 * Real.exp (-c * t) / 2 := by gcongr
    _ = Real.exp (-c * t) / 2 := by ring

/-- The growth bound eq:ZdZbound for the corners gives the polynomial growth of the staircase on
all of `ℝ` (the value at `v < 0` is the constant `F_0`). -/
theorem rankExtension_growth {FL : ℕ → ℝ} {K : ℝ} {p : ℕ}
    (h : ∀ L : ℕ, 1 ≤ L → |FL L| ≤ K * (1 + Real.logb 2 L) ^ p) :
    ∀ v, |RankAverage.rankExtension FL v| ≤ (|K| + |FL 0|) * (1 + |v|) ^ p := by
  intro v
  unfold RankAverage.rankExtension
  have h1 : 1 ≤ (1 + |v|) ^ p := one_le_pow₀ (by linarith [abs_nonneg v])
  rcases lt_or_ge v 0 with hv | hv
  · have h2 : (2 : ℝ) ^ v < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hv
    have h0 : ⌊(2 : ℝ) ^ v⌋₊ = 0 := Nat.floor_eq_zero.2 h2
    rw [h0]
    calc |FL 0| ≤ (|K| + |FL 0|) * 1 := by linarith [abs_nonneg K]
      _ ≤ (|K| + |FL 0|) * (1 + |v|) ^ p := by gcongr
  · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ v := Real.one_le_rpow one_le_two hv
    set L := ⌊(2 : ℝ) ^ v⌋₊ with hLdef
    have hL1 : 1 ≤ L := Nat.le_floor (by exact_mod_cast h2)
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
    have hlog0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast hL1)
    have hlogv : Real.logb 2 L ≤ v := by
      rw [Real.logb_le_iff_le_rpow one_lt_two hL0]
      exact Nat.floor_le (by positivity)
    have hp : (1 + Real.logb 2 L) ^ p ≤ (1 + |v|) ^ p :=
      pow_le_pow_left₀ (by linarith) (by rw [abs_of_nonneg hv]; linarith) _
    calc |FL L| ≤ K * (1 + Real.logb 2 L) ^ p := h L hL1
      _ ≤ |K| * (1 + |v|) ^ p := by
          have : 0 ≤ (1 + Real.logb 2 L) ^ p := by positivity
          calc K * (1 + Real.logb 2 L) ^ p ≤ |K| * (1 + Real.logb 2 L) ^ p :=
                mul_le_mul_of_nonneg_right (le_abs_self K) this
            _ ≤ |K| * (1 + |v|) ^ p := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _ ≤ (|K| + |FL 0|) * (1 + |v|) ^ p := by
          have : 0 ≤ (1 + |v|) ^ p := by positivity
          nlinarith [abs_nonneg (FL 0)]

/-! ## Main result 1: one frozen GUE array (§3, eq:selfavg + eq:f_B,k) -/

/-- **Main theorem of §3** (eq:selfavg, eq:MFB(s), eq:f_B,k). Let `F_{B,L}(ω)` be the products of
thermal traces of the nested corners of a Gaussian array `ω` (eq:FBL), `F_B` its rank staircase
(eq:FB), and `m_B` the Airy moment with expansion `∑_{k ≥ -n} f_{B,k} u^{-k}`. Assume the
literature inputs `GUEInputs` (eq:cov, EFBL, eq:ZdZbound) and `AiryInputs`, a `C¹` window profile
and a window `w_η = e^{-ηu}` with `0 < η < (log 2)/6` (eq:window takes `η = 1/10`).

Then for almost every array `ω` and every order `N`, the Mellin transform
`M_{F_B}(s) = ∫_1^∞ u^{s-1} F_B(u) du = ∑_{L ≥ 2} F_{B,L} (u_{L+1}^s - u_L^s)/s` of the
unaveraged staircase equals `-∑_{-n ≤ k ≤ N} f_{B,k}/(s - k)` plus a function holomorphic on
`Re s < N + 1`, on the half plane where it converges; in particular
`f_{B,k} = -Res_{s=k} M_{F_B}(s)` for every `k ≥ -n`. -/
theorem typical_array_mellin_poles {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {FL : Ω → ℕ → ℝ} {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ}
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) (hG : GUEInputs μ FL m) (hA : AiryInputs m n f) :
    ∃ P : ℕ, ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -n →
        mellinOne (staircase fun L => (FL ω L : ℂ)) s =
          -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
        Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  have hlog := Real.log_pos one_lt_two
  obtain ⟨P, hgrowth⟩ := hG.growth
  refine ⟨P, ?_⟩
  -- exponents
  set δ := (Real.log 2 / 3 - 2 * η) / 10 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set c := min δ (η / 2) with hc
  have hc0 : 0 < c := lt_min hδ0 (by linarith)
  have hcδ : c ≤ δ := min_le_left _ _
  have hcη : c < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set c' := c / 2 with hc'
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound 0)
  -- variance
  obtain ⟨A₀, p, hA₀, hvar0⟩ := var_rankAverage_le hφ hη hG (μ := μ)
  obtain ⟨Cv, hCv, hrate⟩ := varBound_le_exp (p := p) hΦ hA₀ hη hδ0
  -- bias
  obtain ⟨B, Pb, hB, hbias0⟩ := bias_rankAverage_le hφ hη hG hA (μ := μ)
  obtain ⟨Tb, hTb⟩ := eventually_bias_small (P := Pb) hB hη (by linarith) hcη
  -- spread
  obtain ⟨Ts, hTs⟩ := eventually_atTop.1
    ((tendsto_windowSpread hη).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set T₀ := max (max 2 Tb) Ts with hT₀
  have hT₀2 : 2 ≤ T₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT₀b : Tb ≤ T₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT₀s : Ts ≤ T₀ := le_max_right _ _
  -- growth of m
  have hmLip : ∃ K, ∀ t u, T₀ ≤ t → t ≤ u → u ≤ t + 1 →
      |m u - m t| ≤ K * Real.exp ((η + δ) * u) * (u - t) := by
    obtain ⟨K₂, p₂, hslow⟩ := hA.slow
    refine ⟨|K₂| * (p₂.factorial / δ ^ p₂ * Real.exp (2 * δ)), fun t u ht htu _ => ?_⟩
    have hu0 : 0 ≤ u := by linarith
    have hpow := RankAverage.two_add_pow_le_exp hδ0 p₂ hu0
    have hexp : Real.exp (δ * u) ≤ Real.exp ((η + δ) * u) := Real.exp_le_exp.2 (by nlinarith)
    have hd : 0 ≤ u - t := by linarith
    calc |m u - m t| ≤ K₂ * (2 + u) ^ p₂ * (u - t) := hslow t u (by linarith) htu
      _ ≤ |K₂| * ((p₂.factorial / δ ^ p₂ * Real.exp (2 * δ)) * Real.exp ((η + δ) * u)) *
            (u - t) := by
          refine mul_le_mul_of_nonneg_right ?_ hd
          refine (mul_le_mul_of_nonneg_right (le_abs_self K₂) (by positivity)).trans ?_
          refine mul_le_mul_of_nonneg_left (hpow.trans ?_) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  -- growth of the staircase, almost surely
  have hgrowth' : ∀ᵐ ω ∂μ, ∃ K, ∀ v, |RankAverage.rankExtension (FL ω) v| ≤ K * (1 + |v|) ^ P := by
    filter_upwards [hgrowth] with ω hω
    obtain ⟨K, hK⟩ := hω
    exact ⟨_, rankExtension_growth hK⟩
  -- every large `u` at once
  have hae := RankAverage.ae_eventually_selfavg_rankExtension FL m (P := P) (T₀ := T₀)
    (C := Cv) (α₀ := Real.log 2 / 3 - η - δ) (c := c) (c' := c') (β := η + δ)
    (γ := η + 2 * δ + c') hφ.deriv hφ.bound hφ.deriv_bound hφ.supp hη.le (by linarith)
    (by linarith) hCv hc0.le (by rw [hc']; linarith) (by rw [hc']; linarith)
    (by rw [hc']; linarith) (by linarith)
    (fun t ht => (hvar0 t (by linarith) (hTs t (hT₀s.trans ht))).1)
    (fun t ht => ((hvar0 t (by linarith) (hTs t (hT₀s.trans ht))).2).trans (hrate t (by linarith)))
    (fun t ht => (hbias0 t (by linarith) (hTs t (hT₀s.trans ht))).trans (hTb t (hT₀b.trans ht)))
    hgrowth' hmLip
  filter_upwards [hae, hgrowth'] with ω hω hgω
  obtain ⟨K, hK⟩ := hgω
  have hW := hφ.windowHyp hη (RankAverage.measurable_rankExtension (FL ω)) hK
  have hclose : ∀ N : ℕ, ∃ C U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η (RankAverage.rankExtension (FL ω)) u - m u| ≤
        C * u ^ (-(N : ℝ)) := by
    intro N
    obtain ⟨U, hU⟩ := hω
    refine ⟨2 * N.factorial / c' ^ N, max U 1, fun u hu => ?_⟩
    have hu0 : 0 < u := lt_of_lt_of_le one_pos (le_of_max_le_right hu)
    exact (hU u (le_of_max_le_left hu)).trans
      (two_mul_exp_neg_le_rpow (by rw [hc']; linarith) N hu0)
  intro N
  obtain ⟨G, hGd, hGM⟩ := mellin_poles_of_windowAvg_close hW hA.expansion hclose N
  refine ⟨G, hGd, fun s hsP hsn => hGM s hsP hsn, fun k hk => ?_⟩
  refine tendsto_residue hk ?_
  refine (hGd.differentiableAt ?_).continuousAt
  refine (isOpen_lt Complex.continuous_re continuous_const).mem_nhds ?_
  have := (Finset.mem_Icc.1 hk).2
  simp only [mem_ofPred_eq, Complex.intCast_re]
  have : (k : ℝ) ≤ N := by exact_mod_cast this
  linarith

/-! ## The paper's `F_{B,L}` for one GUE array, and eq:ZdZbound -/

/-- **eq:FBL for one GUE array.** For eigenvalue maps `ev L ω : Fin L → ℝ` of the nested corners
of the array `ω` and real inverse temperatures `β_a`, `F_{B,L}(ω) = ∏_{a∈B} Z_L(β_a)` with the
thermal trace eq:ZL, `Z_L(β) = ∑_j e^{-β (2/u_L)^{2/3} ξ_j}` (`EdgeBounds.cZ`). -/
def gueThermalProduct {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) {n : ℕ} (β : Fin n → ℝ)
    (ω : Ω) (L : ℕ) : ℝ :=
  ∏ a, (EdgeBounds.cZ L (β a : ℂ) (ev L ω)).re

/-- **`GUEInputs.growth` discharged** (eq:ZdZbound): if every corner has the GUE eigenvalue law
(`P.map (ev L) = gueEigLaw L`, the Weyl eigenvalue density), the products of thermal traces of a
typical array grow at most like a power of `u_L` — from `EdgeBounds.growth_of_dominated_uncond`
(Ledoux–Rider tail, disk bound and the determinantal exponential bound, all proved there). -/
theorem gueThermalProduct_growth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ p : ℕ, ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L →
      |gueThermalProduct ev β ω L| ≤ K * (1 + Real.logb 2 L) ^ p := by
  obtain ⟨b₀, b₁, hb₀, hb, hβb⟩ : ∃ b₀ b₁ : ℝ, 0 < b₀ ∧ b₀ ≤ b₁ ∧ ∀ a, b₀ ≤ β a ∧ β a ≤ b₁ := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, 1, one_pos, le_rfl, fun a => isEmptyElim a⟩
    · obtain ⟨a₀, ha₀⟩ := Finite.exists_min β
      obtain ⟨a₁, ha₁⟩ := Finite.exists_max β
      exact ⟨β a₀, β a₁, hβ a₀, ha₀ a₁, fun a => ⟨ha₀ a, ha₁ a⟩⟩
  refine EdgeBounds.growth_of_dominated_uncond ev hev hlaw hb₀ hb (fun a _ => (β a : ℂ))
    (fun a _ => by simpa using hβb a) _ (fun ω L => ?_)
  unfold gueThermalProduct
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ =>
    (Complex.abs_re_le_norm _).trans (le_add_of_nonneg_right (norm_nonneg _))

/-- `GUEInputs` for the paper's `F_{B,L}`, with the growth field discharged: only the second
moments, eq:cov and EFBL remain as inputs. -/
theorem gueInputs_of_cov_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {m : ℝ → ℝ}
    (hmem : ∀ L, MemLp (fun ω => gueThermalProduct ev β ω L) 2 P)
    (hcov : ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev β ω L, fun ω => gueThermalProduct ev β ω L'; P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L'))
    (hmean : ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => gueThermalProduct ev β ω L] - m (Real.logb 2 L)| ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3)) :
    GUEInputs P (gueThermalProduct ev β) m where
  memLp := hmem
  cov := hcov
  mean := hmean
  growth := gueThermalProduct_growth ev hev hlaw β hβ

/-! ### Second moments of the GUE thermal products (eq:momentbound): `memLp` and `cov` -/

/-- At real `β` the thermal trace is the real edge trace. -/
theorem re_cZ_ofReal (L : ℕ) (b : ℝ) (x : Fin L → ℝ) :
    (EdgeBounds.cZ L (b : ℂ) x).re = EdgeBounds.edgeTrace L (EdgeBounds.paperTau b L) x := by
  unfold EdgeBounds.cZ EdgeBounds.edgeTrace
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EdgeBounds.edgeWeight_paperTau, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Complex.ofReal_re]

theorem gueThermalProduct_eq {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) {n : ℕ}
    (β : Fin n → ℝ) (ω : Ω) (L : ℕ) :
    gueThermalProduct ev β ω L =
      ∏ a, EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) (ev L ω) := by
  unfold gueThermalProduct
  exact Finset.prod_congr rfl fun a _ => re_cZ_ofReal L (β a) (ev L ω)

/-- Every moment of an edge trace is finite against the GUE eigenvalue density. -/
theorem integrable_density_edgeTrace_pow (N : ℕ) (σ : ℝ) (q : ℕ) :
    Integrable (fun x => EdgeBounds.gueEigDensity N x * EdgeBounds.edgeTrace N σ x ^ q)
      (Measure.pi fun _ => volume) := by
  have hfac : (0 : ℝ) < (Nat.factorial q : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have h := EdgeBounds.integrable_detDensity_mul_of_le (EdgeBounds.gueψ N)
    (EdgeBounds.gueψ_measurable N) (EdgeBounds.gueψ_integrable N)
    (EdgeBounds.momentWeight N σ 1 q)
    (fun a b => EdgeBounds.integrable_mul_momentWeight N σ 1 q a b)
    (fun x => EdgeBounds.edgeTrace N σ x ^ q / (Nat.factorial q : ℝ))
    (((EdgeBounds.measurable_edgeTrace N σ).pow_const q).div_const _)
    (fun x => div_nonneg (pow_nonneg (EdgeBounds.edgeTrace_nonneg _ _ _) _) hfac.le)
    (fun x => by
      have := EdgeBounds.pow_edgeTrace_le_prod N σ zero_le_one q x
      rw [one_pow, one_mul] at this
      rw [div_le_iff₀ hfac]
      linarith)
  refine (h.const_mul (Nat.factorial q : ℝ)).congr (ae_of_all _ fun x => ?_)
  simp only [EdgeBounds.gueEigDensity]
  field_simp

theorem measurable_ofReal_gueEigDensity (N : ℕ) :
    Measurable fun x => ENNReal.ofReal (EdgeBounds.gueEigDensity N x) :=
  (EdgeBounds.measurable_detDensity (EdgeBounds.gueψ N) (EdgeBounds.gueψ_measurable N)).ennreal_ofReal

theorem integrable_gueEigLaw_iff (N : ℕ) {g : (Fin N → ℝ) → ℝ} :
    Integrable g (EdgeBounds.gueEigLaw N) ↔
      Integrable (fun x => EdgeBounds.gueEigDensity N x * g x) (Measure.pi fun _ => volume) := by
  unfold EdgeBounds.gueEigLaw
  rw [integrable_withDensity_iff_integrable_smul' (measurable_ofReal_gueEigDensity N)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have e : (fun x => (ENNReal.ofReal (EdgeBounds.gueEigDensity N x)).toReal • g x) =
      fun x => EdgeBounds.gueEigDensity N x * g x := funext fun x => by
    rw [ENNReal.toReal_ofReal (EdgeBounds.gueEigDensity_nonneg N x), smul_eq_mul]
  rw [e]

theorem integral_gueEigLaw (N : ℕ) (g : (Fin N → ℝ) → ℝ) :
    ∫ x, g x ∂EdgeBounds.gueEigLaw N =
      ∫ x, EdgeBounds.gueEigDensity N x * g x ∂(Measure.pi fun _ => volume) := by
  unfold EdgeBounds.gueEigLaw
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_gueEigDensity N)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext x
  rw [ENNReal.toReal_ofReal (EdgeBounds.gueEigDensity_nonneg N x), smul_eq_mul]

/-- `(∏_a y_a)² ≤ 1 + n^n ∑_a y_a^{2n}` for `y ≥ 0`. -/
theorem prod_sq_le_sum_pow {n : ℕ} (y : Fin n → ℝ) (hy : ∀ a, 0 ≤ y a) :
    (∏ a, y a) ^ 2 ≤ 1 + (n : ℝ) ^ n * ∑ a, y a ^ (2 * n) := by
  have hz : ∀ a, 0 ≤ y a ^ 2 := fun a => sq_nonneg _
  have hsum0 : 0 ≤ ∑ a, y a ^ 2 := Finset.sum_nonneg fun a _ => hz a
  have h1 : (∏ a, y a) ^ 2 ≤ (∑ a, y a ^ 2) ^ n := by
    rw [← Finset.prod_pow]
    calc ∏ a, y a ^ 2 ≤ ∏ _a : Fin n, ∑ b, y b ^ 2 :=
          Finset.prod_le_prod₀ (fun a _ => hz a) fun a _ =>
            Finset.single_le_sum (f := fun b => y b ^ 2) (fun b _ => hz b) (Finset.mem_univ a)
      _ = (∑ a, y a ^ 2) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hS0 : 0 ≤ ∑ a, y a ^ (2 * n) := Finset.sum_nonneg fun a _ => pow_nonneg (hy a) _
  rcases n with _ | m
  · simp
  · have h2 := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun a => y a ^ 2)
      (fun a _ => hz a) m
    rw [Finset.card_univ, Fintype.card_fin, div_le_iff₀ (by positivity)] at h2
    have h3 : ∑ a, (y a ^ 2) ^ (m + 1) = ∑ a, y a ^ (2 * (m + 1)) :=
      Finset.sum_congr rfl fun a _ => by rw [← pow_mul]
    rw [h3] at h2
    have h4 : ((m + 1 : ℕ) : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_cast; omega) (Nat.le_succ m)
    have h5 : (∑ a, y a ^ (2 * (m + 1))) * ((m + 1 : ℕ) : ℝ) ^ m ≤
        ((m + 1 : ℕ) : ℝ) ^ (m + 1) * ∑ a, y a ^ (2 * (m + 1)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right h4 hS0
    push_cast at h2 h5 ⊢
    nlinarith

section GUEMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem integrable_comp_ev (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) (L : ℕ) (σ : ℝ) (q : ℕ) :
    Integrable (fun ω => EdgeBounds.edgeTrace L σ (ev L ω) ^ q) P := by
  have hg : Measurable fun x : Fin L → ℝ => EdgeBounds.edgeTrace L σ x ^ q :=
    (EdgeBounds.measurable_edgeTrace L σ).pow_const q
  have := (integrable_gueEigLaw_iff L).2 (integrable_density_edgeTrace_pow L σ q)
  rw [← hlaw L, integrable_map_measure hg.aestronglyMeasurable (hev L).aemeasurable] at this
  exact this

theorem integral_comp_ev (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) (L : ℕ) (σ : ℝ) (q : ℕ) :
    ∫ ω, EdgeBounds.edgeTrace L σ (ev L ω) ^ q ∂P =
      ∫ x, EdgeBounds.gueEigDensity L x * EdgeBounds.edgeTrace L σ x ^ q
        ∂(Measure.pi fun _ => volume) := by
  have hg : Measurable fun x : Fin L → ℝ => EdgeBounds.edgeTrace L σ x ^ q :=
    (EdgeBounds.measurable_edgeTrace L σ).pow_const q
  rw [← integral_gueEigLaw, ← hlaw L, integral_map (hev L).aemeasurable hg.aestronglyMeasurable]

/-- **`GUEInputs.memLp` discharged**: the products of thermal traces have finite second moments
(every moment of `Z_L` is finite against the GUE eigenvalue law). -/
theorem memLp_gueThermalProduct [IsFiniteMeasure P] (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) {n : ℕ}
    (β : Fin n → ℝ) (L : ℕ) : MemLp (fun ω => gueThermalProduct ev β ω L) 2 P := by
  have hrepr := gueThermalProduct_eq ev β
  have hm : Measurable fun ω => gueThermalProduct ev β ω L := by
    simp_rw [hrepr]
    exact Finset.measurable_prod _ fun a _ =>
      (EdgeBounds.measurable_edgeTrace L _).comp (hev L)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hbd : Integrable (fun ω => 1 + (n : ℝ) ^ n * ∑ a,
      EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) (ev L ω) ^ (2 * n)) P :=
    (integrable_const 1).add ((integrable_finsetSum _ fun a _ =>
      integrable_comp_ev ev hev hlaw L _ _).const_mul _)
  refine hbd.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hrepr]
  exact prod_sq_le_sum_pow _ fun a => EdgeBounds.edgeTrace_nonneg _ _ _

/-- The second moment is the density integral bound: `E F_L² ≤ 1 + n^n ∑_a ⟨Z_L(β_a)^{2n}⟩`. -/
theorem integral_sq_gueThermalProduct_le [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) :
    P[(fun ω => gueThermalProduct ev β ω L) ^ 2] ≤ 1 + (n : ℝ) ^ n * ∑ a,
      ∫ x, EdgeBounds.gueEigDensity L x *
        EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) x ^ (2 * n)
          ∂(Measure.pi fun _ => volume) := by
  have hrepr := gueThermalProduct_eq ev β
  have hbd : Integrable (fun ω => 1 + (n : ℝ) ^ n * ∑ a,
      EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) (ev L ω) ^ (2 * n)) P :=
    (integrable_const 1).add ((integrable_finsetSum _ fun a _ =>
      integrable_comp_ev ev hev hlaw L _ _).const_mul _)
  have hsq := (memLp_two_iff_integrable_sq
    (memLp_gueThermalProduct ev hev hlaw β L).aestronglyMeasurable).1
    (memLp_gueThermalProduct ev hev hlaw β L)
  calc P[(fun ω => gueThermalProduct ev β ω L) ^ 2]
      ≤ ∫ ω, (1 + (n : ℝ) ^ n * ∑ a,
          EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) (ev L ω) ^ (2 * n)) ∂P := by
        refine integral_mono hsq hbd fun ω => ?_
        simp only [Pi.pow_apply]
        rw [hrepr]
        exact prod_sq_le_sum_pow _ fun a => EdgeBounds.edgeTrace_nonneg _ _ _
    _ = _ := by
        rw [integral_add (integrable_const 1) ((integrable_finsetSum _ fun a _ =>
          integrable_comp_ev ev hev hlaw L _ _).const_mul _), integral_const_mul,
          integral_finsetSum _ fun a _ => integrable_comp_ev ev hev hlaw L _ _,
          show ∫ _ : Ω, (1 : ℝ) ∂P = 1 by simp]
        congr 2
        exact Finset.sum_congr rfl fun a _ => integral_comp_ev ev hev hlaw L _ _

end GUEMoments

section GUEMoments2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- At large rank the paper's scaled temperature lies in `(0, 1]`, with `σ^{-3/2} = β^{-3/2} u_L/2`. -/
theorem paperTau_small {b : ℝ} (hb : 0 < b) {L : ℕ} (hL : 2 ≤ L)
    (hbig : 2 * b ^ ((3 : ℝ) / 2) ≤ Real.logb 2 L) :
    0 < EdgeBounds.paperTau b L ∧ EdgeBounds.paperTau b L ≤ 1 ∧
      EdgeBounds.paperTau b L ^ (-(3 / 2 : ℝ)) = b ^ (-(3 / 2 : ℝ)) * (Real.logb 2 L / 2) := by
  have hu := EdgeBounds.one_le_logb_two hL
  obtain ⟨hpos, -, -, -, -, hσp⟩ := EdgeBounds.paperTau_facts hb (le_refl 0) hu
  refine ⟨hpos, ?_, hσp⟩
  by_contra hgt
  push Not at hgt
  have h1 : EdgeBounds.paperTau b L ^ (-(3 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hgt (by norm_num)
  unfold EdgeBounds.paperTau at h1
  rw [hσp] at h1
  have hb32 : b ^ (-(3 / 2 : ℝ)) * b ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hb]; norm_num
  have hbn : 0 < b ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hb _
  nlinarith

/-- **eq:momentbound for the products**: `E F_{B,L}² ≤ A (2 + u_L)^{2n}` for all `L ≥ 1`. -/
theorem moment_gueThermalProduct [IsProbabilityMeasure P] (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ A₁ : ℝ, ∃ p₁ : ℕ, ∀ L : ℕ, 1 ≤ L →
      P[(fun ω => gueThermalProduct ev β ω L) ^ 2] ≤ A₁ * (2 + Real.logb 2 L) ^ p₁ := by
  set q := 2 * n with hq
  set Cq : ℝ := (Nat.factorial q : ℝ) * Real.exp (Real.exp 1) *
    Real.exp (q * ((q : ℝ) ^ 3 / 4 + 3 * q / 4)) with hCq
  have hCq0 : 0 ≤ Cq := by positivity
  set ℓ₀ : ℝ := 1 + ∑ a, 2 * β a ^ ((3 : ℝ) / 2) with hℓ₀
  have hℓa : ∀ a, 2 * β a ^ ((3 : ℝ) / 2) ≤ ℓ₀ := fun a => by
    have := Finset.single_le_sum (f := fun a => 2 * β a ^ ((3 : ℝ) / 2))
      (fun a _ => by have := hβ a; positivity) (Finset.mem_univ a)
    linarith
  set L₀ : ℕ := max 2 ⌈(2 : ℝ) ^ ℓ₀⌉₊ with hL₀
  set M : ℝ := ∑ L ∈ Finset.range L₀, P[(fun ω => gueThermalProduct ev β ω L) ^ 2] with hM
  have hsq0 : ∀ L, 0 ≤ P[(fun ω => gueThermalProduct ev β ω L) ^ 2] := fun L =>
    integral_nonneg fun ω => by simp only [Pi.pow_apply]; exact sq_nonneg _
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun L _ => hsq0 L
  set A : ℝ := 1 + (n : ℝ) ^ n * ∑ a, Cq * (β a ^ (-(3 / 2 : ℝ))) ^ q with hA
  refine ⟨A + M, q, fun L hL => ?_⟩
  have hu0 : 0 ≤ Real.logb 2 L := EdgeBounds.logb_two_nonneg L
  have hpow1 : 1 ≤ (2 + Real.logb 2 L) ^ q := one_le_pow₀ (by linarith)
  have hA0 : 0 ≤ A := by
    have : 0 ≤ ∑ a, Cq * (β a ^ (-(3 / 2 : ℝ))) ^ q := Finset.sum_nonneg fun a _ => by
      have := hβ a; positivity
    positivity
  by_cases hLsmall : L < L₀
  · have h1 : P[(fun ω => gueThermalProduct ev β ω L) ^ 2] ≤ M :=
      Finset.single_le_sum (f := fun L => P[(fun ω => gueThermalProduct ev β ω L) ^ 2])
        (fun L _ => hsq0 L) (Finset.mem_range.2 hLsmall)
    nlinarith
  · push Not at hLsmall
    have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hLsmall
    have hlogbig : ℓ₀ ≤ Real.logb 2 L := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
      calc (2 : ℝ) ^ ℓ₀ ≤ ⌈(2 : ℝ) ^ ℓ₀⌉₊ := Nat.le_ceil _
        _ ≤ L := by exact_mod_cast le_trans (le_max_right _ _) hLsmall
    have hmom : ∀ a, ∫ x, EdgeBounds.gueEigDensity L x *
        EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) x ^ q
          ∂(Measure.pi fun _ => volume) ≤ Cq * (β a ^ (-(3 / 2 : ℝ))) ^ q *
            (2 + Real.logb 2 L) ^ q := by
      intro a
      obtain ⟨hσ0, hσ1, hσp⟩ := paperTau_small (hβ a) hL2 ((hℓa a).trans hlogbig)
      refine (EdgeBounds.integral_gueEigDensity_mul_edgeTrace_pow_le L hσ0 hσ1 q).trans ?_
      rw [hσp, mul_pow]
      have hb0 : 0 ≤ β a ^ (-(3 / 2 : ℝ)) := (Real.rpow_pos_of_pos (hβ a) _).le
      have hle : (Real.logb 2 L / 2) ^ q ≤ (2 + Real.logb 2 L) ^ q :=
        pow_le_pow_left₀ (by positivity) (by linarith) q
      calc Cq * ((β a ^ (-(3 / 2 : ℝ))) ^ q * (Real.logb 2 L / 2) ^ q)
          ≤ Cq * ((β a ^ (-(3 / 2 : ℝ))) ^ q * (2 + Real.logb 2 L) ^ q) := by gcongr
        _ = Cq * (β a ^ (-(3 / 2 : ℝ))) ^ q * (2 + Real.logb 2 L) ^ q := by ring
    refine (integral_sq_gueThermalProduct_le ev hev hlaw β L).trans ?_
    have hsum : ∑ a, ∫ x, EdgeBounds.gueEigDensity L x *
        EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) x ^ (2 * n)
          ∂(Measure.pi fun _ => volume) ≤
        (∑ a, Cq * (β a ^ (-(3 / 2 : ℝ))) ^ q) * (2 + Real.logb 2 L) ^ q := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => hmom a
    have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ n := by positivity
    calc 1 + (n : ℝ) ^ n * ∑ a, ∫ x, EdgeBounds.gueEigDensity L x *
          EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) x ^ (2 * n)
            ∂(Measure.pi fun _ => volume)
        ≤ 1 + (n : ℝ) ^ n * ((∑ a, Cq * (β a ^ (-(3 / 2 : ℝ))) ^ q) *
            (2 + Real.logb 2 L) ^ q) := by gcongr
      _ ≤ A * (2 + Real.logb 2 L) ^ q := by
          rw [hA]; nlinarith
      _ ≤ (A + M) * (2 + Real.logb 2 L) ^ q := by nlinarith

/-- **`GUEInputs.cov` from eq:momentbound and the large-separation bound**
(`Minors.cov_envelope_of_moment_and_far`): only the connected large-`k` bound
`|Cov(F_L, F_{L'})| ≲ u^p L^{4/3}/k²` (`k ≥ L^{2/3}`) remains a hypothesis. -/
theorem cov_gueThermalProduct [IsProbabilityMeasure P] (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    (hfar : ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => gueThermalProduct ev β ω L, fun ω => gueThermalProduct ev β ω L'; P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2)) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev β ω L, fun ω => gueThermalProduct ev β ω L'; P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') :=
  Minors.cov_envelope_of_moment_and_far (fun ω L => gueThermalProduct ev β ω L)
    (memLp_gueThermalProduct ev hev hlaw β) (moment_gueThermalProduct ev hev hlaw β hβ) hfar

/-- `GUEInputs` for the paper's `F_{B,L}` with `memLp`, `cov` (up to its large-separation part)
and `growth` discharged: only the large-`k` covariance bound and EFBL remain. -/
theorem gueInputs_of_far_mean [IsProbabilityMeasure P] (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {m : ℝ → ℝ}
    (hfar : ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => gueThermalProduct ev β ω L, fun ω => gueThermalProduct ev β ω L'; P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2))
    (hmean : ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => gueThermalProduct ev β ω L] - m (Real.logb 2 L)| ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3)) :
    GUEInputs P (gueThermalProduct ev β) m :=
  gueInputs_of_cov_mean ev hev hlaw β hβ (memLp_gueThermalProduct ev hev hlaw β)
    (cov_gueThermalProduct ev hev hlaw β hβ hfar) hmean

/-- **EFBL for the paper's `F_{B,L}`** (eq:Amean = `GUEInputs.mean`), from the cited uniform edge
asymptotics `Literature.OlverUniformEdge` and the GUE eigenvalue law of each corner:
`ThermalMoments.gueInputs_mean` read through `gueThermalProduct_eq`. -/
theorem mean_gueThermalProduct (hO : Literature.OlverUniformEdge) (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => gueThermalProduct ev β ω L] - AiryExpansion.airyMomentB β (Real.logb 2 L)| ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3) := by
  obtain ⟨A, p, h⟩ := ThermalMoments.gueInputs_mean hO ev hev hlaw β hβ
  refine ⟨A, p, fun L hL => ?_⟩
  have hF : (fun ω => gueThermalProduct ev β ω L) =
      fun ω => ∏ a, EdgeBounds.edgeTrace L (β a * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ)) (ev L ω) :=
    funext fun ω => gueThermalProduct_eq ev β ω L
  rw [hF]
  exact h L hL

/-- `GUEInputs` for the paper's `F_{B,L}` and `m_B = airyMomentB`, with `memLp`, `mean` (EFBL, from
the cited Olver asymptotics), `growth` and the small-separation part of `cov` discharged: only the
large-separation covariance bound `hfar` remains. -/
theorem gueInputs_of_far [IsProbabilityMeasure P] (hO : Literature.OlverUniformEdge)
    (ev : (L : ℕ) → Ω → (Fin L → ℝ))
    (hev : ∀ L, Measurable (ev L)) (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    (hfar : ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => gueThermalProduct ev β ω L, fun ω => gueThermalProduct ev β ω L'; P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2)) :
    GUEInputs P (gueThermalProduct ev β) (AiryExpansion.airyMomentB β) :=
  gueInputs_of_far_mean ev hev hlaw β hβ hfar (mean_gueThermalProduct hO ev hev hlaw β hβ)

end GUEMoments2

/-- **Main result 1 for the paper's objects** (§3). `F_{B,L} = ∏_{a∈B} Z_L(β_a)` is built from
the eigenvalues of the nested corners of one array (`gueThermalProduct`; each corner with the GUE
eigenvalue law), `m_B = AiryExpansion.airyMomentB β` is the Airy moment eq:mB defined from the
Airy kernel, and its genus expansion is the cited `AiryExpansion.AiryGenusExpansion`. EFBL
(eq:Amean) is proved from the cited `Literature.OlverUniformEdge`; second moments, the
small-separation covariance and the growth bound are proved. Given the one remaining GUE input
`hfar` (the large-separation covariance bound): for almost every array the
Mellin transform of the staircase of `F_B` has poles at `s = k ≥ -n` with `-Res = f_{B,k}`, the
coefficients of the Airy genus expansion, to every order. -/
theorem typical_array_mellin_poles_paper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ a, 0 < β a) (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (hfar : ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => gueThermalProduct ev β ω L, fun ω => gueThermalProduct ev β ω L'; P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2)) :
    ∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f ∧
      ∃ p : ℕ, ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -p → s.re < -n →
          mellinOne (staircase fun L => (gueThermalProduct ev β ω L : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  obtain ⟨f, hf⟩ := hGen.airyInputs hβ
  exact ⟨f, hf, typical_array_mellin_poles hφ hη hη6
    (gueInputs_of_far hO ev hev hlaw β hβ hfar) hf⟩

/-! ## Mellin coefficients of an observed transform -/

/-- `M` has Mellin poles `g_k` at `s = k`, `-n ≤ k ≤ N`: on some left half plane
`M(s) = -∑_{k=-n}^{N} g_k/(s - k) + G(s)` with `G` holomorphic on `Re s < N + 1`. Then
`g_k = -Res_{s=k} M` for the continuation (`tendsto_residue`), and the `g_k` are determined by
`M` (`HasMellinPoles.unique`). -/
def HasMellinPoles (M : ℂ → ℂ) (n N : ℕ) (g : ℤ → ℂ) : Prop :=
  ∃ G : ℂ → ℂ, ∃ σ : ℝ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
    ∀ s : ℂ, s.re < σ → M s = -∑ k ∈ Finset.Icc (-(n : ℤ)) N, g k / (s - k) + G s

/-- The Mellin coefficients are determined by the transform. -/
theorem HasMellinPoles.unique {M : ℂ → ℂ} {n N : ℕ} {g g' : ℤ → ℂ} (h : HasMellinPoles M n N g)
    (h' : HasMellinPoles M n N g') : ∀ k ∈ Finset.Icc (-(n : ℤ)) N, g k = g' k := by
  obtain ⟨G, σ, hG, hM⟩ := h
  obtain ⟨G', σ', hG', hM'⟩ := h'
  have hN : ∀ s : Set ℂ, s = {s : ℂ | s.re < ((N : ℤ) : ℝ) + 1} → s = {s : ℂ | s.re < N + 1} := by
    intro s hs; rw [hs]; push_cast; rfl
  refine mellin_coeff_unique (N := (N : ℤ)) (σ₀ := min (min σ σ') (N + 1))
    (fun k hk => (Finset.mem_Icc.1 hk).2) (by rw [hN _ rfl]; exact hG) (by rw [hN _ rfl]; exact hG')
    (by push_cast; exact min_le_right _ _) (fun s hs => ?_)
  have h1 : s.re < σ := lt_of_lt_of_le hs (le_trans (min_le_left _ _) (min_le_left _ _))
  have h2 : s.re < σ' := lt_of_lt_of_le hs (le_trans (min_le_left _ _) (min_le_right _ _))
  rw [← hM s h1, ← hM' s h2]

/-- **Main result 1, coefficient form.** For a typical array the staircase transform has Mellin
poles `f_{B,k}` to every order (`typical_array_mellin_poles`). -/
theorem typical_array_hasMellinPoles {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {FL : Ω → ℕ → ℝ} {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ}
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) (hG : GUEInputs μ FL m) (hA : AiryInputs m n f) :
    ∀ᵐ ω ∂μ, ∀ N : ℕ,
      HasMellinPoles (mellinOne (staircase fun L => (FL ω L : ℂ))) n N (fun k => (f k : ℂ)) := by
  obtain ⟨P, hP⟩ := typical_array_mellin_poles hφ hη hη6 hG hA
  filter_upwards [hP] with ω hω N
  obtain ⟨G, hG, hM, -⟩ := hω N
  exact ⟨G, min (-(P : ℝ)) (-(n : ℝ)), hG, fun s hs =>
    hM s (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le hs (min_le_right _ _))⟩

/-! ## Main result 2: the cylinder from residues (eq:cumulant, eq:Cgn for `n = 2`) -/

/-- The truncated expansion `∑_{k=-n}^{N} f_k u^{-k}` as a Laurent polynomial in `1/u`. -/
def expansionPoly (f : ℤ → ℝ) (n N : ℕ) : AddMonoidAlgebra ℝ ℤ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) N, AddMonoidAlgebra.single k (f k)

theorem expansionPoly_coeff (f : ℤ → ℝ) (n N : ℕ) (j : ℤ) :
    (expansionPoly f n N).coeff j = if j ∈ Finset.Icc (-(n : ℤ)) N then f j else 0 := by
  classical
  unfold expansionPoly
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

/-- The `u⁰` coefficient of the connected two-boundary expansion `m_{12} - m_1 m_2` is the
cylinder formula below eq:cumulant, `Z_{0,2} = f_{12,0} - f_{1,-1} f_{2,1} - f_{1,1} f_{2,-1}`,
when the one-boundary expansions have no `u⁰` term. -/
theorem connected_coeff_zero (f₁₂ f₁ f₂ : ℤ → ℝ) (h₀ : f₁ 0 * f₂ 0 = 0) :
    (expansionPoly f₁₂ 2 0 - expansionPoly f₁ 1 1 * expansionPoly f₂ 1 1).coeff 0 =
      f₁₂ 0 - f₁ (-1) * f₂ 1 - f₁ 1 * f₂ (-1) := by
  have hc : ∀ (g : ℤ → ℝ) (j : ℤ), j < -1 → (expansionPoly g 1 1).coeff j = 0 := by
    intro g j hj
    rw [expansionPoly_coeff]
    simp only [Finset.mem_Icc]
    split_ifs with h
    · push_cast at h; omega
    · rfl
  rw [RankAverage.coeff_zero_connected_two _ _ _ (hc f₁) (hc f₂)
    (by simpa [expansionPoly_coeff] using h₀)]
  simp only [expansionPoly_coeff]
  norm_num

/-- **Main result 2** (eq:Cgn for `n = 2`, the cylinder `Z_{0,2}`). Let `F_1`, `F_2`, `F_{12}`
be the rank sequences of one array for the boundary sets `{1}`, `{2}`, `{1,2}`, each satisfying the
GUE inputs, with Airy moments `m_1`, `m_2` (one boundary, `k ≥ -1`) and `m_{12}` (two boundaries,
`k ≥ -2`), and assume the one-boundary expansions have no `u⁰` term. Then for almost every array,
whatever Mellin poles `g` are read off from the three observed staircase transforms (to order `1`
for one boundary and order `0` for two), the residue combination
`-Res₀ M_{F_{12}} - Res₋₁ M_{F_1} Res₁ M_{F_2} - Res₁ M_{F_1} Res₋₁ M_{F_2}` equals the `u⁰`
coefficient of the connected Airy correlator `m_{12} - m_1 m_2`, i.e. `Z_{0,2}`. Such poles exist
(`typical_array_hasMellinPoles`). -/
theorem cylinder_from_residues {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F₁ F₂ F₁₂ : Ω → ℕ → ℝ} {m₁ m₂ m₁₂ : ℝ → ℝ}
    {f₁ f₂ f₁₂ : ℤ → ℝ} {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (hG₁ : GUEInputs μ F₁ m₁) (hG₂ : GUEInputs μ F₂ m₂) (hG₁₂ : GUEInputs μ F₁₂ m₁₂)
    (hA₁ : AiryInputs m₁ 1 f₁) (hA₂ : AiryInputs m₂ 1 f₂) (hA₁₂ : AiryInputs m₁₂ 2 f₁₂)
    (h₀ : f₁ 0 * f₂ 0 = 0) :
    ∀ᵐ ω ∂μ, ∀ g₁ g₂ g₁₂ : ℤ → ℂ,
      HasMellinPoles (mellinOne (staircase fun L => (F₁ ω L : ℂ))) 1 1 g₁ →
      HasMellinPoles (mellinOne (staircase fun L => (F₂ ω L : ℂ))) 1 1 g₂ →
      HasMellinPoles (mellinOne (staircase fun L => (F₁₂ ω L : ℂ))) 2 0 g₁₂ →
      g₁₂ 0 - g₁ (-1) * g₂ 1 - g₁ 1 * g₂ (-1) =
        ((expansionPoly f₁₂ 2 0 - expansionPoly f₁ 1 1 * expansionPoly f₂ 1 1).coeff 0 : ℂ) := by
  filter_upwards [typical_array_hasMellinPoles hφ hη hη6 hG₁ hA₁,
    typical_array_hasMellinPoles hφ hη hη6 hG₂ hA₂,
    typical_array_hasMellinPoles hφ hη hη6 hG₁₂ hA₁₂] with ω h₁ h₂ h₁₂ g₁ g₂ g₁₂ hg₁ hg₂ hg₁₂
  have e₁ := hg₁.unique (h₁ 1)
  have e₂ := hg₂.unique (h₂ 1)
  have e₁₂ := hg₁₂.unique (h₁₂ 0)
  rw [connected_coeff_zero f₁₂ f₁ f₂ h₀, e₁₂ 0 (by simp), e₁ (-1) (by simp), e₁ 1 (by simp),
    e₂ 1 (by simp), e₂ (-1) (by simp)]
  push_cast
  ring

/-- Residues of a pole decomposition `-∑_{k=-n}^{N} g_k/(s-k) + G(s)` with `G` holomorphic on
`Re s < N + 1`: `(s - k)(…) → -g_k`. -/
theorem residue_of_poles {G : ℂ → ℂ} {n N : ℕ} {g : ℤ → ℂ}
    (hG : DifferentiableOn ℂ G {s | s.re < N + 1}) :
    ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
      Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, g j / (s - j) + G s))
        (𝓝[≠] (k : ℂ)) (𝓝 (-g k)) := by
  intro k hk
  refine tendsto_residue hk ((hG.differentiableAt ?_).continuousAt)
  refine (isOpen_lt Complex.continuous_re continuous_const).mem_nhds ?_
  have := (Finset.mem_Icc.1 hk).2
  simp only [mem_ofPred_eq, Complex.intCast_re]
  have : (k : ℝ) ≤ N := by exact_mod_cast this
  linarith

/-! ## Main result 3: the deterministic tridiagonal matrix (§4.1–4.2) -/

/-- For `y ≥ 2^{512}` the prime scale `m` of §4.2 exists: `2^{(8m)^3} ≤ y < 2^{(8(m+1))^3}`,
`m ≥ 1`. -/
theorem exists_edgeScale {y : ℝ} (hy : (2 : ℝ) ^ ((8 * 1) ^ 3) ≤ y) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y ∧ y < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3) := by
  classical
  have hex : ∃ j : ℕ, y < (2 : ℝ) ^ ((8 * (j + 1)) ^ 3) := by
    refine ⟨⌈y⌉₊, ?_⟩
    have h1 : (⌈y⌉₊ : ℝ) < (2 : ℝ) ^ ⌈y⌉₊ := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : ⌈y⌉₊ ≤ (8 * (⌈y⌉₊ + 1)) ^ 3 :=
      le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    calc y ≤ ⌈y⌉₊ := Nat.le_ceil y
      _ < (2 : ℝ) ^ ⌈y⌉₊ := h1
      _ ≤ (2 : ℝ) ^ ((8 * (⌈y⌉₊ + 1)) ^ 3) := pow_le_pow_right₀ one_le_two h2
  have hk := Nat.find_spec hex
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hk
    exact (not_le.2 hk) hy
  refine ⟨Nat.find hex, Nat.one_le_iff_ne_zero.2 hk0, ?_, hk⟩
  have hmin := Nat.find_min hex (Nat.pred_lt hk0)
  rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0)] at hmin
  push Not at hmin
  exact hmin

/-- Scale arithmetic (`PrimeNoise.m_bounds_edge`): at the prime scale `m` of the edge
`y = (3/2)(2^u)^{2/3}`, `2^{-m} ≤ 2 e^{-c₀ u^{1/3}}` with `c₀ = (log 2/8)(2/3)^{1/3}`. -/
theorem two_rpow_neg_le_of_edgeScale {u : ℝ} (hu : 0 ≤ u) {k : ℕ}
    (h1 : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ edgeY u) (h2 : edgeY u < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3)) :
    (2 : ℝ) ^ (-(k : ℝ)) ≤
      2 * Real.exp (-(Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3)) * u ^ ((1 : ℝ) / 3)) := by
  unfold edgeY at h1 h2
  obtain ⟨-, hk⟩ := PrimeNoise.m_bounds_edge h1 h2
  have hlog32 : 0 ≤ Real.logb 2 (3 / 2) := Real.logb_nonneg one_lt_two (by norm_num)
  have hmono : (2 / 3 * u) ^ ((1 : ℝ) / 3) ≤ (2 / 3 * u + Real.logb 2 (3 / 2)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hsplit : (2 / 3 * u) ^ ((1 : ℝ) / 3) = (2 / 3 : ℝ) ^ ((1 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) :=
    Real.mul_rpow (by norm_num) hu
  have hk' : (2 / 3 : ℝ) ^ ((1 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) / 8 - 1 < k := by
    rw [← hsplit]; linarith
  have hlog := Real.log_pos one_lt_two
  rw [Real.rpow_def_of_pos two_pos]
  calc Real.exp (Real.log 2 * -(k : ℝ))
      ≤ Real.exp (Real.log 2 * (1 - (2 / 3 : ℝ) ^ ((1 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) / 8)) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ = 2 * Real.exp (-(Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3)) * u ^ ((1 : ℝ) / 3)) := by
        rw [show Real.log 2 * (1 - (2 / 3 : ℝ) ^ ((1 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) / 8)
            = Real.log 2 + -(Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3)) * u ^ ((1 : ℝ) / 3)
            by ring, Real.exp_add, Real.exp_log two_pos]

/-- A stretched exponential beats every power: `(1+u)^A e^{-c₀ u^{1/3}} ≤ C u^{-N}` on `u ≥ 1`. -/
theorem rpow_mul_exp_neg_cbrt_le {c₀ A : ℝ} (hc₀ : 0 < c₀) (N : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      (1 + u) ^ A * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3)) ≤ C * u ^ (-(N : ℝ)) := by
  set M : ℕ := ⌈|A|⌉₊ + N with hM
  refine ⟨(2 : ℝ) ^ |A| * ((3 * M).factorial / c₀ ^ (3 * M)), fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have h1 : (1 + u) ^ A ≤ (2 : ℝ) ^ |A| * u ^ |A| := by
    calc (1 + u) ^ A ≤ (1 + u) ^ |A| :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self A)
      _ ≤ (2 * u) ^ |A| := Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg A)
      _ = (2 : ℝ) ^ |A| * u ^ |A| := Real.mul_rpow (by norm_num) hu0.le
  have h2 : u ^ |A| * u ^ (N : ℝ) ≤ u ^ (M : ℝ) := by
    rw [← Real.rpow_add hu0]
    refine Real.rpow_le_rpow_of_exponent_le hu ?_
    rw [hM]; push_cast
    linarith [Nat.le_ceil |A|]
  have h3 : u ^ (M : ℝ) ≤ (3 * M).factorial / c₀ ^ (3 * M) * Real.exp (c₀ * u ^ ((1 : ℝ) / 3)) := by
    have h := Real.pow_div_factorial_le_exp (x := c₀ * u ^ ((1 : ℝ) / 3)) (by positivity) (3 * M)
    have hfac : (0 : ℝ) < (3 * M).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_iff₀ hfac, mul_pow] at h
    have hcube : (u ^ ((1 : ℝ) / 3)) ^ (3 * M) = u ^ (M : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; push_cast; ring_nf
    rw [hcube] at h
    have hc : 0 < c₀ ^ (3 * M) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hE : Real.exp (c₀ * u ^ ((1 : ℝ) / 3)) * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3)) = 1 := by
    rw [← Real.exp_add]; simp
  have hN : 0 < u ^ (N : ℝ) := Real.rpow_pos_of_pos hu0 _
  rw [Real.rpow_neg hu0.le]
  calc (1 + u) ^ A * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3))
      ≤ (2 : ℝ) ^ |A| * u ^ |A| * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3)) := by gcongr
    _ = (2 : ℝ) ^ |A| * (u ^ |A| * u ^ (N : ℝ)) * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3)) *
          (u ^ (N : ℝ))⁻¹ := by field_simp
    _ ≤ (2 : ℝ) ^ |A| * ((3 * M).factorial / c₀ ^ (3 * M) * Real.exp (c₀ * u ^ ((1 : ℝ) / 3))) *
          Real.exp (-c₀ * u ^ ((1 : ℝ) / 3)) * (u ^ (N : ℝ))⁻¹ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)) (by positivity))
          (by positivity)
    _ = (2 : ℝ) ^ |A| * ((3 * M).factorial / c₀ ^ (3 * M)) *
          (Real.exp (c₀ * u ^ ((1 : ℝ) / 3)) * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3))) *
          (u ^ (N : ℝ))⁻¹ := by ring
    _ = _ := by rw [hE, mul_one]

/-- The exponent `δ = 8c√(log 2) - log 2` of `PrimeNoise.rank_prune_max_fraction` is positive for
the explicit PNT exponent `c = 1/5`. -/
theorem pnt_delta_pos : 0 < 8 * (1 / 5 : ℝ) * Real.sqrt (Real.log 2) - Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hs : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 hl
  have hsq : Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) = Real.log 2 :=
    Real.mul_self_sqrt hl.le
  nlinarith

/-- The pruned fraction is at most `3 · 2^{-m}` (from `PrimeNoise.rank_prune_max_fraction`), for
`m ≥ 4`, a threshold `C² ≥ 32`, and `m` large enough that the PNT correction
`(8/π) K e^{-δm}` is at most `2`. -/
theorem prunedFraction_le {K C : ℝ} (hPNT : PrimeNoise.PNTErrorTerm K (1 / 5))
    (hC : 0 < C) (hC32 : 32 ≤ C ^ 2) {k : ℕ} (hk : 4 ≤ k)
    (hkK : 8 / Real.pi * K *
      Real.exp (-(8 * (1 / 5 : ℝ) * Real.sqrt (Real.log 2) - Real.log 2) * k) ≤ 2)
    {y : ℝ} (hy : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y) (y₀ x₀ : ℝ) :
    prunedFraction k C y y₀ x₀ ≤ 3 * (2 : ℝ) ^ (-(k : ℝ)) := by
  have h := PrimeNoise.rank_prune_max_fraction hPNT (by norm_num) hk hC hy y₀ x₀
  have hK := hPNT.K_nonneg
  have hpi := Real.pi_pos
  set V₁ := 2 + 8 / Real.pi * K *
    Real.exp (-(8 * (1 / 5 : ℝ) * Real.sqrt (Real.log 2) - Real.log 2) * k)
  have hV : V₁ ≤ 4 := by
    show 2 + 8 / Real.pi * K *
      Real.exp (-(8 * (1 / 5 : ℝ) * Real.sqrt (Real.log 2) - Real.log 2) * k) ≤ 4
    linarith
  have hV0 : 0 ≤ V₁ := by positivity
  have hr : 2 * V₁ / C ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [hV, hC32]
  have hr0 : 0 ≤ 2 * V₁ / C ^ 2 := by positivity
  have h2k : (2 : ℝ) ^ (-(k : ℝ)) = (1 / 2) ^ k := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have h1 : 2 * (2 * V₁ / C ^ 2) ^ k ≤ 2 * (1 / 2 : ℝ) ^ k := by gcongr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hCk : 1 ≤ C ^ 2 * k := by
    calc (1 : ℝ) ≤ C ^ 2 := by linarith
      _ ≤ C ^ 2 * k := le_mul_of_one_le_right (by positivity) hk1
  have hpowCk : 1 ≤ (C ^ 2 * k) ^ k := one_le_pow₀ hCk
  have h32 : (8 : ℝ) ≤ (2 : ℝ) ^ (32 * k ^ 3) := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (32 * k ^ 3) := pow_le_pow_right₀ one_le_two (by
          have : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
          omega)
  have h2 : 8 * (1 / ((2 : ℝ) ^ (32 * k ^ 3) * 2 ^ k)) / (C ^ 2 * k) ^ k ≤ (1 / 2 : ℝ) ^ k := by
    have h2pos : (0 : ℝ) < 2 ^ k := by positivity
    have hden : 8 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (32 * k ^ 3) * 2 ^ k * (C ^ 2 * k) ^ k := by
      have := mul_le_mul h32 hpowCk (by norm_num) (by positivity)
      nlinarith
    calc 8 * (1 / ((2 : ℝ) ^ (32 * k ^ 3) * 2 ^ k)) / (C ^ 2 * k) ^ k
        = 8 / ((2 : ℝ) ^ (32 * k ^ 3) * 2 ^ k * (C ^ 2 * k) ^ k) := by ring
      _ ≤ 8 / (8 * (2 : ℝ) ^ k) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = (1 / 2 : ℝ) ^ k := by rw [one_div_pow]; field_simp
  have := h.trans (add_le_add h1 h2)
  rw [h2k]
  calc prunedFraction k C y y₀ x₀ ≤ 2 * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := this
    _ ≤ 3 * (1 / 2 : ℝ) ^ k := by linarith

/-- For large `m` the PNT correction `(8/π) K e^{-δm}` is at most `2`. -/
theorem exists_pnt_correction_le (K : ℝ) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    8 / Real.pi * K *
      Real.exp (-(8 * (1 / 5 : ℝ) * Real.sqrt (Real.log 2) - Real.log 2) * k) ≤ 2 := by
  obtain ⟨T, hT⟩ := eventually_mul_exp_neg_le (K := 8 / Real.pi * K) pnt_delta_pos two_pos
  refine ⟨⌈T⌉₊, fun k hk => ?_⟩
  have : T ≤ k := (Nat.le_ceil T).trans (by exact_mod_cast hk)
  have h := hT k this
  calc 8 / Real.pi * K *
        Real.exp (-(8 * (1 / 5 : ℝ) * Real.sqrt (Real.log 2) - Real.log 2) * k)
      = 8 / Real.pi * K *
        Real.exp (-(8 * (1 / 5 : ℝ) * Real.sqrt (Real.log 2) - Real.log 2) * k) := rfl
    _ ≤ 2 := h

/-- The cube root of a cube. -/
theorem cube_rpow_third {a : ℝ} (ha : 0 ≤ a) : (a ^ 3) ^ ((1 : ℝ) / 3) = a := by
  rw [← Real.rpow_natCast a 3, ← Real.rpow_mul ha]
  norm_num

/-- The prime scale tends to infinity: for `u ≥ (3/2)(8(k₀+1))³` it is `> k₀`. -/
theorem le_edgeScale (k₀ : ℕ) {u : ℝ} (hu : (3 / 2) * (8 * ((k₀ : ℝ) + 1)) ^ 3 ≤ u) {k : ℕ}
    (h1 : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ edgeY u) (h2 : edgeY u < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3)) :
    k₀ ≤ k := by
  unfold edgeY at h1 h2
  obtain ⟨-, hk⟩ := PrimeNoise.m_bounds_edge h1 h2
  have hlog32 : 0 ≤ Real.logb 2 (3 / 2) := Real.logb_nonneg one_lt_two (by norm_num)
  have ha : (0 : ℝ) ≤ 8 * ((k₀ : ℝ) + 1) := by positivity
  have hx : (8 * ((k₀ : ℝ) + 1)) ^ 3 ≤ 2 / 3 * u + Real.logb 2 (3 / 2) := by linarith
  have hc := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [cube_rpow_third ha] at hc
  have : (k₀ : ℝ) < k := by linarith
  exact_mod_cast this.le

/-! ## Rank windows inside the smooth window (§4.2) -/

namespace EdgeWindow

/-! ## The edge coordinate and its inverse -/

/-- `edgeY` as an exponential, `edgeY v = (3/2) e^{(2 log 2 / 3) v}`. -/
lemma edgeY_eq_exp (v : ℝ) : edgeY v = 3 / 2 * Real.exp (2 * Real.log 2 / 3 * v) := by
  rw [edgeY, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

lemma edgeY_pos (v : ℝ) : 0 < edgeY v := by
  rw [edgeY_eq_exp]; positivity

lemma edgeY_add (v t : ℝ) : edgeY (v + t) = edgeY v * Real.exp (2 * Real.log 2 / 3 * t) := by
  rw [edgeY_eq_exp, edgeY_eq_exp, mul_add, Real.exp_add]; ring

lemma edgeY_le_edgeY {s t : ℝ} (h : s ≤ t) : edgeY s ≤ edgeY t := by
  rw [edgeY_eq_exp, edgeY_eq_exp]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h (by linarith))) (by norm_num)

lemma continuous_edgeY : Continuous edgeY := by
  rw [show edgeY = fun v => 3 / 2 * Real.exp (2 * Real.log 2 / 3 * v) from funext edgeY_eq_exp]
  fun_prop

lemma hasDerivAt_edgeY (v : ℝ) : HasDerivAt edgeY (edgeY v * (2 * Real.log 2 / 3)) v := by
  have h := (((hasDerivAt_id' v).const_mul (2 * Real.log 2 / 3)).exp).const_mul (3 / 2 : ℝ)
  convert h using 1
  · exact funext edgeY_eq_exp
  · rw [edgeY_eq_exp]; ring

lemma edgeU_edgeY (v : ℝ) : edgeU (edgeY v) = v := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [edgeU, edgeY_eq_exp,
    show 2 * (3 / 2 * Real.exp (2 * Real.log 2 / 3 * v)) / 3
      = Real.exp (2 * Real.log 2 / 3 * v) by ring, Real.logb, Real.log_exp]
  field_simp

lemma edgeU_le_edgeU {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : edgeU x ≤ edgeU y := by
  unfold edgeU
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith : 0 < 2 * x / 3)
    (by linarith : 2 * x / 3 ≤ 2 * y / 3)
  linarith

lemma measurable_edgeU : Measurable edgeU := by
  have : edgeU = fun y => 3 / 2 * (Real.log (2 * y / 3) / Real.log 2) := by
    funext y; simp only [edgeU, Real.logb]
  rw [this]
  exact measurable_const.mul
    ((Real.measurable_log.comp ((measurable_id.const_mul 2).div_const 3)).div_const _)

/-- The coefficient `3 / (2 log 2)` of `edgeU' (y) = edgeUCoeff / y`. -/
def edgeUCoeff : ℝ := 3 / (2 * Real.log 2)

lemma edgeUCoeff_pos : 0 < edgeUCoeff := by
  unfold edgeUCoeff
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

lemma edgeUCoeff_le : edgeUCoeff ≤ 11 / 5 := by
  unfold edgeUCoeff
  have := Real.log_two_gt_d9
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma hasDerivAt_edgeU {y : ℝ} (hy : 0 < y) : HasDerivAt edgeU (edgeUCoeff / y) y := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 : HasDerivAt (fun y : ℝ => 2 * y / 3) (2 * 1 / 3) y :=
    ((hasDerivAt_id' y).const_mul 2).div_const 3
  have hne : 2 * y / 3 ≠ 0 := by
    have : 0 < 2 * y / 3 := by linarith
    exact this.ne'
  have h2 := ((h1.log hne).div_const (Real.log 2)).const_mul (3 / 2 : ℝ)
  convert h2 using 1
  · funext z; simp only [edgeU, Real.logb]
  · unfold edgeUCoeff
    field_simp

/-! ## The smoothing kernel in the edge coordinate -/

/-- The smoothing kernel in the edge coordinate `y`,
`κ(y) = φ((edgeU y - u) E) E edgeU'(y)`. -/
def edgeSmoothKernel (φ : ℝ → ℝ) (E u y : ℝ) : ℝ :=
  φ ((edgeU y - u) * E) * (E * edgeUCoeff / y)

lemma hasDerivAt_edgeSmoothKernel {φ φ' : ℝ → ℝ} (hφd : ∀ x, HasDerivAt φ (φ' x) x) (E u : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (edgeSmoothKernel φ E u)
      (φ' ((edgeU y - u) * E) * (E * edgeUCoeff / y) * (E * edgeUCoeff / y)
        + φ ((edgeU y - u) * E) * (-(E * edgeUCoeff) / y ^ 2)) y := by
  have hψ : HasDerivAt (fun y => (edgeU y - u) * E) (edgeUCoeff / y * E) y :=
    ((hasDerivAt_edgeU hy).sub_const u).mul_const E
  have h1 : HasDerivAt (fun y => φ ((edgeU y - u) * E))
      (φ' ((edgeU y - u) * E) * (edgeUCoeff / y * E)) y :=
    (hφd _).comp y hψ
  have h2 : HasDerivAt (fun y => E * edgeUCoeff / y) (-(E * edgeUCoeff) / y ^ 2) y := by
    have := (hasDerivAt_inv hy.ne').const_mul (E * edgeUCoeff)
    convert this using 1
    · funext z; rw [div_eq_mul_inv]
    · field_simp
  have := h1.mul h2
  show HasDerivAt (fun y => φ ((edgeU y - u) * E) * (E * edgeUCoeff / y)) _ y
  convert this using 1
  ring

lemma abs_deriv_edgeSmoothKernel_le {φ φ' : ℝ → ℝ} {Φ Φ' : ℝ} (hφb : ∀ x, |φ x| ≤ Φ)
    (hφ'b : ∀ x, |φ' x| ≤ Φ') {E u a y : ℝ} (hE : 1 ≤ E) (ha : 0 < a) (hy : a ≤ y) :
    |φ' ((edgeU y - u) * E) * (E * edgeUCoeff / y) * (E * edgeUCoeff / y)
        + φ ((edgeU y - u) * E) * (-(E * edgeUCoeff) / y ^ 2)|
      ≤ 5 * (Φ + Φ') * E ^ 2 / a ^ 2 := by
  have hy0 : 0 < y := ha.trans_le hy
  have hβ0 := edgeUCoeff_pos
  have hβ1 := edgeUCoeff_le
  set β := edgeUCoeff
  set p := φ' ((edgeU y - u) * E)
  set q := φ ((edgeU y - u) * E)
  have hp : |p| ≤ Φ' := hφ'b _
  have hq : |q| ≤ Φ := hφb _
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans hq
  have hΦ' : 0 ≤ Φ' := (abs_nonneg _).trans hp
  have hEβ : 0 < E * β := mul_pos (by linarith) hβ0
  have e : p * (E * β / y) * (E * β / y) + q * (-(E * β) / y ^ 2)
      = (p * (E * β) ^ 2 - q * (E * β)) / y ^ 2 := by
    field_simp
    try ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < y ^ 2),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : |p * (E * β) ^ 2 - q * (E * β)| ≤ Φ' * (E * β) ^ 2 + Φ * (E * β) := by
    calc |p * (E * β) ^ 2 - q * (E * β)| ≤ |p * (E * β) ^ 2| + |q * (E * β)| := abs_sub _ _
      _ = |p| * (E * β) ^ 2 + |q| * (E * β) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (E * β)), abs_of_pos hEβ]
      _ ≤ Φ' * (E * β) ^ 2 + Φ * (E * β) := by
          gcongr
  have h2 : Φ' * (E * β) ^ 2 + Φ * (E * β) ≤ 5 * (Φ + Φ') * E ^ 2 := by
    have hb2 : β ^ 2 ≤ 5 := by nlinarith
    have hE2 : E * β ≤ 5 * E ^ 2 := by nlinarith
    have hE0 : 0 ≤ E ^ 2 := sq_nonneg E
    nlinarith [mul_le_mul_of_nonneg_left hb2 (mul_nonneg hΦ' hE0),
      mul_le_mul_of_nonneg_left hE2 hΦ]
  have ha2 : a ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ ha.le hy 2
  have h3 : 0 ≤ 5 * (Φ + Φ') * E ^ 2 := by positivity
  calc |p * (E * β) ^ 2 - q * (E * β)| * a ^ 2 ≤ (5 * (Φ + Φ') * E ^ 2) * a ^ 2 := by
        gcongr; linarith
    _ ≤ 5 * (Φ + Φ') * E ^ 2 * y ^ 2 := by gcongr

/-- The kernel in the edge coordinate is Lipschitz on `[a, ∞)`. -/
lemma abs_edgeSmoothKernel_sub_le {φ φ' : ℝ → ℝ} {Φ Φ' : ℝ} (hφ : Profile φ φ' Φ Φ') {E u a y z : ℝ}
    (hE : 1 ≤ E) (ha : 0 < a) (hy : a ≤ y) (hz : a ≤ z) :
    |edgeSmoothKernel φ E u y - edgeSmoothKernel φ E u z| ≤ 5 * (Φ + Φ') * E ^ 2 / a ^ 2 * |y - z| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := edgeSmoothKernel φ E u)
    (s := Ici a)
    (fun x hx => (hasDerivAt_edgeSmoothKernel hφ.deriv E u (ha.trans_le hx)).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      exact abs_deriv_edgeSmoothKernel_le hφ.bound hφ.deriv_bound hE ha hx)
    (convex_Ici a) hz hy
  simpa only [Real.norm_eq_abs] using this

/-- Change of variables `y = edgeY v`, with no condition on the integrand. -/
lemma integral_comp_edgeY (g : ℝ → ℝ) (s t : ℝ) :
    ∫ v in s..t, g (edgeY v) * (edgeY v * (2 * Real.log 2 / 3)) = ∫ y in edgeY s..edgeY t, g y := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := edgeY)
    (f' := fun v => edgeY v * (2 * Real.log 2 / 3)) (g := g) continuous_edgeY.continuousOn
    (fun x _ => hasDerivAt_edgeY x)
    (fun x _ => mul_nonneg (edgeY_pos x).le (by linarith))

/-- Numerical bounds on the cube root of two. -/
lemma cbrt_two_bounds {r : ℝ} (hr0 : 0 < r) (hr3 : r ^ 3 = 2) : 5 / 4 ≤ r ∧ r ≤ 13 / 10 := by
  constructor
  · nlinarith [mul_pos hr0 hr0]
  · nlinarith [mul_pos hr0 hr0]

/-- The final arithmetic of `abs_smoothAvg_sub_le_of_windows`. -/
lemma superpose_arith {K M E w W Y a j : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hw : 0 < w)
    (hEw : E * w = 1) (hW : 0 < W) (hWW : W * W = Y) (hY : 0 < Y) (ha : 10 / 13 * Y ≤ a)
    (hjW : j * W ≤ 57 / 40 * Y) :
    j * (M * (5 * K * E ^ 2 / a ^ 2 * W) * W) ≤ 100 * K * M / (w ^ 2 * W) := by
  have ha0 : 0 < a := by linarith
  have hE : E = w⁻¹ := eq_inv_of_mul_eq_one_left hEw
  subst hE
  have hwne := hw.ne'
  have hWne := hW.ne'
  have hane := ha0.ne'
  rw [le_div_iff₀ (by positivity)]
  have e : j * (M * (5 * K * (w⁻¹) ^ 2 / a ^ 2 * W) * W) * (w ^ 2 * W)
      = 5 * (K * M) * ((j * W) * (W * W)) / a ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : (j * W) * (W * W) ≤ 57 / 40 * Y * Y := by
    rw [hWW]; exact mul_le_mul_of_nonneg_right hjW hY.le
  have h2 : 100 / 169 * Y ^ 2 ≤ a ^ 2 := by nlinarith
  have hKM : 0 ≤ K * M := mul_nonneg hK hM
  nlinarith [mul_le_mul_of_nonneg_left h1 hKM, mul_le_mul_of_nonneg_left h2 hKM,
    mul_nonneg hKM (sq_nonneg Y)]

set_option maxHeartbeats 1000000 in
/-- **The smooth window is a superposition of rank windows.** If the average of `F` over every
edge window `(y₀, y₀ + √y]`, `y₀ > 0`, of the smooth window (`y = edgeY u`) is within `ε` of `T`, then
`|F̄(u) - T| ≤ ε + 100 (Φ + Φ') M / (w² √y)`, `w = e^{-ηu}`, `M` a bound of `|F|` near `u`. -/
theorem abs_smoothAvg_sub_le_of_windows {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ')
    {F : ℝ → ℝ} (hFm : Measurable F) {u M T ε : ℝ}
    (hw : Real.exp (-η * u) ≤ 1 / 2) (hY : 64 ≤ edgeY u)
    (hFM : ∀ v, |v - u| ≤ 1 → |F v| ≤ M)
    (hwin : ∀ y₀, 0 < y₀ → |edgeU y₀ - u| ≤ 1 →
      |windowAvg F (Real.sqrt (edgeY u)) y₀ - T| ≤ ε) :
    |RankAverage.smoothAvg φ η F u - T| ≤
      ε + 100 * (Φ + Φ') * M / (Real.exp (-η * u) ^ 2 * Real.sqrt (edgeY u)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound 0)
  have hΦ' : 0 ≤ Φ' := (abs_nonneg _).trans (hφ.deriv_bound 0)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hFM u (by simp))
  -- `w = e^{-ηu}`, `E = e^{ηu} = 1/w`
  obtain ⟨w, hw_def⟩ : ∃ w, w = Real.exp (-η * u) := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E, E = Real.exp (η * u) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw_def]; exact Real.exp_pos _
  have hE0 : 0 < E := by rw [hE_def]; exact Real.exp_pos _
  have hwE : w = E⁻¹ := by rw [hw_def, hE_def, neg_mul, Real.exp_neg]
  have hEw : E * w = 1 := by rw [hwE, mul_inv_cancel₀ hE0.ne']
  have hEinv : E = w⁻¹ := by rw [hwE, inv_inv]
  have hww : Real.exp (-(η * u)) = w := by rw [hw_def, neg_mul]
  rw [← hw_def] at hw ⊢
  have hE2 : 2 ≤ E := by nlinarith
  -- `Y = edgeY u`, `W = √Y`
  obtain ⟨Y, hY_def⟩ : ∃ Y, Y = edgeY u := ⟨_, rfl⟩
  rw [← hY_def] at hY hwin ⊢
  obtain ⟨W, hW_def⟩ : ∃ W, W = Real.sqrt Y := ⟨_, rfl⟩
  rw [← hW_def] at hwin ⊢
  have hY0 : 0 < Y := by linarith
  have hW0 : 0 < W := by rw [hW_def]; exact Real.sqrt_pos.2 hY0
  have hWW : W * W = Y := by rw [hW_def]; exact Real.mul_self_sqrt hY0.le
  have hW8 : 8 ≤ W := by nlinarith
  have hWY : W ≤ Y / 8 := by nlinarith
  -- `r = 2^{1/3}`
  obtain ⟨r, hr_def⟩ : ∃ r, r = Real.exp (Real.log 2 / 3) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr_def]; exact Real.exp_pos _
  have hr3 : r ^ 3 = 2 := by
    have : r ^ 3 = Real.exp (Real.log 2 / 3 + Real.log 2 / 3 + Real.log 2 / 3) := by
      rw [Real.exp_add, Real.exp_add, hr_def]; ring
    rw [this, show Real.log 2 / 3 + Real.log 2 / 3 + Real.log 2 / 3 = Real.log 2 by ring,
      Real.exp_log (by norm_num)]
  obtain ⟨hr_lb, hr_ub⟩ := cbrt_two_bounds hr0 hr3
  -- the ends `a = edgeY (u - w)`, `b = edgeY (u + w)` of the window
  obtain ⟨a, ha_def⟩ : ∃ a, a = edgeY (u - w) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = edgeY (u + w) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha_def]; exact edgeY_pos _
  have hab : a ≤ b := by rw [ha_def, hb_def]; exact edgeY_le_edgeY (by linarith)
  have hb_le : b ≤ 13 / 10 * Y := by
    have h1 : b = Y * Real.exp (2 * Real.log 2 / 3 * w) := by rw [hb_def, hY_def, edgeY_add]
    have h2 : Real.exp (2 * Real.log 2 / 3 * w) ≤ r := by
      rw [hr_def]; exact Real.exp_le_exp.2 (by nlinarith)
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 hY0.le]
  have ha_ge : 10 / 13 * Y ≤ a := by
    have h1 : a = Y * Real.exp (2 * Real.log 2 / 3 * (-w)) := by
      rw [ha_def, hY_def, sub_eq_add_neg, edgeY_add]
    have h2 : Y ≤ a * r := by
      rw [h1, hr_def, mul_assoc, ← Real.exp_add]
      have h3 : 0 ≤ 2 * Real.log 2 / 3 * (-w) + Real.log 2 / 3 := by nlinarith
      have h4 := Real.add_one_le_exp (2 * Real.log 2 / 3 * (-w) + Real.log 2 / 3)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hr_ub ha0.le]
  have hY1 : edgeY (u + 1) = Y * r ^ 2 := by
    rw [edgeY_add, ← hY_def, hr_def, sq, ← Real.exp_add]
    congr 2
    ring
  have hYm1 : edgeY (u - 1) ≤ a := by rw [ha_def]; exact edgeY_le_edgeY (by linarith)
  -- the number `J` of windows and the end `cE = a + J W ≥ b`
  obtain ⟨J, hJ_def⟩ : ∃ J : ℕ, J = ⌈(b - a) / W⌉₊ := ⟨_, rfl⟩
  have hJ1 : b - a ≤ J * W := by
    have := Nat.le_ceil ((b - a) / W)
    rw [← hJ_def, div_le_iff₀ hW0] at this
    exact this
  have hJ2 : (J : ℝ) * W < b - a + W := by
    have h1 := Nat.ceil_lt_add_one (R := ℝ) (div_nonneg (sub_nonneg.2 hab) hW0.le)
    rw [← hJ_def] at h1
    have h2 := mul_lt_mul_of_pos_right h1 hW0
    rw [add_mul, div_mul_cancel₀ _ hW0.ne', one_mul] at h2
    exact h2
  obtain ⟨cE, hcE_def⟩ : ∃ cE, cE = a + J * W := ⟨_, rfl⟩
  have hbc : b ≤ cE := by rw [hcE_def]; linarith
  have hcE_le : cE ≤ edgeY (u + 1) := by
    rw [hY1, hcE_def]
    have hr2 : 25 / 16 ≤ r ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hr2 hY0.le
    linarith
  -- on `[a, cE]` the centre stays within `1` of `u`
  have hVclose : ∀ y, a ≤ y → y ≤ cE → |edgeU y - u| ≤ 1 := by
    intro y hy1 hy2
    have h1 : u - 1 ≤ edgeU y := by
      have := edgeU_le_edgeU (edgeY_pos (u - 1)) (hYm1.trans hy1)
      rwa [edgeU_edgeY] at this
    have h2 : edgeU y ≤ u + 1 := by
      have := edgeU_le_edgeU (ha0.trans_le hy1) (hy2.trans hcE_le)
      rwa [edgeU_edgeY] at this
    rw [abs_le]; constructor <;> linarith
  have hGM : ∀ y, a ≤ y → y ≤ cE → |F (edgeU y)| ≤ M := fun y h1 h2 => hFM _ (hVclose y h1 h2)
  -- integrability
  have hGmeas : Measurable (fun y => F (edgeU y)) := hFm.comp measurable_edgeU
  have hGint : ∀ p q, a ≤ p → p ≤ q → q ≤ cE →
      IntervalIntegrable (fun y => F (edgeU y)) volume p q := by
    intro p q hp hpq hq
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
    refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne
      hGmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun y hy => by
      rw [Real.norm_eq_abs]; exact hGM y (by linarith [hy.1]) (by linarith [hy.2])
  have hκcont : ContinuousOn (edgeSmoothKernel φ E u) (Ioi 0) := fun y hy =>
    (hasDerivAt_edgeSmoothKernel hφ.deriv E u hy).continuousAt.continuousWithinAt
  have hκint : ∀ p q, 0 < p → p ≤ q → IntervalIntegrable (edgeSmoothKernel φ E u) volume p q := by
    intro p q hp hpq
    refine (hκcont.mono (fun z hz => ?_)).intervalIntegrable
    rw [uIcc_of_le hpq] at hz
    exact hp.trans_le hz.1
  have hGκint : ∀ p q, a ≤ p → p ≤ q → q ≤ cE →
      IntervalIntegrable (fun y => F (edgeU y) * edgeSmoothKernel φ E u y) volume p q := by
    intro p q hp hpq hq
    refine (hGint p q hp hpq hq).mul_continuousOn (hκcont.mono (fun z hz => ?_))
    rw [uIcc_of_le hpq] at hz
    exact ha0.trans_le (hp.trans hz.1)
  -- the kernel is nonnegative, and vanishes beyond `b`
  have hκnn : ∀ y, 0 < y → 0 ≤ edgeSmoothKernel φ E u y := by
    intro y hy
    unfold edgeSmoothKernel
    exact mul_nonneg (hφ.nonneg _) (div_nonneg (mul_nonneg hE0.le edgeUCoeff_pos.le) hy.le)
  have hκzero : ∀ y, b ≤ y → edgeSmoothKernel φ E u y = 0 := by
    intro y hy
    have h1 : u + w ≤ edgeU y := by
      have := edgeU_le_edgeU (x := edgeY (u + w)) (y := y) (edgeY_pos (u + w))
        (by rw [← hb_def]; exact hy)
      rwa [edgeU_edgeY] at this
    have h2 : 1 ≤ (edgeU y - u) * E := by
      have := mul_le_mul_of_nonneg_right (show w ≤ edgeU y - u by linarith) hE0.le
      linarith
    unfold edgeSmoothKernel
    rw [RankAverage.profile_eq_zero_of_one_le_abs hφ.continuous hφ.supp
      (h2.trans (le_abs_self _)), zero_mul]
  -- change of variables
  have hcv : ∀ g : ℝ → ℝ, ∫ v in (u - w)..(u + w), g (edgeY v) * (edgeY v * (2 * Real.log 2 / 3))
      = ∫ y in a..b, g y := by
    intro g; rw [ha_def, hb_def]; exact integral_comp_edgeY g _ _
  have hβc : edgeUCoeff * (2 * Real.log 2 / 3) = 1 := by
    unfold edgeUCoeff; field_simp
  have hpt : ∀ v, edgeSmoothKernel φ E u (edgeY v) * (edgeY v * (2 * Real.log 2 / 3))
      = φ ((v - u) * E) * E := by
    intro v
    have hy := (edgeY_pos v).ne'
    unfold edgeSmoothKernel
    rw [edgeU_edgeY]
    calc φ ((v - u) * E) * (E * edgeUCoeff / edgeY v) * (edgeY v * (2 * Real.log 2 / 3))
        = φ ((v - u) * E) * E * (edgeUCoeff * (2 * Real.log 2 / 3)) * (edgeY v / edgeY v) := by
          ring
      _ = φ ((v - u) * E) * E := by rw [hβc, div_self hy]; ring
  have hF1 : RankAverage.smoothAvg φ η F u = ∫ y in a..b, F (edgeU y) * edgeSmoothKernel φ E u y := by
    rw [RankAverage.smoothAvg_eq_intervalIntegral hφ.continuous hφ.supp η F (a := u - w)
      (b := u + w) (le_of_eq (by rw [hww])) (le_of_eq (by rw [hww])),
      ← hcv (fun y => F (edgeU y) * edgeSmoothKernel φ E u y)]
    refine intervalIntegral.integral_congr (fun v _ => ?_)
    simp only [edgeU_edgeY]
    rw [mul_assoc, hpt v, RankAverage.smoothKernel, ← hE_def]
  have hK1 : ∫ y in a..b, edgeSmoothKernel φ E u y = 1 := by
    rw [← hcv (edgeSmoothKernel φ E u)]
    have : ∫ v in (u - w)..(u + w), edgeSmoothKernel φ E u (edgeY v) * (edgeY v * (2 * Real.log 2 / 3))
        = ∫ v in (u - w)..(u + w), φ ((v - u) / w) / w := by
      refine intervalIntegral.integral_congr (fun v _ => ?_)
      simp only [hpt v]
      simp only [hEinv, div_eq_mul_inv]
    rw [this, RankAverage.integral_window_eq hφ.continuous hφ.supp hw0 le_rfl le_rfl, hφ.one]
  -- extend from `[a, b]` to `[a, cE]`
  have hext : ∫ y in a..cE, F (edgeU y) * edgeSmoothKernel φ E u y
      = ∫ y in a..b, F (edgeU y) * edgeSmoothKernel φ E u y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
      (hGκint a b le_rfl hab hbc) (hGκint b cE hab hbc le_rfl)]
    have h0 : ∫ y in b..cE, F (edgeU y) * edgeSmoothKernel φ E u y = ∫ y in b..cE, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le hbc] at hy
      simp only [hκzero y hy.1, mul_zero]
    rw [h0, intervalIntegral.integral_zero, add_zero]
  have hextK : ∫ y in a..cE, edgeSmoothKernel φ E u y = ∫ y in a..b, edgeSmoothKernel φ E u y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
      (hκint a b ha0 hab) (hκint b cE (ha0.trans_le hab) hbc)]
    have h0 : ∫ y in b..cE, edgeSmoothKernel φ E u y = ∫ y in b..cE, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [uIcc_of_le hbc] at hy
      simp only [hκzero y hy.1]
    rw [h0, intervalIntegral.integral_zero, add_zero]
  -- split `[a, cE]` into the windows `[a + k W, a + k W + W]`, `k < J`
  have e_end : ∀ k : ℕ, a + ((k + 1 : ℕ) : ℝ) * W = a + k * W + W := fun k => by
    push_cast; ring
  have hk1 : ∀ k : ℕ, a ≤ a + k * W := fun k => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hW0.le; linarith
  have hk2 : ∀ k ∈ Finset.range J, a + k * W + W ≤ cE := by
    intro k hk
    have hk' : k + 1 ≤ J := Finset.mem_range.1 hk
    have hk'' : (k : ℝ) + 1 ≤ J := by exact_mod_cast hk'
    have := mul_le_mul_of_nonneg_right hk'' hW0.le
    rw [hcE_def]; linarith
  have hsumGκ : ∑ k ∈ Finset.range J,
        ∫ y in (a + k * W)..(a + k * W + W), F (edgeU y) * edgeSmoothKernel φ E u y
      = ∫ y in a..cE, F (edgeU y) * edgeSmoothKernel φ E u y := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun y => F (edgeU y) * edgeSmoothKernel φ E u y) (a := fun k : ℕ => a + k * W) (n := J)
      (fun k hk => by
        simp only [e_end]
        exact hGκint _ _ (hk1 k) (by linarith) (hk2 k (Finset.mem_range.2 hk)))
    simp only [e_end, Nat.cast_zero, zero_mul, add_zero] at h
    rw [h, hcE_def]
  have hsumκ : ∑ k ∈ Finset.range J, ∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y
      = ∫ y in a..cE, edgeSmoothKernel φ E u y := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := edgeSmoothKernel φ E u) (a := fun k : ℕ => a + k * W) (n := J)
      (fun k hk => by
        simp only [e_end]
        exact hκint _ _ (ha0.trans_le (hk1 k)) (by linarith))
    simp only [e_end, Nat.cast_zero, zero_mul, add_zero] at h
    rw [h, hcE_def]
  have hFbar : RankAverage.smoothAvg φ η F u = ∑ k ∈ Finset.range J,
      ∫ y in (a + k * W)..(a + k * W + W), F (edgeU y) * edgeSmoothKernel φ E u y := by
    rw [hsumGκ, hext, hF1]
  have hone : ∑ k ∈ Finset.range J, ∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y
      = 1 := by
    rw [hsumκ, hextK, hK1]
  -- one window: the kernel against the window average, plus an oscillation term
  obtain ⟨L, hL_def⟩ : ∃ L, L = 5 * (Φ + Φ') * E ^ 2 / a ^ 2 := ⟨_, rfl⟩
  have hLip : ∀ y z, a ≤ y → a ≤ z →
      |edgeSmoothKernel φ E u y - edgeSmoothKernel φ E u z| ≤ L * |y - z| := by
    intro y z hy hz; rw [hL_def]; exact abs_edgeSmoothKernel_sub_le hφ (by linarith) ha0 hy hz
  have hL0 : 0 ≤ L := by rw [hL_def]; positivity
  have hosc : ∀ p, a ≤ p → ∀ y, p ≤ y → y ≤ p + W →
      |edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z| ≤ L * W := by
    intro p hp y hy1 hy2
    have hint : IntervalIntegrable (edgeSmoothKernel φ E u) volume p (p + W) :=
      hκint p (p + W) (ha0.trans_le hp) (by linarith)
    have e1 : edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z
        = W⁻¹ * ∫ z in p..p + W, (edgeSmoothKernel φ E u y - edgeSmoothKernel φ E u z) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hW0.ne', one_mul]
    have hz' : ∀ z ∈ Set.uIoc p (p + W), ‖edgeSmoothKernel φ E u y - edgeSmoothKernel φ E u z‖ ≤ L * W := by
      intro z hz
      rw [uIoc_of_le (by linarith)] at hz
      rw [Real.norm_eq_abs]
      calc |edgeSmoothKernel φ E u y - edgeSmoothKernel φ E u z| ≤ L * |y - z| :=
            hLip y z (hp.trans hy1) (by linarith [hz.1])
        _ ≤ L * W := by
            gcongr
            rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
    have e2 := intervalIntegral.norm_integral_le_of_norm_le_const hz'
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hW0] at e2
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hW0)]
    calc W⁻¹ * |∫ z in p..p + W, (edgeSmoothKernel φ E u y - edgeSmoothKernel φ E u z)|
        ≤ W⁻¹ * (L * W * W) := by gcongr
      _ = L * W := by field_simp
  have hRb : ∀ p, a ≤ p → p + W ≤ cE →
      |∫ y in p..p + W, F (edgeU y) *
          (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z)|
        ≤ M * (L * W) * W := by
    intro p hp hpc
    have hz' : ∀ y ∈ Set.uIoc p (p + W), ‖F (edgeU y) *
        (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z)‖ ≤ M * (L * W) := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hGM y (by linarith [hy.1]) (by linarith [hy.2]))
        (hosc p hp y hy.1.le hy.2) (abs_nonneg _) hM
    have := intervalIntegral.norm_integral_le_of_norm_le_const hz'
    rwa [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hW0] at this
  have hdec : ∀ p, a ≤ p → p + W ≤ cE →
      ∫ y in p..p + W, F (edgeU y) * edgeSmoothKernel φ E u y =
        (∫ y in p..p + W, edgeSmoothKernel φ E u y) * windowAvg F W p +
        ∫ y in p..p + W, F (edgeU y) *
          (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z) := by
    intro p hp hpc
    have hG := hGint p (p + W) hp (by linarith) hpc
    have hGκ := hGκint p (p + W) hp (by linarith) hpc
    have e : ∫ y in p..p + W, F (edgeU y) *
          (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z)
        = (∫ y in p..p + W, F (edgeU y) * edgeSmoothKernel φ E u y)
          - (∫ y in p..p + W, F (edgeU y)) * (W⁻¹ * ∫ z in p..p + W, edgeSmoothKernel φ E u z) := by
      simp only [mul_sub]
      rw [intervalIntegral.integral_sub hGκ (hG.mul_const _), intervalIntegral.integral_mul_const]
    rw [e, windowAvg]
    ring
  -- assemble
  have hmain : RankAverage.smoothAvg φ η F u - T =
      ∑ k ∈ Finset.range J, (∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y) *
          (windowAvg F W (a + k * W) - T) +
      ∑ k ∈ Finset.range J, ∫ y in (a + k * W)..(a + k * W + W), F (edgeU y) *
          (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u z) := by
    rw [hFbar, Finset.sum_congr rfl (fun (k : ℕ) hk => hdec (a + k * W) (hk1 k) (hk2 k hk)),
      Finset.sum_add_distrib]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hone]
    ring
  have hb1 : |∑ k ∈ Finset.range J, (∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y) *
      (windowAvg F W (a + k * W) - T)| ≤ ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range J, |(∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y) *
          (windowAvg F W (a + k * W) - T)|
        ≤ ∑ k ∈ Finset.range J, (∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y) * ε := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hc0 : 0 ≤ ∫ y in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u y :=
            intervalIntegral.integral_nonneg (by linarith)
              (fun y hy => hκnn y (by linarith [hy.1, hk1 k]))
          rw [abs_mul, abs_of_nonneg hc0]
          exact mul_le_mul_of_nonneg_left
            (hwin _ (by linarith [hk1 k]) (hVclose _ (hk1 k) (by linarith [hk2 k hk]))) hc0
      _ = ε := by rw [← Finset.sum_mul, hone, one_mul]
  have hb2 : |∑ k ∈ Finset.range J, ∫ y in (a + k * W)..(a + k * W + W), F (edgeU y) *
      (edgeSmoothKernel φ E u y - W⁻¹ * ∫ z in (a + k * W)..(a + k * W + W), edgeSmoothKernel φ E u z)|
        ≤ J * (M * (L * W) * W) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Finset.range J, M * (L * W) * W :=
          Finset.sum_le_sum (fun k hk => hRb _ (hk1 k) (hk2 k hk))
      _ = J * (M * (L * W) * W) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfin : (J : ℝ) * (M * (L * W) * W) ≤ 100 * (Φ + Φ') * M / (w ^ 2 * W) := by
    rw [hL_def]
    exact superpose_arith (by positivity) hM hw0 hEw hW0 hWW hY0 ha_ge (by linarith)
  rw [hmain]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ε + J * (M * (L * W) * W) := add_le_add hb1 hb2
    _ ≤ _ := by linarith [hfin]


/-- The rank edge above `y` is within one cell, `≤ 2 (2y/3)^{-1/2}`, of `y`. -/
theorem rankEdge_edgeRank_sub_le {y : ℝ} (hy : 3 ≤ y) :
    0 ≤ rankEdge (edgeRank y) - y ∧ rankEdge (edgeRank y) - y ≤ 2 * (2 * y / 3) ^ (-(1 : ℝ) / 2) := by
  set u : ℝ := 2 * y / 3 with hu_def
  have hu : 2 ≤ u := by rw [hu_def]; linarith
  have hu0 : 0 < u := by linarith
  have hyu : y = (3 / 2) * u := by rw [hu_def]; ring
  set x : ℝ := u ^ ((3 : ℝ) / 2) with hx_def
  have hx0 : 0 ≤ x := by positivity
  set L : ℕ := ⌊x⌋₊ with hL_def
  have hLx : (L : ℝ) ≤ x := Nat.floor_le hx0
  have hxL : x < (L : ℝ) + 1 := Nat.lt_floor_add_one x
  have hL0 : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
  set a : ℝ := ((L : ℝ) + 1) ^ ((1 : ℝ) / 3) with ha_def
  set b : ℝ := u ^ ((1 : ℝ) / 2) with hb_def
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 < b := by positivity
  have ha3 : a ^ 3 = (L : ℝ) + 1 := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have ha2 : a ^ 2 = ((L : ℝ) + 1) ^ ((2 : ℝ) / 3) := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hb3 : b ^ 3 = x := by
    rw [hb_def, hx_def, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have hb2 : b ^ 2 = u := by
    rw [hb_def, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have hneg : u ^ (-(1 : ℝ) / 2) = b⁻¹ := by
    rw [hb_def, neg_div, Real.rpow_neg hu0.le]
  have hedge : rankEdge (edgeRank y) = (3 / 2) * a ^ 2 := by
    rw [ha2]; rfl
  have hab : b < a := lt_of_pow_lt_pow_left₀ 3 ha0 (by rw [ha3, hb3]; exact hxL)
  have hd : a ^ 3 - b ^ 3 ≤ 1 := by rw [ha3, hb3]; linarith
  have hdiff : rankEdge (edgeRank y) - y = 3 / 2 * (a ^ 2 - b ^ 2) := by
    rw [hedge, hb2, hyu]; ring
  rw [hdiff, hneg]
  have hS : 0 < a ^ 2 + a * b + b ^ 2 := by positivity
  have h2 : (a ^ 2 - b ^ 2) * b * (a ^ 2 + a * b + b ^ 2) ≤ 1 * (a ^ 2 + a * b + b ^ 2) := by
    calc (a ^ 2 - b ^ 2) * b * (a ^ 2 + a * b + b ^ 2) = b * ((a + b) * (a ^ 3 - b ^ 3)) := by ring
      _ ≤ b * ((a + b) * 1) := by gcongr
      _ ≤ 1 * (a ^ 2 + a * b + b ^ 2) := by nlinarith
  have key : (a ^ 2 - b ^ 2) * b ≤ 1 := le_of_mul_le_mul_right h2 hS
  constructor
  · nlinarith
  · rw [show (2 : ℝ) * b⁻¹ = 2 / b by ring, le_div_iff₀ hb0]
    nlinarith

/-- The staircase error is below `2^{-k}` at the prime scale: if `2y₀/3 ≥ 2^{(8k)^3 - 2}`. -/
theorem stair_error_le {k : ℕ} (hk : 1 ≤ k) {y₀ : ℝ} (hy₀ : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * y₀ / 3) :
    (2 * k * 2 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
  set u : ℝ := 2 * y₀ / 3 with hu
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hy₀
  have hk2 : k ^ 2 ≤ 2 ^ (2 * k) := by
    have hk' : k < 2 ^ k := Nat.lt_two_pow_self
    calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hk'.le 2
      _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hexp : 6 * k + 4 ≤ (8 * k) ^ 3 - 2 := by
    have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
    have h2 : 512 * k ≤ (8 * k) ^ 3 := by
      calc 512 * k ≤ 512 * k ^ 3 := by omega
        _ = (8 * k) ^ 3 := by ring
    generalize (8 * k) ^ 3 = M at h2 ⊢
    omega
  have hnat : 16 * k ^ 2 * 2 ^ (4 * k) ≤ 2 ^ ((8 * k) ^ 3 - 2) := by
    calc 16 * k ^ 2 * 2 ^ (4 * k) ≤ 16 * 2 ^ (2 * k) * 2 ^ (4 * k) := by gcongr
      _ = 2 ^ (6 * k + 4) := by ring
      _ ≤ 2 ^ ((8 * k) ^ 3 - 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have hreal : (16 * (k : ℝ) ^ 2 * 2 ^ (4 * k) : ℝ) ≤ 2 ^ ((8 * k) ^ 3 - 2) := by
    exact_mod_cast hnat
  have hsq : ((4 : ℝ) * k * 2 ^ k * 2 ^ k) ^ 2 ≤ u := by
    calc ((4 : ℝ) * k * 2 ^ k * 2 ^ k) ^ 2 = 16 * (k : ℝ) ^ 2 * 2 ^ (4 * k) := by ring
      _ ≤ 2 ^ ((8 * k) ^ 3 - 2) := hreal
      _ ≤ u := hy₀
  have hs0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hs : (4 : ℝ) * k * 2 ^ k * 2 ^ k ≤ Real.sqrt u := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  have hp0 : (0 : ℝ) < 2 ^ k := by positivity
  rw [neg_div, Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  rw [show (2 * (k : ℝ) * 2 ^ k) * (2 * (Real.sqrt u)⁻¹) = (4 * k * 2 ^ k) / Real.sqrt u by ring,
    inv_eq_one_div, div_le_div_iff₀ hs0 hp0]
  linarith


/-- `‖e^{ia} - e^{ib}‖ ≤ |a - b|`. -/
lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    rw [show Complex.I * (b : ℂ) + Complex.I * ((a : ℂ) - b) = Complex.I * a by ring]
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

/-- On the prime window, `0 ≤ ω_p ≤ 2^k`. -/
lemma omega_nonneg_le {k p : ℕ} (hp : p ∈ PrimeNoise.primeWindow k) :
    0 ≤ PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p ∧
      PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p ≤ 2 ^ k := by
  obtain ⟨-, hQp, hpe⟩ := PrimeNoise.mem_primeWindow hp
  have hQ : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  have hQp' : (2 : ℝ) ^ ((8 * k) ^ 2) < p := by exact_mod_cast hQp
  have h1 : 1 ≤ (p : ℝ) / 2 ^ ((8 * k) ^ 2) := by rw [le_div_iff₀ hQ]; linarith
  have h2 : (p : ℝ) / 2 ^ ((8 * k) ^ 2) ≤ Real.exp 1 := by rw [div_le_iff₀ hQ]; exact hpe
  have hl0 : 0 ≤ Real.log ((p : ℝ) / 2 ^ ((8 * k) ^ 2)) := Real.log_nonneg h1
  have hl1 : Real.log ((p : ℝ) / 2 ^ ((8 * k) ^ 2)) ≤ 1 := by
    calc _ ≤ Real.log (Real.exp 1) := Real.log_le_log (by linarith) h2
      _ = 1 := Real.log_exp 1
  unfold PrimeNoise.omega
  exact ⟨mul_nonneg (by positivity) hl0, mul_le_of_le_one_right (by positivity) hl1⟩

/-- The frequency of a character of degree `≤ 2k` on the prime window is at most `2k 2^k`. -/
lemma abs_freq_le {k : ℕ} {ν : ℕ → ℤ}
    (hdeg : ∑ p ∈ PrimeNoise.primeWindow k, (ν p).natAbs ≤ 2 * k) :
    |PrimeNoise.freq (2 ^ k) (2 ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) ν| ≤
      2 * k * 2 ^ k := by
  unfold PrimeNoise.freq
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ PrimeNoise.primeWindow k, |(ν p : ℝ) * PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p|
        ≤ ∑ p ∈ PrimeNoise.primeWindow k, ((ν p).natAbs : ℝ) * 2 ^ k := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
        obtain ⟨h0, h1⟩ := omega_nonneg_le hp
        rw [abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = ((∑ p ∈ PrimeNoise.primeWindow k, (ν p).natAbs : ℕ) : ℝ) * 2 ^ k := by
        rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ ((2 * k : ℕ) : ℝ) * 2 ^ k := by gcongr
    _ = 2 * k * 2 ^ k := by push_cast; ring

/-- A phase polynomial is bounded by the sum of the moduli of its coefficients. -/
lemma norm_phasePoly_le {S : Finset ℕ} (T : Finset ℕ) (c : ℕ → ℂ) (ν : ℕ → ℕ → ℤ)
    (θ : S → ℝ) : ‖PrimeNoise.phasePoly T c ν θ‖ ≤ ∑ j ∈ T, ‖c j‖ := by
  unfold PrimeNoise.phasePoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- The phase polynomial at the phases `θ_p = ω_p t` is continuous in `t`. -/
lemma continuous_phasePoly_omega (k : ℕ) (T : Finset ℕ) (c : ℕ → ℂ) (ν : ℕ → ℕ → ℤ) :
    Continuous fun t : ℝ => PrimeNoise.phasePoly (S := PrimeNoise.primeWindow k) T c ν
      (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * t) := by
  unfold PrimeNoise.phasePoly
  fun_prop

/-- **Lipschitz bound** for the phase polynomial along the ray `θ_p = ω_p t`. -/
lemma norm_phasePoly_omega_sub_le {k : ℕ} {T : Finset ℕ} {c : ℕ → ℂ} {ν : ℕ → ℕ → ℤ}
    (hdeg : ∀ j ∈ T, ∑ p ∈ PrimeNoise.primeWindow k, (ν j p).natAbs ≤ 2 * k) (s t : ℝ) :
    ‖PrimeNoise.phasePoly (S := PrimeNoise.primeWindow k) T c ν
        (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * s) -
      PrimeNoise.phasePoly (S := PrimeNoise.primeWindow k) T c ν
        (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * t)‖ ≤
      (∑ j ∈ T, ‖c j‖) * (2 * k * 2 ^ k) * |s - t| := by
  unfold PrimeNoise.phasePoly
  simp_rw [PrimeNoise.phase_at_rank]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← mul_sub, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_exp_I_sub_exp_I_le _ _).trans ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_freq_le (hdeg j hj)) (abs_nonneg _)

lemma measurable_edgeRank : Measurable edgeRank := by
  unfold edgeRank
  exact Measurable.nat_floor (by fun_prop)

/-- **Staircase vs continuous rank average** (first-order Euler–Maclaurin): replacing the phases
`ω_p y'` by the phases of the rank edges `ω_p y_{L+1}` changes the window average of a phase
polynomial of degree `≤ 2k` by at most `(∑|c_j|) · 2k 2^k · 2 (2y₀/3)^{-1/2}`. -/
theorem norm_rankStairPoly_sub_rankAvgPoly_le {k : ℕ} {T : Finset ℕ} {c : ℕ → ℂ}
    {ν : ℕ → ℕ → ℤ} (hdeg : ∀ j ∈ T, ∑ p ∈ PrimeNoise.primeWindow k, (ν j p).natAbs ≤ 2 * k)
    {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀) :
    ‖rankStairPoly k T c ν y y₀ - rankAvgPoly k T c ν y y₀‖ ≤
      (∑ j ∈ T, ‖c j‖) * (2 * k * 2 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) := by
  set F : ℝ → ℂ := fun t => PrimeNoise.phasePoly (S := PrimeNoise.primeWindow k) T c ν
    (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * t) with hF
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hle : y₀ ≤ y₀ + Real.sqrt y := by linarith
  have hstair : rankStairPoly k T c ν y y₀ =
      (Real.sqrt y : ℂ)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y, F (rankEdge (edgeRank y')) := rfl
  have havg : rankAvgPoly k T c ν y y₀ =
      (Real.sqrt y : ℂ)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y, F y' := rfl
  have hFc : Continuous F := continuous_phasePoly_omega k T c ν
  have hFb : ∀ t, ‖F t‖ ≤ ∑ j ∈ T, ‖c j‖ := fun t => norm_phasePoly_le _ _ _ _
  have hmeas : Measurable fun y' => F (rankEdge (edgeRank y')) :=
    (measurable_from_nat (f := fun L => F (rankEdge L))).comp measurable_edgeRank
  have hint1 : IntervalIntegrable (fun y' => F (rankEdge (edgeRank y'))) volume y₀
      (y₀ + Real.sqrt y) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable
      (∑ j ∈ T, ‖c j‖) (ae_of_all _ fun t => hFb _)
  have hint2 : IntervalIntegrable (fun y' => F y') volume y₀ (y₀ + Real.sqrt y) :=
    hFc.intervalIntegrable _ _
  rw [hstair, havg, ← mul_sub, ← intervalIntegral.integral_sub hint1 hint2, norm_mul]
  set C : ℝ := (∑ j ∈ T, ‖c j‖) * (2 * k * 2 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) with hC
  have hbound : ∀ y' ∈ Set.uIoc y₀ (y₀ + Real.sqrt y),
      ‖F (rankEdge (edgeRank y')) - F y'‖ ≤ C := by
    intro y' hy'
    rw [Set.uIoc_of_le hle] at hy'
    have hy'3 : 3 ≤ y' := by linarith [hy'.1]
    obtain ⟨hlo, hhi⟩ := rankEdge_edgeRank_sub_le hy'3
    have hmono : (2 * y' / 3) ^ (-(1 : ℝ) / 2) ≤ (2 * y₀ / 3) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hy'.1]) (by norm_num)
    refine (norm_phasePoly_omega_sub_le hdeg _ _).trans ?_
    rw [hC, abs_of_nonneg hlo]
    refine mul_le_mul_of_nonneg_left (hhi.trans (by linarith)) ?_
    positivity
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [show y₀ + Real.sqrt y - y₀ = Real.sqrt y by ring, abs_of_pos hsq] at hI
  have hnorm : ‖((Real.sqrt y : ℝ) : ℂ)⁻¹‖ = (Real.sqrt y)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsq.le]
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hsq.le)).trans (le_of_eq ?_)
  field_simp


/-- `edgeY` inverts `edgeU` on `y > 0`. -/
theorem edgeY_edgeU {y : ℝ} (hy : 0 < y) : edgeY (edgeU y) = y := by
  unfold edgeY edgeU
  rw [← Real.rpow_mul (by norm_num),
    show 3 / 2 * Real.logb 2 (2 * y / 3) * (2 / 3) = Real.logb 2 (2 * y / 3) by ring,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  ring

/-- A rank window of the smooth window at the prime scale `k` starts beyond `y = 3` and at
`2y₀/3 ≥ 2^{(8k)^3 - 2}`. -/
theorem window_bounds {u y₀ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hy₀ : 0 < y₀)
    (hu : |edgeU y₀ - u| ≤ 1) (h1 : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ edgeY u) :
    3 ≤ y₀ ∧ (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * y₀ / 3 := by
  have hlow : edgeY (u - 1) ≤ y₀ := by
    rw [← edgeY_edgeU hy₀]
    exact edgeY_le_edgeY (by linarith [(abs_le.1 hu).1])
  have hY1 : edgeY (u - 1) = edgeY u * Real.exp (2 * Real.log 2 / 3 * (-1)) := by
    rw [sub_eq_add_neg, edgeY_add]
  have he : (1 / 2 : ℝ) ≤ Real.exp (2 * Real.log 2 / 3 * (-1)) := by
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [← h2]
    exact Real.exp_le_exp.2 (by have := Real.log_pos one_lt_two; linarith)
  have h2 : 2 ≤ (8 * k) ^ 3 := by
    have : 8 ≤ 8 * k := by omega
    calc 2 ≤ 8 ^ 3 := by norm_num
      _ ≤ (8 * k) ^ 3 := Nat.pow_le_pow_left this 3
  have hpow : (2 : ℝ) ^ ((8 * k) ^ 3) = 4 * (2 : ℝ) ^ ((8 * k) ^ 3 - 2) := by
    rw [show (8 * k) ^ 3 = ((8 * k) ^ 3 - 2) + 2 from (Nat.sub_add_cancel h2).symm, pow_add]
    norm_num
    ring
  have hP : (2 : ℝ) ≤ (2 : ℝ) ^ ((8 * k) ^ 3 - 2) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((8 * k) ^ 3 - 2) := pow_le_pow_right₀ (by norm_num) (by
          have : 3 ≤ (8 * k) ^ 3 := by
            have : 8 ≤ 8 * k := by omega
            calc 3 ≤ 8 ^ 3 := by norm_num
              _ ≤ (8 * k) ^ 3 := Nat.pow_le_pow_left this 3
          omega)
  have hY0 : 0 ≤ edgeY u := (edgeY_pos u).le
  have hy₀' : 2 * (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ y₀ := by
    have : edgeY u * (1 / 2) ≤ edgeY (u - 1) := by
      rw [hY1]; exact mul_le_mul_of_nonneg_left he hY0
    nlinarith
  constructor <;> nlinarith

end EdgeWindow

namespace TridiagonalInputs

variable {φ : ℝ → ℝ} {η : ℝ} {F m : ℝ → ℝ}

/-- **The tridiagonal error budget, one rank window** (end of §4.2): from the constituents
(a) `airy`, (b) `localize` (per rank window), `pnt`, the degree and coefficient bounds of `P_u`,
together with the proved steps "staircase phases = continuous phases"
(`EdgeWindow.norm_rankStairPoly_sub_rankAvgPoly_le`, `EdgeWindow.stair_error_le`), "rank average
= uniform-phase average up to `Q^{-m}`" (`PrimeNoise.rank_average_eq_phase_average`) and "the
pruned fraction is `≤ 3 · 2^{-m}`" (`prunedFraction_le`), the average over every rank window
`(y₀, y₀ + √y]` of the smooth window is the Airy moment up to `u^A 2^{-m/2}` (the `√ε` of the
corrected localization step). -/
theorem window_average (hT : TridiagonalInputs φ η F m) (hPNT : Literature.PNTExplicitExponent) :
    ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ k : ℕ, 1 ≤ k →
      (2 : ℝ) ^ ((8 * k) ^ 3) ≤ edgeY u → edgeY u < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3) →
      ∀ y₀ : ℝ, 0 < y₀ → |EdgeWindow.edgeU y₀ - u| ≤ 1 →
      |EdgeWindow.windowAvg F (Real.sqrt (edgeY u)) y₀ - m u| ≤
        K * (1 + u) ^ A * Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) := by
  obtain ⟨Kp, hKp⟩ := hPNT
  obtain ⟨k₀, hk₀⟩ := exists_pnt_correction_le Kp
  obtain ⟨hCpos, hC32⟩ := hT.threshold
  obtain ⟨K₁, A₁, U₁, hcoef⟩ := hT.coeffs
  obtain ⟨K₂, A₂, U₂, hloc⟩ := hT.localize
  obtain ⟨K₃, A₃, U₃, hairy⟩ := hT.airy
  set A := |A₁| + 2 * |A₂| + |A₃| with hA
  refine ⟨2 * |K₂| + 6 * K₂ ^ 2 + 2 * |K₁| + |K₃|, A,
    max (max (max U₁ U₂) U₃) ((3 / 2) * (8 * (((max k₀ 4 : ℕ) : ℝ) + 1)) ^ 3),
    fun u hu k hk1 h1 h2 y₀ hy₀ hy₀u => ?_⟩
  have hu1 : U₁ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    |>.trans hu
  have hu2 : U₂ ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    |>.trans hu
  have hu3 : U₃ ≤ u := le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hu
  have hkbig := le_edgeScale (max k₀ 4) (le_trans (le_max_right _ _) hu) h1 h2
  have hk4 : 4 ≤ k := le_trans (le_max_right _ _) hkbig
  have hkk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hkbig
  have hscale : IsEdgeScale u k := ⟨hk1, h1, h2⟩
  set e := (2 : ℝ) ^ (-(k : ℝ)) with he
  have he0 : 0 < e := by positivity
  have hu0 : 0 ≤ u :=
    le_trans (by positivity : (0 : ℝ) ≤ (3 / 2) * (8 * (((max k₀ 4 : ℕ) : ℝ) + 1)) ^ 3)
      (le_trans (le_max_right _ _) hu)
  set X := 1 + u with hX
  have hX1 : 1 ≤ X := by linarith
  have hpowA : ∀ a : ℝ, |a| ≤ A → X ^ a ≤ X ^ A := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 ((le_abs_self a).trans ha)
  -- localization
  obtain ⟨xs, hcard, hlocu⟩ := hloc u hu2 k hscale y₀ hy₀ hy₀u
  have hpf : ∑ x₀ ∈ xs, prunedFraction k hT.C (edgeY u) y₀ x₀ ≤ xs.card * (3 * e) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x₀ _ =>
      prunedFraction_le hKp hCpos hC32 hk4 (hk₀ k hkk₀) h1 _ _
  have hX2 : 0 ≤ X ^ A₂ := by positivity
  set sq := Real.sqrt e with hsq
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have he1 : e ≤ 1 := by
    rw [he]; exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
  have hesq : e ≤ sq := by
    have h := Real.sq_sqrt he0.le
    rw [← hsq] at h
    nlinarith [Real.sqrt_le_one.2 he1]
  set ρ := ∑ x₀ ∈ xs, prunedFraction k hT.C (edgeY u) y₀ x₀ with hρ
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  set Kc := 3 * (|K₂| * X ^ A₂) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hρKc : ρ ≤ Kc * e := by
    refine hpf.trans ?_
    have : (xs.card : ℝ) ≤ |K₂| * X ^ A₂ :=
      hcard.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX2)
    rw [hKc]; nlinarith
  have hsqrtρ : Real.sqrt ρ ≤ (1 + Kc) * sq := by
    calc Real.sqrt ρ ≤ Real.sqrt (Kc * e) := Real.sqrt_le_sqrt hρKc
      _ = Real.sqrt Kc * sq := Real.sqrt_mul hKc0 e
      _ ≤ (1 + Kc) * sq := by
          refine mul_le_mul_of_nonneg_right ?_ hsq0
          have h := Real.sq_sqrt hKc0
          nlinarith [Real.sqrt_nonneg Kc, sq_nonneg (Real.sqrt Kc - 1)]
  have hE1 : |EdgeWindow.windowAvg F (Real.sqrt (edgeY u)) y₀ -
      (EdgeWindow.rankStairPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re| ≤
      (2 * |K₂| * X ^ A₂ + 6 * K₂ ^ 2 * (X ^ A₂) ^ 2) * sq := by
    refine hlocu.trans ?_
    have hs0 : 0 ≤ e + ρ + Real.sqrt ρ := by positivity
    have hK2 : 0 ≤ |K₂| * X ^ A₂ := by positivity
    calc K₂ * X ^ A₂ * (e + ρ + Real.sqrt ρ)
        ≤ |K₂| * X ^ A₂ * (e + ρ + Real.sqrt ρ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hX2) hs0
      _ ≤ |K₂| * X ^ A₂ * (sq + Kc * sq + (1 + Kc) * sq) := by
          refine mul_le_mul_of_nonneg_left ?_ hK2
          have : Kc * e ≤ Kc * sq := mul_le_mul_of_nonneg_left hesq hKc0
          linarith
      _ = (2 * |K₂| * X ^ A₂ + 6 * K₂ ^ 2 * (X ^ A₂) ^ 2) * sq := by
          rw [hKc, show K₂ ^ 2 = |K₂| ^ 2 from (sq_abs K₂).symm]; ring
  -- rank average versus uniform phases
  have hS : ∀ p ∈ PrimeNoise.primeWindow k, p.Prime := fun p hp =>
    (Finset.mem_filter.1 hp).2
  have hSQ : ∀ p ∈ PrimeNoise.primeWindow k,
      2 ^ ((8 * k) ^ 2) < p ∧ (p : ℝ) ≤ Real.exp 1 * 2 ^ ((8 * k) ^ 2) := fun p hp => by
    have h := (Finset.mem_filter.1 hp).1
    rw [Finset.mem_Ioc] at h
    refine ⟨h.1, ?_⟩
    have := (Nat.le_floor_iff (by positivity)).1 h.2
    exact this
  have hE2raw := PrimeNoise.rank_average_eq_phase_average hk1 h1 hS hSQ (hT.T u) (hT.c u)
    (hT.ν u) (hT.degree u k hscale) y₀
  have hQ : (((2 : ℝ) ^ ((8 * k) ^ 2)) ^ k * 2 ^ k)⁻¹ ≤ e := by
    rw [he, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    apply inv_anti₀ (by positivity)
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ ((8 * k) ^ 2)) ^ k := one_le_pow₀ (one_le_pow₀ one_le_two)
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
  have hcoefu := hcoef u hu1
  have hE2 : |(rankAvgPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re -
      (phaseAvgPoly k (hT.T u) (hT.c u) (hT.ν u)).re| ≤ |K₁| * X ^ A₁ * e := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (hE2raw.trans ?_)
    have hs0 : 0 ≤ ∑ j ∈ hT.T u, ‖hT.c u j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc (∑ j ∈ hT.T u, ‖hT.c u j‖) * (((2 : ℝ) ^ ((8 * k) ^ 2)) ^ k * 2 ^ k)⁻¹
        ≤ (|K₁| * X ^ A₁) * e := by
          refine mul_le_mul (hcoefu.trans ?_) hQ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |K₁| * X ^ A₁ * e := rfl
  -- staircase phases versus continuous phases
  have hyb := EdgeWindow.window_bounds hk1 hy₀ hy₀u h1
  have hstair := EdgeWindow.norm_rankStairPoly_sub_rankAvgPoly_le (c := hT.c u)
    (hT.degree u k hscale)
    (EdgeWindow.edgeY_pos u) hyb.1
  have hstair2 := EdgeWindow.stair_error_le hk1 hyb.2
  have hEs : |(EdgeWindow.rankStairPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re -
      (rankAvgPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re| ≤ |K₁| * X ^ A₁ * sq := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (hstair.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul (hcoefu.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
      (hstair2.trans hesq) (by positivity) (by positivity)
  -- uniform phases versus Airy
  have hE3 : |(phaseAvgPoly k (hT.T u) (hT.c u) (hT.ν u)).re - m u| ≤ |K₃| * X ^ A₃ * sq :=
    (hairy u hu3 k hscale).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hesq he0.le
        (by positivity))
  have hE2' : |(rankAvgPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re -
      (phaseAvgPoly k (hT.T u) (hT.c u) (hT.ν u)).re| ≤ |K₁| * X ^ A₁ * sq :=
    hE2.trans (mul_le_mul_of_nonneg_left hesq (by positivity))
  -- combine
  have hA2 : (X ^ A₂) ^ 2 ≤ X ^ A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact hpowA _ (by rw [abs_mul]; push_cast; rw [abs_two]; linarith [abs_nonneg A₁, abs_nonneg A₃])
  have hA1 := hpowA A₁ (by linarith [abs_nonneg A₂, abs_nonneg A₃])
  have hA2' := hpowA A₂ (by linarith [abs_nonneg A₁, abs_nonneg A₃, abs_nonneg A₂])
  have hA3 := hpowA A₃ (by linarith [abs_nonneg A₁, abs_nonneg A₂])
  calc |EdgeWindow.windowAvg F (Real.sqrt (edgeY u)) y₀ - m u|
      ≤ |EdgeWindow.windowAvg F (Real.sqrt (edgeY u)) y₀ -
          (EdgeWindow.rankStairPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re| +
        |(EdgeWindow.rankStairPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re -
          (rankAvgPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re| +
        |(rankAvgPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re -
          (phaseAvgPoly k (hT.T u) (hT.c u) (hT.ν u)).re| +
        |(phaseAvgPoly k (hT.T u) (hT.c u) (hT.ν u)).re - m u| := by
          have h1 := abs_sub_le (EdgeWindow.windowAvg F (Real.sqrt (edgeY u)) y₀)
            (EdgeWindow.rankStairPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re (m u)
          have h2 := abs_sub_le
            (EdgeWindow.rankStairPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re
            (rankAvgPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re (m u)
          have h3 := abs_sub_le (rankAvgPoly k (hT.T u) (hT.c u) (hT.ν u) (edgeY u) y₀).re
            (phaseAvgPoly k (hT.T u) (hT.c u) (hT.ν u)).re (m u)
          linarith
    _ ≤ (2 * |K₂| * X ^ A₂ + 6 * K₂ ^ 2 * (X ^ A₂) ^ 2) * sq + |K₁| * X ^ A₁ * sq +
        |K₁| * X ^ A₁ * sq + |K₃| * X ^ A₃ * sq :=
        add_le_add (add_le_add (add_le_add hE1 hEs) hE2') hE3
    _ ≤ (2 * |K₂| + 6 * K₂ ^ 2 + 2 * |K₁| + |K₃|) * X ^ A * sq := by
        have h0 : 0 ≤ |K₂| := abs_nonneg _
        have h0' : 0 ≤ K₂ ^ 2 := sq_nonneg _
        have h1' : 0 ≤ |K₁| := abs_nonneg _
        have h3' : 0 ≤ |K₃| := abs_nonneg _
        have e1 := mul_le_mul_of_nonneg_left hA2' h0
        have e2 := mul_le_mul_of_nonneg_left hA2 h0'
        have e3 := mul_le_mul_of_nonneg_left hA1 h1'
        have e4 := mul_le_mul_of_nonneg_left hA3 h3'
        have hsum : (2 * |K₂| * X ^ A₂ + 6 * K₂ ^ 2 * (X ^ A₂) ^ 2) + |K₁| * X ^ A₁ +
            |K₁| * X ^ A₁ + |K₃| * X ^ A₃ ≤ (2 * |K₂| + 6 * K₂ ^ 2 + 2 * |K₁| + |K₃|) * X ^ A := by
          linarith
        calc (2 * |K₂| * X ^ A₂ + 6 * K₂ ^ 2 * (X ^ A₂) ^ 2) * sq + |K₁| * X ^ A₁ * sq +
              |K₁| * X ^ A₁ * sq + |K₃| * X ^ A₃ * sq
            = ((2 * |K₂| * X ^ A₂ + 6 * K₂ ^ 2 * (X ^ A₂) ^ 2) + |K₁| * X ^ A₁ +
                |K₁| * X ^ A₁ + |K₃| * X ^ A₃) * sq := by ring
          _ ≤ (2 * |K₂| + 6 * K₂ ^ 2 + 2 * |K₁| + |K₃|) * X ^ A * sq :=
              mul_le_mul_of_nonneg_right hsum hsq0

/-- **The tridiagonal error budget** (end of §4.2): `window_average` on every rank window and the
superposition of the rank windows into the smooth window
(`EdgeWindow.abs_smoothAvg_sub_le_of_windows`):
`|F̄(u) - m_B(u)| ≤ K u^A (2^{-m/2} + e^{-(log 2/3 - 2η) u})`, the second term from
`w^{-2} y^{-1/2}`, `w = e^{-ηu}`, `y = edgeY u` (it decays for `η < (log 2)/6`). -/
theorem smooth_average {φ' : ℝ → ℝ} {Φ Φ' : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hT : TridiagonalInputs φ η F m) (hPNT : Literature.PNTExplicitExponent) :
    ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ k : ℕ, 1 ≤ k →
      (2 : ℝ) ^ ((8 * k) ^ 3) ≤ edgeY u → edgeY u < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3) →
      |RankAverage.smoothAvg φ η F u - m u| ≤
        K * (1 + u) ^ A * (Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) +
          Real.exp (-(Real.log 2 / 3 - 2 * η) * u)) := by
  obtain ⟨K, A, U₀, hwin⟩ := hT.window_average hPNT
  obtain ⟨KF, P, hFg⟩ := hT.growth
  have hΦ : 0 ≤ Φ := (abs_nonneg _).trans (hφ.bound 0)
  have hΦ' : 0 ≤ Φ' := (abs_nonneg _).trans (hφ.deriv_bound 0)
  set B : ℝ := 100 * (Φ + Φ') * |KF| * 2 ^ P with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨|K| + B, max |A| P, max (max U₀ 0) (Real.log 2 / η),
    fun u hu k hk1 h1 h2 => ?_⟩
  have hu0 : 0 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have huU : U₀ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have huη : Real.log 2 / η ≤ u := le_trans (le_max_right _ _) hu
  have hw : Real.exp (-η * u) ≤ 1 / 2 := by
    have hlu : Real.log 2 ≤ η * u := by
      rw [div_le_iff₀ hη] at huη; linarith
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [← h2]
    exact Real.exp_le_exp.2 (by linarith)
  have hY : 64 ≤ edgeY u := by
    refine le_trans ?_ h1
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ ((8 * k) ^ 3) := pow_le_pow_right₀ (by norm_num) (by
          have : 8 ≤ 8 * k := by omega
          calc 6 ≤ 8 ^ 3 := by norm_num
            _ ≤ (8 * k) ^ 3 := Nat.pow_le_pow_left this 3)
  set M : ℝ := |KF| * (2 + u) ^ P with hM
  have hFM : ∀ v, |v - u| ≤ 1 → |F v| ≤ M := by
    intro v hv
    refine (hFg v).trans ?_
    have hv' : 1 + |v| ≤ 2 + u := by
      have := abs_le.1 hv
      have : |v| ≤ u + 1 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    calc KF * (1 + |v|) ^ P ≤ |KF| * (1 + |v|) ^ P :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |KF| * (2 + u) ^ P :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv' P) (abs_nonneg _)
  have h := EdgeWindow.abs_smoothAvg_sub_le_of_windows hφ hT.meas hw hY hFM
    (fun y₀ hy₀ hy₀u => hwin u huU k hk1 h1 h2 y₀ hy₀ hy₀u)
  -- the superposition error
  set c : ℝ := Real.log 2 / 3 - 2 * η with hc
  have hden : Real.exp (c * u) ≤ Real.exp (-η * u) ^ 2 * Real.sqrt (edgeY u) := by
    have hsq : Real.exp (Real.log 2 / 3 * u) ≤ Real.sqrt (edgeY u) := by
      rw [EdgeWindow.edgeY_eq_exp]
      have h3 : Real.sqrt (Real.exp (2 * Real.log 2 / 3 * u)) = Real.exp (Real.log 2 / 3 * u) := by
        rw [show 2 * Real.log 2 / 3 * u = Real.log 2 / 3 * u + Real.log 2 / 3 * u by ring,
          Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
      rw [← h3]
      exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
    have h4 : Real.exp (c * u) = Real.exp (-η * u) ^ 2 * Real.exp (Real.log 2 / 3 * u) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, hc]; congr 1; ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hM0 : 0 ≤ M := by positivity
  have hMle : M ≤ |KF| * 2 ^ P * (1 + u) ^ (P : ℝ) := by
    rw [hM, Real.rpow_natCast, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) P) (abs_nonneg _)
  have hsecond : 100 * (Φ + Φ') * M / (Real.exp (-η * u) ^ 2 * Real.sqrt (edgeY u)) ≤
      B * (1 + u) ^ (P : ℝ) * Real.exp (-c * u) := by
    have hnum : 0 ≤ 100 * (Φ + Φ') * M := by positivity
    calc 100 * (Φ + Φ') * M / (Real.exp (-η * u) ^ 2 * Real.sqrt (edgeY u))
        ≤ 100 * (Φ + Φ') * M / Real.exp (c * u) :=
          div_le_div_of_nonneg_left hnum (Real.exp_pos _) hden
      _ = 100 * (Φ + Φ') * M * Real.exp (-c * u) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
      _ ≤ 100 * (Φ + Φ') * (|KF| * 2 ^ P * (1 + u) ^ (P : ℝ)) * Real.exp (-c * u) := by
          gcongr
      _ = B * (1 + u) ^ (P : ℝ) * Real.exp (-c * u) := by rw [hB]; ring
  have hX1 : 1 ≤ 1 + u := by linarith
  have hpA : (1 + u) ^ A ≤ (1 + u) ^ (max |A| P) :=
    Real.rpow_le_rpow_of_exponent_le hX1 ((le_abs_self A).trans (le_max_left _ _))
  have hpP : (1 + u) ^ (P : ℝ) ≤ (1 + u) ^ (max |A| P) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (le_max_right _ _)
  have hs0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) := Real.sqrt_nonneg _
  have he0 : 0 ≤ Real.exp (-c * u) := (Real.exp_pos _).le
  have hfirst : K * (1 + u) ^ A * Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) ≤
      |K| * (1 + u) ^ (max |A| P) * Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hpA (abs_nonneg K))) hs0
  have hsecond' : B * (1 + u) ^ (P : ℝ) * Real.exp (-c * u) ≤
      B * (1 + u) ^ (max |A| P) * Real.exp (-c * u) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpP hB0) he0
  have hneg : -(Real.log 2 / 3 - 2 * η) * u = -c * u := by rw [hc]
  rw [hneg]
  have hexpand : (|K| + B) * (1 + u) ^ (max |A| P) *
      (Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) + Real.exp (-c * u)) =
      |K| * (1 + u) ^ (max |A| P) * Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) +
        B * (1 + u) ^ (max |A| P) * Real.exp (-c * u) +
        (|K| * (1 + u) ^ (max |A| P) * Real.exp (-c * u) +
          B * (1 + u) ^ (max |A| P) * Real.sqrt ((2 : ℝ) ^ (-(k : ℝ)))) := by ring
  have hextra : 0 ≤ |K| * (1 + u) ^ (max |A| P) * Real.exp (-c * u) +
      B * (1 + u) ^ (max |A| P) * Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) := by positivity
  rw [hexpand]
  have hwin' := hwin u huU k hk1 h1 h2
  linarith

end TridiagonalInputs

/-- **Main result 3** (§4.1–4.2). For the deterministic tridiagonal matrix eq:Jinfty with the
pruned prime potential, given `TridiagonalInputs` (power bound on thermal products, and the rank
average equal to the Airy moment up to `u^A 2^{-m}` at the prime scale `m`) and the Airy
expansion: (i) `F̄_{B,η}(u) = m_B(u) + O(u^A e^{-c₁ u^{1/3}})` with `c₁ = (log 2/16)(2/3)^{1/3}`
(the display before §4.3, with half the paper's exponent because of the `√ε` in the corrected
localization step; still beyond all orders); (ii) consequently the Mellin transform of the deterministic staircase
has the same poles and residues `f_{B,k} = -Res_{s=k} M_{F_B}` to every order. -/
theorem tridiagonal_mellin_poles {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ')
    (hη : 0 < η) (hη6 : η < Real.log 2 / 6) {F m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ}
    (hT : TridiagonalInputs φ η F m)
    (hPNT : Literature.PNTExplicitExponent) (hA : AiryInputs m n f) :
    (∃ K A U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η F u - m u| ≤
        K * (1 + u) ^ A * Real.exp (-(Real.log 2 / 16 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3)) *
          u ^ ((1 : ℝ) / 3))) ∧
    ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -n →
        mellinOne (fun v => (F v : ℂ)) s =
          -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
        Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  set c₀ := Real.log 2 / 16 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3) with hc₀
  have hc₀0 : 0 < c₀ := by have := Real.log_pos one_lt_two; positivity
  have hc0 : 0 < Real.log 2 / 3 - 2 * η := by linarith
  obtain ⟨K, A, U₀', hph⟩ := hT.smooth_average hφ hη hPNT
  set U₀ : ℝ := max U₀' (max 1 ((c₀ / (Real.log 2 / 3 - 2 * η)) ^ ((3 : ℝ) / 2))) with hU₀
  have hexp : ∀ u, U₀ ≤ u → Real.exp (-(Real.log 2 / 3 - 2 * η) * u) ≤
      Real.exp (-c₀ * u ^ ((1 : ℝ) / 3)) := by
    intro u hu
    set c := Real.log 2 / 3 - 2 * η with hc
    have hu1 : 1 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
    have hu0 : 0 < u := by linarith
    have hcu : (c₀ / c) ^ ((3 : ℝ) / 2) ≤ u :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
    have h23 : c₀ / c ≤ u ^ ((2 : ℝ) / 3) := by
      have := Real.rpow_le_rpow (by positivity) hcu (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rwa [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
        Real.rpow_one] at this
    have h13 : 0 ≤ u ^ ((1 : ℝ) / 3) := by positivity
    have e1 : c * (c₀ / c) = c₀ := by field_simp
    have e2 : c * u ^ ((2 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) = c * u := by
      rw [mul_assoc, ← Real.rpow_add hu0]; norm_num
    have key : c₀ * u ^ ((1 : ℝ) / 3) ≤ c * u := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h23 hc0.le) h13
      rw [e1, e2] at this
      exact this
    exact Real.exp_le_exp.2 (by linarith)
  have hdecay : ∀ u, max U₀ 768 ≤ u →
      |RankAverage.smoothAvg φ η F u - m u| ≤
        3 * |K| * (1 + u) ^ A * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3)) := by
    intro u hu
    have hu768 : 768 ≤ u := le_of_max_le_right hu
    have hu0 : 0 ≤ u := by linarith
    have hy : (2 : ℝ) ^ ((8 * 1) ^ 3) ≤ edgeY u := by
      unfold edgeY
      rw [← Real.rpow_mul (by norm_num)]
      have hX : (2 : ℝ) ^ ((8 * 1) ^ 3) ≤ (2 : ℝ) ^ (u * (2 / 3)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
      exact hX.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    obtain ⟨k, hk1, hky1, hky2⟩ := exists_edgeScale hy
    have hb := hph u (le_trans (le_max_left _ _) (le_of_max_le_left hu)) k hk1 hky1 hky2
    have hex := hexp u (le_of_max_le_left hu)
    have h2k := two_rpow_neg_le_of_edgeScale hu0 hky1 hky2
    have hpos : 0 < (2 : ℝ) ^ (-(k : ℝ)) := by positivity
    have hA0 : 0 ≤ (1 + u) ^ A := by positivity
    have hsqrt : Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) ≤ 2 * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3)) := by
      have h1 : Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) ≤
          Real.sqrt (2 * Real.exp (-(2 * c₀) * u ^ ((1 : ℝ) / 3))) := by
        refine Real.sqrt_le_sqrt (h2k.trans (le_of_eq ?_))
        rw [hc₀]; ring_nf
      have h2 : Real.sqrt (2 * Real.exp (-(2 * c₀) * u ^ ((1 : ℝ) / 3))) =
          Real.sqrt 2 * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3)) := by
        rw [Real.sqrt_mul (by norm_num), ← Real.exp_half]
        congr 2; ring
      have h3 : Real.sqrt 2 ≤ 2 := by
        exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
    have hsq0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) := Real.sqrt_nonneg _
    have hs2 : 0 ≤ Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) +
        Real.exp (-(Real.log 2 / 3 - 2 * η) * u) := by positivity
    calc |RankAverage.smoothAvg φ η F u - m u|
        ≤ K * (1 + u) ^ A * (Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) +
            Real.exp (-(Real.log 2 / 3 - 2 * η) * u)) := hb
      _ ≤ |K| * (1 + u) ^ A * (Real.sqrt ((2 : ℝ) ^ (-(k : ℝ))) +
            Real.exp (-(Real.log 2 / 3 - 2 * η) * u)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) hA0) hs2
      _ ≤ |K| * (1 + u) ^ A * (2 * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3)) +
            Real.exp (-c₀ * u ^ ((1 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_left (add_le_add hsqrt hex) (by positivity)
      _ = 3 * |K| * (1 + u) ^ A * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3)) := by ring
  refine ⟨⟨3 * |K|, A, max U₀ 768, hdecay⟩, ?_⟩
  obtain ⟨KF, P, hFg⟩ := hT.growth
  have hW := hφ.windowHyp hη hT.meas hFg
  have hclose : ∀ N : ℕ, ∃ C U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η F u - m u| ≤ C * u ^ (-(N : ℝ)) := by
    intro N
    obtain ⟨C, hC⟩ := rpow_mul_exp_neg_cbrt_le (A := A) hc₀0 N
    refine ⟨3 * |K| * C, max (max U₀ 768) 1, fun u hu => ?_⟩
    have hu1 : 1 ≤ u := le_of_max_le_right hu
    refine (hdecay u (le_of_max_le_left hu)).trans ?_
    have := hC u hu1
    calc 3 * |K| * (1 + u) ^ A * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3))
        = 3 * |K| * ((1 + u) ^ A * Real.exp (-c₀ * u ^ ((1 : ℝ) / 3))) := by ring
      _ ≤ 3 * |K| * (C * u ^ (-(N : ℝ))) := by gcongr
      _ = 3 * |K| * C * u ^ (-(N : ℝ)) := by ring
  refine ⟨P, fun N => ?_⟩
  obtain ⟨G, hGd, hGM⟩ := mellin_poles_of_windowAvg_close hW hA.expansion hclose N
  exact ⟨G, hGd, fun s hsP hsn => hGM s hsP hsn, residue_of_poles hGd⟩

/-! ## Main result 3 from the white-noise route (§4.2, `WhiteNoiseLimit`) -/

section WhiteNoiseRoute

/-- Reindexing a sum over a `Finset` by `ℕ`. -/
lemma sum_range_card_reindex {J M : Type*} [AddCommMonoid M] (T : Finset J) (g : J → M)
    (G : ℕ → M) (hG : ∀ j (h : j < T.card), G j = g (T.equivFin.symm ⟨j, h⟩)) :
    ∑ j ∈ Finset.range T.card, G j = ∑ x ∈ T, g x := by
  rw [Finset.sum_range, ← Finset.sum_coe_sort T g,
    ← Equiv.sum_comp T.equivFin.symm (fun x : T => g x)]
  exact Finset.sum_congr rfl fun i _ => hG i i.isLt

/-- A polynomial in the phase factors can be indexed by `ℕ` (the index type of
`TridiagonalInputs`). -/
theorem exists_nat_phasePoly {S : Finset ℕ} {f : (S → ℝ) → ℂ} {d : ℕ} {N : ℝ}
    (hf : PrimeNoise.IsPhasePoly S f d N) :
    ∃ (T : Finset ℕ) (c : ℕ → ℂ) (ν : ℕ → ℕ → ℤ),
      (∀ j ∈ T, ∑ p ∈ S, (ν j p).natAbs ≤ d) ∧ ∑ j ∈ T, ‖c j‖ ≤ N ∧
        ∀ θ, f θ = PrimeNoise.phasePoly T c ν θ := by
  classical
  obtain ⟨J, T, c, ν, hd, hN, hf⟩ := hf
  refine ⟨Finset.range T.card,
    fun j => if h : j < T.card then c (T.equivFin.symm ⟨j, h⟩) else 0,
    fun j => if h : j < T.card then ν (T.equivFin.symm ⟨j, h⟩) else 0, ?_, ?_, ?_⟩
  · intro j hj
    have h := Finset.mem_range.1 hj
    simp only [dif_pos h]
    exact hd _ (T.equivFin.symm ⟨j, h⟩).2
  · rw [sum_range_card_reindex T (fun x => ‖c x‖) _ fun j h => by simp only [dif_pos h]]
    exact hN
  · intro θ
    rw [hf θ]
    unfold PrimeNoise.phasePoly
    exact (sum_range_card_reindex T _ _ fun j h => by simp only [dif_pos h]).symm

/-- The prime scale of a centre is unique. -/
theorem isEdgeScale_unique {u : ℝ} {k k' : ℕ} (hk : IsEdgeScale u k) (hk' : IsEdgeScale u k') :
    k = k' := by
  have h1 : ∀ {a b : ℕ}, IsEdgeScale u a → IsEdgeScale u b → a ≤ b := by
    intro a b ha hb
    have hlt : (2 : ℝ) ^ ((8 * a) ^ 3) < (2 : ℝ) ^ ((8 * (b + 1)) ^ 3) :=
      lt_of_le_of_lt ha.2.1 hb.2.2
    have h3 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hlt
    have h2 : 8 * a < 8 * (b + 1) := by
      by_contra hc
      exact absurd h3 (not_lt.2 (Nat.pow_le_pow_left (not_lt.1 hc) 3))
    omega
  exact le_antisymm (h1 hk hk') (h1 hk' hk)

lemma route_le_abs_mul {K X Ai A e : ℝ} (hX : 1 ≤ X) (hA : Ai ≤ A) (he : 0 ≤ e) :
    K * X ^ Ai * e ≤ |K| * X ^ A * e :=
  mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg (by linarith) _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hA) (abs_nonneg K))) he

/-- **The deterministic tridiagonal matrix, with the white-noise route of §4.2.** As
`TridiagonalInputs`, but the polynomial `P_u` is the degree-`d_u` Taylor polynomial of the
thermal product written in the site potentials `a_i(θ) = c_i V₀(y_i)`
(`WhiteNoiseLimit.sitePoly`, with Duhamel coefficients `w_u`: input (I2)), and the `airy` claim
is replaced by the named inputs of `WhiteNoiseLimit.airy_of_route_pow` at quartic growth:
* `wick`: the collision budget of step (2b) (`WhiteNoiseLimit.phase_sub_gauss_sitePoly_le`);
* `gauss_entire`, `gauss_growth`, `gauss_taylor` (input (I4)): the Gaussian average
  `Z_u(v) = E_G 𝔷(v)` is entire, `|Z_u(v)| ≤ K u^A e^{c|v|⁴}` (the local-time exponential
  moments grow like `e^{Cλ²t³}`, so only the quartic form holds), and its Taylor polynomial of
  degree `d_u` is the Gaussian average of `P_u`;
* `white` (input (I5), **a genuine open gap**): `|Re Z_u(1) - m_B(u)| ≤ K u^A 2^{-m}`.
The prime scale is `m = k` (`IsEdgeScale`): `Ω = 2^k`, `Q = 2^{(8k)^2}`, primes
`PrimeNoise.primeWindow k`. The `localize` claim is that of `TridiagonalInputs`, stated for the
rank average of the site polynomial `P_u`. -/
structure TridiagonalRouteInputs (φ : ℝ → ℝ) (η : ℝ) (F : ℝ → ℝ) (m : ℝ → ℝ) where
  /-- The pruning threshold of the potential. -/
  C : ℝ
  threshold : 0 < C ∧ 32 ≤ C ^ 2
  meas : Measurable F
  growth : ∃ K : ℝ, ∃ P : ℕ, ∀ v, |F v| ≤ K * (1 + |v|) ^ P
  /-- Number of sites of the edge region at centre `u`. -/
  L : ℝ → ℕ
  /-- (I2) Duhamel coefficients: `P_u = ∑_{j ≤ d_u} ∑_x w_u(j, x) ∏_r a_{x_r}`. -/
  w : (u : ℝ) → (j : ℕ) → (Fin j → Fin (L u)) → ℝ
  /-- Degree of the Taylor polynomial `P_u` in the coupling. -/
  d : ℝ → ℕ
  /-- (I4) The Gaussian average `v ↦ E_G 𝔷(v)` of the thermal product at coupling `v`. -/
  Z : ℝ → ℂ → ℂ
  /-- A bound on the squared prime amplitudes `α_p²` at scale `k`. -/
  Aamp : ℝ → ℝ
  taylor_degree : ∀ u k, IsEdgeScale u k → k ≤ d u ∧ d u ≤ 2 * k
  /-- The `ℓ¹` size of `P_u` in the phase factors is at most a power of `u`. -/
  site_size : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k →
    WhiteNoiseLimit.siteNorm (PrimeNoise.primeWindow k) (2 ^ k) (w u) (d u) ≤ K * (1 + u) ^ A
  /-- (b) Localization per rank window (the paper's claim, as in
  `TridiagonalInputs.localize`), for the site polynomial `P_u` at the phases of the rank edges. -/
  localize : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k → ∀ y₀ : ℝ, 0 < y₀ →
    |EdgeWindow.edgeU y₀ - u| ≤ 1 → ∃ xs : Finset ℝ,
    (xs.card : ℝ) ≤ K * (1 + u) ^ A ∧
    |EdgeWindow.windowAvg F (Real.sqrt (edgeY u)) y₀ - (Real.sqrt (edgeY u))⁻¹ *
        ∫ y' in y₀..y₀ + Real.sqrt (edgeY u),
          WhiteNoiseLimit.sitePoly (w u) (d u) (CorrelatedDiag.aQ (2 ^ k) (2 ^ ((8 * k) ^ 2))
            (PrimeNoise.primeWindow k)
            (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p *
              EdgeWindow.rankEdge (EdgeWindow.edgeRank y')))| ≤
      K * (1 + u) ^ A * ((2 : ℝ) ^ (-(k : ℝ)) +
        ∑ x₀ ∈ xs, prunedFraction k C (edgeY u) y₀ x₀ +
        Real.sqrt (∑ x₀ ∈ xs, prunedFraction k C (edgeY u) y₀ x₀))
  amp_le : ∀ u k, IsEdgeScale u k → ∀ p : PrimeNoise.primeWindow k,
    PrimeNoise.amp (2 ^ k) p ^ 2 ≤ Aamp u
  /-- Step (2b): the collision budget of the low-degree Wick comparison. -/
  wick : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k →
    ∑ j ∈ Finset.range (d u + 1), ∑ x : Fin j → Fin (L u),
      |w u j x| * WhiteNoiseLimit.wickErr (2 ^ k) (PrimeNoise.primeWindow k) (Aamp u) x ≤
        K * (1 + u) ^ A * (2 : ℝ) ^ (-(k : ℝ))
  /-- (I4) `Z_u` is entire. -/
  gauss_entire : ∀ u, Differentiable ℂ (Z u)
  /-- (I4) Quartic growth `|E_G 𝔷(v)| ≤ K u^A e^{c|v|⁴}`. -/
  gauss_growth : ∃ K A c₄ U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ v : ℂ,
    ‖Z u v‖ ≤ K * (1 + u) ^ A * Real.exp (c₄ * ‖v‖ ^ 4)
  /-- (I4) The Taylor polynomial of `Z_u` is the Gaussian average of `P_u`. -/
  gauss_taylor : ∀ u k, IsEdgeScale u k →
    (∑ j ∈ Finset.range (d u + 1), PrimeNoise.taylorCoeff (Z u) j).re =
      ∫ g, WhiteNoiseLimit.sitePoly (w u) (d u) (fun i => ∑ l, CorrelatedDiag.primeM (2 ^ k)
        (2 ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) (L := L u) i l * g l)
        ∂(CorrelatedDiag.stdGauss (PrimeNoise.primeWindow k × Bool))
  /-- (I5) **Open gap**: the finite-`L` sinc-correlated Gaussian thermal product is the Airy
  moment up to `u^A 2^{-m}`. -/
  white : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k →
    |(Z u 1).re - m u| ≤ K * (1 + u) ^ A * (2 : ℝ) ^ (-(k : ℝ))

namespace TridiagonalRouteInputs

variable {φ : ℝ → ℝ} {η : ℝ} {F m : ℝ → ℝ} (hR : TridiagonalRouteInputs φ η F m)

/-- `P_u` is a polynomial in the phase factors of degree `≤ d_u`
(`WhiteNoiseLimit.isPhasePoly_sitePoly`), indexed by `ℕ`. -/
theorem phase_data (u : ℝ) :
    ∃ (T : Finset ℕ) (c : ℕ → ℂ) (ν : ℕ → ℕ → ℤ),
      (∀ k, IsEdgeScale u k →
        (∀ j ∈ T, ∑ p ∈ PrimeNoise.primeWindow k, (ν j p).natAbs ≤ hR.d u) ∧
        ∑ j ∈ T, ‖c j‖ ≤ WhiteNoiseLimit.siteNorm (PrimeNoise.primeWindow k) (2 ^ k) (hR.w u)
          (hR.d u) ∧
        ∀ θ, PrimeNoise.phasePoly (S := PrimeNoise.primeWindow k) T c ν θ =
          ((WhiteNoiseLimit.sitePoly (hR.w u) (hR.d u) (CorrelatedDiag.aQ (2 ^ k)
            (2 ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) θ) : ℝ) : ℂ)) ∧
      ((¬ ∃ k, IsEdgeScale u k) → T = ∅) := by
  by_cases h : ∃ k, IsEdgeScale u k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨T, c, ν, h1, h2, h3⟩ := exists_nat_phasePoly
      (WhiteNoiseLimit.isPhasePoly_sitePoly (PrimeNoise.primeWindow k) (2 ^ k)
        (2 ^ ((8 * k) ^ 2)) (hR.w u) (hR.d u))
    refine ⟨T, c, ν, fun k' hk' => ?_, fun hn => absurd ⟨k, hk⟩ hn⟩
    obtain rfl := isEdgeScale_unique hk hk'
    exact ⟨h1, h2, fun θ => (h3 θ).symm⟩
  · exact ⟨∅, 0, 0, fun k hk => absurd ⟨k, hk⟩ h, fun _ => rfl⟩

/-- Index set of the monomials of `P_u`. -/
noncomputable def phaseT (u : ℝ) : Finset ℕ := (hR.phase_data u).choose
/-- Coefficients of `P_u`. -/
noncomputable def phaseC (u : ℝ) : ℕ → ℂ := (hR.phase_data u).choose_spec.choose
/-- Exponents of `P_u`. -/
noncomputable def phaseNu (u : ℝ) : ℕ → ℕ → ℤ := (hR.phase_data u).choose_spec.choose_spec.choose

theorem phase_spec (u : ℝ) :
    (∀ k, IsEdgeScale u k →
      (∀ j ∈ hR.phaseT u, ∑ p ∈ PrimeNoise.primeWindow k, (hR.phaseNu u j p).natAbs ≤ hR.d u) ∧
      ∑ j ∈ hR.phaseT u, ‖hR.phaseC u j‖ ≤
        WhiteNoiseLimit.siteNorm (PrimeNoise.primeWindow k) (2 ^ k) (hR.w u) (hR.d u) ∧
      ∀ θ, PrimeNoise.phasePoly (S := PrimeNoise.primeWindow k) (hR.phaseT u) (hR.phaseC u)
          (hR.phaseNu u) θ =
        ((WhiteNoiseLimit.sitePoly (hR.w u) (hR.d u) (CorrelatedDiag.aQ (2 ^ k)
          (2 ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) θ) : ℝ) : ℂ)) ∧
    ((¬ ∃ k, IsEdgeScale u k) → hR.phaseT u = ∅) :=
  (hR.phase_data u).choose_spec.choose_spec.choose_spec

theorem rankStairPoly_re (u : ℝ) {k : ℕ} (hk : IsEdgeScale u k) (y y₀ : ℝ) :
    (EdgeWindow.rankStairPoly k (hR.phaseT u) (hR.phaseC u) (hR.phaseNu u) y y₀).re =
      (Real.sqrt y)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
        WhiteNoiseLimit.sitePoly (hR.w u) (hR.d u) (CorrelatedDiag.aQ (2 ^ k) (2 ^ ((8 * k) ^ 2))
          (PrimeNoise.primeWindow k)
          (fun p => PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p *
            EdgeWindow.rankEdge (EdgeWindow.edgeRank y'))) := by
  unfold EdgeWindow.rankStairPoly
  have hrep := ((hR.phase_spec u).1 k hk).2.2
  simp_rw [hrep]
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem phaseAvgPoly_re (u : ℝ) {k : ℕ} (hk : IsEdgeScale u k) :
    (phaseAvgPoly k (hR.phaseT u) (hR.phaseC u) (hR.phaseNu u)).re =
      ∫ θ, WhiteNoiseLimit.sitePoly (hR.w u) (hR.d u) (CorrelatedDiag.aQ (2 ^ k)
        (2 ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) θ)
        ∂(Measure.pi fun _ : PrimeNoise.primeWindow k => PrimeNoise.phaseMeasure) := by
  unfold phaseAvgPoly
  have hrep := ((hR.phase_spec u).1 k hk).2.2
  simp_rw [hrep]
  rw [integral_complex_ofReal, Complex.ofReal_re]

theorem degree_tri : ∀ u k, IsEdgeScale u k →
    ∀ j ∈ hR.phaseT u, ∑ p ∈ PrimeNoise.primeWindow k, (hR.phaseNu u j p).natAbs ≤ 2 * k :=
  fun u k hk j hj => (((hR.phase_spec u).1 k hk).1 j hj).trans (hR.taylor_degree u k hk).2

theorem coeffs_tri : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u →
    ∑ j ∈ hR.phaseT u, ‖hR.phaseC u j‖ ≤ K * (1 + u) ^ A := by
  obtain ⟨K, A, U₀, h⟩ := hR.site_size
  refine ⟨|K|, A, max U₀ 0, fun u hu => ?_⟩
  have hu0 : 0 ≤ u := le_of_max_le_right hu
  have hX : 0 ≤ (1 + u) ^ A := Real.rpow_nonneg (by linarith) _
  by_cases hex : ∃ k, IsEdgeScale u k
  · obtain ⟨k, hk⟩ := hex
    exact (((hR.phase_spec u).1 k hk).2.1.trans (h u (le_of_max_le_left hu) k hk)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) hX)
  · rw [(hR.phase_spec u).2 hex, Finset.sum_empty]
    positivity

theorem localize_tri : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k → ∀ y₀ : ℝ, 0 < y₀ →
    |EdgeWindow.edgeU y₀ - u| ≤ 1 → ∃ xs : Finset ℝ,
    (xs.card : ℝ) ≤ K * (1 + u) ^ A ∧
    |EdgeWindow.windowAvg F (Real.sqrt (edgeY u)) y₀ -
        (EdgeWindow.rankStairPoly k (hR.phaseT u) (hR.phaseC u) (hR.phaseNu u) (edgeY u) y₀).re| ≤
      K * (1 + u) ^ A * ((2 : ℝ) ^ (-(k : ℝ)) +
        ∑ x₀ ∈ xs, prunedFraction k hR.C (edgeY u) y₀ x₀ +
        Real.sqrt (∑ x₀ ∈ xs, prunedFraction k hR.C (edgeY u) y₀ x₀)) := by
  obtain ⟨K, A, U₀, h⟩ := hR.localize
  refine ⟨K, A, U₀, fun u hu k hk y₀ hy₀ hy₀u => ?_⟩
  obtain ⟨xs, hxs, hb⟩ := h u hu k hk y₀ hy₀ hy₀u
  exact ⟨xs, hxs, by rw [hR.rankStairPoly_re u hk]; exact hb⟩

/-- **The `airy` claim of §4.2 from the white-noise route** (`WhiteNoiseLimit.airy_of_route_pow`
with `p = 4`, `R = 4`): `|E_θ P_u - m_B(u)| ≤ wick + 2 K u^A e^{256 c} 4^{-(d_u+1)} + white`,
and `4^{-(d_u+1)} ≤ 2^{-k}` since `d_u ≥ k`. -/
theorem airy_tri : ∃ K A U₀ : ℝ, ∀ u, U₀ ≤ u → ∀ k, IsEdgeScale u k →
    |(phaseAvgPoly k (hR.phaseT u) (hR.phaseC u) (hR.phaseNu u)).re - m u| ≤
      K * (1 + u) ^ A * (2 : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨K₁, A₁, U₁, hw⟩ := hR.wick
  obtain ⟨K₂, A₂, c₄, U₂, hg⟩ := hR.gauss_growth
  obtain ⟨K₃, A₃, U₃, hwh⟩ := hR.white
  set E : ℝ := Real.exp (c₄ * 4 ^ 4) with hE
  refine ⟨|K₁| + 2 * |K₂| * E + |K₃|, max A₁ (max A₂ A₃), max (max U₁ U₂) (max U₃ 0),
    fun u hu k hk => ?_⟩
  have hu1 : U₁ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu2 : U₂ ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu3 : U₃ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hu0 : 0 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  set X : ℝ := 1 + u with hXdef
  have hX1 : 1 ≤ X := by rw [hXdef]; linarith
  set A : ℝ := max A₁ (max A₂ A₃) with hAdef
  set e : ℝ := (2 : ℝ) ^ (-(k : ℝ)) with hedef
  have he0 : 0 < e := Real.rpow_pos_of_pos (by norm_num) _
  have hE0 : 0 < E := Real.exp_pos _
  have h := WhiteNoiseLimit.airy_of_route_pow (2 ^ k) (2 ^ ((8 * k) ^ 2))
    (PrimeNoise.primeWindow k) (hR.amp_le u k hk) (hR.w u) (hR.d u) (hR.Z u)
    (hR.gauss_entire u) (hg u hu2) (R := 4) (by norm_num) (hR.gauss_taylor u k hk)
    (hwh u hu3 k hk)
  rw [← hR.phaseAvgPoly_re u hk, ← hXdef, ← hE, ← hedef] at h
  have hw' := (hw u hu1 k hk).trans
    (route_le_abs_mul (A := A) hX1 (le_max_left A₁ (max A₂ A₃)) he0.le)
  have hwh' : K₃ * X ^ A₃ * e ≤ |K₃| * X ^ A * e :=
    route_le_abs_mul hX1 ((le_max_right _ _).trans (le_max_right _ _)) he0.le
  have hq : (1 : ℝ) / 4 ^ (hR.d u + 1) ≤ e := by
    rw [hedef, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by have := (hR.taylor_degree u k hk).1; omega)
  have hK2 : 2 * (K₂ * X ^ A₂) * E ≤ 2 * (|K₂| * X ^ A) * E := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hE0.le
    exact (mul_le_mul_of_nonneg_right (le_abs_self K₂) (Real.rpow_nonneg (by linarith) _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1
        ((le_max_left _ _).trans (le_max_right _ _))) (abs_nonneg K₂))
  have htail : 2 * (K₂ * X ^ A₂) * E / 4 ^ (hR.d u + 1) ≤ 2 * |K₂| * E * X ^ A * e := by
    calc 2 * (K₂ * X ^ A₂) * E / 4 ^ (hR.d u + 1)
        = (2 * (K₂ * X ^ A₂) * E) * (1 / 4 ^ (hR.d u + 1)) := by ring
      _ ≤ (2 * (|K₂| * X ^ A) * E) * e :=
          mul_le_mul hK2 hq (by positivity) (by positivity)
      _ = 2 * |K₂| * E * X ^ A * e := by ring
  have hexp : (|K₁| + 2 * |K₂| * E + |K₃|) * X ^ A * e =
      |K₁| * X ^ A * e + 2 * |K₂| * E * X ^ A * e + |K₃| * X ^ A * e := by ring
  rw [hexp]
  linarith

/-- The `TridiagonalInputs` of the route: `P_u = sitePoly`, with `degree`, `coeffs` from
`isPhasePoly_sitePoly` and `airy` from `airy_tri`. -/
noncomputable def toTridiagonalInputs : TridiagonalInputs φ η F m where
  T := hR.phaseT
  c := hR.phaseC
  ν := hR.phaseNu
  C := hR.C
  threshold := hR.threshold
  meas := hR.meas
  growth := hR.growth
  degree := hR.degree_tri
  coeffs := hR.coeffs_tri
  localize := hR.localize_tri
  airy := hR.airy_tri

end TridiagonalRouteInputs

/-- **Main result 3 from the white-noise route** (§4.1–4.2): `tridiagonal_mellin_poles` with the
`airy` claim replaced by the named route inputs (I2) site-polynomial representation, the
step-(2b) collision budget, (I4) Gaussian average with quartic growth, and (I5) the white-noise
rate (open). -/
theorem tridiagonal_mellin_poles_route {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ')
    (hη : 0 < η) (hη6 : η < Real.log 2 / 6) {F m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ} (hR : TridiagonalRouteInputs φ η F m)
    (hPNT : Literature.PNTExplicitExponent) (hA : AiryInputs m n f) :
    (∃ K A U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η F u - m u| ≤
        K * (1 + u) ^ A * Real.exp (-(Real.log 2 / 16 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3)) *
          u ^ ((1 : ℝ) / 3))) ∧
    ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -n →
        mellinOne (fun v => (F v : ℂ)) s =
          -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
        Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) :=
  tridiagonal_mellin_poles hφ hη hη6 hR.toTridiagonalInputs hPNT hA

end WhiteNoiseRoute

/-! ## Main result 4: prime phases (§4.3, eq:MFph-MPiFph) -/

/-- The thermal coefficients `t_a(L) = β_a (2/u_L)^{2/3} L^{1/6}` of §4.3. -/
def phaseTemp {B : Type*} (β : B → ℂ) (L : ℕ) (a : B) : ℂ :=
  β a * (((2 / Real.logb 2 L) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 6) : ℝ) : ℂ)

/-- The prime of each phase label: a fixed enumeration of the first `P_tot` primes. -/
def phasePrime (L : ℕ) (j : QuasiRandom.PhaseIdx L (L ^ 3)) : ℕ :=
  Nat.nth Nat.Prime (Fintype.equivFin _ j)

/-- The largest prime used at rank `L`. -/
def phasePmax (L : ℕ) : ℕ := Nat.nth Nat.Prime (Fintype.card (QuasiRandom.PhaseIdx L (L ^ 3)))

/-- The prime-phase observables `F_L(θ) = ∏_a Tr exp[t_a(L) (D(θ) - 2√L)]` (eq:Gij, `P_L = L³`). -/
abbrev phaseObsSeq {B : Type*} [Fintype B] (β : B → ℂ) :
    ∀ L : ℕ, (QuasiRandom.PhaseIdx L (L ^ 3) → ℝ) → ℂ :=
  fun L => QuasiRandom.phaseObs L (L ^ 3) (phaseTemp β L) (2 * Real.sqrt L)

theorem card_phaseIdx_le (L : ℕ) : Fintype.card (QuasiRandom.PhaseIdx L (L ^ 3)) ≤ L ^ 5 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have h : Fintype.card {x : Fin L × Fin L // x.1 ≤ x.2} ≤ L * L := by
    calc Fintype.card {x : Fin L × Fin L // x.1 ≤ x.2} ≤ Fintype.card (Fin L × Fin L) :=
          Fintype.card_subtype_le _
      _ = L * L := by rw [Fintype.card_prod, Fintype.card_fin]
  calc Fintype.card {x : Fin L × Fin L // x.1 ≤ x.2} * L ^ 3 ≤ L * L * L ^ 3 :=
        Nat.mul_le_mul_right _ h
    _ = L ^ 5 := by ring

theorem card_phaseIdx_ge {L : ℕ} (hL : 1 ≤ L) : L ^ 3 ≤ Fintype.card (QuasiRandom.PhaseIdx L (L ^ 3)) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  have : 1 ≤ Fintype.card {x : Fin L × Fin L // x.1 ≤ x.2} :=
    Fintype.card_pos_iff.2 ⟨⟨(⟨0, hL⟩, ⟨0, hL⟩), le_rfl⟩⟩
  exact Nat.le_mul_of_pos_left (L ^ 3) this

/-- The largest prime of rank `L` is `O(L⁵ log L)`, from the `n`-th prime bound
`QuasiRandom.nth_prime_le` (`p_n ≤ 32 n log n`). -/
theorem phasePmax_le : ∃ Cp : ℝ,
    ∀ᶠ L : ℕ in atTop, (phasePmax L : ℝ) ≤ Cp * (L : ℝ) ^ 5 * Real.log L := by
  set C : ℝ := 32
  have hC : ∀ n : ℕ, 2 ≤ n → (Nat.nth Nat.Prime n : ℝ) ≤ C * n * Real.log n :=
    fun n hn => QuasiRandom.nth_prime_le hn
  refine ⟨5 * C, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with L hL
  set n := Fintype.card (QuasiRandom.PhaseIdx L (L ^ 3)) with hn
  have hn2 : 2 ≤ n :=
    le_trans (le_trans hL (Nat.le_self_pow (by norm_num) L)) (card_phaseIdx_ge (by omega))
  have hn5 : (n : ℝ) ≤ (L : ℝ) ^ 5 := by exact_mod_cast card_phaseIdx_le L
  have hC0 : 0 ≤ C := by norm_num
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : Real.log n ≤ Real.log ((L : ℝ) ^ 5) := Real.log_le_log (by linarith) hn5
  rw [Real.log_pow] at hlog
  calc (phasePmax L : ℝ) ≤ C * n * Real.log n := hC n hn2
    _ ≤ C * (L : ℝ) ^ 5 * ((5 : ℕ) * Real.log L) := by
        have h0 : 0 ≤ Real.log n := Real.log_nonneg hn1
        gcongr
    _ = 5 * C * (L : ℝ) ^ 5 * Real.log L := by push_cast; ring

/-- The thermal coefficients are `O(L^{1/6})`. -/
theorem norm_phaseTemp_le {B : Type*} [Fintype B] (β : B → ℂ) :
    ∀ᶠ L : ℕ in atTop, ∀ a, ‖phaseTemp β L a‖ ≤
      (2 * ∑ b, ‖β b‖) * (L : ℝ) ^ (1 / 6 : ℝ) * Real.log L ^ (0 : ℝ) := by
  filter_upwards [eventually_ge_atTop 2] with L hL a
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog1 : 1 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; simpa using hL2
  have hq0 : 0 ≤ 2 / Real.logb 2 L := by positivity
  have hq2 : 2 / Real.logb 2 L ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hpow : (2 / Real.logb 2 L) ^ ((2 : ℝ) / 3) ≤ 2 := by
    calc (2 / Real.logb 2 L) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow hq0 hq2 (by norm_num)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hβ : ‖β a‖ ≤ ∑ b, ‖β b‖ :=
    Finset.single_le_sum (f := fun b => ‖β b‖) (fun b _ => norm_nonneg _) (Finset.mem_univ a)
  have hL6 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  rw [Real.rpow_zero, mul_one, phaseTemp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  calc ‖β a‖ * ((2 / Real.logb 2 L) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 6))
      ≤ (∑ b, ‖β b‖) * (2 * (L : ℝ) ^ ((1 : ℝ) / 6)) := by gcongr
    _ = 2 * (∑ b, ‖β b‖) * (L : ℝ) ^ (1 / 6 : ℝ) := by norm_num; ring

/-- **Main result 4** (§4.3, eq:MFph-MPiFph). For the prime-phase construction with arbitrary
(complex) inverse temperatures `β_a`, thermal coefficients `β_a (2/u_L)^{2/3} L^{1/6}`, `P_L = L³`
phases per entry, the first `P_tot` primes in a fixed enumeration, and the clock
`θ_j(u) = T(u) log p_j`: the Mellin transform of `F^ph_B - Π₀F^ph_B` on `[1, ∞)`, i.e. the limit
of `∫_1^{log₂(N+2)} u^{s-1}(F^ph_B - Π₀F^ph_B)`, exists for every `s` and is entire. No input is needed: the
`n`-th prime bound is `QuasiRandom.nth_prime_le`, the rest is `QuasiRandom.oscMellin_phaseObs`. -/
theorem prime_phase_mellin_entire {B : Type*} [Fintype B] (β : B → ℂ) :
    Differentiable ℂ (QuasiRandom.oscMellin (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
      (phaseObsSeq β) phasePrime) ∧
    ∀ s : ℂ, Tendsto (fun N : ℕ => ∫ u in (1 : ℝ)..Real.logb 2 ((N : ℝ) + 2),
        (u : ℂ) ^ (s - 1) * QuasiRandom.oscFun (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
          (phaseObsSeq β) phasePrime u) atTop
      (𝓝 (QuasiRandom.oscMellin (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
        (phaseObsSeq β) phasePrime s)) := by
  obtain ⟨Cp, hpmax⟩ := phasePmax_le
  have hinf := Nat.infinite_setOfPred_prime
  exact QuasiRandom.oscMellin_phaseObs (fun L => phaseTemp β L) phasePmax phasePrime
    (fun L j => Nat.prime_nth_prime _)
    (fun L => (Nat.nth_injective hinf).comp (Fin.val_injective.comp (Fintype.equivFin _).injective))
    (fun L j => Nat.nth_monotone hinf (Fintype.equivFin _ j).isLt.le)
    (by positivity) le_rfl hpmax (norm_phaseTemp_le β)

end MellinAveraging

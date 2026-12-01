import Mathlib

/-!
# Quasirandom functions (§4.3, `sec:quasirandom`)

Formalization of the elementary inputs of §4.3 of the paper and of the clock estimate in the
plateau remark after `eq:tL`.  Paper equation labels are cited in the docstrings.

## eq:cos — a single fast phase
* `cos_sq_eq`: `cos² x = 1/2 + cos(2x)/2`.
* `sinTail`, `mellinCosTail`: after one integration by parts, the Mellin transform of
  `u ↦ cos(2a^u)` on `[1, ∞)` is a boundary term plus Mellin transforms of the tail
  `sin(2a^u)/a^u = O(a^{-u})`.
* `integral_cos_eq_ibp`: the integration by parts on `[1, R]`.
* `tendsto_integral_cos_mellinCosTail`: for every `s ∈ ℂ` and `a > 1`,
  `∫_1^R u^{s-1} cos(2a^u) du → mellinCosTail a s` as `R → ∞`.
* `differentiable_mellinCosTail`: `mellinCosTail a` is entire (no poles).
* `integral_Ioi_cos_eq_mellinCosTail`: for `Re s < 0` it is the (absolutely convergent) Mellin
  integral, so it is the analytic continuation.
* `tendsto_integral_cos_sq_sub_half`, `integral_Ioi_cos_sq`: Mellin averaging assigns to
  `cos²(a^u)` the value `1/2`: its Mellin transform is `-1/(2s)` plus an entire function.

## eq:Gij, eq:cl-phasevar — independent uniform phases
* `phaseMeasure`: uniform probability measure on `(0, 2π]`; `phaseAvg ι` its product over the
  phase labels `α ∈ ι` (so `P = card ι`).
* `integral_pair_mul`: independence of distinct phases.
* `integral_exp_sub`: `⟨e^{i(θ_α - θ_β)}⟩ = δ_{αβ}` (the key lemma of eq:cl-phasevar);
  `integral_phaseMeasure_cos_sq`: `⟨cos² θ⟩ = 1/2`; `integral_cos_mul_cos`.
* `offDiagEntry`, `diagEntry`: the entries `D_ij`, `D_ii` of eq:Gij.
* `integral_offDiagEntry`, `integral_diagEntry`: zero mean;
  `integral_norm_sq_offDiagEntry`: `⟨|D_ij|²⟩ = 1`; `integral_diagEntry_sq`: `⟨D_ii²⟩ = 1`.

## Frequencies `λ_h = ∑_j h_j log p_j` (text after eq:thetaijalpha)
* `freq_ne_zero`: unique factorization ⇒ `λ_h ≠ 0` unless all `h_j = 0`.
* `log_sub_log_ge_of_lt`, `abs_log_sub_log_ge`: distinct positive integers `≤ N` have logarithms
  at least `log(1 + 1/N)` apart.
* `freq_gap`: if `∑|h_j| ≤ q` and all `p_j ≤ P`, then `|λ_h| ≥ log(1 + P^{-q})`.

## eq:thetaijalpha, eq:MFph-MPiFph — the clock and the oscillating modes
* `clock`, `clockDeriv`, `clockDeriv2`: `T(u) = exp(2^{8u})` and its first two derivatives
  (`hasDerivAt_clock`, `hasDerivAt_clockDeriv`).
* `exp_pow_le_clockDeriv`: on the rank cell `u ≥ log₂ L`, `T'(u) ≥ e^{L^8}`.
* `exp_div_exp_le`, `two_mul_le_rpow_of_le`, `exp_div_clockDeriv_le`: for `κ < 8`,
  `exp(C L^κ) / T'(u) ≤ exp(-L^8/2)` once `L ≥ max(1, (2C)^{1/(8-κ)})`.
* `eventually_exp_logb_div_clockDeriv_le`: the plateau remark after eq:tL — multiplying the
  exponent by a power `u_L^r = (log₂ L)^r` does not change this for large `L`.
* `norm_integral_mul_exp_le`: one integration by parts for a single mode `g e^{iλT}` with
  `T' ≥ m > 0`, `T'' ≥ 0`: `‖∫ g e^{iλT}‖ ≤ (3G + ∫‖g'‖)/(|λ| m)`.
* `norm_integral_mul_sum_exp_le`: the same for a finite sum of modes, with `∑_h |c_h/λ_h|`.
* `norm_integral_cell_le`: first line of eq:MFph-MPiFph on one rank cell, for a finite mode sum
  with the weight bound `∑_h |c_h/λ_h| ≤ exp(C L^κ)` (`κ < 8`) as a hypothesis (superseded by
  the results below, which prove the weight bound).

## The oscillating-mode weight (text before eq:MFph-MPiFph)
* `charθ h θ = e^{i h·θ}`, `l1 h = |h|₁`, and `HasModeExp ρ f W`: `f(θ) = ∑_j a_j e^{i h_j·θ}`
  absolutely, with `∑_j |a_j| e^{ρ|h_j|₁} ≤ W`.  This is the quantitative form of "analytic and
  bounded on the complex strip `|Im θ| ≤ ρ`": it gives `|c_h| ≤ W e^{-ρ|h|₁}` and more, and it is
  stable under sums, products and countable sums (`HasModeExp.add`, `.mul`, `.tsum`,
  `.finset_sum`, `.finset_prod`); `HasModeExp.norm_le`, `HasModeExp.continuous`.
* `HasModeExp.matrix_pow`, `HasModeExp.trace_pow`, `HasModeExp.trace_exp`: if every entry of
  `X(θ)` has weight `≤ w`, then `Tr exp(tX)` has weight `≤ N e^{|t| N w}` (the bound
  `|Tr e^{tX}| ≤ N e^{|t|‖X‖}` at complex phases).
* `PhaseIdx`, `phaseMatrix`: the dense matrix `D(θ)` of eq:Gij; `hasModeExp_phaseMatrix`: each
  entry has weight `≤ √(2P) e^ρ` ("each entry is at most `√(2P_L) e^ρ`").
* `phaseObs`, `phaseObsWeight`, `hasModeExp_phaseObs`: `F(θ) = ∏_a Tr exp[t_a(D(θ) - c)]` has
  weight `≤ ∏_a L exp(|t_a| L (√(2P) e^ρ + |c|))`.
* `integral_charθ`, `integral_eq_tsum_zeroMode`: the zero mode `Π₀F` is exactly the average over
  independent uniform phases.
* `inv_abs_freq_le`: `1/|λ_h| ≤ e^{ρ|h|₁}` for `h ≠ 0` once `e^ρ ≥ 2 p_max` (from `freq_gap`).
* `norm_integral_mul_tsum_exp_le`, `norm_integral_sub_zeroMode_le`: first line of
  eq:MFph-MPiFph for the full (infinite) mode expansion:
  `‖∫_cell g (F(θ(u)) - Π₀F)‖ ≤ (3G + ∫‖g'‖)/min T' · W`.
* `weight_exponent_le`, `eventually_phaseObsWeight_le`: with `P_L = L³`, shift `2√L`,
  `e^{ρ_L} = 2 p_max + 1`, `p_max ≤ C_p L⁵ log L` and `|t_a| ≤ C_t L^{1/6} (log L)^r`, the
  weight is `≤ exp(O(L^{23/3} (log L)^{r+1}))`, hence `≤ exp(L^κ)` eventually for every
  `κ > 23/3` (the paper's exponent `23/3 < 8`).

## eq:MFph-MPiFph, second line — summing the cells
* `cellOsc`, `oscMellin`: the Mellin integral of `F - Π₀F` over one rank cell, and their sum over
  the cells `L ≥ 2` (i.e. over `u ≥ 1`).
* `differentiable_integral_cpow_mul`, `differentiable_cellOsc`: each cell gives an entire function.
* `norm_cellOsc_le_crude`, `norm_cellOsc_le_fine`, `summable_cell_majorant`,
  `exists_cell_majorant`: a summable majorant, uniform for `s` in compact sets.
* `differentiable_oscMellin`: `M_F - M_{Π₀F}` is entire (Weierstrass M-test,
  `Complex.differentiableOn_tsum_of_summable_norm`).
* `oscFun`, `tendsto_integral_oscFun`: `oscMellin` is the limit of the Mellin integrals
  `∫_1^{log₂(N+2)} u^{s-1} (F(u) - Π₀F(u)) du` along the trajectory with `L = ⌊2^u⌋`.
* `oscMellin_phaseObs`: all of the above for the prime-phase observable of the paper, given an
  nth-prime bound and a bound on the thermal coefficients.

## The inputs, discharged
* `primeCounting_floor_ge`, `nth_prime_le`: from Chebyshev's lower bound `Chebyshev.pi_ge'`,
  `p_n ≤ 32 n log n` for `n ≥ 2` (0-indexed nth prime).
* `primeLabel`, `primeLabel_prime`, `primeLabel_injective`, `primeLabel_le`, `card_phaseIdx_le`,
  `nth_prime_pow_five_le`: the phases are labelled by the first `P_tot ≤ L⁵` primes, all
  `≤ p_{L⁵} ≤ 160 L⁵ log L`.
* `thermalCoeff`, `norm_thermalCoeff_le`: `t_a(L) = (β_a + i τ_a u_L)(2/u_L)^{2/3} L^{1/6}` with
  `u_L = log₂ L` (`τ = 0` for §4.3, `τ ≠ 0` for eq:tL) satisfies
  `|t_a(L)| ≤ 2(|β_a| + |τ_a|) L^{1/6} log L` for `L ≥ 4`.
* `oscMellin_primePhase`: eq:MFph-MPiFph (both lines) for the prime-phase construction with no
  hypotheses beyond the model definitions.
-/

open Real Finset MeasureTheory Filter Topology

noncomputable section

namespace MellinAveraging.QuasiRandom

/-! ## Frequencies -/

/-- Two distinct positive integers `b < a` with `b ≤ N` have
`log a - log b ≥ log (1 + 1/N)`. -/
theorem log_sub_log_ge_of_lt {a b N : ℕ} (hb : 0 < b) (hab : b < a) (hbN : b ≤ N) :
    Real.log (1 + 1 / (N : ℝ)) ≤ Real.log a - Real.log b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast (hb.trans hab)
  have hN' : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hb hbN)
  have hba : (b : ℝ) + 1 ≤ a := by exact_mod_cast hab
  rw [← Real.log_div ha'.ne' hb'.ne']
  apply Real.log_le_log (by positivity)
  rw [le_div_iff₀ hb']
  have : (b : ℝ) / N ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hbN
  calc (1 + 1 / (N : ℝ)) * b = b + b / N := by ring
    _ ≤ b + 1 := by linarith
    _ ≤ a := hba

/-- Distinct positive integers `a, b ≤ N` have `|log a - log b| ≥ log (1 + 1/N)`. -/
theorem abs_log_sub_log_ge {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (haN : a ≤ N) (hbN : b ≤ N) :
    Real.log (1 + 1 / (N : ℝ)) ≤ |Real.log a - Real.log b| := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [abs_sub_comm]
    exact (log_sub_log_ge_of_lt ha h haN).trans (le_abs_self _)
  · exact (log_sub_log_ge_of_lt hb h hbN).trans (le_abs_self _)

variable {ι : Type*} [Fintype ι]

/-- Numerator `∏ⱼ pⱼ ^ max(hⱼ, 0)`. -/
def numer (p : ι → ℕ) (h : ι → ℤ) : ℕ := ∏ j, p j ^ (h j).toNat

/-- Denominator `∏ⱼ pⱼ ^ max(-hⱼ, 0)`. -/
def denom (p : ι → ℕ) (h : ι → ℤ) : ℕ := ∏ j, p j ^ (-h j).toNat

/-- The numerator is a positive integer. -/
theorem numer_pos (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (h : ι → ℤ) : 0 < numer p h :=
  Finset.prod_pos fun j _ => pow_pos (hp j).pos _

/-- The denominator is a positive integer. -/
theorem denom_pos (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (h : ι → ℤ) : 0 < denom p h :=
  Finset.prod_pos fun j _ => pow_pos (hp j).pos _

/-- `λ_h = ∑ⱼ hⱼ log pⱼ` is the logarithm of the ratio `numer / denom`. -/
theorem freq_eq_log_sub_log (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (h : ι → ℤ) :
    ∑ j, (h j : ℝ) * Real.log (p j) = Real.log (numer p h) - Real.log (denom p h) := by
  have hpos : ∀ j, (0 : ℝ) < p j := fun j => by exact_mod_cast (hp j).pos
  simp only [numer, denom, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun j _ => (pow_pos (hpos j) _).ne'),
    Real.log_prod (fun j _ => (pow_pos (hpos j) _).ne'), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, Real.log_pow, ← sub_mul]
  congr 1
  have := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg (h j))
  push_cast at this
  linarith

/-- Unique factorization: the exponent of `p k` in `∏ⱼ pⱼ ^ eⱼ` is `e k`. -/
theorem factorization_prod_pow_apply (p : ι → ℕ) (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) (e : ι → ℕ) (k : ι) :
    (∏ j, p j ^ e j).factorization (p k) = e k := by
  classical
  rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (hp j).ne_zero), Finsupp.finsetSum_apply]
  simp_rw [(hp _).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hinj.ne hjk]
  · simp

/-- Unique factorization: numerator and denominator differ unless all `hⱼ = 0`. -/
theorem numer_ne_denom (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (h : ι → ℤ) (hne : h ≠ 0) : numer p h ≠ denom p h := by
  intro hAB
  apply hne
  funext k
  have h1 := factorization_prod_pow_apply p hp hinj (fun j => (h j).toNat) k
  have h2 := factorization_prod_pow_apply p hp hinj (fun j => (-h j).toNat) k
  change (numer p h).factorization (p k) = _ at h1
  change (denom p h).factorization (p k) = _ at h2
  rw [hAB, h2] at h1
  simp only [Pi.zero_apply]
  omega

/-- **Nonzero frequencies** (unique factorization).  For distinct primes `pⱼ` and integer
winding numbers `hⱼ`, not all zero, `λ_h = ∑ⱼ hⱼ log pⱼ ≠ 0`. -/
theorem freq_ne_zero (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (h : ι → ℤ) (hne : h ≠ 0) : ∑ j, (h j : ℝ) * Real.log (p j) ≠ 0 := by
  rw [freq_eq_log_sub_log p hp h, sub_ne_zero]
  intro heq
  have hA : (0 : ℝ) < numer p h := by exact_mod_cast numer_pos p hp h
  have hB : (0 : ℝ) < denom p h := by exact_mod_cast denom_pos p hp h
  have := Real.log_injOn_pos (Set.mem_Ioi.2 hA) (Set.mem_Ioi.2 hB) heq
  exact numer_ne_denom p hp hinj h hne (by exact_mod_cast this)

/-- If all `pⱼ ≤ P` then `∏ⱼ pⱼ^{eⱼ} ≤ P^{∑ eⱼ}`. -/
theorem prod_pow_le (p : ι → ℕ) (P : ℕ) (hpP : ∀ j, p j ≤ P) (e : ι → ℕ) :
    ∏ j, p j ^ e j ≤ P ^ ∑ j, e j := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ => Nat.pow_le_pow_left (hpP j) _

/-- **Frequency gap.**  If all primes are `≤ P` and `∑ⱼ |hⱼ| ≤ q`, then
`|λ_h| ≥ log (1 + P^{-q})`. -/
theorem freq_gap (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (P q : ℕ) (hpP : ∀ j, p j ≤ P) (h : ι → ℤ) (hne : h ≠ 0)
    (hq : ∑ j, (h j).natAbs ≤ q) :
    Real.log (1 + 1 / (P : ℝ) ^ q) ≤ |∑ j, (h j : ℝ) * Real.log (p j)| := by
  obtain ⟨k, -⟩ : ∃ k, h k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  have hP : 0 < P := lt_of_lt_of_le (hp k).pos (hpP k)
  have hle : ∀ e : ι → ℕ, (∀ j, e j ≤ (h j).natAbs) → ∏ j, p j ^ e j ≤ P ^ q := by
    intro e he
    refine (prod_pow_le p P hpP e).trans (Nat.pow_le_pow_right hP ?_)
    exact (Finset.sum_le_sum fun j _ => he j).trans hq
  have hA := hle (fun j => (h j).toNat) (fun j => by omega)
  have hB := hle (fun j => (-h j).toNat) (fun j => by omega)
  rw [freq_eq_log_sub_log p hp h]
  have := abs_log_sub_log_ge (numer_pos p hp h) (denom_pos p hp h)
    (numer_ne_denom p hp hinj h hne) hA hB
  simpa using this

/-! ## Uniform phases -/

/-- The uniform probability measure on one phase `θ ∈ (0, 2π]`. -/
def phaseMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Set.Ioc 0 (2 * π))

instance : IsProbabilityMeasure phaseMeasure := by
  constructor
  rw [phaseMeasure, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- Averaging over one uniform phase. -/
theorem integral_phaseMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ θ, f θ ∂phaseMeasure = (2 * π)⁻¹ • ∫ θ in (0)..(2 * π), f θ := by
  rw [phaseMeasure, integral_smul_measure, intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

/-- `⟨e^{inθ}⟩ = 0` for a nonzero integer `n`. -/
theorem integral_phaseMeasure_exp_int (n : ℤ) (hn : n ≠ 0) :
    ∫ θ, Complex.exp (n * Complex.I * θ) ∂phaseMeasure = 0 := by
  rw [integral_phaseMeasure, integral_exp_mul_complex (by simp [hn])]
  have : Complex.exp (n * Complex.I * (2 * (π : ℂ))) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I n]
    congr 1
    ring
  simp [this]

/-- `⟨cos θ⟩ = 0`. -/
theorem integral_phaseMeasure_cos : ∫ θ, Real.cos θ ∂phaseMeasure = 0 := by
  rw [integral_phaseMeasure, integral_cos]
  simp

/-- `⟨cos² θ⟩ = 1/2`. -/
theorem integral_phaseMeasure_cos_sq : ∫ θ, Real.cos θ ^ 2 ∂phaseMeasure = 1 / 2 := by
  rw [integral_phaseMeasure, integral_cos_sq]
  simp
  field_simp

/-- The phase space `(0, 2π]^ι` of independent uniform phases. -/
def phaseAvg (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => phaseMeasure

instance : IsProbabilityMeasure (phaseAvg ι) := by
  unfold phaseAvg; infer_instance

/-- Independence: the average of `f(θ_α) g(θ_β)` for `α ≠ β` factorizes. -/
theorem integral_pair_mul {𝕜 : Type*} [RCLike 𝕜] {α β : ι} (hαβ : α ≠ β) (f g : ℝ → 𝕜) :
    ∫ θ, f (θ α) * g (θ β) ∂phaseAvg ι =
      (∫ x, f x ∂phaseMeasure) * ∫ x, g x ∂phaseMeasure := by
  classical
  let F : ι → ℝ → 𝕜 := fun i => if i = α then f else if i = β then g else fun _ => 1
  have hF : ∀ θ : ι → ℝ, ∏ i, F i (θ i) = f (θ α) * g (θ β) := by
    intro θ
    rw [Fintype.prod_eq_mul α β hαβ]
    · simp [F, hαβ.symm]
    · intro i hi
      simp [F, hi.1, hi.2]
  have hI : ∏ i, ∫ x, F i x ∂phaseMeasure =
      (∫ x, f x ∂phaseMeasure) * ∫ x, g x ∂phaseMeasure := by
    rw [Fintype.prod_eq_mul α β hαβ]
    · simp [F, hαβ.symm]
    · intro i hi
      simp [F, hi.1, hi.2]
  simp_rw [← hF, ← hI]
  exact integral_fintype_prod_eq_prod F


/-- The average of a function of a single phase `θ_α`. -/
theorem integral_phaseAvg_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ι)
    {f : ℝ → E} (hf : AEStronglyMeasurable f phaseMeasure) :
    ∫ θ, f (θ α) ∂phaseAvg ι = ∫ x, f x ∂phaseMeasure :=
  integral_comp_eval hf

/-- Bounded continuous functions of the phases are integrable. -/
theorem integrable_phaseAvg_of_continuous {𝕜 : Type*} [RCLike 𝕜] {f : (ι → ℝ) → 𝕜}
    (hf : Continuous f) (C : ℝ) (hC : ∀ θ, ‖f θ‖ ≤ C) : Integrable f (phaseAvg ι) :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

/-- `⟨e^{iθ}⟩ = 0`. -/
theorem integral_phaseMeasure_exp_I :
    ∫ θ, Complex.exp (θ * Complex.I) ∂phaseMeasure = 0 := by
  have h : ∀ θ : ℝ, Complex.exp (θ * Complex.I) = Complex.exp (((1 : ℤ) : ℂ) * Complex.I * θ) :=
    fun θ => by push_cast; ring_nf
  simp_rw [h]
  exact integral_phaseMeasure_exp_int 1 one_ne_zero

/-- `⟨e^{-iθ}⟩ = 0`. -/
theorem integral_phaseMeasure_exp_neg_I :
    ∫ θ, Complex.exp (-(θ * Complex.I)) ∂phaseMeasure = 0 := by
  have h : ∀ θ : ℝ, Complex.exp (-(θ * Complex.I)) =
      Complex.exp (((-1 : ℤ) : ℂ) * Complex.I * θ) :=
    fun θ => by push_cast; ring_nf
  simp_rw [h]
  exact integral_phaseMeasure_exp_int (-1) (by norm_num)

/-- **Key lemma for eq:cl-phasevar**: `⟨e^{i(θ_α - θ_β)}⟩ = δ_{αβ}`. -/
theorem integral_exp_sub [DecidableEq ι] (α β : ι) :
    ∫ θ, Complex.exp (((θ α - θ β : ℝ) : ℂ) * Complex.I) ∂phaseAvg ι =
      if α = β then 1 else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hsplit : ∀ θ : ι → ℝ, Complex.exp (((θ α - θ β : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ α : ℂ) * Complex.I) * Complex.exp (-((θ β : ℂ) * Complex.I)) := by
      intro θ
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    simp_rw [hsplit]
    have := integral_pair_mul (𝕜 := ℂ) (ι := ι) h (fun x : ℝ => Complex.exp (x * Complex.I))
      (fun x : ℝ => Complex.exp (-(x * Complex.I)))
    rw [this, integral_phaseMeasure_exp_I, zero_mul]

/-- Integrability of `e^{i(θ_α - θ_β)}`. -/
theorem integrable_exp_sub (α β : ι) :
    Integrable (fun θ : ι → ℝ => Complex.exp (((θ α - θ β : ℝ) : ℂ) * Complex.I)) (phaseAvg ι) :=
  integrable_phaseAvg_of_continuous (by fun_prop) 1 fun θ =>
    le_of_eq (Complex.norm_exp_ofReal_mul_I _)

/-- Integrability of `cos θ_α cos θ_β`. -/
theorem integrable_cos_mul_cos (α β : ι) :
    Integrable (fun θ : ι → ℝ => Real.cos (θ α) * Real.cos (θ β)) (phaseAvg ι) :=
  integrable_phaseAvg_of_continuous (by fun_prop) 1 fun θ => by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [Real.abs_cos_le_one (θ α), Real.abs_cos_le_one (θ β), abs_nonneg (Real.cos (θ α)),
      abs_nonneg (Real.cos (θ β))]

/-- `⟨cos θ_α cos θ_β⟩ = δ_{αβ}/2`. -/
theorem integral_cos_mul_cos [DecidableEq ι] (α β : ι) :
    ∫ θ, Real.cos (θ α) * Real.cos (θ β) ∂phaseAvg ι = if α = β then 1 / 2 else 0 := by
  split_ifs with h
  · subst h
    simp_rw [← sq]
    rw [integral_phaseAvg_eval α (f := fun x => Real.cos x ^ 2)
      (by fun_prop), integral_phaseMeasure_cos_sq]
  · rw [integral_pair_mul (𝕜 := ℝ) h Real.cos Real.cos, integral_phaseMeasure_cos, zero_mul]

/-- The off-diagonal entry `D_ij(θ) = P^{-1/2} ∑_α e^{iθ_α}` of eq:Gij, with `P = card ι`
phases labelled by `α ∈ ι`. -/
def offDiagEntry (θ : ι → ℝ) : ℂ :=
  (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) * ∑ α, Complex.exp (θ α * Complex.I)

/-- The diagonal entry `D_ii(θ) = √(2/P) ∑_α cos θ_α` of eq:Gij. -/
def diagEntry (θ : ι → ℝ) : ℝ :=
  Real.sqrt (2 / Fintype.card ι) * ∑ α, Real.cos (θ α)

/-- eq:cl-phasevar, mean: `⟨D_ij⟩ = 0`. -/
theorem integral_offDiagEntry : ∫ θ, offDiagEntry θ ∂phaseAvg ι = 0 := by
  unfold offDiagEntry
  rw [integral_const_mul, integral_finsetSum]
  · rw [Finset.sum_eq_zero, mul_zero]
    intro α _
    rw [integral_phaseAvg_eval α (f := fun x : ℝ => Complex.exp (x * Complex.I)) (by fun_prop)]
    exact integral_phaseMeasure_exp_I
  · intro α _
    refine integrable_phaseAvg_of_continuous (by fun_prop) 1 fun θ => ?_
    rw [Complex.norm_exp_ofReal_mul_I]

/-- eq:cl-phasevar, mean: `⟨D_ii⟩ = 0`. -/
theorem integral_diagEntry : ∫ θ, diagEntry θ ∂phaseAvg ι = 0 := by
  unfold diagEntry
  rw [integral_const_mul, integral_finsetSum]
  · rw [Finset.sum_eq_zero, mul_zero]
    intro α _
    rw [integral_phaseAvg_eval α (f := Real.cos) (by fun_prop)]
    exact integral_phaseMeasure_cos
  · intro α _
    exact integrable_phaseAvg_of_continuous (by fun_prop) 1 fun θ => by
      simpa using Real.abs_cos_le_one (θ α)

/-- `|∑_α e^{iθ_α}|² = ∑_{α,β} e^{i(θ_α - θ_β)}`. -/
theorem norm_sq_sum_exp (θ : ι → ℝ) :
    ((‖∑ α, Complex.exp (θ α * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ α, ∑ β, Complex.exp (((θ α - θ β : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- eq:cl-phasevar, variance: `⟨|D_ij|²⟩ = 1`. -/
theorem integral_norm_sq_offDiagEntry [Nonempty ι] :
    ∫ θ, ‖offDiagEntry θ‖ ^ 2 ∂phaseAvg ι = 1 := by
  classical
  have hP : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hS : ∫ θ, ‖∑ α, Complex.exp (θ α * Complex.I)‖ ^ 2 ∂phaseAvg ι = Fintype.card ι := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [norm_sq_sum_exp]
    rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => integrable_exp_sub α β),
      Finset.sum_congr rfl (fun α _ => integral_finsetSum _ (fun β _ => integrable_exp_sub α β))]
    simp_rw [integral_exp_sub]
    simp
  have hD : ∀ θ : ι → ℝ, ‖offDiagEntry θ‖ ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ * ‖∑ α, Complex.exp (θ α * Complex.I)‖ ^ 2 := by
    intro θ
    rw [offDiagEntry, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hP.le]
  simp_rw [hD]
  rw [integral_const_mul, hS, inv_mul_cancel₀ hP.ne']

/-- eq:cl-phasevar, variance: `⟨D_ii²⟩ = 1`. -/
theorem integral_diagEntry_sq [Nonempty ι] :
    ∫ θ, diagEntry θ ^ 2 ∂phaseAvg ι = 1 := by
  classical
  have hP : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hD : ∀ θ : ι → ℝ, diagEntry θ ^ 2 = 2 / Fintype.card ι *
      ∑ α, ∑ β, Real.cos (θ α) * Real.cos (θ β) := by
    intro θ
    rw [diagEntry, mul_pow, Real.sq_sqrt (by positivity), sq, Finset.sum_mul_sum]
  simp_rw [hD]
  rw [integral_const_mul,
    integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => integrable_cos_mul_cos α β),
    Finset.sum_congr rfl (fun α _ => integral_finsetSum _ (fun β _ => integrable_cos_mul_cos α β))]
  simp_rw [integral_cos_mul_cos]
  simp
  field_simp


/-! ## The clock and the exponent comparison in eq:MFph-MPiFph -/

/-- The clock `T(u) = exp(2^{8u})` of eq:thetaijalpha. -/
def clock (u : ℝ) : ℝ := Real.exp ((2 : ℝ) ^ (8 * u))

/-- Its derivative `T'(u) = 2^{8u} · 8 log 2 · exp(2^{8u})`. -/
def clockDeriv (u : ℝ) : ℝ := (2 : ℝ) ^ (8 * u) * (8 * Real.log 2) * clock u

/-- `T' = clockDeriv`. -/
theorem hasDerivAt_clock (u : ℝ) : HasDerivAt clock (clockDeriv u) u := by
  have h1 : HasDerivAt (fun x : ℝ => 8 * x) 8 u := by
    simpa using (hasDerivAt_id u).const_mul (8 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ (8 * x)) ((2 : ℝ) ^ (8 * u) * Real.log 2 * 8) u :=
    (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2) (8 * u)).hasDerivAt.comp u h1
  have h3 := h2.exp
  unfold clockDeriv clock
  convert h3 using 1
  ring

/-- The clock speed is positive. -/
theorem clockDeriv_pos (u : ℝ) : 0 < clockDeriv u := by
  unfold clockDeriv clock
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

/-- On the rank cell `u ≥ log₂ L` one has `2^{8u} ≥ L^8`. -/
theorem pow_le_two_rpow {L u : ℝ} (hL : 0 < L) (hu : Real.logb 2 L ≤ u) :
    L ^ 8 ≤ (2 : ℝ) ^ (8 * u) := by
  have h1 : L ≤ (2 : ℝ) ^ u := by
    calc L = (2 : ℝ) ^ Real.logb 2 L := (Real.rpow_logb (by norm_num) (by norm_num) hL).symm
      _ ≤ (2 : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
  have h2 : (2 : ℝ) ^ (8 * u) = ((2 : ℝ) ^ u) ^ 8 := by
    rw [mul_comm, Real.rpow_mul (by norm_num)]
    norm_cast
  rw [h2]
  exact pow_le_pow_left₀ hL.le h1 8

/-- **Clock speed** (eq:MFph-MPiFph): on the rank cell `log₂ L ≤ u` with `L ≥ 1`,
`T'(u) ≥ e^{L^8}`. -/
theorem exp_pow_le_clockDeriv {L u : ℝ} (hL : 1 ≤ L) (hu : Real.logb 2 L ≤ u) :
    Real.exp (L ^ 8) ≤ clockDeriv u := by
  have h8 := pow_le_two_rpow (by linarith) hu
  have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL
  have hlog : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hfac : 1 ≤ (2 : ℝ) ^ (8 * u) * (8 * Real.log 2) := by nlinarith
  unfold clockDeriv clock
  calc Real.exp (L ^ 8) ≤ Real.exp ((2 : ℝ) ^ (8 * u)) := Real.exp_le_exp.2 h8
    _ = 1 * Real.exp ((2 : ℝ) ^ (8 * u)) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le

/-- Arithmetic core of eq:MFph-MPiFph: a weight `exp(C L^κ)` against `exp(L^8)`, under
`2C ≤ L^{8-κ}`. -/
theorem exp_div_exp_le {C κ L : ℝ} (hL : 0 < L) (hC : 2 * C ≤ L ^ (8 - κ)) :
    Real.exp (C * L ^ κ) / Real.exp (L ^ 8) ≤ Real.exp (-(L ^ 8) / 2) := by
  rw [← Real.exp_sub, Real.exp_le_exp]
  have hκ : 0 < L ^ κ := Real.rpow_pos_of_pos hL κ
  have h8 : L ^ (8 - κ) * L ^ κ = L ^ 8 := by
    rw [← Real.rpow_add hL, sub_add_cancel]
    norm_cast
  nlinarith

/-- Explicit threshold: `L ≥ (2C)^{1/(8-κ)}` gives `2C ≤ L^{8-κ}`. -/
theorem two_mul_le_rpow_of_le {C κ L : ℝ} (hκ : κ < 8) (hL : 0 < L)
    (hLC : (2 * C) ^ (8 - κ)⁻¹ ≤ L) : 2 * C ≤ L ^ (8 - κ) := by
  rcases le_or_gt C 0 with hC | hC
  · have := Real.rpow_pos_of_pos hL (8 - κ)
    linarith
  · have hpos : (0 : ℝ) < 8 - κ := by linarith
    calc 2 * C = ((2 * C) ^ (8 - κ)⁻¹) ^ (8 - κ) :=
          (Real.rpow_inv_rpow (by linarith) hpos.ne').symm
      _ ≤ L ^ (8 - κ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hLC hpos.le

/-- **eq:MFph-MPiFph, exponent comparison.**  For `κ < 8`, on the rank cell `log₂ L ≤ u`
with `L ≥ max(1, (2C)^{1/(8-κ)})`, the weight `exp(C L^κ)` divided by the clock speed `T'(u)` is
at most `exp(-L^8/2)`. -/
theorem exp_div_clockDeriv_le {C κ L u : ℝ} (hκ : κ < 8) (hL : 1 ≤ L)
    (hLC : (2 * C) ^ (8 - κ)⁻¹ ≤ L) (hu : Real.logb 2 L ≤ u) :
    Real.exp (C * L ^ κ) / clockDeriv u ≤ Real.exp (-(L ^ 8) / 2) := by
  have hL0 : 0 < L := by linarith
  calc Real.exp (C * L ^ κ) / clockDeriv u ≤ Real.exp (C * L ^ κ) / Real.exp (L ^ 8) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
          (exp_pow_le_clockDeriv hL hu)
    _ ≤ Real.exp (-(L ^ 8) / 2) := exp_div_exp_le hL0 (two_mul_le_rpow_of_le hκ hL0 hLC)

/-- Eventually (in `L`) `2 C (log₂ L)^r ≤ L^{8-κ}`: a power of `u_L = log₂ L` does not
change the comparison. -/
theorem eventually_two_mul_logb_rpow_le (C κ r : ℝ) (hκ : κ < 8) :
    ∀ᶠ L in atTop, 2 * (C * Real.logb 2 L ^ r) ≤ L ^ (8 - κ) := by
  have hs : (0 : ℝ) < 8 - κ := by linarith
  have h1 := (isLittleO_log_rpow_rpow_atTop r hs).const_mul_left (2 * C / Real.log 2 ^ r)
  have h2 : (fun x : ℝ => 2 * C / Real.log 2 ^ r * Real.log x ^ r) =ᶠ[atTop]
      fun x => 2 * (C * Real.logb 2 x ^ r) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.logb, Real.div_rpow (Real.log_nonneg hx) (Real.log_pos (by norm_num)).le]
    field_simp
  have h3 := (h1.congr' h2 EventuallyEq.rfl).bound (zero_lt_one)
  filter_upwards [h3, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at hx
  exact (le_abs_self _).trans hx

/-- **Plateau remark after eq:tL.**  If the exponent of the oscillating-mode weight is
multiplied by a power `u_L^r = (log₂ L)^r`, the clock still wins: eventually in `L`, on the rank
cell `log₂ L ≤ u`, `exp(C u_L^r L^κ) / T'(u) ≤ exp(-L^8/2)`. -/
theorem eventually_exp_logb_div_clockDeriv_le (C κ r : ℝ) (hκ : κ < 8) :
    ∀ᶠ L in atTop, ∀ u, Real.logb 2 L ≤ u →
      Real.exp (C * Real.logb 2 L ^ r * L ^ κ) / clockDeriv u ≤ Real.exp (-(L ^ 8) / 2) := by
  filter_upwards [eventually_two_mul_logb_rpow_le C κ r hκ, eventually_ge_atTop (1 : ℝ)]
    with L hC hL u hu
  have hL0 : 0 < L := by linarith
  calc Real.exp (C * Real.logb 2 L ^ r * L ^ κ) / clockDeriv u
      ≤ Real.exp (C * Real.logb 2 L ^ r * L ^ κ) / Real.exp (L ^ 8) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
          (exp_pow_le_clockDeriv hL hu)
    _ ≤ Real.exp (-(L ^ 8) / 2) := exp_div_exp_le hL0 hC


/-! ## eq:cos: the Mellin transform of `cos(2 a^u)` on `[1, ∞)` is entire -/

/-- eq:cos: `cos² x = 1/2 + cos(2x)/2`. -/
theorem cos_sq_eq (x : ℝ) : Real.cos x ^ 2 = 1 / 2 + Real.cos (2 * x) / 2 := Real.cos_sq x

section MellinCos

variable {a : ℝ}

/-- The tail `u ↦ sin(2 a^u) / a^u` on `u > 1`, extended by zero to `ℝ`. It decays like `a^{-u}`,
so its Mellin transform is entire. -/
def sinTail (a : ℝ) : ℝ → ℂ :=
  Set.indicator (Set.Ioi 1) fun u => ((Real.sin (2 * a ^ u) / a ^ u : ℝ) : ℂ)

/-- The entire function obtained from the Mellin transform of `u ↦ cos(2 a^u)` on `[1, ∞)` after
one integration by parts (using `cos(2a^u) = ∂_u sin(2a^u) / (2 a^u log a)`). -/
def mellinCosTail (a : ℝ) (s : ℂ) : ℂ :=
  -((Real.sin (2 * a) / (2 * a * Real.log a) : ℝ) : ℂ)
    - ((s - 1) / (2 * Real.log a) * mellin (sinTail a) (s - 1) - mellin (sinTail a) s / 2)

/-- `u ↦ a^u` is continuous for `a > 0`. -/
theorem continuous_const_rpow' (ha : 0 < a) : Continuous fun u : ℝ => a ^ u :=
  continuous_const.rpow continuous_id fun _ => Or.inl ha.ne'

/-- `|sin(2a^u)/a^u| ≤ a^{-u}`. -/
theorem norm_sinTail_le (ha : 0 < a) (u : ℝ) :
    ‖sinTail a u‖ ≤ Real.exp (-Real.log a * u) := by
  unfold sinTail
  by_cases hu : u ∈ Set.Ioi 1
  · rw [Set.indicator_of_mem hu, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos ha u), Real.rpow_def_of_pos ha, neg_mul, Real.exp_neg,
      div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (Real.exp_pos _).le) (Real.abs_sin_le_one _)
  · rw [Set.indicator_of_notMem hu, norm_zero]
    exact (Real.exp_pos _).le

/-- Exponential decay of the tail at `∞`. -/
theorem sinTail_isBigO_top (ha : 0 < a) :
    sinTail a =O[atTop] fun t => Real.exp (-Real.log a * t) :=
  Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun u => by
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact norm_sinTail_le ha u)

/-- The tail vanishes near `0`. -/
theorem sinTail_isBigO_bot (b : ℝ) : sinTail a =O[𝓝[>] 0] (· ^ (-b)) := by
  have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), sinTail a t = 0 := by
    have : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
    filter_upwards [this] with t ht
    exact Set.indicator_of_notMem (by simpa using (Set.mem_Iio.1 ht).le) _
  exact Asymptotics.IsBigO.of_bound 0 (by
    filter_upwards [h0] with t ht
    simp [ht])

/-- The tail is locally integrable. -/
theorem locallyIntegrable_sinTail (ha : 0 < a) : LocallyIntegrable (sinTail a) := by
  apply LocallyIntegrable.indicator _ measurableSet_Ioi
  apply Continuous.locallyIntegrable
  have hcont := continuous_const_rpow' ha
  exact Complex.continuous_ofReal.comp
    ((Real.continuous_sin.comp (hcont.const_mul 2)).div hcont fun u => (Real.rpow_pos_of_pos ha u).ne')

/-- The Mellin transform of the tail is entire. -/
theorem differentiable_mellin_sinTail (ha : 1 < a) : Differentiable ℂ (mellin (sinTail a)) :=
  fun z => mellin_differentiableAt_of_isBigO_rpow_exp (Real.log_pos ha)
    ((locallyIntegrable_sinTail (by linarith)).locallyIntegrableOn _)
    (sinTail_isBigO_top (by linarith)) (sinTail_isBigO_bot (z.re - 1)) (by linarith)

/-- The Mellin integral of the tail converges absolutely for every `z`. -/
theorem mellinConvergent_sinTail (ha : 1 < a) (z : ℂ) : MellinConvergent (sinTail a) z :=
  mellinConvergent_of_isBigO_rpow_exp (Real.log_pos ha)
    ((locallyIntegrable_sinTail (by linarith)).locallyIntegrableOn _)
    (sinTail_isBigO_top (by linarith)) (sinTail_isBigO_bot (z.re - 1)) (by linarith)

/-- `u^{z-1} sin(2a^u)/a^u` is integrable on `(1, ∞)` for every `z`. -/
theorem integrableOn_sinTail (ha : 1 < a) (z : ℂ) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (z - 1) * ((Real.sin (2 * a ^ u) / a ^ u : ℝ) : ℂ))
      (Set.Ioi 1) := by
  refine ((mellinConvergent_sinTail ha z).mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun
    (fun u hu => ?_) measurableSet_Ioi
  simp [sinTail, Set.indicator_of_mem hu]

/-- The Mellin transform of the tail is an integral over `(1, ∞)`. -/
theorem mellin_sinTail_eq (z : ℂ) :
    mellin (sinTail a) z =
      ∫ u : ℝ in Set.Ioi 1, (u : ℂ) ^ (z - 1) * ((Real.sin (2 * a ^ u) / a ^ u : ℝ) : ℂ) := by
  rw [mellin, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi zero_le_one)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp [sinTail, Set.indicator_of_mem hu]
  · intro u hu
    simp [sinTail, Set.indicator_of_notMem hu.2]

/-- The truncated Mellin integrals of the tail converge. -/
theorem tendsto_integral_sinTail (ha : 1 < a) (z : ℂ) :
    Tendsto (fun R => ∫ u in (1 : ℝ)..R,
        (u : ℂ) ^ (z - 1) * ((Real.sin (2 * a ^ u) / a ^ u : ℝ) : ℂ)) atTop
      (𝓝 (mellin (sinTail a) z)) := by
  rw [mellin_sinTail_eq]
  exact intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_sinTail ha z) tendsto_id


/-- One integration by parts on `[1, R]` for eq:cos, using
`cos(2a^u) = ∂_u sin(2a^u) / (2 a^u log a)`. -/
theorem integral_cos_eq_ibp (ha : 1 < a) (s : ℂ) {R : ℝ} (hR : 1 ≤ R) :
    ∫ u in (1 : ℝ)..R, (u : ℂ) ^ (s - 1) * (Real.cos (2 * a ^ u) : ℂ) =
      (R : ℂ) ^ (s - 1) * ((Real.sin (2 * a ^ R) / (2 * Real.log a * a ^ R) : ℝ) : ℂ)
      - ((Real.sin (2 * a) / (2 * a * Real.log a) : ℝ) : ℂ)
      - ((s - 1) / (2 * Real.log a) *
            (∫ u in (1 : ℝ)..R, (u : ℂ) ^ (s - 1 - 1) * ((Real.sin (2 * a ^ u) / a ^ u : ℝ) : ℂ))
          - (∫ u in (1 : ℝ)..R,
              (u : ℂ) ^ (s - 1) * ((Real.sin (2 * a ^ u) / a ^ u : ℝ) : ℂ)) / 2) := by
  have ha0 : 0 < a := by linarith
  have hc : 0 < Real.log a := Real.log_pos ha
  set c := Real.log a with hc_def
  have hc0 : c ≠ 0 := hc.ne'
  have hapos : ∀ u : ℝ, 0 < a ^ u := fun u => Real.rpow_pos_of_pos ha0 u
  have hcont := continuous_const_rpow' ha0
  have hpos : ∀ x ∈ Set.uIcc (1 : ℝ) R, 0 < x := fun x hx => by
    rw [Set.uIcc_of_le hR] at hx
    linarith [hx.1]
  have hpowc : ∀ r : ℂ, ContinuousOn (fun y : ℝ => (y : ℂ) ^ r) (Set.uIcc 1 R) := fun r x hx =>
    (Complex.continuousAt_ofReal_cpow_const x r (Or.inr (hpos x hx).ne')).continuousWithinAt
  have hrc : ∀ f : ℝ → ℝ, Continuous f → ContinuousOn (fun y => (f y : ℂ)) (Set.uIcc 1 R) :=
    fun f hf => (Complex.continuous_ofReal.comp hf).continuousOn
  -- the two factors of the integration by parts
  have hUd : ∀ x ∈ Set.uIcc (1 : ℝ) R, HasDerivAt
      (fun u : ℝ => (u : ℂ) ^ (s - 1) * (((2 * c * a ^ u)⁻¹ : ℝ) : ℂ))
      ((s - 1) * (x : ℂ) ^ (s - 1 - 1) * (((2 * c * a ^ x)⁻¹ : ℝ) : ℂ)
        - (x : ℂ) ^ (s - 1) * (((2 * a ^ x)⁻¹ : ℝ) : ℂ)) x := by
    intro x hx
    have hx0 := hpos x hx
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (s - 1)) ((s - 1) * (x : ℂ) ^ (s - 1 - 1)) x := by
      have := ((hasDerivAt_id' (x : ℂ)).cpow_const (c := s - 1)
        (Complex.ofReal_mem_slitPlane.2 hx0)).comp_ofReal
      simpa using this
    have h2 : HasDerivAt (fun y : ℝ => (2 * c * a ^ y)⁻¹)
        (-(2 * c * (a ^ x * c)) / (2 * c * a ^ x) ^ 2) x :=
      ((Real.hasStrictDerivAt_const_rpow ha0 x).hasDerivAt.const_mul (2 * c)).inv
        (mul_ne_zero (mul_ne_zero two_ne_zero hc.ne') (hapos x).ne')
    have h3 := h1.mul h2.ofReal_comp
    convert h3 using 1
    have key : (-(2 * c * (a ^ x * c)) / (2 * c * a ^ x) ^ 2 : ℝ) = -(2 * a ^ x)⁻¹ := by
      have := hapos x
      field_simp
    rw [key]
    push_cast
    ring
  have hVd : ∀ x ∈ Set.uIcc (1 : ℝ) R, HasDerivAt (fun u : ℝ => ((Real.sin (2 * a ^ u) : ℝ) : ℂ))
      ((Real.cos (2 * a ^ x) * (2 * (a ^ x * c)) : ℝ) : ℂ) x := fun x _ =>
    (((Real.hasStrictDerivAt_const_rpow ha0 x).hasDerivAt.const_mul 2).sin).ofReal_comp
  have hU'i : IntervalIntegrable (fun x : ℝ => (s - 1) * (x : ℂ) ^ (s - 1 - 1) *
      (((2 * c * a ^ x)⁻¹ : ℝ) : ℂ) - (x : ℂ) ^ (s - 1) * (((2 * a ^ x)⁻¹ : ℝ) : ℂ)) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    refine ((continuousOn_const.mul (hpowc _)).mul (hrc _ ?_)).sub ((hpowc _).mul (hrc _ ?_))
    · exact (continuous_const.mul hcont).inv₀ fun u =>
        mul_ne_zero (mul_ne_zero two_ne_zero hc.ne') (hapos u).ne'
    · exact (continuous_const.mul hcont).inv₀ fun u => mul_ne_zero two_ne_zero (hapos u).ne'
  have hV'i : IntervalIntegrable
      (fun x : ℝ => ((Real.cos (2 * a ^ x) * (2 * (a ^ x * c)) : ℝ) : ℂ)) volume 1 R := by
    apply Continuous.intervalIntegrable
    exact Complex.continuous_ofReal.comp ((Real.continuous_cos.comp (continuous_const.mul hcont)).mul
      (continuous_const.mul (hcont.mul continuous_const)))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hUd hVd hU'i hV'i
  have hsinc : Continuous fun u : ℝ => Real.sin (2 * a ^ u) / a ^ u :=
    (Real.continuous_sin.comp (continuous_const.mul hcont)).div hcont fun u => (hapos u).ne'
  have hint : ∀ r : ℂ, IntervalIntegrable
      (fun u : ℝ => (u : ℂ) ^ r * ((Real.sin (2 * a ^ u) / a ^ u : ℝ) : ℂ)) volume 1 R :=
    fun r => ((hpowc r).mul (hrc _ hsinc)).intervalIntegrable
  have hlhs : ∫ u in (1 : ℝ)..R, (u : ℂ) ^ (s - 1) * (Real.cos (2 * a ^ u) : ℂ) =
      ∫ u in (1 : ℝ)..R, (u : ℂ) ^ (s - 1) * (((2 * c * a ^ u)⁻¹ : ℝ) : ℂ) *
        ((Real.cos (2 * a ^ u) * (2 * (a ^ u * c)) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have := hapos u
    rw [mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp
  have hrhs : ∫ u in (1 : ℝ)..R, ((s - 1) * (u : ℂ) ^ (s - 1 - 1) * (((2 * c * a ^ u)⁻¹ : ℝ) : ℂ)
        - (u : ℂ) ^ (s - 1) * (((2 * a ^ u)⁻¹ : ℝ) : ℂ)) * ((Real.sin (2 * a ^ u) : ℝ) : ℂ) =
      (s - 1) / (2 * c) *
          (∫ u in (1 : ℝ)..R, (u : ℂ) ^ (s - 1 - 1) * ((Real.sin (2 * a ^ u) / a ^ u : ℝ) : ℂ))
        - (∫ u in (1 : ℝ)..R, (u : ℂ) ^ (s - 1) * ((Real.sin (2 * a ^ u) / a ^ u : ℝ) : ℂ)) / 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_sub ((hint _).const_mul _) ((hint _).div_const 2)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hA := hapos u
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    generalize a ^ u = A at hA ⊢
    have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    push_cast
    field_simp
  rw [hlhs, hibp, hrhs]
  have hb1 : ((1 : ℝ) : ℂ) ^ (s - 1) * (((2 * c * a ^ (1 : ℝ))⁻¹ : ℝ) : ℂ) *
      ((Real.sin (2 * a ^ (1 : ℝ)) : ℝ) : ℂ) = ((Real.sin (2 * a) / (2 * a * c) : ℝ) : ℂ) := by
    rw [Real.rpow_one, Complex.ofReal_one, Complex.one_cpow, one_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have hbR : (R : ℂ) ^ (s - 1) * (((2 * c * a ^ R)⁻¹ : ℝ) : ℂ) * ((Real.sin (2 * a ^ R) : ℝ) : ℂ) =
      (R : ℂ) ^ (s - 1) * ((Real.sin (2 * a ^ R) / (2 * c * a ^ R) : ℝ) : ℂ) := by
    rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_eq_div]
  rw [hb1, hbR]

/-- **eq:cos, convergence at every `s`.**  For `a > 1` and every `s ∈ ℂ`, the improper Mellin
integral `∫_1^R u^{s-1} cos(2a^u) du` converges as `R → ∞`, to `mellinCosTail a s`. -/
theorem tendsto_integral_cos_mellinCosTail (ha : 1 < a) (s : ℂ) :
    Tendsto (fun R => ∫ u in (1 : ℝ)..R, (u : ℂ) ^ (s - 1) * (Real.cos (2 * a ^ u) : ℂ)) atTop
      (𝓝 (mellinCosTail a s)) := by
  have ha0 : 0 < a := by linarith
  have hc : 0 < Real.log a := Real.log_pos ha
  have hB : Tendsto (fun R : ℝ =>
      (R : ℂ) ^ (s - 1) * ((Real.sin (2 * a ^ R) / (2 * Real.log a * a ^ R) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s - 1).re (Real.log a) hc).mul_const
      (2 * Real.log a)⁻¹
    rw [zero_mul] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hAR := Real.rpow_pos_of_pos ha0 R
    have hden : 0 < 2 * Real.log a * a ^ R := mul_pos (mul_pos two_pos hc) hAR
    have hbd : |Real.sin (2 * a ^ R) / (2 * Real.log a * a ^ R)| ≤
        Real.exp (-Real.log a * R) * (2 * Real.log a)⁻¹ := by
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, Real.rpow_def_of_pos ha0]
      have hc0 : Real.log a ≠ 0 := hc.ne'
      have h1 : Real.exp (-Real.log a * R) * (2 * Real.log a)⁻¹ *
          (2 * Real.log a * Real.exp (Real.log a * R)) = 1 := by
        rw [neg_mul, Real.exp_neg]
        field_simp
      rw [h1]
      exact Real.abs_sin_le_one _
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hR, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc (R ^ (s - 1).re)]
    exact mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hR.le _)
  have hlim := (hB.sub (tendsto_const_nhds
      (x := ((Real.sin (2 * a) / (2 * a * Real.log a) : ℝ) : ℂ)))).sub
    (((tendsto_const_nhds (x := (s - 1) / (2 * Real.log a))).mul
      (tendsto_integral_sinTail ha (s - 1))).sub
      ((tendsto_integral_sinTail ha s).div_const 2))
  have heq : ∀ᶠ R : ℝ in atTop,
      (R : ℂ) ^ (s - 1) * ((Real.sin (2 * a ^ R) / (2 * Real.log a * a ^ R) : ℝ) : ℂ)
      - ((Real.sin (2 * a) / (2 * a * Real.log a) : ℝ) : ℂ)
      - ((s - 1) / (2 * Real.log a) *
            (∫ u in (1 : ℝ)..R, (u : ℂ) ^ (s - 1 - 1) * ((Real.sin (2 * a ^ u) / a ^ u : ℝ) : ℂ))
          - (∫ u in (1 : ℝ)..R,
              (u : ℂ) ^ (s - 1) * ((Real.sin (2 * a ^ u) / a ^ u : ℝ) : ℂ)) / 2) =
      ∫ u in (1 : ℝ)..R, (u : ℂ) ^ (s - 1) * (Real.cos (2 * a ^ u) : ℂ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (integral_cos_eq_ibp ha s hR).symm
  have hval : mellinCosTail a s = 0 - ((Real.sin (2 * a) / (2 * a * Real.log a) : ℝ) : ℂ)
      - ((s - 1) / (2 * Real.log a) * mellin (sinTail a) (s - 1) - mellin (sinTail a) s / 2) := by
    unfold mellinCosTail
    ring
  rw [hval]
  exact hlim.congr' heq

/-- **eq:cos, no poles.**  The continuation `mellinCosTail a` of the Mellin transform of
`cos(2 a^u)` on `[1, ∞)` is entire. -/
theorem differentiable_mellinCosTail (ha : 1 < a) : Differentiable ℂ (mellinCosTail a) := by
  have hM := differentiable_mellin_sinTail ha
  unfold mellinCosTail
  fun_prop

/-- For `Re s < 0` the Mellin integral of `cos(2a^u)` on `(1, ∞)` converges absolutely and
equals `mellinCosTail a s`; so `mellinCosTail a` is its analytic continuation. -/
theorem integral_Ioi_cos_eq_mellinCosTail (ha : 1 < a) {s : ℂ} (hs : s.re < 0) :
    ∫ u : ℝ in Set.Ioi 1, (u : ℂ) ^ (s - 1) * (Real.cos (2 * a ^ u) : ℂ) = mellinCosTail a s := by
  have hint : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * (Real.cos (2 * a ^ u) : ℂ))
      (Set.Ioi 1) := by
    refine (integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos).mul_bdd (c := 1) ?_ ?_
    · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul (continuous_const_rpow' (by linarith))))).aestronglyMeasurable
    · exact Eventually.of_forall fun u => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id)
    (tendsto_integral_cos_mellinCosTail ha s)

/-- **eq:cos, Mellin averaging of `cos²(a^u)`.**  For every `s`, the Mellin integral of
`cos²(a^u) - 1/2` on `[1, ∞)` converges to the entire function `mellinCosTail a s / 2`. -/
theorem tendsto_integral_cos_sq_sub_half (ha : 1 < a) (s : ℂ) :
    Tendsto (fun R => ∫ u in (1 : ℝ)..R,
        (u : ℂ) ^ (s - 1) * ((Real.cos (a ^ u) ^ 2 - 1 / 2 : ℝ) : ℂ)) atTop
      (𝓝 (mellinCosTail a s / 2)) := by
  refine ((tendsto_integral_cos_mellinCosTail ha s).div_const 2).congr fun R => ?_
  rw [← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [Real.cos_sq]
  push_cast
  ring

/-- **eq:cos, Mellin transform of `cos²(a^u)`.**  For `Re s < 0`,
`∫_1^∞ u^{s-1} cos²(a^u) du = -1/(2s) + mellinCosTail a s / 2`: the only pole is the one of the
constant `1/2`, at `s = 0`. -/
theorem integral_Ioi_cos_sq (ha : 1 < a) {s : ℂ} (hs : s.re < 0) :
    ∫ u : ℝ in Set.Ioi 1, (u : ℂ) ^ (s - 1) * ((Real.cos (a ^ u) ^ 2 : ℝ) : ℂ) =
      -1 / (2 * s) + mellinCosTail a s / 2 := by
  have hs1 : (s - 1).re < -1 := by simp; linarith
  have hcpow := integrableOn_Ioi_cpow_of_lt hs1 one_pos
  have hint : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * (Real.cos (2 * a ^ u) : ℂ))
      (Set.Ioi 1) := by
    refine hcpow.mul_bdd (c := 1) ?_ ?_
    · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul (continuous_const_rpow' (by linarith))))).aestronglyMeasurable
    · exact Eventually.of_forall fun u => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
  have h1 : ∫ u : ℝ in Set.Ioi 1, (u : ℂ) ^ (s - 1) = -1 / s := by
    rw [integral_Ioi_cpow_of_lt hs1 one_pos]
    simp
  have hpt : ∀ u : ℝ, (u : ℂ) ^ (s - 1) * ((Real.cos (a ^ u) ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (u : ℂ) ^ (s - 1) +
        (1 / 2 : ℂ) * ((u : ℂ) ^ (s - 1) * (Real.cos (2 * a ^ u) : ℂ)) := by
    intro u
    rw [Real.cos_sq]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_add (hcpow.const_mul _) (hint.const_mul _), integral_const_mul, integral_const_mul,
    h1, integral_Ioi_cos_eq_mellinCosTail ha hs]
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  field_simp

end MellinCos


/-! ## Oscillating modes on a rank cell (eq:MFph-MPiFph) -/

/-- **One integration by parts for an oscillating mode** (first-derivative estimate).  Let the
clock `T` be `C²` on `[a, b]` with `T' ≥ m > 0` and `T'' ≥ 0`, let `λ ≠ 0`, and let `g` be a `C¹`
amplitude with `‖g‖ ≤ G`. Then
`‖∫_a^b g e^{iλT}‖ ≤ (3G + ∫_a^b ‖g'‖) / (|λ| m)`. -/
theorem norm_integral_mul_exp_le {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℂ} {T T' T'' : ℝ → ℝ}
    {lam m G : ℝ} (hlam : lam ≠ 0) (hm : 0 < m)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Set.uIcc a b))
    (hT : ∀ x ∈ Set.uIcc a b, HasDerivAt T (T' x) x)
    (hT' : ∀ x ∈ Set.uIcc a b, HasDerivAt T' (T'' x) x) (hT'' : ContinuousOn T'' (Set.uIcc a b))
    (hT'm : ∀ x ∈ Set.uIcc a b, m ≤ T' x) (hT''0 : ∀ x ∈ Set.uIcc a b, 0 ≤ T'' x)
    (hG : ∀ x ∈ Set.uIcc a b, ‖g x‖ ≤ G) :
    ‖∫ x in a..b, g x * Complex.exp (lam * T x * Complex.I)‖ ≤
      (3 * G + ∫ x in a..b, ‖g' x‖) / (|lam| * m) := by
  have hT'pos : ∀ x ∈ Set.uIcc a b, 0 < T' x := fun x hx => hm.trans_le (hT'm x hx)
  have haa : a ∈ Set.uIcc a b := Set.left_mem_uIcc
  have hbb : b ∈ Set.uIcc a b := Set.right_mem_uIcc
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG a haa)
  have hgc : ContinuousOn g (Set.uIcc a b) := fun x hx =>
    (hg x hx).continuousAt.continuousWithinAt
  have hT'c : ContinuousOn T' (Set.uIcc a b) := fun x hx =>
    (hT' x hx).continuousAt.continuousWithinAt
  -- `r = 1/T'` and its derivative `r' = -T''/T'^2 ≤ 0`
  set r : ℝ → ℝ := fun x => (T' x)⁻¹ with hr_def
  set r' : ℝ → ℝ := fun x => -T'' x / T' x ^ 2 with hr'_def
  have hr : ∀ x ∈ Set.uIcc a b, HasDerivAt r (r' x) x := fun x hx =>
    (hT' x hx).inv (hT'pos x hx).ne'
  have hrc : ContinuousOn r (Set.uIcc a b) := fun x hx => (hr x hx).continuousAt.continuousWithinAt
  have hr'c : ContinuousOn r' (Set.uIcc a b) :=
    hT''.neg.div (hT'c.pow 2) fun x hx => pow_ne_zero 2 (hT'pos x hx).ne'
  have hrm : ∀ x ∈ Set.uIcc a b, r x ≤ m⁻¹ := fun x hx => inv_anti₀ hm (hT'm x hx)
  have hr0 : ∀ x ∈ Set.uIcc a b, 0 < r x := fun x hx => inv_pos.2 (hT'pos x hx)
  have hr'0 : ∀ x ∈ Set.uIcc a b, r' x ≤ 0 := fun x hx =>
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hT''0 x hx)) (sq_nonneg _)
  -- the phase and the prefactor `(iλ)⁻¹`
  set κ : ℂ := ((lam : ℂ) * Complex.I)⁻¹ with hκ_def
  have hκn : ‖κ‖ = |lam|⁻¹ := by
    rw [hκ_def, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  set φ : ℝ → ℂ := fun x => Complex.exp (lam * T x * Complex.I) with hφ_def
  have hφ : ∀ x ∈ Set.uIcc a b, HasDerivAt φ (φ x * (lam * T' x * Complex.I)) x := fun x hx =>
    ((((hT x hx).ofReal_comp).const_mul (lam : ℂ)).mul_const Complex.I).cexp
  have hφn : ∀ x, ‖φ x‖ = 1 := fun x => by
    simp only [hφ_def]
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hφc : ContinuousOn φ (Set.uIcc a b) := fun x hx =>
    (hφ x hx).continuousAt.continuousWithinAt
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => κ * (g x * r x))
      (κ * (g' x * r x + g x * r' x)) x := fun x hx =>
    ((hg x hx).mul (hr x hx).ofReal_comp).const_mul κ
  have hu'c : ContinuousOn (fun x => κ * (g' x * r x + g x * r' x)) (Set.uIcc a b) :=
    continuousOn_const.mul ((hg'.mul (Complex.continuous_ofReal.comp_continuousOn hrc)).add
      (hgc.mul (Complex.continuous_ofReal.comp_continuousOn hr'c)))
  have hv'i : IntervalIntegrable (fun x => φ x * (lam * T' x * Complex.I)) volume a b :=
    (hφc.mul ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hT'c)).mul
      continuousOn_const)).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hφ hu'c.intervalIntegrable hv'i
  have hlhs : ∫ x in a..b, g x * Complex.exp (lam * T x * Complex.I) =
      ∫ x in a..b, κ * (g x * r x) * (φ x * (lam * T' x * Complex.I)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have h1 : (T' x : ℂ) ≠ 0 := by exact_mod_cast (hT'pos x hx).ne'
    have h2 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
    simp only [hκ_def, hφ_def, hr_def]
    push_cast
    field_simp
  rw [hlhs, hibp]
  -- boundary terms
  have hbd : ∀ x ∈ Set.uIcc a b, ‖κ * (g x * r x) * φ x‖ ≤ |lam|⁻¹ * (G * m⁻¹) := by
    intro x hx
    rw [norm_mul, norm_mul, norm_mul, hφn, hκn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hr0 x hx), mul_one]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hG x hx) (hrm x hx) (hr0 x hx).le hG0)
      (inv_nonneg.2 (abs_nonneg _))
  -- the remaining integral
  have hr'i : IntervalIntegrable r' volume a b := hr'c.intervalIntegrable
  have hg'n : IntervalIntegrable (fun x => ‖g' x‖) volume a b := hg'.norm.intervalIntegrable
  have hint_bd : ‖∫ x in a..b, κ * (g' x * r x + g x * r' x) * φ x‖ ≤
      |lam|⁻¹ * ((∫ x in a..b, ‖g' x‖) * m⁻¹ + G * m⁻¹) := by
    calc ‖∫ x in a..b, κ * (g' x * r x + g x * r' x) * φ x‖
        ≤ ∫ x in a..b, ‖κ * (g' x * r x + g x * r' x) * φ x‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ x in a..b, |lam|⁻¹ * (‖g' x‖ * m⁻¹ + G * (-r' x)) := by
          apply intervalIntegral.integral_mono_on hab
          · exact (hu'c.mul hφc).norm.intervalIntegrable
          · exact (continuousOn_const.mul ((hg'.norm.mul continuousOn_const).add
              (continuousOn_const.mul hr'c.neg))).intervalIntegrable
          · intro x hx
            have hx' : x ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
            rw [norm_mul, norm_mul, hφn, hκn, mul_one]
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (abs_nonneg _))
            calc ‖g' x * r x + g x * r' x‖ ≤ ‖g' x * r x‖ + ‖g x * r' x‖ := norm_add_le _ _
              _ = ‖g' x‖ * r x + ‖g x‖ * (-r' x) := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                  Real.norm_eq_abs, abs_of_pos (hr0 x hx'), abs_of_nonpos (hr'0 x hx')]
              _ ≤ ‖g' x‖ * m⁻¹ + G * (-r' x) :=
                add_le_add (mul_le_mul_of_nonneg_left (hrm x hx') (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right (hG x hx') (neg_nonneg.2 (hr'0 x hx')))
      _ = |lam|⁻¹ * ((∫ x in a..b, ‖g' x‖) * m⁻¹ + G * (r a - r b)) := by
          have h1 : IntervalIntegrable (fun x => ‖g' x‖ * m⁻¹) volume a b := hg'n.mul_const _
          have h2 : IntervalIntegrable (fun x => G * -r' x) volume a b := hr'i.neg.const_mul G
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
            intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hr hr'i]
          ring
      _ ≤ |lam|⁻¹ * ((∫ x in a..b, ‖g' x‖) * m⁻¹ + G * m⁻¹) := by
          have : r a - r b ≤ m⁻¹ := by linarith [hrm a haa, hr0 b hbb]
          gcongr
  calc ‖κ * (g b * r b) * φ b - κ * (g a * r a) * φ a -
        ∫ x in a..b, κ * (g' x * r x + g x * r' x) * φ x‖
      ≤ ‖κ * (g b * r b) * φ b‖ + ‖κ * (g a * r a) * φ a‖ +
          ‖∫ x in a..b, κ * (g' x * r x + g x * r' x) * φ x‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ |lam|⁻¹ * (G * m⁻¹) + |lam|⁻¹ * (G * m⁻¹) +
          |lam|⁻¹ * ((∫ x in a..b, ‖g' x‖) * m⁻¹ + G * m⁻¹) :=
        add_le_add (add_le_add (hbd b hbb) (hbd a haa)) hint_bd
    _ = (3 * G + ∫ x in a..b, ‖g' x‖) / (|lam| * m) := by
        have : |lam| ≠ 0 := abs_ne_zero.2 hlam
        field_simp
        ring


/-- A finite sum of nonzero modes `∑_h c_h e^{iλ_h T}` against a `C¹` amplitude `g`:
`‖∫_a^b g ∑_h c_h e^{iλ_h T}‖ ≤ (3G + ∫_a^b ‖g'‖) / m · ∑_h |c_h / λ_h|`. -/
theorem norm_integral_mul_sum_exp_le {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℂ}
    {T T' T'' : ℝ → ℝ} {m G : ℝ} (hm : 0 < m)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Set.uIcc a b))
    (hT : ∀ x ∈ Set.uIcc a b, HasDerivAt T (T' x) x)
    (hT' : ∀ x ∈ Set.uIcc a b, HasDerivAt T' (T'' x) x) (hT'' : ContinuousOn T'' (Set.uIcc a b))
    (hT'm : ∀ x ∈ Set.uIcc a b, m ≤ T' x) (hT''0 : ∀ x ∈ Set.uIcc a b, 0 ≤ T'' x)
    (hG : ∀ x ∈ Set.uIcc a b, ‖g x‖ ≤ G)
    {H : Type*} (S : Finset H) (coef : H → ℂ) (lam : H → ℝ) (hlam : ∀ h ∈ S, lam h ≠ 0) :
    ‖∫ x in a..b, g x * ∑ h ∈ S, coef h * Complex.exp (lam h * T x * Complex.I)‖ ≤
      (3 * G + ∫ x in a..b, ‖g' x‖) / m * ∑ h ∈ S, ‖coef h‖ / |lam h| := by
  have hgc : ContinuousOn g (Set.uIcc a b) := fun x hx =>
    (hg x hx).continuousAt.continuousWithinAt
  have hTc : ContinuousOn T (Set.uIcc a b) := fun x hx =>
    (hT x hx).continuousAt.continuousWithinAt
  have hint : ∀ h ∈ S, IntervalIntegrable
      (fun x => coef h * (g x * Complex.exp (lam h * T x * Complex.I))) volume a b :=
    fun h _ => (continuousOn_const.mul (hgc.mul (Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hTc)).mul
        continuousOn_const)))).intervalIntegrable
  have hpt : ∀ x, g x * ∑ h ∈ S, coef h * Complex.exp (lam h * T x * Complex.I) =
      ∑ h ∈ S, coef h * (g x * Complex.exp (lam h * T x * Complex.I)) := fun x => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [intervalIntegral.integral_congr (fun x _ => hpt x), intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul]
  calc ‖∑ h ∈ S, coef h * ∫ x in a..b, g x * Complex.exp (lam h * T x * Complex.I)‖
      ≤ ∑ h ∈ S, ‖coef h * ∫ x in a..b, g x * Complex.exp (lam h * T x * Complex.I)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ h ∈ S, ‖coef h‖ * ((3 * G + ∫ x in a..b, ‖g' x‖) / (|lam h| * m)) :=
        Finset.sum_le_sum fun h hh => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_integral_mul_exp_le hab (hlam h hh) hm hg hg' hT
            hT' hT'' hT'm hT''0 hG) (norm_nonneg _)
    _ = (3 * G + ∫ x in a..b, ‖g' x‖) / m * ∑ h ∈ S, ‖coef h‖ / |lam h| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h hh => ?_
        have := abs_ne_zero.2 (hlam h hh)
        field_simp

/-- Derivative of `2^{8u}`. -/
theorem hasDerivAt_two_rpow (u : ℝ) :
    HasDerivAt (fun x : ℝ => (2 : ℝ) ^ (8 * x)) ((2 : ℝ) ^ (8 * u) * Real.log 2 * 8) u := by
  have h1 : HasDerivAt (fun x : ℝ => 8 * x) 8 u := by
    simpa using (hasDerivAt_id u).const_mul (8 : ℝ)
  exact (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2) (8 * u)).hasDerivAt.comp u h1

/-- `u ↦ 2^{8u}` is continuous. -/
theorem continuous_two_rpow : Continuous fun x : ℝ => (2 : ℝ) ^ (8 * x) :=
  continuous_const.rpow (continuous_const.mul continuous_id) fun _ => Or.inl two_ne_zero

/-- Second derivative of the clock, `T''(u) = (8 log 2)² 2^{8u} (1 + 2^{8u}) T(u) ≥ 0`. -/
def clockDeriv2 (u : ℝ) : ℝ :=
  (8 * Real.log 2) ^ 2 * (2 : ℝ) ^ (8 * u) * (1 + (2 : ℝ) ^ (8 * u)) * clock u

/-- `T'' = clockDeriv2`. -/
theorem hasDerivAt_clockDeriv (u : ℝ) : HasDerivAt clockDeriv (clockDeriv2 u) u := by
  have h2 := hasDerivAt_two_rpow u
  have h3 := (h2.mul_const (8 * Real.log 2)).mul h2.exp
  unfold clockDeriv2 clock
  unfold clockDeriv clock
  convert h3 using 1
  ring

/-- The clock speed is increasing: `T'' ≥ 0`. -/
theorem clockDeriv2_nonneg (u : ℝ) : 0 ≤ clockDeriv2 u := by
  unfold clockDeriv2 clock
  have : 0 < (2 : ℝ) ^ (8 * u) := Real.rpow_pos_of_pos two_pos _
  positivity

/-- `T''` is continuous. -/
theorem continuous_clockDeriv2 : Continuous clockDeriv2 := by
  unfold clockDeriv2 clock
  have := continuous_two_rpow
  fun_prop

/-- **eq:MFph-MPiFph, first line, on one rank cell.**  On the cell
`log₂ L ≤ u ≤ log₂ (L+1)`, let `∑_h c_h e^{iλ_h T(u)}` be a finite sum of nonzero modes of the
clock `T(u) = exp(2^{8u})` whose total weight satisfies `∑_h |c_h/λ_h| ≤ exp(C L^κ)` with `κ < 8`
(the input from analyticity in the phases), and let `g` be a `C¹` amplitude (e.g. `u^{s-1}`) with
`‖g‖ ≤ G` on the cell.  For `L ≥ max(1, (2C)^{1/(8-κ)})`,
`‖∫_cell g ∑_h c_h e^{iλ_h T}‖ ≤ (3G + ∫_cell ‖g'‖) · exp(-L^8/2)`. -/
theorem norm_integral_cell_le {C κ L : ℝ} (hκ : κ < 8) (hL : 1 ≤ L)
    (hLC : (2 * C) ^ (8 - κ)⁻¹ ≤ L) {g g' : ℝ → ℂ} {G : ℝ}
    (hg : ∀ x ∈ Set.uIcc (Real.logb 2 L) (Real.logb 2 (L + 1)), HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (Set.uIcc (Real.logb 2 L) (Real.logb 2 (L + 1))))
    (hG : ∀ x ∈ Set.uIcc (Real.logb 2 L) (Real.logb 2 (L + 1)), ‖g x‖ ≤ G)
    {H : Type*} (S : Finset H) (coef : H → ℂ) (lam : H → ℝ) (hlam : ∀ h ∈ S, lam h ≠ 0)
    (hW : ∑ h ∈ S, ‖coef h‖ / |lam h| ≤ Real.exp (C * L ^ κ)) :
    ‖∫ u in (Real.logb 2 L)..(Real.logb 2 (L + 1)),
        g u * ∑ h ∈ S, coef h * Complex.exp (lam h * clock u * Complex.I)‖ ≤
      (3 * G + ∫ u in (Real.logb 2 L)..(Real.logb 2 (L + 1)), ‖g' u‖) *
        Real.exp (-(L ^ 8) / 2) := by
  have hL0 : 0 < L := by linarith
  have hab : Real.logb 2 L ≤ Real.logb 2 (L + 1) :=
    Real.logb_le_logb_of_le (by norm_num) hL0 (by linarith)
  have hmem : ∀ x ∈ Set.uIcc (Real.logb 2 L) (Real.logb 2 (L + 1)), Real.logb 2 L ≤ x :=
    fun x hx => by
      rw [Set.uIcc_of_le hab] at hx
      exact hx.1
  have hm := Real.exp_pos (L ^ 8)
  have h := norm_integral_mul_sum_exp_le hab hm hg hg' (fun x _ => hasDerivAt_clock x)
    (fun x _ => hasDerivAt_clockDeriv x) continuous_clockDeriv2.continuousOn
    (fun x hx => exp_pow_le_clockDeriv hL (hmem x hx)) (fun x _ => clockDeriv2_nonneg x) hG
    S coef lam hlam
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG _ Set.left_mem_uIcc)
  have hK : 0 ≤ 3 * G + ∫ u in (Real.logb 2 L)..(Real.logb 2 (L + 1)), ‖g' u‖ :=
    add_nonneg (by linarith) (intervalIntegral.integral_nonneg hab fun u _ => norm_nonneg _)
  refine h.trans ?_
  calc (3 * G + ∫ u in (Real.logb 2 L)..(Real.logb 2 (L + 1)), ‖g' u‖) / Real.exp (L ^ 8) *
        ∑ h ∈ S, ‖coef h‖ / |lam h|
      ≤ (3 * G + ∫ u in (Real.logb 2 L)..(Real.logb 2 (L + 1)), ‖g' u‖) / Real.exp (L ^ 8) *
          Real.exp (C * L ^ κ) := mul_le_mul_of_nonneg_left hW (div_nonneg hK hm.le)
    _ = (3 * G + ∫ u in (Real.logb 2 L)..(Real.logb 2 (L + 1)), ‖g' u‖) *
          (Real.exp (C * L ^ κ) / Real.exp (L ^ 8)) := by ring
    _ ≤ (3 * G + ∫ u in (Real.logb 2 L)..(Real.logb 2 (L + 1)), ‖g' u‖) *
          Real.exp (-(L ^ 8) / 2) :=
        mul_le_mul_of_nonneg_left (exp_div_exp_le hL0 (two_mul_le_rpow_of_le hκ hL0 hLC)) hK

/-! ## Mode expansions with weighted ℓ¹ bounds -/

section ModeExpansion

variable {ι : Type*} [Fintype ι]

/-- The character `e^{i h·θ}` of the phase torus. -/
@[irreducible] def charθ (h : ι → ℤ) (θ : ι → ℝ) : ℂ :=
  Complex.exp (((∑ j, (h j : ℝ) * θ j : ℝ) : ℂ) * Complex.I)

/-- `|h|₁ = ∑ⱼ |hⱼ|`, as a real number. -/
def l1 (h : ι → ℤ) : ℝ := ∑ j, |(h j : ℝ)|

theorem norm_charθ (h : ι → ℤ) (θ : ι → ℝ) : ‖charθ h θ‖ = 1 := by
  unfold charθ
  exact Complex.norm_exp_ofReal_mul_I _

theorem charθ_add (h h' : ι → ℤ) (θ : ι → ℝ) :
    charθ (h + h') θ = charθ h θ * charθ h' θ := by
  unfold charθ
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  push_cast
  ring

theorem charθ_zero (θ : ι → ℝ) : charθ 0 θ = 1 := by
  simp [charθ]

theorem continuous_charθ (h : ι → ℤ) : Continuous (charθ h) := by
  unfold charθ
  fun_prop

theorem l1_nonneg (h : ι → ℤ) : 0 ≤ l1 h := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1_add_le (h h' : ι → ℤ) : l1 (h + h') ≤ l1 h + l1 h' := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Pi.add_apply, Int.cast_add]
  exact abs_add_le _ _

theorem l1_zero : l1 (0 : ι → ℤ) = 0 := by simp [l1]

/-- `f` has an absolutely convergent mode expansion `f(θ) = ∑_j a_j e^{i h_j·θ}` whose
`ρ`-weighted ℓ¹ norm `∑_j |a_j| e^{ρ |h_j|₁}` is at most `W`.  For `ρ > 0` this is the
quantitative form of analyticity of `f` in the strip `|Im θ| ≤ ρ` used for eq:MFph-MPiFph. -/
def HasModeExp (ρ : ℝ) (f : (ι → ℝ) → ℂ) (W : ℝ) : Prop :=
  ∃ (J : Type) (_ : Countable J) (a : J → ℂ) (h : J → ι → ℤ) (w : ℝ),
    HasSum (fun j => ‖a j‖ * Real.exp (ρ * l1 (h j))) w ∧ w ≤ W ∧
    ∀ θ, HasSum (fun j => a j * charθ (h j) θ) (f θ)

namespace HasModeExp

variable {ρ W W' : ℝ} {f g : (ι → ℝ) → ℂ}

theorem weight_nonneg {J : Type*} (a : J → ℂ) (h : J → ι → ℤ) (j : J) :
    0 ≤ ‖a j‖ * Real.exp (ρ * l1 (h j)) := by positivity

theorem norm_le_weight (hρ : 0 ≤ ρ) {J : Type*} (a : J → ℂ) (h : J → ι → ℤ) (j : J) :
    ‖a j‖ ≤ ‖a j‖ * Real.exp (ρ * l1 (h j)) :=
  le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (l1_nonneg _)))

theorem nonneg (hf : HasModeExp ρ f W) : 0 ≤ W := by
  obtain ⟨J, _, a, h, w, hw, hwW, -⟩ := hf
  exact (hasSum_le (fun j => weight_nonneg a h j) hasSum_zero hw).trans hwW

theorem mono (hf : HasModeExp ρ f W) (hW : W ≤ W') : HasModeExp ρ f W' := by
  obtain ⟨J, hJ, a, h, w, hw, hwW, hf⟩ := hf
  exact ⟨J, hJ, a, h, w, hw, hwW.trans hW, hf⟩

theorem congr (hf : HasModeExp ρ f W) (hfg : ∀ θ, f θ = g θ) : HasModeExp ρ g W := by
  obtain ⟨J, hJ, a, h, w, hw, hwW, hf⟩ := hf
  exact ⟨J, hJ, a, h, w, hw, hwW, fun θ => hfg θ ▸ hf θ⟩

/-- A single mode `c e^{i k·θ}`. -/
theorem char (c : ℂ) (k : ι → ℤ) :
    HasModeExp ρ (fun θ => c * charθ k θ) (‖c‖ * Real.exp (ρ * l1 k)) :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => k, ‖c‖ * Real.exp (ρ * l1 k),
    hasSum_unique _, le_rfl, fun _ => hasSum_unique _⟩

/-- A constant. -/
theorem const (c : ℂ) : HasModeExp ρ (fun _ : ι → ℝ => c) ‖c‖ :=
  ((char (ρ := ρ) c 0).congr fun θ => by simp [charθ_zero]).mono (by simp [l1_zero])

theorem add (hf : HasModeExp ρ f W) (hg : HasModeExp ρ g W') :
    HasModeExp ρ (fun θ => f θ + g θ) (W + W') := by
  obtain ⟨J, hJ, a, h, w, hw, hwW, hf⟩ := hf
  obtain ⟨J', hJ', a', h', w', hw', hwW', hg⟩ := hg
  refine ⟨J ⊕ J', inferInstance, Sum.elim a a', Sum.elim h h', w + w', ?_,
    add_le_add hwW hwW', fun θ => ?_⟩
  · exact HasSum.sum hw hw'
  · exact HasSum.sum (hf θ) (hg θ)

theorem hasSum_mul_charθ {J J' : Type} (a : J → ℂ) (a' : J' → ℂ) (h : J → ι → ℤ)
    (h' : J' → ι → ℤ) (θ : ι → ℝ) {x y : ℂ} (s1 : Summable fun j => ‖a j‖)
    (s2 : Summable fun j => ‖a' j‖) (hx : HasSum (fun j => a j * charθ (h j) θ) x)
    (hy : HasSum (fun j => a' j * charθ (h' j) θ) y) :
    HasSum (fun z : J × J' => a z.1 * a' z.2 * charθ (h z.1 + h' z.2) θ) (x * y) := by
  have n1 : (fun j => ‖a j * charθ (h j) θ‖) = fun j => ‖a j‖ := funext fun j => by
    rw [norm_mul, norm_charθ, mul_one]
  have n2 : (fun j => ‖a' j * charθ (h' j) θ‖) = fun j => ‖a' j‖ := funext fun j => by
    rw [norm_mul, norm_charθ, mul_one]
  have s1' : Summable fun j => ‖a j * charθ (h j) θ‖ := n1 ▸ s1
  have s2' : Summable fun j => ‖a' j * charθ (h' j) θ‖ := n2 ▸ s2
  have s12 := summable_mul_of_summable_norm (R := ℂ) s1' s2'
  have hm := hx.mul hy s12
  have heq : (fun z : J × J' => a z.1 * a' z.2 * charθ (h z.1 + h' z.2) θ) =
      fun z => a z.1 * charθ (h z.1) θ * (a' z.2 * charθ (h' z.2) θ) := funext fun z => by
    rw [charθ_add]
    ring
  rw [heq]
  exact hm

theorem mul (hρ : 0 ≤ ρ) (hf : HasModeExp ρ f W) (hg : HasModeExp ρ g W') :
    HasModeExp ρ (fun θ => f θ * g θ) (W * W') := by
  have hW0 := hf.nonneg
  obtain ⟨J, hJ, a, h, w, hw, hwW, hf⟩ := hf
  obtain ⟨J', hJ', a', h', w', hw', hwW', hg⟩ := hg
  have hw0' : 0 ≤ w' := hasSum_le (fun j => weight_nonneg a' h' j) hasSum_zero hw'
  have hsn : ∀ {K : Type} {b : K → ℂ} {k : K → ι → ℤ} {v : ℝ},
      HasSum (fun j => ‖b j‖ * Real.exp (ρ * l1 (k j))) v →
        Summable fun j => ‖‖b j‖ * Real.exp (ρ * l1 (k j))‖ := fun hv =>
    hv.summable.congr fun j => (Real.norm_of_nonneg (weight_nonneg _ _ j)).symm
  have hv := hw.mul hw' (summable_mul_of_summable_norm (hsn hw) (hsn hw'))
  set u : J × J' → ℝ := fun x => ‖a x.1 * a' x.2‖ * Real.exp (ρ * l1 (h x.1 + h' x.2)) with hu_def
  have hu_le : ∀ x : J × J', u x ≤ (‖a x.1‖ * Real.exp (ρ * l1 (h x.1))) *
      (‖a' x.2‖ * Real.exp (ρ * l1 (h' x.2))) := by
    intro x
    simp only [hu_def, norm_mul]
    have : Real.exp (ρ * l1 (h x.1 + h' x.2)) ≤
        Real.exp (ρ * l1 (h x.1)) * Real.exp (ρ * l1 (h' x.2)) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
      exact mul_le_mul_of_nonneg_left (l1_add_le _ _) hρ
    calc ‖a x.1‖ * ‖a' x.2‖ * Real.exp (ρ * l1 (h x.1 + h' x.2))
        ≤ ‖a x.1‖ * ‖a' x.2‖ * (Real.exp (ρ * l1 (h x.1)) * Real.exp (ρ * l1 (h' x.2))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hu_sum : Summable u :=
    Summable.of_nonneg_of_le (fun x => by positivity) hu_le hv.summable
  refine ⟨J × J', inferInstance, fun x => a x.1 * a' x.2, fun x => h x.1 + h' x.2, ∑' x, u x,
    hu_sum.hasSum, ?_, fun θ => ?_⟩
  · calc ∑' x, u x ≤ w * w' := hasSum_le hu_le hu_sum.hasSum hv
      _ ≤ W * W' := mul_le_mul hwW hwW' hw0' hW0
  · exact hasSum_mul_charθ a a' h h' θ
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_le_weight hρ a h) hw.summable)
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_le_weight hρ a' h') hw'.summable)
      (hf θ) (hg θ)

/-- Countable sums. -/
theorem tsum (hρ : 0 ≤ ρ) {F : ℕ → (ι → ℝ) → ℂ} {Wn : ℕ → ℝ} {Wt : ℝ}
    (hF : ∀ n, HasModeExp ρ (F n) (Wn n)) (hW : HasSum Wn Wt)
    (hfF : ∀ θ, HasSum (fun n => F n θ) (f θ)) : HasModeExp ρ f Wt := by
  choose J hJ a h w hw hwW hF using hF
  set ws : (Σ n, J n) → ℝ := fun x => ‖a x.1 x.2‖ * Real.exp (ρ * l1 (h x.1 x.2)) with hws_def
  have hw0 : ∀ n, 0 ≤ w n := fun n => hasSum_le (fun j => weight_nonneg _ _ j) hasSum_zero (hw n)
  have hws : Summable ws := by
    refine (summable_sigma_of_nonneg (fun x => weight_nonneg _ _ _)).2 ⟨fun n => (hw n).summable, ?_⟩
    have : (fun n => ∑' y, ws ⟨n, y⟩) = w := funext fun n => (hw n).tsum_eq
    rw [this]
    exact Summable.of_nonneg_of_le hw0 hwW hW.summable
  refine ⟨Σ n, J n, inferInstance, fun x => a x.1 x.2, fun x => h x.1 x.2, ∑' x, ws x,
    hws.hasSum, ?_, fun θ => ?_⟩
  · exact hasSum_le hwW (hws.hasSum.sigma fun n => hw n) hW
  · have hG : Summable fun x : (Σ n, J n) => a x.1 x.2 * charθ (h x.1 x.2) θ :=
      Summable.of_norm_bounded hws fun x => by
        rw [norm_mul, norm_charθ, mul_one]
        exact norm_le_weight hρ _ _ _
    have h1 := hG.hasSum.sigma fun n => hF n θ
    rw [HasSum.unique (hfF θ) h1]
    exact hG.hasSum

theorem finset_sum {κ : Type*} (s : Finset κ) {F : κ → (ι → ℝ) → ℂ} {Wk : κ → ℝ}
    (hF : ∀ k ∈ s, HasModeExp ρ (F k) (Wk k)) :
    HasModeExp ρ (fun θ => ∑ k ∈ s, F k θ) (∑ k ∈ s, Wk k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (ρ := ρ) (ι := ι) 0)
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hF k (mem_insert_self _ _)).add (ih fun k' hk' => hF k' (mem_insert_of_mem hk'))

theorem finset_prod (hρ : 0 ≤ ρ) {κ : Type*} (s : Finset κ) {F : κ → (ι → ℝ) → ℂ}
    {Wk : κ → ℝ} (hF : ∀ k ∈ s, HasModeExp ρ (F k) (Wk k)) :
    HasModeExp ρ (fun θ => ∏ k ∈ s, F k θ) (∏ k ∈ s, Wk k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (ρ := ρ) (ι := ι) 1)
  | @insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    exact (hF k (mem_insert_self _ _)).mul hρ (ih fun k' hk' => hF k' (mem_insert_of_mem hk'))

theorem norm_le (hρ : 0 ≤ ρ) (hf : HasModeExp ρ f W) (θ : ι → ℝ) : ‖f θ‖ ≤ W := by
  obtain ⟨J, hJ, a, h, w, hw, hwW, hf⟩ := hf
  rw [← (hf θ).tsum_eq]
  refine (tsum_of_norm_bounded hw fun j => ?_).trans hwW
  rw [norm_mul, norm_charθ, mul_one]
  exact norm_le_weight hρ _ _ j

theorem continuous (hρ : 0 ≤ ρ) (hf : HasModeExp ρ f W) : Continuous f := by
  obtain ⟨J, hJ, a, h, w, hw, hwW, hf⟩ := hf
  have : f = fun θ => ∑' j, a j * charθ (h j) θ := funext fun θ => (hf θ).tsum_eq.symm
  rw [this]
  exact continuous_tsum (fun j => continuous_const.mul (continuous_charθ _)) hw.summable
    fun j θ => by
      rw [norm_mul, norm_charθ, mul_one]
      exact norm_le_weight hρ _ _ j

end HasModeExp

end ModeExpansion

section ZeroMode

variable {ι : Type*} [Fintype ι]

/-- Orthogonality of characters under independent uniform phases:
`⟨e^{i h·θ}⟩ = δ_{h,0}`. -/
theorem integral_charθ [DecidableEq ι] (h : ι → ℤ) :
    ∫ θ, charθ h θ ∂phaseAvg ι = if h = 0 then 1 else 0 := by
  have hprod : ∀ θ : ι → ℝ,
      charθ h θ = ∏ j, Complex.exp ((h j : ℂ) * Complex.I * (θ j : ℂ)) := by
    intro θ
    unfold charθ
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∀ j, ∫ x, Complex.exp ((h j : ℂ) * Complex.I * (x : ℂ)) ∂phaseMeasure =
      if h j = 0 then 1 else 0 := by
    intro j
    split_ifs with hj
    · simp [hj]
    · exact integral_phaseMeasure_exp_int (h j) hj
  calc ∫ θ, charθ h θ ∂phaseAvg ι
      = ∫ θ, ∏ j, Complex.exp ((h j : ℂ) * Complex.I * (θ j : ℂ)) ∂phaseAvg ι := by
        simp_rw [hprod]
    _ = ∏ j, ∫ x, Complex.exp ((h j : ℂ) * Complex.I * (x : ℂ)) ∂phaseMeasure :=
        integral_fintype_prod_eq_prod (𝕜 := ℂ)
          (fun j (x : ℝ) => Complex.exp ((h j : ℂ) * Complex.I * (x : ℂ)))
    _ = ∏ j, (if h j = 0 then (1 : ℂ) else 0) := by simp_rw [h1]
    _ = if h = 0 then 1 else 0 := by
        rw [Finset.prod_boole]
        congr 1
        simp [funext_iff]

/-- **Zero mode = uniform-phase average.**  If `f = ∑_j a_j e^{i h_j·θ}` absolutely, then the
average of `f` over independent uniform phases is the sum of the coefficients with `h_j = 0`. -/
theorem integral_eq_tsum_zeroMode {J : Type*} [Countable J] [DecidableEq ι] (a : J → ℂ)
    (h : J → ι → ℤ) {f : (ι → ℝ) → ℂ} (hs : Summable fun j => ‖a j‖)
    (hf : ∀ θ, HasSum (fun j => a j * charθ (h j) θ) (f θ)) :
    ∫ θ, f θ ∂phaseAvg ι = ∑' j, if h j = 0 then a j else 0 := by
  have hfe : (fun θ => f θ) = fun θ => ∑' j, a j * charθ (h j) θ :=
    funext fun θ => (hf θ).tsum_eq.symm
  rw [hfe, ← integral_tsum_of_summable_integral_norm]
  · congr 1
    funext j
    rw [integral_const_mul, integral_charθ]
    split_ifs <;> simp
  · intro j
    exact integrable_phaseAvg_of_continuous (continuous_const.mul (continuous_charθ _)) ‖a j‖
      fun θ => le_of_eq (by rw [norm_mul, norm_charθ, mul_one])
  · simpa [norm_mul, norm_charθ] using hs

/-- For a nonzero winding vector, `1/|λ_h| ≤ e^{ρ |h|₁}` once `e^ρ ≥ 2P` (all primes `≤ P`). -/
theorem inv_abs_freq_le (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    {P : ℕ} (hpP : ∀ j, p j ≤ P) {ρ : ℝ} (hρP : 2 * (P : ℝ) ≤ Real.exp ρ) (h : ι → ℤ)
    (hne : h ≠ 0) :
    1 / |∑ j, (h j : ℝ) * Real.log (p j)| ≤ Real.exp (ρ * l1 h) := by
  set q := ∑ j, (h j).natAbs with hq_def
  have hgap := freq_gap p hp hinj P q hpP h hne le_rfl
  obtain ⟨k, hk⟩ : ∃ k, h k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast (hp k).two_le.trans (hpP k)
  have hq1 : 1 ≤ q := by
    have : 1 ≤ (h k).natAbs := Int.natAbs_pos.2 hk
    exact this.trans (Finset.single_le_sum (f := fun j => (h j).natAbs)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ k))
  have hl1 : l1 h = q := by
    simp only [l1, hq_def, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
  set y : ℝ := 1 / (P : ℝ) ^ q with hy
  have hPq : (1 : ℝ) ≤ (P : ℝ) ^ q := one_le_pow₀ (by linarith)
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one (by positivity)]
    exact hPq
  have hlog : y / 2 ≤ Real.log (1 + y) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + y)
    have h2 : 1 - (1 + y)⁻¹ = y / (1 + y) := by
      field_simp
      ring
    have h3 : y / 2 ≤ y / (1 + y) := div_le_div_of_nonneg_left hy0.le (by linarith) (by linarith)
    linarith
  have hlam : y / 2 ≤ |∑ j, (h j : ℝ) * Real.log (p j)| := hlog.trans hgap
  have hexp : (2 : ℝ) * (P : ℝ) ^ q ≤ Real.exp (ρ * q) := by
    rw [mul_comm ρ, Real.exp_nat_mul]
    have h2q : (2 : ℝ) ≤ 2 ^ q := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq1
    calc (2 : ℝ) * (P : ℝ) ^ q ≤ 2 ^ q * (P : ℝ) ^ q :=
          mul_le_mul_of_nonneg_right h2q (by positivity)
      _ = (2 * (P : ℝ)) ^ q := (mul_pow _ _ _).symm
      _ ≤ Real.exp ρ ^ q := pow_le_pow_left₀ (by positivity) hρP q
  rw [div_le_iff₀ (by linarith), hl1]
  calc (1 : ℝ) = (2 * (P : ℝ) ^ q) * (y / 2) := by
        rw [hy]
        field_simp
    _ ≤ Real.exp (ρ * q) * |∑ j, (h j : ℝ) * Real.log (p j)| :=
        mul_le_mul hexp hlam (by positivity) (by positivity)

/-- Infinitely many oscillating modes on a cell: if `φ(u) = ∑_j c_j e^{iλ_j T(u)}` with
`∑_j |c_j| < ∞` and `∑_j |c_j/λ_j| = V`, then `‖∫_a^b g φ‖ ≤ (3G + ∫‖g'‖)/m · V`. -/
theorem norm_integral_mul_tsum_exp_le {J : Type*} [Countable J] {a b : ℝ} (hab : a ≤ b)
    {g g' : ℝ → ℂ} {T T' T'' : ℝ → ℝ} {m G : ℝ} (hm : 0 < m)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Set.uIcc a b))
    (hT : ∀ x ∈ Set.uIcc a b, HasDerivAt T (T' x) x)
    (hT' : ∀ x ∈ Set.uIcc a b, HasDerivAt T' (T'' x) x) (hT'' : ContinuousOn T'' (Set.uIcc a b))
    (hT'm : ∀ x ∈ Set.uIcc a b, m ≤ T' x) (hT''0 : ∀ x ∈ Set.uIcc a b, 0 ≤ T'' x)
    (hG : ∀ x ∈ Set.uIcc a b, ‖g x‖ ≤ G)
    (c : J → ℂ) (lam : J → ℝ) (hlam : ∀ j, c j ≠ 0 → lam j ≠ 0)
    (hc : Summable fun j => ‖c j‖) {V : ℝ} (hV : HasSum (fun j => ‖c j‖ / |lam j|) V)
    {φ : ℝ → ℂ}
    (hφ : ∀ u ∈ Set.uIcc a b,
      HasSum (fun j => c j * Complex.exp (lam j * T u * Complex.I)) (φ u)) :
    ‖∫ u in a..b, g u * φ u‖ ≤ (3 * G + ∫ u in a..b, ‖g' u‖) / m * V := by
  have hgc : ContinuousOn g (Set.uIcc a b) := fun x hx =>
    (hg x hx).continuousAt.continuousWithinAt
  have hTc : ContinuousOn T (Set.uIcc a b) := fun x hx =>
    (hT x hx).continuousAt.continuousWithinAt
  have hcont : ∀ j, ContinuousOn
      (fun u => g u * (c j * Complex.exp (lam j * T u * Complex.I))) (Set.uIcc a b) := fun j =>
    hgc.mul (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hTc)).mul
        continuousOn_const)))
  have hnorm : ∀ j u, ‖Complex.exp (lam j * T u * Complex.I)‖ = 1 := fun j u => by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun j u => g u * (c j * Complex.exp (lam j * T u * Complex.I)))
    (f := fun u => g u * φ u) (fun j _ => G * ‖c j‖)
    (fun j => ((hcont j).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (fun j => Eventually.of_forall fun u hu => by
      rw [norm_mul, norm_mul, hnorm, mul_one]
      exact mul_le_mul_of_nonneg_right (hG u (Set.uIoc_subset_uIcc hu)) (norm_nonneg _))
    (Eventually.of_forall fun _ _ => hc.mul_left G)
    intervalIntegrable_const
    (Eventually.of_forall fun u hu => (hφ u (Set.uIoc_subset_uIcc hu)).mul_left (g u))
  rw [← hsum.tsum_eq]
  refine tsum_of_norm_bounded (hV.mul_left ((3 * G + ∫ u in a..b, ‖g' u‖) / m)) fun j => ?_
  by_cases hcj : c j = 0
  · simp [hcj]
  · have hb := norm_integral_mul_exp_le hab (hlam j hcj) hm hg hg' hT hT' hT'' hT'm hT''0 hG
    have heq : ∫ u in a..b, g u * (c j * Complex.exp (lam j * T u * Complex.I)) =
        c j * ∫ u in a..b, g u * Complex.exp (lam j * T u * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by ring
    have hl : |lam j| ≠ 0 := abs_ne_zero.2 (hlam j hcj)
    rw [heq, norm_mul]
    calc ‖c j‖ * ‖∫ u in a..b, g u * Complex.exp (lam j * T u * Complex.I)‖
        ≤ ‖c j‖ * ((3 * G + ∫ u in a..b, ‖g' u‖) / (|lam j| * m)) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = (3 * G + ∫ u in a..b, ‖g' u‖) / m * (‖c j‖ / |lam j|) := by
          field_simp

/-- **Oscillating part of a mode expansion on a cell (eq:MFph-MPiFph, first line).**
Let `F` have a mode expansion with `ρ`-weighted norm `≤ W`, let the phases move as
`θ_j(u) = T(u) log p_j` with distinct primes `p_j ≤ P` and `e^ρ ≥ 2P`.  Then
`‖∫_a^b g(u) (F(θ(u)) - Π₀F) du‖ ≤ (3G + ∫‖g'‖)/m · W`, where `Π₀F` is the average of `F` over
independent uniform phases. -/
theorem norm_integral_sub_zeroMode_le {ρ W : ℝ} (hρ : 0 ≤ ρ) {F : (ι → ℝ) → ℂ}
    (hF : HasModeExp ρ F W) (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    {P : ℕ} (hpP : ∀ j, p j ≤ P) (hρP : 2 * (P : ℝ) ≤ Real.exp ρ)
    {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℂ} {T T' T'' : ℝ → ℝ} {m G : ℝ} (hm : 0 < m)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Set.uIcc a b))
    (hT : ∀ x ∈ Set.uIcc a b, HasDerivAt T (T' x) x)
    (hT' : ∀ x ∈ Set.uIcc a b, HasDerivAt T' (T'' x) x) (hT'' : ContinuousOn T'' (Set.uIcc a b))
    (hT'm : ∀ x ∈ Set.uIcc a b, m ≤ T' x) (hT''0 : ∀ x ∈ Set.uIcc a b, 0 ≤ T'' x)
    (hG : ∀ x ∈ Set.uIcc a b, ‖g x‖ ≤ G) :
    ‖∫ u in a..b, g u * (F (fun j => T u * Real.log (p j)) - ∫ θ, F θ ∂phaseAvg ι)‖ ≤
      (3 * G + ∫ u in a..b, ‖g' u‖) / m * W := by
  classical
  obtain ⟨J, hJ, c, h, w, hw, hwW, hF⟩ := hF
  have hcs : Summable fun j => ‖c j‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (HasModeExp.norm_le_weight hρ c h)
      hw.summable
  set lam : J → ℝ := fun j => ∑ k, (h j k : ℝ) * Real.log (p k) with hlam_def
  set d : J → ℂ := fun j => if h j = 0 then 0 else c j with hd_def
  have hZ := integral_eq_tsum_zeroMode c h hcs hF
  have hz : HasSum (fun j => if h j = 0 then c j else 0) (∫ θ, F θ ∂phaseAvg ι) := by
    rw [hZ]
    exact (Summable.of_norm_bounded hcs fun j => by split_ifs <;> simp).hasSum
  have hφ : ∀ u, HasSum (fun j => d j * Complex.exp (lam j * T u * Complex.I))
      (F (fun k => T u * Real.log (p k)) - ∫ θ, F θ ∂phaseAvg ι) := by
    intro u
    have hs := (hF (fun k => T u * Real.log (p k))).sub hz
    have heq : (fun j => d j * Complex.exp (lam j * T u * Complex.I)) =
        fun j => c j * charθ (h j) (fun k => T u * Real.log (p k)) -
          (if h j = 0 then c j else 0) := by
      funext j
      by_cases hj : h j = 0
      · simp [hd_def, hj, charθ_zero]
      · simp only [hd_def, hj, ↓reduceIte, sub_zero]
        congr 1
        unfold charθ
        congr 1
        rw [← Complex.ofReal_mul]
        congr 2
        simp only [hlam_def]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    exact hs
  have hle : ∀ j, ‖d j‖ / |lam j| ≤ ‖c j‖ * Real.exp (ρ * l1 (h j)) := by
    intro j
    by_cases hj : h j = 0
    · simp only [hd_def, hj, ↓reduceIte, norm_zero, zero_div]
      positivity
    · simp only [hd_def, hj, ↓reduceIte]
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (inv_abs_freq_le p hp hinj hpP hρP (h j) hj)
        (norm_nonneg _)
  have hVs : Summable fun j => ‖d j‖ / |lam j| :=
    Summable.of_nonneg_of_le (fun j => by positivity) hle hw.summable
  have hVw : ∑' j, ‖d j‖ / |lam j| ≤ w := hasSum_le hle hVs.hasSum hw
  have hbs : Summable fun j => ‖d j‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by simp only [hd_def]; split_ifs <;> simp) hcs
  have hlam0 : ∀ j, d j ≠ 0 → lam j ≠ 0 := by
    intro j hbj
    have hj : h j ≠ 0 := fun hj => hbj (by simp [hd_def, hj])
    exact freq_ne_zero p hp hinj (h j) hj
  have hmain := norm_integral_mul_tsum_exp_le hab hm hg hg' hT hT' hT'' hT'm hT''0 hG d lam hlam0
    hbs hVs.hasSum (fun u _ => hφ u)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG a Set.left_mem_uIcc)
  have hK : 0 ≤ (3 * G + ∫ u in a..b, ‖g' u‖) / m :=
    div_nonneg (add_nonneg (by linarith)
      (intervalIntegral.integral_nonneg hab fun u _ => norm_nonneg _)) hm.le
  exact hmain.trans (mul_le_mul_of_nonneg_left (hVw.trans hwW) hK)

end ZeroMode

section MatrixModes

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n] {ρ w : ℝ}

/-- Entries of `X^q` for a matrix whose entries have mode expansions of weight `≤ w`. -/
theorem HasModeExp.matrix_pow (hρ : 0 ≤ ρ) (hw : 0 ≤ w) {X : (ι → ℝ) → Matrix n n ℂ}
    (hX : ∀ k l, HasModeExp ρ (fun θ => X θ k l) w) :
    ∀ (q : ℕ) (k l : n),
      HasModeExp ρ (fun θ => (X θ ^ q) k l) ((Fintype.card n * w) ^ q)
  | 0, k, l => by
    by_cases hkl : k = l
    · refine ((HasModeExp.const (ρ := ρ) (ι := ι) (1 : ℂ)).congr fun θ => ?_).mono (by simp)
      simp [hkl]
    · refine ((HasModeExp.const (ρ := ρ) (ι := ι) (0 : ℂ)).congr fun θ => ?_).mono (by simp)
      simp [hkl]
  | q + 1, k, l => by
    have hsum := HasModeExp.finset_sum (ρ := ρ) Finset.univ
      (F := fun m θ => (X θ ^ q) k m * X θ m l)
      (fun m _ => (HasModeExp.matrix_pow hρ hw hX q k m).mul hρ (hX m l))
    refine (hsum.congr fun θ => ?_).mono (le_of_eq ?_)
    · rw [pow_succ, Matrix.mul_apply]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
      ring

/-- `Tr X^q`. -/
theorem HasModeExp.trace_pow (hρ : 0 ≤ ρ) (hw : 0 ≤ w) {X : (ι → ℝ) → Matrix n n ℂ}
    (hX : ∀ k l, HasModeExp ρ (fun θ => X θ k l) w) (q : ℕ) :
    HasModeExp ρ (fun θ => Matrix.trace (X θ ^ q))
      (Fintype.card n * (Fintype.card n * w) ^ q) := by
  have := HasModeExp.finset_sum (ρ := ρ) Finset.univ (F := fun k θ => (X θ ^ q) k k)
    (fun k _ => HasModeExp.matrix_pow hρ hw hX q k k)
  refine (this.congr fun θ => rfl).mono (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Thermal trace.**  If every entry of `X(θ)` has a mode expansion of weight `≤ w`, then
`Tr exp(t X(θ))` has one of weight `≤ N e^{|t| N w}` (`N` the matrix size); this is the
estimate `|Tr e^{tX}| ≤ N e^{|t|‖X‖}` at complex phases. -/
theorem HasModeExp.trace_exp (hρ : 0 ≤ ρ) (hw : 0 ≤ w) {X : (ι → ℝ) → Matrix n n ℂ}
    (hX : ∀ k l, HasModeExp ρ (fun θ => X θ k l) w) (t : ℂ) :
    HasModeExp ρ (fun θ => Matrix.trace (NormedSpace.exp (t • X θ)))
      (Fintype.card n * Real.exp (‖t‖ * (Fintype.card n * w))) := by
  set N : ℝ := (Fintype.card n : ℝ) with hN
  refine HasModeExp.tsum hρ
    (F := fun q θ => ((q.factorial : ℂ)⁻¹ * t ^ q) * Matrix.trace (X θ ^ q))
    (Wn := fun q => ‖(q.factorial : ℂ)⁻¹ * t ^ q‖ * (N * (N * w) ^ q))
    (fun q => (HasModeExp.const _).mul hρ (HasModeExp.trace_pow hρ hw hX q)) ?_ ?_
  · have h1 := NormedSpace.expSeries_div_hasSum_exp (‖t‖ * (N * w))
    rw [← Real.exp_eq_exp_ℝ] at h1
    have h2 := h1.mul_left N
    have heq : (fun q : ℕ => ‖(q.factorial : ℂ)⁻¹ * t ^ q‖ * (N * (N * w) ^ q)) =
        fun q => N * ((‖t‖ * (N * w)) ^ q / q.factorial) := by
      funext q
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
      field_simp
      ring
    rw [heq]
    exact h2
  · intro θ
    open scoped Matrix.Norms.Operator in
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • X θ)
    have h2 := h1.map (Matrix.traceAddMonoidHom n ℂ) (continuous_id.matrix_trace)
    have heq : (⇑(Matrix.traceAddMonoidHom n ℂ) ∘ fun q : ℕ => ((q.factorial : ℂ))⁻¹ • (t • X θ) ^ q) =
        fun q => ((q.factorial : ℂ)⁻¹ * t ^ q) * Matrix.trace (X θ ^ q) := by
      funext q
      simp [smul_pow, Matrix.trace_smul, mul_assoc]
    rw [heq] at h2
    exact h2

end MatrixModes

/-! ## The dense prime-phase matrix of eq:Gij and its thermal observable -/

section PhaseMatrix

variable {ι : Type*} [Fintype ι] {ρ : ℝ}

/-- `e^{i s θ_m}` is a single mode, of weight `e^{ρ|s|}`. -/
theorem hasModeExp_exp_single [DecidableEq ι] (m : ι) (s : ℤ) :
    HasModeExp ρ (fun θ : ι → ℝ => Complex.exp ((s : ℂ) * (θ m : ℂ) * Complex.I))
      (Real.exp (ρ * |(s : ℝ)|)) := by
  have hsum : ∀ θ : ι → ℝ, ∑ j, (((Pi.single m s : ι → ℤ) j : ℤ) : ℝ) * θ j = s * θ m := by
    intro θ
    rw [Finset.sum_eq_single m (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun h => absurd (Finset.mem_univ m) h)]
    simp
  refine ((HasModeExp.char (ρ := ρ) 1 (Pi.single m s)).congr fun θ => ?_).mono (le_of_eq ?_)
  · rw [one_mul]
    unfold charθ
    rw [hsum]
    push_cast
    ring_nf
  · have : l1 (Pi.single m s : ι → ℤ) = |(s : ℝ)| := by
      unfold l1
      rw [Finset.sum_eq_single m (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ m) h)]
      simp
    rw [this, norm_one, one_mul]

/-- Phase labels of the dense matrix of size `L` with `P` phases per independent entry
(eq:Gij): a pair `k ≤ l` and a label `α < P`. -/
abbrev PhaseIdx (L P : ℕ) := {x : Fin L × Fin L // x.1 ≤ x.2} × Fin P

/-- The dense phase matrix `D(θ)` of eq:Gij: `D_kl = P^{-1/2} ∑_α e^{iθ_{klα}}` for `k < l`,
`D_lk = P^{-1/2} ∑_α e^{-iθ_{klα}}` (the continuation of `\overline{D_kl}` to complex phases),
and `D_kk = √(2/P) ∑_α cos θ_{kkα}`. -/
def phaseMatrix (L P : ℕ) (θ : PhaseIdx L P → ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun k l =>
    if hkl : k < l then
      (((Real.sqrt P)⁻¹ : ℝ) : ℂ) *
        ∑ α : Fin P, Complex.exp ((θ (⟨(k, l), hkl.le⟩, α) : ℂ) * Complex.I)
    else if hlk : l < k then
      (((Real.sqrt P)⁻¹ : ℝ) : ℂ) *
        ∑ α : Fin P, Complex.exp (-((θ (⟨(l, k), hlk.le⟩, α) : ℂ) * Complex.I))
    else ((Real.sqrt (2 / P) : ℝ) : ℂ) * ∑ α : Fin P, ((Real.cos (θ (⟨(k, k), le_rfl⟩, α)) : ℝ) : ℂ)

theorem sqrt_inv_mul_le {P : ℕ} (hP : 0 < P) :
    (Real.sqrt P)⁻¹ * P ≤ Real.sqrt (2 * P) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  rw [inv_mul_eq_div, Real.div_sqrt]
  exact Real.sqrt_le_sqrt (by linarith)

theorem sqrt_two_div_mul {P : ℕ} (hP : 0 < P) :
    Real.sqrt (2 / P) * P = Real.sqrt (2 * P) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  calc Real.sqrt (2 / P) * P = Real.sqrt (2 / P) * Real.sqrt ((P : ℝ) ^ 2) := by
        rw [Real.sqrt_sq hP'.le]
    _ = Real.sqrt (2 / P * (P : ℝ) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt (2 * P) := by
        congr 1
        field_simp

/-- **Entries at complex phases**: each entry of `D` has a mode expansion of weight
`≤ √(2P) e^ρ` (each phase grows by at most `e^ρ` when moved by `ρ` into the complex plane). -/
theorem hasModeExp_phaseMatrix {L P : ℕ} (hP : 0 < P) (hρ : 0 ≤ ρ) (k l : Fin L) :
    HasModeExp ρ (fun θ => phaseMatrix L P θ k l) (Real.sqrt (2 * P) * Real.exp ρ) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have key : ∀ (idx : Fin P → PhaseIdx L P) (s : ℤ), |(s : ℝ)| = 1 → ∀ c : ℂ,
      HasModeExp ρ (fun θ => c * ∑ α, Complex.exp ((s : ℂ) * (θ (idx α) : ℂ) * Complex.I))
        (‖c‖ * (P * Real.exp ρ)) := by
    intro idx s hs c
    have := (HasModeExp.const (ρ := ρ) (ι := PhaseIdx L P) c).mul hρ
      (HasModeExp.finset_sum Finset.univ fun α _ => hasModeExp_exp_single (ρ := ρ) (idx α) s)
    refine this.mono (le_of_eq ?_)
    rw [hs, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : ‖(((Real.sqrt P)⁻¹ : ℝ) : ℂ)‖ * (P * Real.exp ρ) ≤ Real.sqrt (2 * P) * Real.exp ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sqrt_inv_mul_le hP) (Real.exp_pos _).le
  unfold phaseMatrix
  by_cases hkl : k < l
  · simp only [Matrix.of_apply, hkl, ↓reduceDIte]
    refine ((key (fun α => (⟨(k, l), hkl.le⟩, α)) 1 (by simp) _).congr fun θ => ?_).mono hc
    simp
  by_cases hlk : l < k
  · simp only [Matrix.of_apply, hkl, hlk, ↓reduceDIte]
    refine ((key (fun α => (⟨(l, k), hlk.le⟩, α)) (-1) (by simp) _).congr fun θ => ?_).mono hc
    simp
  · simp only [Matrix.of_apply, hkl, hlk, ↓reduceDIte]
    have hcos : ∀ x : ℝ, ((Real.cos x : ℝ) : ℂ) =
        (1 / 2 : ℂ) * Complex.exp (((1 : ℤ) : ℂ) * (x : ℂ) * Complex.I) +
          (1 / 2 : ℂ) * Complex.exp (((-1 : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by
      intro x
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast
      ring_nf
    have hα := fun α : Fin P => ((HasModeExp.const (ρ := ρ) (ι := PhaseIdx L P) (1 / 2 : ℂ)).mul hρ
      (hasModeExp_exp_single (ρ := ρ) ((⟨(k, k), le_rfl⟩ : {x : Fin L × Fin L // x.1 ≤ x.2}), α)
        1)).add
      ((HasModeExp.const (ρ := ρ) (ι := PhaseIdx L P) (1 / 2 : ℂ)).mul hρ
        (hasModeExp_exp_single (ρ := ρ) ((⟨(k, k), le_rfl⟩ : {x : Fin L × Fin L // x.1 ≤ x.2}), α)
          (-1)))
    have := (HasModeExp.const (ρ := ρ) (ι := PhaseIdx L P) ((Real.sqrt (2 / P) : ℝ) : ℂ)).mul hρ
      (HasModeExp.finset_sum Finset.univ fun α _ => hα α)
    refine (this.congr fun θ => ?_).mono (le_of_eq ?_)
    · simp_rw [hcos]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [norm_div, norm_one, Complex.norm_ofNat, Int.cast_one, Int.cast_neg, abs_one,
        abs_neg, mul_one]
      rw [← sqrt_two_div_mul hP]
      ring

/-- The shifted matrix `D(θ) - c` has entries of weight `≤ √(2P) e^ρ + |c|`. -/
theorem hasModeExp_phaseMatrix_sub {L P : ℕ} (hP : 0 < P) (hρ : 0 ≤ ρ) (c : ℝ) (k l : Fin L) :
    HasModeExp ρ (fun θ => (phaseMatrix L P θ - (c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) k l)
      (Real.sqrt (2 * P) * Real.exp ρ + |c|) := by
  have h2 : HasModeExp ρ (fun _ : PhaseIdx L P → ℝ =>
      -((c : ℂ) * (1 : Matrix (Fin L) (Fin L) ℂ) k l)) |c| := by
    refine (HasModeExp.const _).mono ?_
    by_cases hkl : k = l
    · subst hkl
      simp
    · simp [hkl]
  refine ((hasModeExp_phaseMatrix hP hρ k l).add h2).congr fun θ => ?_
  simp [Matrix.sub_apply, sub_eq_add_neg]

/-- The prime-phase observable (eq:FBdet / the display before eq:MFph-MPiFph):
`F(θ) = ∏_{a∈B} Tr exp[t_a (D(θ) - c)]`, for complex thermal coefficients `t_a` and shift `c`
(`c = 2√L` in the paper). -/
def phaseObs (L P : ℕ) {B : Type*} [Fintype B] (t : B → ℂ) (c : ℝ) (θ : PhaseIdx L P → ℝ) : ℂ :=
  ∏ a, Matrix.trace (NormedSpace.exp
    (t a • (phaseMatrix L P θ - (c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))))

/-- The weight `∏_a L exp(|t_a| L (√(2P) e^ρ + |c|))` bounding the oscillating-mode sum. -/
def phaseObsWeight (L P : ℕ) {B : Type*} [Fintype B] (t : B → ℂ) (c ρ : ℝ) : ℝ :=
  ∏ a, ((L : ℝ) * Real.exp (‖t a‖ * (L * (Real.sqrt (2 * P) * Real.exp ρ + |c|))))

/-- **Analyticity bound for the observable.**  `F` has a mode expansion with `ρ`-weighted norm
`∑_h |c_h| e^{ρ|h|₁} ≤ ∏_a L exp(|t_a| L (√(2P) e^ρ + |c|))`. -/
theorem hasModeExp_phaseObs {L P : ℕ} (hP : 0 < P) (hρ : 0 ≤ ρ) {B : Type*} [Fintype B]
    (t : B → ℂ) (c : ℝ) :
    HasModeExp ρ (phaseObs L P t c) (phaseObsWeight L P t c ρ) := by
  have hw : 0 ≤ Real.sqrt (2 * P) * Real.exp ρ + |c| := by positivity
  have := HasModeExp.finset_prod hρ Finset.univ fun a _ =>
    HasModeExp.trace_exp hρ hw (hasModeExp_phaseMatrix_sub (L := L) hP hρ c) (t a)
  refine (this.congr fun θ => rfl).mono (le_of_eq ?_)
  simp only [phaseObsWeight, Fintype.card_fin]

end PhaseMatrix

/-! ## Summing the cells: `M_F - M_{Π₀F}` is entire (eq:MFph-MPiFph, second line) -/

section CellMellin

/-- For `0 < a ≤ b` and `φ` continuous on `[a, b]`, `s ↦ ∫_a^b u^{s-1} φ(u) du` is entire. -/
theorem differentiable_integral_cpow_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc a b)) :
    Differentiable ℂ fun s : ℂ => ∫ u in a..b, (u : ℂ) ^ (s - 1) * φ u := by
  set ψ : ℝ → ℂ := Set.indicator (Set.Ioc a b) φ with hψ
  have heq : ∀ s : ℂ, (∫ u in a..b, (u : ℂ) ^ (s - 1) * φ u) = mellin ψ s := by
    intro s
    rw [mellin, intervalIntegral.integral_of_le hab,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))
        (fun x (hx : x ∈ Set.Ioc a b) => (show (0 : ℝ) < x from ha.trans hx.1)) ?_]
    · refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      simp [hψ, Set.indicator_of_mem hu]
    · intro u hu
      simp [hψ, Set.indicator_of_notMem hu.2]
  have hint : IntegrableOn φ (Set.Ioc a b) :=
    (hφ.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hloc : LocallyIntegrableOn ψ (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hint).locallyIntegrable.locallyIntegrableOn _
  rw [show (fun s : ℂ => ∫ u in a..b, (u : ℂ) ^ (s - 1) * φ u) = mellin ψ from funext heq]
  intro s
  refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1) hloc ?_
    (by linarith) ?_ (by linarith)
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop b] with t ht
    simp [hψ, Set.indicator_of_notMem (fun h : t ∈ Set.Ioc a b => absurd h.2 (not_le.2 ht))]
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with t ht
    simp [hψ, Set.indicator_of_notMem
      (fun h : t ∈ Set.Ioc a b => absurd h.1 (not_lt.2 (le_of_lt ht)))]

theorem one_le_logb_cell {L : ℕ} (hL : 2 ≤ L) : 1 ≤ Real.logb 2 L := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  exact_mod_cast hL

theorem logb_cell_le {L : ℕ} : Real.logb 2 ((L : ℝ) + 1) ≤ (L : ℝ) + 1 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
    show ((L : ℝ) + 1) = ((L + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self).le

theorem logb_cell_mono {L : ℕ} (hL : 2 ≤ L) : Real.logb 2 L ≤ Real.logb 2 ((L : ℝ) + 1) :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)

theorem logb_cell_length {L : ℕ} (hL : 2 ≤ L) :
    Real.logb 2 ((L : ℝ) + 1) - Real.logb 2 L ≤ 1 := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : Real.logb 2 ((L : ℝ) + 1) ≤ Real.logb 2 (2 * L) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h1
  linarith

theorem norm_cpow_le_of_mem {u x R : ℝ} (hu1 : 1 ≤ u) (hux : u ≤ x) {z : ℂ} (hz : z.re ≤ R)
    (hR : 0 ≤ R) : ‖(u : ℂ) ^ z‖ ≤ x ^ R := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  calc u ^ z.re ≤ u ^ R := Real.rpow_le_rpow_of_exponent_le hu1 hz
    _ ≤ x ^ R := Real.rpow_le_rpow (by linarith) hux hR

theorem continuous_clock : Continuous clock := by
  unfold clock
  exact Real.continuous_exp.comp continuous_two_rpow

variable {ι : ℕ → Type*} [∀ L, Fintype (ι L)]

/-- The oscillating part `∫_{cell L} u^{s-1} (F_L(θ(u)) - Π₀F_L) du` of the Mellin integral on the
rank cell `log₂ L ≤ u ≤ log₂ (L+1)`, with phases `θ_j(u) = T(u) log p_j`. -/
def cellOsc (F : ∀ L, (ι L → ℝ) → ℂ) (p : ∀ L, ι L → ℕ) (L : ℕ) (s : ℂ) : ℂ :=
  ∫ u in (Real.logb 2 L)..(Real.logb 2 ((L : ℝ) + 1)),
    (u : ℂ) ^ (s - 1) * (F L (fun j => clock u * Real.log (p L j)) - ∫ θ, F L θ ∂phaseAvg (ι L))

/-- `M_F(s) - M_{Π₀F}(s)`: the Mellin transform on `[1, ∞)` of `F - Π₀F`, as the sum over the rank
cells `L ≥ 2` (`u ≥ log₂ 2 = 1`). -/
def oscMellin (F : ∀ L, (ι L → ℝ) → ℂ) (p : ∀ L, ι L → ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, cellOsc F p (n + 2) s

theorem continuousOn_cell_integrand (F : ∀ L, (ι L → ℝ) → ℂ) (p : ∀ L, ι L → ℕ) {L : ℕ}
    {ρ W : ℝ} (hρ : 0 ≤ ρ) (hF : HasModeExp ρ (F L) W) :
    Continuous fun u : ℝ =>
      F L (fun j => clock u * Real.log (p L j)) - ∫ θ, F L θ ∂phaseAvg (ι L) :=
  ((hF.continuous hρ).comp (continuous_pi fun _ => continuous_clock.mul continuous_const)).sub
    continuous_const

/-- Each cell contributes an entire function of `s`. -/
theorem differentiable_cellOsc (F : ∀ L, (ι L → ℝ) → ℂ) (p : ∀ L, ι L → ℕ) {L : ℕ}
    (hL : 2 ≤ L) {ρ W : ℝ} (hρ : 0 ≤ ρ) (hF : HasModeExp ρ (F L) W) :
    Differentiable ℂ (cellOsc F p L) :=
  differentiable_integral_cpow_mul (lt_of_lt_of_le one_pos (one_le_logb_cell hL))
    (logb_cell_mono hL) (continuousOn_cell_integrand F p hρ hF).continuousOn

/-- Crude bound on a cell: `|∫_cell u^{s-1}(F - Π₀F)| ≤ (L+1)^R · 2W`. -/
theorem norm_cellOsc_le_crude (F : ∀ L, (ι L → ℝ) → ℂ) (p : ∀ L, ι L → ℕ) {L : ℕ}
    (hL : 2 ≤ L) {ρ W : ℝ} (hρ : 0 ≤ ρ) (hF : HasModeExp ρ (F L) W) {s : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hs : (s - 1).re ≤ R) :
    ‖cellOsc F p L s‖ ≤ ((L : ℝ) + 1) ^ R * (2 * W) := by
  have hW0 := hF.nonneg
  have hZ : ‖∫ θ, F L θ ∂phaseAvg (ι L)‖ ≤ W := by
    have := norm_integral_le_of_norm_le_const (μ := phaseAvg (ι L))
      (Eventually.of_forall fun θ => hF.norm_le hρ θ)
    simpa using this
  have hab := logb_cell_mono hL
  have hC : ∀ x ∈ Set.uIoc (Real.logb 2 L) (Real.logb 2 ((L : ℝ) + 1)),
      ‖(x : ℂ) ^ (s - 1) * (F L (fun j => clock x * Real.log (p L j)) -
        ∫ θ, F L θ ∂phaseAvg (ι L))‖ ≤ ((L : ℝ) + 1) ^ R * (2 * W) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hx1 : 1 ≤ x := (one_le_logb_cell hL).trans hx.1.le
    have hx2 : x ≤ (L : ℝ) + 1 := hx.2.trans logb_cell_le
    rw [norm_mul]
    refine mul_le_mul (norm_cpow_le_of_mem hx1 hx2 hs hR) ?_ (norm_nonneg _) (by positivity)
    calc ‖F L (fun j => clock x * Real.log (p L j)) - ∫ θ, F L θ ∂phaseAvg (ι L)‖
        ≤ ‖F L (fun j => clock x * Real.log (p L j))‖ + ‖∫ θ, F L θ ∂phaseAvg (ι L)‖ :=
          norm_sub_le _ _
      _ ≤ W + W := add_le_add (hF.norm_le hρ _) hZ
      _ = 2 * W := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hC
  refine this.trans ?_
  rw [abs_of_nonneg (by linarith)]
  calc ((L : ℝ) + 1) ^ R * (2 * W) * (Real.logb 2 ((L : ℝ) + 1) - Real.logb 2 L)
      ≤ ((L : ℝ) + 1) ^ R * (2 * W) * 1 :=
        mul_le_mul_of_nonneg_left (logb_cell_length hL) (by positivity)
    _ = _ := mul_one _

/-- Fine bound on a cell, from the oscillation: `≤ (R+3)(L+1)^R e^{-L^8} W`. -/
theorem norm_cellOsc_le_fine (F : ∀ L, (ι L → ℝ) → ℂ) (p : ∀ L, ι L → ℕ) {L : ℕ}
    (hL : 2 ≤ L) {ρ W : ℝ} (hρ : 0 ≤ ρ) (hF : HasModeExp ρ (F L) W)
    (hp : ∀ j, (p L j).Prime) (hinj : Function.Injective (p L)) {P : ℕ}
    (hpP : ∀ j, p L j ≤ P) (hρP : 2 * (P : ℝ) ≤ Real.exp ρ) {s : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hs : ‖s - 1‖ ≤ R) :
    ‖cellOsc F p L s‖ ≤ (R + 3) * ((L : ℝ) + 1) ^ R / Real.exp ((L : ℝ) ^ 8) * W := by
  have hab := logb_cell_mono hL
  have hW0 := hF.nonneg
  set a := Real.logb 2 (L : ℝ) with ha_def
  set b := Real.logb 2 ((L : ℝ) + 1) with hb_def
  have hmem : ∀ x ∈ Set.uIcc a b, 1 ≤ x ∧ x ≤ (L : ℝ) + 1 ∧ Real.logb 2 L ≤ x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact ⟨(one_le_logb_cell hL).trans hx.1, hx.2.trans logb_cell_le, hx.1⟩
  have hre1 : (s - 1).re ≤ R := (Complex.re_le_norm _).trans hs
  have hre2 : (s - 1 - 1).re ≤ R := by
    have : (s - 1 - 1).re = (s - 1).re - 1 := by simp
    linarith
  have hg : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun u : ℝ => (u : ℂ) ^ (s - 1))
      ((s - 1) * (x : ℂ) ^ (s - 1 - 1)) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [(hmem x hx).1]
    have := ((hasDerivAt_id' (x : ℂ)).cpow_const (c := s - 1)
      (Complex.ofReal_mem_slitPlane.2 hx0)).comp_ofReal
    simpa using this
  have hg' : ContinuousOn (fun x : ℝ => (s - 1) * (x : ℂ) ^ (s - 1 - 1)) (Set.uIcc a b) :=
    fun x hx => (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const x _
      (Or.inr (by linarith [(hmem x hx).1])))).continuousWithinAt
  have hG : ∀ x ∈ Set.uIcc a b, ‖(x : ℂ) ^ (s - 1)‖ ≤ ((L : ℝ) + 1) ^ R := fun x hx =>
    norm_cpow_le_of_mem (hmem x hx).1 (hmem x hx).2.1 hre1 hR
  have hg'b : ∀ x ∈ Set.uIcc a b, ‖(s - 1) * (x : ℂ) ^ (s - 1 - 1)‖ ≤ R * ((L : ℝ) + 1) ^ R :=
    fun x hx => by
      rw [norm_mul]
      exact mul_le_mul hs (norm_cpow_le_of_mem (hmem x hx).1 (hmem x hx).2.1 hre2 hR)
        (norm_nonneg _) hR
  have hint : ∫ x in a..b, ‖(s - 1) * (x : ℂ) ^ (s - 1 - 1)‖ ≤ R * ((L : ℝ) + 1) ^ R := by
    calc ∫ x in a..b, ‖(s - 1) * (x : ℂ) ^ (s - 1 - 1)‖
        ≤ ∫ _ in a..b, R * ((L : ℝ) + 1) ^ R :=
          intervalIntegral.integral_mono_on hab (hg'.norm.intervalIntegrable)
            intervalIntegrable_const fun x hx => hg'b x (by rwa [Set.uIcc_of_le hab])
      _ = (b - a) * (R * ((L : ℝ) + 1) ^ R) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 1 * (R * ((L : ℝ) + 1) ^ R) :=
          mul_le_mul_of_nonneg_right (logb_cell_length hL) (by positivity)
      _ = _ := one_mul _
  have hmain := norm_integral_sub_zeroMode_le hρ hF (p L) hp hinj hpP hρP hab
    (Real.exp_pos ((L : ℝ) ^ 8)) hg hg' (fun x _ => hasDerivAt_clock x)
    (fun x _ => hasDerivAt_clockDeriv x) continuous_clockDeriv2.continuousOn
    (fun x hx => exp_pow_le_clockDeriv (by exact_mod_cast (by omega : 1 ≤ L)) (hmem x hx).2.2)
    (fun x _ => clockDeriv2_nonneg x) hG
  refine hmain.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hW0
  refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
  linarith

end CellMellin

section OscMellin

variable {ι : ℕ → Type*} [∀ L, Fintype (ι L)]

/-- The majorant `(R+3)(L+1)^R e^{-L^8/2}` is summable over the cells. -/
theorem summable_cell_majorant {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ => (R + 3) * (((n + 2 : ℕ) : ℝ) + 1) ^ R *
      Real.exp (-(((n + 2 : ℕ) : ℝ) ^ 8) / 2) := by
  set k : ℕ := ⌈R⌉₊
  have hg := (summable_nat_add_iff 3).2 (Real.summable_pow_mul_exp_neg_nat_mul k one_pos)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hg.mul_left (R + 3))
  have hx : ((n + 2 : ℕ) : ℝ) + 1 = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
  have hx1 : (1 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 3)
  have h1 : (((n + 3 : ℕ) : ℝ)) ^ R ≤ ((n + 3 : ℕ) : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil R)
  have h2 : Real.exp (-(((n + 2 : ℕ) : ℝ) ^ 8) / 2) ≤ Real.exp (-1 * ((n + 3 : ℕ) : ℝ)) := by
    rw [Real.exp_le_exp]
    have hy : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hy7 : (2 : ℝ) ^ 7 ≤ ((n + 2 : ℕ) : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hy 7
    have h3 : ((n + 3 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h3]
    nlinarith
  rw [hx, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by linarith)

/-- A summable majorant for the cell contributions, uniform for `‖s - 1‖ ≤ R`, under the
hypotheses of eq:MFph-MPiFph. -/
theorem exists_cell_majorant (F : ∀ L, (ι L → ℝ) → ℂ) (p : ∀ L, ι L → ℕ) (ρ W : ℕ → ℝ)
    (pmax : ℕ → ℕ) (hρ : ∀ L, 0 ≤ ρ L) (hF : ∀ L, 2 ≤ L → HasModeExp (ρ L) (F L) (W L))
    (hp : ∀ L j, (p L j).Prime) (hinj : ∀ L, Function.Injective (p L))
    (hpP : ∀ L j, p L j ≤ pmax L) (hρP : ∀ L, 2 * (pmax L : ℝ) ≤ Real.exp (ρ L))
    {C κ : ℝ} (hκ : κ < 8) (hW : ∀ᶠ L : ℕ in atTop, W L ≤ Real.exp (C * (L : ℝ) ^ κ)) :
    ∃ v : ℝ → ℕ → ℝ, (∀ R, 0 ≤ R → Summable (v R)) ∧
      ∀ R, 0 ≤ R → ∀ (n : ℕ) (s : ℂ), ‖s - 1‖ ≤ R → ‖cellOsc F p (n + 2) s‖ ≤ v R n := by
  have hthr : ∀ᶠ L : ℕ in atTop, (2 * C) ^ (8 - κ)⁻¹ ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 ((hW.and hthr).and (eventually_ge_atTop 2))
  refine ⟨fun R n => if L0 ≤ n + 2 then (R + 3) * (((n + 2 : ℕ) : ℝ) + 1) ^ R *
      Real.exp (-(((n + 2 : ℕ) : ℝ) ^ 8) / 2)
    else (((n + 2 : ℕ) : ℝ) + 1) ^ R * (2 * W (n + 2)), fun R hR => ?_, fun R hR n s hs => ?_⟩
  · refine (summable_cell_majorant hR).congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop L0] with n hn
    simp [show L0 ≤ n + 2 by omega]
  · have hL : 2 ≤ n + 2 := by omega
    simp only
    split_ifs with hn
    · obtain ⟨⟨hWn, hthrn⟩, -⟩ := hL0 (n + 2) hn
      have hLpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have h1 := norm_cellOsc_le_fine F p hL (hρ _) (hF _ hL) (hp _) (hinj _) (hpP _) (hρP _) hR hs
      have h2 := exp_div_exp_le (C := C) (κ := κ) hLpos (two_mul_le_rpow_of_le hκ hLpos hthrn)
      have hA : 0 ≤ (R + 3) * (((n + 2 : ℕ) : ℝ) + 1) ^ R :=
        mul_nonneg (by linarith) (by positivity)
      calc ‖cellOsc F p (n + 2) s‖
          ≤ (R + 3) * (((n + 2 : ℕ) : ℝ) + 1) ^ R / Real.exp (((n + 2 : ℕ) : ℝ) ^ 8) *
              W (n + 2) := h1
        _ ≤ (R + 3) * (((n + 2 : ℕ) : ℝ) + 1) ^ R / Real.exp (((n + 2 : ℕ) : ℝ) ^ 8) *
              Real.exp (C * ((n + 2 : ℕ) : ℝ) ^ κ) :=
            mul_le_mul_of_nonneg_left hWn (div_nonneg hA (Real.exp_pos _).le)
        _ = (R + 3) * (((n + 2 : ℕ) : ℝ) + 1) ^ R *
              (Real.exp (C * ((n + 2 : ℕ) : ℝ) ^ κ) / Real.exp (((n + 2 : ℕ) : ℝ) ^ 8)) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hA
    · exact norm_cellOsc_le_crude F p hL (hρ _) (hF _ hL) hR ((Complex.re_le_norm _).trans hs)

/-- **eq:MFph-MPiFph, second line: `M_F - M_{Π₀F}` is entire.**  Suppose that on every rank cell
`L ≥ 2` the observable `F_L` has a mode expansion with `ρ_L`-weighted norm `W_L`, that the phases
are `θ_j(u) = T(u) log p_j` with distinct primes `p_j ≤ p_max(L)` and `e^{ρ_L} ≥ 2 p_max(L)`,
and that `W_L ≤ exp(C L^κ)` for large `L` with `κ < 8`.  Then the Mellin transform on `[1, ∞)`
of `F - Π₀F`, summed over the cells, is an entire function of `s`. -/
theorem differentiable_oscMellin (F : ∀ L, (ι L → ℝ) → ℂ) (p : ∀ L, ι L → ℕ) (ρ W : ℕ → ℝ)
    (pmax : ℕ → ℕ) (hρ : ∀ L, 0 ≤ ρ L) (hF : ∀ L, 2 ≤ L → HasModeExp (ρ L) (F L) (W L))
    (hp : ∀ L j, (p L j).Prime) (hinj : ∀ L, Function.Injective (p L))
    (hpP : ∀ L j, p L j ≤ pmax L) (hρP : ∀ L, 2 * (pmax L : ℝ) ≤ Real.exp (ρ L))
    {C κ : ℝ} (hκ : κ < 8) (hW : ∀ᶠ L : ℕ in atTop, W L ≤ Real.exp (C * (L : ℝ) ^ κ)) :
    Differentiable ℂ (oscMellin F p) := by
  obtain ⟨v, hv, hbound⟩ := exists_cell_majorant F p ρ W pmax hρ hF hp hinj hpP hρP hκ hW
  intro s0
  set R0 : ℝ := ‖s0‖ + 1 with hR0
  have hR : 0 ≤ R0 + 1 := by positivity
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm (U := Metric.ball (0 : ℂ) R0)
    (hv (R0 + 1) hR)
    (fun n => (differentiable_cellOsc F p (by omega) (hρ _) (hF _ (by omega))).differentiableOn)
    Metric.isOpen_ball
    (fun n s hs => hbound (R0 + 1) hR n s (by
      rw [mem_ball_zero_iff] at hs
      calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ R0 + 1 := by rw [norm_one]; linarith))
  have hmem : s0 ∈ Metric.ball (0 : ℂ) R0 := by
    rw [mem_ball_zero_iff]
    linarith
  exact (hdiff s0 hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)

/-- The frozen oscillating part on the rank cell `L`: `F_L(θ(u)) - Π₀F_L`. -/
def frozenOsc (F : ∀ L, (ι L → ℝ) → ℂ) (p : ∀ L, ι L → ℕ) (L : ℕ) (u : ℝ) : ℂ :=
  F L (fun j => clock u * Real.log (p L j)) - ∫ θ, F L θ ∂phaseAvg (ι L)

/-- The oscillating part `F(u) - Π₀F(u)` along the whole trajectory: on the rank cell
`log₂ L ≤ u < log₂ (L+1)` (i.e. `L = ⌊2^u⌋`) the size `L`, the primes and the observable are
frozen and only the clock runs. -/
def oscFun (F : ∀ L, (ι L → ℝ) → ℂ) (p : ∀ L, ι L → ℕ) (u : ℝ) : ℂ :=
  frozenOsc F p ⌊(2 : ℝ) ^ u⌋₊ u

theorem floor_two_rpow_eq {L : ℕ} (hL : 1 ≤ L) {u : ℝ} (h1 : Real.logb 2 L ≤ u)
    (h2 : u < Real.logb 2 ((L : ℝ) + 1)) : ⌊(2 : ℝ) ^ u⌋₊ = L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · calc (L : ℝ) = 2 ^ Real.logb 2 L := (Real.rpow_logb (by norm_num) (by norm_num) hL').symm
      _ ≤ 2 ^ u := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  · calc (2 : ℝ) ^ u < 2 ^ Real.logb 2 ((L : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
      _ = (L : ℝ) + 1 := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

/-- **`M_F - M_{Π₀F}` as a Mellin integral.**  Under the hypotheses of
`differentiable_oscMellin`, for every `s ∈ ℂ` the Mellin integrals
`∫_1^{log₂(N+2)} u^{s-1} (F(u) - Π₀F(u)) du` converge as `N → ∞` to the entire function
`oscMellin F p s`. -/
theorem tendsto_integral_oscFun (F : ∀ L, (ι L → ℝ) → ℂ) (p : ∀ L, ι L → ℕ) (ρ W : ℕ → ℝ)
    (pmax : ℕ → ℕ) (hρ : ∀ L, 0 ≤ ρ L) (hF : ∀ L, 2 ≤ L → HasModeExp (ρ L) (F L) (W L))
    (hp : ∀ L j, (p L j).Prime) (hinj : ∀ L, Function.Injective (p L))
    (hpP : ∀ L j, p L j ≤ pmax L) (hρP : ∀ L, 2 * (pmax L : ℝ) ≤ Real.exp (ρ L))
    {C κ : ℝ} (hκ : κ < 8) (hW : ∀ᶠ L : ℕ in atTop, W L ≤ Real.exp (C * (L : ℝ) ^ κ))
    (s : ℂ) :
    Tendsto (fun N : ℕ => ∫ u in (1 : ℝ)..Real.logb 2 ((N : ℝ) + 2),
        (u : ℂ) ^ (s - 1) * oscFun F p u) atTop (𝓝 (oscMellin F p s)) := by
  obtain ⟨v, hv, hbound⟩ := exists_cell_majorant F p ρ W pmax hρ hF hp hinj hpP hρP hκ hW
  have hR : 0 ≤ ‖s - 1‖ := norm_nonneg _
  have hsum : Summable fun n => cellOsc F p (n + 2) s :=
    Summable.of_norm_bounded (hv _ hR) fun n => hbound _ hR n s le_rfl
  have hlim := hsum.hasSum.tendsto_sum_nat
  set a : ℕ → ℝ := fun k => Real.logb 2 ((k : ℝ) + 2) with ha
  have hak : ∀ k : ℕ, a k = Real.logb 2 ((k + 2 : ℕ) : ℝ) := by
    intro k
    simp only [ha]
    congr 1
    push_cast
    ring
  have hak1 : ∀ k : ℕ, a (k + 1) = Real.logb 2 (((k + 2 : ℕ) : ℝ) + 1) := by
    intro k
    simp only [ha]
    congr 1
    push_cast
    ring
  have heqOn : ∀ k : ℕ, Set.EqOn
      (fun u : ℝ => (u : ℂ) ^ (s - 1) * frozenOsc F p (k + 2) u)
      (fun u : ℝ => (u : ℂ) ^ (s - 1) * oscFun F p u)
      (Set.Ioo (Real.logb 2 ((k + 2 : ℕ) : ℝ)) (Real.logb 2 (((k + 2 : ℕ) : ℝ) + 1))) := by
    intro k u hu
    have hfl := floor_two_rpow_eq (by omega : 1 ≤ k + 2) hu.1.le hu.2
    simp only [oscFun]
    rw [hfl]
  have hcell : ∀ k : ℕ, ∫ u in a k..a (k + 1), (u : ℂ) ^ (s - 1) * oscFun F p u =
      cellOsc F p (k + 2) s := by
    intro k
    have hL : 2 ≤ k + 2 := by omega
    rw [hak, hak1]
    exact (intervalIntegral.integral_congr_Ioo_of_le (logb_cell_mono hL) (heqOn k)).symm
  have hadj : ∀ N : ℕ, ∫ u in (1 : ℝ)..Real.logb 2 ((N : ℝ) + 2),
      (u : ℂ) ^ (s - 1) * oscFun F p u = ∑ k ∈ Finset.range N, cellOsc F p (k + 2) s := by
    intro N
    have h0 : a 0 = 1 := by
      simp only [ha, Nat.cast_zero, zero_add]
      exact Real.logb_self_eq_one (by norm_num)
    have hN : a N = Real.logb 2 ((N : ℝ) + 2) := rfl
    rw [← h0, ← hN, ← intervalIntegral.sum_integral_adjacent_intervals]
    · exact Finset.sum_congr rfl fun k _ => hcell k
    · intro k _
      have hL : 2 ≤ k + 2 := by omega
      have hab := logb_cell_mono hL
      rw [hak, hak1]
      have hg : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s - 1) * frozenOsc F p (k + 2) u)
          volume (Real.logb 2 ((k + 2 : ℕ) : ℝ)) (Real.logb 2 (((k + 2 : ℕ) : ℝ) + 1)) := by
        refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.mul (fun u hu => ?_)
          (continuousOn_cell_integrand F p (hρ _) (hF _ hL)).continuousOn
        have hu1 : 1 ≤ u := by
          rw [Set.uIcc_of_le hab] at hu
          exact (one_le_logb_cell hL).trans hu.1
        exact (Complex.continuousAt_ofReal_cpow_const u (s - 1)
          (Or.inr (by linarith))).continuousWithinAt
      exact hg.congr_uIoo (by rw [Set.uIoo_of_le hab]; exact heqOn k)
  simp_rw [hadj]
  exact hlim

end OscMellin

/-! ## The weight of the prime-phase observable grows like `exp(O(L^{23/3} log L))` -/

section Asymptotics

/-- Arithmetic of the exponent of the oscillating-mode weight: with `P_L = L³`,
`e^ρ = 2 p_max + 1`, `p_max ≤ C_p L⁵ log L` and `|t| ≤ C_t L^{1/6} (log L)^r`, one has
`log L + |t| L (√(2P_L) e^ρ + 2√L) ≤ (1 + C_t(4C_p + 4)) L^{23/3} (log L)^{r+1}`. -/
theorem weight_exponent_le {x pm T Cp Ct r : ℝ} (hx : 3 ≤ x) (hCt : 0 ≤ Ct)
    (hr : 0 ≤ r) (hpm0 : 0 ≤ pm) (hpm : pm ≤ Cp * x ^ 5 * Real.log x)
    (hT : T ≤ Ct * x ^ (1 / 6 : ℝ) * Real.log x ^ r) :
    Real.log x + T * (x * (Real.sqrt (2 * x ^ 3) * (2 * pm + 1) + |2 * Real.sqrt x|)) ≤
      (1 + Ct * (4 * Cp + 4)) * (x ^ (23 / 3 : ℝ) * Real.log x ^ (r + 1)) := by
  have hx0 : 0 < x := by linarith
  have hℓ1 : 1 ≤ Real.log x := by
    have h := Real.exp_one_lt_d9
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  set ℓ := Real.log x with hℓ
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  set y := x * Real.sqrt x with hy
  have hy0 : 0 ≤ y := by positivity
  have hsq : Real.sqrt (2 * x ^ 3) ≤ 2 * y := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have : (2 * y) ^ 2 = 4 * x ^ 3 := by
      calc (2 * y) ^ 2 = 4 * x ^ 2 * Real.sqrt x ^ 2 := by rw [hy]; ring
        _ = 4 * x ^ 3 := by rw [hsx]; ring
    rw [this]
    nlinarith [pow_pos hx0 3]
  have hx5 : 1 ≤ x ^ 5 := one_le_pow₀ (by linarith)
  have hx5l : 1 ≤ x ^ 5 * ℓ := by nlinarith
  have hpm' : 2 * pm + 1 ≤ (2 * Cp + 1) * (x ^ 5 * ℓ) := by nlinarith
  have hsqx : Real.sqrt x ≤ y := by
    rw [hy]
    nlinarith [Real.sqrt_nonneg x]
  have habs : |2 * Real.sqrt x| ≤ 2 * y * (x ^ 5 * ℓ) := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hinner : Real.sqrt (2 * x ^ 3) * (2 * pm + 1) + |2 * Real.sqrt x| ≤
      (4 * Cp + 4) * (y * (x ^ 5 * ℓ)) := by
    have h1 : Real.sqrt (2 * x ^ 3) * (2 * pm + 1) ≤ 2 * y * ((2 * Cp + 1) * (x ^ 5 * ℓ)) :=
      mul_le_mul hsq hpm' (by positivity) (by positivity)
    nlinarith
  have hT' : T * (x * (Real.sqrt (2 * x ^ 3) * (2 * pm + 1) + |2 * Real.sqrt x|)) ≤
      Ct * x ^ (1 / 6 : ℝ) * ℓ ^ r * (x * ((4 * Cp + 4) * (y * (x ^ 5 * ℓ)))) :=
    mul_le_mul hT (mul_le_mul_of_nonneg_left hinner hx0.le) (by positivity) (by positivity)
  have hxpow : x ^ (1 / 6 : ℝ) * (x * (y * x ^ 5)) = x ^ (23 / 3 : ℝ) := by
    have hs : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
    calc x ^ (1 / 6 : ℝ) * (x * (y * x ^ 5))
        = x ^ (1 / 6 : ℝ) * x ^ (1 : ℝ) * x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (5 : ℝ) := by
          rw [Real.rpow_one, hy, hs, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          ring
      _ = x ^ ((1 / 6 : ℝ) + 1 + 1 + 1 / 2 + 5) := by
          rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hx0]
      _ = x ^ (23 / 3 : ℝ) := by norm_num
  have hℓpow : ℓ ^ r * ℓ = ℓ ^ (r + 1) := (Real.rpow_add_one (by positivity) r).symm
  have hlog : ℓ ≤ x ^ (23 / 3 : ℝ) * ℓ ^ (r + 1) := by
    have h1 : ℓ ≤ ℓ ^ (r + 1) := by
      calc ℓ = ℓ ^ (1 : ℝ) := (Real.rpow_one ℓ).symm
        _ ≤ ℓ ^ (r + 1) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
    have h2 : 1 ≤ x ^ (23 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h3 : 0 ≤ ℓ ^ (r + 1) := by positivity
    nlinarith
  have heq : Ct * x ^ (1 / 6 : ℝ) * ℓ ^ r * (x * ((4 * Cp + 4) * (y * (x ^ 5 * ℓ)))) =
      Ct * (4 * Cp + 4) * (x ^ (1 / 6 : ℝ) * (x * (y * x ^ 5))) * (ℓ ^ r * ℓ) := by ring
  rw [heq, hxpow, hℓpow] at hT'
  nlinarith

/-- **Weight bound for the prime-phase observable.**  With `P_L = L³` phases per entry, shift
`2√L`, strip width `ρ_L = log(2 p_max(L) + 1)`, and the inputs `p_max(L) ≤ C_p L⁵ log L`
(nth-prime bound for the first `P_tot ≤ L⁵` primes) and `|t_a(L)| ≤ C_t L^{1/6} (log L)^r`,
the weight `∑_h |c_h| e^{ρ|h|₁}` is eventually at most `exp(L^κ)` for every `κ > 23/3`. -/
theorem eventually_phaseObsWeight_le {B : Type*} [Fintype B] (t : ℕ → B → ℂ) (pmax : ℕ → ℕ)
    {Cp Ct r κ : ℝ} (hCt : 0 ≤ Ct) (hr : 0 ≤ r) (hκ : 23 / 3 < κ)
    (hpmax : ∀ᶠ L : ℕ in atTop, (pmax L : ℝ) ≤ Cp * (L : ℝ) ^ 5 * Real.log L)
    (ht : ∀ᶠ L : ℕ in atTop, ∀ a, ‖t L a‖ ≤ Ct * (L : ℝ) ^ (1 / 6 : ℝ) * Real.log L ^ r) :
    ∀ᶠ L : ℕ in atTop, phaseObsWeight L (L ^ 3) (t L) (2 * Real.sqrt L)
      (Real.log (2 * pmax L + 1)) ≤ Real.exp ((L : ℝ) ^ κ) := by
  set A : ℝ := 1 + Ct * (4 * Cp + 4) with hA
  set K : ℝ := Fintype.card B * A with hK
  have hlo := ((isLittleO_log_rpow_rpow_atTop (r + 1) (by linarith : (0 : ℝ) < κ - 23 / 3)).comp_tendsto
    tendsto_natCast_atTop_atTop).const_mul_left K
  have hKb := hlo.bound one_pos
  filter_upwards [hKb, hpmax, ht, eventually_ge_atTop 3] with L hKL hpL htL hL3
  have hx3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
  have hx0 : (0 : ℝ) < L := by linarith
  set M : ℝ := A * ((L : ℝ) ^ (23 / 3 : ℝ) * Real.log L ^ (r + 1)) with hM
  have hfac : ∀ a, (L : ℝ) * Real.exp (‖t L a‖ * ((L : ℝ) * (Real.sqrt (2 * ((L ^ 3 : ℕ) : ℝ)) *
      Real.exp (Real.log (2 * (pmax L : ℝ) + 1)) + |2 * Real.sqrt L|))) ≤ Real.exp M := by
    intro a
    rw [Real.exp_log (by positivity), Nat.cast_pow]
    calc (L : ℝ) * Real.exp (‖t L a‖ * ((L : ℝ) * (Real.sqrt (2 * (L : ℝ) ^ 3) *
          (2 * (pmax L : ℝ) + 1) + |2 * Real.sqrt L|)))
        = Real.exp (Real.log L + ‖t L a‖ * ((L : ℝ) * (Real.sqrt (2 * (L : ℝ) ^ 3) *
          (2 * (pmax L : ℝ) + 1) + |2 * Real.sqrt L|))) := by
          rw [Real.exp_add, Real.exp_log hx0]
      _ ≤ Real.exp M := Real.exp_le_exp.2 (weight_exponent_le hx3 hCt hr (by positivity) hpL (htL a))
  have hprod : phaseObsWeight L (L ^ 3) (t L) (2 * Real.sqrt L) (Real.log (2 * pmax L + 1)) ≤
      Real.exp (Fintype.card B * M) := by
    unfold phaseObsWeight
    calc ∏ a, ((L : ℝ) * Real.exp (‖t L a‖ * ((L : ℝ) * (Real.sqrt (2 * ((L ^ 3 : ℕ) : ℝ)) *
          Real.exp (Real.log (2 * (pmax L : ℝ) + 1)) + |2 * Real.sqrt L|))))
        ≤ ∏ _a : B, Real.exp M := Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => hfac a
      _ = Real.exp (Fintype.card B * M) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  refine hprod.trans (Real.exp_le_exp.2 ?_)
  simp only [Function.comp_apply, one_mul, Real.norm_eq_abs] at hKL
  have h1 : K * Real.log L ^ (r + 1) ≤ (L : ℝ) ^ (κ - 23 / 3) := by
    refine (le_abs_self _).trans (hKL.trans ?_)
    rw [abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  have h2 : (L : ℝ) ^ (23 / 3 : ℝ) * (L : ℝ) ^ (κ - 23 / 3) = (L : ℝ) ^ κ := by
    rw [← Real.rpow_add hx0]
    ring_nf
  calc (Fintype.card B : ℝ) * M = (L : ℝ) ^ (23 / 3 : ℝ) * (K * Real.log L ^ (r + 1)) := by
        rw [hM, hK]
        ring
    _ ≤ (L : ℝ) ^ (23 / 3 : ℝ) * (L : ℝ) ^ (κ - 23 / 3) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (L : ℝ) ^ κ := h2

/-- **eq:MFph-MPiFph for the prime-phase construction.**  For the dense prime-phase observable
`F_L(θ) = ∏_a Tr exp[t_a(L) (D(θ) - 2√L)]` with `P_L = L³` phases per entry, phases
`θ_j(u) = T(u) log p_j` driven by the clock `T(u) = exp(2^{8u})`, distinct primes
`p_j ≤ p_max(L)` with `p_max(L) ≤ C_p L⁵ log L`, and `|t_a(L)| ≤ C_t L^{1/6} (log L)^r`:
the Mellin transform on `[1, ∞)` of `F - Π₀F` is entire, and for every `s` it is the limit of
the Mellin integrals `∫_1^{log₂(N+2)} u^{s-1} (F(u) - Π₀F(u)) du`. -/
theorem oscMellin_phaseObs {B : Type*} [Fintype B] (t : ℕ → B → ℂ)
    (pmax : ℕ → ℕ) (p : ∀ L, PhaseIdx L (L ^ 3) → ℕ) (hp : ∀ L j, (p L j).Prime)
    (hinj : ∀ L, Function.Injective (p L)) (hpP : ∀ L j, p L j ≤ pmax L) {Cp Ct r : ℝ}
    (hCt : 0 ≤ Ct) (hr : 0 ≤ r)
    (hpmax : ∀ᶠ L : ℕ in atTop, (pmax L : ℝ) ≤ Cp * (L : ℝ) ^ 5 * Real.log L)
    (ht : ∀ᶠ L : ℕ in atTop, ∀ a, ‖t L a‖ ≤ Ct * (L : ℝ) ^ (1 / 6 : ℝ) * Real.log L ^ r) :
    Differentiable ℂ (oscMellin (ι := fun L => PhaseIdx L (L ^ 3))
      (fun L => phaseObs L (L ^ 3) (t L) (2 * Real.sqrt L)) p) ∧
    ∀ s : ℂ, Tendsto (fun N : ℕ => ∫ u in (1 : ℝ)..Real.logb 2 ((N : ℝ) + 2),
        (u : ℂ) ^ (s - 1) * oscFun (ι := fun L => PhaseIdx L (L ^ 3))
          (fun L => phaseObs L (L ^ 3) (t L) (2 * Real.sqrt L)) p u) atTop
      (𝓝 (oscMellin (ι := fun L => PhaseIdx L (L ^ 3))
        (fun L => phaseObs L (L ^ 3) (t L) (2 * Real.sqrt L)) p s)) := by
  have hρ : ∀ L, 0 ≤ Real.log (2 * (pmax L : ℝ) + 1) := fun L =>
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (pmax L) : (0 : ℝ) ≤ pmax L)])
  have hF : ∀ L, 2 ≤ L → HasModeExp (Real.log (2 * (pmax L : ℝ) + 1))
      (phaseObs L (L ^ 3) (t L) (2 * Real.sqrt L))
      (phaseObsWeight L (L ^ 3) (t L) (2 * Real.sqrt L) (Real.log (2 * (pmax L : ℝ) + 1))) :=
    fun L hL => hasModeExp_phaseObs (pow_pos (by omega) 3) (hρ L) _ _
  have hρP : ∀ L, 2 * (pmax L : ℝ) ≤ Real.exp (Real.log (2 * (pmax L : ℝ) + 1)) := fun L => by
    rw [Real.exp_log (by positivity)]
    linarith
  have hW : ∀ᶠ L : ℕ in atTop,
      phaseObsWeight L (L ^ 3) (t L) (2 * Real.sqrt L) (Real.log (2 * (pmax L : ℝ) + 1)) ≤
        Real.exp (1 * (L : ℝ) ^ (47 / 6 : ℝ)) := by
    filter_upwards [eventually_phaseObsWeight_le t pmax hCt hr
      (by norm_num : (23 : ℝ) / 3 < 47 / 6) hpmax ht] with L hL
    simpa using hL
  exact ⟨differentiable_oscMellin (ι := fun L => PhaseIdx L (L ^ 3)) _ p _ _ pmax hρ hF hp hinj
      hpP hρP (by norm_num) hW,
    fun s => tendsto_integral_oscFun (ι := fun L => PhaseIdx L (L ^ 3)) _ p _ _ pmax hρ hF hp
      hinj hpP hρP (by norm_num) hW s⟩

end Asymptotics

/-! ## The inputs: nth-prime bound (Chebyshev) and thermal coefficients -/

section Inputs

/-- Chebyshev's lower bound on `π(x)` (`Chebyshev.pi_ge'`) gives `π(⌊32 n log n⌋) ≥ n + 1` for
`n ≥ 2`. -/
theorem primeCounting_floor_ge {n : ℕ} (hn : 2 ≤ n) :
    n + 1 ≤ Nat.primeCounting ⌊32 * (n : ℝ) * Real.log n⌋₊ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 := Real.log_two_gt_d9
  have hℓ : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  set ℓ := Real.log (n : ℝ) with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  set x : ℝ := 32 * (n : ℝ) * ℓ with hx
  have hnℓ : 1.38 ≤ (n : ℝ) * ℓ := by nlinarith
  have hx2 : 2 ≤ x := by rw [hx]; nlinarith
  have hx1 : 1 < x := by linarith
  have hlogx : Real.log x ≤ 7 * ℓ := by
    have h32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
      norm_num
    have hlogℓ : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos hℓ0).trans (by linarith)
    rw [hx, Real.log_mul (by positivity) hℓ0.ne', Real.log_mul (by norm_num) (by positivity), h32]
    linarith
  have hlogx2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx0 : 0 < Real.log x := by linarith
  have hlogx2' : Real.log (x + 2) ≤ 2 * Real.log x := by
    calc Real.log (x + 2) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log x := by linarith
  have hge := Chebyshev.pi_ge' hx1
  have key : ((n : ℝ) + 1) ≤ ((x - 1) * Real.log 2 - Real.log (x + 2)) / Real.log x := by
    rw [le_div_iff₀ hlogx0]
    have h1 : ((n : ℝ) + 1) * Real.log x + Real.log (x + 2) ≤ ((n : ℝ) + 3) * (7 * ℓ) := by
      have := mul_le_mul_of_nonneg_left hlogx (by positivity : (0 : ℝ) ≤ (n : ℝ) + 3)
      nlinarith
    have hA : 0.6931471803 * ((n : ℝ) * ℓ) ≤ ((n : ℝ) * ℓ) * Real.log 2 := by nlinarith
    have hB : 21 * ℓ ≤ 10.5 * ((n : ℝ) * ℓ) := by nlinarith
    have h2 : ((n : ℝ) + 3) * (7 * ℓ) ≤ (x - 1) * Real.log 2 := by
      rw [hx]
      nlinarith
    linarith
  have : ((n + 1 : ℕ) : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- **nth-prime bound.**  For `n ≥ 2`, the `n`-th prime (0-indexed) satisfies
`p_n ≤ 32 n log n`. -/
theorem nth_prime_le {n : ℕ} (hn : 2 ≤ n) :
    (Nat.nth Nat.Prime n : ℝ) ≤ 32 * n * Real.log n := by
  have h := primeCounting_floor_ge hn
  have hle : Nat.nth Nat.Prime n ≤ ⌊32 * (n : ℝ) * Real.log n⌋₊ := by
    by_contra hlt
    push Not at hlt
    have hmono : Nat.primeCounting ⌊32 * (n : ℝ) * Real.log n⌋₊ ≤ n := by
      have := Nat.monotone_primeCounting' (Nat.succ_le_of_lt hlt)
      rw [Nat.primeCounting'_nth_eq] at this
      exact this
    omega
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  calc (Nat.nth Nat.Prime n : ℝ) ≤ ⌊32 * (n : ℝ) * Real.log n⌋₊ := by exact_mod_cast hle
    _ ≤ 32 * n * Real.log n := Nat.floor_le (by positivity)

/-- The prime labels of eq:thetaijalpha: a fixed enumeration of the first `P_tot` primes, one
for each phase label. -/
def primeLabel (L : ℕ) (j : PhaseIdx L (L ^ 3)) : ℕ :=
  Nat.nth Nat.Prime (Fintype.equivFin (PhaseIdx L (L ^ 3)) j)

/-- `P_tot = card (PhaseIdx L L³) ≤ L⁵`. -/
theorem card_phaseIdx_le (L : ℕ) : Fintype.card (PhaseIdx L (L ^ 3)) ≤ L ^ 5 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  calc Fintype.card {x : Fin L × Fin L // x.1 ≤ x.2} * L ^ 3
      ≤ Fintype.card (Fin L × Fin L) * L ^ 3 :=
        Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
    _ = L ^ 5 := by
        rw [Fintype.card_prod, Fintype.card_fin]
        ring

theorem primeLabel_prime (L : ℕ) (j : PhaseIdx L (L ^ 3)) : (primeLabel L j).Prime :=
  Nat.prime_nth_prime _

theorem primeLabel_injective (L : ℕ) : Function.Injective (primeLabel L) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp
    (Fin.val_injective.comp (Fintype.equivFin _).injective)

theorem primeLabel_le (L : ℕ) (j : PhaseIdx L (L ^ 3)) :
    primeLabel L j ≤ Nat.nth Nat.Prime (L ^ 5) :=
  Nat.nth_monotone Nat.infinite_setOfPred_prime
    ((Fin.is_lt _).le.trans (card_phaseIdx_le L))

/-- The largest label prime is `≤ 160 L⁵ log L`. -/
theorem nth_prime_pow_five_le {L : ℕ} (hL : 2 ≤ L) :
    (Nat.nth Nat.Prime (L ^ 5) : ℝ) ≤ 160 * (L : ℝ) ^ 5 * Real.log L := by
  have h5 : 2 ≤ L ^ 5 := le_trans hL (Nat.le_self_pow (by norm_num) L)
  have := nth_prime_le h5
  push_cast at this
  rw [Real.log_pow] at this
  have h' : (32 : ℝ) * (L : ℝ) ^ 5 * ((5 : ℕ) * Real.log L) = 160 * (L : ℝ) ^ 5 * Real.log L := by
    push_cast
    ring
  linarith

/-- The thermal coefficient `t_a(L) = (β_a + i τ_a u_L) (2/u_L)^{2/3} L^{1/6}`, `u_L = log₂ L`:
for `τ = 0` this is the real thermal coefficient of §4.3, and for `τ ≠ 0` the complex
coefficient `t_L` of eq:tL. -/
def thermalCoeff {B : Type*} (β τ : B → ℝ) (L : ℕ) (a : B) : ℂ :=
  ((β a : ℂ) + ((τ a * Real.logb 2 L : ℝ) : ℂ) * Complex.I) *
    (((2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 6 : ℝ) : ℝ) : ℂ)

/-- `|t_a(L)| ≤ 2(|β_a| + |τ_a|) L^{1/6} log L` for `L ≥ 4`. -/
theorem norm_thermalCoeff_le {B : Type*} (β τ : B → ℝ) {L : ℕ} (hL : 4 ≤ L) (a : B) :
    ‖thermalCoeff β τ L a‖ ≤
      2 * (|β a| + |τ a|) * (L : ℝ) ^ (1 / 6 : ℝ) * Real.log L ^ (1 : ℝ) := by
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog2 := Real.log_two_gt_d9
  have hu2 : 2 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    norm_num
    linarith
  have hlogL : 1 ≤ Real.log L := by
    have h1 : Real.log 4 ≤ Real.log L := Real.log_le_log (by norm_num) hL'
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hu_le : Real.logb 2 L ≤ 2 * Real.log L := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  have hfac : (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by rw [div_le_one (by linarith)]; exact hu2) (by norm_num)
  have hLpow : 0 ≤ (L : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have hz : ‖(β a : ℂ) + ((τ a * Real.logb 2 L : ℝ) : ℂ) * Complex.I‖ ≤
      |β a| + |τ a| * Real.logb 2 L := by
    calc ‖(β a : ℂ) + ((τ a * Real.logb 2 L : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(β a : ℂ)‖ + ‖((τ a * Real.logb 2 L : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |β a| + |τ a| * Real.logb 2 L := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.logb 2 L)]
  have hz2 : |β a| + |τ a| * Real.logb 2 L ≤ 2 * (|β a| + |τ a|) * Real.log L := by
    have h1 := mul_le_mul_of_nonneg_left hu_le (abs_nonneg (τ a))
    have h2 := mul_le_mul_of_nonneg_left hlogL (abs_nonneg (β a))
    nlinarith [abs_nonneg (β a), abs_nonneg (τ a)]
  unfold thermalCoeff
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_one]
  calc ‖(β a : ℂ) + ((τ a * Real.logb 2 L : ℝ) : ℂ) * Complex.I‖ *
        ((2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 6 : ℝ))
      ≤ (|β a| + |τ a| * Real.logb 2 L) *
          ((2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_right hz (by positivity)
    _ ≤ (2 * (|β a| + |τ a|) * Real.log L) * (1 * (L : ℝ) ^ (1 / 6 : ℝ)) :=
        mul_le_mul hz2 (mul_le_mul_of_nonneg_right hfac hLpow) (by positivity) (by positivity)
    _ = 2 * (|β a| + |τ a|) * (L : ℝ) ^ (1 / 6 : ℝ) * Real.log L := by ring

/-- **eq:MFph-MPiFph for the prime-phase construction, no remaining inputs.**  For the dense
prime-phase observable `F_L(θ) = ∏_a Tr exp[t_a(L)(D(θ) - 2√L)]` of eq:Gij with `P_L = L³`
phases per entry, phases `θ_j(u) = T(u) log p_j` labelled by the first `P_tot` primes
(`primeLabel`), clock `T(u) = exp(2^{8u})`, and thermal coefficients
`t_a(L) = (β_a + i τ_a u_L)(2/u_L)^{2/3} L^{1/6}` (`τ = 0`: §4.3; `τ ≠ 0`: eq:tL), the Mellin
transform on `[1, ∞)` of `F - Π₀F` is entire, and for every `s` it is the limit of the Mellin
integrals `∫_1^{log₂(N+2)} u^{s-1} (F(u) - Π₀F(u)) du`. -/
theorem oscMellin_primePhase {B : Type*} [Fintype B] (β τ : B → ℝ) :
    Differentiable ℂ (oscMellin (ι := fun L => PhaseIdx L (L ^ 3))
      (fun L => phaseObs L (L ^ 3) (thermalCoeff β τ L) (2 * Real.sqrt L)) primeLabel) ∧
    ∀ s : ℂ, Tendsto (fun N : ℕ => ∫ u in (1 : ℝ)..Real.logb 2 ((N : ℝ) + 2),
        (u : ℂ) ^ (s - 1) * oscFun (ι := fun L => PhaseIdx L (L ^ 3))
          (fun L => phaseObs L (L ^ 3) (thermalCoeff β τ L) (2 * Real.sqrt L)) primeLabel u)
      atTop (𝓝 (oscMellin (ι := fun L => PhaseIdx L (L ^ 3))
        (fun L => phaseObs L (L ^ 3) (thermalCoeff β τ L) (2 * Real.sqrt L)) primeLabel s)) := by
  have hCt : (0 : ℝ) ≤ 2 * ∑ b, (|β b| + |τ b|) := by positivity
  refine oscMellin_phaseObs (fun L => thermalCoeff β τ L) (fun L => Nat.nth Nat.Prime (L ^ 5))
    primeLabel primeLabel_prime primeLabel_injective primeLabel_le (Cp := 160)
    (Ct := 2 * ∑ b, (|β b| + |τ b|)) (r := 1) hCt zero_le_one ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with L hL
    exact nth_prime_pow_five_le hL
  · filter_upwards [eventually_ge_atTop 4] with L hL a
    refine (norm_thermalCoeff_le β τ hL a).trans ?_
    have hsum : |β a| + |τ a| ≤ ∑ b, (|β b| + |τ b|) :=
      Finset.single_le_sum (f := fun b => |β b| + |τ b|) (fun b _ => by positivity)
        (Finset.mem_univ a)
    have hlog : 0 ≤ Real.log (L : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    have hLpow : 0 ≤ (L : ℝ) ^ (1 / 6 : ℝ) := by positivity
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hLpow) hlog
    linarith

end Inputs

end MellinAveraging.QuasiRandom

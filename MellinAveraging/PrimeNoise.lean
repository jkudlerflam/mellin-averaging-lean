import Mathlib

/-!
# The pseudorandom walk: prime noise (§4.2)

Formalization of the arithmetic, probabilistic and complex-analytic steps of §4.2
("The pseudorandom walk") of the paper. The displays of §4.2 carry no `\label`; below they are
named by their content. Notation: `m ≥ 1`, `Ω = 2^m`, `Q = 2^{(8m)^2}`, `y = 2^{(8m)^3}`,
`ω_p = Ω log(p/Q)`, `α_p = √(2Ω log p/(πp))`, `V₀(y) = Σ_{Q<p<eQ} α_p cos(ω_p y)`.

## Main results

1. *Frequency of a product of phases* (display `Σ_p ν_p ω_p = Ω log(Π_p p^{ν_p} Q^{-Σν_p})`):
   `freq_eq_log_prod`; it vanishes only if all `ν_p = 0` (`Q` a power of two, odd primes,
   via `p`-adic valuations): `eq_zero_of_freq_eq_zero`.
2. *Frequency gap* ("two different integers below `(eQ)^d` have ratio at least
   `1 + (eQ)^{-d}`"): `log_gap`, `freq_gap` (`|λ| ≥ Ω log(1 + P^{-d})`), `freq_gap'`
   (`|λ| ≥ Ω P^{-d}/2`), and the paper setting `freq_gap_paper`.
3. *Phase averaging* (display `|(1/√y)∫ e^{iλy'}| ≤ 2/(√y|λ|)`): `phase_average_le`.
4. *Scale arithmetic*: `sqrt_y_eq` (`√y = Q^{4m}`), `scale_bound` (honest form of
   `2(eQ)^{2m}/(Q^{4m}Ω) ≪ Q^{-m}`: with the explicit gap constant the bound is
   `4(eQ)^{2m}/(Q^{4m}Ω) ≤ Q^{-m}Ω^{-1}`), `phase_average_le_scale`,
   `rank_average_phase_product` (the whole chain: every product of up to `2m` phase factors
   averages to at most `Q^{-m}Ω^{-1}` over a window of length `√y`), `m_bounds`, `logb_edge`,
   `m_bounds_edge` (`m ≃ (1/8)((2/3)u)^{1/3}` at the edge `y = (3/2)L^{2/3}`, `L = 2^u`).
5. *Uniform phases* (two-point function display): `phaseMeasure` (uniform law on `[0,2π)`),
   `expect_cos_mul_cos` (`E[cos(θ+a)cos(θ+b)] = cos(a-b)/2`), `covariance_uniform_phases`
   (independent phases via `Measure.pi`), `prime_noise_covariance`
   (`⟨V₀(y)V₀(y+z)⟩_θ = (Ω/π) Σ (log p/p) cos(ω_p z)`).
6. *Prime number theorem with error term* (display `Σ_{p≤x} log p = x + O(x e^{-c√(log x)})`):
   a **literature input**, entered as the hypothesis `PNTErrorTerm K c` (not proved).
   Consequences: `sqrt_log_Q`, `exp_error_at_Q` (`e^{-c√(log Q)} = e^{-8c√(log 2)m}
   = 2^{-m}e^{-δm}`), `delta_pos_iff` (`δ > 0 ↔ c > √(log 2)/8`), `pnt_error_beyond`,
   `pnt_relative_error`, `pnt_window`; summation by parts `prime_sum_vs_integral`
   (`|Σ_{Q<p≤eQ} (log p/p) F(log(p/Q)) - ∫_0^1 F| ≤ K e^{-c√(log Q)}(3 sup|F| + ∫|F'|)`), and
   `covariance_vs_sinc` (the "`≃ sin(Ωz)/(πz)`" step, with error `(K/π)e^{-δm}(3 + Ω|z|)`).
7. *Markov bound for pruning* (display `P(|𝓘| > C√m) ≤ ⟨𝓘^{2m}⟩/(C√m)^{2m} ≤ ... ≤ (2/C²)^m`):
   `markov_even_moment`, `doubleFactorial_le` (`(2m-1)!! ≤ (2m)^m`), `doubleFactorial_div_le`,
   `prune_probability_le`.
8. *Cauchy estimate and truncation* (displays `|𝔷_k| ≤ A 2^{-k}` and
   `|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ A 2^{-m}`): `taylor_hasSum`, `cauchy_coeff_le`,
   `cauchy_truncation`.

9. *Moment bound* ("its average over uniform phases ... is at most `(2m-1)!!`"):
   `gaussDom_add` (Gaussian moment domination is preserved under independent sums of
   variables with vanishing odd moments), `gaussDom_phase_sum`, `moment_bound_phase_sum`
   (`E[(Σ a_i cos(θ_i + b_i))^{2m}] ≤ (2m-1)!! (Σ a_i²/2)^m`), `variance_phase_sum`,
   `prune_probability_phase_sum`; for the interval integral `𝓘 = ∫_{y₁}^{y₂} V₀`:
   `intervalNoise_eq` (exchange of sum and integral), `intervalNoise_variance`,
   `intervalNoise_moment_le` (`E[𝓘^{2m}] ≤ (2m-1)!! (E[𝓘²])^m`), `intervalNoise_prune`,
   `intervalNoise_prune_of_var_le_one` (`Var 𝓘 ≤ 1 ⇒ P(|𝓘| > C√m) ≤ (2/C²)^m`).
10. *Variance of an interval integral* ("a variance of at most one"):
   `norm_windowTransform_sq_le`, `intervalNoise_variance_le`
   (`Var 𝓘 ≤ 2|I| + (8/π)K|I|² e^{-δm}`, via `prime_sum_vs_integral`), `intervalNoise_prune_pnt`.
11. *Rank average = uniform-phase average* for polynomials of degree `≤ 2m` in the phase
   factors: `expect_exp_int`, `expect_exp_character`, `phase_at_rank`, `phasePoly`,
   `rank_average_eq_phase_average` (error `≤ (Σ_j |c_j|) Q^{-m}Ω^{-1}`).

12. *Maximum over subintervals* (pruning rule): `chain_dyadic` (deterministic dyadic chaining),
   `chain_probability` (chaining + union bound + Markov on any finite measure space),
   `prune_max_probability` (uniform phases: `P(max_{y',y''∈I}|∫V₀| > 18C√m) ≤ 2(2V₁/C²)^m`,
   `m ≥ 4`, `V₁ = 2 + (8/π)Ke^{-δm}`). A union bound over a uniform net would cost a factor
   `2^{O(m²)}` and fail; chaining costs only the constant `18` in the threshold.
13. *Rank average of `𝓘^{2m}`*: `IsPhasePoly` (with `.one`, `.mul`, `.pow`, `.cos_sum`),
   `rank_average_phasePoly` (error `(Σ|c_j|) 4(eQ)^d/(WΩ)` for a window of length `W`),
   `rank_moment_le` (`(1/W)∫ 𝓘^{2m} ≤ (2m-1)!!(E𝓘²)^m + (Σ|β_p|)^{2m} 4(eQ)^{2m}/(WΩ)`).
14. *Size of that error, rank-averaged pruned fraction*: `norm_windowTransform_le`,
   `card_primeWindow_le`, `amp_le_of_mem`, `exp4_X_le`, `rank_moment_paper`
   (`(1/√y)∫ 𝓘^{2m} ≤ (2m-1)!!(E𝓘²)^m + 4|I|^{2m}/(2^{32m³}Ω)`), `rankMeasure`,
   `rank_prune_max_fraction` (rank-averaged fraction of pruned unit intervals
   `≤ 2(2V₁/C²)^m + 8/(2^{32m³}Ω(C²m)^m)`).

## Not formalized here

The Gaussianity of `V₀` under uniform phases (CLT); the sharp constant in the variance bound
(`Var 𝓘 ≤ |I| + ...` needs the Plancherel identity `(1/π)∫_0^∞ |∫_I e^{iωy}dy|² dω = |I|`,
which is not in Mathlib; we prove `2|I|`); and the pruning/energy bounds (in
`EdgeOperator.lean`).
-/

open Real Finset

namespace MellinAveraging.PrimeNoise

/-! ## 1. Log-prime frequencies -/

/-- The frequency `ω_p = Ω log(p/Q)` attached to the prime `p`. -/
noncomputable def omega (Ω Q : ℝ) (p : ℕ) : ℝ := Ω * Real.log (p / Q)

/-- The frequency `Σ_p ν_p ω_p` of the product of phase factors `Π_p e^{i ν_p ω_p y}`. -/
noncomputable def freq (Ω Q : ℝ) (S : Finset ℕ) (ν : ℕ → ℤ) : ℝ :=
  ∑ p ∈ S, (ν p : ℝ) * omega Ω Q p

/-- **Frequency of a product of phase factors**:
`Σ_p ν_p ω_p = Ω log(Π_p p^{ν_p} · Q^{-Σ_p ν_p})`. -/
theorem freq_eq_log_prod (Ω : ℝ) {Q : ℝ} (hQ : 0 < Q) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (ν : ℕ → ℤ) :
    freq Ω Q S ν = Ω * Real.log ((∏ p ∈ S, (p : ℝ) ^ ν p) * Q ^ (-(∑ p ∈ S, ν p))) := by
  have hp : ∀ p ∈ S, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hS p hp).pos
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun p hp' => zpow_ne_zero _ (hp p hp').ne')
    (zpow_ne_zero _ hQ.ne'), Real.log_prod (fun p hp' => zpow_ne_zero _ (hp p hp').ne'),
    Real.log_zpow]
  unfold freq omega
  have h : ∀ p ∈ S, (ν p : ℝ) * (Ω * Real.log (p / Q))
      = Ω * Real.log ((p : ℝ) ^ ν p) - Ω * ((ν p : ℝ) * Real.log Q) := by
    intro p hp'
    rw [Real.log_zpow, Real.log_div (hp p hp').ne' hQ.ne']
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul]
  push_cast
  ring

/-- `v_q(Π_p p^{ν_p}) = Σ_p ν_p v_q(p)` for a finite product of prime powers. -/
lemma padicValRat_prod_zpow (q : ℕ) [Fact q.Prime] (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (ν : ℕ → ℤ) :
    padicValRat q (∏ p ∈ S, (p : ℚ) ^ ν p) = ∑ p ∈ S, ν p * padicValRat q p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (hS a (Finset.mem_insert_self a S)).ne_zero
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul (zpow_ne_zero _ ha0)
        (Finset.prod_ne_zero_iff.mpr fun p hp =>
          zpow_ne_zero _ (by exact_mod_cast (hS' p hp).ne_zero)),
      padicValRat.zpow, ih hS']

/-- **Frequency non-vanishing** ("this will only vanish when all of the `ν_p`'s vanish because
`Q` is a power of two and the primes in the sum are odd"): if `Q = 2^k`, the `p ∈ S` are odd
primes and `Ω ≠ 0`, then `Σ_p ν_p ω_p = 0` forces `ν_p = 0` for all `p ∈ S`. -/
theorem eq_zero_of_freq_eq_zero {Ω : ℝ} (hΩ : Ω ≠ 0) (k : ℕ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S) {ν : ℕ → ℤ} (h : freq Ω (2 ^ k) S ν = 0) :
    ∀ q ∈ S, ν q = 0 := by
  set N := ∑ p ∈ S, ν p
  set r : ℚ := (∏ p ∈ S, (p : ℚ) ^ ν p) * ((2 : ℚ) ^ k) ^ (-N) with hr_def
  have hp : ∀ p ∈ S, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hS p hp).pos
  have hr : (r : ℝ) = (∏ p ∈ S, (p : ℝ) ^ ν p) * ((2 : ℝ) ^ k) ^ (-N) := by
    simp [r]
  have hpos : (0 : ℝ) < r := by
    rw [hr]
    exact mul_pos (Finset.prod_pos fun p hp' => zpow_pos (hp p hp') _) (by positivity)
  rw [freq_eq_log_prod Ω (by positivity) hS, ← hr] at h
  have hlog : Real.log r = 0 := (mul_eq_zero.mp h).resolve_left hΩ
  have hr1 : (r : ℝ) = 1 := Real.eq_one_of_pos_of_log_eq_zero hpos hlog
  have hr1' : r = 1 := by exact_mod_cast hr1
  intro q hq
  have := Fact.mk (hS q hq)
  have hval := congrArg (padicValRat q) hr1'
  have hq2 : q ≠ 2 := fun h' => h2 (h' ▸ hq)
  have h2val : padicValRat q (2 : ℚ) = 0 := by
    have h1 : padicValRat q ((2 : ℕ) : ℚ) = padicValNat q 2 := padicValRat.of_nat
    rw [Nat.cast_ofNat] at h1
    rw [h1, padicValNat_primes hq2, Nat.cast_zero]
  have hne : ((2 : ℚ) ^ k) ^ (-N) ≠ 0 := by positivity
  have hne' : (∏ p ∈ S, (p : ℚ) ^ ν p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp' => zpow_ne_zero _ (by exact_mod_cast (hS p hp').ne_zero)
  rw [hr_def, padicValRat.mul hne' hne, padicValRat.zpow, padicValRat.pow, h2val,
    padicValRat_prod_zpow q S hS ν, padicValRat.one] at hval
  rw [Finset.sum_eq_single q] at hval
  · simpa [padicValRat.self (hS q hq).one_lt] using hval
  · intro p hp' hpq
    have : Fact p.Prime := ⟨hS p hp'⟩
    have : padicValNat q p = 0 := padicValNat_primes (Ne.symm hpq)
    simp [this]
  · intro h'; exact absurd hq h'

/-! ## 2. Frequency gap -/

/-- The integer `Π_p p^{ν_p⁺} · Q^{Σ ν_p⁻}` (numerator of the frequency ratio). -/
def numer (Q : ℕ) (S : Finset ℕ) (ν : ℕ → ℤ) : ℕ :=
  (∏ p ∈ S, p ^ (ν p).toNat) * Q ^ (∑ p ∈ S, (-ν p).toNat)

/-- The integer `Π_p p^{ν_p⁻} · Q^{Σ ν_p⁺}` (denominator of the frequency ratio). -/
def denom (Q : ℕ) (S : Finset ℕ) (ν : ℕ → ℤ) : ℕ :=
  (∏ p ∈ S, p ^ (-ν p).toNat) * Q ^ (∑ p ∈ S, (ν p).toNat)

/-- The numerator is a positive integer. -/
lemma numer_pos {Q : ℕ} (hQ : 0 < Q) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (ν : ℕ → ℤ) :
    0 < numer Q S ν :=
  Nat.mul_pos (Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _) (pow_pos hQ _)

/-- The denominator is a positive integer. -/
lemma denom_pos {Q : ℕ} (hQ : 0 < Q) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (ν : ℕ → ℤ) :
    0 < denom Q S ν :=
  Nat.mul_pos (Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _) (pow_pos hQ _)

/-- `Σ ν_p ω_p = Ω (log numer − log denom)`. -/
theorem freq_eq_log_sub (Ω : ℝ) {Q : ℕ} (hQ : 0 < Q) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (ν : ℕ → ℤ) :
    freq Ω Q S ν = Ω * (Real.log (numer Q S ν) - Real.log (denom Q S ν)) := by
  have hp : ∀ p ∈ S, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hS p hp).pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hν : ∀ p, (ν p : ℝ) = ((ν p).toNat : ℝ) - ((-ν p).toNat : ℝ) := fun p => by
    exact_mod_cast (Int.toNat_sub_toNat_neg (ν p)).symm
  unfold numer denom freq omega
  push_cast
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun p hp' => pow_ne_zero _ (hp p hp').ne')
      (pow_ne_zero _ hQ'.ne'),
    Real.log_mul (Finset.prod_ne_zero_iff.mpr fun p hp' => pow_ne_zero _ (hp p hp').ne')
      (pow_ne_zero _ hQ'.ne'),
    Real.log_prod (fun p hp' => pow_ne_zero _ (hp p hp').ne'),
    Real.log_prod (fun p hp' => pow_ne_zero _ (hp p hp').ne'), Real.log_pow, Real.log_pow]
  have h : ∀ p ∈ S, (ν p : ℝ) * (Ω * Real.log (p / Q))
      = Ω * (((ν p).toNat : ℝ) * Real.log p) - Ω * (((-ν p).toNat : ℝ) * Real.log p)
        - Ω * (((ν p).toNat : ℝ) * Real.log Q) + Ω * (((-ν p).toNat : ℝ) * Real.log Q) := by
    intro p hp'
    rw [Real.log_div (hp p hp').ne' hQ'.ne', hν p]
    ring
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Real.log_pow]
  push_cast
  ring

/-- Two distinct positive integers below `M` have log-ratio at least `log(1 + 1/M)`. -/
lemma log_gap {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) {M : ℝ}
    (hxM : (x : ℝ) ≤ M) (hyM : (y : ℝ) ≤ M) :
    Real.log (1 + M⁻¹) ≤ |Real.log x - Real.log y| := by
  wlog h : y < x generalizing x y
  · rw [abs_sub_comm]
    exact this hy hx (Ne.symm hxy) hyM hxM (lt_of_le_of_ne (not_lt.mp h) hxy)
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hyx : (y : ℝ) + 1 ≤ x := by exact_mod_cast h
  calc Real.log (1 + M⁻¹) ≤ Real.log (1 + (y : ℝ)⁻¹) :=
        Real.log_le_log (by have := hy'.trans_le hyM; positivity)
          (add_le_add_right (inv_anti₀ hy' hyM) _)
    _ ≤ Real.log (x / y) := by
        apply Real.log_le_log (by positivity)
        rw [le_div_iff₀ hy', add_mul, inv_mul_cancel₀ hy'.ne']
        linarith
    _ = Real.log x - Real.log y := Real.log_div hx'.ne' hy'.ne'
    _ ≤ |Real.log x - Real.log y| := le_abs_self _

/-- If the primes and `Q` are at most `P ≥ 1` and `Σ|ν_p| ≤ d`, the numerator is at most
`P^d`. -/
lemma numer_le {Q : ℕ} {S : Finset ℕ} {P : ℝ} (hP : 1 ≤ P) (hQP : (Q : ℝ) ≤ P)
    (hSP : ∀ p ∈ S, (p : ℝ) ≤ P) {ν : ℕ → ℤ} {d : ℕ} (hd : ∑ p ∈ S, (ν p).natAbs ≤ d) :
    (numer Q S ν : ℝ) ≤ P ^ d := by
  unfold numer
  push_cast
  have hsum : ∑ p ∈ S, (ν p).toNat + ∑ p ∈ S, (-ν p).toNat ≤ d := by
    rw [← Finset.sum_add_distrib]
    simpa only [Int.toNat_add_toNat_neg_eq_natAbs] using hd
  calc (∏ p ∈ S, (p : ℝ) ^ (ν p).toNat) * (Q : ℝ) ^ (∑ p ∈ S, (-ν p).toNat)
      ≤ (∏ p ∈ S, P ^ (ν p).toNat) * P ^ (∑ p ∈ S, (-ν p).toNat) := by
        apply mul_le_mul _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hQP _) (by positivity)
          (by positivity)
        exact Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p hp => pow_le_pow_left₀ (Nat.cast_nonneg _) (hSP p hp) _)
    _ = P ^ (∑ p ∈ S, (ν p).toNat + ∑ p ∈ S, (-ν p).toNat) := by
        rw [Finset.prod_pow_eq_pow_sum, pow_add]
    _ ≤ P ^ d := pow_le_pow_right₀ hP hsum

/-- If the primes and `Q` are at most `P ≥ 1` and `Σ|ν_p| ≤ d`, the denominator is at most
`P^d`. -/
lemma denom_le {Q : ℕ} {S : Finset ℕ} {P : ℝ} (hP : 1 ≤ P) (hQP : (Q : ℝ) ≤ P)
    (hSP : ∀ p ∈ S, (p : ℝ) ≤ P) {ν : ℕ → ℤ} {d : ℕ} (hd : ∑ p ∈ S, (ν p).natAbs ≤ d) :
    (denom Q S ν : ℝ) ≤ P ^ d := by
  have h := numer_le (Q := Q) hP hQP hSP (ν := fun p => -ν p) (d := d) (by simpa using hd)
  simpa [numer, denom] using h

/-- **Frequency gap.** If the primes and `Q` are at most `P` and `Σ|ν_p| ≤ d`, a nonzero
frequency satisfies `|Σ ν_p ω_p| ≥ Ω log(1 + P^{-d})`. -/
theorem freq_gap {Ω : ℝ} (hΩ : 0 ≤ Ω) {Q : ℕ} (hQ : 0 < Q) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {P : ℝ} (hP : 1 ≤ P) (hQP : (Q : ℝ) ≤ P)
    (hSP : ∀ p ∈ S, (p : ℝ) ≤ P) {ν : ℕ → ℤ} {d : ℕ} (hd : ∑ p ∈ S, (ν p).natAbs ≤ d)
    (hne : freq Ω Q S ν ≠ 0) :
    Ω * Real.log (1 + (P ^ d)⁻¹) ≤ |freq Ω Q S ν| := by
  rw [freq_eq_log_sub Ω hQ hS] at hne ⊢
  rw [abs_mul, abs_of_nonneg hΩ]
  refine mul_le_mul_of_nonneg_left (log_gap (numer_pos hQ hS ν) (denom_pos hQ hS ν) ?_
    (numer_le hP hQP hSP hd) (denom_le hP hQP hSP hd)) hΩ
  intro h
  apply hne
  rw [h, sub_self, mul_zero]

/-- `log(1+t) ≥ t/2` for `0 ≤ t ≤ 1`. -/
lemma half_le_log_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t / 2 ≤ Real.log (1 + t) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + t) (by linarith)
  have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
  have : t / 2 ≤ t / (1 + t) := div_le_div_of_nonneg_left ht0 (by linarith) (by linarith)
  linarith

/-- Cruder form of the gap: `|Σ ν_p ω_p| ≥ Ω P^{-d} / 2`. -/
theorem freq_gap' {Ω : ℝ} (hΩ : 0 ≤ Ω) {Q : ℕ} (hQ : 0 < Q) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {P : ℝ} (hP : 1 ≤ P) (hQP : (Q : ℝ) ≤ P)
    (hSP : ∀ p ∈ S, (p : ℝ) ≤ P) {ν : ℕ → ℤ} {d : ℕ} (hd : ∑ p ∈ S, (ν p).natAbs ≤ d)
    (hne : freq Ω Q S ν ≠ 0) :
    Ω * (P ^ d)⁻¹ / 2 ≤ |freq Ω Q S ν| := by
  refine le_trans ?_ (freq_gap hΩ hQ hS hP hQP hSP hd hne)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (half_le_log_one_add (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hP))) hΩ

/-- **Paper setting** (eq. after "a product of phases has frequency"): `Q = 2^k` with `k ≥ 1`,
primes `p ∈ (Q, eQ]`, integer exponents `ν` not all zero with `Σ|ν_p| ≤ d`. Then the frequency
is nonzero and `|Σ ν_p ω_p| ≥ Ω (eQ)^{-d}/2`. -/
theorem freq_gap_paper {Ω : ℝ} (hΩ : 0 < Ω) {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hSQ : ∀ p ∈ S, 2 ^ k < p ∧ (p : ℝ) ≤ exp 1 * 2 ^ k)
    {ν : ℕ → ℤ} (hν : ∃ q ∈ S, ν q ≠ 0) {d : ℕ} (hd : ∑ p ∈ S, (ν p).natAbs ≤ d) :
    freq Ω (2 ^ k) S ν ≠ 0 ∧ Ω * ((exp 1 * 2 ^ k) ^ d)⁻¹ / 2 ≤ |freq Ω (2 ^ k) S ν| := by
  have h2 : 2 ∉ S := by
    intro h
    have := (hSQ 2 h).1
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hne : freq Ω (2 ^ k) S ν ≠ 0 := by
    intro h
    obtain ⟨q, hq, hq0⟩ := hν
    exact hq0 (eq_zero_of_freq_eq_zero hΩ.ne' k hS h2 h q hq)
  refine ⟨hne, ?_⟩
  have hQ : 0 < 2 ^ k := by positivity
  have he : (1 : ℝ) ≤ exp 1 := Real.one_le_exp zero_le_one
  have hP : (1 : ℝ) ≤ exp 1 * 2 ^ k := one_le_mul_of_one_le_of_one_le he (one_le_pow₀ (by norm_num))
  have hQP : (((2 ^ k : ℕ)) : ℝ) ≤ exp 1 * 2 ^ k := by
    push_cast
    exact le_mul_of_one_le_left (by positivity) he
  have hne' : freq Ω ((2 ^ k : ℕ) : ℝ) S ν ≠ 0 := by push_cast; exact hne
  have := freq_gap' hΩ.le hQ hS hP hQP (fun p hp => (hSQ p hp).2) hd hne'
  push_cast at this
  exact this

/-! ## 3. Phase averaging -/

/-- **Phase averaging** (display after "kills every product of up to `2m` phase factors"):
for `λ ≠ 0` and `T > 0`, `|(1/T) ∫_{y₀}^{y₀+T} e^{iλy} dy| ≤ 2/(T|λ|)`. -/
theorem phase_average_le {lam : ℝ} (hlam : lam ≠ 0) {T : ℝ} (hT : 0 < T) (y₀ : ℝ) :
    ‖(T : ℂ)⁻¹ * ∫ y in y₀..y₀ + T, Complex.exp (Complex.I * lam * y)‖ ≤ 2 / (T * |lam|) := by
  have hc : Complex.I * (lam : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hlam)
  rw [integral_exp_mul_complex hc]
  have hexp : ∀ y : ℝ, ‖Complex.exp (Complex.I * lam * y)‖ = 1 := fun y => by
    rw [Complex.norm_exp]; simp
  have hnc : ‖Complex.I * (lam : ℂ)‖ = |lam| := by simp
  have hlam' : 0 < |lam| := abs_pos.mpr hlam
  rw [norm_mul, norm_div, hnc, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le]
  calc T⁻¹ * (‖Complex.exp (Complex.I * lam * ↑(y₀ + T)) - Complex.exp (Complex.I * lam * ↑y₀)‖
        / |lam|) ≤ T⁻¹ * (2 / |lam|) := by
        gcongr
        calc _ ≤ ‖Complex.exp (Complex.I * lam * ↑(y₀ + T))‖
                + ‖Complex.exp (Complex.I * lam * ↑y₀)‖ := norm_sub_le _ _
          _ = 2 := by rw [hexp, hexp]; norm_num
    _ = 2 / (T * |lam|) := by field_simp

/-! ## 4. Scale arithmetic -/

/-- At `y = 2^{(8m)^3}` the averaging window is `√y = Q^{4m}` with `Q = 2^{(8m)^2}`. -/
theorem sqrt_y_eq (m : ℕ) :
    Real.sqrt ((2 : ℝ) ^ ((8 * m) ^ 3)) = ((2 : ℝ) ^ ((8 * m) ^ 2)) ^ (4 * m) := by
  rw [← pow_mul, show (8 * m) ^ 3 = (8 * m) ^ 2 * (4 * m) * 2 by ring, pow_mul]
  exact Real.sqrt_sq (by positivity)

/-- `e^2 ≤ 8`. -/
lemma exp_one_sq_le_eight : exp 1 ^ 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  nlinarith

/-- Honest version of `2(eQ)^{2m}/(Q^{4m}Ω) ≪ Q^{-m}`: with the explicit gap constant `1/2`
the phase-average bound is `4(eQ)^{2m}/(Q^{4m}Ω)`, and this is at most `Q^{-m} Ω^{-1}`
(`Q = 2^{(8m)^2}`, `Ω = 2^m`, `m ≥ 1`). -/
theorem scale_bound {m : ℕ} (hm : 1 ≤ m) :
    4 * (exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)) ^ (2 * m) / (((2 : ℝ) ^ ((8 * m) ^ 2)) ^ (4 * m) * 2 ^ m)
      ≤ (((2 : ℝ) ^ ((8 * m) ^ 2)) ^ m * 2 ^ m)⁻¹ := by
  set Q : ℝ := (2 : ℝ) ^ ((8 * m) ^ 2) with hQdef
  have hQ : 0 < Q := by positivity
  have key : 4 * exp 1 ^ (2 * m) ≤ Q ^ m := by
    calc 4 * exp 1 ^ (2 * m) = 4 * (exp 1 ^ 2) ^ m := by rw [pow_mul]
      _ ≤ 4 * 8 ^ m := by gcongr; exact exp_one_sq_le_eight
      _ = (2 : ℝ) ^ (3 * m + 2) := by rw [pow_add, pow_mul]; norm_num; ring
      _ ≤ (2 : ℝ) ^ ((8 * m) ^ 2 * m) := by
          apply pow_le_pow_right₀ (by norm_num)
          nlinarith
      _ = Q ^ m := by rw [hQdef, pow_mul]
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_le_iff₀ (by positivity), mul_pow]
  have e1 : (Q ^ m * 2 ^ m)⁻¹ * (Q ^ (4 * m) * 2 ^ m) = Q ^ m * Q ^ (2 * m) := by
    field_simp
    ring
  rw [e1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right key (by positivity)

/-- The phase average over a window `T ≥ Q^{4m}` of a frequency `|λ| ≥ Ω (eQ)^{-2m}/2` is at
most `Q^{-m} Ω^{-1}` (`Q = 2^{(8m)^2}`, `Ω = 2^m`, `m ≥ 1`). -/
theorem phase_average_le_scale {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam : (2 : ℝ) ^ m * ((exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)) ^ (2 * m))⁻¹ / 2 ≤ |lam|)
    {T : ℝ} (hT : ((2 : ℝ) ^ ((8 * m) ^ 2)) ^ (4 * m) ≤ T) (y₀ : ℝ) :
    ‖(T : ℂ)⁻¹ * ∫ y in y₀..y₀ + T, Complex.exp (Complex.I * lam * y)‖
      ≤ (((2 : ℝ) ^ ((8 * m) ^ 2)) ^ m * 2 ^ m)⁻¹ := by
  set Q : ℝ := (2 : ℝ) ^ ((8 * m) ^ 2)
  set E : ℝ := (exp 1 * Q) ^ (2 * m)
  have hE : 0 < E := by positivity
  have hQ4 : 0 < Q ^ (4 * m) := by positivity
  have hT0 : 0 < T := lt_of_lt_of_le hQ4 hT
  have hlam0 : 0 < |lam| := lt_of_lt_of_le (by positivity) hlam
  refine le_trans (phase_average_le (abs_pos.mp hlam0) hT0 y₀) (le_trans ?_ (scale_bound hm))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 2 * (Q ^ (4 * m) * 2 ^ m) = 4 * E * (Q ^ (4 * m) * ((2 : ℝ) ^ m * E⁻¹ / 2)) := by
        field_simp
        norm_num
    _ ≤ 4 * E * (T * |lam|) := by
        gcongr
    _ = 4 * (exp 1 * Q) ^ (2 * m) * (T * |lam|) := rfl

/-- **Paper chain** (display "`|(1/√y)∫ e^{iλy'}| ≤ 2/(√y|λ|) ≲ ... ≪ Q^{-m}`"): for `m ≥ 1`,
`y ≥ 2^{(8m)^3}`, `Q = 2^{(8m)^2}`, `Ω = 2^m`, primes `p ∈ (Q, eQ]` and integer exponents `ν`
not all zero with `Σ|ν_p| ≤ 2m`, the average over a window of length `√y` of
`e^{i (Σ ν_p ω_p) y'}` is at most `Q^{-m} Ω^{-1}`. -/
theorem rank_average_phase_product {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : (2 : ℝ) ^ ((8 * m) ^ 3) ≤ y) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hSQ : ∀ p ∈ S, 2 ^ ((8 * m) ^ 2) < p ∧ (p : ℝ) ≤ exp 1 * 2 ^ ((8 * m) ^ 2))
    {ν : ℕ → ℤ} (hν : ∃ q ∈ S, ν q ≠ 0) (hd : ∑ p ∈ S, (ν p).natAbs ≤ 2 * m) (y₀ : ℝ) :
    ‖(Real.sqrt y : ℂ)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
        Complex.exp (Complex.I * freq (2 ^ m) (2 ^ ((8 * m) ^ 2)) S ν * y')‖
      ≤ (((2 : ℝ) ^ ((8 * m) ^ 2)) ^ m * 2 ^ m)⁻¹ := by
  have hk : 1 ≤ (8 * m) ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨-, hgap⟩ := freq_gap_paper (Ω := (2 : ℝ) ^ m) (by positivity) hk hS hSQ hν hd
  refine phase_average_le_scale hm hgap ?_ y₀
  rw [← sqrt_y_eq]
  exact Real.sqrt_le_sqrt hy

/-- If `m` is the largest integer with `y ≥ 2^{(8m)^3}`, i.e. `2^{(8m)^3} ≤ y < 2^{(8(m+1))^3}`,
then `m ≤ (log₂ y)^{1/3}/8 < m + 1`. -/
theorem m_bounds {m : ℕ} {y : ℝ} (h1 : (2 : ℝ) ^ ((8 * m) ^ 3) ≤ y)
    (h2 : y < (2 : ℝ) ^ ((8 * (m + 1)) ^ 3)) :
    (m : ℝ) ≤ Real.logb 2 y ^ ((1 : ℝ) / 3) / 8 ∧ Real.logb 2 y ^ ((1 : ℝ) / 3) / 8 < m + 1 := by
  have hy : 0 < y := lt_of_lt_of_le (by positivity) h1
  have hA : ((8 * m : ℝ)) ^ 3 ≤ Real.logb 2 y := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hy]
    have : ((8 * m : ℝ)) ^ 3 = (((8 * m) ^ 3 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
    exact h1
  have hB : Real.logb 2 y < ((8 * (m + 1) : ℝ)) ^ 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hy]
    have : ((8 * (m + 1) : ℝ)) ^ 3 = (((8 * (m + 1)) ^ 3 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
    exact h2
  have h3 : (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  have ht : 0 ≤ Real.logb 2 y := le_trans (by positivity) hA
  constructor
  · have := Real.rpow_le_rpow (by positivity) hA (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [h3, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at this
    rw [h3]
    linarith
  · have := Real.rpow_lt_rpow ht hB (by norm_num : (0 : ℝ) < 1 / 3)
    rw [h3, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at this
    rw [h3]
    linarith

/-- At the edge `y = (3/2) L^{2/3}` with `L = 2^u`: `log₂ y = (2/3) u + log₂(3/2)`. -/
theorem logb_edge (u : ℝ) :
    Real.logb 2 ((3 / 2) * ((2 : ℝ) ^ u) ^ ((2 : ℝ) / 3)) = 2 / 3 * u + Real.logb 2 (3 / 2) := by
  rw [Real.logb_mul (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
    Real.logb_rpow (by norm_num) (by norm_num)]
  ring

/-- `m ≃ (1/8)((2/3)u)^{1/3}`: at the edge `y = (3/2)(2^u)^{2/3}`,
`m ≤ ((2/3)u + log₂(3/2))^{1/3}/8 < m + 1`. -/
theorem m_bounds_edge {m : ℕ} {u : ℝ}
    (h1 : (2 : ℝ) ^ ((8 * m) ^ 3) ≤ (3 / 2) * ((2 : ℝ) ^ u) ^ ((2 : ℝ) / 3))
    (h2 : (3 / 2) * ((2 : ℝ) ^ u) ^ ((2 : ℝ) / 3) < (2 : ℝ) ^ ((8 * (m + 1)) ^ 3)) :
    (m : ℝ) ≤ (2 / 3 * u + Real.logb 2 (3 / 2)) ^ ((1 : ℝ) / 3) / 8 ∧
      (2 / 3 * u + Real.logb 2 (3 / 2)) ^ ((1 : ℝ) / 3) / 8 < m + 1 := by
  rw [← logb_edge]
  exact m_bounds h1 h2

/-! ## 5. Uniform phases and the white-noise covariance -/

open MeasureTheory ProbabilityTheory

/-- The uniform probability measure on `[0, 2π)`. -/
noncomputable def phaseMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Set.Ico 0 (2 * π))

instance : IsProbabilityMeasure phaseMeasure := by
  constructor
  rw [phaseMeasure, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ico, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

/-- Expectation under the uniform phase: `E[f(θ)] = (2π)^{-1} ∫_0^{2π} f`. -/
lemma integral_phaseMeasure (f : ℝ → ℝ) :
    ∫ θ, f θ ∂phaseMeasure = (2 * π)⁻¹ * ∫ θ in (0)..(2 * π), f θ := by
  rw [phaseMeasure, integral_smul_measure, intervalIntegral.integral_of_le (by positivity),
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- `∫_0^{2π} cos(θ + a) dθ = 0`. -/
lemma integral_cos_add (a : ℝ) : ∫ θ in (0)..(2 * π), cos (θ + a) = 0 := by
  rw [intervalIntegral.integral_comp_add_right (fun x => cos x), integral_cos, zero_add,
    add_comm (2 * π) a, Real.sin_add_two_pi, sub_self]

/-- `∫_0^{2π} cos(2θ + c) dθ = 0`. -/
lemma integral_cos_two_mul_add (c : ℝ) : ∫ θ in (0)..(2 * π), cos (2 * θ + c) = 0 := by
  rw [intervalIntegral.integral_comp_mul_add (fun x => cos x) (by norm_num : (2 : ℝ) ≠ 0),
    integral_cos, mul_zero, zero_add, add_comm,
    show 2 * (2 * π) = ((2 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi, sub_self, smul_zero]

/-- `∫_0^{2π} cos(θ + a) cos(θ + b) dθ = π cos(a - b)`. -/
lemma integral_cos_mul_cos (a b : ℝ) :
    ∫ θ in (0)..(2 * π), cos (θ + a) * cos (θ + b) = π * cos (a - b) := by
  have h : ∀ θ, cos (θ + a) * cos (θ + b) = cos (a - b) / 2 + cos (2 * θ + (a + b)) / 2 := by
    intro θ
    rw [show a - b = (θ + a) - (θ + b) by ring, show 2 * θ + (a + b) = (θ + a) + (θ + b) by ring,
      Real.cos_sub (θ + a) (θ + b), Real.cos_add (θ + a) (θ + b)]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div, integral_cos_two_mul_add,
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, zero_div, add_zero]
  ring

/-- `E[cos(θ + a)] = 0` for a uniform phase `θ`. -/
theorem expect_cos (a : ℝ) : ∫ θ, cos (θ + a) ∂phaseMeasure = 0 := by
  rw [integral_phaseMeasure, integral_cos_add, mul_zero]

/-- `E[cos(θ + a) cos(θ + b)] = cos(a - b)/2` for a uniform phase `θ`. -/
theorem expect_cos_mul_cos (a b : ℝ) :
    ∫ θ, cos (θ + a) * cos (θ + b) ∂phaseMeasure = cos (a - b) / 2 := by
  rw [integral_phaseMeasure, integral_cos_mul_cos]
  field_simp

/-- **Covariance with independent uniform phases.** For a finite family of amplitudes `α_i` and
frequencies `ω_i`, and phases `θ_i` independent and uniform on `[0, 2π)`,
`E[(Σ_i α_i cos(ω_i y + θ_i)) (Σ_j α_j cos(ω_j (y+z) + θ_j))] = Σ_i α_i² cos(ω_i z)/2`. -/
theorem covariance_uniform_phases {ι : Type*} [Fintype ι] [DecidableEq ι] (α ω : ι → ℝ)
    (y z : ℝ) :
    ∫ θ, (∑ i, α i * cos (ω i * y + θ i)) * (∑ j, α j * cos (ω j * (y + z) + θ j))
        ∂(Measure.pi fun _ : ι => phaseMeasure)
      = ∑ i, α i ^ 2 * cos (ω i * z) / 2 := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι => phaseMeasure
  have hmeas : ∀ i (c : ℝ) (a : ℝ),
      AEStronglyMeasurable (fun θ : ι → ℝ => c * cos (a + θ i)) μ := fun i c a => by
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have hint : ∀ i j, Integrable (fun θ : ι → ℝ =>
      α i * cos (ω i * y + θ i) * (α j * cos (ω j * (y + z) + θ j))) μ := by
    intro i j
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (|α i| * |α j|)
      (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 := Real.abs_cos_le_one (ω i * y + θ i)
    have h2 := Real.abs_cos_le_one (ω j * (y + z) + θ j)
    have := abs_nonneg (α i)
    have := abs_nonneg (α j)
    calc |α i| * |cos (ω i * y + θ i)| * (|α j| * |cos (ω j * (y + z) + θ j)|)
        ≤ |α i| * 1 * (|α j| * 1) := by gcongr
      _ = |α i| * |α j| := by ring
  have hterm : ∀ i j, ∫ θ, α i * cos (ω i * y + θ i) * (α j * cos (ω j * (y + z) + θ j)) ∂μ
      = if i = j then α i ^ 2 * cos (ω i * z) / 2 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have := integral_comp_eval (μ := fun _ : ι => phaseMeasure) (i := i)
        (f := fun t => α i * cos (ω i * y + t) * (α i * cos (ω i * (y + z) + t)))
        (Continuous.aestronglyMeasurable (by fun_prop))
      rw [this]
      have e : ∀ t, α i * cos (ω i * y + t) * (α i * cos (ω i * (y + z) + t))
          = α i ^ 2 * (cos (t + ω i * y) * cos (t + ω i * (y + z))) := fun t => by
        rw [add_comm (ω i * y), add_comm (ω i * (y + z))]; ring
      simp_rw [e]
      rw [integral_const_mul, expect_cos_mul_cos,
        show ω i * y - ω i * (y + z) = -(ω i * z) by ring, Real.cos_neg]
      ring
    · have hind : IndepFun (fun θ : ι → ℝ => θ i) (fun θ : ι → ℝ => θ j) μ :=
        (iIndepFun_pi (μ := fun _ : ι => phaseMeasure) (X := fun _ => id)
          (fun _ => aemeasurable_id)).indepFun hij
      have hind' : IndepFun (fun θ : ι → ℝ => α i * cos (ω i * y + θ i))
          (fun θ : ι → ℝ => α j * cos (ω j * (y + z) + θ j)) μ :=
        hind.comp (φ := fun t => α i * cos (ω i * y + t))
          (ψ := fun t => α j * cos (ω j * (y + z) + t)) (by fun_prop) (by fun_prop)
      rw [hind'.integral_fun_mul_eq_mul_integral (Continuous.aestronglyMeasurable (by fun_prop))
        (Continuous.aestronglyMeasurable (by fun_prop))]
      have h0 : ∫ θ, α i * cos (ω i * y + θ i) ∂μ = 0 := by
        rw [integral_comp_eval (μ := fun _ : ι => phaseMeasure) (i := i)
          (f := fun t => α i * cos (ω i * y + t)) (Continuous.aestronglyMeasurable (by fun_prop))]
        simp_rw [add_comm (ω i * y)]
        rw [integral_const_mul, expect_cos, mul_zero]
      rw [h0, zero_mul]
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hint _ j), hterm, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Amplitude `α_p = √(2Ω log p / (π p))`. -/
noncomputable def amp (Ω : ℝ) (p : ℕ) : ℝ := Real.sqrt (2 * Ω * Real.log p / (π * p))

/-- **White-noise covariance from uniform phases** (two-point function display in §4.2):
with independent uniform phases `θ_p` in place of `ω_p y`,
`⟨V₀(y) V₀(y+z)⟩_θ = (Ω/π) Σ_{p∈S} (log p / p) cos(ω_p z)`. -/
theorem prime_noise_covariance {Ω : ℝ} (hΩ : 0 ≤ Ω) (Q : ℝ) (S : Finset ℕ) (y z : ℝ) :
    ∫ θ, (∑ p : S, amp Ω p * cos (omega Ω Q p * y + θ p)) *
        (∑ p : S, amp Ω p * cos (omega Ω Q p * (y + z) + θ p))
        ∂(Measure.pi fun _ : S => phaseMeasure)
      = Ω / π * ∑ p ∈ S, Real.log p / p * cos (omega Ω Q p * z) := by
  rw [covariance_uniform_phases (fun p : S => amp Ω p) (fun p : S => omega Ω Q p) y z]
  rw [Finset.mul_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [amp, Real.sq_sqrt (by have := Real.log_natCast_nonneg (p : ℕ); positivity)]
  ring

/-! ## 6. Prime number theorem with error term (literature input) -/

/-- **Literature input (not proved here).** The prime number theorem with the classical error
term: `|θ(x) - x| ≤ K x e^{-c √(log x)}` for `x ≥ 2`, where `θ(x) = Σ_{p ≤ x} log p` is
Chebyshev's function (`Chebyshev.theta`). -/
def PNTErrorTerm (K c : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))

/-- `√(log Q) = 8 √(log 2) m` for `Q = 2^{(8m)^2}`. -/
theorem sqrt_log_Q (m : ℕ) :
    Real.sqrt (Real.log ((2 : ℝ) ^ ((8 * m) ^ 2))) = 8 * Real.sqrt (Real.log 2) * m := by
  rw [Real.log_pow, Real.sqrt_mul (by positivity), Nat.cast_pow, Real.sqrt_sq (by positivity)]
  push_cast
  ring

/-- The relative PNT error at `Q = 2^{(8m)^2}`:
`e^{-c√(log Q)} = e^{-8c√(log 2) m} = 2^{-m} e^{-δ m}` with `δ = 8c√(log 2) - log 2`. -/
theorem exp_error_at_Q (c : ℝ) (m : ℕ) :
    Real.exp (-c * Real.sqrt (Real.log ((2 : ℝ) ^ ((8 * m) ^ 2))))
      = Real.exp (-(8 * c * Real.sqrt (Real.log 2)) * m) ∧
    Real.exp (-c * Real.sqrt (Real.log ((2 : ℝ) ^ ((8 * m) ^ 2))))
      = ((2 : ℝ) ^ m)⁻¹ * Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m) := by
  have h2 : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [sqrt_log_Q, h2, ← Real.exp_add]
  constructor <;> congr 1 <;> ring

/-- The exponent `δ = 8c√(log 2) - log 2` is positive exactly when `c > √(log 2)/8`. -/
theorem delta_pos_iff (c : ℝ) :
    0 < 8 * c * Real.sqrt (Real.log 2) - Real.log 2 ↔ Real.sqrt (Real.log 2) / 8 < c := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set s := Real.sqrt (Real.log 2) with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr hl
  have e : Real.log 2 = s * s := (Real.mul_self_sqrt hl.le).symm
  rw [e, show 8 * c * s - s * s = s * (8 * c - s) by ring, mul_pos_iff_of_pos_left hs]
  constructor <;> intro h <;> linarith

/-- The constant in the PNT error term is necessarily nonnegative. -/
lemma PNTErrorTerm.K_nonneg {K c : ℝ} (h : PNTErrorTerm K c) : 0 ≤ K := by
  have h2 := le_trans (abs_nonneg _) (h 2 le_rfl)
  have hp : 0 < 2 * Real.exp (-c * Real.sqrt (Real.log 2)) := by positivity
  by_contra hK
  have hK := lt_of_not_ge hK
  have : K * 2 * Real.exp (-c * Real.sqrt (Real.log 2)) < 0 := by
    rw [mul_assoc]; exact mul_neg_of_neg_of_pos hK hp
  linarith

/-- The PNT error bound propagated beyond `Q`: for `2 ≤ Q ≤ x`,
`|θ(x) - x| ≤ K x e^{-c√(log Q)}`. -/
theorem pnt_error_beyond {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c) {Q x : ℝ}
    (hQ : 2 ≤ Q) (hx : Q ≤ x) :
    |Chebyshev.theta x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log Q)) := by
  refine le_trans (hPNT x (le_trans hQ hx)) ?_
  have hK := hPNT.K_nonneg
  have hsq : Real.sqrt (Real.log Q) ≤ Real.sqrt (Real.log x) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hx)
  have hexp : Real.exp (-c * Real.sqrt (Real.log x)) ≤ Real.exp (-c * Real.sqrt (Real.log Q)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hK (by linarith))

/-- **Relative PNT error beyond `Q`** ("at `x ∼ Q = 2^{(8m)^2}` the relative error is
`e^{-8c√(log 2) m}`"): for all `x ≥ Q`,
`|θ(x) - x| ≤ K x · 2^{-m} e^{-δ m}`, `δ = 8c√(log 2) - log 2`. -/
theorem pnt_relative_error {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c) {m : ℕ}
    (hm : 1 ≤ m) {x : ℝ} (hx : (2 : ℝ) ^ ((8 * m) ^ 2) ≤ x) :
    |Chebyshev.theta x - x|
      ≤ K * x * (((2 : ℝ) ^ m)⁻¹
          * Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m)) := by
  have hQ2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((8 * m) ^ 2) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((8 * m) ^ 2) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ (by omega))
  rw [← (exp_error_at_Q c m).2]
  exact pnt_error_beyond hPNT hc hQ2 hx

/-- **Primes in the window `(Q, eQ]`**: `θ(eQ) - θ(Q) = (e - 1) Q + O(Q 2^{-m} e^{-δ m})`. -/
theorem pnt_window {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c) {m : ℕ} (hm : 1 ≤ m) :
    |Chebyshev.theta (exp 1 * 2 ^ ((8 * m) ^ 2)) - Chebyshev.theta (2 ^ ((8 * m) ^ 2))
        - (exp 1 - 1) * 2 ^ ((8 * m) ^ 2)|
      ≤ (exp 1 + 1) * K * 2 ^ ((8 * m) ^ 2) *
        (((2 : ℝ) ^ m)⁻¹ * Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m)) := by
  set Q : ℝ := (2 : ℝ) ^ ((8 * m) ^ 2)
  set η := ((2 : ℝ) ^ m)⁻¹ * Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m)
  have hQ : 0 < Q := by positivity
  have h1 := pnt_relative_error hPNT hc hm (x := exp 1 * Q)
    (le_mul_of_one_le_left hQ.le (Real.one_le_exp zero_le_one))
  have h2 := pnt_relative_error hPNT hc hm (x := Q) le_rfl
  calc |Chebyshev.theta (exp 1 * Q) - Chebyshev.theta Q - (exp 1 - 1) * Q|
      = |(Chebyshev.theta (exp 1 * Q) - exp 1 * Q) - (Chebyshev.theta Q - Q)| := by ring_nf
    _ ≤ |Chebyshev.theta (exp 1 * Q) - exp 1 * Q| + |Chebyshev.theta Q - Q| := abs_sub _ _
    _ ≤ K * (exp 1 * Q) * η + K * Q * η := add_le_add h1 h2
    _ = (exp 1 + 1) * K * Q * η := by ring

/-! ### Summation by parts against the PNT -/

/-- Substitution `t = Q e^s`: `∫_Q^{eQ} h(log t - log Q) dt/t = ∫_0^1 h`. -/
lemma integral_log_subst {h : ℝ → ℝ} (hh : Continuous h) {Q : ℝ} (hQ : 0 < Q) :
    ∫ t in Q..(exp 1 * Q), h (Real.log t - Real.log Q) / t = ∫ s in (0 : ℝ)..1, h s := by
  have hsub : (fun s => Q * exp s) '' Set.uIcc 0 1 ⊆ ({0}ᶜ : Set ℝ) := by
    rintro _ ⟨s, _, rfl⟩
    exact Set.mem_compl_singleton_iff.mpr (mul_pos hQ (exp_pos s)).ne'
  have hcont : ContinuousOn (fun t => h (Real.log t - Real.log Q) / t)
      ((fun s => Q * exp s) '' Set.uIcc 0 1) :=
    ContinuousOn.div (hh.comp_continuousOn
      ((Real.continuousOn_log.mono hsub).sub continuousOn_const)) continuousOn_id
      (fun t ht => Set.mem_compl_singleton_iff.mp (hsub ht))
  have H := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (f := fun s => Q * exp s) (f' := fun s => Q * exp s)
    (g := fun t => h (Real.log t - Real.log Q) / t)
    (fun x _ => (Real.hasDerivAt_exp x).const_mul Q) (by fun_prop) hcont
  simp only [Real.exp_zero, mul_one] at H
  rw [mul_comm (exp 1) Q, ← H]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [Function.comp]
  rw [Real.log_mul hQ.ne' (exp_pos s).ne', Real.log_exp, add_sub_cancel_left,
    div_mul_cancel₀ _ (mul_pos hQ (exp_pos s)).ne']

/-- **Summation by parts against the PNT** (the approximate equality "`≃`" in the two-point
function display of §4.2): with weight `log p / p`, the points `log(p/Q)`, `Q < p ≤ eQ`,
fill `[0,1]` uniformly, with error controlled by the PNT error term:
`|Σ_{Q<p≤eQ} (log p/p) F(log(p/Q)) - ∫_0^1 F|
  ≤ K e^{-c√(log Q)} (3 sup_{[0,1]}|F| + ∫_0^1 |F'|)`.
Here `F` is differentiable with continuous derivative `F'`, and `M ≥ sup_{[0,1]}|F|`. -/
theorem prime_sum_vs_integral {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c) {Q : ℝ}
    (hQ : 2 ≤ Q) {F F' : ℝ → ℝ} (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : Continuous F')
    {M : ℝ} (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |F s| ≤ M) :
    |∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc ⌊Q⌋₊ ⌊exp 1 * Q⌋₊),
        Real.log p / p * F (Real.log (p / Q)) - ∫ s in (0 : ℝ)..1, F s|
      ≤ K * Real.exp (-c * Real.sqrt (Real.log Q)) * (3 * M + ∫ s in (0 : ℝ)..1, |F' s|) := by
  set η := Real.exp (-c * Real.sqrt (Real.log Q)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hQ0 : 0 < Q := by linarith
  have hab : Q ≤ exp 1 * Q := le_mul_of_one_le_left hQ0.le (Real.one_le_exp zero_le_one)
  have hK := hPNT.K_nonneg
  have hKη : 0 ≤ K * η := mul_nonneg hK hη0.le
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  -- the weight `g(t) = F(log t - log Q)/t` and its derivative `G`
  set g : ℝ → ℝ := fun t => F (Real.log t - Real.log Q) / t with hg
  set G : ℝ → ℝ := fun t =>
    (F' (Real.log t - Real.log Q) - F (Real.log t - Real.log Q)) / t ^ 2 with hG
  have hgd : ∀ t, 0 < t → HasDerivAt g (G t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => Real.log t - Real.log Q) t⁻¹ t :=
      (Real.hasDerivAt_log ht.ne').sub_const _
    have h2 : HasDerivAt (fun t => F (Real.log t - Real.log Q) / t)
        ((F' (Real.log t - Real.log Q) * t⁻¹ * t - F (Real.log t - Real.log Q) * 1) / t ^ 2) t :=
      ((hF (Real.log t - Real.log Q)).comp t h1).div (hasDerivAt_id t) ht.ne'
    convert h2 using 1
    simp only [hG]
    field_simp
  have hpos_of : ∀ t ∈ Set.uIcc Q (exp 1 * Q), 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact lt_of_lt_of_le hQ0 ht.1
  have hlogc : ContinuousOn (fun t => Real.log t - Real.log Q) (Set.uIcc Q (exp 1 * Q)) :=
    (Real.continuousOn_log.mono fun t ht =>
      Set.mem_compl_singleton_iff.mpr (hpos_of t ht).ne').sub continuousOn_const
  have hGc : ContinuousOn G (Set.uIcc Q (exp 1 * Q)) := by
    apply ContinuousOn.div ((hF'.comp_continuousOn hlogc).sub (hFc.comp_continuousOn hlogc))
      (continuousOn_id.pow 2)
    intro t ht
    exact pow_ne_zero 2 (hpos_of t ht).ne'
  -- Abel summation with `c_k = log k · 1_{k prime}`
  set cc : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0 with hcc
  have hderiv_int : MeasureTheory.IntegrableOn (deriv g) (Set.Icc Q (exp 1 * Q)) := by
    have hEq : Set.EqOn (deriv g) G (Set.Icc Q (exp 1 * Q)) := fun t ht =>
      (hgd t (lt_of_lt_of_le hQ0 ht.1)).deriv
    rw [← Set.uIcc_of_le hab] at hEq ⊢
    exact (hGc.congr hEq).integrableOn_compact isCompact_uIcc
  have habel := sum_mul_eq_sub_sub_integral_mul cc (f := g) (by linarith) hab
    (fun t ht => (hgd t (lt_of_lt_of_le hQ0 ht.1)).differentiableAt) hderiv_int
  have hθ : ∀ t, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cc k = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  simp only [hθ] at habel
  have hS : ∑ k ∈ Finset.Ioc ⌊Q⌋₊ ⌊exp 1 * Q⌋₊, g k * cc k
      = ∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc ⌊Q⌋₊ ⌊exp 1 * Q⌋₊),
          Real.log p / p * F (Real.log (p / Q)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hcc, hg]
    split_ifs with hk
    · have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne_zero
      rw [Real.log_div hk0 hQ0.ne']
      ring
    · rw [mul_zero]
  rw [hS, ← intervalIntegral.integral_of_le hab] at habel
  have hcongr : ∫ t in Q..(exp 1 * Q), deriv g t * Chebyshev.theta t
      = ∫ t in Q..(exp 1 * Q), G t * Chebyshev.theta t := by
    apply intervalIntegral.integral_congr
    intro t ht
    simp only
    rw [(hgd t (hpos_of t ht)).deriv]
  rw [hcongr] at habel
  -- the main term: the same formula with `θ(t)` replaced by `t` gives `∫_0^1 F`
  have hga : g Q * Q = F 0 := by
    simp only [hg]
    rw [sub_self]
    field_simp
  have hgb : g (exp 1 * Q) * (exp 1 * Q) = F 1 := by
    simp only [hg]
    rw [Real.log_mul (exp_pos 1).ne' hQ0.ne', Real.log_exp, add_sub_cancel_right]
    field_simp
  have hmain : ∫ s in (0 : ℝ)..1, F s
      = g (exp 1 * Q) * (exp 1 * Q) - g Q * Q - ∫ t in Q..(exp 1 * Q), G t * t := by
    have h1 : ∫ t in Q..(exp 1 * Q), G t * t
        = ∫ t in Q..(exp 1 * Q), (fun s => F' s - F s) (Real.log t - Real.log Q) / t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have := (hpos_of t ht).ne'
      simp only [hG]
      field_simp
    rw [h1, integral_log_subst (h := fun s => F' s - F s) (hF'.sub hFc) hQ0,
      intervalIntegral.integral_sub (hF'.intervalIntegrable _ _) (hFc.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
        (hF'.intervalIntegrable _ _), hga, hgb]
    ring
  -- splitting the integral
  have hθint : IntervalIntegrable (fun t => G t * Chebyshev.theta t) MeasureTheory.volume Q
      (exp 1 * Q) :=
    ((Chebyshev.theta_mono.monotoneOn _).intervalIntegrable).continuousOn_mul hGc
  have htint : IntervalIntegrable (fun t => G t * t) MeasureTheory.volume Q (exp 1 * Q) :=
    (continuous_id.intervalIntegrable _ _).continuousOn_mul hGc
  have hsplit : (∫ t in Q..(exp 1 * Q), G t * Chebyshev.theta t) - ∫ t in Q..(exp 1 * Q), G t * t
      = ∫ t in Q..(exp 1 * Q), G t * (Chebyshev.theta t - t) := by
    rw [← intervalIntegral.integral_sub hθint htint]
    congr 1
    funext t
    ring
  -- bound on the error integral
  set B : ℝ → ℝ := fun t => K * η * ((fun s => |F' s| + |F s|) (Real.log t - Real.log Q) / t)
    with hB
  have hBint : IntervalIntegrable B MeasureTheory.volume Q (exp 1 * Q) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div (((hF'.abs).add hFc.abs).comp_continuousOn hlogc) continuousOn_id
    intro t ht
    exact (hpos_of t ht).ne'
  have hBval : ∫ t in Q..(exp 1 * Q), B t = K * η * ∫ s in (0 : ℝ)..1, (|F' s| + |F s|) := by
    simp only [hB]
    rw [intervalIntegral.integral_const_mul,
      integral_log_subst (h := fun s => |F' s| + |F s|) ((hF'.abs).add hFc.abs) hQ0]
  have hFM : ∫ s in (0 : ℝ)..1, |F s| ≤ M := by
    calc ∫ s in (0 : ℝ)..1, |F s| ≤ ∫ _ in (0 : ℝ)..1, M :=
          intervalIntegral.integral_mono_on zero_le_one (hFc.abs.intervalIntegrable _ _)
            intervalIntegrable_const (fun s hs => hM s hs)
      _ = M := by simp
  have herr : |∫ t in Q..(exp 1 * Q), G t * (Chebyshev.theta t - t)|
      ≤ K * η * ((∫ s in (0 : ℝ)..1, |F' s|) + M) := by
    rw [← Real.norm_eq_abs]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le hab
      (MeasureTheory.ae_of_all _ fun t ht => ?_) hBint) ?_
    · have ht0 : 0 < t := lt_of_lt_of_le hQ0 ht.1.le
      have hE := pnt_error_beyond hPNT hc hQ ht.1.le
      rw [Real.norm_eq_abs, abs_mul]
      simp only [hG, hB]
      rw [abs_div, abs_of_pos (pow_pos ht0 2)]
      calc |F' (Real.log t - Real.log Q) - F (Real.log t - Real.log Q)| / t ^ 2
            * |Chebyshev.theta t - t|
          ≤ (|F' (Real.log t - Real.log Q)| + |F (Real.log t - Real.log Q)|) / t ^ 2
            * (K * t * η) := by
            gcongr
            exact abs_sub _ _
        _ = K * η * ((|F' (Real.log t - Real.log Q)| + |F (Real.log t - Real.log Q)|) / t) := by
            field_simp
    · rw [hBval, intervalIntegral.integral_add (hF'.abs.intervalIntegrable _ _)
        (hFc.abs.intervalIntegrable _ _)]
      gcongr
  -- endpoint terms
  have hEa : |g Q * (Chebyshev.theta Q - Q)| ≤ K * η * M := by
    have h1 : |g Q| ≤ M / Q := by
      simp only [hg]
      rw [sub_self, abs_div, abs_of_pos hQ0]
      exact div_le_div_of_nonneg_right (hM 0 ⟨le_rfl, zero_le_one⟩) hQ0.le
    have h2 := pnt_error_beyond hPNT hc hQ le_rfl
    rw [abs_mul]
    calc |g Q| * |Chebyshev.theta Q - Q| ≤ M / Q * (K * Q * η) :=
          mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
      _ = K * η * M := by field_simp
  have hEb : |g (exp 1 * Q) * (Chebyshev.theta (exp 1 * Q) - exp 1 * Q)| ≤ K * η * M := by
    have hb0 : 0 < exp 1 * Q := by positivity
    have h1 : |g (exp 1 * Q)| ≤ M / (exp 1 * Q) := by
      simp only [hg]
      rw [Real.log_mul (exp_pos 1).ne' hQ0.ne', Real.log_exp, add_sub_cancel_right, abs_div,
        abs_of_pos hb0]
      exact div_le_div_of_nonneg_right (hM 1 ⟨zero_le_one, le_rfl⟩) hb0.le
    have h2 := pnt_error_beyond hPNT hc hQ hab
    rw [abs_mul]
    calc |g (exp 1 * Q)| * |Chebyshev.theta (exp 1 * Q) - exp 1 * Q|
        ≤ M / (exp 1 * Q) * (K * (exp 1 * Q) * η) :=
          mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
      _ = K * η * M := by field_simp
  -- assemble
  rw [habel, hmain]
  have e : g (exp 1 * Q) * Chebyshev.theta (exp 1 * Q) - g Q * Chebyshev.theta Q
        - (∫ t in Q..(exp 1 * Q), G t * Chebyshev.theta t)
        - (g (exp 1 * Q) * (exp 1 * Q) - g Q * Q - ∫ t in Q..(exp 1 * Q), G t * t)
      = g (exp 1 * Q) * (Chebyshev.theta (exp 1 * Q) - exp 1 * Q)
        - g Q * (Chebyshev.theta Q - Q)
        - ((∫ t in Q..(exp 1 * Q), G t * Chebyshev.theta t) - ∫ t in Q..(exp 1 * Q), G t * t) := by
    ring
  rw [e, hsplit]
  calc |g (exp 1 * Q) * (Chebyshev.theta (exp 1 * Q) - exp 1 * Q) - g Q * (Chebyshev.theta Q - Q)
        - ∫ t in Q..(exp 1 * Q), G t * (Chebyshev.theta t - t)|
      ≤ |g (exp 1 * Q) * (Chebyshev.theta (exp 1 * Q) - exp 1 * Q)|
        + |g Q * (Chebyshev.theta Q - Q)|
        + |∫ t in Q..(exp 1 * Q), G t * (Chebyshev.theta t - t)| :=
        le_trans (abs_sub _ _) (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ K * η * M + K * η * M + K * η * ((∫ s in (0 : ℝ)..1, |F' s|) + M) := by
        gcongr
    _ = K * η * (3 * M + ∫ s in (0 : ℝ)..1, |F' s|) := by ring

/-- **The white-noise two-point function** (the display
"`⟨V₀(y)V₀(y+z)⟩_θ = (Ω/π) Σ (log p/p) cos(ω_p z) ≃ sin(Ωz)/(πz)`"): with `Ω = 2^m`,
`Q = 2^{(8m)^2}` and the primes `Q < p ≤ eQ`, the uniform-phase covariance differs from the
band-limited white-noise kernel `sin(Ωz)/(πz)` by at most `(K/π) e^{-δ m} (3 + Ω|z|)`, where
`δ = 8c√(log 2) - log 2` (positive iff `c > √(log 2)/8`, see `delta_pos_iff`). -/
theorem covariance_vs_sinc {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c) {m : ℕ}
    (hm : 1 ≤ m) {z : ℝ} (hz : z ≠ 0) :
    |(2 : ℝ) ^ m / π * ∑ p ∈ Finset.filter Nat.Prime
          (Finset.Ioc (2 ^ ((8 * m) ^ 2)) ⌊exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊),
        Real.log p / p * cos (omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p * z)
      - Real.sin (2 ^ m * z) / (π * z)|
      ≤ K / π * Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m)
          * (3 + 2 ^ m * |z|) := by
  set Ω : ℝ := (2 : ℝ) ^ m with hΩ
  set Q : ℝ := (2 : ℝ) ^ ((8 * m) ^ 2) with hQ
  set δ := 8 * c * Real.sqrt (Real.log 2) - Real.log 2
  have hΩ0 : 0 < Ω := by positivity
  have hQ2 : (2 : ℝ) ≤ Q := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((8 * m) ^ 2) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ (by omega))
  have hfloor : ⌊Q⌋₊ = 2 ^ ((8 * m) ^ 2) := by
    rw [hQ, show (2 : ℝ) ^ ((8 * m) ^ 2) = ((2 ^ ((8 * m) ^ 2) : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast]
  have hK := hPNT.K_nonneg
  set F : ℝ → ℝ := fun s => cos (Ω * z * s) with hFdef
  set F' : ℝ → ℝ := fun s => -sin (Ω * z * s) * (Ω * z) with hF'def
  have hF : ∀ s, HasDerivAt F (F' s) s := fun s => by
    have := ((hasDerivAt_id s).const_mul (Ω * z)).cos
    simpa [hFdef, hF'def] using this
  have hF' : Continuous F' := by rw [hF'def]; fun_prop
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |F s| ≤ 1 := fun s _ => abs_cos_le_one _
  have key := prime_sum_vs_integral hPNT hc hQ2 hF hF' hM
  rw [hfloor, (exp_error_at_Q c m).2] at key
  have hsum : ∑ p ∈ Finset.filter Nat.Prime
        (Finset.Ioc (2 ^ ((8 * m) ^ 2)) ⌊exp 1 * Q⌋₊),
        Real.log p / p * cos (omega Ω Q p * z)
      = ∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc (2 ^ ((8 * m) ^ 2)) ⌊exp 1 * Q⌋₊),
        Real.log p / p * F (Real.log (p / Q)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hFdef, omega]
    ring_nf
  have hΩz : Ω * z ≠ 0 := mul_ne_zero hΩ0.ne' hz
  have hint : ∫ s in (0 : ℝ)..1, F s = Real.sin (Ω * z) / (Ω * z) := by
    simp only [hFdef]
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hΩz, integral_cos, mul_zero,
      mul_one, Real.sin_zero, sub_zero, smul_eq_mul]
    field_simp
  have hF'int : ∫ s in (0 : ℝ)..1, |F' s| ≤ Ω * |z| := by
    calc ∫ s in (0 : ℝ)..1, |F' s| ≤ ∫ _ in (0 : ℝ)..1, Ω * |z| := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hF'.abs.intervalIntegrable _ _) intervalIntegrable_const (fun s _ => ?_)
          simp only [hF'def]
          rw [abs_mul, abs_neg, abs_mul, abs_of_pos hΩ0]
          calc |Real.sin (Ω * z * s)| * (Ω * |z|) ≤ 1 * (Ω * |z|) := by
                gcongr
                exact abs_sin_le_one _
            _ = Ω * |z| := one_mul _
      _ = Ω * |z| := by simp
  have e : Ω / π * ∑ p ∈ Finset.filter Nat.Prime
        (Finset.Ioc (2 ^ ((8 * m) ^ 2)) ⌊exp 1 * Q⌋₊), Real.log p / p * cos (omega Ω Q p * z)
      - Real.sin (Ω * z) / (π * z)
      = Ω / π * (∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc (2 ^ ((8 * m) ^ 2)) ⌊exp 1 * Q⌋₊),
        Real.log p / p * F (Real.log (p / Q)) - ∫ s in (0 : ℝ)..1, F s) := by
    rw [hsum, hint]
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc Ω / π * |∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc (2 ^ ((8 * m) ^ 2)) ⌊exp 1 * Q⌋₊),
        Real.log p / p * F (Real.log (p / Q)) - ∫ s in (0 : ℝ)..1, F s|
      ≤ Ω / π * (K * ((2 ^ m)⁻¹ * Real.exp (-δ * m)) * (3 * 1 + ∫ s in (0 : ℝ)..1, |F' s|)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ ≤ Ω / π * (K * ((2 ^ m)⁻¹ * Real.exp (-δ * m)) * (3 * 1 + Ω * |z|)) := by
        gcongr
    _ = K / π * Real.exp (-δ * m) * (3 + Ω * |z|) := by
        rw [hΩ]
        field_simp

/-! ## 7. Markov's inequality on the `2m`-th moment -/

section Markov

open scoped Nat

/-- **Markov on an even moment**: `P(|I| > t) ≤ E[I^{2n}] / t^{2n}`. -/
theorem markov_even_moment {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (I : X → ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) (hint : Integrable (fun x => I x ^ (2 * n)) μ) :
    μ.real {x | t < |I x|} ≤ (∫ x, I x ^ (2 * n) ∂μ) / t ^ (2 * n) := by
  have hsub : {x | t < |I x|} ⊆ {x | t ^ (2 * n) ≤ I x ^ (2 * n)} := by
    intro x hx
    change t < |I x| at hx
    show t ^ (2 * n) ≤ I x ^ (2 * n)
    rw [← (even_two_mul n).pow_abs (I x)]
    exact pow_le_pow_left₀ ht.le hx.le _
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => (even_two_mul n).pow_nonneg (I x)) hint (t ^ (2 * n))
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)) hmk

/-- `(2m-1)!! ≤ (2m)^m`. -/
theorem doubleFactorial_le (m : ℕ) : (2 * m - 1)‼ ≤ (2 * m) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one]
    calc (2 * n + 1) * (2 * n - 1)‼ ≤ (2 * n + 2) * (2 * n) ^ n := Nat.mul_le_mul (by omega) ih
      _ ≤ (2 * n + 2) * (2 * n + 2) ^ n :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) n)
      _ = (2 * (n + 1)) ^ (n + 1) := by ring

/-- `(2m-1)!!/(C² m)^m ≤ (2/C²)^m`. -/
theorem doubleFactorial_div_le {C : ℝ} (hC : C ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m - 1)‼ : ℝ) / (C ^ 2 * m) ^ m ≤ (2 / C ^ 2) ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < (C ^ 2 * m) ^ m := by positivity
  calc ((2 * m - 1)‼ : ℝ) / (C ^ 2 * m) ^ m ≤ ((2 * m : ℕ) : ℝ) ^ m / (C ^ 2 * m) ^ m := by
        gcongr
        exact_mod_cast doubleFactorial_le m
    _ = (2 / C ^ 2) ^ m := by
        rw [← div_pow]
        congr 1
        push_cast
        field_simp

/-- **Markov bound for the pruning probability** (display "`P(|𝓘| > C√m) ≤ ... ≤ (2/C²)^m`"):
if `E[𝓘^{2m}] ≤ (2m-1)!!` then `P(|𝓘| > C√m) ≤ (2/C²)^m`. -/
theorem prune_probability_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (I : X → ℝ) {C : ℝ} (hC : 0 < C) {m : ℕ} (hm : 1 ≤ m)
    (hint : Integrable (fun x => I x ^ (2 * m)) μ)
    (hmom : ∫ x, I x ^ (2 * m) ∂μ ≤ ((2 * m - 1)‼ : ℝ)) :
    μ.real {x | C * Real.sqrt m < |I x|} ≤ (2 / C ^ 2) ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : 0 < C * Real.sqrt m := mul_pos hC (Real.sqrt_pos.mpr hm')
  have hpow : (C * Real.sqrt m) ^ (2 * m) = (C ^ 2 * m) ^ m := by
    rw [pow_mul, mul_pow, Real.sq_sqrt hm'.le]
  refine le_trans (markov_even_moment I m ht hint) ?_
  rw [hpow]
  refine le_trans ?_ (doubleFactorial_div_le hC.ne' hm)
  gcongr

end Markov

/-! ## 8. Cauchy estimate and truncation of the Taylor series -/

/-- The Taylor coefficient `𝔷_k = 𝔷^{(k)}(0)/k!`. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ := (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0

/-- `𝔷(v) = Σ_k 𝔷_k v^k` on the disc of analyticity. -/
theorem taylor_hasSum {f : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {v : ℂ}
    (hv : ‖v‖ < R) : HasSum (fun k => taylorCoeff f k * v ^ k) (f v) := by
  have := Complex.hasSum_taylorSeries_on_ball hf (mem_ball_zero_iff.mpr hv)
  simp only [sub_zero, smul_eq_mul] at this
  convert this using 2 with k
  rw [taylorCoeff]
  ring

/-- **Cauchy's estimate**: if `𝔷` is analytic on `|v| < R`, `R > 2`, and `|𝔷| ≤ A` on `|v| ≤ 2`,
then `|𝔷_k| ≤ A 2^{-k}`. -/
theorem cauchy_coeff_le {f : ℂ → ℂ} {R A : ℝ} (hR : 2 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hA : ∀ v : ℂ, ‖v‖ ≤ 2 → ‖f v‖ ≤ A) (k : ℕ) :
    ‖taylorCoeff f k‖ ≤ A / 2 ^ k := by
  have hcl : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) 2) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) two_ne_zero]
    exact hf.mono (Metric.closedBall_subset_ball hR)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k two_pos hcl
    (fun z hz => hA z (mem_sphere_zero_iff_norm.mp hz).le)
  rw [taylorCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖
      ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * A / 2 ^ k) := by gcongr
    _ = A / 2 ^ k := by field_simp

/-- **Truncation** (display "`|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ A 2^{-m}`"). -/
theorem cauchy_truncation {f : ℂ → ℂ} {R A : ℝ} (hR : 2 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hA : ∀ v : ℂ, ‖v‖ ≤ 2 → ‖f v‖ ≤ A) (m : ℕ) :
    ‖f 1 - ∑ k ∈ Finset.range (m + 1), taylorCoeff f k‖ ≤ A / 2 ^ m := by
  have hs := taylor_hasSum hf (v := 1) (by simp; linarith)
  simp only [one_pow, mul_one] at hs
  have htail := (hasSum_nat_add_iff' (m + 1)).mpr hs
  have hg : HasSum (fun n : ℕ => A / 2 ^ (n + (m + 1))) (A / 2 ^ m) := by
    have := hasSum_geometric_two.mul_left (A / 2 ^ (m + 1))
    convert this using 1
    · funext n
      rw [pow_add, one_div, inv_pow]
      field_simp
    · rw [pow_succ]
      field_simp
  exact htail.norm_le_of_bounded hg (fun n => cauchy_coeff_le hR hf hA _)

/-! ## 9. Gaussian domination of the moments of a sum of independent phases -/

/-- The Gaussian moment `E[G^{2k}] = (2k)!/(2^k k!) · s^k` of `G ~ N(0, s)`. -/
noncomputable def gaussMoment (k : ℕ) (s : ℝ) : ℝ :=
  ((2 * k).factorial : ℝ) / (2 ^ k * k.factorial) * s ^ k

lemma gaussMoment_zero (s : ℝ) : gaussMoment 0 s = 1 := by simp [gaussMoment]

lemma gaussMoment_succ (k : ℕ) (s : ℝ) :
    gaussMoment (k + 1) s = (2 * k + 1) * s * gaussMoment k s := by
  unfold gaussMoment
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * k),
    Nat.factorial_succ k, pow_succ, pow_succ]
  push_cast
  field_simp
  ring

/-- `(2k)!/(2^k k!) = (2k-1)!!`, so `gaussMoment k s = (2k-1)!! s^k`. -/
lemma gaussMoment_eq (k : ℕ) (s : ℝ) :
    gaussMoment k s = (Nat.doubleFactorial (2 * k - 1) : ℝ) * s ^ k := by
  induction k with
  | zero => simp [gaussMoment]
  | succ k ih =>
    rw [gaussMoment_succ, ih, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      Nat.doubleFactorial_add_one, pow_succ]
    push_cast
    ring

lemma gaussMoment_mul_sq (k : ℕ) (a s : ℝ) :
    a ^ (2 * k) * gaussMoment k s = gaussMoment k (a ^ 2 * s) := by
  unfold gaussMoment
  rw [mul_pow, ← pow_mul]
  ring

/-- The Gaussian moments of a sum of independent Gaussians:
`Σ_k C(2m,2k) M_k(σ) M_{m-k}(τ) = M_m(σ + τ)`. -/
lemma gaussMoment_conv (m : ℕ) (σ τ : ℝ) :
    ∑ k ∈ Finset.range (m + 1),
        ((2 * m).choose (2 * k) : ℝ) * gaussMoment k σ * gaussMoment (m - k) τ
      = gaussMoment m (σ + τ) := by
  unfold gaussMoment
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.cast_choose ℝ (by omega : 2 * k ≤ 2 * m), Nat.cast_choose ℝ hk',
    show 2 * m - 2 * k = 2 * (m - k) by omega]
  have h2 : (2 : ℝ) ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [h2]
  have h3 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((2 * (m - k)).factorial : ℝ) ≠ 0 := by positivity
  have h5 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h6 : ((m - k).factorial : ℝ) ≠ 0 := by positivity
  have h7 : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Reindexing a sum whose odd terms vanish. -/
lemma sum_range_two_mul_add_one {f : ℕ → ℝ} (hf : ∀ k, f (2 * k + 1) = 0) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), f j = ∑ k ∈ Finset.range (m + 1), f (2 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, hf m, Finset.sum_range_succ (fun k => f (2 * k)) (m + 1),
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    ring

/-- **Gaussian domination is preserved under independent sums.** If `X` and `Y` are
independent, bounded, have vanishing odd moments and even moments dominated by those of
`N(0, σ)` and `N(0, τ)`, then `X + Y` has vanishing odd moments and even moments dominated by
those of `N(0, σ + τ)`. -/
theorem gaussDom_add {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {X Y : Ω' → ℝ} (hXm : Measurable X) (hYm : Measurable Y) {A B : ℝ}
    (hXb : ∀ ω, |X ω| ≤ A) (hYb : ∀ ω, |Y ω| ≤ B) (hXY : IndepFun X Y μ) {σ τ : ℝ}
    (hXo : ∀ k, ∫ ω, X ω ^ (2 * k + 1) ∂μ = 0)
    (hXe : ∀ k, ∫ ω, X ω ^ (2 * k) ∂μ ≤ gaussMoment k σ)
    (hYo : ∀ k, ∫ ω, Y ω ^ (2 * k + 1) ∂μ = 0)
    (hYe : ∀ k, ∫ ω, Y ω ^ (2 * k) ∂μ ≤ gaussMoment k τ) :
    (∀ k, ∫ ω, (X ω + Y ω) ^ (2 * k + 1) ∂μ = 0) ∧
      (∀ k, ∫ ω, (X ω + Y ω) ^ (2 * k) ∂μ ≤ gaussMoment k (σ + τ)) := by
  have hint : ∀ j l, Integrable (fun ω => X ω ^ j * Y ω ^ l) μ := by
    intro j l
    refine Integrable.of_bound ((hXm.pow_const j).mul (hYm.pow_const l)).aestronglyMeasurable
      (A ^ j * B ^ l) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    have h1 : |X ω| ^ j ≤ A ^ j := pow_le_pow_left₀ (abs_nonneg _) (hXb ω) j
    have h2 : |Y ω| ^ l ≤ B ^ l := pow_le_pow_left₀ (abs_nonneg _) (hYb ω) l
    exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  have hprod : ∀ j l, ∫ ω, X ω ^ j * Y ω ^ l ∂μ = (∫ ω, X ω ^ j ∂μ) * ∫ ω, Y ω ^ l ∂μ := by
    intro j l
    have hind : IndepFun (fun ω => X ω ^ j) (fun ω => Y ω ^ l) μ :=
      hXY.comp (measurable_id.pow_const j) (measurable_id.pow_const l)
    exact hind.integral_fun_mul_eq_mul_integral (hXm.pow_const j).aestronglyMeasurable
      (hYm.pow_const l).aestronglyMeasurable
  have hexp : ∀ n, ∫ ω, (X ω + Y ω) ^ n ∂μ
      = ∑ j ∈ Finset.range (n + 1),
          (∫ ω, X ω ^ j ∂μ) * (∫ ω, Y ω ^ (n - j) ∂μ) * (n.choose j : ℝ) := by
    intro n
    simp_rw [add_pow]
    rw [integral_finsetSum _ (fun j _ => (hint j (n - j)).mul_const _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, hprod]
  have hXe0 : ∀ k, 0 ≤ ∫ ω, X ω ^ (2 * k) ∂μ := fun k =>
    integral_nonneg fun ω => (even_two_mul k).pow_nonneg _
  have hYe0 : ∀ k, 0 ≤ ∫ ω, Y ω ^ (2 * k) ∂μ := fun k =>
    integral_nonneg fun ω => (even_two_mul k).pow_nonneg _
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [hexp]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ 2 * k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
    · rw [show 2 * k + 1 - 2 * r = 2 * (k - r) + 1 by omega, hYo, mul_zero, zero_mul]
    · rw [hXo, zero_mul, zero_mul]
  · rw [hexp, sum_range_two_mul_add_one (fun r => by simp only [hXo, zero_mul]) k,
      ← gaussMoment_conv]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show 2 * k - 2 * r = 2 * (k - r) by omega]
    have hσ : 0 ≤ gaussMoment r σ := le_trans (hXe0 r) (hXe r)
    calc (∫ ω, X ω ^ (2 * r) ∂μ) * (∫ ω, Y ω ^ (2 * (k - r)) ∂μ) * ((2 * k).choose (2 * r) : ℝ)
        ≤ gaussMoment r σ * gaussMoment (k - r) τ * ((2 * k).choose (2 * r) : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hXe r) (hYe _) (hYe0 _) hσ) (Nat.cast_nonneg _)
      _ = ((2 * k).choose (2 * r) : ℝ) * gaussMoment r σ * gaussMoment (k - r) τ := by ring

/-- `∫_0^{2π} cos(θ + b)^n dθ = ∫_0^{2π} cos(θ)^n dθ`. -/
lemma integral_cos_add_pow (n : ℕ) (b : ℝ) :
    ∫ θ in (0)..(2 * π), cos (θ + b) ^ n = ∫ θ in (0)..(2 * π), cos θ ^ n := by
  rw [intervalIntegral.integral_comp_add_right (fun x => cos x ^ n), zero_add]
  have hper : Function.Periodic (fun x => cos x ^ n) (2 * π) := fun x => by
    simp [Real.cos_add_two_pi]
  have := hper.intervalIntegral_add_eq b 0
  rw [zero_add] at this
  rw [add_comm (2 * π) b]
  exact this

lemma integral_cos_pow_succ_succ (n : ℕ) :
    ∫ θ in (0)..(2 * π), cos θ ^ (n + 2)
      = (n + 1) / (n + 2) * ∫ θ in (0)..(2 * π), cos θ ^ n := by
  rw [integral_cos_pow]
  simp [Real.sin_two_pi]

lemma integral_cos_pow_odd (k : ℕ) : ∫ θ in (0)..(2 * π), cos θ ^ (2 * k + 1) = 0 := by
  induction k with
  | zero => simp [integral_cos]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, integral_cos_pow_succ_succ, ih, mul_zero]

lemma integral_cos_pow_even (k : ℕ) :
    0 ≤ ∫ θ in (0)..(2 * π), cos θ ^ (2 * k) ∧
      ∫ θ in (0)..(2 * π), cos θ ^ (2 * k) ≤ 2 * π * gaussMoment k (1 / 2) := by
  induction k with
  | zero =>
    simp only [mul_zero, pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one, gaussMoment_zero]
    exact ⟨by positivity, le_rfl⟩
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, integral_cos_pow_succ_succ, gaussMoment_succ]
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    constructor
    · positivity
    · calc (2 * (k : ℝ) + 1) / (2 * k + 2) * ∫ θ in (0)..(2 * π), cos θ ^ (2 * k)
          ≤ (2 * (k : ℝ) + 1) / 2 * ∫ θ in (0)..(2 * π), cos θ ^ (2 * k) := by
            gcongr
            linarith
        _ ≤ (2 * (k : ℝ) + 1) / 2 * (2 * π * gaussMoment k (1 / 2)) := by gcongr
        _ = 2 * π * ((2 * k + 1) * (1 / 2) * gaussMoment k (1 / 2)) := by ring

/-- Odd moments of `a cos(θ + b)` vanish for a uniform phase. -/
lemma expect_cos_pow_odd (a b : ℝ) (k : ℕ) :
    ∫ t, (a * cos (t + b)) ^ (2 * k + 1) ∂phaseMeasure = 0 := by
  simp_rw [mul_pow]
  rw [integral_const_mul, integral_phaseMeasure, integral_cos_add_pow, integral_cos_pow_odd]
  simp

/-- Even moments of `a cos(θ + b)` are dominated by those of `N(0, a²/2)`. -/
lemma expect_cos_pow_even (a b : ℝ) (k : ℕ) :
    ∫ t, (a * cos (t + b)) ^ (2 * k) ∂phaseMeasure ≤ gaussMoment k (a ^ 2 / 2) := by
  simp_rw [mul_pow]
  rw [integral_const_mul, integral_phaseMeasure, integral_cos_add_pow,
    show a ^ 2 / 2 = a ^ 2 * (1 / 2) by ring, ← gaussMoment_mul_sq]
  obtain ⟨-, h1⟩ := integral_cos_pow_even k
  apply mul_le_mul_of_nonneg_left _ ((even_two_mul k).pow_nonneg a)
  rw [inv_mul_le_iff₀ (by positivity)]
  exact h1

/-- Gaussian domination for `Σ_{i∈s} a_i cos(θ_i + b_i)` with independent uniform phases. -/
theorem gaussDom_phase_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ)
    (s : Finset ι) :
    (∀ k, ∫ θ, (∑ i ∈ s, a i * cos (θ i + b i)) ^ (2 * k + 1)
        ∂(Measure.pi fun _ : ι => phaseMeasure) = 0) ∧
    (∀ k, ∫ θ, (∑ i ∈ s, a i * cos (θ i + b i)) ^ (2 * k)
        ∂(Measure.pi fun _ : ι => phaseMeasure) ≤ gaussMoment k (∑ i ∈ s, a i ^ 2 / 2)) := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι => phaseMeasure
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun k => by simp, fun k => ?_⟩
    rcases k with _ | k
    · simp [gaussMoment]
    · simp [gaussMoment]
  | insert i s hi ih =>
    have hindep : iIndepFun (fun j (θ : ι → ℝ) => a j * cos (θ j + b j)) μ :=
      iIndepFun_pi (μ := fun _ : ι => phaseMeasure) (X := fun j t => a j * cos (t + b j))
        (fun j => (by fun_prop : Measurable fun t => a j * cos (t + b j)).aemeasurable)
    have hind : IndepFun (fun θ : ι → ℝ => a i * cos (θ i + b i))
        (fun θ : ι → ℝ => ∑ j ∈ s, a j * cos (θ j + b j)) μ := by
      have := (hindep.indepFun_finsetSum_of_notMem (fun j => by fun_prop) hi).symm
      convert this using 1
      funext θ
      simp [Finset.sum_apply]
    have h1o : ∀ k, ∫ θ, (a i * cos (θ i + b i)) ^ (2 * k + 1) ∂μ = 0 := fun k => by
      rw [integral_comp_eval (μ := fun _ : ι => phaseMeasure) (i := i)
        (f := fun t => (a i * cos (t + b i)) ^ (2 * k + 1))
        (Continuous.aestronglyMeasurable (by fun_prop))]
      exact expect_cos_pow_odd _ _ _
    have h1e : ∀ k, ∫ θ, (a i * cos (θ i + b i)) ^ (2 * k) ∂μ ≤ gaussMoment k (a i ^ 2 / 2) :=
      fun k => by
      rw [integral_comp_eval (μ := fun _ : ι => phaseMeasure) (i := i)
        (f := fun t => (a i * cos (t + b i)) ^ (2 * k))
        (Continuous.aestronglyMeasurable (by fun_prop))]
      exact expect_cos_pow_even _ _ _
    have hXb : ∀ θ : ι → ℝ, |a i * cos (θ i + b i)| ≤ |a i| := fun θ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hYb : ∀ θ : ι → ℝ, |∑ j ∈ s, a j * cos (θ j + b j)| ≤ ∑ j ∈ s, |a j| := fun θ => by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have := gaussDom_add (μ := μ) (by fun_prop) (by fun_prop) hXb hYb hind h1o h1e ih.1 ih.2
    simp only [Finset.sum_insert hi]
    exact this

/-- **Moment bound** (the paper's "its average over uniform phases ... is at most
`(2m-1)!!`"): `E[(Σ_i a_i cos(θ_i + b_i))^{2m}] ≤ (2m-1)!! (Σ_i a_i²/2)^m`. -/
theorem moment_bound_phase_sum {ι : Type*} [Fintype ι] (a b : ι → ℝ) (m : ℕ) :
    ∫ θ, (∑ i, a i * cos (θ i + b i)) ^ (2 * m) ∂(Measure.pi fun _ : ι => phaseMeasure)
      ≤ (Nat.doubleFactorial (2 * m - 1) : ℝ) * (∑ i, a i ^ 2 / 2) ^ m := by
  classical
  rw [← gaussMoment_eq]
  exact (gaussDom_phase_sum a b Finset.univ).2 m

/-- Variance: `E[(Σ_i a_i cos(θ_i + b_i))^2] = Σ_i a_i²/2`. -/
theorem variance_phase_sum {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∫ θ, (∑ i, a i * cos (θ i + b i)) ^ 2 ∂(Measure.pi fun _ : ι => phaseMeasure)
      = ∑ i, a i ^ 2 / 2 := by
  classical
  have h := covariance_uniform_phases a b 1 0
  have e : ∀ θ : ι → ℝ, (∑ i, a i * cos (θ i + b i)) ^ 2
      = (∑ i, a i * cos (b i * 1 + θ i)) * ∑ j, a j * cos (b j * (1 + 0) + θ j) := by
    intro θ
    rw [sq]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring_nf
  simp_rw [e, h]
  simp

/-- `(2m-1)!! V^m/(C² m)^m ≤ (2V/C²)^m`. -/
theorem doubleFactorial_mul_pow_div_le {C V : ℝ} (hC : C ≠ 0) (hV : 0 ≤ V) {m : ℕ}
    (hm : 1 ≤ m) :
    (Nat.doubleFactorial (2 * m - 1) : ℝ) * V ^ m / (C ^ 2 * m) ^ m ≤ (2 * V / C ^ 2) ^ m := by
  rw [mul_div_right_comm, show 2 * V / C ^ 2 = (2 / C ^ 2) * V by ring, mul_pow (2 / C ^ 2) V m]
  exact mul_le_mul_of_nonneg_right (doubleFactorial_div_le hC hm) (pow_nonneg hV m)

/-- **Pruning probability for a sum of independent phases**: if `Σ a_i²/2 ≤ V` (the
variance), then `P(|Σ_i a_i cos(θ_i + b_i)| > C√m) ≤ (2V/C²)^m`; for `V = 1` this is the
paper's `(2/C²)^m`. -/
theorem prune_probability_phase_sum {ι : Type*} [Fintype ι] (a b : ι → ℝ) {C : ℝ}
    (hC : 0 < C) {m : ℕ} (hm : 1 ≤ m) {V : ℝ} (hV : ∑ i, a i ^ 2 / 2 ≤ V) :
    (Measure.pi fun _ : ι => phaseMeasure).real
        {θ | C * Real.sqrt m < |∑ i, a i * cos (θ i + b i)|} ≤ (2 * V / C ^ 2) ^ m := by
  have hV0 : 0 ≤ V := le_trans (Finset.sum_nonneg fun i _ => by positivity) hV
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hint : Integrable (fun θ : ι → ℝ => (∑ i, a i * cos (θ i + b i)) ^ (2 * m))
      (Measure.pi fun _ : ι => phaseMeasure) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      ((∑ i, |a i|) ^ (2 * m)) (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have ht : 0 < C * Real.sqrt m := mul_pos hC (Real.sqrt_pos.mpr hm')
  refine le_trans (markov_even_moment _ m ht hint) ?_
  rw [show (C * Real.sqrt m) ^ (2 * m) = (C ^ 2 * m) ^ m by
    rw [pow_mul, mul_pow, Real.sq_sqrt hm'.le]]
  refine le_trans ?_ (doubleFactorial_mul_pow_div_le hC.ne' hV0 hm)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_trans (moment_bound_phase_sum a b m)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hV m) (Nat.cast_nonneg _))

/-! ### The interval integral of the noise -/

/-- The integral `𝓘 = ∫_{y₁}^{y₂} V₀` of the noise with phases `θ_p` in place of `ω_p y`. -/
noncomputable def intervalNoise (Ω Q : ℝ) (S : Finset ℕ) (y₁ y₂ : ℝ) (θ : S → ℝ) : ℝ :=
  ∫ y in y₁..y₂, ∑ p : S, amp Ω p * cos (omega Ω Q p * y + θ p)

/-- `∫_{y₁}^{y₂} e^{iωy} dy`, written as `(∫ cos(ωy)) + i (∫ sin(ωy))`. -/
noncomputable def windowTransform (y₁ y₂ ω : ℝ) : ℂ :=
  ⟨∫ y in y₁..y₂, cos (ω * y), ∫ y in y₁..y₂, sin (ω * y)⟩

/-- Polar form: `c cos θ - s sin θ = |c + is| cos(θ + arg(c + is))`. -/
lemma polar_cos (c s θ : ℝ) :
    c * cos θ - s * sin θ = ‖(⟨c, s⟩ : ℂ)‖ * cos (θ + Complex.arg ⟨c, s⟩) := by
  by_cases hz : (⟨c, s⟩ : ℂ) = 0
  · have hc : c = 0 := congrArg Complex.re hz
    have hs : s = 0 := congrArg Complex.im hz
    rw [hz, hc, hs]
    simp
  · have hn : ‖(⟨c, s⟩ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [Real.cos_add, Complex.cos_arg hz, Complex.sin_arg]
    field_simp

/-- **Exchange of the finite sum and the integral**:
`𝓘(θ) = Σ_p α_p |ŵ(ω_p)| cos(θ_p + arg ŵ(ω_p))`, `ŵ(ω) = ∫_{y₁}^{y₂} e^{iωy} dy`. -/
theorem intervalNoise_eq (Ω Q : ℝ) (S : Finset ℕ) (y₁ y₂ : ℝ) (θ : S → ℝ) :
    intervalNoise Ω Q S y₁ y₂ θ
      = ∑ p : S, (amp Ω p * ‖windowTransform y₁ y₂ (omega Ω Q p)‖) *
          cos (θ p + Complex.arg (windowTransform y₁ y₂ (omega Ω Q p))) := by
  unfold intervalNoise
  rw [intervalIntegral.integral_finsetSum
    (fun (p : S) _ =>
      (by fun_prop : Continuous fun y => amp Ω (p : ℕ) * cos (omega Ω Q (p : ℕ) * y + θ p))
        |>.intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  set ω := omega Ω Q p
  have e : ∀ y, amp Ω p * cos (ω * y + θ p)
      = amp Ω p * (cos (ω * y) * cos (θ p) - sin (ω * y) * sin (θ p)) := fun y => by
    rw [Real.cos_add]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => cos (ω * y) * cos (θ p)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y => sin (ω * y) * sin (θ p)).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  rw [mul_assoc, ← polar_cos]
  rfl

/-- **Variance of the interval integral** under uniform phases:
`E[𝓘²] = Σ_p α_p² |ŵ(ω_p)|²/2`. -/
theorem intervalNoise_variance (Ω Q : ℝ) (S : Finset ℕ) (y₁ y₂ : ℝ) :
    ∫ θ, intervalNoise Ω Q S y₁ y₂ θ ^ 2 ∂(Measure.pi fun _ : S => phaseMeasure)
      = ∑ p : S, amp Ω p ^ 2 * ‖windowTransform y₁ y₂ (omega Ω Q p)‖ ^ 2 / 2 := by
  simp_rw [intervalNoise_eq]
  rw [variance_phase_sum]
  simp_rw [mul_pow]

/-- **Moment bound for the interval integral**: `E[𝓘^{2m}] ≤ (2m-1)!! (E[𝓘²])^m`. -/
theorem intervalNoise_moment_le (Ω Q : ℝ) (S : Finset ℕ) (y₁ y₂ : ℝ) (m : ℕ) :
    ∫ θ, intervalNoise Ω Q S y₁ y₂ θ ^ (2 * m) ∂(Measure.pi fun _ : S => phaseMeasure)
      ≤ (Nat.doubleFactorial (2 * m - 1) : ℝ) *
          (∫ θ, intervalNoise Ω Q S y₁ y₂ θ ^ 2 ∂(Measure.pi fun _ : S => phaseMeasure)) ^ m := by
  rw [intervalNoise_variance]
  simp_rw [intervalNoise_eq]
  refine le_trans (moment_bound_phase_sum _ _ m) (le_of_eq ?_)
  simp_rw [mul_pow]

/-- **Pruning is rare** (display "`P(|𝓘| > C√m) ≤ ⟨𝓘^{2m}⟩/(C√m)^{2m} ≤ (2m-1)!!/(C²m)^m
≤ (2/C²)^m`", with its moment hypothesis discharged): if `E[𝓘²] ≤ V` then
`P(|𝓘| > C√m) ≤ (2V/C²)^m`. -/
theorem intervalNoise_prune (Ω Q : ℝ) (S : Finset ℕ) (y₁ y₂ : ℝ) {C : ℝ} (hC : 0 < C) {m : ℕ}
    (hm : 1 ≤ m) {V : ℝ}
    (hV : ∫ θ, intervalNoise Ω Q S y₁ y₂ θ ^ 2 ∂(Measure.pi fun _ : S => phaseMeasure) ≤ V) :
    (Measure.pi fun _ : S => phaseMeasure).real
        {θ | C * Real.sqrt m < |intervalNoise Ω Q S y₁ y₂ θ|} ≤ (2 * V / C ^ 2) ^ m := by
  rw [intervalNoise_variance] at hV
  simp_rw [intervalNoise_eq]
  refine prune_probability_phase_sum _ _ hC hm (le_trans (le_of_eq ?_) hV)
  simp_rw [mul_pow]

/-- The paper's form: if `Var 𝓘 ≤ 1` then `P(|𝓘| > C√m) ≤ (2/C²)^m`. -/
theorem intervalNoise_prune_of_var_le_one (Ω Q : ℝ) (S : Finset ℕ) (y₁ y₂ : ℝ) {C : ℝ}
    (hC : 0 < C) {m : ℕ} (hm : 1 ≤ m)
    (hV : ∫ θ, intervalNoise Ω Q S y₁ y₂ θ ^ 2 ∂(Measure.pi fun _ : S => phaseMeasure) ≤ 1) :
    (Measure.pi fun _ : S => phaseMeasure).real
        {θ | C * Real.sqrt m < |intervalNoise Ω Q S y₁ y₂ θ|} ≤ (2 / C ^ 2) ^ m := by
  simpa using intervalNoise_prune Ω Q S y₁ y₂ hC hm hV

/-! ## 10. The variance of an interval integral (up to the PNT error) -/

/-- `|∫_{y₁}^{y₂} e^{iωy} dy|² ≤ 8L²/(4 + ω²L²)` with `L = y₂ - y₁` (it is at most `L²` and at
most `4/ω²`). -/
lemma norm_windowTransform_sq_le (y₁ y₂ ω : ℝ) :
    ‖windowTransform y₁ y₂ ω‖ ^ 2 ≤ 8 * (y₂ - y₁) ^ 2 / (4 + ω ^ 2 * (y₂ - y₁) ^ 2) := by
  have hK : ‖windowTransform y₁ y₂ ω‖ ^ 2
      = (∫ y in y₁..y₂, cos (ω * y)) ^ 2 + (∫ y in y₁..y₂, sin (ω * y)) ^ 2 := by
    rw [Complex.sq_norm, windowTransform, Complex.normSq_mk]
    ring
  rw [hK]
  set L := y₂ - y₁ with hL
  have hden : 0 < 4 + ω ^ 2 * L ^ 2 := by positivity
  by_cases hω : ω = 0
  · subst hω
    have h1 : ∫ y in y₁..y₂, cos (0 * y) = L := by simp [hL]
    have h2 : ∫ y in y₁..y₂, sin (0 * y) = 0 := by simp
    rw [h1, h2, show (4 : ℝ) + 0 ^ 2 * L ^ 2 = 4 by ring]
    nlinarith [sq_nonneg L]
  · have hc : ∫ y in y₁..y₂, cos (ω * y) = (sin (ω * y₂) - sin (ω * y₁)) / ω := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hω, integral_cos, smul_eq_mul]
      field_simp
    have hs : ∫ y in y₁..y₂, sin (ω * y) = (cos (ω * y₁) - cos (ω * y₂)) / ω := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hω, integral_sin, smul_eq_mul]
      field_simp
    rw [hc, hs]
    have hD : (sin (ω * y₂) - sin (ω * y₁)) ^ 2 + (cos (ω * y₁) - cos (ω * y₂)) ^ 2
        = 2 - 2 * cos (ω * L) := by
      rw [show ω * L = ω * y₂ - ω * y₁ by rw [hL]; ring, Real.cos_sub]
      linear_combination Real.sin_sq_add_cos_sq (ω * y₁) + Real.sin_sq_add_cos_sq (ω * y₂)
    have hD4 : 2 - 2 * cos (ω * L) ≤ 4 := by
      have := Real.neg_one_le_cos (ω * L)
      linarith
    have hDL : 2 - 2 * cos (ω * L) ≤ ω ^ 2 * L ^ 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := ω * L)
      nlinarith
    have hω2 : 0 < ω ^ 2 := by positivity
    rw [div_pow, div_pow, ← add_div, hD, div_le_div_iff₀ hω2 hden]
    have h1 : ω ^ 2 * L ^ 2 * (2 - 2 * cos (ω * L)) ≤ ω ^ 2 * L ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left hD4 (by positivity)
    nlinarith

/-- The primes `Q < p ≤ eQ`, `Q = 2^{(8m)^2}`. -/
noncomputable def primeWindow (m : ℕ) : Finset ℕ :=
  Finset.filter Nat.Prime (Finset.Ioc (2 ^ ((8 * m) ^ 2)) ⌊exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊)

/-- **Variance of an interval integral** ("its integral `𝓘` over an interval of length at most
one has a variance of at most one"): for `I = [y₁, y₂]`, `Ω = 2^m`, `Q = 2^{(8m)^2}` and the
primes `Q < p ≤ eQ`, under the PNT hypothesis,
`Var 𝓘 = (Ω/π) Σ_p (log p/p) |ŵ(ω_p)|² ≤ 2|I| + (8/π) K |I|² e^{-δm}`, `δ = 8c√(log 2) - log 2`.
(The constant `2` instead of `1` comes from the majorant `|ŵ(ω)|² ≤ 8|I|²/(4 + ω²|I|²)`, which
replaces the Plancherel identity `(1/π)∫_0^∞ |ŵ|² = |I|`.) -/
theorem intervalNoise_variance_le {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c) {m : ℕ}
    (hm : 1 ≤ m) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    ∫ θ, intervalNoise (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) y₁ y₂ θ ^ 2
        ∂(Measure.pi fun _ : primeWindow m => phaseMeasure)
      ≤ 2 * (y₂ - y₁) + 8 / π * K * (y₂ - y₁) ^ 2 *
          Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m) := by
  set Ω : ℝ := (2 : ℝ) ^ m with hΩ
  set Q : ℝ := (2 : ℝ) ^ ((8 * m) ^ 2) with hQ
  set L := y₂ - y₁ with hL
  set δ := 8 * c * Real.sqrt (Real.log 2) - Real.log 2
  have hL0 : 0 ≤ L := by linarith
  have hΩ0 : 0 < Ω := by positivity
  have hQ0 : 0 < Q := by positivity
  have hQ2 : (2 : ℝ) ≤ Q := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((8 * m) ^ 2) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ (by omega))
  have hfloor : ⌊Q⌋₊ = 2 ^ ((8 * m) ^ 2) := by
    rw [hQ, show (2 : ℝ) ^ ((8 * m) ^ 2) = ((2 ^ ((8 * m) ^ 2) : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast]
  have hK := hPNT.K_nonneg
  -- the majorant `H(s) = 8L²/(4 + (Ωs)²L²)` of `|ŵ(Ωs)|²`
  set H : ℝ → ℝ := fun s => 8 * L ^ 2 / (4 + (Ω * s) ^ 2 * L ^ 2) with hHdef
  set H' : ℝ → ℝ := fun s =>
    -(8 * L ^ 2 * (2 * Ω ^ 2 * L ^ 2 * s)) / (4 + (Ω * s) ^ 2 * L ^ 2) ^ 2 with hH'def
  have hden : ∀ s, 0 < 4 + (Ω * s) ^ 2 * L ^ 2 := fun s => by positivity
  have hHd : ∀ s, HasDerivAt H (H' s) s := fun s => by
    have h1 : HasDerivAt (fun s => 4 + (Ω * s) ^ 2 * L ^ 2) (2 * Ω ^ 2 * L ^ 2 * s) s := by
      have := ((((hasDerivAt_id' s).const_mul Ω).pow 2).mul_const (L ^ 2)).const_add 4
      convert this using 1
      push_cast
      ring
    have := (hasDerivAt_const s (8 * L ^ 2)).div h1 (hden s).ne'
    convert this using 1
    simp only [hH'def]
    ring
  have hH'c : Continuous H' := by
    rw [hH'def]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun s => (pow_pos (hden s) 2).ne')
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun s => (hHd s).continuousAt
  have hHM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |H s| ≤ 2 * L ^ 2 := fun s _ => by
    have h0 : 0 ≤ H s := by simp only [hHdef]; positivity
    rw [abs_of_nonneg h0]
    simp only [hHdef]
    rw [div_le_iff₀ (hden s)]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg L) (sq_nonneg (Ω * s))) (sq_nonneg L)]
  have key := prime_sum_vs_integral hPNT hc hQ2 hHd hH'c hHM
  rw [hfloor, (exp_error_at_Q c m).2] at key
  -- total variation of `H` on `[0,1]` is `H(0) - H(1) ≤ 2L²`
  have hTV : ∫ s in (0 : ℝ)..1, |H' s| ≤ 2 * L ^ 2 := by
    have e : ∫ s in (0 : ℝ)..1, |H' s| = ∫ s in (0 : ℝ)..1, -H' s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hn : 0 ≤ 8 * L ^ 2 * (2 * Ω ^ 2 * L ^ 2 * s) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity) hs.1)
      have : H' s ≤ 0 := by
        simp only [hH'def]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (by positivity)
      simp only
      rw [abs_of_nonpos this]
    rw [e, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hHd s)
        (hH'c.intervalIntegrable _ _)]
    have h0 : H 0 = 2 * L ^ 2 := by simp only [hHdef]; ring
    have h1 : 0 ≤ H 1 := by simp only [hHdef]; positivity
    linarith
  -- `∫_0^1 H ≤ 2πL/Ω`, via the antiderivative `(4L/Ω) arctan(ΩLs/2)`
  have hint : ∫ s in (0 : ℝ)..1, H s ≤ 2 * π * L / Ω := by
    have hA : ∀ s, HasDerivAt (fun s => 4 * L / Ω * Real.arctan (Ω * L * s / 2)) (H s) s :=
      fun s => by
      have h1 : HasDerivAt (fun s => Ω * L * s / 2) (Ω * L / 2) s := by
        convert ((hasDerivAt_id' s).const_mul (Ω * L)).div_const 2 using 1
        ring
      have := ((Real.hasDerivAt_arctan (Ω * L * s / 2)).comp s h1).const_mul (4 * L / Ω)
      convert this using 1
      · rfl
      · show 8 * L ^ 2 / (4 + (Ω * s) ^ 2 * L ^ 2) = _
        field_simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hA s)
      (hHc.intervalIntegrable _ _)]
    simp only [mul_one, mul_zero, zero_div, Real.arctan_zero, sub_zero]
    calc 4 * L / Ω * Real.arctan (Ω * L / 2) ≤ 4 * L / Ω * (π / 2) :=
          mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (by positivity)
      _ = 2 * π * L / Ω := by ring
  -- assemble
  have hsum_le : ∑ p ∈ primeWindow m, Real.log p / p * H (Real.log (p / Q))
      ≤ 2 * π * L / Ω
        + K * (((2 : ℝ) ^ m)⁻¹ * Real.exp (-δ * m)) * (3 * (2 * L ^ 2) + 2 * L ^ 2) := by
    have hab := le_abs_self (∑ p ∈ primeWindow m, Real.log p / p * H (Real.log (p / Q))
      - ∫ s in (0 : ℝ)..1, H s)
    have hkey : |∑ p ∈ primeWindow m, Real.log p / p * H (Real.log (p / Q))
        - ∫ s in (0 : ℝ)..1, H s|
        ≤ K * (((2 : ℝ) ^ m)⁻¹ * Real.exp (-δ * m)) * (3 * (2 * L ^ 2) + 2 * L ^ 2) := by
      refine le_trans key ?_
      gcongr
    linarith
  rw [intervalNoise_variance]
  calc ∑ p : primeWindow m, amp Ω p ^ 2 * ‖windowTransform y₁ y₂ (omega Ω Q p)‖ ^ 2 / 2
      ≤ ∑ p : primeWindow m, amp Ω p ^ 2 * H (Real.log (p / Q)) / 2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        gcongr
        exact norm_windowTransform_sq_le y₁ y₂ (omega Ω Q p)
    _ = Ω / π * ∑ p ∈ primeWindow m, Real.log p / p * H (Real.log (p / Q)) := by
        rw [Finset.mul_sum, ← Finset.sum_coe_sort (primeWindow m)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [amp, Real.sq_sqrt (by have := Real.log_natCast_nonneg (p : ℕ); positivity)]
        ring
    _ ≤ Ω / π * (2 * π * L / Ω
          + K * (((2 : ℝ) ^ m)⁻¹ * Real.exp (-δ * m)) * (3 * (2 * L ^ 2) + 2 * L ^ 2)) := by
        gcongr
    _ = 2 * L + 8 / π * K * L ^ 2 * Real.exp (-δ * m) := by
        rw [hΩ]
        field_simp
        ring

/-- **Pruning is rare, with the variance bound discharged by the PNT**: for an interval of
length `|I|`, `P(|𝓘| > C√m) ≤ (2V/C²)^m` with `V = 2|I| + (8/π)K|I|² e^{-δm}`. -/
theorem intervalNoise_prune_pnt {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c) {m : ℕ}
    (hm : 1 ≤ m) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) {C : ℝ} (hC : 0 < C) :
    (Measure.pi fun _ : primeWindow m => phaseMeasure).real
        {θ | C * Real.sqrt m <
          |intervalNoise (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) y₁ y₂ θ|}
      ≤ (2 * (2 * (y₂ - y₁) + 8 / π * K * (y₂ - y₁) ^ 2 *
          Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m)) / C ^ 2) ^ m :=
  intervalNoise_prune _ _ _ _ _ hC hm (intervalNoise_variance_le hPNT hc hm hy)

/-! ## 11. Rank average versus uniform-phase average for polynomials in the phase factors -/

/-- Expectation of a complex function of a uniform phase. -/
lemma integral_phaseMeasure_complex (f : ℝ → ℂ) :
    ∫ θ, f θ ∂phaseMeasure = ((2 * π)⁻¹ : ℝ) • ∫ θ in (0)..(2 * π), f θ := by
  rw [phaseMeasure, integral_smul_measure, intervalIntegral.integral_of_le (by positivity),
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]

/-- `E[e^{ikθ}] = 1` if `k = 0` and `0` otherwise (`k ∈ ℤ`, `θ` uniform). -/
lemma expect_exp_int (k : ℤ) :
    ∫ θ, Complex.exp (Complex.I * k * θ) ∂phaseMeasure = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
    rw [integral_phaseMeasure_complex, integral_exp_mul_complex hc]
    have h1 : Complex.exp (Complex.I * k * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (k : ℂ) * ((2 * π : ℝ) : ℂ) = k * (2 * π * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]
    simp

/-- `E[e^{i Σ_p ν_p θ_p}] = 1` if all `ν_p = 0` (`p ∈ S`) and `0` otherwise, for independent
uniform phases. -/
lemma expect_exp_character {S : Finset ℕ} (ν : ℕ → ℤ) :
    ∫ θ, Complex.exp (Complex.I * ↑(∑ p : S, (ν p : ℝ) * θ p))
        ∂(Measure.pi fun _ : S => phaseMeasure)
      = if ∀ p ∈ S, ν p = 0 then 1 else 0 := by
  have e : ∀ θ : S → ℝ, Complex.exp (Complex.I * ↑(∑ p : S, (ν p : ℝ) * θ p))
      = ∏ p : S, Complex.exp (Complex.I * (ν p : ℂ) * (θ p : ℂ)) := by
    intro θ
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod
    (f := fun (p : S) (t : ℝ) => Complex.exp (Complex.I * (ν p : ℂ) * (t : ℂ)))]
  simp_rw [expect_exp_int]
  rw [Finset.prod_ite_zero]
  simp

/-- The rank coordinate enters through `θ_p = ω_p y`: `Σ_p ν_p (ω_p y) = (Σ_p ν_p ω_p) y`. -/
lemma phase_at_rank (Ω Q : ℝ) (S : Finset ℕ) (ν : ℕ → ℤ) (y : ℝ) :
    ∑ p : S, (ν p : ℝ) * (omega Ω Q p * y) = freq Ω Q S ν * y := by
  rw [freq, Finset.sum_mul]
  rw [← Finset.sum_coe_sort S (fun p => (ν p : ℝ) * omega Ω Q p * y)]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- A polynomial in the phase factors, `P(θ) = Σ_{j∈T} c_j e^{i Σ_p ν_j(p) θ_p}`. A monomial
`Π_p (e^{iθ_p})^{a_p} (e^{-iθ_p})^{b_p}` of degree `Σ_p (a_p + b_p) ≤ 2m` is one such character,
with `ν = a - b` and `Σ_p |ν_p| ≤ 2m`. -/
noncomputable def phasePoly {S : Finset ℕ} {J : Type*} (T : Finset J) (c : J → ℂ)
    (ν : J → ℕ → ℤ) (θ : S → ℝ) : ℂ :=
  ∑ j ∈ T, c j * Complex.exp (Complex.I * ↑(∑ p : S, (ν j p : ℝ) * θ p))

/-- **Rank average = uniform-phase average** ("for any polynomial of degree at most `2m` in the
phase factors, the average over these ranks equals the average over independent uniform phases
up to an error of order `Q^{-m}`"): for `m ≥ 1`, `y ≥ 2^{(8m)^3}`, primes `p ∈ (Q, eQ]` and a
polynomial `P` of degree `≤ 2m` in the phase factors, the average of `P(ω y')` over a window of
length `√y` differs from `E_θ[P(θ)]` by at most `(Σ_j |c_j|) Q^{-m} Ω^{-1}`. -/
theorem rank_average_eq_phase_average {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : (2 : ℝ) ^ ((8 * m) ^ 3) ≤ y) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hSQ : ∀ p ∈ S, 2 ^ ((8 * m) ^ 2) < p ∧ (p : ℝ) ≤ exp 1 * 2 ^ ((8 * m) ^ 2))
    {J : Type*} (T : Finset J) (c : J → ℂ) (ν : J → ℕ → ℤ)
    (hdeg : ∀ j ∈ T, ∑ p ∈ S, (ν j p).natAbs ≤ 2 * m) (y₀ : ℝ) :
    ‖(Real.sqrt y : ℂ)⁻¹ * (∫ y' in y₀..y₀ + Real.sqrt y,
        phasePoly T c ν (fun p : S => omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p * y'))
      - ∫ θ, phasePoly T c ν θ ∂(Measure.pi fun _ : S => phaseMeasure)‖
      ≤ (∑ j ∈ T, ‖c j‖) * (((2 : ℝ) ^ ((8 * m) ^ 2)) ^ m * 2 ^ m)⁻¹ := by
  set ε := (((2 : ℝ) ^ ((8 * m) ^ 2)) ^ m * 2 ^ m)⁻¹ with hε
  set Ω : ℝ := (2 : ℝ) ^ m
  set Q : ℝ := (2 : ℝ) ^ ((8 * m) ^ 2)
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hy)
  have hrank : ∀ y' : ℝ, phasePoly T c ν (fun p : S => omega Ω Q p * y')
      = ∑ j ∈ T, c j * Complex.exp (Complex.I * freq Ω Q S (ν j) * y') := by
    intro y'
    unfold phasePoly
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [phase_at_rank]
    push_cast
    ring_nf
  set A : J → ℂ := fun j => (Real.sqrt y : ℂ)⁻¹ *
    ∫ y' in y₀..y₀ + Real.sqrt y, Complex.exp (Complex.I * freq Ω Q S (ν j) * y') with hAdef
  have hA : (Real.sqrt y : ℂ)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
      phasePoly T c ν (fun p : S => omega Ω Q p * y') = ∑ j ∈ T, c j * A j := by
    simp_rw [hrank]
    rw [intervalIntegral.integral_finsetSum
      (fun j _ => (by fun_prop : Continuous fun y' : ℝ =>
        c j * Complex.exp (Complex.I * freq Ω Q S (ν j) * y')).intervalIntegrable _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, hAdef]
    ring
  set E : J → ℂ := fun j => if ∀ p ∈ S, ν j p = 0 then 1 else 0 with hEdef
  have hE : ∫ θ, phasePoly T c ν θ ∂(Measure.pi fun _ : S => phaseMeasure)
      = ∑ j ∈ T, c j * E j := by
    unfold phasePoly
    rw [integral_finsetSum _ (fun j _ => ?_)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, expect_exp_character]
    · refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ‖c j‖
        (ae_of_all _ fun θ => ?_)
      rw [norm_mul, Complex.norm_exp]
      simp
  rw [hA, hE, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
  rw [← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases h0 : ∀ p ∈ S, ν j p = 0
  · have hf : freq Ω Q S (ν j) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [h0 p hp]; simp
    have hA1 : A j = 1 := by
      simp only [hAdef, hf, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast hsy.ne')
    have hE1 : E j = 1 := by simpa [hEdef] using h0
    rw [hA1, hE1, sub_self, norm_zero]
    positivity
  · have hE0 : E j = 0 := by simp [hEdef, h0]
    have hq : ∃ q ∈ S, ν j q ≠ 0 := by
      by_contra hcon
      exact h0 fun p hp => by
        by_contra hp'
        exact hcon ⟨p, hp, hp'⟩
    rw [hE0, sub_zero]
    exact rank_average_phase_product hm hy hS hSQ hq (hdeg j hj) y₀

/-! ## 12. The maximum over subintervals: dyadic chaining -/

/-- **Deterministic dyadic chaining.** Let `F(s,t)` be additive (`F(s,u) = F(s,t) + F(t,u)`)
and Lipschitz (`|F(s,t)| ≤ A|t - s|`). If every dyadic increment of level `j ≤ J` inside
`[x₀, x₀+1]` is at most `a_j`, then `|F(s,t)| ≤ 2(Σ_{j≤J} a_j + A 2^{-J})` for all
`s, t ∈ [x₀, x₀+1]`. -/
lemma chain_dyadic {F : ℝ → ℝ → ℝ} (hadd : ∀ s t u, F s u = F s t + F t u) {A : ℝ}
    (hLip : ∀ s t, |F s t| ≤ A * |t - s|) (x₀ : ℝ) (a : ℕ → ℝ) (J : ℕ)
    (hinc : ∀ j ≤ J, ∀ k : ℕ, k < 2 ^ j →
      |F (x₀ + (k : ℝ) / 2 ^ j) (x₀ + ((k : ℝ) + 1) / 2 ^ j)| ≤ a j)
    {s t : ℝ} (hs : s ∈ Set.Icc x₀ (x₀ + 1)) (ht : t ∈ Set.Icc x₀ (x₀ + 1)) :
    |F s t| ≤ 2 * (∑ j ∈ Finset.range (J + 1), a j + A / 2 ^ J) := by
  have h0 : ∀ s, F s s = 0 := fun s => by have := hadd s s s; linarith
  have hneg : ∀ s t, F t s = -F s t := fun s t => by
    have := hadd s t s
    rw [h0] at this
    linarith
  have hA : 0 ≤ A := by
    have := hLip 0 1
    norm_num at this
    linarith [abs_nonneg (F 0 1)]
  have ha0 : ∀ j ≤ J, 0 ≤ a j := fun j hj =>
    le_trans (abs_nonneg _) (hinc j hj 0 (by positivity))
  have hdy : ∀ i ≤ J, ∀ N : ℕ, N ≤ 2 ^ i →
      |F x₀ (x₀ + (N : ℝ) / 2 ^ i)| ≤ ∑ j ∈ Finset.range (i + 1), a j := by
    intro i
    induction i with
    | zero =>
      intro hi N hN
      rw [pow_zero] at hN
      simp only [pow_zero, div_one, zero_add, Finset.sum_range_one]
      interval_cases N
      · simp [h0, ha0 0 hi]
      · have := hinc 0 hi 0 (by norm_num)
        simpa using this
    | succ i ih =>
      intro hi N hN
      have hM : N / 2 ≤ 2 ^ i := by rw [pow_succ] at hN; omega
      have hih := ih (by omega) (N / 2) hM
      rw [hadd x₀ (x₀ + ((N / 2 : ℕ) : ℝ) / 2 ^ i) (x₀ + (N : ℝ) / 2 ^ (i + 1)),
        Finset.sum_range_succ]
      refine le_trans (abs_add_le _ _) (add_le_add hih ?_)
      rcases Nat.even_or_odd' N with ⟨r, hr | hr⟩
      · have e : x₀ + (N : ℝ) / 2 ^ (i + 1) = x₀ + ((N / 2 : ℕ) : ℝ) / 2 ^ i := by
          rw [show N / 2 = r by omega, hr]
          push_cast
          rw [pow_succ]
          field_simp
        rw [e, h0, abs_zero]
        exact ha0 _ hi
      · have hk : 2 * r < 2 ^ (i + 1) := by omega
        have := hinc (i + 1) hi (2 * r) hk
        have e1 : x₀ + ((N / 2 : ℕ) : ℝ) / 2 ^ i = x₀ + ((2 * r : ℕ) : ℝ) / 2 ^ (i + 1) := by
          rw [show N / 2 = r by omega]
          push_cast
          rw [pow_succ]
          field_simp
        have e2 : x₀ + (N : ℝ) / 2 ^ (i + 1) = x₀ + (((2 * r : ℕ) : ℝ) + 1) / 2 ^ (i + 1) := by
          rw [hr]
          push_cast
          ring
        rw [e1, e2]
        exact this
  have hpt : ∀ t ∈ Set.Icc x₀ (x₀ + 1),
      |F x₀ t| ≤ ∑ j ∈ Finset.range (J + 1), a j + A / 2 ^ J := by
    intro t ht
    have h2J : (0 : ℝ) < 2 ^ J := by positivity
    have hx : 0 ≤ 2 ^ J * (t - x₀) := mul_nonneg h2J.le (by linarith [ht.1])
    set N := ⌊(2 : ℝ) ^ J * (t - x₀)⌋₊ with hNdef
    have hN1 : (N : ℝ) ≤ 2 ^ J * (t - x₀) := Nat.floor_le hx
    have hN2 : 2 ^ J * (t - x₀) < N + 1 := Nat.lt_floor_add_one _
    have hNle : N ≤ 2 ^ J := by
      have : (N : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by
        push_cast
        nlinarith [ht.2]
      exact_mod_cast this
    rw [hadd x₀ (x₀ + (N : ℝ) / 2 ^ J) t]
    refine le_trans (abs_add_le _ _) (add_le_add (hdy J le_rfl N hNle) ?_)
    refine le_trans (hLip _ _) ?_
    have hd : |t - (x₀ + (N : ℝ) / 2 ^ J)| ≤ 1 / 2 ^ J := by
      rw [abs_le]
      constructor
      · have : (N : ℝ) / 2 ^ J ≤ t - x₀ := by rw [div_le_iff₀ h2J]; linarith
        have : 0 ≤ 1 / (2 : ℝ) ^ J := by positivity
        linarith
      · have : t - x₀ < ((N : ℝ) + 1) / 2 ^ J := by rw [lt_div_iff₀ h2J]; linarith
        rw [add_div] at this
        linarith
    calc A * |t - (x₀ + (N : ℝ) / 2 ^ J)| ≤ A * (1 / 2 ^ J) := mul_le_mul_of_nonneg_left hd hA
      _ = A / 2 ^ J := by ring
  rw [hadd s x₀ t, hneg x₀ s]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_neg]
  linarith [hpt s hs, hpt t ht]

/-- **Chaining + union bound + Markov** for an additive Lipschitz random interval function on
any finite measure space: if the `2m`-th moment of every dyadic increment of level `j ≤ J` is at
most `M_j`, then the probability that some `|F(s,t)|`, `s, t ∈ [x₀, x₀+1]`, exceeds
`2(Σ_{j≤J} a_j + A 2^{-J})` is at most `Σ_{j≤J} 2^j M_j / a_j^{2m}`. -/
theorem chain_probability {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (F : ℝ → ℝ → X → ℝ) (hadd : ∀ x s t u, F s u x = F s t x + F t u x) {A : ℝ}
    (hLip : ∀ x s t, |F s t x| ≤ A * |t - s|) (x₀ : ℝ) (m J : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 < a j)
    (hint : ∀ j k : ℕ, Integrable
      (fun x => F (x₀ + (k : ℝ) / 2 ^ j) (x₀ + ((k : ℝ) + 1) / 2 ^ j) x ^ (2 * m)) ν)
    (M : ℕ → ℝ)
    (hmom : ∀ j ≤ J, ∀ k : ℕ, k < 2 ^ j →
      ∫ x, F (x₀ + (k : ℝ) / 2 ^ j) (x₀ + ((k : ℝ) + 1) / 2 ^ j) x ^ (2 * m) ∂ν ≤ M j) :
    ν.real {x | ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
        2 * (∑ j ∈ Finset.range (J + 1), a j + A / 2 ^ J) < |F s t x|}
      ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j * (M j / a j ^ (2 * m)) := by
  have hsub : {x | ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
        2 * (∑ j ∈ Finset.range (J + 1), a j + A / 2 ^ J) < |F s t x|}
      ⊆ ⋃ j ∈ Finset.range (J + 1), ⋃ k ∈ Finset.range (2 ^ j),
        {x | a j < |F (x₀ + (k : ℝ) / 2 ^ j) (x₀ + ((k : ℝ) + 1) / 2 ^ j) x|} := by
    intro x hx
    obtain ⟨s, hs, t, ht, hlt⟩ := hx
    by_contra hnot
    have hall : ∀ j ≤ J, ∀ k : ℕ, k < 2 ^ j →
        |F (x₀ + (k : ℝ) / 2 ^ j) (x₀ + ((k : ℝ) + 1) / 2 ^ j) x| ≤ a j := by
      intro j hj k hk
      by_contra h
      exact hnot (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega),
        Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, lt_of_not_ge h⟩⟩)
    have := chain_dyadic (F := fun s t => F s t x) (fun s t u => hadd x s t u)
      (fun s t => hLip x s t) x₀ a J hall hs ht
    linarith
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
  refine le_trans (measureReal_biUnion_finset_le _ _) (Finset.sum_le_sum fun j hj => ?_)
  refine le_trans (measureReal_biUnion_finset_le _ _) ?_
  have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc ∑ k ∈ Finset.range (2 ^ j),
        ν.real {x | a j < |F (x₀ + (k : ℝ) / 2 ^ j) (x₀ + ((k : ℝ) + 1) / 2 ^ j) x|}
      ≤ ∑ _k ∈ Finset.range (2 ^ j), M j / a j ^ (2 * m) := Finset.sum_le_sum fun k hk => by
        refine le_trans (markov_even_moment _ m (ha j) (hint j k)) ?_
        exact div_le_div_of_nonneg_right (hmom j hj' k (Finset.mem_range.mp hk))
          (by have := ha j; positivity)
    _ = (2 : ℝ) ^ j * (M j / a j ^ (2 * m)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- Additivity of the interval integral of the noise. -/
lemma intervalNoise_add (Ω Q : ℝ) (S : Finset ℕ) (θ : S → ℝ) (s t u : ℝ) :
    intervalNoise Ω Q S s u θ = intervalNoise Ω Q S s t θ + intervalNoise Ω Q S t u θ := by
  unfold intervalNoise
  have hc : Continuous fun y => ∑ p : S, amp Ω p * cos (omega Ω Q p * y + θ p) := by fun_prop
  exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)).symm

/-- Lipschitz bound: `|∫_s^t V₀| ≤ (Σ_p α_p) |t - s|`. -/
lemma intervalNoise_lip (Ω Q : ℝ) (S : Finset ℕ) (θ : S → ℝ) (s t : ℝ) :
    |intervalNoise Ω Q S s t θ| ≤ (∑ p : S, |amp Ω p|) * |t - s| := by
  unfold intervalNoise
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => ?_
  rw [Real.norm_eq_abs]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma intervalNoise_continuous (Ω Q : ℝ) (S : Finset ℕ) (y₁ y₂ : ℝ) :
    Continuous (intervalNoise Ω Q S y₁ y₂) := by
  have : intervalNoise Ω Q S y₁ y₂ = fun θ => ∑ p : S,
      (amp Ω p * ‖windowTransform y₁ y₂ (omega Ω Q p)‖) *
        cos (θ p + Complex.arg (windowTransform y₁ y₂ (omega Ω Q p))) :=
    funext (intervalNoise_eq Ω Q S y₁ y₂)
  rw [this]
  fun_prop

/-- `Σ_{j<n} (7/8)^j ≤ 8`. -/
lemma geom_seven_eighths_le (n : ℕ) : ∑ j ∈ Finset.range n, ((7 : ℝ) / 8) ^ j ≤ 8 := by
  rw [geom_sum_eq (by norm_num) n]
  have : (0 : ℝ) ≤ (7 / 8) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

/-- The chaining sum for the level thresholds `a_j = C√m (7/8)^j` and moment bounds
`M_j = (2m-1)!! (V/2^j)^m`: `Σ_j 2^j M_j/a_j^{2m} ≤ 2 (2V/C²)^m` for `m ≥ 4`. -/
lemma chain_sum_le {C V : ℝ} (hC : 0 < C) (hV : 0 ≤ V) {m : ℕ} (hm : 4 ≤ m) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j *
        ((Nat.doubleFactorial (2 * m - 1) : ℝ) * (V / 2 ^ j) ^ m
          / (C * Real.sqrt m * (7 / 8) ^ j) ^ (2 * m))
      ≤ 2 * (2 * V / C ^ 2) ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set D := (Nat.doubleFactorial (2 * m - 1) : ℝ) * V ^ m / (C ^ 2 * m) ^ m with hD
  have hD0 : 0 ≤ D := by positivity
  have hDle : D ≤ (2 * V / C ^ 2) ^ m := doubleFactorial_mul_pow_div_le hC.ne' hV (by omega)
  have hr : 2 * ((32 : ℝ) / 49) ^ m ≤ 1 / 2 := by
    have : ((32 : ℝ) / 49) ^ m ≤ (32 / 49) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    norm_num at this ⊢
    try linarith
  have hterm : ∀ j : ℕ, (2 : ℝ) ^ j *
      ((Nat.doubleFactorial (2 * m - 1) : ℝ) * (V / 2 ^ j) ^ m
        / (C * Real.sqrt m * (7 / 8) ^ j) ^ (2 * m)) = D * (2 * ((32 : ℝ) / 49) ^ m) ^ j := by
    intro j
    have ha2 : (C * Real.sqrt m * (7 / 8) ^ j) ^ (2 * m)
        = (C ^ 2 * m) ^ m * (((49 : ℝ) / 64) ^ j) ^ m := by
      rw [pow_mul, ← mul_pow]
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt hm'.le, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    have hq : ((1 : ℝ) / 2 ^ j) / ((49 : ℝ) / 64) ^ j = ((32 : ℝ) / 49) ^ j := by
      rw [one_div, ← inv_pow, ← div_pow]
      norm_num
    have e1 : (2 * ((32 : ℝ) / 49) ^ m) ^ j
        = 2 ^ j * (((1 : ℝ) / 2 ^ j) / ((49 : ℝ) / 64) ^ j) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm m j, pow_mul, hq]
    rw [ha2, e1, hD]
    simp only [div_pow, one_pow]
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have h3 : (0 : ℝ) < ((49 : ℝ) / 64) ^ j := by positivity
    field_simp
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  calc D * ∑ j ∈ Finset.range (J + 1), (2 * ((32 : ℝ) / 49) ^ m) ^ j
      ≤ D * ∑ j ∈ Finset.range (J + 1), ((1 : ℝ) / 2) ^ j := by
        gcongr with j
    _ ≤ D * 2 := by gcongr; exact sum_geometric_two_le _
    _ ≤ 2 * (2 * V / C ^ 2) ^ m := by linarith

/-- **The maximum over subintervals** (pruning rule: "taking the maximum over them costs only a
constant factor in the exponent"). For `m ≥ 4`, `C > 0` and any unit interval
`[x₀, x₀+1] ⊇ I_n`, under the PNT hypothesis and independent uniform phases,
`P(∃ y', y'' ∈ [x₀, x₀+1], |∫_{y'}^{y''} V₀| > 18 C √m) ≤ 2 (2 V₁/C²)^m`, with
`V₁ = 2 + (8/π) K e^{-δm}`. (Proof: dyadic chaining with level thresholds `C√m (7/8)^j`, the
variance bound `2ℓ + O(ℓ² e^{-δm})` at scale `ℓ = 2^{-j}`, and the `2m`-th moment bound.) -/
theorem prune_max_probability {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c) {m : ℕ}
    (hm : 4 ≤ m) {C : ℝ} (hC : 0 < C) (x₀ : ℝ) :
    (Measure.pi fun _ : primeWindow m => phaseMeasure).real
      {θ | ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
        18 * C * Real.sqrt m <
          |intervalNoise (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) s t θ|}
      ≤ 2 * (2 * (2 + 8 / π * K *
          Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m)) / C ^ 2) ^ m := by
  set μ := Measure.pi fun _ : primeWindow m => phaseMeasure
  set Ω : ℝ := (2 : ℝ) ^ m
  set Q : ℝ := (2 : ℝ) ^ ((8 * m) ^ 2)
  set δ := 8 * c * Real.sqrt (Real.log 2) - Real.log 2
  set V₁ := 2 + 8 / π * K * Real.exp (-δ * m) with hV₁
  have hK := hPNT.K_nonneg
  have hV₁0 : 0 ≤ V₁ := by positivity
  have hm1 : 1 ≤ m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  set A := ∑ p : primeWindow m, |amp Ω p| with hAdef
  set b := C * Real.sqrt m with hb
  have hb0 : 0 < b := mul_pos hC (Real.sqrt_pos.mpr hm')
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, A / 2 ^ J ≤ b := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (A / b) (by norm_num : (1 : ℝ) < 2)
    refine ⟨J, ?_⟩
    rw [div_lt_iff₀ hb0] at hJ
    rw [div_le_iff₀ (by positivity)]
    linarith
  set a : ℕ → ℝ := fun j => C * Real.sqrt m * (7 / 8) ^ j with ha
  have ha0 : ∀ j, 0 < a j := fun j => by simp only [ha]; positivity
  have hsuma : ∑ j ∈ Finset.range (J + 1), a j ≤ 8 * b := by
    simp only [ha]
    rw [← Finset.mul_sum]
    have := geom_seven_eighths_le (J + 1)
    rw [hb]
    nlinarith
  -- the dyadic increments
  have hlen : ∀ j k : ℕ, (x₀ + ((k : ℝ) + 1) / 2 ^ j) - (x₀ + (k : ℝ) / 2 ^ j) = 1 / 2 ^ j :=
    fun j k => by ring
  have hvar : ∀ j k : ℕ, ∫ θ, intervalNoise Ω Q (primeWindow m) (x₀ + (k : ℝ) / 2 ^ j)
      (x₀ + ((k : ℝ) + 1) / 2 ^ j) θ ^ 2 ∂μ ≤ V₁ / 2 ^ j := by
    intro j k
    have hle : x₀ + (k : ℝ) / 2 ^ j ≤ x₀ + ((k : ℝ) + 1) / 2 ^ j := by
      have : (0 : ℝ) < 2 ^ j := by positivity
      gcongr
      linarith
    refine le_trans (intervalNoise_variance_le hPNT hc hm1 hle) ?_
    rw [hlen]
    have h1 : (1 / (2 : ℝ) ^ j) ^ 2 ≤ 1 / 2 ^ j := by
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) (by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
    have h2 : 0 ≤ 8 / π * K * Real.exp (-δ * m) := by positivity
    calc 2 * (1 / (2 : ℝ) ^ j) + 8 / π * K * (1 / 2 ^ j) ^ 2 * Real.exp (-δ * m)
        ≤ 2 * (1 / (2 : ℝ) ^ j) + 8 / π * K * (1 / 2 ^ j) * Real.exp (-δ * m) := by
          gcongr
      _ = V₁ / 2 ^ j := by rw [hV₁]; ring
  have hint : ∀ j k : ℕ, Integrable (fun θ => intervalNoise Ω Q (primeWindow m)
      (x₀ + (k : ℝ) / 2 ^ j) (x₀ + ((k : ℝ) + 1) / 2 ^ j) θ ^ (2 * m)) μ := by
    intro j k
    refine Integrable.of_bound
      (((intervalNoise_continuous _ _ _ _ _).pow _).aestronglyMeasurable)
      ((A * |(x₀ + ((k : ℝ) + 1) / 2 ^ j) - (x₀ + (k : ℝ) / 2 ^ j)|) ^ (2 * m))
      (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (intervalNoise_lip _ _ _ _ _ _) _
  have hmom : ∀ j ≤ J, ∀ k : ℕ, k < 2 ^ j → ∫ θ, intervalNoise Ω Q (primeWindow m)
      (x₀ + (k : ℝ) / 2 ^ j) (x₀ + ((k : ℝ) + 1) / 2 ^ j) θ ^ (2 * m) ∂μ
      ≤ (Nat.doubleFactorial (2 * m - 1) : ℝ) * (V₁ / 2 ^ j) ^ m := by
    intro j _ k _
    refine le_trans (intervalNoise_moment_le _ _ _ _ _ m) ?_
    have h0 : 0 ≤ ∫ θ, intervalNoise Ω Q (primeWindow m) (x₀ + (k : ℝ) / 2 ^ j)
        (x₀ + ((k : ℝ) + 1) / 2 ^ j) θ ^ 2 ∂μ := integral_nonneg fun θ => sq_nonneg _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (hvar j k) m) (Nat.cast_nonneg _)
  have hch := chain_probability (ν := μ)
    (fun s t θ => intervalNoise Ω Q (primeWindow m) s t θ)
    (fun θ s t u => intervalNoise_add Ω Q (primeWindow m) θ s t u)
    (fun θ s t => intervalNoise_lip Ω Q (primeWindow m) θ s t) x₀ m J a ha0 hint
    (fun j => (Nat.doubleFactorial (2 * m - 1) : ℝ) * (V₁ / 2 ^ j) ^ m) hmom
  have hthr : 2 * (∑ j ∈ Finset.range (J + 1), a j + A / 2 ^ J) ≤ 18 * C * Real.sqrt m := by
    rw [hb] at hsuma hJ
    linarith
  refine le_trans (measureReal_mono (fun θ hθ => ?_)) (le_trans hch ?_)
  · obtain ⟨s, hs, t, ht, hlt⟩ := hθ
    exact ⟨s, hs, t, ht, lt_of_le_of_lt hthr hlt⟩
  · exact chain_sum_le hC hV₁0 hm J

/-! ## 13. The rank average of `𝓘^{2m}`: polynomials in the phase factors -/

/-- `f` is a polynomial of degree `≤ d` in the phase factors `e^{±iθ_p}` whose coefficients have
`ℓ¹`-norm `≤ N`. -/
def IsPhasePoly (S : Finset ℕ) (f : (S → ℝ) → ℂ) (d : ℕ) (N : ℝ) : Prop :=
  ∃ (J : Type) (T : Finset J) (c : J → ℂ) (ν : J → ℕ → ℤ),
    (∀ j ∈ T, ∑ p ∈ S, (ν j p).natAbs ≤ d) ∧ ∑ j ∈ T, ‖c j‖ ≤ N ∧
      ∀ θ, f θ = phasePoly T c ν θ

lemma IsPhasePoly.one (S : Finset ℕ) : IsPhasePoly S (fun _ => 1) 0 1 := by
  refine ⟨Unit, Finset.univ, fun _ => 1, fun _ _ => 0, fun _ _ => by simp, by simp, fun θ => ?_⟩
  simp [phasePoly]

/-- Products: degrees add and `ℓ¹`-norms multiply. -/
lemma IsPhasePoly.mul {S : Finset ℕ} {f g : (S → ℝ) → ℂ} {d₁ d₂ : ℕ} {N₁ N₂ : ℝ}
    (hf : IsPhasePoly S f d₁ N₁) (hg : IsPhasePoly S g d₂ N₂) :
    IsPhasePoly S (fun θ => f θ * g θ) (d₁ + d₂) (N₁ * N₂) := by
  obtain ⟨J₁, T₁, c₁, ν₁, hd₁, hN₁, hf⟩ := hf
  obtain ⟨J₂, T₂, c₂, ν₂, hd₂, hN₂, hg⟩ := hg
  refine ⟨J₁ × J₂, T₁ ×ˢ T₂, fun j => c₁ j.1 * c₂ j.2, fun j p => ν₁ j.1 p + ν₂ j.2 p,
    ?_, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_product] at hj
    calc ∑ p ∈ S, (ν₁ j.1 p + ν₂ j.2 p).natAbs
        ≤ ∑ p ∈ S, ((ν₁ j.1 p).natAbs + (ν₂ j.2 p).natAbs) :=
          Finset.sum_le_sum fun p _ => Int.natAbs_add_le _ _
      _ = ∑ p ∈ S, (ν₁ j.1 p).natAbs + ∑ p ∈ S, (ν₂ j.2 p).natAbs := Finset.sum_add_distrib
      _ ≤ d₁ + d₂ := add_le_add (hd₁ _ hj.1) (hd₂ _ hj.2)
  · rw [Finset.sum_product]
    simp_rw [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul hN₁ hN₂ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hN₁)
  · intro θ
    show f θ * g θ = _
    rw [hf, hg]
    unfold phasePoly
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    have he : Complex.exp (Complex.I * ↑(∑ p : S, (ν₁ j₁ p : ℝ) * θ p))
        * Complex.exp (Complex.I * ↑(∑ p : S, (ν₂ j₂ p : ℝ) * θ p))
        = Complex.exp (Complex.I * ↑(∑ p : S, ((ν₁ j₁ p + ν₂ j₂ p : ℤ) : ℝ) * θ p)) := by
      rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
      congr 3
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast
      ring
    rw [← he]
    ring

/-- Powers: `f^n` has degree `≤ n d` and `ℓ¹`-norm `≤ N^n`. -/
lemma IsPhasePoly.pow {S : Finset ℕ} {f : (S → ℝ) → ℂ} {d : ℕ} {N : ℝ}
    (hf : IsPhasePoly S f d N) (n : ℕ) : IsPhasePoly S (fun θ => f θ ^ n) (n * d) (N ^ n) := by
  induction n with
  | zero => simpa using IsPhasePoly.one S
  | succ n ih =>
    have := ih.mul hf
    convert this using 1
    · funext θ
      ring
    · ring
    · ring

/-- `𝓘 = Σ_p β_p cos(θ_p + φ_p)` is a polynomial of degree `1` in the phase factors with
`ℓ¹`-norm `Σ_p |β_p|` (`cos x = (e^{ix} + e^{-ix})/2`). -/
lemma IsPhasePoly.cos_sum {S : Finset ℕ} (β φ : S → ℝ) :
    IsPhasePoly S (fun θ => ((∑ p : S, β p * cos (θ p + φ p) : ℝ) : ℂ)) 1 (∑ p : S, |β p|) := by
  classical
  let σ : Bool → ℤ := fun b => if b then 1 else -1
  refine ⟨S × Bool, Finset.univ,
    fun j => ((β j.1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (σ j.2 : ℂ) * (φ j.1 : ℂ)),
    fun j q => if q = (j.1 : ℕ) then σ j.2 else 0, ?_, ?_, ?_⟩
  · intro j _
    rw [Finset.sum_eq_single (j.1 : ℕ)]
    · rcases j with ⟨p, b⟩
      cases b <;> simp [σ]
    · intro q _ hq
      simp [hq]
    · intro h
      exact absurd j.1.2 h
  · rw [Fintype.sum_prod_type]
    apply le_of_eq
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_bool]
    have h1 : ∀ b : Bool, ‖((β p / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (σ b : ℂ) * (φ p : ℂ))‖
        = |β p| / 2 := fun b => by
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_div]
      cases b <;> simp [σ]
    rw [h1, h1]
    ring
  · intro θ
    unfold phasePoly
    dsimp only
    rw [Fintype.sum_prod_type, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_bool]
    have hs : ∀ b : Bool, (∑ q : S, ((if (q : ℕ) = (p : ℕ) then σ b else 0 : ℤ) : ℝ) * θ q)
        = (σ b : ℝ) * θ p := fun b => by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        have : (q : ℕ) ≠ (p : ℕ) := fun h => hq (Subtype.ext h)
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ p) h
    rw [hs, hs]
    simp only [σ, ite_true, Bool.false_eq_true, ite_false]
    push_cast
    rw [Complex.cos]
    have e1 : Complex.exp (Complex.I * 1 * ↑(φ p)) * Complex.exp (Complex.I * (1 * ↑(θ p)))
        = Complex.exp ((↑(θ p) + ↑(φ p)) * Complex.I) := by
      rw [← Complex.exp_add]
      ring_nf
    have e2 : Complex.exp (Complex.I * -1 * ↑(φ p)) * Complex.exp (Complex.I * (-1 * ↑(θ p)))
        = Complex.exp (-(↑(θ p) + ↑(φ p)) * Complex.I) := by
      rw [← Complex.exp_add]
      ring_nf
    linear_combination (-((β p : ℂ) / 2)) * e1 + (-((β p : ℂ) / 2)) * e2

/-- **Rank average = uniform-phase average, with the explicit window**: for a polynomial of
degree `≤ d` in the phase factors (`Q = 2^k`, primes in `(Q, eQ]`) and any window length
`W > 0`, the error is at most `(Σ_j |c_j|) · 4(eQ)^d/(WΩ)`. -/
theorem rank_average_phasePoly {Ω : ℝ} (hΩ : 0 < Ω) {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hSQ : ∀ p ∈ S, 2 ^ k < p ∧ (p : ℝ) ≤ exp 1 * 2 ^ k)
    {J : Type*} (T : Finset J) (c : J → ℂ) (ν : J → ℕ → ℤ) {d : ℕ}
    (hdeg : ∀ j ∈ T, ∑ p ∈ S, (ν j p).natAbs ≤ d) {W : ℝ} (hW : 0 < W) (y₀ : ℝ) :
    ‖(W : ℂ)⁻¹ * (∫ y' in y₀..y₀ + W, phasePoly T c ν (fun p : S => omega Ω (2 ^ k) p * y'))
      - ∫ θ, phasePoly T c ν θ ∂(Measure.pi fun _ : S => phaseMeasure)‖
      ≤ (∑ j ∈ T, ‖c j‖) * (4 * (exp 1 * 2 ^ k) ^ d / (W * Ω)) := by
  set Q : ℝ := (2 : ℝ) ^ k
  set ε := 4 * (exp 1 * Q) ^ d / (W * Ω) with hε
  have hrank : ∀ y' : ℝ, phasePoly T c ν (fun p : S => omega Ω Q p * y')
      = ∑ j ∈ T, c j * Complex.exp (Complex.I * freq Ω Q S (ν j) * y') := by
    intro y'
    unfold phasePoly
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [phase_at_rank]
    push_cast
    ring_nf
  set A : J → ℂ := fun j => (W : ℂ)⁻¹ *
    ∫ y' in y₀..y₀ + W, Complex.exp (Complex.I * freq Ω Q S (ν j) * y') with hAdef
  have hA : (W : ℂ)⁻¹ * ∫ y' in y₀..y₀ + W,
      phasePoly T c ν (fun p : S => omega Ω Q p * y') = ∑ j ∈ T, c j * A j := by
    simp_rw [hrank]
    rw [intervalIntegral.integral_finsetSum
      (fun j _ => (by fun_prop : Continuous fun y' : ℝ =>
        c j * Complex.exp (Complex.I * freq Ω Q S (ν j) * y')).intervalIntegrable _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, hAdef]
    ring
  set E : J → ℂ := fun j => if ∀ p ∈ S, ν j p = 0 then 1 else 0 with hEdef
  have hE : ∫ θ, phasePoly T c ν θ ∂(Measure.pi fun _ : S => phaseMeasure)
      = ∑ j ∈ T, c j * E j := by
    unfold phasePoly
    rw [integral_finsetSum _ (fun j _ => ?_)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, expect_exp_character]
    · refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ‖c j‖
        (ae_of_all _ fun θ => ?_)
      rw [norm_mul, Complex.norm_exp]
      simp
  rw [hA, hE, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
  rw [← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases h0 : ∀ p ∈ S, ν j p = 0
  · have hf : freq Ω Q S (ν j) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [h0 p hp]; simp
    have hA1 : A j = 1 := by
      simp only [hAdef, hf, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul, mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast hW.ne')
    have hE1 : E j = 1 := by simpa [hEdef] using h0
    rw [hA1, hE1, sub_self, norm_zero]
    positivity
  · have hE0 : E j = 0 := by simp [hEdef, h0]
    have hq : ∃ q ∈ S, ν j q ≠ 0 := by
      by_contra hcon
      exact h0 fun p hp => by
        by_contra hp'
        exact hcon ⟨p, hp, hp'⟩
    rw [hE0, sub_zero]
    obtain ⟨hne, hgap⟩ := freq_gap_paper hΩ hk hS hSQ hq (hdeg j hj)
    have hlam0 : 0 < |freq Ω Q S (ν j)| := abs_pos.mpr hne
    refine le_trans (phase_average_le hne hW y₀) ?_
    have hP : 0 < (exp 1 * Q) ^ d := by positivity
    rw [hε, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : Ω ≤ 2 * (exp 1 * Q) ^ d * |freq Ω Q S (ν j)| := by
      have := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 * (exp 1 * Q) ^ d)
      have e : 2 * (exp 1 * Q) ^ d * (Ω * ((exp 1 * Q) ^ d)⁻¹ / 2) = Ω := by
        field_simp
      linarith
    nlinarith

/-- **Rank average of the `2m`-th moment of an interval integral**: with rank position `y'`
entering through the phases `θ_p = ω_p y'`,
`(1/W)∫_{y₀}^{y₀+W} 𝓘(ωy')^{2m} dy' ≤ (2m-1)!! (E_θ 𝓘²)^m + (Σ_p |β_p|)^{2m} · 4(eQ)^{2m}/(WΩ)`,
where `β_p = α_p |ŵ(ω_p)|` are the amplitudes of `𝓘 = Σ_p β_p cos(θ_p + φ_p)`. -/
theorem rank_moment_le {Ω : ℝ} (hΩ : 0 < Ω) {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hSQ : ∀ p ∈ S, 2 ^ k < p ∧ (p : ℝ) ≤ exp 1 * 2 ^ k)
    (y₁ y₂ : ℝ) (m : ℕ) {W : ℝ} (hW : 0 < W) (y₀ : ℝ) :
    W⁻¹ * ∫ y' in y₀..y₀ + W,
        intervalNoise Ω (2 ^ k) S y₁ y₂ (fun p : S => omega Ω (2 ^ k) p * y') ^ (2 * m)
      ≤ (Nat.doubleFactorial (2 * m - 1) : ℝ) *
          (∫ θ, intervalNoise Ω (2 ^ k) S y₁ y₂ θ ^ 2
            ∂(Measure.pi fun _ : S => phaseMeasure)) ^ m
        + (∑ p : S, |amp Ω p * ‖windowTransform y₁ y₂ (omega Ω (2 ^ k) p)‖|) ^ (2 * m) *
          (4 * (exp 1 * 2 ^ k) ^ (2 * m) / (W * Ω)) := by
  set β : S → ℝ := fun p => amp Ω p * ‖windowTransform y₁ y₂ (omega Ω (2 ^ k) p)‖ with hβ
  set φ : S → ℝ := fun p => Complex.arg (windowTransform y₁ y₂ (omega Ω (2 ^ k) p)) with hφ
  have hpoly : IsPhasePoly S
      (fun θ => ((intervalNoise Ω (2 ^ k) S y₁ y₂ θ ^ (2 * m) : ℝ) : ℂ)) (2 * m)
      ((∑ p : S, |β p|) ^ (2 * m)) := by
    have := (IsPhasePoly.cos_sum β φ).pow (2 * m)
    convert this using 1
    · funext θ
      rw [intervalNoise_eq]
      simp only [hβ, hφ, Complex.ofReal_pow]
    · ring
  obtain ⟨J, T, c, ν, hdeg, hN, hrep⟩ := hpoly
  have hr := rank_average_phasePoly hΩ hk hS hSQ T c ν hdeg hW y₀
  simp_rw [← hrep] at hr
  rw [intervalIntegral.integral_ofReal, integral_complex_ofReal] at hr
  have hr' : W⁻¹ * (∫ y' in y₀..y₀ + W,
        intervalNoise Ω (2 ^ k) S y₁ y₂ (fun p : S => omega Ω (2 ^ k) p * y') ^ (2 * m))
      - ∫ θ, intervalNoise Ω (2 ^ k) S y₁ y₂ θ ^ (2 * m) ∂(Measure.pi fun _ : S => phaseMeasure)
      ≤ (∑ j ∈ T, ‖c j‖) * (4 * (exp 1 * 2 ^ k) ^ (2 * m) / (W * Ω)) := by
    refine le_trans (le_abs_self _) (le_of_eq_of_le ?_ hr)
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  have herr : (∑ j ∈ T, ‖c j‖) * (4 * (exp 1 * 2 ^ k) ^ (2 * m) / (W * Ω))
      ≤ (∑ p : S, |β p|) ^ (2 * m) * (4 * (exp 1 * 2 ^ k) ^ (2 * m) / (W * Ω)) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have hmom := intervalNoise_moment_le Ω (2 ^ k) S y₁ y₂ m
  linarith

/-! ## 14. Size of the rank-averaging error and the rank-averaged pruned fraction -/

/-- `|ŵ(ω)| = |∫_{y₁}^{y₂} e^{iωy} dy| ≤ y₂ - y₁`. -/
lemma norm_windowTransform_le (y₁ y₂ ω : ℝ) (hy : y₁ ≤ y₂) :
    ‖windowTransform y₁ y₂ ω‖ ≤ y₂ - y₁ := by
  have hsq : ‖windowTransform y₁ y₂ ω‖ ^ 2 ≤ (y₂ - y₁) ^ 2 := by
    have hK : ‖windowTransform y₁ y₂ ω‖ ^ 2
        = (∫ y in y₁..y₂, cos (ω * y)) ^ 2 + (∫ y in y₁..y₂, sin (ω * y)) ^ 2 := by
      rw [Complex.sq_norm, windowTransform, Complex.normSq_mk]
      ring
    rw [hK]
    set L := y₂ - y₁ with hL
    by_cases hω : ω = 0
    · subst hω
      have h1 : ∫ y in y₁..y₂, cos (0 * y) = L := by simp [hL]
      have h2 : ∫ y in y₁..y₂, sin (0 * y) = 0 := by simp
      rw [h1, h2]
      ring_nf
      exact le_rfl
    · have hc : ∫ y in y₁..y₂, cos (ω * y) = (sin (ω * y₂) - sin (ω * y₁)) / ω := by
        rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hω, integral_cos, smul_eq_mul]
        field_simp
      have hs : ∫ y in y₁..y₂, sin (ω * y) = (cos (ω * y₁) - cos (ω * y₂)) / ω := by
        rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hω, integral_sin, smul_eq_mul]
        field_simp
      rw [hc, hs]
      have hD : (sin (ω * y₂) - sin (ω * y₁)) ^ 2 + (cos (ω * y₁) - cos (ω * y₂)) ^ 2
          = 2 - 2 * cos (ω * L) := by
        rw [show ω * L = ω * y₂ - ω * y₁ by rw [hL]; ring, Real.cos_sub]
        linear_combination Real.sin_sq_add_cos_sq (ω * y₁) + Real.sin_sq_add_cos_sq (ω * y₂)
      have hDL : 2 - 2 * cos (ω * L) ≤ ω ^ 2 * L ^ 2 := by
        have := Real.one_sub_sq_div_two_le_cos (x := ω * L)
        nlinarith
      have hω2 : 0 < ω ^ 2 := by positivity
      rw [div_pow, div_pow, ← add_div, hD, div_le_iff₀ hω2]
      linarith
  nlinarith [norm_nonneg (windowTransform y₁ y₂ ω)]

lemma mem_primeWindow {m p : ℕ} (hp : p ∈ primeWindow m) :
    p.Prime ∧ 2 ^ ((8 * m) ^ 2) < p ∧ (p : ℝ) ≤ exp 1 * 2 ^ ((8 * m) ^ 2) := by
  unfold primeWindow at hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨hp.2, hp.1.1, (Nat.le_floor_iff (by positivity)).mp hp.1.2⟩

lemma card_primeWindow_le (m : ℕ) :
    ((primeWindow m).card : ℝ) ≤ exp 1 * 2 ^ ((8 * m) ^ 2) := by
  have h1 : (primeWindow m).card ≤ ⌊exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊ := by
    unfold primeWindow
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Nat.card_Ioc]
    exact Nat.sub_le _ _
  calc ((primeWindow m).card : ℝ) ≤ (⌊exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊ : ℝ) := by
        exact_mod_cast h1
    _ ≤ exp 1 * 2 ^ ((8 * m) ^ 2) := Nat.floor_le (by positivity)

/-- For `p ∈ (Q, eQ]`: `α_p ≤ √(2Ω(1 + log Q)/(πQ))`. -/
lemma amp_le_of_mem {Ω Q : ℝ} (hΩ : 0 ≤ Ω) (hQ : 0 < Q) {p : ℕ} (hpQ : Q ≤ p)
    (hpe : (p : ℝ) ≤ exp 1 * Q) :
    amp Ω p ≤ Real.sqrt (2 * Ω * (1 + Real.log Q) / (π * Q)) := by
  apply Real.sqrt_le_sqrt
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hQ hpQ
  have hlog : Real.log p ≤ 1 + Real.log Q := by
    have := Real.log_le_log hp0 hpe
    rwa [Real.log_mul (exp_pos 1).ne' hQ.ne', Real.log_exp] at this
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by
    have : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [h] at hp0; simp at hp0)
    exact this)
  apply div_le_div₀ (by nlinarith) (by nlinarith) (by positivity)
  exact mul_le_mul_of_nonneg_left hpQ Real.pi_pos.le

/-- Numerics: `e⁴ · 2Ω(1 + log Q)/π ≤ 2^{32m²} = √Q` for `Ω = 2^m`, `Q = 2^{(8m)^2}`, `m ≥ 1`. -/
lemma exp4_X_le {m : ℕ} (hm : 1 ≤ m) :
    exp 1 ^ 4 * (2 * 2 ^ m * (1 + Real.log ((2 : ℝ) ^ ((8 * m) ^ 2))) / π)
      ≤ (2 : ℝ) ^ (32 * m ^ 2) := by
  have he : exp 1 ^ 4 ≤ 55 :=
    le_trans (pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 4) (by norm_num)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 1 + Real.log ((2 : ℝ) ^ ((8 * m) ^ 2)) ≤ 46 * (m : ℝ) ^ 2 := by
    rw [Real.log_pow]
    push_cast
    have := Real.log_two_lt_d9
    nlinarith
  have hm2 : (m : ℝ) ^ 2 ≤ 4 ^ m := by
    have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc (m : ℝ) ^ 2 ≤ (2 ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hX : 2 * 2 ^ m * (1 + Real.log ((2 : ℝ) ^ ((8 * m) ^ 2))) / π
      ≤ 2 * 2 ^ m * (46 * (m : ℝ) ^ 2) / 3 := by
    apply div_le_div₀ (by positivity) (by gcongr) (by norm_num) Real.pi_gt_three.le
  have hX0 : 0 ≤ 2 * 2 ^ m * (1 + Real.log ((2 : ℝ) ^ ((8 * m) ^ 2))) / π := by
    have : 0 ≤ Real.log ((2 : ℝ) ^ ((8 * m) ^ 2)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    positivity
  calc exp 1 ^ 4 * (2 * 2 ^ m * (1 + Real.log ((2 : ℝ) ^ ((8 * m) ^ 2))) / π)
      ≤ 55 * (2 * 2 ^ m * (46 * (m : ℝ) ^ 2) / 3) := mul_le_mul he hX hX0 (by norm_num)
    _ ≤ 2 ^ 11 * 2 ^ m * 4 ^ m := by
        have : (0 : ℝ) ≤ 2 ^ m := by positivity
        nlinarith
    _ = (2 : ℝ) ^ (11 + 3 * m) := by
        rw [pow_add, show (4 : ℝ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num,
          show 3 * m = m + 2 * m by ring, pow_add]
        ring
    _ ≤ (2 : ℝ) ^ (32 * m ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-- **Rank average of `𝓘^{2m}` in the paper's setting**: for `m ≥ 1`, a window of length
`√y ≥ Q^{4m}` (`y ≥ 2^{(8m)^3}`) and an interval `[y₁, y₂]`,
`(1/√y)∫ 𝓘(ωy')^{2m} dy' ≤ (2m-1)!! (E_θ 𝓘²)^m + 4 |I|^{2m} / (2^{32m³} Ω)`.
The coefficient `ℓ¹`-norm `(Σ|β_p|)^{2m} ≤ (|I|² e² Q X)^m`, `X = 2Ω(1 + log Q)/π`, is large,
but the per-character error `4(eQ)^{2m}/(√y Ω) ≤ 4e^{2m}/(Q^{2m}Ω)` is smaller still: the product
is `≤ 4 |I|^{2m} (e⁴X)^m/(Q^m Ω) ≤ 4|I|^{2m}/(Q^{m/2} Ω)`. -/
theorem rank_moment_paper {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : (2 : ℝ) ^ ((8 * m) ^ 3) ≤ y)
    {y₁ y₂ : ℝ} (hy12 : y₁ ≤ y₂) (y₀ : ℝ) :
    (Real.sqrt y)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
        intervalNoise (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) y₁ y₂
          (fun p => omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p * y') ^ (2 * m)
      ≤ (Nat.doubleFactorial (2 * m - 1) : ℝ) *
          (∫ θ, intervalNoise (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) y₁ y₂ θ ^ 2
            ∂(Measure.pi fun _ : primeWindow m => phaseMeasure)) ^ m
        + 4 * (y₂ - y₁) ^ (2 * m) / ((2 : ℝ) ^ (32 * m ^ 3) * 2 ^ m) := by
  set Ω : ℝ := (2 : ℝ) ^ m with hΩ
  set Q : ℝ := (2 : ℝ) ^ ((8 * m) ^ 2) with hQ
  set L := y₂ - y₁ with hL
  set X := 2 * Ω * (1 + Real.log Q) / π with hX
  set R : ℝ := (2 : ℝ) ^ (32 * m ^ 2) with hR
  have hL0 : 0 ≤ L := by linarith
  have hΩ0 : 0 < Ω := by positivity
  have hQ0 : 0 < Q := by positivity
  have hX0 : 0 ≤ X := by
    have : 0 ≤ Real.log Q := Real.log_nonneg (one_le_pow₀ (by norm_num))
    positivity
  have hk : 1 ≤ (8 * m) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hSQ : ∀ p ∈ primeWindow m, 2 ^ ((8 * m) ^ 2) < p ∧ (p : ℝ) ≤ exp 1 * 2 ^ ((8 * m) ^ 2) :=
    fun p hp => ⟨(mem_primeWindow hp).2.1, (mem_primeWindow hp).2.2⟩
  have hS : ∀ p ∈ primeWindow m, p.Prime := fun p hp => (mem_primeWindow hp).1
  have hsy0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hy)
  have hsy : Q ^ (4 * m) ≤ Real.sqrt y := by
    rw [hQ, ← sqrt_y_eq]
    exact Real.sqrt_le_sqrt hy
  have hmain := rank_moment_le hΩ0 hk hS hSQ y₁ y₂ m hsy0 y₀
  refine le_trans hmain (add_le_add le_rfl ?_)
  -- the error term
  set B := ∑ p : primeWindow m, |amp Ω p * ‖windowTransform y₁ y₂ (omega Ω Q p)‖| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBle : B ≤ L * (exp 1 * Q) * Real.sqrt (X / Q) := by
    have hterm : ∀ p : primeWindow m, |amp Ω p * ‖windowTransform y₁ y₂ (omega Ω Q p)‖|
        ≤ Real.sqrt (X / Q) * L := fun p => by
      have hpw := mem_primeWindow p.2
      have ha := amp_le_of_mem hΩ0.le hQ0 (p := p) (by rw [hQ]; exact_mod_cast hpw.2.1.le)
        hpw.2.2
      have hw := norm_windowTransform_le y₁ y₂ (omega Ω Q p) hy12
      have h0 : 0 ≤ amp Ω p * ‖windowTransform y₁ y₂ (omega Ω Q p)‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      rw [abs_of_nonneg h0]
      have : 2 * Ω * (1 + Real.log Q) / (π * Q) = X / Q := by rw [hX]; field_simp
      rw [this] at ha
      exact mul_le_mul ha hw (norm_nonneg _) (Real.sqrt_nonneg _)
    calc B ≤ ∑ _p : primeWindow m, Real.sqrt (X / Q) * L := Finset.sum_le_sum fun p _ => hterm p
      _ = ((primeWindow m).card : ℝ) * (Real.sqrt (X / Q) * L) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ (exp 1 * Q) * (Real.sqrt (X / Q) * L) :=
          mul_le_mul_of_nonneg_right (card_primeWindow_le m) (by positivity)
      _ = L * (exp 1 * Q) * Real.sqrt (X / Q) := by ring
  have hB2 : B ^ (2 * m) ≤ (L ^ 2 * exp 1 ^ 2 * Q * X) ^ m := by
    calc B ^ (2 * m) ≤ (L * (exp 1 * Q) * Real.sqrt (X / Q)) ^ (2 * m) :=
          pow_le_pow_left₀ hB0 hBle _
      _ = (L ^ 2 * exp 1 ^ 2 * Q * X) ^ m := by
          rw [pow_mul]
          congr 1
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hX0 hQ0.le)]
          field_simp
  have hRX : exp 1 ^ 4 * X ≤ R := exp4_X_le hm
  have hQR : Q = R ^ 2 := by rw [hQ, hR, ← pow_mul]; ring_nf
  have hR3 : (2 : ℝ) ^ (32 * m ^ 3) = R ^ m := by rw [hR, ← pow_mul]; ring_nf
  have hR0 : 0 < R := by positivity
  calc B ^ (2 * m) * (4 * (exp 1 * Q) ^ (2 * m) / (Real.sqrt y * Ω))
      ≤ (L ^ 2 * exp 1 ^ 2 * Q * X) ^ m * (4 * (exp 1 * Q) ^ (2 * m) / (Q ^ (4 * m) * Ω)) := by
        gcongr
    _ = 4 * (L ^ 2 * (exp 1 ^ 4 * X) / Q) ^ m / Ω := by
        rw [pow_mul (exp 1 * Q) 2 m, pow_mul Q 4 m, div_pow]
        field_simp
        rw [← mul_pow, ← mul_pow]
        ring_nf
    _ ≤ 4 * (L ^ 2 * R / Q) ^ m / Ω := by gcongr
    _ = 4 * L ^ (2 * m) / ((2 : ℝ) ^ (32 * m ^ 3) * 2 ^ m) := by
        rw [hR3, hQR, ← hΩ, pow_mul L 2 m]
        rw [show L ^ 2 * R / R ^ 2 = L ^ 2 / R by field_simp, div_pow]
        field_simp

/-- The normalized Lebesgue measure on the rank window `(y₀, y₀ + W]` (the rank average). -/
noncomputable def rankMeasure (y₀ W : ℝ) : Measure ℝ :=
  (ENNReal.ofReal W)⁻¹ • volume.restrict (Set.Ioc y₀ (y₀ + W))

lemma rankMeasure_isProbability {y₀ W : ℝ} (hW : 0 < W) :
    IsProbabilityMeasure (rankMeasure y₀ W) := by
  constructor
  rw [rankMeasure, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, add_sub_cancel_left, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hW).ne' ENNReal.ofReal_ne_top

lemma integral_rankMeasure {y₀ W : ℝ} (hW : 0 < W) (f : ℝ → ℝ) :
    ∫ y, f y ∂(rankMeasure y₀ W) = W⁻¹ * ∫ y in y₀..y₀ + W, f y := by
  rw [rankMeasure, integral_smul_measure, intervalIntegral.integral_of_le (by linarith),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hW.le, smul_eq_mul]

/-- Variance at scale `ℓ ≤ 1`: `E_θ[𝓘²] ≤ V₁ ℓ`, `V₁ = 2 + (8/π) K e^{-δm}`. -/
lemma intervalNoise_variance_le_lin {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c) {m : ℕ}
    (hm : 1 ≤ m) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) (hy1 : y₂ - y₁ ≤ 1) :
    ∫ θ, intervalNoise (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) y₁ y₂ θ ^ 2
        ∂(Measure.pi fun _ : primeWindow m => phaseMeasure)
      ≤ (2 + 8 / π * K * Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m))
          * (y₂ - y₁) := by
  refine le_trans (intervalNoise_variance_le hPNT hc hm hy) ?_
  have hK := hPNT.K_nonneg
  have h0 : 0 ≤ y₂ - y₁ := by linarith
  have h1 : (y₂ - y₁) ^ 2 ≤ y₂ - y₁ := by nlinarith
  have h2 : 0 ≤ 8 / π * K * Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m) := by
    positivity
  nlinarith

/-- The second chaining sum (rank-averaging error):
`Σ_j 2^j · 4 (2^{-j})^{2m} E / (C√m (7/8)^j)^{2m} ≤ 8 E/(C² m)^m`. -/
lemma chain_sum_err_le {C E : ℝ} (hC : 0 < C) (hE : 0 ≤ E) {m : ℕ} (hm : 2 ≤ m) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j *
        (4 * (1 / 2 ^ j) ^ (2 * m) * E / (C * Real.sqrt m * (7 / 8) ^ j) ^ (2 * m))
      ≤ 8 * E / (C ^ 2 * m) ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set D := 4 * E / (C ^ 2 * m) ^ m with hD
  have hD0 : 0 ≤ D := by positivity
  have hr : 2 * ((16 : ℝ) / 49) ^ m ≤ 1 / 2 := by
    have : ((16 : ℝ) / 49) ^ m ≤ (16 / 49) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    norm_num at this ⊢
    try linarith
  have hterm : ∀ j : ℕ, (2 : ℝ) ^ j *
      (4 * (1 / 2 ^ j) ^ (2 * m) * E / (C * Real.sqrt m * (7 / 8) ^ j) ^ (2 * m))
        = D * (2 * ((16 : ℝ) / 49) ^ m) ^ j := by
    intro j
    have ha2 : (C * Real.sqrt m * (7 / 8) ^ j) ^ (2 * m)
        = (C ^ 2 * m) ^ m * (((49 : ℝ) / 64) ^ j) ^ m := by
      rw [pow_mul, ← mul_pow]
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt hm'.le, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    have hq : ((1 : ℝ) / 2 ^ j) ^ 2 / ((49 : ℝ) / 64) ^ j = ((16 : ℝ) / 49) ^ j := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm j 2, pow_mul, one_div, ← inv_pow, ← div_pow]
      norm_num
    have e1 : (2 * ((16 : ℝ) / 49) ^ m) ^ j
        = 2 ^ j * ((((1 : ℝ) / 2 ^ j) ^ 2) / ((49 : ℝ) / 64) ^ j) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm m j, pow_mul, hq]
    rw [ha2, e1, hD, pow_mul ((1 : ℝ) / 2 ^ j) 2 m]
    simp only [div_pow, one_pow]
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have h3 : (0 : ℝ) < ((49 : ℝ) / 64) ^ j := by positivity
    field_simp
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  calc D * ∑ j ∈ Finset.range (J + 1), (2 * ((16 : ℝ) / 49) ^ m) ^ j
      ≤ D * ∑ j ∈ Finset.range (J + 1), ((1 : ℝ) / 2) ^ j := by
        gcongr with j
    _ ≤ D * 2 := by gcongr; exact sum_geometric_two_le _
    _ = 8 * E / (C ^ 2 * m) ^ m := by rw [hD]; ring

/-- **Rank-averaged fraction of pruned intervals** (the paper's "the fraction `ε` of pruned
intervals is exponentially small in `m`", now with the maximum over `y', y''` and with the
rank average in place of the uniform-phase average). For `m ≥ 4`, `y ≥ 2^{(8m)^3}`, and rank
positions `y'` in a window of length `√y` (the phases are `θ_p = ω_p y'`), the fraction of
positions at which the unit interval `[x₀, x₀+1]` is pruned at threshold `18 C √m` is at most
`2(2V₁/C²)^m + 8/(2^{32m³} Ω (C²m)^m)`, `V₁ = 2 + (8/π) K e^{-δm}`. -/
theorem rank_prune_max_fraction {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c) {m : ℕ}
    (hm : 4 ≤ m) {C : ℝ} (hC : 0 < C) {y : ℝ} (hy : (2 : ℝ) ^ ((8 * m) ^ 3) ≤ y)
    (y₀ x₀ : ℝ) :
    (rankMeasure y₀ (Real.sqrt y)).real
      {y' | ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
        18 * C * Real.sqrt m < |intervalNoise (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) s t
          (fun p => omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p * y')|}
      ≤ 2 * (2 * (2 + 8 / π * K *
          Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m)) / C ^ 2) ^ m
        + 8 * (1 / ((2 : ℝ) ^ (32 * m ^ 3) * 2 ^ m)) / (C ^ 2 * m) ^ m := by
  set Ω : ℝ := (2 : ℝ) ^ m
  set Q : ℝ := (2 : ℝ) ^ ((8 * m) ^ 2)
  set δ := 8 * c * Real.sqrt (Real.log 2) - Real.log 2
  set V₁ := 2 + 8 / π * K * Real.exp (-δ * m) with hV₁
  set E₀ : ℝ := 1 / ((2 : ℝ) ^ (32 * m ^ 3) * 2 ^ m) with hE₀
  have hK := hPNT.K_nonneg
  have hV₁0 : 0 ≤ V₁ := by positivity
  have hE₀0 : 0 ≤ E₀ := by positivity
  have hm1 : 1 ≤ m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  have hsy0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hy)
  have := rankMeasure_isProbability (y₀ := y₀) hsy0
  set ρ := rankMeasure y₀ (Real.sqrt y)
  set F : ℝ → ℝ → ℝ → ℝ := fun s t y' =>
    intervalNoise Ω Q (primeWindow m) s t (fun p => omega Ω Q p * y') with hF
  set A := ∑ p : primeWindow m, |amp Ω p| with hAdef
  set b := C * Real.sqrt m with hb
  have hb0 : 0 < b := mul_pos hC (Real.sqrt_pos.mpr hm')
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, A / 2 ^ J ≤ b := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (A / b) (by norm_num : (1 : ℝ) < 2)
    refine ⟨J, ?_⟩
    rw [div_lt_iff₀ hb0] at hJ
    rw [div_le_iff₀ (by positivity)]
    linarith
  set a : ℕ → ℝ := fun j => C * Real.sqrt m * (7 / 8) ^ j with ha
  have ha0 : ∀ j, 0 < a j := fun j => by simp only [ha]; positivity
  have hsuma : ∑ j ∈ Finset.range (J + 1), a j ≤ 8 * b := by
    simp only [ha]
    rw [← Finset.mul_sum]
    have := geom_seven_eighths_le (J + 1)
    rw [hb]
    nlinarith
  have hcontF : ∀ s t, Continuous (F s t) := fun s t =>
    (intervalNoise_continuous _ _ _ _ _).comp (continuous_pi fun p => by fun_prop)
  have hint : ∀ j k : ℕ, Integrable (fun y' => F (x₀ + (k : ℝ) / 2 ^ j)
      (x₀ + ((k : ℝ) + 1) / 2 ^ j) y' ^ (2 * m)) ρ := by
    intro j k
    refine Integrable.of_bound (((hcontF _ _).pow _).aestronglyMeasurable)
      ((A * |(x₀ + ((k : ℝ) + 1) / 2 ^ j) - (x₀ + (k : ℝ) / 2 ^ j)|) ^ (2 * m))
      (ae_of_all _ fun y' => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (intervalNoise_lip _ _ _ _ _ _) _
  have hmom : ∀ j ≤ J, ∀ k : ℕ, k < 2 ^ j → ∫ y', F (x₀ + (k : ℝ) / 2 ^ j)
      (x₀ + ((k : ℝ) + 1) / 2 ^ j) y' ^ (2 * m) ∂ρ
      ≤ (Nat.doubleFactorial (2 * m - 1) : ℝ) * (V₁ / 2 ^ j) ^ m
        + 4 * (1 / 2 ^ j) ^ (2 * m) * E₀ := by
    intro j _ k _
    have hle : x₀ + (k : ℝ) / 2 ^ j ≤ x₀ + ((k : ℝ) + 1) / 2 ^ j := by
      have : (0 : ℝ) < 2 ^ j := by positivity
      gcongr
      linarith
    have hlen : (x₀ + ((k : ℝ) + 1) / 2 ^ j) - (x₀ + (k : ℝ) / 2 ^ j) = 1 / 2 ^ j := by ring
    have hlen1 : (x₀ + ((k : ℝ) + 1) / 2 ^ j) - (x₀ + (k : ℝ) / 2 ^ j) ≤ 1 := by
      rw [hlen, div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    rw [integral_rankMeasure hsy0]
    refine le_trans (rank_moment_paper hm1 hy hle y₀) ?_
    have hvar := intervalNoise_variance_le_lin hPNT hc hm1 hle hlen1
    rw [hlen] at hvar
    have h0 : 0 ≤ ∫ θ, intervalNoise (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m)
        (x₀ + (k : ℝ) / 2 ^ j) (x₀ + ((k : ℝ) + 1) / 2 ^ j) θ ^ 2
        ∂(Measure.pi fun _ : primeWindow m => phaseMeasure) :=
      integral_nonneg fun θ => sq_nonneg _
    rw [hlen]
    gcongr
    · rw [show V₁ / 2 ^ j = V₁ * (1 / 2 ^ j) by ring]
      exact hvar
    · rw [hE₀]
      ring_nf
      exact le_rfl
  have hch := chain_probability (ν := ρ) F
    (fun y' s t u => intervalNoise_add Ω Q (primeWindow m) _ s t u)
    (fun y' s t => intervalNoise_lip Ω Q (primeWindow m) _ s t) x₀ m J a ha0 hint
    (fun j => (Nat.doubleFactorial (2 * m - 1) : ℝ) * (V₁ / 2 ^ j) ^ m
      + 4 * (1 / 2 ^ j) ^ (2 * m) * E₀) hmom
  have hthr : 2 * (∑ j ∈ Finset.range (J + 1), a j + A / 2 ^ J) ≤ 18 * C * Real.sqrt m := by
    rw [hb] at hsuma hJ
    linarith
  refine le_trans (measureReal_mono (fun y' hy' => ?_) (measure_ne_top _ _)) (le_trans hch ?_)
  · obtain ⟨s, hs, t, ht, hlt⟩ := hy'
    exact ⟨s, hs, t, ht, lt_of_le_of_lt hthr hlt⟩
  · simp_rw [add_div, mul_add]
    rw [Finset.sum_add_distrib]
    exact add_le_add (chain_sum_le hC hV₁0 hm J) (chain_sum_err_le hC hE₀0 (by omega) J)

end MellinAveraging.PrimeNoise

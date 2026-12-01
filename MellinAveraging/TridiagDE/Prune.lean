import Mathlib
import MellinAveraging.TridiagDE.RankAverage

/-!
# Pruning for the site + bond prime noise (§4.2)

The rank-averaged fraction of positions at which the unit interval `[x₀, x₀+1]` is pruned, for the
Fejér site sum `V₀` (primes `(Q, eQ]`) and bond sum `W₀` (primes `(4Q, 4eQ]`), and the margin step
for the corner's bad set.

* `cosInt`: `∫_s^t Σ_p a_p cos(ω_p r + θ_p) dr` for an arbitrary amplitude vector; polar form
  `cosInt_eq`, additivity, Lipschitz bounds, the uniform-phase moment bound `cosInt_moment_le`.
* `rank_moment_cosIntDE`: rank average of `cosInt^{2m}` on the combined window
  (`rank_average_phasePolyDE`).
* `window_variance_le`: the variance bound `Σ_{Q<p≤eQ} α_p² |ŵ(Ω log(p/Q))|²/2 ≤ 2|I| + …` for an
  arbitrary `Q ≥ 2` (PNT at `Q`); `var_site_le`, `var_bond_le`: the Fejér weights are termwise
  below the old weights (`ampDE_le_amp`), so both site (`Q`) and bond (`4Q`) sums have variance
  `≤ 2|I| + (8/π) K |I|² e^{-δk}`.
* `rank_err_le`: the rank-averaging error is `≤ 4|I|^{2k} 2^{-k}`.
* `rank_prune_cosIntDE`: chaining + Markov, as `PrimeNoise.rank_prune_max_fraction`.
* **`prunedFractionDE_le`**: the pruned fraction (threshold `18 C √k`, site or bond) is
  `≤ 6 · 2^{-k}` for large `k`.
* **`measureReal_cornerBadDE_le`**: the margin step (rank-edge phases at `18(C+1)√k` vs
  continuous phases at `18C√k`).
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.TridiagDE

/-! ### Interval integrals of cosine sums -/

section Generic

variable {ι : Type*} [Fintype ι]

/-- `∫_s^t Σ_p a_p cos(ω_p r + θ_p) dr`. -/
def cosInt (a ω : ι → ℝ) (s t : ℝ) (θ : ι → ℝ) : ℝ :=
  ∫ r in s..t, ∑ p, a p * Real.cos (ω p * r + θ p)

lemma continuous_cosSum (a ω θ : ι → ℝ) :
    Continuous fun r : ℝ => ∑ p, a p * Real.cos (ω p * r + θ p) := by fun_prop

/-- **Exchange of sum and integral**: `cosInt = Σ_p a_p |ŵ(ω_p)| cos(θ_p + arg ŵ(ω_p))`. -/
theorem cosInt_eq (a ω : ι → ℝ) (s t : ℝ) (θ : ι → ℝ) :
    cosInt a ω s t θ = ∑ p, (a p * ‖PrimeNoise.windowTransform s t (ω p)‖) *
      Real.cos (θ p + Complex.arg (PrimeNoise.windowTransform s t (ω p))) := by
  unfold cosInt
  rw [intervalIntegral.integral_finsetSum
    (fun p _ => (by fun_prop : Continuous fun r => a p * Real.cos (ω p * r + θ p))
      |>.intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  set w := ω p
  have e : ∀ r, a p * Real.cos (w * r + θ p)
      = a p * (Real.cos (w * r) * Real.cos (θ p) - Real.sin (w * r) * Real.sin (θ p)) :=
    fun r => by rw [Real.cos_add]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun r => Real.cos (w * r) * Real.cos (θ p)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r => Real.sin (w * r) * Real.sin (θ p)).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  rw [mul_assoc, ← PrimeNoise.polar_cos]
  rfl

lemma cosInt_add (a ω θ : ι → ℝ) (s t u : ℝ) :
    cosInt a ω s u θ = cosInt a ω s t θ + cosInt a ω t u θ := by
  unfold cosInt
  have hc := continuous_cosSum a ω θ
  exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)).symm

lemma cosInt_lip (a ω θ : ι → ℝ) (s t : ℝ) :
    |cosInt a ω s t θ| ≤ (∑ p, |a p|) * |t - s| := by
  unfold cosInt
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => ?_
  rw [Real.norm_eq_abs]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma continuous_cosInt (a ω : ι → ℝ) (s t : ℝ) : Continuous (cosInt a ω s t) := by
  have : cosInt a ω s t = fun θ => ∑ p, (a p * ‖PrimeNoise.windowTransform s t (ω p)‖) *
      Real.cos (θ p + Complex.arg (PrimeNoise.windowTransform s t (ω p))) :=
    funext (cosInt_eq a ω s t)
  rw [this]
  fun_prop

/-- `cosInt` is Lipschitz in the phases. -/
theorem abs_cosInt_sub_le (a ω : ι → ℝ) (s t : ℝ) (θ θ' : ι → ℝ) :
    |cosInt a ω s t θ - cosInt a ω s t θ'| ≤ |t - s| * ∑ p, |a p| * |θ p - θ' p| := by
  unfold cosInt
  rw [← intervalIntegral.integral_sub ((continuous_cosSum a ω θ).intervalIntegrable _ _)
    ((continuous_cosSum a ω θ').intervalIntegrable _ _), ← Real.norm_eq_abs]
  have hb : ∀ r ∈ Set.uIoc s t,
      ‖(∑ p, a p * Real.cos (ω p * r + θ p)) - ∑ p, a p * Real.cos (ω p * r + θ' p)‖ ≤
      ∑ p, |a p| * |θ p - θ' p| := by
    intro r _
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_))
      (abs_nonneg _)
    congr 1
    ring
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq (mul_comm _ _)

/-- **Moment bound** under independent uniform phases:
`E[cosInt^{2m}] ≤ (2m-1)!! (Σ_p (a_p |ŵ(ω_p)|)²/2)^m`. -/
theorem cosInt_moment_le (a ω : ι → ℝ) (s t : ℝ) (m : ℕ) :
    ∫ θ, cosInt a ω s t θ ^ (2 * m) ∂(Measure.pi fun _ : ι => PrimeNoise.phaseMeasure) ≤
      (Nat.doubleFactorial (2 * m - 1) : ℝ) *
        (∑ p, (a p * ‖PrimeNoise.windowTransform s t (ω p)‖) ^ 2 / 2) ^ m := by
  simp_rw [cosInt_eq]
  exact PrimeNoise.moment_bound_phase_sum _ _ m

end Generic

/-! ### The rank average of `cosInt^{2m}` on the combined window -/

lemma continuous_edgePhaseDE (k : ℕ) : Continuous (edgePhaseDE k) := by
  unfold edgePhaseDE
  fun_prop

/-- **Rank average of the `2m`-th moment** on the combined window. -/
theorem rank_moment_cosIntDE {k : ℕ} (hk : 1 ≤ k) (a : primeWindowDE k → ℝ) (s t : ℝ) (m : ℕ)
    {W : ℝ} (hW : 0 < W) (y₀ : ℝ) :
    W⁻¹ * ∫ y' in y₀..y₀ + W, cosInt a (fun p => omegaDE k p) s t (edgePhaseDE k y') ^ (2 * m) ≤
      (Nat.doubleFactorial (2 * m - 1) : ℝ) *
        (∑ p, (a p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖) ^ 2 / 2) ^ m +
      (∑ p, |a p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖|) ^ (2 * m) *
        (4 * (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ (2 * m) / (W * 2 ^ k)) := by
  set β : primeWindowDE k → ℝ :=
    fun p => a p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖ with hβ
  set φ : primeWindowDE k → ℝ :=
    fun p => Complex.arg (PrimeNoise.windowTransform s t (omegaDE k p)) with hφ
  have hpoly : PrimeNoise.IsPhasePoly (primeWindowDE k)
      (fun θ => ((cosInt a (fun p => omegaDE k p) s t θ ^ (2 * m) : ℝ) : ℂ)) (2 * m)
      ((∑ p, |β p|) ^ (2 * m)) := by
    have := (PrimeNoise.IsPhasePoly.cos_sum β φ).pow (2 * m)
    convert this using 1
    · funext θ
      rw [cosInt_eq]
      simp only [hβ, hφ, Complex.ofReal_pow]
    · ring
  obtain ⟨J, T, c, ν, hdeg, hN, hrep⟩ := hpoly
  have hr := rank_average_phasePolyDE hk T c ν hdeg hW y₀
  simp_rw [← hrep] at hr
  rw [intervalIntegral.integral_ofReal, integral_complex_ofReal] at hr
  have hr' : W⁻¹ * (∫ y' in y₀..y₀ + W,
        cosInt a (fun p => omegaDE k p) s t (edgePhaseDE k y') ^ (2 * m)) -
      ∫ θ, cosInt a (fun p => omegaDE k p) s t θ ^ (2 * m)
        ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure) ≤
      (∑ j ∈ T, ‖c j‖) * (4 * (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ (2 * m) / (W * 2 ^ k)) := by
    refine le_trans (le_abs_self _) (le_of_eq_of_le ?_ hr)
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  have herr : (∑ j ∈ T, ‖c j‖) * (4 * (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ (2 * m) /
      (W * 2 ^ k)) ≤ (∑ p, |β p|) ^ (2 * m) *
        (4 * (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ (2 * m) / (W * 2 ^ k)) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have hmom := cosInt_moment_le a (fun p => omegaDE k p) s t m
  linarith

/-! ### The variance of an interval integral, for a general window `(Q, eQ]` -/

/-- **Variance bound for the window `(Q, eQ]`**, any real `Q ≥ 2`, `Ω > 0`:
`Σ_{Q<p≤eQ} α_p² |ŵ(Ω log(p/Q))|²/2 ≤ 2|I| + (8/π) Ω K e^{-c√(log Q)} |I|²`. -/
theorem window_variance_le {K c : ℝ} (hPNT : PrimeNoise.PNTErrorTerm K c) (hc : 0 ≤ c)
    {Ω Q : ℝ} (hΩ0 : 0 < Ω) (hQ2 : 2 ≤ Q) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    ∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc ⌊Q⌋₊ ⌊Real.exp 1 * Q⌋₊),
        PrimeNoise.amp Ω p ^ 2 *
          ‖PrimeNoise.windowTransform y₁ y₂ (Ω * Real.log (p / Q))‖ ^ 2 / 2 ≤
      2 * (y₂ - y₁) + 8 / Real.pi * Ω * K * Real.exp (-c * Real.sqrt (Real.log Q)) *
        (y₂ - y₁) ^ 2 := by
  set L := y₂ - y₁ with hL
  set η := Real.exp (-c * Real.sqrt (Real.log Q)) with hη
  have hL0 : 0 ≤ L := by linarith
  have hK := hPNT.K_nonneg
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
  have key := PrimeNoise.prime_sum_vs_integral hPNT hc hQ2 hHd hH'c hHM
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
  have hint : ∫ s in (0 : ℝ)..1, H s ≤ 2 * Real.pi * L / Ω := by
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
    calc 4 * L / Ω * Real.arctan (Ω * L / 2) ≤ 4 * L / Ω * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (by positivity)
      _ = 2 * Real.pi * L / Ω := by ring
  set PW := Finset.filter Nat.Prime (Finset.Ioc ⌊Q⌋₊ ⌊Real.exp 1 * Q⌋₊)
  have hsum_le : ∑ p ∈ PW, Real.log p / p * H (Real.log (p / Q))
      ≤ 2 * Real.pi * L / Ω + K * η * (3 * (2 * L ^ 2) + 2 * L ^ 2) := by
    have hab := le_abs_self (∑ p ∈ PW, Real.log p / p * H (Real.log (p / Q))
      - ∫ s in (0 : ℝ)..1, H s)
    have hkey : |∑ p ∈ PW, Real.log p / p * H (Real.log (p / Q)) - ∫ s in (0 : ℝ)..1, H s|
        ≤ K * η * (3 * (2 * L ^ 2) + 2 * L ^ 2) := by
      refine le_trans key ?_
      gcongr
    linarith
  calc ∑ p ∈ PW, PrimeNoise.amp Ω p ^ 2 *
        ‖PrimeNoise.windowTransform y₁ y₂ (Ω * Real.log (p / Q))‖ ^ 2 / 2
      ≤ ∑ p ∈ PW, PrimeNoise.amp Ω p ^ 2 * H (Real.log (p / Q)) / 2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        gcongr
        exact PrimeNoise.norm_windowTransform_sq_le y₁ y₂ _
    _ = Ω / Real.pi * ∑ p ∈ PW, Real.log p / p * H (Real.log (p / Q)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [PrimeNoise.amp,
          Real.sq_sqrt (by have := Real.log_natCast_nonneg (p : ℕ); positivity)]
        ring
    _ ≤ Ω / Real.pi * (2 * Real.pi * L / Ω + K * η * (3 * (2 * L ^ 2) + 2 * L ^ 2)) := by
        gcongr
    _ = 2 * L + 8 / Real.pi * Ω * K * η * L ^ 2 := by
        field_simp
        ring

/-! ### Fejér weights and the site and bond variances -/

lemma ampDE_le_amp {k p : ℕ} (hω : 0 ≤ omegaDE k p) : ampDE k p ≤ PrimeNoise.amp (2 ^ k) p := by
  unfold ampDE PrimeNoise.amp
  apply Real.sqrt_le_sqrt
  have h0 : 0 ≤ 2 * (2 : ℝ) ^ k * Real.log p / (Real.pi * p) := by
    have := Real.log_natCast_nonneg p
    positivity
  have h1 : 1 - omegaDE k p / 2 ^ k ≤ 1 := by
    have : 0 ≤ omegaDE k p / 2 ^ k := div_nonneg hω (by positivity)
    linarith
  calc 2 * (2 : ℝ) ^ k * Real.log p / (Real.pi * p) * (1 - omegaDE k p / 2 ^ k)
      ≤ 2 * (2 : ℝ) ^ k * Real.log p / (Real.pi * p) * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

lemma not_mem_primeWindowW_of_mem {k p : ℕ} (hp : p ∈ PrimeNoise.primeWindow k) :
    p ∉ primeWindowW k := by
  intro hW
  obtain ⟨-, -, h2⟩ := PrimeNoise.mem_primeWindow hp
  obtain ⟨-, h1, -⟩ := mem_primeWindowW' hW
  have h1' : (4 : ℝ) * 2 ^ ((8 * k) ^ 2) < p := by exact_mod_cast h1
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  nlinarith

lemma sq_mul_norm_le {a b x : ℝ} (ha : |a| ≤ b) : (a * x) ^ 2 ≤ (b * x) ^ 2 := by
  rw [mul_pow, mul_pow]
  have : a ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- The PNT correction at `Q = 2^{(8k)²}`: `2^k e^{-c√(log Q)} = e^{-δ k}`. -/
lemma two_pow_mul_exp_error (c : ℝ) (k : ℕ) :
    (2 : ℝ) ^ k * Real.exp (-c * Real.sqrt (Real.log ((2 : ℝ) ^ ((8 * k) ^ 2)))) =
      Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * k) := by
  rw [(PrimeNoise.exp_error_at_Q c k).2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma two_le_Q {k : ℕ} (hk : 1 ≤ k) : (2 : ℝ) ≤ 2 ^ ((8 * k) ^ 2) :=
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ ((8 * k) ^ 2) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ (by omega))

/-- **Variance of the site sum**: `Σ_p (α^V_p |ŵ(ω_p)|)²/2 ≤ 2|I| + (8/π) K |I|² e^{-δk}`. -/
theorem var_site_le {K c : ℝ} (hPNT : PrimeNoise.PNTErrorTerm K c) (hc : 0 ≤ c) {k : ℕ}
    (hk : 1 ≤ k) {s t : ℝ} (hst : s ≤ t) :
    ∑ p : primeWindowDE k, (ampV k p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖) ^ 2 / 2 ≤
      2 * (t - s) + 8 / Real.pi * K *
        Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * k) * (t - s) ^ 2 := by
  set Q : ℝ := (2 : ℝ) ^ ((8 * k) ^ 2) with hQ
  have hfloor : ⌊Q⌋₊ = 2 ^ ((8 * k) ^ 2) := by
    rw [hQ, show (2 : ℝ) ^ ((8 * k) ^ 2) = ((2 ^ ((8 * k) ^ 2) : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast]
  have key := window_variance_le hPNT hc (Ω := 2 ^ k) (by positivity) (two_le_Q hk) hst
  rw [hfloor] at key
  change ∑ p ∈ PrimeNoise.primeWindow k, _ ≤ _ at key
  set f : ℕ → ℝ := fun p =>
    (ampV k p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖) ^ 2 / 2 with hf
  have h1 : ∑ p : primeWindowDE k, f p = ∑ p ∈ PrimeNoise.primeWindow k, f p := by
    rw [Finset.sum_coe_sort (primeWindowDE k) f]
    refine (Finset.sum_subset Finset.subset_union_left fun p _ hpS => ?_).symm
    simp [hf, ampV, hpS]
  have h2 : ∀ p ∈ PrimeNoise.primeWindow k, f p ≤ PrimeNoise.amp (2 ^ k) p ^ 2 *
      ‖PrimeNoise.windowTransform s t (2 ^ k * Real.log (p / Q))‖ ^ 2 / 2 := by
    intro p hp
    have hW := not_mem_primeWindowW_of_mem hp
    have hDE : p ∈ primeWindowDE k := Finset.mem_union_left _ hp
    have hω := (omegaDE_nonneg_le hDE).1
    have hωeq : omegaDE k p = 2 ^ k * Real.log (p / Q) := by
      simp [omegaDE, hW, PrimeNoise.omega, hQ]
    have hsq := sq_mul_norm_le (a := ampDE k p) (b := PrimeNoise.amp (2 ^ k) p)
      (x := ‖PrimeNoise.windowTransform s t (omegaDE k p)‖)
      (by rw [abs_of_nonneg (show 0 ≤ ampDE k p from Real.sqrt_nonneg _)]; exact ampDE_le_amp hω)
    simp only [hf, ampV, if_pos hp]
    rw [← hωeq, ← mul_pow]
    linarith
  have hη := two_pow_mul_exp_error c k
  rw [← hQ] at hη
  calc ∑ p : primeWindowDE k, f p = ∑ p ∈ PrimeNoise.primeWindow k, f p := h1
    _ ≤ ∑ p ∈ PrimeNoise.primeWindow k, PrimeNoise.amp (2 ^ k) p ^ 2 *
        ‖PrimeNoise.windowTransform s t (2 ^ k * Real.log (p / Q))‖ ^ 2 / 2 :=
        Finset.sum_le_sum h2
    _ ≤ _ := key
    _ = _ := by rw [← hη]; ring

/-- **Variance of the bond sum** (PNT at `4Q`): `Σ_p (α^W_p |ŵ(ω_p)|)²/2 ≤ 2|I| + (8/π) K |I|²
e^{-δk}`. -/
theorem var_bond_le {K c : ℝ} (hPNT : PrimeNoise.PNTErrorTerm K c) (hc : 0 ≤ c) {k : ℕ}
    (hk : 1 ≤ k) {s t : ℝ} (hst : s ≤ t) :
    ∑ p : primeWindowDE k, (ampW k p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖) ^ 2 / 2 ≤
      2 * (t - s) + 8 / Real.pi * K *
        Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * k) * (t - s) ^ 2 := by
  set Q : ℝ := (2 : ℝ) ^ ((8 * k) ^ 2) with hQ
  have hQ0 : 0 < Q := by positivity
  have hQ42 : (2 : ℝ) ≤ 4 * Q := by have := two_le_Q hk; linarith
  have hfloor : ⌊4 * Q⌋₊ = 4 * 2 ^ ((8 * k) ^ 2) := by
    rw [hQ, show (4 : ℝ) * 2 ^ ((8 * k) ^ 2) = ((4 * 2 ^ ((8 * k) ^ 2) : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast]
  have key := window_variance_le hPNT hc (Ω := 2 ^ k) (by positivity) hQ42 hst
  rw [hfloor, show Real.exp 1 * (4 * Q) = 4 * Real.exp 1 * Q by ring] at key
  change ∑ p ∈ primeWindowW k, _ ≤ _ at key
  set f : ℕ → ℝ := fun p =>
    (ampW k p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖) ^ 2 / 2 with hf
  have h1 : ∑ p : primeWindowDE k, f p = ∑ p ∈ primeWindowW k, f p := by
    rw [Finset.sum_coe_sort (primeWindowDE k) f]
    refine (Finset.sum_subset Finset.subset_union_right fun p _ hpS => ?_).symm
    simp [hf, ampW, hpS]
  have h2 : ∀ p ∈ primeWindowW k, f p ≤ PrimeNoise.amp (2 ^ k) p ^ 2 *
      ‖PrimeNoise.windowTransform s t (2 ^ k * Real.log (p / (4 * Q)))‖ ^ 2 / 2 := by
    intro p hp
    have hDE : p ∈ primeWindowDE k := Finset.mem_union_right _ hp
    have hω := (omegaDE_nonneg_le hDE).1
    have hωeq : omegaDE k p = 2 ^ k * Real.log (p / (4 * Q)) := by
      simp [omegaDE, hp, PrimeNoise.omega, hQ]
    have hsq := sq_mul_norm_le (a := ampDE k p) (b := PrimeNoise.amp (2 ^ k) p)
      (x := ‖PrimeNoise.windowTransform s t (omegaDE k p)‖)
      (by rw [abs_of_nonneg (show 0 ≤ ampDE k p from Real.sqrt_nonneg _)]; exact ampDE_le_amp hω)
    simp only [hf, ampW, if_pos hp]
    rw [← hωeq, ← mul_pow]
    linarith
  have hη := two_pow_mul_exp_error c k
  rw [← hQ] at hη
  have hη' : Real.exp (-c * Real.sqrt (Real.log (4 * Q))) ≤
      Real.exp (-c * Real.sqrt (Real.log Q)) := by
    refine Real.exp_le_exp.mpr ?_
    have : Real.sqrt (Real.log Q) ≤ Real.sqrt (Real.log (4 * Q)) :=
      Real.sqrt_le_sqrt (Real.log_le_log hQ0 (by linarith))
    nlinarith
  have hK := hPNT.K_nonneg
  have hL2 : 0 ≤ (t - s) ^ 2 := sq_nonneg _
  calc ∑ p : primeWindowDE k, f p = ∑ p ∈ primeWindowW k, f p := h1
    _ ≤ ∑ p ∈ primeWindowW k, PrimeNoise.amp (2 ^ k) p ^ 2 *
        ‖PrimeNoise.windowTransform s t (2 ^ k * Real.log (p / (4 * Q)))‖ ^ 2 / 2 :=
        Finset.sum_le_sum h2
    _ ≤ _ := key
    _ ≤ 2 * (t - s) + 8 / Real.pi * 2 ^ k * K * Real.exp (-c * Real.sqrt (Real.log Q)) *
        (t - s) ^ 2 := by gcongr
    _ = _ := by rw [← hη]; ring

/-! ### The size of the rank-averaging error -/

lemma B_small {k : ℕ} (hk : 1 ≤ k) :
    28800 * (2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) ≤ 1 := by
  rw [← mul_div_assoc, div_le_one (by positivity)]
  have hpi : 3 ≤ Real.pi := Real.pi_gt_three.le
  have hk2 : (k : ℝ) ^ 2 ≤ 4 ^ k := by
    have h1 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc (k : ℝ) ^ 2 ≤ (2 ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have h47 : 2 + 45 * (k : ℝ) ^ 2 ≤ 47 * 4 ^ k := by nlinarith
  have h8 : (2 : ℝ) ^ k * 4 ^ k = 2 ^ (3 * k) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf
  have hexp : 22 + 3 * k ≤ (8 * k) ^ 2 := by
    have : (8 * k) ^ 2 = 64 * (k * k) := by ring
    rw [this]
    nlinarith
  have hQ0 : (0 : ℝ) ≤ 2 ^ ((8 * k) ^ 2) := by positivity
  calc 28800 * (2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2))
      ≤ 28800 * (2 * 2 ^ k * (47 * 4 ^ k)) := by gcongr
    _ = 2707200 * (2 ^ k * 4 ^ k) := by ring
    _ ≤ 2 ^ 22 * 2 ^ (3 * k) := by rw [h8]; gcongr; norm_num
    _ = 2 ^ (22 + 3 * k) := by rw [pow_add]
    _ ≤ 2 ^ ((8 * k) ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
    _ ≤ Real.pi * 2 ^ ((8 * k) ^ 2) := by nlinarith

/-- **The rank-averaging error is small**: for `|a_p| ≤ α_p`, `y ≥ 2^{(8k)³}`, `|I| = t - s`,
`(Σ_p |a_p ŵ(ω_p)|)^{2k} · 4(4eQ)^{2k}/(√y Ω) ≤ 4|I|^{2k} 2^{-k}`. -/
lemma rank_err_le {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y)
    (a : primeWindowDE k → ℝ) (ha : ∀ p, |a p| ≤ ampDE k p) {s t : ℝ} (hst : s ≤ t) :
    (∑ p, |a p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖|) ^ (2 * k) *
      (4 * (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ (2 * k) / (Real.sqrt y * 2 ^ k)) ≤
      4 * (t - s) ^ (2 * k) * (1 / 2 ^ k) := by
  set Q : ℝ := 2 ^ ((8 * k) ^ 2) with hQ
  set B : ℝ := 2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) with hB
  set L := t - s with hL
  have hL0 : 0 ≤ L := by linarith
  have hQ0 : 0 < Q := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hBs : 28800 * B ≤ 1 := B_small hk
  have hamp : ∀ p : primeWindowDE k, ampDE k p ≤ Real.sqrt B := fun p => by
    rw [← Real.sqrt_sq (show 0 ≤ ampDE k p from Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (ampDE_sq_le hk p)
  have hterm : ∀ p : primeWindowDE k,
      |a p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖| ≤ Real.sqrt B * L := fun p => by
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul ((ha p).trans (hamp p)) (PrimeNoise.norm_windowTransform_le s t _ hst)
      (norm_nonneg _) (Real.sqrt_nonneg _)
  have hcard := wick_card_primeWindowDE_le k
  have hsum : ∑ p, |a p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖| ≤
      15 * Q * (Real.sqrt B * L) := by
    calc _ ≤ ∑ _p : primeWindowDE k, Real.sqrt B * L := Finset.sum_le_sum fun p _ => hterm p
      _ = ((primeWindowDE k).card : ℝ) * (Real.sqrt B * L) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ 15 * Q * (Real.sqrt B * L) := by gcongr
  have hS0 : 0 ≤ ∑ p, |a p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : (∑ p, |a p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖|) ^ (2 * k) ≤
      (225 * Q ^ 2 * B * L ^ 2) ^ k := by
    calc _ ≤ (15 * Q * (Real.sqrt B * L)) ^ (2 * k) := pow_le_pow_left₀ hS0 hsum _
      _ = (225 * Q ^ 2 * B * L ^ 2) ^ k := by
        rw [pow_mul]
        congr 1
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hB0]
        ring
  have h2 : (4 * Real.exp 1 * Q) ^ (2 * k) ≤ (128 * Q ^ 2) ^ k := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have he : Real.exp 1 ^ 2 ≤ 8 := PrimeNoise.exp_one_sq_le_eight
    have : (4 * Real.exp 1 * Q) ^ 2 = 16 * Real.exp 1 ^ 2 * Q ^ 2 := by ring
    rw [this]
    have hQ2 : 0 ≤ Q ^ 2 := sq_nonneg _
    nlinarith
  have h3 : Q ^ (4 * k) ≤ Real.sqrt y := by
    rw [hQ, ← PrimeNoise.sqrt_y_eq]
    exact Real.sqrt_le_sqrt hy
  have hQ4 : 0 < Q ^ (4 * k) := by positivity
  calc (∑ p, |a p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖|) ^ (2 * k) *
        (4 * (4 * Real.exp 1 * Q) ^ (2 * k) / (Real.sqrt y * 2 ^ k))
      ≤ (225 * Q ^ 2 * B * L ^ 2) ^ k * (4 * (128 * Q ^ 2) ^ k / (Q ^ (4 * k) * 2 ^ k)) := by
        refine mul_le_mul h1 (div_le_div₀ (by positivity) (by linarith) (by positivity)
          (by gcongr)) (by positivity) (by positivity)
    _ = 4 * L ^ (2 * k) * (28800 * B) ^ k / 2 ^ k := by
        have e : (225 * Q ^ 2 * B * L ^ 2) ^ k * (128 * Q ^ 2) ^ k =
            (28800 * B) ^ k * L ^ (2 * k) * Q ^ (4 * k) := by
          rw [← mul_pow, pow_mul L, pow_mul Q, ← mul_pow, ← mul_pow]
          ring_nf
        field_simp
        rw [mul_comm (Q ^ 2) 128, e]
        ring
    _ ≤ 4 * L ^ (2 * k) * 1 / 2 ^ k := by
        gcongr
        exact pow_le_one₀ (by positivity) hBs
    _ = 4 * L ^ (2 * k) * (1 / 2 ^ k) := by ring

/-! ### Chaining: the rank-averaged pruned fraction for one cosine sum -/

/-- **Rank-averaged pruned fraction for a cosine sum on the combined window** (chaining +
Markov with the `2k`-th moment, rank average = uniform-phase average): if `|a_p| ≤ α_p` and the
uniform-phase variance of `∫_s^t` is `≤ V₁ (t - s)` for `t - s ≤ 1`, then the window fraction of
positions at which `[x₀, x₀+1]` is pruned at `18 C √k` is `≤ 2(2V₁/C²)^k + 8 · 2^{-k}/(C²k)^k`. -/
theorem rank_prune_cosIntDE {k : ℕ} (hk : 4 ≤ k) {C : ℝ} (hC : 0 < C) {y : ℝ}
    (hy : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y) (y₀ x₀ : ℝ) (a : primeWindowDE k → ℝ)
    (ha : ∀ p, |a p| ≤ ampDE k p) {V₁ : ℝ} (hV₁0 : 0 ≤ V₁)
    (hvar : ∀ s t : ℝ, s ≤ t → t - s ≤ 1 →
      ∑ p, (a p * ‖PrimeNoise.windowTransform s t (omegaDE k p)‖) ^ 2 / 2 ≤ V₁ * (t - s)) :
    (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real
      {y' | ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
        18 * C * Real.sqrt k < |cosInt a (fun p => omegaDE k p) s t (edgePhaseDE k y')|} ≤
      2 * (2 * V₁ / C ^ 2) ^ k + 8 * (1 / (2 : ℝ) ^ k) / (C ^ 2 * k) ^ k := by
  set E₀ : ℝ := 1 / (2 : ℝ) ^ k with hE₀
  have hE₀0 : 0 ≤ E₀ := by positivity
  have hk1 : 1 ≤ k := by omega
  have hm' : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsy0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hy)
  have := PrimeNoise.rankMeasure_isProbability (y₀ := y₀) hsy0
  set ρ := PrimeNoise.rankMeasure y₀ (Real.sqrt y)
  set F : ℝ → ℝ → ℝ → ℝ := fun s t y' =>
    cosInt a (fun p => omegaDE k p) s t (edgePhaseDE k y') with hF
  set A := ∑ p, |a p| with hAdef
  set b := C * Real.sqrt k with hb
  have hb0 : 0 < b := mul_pos hC (Real.sqrt_pos.mpr hm')
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, A / 2 ^ J ≤ b := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (A / b) (by norm_num : (1 : ℝ) < 2)
    refine ⟨J, ?_⟩
    rw [div_lt_iff₀ hb0] at hJ
    rw [div_le_iff₀ (by positivity)]
    linarith
  set aa : ℕ → ℝ := fun j => C * Real.sqrt k * (7 / 8) ^ j with haa
  have ha0 : ∀ j, 0 < aa j := fun j => by simp only [haa]; positivity
  have hsuma : ∑ j ∈ Finset.range (J + 1), aa j ≤ 8 * b := by
    simp only [haa]
    rw [← Finset.mul_sum]
    have := PrimeNoise.geom_seven_eighths_le (J + 1)
    rw [hb]
    nlinarith
  have hcontF : ∀ s t, Continuous (F s t) := fun s t =>
    (continuous_cosInt _ _ _ _).comp (continuous_edgePhaseDE k)
  have hint : ∀ j kk : ℕ, Integrable (fun y' => F (x₀ + (kk : ℝ) / 2 ^ j)
      (x₀ + ((kk : ℝ) + 1) / 2 ^ j) y' ^ (2 * k)) ρ := by
    intro j kk
    refine Integrable.of_bound (((hcontF _ _).pow _).aestronglyMeasurable)
      ((A * |(x₀ + ((kk : ℝ) + 1) / 2 ^ j) - (x₀ + (kk : ℝ) / 2 ^ j)|) ^ (2 * k))
      (ae_of_all _ fun y' => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (cosInt_lip _ _ _ _ _) _
  have hmom : ∀ j ≤ J, ∀ kk : ℕ, kk < 2 ^ j → ∫ y', F (x₀ + (kk : ℝ) / 2 ^ j)
      (x₀ + ((kk : ℝ) + 1) / 2 ^ j) y' ^ (2 * k) ∂ρ
      ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * (V₁ / 2 ^ j) ^ k
        + 4 * (1 / 2 ^ j) ^ (2 * k) * E₀ := by
    intro j _ kk _
    have hle : x₀ + (kk : ℝ) / 2 ^ j ≤ x₀ + ((kk : ℝ) + 1) / 2 ^ j := by
      have : (0 : ℝ) < 2 ^ j := by positivity
      gcongr
      linarith
    have hlen : (x₀ + ((kk : ℝ) + 1) / 2 ^ j) - (x₀ + (kk : ℝ) / 2 ^ j) = 1 / 2 ^ j := by ring
    have hlen1 : (x₀ + ((kk : ℝ) + 1) / 2 ^ j) - (x₀ + (kk : ℝ) / 2 ^ j) ≤ 1 := by
      rw [hlen, div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    rw [PrimeNoise.integral_rankMeasure hsy0]
    refine le_trans (rank_moment_cosIntDE hk1 a _ _ k hsy0 y₀) ?_
    have hvar' := hvar _ _ hle hlen1
    have herr := rank_err_le hk1 hy a ha hle
    rw [hlen] at hvar' herr
    gcongr
    rw [show V₁ / 2 ^ j = V₁ * (1 / 2 ^ j) by ring]
    exact hvar'
  have hch := PrimeNoise.chain_probability (ν := ρ) F
    (fun y' s t u => cosInt_add _ _ _ s t u)
    (fun y' s t => cosInt_lip _ _ _ s t) x₀ k J aa ha0 hint
    (fun j => (Nat.doubleFactorial (2 * k - 1) : ℝ) * (V₁ / 2 ^ j) ^ k
      + 4 * (1 / 2 ^ j) ^ (2 * k) * E₀) hmom
  have hthr : 2 * (∑ j ∈ Finset.range (J + 1), aa j + A / 2 ^ J) ≤ 18 * C * Real.sqrt k := by
    rw [hb] at hsuma hJ
    linarith
  refine le_trans (measureReal_mono (fun y' hy' => ?_) (measure_ne_top _ _)) (le_trans hch ?_)
  · obtain ⟨s, hs, t, ht, hlt⟩ := hy'
    exact ⟨s, hs, t, ht, lt_of_le_of_lt hthr hlt⟩
  · simp_rw [add_div, mul_add]
    rw [Finset.sum_add_distrib]
    exact add_le_add (PrimeNoise.chain_sum_le hC hV₁0 hk J)
      (PrimeNoise.chain_sum_err_le hC hE₀0 (by omega) J)

/-! ### The pruned fraction of the site + bond window -/

/-- The rank-averaged fraction of positions `y'` in the window `(y₀, y₀ + √y]` at which the unit
interval `[x₀, x₀+1]` is pruned at threshold `18 C √k` for the site sum or for the bond sum
(continuous phases `θ_p = ω_p y'`). -/
def prunedFractionDE (k : ℕ) (C y y₀ x₀ : ℝ) : ℝ :=
  (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real {y' | ∃ s ∈ Set.Icc x₀ (x₀ + 1),
    ∃ t ∈ Set.Icc x₀ (x₀ + 1),
    18 * C * Real.sqrt k < |∫ r in s..t, noiseV k (edgePhaseDE k y') r| ∨
    18 * C * Real.sqrt k < |∫ r in s..t, noiseW k (edgePhaseDE k y') r|}

lemma integral_noiseV_eq (k : ℕ) (θ : primeWindowDE k → ℝ) (s t : ℝ) :
    ∫ r in s..t, noiseV k θ r = cosInt (fun p : primeWindowDE k => ampV k p) (fun p => omegaDE k p) s t θ := rfl

lemma integral_noiseW_eq (k : ℕ) (θ : primeWindowDE k → ℝ) (s t : ℝ) :
    ∫ r in s..t, noiseW k θ r = cosInt (fun p : primeWindowDE k => ampW k p) (fun p => omegaDE k p) s t θ := rfl

lemma abs_ampV_le' (k p : ℕ) : |ampV k p| ≤ ampDE k p := by
  have h0 : 0 ≤ ampDE k p := Real.sqrt_nonneg _
  unfold ampV
  split_ifs
  · rw [abs_of_nonneg h0]
  · simpa using h0

lemma abs_ampW_le' (k p : ℕ) : |ampW k p| ≤ ampDE k p := by
  have h0 : 0 ≤ ampDE k p := Real.sqrt_nonneg _
  unfold ampW
  split_ifs
  · rw [abs_of_nonneg h0]
  · simpa using h0

/-- **The pruned fraction, explicit form**: for `k ≥ 4`, `C² ≥ 32`, `k` large enough that the PNT
correction `(8/π) K e^{-δk}` is `≤ 2`, and `y ≥ 2^{(8k)³}`, the pruned fraction is
`≤ 6 · 2^{-k}`. -/
theorem prunedFractionDE_le_of {K : ℝ} (hPNT : PrimeNoise.PNTErrorTerm K (1 / 5)) {C : ℝ}
    (hC : 0 < C) (hC32 : 32 ≤ C ^ 2) {k : ℕ} (hk : 4 ≤ k)
    (hkK : 8 / Real.pi * K *
      Real.exp (-(8 * (1 / 5 : ℝ) * Real.sqrt (Real.log 2) - Real.log 2) * k) ≤ 2)
    {y : ℝ} (hy : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y) (y₀ x₀ : ℝ) :
    prunedFractionDE k C y y₀ x₀ ≤ 6 * (2 : ℝ) ^ (-(k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hK := hPNT.K_nonneg
  set V₁ := 2 + 8 / Real.pi * K *
    Real.exp (-(8 * (1 / 5 : ℝ) * Real.sqrt (Real.log 2) - Real.log 2) * k) with hV₁
  have hV₁0 : 0 ≤ V₁ := by positivity
  have hcorr0 : 0 ≤ 8 / Real.pi * K *
      Real.exp (-(8 * (1 / 5 : ℝ) * Real.sqrt (Real.log 2) - Real.log 2) * k) := by positivity
  have hlin : ∀ s t : ℝ, s ≤ t → t - s ≤ 1 →
      2 * (t - s) + 8 / Real.pi * K *
        Real.exp (-(8 * (1 / 5 : ℝ) * Real.sqrt (Real.log 2) - Real.log 2) * k) * (t - s) ^ 2 ≤
      V₁ * (t - s) := by
    intro s t hst h1
    have h0 : 0 ≤ t - s := by linarith
    have h2 : (t - s) ^ 2 ≤ t - s := by nlinarith
    rw [hV₁]
    nlinarith
  have hV := rank_prune_cosIntDE hk hC hy y₀ x₀ (fun p => ampV k p) (fun p => abs_ampV_le' k p)
    hV₁0 (fun s t hst h1 => (var_site_le hPNT (by norm_num) hk1 hst).trans (hlin s t hst h1))
  have hW := rank_prune_cosIntDE hk hC hy y₀ x₀ (fun p => ampW k p) (fun p => abs_ampW_le' k p)
    hV₁0 (fun s t hst h1 => (var_bond_le hPNT (by norm_num) hk1 hst).trans (hlin s t hst h1))
  -- numerics
  have hV4 : V₁ ≤ 4 := by rw [hV₁]; linarith
  have hr : 2 * V₁ / C ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hr0 : 0 ≤ 2 * V₁ / C ^ 2 := by positivity
  have h1 : 2 * (2 * V₁ / C ^ 2) ^ k ≤ 2 * (1 / 2 : ℝ) ^ k := by gcongr
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hCk : 8 ≤ C ^ 2 * k := by nlinarith
  have hpowCk : 8 ≤ (C ^ 2 * k) ^ k :=
    le_trans hCk (le_self_pow₀ (by linarith) (by omega))
  have h2 : 8 * (1 / (2 : ℝ) ^ k) / (C ^ 2 * k) ^ k ≤ (1 / 2 : ℝ) ^ k := by
    rw [div_le_iff₀ (by positivity), one_div_pow]
    have : (0 : ℝ) < 1 / 2 ^ k := by positivity
    nlinarith
  have hbound : ∀ z : ℝ, z ≤ 2 * (2 * V₁ / C ^ 2) ^ k + 8 * (1 / (2 : ℝ) ^ k) / (C ^ 2 * k) ^ k →
      z ≤ 3 * (1 / 2 : ℝ) ^ k := fun z hz => by linarith
  have h2k : (2 : ℝ) ^ (-(k : ℝ)) = (1 / 2) ^ k := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [h2k]
  unfold prunedFractionDE
  simp_rw [integral_noiseV_eq, integral_noiseW_eq]
  have hsy0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hy)
  have := PrimeNoise.rankMeasure_isProbability (y₀ := y₀) hsy0
  set ρ := PrimeNoise.rankMeasure y₀ (Real.sqrt y)
  have hsub : {y' | ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
      18 * C * Real.sqrt k <
        |cosInt (fun p : primeWindowDE k => ampV k p) (fun p => omegaDE k p) s t (edgePhaseDE k y')| ∨
      18 * C * Real.sqrt k <
        |cosInt (fun p : primeWindowDE k => ampW k p) (fun p => omegaDE k p) s t (edgePhaseDE k y')|} ⊆
      {y' | ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
        18 * C * Real.sqrt k <
          |cosInt (fun p : primeWindowDE k => ampV k p) (fun p => omegaDE k p) s t (edgePhaseDE k y')|} ∪
      {y' | ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
        18 * C * Real.sqrt k <
          |cosInt (fun p : primeWindowDE k => ampW k p) (fun p => omegaDE k p) s t (edgePhaseDE k y')|} := by
    rintro y' ⟨s, hs, t, ht, h | h⟩
    · exact Or.inl ⟨s, hs, t, ht, h⟩
    · exact Or.inr ⟨s, hs, t, ht, h⟩
  calc _ ≤ ρ.real _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 3 * (1 / 2 : ℝ) ^ k + 3 * (1 / 2 : ℝ) ^ k := add_le_add (hbound _ hV) (hbound _ hW)
    _ = 6 * (1 / 2 : ℝ) ^ k := by ring

/-- **Pruned fractions for the site + bond window** (`Literature.PNTExplicitExponent`): for
`C² ≥ 32` there is `k₀` such that for `k ≥ k₀` and `y ≥ 2^{(8k)³}` the rank-averaged fraction of
positions at which a unit interval is pruned (site or bond sum, threshold `18 C √k`) is
`≤ 6 · 2^{-k}`. -/
theorem prunedFractionDE_le (hPNT : Literature.PNTExplicitExponent) {C : ℝ} (hC : 0 < C)
    (hC32 : 32 ≤ C ^ 2) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ y : ℝ, (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y → ∀ y₀ x₀ : ℝ,
      prunedFractionDE k C y y₀ x₀ ≤ 6 * (2 : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨K, hK⟩ := hPNT
  have hK' : PrimeNoise.PNTErrorTerm K (1 / 5) := hK
  obtain ⟨k₁, hk₁⟩ := MellinAveraging.exists_pnt_correction_le K
  refine ⟨max k₁ 4, fun k hk y hy y₀ x₀ => ?_⟩
  exact prunedFractionDE_le_of hK' hC hC32 (le_of_max_le_right hk)
    (hk₁ k (le_of_max_le_left hk)) hy y₀ x₀

/-! ### The margin step for the corner's bad set -/

/-- Window positions whose rank has a bad edge interval `[x₀, x₀+1]`, `x₀ ∈ xs`, for the site or
the bond sum, at the corner threshold `18 (C+1) √k`, at the phases of the rank edge. -/
def cornerBadDE (k : ℕ) (C : ℝ) (xs : Finset ℝ) : Set ℝ :=
  {x | ∃ x₀ ∈ xs, ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
    18 * (C + 1) * Real.sqrt k <
      |∫ r in s..t, noiseV k (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x))) r| ∨
    18 * (C + 1) * Real.sqrt k <
      |∫ r in s..t, noiseW k (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x))) r|}

/-- `cornerBadDE` is a preimage under the measurable `edgeRank`. -/
theorem measurableSet_cornerBadDE (k : ℕ) (C : ℝ) (xs : Finset ℝ) :
    MeasurableSet (cornerBadDE k C xs) := by
  have h : cornerBadDE k C xs = EdgeWindow.edgeRank ⁻¹' {L : ℕ | ∃ x₀ ∈ xs,
      ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
      18 * (C + 1) * Real.sqrt k <
        |∫ r in s..t, noiseV k (edgePhaseDE k (EdgeWindow.rankEdge L)) r| ∨
      18 * (C + 1) * Real.sqrt k <
        |∫ r in s..t, noiseW k (edgePhaseDE k (EdgeWindow.rankEdge L)) r|} := rfl
  rw [h]
  exact EdgeWindow.measurable_edgeRank (Set.to_countable _).measurableSet

/-- On the combined window, `α_p ≤ 1`. -/
lemma ampDE_le_one {k : ℕ} (hk : 1 ≤ k) (p : primeWindowDE k) : ampDE k p ≤ 1 := by
  have h := ampDE_sq_le hk p
  have hB := B_small hk
  have h0 : 0 ≤ ampDE k p := Real.sqrt_nonneg _
  have hB0 : 0 ≤ 2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) := by
    positivity
  nlinarith

/-- **Margin**: at a position `x` of the rank window, `∫_s^t` of a cosine sum with amplitudes
`|a_p| ≤ α_p` over an interval of length `≤ 1` changes by at most `18 √k` between the phases of
the rank edge and the phases of `x`. -/
theorem cosInt_margin {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx3 : 3 ≤ x)
    (hxk : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * x / 3) (a : primeWindowDE k → ℝ)
    (ha : ∀ p, |a p| ≤ ampDE k p) {s t : ℝ} (hst : |t - s| ≤ 1) :
    |cosInt a (fun p => omegaDE k p) s t
        (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x))) -
      cosInt a (fun p => omegaDE k p) s t (edgePhaseDE k x)| ≤ 18 * Real.sqrt k := by
  obtain ⟨hlo, hhi⟩ := EdgeWindow.rankEdge_edgeRank_sub_le hx3
  have hu0 : 0 < 2 * x / 3 := by linarith
  set D : ℝ := 2 * (2 * x / 3) ^ (-(1 : ℝ) / 2) with hD
  have hD0 : 0 ≤ D := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  have hterm : ∀ p : primeWindowDE k, |a p| *
      |edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)) p - edgePhaseDE k x p| ≤
      1 * (2 ^ k * D) := by
    intro p
    have ha1 : |a p| ≤ 1 := (ha p).trans (ampDE_le_one hk p)
    obtain ⟨hω0, hω1⟩ := omegaDE_nonneg_le p.2
    unfold edgePhaseDE
    rw [← mul_sub, abs_mul, abs_of_nonneg hω0, abs_of_nonneg hlo]
    exact mul_le_mul ha1 (mul_le_mul hω1 hhi hlo (by positivity)) (mul_nonneg hω0 hlo)
      zero_le_one
  have hsum : ∑ p : primeWindowDE k, |a p| *
      |edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)) p - edgePhaseDE k x p| ≤
      ((primeWindowDE k).card : ℝ) * (1 * (2 ^ k * D)) := by
    calc _ ≤ ∑ _p : primeWindowDE k, (1 : ℝ) * (2 ^ k * D) :=
          Finset.sum_le_sum fun p _ => hterm p
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hcard := wick_card_primeWindowDE_le k
  have hexp : 2 * (8 * k) ^ 2 + 2 * k + 10 ≤ (8 * k) ^ 3 - 2 := by
    have e2 : (8 * k) ^ 2 = 64 * k ^ 2 := by ring
    have e3 : (8 * k) ^ 3 = 512 * k ^ 3 := by ring
    have h1 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
    have h2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    have h3 : 1 ≤ k := hk
    rw [e2, e3]
    generalize k ^ 2 = a at h1 h2 ⊢
    generalize k ^ 3 = b at h1 h2 ⊢
    omega
  have hnat : (15 * 2 ^ ((8 * k) ^ 2) * 2 ^ k * 2) ^ 2 ≤ 2 ^ ((8 * k) ^ 3 - 2) := by
    calc (15 * 2 ^ ((8 * k) ^ 2) * 2 ^ k * 2) ^ 2
          = 900 * 2 ^ (2 * (8 * k) ^ 2 + 2 * k) := by ring
      _ ≤ 1024 * 2 ^ (2 * (8 * k) ^ 2 + 2 * k) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (2 * (8 * k) ^ 2 + 2 * k + 10) := by ring
      _ ≤ 2 ^ ((8 * k) ^ 3 - 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have hreal : ((15 : ℝ) * 2 ^ ((8 * k) ^ 2) * 2 ^ k * 2) ^ 2 ≤ 2 * x / 3 := by
    have h' : ((15 : ℝ) * 2 ^ ((8 * k) ^ 2) * 2 ^ k * 2) ^ 2 ≤ 2 ^ ((8 * k) ^ 3 - 2) := by
      exact_mod_cast hnat
    exact h'.trans hxk
  have hsq : (15 : ℝ) * 2 ^ ((8 * k) ^ 2) * 2 ^ k * 2 ≤ Real.sqrt (2 * x / 3) :=
    Real.le_sqrt_of_sq_le hreal
  have hs0 : 0 < Real.sqrt (2 * x / 3) := Real.sqrt_pos.mpr hu0
  have hD' : D = 2 * (Real.sqrt (2 * x / 3))⁻¹ := by
    rw [hD, neg_div, Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
  have hnum : 15 * (2 : ℝ) ^ ((8 * k) ^ 2) * (1 * (2 ^ k * D)) ≤ 1 := by
    rw [hD', show 15 * (2 : ℝ) ^ ((8 * k) ^ 2) * (1 * (2 ^ k * (2 * (Real.sqrt (2 * x / 3))⁻¹))) =
        (15 * 2 ^ ((8 * k) ^ 2) * 2 ^ k * 2) / Real.sqrt (2 * x / 3) by ring, div_le_one hs0]
    exact hsq
  have h18 : (1 : ℝ) ≤ 18 * Real.sqrt k := by
    have : (1 : ℝ) ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
    linarith
  have hS0 : 0 ≤ ∑ p : primeWindowDE k, |a p| *
      |edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)) p - edgePhaseDE k x p| :=
    Finset.sum_nonneg fun p _ => by positivity
  calc _ ≤ |t - s| * ∑ p : primeWindowDE k, |a p| *
        |edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x)) p - edgePhaseDE k x p| :=
        abs_cosInt_sub_le _ _ _ _ _ _
    _ ≤ 1 * (15 * (2 : ℝ) ^ ((8 * k) ^ 2) * (1 * (2 ^ k * D))) := by
        refine mul_le_mul hst (hsum.trans ?_) hS0 zero_le_one
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 1 := by rw [one_mul]; exact hnum
    _ ≤ 18 * Real.sqrt k := h18

/-- **The bad ranks of the corner are pruned** (site + bond): the window fraction of the positions
whose rank has a bad edge interval at threshold `18 (C+1) √k` (phases of the rank edge, site or
bond sum) is at most the sum of the pruned fractions at threshold `18 C √k` (continuous
phases). -/
theorem measureReal_cornerBadDE_le {k : ℕ} (hk : 1 ≤ k) {C y y₀ : ℝ} (hy : 0 < y)
    (hy₀ : 3 ≤ y₀) (hy₀k : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * y₀ / 3) (xs : Finset ℝ) :
    (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (cornerBadDE k C xs) ≤
      ∑ x₀ ∈ xs, prunedFractionDE k C y y₀ x₀ := by
  have : IsProbabilityMeasure (PrimeNoise.rankMeasure y₀ (Real.sqrt y)) :=
    PrimeNoise.rankMeasure_isProbability (Real.sqrt_pos.mpr hy)
  let E : ℝ → Set ℝ := fun x₀ => {y' | ∃ s ∈ Set.Icc x₀ (x₀ + 1), ∃ t ∈ Set.Icc x₀ (x₀ + 1),
    18 * C * Real.sqrt k < |∫ r in s..t, noiseV k (edgePhaseDE k y') r| ∨
    18 * C * Real.sqrt k < |∫ r in s..t, noiseW k (edgePhaseDE k y') r|}
  have hsub : cornerBadDE k C xs ⊆
      (⋃ x₀ ∈ xs, E x₀) ∪ (Set.Ioc y₀ (y₀ + Real.sqrt y))ᶜ := by
    intro x hx
    by_cases hxw : x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y)
    · left
      obtain ⟨x₀, hx₀, s, hs, t, ht, hbad⟩ := hx
      rw [Set.mem_iUnion₂]
      refine ⟨x₀, hx₀, s, hs, t, ht, ?_⟩
      have hx3 : 3 ≤ x := by linarith [hxw.1]
      have hxk : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * x / 3 := by linarith [hxw.1]
      have hst : |t - s| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      have hsq : 18 * (C + 1) * Real.sqrt k = 18 * C * Real.sqrt k + 18 * Real.sqrt k := by ring
      rw [integral_noiseV_eq, integral_noiseW_eq] at hbad
      change 18 * C * Real.sqrt k <
          |cosInt (fun p : primeWindowDE k => ampV k p) (fun p => omegaDE k p) s t
            (edgePhaseDE k x)| ∨
        18 * C * Real.sqrt k <
          |cosInt (fun p : primeWindowDE k => ampW k p) (fun p => omegaDE k p) s t
            (edgePhaseDE k x)|
      rcases hbad with h | h
      · left
        have hm := cosInt_margin hk hx3 hxk (fun p : primeWindowDE k => ampV k p)
          (fun p => abs_ampV_le' k p) hst
        have key := abs_sub_abs_le_abs_sub
          (cosInt (fun p : primeWindowDE k => ampV k p) (fun p => omegaDE k p) s t
            (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x))))
          (cosInt (fun p : primeWindowDE k => ampV k p) (fun p => omegaDE k p) s t
            (edgePhaseDE k x))
        linarith
      · right
        have hm := cosInt_margin hk hx3 hxk (fun p : primeWindowDE k => ampW k p)
          (fun p => abs_ampW_le' k p) hst
        have key := abs_sub_abs_le_abs_sub
          (cosInt (fun p : primeWindowDE k => ampW k p) (fun p => omegaDE k p) s t
            (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank x))))
          (cosInt (fun p : primeWindowDE k => ampW k p) (fun p => omegaDE k p) s t
            (edgePhaseDE k x))
        linarith
    · right; exact hxw
  calc (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (cornerBadDE k C xs)
        ≤ (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real
            ((⋃ x₀ ∈ xs, E x₀) ∪ (Set.Ioc y₀ (y₀ + Real.sqrt y))ᶜ) := measureReal_mono hsub
    _ ≤ (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (⋃ x₀ ∈ xs, E x₀) +
          (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (Set.Ioc y₀ (y₀ + Real.sqrt y))ᶜ :=
        measureReal_union_le _ _
    _ = (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (⋃ x₀ ∈ xs, E x₀) := by
        rw [CornerPhase.rankMeasure_compl_window, add_zero]
    _ ≤ ∑ x₀ ∈ xs, (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (E x₀) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ x₀ ∈ xs, prunedFractionDE k C y y₀ x₀ := rfl

end MellinAveraging.TridiagDE

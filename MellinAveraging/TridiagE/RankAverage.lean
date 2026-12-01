import Mathlib
import MellinAveraging.TridiagE.Wick
import MellinAveraging.TridiagDE.RankAverage

/-!
# Rank averaging for the §4.1 matrix with `Ω = e^m` (shadowing `TridiagDE.RankAverage`)

The frequencies are `ω_p = Ω log(p/Q_p)` with `Ω = e^k`; a product of phase factors has frequency
`Ω (log N - log N')` with the same integers `N, N'` as for `Ω = 2^k` (`numerDE`), so the gap is
`|Σ ν_p ω_p| ≥ e^k (4eQ)^{-d}/2 ≥ 2^k (4eQ)^{-d}/2` (`freqDE_gap`, same statement as before) and
`rank_average_phasePolyDE`, `stairErrDE_le` keep their form; the Lipschitz constants along the
ray (`abs_freqDE_le`, `norm_stairDE_sub_le`, `stairErrDE`) carry `Ω = e^k`.
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.TridiagE

open MellinAveraging.TridiagDE

lemma omegaDE_eq (k p : ℕ) (hp : 0 < p) :
    omegaDE k p = Real.exp 1 ^ k * (Real.log p - (qExp k p : ℝ) * Real.log 2) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold omegaDE qExp PrimeNoise.omega
  split_ifs
  · rw [Real.log_div hp' (by positivity),
      show (4 : ℝ) * 2 ^ ((8 * k) ^ 2) = 2 ^ ((8 * k) ^ 2 + 2) by ring, Real.log_pow]
  · rw [Real.log_div hp' (by positivity), Real.log_pow]


/-- The frequency `Σ_p ν_p ω_p` of a product of phase factors on the combined window. -/
def freqDE (k : ℕ) (ν : ℕ → ℤ) : ℝ := ∑ p ∈ primeWindowDE k, (ν p : ℝ) * omegaDE k p

lemma freqDE_eq (k : ℕ) (ν : ℕ → ℤ) :
    freqDE k ν = Real.exp 1 ^ k * (Real.log (numerDE k (primeWindowDE k) ν) -
      Real.log (numerDE k (primeWindowDE k) fun p => -ν p)) := by
  have hpos : ∀ p ∈ primeWindowDE k, 0 < p := fun p hp => (mem_primeWindowDE' hp).1.pos
  rw [← sum_log_eq_log_sub k hpos, Finset.mul_sum]
  unfold freqDE
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [omegaDE_eq k p (hpos p hp)]
  ring


/-- **Frequency gap on the combined window**: if some `ν_q ≠ 0` and `Σ|ν_p| ≤ d`, then
`|Σ ν_p ω_p| ≥ Ω (4eQ)^{-d}/2`. -/
theorem freqDE_gap {k : ℕ} (hk : 1 ≤ k) {ν : ℕ → ℤ} (hν : ∃ q ∈ primeWindowDE k, ν q ≠ 0) {d : ℕ}
    (hd : ∑ p ∈ primeWindowDE k, (ν p).natAbs ≤ d) :
    freqDE k ν ≠ 0 ∧
      2 ^ k * (((4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) : ℝ) ^ d)⁻¹ / 2 ≤ |freqDE k ν| := by
  set P : ℝ := 4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) with hPdef
  have hP : 1 ≤ P := by
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : (1 : ℝ) ≤ 2 ^ ((8 * k) ^ 2) := one_le_pow₀ (by norm_num)
    rw [hPdef]
    nlinarith
  have hS := fun p hp => (mem_primeWindowDE' (k := k) (p := p) hp).1
  have hSP : ∀ p ∈ primeWindowDE k, (p : ℝ) ≤ P := fun p hp => (mem_primeWindowDE' hp).2.2
  have hQP : ∀ p ∈ primeWindowDE k, (2 : ℝ) ^ qExp k p ≤ P := fun p _ => two_pow_qExp_le k p
  have hN := numerDE_le k hP hSP hQP hd
  have hN' := numerDE_le k hP hSP hQP (ν := fun p => -ν p) (d := d) (by simpa using hd)
  have hne : numerDE k (primeWindowDE k) ν ≠ numerDE k (primeWindowDE k) fun p => -ν p := by
    intro h
    obtain ⟨q, hq, hq0⟩ := hν
    exact hq0 (eq_zero_of_numerDE_eq k hS (two_not_mem_primeWindowDE hk) h q hq)
  have hpos : ∀ ν', 0 < numerDE k (primeWindowDE k) ν' := fun ν' =>
    Nat.mul_pos (Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _) (by positivity)
  have hgap := PrimeNoise.log_gap (hpos ν) (hpos _) hne hN hN'
  have hhalf := PrimeNoise.half_le_log_one_add (t := (P ^ d)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hP))
  have hΩ : (0 : ℝ) < Real.exp 1 ^ k := by positivity
  have h2e : (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := two_pow_le_ePow k
  rw [freqDE_eq, abs_mul, abs_of_pos hΩ]
  refine ⟨?_, ?_⟩
  · intro h0
    have := (mul_eq_zero.mp h0).resolve_left hΩ.ne'
    have h3 : |Real.log (numerDE k (primeWindowDE k) ν) -
        Real.log (numerDE k (primeWindowDE k) fun p => -ν p)| = 0 := by rw [this, abs_zero]
    have : 0 < (P ^ d)⁻¹ / 2 := by positivity
    linarith
  · rw [mul_div_assoc]
    exact mul_le_mul h2e (hhalf.trans hgap) (by positivity) hΩ.le


lemma phase_at_rankDE (k : ℕ) (ν : ℕ → ℤ) (y : ℝ) :
    ∑ p : primeWindowDE k, (ν p : ℝ) * edgePhaseDE k y p = freqDE k ν * y := by
  unfold edgePhaseDE freqDE
  rw [Finset.sum_mul, ← Finset.sum_coe_sort (primeWindowDE k)]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **Rank average = uniform-phase average for the site + bond window**: for a polynomial of
degree `≤ d` in the phase factors and a window of length `W > 0`, the average of `P(ω y')` over
`y' ∈ (y₀, y₀ + W]` differs from the uniform-phase average by at most
`(Σ_j |c_j|) 4(4eQ)^d/(WΩ)`, `Ω = 2^k`, `Q = 2^{(8k)²}`. -/
theorem rank_average_phasePolyDE {k : ℕ} (hk : 1 ≤ k) {J : Type*} (T : Finset J) (c : J → ℂ)
    (ν : J → ℕ → ℤ) {d : ℕ} (hdeg : ∀ j ∈ T, ∑ p ∈ primeWindowDE k, (ν j p).natAbs ≤ d)
    {W : ℝ} (hW : 0 < W) (y₀ : ℝ) :
    ‖(W : ℂ)⁻¹ * (∫ y' in y₀..y₀ + W,
        PrimeNoise.phasePoly (S := primeWindowDE k) T c ν (edgePhaseDE k y')) -
      ∫ θ, PrimeNoise.phasePoly (S := primeWindowDE k) T c ν θ
        ∂(Measure.pi fun _ => PrimeNoise.phaseMeasure)‖ ≤
      (∑ j ∈ T, ‖c j‖) * (4 * (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d / (W * 2 ^ k)) := by
  set S := primeWindowDE k
  set Ω : ℝ := (2 : ℝ) ^ k with hΩdef
  have hΩ : 0 < Ω := by positivity
  set P : ℝ := 4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) with hPdef
  set ε := 4 * P ^ d / (W * Ω) with hε
  have hrank : ∀ y' : ℝ, PrimeNoise.phasePoly (S := S) T c ν (edgePhaseDE k y')
      = ∑ j ∈ T, c j * Complex.exp (Complex.I * freqDE k (ν j) * y') := by
    intro y'
    unfold PrimeNoise.phasePoly
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [phase_at_rankDE]
    push_cast
    ring_nf
  set A : J → ℂ := fun j => (W : ℂ)⁻¹ *
    ∫ y' in y₀..y₀ + W, Complex.exp (Complex.I * freqDE k (ν j) * y') with hAdef
  have hA : (W : ℂ)⁻¹ * ∫ y' in y₀..y₀ + W,
      PrimeNoise.phasePoly (S := S) T c ν (edgePhaseDE k y') = ∑ j ∈ T, c j * A j := by
    simp_rw [hrank]
    rw [intervalIntegral.integral_finsetSum
      (fun j _ => (by fun_prop : Continuous fun y' : ℝ =>
        c j * Complex.exp (Complex.I * freqDE k (ν j) * y')).intervalIntegrable _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, hAdef]
    ring
  set E : J → ℂ := fun j => if ∀ p ∈ S, ν j p = 0 then 1 else 0 with hEdef
  have hE : ∫ θ, PrimeNoise.phasePoly (S := S) T c ν θ
      ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure) = ∑ j ∈ T, c j * E j := by
    unfold PrimeNoise.phasePoly
    rw [integral_finsetSum _ (fun j _ => ?_)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, PrimeNoise.expect_exp_character]
    · refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ‖c j‖
        (ae_of_all _ fun θ => ?_)
      rw [norm_mul, Complex.norm_exp]
      simp
  rw [hA, hE, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
  rw [← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases h0 : ∀ p ∈ S, ν j p = 0
  · have hf : freqDE k (ν j) = 0 :=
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
    obtain ⟨hne, hgap⟩ := freqDE_gap hk hq (hdeg j hj)
    refine le_trans (PrimeNoise.phase_average_le hne hW y₀) ?_
    have hP0 : 0 < P ^ d := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : Ω ≤ 2 * P ^ d * |freqDE k (ν j)| := by
      have := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 * P ^ d)
      have e : 2 * P ^ d * (2 ^ k * (P ^ d)⁻¹ / 2) = Ω := by
        rw [hΩdef]; field_simp
      linarith
    nlinarith


/-- On the combined window, `0 ≤ ω_p ≤ 2^k`. -/
lemma omegaDE_nonneg_le {k p : ℕ} (hp : p ∈ primeWindowDE k) :
    0 ≤ omegaDE k p ∧ omegaDE k p ≤ Real.exp 1 ^ k := by
  unfold omegaDE PrimeNoise.omega
  split_ifs with hW
  · obtain ⟨-, h1, h2⟩ := mem_primeWindowW' hW
    have h1' : (4 : ℝ) * 2 ^ ((8 * k) ^ 2) ≤ p := by exact_mod_cast h1.le
    exact omega_mem_unit (by positivity) (by positivity) h1' (by linarith)
  · have hS : p ∈ PrimeNoise.primeWindow k := by
      rcases Finset.mem_union.mp hp with h | h
      · exact h
      · exact absurd h hW
    obtain ⟨-, h1, h2⟩ := PrimeNoise.mem_primeWindow hS
    have h1' : (2 : ℝ) ^ ((8 * k) ^ 2) ≤ p := by exact_mod_cast h1.le
    exact omega_mem_unit (by positivity) (by positivity) h1' h2

/-- A character of degree `≤ d` has frequency `≤ d 2^k`. -/
lemma abs_freqDE_le {k d : ℕ} {ν : ℕ → ℤ} (hdeg : ∑ p ∈ primeWindowDE k, (ν p).natAbs ≤ d) :
    |freqDE k ν| ≤ d* Real.exp 1 ^ k := by
  unfold freqDE
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ primeWindowDE k, |(ν p : ℝ) * omegaDE k p|
        ≤ ∑ p ∈ primeWindowDE k, ((ν p).natAbs : ℝ)* Real.exp 1 ^ k := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
        obtain ⟨h0, h1⟩ := omegaDE_nonneg_le hp
        rw [abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = ((∑ p ∈ primeWindowDE k, (ν p).natAbs : ℕ) : ℝ)* Real.exp 1 ^ k := by
        rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ d* Real.exp 1 ^ k := by gcongr


lemma continuous_phasePolyDE (k : ℕ) {J : Type*} (T : Finset J) (c : J → ℂ) (ν : J → ℕ → ℤ) :
    Continuous fun t : ℝ => PrimeNoise.phasePoly (S := primeWindowDE k) T c ν (edgePhaseDE k t) := by
  unfold PrimeNoise.phasePoly edgePhaseDE
  fun_prop

/-- **Lipschitz bound** along the ray `θ_p = ω_p t`. -/
lemma norm_phasePolyDE_sub_le {k d : ℕ} {J : Type*} {T : Finset J} {c : J → ℂ}
    {ν : J → ℕ → ℤ} (hdeg : ∀ j ∈ T, ∑ p ∈ primeWindowDE k, (ν j p).natAbs ≤ d) (s t : ℝ) :
    ‖PrimeNoise.phasePoly (S := primeWindowDE k) T c ν (edgePhaseDE k s) -
      PrimeNoise.phasePoly (S := primeWindowDE k) T c ν (edgePhaseDE k t)‖ ≤
      (∑ j ∈ T, ‖c j‖) * (d * Real.exp 1 ^ k) * |s - t| := by
  unfold PrimeNoise.phasePoly
  simp_rw [phase_at_rankDE]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← mul_sub, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (EdgeWindow.norm_exp_I_sub_exp_I_le _ _).trans ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_freqDE_le (hdeg j hj)) (abs_nonneg _)

/-- **Staircase vs continuous rank average** on the combined window: replacing the phases `ω_p y'`
by those of the rank edges `ω_p y_{L+1}` changes the window average of a phase polynomial of degree
`≤ d` by at most `(Σ|c_j|) · d 2^k · 2 (2y₀/3)^{-1/2}`. -/
theorem norm_stairDE_sub_le {k d : ℕ} {J : Type*} {T : Finset J} {c : J → ℂ} {ν : J → ℕ → ℤ}
    (hdeg : ∀ j ∈ T, ∑ p ∈ primeWindowDE k, (ν j p).natAbs ≤ d) {y y₀ : ℝ} (hy : 0 < y)
    (hy₀ : 3 ≤ y₀) :
    ‖(Real.sqrt y : ℂ)⁻¹ * (∫ y' in y₀..y₀ + Real.sqrt y, PrimeNoise.phasePoly
        (S := primeWindowDE k) T c ν (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')))) -
      (Real.sqrt y : ℂ)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
        PrimeNoise.phasePoly (S := primeWindowDE k) T c ν (edgePhaseDE k y')‖ ≤
      (∑ j ∈ T, ‖c j‖) * (d * Real.exp 1 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) := by
  set F : ℝ → ℂ := fun t => PrimeNoise.phasePoly (S := primeWindowDE k) T c ν (edgePhaseDE k t)
    with hF
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hle : y₀ ≤ y₀ + Real.sqrt y := by linarith
  have hFc : Continuous F := continuous_phasePolyDE k T c ν
  have hFb : ∀ t, ‖F t‖ ≤ ∑ j ∈ T, ‖c j‖ := fun t => norm_phasePoly_le' _ _ _ _
  have hmeas : Measurable fun y' => F (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')) :=
    (measurable_from_nat (f := fun L => F (EdgeWindow.rankEdge L))).comp
      EdgeWindow.measurable_edgeRank
  have hint1 : IntervalIntegrable (fun y' => F (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')))
      volume y₀ (y₀ + Real.sqrt y) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable
      (∑ j ∈ T, ‖c j‖) (ae_of_all _ fun t => hFb _)
  have hint2 : IntervalIntegrable (fun y' => F y') volume y₀ (y₀ + Real.sqrt y) :=
    hFc.intervalIntegrable _ _
  show ‖(Real.sqrt y : ℂ)⁻¹ * (∫ y' in y₀..y₀ + Real.sqrt y,
      F (EdgeWindow.rankEdge (EdgeWindow.edgeRank y'))) -
    (Real.sqrt y : ℂ)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y, F y'‖ ≤ _
  rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2, norm_mul]
  set C : ℝ := (∑ j ∈ T, ‖c j‖) * (d * Real.exp 1 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) with hC
  have hbound : ∀ y' ∈ Set.uIoc y₀ (y₀ + Real.sqrt y),
      ‖F (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')) - F y'‖ ≤ C := by
    intro y' hy'
    rw [Set.uIoc_of_le hle] at hy'
    have hy'3 : 3 ≤ y' := by linarith [hy'.1]
    obtain ⟨hlo, hhi⟩ := EdgeWindow.rankEdge_edgeRank_sub_le hy'3
    have hmono : (2 * y' / 3) ^ (-(1 : ℝ) / 2) ≤ (2 * y₀ / 3) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hy'.1]) (by norm_num)
    refine (norm_phasePolyDE_sub_le hdeg _ _).trans ?_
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


/-- The staircase + rank-average error factor at degree `d` on the combined window. -/
def stairErrDE (k d : ℕ) (y y₀ : ℝ) : ℝ :=
  (2 * k * Real.exp 1 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) +
    4 * (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d / (Real.sqrt y * 2 ^ k)


/-- **Staircase phases and rank average → uniform phases** on the combined window, for a real
phase polynomial `f` of degree `d ≤ 2k` and `ℓ¹` norm `N`. -/
theorem stair_phase_le_DE {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 * k)
    {f : (primeWindowDE k → ℝ) → ℝ} {N : ℝ}
    (hf : PrimeNoise.IsPhasePoly (primeWindowDE k) (fun θ => (f θ : ℂ)) d N)
    {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀) :
    |(Real.sqrt y)⁻¹ * (∫ y' in y₀..y₀ + Real.sqrt y,
        f (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')))) -
      ∫ θ, f θ ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)| ≤
      N * stairErrDE k d y y₀ := by
  obtain ⟨J, T, c, ν, hdeg, hN, hrep⟩ := hf
  have hW : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 := norm_stairDE_sub_le (c := c) hdeg hy hy₀
  have h2 := rank_average_phasePolyDE hk T c ν hdeg hW y₀
  have estair : (Real.sqrt y : ℂ)⁻¹ * (∫ y' in y₀..y₀ + Real.sqrt y, PrimeNoise.phasePoly
        (S := primeWindowDE k) T c ν (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')))) =
      (((Real.sqrt y)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
        f (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y'))) : ℝ) : ℂ) := by
    simp_rw [← hrep]
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_inv]
  have ephase : ∫ θ, PrimeNoise.phasePoly (S := primeWindowDE k) T c ν θ
      ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure) =
      ((∫ θ, f θ ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure) : ℝ) : ℂ) := by
    simp_rw [← hrep]
    exact integral_complex_ofReal
  rw [estair] at h1
  rw [ephase] at h2
  set R := (Real.sqrt y : ℂ)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
    PrimeNoise.phasePoly (S := primeWindowDE k) T c ν (edgePhaseDE k y')
  set X := (Real.sqrt y)⁻¹ * ∫ y' in y₀..y₀ + Real.sqrt y,
    f (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y')))
  set Y := ∫ θ, f θ ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)
  have hN0 : 0 ≤ N := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hN
  have hc0 : 0 ≤ ∑ j ∈ T, ‖c j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs0 : 0 ≤ (2 * y₀ / 3) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hdk : (d : ℝ) * Real.exp 1 ^ k ≤ 2 * k * Real.exp 1 ^ k := by
    have : (d : ℝ) ≤ 2 * k := by exact_mod_cast hd
    gcongr
  have h1' : ‖(X : ℂ) - R‖ ≤ (∑ j ∈ T, ‖c j‖) * (2 * k * Real.exp 1 ^ k) *
      (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) :=
    h1.trans (by gcongr)
  calc |X - Y| = ‖((X : ℂ) - R) + (R - (Y : ℂ))‖ := by
        rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖(X : ℂ) - R‖ + ‖R - (Y : ℂ)‖ := norm_add_le _ _
    _ ≤ (∑ j ∈ T, ‖c j‖) * (2 * k * Real.exp 1 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) +
        (∑ j ∈ T, ‖c j‖) * (4 * (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d / (Real.sqrt y * 2 ^ k)) :=
        add_le_add h1' h2
    _ ≤ N * stairErrDE k d y y₀ := by
        unfold stairErrDE
        have hs1 : 0 ≤ (2 * (k : ℝ) * Real.exp 1 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) := by
          positivity
        have hs2 : 0 ≤ 4 * (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d / (Real.sqrt y * 2 ^ k) := by
          positivity
        rw [mul_add, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hN hs1) (mul_le_mul_of_nonneg_right hN hs2)


/-- **Size of the staircase error**: for `d ≤ 2k`, `2^{(8k)³} ≤ y₀ ≤ 2y`,
`stairErrDE ≤ 2^{-112 k³}`. -/
lemma stairErrDE_le {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 * k) {y y₀ : ℝ}
    (hy₀ : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y₀) (hy : y₀ ≤ 2 * y) :
    stairErrDE k d y y₀ ≤ (2 : ℝ) ^ (-(112 * (k : ℝ) ^ 3)) := by
  set M : ℝ := (2 : ℝ) ^ (k ^ 3) with hMdef
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM0 : 0 < M := by positivity
  have h512 : (2 : ℝ) ^ ((8 * k) ^ 3) = M ^ 512 := by
    rw [hMdef, ← pow_mul]; ring_nf
  rw [h512] at hy₀
  have hK : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  -- `√(2y₀/3) ≥ M^256/2` and `√y ≥ M^256/2`
  have hsq1 : M ^ 256 / 2 ≤ Real.sqrt (2 * y₀ / 3) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (M ^ 256 / 2) ^ 2 = M ^ 512 / 4 := by ring
    rw [this]
    have : (0 : ℝ) ≤ M ^ 512 := by positivity
    linarith
  have hsq2 : M ^ 256 / 2 ≤ Real.sqrt y := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (M ^ 256 / 2) ^ 2 = M ^ 512 / 4 := by ring
    rw [this]
    have : (0 : ℝ) ≤ M ^ 512 := by positivity
    linarith
  have hA0 : 0 < M ^ 256 / 2 := by positivity
  have hy₀' : 0 < 2 * y₀ / 3 := by
    have : (0 : ℝ) < M ^ 512 := by positivity
    linarith
  have hr : (2 * y₀ / 3) ^ (-(1 : ℝ) / 2) ≤ 2 / M ^ 256 := by
    rw [neg_div, Real.rpow_neg hy₀'.le, ← Real.sqrt_eq_rpow]
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  -- `(4eQ)^d ≤ 2^{8k} M^128`
  have hQd : (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) : ℝ) ^ d ≤ 2 ^ (8 * k) * M ^ 128 := by
    have hP1 : (1 : ℝ) ≤ 4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) := by
      have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have h2 : (1 : ℝ) ≤ 2 ^ ((8 * k) ^ 2) := one_le_pow₀ (by norm_num)
      nlinarith
    have hP16 : (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) : ℝ) ≤ 16 * 2 ^ ((8 * k) ^ 2) := by
      have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have h2 : (0 : ℝ) ≤ 2 ^ ((8 * k) ^ 2) := by positivity
      nlinarith
    calc (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) : ℝ) ^ d
        ≤ (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ (2 * k) := pow_le_pow_right₀ hP1 hd
      _ ≤ (16 * 2 ^ ((8 * k) ^ 2)) ^ (2 * k) := pow_le_pow_left₀ (by linarith) hP16 _
      _ = 2 ^ (8 * k) * M ^ 128 := by
        rw [hMdef, mul_pow, ← pow_mul, ← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
        ring_nf
  have hkk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h7 : (2 : ℝ) ^ (8 * k) = 2 ^ k * 2 ^ (7 * k) := by rw [← pow_add]; ring_nf
  have hT1 : (2 * k * Real.exp 1 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) ≤
      8 * 2 ^ (7 * k) / M ^ 128 := by
    have hk7 : (k : ℝ) * Real.exp 1 ^ k ≤ 2 ^ (7 * k) := by
      calc (k : ℝ) * Real.exp 1 ^ k ≤ 2 ^ k * (4 ^ k) := by
            gcongr
            linarith [exp_one_le_three]
        _ = 2 ^ (3 * k) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf
        _ ≤ 2 ^ (7 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hM128 : M ^ 128 ≤ M ^ 256 := pow_le_pow_right₀ hM1 (by norm_num)
    calc (2 * k * Real.exp 1 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2))
        ≤ (2 * k * Real.exp 1 ^ k) * (2 * (2 / M ^ 256)) := by gcongr
      _ = 8 * ((k : ℝ) * Real.exp 1 ^ k) / M ^ 256 := by ring
      _ ≤ 8 * 2 ^ (7 * k) / M ^ 128 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) ≤ 2 ^ (7 * k) := by positivity
        nlinarith [mul_le_mul hk7 hM128 (by positivity) (by positivity)]
  have hT2 : 4 * (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) : ℝ) ^ d / (Real.sqrt y * 2 ^ k) ≤
      8 * 2 ^ (7 * k) / M ^ 128 := by
    have hsy0 : 0 < Real.sqrt y := lt_of_lt_of_le hA0 hsq2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 4 * (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) : ℝ) ^ d * M ^ 128
        ≤ 4 * (2 ^ (8 * k) * M ^ 128) * M ^ 128 := by gcongr
      _ = 8 * 2 ^ (7 * k) * (M ^ 256 / 2 * 2 ^ k) := by rw [h7]; ring
      _ ≤ 8 * 2 ^ (7 * k) * (Real.sqrt y * 2 ^ k) := by gcongr
  have htarget : (2 : ℝ) ^ (-(112 * (k : ℝ) ^ 3)) = (M ^ 112)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), hMdef, ← pow_mul,
      show (112 * (k : ℝ) ^ 3) = ((k ^ 3 * 112 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hfin : 16 * (2 : ℝ) ^ (7 * k) ≤ M ^ 16 := by
    rw [hMdef, ← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
    have h2 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  unfold stairErrDE
  rw [htarget]
  calc _ ≤ 8 * 2 ^ (7 * k) / M ^ 128 + 8 * 2 ^ (7 * k) / M ^ 128 := add_le_add hT1 hT2
    _ = 16 * 2 ^ (7 * k) / (M ^ 16 * M ^ 112) := by
        rw [← pow_add]; ring
    _ ≤ M ^ 16 / (M ^ 16 * M ^ 112) := by gcongr
    _ = (M ^ 112)⁻¹ := by field_simp


lemma refValDE_eq_cos_sum (k Lr D : ℕ) (θ : primeWindowDE k → ℝ) (i : Fin (D + D)) :
    refValDE k Lr D θ i = ∑ p : primeWindowDE k, (slotPref Lr D i * slotAmp k D i p) *
      Real.cos (θ p + slotOmega k p * slotPos Lr D i) := by
  rw [refValDE_eq]
  unfold PhaseWick.V0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [add_comm (θ p)]
  ring

/-- Each coordinate of the reference depth vector is a phase polynomial of degree one. -/
lemma isPhasePoly_refValDE (k Lr D : ℕ) (i : Fin (D + D)) :
    PrimeNoise.IsPhasePoly (primeWindowDE k) (fun θ => ((refValDE k Lr D θ i : ℝ) : ℂ)) 1
      (∑ p : primeWindowDE k, |slotPref Lr D i * slotAmp k D i p|) := by
  have h := PrimeNoise.IsPhasePoly.cos_sum (S := primeWindowDE k)
    (fun p => slotPref Lr D i * slotAmp k D i p) (fun p => slotOmega k p * slotPos Lr D i)
  refine (show (fun θ : primeWindowDE k → ℝ => ((refValDE k Lr D θ i : ℝ) : ℂ)) = _ from ?_) ▸ h
  funext θ
  rw [refValDE_eq_cos_sum]

/-- The `ℓ¹` norm of the reference site + bond polynomial in the phase factors:
`Σ_{j≤d} Σ_z |w_j(z)| Π_r Σ_p |c_{z_r} α^{(z_r)}_p|`. -/
def refNormDE (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin (D + D), |w j z| *
    ∏ r, ∑ p : primeWindowDE k, |slotPref Lr D (z r) * slotAmp k D (z r) p|

/-- A polynomial of degree `≤ d` in the reference depth vector is a phase polynomial of degree
`≤ d` with `ℓ¹` norm `refNormDE`. -/
theorem isPhasePoly_sitePoly_refDE (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ)
    (d : ℕ) :
    PrimeNoise.IsPhasePoly (primeWindowDE k)
      (fun θ => ((WhiteNoiseLimit.sitePoly w d (refValDE k Lr D θ) : ℝ) : ℂ)) d
      (refNormDE k Lr D w d) := by
  have hk : ∀ j ∈ Finset.range (d + 1), PrimeNoise.IsPhasePoly (primeWindowDE k)
      (fun θ => ∑ z : Fin j → Fin (D + D), ((w j z : ℝ) : ℂ) *
        ∏ r, ((refValDE k Lr D θ (z r) : ℝ) : ℂ))
      d (∑ z : Fin j → Fin (D + D), |w j z| *
        ∏ r, ∑ p : primeWindowDE k, |slotPref Lr D (z r) * slotAmp k D (z r) p|) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine WhiteNoiseLimit.IsPhasePoly.sum _ fun z _ => ?_
    have hprod := WhiteNoiseLimit.IsPhasePoly.prod_fin j
      (f := fun r θ => ((refValDE k Lr D θ (z r) : ℝ) : ℂ))
      (N := fun r => ∑ p : primeWindowDE k, |slotPref Lr D (z r) * slotAmp k D (z r) p|)
      fun r => isPhasePoly_refValDE k Lr D (z r)
    have := WhiteNoiseLimit.IsPhasePoly.const_mul hprod ((w j z : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact WhiteNoiseLimit.IsPhasePoly.mono this hjd le_rfl
  have := WhiteNoiseLimit.IsPhasePoly.sum (Finset.range (d + 1)) hk
  refine (show (fun θ : primeWindowDE k → ℝ =>
    ((WhiteNoiseLimit.sitePoly w d (refValDE k Lr D θ) : ℝ) : ℂ)) = _ from ?_) ▸ this
  funext θ
  unfold WhiteNoiseLimit.sitePoly
  push_cast
  rfl

/-- **Staircase + rank average → uniform phases for the reference site + bond polynomial**. -/
theorem stair_sitePoly_le_DE {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 * k) (Lr D : ℕ)
    (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀) :
    |(Real.sqrt y)⁻¹ * (∫ y' in y₀..y₀ + Real.sqrt y, WhiteNoiseLimit.sitePoly w d
        (refValDE k Lr D (edgePhaseDE k (EdgeWindow.rankEdge (EdgeWindow.edgeRank y'))))) -
      ∫ θ, WhiteNoiseLimit.sitePoly w d (refValDE k Lr D θ)
        ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)| ≤
      refNormDE k Lr D w d * stairErrDE k d y y₀ :=
  stair_phase_le_DE (f := fun θ => WhiteNoiseLimit.sitePoly w d (refValDE k Lr D θ)) hk hd
    (isPhasePoly_sitePoly_refDE k Lr D w d) hy hy₀


end MellinAveraging.TridiagE

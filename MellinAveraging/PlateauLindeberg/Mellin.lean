import Mathlib
import MellinAveraging.PlateauLindeberg.Spectral
import MellinAveraging.Mellin
import MellinAveraging.PlateauDefect3

/-!
# Mellin poles of the prime-phase plateau observable (PROOF.md §5)

The prime-phase plateau observable `F_L(θ) = |Tr e^{t_L(D(θ) - 2√L)}|²` (`plateauObs`, the
`B = Fin 2` product with temperatures `β ± iτu_L`) along the clock trajectory
`θ_j(u) = T(u) log p_j`, `L = ⌊2^u⌋` (`plateauTraj`), splits as
`F(u) = (F - Π₀F)(u) + Π₀F(u)`:

* the oscillating part `QuasiRandom.oscFun` has an entire Mellin transform
  (`QuasiRandom.oscMellin_primePhase`);
* the zero mode is the staircase `Π₀F_{⌊2^u⌋}` (`plateauZero`). Given the rate
  `Π₀F_L = m(u_L) + O((2+u_L)^p L^{-c})` (hypothesis `hrate`), with `m(u) = airySFF β (τu) u`
  and its genus expansion `PlateauDefect.airySFF_airyInputs`, the staircase has the expansion
  `∑_{k=-1}^N f_k u^{-k} + O(u^{-N-1})` (`PlateauMellin.staircase_expansion`).

`prime_phase_plateau_poles_of_rate`: the Mellin integrals `∫_1^{log₂(m+2)} u^{s-1} F(u) du`
converge (for `Re s < -1`) to `-∑_{k=-1}^N f_k/(s-k) + G(s)` with `G` holomorphic on
`Re s < N+1`; the residue at `s = k` is `-plateauLaurent β τ k`.
-/

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

noncomputable section

namespace MellinAveraging.PlateauLindeberg

/-- The prime-phase plateau observable |Tr e^{t_L(D(θ) - 2√L)}|² (B = Fin 2, temperatures β ± iτu_L). -/
def plateauObs (β τ : ℝ) : ∀ L : ℕ, (QuasiRandom.PhaseIdx L (L ^ 3) → ℝ) → ℂ :=
  fun L => QuasiRandom.phaseObs L (L ^ 3) (QuasiRandom.thermalCoeff ![β, β] ![τ, -τ] L) (2 * Real.sqrt L)

/-- Its value along the clock trajectory, L = ⌊2^u⌋. -/
def plateauTraj (β τ : ℝ) (u : ℝ) : ℂ :=
  plateauObs β τ ⌊(2 : ℝ) ^ u⌋₊ (fun j => QuasiRandom.clock u * Real.log (QuasiRandom.primeLabel ⌊(2 : ℝ) ^ u⌋₊ j))

/-- The second thermal coefficient is the conjugate of the first: `β - iτu_L = conj (β + iτu_L)`. -/
theorem thermalCoeff_one_eq_conj (β τ : ℝ) (L : ℕ) :
    QuasiRandom.thermalCoeff ![β, β] ![τ, -τ] L 1 =
      conj (QuasiRandom.thermalCoeff ![β, β] ![τ, -τ] L 0) := by
  simp only [QuasiRandom.thermalCoeff, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
    map_add, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem plateauObs_eq_sff (β τ : ℝ) (L : ℕ) (θ : QuasiRandom.PhaseIdx L (L ^ 3) → ℝ) :
    plateauObs β τ L θ = sff (QuasiRandom.thermalCoeff ![β, β] ![τ, -τ] L 0) (2 * Real.sqrt L)
      (QuasiRandom.phaseMatrix L (L ^ 3) θ) := by
  rw [plateauObs, QuasiRandom.phaseObs, Fin.prod_univ_two, sff, ztr, ztr,
    thermalCoeff_one_eq_conj]

/-- The zero mode `Π₀F_L = ∫ F_L dθ` of the plateau observable at rank `L`. -/
def plateauZero (β τ : ℝ) (L : ℕ) : ℂ :=
  ∫ θ, plateauObs β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3))

/-- Along the trajectory the observable is its oscillating part plus the zero-mode staircase. -/
theorem plateauTraj_eq (β τ u : ℝ) :
    plateauTraj β τ u = QuasiRandom.oscFun (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
      (plateauObs β τ) QuasiRandom.primeLabel u + staircase (plateauZero β τ) u := by
  simp only [plateauTraj, QuasiRandom.oscFun, QuasiRandom.frozenOsc, staircase, plateauZero]
  ring

theorem continuous_plateauObs (β τ : ℝ) {L : ℕ} (hL : 0 < L) : Continuous (plateauObs β τ L) :=
  QuasiRandom.HasModeExp.continuous le_rfl
    (QuasiRandom.hasModeExp_phaseObs (pow_pos hL 3) le_rfl _ _)

namespace PlateauMellin

/-! ## Elementary estimates on the rank cells -/

/-- Polynomial times exponential decay is `O(x^{-M})` on `x ≥ 1`. -/
theorem exists_poly_two_rpow_le {c : ℝ} (hc : 0 < c) (p M : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x →
      (2 + x) ^ p * (2 : ℝ) ^ (-(c * x)) ≤ K * x ^ (-(M : ℝ)) := by
  set a := c * Real.log 2 with ha_def
  have ha : 0 < a := mul_pos hc (Real.log_pos (by norm_num))
  set n := p + M with hn
  refine ⟨3 ^ p * (n.factorial : ℝ) / a ^ n, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have h2 : (2 : ℝ) ^ (-(c * x)) = (Real.exp (a * x))⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg, ha_def]
    ring_nf
  have hxM : x ^ (-(M : ℝ)) = (x ^ M)⁻¹ := by
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
  have hfac := Real.pow_div_factorial_le_exp _ (mul_nonneg ha.le hx0.le) n
  have h3 : (2 + x) ^ p ≤ 3 ^ p * x ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) p
  have key : (2 + x) ^ p * x ^ M ≤ 3 ^ p * (n.factorial : ℝ) / a ^ n * Real.exp (a * x) := by
    have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ hpos, mul_pow] at hfac
    calc (2 + x) ^ p * x ^ M ≤ 3 ^ p * x ^ p * x ^ M :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 3 ^ p * x ^ n := by rw [hn, pow_add]; ring
      _ = 3 ^ p / a ^ n * (a ^ n * x ^ n) := by field_simp
      _ ≤ 3 ^ p / a ^ n * (Real.exp (a * x) * n.factorial) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = 3 ^ p * (n.factorial : ℝ) / a ^ n * Real.exp (a * x) := by ring
  rw [h2, hxM, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _)
    (by positivity)]
  exact key

/-- `x ↦ x^{-k}` is `|k|`-Lipschitz on `[1, ∞)` for `k ≥ -1`. -/
theorem abs_zpow_neg_sub_le {k : ℤ} (hk : -1 ≤ k) {x u : ℝ} (hx : 1 ≤ x) (hxu : x ≤ u) :
    |x ^ (-k) - u ^ (-k)| ≤ |(k : ℝ)| * (u - x) := by
  have hs : Convex ℝ (Ici (1 : ℝ)) := convex_Ici 1
  have hf : ∀ y ∈ Ici (1 : ℝ), DifferentiableAt ℝ (fun y : ℝ => y ^ (-k)) y := fun y hy =>
    differentiableAt_zpow.2 (Or.inl (by simp at hy; linarith))
  have hb : ∀ y ∈ Ici (1 : ℝ), ‖deriv (fun y : ℝ => y ^ (-k)) y‖ ≤ |(k : ℝ)| := by
    intro y hy
    simp only [mem_Ici] at hy
    rw [deriv_zpow, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Int.cast_neg, abs_neg]
    have : |y ^ (-k - 1)| ≤ 1 := by
      rw [abs_of_nonneg (zpow_nonneg (by linarith) _)]
      exact zpow_le_one_of_nonpos₀ hy (by omega)
    calc |(k : ℝ)| * |y ^ (-k - 1)| ≤ |(k : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |(k : ℝ)| := mul_one _
  have := hs.norm_image_sub_le_of_norm_deriv_le hf hb (mem_Ici.2 (hx.trans hxu)) (mem_Ici.2 hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm x u,
    abs_of_nonneg (sub_nonneg.2 hxu)] at this
  exact this

/-- The rank cell containing `u > 1`: `L = ⌊2^u⌋ ≥ 2`, `u_L ≤ u < u_L + 1` and
`u - u_L ≤ 2/L` (`u_L = log₂ L`). -/
theorem cell_facts {u : ℝ} (hu : 1 < u) :
    2 ≤ ⌊(2 : ℝ) ^ u⌋₊ ∧ Real.logb 2 ⌊(2 : ℝ) ^ u⌋₊ ≤ u ∧
      u < Real.logb 2 ⌊(2 : ℝ) ^ u⌋₊ + 1 ∧
      u - Real.logb 2 ⌊(2 : ℝ) ^ u⌋₊ ≤ 2 * ((⌊(2 : ℝ) ^ u⌋₊ : ℕ) : ℝ)⁻¹ := by
  set L := ⌊(2 : ℝ) ^ u⌋₊ with hLdef
  have h2u : (2 : ℝ) < 2 ^ u := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hu
  have hL2 : 2 ≤ L := Nat.le_floor (by exact_mod_cast h2u.le)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hLle : (L : ℝ) ≤ 2 ^ u := Nat.floor_le (by positivity)
  have hLlt : (2 : ℝ) ^ u < L + 1 := Nat.lt_floor_add_one _
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hxlog : Real.logb 2 L * Real.log 2 = Real.log L := by
    rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
  refine ⟨hL2, ?_, ?_, ?_⟩
  · rw [Real.logb_le_iff_le_rpow (by norm_num) hL0]
    exact hLle
  · have h2L : (2 : ℝ) ^ (Real.logb 2 L + 1) = 2 * L := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL0,
        Real.rpow_one]
      ring
    have : (2 : ℝ) ^ u < 2 ^ (Real.logb 2 L + 1) := by
      rw [h2L]
      have : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
      linarith
    exact (Real.rpow_lt_rpow_left_iff (by norm_num)).1 this
  · have hpos : 0 < (2 : ℝ) ^ u / L := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) hL0.ne', Real.log_rpow (by norm_num), ← hxlog] at hlog
    have hdiv : (2 : ℝ) ^ u / L - 1 < (L : ℝ)⁻¹ := by
      rw [div_sub_one hL0.ne', inv_eq_one_div, div_lt_div_iff_of_pos_right hL0]
      linarith
    have hl2 := Real.log_two_gt_d9
    have h1 : (u - Real.logb 2 L) * Real.log 2 < (L : ℝ)⁻¹ := by nlinarith
    have hLinv : 0 < (L : ℝ)⁻¹ := inv_pos.2 hL0
    refine le_of_not_gt fun hcon => ?_
    nlinarith

/-- `L^{-c} = 2^{-c u_L}`. -/
theorem natCast_rpow_neg_eq {L : ℕ} (hL : 0 < L) (c : ℝ) :
    (L : ℝ) ^ (-c) = (2 : ℝ) ^ (-(c * Real.logb 2 L)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hL0]
  rw [← Real.rpow_mul (by norm_num)]
  ring_nf

theorem ofReal_cpow_neg_intCast (u : ℝ) (k : ℤ) :
    (u : ℂ) ^ (-(k : ℂ)) = ((u ^ (-k) : ℝ) : ℂ) := by
  rw [show (-(k : ℂ)) = ((-k : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast,
    Complex.ofReal_zpow]

/-! ## The zero-mode staircase inherits the genus expansion -/

/-- **Zero-mode staircase expansion.** If `Z_L = m(u_L) + O((2+u_L)^p L^{-c})` for `L ≥ 2` and
`m` has the genus expansion `∑_{k ≥ -1} f_k u^{-k}`, then the staircase `Z_{⌊2^u⌋}` has the same
expansion: its remainder after `u^{-N}` is `O(u^{-N-1})` on `u > 1`. -/
theorem staircase_expansion {Z : ℕ → ℂ} {m : ℝ → ℝ} {f : ℤ → ℝ} (N : ℕ)
    (hm : AiryInputs m 1 f)
    (hrate : ∃ (A c : ℝ) (p : ℕ), 0 < c ∧ ∀ L : ℕ, 2 ≤ L →
      ‖Z L - (m (Real.logb 2 L) : ℂ)‖ ≤ A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-c)) :
    ∃ C : ℝ, ∀ u : ℝ, 1 < u →
      ‖expansionRemainder (staircase Z) (Finset.Icc (-1 : ℤ) N) (fun k => (f k : ℂ)) u‖ ≤
        C * u ^ (-(((N : ℤ) : ℝ) + 1)) := by
  obtain ⟨A, c, p, hc, hA⟩ := hrate
  obtain ⟨C₁, hC₁⟩ := hm.expansion N
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_poly_two_rpow_le hc p (N + 1)
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_poly_two_rpow_le one_pos 0 (N + 1)
  set S := Finset.Icc (-1 : ℤ) N with hS
  set D := ∑ k ∈ S, |f k| * |(k : ℝ)| with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => by positivity
  set Ct := |A| * K₁ + |C₁| + 2 * D * K₂ with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  refine ⟨Ct * 2 ^ ((N : ℝ) + 1), fun u hu => ?_⟩
  obtain ⟨hL2, hxu, hux, hdu⟩ := cell_facts hu
  set L := ⌊(2 : ℝ) ^ u⌋₊ with hLdef
  set x := Real.logb 2 L with hxdef
  have hx1 : 1 ≤ x := QuasiRandom.one_le_logb_cell hL2
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < L := by omega
  have hz : -((N : ℝ) + 1) = -((N + 1 : ℕ) : ℝ) := by push_cast; ring
  -- `R(u) = (Z_L - m(u_L)) + (m(u_L) - ∑ f_k u_L^{-k}) + ∑ f_k (u_L^{-k} - u^{-k})`
  set T1 : ℂ := Z L - (m x : ℂ) with hT1
  set T2 : ℝ := m x - ∑ k ∈ Finset.Icc (-((1 : ℕ) : ℤ)) N, f k * x ^ (-k) with hT2
  set T3 : ℝ := ∑ k ∈ S, f k * (x ^ (-k) - u ^ (-k)) with hT3
  have hsplit : expansionRemainder (staircase Z) S (fun k => (f k : ℂ)) u =
      T1 + (T2 : ℂ) + (T3 : ℂ) := by
    simp only [expansionRemainder, staircase, hT1, hT2, hT3, ofReal_cpow_neg_intCast, ← hLdef,
      Nat.cast_one, hS]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have h1 : ‖T1‖ ≤ |A| * K₁ * x ^ (-((N : ℝ) + 1)) := by
    have := hA L hL2
    rw [natCast_rpow_neg_eq hL0, mul_assoc] at this
    have h' := hK₁ x hx1
    rw [← hz] at h'
    calc ‖T1‖ ≤ A * ((2 + x) ^ p * (2 : ℝ) ^ (-(c * x))) := this
      _ ≤ |A| * ((2 + x) ^ p * (2 : ℝ) ^ (-(c * x))) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
      _ ≤ |A| * (K₁ * x ^ (-((N : ℝ) + 1))) := mul_le_mul_of_nonneg_left h' (abs_nonneg A)
      _ = |A| * K₁ * x ^ (-((N : ℝ) + 1)) := by ring
  have h2 : |T2| ≤ |C₁| * x ^ (-((N : ℝ) + 1)) :=
    (hC₁ x hx1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have h3 : |T3| ≤ 2 * D * K₂ * x ^ (-((N : ℝ) + 1)) := by
    have hdx : u - x ≤ 2 * (2 : ℝ) ^ (-(1 * x)) := by
      rw [← natCast_rpow_neg_eq hL0, Real.rpow_neg_one]
      exact hdu
    have h' := hK₂ x hx1
    rw [← hz, pow_zero, one_mul] at h'
    calc |T3| ≤ ∑ k ∈ S, |f k * (x ^ (-k) - u ^ (-k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S, |f k| * |(k : ℝ)| * (u - x) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (abs_zpow_neg_sub_le (Finset.mem_Icc.1 hk).1 hx1 hxu) (abs_nonneg _)
      _ = D * (u - x) := by rw [hD, Finset.sum_mul]
      _ ≤ D * (2 * (K₂ * x ^ (-((N : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left (hdx.trans (by linarith)) hD0
      _ = 2 * D * K₂ * x ^ (-((N : ℝ) + 1)) := by ring
  -- `u ≤ 2 u_L`, so `u_L^{-N-1} ≤ 2^{N+1} u^{-N-1}`
  have hxu2 : x ^ (-((N : ℝ) + 1)) ≤ 2 ^ ((N : ℝ) + 1) * u ^ (-((N : ℝ) + 1)) := by
    have hle : u ^ (-((N : ℝ) + 1)) ≥ (2 * x) ^ (-((N : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])
    have heq : x ^ (-((N : ℝ) + 1)) = 2 ^ ((N : ℝ) + 1) * (2 * x) ^ (-((N : ℝ) + 1)) := by
      rw [Real.mul_rpow (by norm_num) (by linarith), ← mul_assoc, ← Real.rpow_add (by norm_num),
        add_neg_cancel, Real.rpow_zero, one_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [hsplit, Int.cast_natCast]
  calc ‖T1 + (T2 : ℂ) + (T3 : ℂ)‖ ≤ ‖T1‖ + ‖(T2 : ℂ)‖ + ‖(T3 : ℂ)‖ := norm_add₃_le
    _ = ‖T1‖ + |T2| + |T3| := by rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ Ct * x ^ (-((N : ℝ) + 1)) := by rw [hCt]; linarith
    _ ≤ Ct * (2 ^ ((N : ℝ) + 1) * u ^ (-((N : ℝ) + 1))) := mul_le_mul_of_nonneg_left hxu2 hCt0
    _ = Ct * 2 ^ ((N : ℝ) + 1) * u ^ (-((N : ℝ) + 1)) := by ring

/-! ## Integrability of the trajectory on `[1, log₂(m+2)]`, cell by cell -/

/-- On the open rank cell `log₂(k+2) < u < log₂(k+3)` the rank is `⌊2^u⌋ = k + 2`. -/
theorem floor_cell {k : ℕ} {u : ℝ}
    (hu : u ∈ Ioo (Real.logb 2 ((k : ℝ) + 2)) (Real.logb 2 ((k : ℝ) + 3))) :
    ⌊(2 : ℝ) ^ u⌋₊ = k + 2 := by
  have h1 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have h2 : ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by push_cast; ring
  exact QuasiRandom.floor_two_rpow_eq (by omega) (by rw [h1]; exact hu.1.le)
    (by rw [h2]; exact hu.2)

theorem one_le_of_mem_cell {k : ℕ} {u : ℝ}
    (hu : u ∈ Icc (Real.logb 2 ((k : ℝ) + 2)) (Real.logb 2 ((k : ℝ) + 3))) : 1 ≤ u := by
  have : 1 ≤ Real.logb 2 ((k : ℝ) + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  exact this.trans hu.1

/-- A function agreeing on each open rank cell with a function continuous on the closed cell is
interval integrable on `[1, log₂(m+2)]`. -/
theorem intervalIntegrable_of_cells {f : ℝ → ℂ} (g : ℕ → ℝ → ℂ)
    (hg : ∀ k : ℕ,
      ContinuousOn (g k) (Icc (Real.logb 2 ((k : ℝ) + 2)) (Real.logb 2 ((k : ℝ) + 3))))
    (heq : ∀ k : ℕ, EqOn (g k) f (Ioo (Real.logb 2 ((k : ℝ) + 2)) (Real.logb 2 ((k : ℝ) + 3))))
    (m : ℕ) : IntervalIntegrable f volume 1 (Real.logb 2 ((m : ℝ) + 2)) := by
  have h0 : Real.logb 2 (((0 : ℕ) : ℝ) + 2) = 1 := by
    norm_num [Real.logb_self_eq_one]
  rw [← h0]
  refine IntervalIntegrable.trans_iterate (a := fun k : ℕ => Real.logb 2 ((k : ℝ) + 2))
    fun k _ => ?_
  have hk1 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
  simp only [hk1]
  have hab : Real.logb 2 ((k : ℝ) + 2) ≤ Real.logb 2 ((k : ℝ) + 3) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  exact ((hg k).intervalIntegrable_of_Icc hab).congr_uIoo (by rw [uIoo_of_le hab]; exact heq k)

theorem continuousOn_cpow_cell (s : ℂ) (k : ℕ) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1))
      (Icc (Real.logb 2 ((k : ℝ) + 2)) (Real.logb 2 ((k : ℝ) + 3))) := fun u hu =>
  (Complex.continuousAt_ofReal_cpow_const u (s - 1)
    (Or.inr (by linarith [one_le_of_mem_cell hu]))).continuousWithinAt

theorem intervalIntegrable_traj (β τ : ℝ) (s : ℂ) (m : ℕ) :
    IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s - 1) * plateauTraj β τ u) volume 1
      (Real.logb 2 ((m : ℝ) + 2)) := by
  refine intervalIntegrable_of_cells (fun k u => (u : ℂ) ^ (s - 1) * plateauObs β τ (k + 2)
    (fun j => QuasiRandom.clock u * Real.log (QuasiRandom.primeLabel (k + 2) j))) (fun k => ?_)
    (fun k u hu => ?_) m
  · refine (continuousOn_cpow_cell s k).mul (Continuous.continuousOn ?_)
    exact (continuous_plateauObs β τ (by omega)).comp
      (continuous_pi fun _ => QuasiRandom.continuous_clock.mul continuous_const)
  · simp only [plateauTraj]
    rw [floor_cell hu]

theorem intervalIntegrable_stair (Z : ℕ → ℂ) (s : ℂ) (m : ℕ) :
    IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s - 1) * staircase Z u) volume 1
      (Real.logb 2 ((m : ℝ) + 2)) := by
  refine intervalIntegrable_of_cells (fun k u => (u : ℂ) ^ (s - 1) * Z (k + 2))
    (fun k => (continuousOn_cpow_cell s k).mul continuousOn_const) (fun k u hu => ?_) m
  simp only [staircase, floor_cell hu]

end PlateauMellin

open PlateauMellin

/-- **Mellin poles of the prime-phase plateau observable, given the zero-mode rate.**
If the zero mode satisfies `Π₀F_L = airySFF β (τu_L) u_L + O((2+u_L)^p L^{-c})`, then for every
`N` the Mellin integrals `∫_1^{log₂(m+2)} u^{s-1} F(u) du` of the trajectory converge (for
`Re s < σ = -1`) to `-∑_{k=-1}^N f_k/(s-k) + G(s)`, with `f_k = plateauLaurent β τ k` and `G`
holomorphic on `Re s < N+1`; the residue at each `s = k` is `-f_k`. -/
theorem prime_phase_plateau_poles_of_rate {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    (hrate : ∃ (A c : ℝ) (p : ℕ), 0 < c ∧ ∀ L : ℕ, 2 ≤ L →
      ‖∫ θ, plateauObs β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
          (Airy.airySFF β (τ * Real.logb 2 L) (Real.logb 2 L) : ℂ)‖ ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-c)) (N : ℕ) :
    ∃ G : ℂ → ℂ, ∃ σ : ℝ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < σ → Tendsto (fun m : ℕ => ∫ u in (1 : ℝ)..Real.logb 2 ((m : ℝ) + 2),
          (u : ℂ) ^ (s - 1) * plateauTraj β τ u) atTop
        (𝓝 (-∑ k ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ k : ℂ) / (s - k) + G s))) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc (-1 : ℤ) N,
            (PlateauDefect.plateauLaurent β τ j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(PlateauDefect.plateauLaurent β τ k : ℂ))) := by
  obtain ⟨hosc_diff', hosc_lim'⟩ := QuasiRandom.oscMellin_primePhase ![β, β] ![τ, -τ]
  have hosc_diff : Differentiable ℂ (QuasiRandom.oscMellin
      (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3)) (plateauObs β τ) QuasiRandom.primeLabel) :=
    hosc_diff'
  have hosc_lim : ∀ s : ℂ, Tendsto (fun m : ℕ => ∫ u in (1 : ℝ)..Real.logb 2 ((m : ℝ) + 2),
      (u : ℂ) ^ (s - 1) * QuasiRandom.oscFun (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
        (plateauObs β τ) QuasiRandom.primeLabel u) atTop
      (𝓝 (QuasiRandom.oscMellin (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
        (plateauObs β τ) QuasiRandom.primeLabel s)) := hosc_lim'
  obtain ⟨C, hC⟩ := staircase_expansion (Z := plateauZero β τ) N
    (PlateauDefect.airySFF_airyInputs hβ hτ) hrate
  have hFm : AEStronglyMeasurable (staircase (plateauZero β τ)) (volume.restrict (Ioi 1)) :=
    (measurable_staircase _).aestronglyMeasurable
  have hRdiff := mellinOne_remainder_differentiableOn (N := (N : ℤ)) hFm hC
  simp only [Int.cast_natCast] at hRdiff
  have hGdiff : DifferentiableOn ℂ (fun s => QuasiRandom.oscMellin
      (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3)) (plateauObs β τ) QuasiRandom.primeLabel s +
      mellinOne (expansionRemainder (staircase (plateauZero β τ)) (Finset.Icc (-1 : ℤ) N)
        (fun k => (PlateauDefect.plateauLaurent β τ k : ℂ))) s) {s | s.re < N + 1} :=
    hosc_diff.differentiableOn.add hRdiff
  refine ⟨_, -1, hGdiff, fun s hs => ?_, fun k hk => ?_⟩
  · have hexp := mellinOne_expansion (N := (N : ℤ)) (s := s) hFm hC (fun k hk => by
        have : (-1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
        linarith) (by
        have := (N.cast_nonneg : (0 : ℝ) ≤ N)
        push_cast
        linarith)
    have hb : Tendsto (fun m : ℕ => Real.logb 2 ((m : ℝ) + 2)) atTop atTop :=
      (Real.tendsto_logb_atTop (by norm_num)).comp
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hstair := intervalIntegral_tendsto_integral_Ioi 1 hexp.1 hb
    have hlim := (hosc_lim s).add hstair
    have hval : QuasiRandom.oscMellin (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
          (plateauObs β τ) QuasiRandom.primeLabel s +
        ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (s - 1) * staircase (plateauZero β τ) u =
        -∑ k ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ k : ℂ) / (s - k) +
          (QuasiRandom.oscMellin (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
            (plateauObs β τ) QuasiRandom.primeLabel s +
          mellinOne (expansionRemainder (staircase (plateauZero β τ)) (Finset.Icc (-1 : ℤ) N)
            (fun k => (PlateauDefect.plateauLaurent β τ k : ℂ))) s) := by
      have h2 := hexp.2
      rw [mellinOne] at h2
      rw [h2]
      ring
    rw [hval] at hlim
    refine hlim.congr fun m => ?_
    have htraj := intervalIntegrable_traj β τ s m
    have hst := intervalIntegrable_stair (plateauZero β τ) s m
    have hosc_int : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s - 1) *
        QuasiRandom.oscFun (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
          (plateauObs β τ) QuasiRandom.primeLabel u) volume 1 (Real.logb 2 ((m : ℝ) + 2)) := by
      convert htraj.sub hst using 1
      funext u
      simp only [plateauTraj_eq]
      ring
    rw [← intervalIntegral.integral_add hosc_int hst]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [plateauTraj_eq]
    ring
  · refine tendsto_residue hk ?_
    refine (hGdiff.differentiableAt ?_).continuousAt
    refine (isOpen_lt Complex.continuous_re continuous_const).mem_nhds ?_
    simp only [mem_ofPred_eq, Complex.intCast_re]
    have : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hk).2
    linarith

end MellinAveraging.PlateauLindeberg

import MellinAveraging.I5FK.LowPass
import MellinAveraging.CorrelatedDiag.PhaseLink

/-!
# The prime-kernel covariance against the grid low-pass covariance (input I5, §2.2–§2.3)

Setting: `L` sites (`i : Fin L` is the paper's site `i + 1`), the prime scale `m ≥ 1`,
`Ω = 2^m`, `Q = 2^{(8m)^2}`, `S = primeWindow m`, `h̄ = L^{-1/3}`, `θ₀ = Ω h̄`,
`δ = 8c√(log 2) - log 2`, and the edge window of depth `M` (`0 ≤ M ≤ L/4`):
site `i` is in the window iff `L - (i+1) ≤ M`.

* `bandSinc Ω w = sin(Ωw)/(πw)` (`Ω/π` at `0`) `= (1/π)∫_0^Ω cos(ωw) dω`
  (`bandSinc_eq_integral`); `|bandSinc| ≤ Ω/π`, and it is `Ω²/(2π)`-Lipschitz.
  `lowPass_mul_eq`: `lowPass (Ω h) k = h · bandSinc Ω (h k)`.
* `abs_kappa_sub_bandSinc_le`: the PNT comparison `|κ(z) - bandSinc Ω z| ≤
  (K/π) e^{-δm} (3 + Ω|z|)` for **all** `z` (the case `z = 0` included).
* Window geometry (`rpow_neg_third_window`, `rpow_neg_sixth_window`, `abs_ySpacing_le`):
  on `[L - M, L]`, `h̄ ≤ x^{-1/3} ≤ h̄(1 + M/(2L))`, and
  `|y_i - y_j - h̄(i - j)| ≤ h̄ (M/(2L)) M` (mean value theorem).
* **`abs_cov_primeM_sub_lowPass_le`**: for `i, j` in the window,
  `|c_i c_j κ(y_i - y_j) - 2 lowPass θ₀ (i - j)| ≤ kernelErr K c L m M`, with the explicit
  `E_ker = (9/4) h̄ (K/π) e^{-δm} (3 + (6/5) Ω h̄ M) + h̄ (M/L)(Ω/π)
           + 2h̄ (Ω²/(2π)) (h̄ M²/(2L))`
  (PNT piece + amplitude piece + spacing piece).
* **`quadForm_paper_sub_grid_le`**: for weights `w` supported in the window,
  `|Σ_{ij} w_i w_j (C^P_{ij} - 2 lowPass θ₀ (i - j))| ≤ (Σ|w_i|)² E_ker`.
* With `LowPass` (`quadForm_lowPass_le_sum_sq`): `quadForm_paper_le_white`
  (`Σ w w C^P ≤ 2Σw² + (Σ|w|)² E_ker`, if `θ₀ ≤ π`) and `quadForm_paper_ge_grid`
  (`Σ w w C^P ≥ 2 Σ w w lowPass θ₀ - (Σ|w|)² E_ker`).

Labels: `PROOF.md` §2.2–§2.3 (Lemmas 2.2, 2.3) of input (I5); paper `sec:Tridiag`.
-/

open Real MeasureTheory
open MellinAveraging.PrimeNoise MellinAveraging.CorrelatedDiag

namespace MellinAveraging.I5FK

noncomputable section

/-! ### The band-limited sinc kernel -/

/-- The band-limited sinc kernel `sin(Ωw)/(πw)`, `Ω/π` at `w = 0`. -/
def bandSinc (Ω w : ℝ) : ℝ := if w = 0 then Ω / π else Real.sin (Ω * w) / (π * w)

/-- `bandSinc Ω w = (1/π) ∫_0^Ω cos(ωw) dω`. -/
theorem bandSinc_eq_integral (Ω w : ℝ) :
    bandSinc Ω w = (1 / π) * ∫ ω in (0 : ℝ)..Ω, Real.cos (ω * w) := by
  rw [integral_cos_mul_const, bandSinc]
  by_cases hw : w = 0
  · rw [ite_eq_left hw, ite_eq_left hw]
    field_simp
    ring
  · rw [ite_eq_right hw, ite_eq_right hw, zero_mul, Real.sin_zero, sub_zero]
    field_simp

lemma intervalIntegrable_cos_mul (w a b : ℝ) :
    IntervalIntegrable (fun ω : ℝ => Real.cos (ω * w)) volume a b :=
  (by fun_prop : Continuous fun ω : ℝ => Real.cos (ω * w)).intervalIntegrable a b

/-- `|bandSinc Ω w| ≤ Ω/π`. -/
theorem abs_bandSinc_le {Ω : ℝ} (hΩ : 0 ≤ Ω) (w : ℝ) : |bandSinc Ω w| ≤ Ω / π := by
  rw [bandSinc_eq_integral, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  have h : |∫ ω in (0 : ℝ)..Ω, Real.cos (ω * w)| ≤ Ω := by
    calc |∫ ω in (0 : ℝ)..Ω, Real.cos (ω * w)|
        ≤ ∫ ω in (0 : ℝ)..Ω, |Real.cos (ω * w)| :=
          intervalIntegral.abs_integral_le_integral_abs hΩ
      _ ≤ ∫ _ in (0 : ℝ)..Ω, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hΩ (intervalIntegrable_cos_mul w 0 Ω).abs
            intervalIntegrable_const fun ω _ => Real.abs_cos_le_one _
      _ = Ω := by simp
  calc 1 / π * |∫ ω in (0 : ℝ)..Ω, Real.cos (ω * w)| ≤ 1 / π * Ω :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = Ω / π := by ring

/-- `bandSinc Ω` is `Ω²/(2π)`-Lipschitz. -/
theorem abs_bandSinc_sub_le {Ω : ℝ} (hΩ : 0 ≤ Ω) (a b : ℝ) :
    |bandSinc Ω a - bandSinc Ω b| ≤ Ω ^ 2 / (2 * π) * |a - b| := by
  rw [bandSinc_eq_integral, bandSinc_eq_integral, ← mul_sub,
    ← intervalIntegral.integral_sub (intervalIntegrable_cos_mul a 0 Ω)
      (intervalIntegrable_cos_mul b 0 Ω),
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  have h : |∫ ω in (0 : ℝ)..Ω, (Real.cos (ω * a) - Real.cos (ω * b))| ≤ Ω ^ 2 / 2 * |a - b| := by
    calc |∫ ω in (0 : ℝ)..Ω, (Real.cos (ω * a) - Real.cos (ω * b))|
        ≤ ∫ ω in (0 : ℝ)..Ω, |Real.cos (ω * a) - Real.cos (ω * b)| :=
          intervalIntegral.abs_integral_le_integral_abs hΩ
      _ ≤ ∫ ω in (0 : ℝ)..Ω, ω * |a - b| := by
          refine intervalIntegral.integral_mono_on hΩ
            ((intervalIntegrable_cos_mul a 0 Ω).sub (intervalIntegrable_cos_mul b 0 Ω)).abs
            ((by fun_prop : Continuous fun ω : ℝ => ω * |a - b|).intervalIntegrable _ _)
            fun ω hω => ?_
          calc |Real.cos (ω * a) - Real.cos (ω * b)| ≤ |ω * a - ω * b| :=
                Real.abs_cos_sub_cos_le _ _
            _ = ω * |a - b| := by rw [← mul_sub, abs_mul, abs_of_nonneg hω.1]
      _ = Ω ^ 2 / 2 * |a - b| := by
          rw [intervalIntegral.integral_mul_const, integral_id]
          ring
  calc 1 / π * |∫ ω in (0 : ℝ)..Ω, (Real.cos (ω * a) - Real.cos (ω * b))|
      ≤ 1 / π * (Ω ^ 2 / 2 * |a - b|) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = Ω ^ 2 / (2 * π) * |a - b| := by ring

/-- The grid low-pass kernel is the sampled band-limited sinc:
`lowPass (Ω h) k = h · bandSinc Ω (h k)`. -/
theorem lowPass_mul_eq {h : ℝ} (hh : 0 < h) (Ω : ℝ) (k : ℤ) :
    lowPass (Ω * h) k = h * bandSinc Ω (h * k) := by
  unfold lowPass bandSinc
  by_cases hk : k = 0
  · subst hk
    simp only [ite_true, Int.cast_zero, mul_zero]
    ring
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hhk : h * k ≠ 0 := mul_ne_zero hh.ne' hk'
    rw [ite_eq_right hk, ite_eq_right hhk, show Ω * h * k = Ω * (h * k) by ring]
    field_simp

/-! ### The prime kernel against the band-limited sinc (PNT) -/

/-- **PNT comparison for all `z`**: `|κ(z) - bandSinc Ω z| ≤ (K/π) e^{-δ m} (3 + Ω|z|)`,
`Ω = 2^m`, `Q = 2^{(8m)^2}`, `δ = 8c√(log 2) - log 2`. -/
theorem abs_kappa_sub_bandSinc_le {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c) {m : ℕ}
    (hm : 1 ≤ m) (z : ℝ) :
    |kappa (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) z - bandSinc (2 ^ m) z|
      ≤ K / π * Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m)
          * (3 + 2 ^ m * |z|) := by
  rw [kappa_eq (by positivity)]
  by_cases hz : z = 0
  · subst hz
    rw [bandSinc, ite_eq_left rfl]
    simp only [mul_zero, Real.cos_zero, mul_one, abs_zero, add_zero]
    have hQ2 : (2 : ℝ) ≤ 2 ^ ((8 * m) ^ 2) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ((8 * m) ^ 2) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ (by omega))
    have hfloor : ⌊(2 : ℝ) ^ ((8 * m) ^ 2)⌋₊ = 2 ^ ((8 * m) ^ 2) := by
      rw [show (2 : ℝ) ^ ((8 * m) ^ 2) = ((2 ^ ((8 * m) ^ 2) : ℕ) : ℝ) by push_cast; rfl,
        Nat.floor_natCast]
    have key := prime_sum_vs_integral hPNT hc hQ2 (F := fun _ => (1 : ℝ)) (F' := fun _ => 0)
      (fun s => hasDerivAt_const s 1) continuous_const (M := 1) (fun s _ => by simp)
    rw [hfloor, (exp_error_at_Q c m).2] at key
    simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, abs_zero,
      intervalIntegral.integral_zero, add_zero] at key
    unfold primeWindow
    set δ := 8 * c * Real.sqrt (Real.log 2) - Real.log 2
    set s := ∑ p ∈ Finset.filter Nat.Prime
      (Finset.Ioc (2 ^ ((8 * m) ^ 2)) ⌊exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊), Real.log p / p
    rw [show (2 : ℝ) ^ m / π * s - 2 ^ m / π = 2 ^ m / π * (s - 1) by ring, abs_mul,
      abs_of_pos (by positivity)]
    calc 2 ^ m / π * |s - 1| ≤ 2 ^ m / π * (K * (((2 : ℝ) ^ m)⁻¹ * Real.exp (-δ * m)) * 3) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = K / π * Real.exp (-δ * m) * 3 := by
          field_simp
  · rw [bandSinc, ite_eq_right hz]
    exact covariance_vs_sinc hPNT hc hm hz

/-! ### Window geometry -/

lemma rpow_neg_third_cube_mul {a : ℝ} (ha : 0 < a) : (a ^ (-(1 : ℝ) / 3)) ^ 3 * a = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le,
    show (-(1 : ℝ) / 3 * ((3 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
    inv_mul_cancel₀ ha.ne']

/-- `(1 - x)^{-1/3} ≤ 1 + x/2` for `0 ≤ x ≤ 1/4`. -/
lemma one_sub_rpow_neg_third_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    (1 - x) ^ (-(1 : ℝ) / 3) ≤ 1 + x / 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hu0 : 0 ≤ (1 - x) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg h1x.le _
  have hcube := rpow_neg_third_cube_mul h1x
  rw [← pow_le_pow_iff_left₀ hu0 (by linarith) (by norm_num : (3 : ℕ) ≠ 0)]
  have h14 : 0 ≤ 1 / 4 - x := by linarith
  have hpoly : 1 ≤ (1 + x / 2) ^ 3 * (1 - x) := by
    nlinarith [mul_nonneg hx0 h14, mul_nonneg (mul_nonneg hx0 hx0) h14,
      mul_nonneg (mul_nonneg (mul_nonneg hx0 hx0) hx0) h14, mul_nonneg hx0 hx0,
      mul_nonneg (mul_nonneg hx0 hx0) hx0]
  exact le_of_mul_le_mul_right (by rw [hcube]; exact hpoly) h1x

/-- **The prefactor scale on the window**: for `L - M ≤ t ≤ L`, `0 ≤ M ≤ L/4`,
`L^{-1/3} ≤ t^{-1/3} ≤ L^{-1/3} (1 + M/(2L))`. -/
lemma rpow_neg_third_window {L M : ℝ} (hL : 0 < L) (hM0 : 0 ≤ M) (hML : M ≤ L / 4) {t : ℝ}
    (ht1 : L - M ≤ t) (ht2 : t ≤ L) :
    L ^ (-(1 : ℝ) / 3) ≤ t ^ (-(1 : ℝ) / 3) ∧
      t ^ (-(1 : ℝ) / 3) ≤ L ^ (-(1 : ℝ) / 3) * (1 + M / (2 * L)) := by
  have hLM : 0 < L - M := by linarith
  have ht : 0 < t := by linarith
  have hx1 : M / L ≤ 1 / 4 := by rw [div_le_iff₀ hL]; linarith
  have hx0 : 0 ≤ M / L := div_nonneg hM0 hL.le
  constructor
  · exact Real.rpow_le_rpow_of_nonpos ht ht2 (by norm_num)
  · calc t ^ (-(1 : ℝ) / 3) ≤ (L - M) ^ (-(1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_nonpos hLM ht1 (by norm_num)
      _ = L ^ (-(1 : ℝ) / 3) * (1 - M / L) ^ (-(1 : ℝ) / 3) := by
          rw [← Real.mul_rpow hL.le (by linarith)]
          congr 1
          field_simp
      _ ≤ L ^ (-(1 : ℝ) / 3) * (1 + M / L / 2) :=
          mul_le_mul_of_nonneg_left (one_sub_rpow_neg_third_le hx0 hx1) (by positivity)
      _ = L ^ (-(1 : ℝ) / 3) * (1 + M / (2 * L)) := by ring

/-- The same for the product prefactor: for `(L - M)² ≤ P ≤ L²`,
`L^{-1/3} ≤ P^{-1/6} ≤ L^{-1/3} (1 + M/(2L))`. -/
lemma rpow_neg_sixth_window {L M : ℝ} (hL : 0 < L) (hM0 : 0 ≤ M) (hML : M ≤ L / 4) {P : ℝ}
    (hP1 : (L - M) ^ 2 ≤ P) (hP2 : P ≤ L ^ 2) :
    L ^ (-(1 : ℝ) / 3) ≤ P ^ (-(1 : ℝ) / 6) ∧
      P ^ (-(1 : ℝ) / 6) ≤ L ^ (-(1 : ℝ) / 3) * (1 + M / (2 * L)) := by
  have hsq : ∀ a : ℝ, 0 ≤ a → (a ^ 2) ^ (-(1 : ℝ) / 6) = a ^ (-(1 : ℝ) / 3) := fun a ha => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    congr 1
    norm_num
  have hLM : 0 < L - M := by linarith
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hP1
  have hw := rpow_neg_third_window hL hM0 hML (t := L - M) le_rfl (by linarith)
  constructor
  · rw [← hsq L hL.le]
    exact Real.rpow_le_rpow_of_nonpos hP hP2 (by norm_num)
  · calc P ^ (-(1 : ℝ) / 6) ≤ ((L - M) ^ 2) ^ (-(1 : ℝ) / 6) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hP1 (by norm_num)
      _ = (L - M) ^ (-(1 : ℝ) / 3) := hsq _ hLM.le
      _ ≤ L ^ (-(1 : ℝ) / 3) * (1 + M / (2 * L)) := hw.2

/-- **Spacing of the rank coordinates on the window** (mean value theorem for
`f(x) = (3/2) x^{2/3} - L^{-1/3} x`, `f'(x) = x^{-1/3} - L^{-1/3}`): for `s, t ∈ [L - M, L]`,
`|(3/2)s^{2/3} - (3/2)t^{2/3} - L^{-1/3}(s - t)| ≤ L^{-1/3} (M/(2L)) M`. -/
lemma abs_ySpacing_le {L M : ℝ} (hL : 0 < L) (hM0 : 0 ≤ M) (hML : M ≤ L / 4) {s t : ℝ}
    (hs1 : L - M ≤ s) (hs2 : s ≤ L) (ht1 : L - M ≤ t) (ht2 : t ≤ L) :
    |3 / 2 * s ^ ((2 : ℝ) / 3) - 3 / 2 * t ^ ((2 : ℝ) / 3) - L ^ (-(1 : ℝ) / 3) * (s - t)|
      ≤ L ^ (-(1 : ℝ) / 3) * (M / (2 * L)) * M := by
  set hb := L ^ (-(1 : ℝ) / 3) with hhb
  set f : ℝ → ℝ := fun x => 3 / 2 * x ^ ((2 : ℝ) / 3) - hb * x with hf
  have hderiv : ∀ x ∈ Set.Icc (L - M) L,
      HasDerivWithinAt f (x ^ (-(1 : ℝ) / 3) - hb) (Set.Icc (L - M) L) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 := Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl hx0.ne')
    have h2 := (h1.const_mul (3 / 2)).sub ((hasDerivAt_id' x).const_mul hb)
    have e : 3 / 2 * ((2 : ℝ) / 3 * x ^ ((2 : ℝ) / 3 - 1)) - hb * 1
        = x ^ (-(1 : ℝ) / 3) - hb := by
      rw [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num]
      ring
    rw [e] at h2
    exact h2.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (L - M) L, ‖x ^ (-(1 : ℝ) / 3) - hb‖ ≤ hb * (M / (2 * L)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := rpow_neg_third_window hL hM0 hML hx.1 hx.2
    rw [← hhb] at h1 h2
    have e : hb * (1 + M / (2 * L)) = hb + hb * (M / (2 * L)) := by ring
    rw [Real.norm_eq_abs, abs_le]
    have hb0 : 0 ≤ hb * (M / (2 * L)) := by positivity
    constructor <;> linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc _ _)
    ⟨ht1, ht2⟩ ⟨hs1, hs2⟩
  simp only [hf, Real.norm_eq_abs] at key
  have hst : |s - t| ≤ M := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  calc |3 / 2 * s ^ ((2 : ℝ) / 3) - 3 / 2 * t ^ ((2 : ℝ) / 3) - hb * (s - t)|
      = |3 / 2 * s ^ ((2 : ℝ) / 3) - hb * s - (3 / 2 * t ^ ((2 : ℝ) / 3) - hb * t)| := by
        congr 1; ring
    _ ≤ hb * (M / (2 * L)) * |s - t| := key
    _ ≤ hb * (M / (2 * L)) * M := mul_le_mul_of_nonneg_left hst (by positivity)

/-! ### The pointwise kernel comparison -/

/-- The explicit pointwise kernel error
`E_ker = (9/4) h̄ (K/π) e^{-δm} (3 + (6/5) Ω h̄ M) + h̄ (M/L)(Ω/π) + 2h̄ (Ω²/(2π)) (h̄ M²/(2L))`,
`h̄ = L^{-1/3}`, `Ω = 2^m`, `δ = 8c√(log 2) - log 2`: PNT piece, amplitude piece, spacing
piece. -/
def kernelErr (K c : ℝ) (L m : ℕ) (M : ℝ) : ℝ :=
  9 / 4 * (L : ℝ) ^ (-(1 : ℝ) / 3) *
      (K / π * Real.exp (-(8 * c * Real.sqrt (Real.log 2) - Real.log 2) * m) *
        (3 + 6 / 5 * (2 : ℝ) ^ m * (L : ℝ) ^ (-(1 : ℝ) / 3) * M))
    + (L : ℝ) ^ (-(1 : ℝ) / 3) * (M / L) * ((2 : ℝ) ^ m / π)
    + 2 * (L : ℝ) ^ (-(1 : ℝ) / 3) * (((2 : ℝ) ^ m) ^ 2 / (2 * π)) *
        ((L : ℝ) ^ (-(1 : ℝ) / 3) * M ^ 2 / (2 * L))

/-- **Pointwise kernel comparison** (sites as natural numbers, `i + 1 ≤ L`): for `i, j` in
the window of depth `M`,
`|c_i c_j κ(y_i - y_j) - 2 lowPass θ₀ (i - j)| ≤ E_ker`, `θ₀ = 2^m L^{-1/3}`. -/
theorem abs_cSite_kappa_sub_lowPass_le {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c)
    {m : ℕ} (hm : 1 ≤ m) {L : ℕ} (hL : 1 ≤ L) {M : ℝ} (hM0 : 0 ≤ M) (hML : M ≤ (L : ℝ) / 4)
    {i j : ℕ} (hi1 : (i : ℝ) + 1 ≤ L) (hi : (L : ℝ) - ((i : ℝ) + 1) ≤ M)
    (hj1 : (j : ℝ) + 1 ≤ L) (hj : (L : ℝ) - ((j : ℝ) + 1) ≤ M) :
    |cSite i * cSite j * kappa (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) (ySite i - ySite j)
        - 2 * lowPass (2 ^ m * (L : ℝ) ^ (-(1 : ℝ) / 3)) ((i : ℤ) - (j : ℤ))|
      ≤ kernelErr K c L m M := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hK := hPNT.K_nonneg
  have hPNTz := abs_kappa_sub_bandSinc_le hPNT hc hm (ySite i - ySite j)
  rw [kernelErr]
  set δ := 8 * c * Real.sqrt (Real.log 2) - Real.log 2 with hδ
  set Lr : ℝ := (L : ℝ) with hLr
  set hb := Lr ^ (-(1 : ℝ) / 3) with hhb
  set Ω : ℝ := 2 ^ m with hΩ
  set κ := kappa Ω (2 ^ ((8 * m) ^ 2)) (primeWindow m) with hκ
  set z := ySite i - ySite j with hz
  set k : ℝ := (i : ℝ) - (j : ℝ) with hk
  set r := M / (2 * Lr) with hr
  set E := K / π * Real.exp (-δ * m) with hE
  have hb0 : 0 < hb := Real.rpow_pos_of_pos hLpos _
  have hΩ0 : 0 < Ω := by positivity
  have hE0 : 0 ≤ E := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 8 := by rw [hr, div_le_iff₀ (by positivity)]; linarith
  -- the grid kernel as the sampled sinc
  have hlow : lowPass (Ω * hb) ((i : ℤ) - (j : ℤ)) = hb * bandSinc Ω (hb * k) := by
    rw [lowPass_mul_eq hb0]
    push_cast
    rfl
  -- amplitudes
  have hx1 : (Lr - M) ^ 2 ≤ ((i : ℝ) + 1) * ((j : ℝ) + 1) := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have hx2 : ((i : ℝ) + 1) * ((j : ℝ) + 1) ≤ Lr ^ 2 := by
    rw [sq]; exact mul_le_mul hi1 hj1 (by positivity) (by positivity)
  obtain ⟨hP1, hP2⟩ := rpow_neg_sixth_window hLpos hM0 hML hx1 hx2
  rw [← hhb] at hP1
  rw [← hhb, ← hr] at hP2
  have hcc : cSite i * cSite j = 2 * (((i : ℝ) + 1) * ((j : ℝ) + 1)) ^ (-(1 : ℝ) / 6) :=
    cSite_mul i j
  have hcc_abs : |cSite i * cSite j| ≤ 9 / 4 * hb := by
    rw [hcc, abs_of_nonneg (by positivity)]
    nlinarith
  have hcc_sub : |cSite i * cSite j - 2 * hb| ≤ hb * (M / Lr) := by
    have e : hb * (M / Lr) = 2 * (hb * r) := by rw [hr]; field_simp
    rw [hcc, abs_le, e]
    constructor <;> nlinarith
  -- spacing
  have hsp := abs_ySpacing_le hLpos hM0 hML (by linarith : Lr - M ≤ (i : ℝ) + 1) hi1
    (by linarith : Lr - M ≤ (j : ℝ) + 1) hj1
  rw [← hhb, ← hr] at hsp
  have hzk : |z - hb * k| ≤ hb * r * M := by
    have e : z - hb * k = 3 / 2 * ((i : ℝ) + 1) ^ ((2 : ℝ) / 3) - 3 / 2 * ((j : ℝ) + 1) ^ ((2 : ℝ) / 3)
        - hb * (((i : ℝ) + 1) - ((j : ℝ) + 1)) := by
      rw [hz, hk, ySite, ySite]; ring
    rw [e]; exact hsp
  have hk_abs : |k| ≤ M := by
    rw [hk]; exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hz_abs : |z| ≤ 6 / 5 * hb * M := by
    have h1 : |z| ≤ |hb * k| + |z - hb * k| := by
      have := abs_add_le (hb * k) (z - hb * k)
      rwa [add_sub_cancel] at this
    rw [abs_mul, abs_of_pos hb0] at h1
    have h2 : hb * |k| ≤ hb * M := mul_le_mul_of_nonneg_left hk_abs hb0.le
    have h3 : hb * r * M ≤ hb * (1 / 8) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 hb0.le) hM0
    nlinarith
  -- the three pieces
  have hT1 : |cSite i * cSite j| * |κ z - bandSinc Ω z|
      ≤ 9 / 4 * hb * (E * (3 + 6 / 5 * Ω * hb * M)) := by
    have h : |κ z - bandSinc Ω z| ≤ E * (3 + 6 / 5 * Ω * hb * M) := by
      refine le_trans hPNTz (mul_le_mul_of_nonneg_left ?_ hE0)
      have : Ω * |z| ≤ Ω * (6 / 5 * hb * M) := mul_le_mul_of_nonneg_left hz_abs hΩ0.le
      linarith
    exact mul_le_mul hcc_abs h (abs_nonneg _) (by positivity)
  have hT2 : |cSite i * cSite j - 2 * hb| * |bandSinc Ω z| ≤ hb * (M / Lr) * (Ω / π) :=
    mul_le_mul hcc_sub (abs_bandSinc_le hΩ0.le z) (abs_nonneg _) (by positivity)
  have hT3 : |2 * hb| * |bandSinc Ω z - bandSinc Ω (hb * k)|
      ≤ 2 * hb * (Ω ^ 2 / (2 * π)) * (hb * M ^ 2 / (2 * Lr)) := by
    rw [abs_of_pos (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (abs_bandSinc_sub_le hΩ0.le z (hb * k)) ?_
    refine mul_le_mul_of_nonneg_left (le_trans hzk (le_of_eq ?_)) (by positivity)
    rw [hr]; ring
  -- assemble
  rw [hlow]
  have e : cSite i * cSite j * κ z - 2 * (hb * bandSinc Ω (hb * k))
      = cSite i * cSite j * (κ z - bandSinc Ω z) + (cSite i * cSite j - 2 * hb) * bandSinc Ω z
        + 2 * hb * (bandSinc Ω z - bandSinc Ω (hb * k)) := by ring
  rw [e]
  refine le_trans (abs_add_le _ _) ?_
  refine add_le_add (le_trans (abs_add_le _ _) ?_) ?_
  · rw [abs_mul, abs_mul]
    exact add_le_add hT1 hT2
  · rw [abs_mul]
    exact hT3

/-- **Pointwise kernel comparison on the window** (`i : Fin L` is the paper's site `i + 1`):
`|C^P_{ij} - 2 lowPass θ₀ (i - j)| ≤ E_ker` for `i, j` in the window of depth `M`. -/
theorem abs_cov_primeM_sub_lowPass_le {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c)
    {m : ℕ} (hm : 1 ≤ m) {L : ℕ} (hL : 1 ≤ L) {M : ℝ} (hM0 : 0 ≤ M) (hML : M ≤ (L : ℝ) / 4)
    {i j : Fin L} (hi : (L : ℝ) - (((i : ℕ) : ℝ) + 1) ≤ M)
    (hj : (L : ℝ) - (((j : ℕ) : ℝ) + 1) ≤ M) :
    |cov (primeM (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) (L := L)) i j
        - 2 * lowPass (2 ^ m * (L : ℝ) ^ (-(1 : ℝ) / 3)) (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))|
      ≤ kernelErr K c L m M := by
  rw [cov_primeM]
  have hi1 : ((i : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast i.isLt
  have hj1 : ((j : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast j.isLt
  exact abs_cSite_kappa_sub_lowPass_le hPNT hc hm hL hM0 hML hi1 hi hj1 hj

/-! ### Quadratic forms -/

/-- A quadratic form with entries bounded by `E` on the support of `w`. -/
lemma abs_quadForm_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → ι → ℝ) (E : ℝ)
    (h : ∀ i j, w i ≠ 0 → w j ≠ 0 → |A i j| ≤ E) :
    |∑ i, ∑ j, w i * w j * A i j| ≤ (∑ i, |w i|) ^ 2 * E := by
  have key : ∀ i j, |w i * w j * A i j| ≤ |w i| * |w j| * E := by
    intro i j
    by_cases hi : w i = 0
    · simp [hi]
    by_cases hj : w j = 0
    · simp [hj]
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h i j hi hj) (by positivity)
  calc |∑ i, ∑ j, w i * w j * A i j| ≤ ∑ i, |∑ j, w i * w j * A i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |w i * w j * A i j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |w i| * |w j| * E :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = (∑ i, |w i|) ^ 2 * E := by
        rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
        simp_rw [Finset.sum_mul]

/-- **The deliverable**: for weights supported in the window of depth `M`,
`|Σ_{ij} w_i w_j (C^P_{ij} - 2 lowPass θ₀ (i - j))| ≤ (Σ_i |w_i|)² E_ker`,
`C^P = cov primeM` the paper's Gaussian-model covariance, `θ₀ = 2^m L^{-1/3}`. -/
theorem quadForm_paper_sub_grid_le {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c)
    {m : ℕ} (hm : 1 ≤ m) {L : ℕ} (hL : 1 ≤ L) {M : ℝ} (hM0 : 0 ≤ M) (hML : M ≤ (L : ℝ) / 4)
    (w : Fin L → ℝ) (hw : ∀ i : Fin L, M < (L : ℝ) - (((i : ℕ) : ℝ) + 1) → w i = 0) :
    |∑ i, ∑ j, w i * w j *
        (cov (primeM (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) (L := L)) i j
          - 2 * lowPass (2 ^ m * (L : ℝ) ^ (-(1 : ℝ) / 3)) (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)))|
      ≤ (∑ i, |w i|) ^ 2 * kernelErr K c L m M := by
  refine abs_quadForm_le w _ _ fun i j hi hj => ?_
  exact abs_cov_primeM_sub_lowPass_le hPNT hc hm hL hM0 hML
    (le_of_not_gt fun h => hi (hw i h)) (le_of_not_gt fun h => hj (hw j h))

lemma quadForm_sub_split {ι : Type*} [Fintype ι] (w : ι → ℝ) (A B : ι → ι → ℝ) :
    ∑ i, ∑ j, w i * w j * A i j
      = ∑ i, ∑ j, w i * w j * (A i j - 2 * B i j) + 2 * ∑ i, ∑ j, w i * w j * B i j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The paper's Gaussian model is dominated by white noise up to `E_ker`**: if `θ₀ ≤ π`,
for weights supported in the window,
`Σ_{ij} w_i w_j C^P_{ij} ≤ 2 Σ_i w_i² + (Σ_i |w_i|)² E_ker`. -/
theorem quadForm_paper_le_white {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c)
    {m : ℕ} (hm : 1 ≤ m) {L : ℕ} (hL : 1 ≤ L) {M : ℝ} (hM0 : 0 ≤ M) (hML : M ≤ (L : ℝ) / 4)
    (hθ : (2 : ℝ) ^ m * (L : ℝ) ^ (-(1 : ℝ) / 3) ≤ π)
    (w : Fin L → ℝ) (hw : ∀ i : Fin L, M < (L : ℝ) - (((i : ℕ) : ℝ) + 1) → w i = 0) :
    ∑ i, ∑ j, w i * w j * cov (primeM (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) (L := L)) i j
      ≤ 2 * ∑ i, w i ^ 2 + (∑ i, |w i|) ^ 2 * kernelErr K c L m M := by
  have hinj : Function.Injective fun i : Fin L => ((i : ℕ) : ℤ) := by
    intro a b h
    simp only [Nat.cast_inj] at h
    exact Fin.ext h
  have hG := quadForm_lowPass_le_sum_sq hinj w hθ
  have hD := quadForm_paper_sub_grid_le hPNT hc hm hL hM0 hML w hw
  have hs := quadForm_sub_split w
    (fun i j : Fin L => cov (primeM (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) (L := L)) i j)
    (fun i j : Fin L => lowPass (2 ^ m * (L : ℝ) ^ (-(1 : ℝ) / 3)) (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)))
  beta_reduce at hs hG
  have h1 := le_abs_self (∑ i, ∑ j, w i * w j *
        (cov (primeM (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) (L := L)) i j
          - 2 * lowPass (2 ^ m * (L : ℝ) ^ (-(1 : ℝ) / 3)) (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))))
  linarith

/-- **The paper's Gaussian model dominates the grid low-pass model up to `E_ker`**: for
weights supported in the window,
`Σ_{ij} w_i w_j C^P_{ij} ≥ 2 Σ_{ij} w_i w_j lowPass θ₀ (i - j) - (Σ_i |w_i|)² E_ker`. -/
theorem quadForm_paper_ge_grid {K c : ℝ} (hPNT : PNTErrorTerm K c) (hc : 0 ≤ c)
    {m : ℕ} (hm : 1 ≤ m) {L : ℕ} (hL : 1 ≤ L) {M : ℝ} (hM0 : 0 ≤ M) (hML : M ≤ (L : ℝ) / 4)
    (w : Fin L → ℝ) (hw : ∀ i : Fin L, M < (L : ℝ) - (((i : ℕ) : ℝ) + 1) → w i = 0) :
    2 * ∑ i, ∑ j, w i * w j *
        lowPass (2 ^ m * (L : ℝ) ^ (-(1 : ℝ) / 3)) (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))
      - (∑ i, |w i|) ^ 2 * kernelErr K c L m M
      ≤ ∑ i, ∑ j, w i * w j *
          cov (primeM (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) (L := L)) i j := by
  have hD := quadForm_paper_sub_grid_le hPNT hc hm hL hM0 hML w hw
  have hs := quadForm_sub_split w
    (fun i j : Fin L => cov (primeM (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) (L := L)) i j)
    (fun i j : Fin L => lowPass (2 ^ m * (L : ℝ) ^ (-(1 : ℝ) / 3)) (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)))
  beta_reduce at hs
  have h1 := neg_abs_le (∑ i, ∑ j, w i * w j *
        (cov (primeM (2 ^ m) (2 ^ ((8 * m) ^ 2)) (primeWindow m) (L := L)) i j
          - 2 * lowPass (2 ^ m * (L : ℝ) ^ (-(1 : ℝ) / 3)) (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))))
  linarith

end

end MellinAveraging.I5FK

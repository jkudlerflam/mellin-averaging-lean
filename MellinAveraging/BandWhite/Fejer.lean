import Mathlib
import MellinAveraging.PrimeNoise

/-!
# The Fejér kernel: continuum, lattice, and the PNT comparison (band vs white, §3)

Notation: `Ω > 0` the band edge, `h̄ > 0` the lattice spacing, `θ₀ = Ω h̄`.

* **Continuum Fejér kernel** `fejer Ω z = (1 - cos Ωz)/(πΩz²) = 2 sin²(Ωz/2)/(πΩz²)`
  (`Ω/(2π)` at `0`), `= (Ω/π) ∫_0^1 (1-s) cos(Ωzs) ds = (1/π)∫_0^Ω (1 - ω/Ω) cos(ωz) dω`
  (`fejer_eq_integral`); `|fejer Ω z| ≤ Ω/(2π)` (`abs_fejer_le`), and it is
  `Ω²/(6π)`-Lipschitz (`abs_fejer_sub_le`).
* **PNT comparison** (`abs_fejerKappa_sub_fejer_le`): the Fejér-weighted prime kernel
  `κ^F(z) = (Ω/π) Σ_{Q<p≤eQ} (log p/p)(1 - log(p/Q)) cos(Ω log(p/Q) z)` differs from
  `fejer Ω z` by at most `(Ω/π) K e^{-c√(log Q)} (4 + Ω|z|)` (summation by parts,
  `PrimeNoise.prime_sum_vs_integral` with `F(s) = (1-s)cos(Ωzs)`).
* **Lattice Fejér kernel** `fejerGrid θ₀ n = (θ₀/2π)(sin(θ₀n/2)/(θ₀n/2))²` (`θ₀/2π` at `0`),
  `= h̄ · fejer Ω (h̄ n)` (`fejerGrid_eq_fejer`); `0 ≤ fejerGrid` and
  `fejerGrid θ₀ n ≤ min (θ₀/2π) (2/(πθ₀n²))` (`fejerGrid_le`).
* **Total mass one** (`hasSum_fejerGrid`): `Σ_{n∈ℤ} fejerGrid θ₀ n = 1` for `0 < θ₀ ≤ 2π`
  (from `Σ_{n≥1} cos(nθ₀)/n² = π²/6 - πθ₀/2 + θ₀²/4`, Mathlib's `hasSum_one_div_nat_pow_mul_cos`).
  Hence finite sums are `≤ 1` (`sum_fejerGrid_le_one`), the tail `Σ_{|n|>d} ≤ fejerTail θ₀ (d+1)`,
  `fejerTail θ₀ m = 8/(πθ₀ m)` (`sum_fejerGrid_tail_le`), and centred windows have mass
  `≥ 1 - fejerTail θ₀ (d+1)` (`one_sub_fejerTail_le_sum`).
* **Rows of the lattice kernel** on `Fin D`: `Σ_j fejerGrid θ₀ (i - j) ≤ 1` and
  `≥ 1 - fejerTail θ₀ (min i (D-1-i) + 1)` (`sum_fejerGrid_row_le`, `sum_fejerGrid_row_ge`).
* **Domination** (`quadForm_fejerGrid_le`, Schur test): `Σ_{ij} v_i v_j fejerGrid θ₀ (i-j) ≤ Σ v_i²`
  for `0 < θ₀ ≤ 2π` and distinct integer positions.

Labels: `notes/band_white/PROOF.md` §3.
-/

open Real Finset MeasureTheory

noncomputable section

namespace MellinAveraging.BandWhite

/-! ### The continuum Fejér kernel -/

/-- The Fejér kernel `F_Ω(z) = (1 - cos Ωz)/(πΩz²) = 2 sin²(Ωz/2)/(πΩz²)`, `Ω/(2π)` at `z = 0`. -/
def fejer (Ω z : ℝ) : ℝ :=
  if z = 0 then Ω / (2 * π) else (1 - Real.cos (Ω * z)) / (π * Ω * z ^ 2)

/-- `∫_0^1 (1-s) cos(as) ds = (1 - cos a)/a²` (`a ≠ 0`). -/
lemma integral_one_sub_mul_cos {a : ℝ} (ha : a ≠ 0) :
    ∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (a * s) = (1 - Real.cos a) / a ^ 2 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s => (1 - s) * Real.sin (a * s) / a - Real.cos (a * s) / a ^ 2)
      ((1 - s) * Real.cos (a * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s => a * s) a s := by
      simpa using (hasDerivAt_id s).const_mul a
    have h4 := ((((hasDerivAt_id s).const_sub 1).mul h1.sin).div_const a).sub
      (h1.cos.div_const (a ^ 2))
    refine HasDerivAt.congr_deriv
      (f := fun s => (1 - s) * Real.sin (a * s) / a - Real.cos (a * s) / a ^ 2) h4 ?_
    simp only [id]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => (1 - s) * Real.cos (a * s)).intervalIntegrable _ _)]
  simp only [sub_self, zero_mul, zero_div, mul_zero, Real.cos_zero, Real.sin_zero, mul_one]
  field_simp
  ring

lemma integral_one_sub : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun s : ℝ => s).intervalIntegrable 0 1), integral_id]
  norm_num

lemma integral_one_sub_mul_self : ∫ s in (0 : ℝ)..1, (1 - s) * s = 1 / 6 := by
  have e : (fun s : ℝ => (1 - s) * s) = fun s => s - s ^ 2 := by funext s; ring
  rw [e, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s : ℝ => s).intervalIntegrable 0 1)
    ((continuous_pow 2).intervalIntegrable _ _), integral_id, integral_pow]
  norm_num

/-- **The Fejér kernel as a band-limited integral**: `F_Ω(z) = (Ω/π) ∫_0^1 (1-s) cos(Ωzs) ds`. -/
theorem fejer_eq_integral {Ω : ℝ} (hΩ : Ω ≠ 0) (z : ℝ) :
    fejer Ω z = Ω / π * ∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (Ω * z * s) := by
  unfold fejer
  by_cases hz : z = 0
  · subst hz
    simp only [ite_true, mul_zero, zero_mul, Real.cos_zero, mul_one]
    rw [integral_one_sub]
    ring
  · simp only [hz, ↓reduceIte]
    rw [integral_one_sub_mul_cos (mul_ne_zero hΩ hz)]
    field_simp

lemma intervalIntegrable_one_sub_mul_cos (b : ℝ) :
    IntervalIntegrable (fun s : ℝ => (1 - s) * Real.cos (b * s)) volume 0 1 :=
  (by fun_prop : Continuous fun s : ℝ => (1 - s) * Real.cos (b * s)).intervalIntegrable _ _

/-- `|F_Ω(z)| ≤ Ω/(2π)`. -/
theorem abs_fejer_le {Ω : ℝ} (hΩ : 0 < Ω) (z : ℝ) : |fejer Ω z| ≤ Ω / (2 * π) := by
  rw [fejer_eq_integral hΩ.ne', abs_mul, abs_of_pos (by positivity : 0 < Ω / π)]
  have h : |∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (Ω * z * s)| ≤ 1 / 2 := by
    calc |∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (Ω * z * s)|
        ≤ ∫ s in (0 : ℝ)..1, |(1 - s) * Real.cos (Ω * z * s)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, (1 - s) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (intervalIntegrable_one_sub_mul_cos _).abs
            ((by fun_prop : Continuous fun s : ℝ => 1 - s).intervalIntegrable _ _)
            fun s hs => ?_
          rw [abs_mul, abs_of_nonneg (by linarith [hs.2])]
          exact mul_le_of_le_one_right (by linarith [hs.2]) (Real.abs_cos_le_one _)
      _ = 1 / 2 := integral_one_sub
  calc Ω / π * |∫ s in (0 : ℝ)..1, (1 - s) * Real.cos (Ω * z * s)| ≤ Ω / π * (1 / 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = Ω / (2 * π) := by ring

/-- `F_Ω` is `Ω²/(6π)`-Lipschitz. -/
theorem abs_fejer_sub_le {Ω : ℝ} (hΩ : 0 < Ω) (a b : ℝ) :
    |fejer Ω a - fejer Ω b| ≤ Ω ^ 2 / (6 * π) * |a - b| := by
  rw [fejer_eq_integral hΩ.ne', fejer_eq_integral hΩ.ne', ← mul_sub,
    ← intervalIntegral.integral_sub (intervalIntegrable_one_sub_mul_cos _)
      (intervalIntegrable_one_sub_mul_cos _),
    abs_mul, abs_of_pos (by positivity : 0 < Ω / π)]
  have h : |∫ s in (0 : ℝ)..1, ((1 - s) * Real.cos (Ω * a * s) - (1 - s) * Real.cos (Ω * b * s))|
      ≤ Ω / 6 * |a - b| := by
    calc |∫ s in (0 : ℝ)..1, ((1 - s) * Real.cos (Ω * a * s) - (1 - s) * Real.cos (Ω * b * s))|
        ≤ ∫ s in (0 : ℝ)..1,
            |(1 - s) * Real.cos (Ω * a * s) - (1 - s) * Real.cos (Ω * b * s)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, (1 - s) * s * (Ω * |a - b|) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((intervalIntegrable_one_sub_mul_cos _).sub (intervalIntegrable_one_sub_mul_cos _)).abs
            ((by fun_prop : Continuous fun s : ℝ => (1 - s) * s * (Ω * |a - b|)).intervalIntegrable
              _ _) fun s hs => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [hs.2])]
          have hc : |Real.cos (Ω * a * s) - Real.cos (Ω * b * s)| ≤ s * (Ω * |a - b|) := by
            refine le_trans (Real.abs_cos_sub_cos_le _ _) (le_of_eq ?_)
            rw [show Ω * a * s - Ω * b * s = (s * Ω) * (a - b) by ring, abs_mul,
              abs_of_nonneg (by nlinarith [hs.1])]
            ring
          calc (1 - s) * |Real.cos (Ω * a * s) - Real.cos (Ω * b * s)|
              ≤ (1 - s) * (s * (Ω * |a - b|)) :=
                mul_le_mul_of_nonneg_left hc (by linarith [hs.2])
            _ = (1 - s) * s * (Ω * |a - b|) := by ring
      _ = Ω / 6 * |a - b| := by
          rw [intervalIntegral.integral_mul_const, integral_one_sub_mul_self]
          ring
  calc Ω / π * |∫ s in (0 : ℝ)..1, ((1 - s) * Real.cos (Ω * a * s)
        - (1 - s) * Real.cos (Ω * b * s))| ≤ Ω / π * (Ω / 6 * |a - b|) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = Ω ^ 2 / (6 * π) * |a - b| := by ring

/-- `F_Ω` is even. -/
lemma fejer_neg (Ω z : ℝ) : fejer Ω (-z) = fejer Ω z := by
  unfold fejer
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [neg_eq_zero, hz, ↓reduceIte, mul_neg, Real.cos_neg, neg_sq]

/-! ### The PNT comparison for the Fejér-weighted prime kernel -/

/-- The Fejér-weighted prime kernel
`κ^F(z) = (Ω/π) Σ_{p ∈ S} (log p/p)(1 - log(p/Q)) cos(Ω log(p/Q) z)`. -/
def fejerKappa (Ω Q : ℝ) (S : Finset ℕ) (z : ℝ) : ℝ :=
  Ω / π * ∑ p ∈ S, Real.log p / p * (1 - Real.log (p / Q)) * Real.cos (Ω * Real.log (p / Q) * z)

/-- **PNT comparison for the Fejér kernel** (summation by parts with `F(s) = (1-s)cos(Ωzs)`):
`|κ^F(z) - F_Ω(z)| ≤ (Ω/π) K e^{-c√(log Q)} (4 + Ω|z|)` for the primes `Q < p ≤ eQ`. -/
theorem abs_fejerKappa_sub_fejer_le {K c : ℝ} (hPNT : PrimeNoise.PNTErrorTerm K c) (hc : 0 ≤ c)
    {Q : ℝ} (hQ : 2 ≤ Q) {Ω : ℝ} (hΩ : 0 < Ω) (z : ℝ) :
    |fejerKappa Ω Q (Finset.filter Nat.Prime (Finset.Ioc ⌊Q⌋₊ ⌊exp 1 * Q⌋₊)) z - fejer Ω z|
      ≤ Ω / π * K * Real.exp (-c * Real.sqrt (Real.log Q)) * (4 + Ω * |z|) := by
  have hK := hPNT.K_nonneg
  set F : ℝ → ℝ := fun s => (1 - s) * Real.cos (Ω * z * s) with hFdef
  set F' : ℝ → ℝ := fun s => -Real.cos (Ω * z * s) + (1 - s) * (-Real.sin (Ω * z * s) * (Ω * z))
    with hF'def
  have hF : ∀ s, HasDerivAt F (F' s) s := fun s => by
    have h1 : HasDerivAt (fun s => Ω * z * s) (Ω * z) s := by
      simpa using (hasDerivAt_id s).const_mul (Ω * z)
    have h2 := ((hasDerivAt_id s).const_sub 1).mul h1.cos
    refine HasDerivAt.congr_deriv (f := F) h2 ?_
    simp only [hF'def, id]
    ring
  have hF' : Continuous F' := by rw [hF'def]; fun_prop
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |F s| ≤ 1 := fun s hs => by
    simp only [hFdef]
    rw [abs_mul, abs_of_nonneg (by linarith [hs.2])]
    calc (1 - s) * |Real.cos (Ω * z * s)| ≤ 1 * 1 :=
          mul_le_mul (by linarith [hs.1]) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have key := PrimeNoise.prime_sum_vs_integral hPNT hc hQ hF hF' hM
  have hF'int : ∫ s in (0 : ℝ)..1, |F' s| ≤ 1 + Ω * |z| := by
    calc ∫ s in (0 : ℝ)..1, |F' s| ≤ ∫ _ in (0 : ℝ)..1, (1 + Ω * |z|) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hF'.abs.intervalIntegrable _ _) intervalIntegrable_const (fun s hs => ?_)
          simp only [hF'def]
          have h1s : |1 - s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
          calc |-Real.cos (Ω * z * s) + (1 - s) * (-Real.sin (Ω * z * s) * (Ω * z))|
              ≤ |Real.cos (Ω * z * s)| + |1 - s| * (|Real.sin (Ω * z * s)| * (Ω * |z|)) := by
                refine le_trans (abs_add_le _ _) ?_
                rw [abs_neg, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hΩ]
            _ ≤ 1 + 1 * (1 * (Ω * |z|)) := by
                gcongr
                · exact Real.abs_cos_le_one _
                · exact Real.abs_sin_le_one _
            _ = 1 + Ω * |z| := by ring
      _ = 1 + Ω * |z| := by simp
  have hsum : fejerKappa Ω Q (Finset.filter Nat.Prime (Finset.Ioc ⌊Q⌋₊ ⌊exp 1 * Q⌋₊)) z
      = Ω / π * ∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc ⌊Q⌋₊ ⌊exp 1 * Q⌋₊),
          Real.log p / p * F (Real.log (p / Q)) := by
    unfold fejerKappa
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hFdef]
    ring_nf
  rw [hsum, fejer_eq_integral hΩ.ne', ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Ω / π)]
  set η := Real.exp (-c * Real.sqrt (Real.log Q))
  have hη : 0 ≤ η := (Real.exp_pos _).le
  calc Ω / π * |∑ p ∈ Finset.filter Nat.Prime (Finset.Ioc ⌊Q⌋₊ ⌊exp 1 * Q⌋₊),
        Real.log p / p * F (Real.log (p / Q)) - ∫ s in (0 : ℝ)..1, F s|
      ≤ Ω / π * (K * η * (3 * 1 + ∫ s in (0 : ℝ)..1, |F' s|)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ ≤ Ω / π * (K * η * (3 * 1 + (1 + Ω * |z|))) := by gcongr
    _ = Ω / π * K * η * (4 + Ω * |z|) := by ring

/-! ### The lattice Fejér kernel -/

/-- The lattice Fejér kernel `φ(n) = (θ₀/(2π)) (sin(θ₀ n/2)/(θ₀ n/2))²`, `θ₀/(2π)` at `n = 0`. -/
def fejerGrid (θ₀ : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then θ₀ / (2 * π) else θ₀ / (2 * π) * (Real.sin (θ₀ * n / 2) / (θ₀ * n / 2)) ^ 2

lemma fejerGrid_zero (θ₀ : ℝ) : fejerGrid θ₀ 0 = θ₀ / (2 * π) := by simp [fejerGrid]

/-- Closed form off the origin: `φ(n) = (1 - cos θ₀n)/(π θ₀ n²)`. -/
lemma fejerGrid_of_ne {θ₀ : ℝ} (hθ : θ₀ ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    fejerGrid θ₀ n = (1 - Real.cos (θ₀ * n)) / (π * θ₀ * (n : ℝ) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [fejerGrid]
  simp only [hn, ↓reduceIte]
  have hc : 1 - Real.cos (θ₀ * n) = 2 * Real.sin (θ₀ * n / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ₀ * n / 2)
    rw [show 2 * (θ₀ * (n : ℝ) / 2) = θ₀ * n by ring, Real.cos_sq'] at h2
    linarith
  rw [hc]
  field_simp

/-- The lattice kernel is the sampled continuum kernel: `φ_{Ωh̄}(n) = h̄ F_Ω(h̄ n)`. -/
theorem fejerGrid_eq_fejer {Ω h : ℝ} (hΩ : 0 < Ω) (hh : 0 < h) (n : ℤ) :
    fejerGrid (Ω * h) n = h * fejer Ω (h * n) := by
  by_cases hn : n = 0
  · subst hn
    simp only [fejerGrid_zero, fejer, Int.cast_zero, mul_zero, ite_true]
    ring
  · have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [fejerGrid_of_ne (mul_pos hΩ hh).ne' hn, fejer]
    simp only [mul_ne_zero hh.ne' hn', ↓reduceIte]
    rw [show Ω * (h * (n : ℝ)) = Ω * h * n by ring]
    field_simp

lemma fejerGrid_neg (θ₀ : ℝ) (n : ℤ) : fejerGrid θ₀ (-n) = fejerGrid θ₀ n := by
  unfold fejerGrid
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [neg_eq_zero, hn, ↓reduceIte]
    push_cast
    rw [show θ₀ * -(n : ℝ) / 2 = -(θ₀ * n / 2) by ring, Real.sin_neg, neg_div_neg_eq]

theorem fejerGrid_nonneg {θ₀ : ℝ} (hθ : 0 ≤ θ₀) (n : ℤ) : 0 ≤ fejerGrid θ₀ n := by
  unfold fejerGrid
  split_ifs <;> positivity

/-- `φ(n) ≤ θ₀/(2π)`. -/
theorem fejerGrid_le_center {θ₀ : ℝ} (hθ : 0 ≤ θ₀) (n : ℤ) : fejerGrid θ₀ n ≤ θ₀ / (2 * π) := by
  unfold fejerGrid
  split_ifs with hn
  · exact le_rfl
  · refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_pow]
    rcases eq_or_ne (θ₀ * n / 2) 0 with h0 | h0
    · rw [h0]; simp
    · rw [div_le_one (by positivity)]
      exact sq_le_sq.mpr (Real.abs_sin_le_abs)

/-- `φ(n) ≤ 2/(π θ₀ n²)` for `n ≠ 0`. -/
theorem fejerGrid_le_inv_sq {θ₀ : ℝ} (hθ : 0 < θ₀) {n : ℤ} (hn : n ≠ 0) :
    fejerGrid θ₀ n ≤ 2 / (π * θ₀ * (n : ℝ) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [fejerGrid_of_ne hθ.ne' hn]
  have hpos : 0 < π * θ₀ * (n : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right hpos]
  linarith [Real.neg_one_le_cos (θ₀ * n)]

/-- **Pointwise bounds**: `φ(n) ≤ min (θ₀/(2π)) (2/(πθ₀n²))` for `n ≠ 0`. -/
theorem fejerGrid_le {θ₀ : ℝ} (hθ : 0 < θ₀) {n : ℤ} (hn : n ≠ 0) :
    fejerGrid θ₀ n ≤ min (θ₀ / (2 * π)) (2 / (π * θ₀ * (n : ℝ) ^ 2)) :=
  le_min (fejerGrid_le_center hθ.le n) (fejerGrid_le_inv_sq hθ hn)

/-! ### Total mass -/

/-- `B₂(x) = x² - x + 1/6`. -/
lemma bernoulli_two_eval (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = x ^ 2 - x + 1 / 6 := by
  simp [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_two]
  ring

/-- The one-sided series: `Σ_{n:ℕ} (1 - cos θ₀n)/(πθ₀n²) = 1/2 - θ₀/(4π)` (the `n = 0` term
is `0`). -/
lemma hasSum_fejer_half {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 2 * π) :
    HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2 * Real.cos (θ₀ * n)) / (π * θ₀))
      (1 / 2 - θ₀ / (4 * π)) := by
  have hx : θ₀ / (2 * π) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; exact h1⟩
  have hcos := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  rw [bernoulli_two_eval] at hcos
  have hz := hasSum_zeta_two
  have hcos' : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos (θ₀ * n))
      (π ^ 2 * ((θ₀ / (2 * π)) ^ 2 - θ₀ / (2 * π) + 1 / 6)) := by
    convert hcos using 1
    · funext n
      congr 2
      field_simp
    · congr 1
      norm_num [Nat.factorial]
      ring
  convert (hz.sub hcos').div_const (π * θ₀) using 1
  field_simp
  ring

/-- **The lattice Fejér kernel has total mass one**: `Σ_{n∈ℤ} φ(n) = 1` for `0 < θ₀ ≤ 2π`. -/
theorem hasSum_fejerGrid {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 2 * π) : HasSum (fejerGrid θ₀) 1 := by
  set g : ℕ → ℝ := fun n => (1 / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2 * Real.cos (θ₀ * n)) / (π * θ₀)
    with hg
  have hG : HasSum g (1 / 2 - θ₀ / (4 * π)) := hasSum_fejer_half h0 h1
  have hg0 : g 0 = 0 := by simp [hg]
  have hgn : ∀ n : ℕ, n ≠ 0 → fejerGrid θ₀ n = g n := by
    intro n hn
    have hn' : ((n : ℤ)) ≠ 0 := by exact_mod_cast hn
    rw [fejerGrid_of_ne h0.ne' hn', hg]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp
  -- the nonnegative side
  have hpos : HasSum (fun n : ℕ => fejerGrid θ₀ n) (1 / 2 - θ₀ / (4 * π) + θ₀ / (2 * π)) := by
    have h2 : HasSum (fun n : ℕ => if n = 0 then θ₀ / (2 * π) else 0) (θ₀ / (2 * π)) :=
      hasSum_ite_eq 0 _
    convert hG.add h2 using 1
    funext n
    by_cases hn : n = 0
    · subst hn; simp only [hg0, fejerGrid_zero, Nat.cast_zero, ↓reduceIte, zero_add]
    · rw [hgn n hn]
      simp only [hn, ↓reduceIte, add_zero]
  -- the negative side
  have hneg : HasSum (fun n : ℕ => fejerGrid θ₀ (-(n + 1 : ℤ))) (1 / 2 - θ₀ / (4 * π)) := by
    have h3 := (hasSum_nat_add_iff' 1).mpr hG
    rw [Finset.sum_range_one, hg0, sub_zero] at h3
    convert h3 using 1
    funext n
    rw [fejerGrid_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact hgn (n + 1) (Nat.succ_ne_zero n)
  convert hpos.of_nat_of_neg_add_one hneg using 1
  ring

theorem summable_fejerGrid {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 2 * π) : Summable (fejerGrid θ₀) :=
  (hasSum_fejerGrid h0 h1).summable

theorem tsum_fejerGrid {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 2 * π) : ∑' n, fejerGrid θ₀ n = 1 :=
  (hasSum_fejerGrid h0 h1).tsum_eq

/-- Finite sums of the lattice kernel are at most `1`. -/
theorem sum_fejerGrid_le_one {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 2 * π) (s : Finset ℤ) :
    ∑ n ∈ s, fejerGrid θ₀ n ≤ 1 :=
  sum_le_hasSum s (fun n _ => fejerGrid_nonneg h0.le n) (hasSum_fejerGrid h0 h1)

/-- In particular `Σ_{|n| ≤ R} φ(n) ≤ 1`. -/
theorem sum_fejerGrid_Icc_le_one {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 2 * π) (R : ℕ) :
    ∑ n ∈ Finset.Icc (-(R : ℤ)) R, fejerGrid θ₀ n ≤ 1 :=
  sum_fejerGrid_le_one h0 h1 _

/-! ### Tails -/

/-- The tail bound `fejerTail θ₀ m = 8/(π θ₀ m)` for `Σ_{|n| ≥ m} φ(n)` (`m ≥ 1`). -/
def fejerTail (θ₀ : ℝ) (m : ℕ) : ℝ := 8 / (π * θ₀ * m)

/-- `Σ_{n ∈ s} 1/n² ≤ 4/(d+1)` for a finite set of integers with `|n| > d`. -/
lemma sum_inv_sq_tail_le (d : ℕ) (s : Finset ℤ) (hs : ∀ n ∈ s, (d : ℤ) < |n|) :
    ∑ n ∈ s, 1 / ((n : ℝ) ^ 2) ≤ 4 / ((d : ℝ) + 1) := by
  set N : ℕ := s.sup (fun n => n.natAbs) + 1 with hN
  have hbound : ∀ n ∈ s, n.natAbs < N := fun n hn => by
    have : n.natAbs ≤ s.sup (fun n => n.natAbs) := Finset.le_sup (f := fun n : ℤ => n.natAbs) hn
    omega
  set e₁ : ℕ ↪ ℤ := ⟨fun m => (m : ℤ), Nat.cast_injective⟩ with he₁
  set e₂ : ℕ ↪ ℤ := ⟨fun m => -(m : ℤ), fun a b h => by simpa using h⟩ with he₂
  have hsub : s ⊆ (Finset.Ioo d N).map e₁ ∪ (Finset.Ioo d N).map e₂ := by
    intro n hn
    have h1 := hs n hn
    have h2 := hbound n hn
    rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
    rcases le_or_gt 0 n with h | h
    · left
      refine ⟨n.natAbs, Finset.mem_Ioo.2 ⟨?_, h2⟩, ?_⟩
      · rw [abs_of_nonneg h] at h1; omega
      · simp [he₁, abs_of_nonneg h]
    · right
      refine ⟨n.natAbs, Finset.mem_Ioo.2 ⟨?_, h2⟩, ?_⟩
      · rw [abs_of_neg h] at h1; omega
      · show -((n.natAbs : ℕ) : ℤ) = n
        omega
  have hnn : ∀ n : ℤ, 0 ≤ 1 / ((n : ℝ) ^ 2) := fun n => by positivity
  have hS : ∑ m ∈ Finset.Ioo d N, 1 / (((m : ℕ) : ℝ) ^ 2) ≤ 2 / ((d : ℝ) + 1) := by
    have := sum_Ioo_inv_sq_le (α := ℝ) d N
    simpa [one_div] using this
  calc ∑ n ∈ s, 1 / ((n : ℝ) ^ 2)
      ≤ ∑ n ∈ (Finset.Ioo d N).map e₁ ∪ (Finset.Ioo d N).map e₂, 1 / ((n : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hnn n
    _ ≤ ∑ n ∈ (Finset.Ioo d N).map e₁, 1 / ((n : ℝ) ^ 2)
          + ∑ n ∈ (Finset.Ioo d N).map e₂, 1 / ((n : ℝ) ^ 2) :=
        by
          rw [← Finset.sum_union_inter]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => hnn n)
    _ = ∑ m ∈ Finset.Ioo d N, 1 / (((m : ℕ) : ℝ) ^ 2)
          + ∑ m ∈ Finset.Ioo d N, 1 / (((m : ℕ) : ℝ) ^ 2) := by
        rw [Finset.sum_map, Finset.sum_map]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        show 1 / (((-(m : ℤ) : ℤ) : ℝ)) ^ 2 = 1 / ((m : ℝ)) ^ 2
        push_cast; ring
    _ ≤ 2 / ((d : ℝ) + 1) + 2 / ((d : ℝ) + 1) := add_le_add hS hS
    _ = 4 / ((d : ℝ) + 1) := by ring

/-- **The tail**: for a finite set `s` of integers with `|n| > d`,
`Σ_{n∈s} φ(n) ≤ fejerTail θ₀ (d+1) = 8/(πθ₀(d+1))`. -/
theorem sum_fejerGrid_tail_le {θ₀ : ℝ} (hθ : 0 < θ₀) (d : ℕ) (s : Finset ℤ)
    (hs : ∀ n ∈ s, (d : ℤ) < |n|) :
    ∑ n ∈ s, fejerGrid θ₀ n ≤ fejerTail θ₀ (d + 1) := by
  have hn0 : ∀ n ∈ s, n ≠ 0 := fun n hn h => by
    have := hs n hn; rw [h, abs_zero] at this; omega
  calc ∑ n ∈ s, fejerGrid θ₀ n ≤ ∑ n ∈ s, 2 / (π * θ₀) * (1 / ((n : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun n hn => le_trans (fejerGrid_le_inv_sq hθ (hn0 n hn)) ?_
        rw [div_mul_div_comm, mul_one]
    _ = 2 / (π * θ₀) * ∑ n ∈ s, 1 / ((n : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ 2 / (π * θ₀) * (4 / ((d : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le d s hs) (by positivity)
    _ = fejerTail θ₀ (d + 1) := by
        unfold fejerTail
        push_cast
        field_simp
        ring

/-- **Centred windows carry mass at least `1 - fejerTail θ₀ (d+1)`**: if `s` contains every
`|n| ≤ d`, then `Σ_{n∈s} φ(n) ≥ 1 - 8/(πθ₀(d+1))` (`0 < θ₀ ≤ 2π`). -/
theorem one_sub_fejerTail_le_sum {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 2 * π) (d : ℕ)
    (s : Finset ℤ) (hs : ∀ n : ℤ, |n| ≤ d → n ∈ s) :
    1 - fejerTail θ₀ (d + 1) ≤ ∑ n ∈ s, fejerGrid θ₀ n := by
  classical
  have key : 1 ≤ ∑ n ∈ s, fejerGrid θ₀ n + fejerTail θ₀ (d + 1) := by
    refine hasSum_le_of_sum_le (hasSum_fejerGrid h0 h1) fun t => ?_
    rw [← Finset.sum_filter_add_sum_filter_not t (· ∈ s)]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.1 hn).2)
        fun n _ _ => fejerGrid_nonneg h0.le n
    · refine sum_fejerGrid_tail_le h0 d _ fun n hn => ?_
      have hn' := (Finset.mem_filter.1 hn).2
      by_contra h
      exact hn' (hs n (le_of_not_gt h))
  linarith

/-! ### Rows on `Fin D` and the domination -/

/-- Row sums over distinct integer positions are at most `1`. -/
theorem sum_fejerGrid_pos_le {ι : Type*} [Fintype ι] {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 2 * π)
    {pos : ι → ℤ} (hpos : Function.Injective pos) (i : ι) :
    ∑ j, fejerGrid θ₀ (pos i - pos j) ≤ 1 := by
  classical
  have hinj : Set.InjOn (fun j => pos i - pos j) (Finset.univ : Finset ι) := by
    intro a _ b _ h
    exact hpos (by simpa using h)
  rw [← Finset.sum_image (f := fejerGrid θ₀) (g := fun j => pos i - pos j) hinj]
  exact sum_fejerGrid_le_one h0 h1 _

/-- Row sums of the lattice kernel on `Fin D` are at most `1`. -/
theorem sum_fejerGrid_row_le {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 2 * π) {D : ℕ} (i : Fin D) :
    ∑ j : Fin D, fejerGrid θ₀ ((i : ℤ) - (j : ℤ)) ≤ 1 :=
  sum_fejerGrid_pos_le h0 h1 (pos := fun j : Fin D => ((j : ℕ) : ℤ))
    (fun a b h => Fin.ext (by simpa using h)) i

/-- **Row sums from below**: `Σ_{j<D} φ(i - j) ≥ 1 - fejerTail θ₀ (min i (D-1-i) + 1)`. -/
theorem sum_fejerGrid_row_ge {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 2 * π) {D : ℕ} (i : Fin D) :
    1 - fejerTail θ₀ (min (i : ℕ) (D - 1 - i) + 1)
      ≤ ∑ j : Fin D, fejerGrid θ₀ ((i : ℤ) - (j : ℤ)) := by
  classical
  have hinj : Set.InjOn (fun j : Fin D => ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))
      (Finset.univ : Finset (Fin D)) := by
    intro a _ b _ h
    exact Fin.ext (by simpa using h)
  rw [← Finset.sum_image (f := fejerGrid θ₀) hinj]
  set m := min (i : ℕ) (D - 1 - i) with hm
  have hm1 : m ≤ (i : ℕ) := min_le_left _ _
  have hm2 : m ≤ D - 1 - (i : ℕ) := min_le_right _ _
  refine one_sub_fejerTail_le_sum h0 h1 _ _ fun n hn => ?_
  have hi := i.isLt
  rw [Finset.mem_image]
  rw [abs_le] at hn
  refine ⟨⟨((i : ℕ) - n).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
  · omega
  · simp only
    omega

/-- **Schur domination**: for distinct integer positions and `0 < θ₀ ≤ 2π`,
`Σ_{ij} v_i v_j φ(pos_i - pos_j) ≤ Σ_i v_i²`. -/
theorem quadForm_fejerGrid_pos_le {ι : Type*} [Fintype ι] {θ₀ : ℝ} (h0 : 0 < θ₀)
    (h1 : θ₀ ≤ 2 * π) {pos : ι → ℤ} (hpos : Function.Injective pos) (v : ι → ℝ) :
    ∑ i, ∑ j, v i * v j * fejerGrid θ₀ (pos i - pos j) ≤ ∑ i, v i ^ 2 := by
  have hφ : ∀ i j, 0 ≤ fejerGrid θ₀ (pos i - pos j) := fun i j => fejerGrid_nonneg h0.le _
  have hsym : ∀ i j, fejerGrid θ₀ (pos i - pos j) = fejerGrid θ₀ (pos j - pos i) := fun i j => by
    rw [← fejerGrid_neg, neg_sub]
  have hrow := sum_fejerGrid_pos_le h0 h1 hpos
  have hA : ∑ i, ∑ j, v i ^ 2 * fejerGrid θ₀ (pos i - pos j) ≤ ∑ i, v i ^ 2 := by
    calc ∑ i, ∑ j, v i ^ 2 * fejerGrid θ₀ (pos i - pos j)
        = ∑ i, v i ^ 2 * ∑ j, fejerGrid θ₀ (pos i - pos j) := by simp_rw [Finset.mul_sum]
      _ ≤ ∑ i, v i ^ 2 * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
      _ = ∑ i, v i ^ 2 := by simp
  have hB : ∑ i, ∑ j, v j ^ 2 * fejerGrid θ₀ (pos i - pos j) ≤ ∑ i, v i ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, v j ^ 2 * fejerGrid θ₀ (pos i - pos j)
        = ∑ j, v j ^ 2 * ∑ i, fejerGrid θ₀ (pos j - pos i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsym i j]
      _ ≤ ∑ j, v j ^ 2 * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j) (sq_nonneg _)
      _ = ∑ j, v j ^ 2 := by simp
  calc ∑ i, ∑ j, v i * v j * fejerGrid θ₀ (pos i - pos j)
      ≤ ∑ i, ∑ j, ((v i ^ 2 + v j ^ 2) / 2) * fejerGrid θ₀ (pos i - pos j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (hφ i j)
        nlinarith [sq_nonneg (v i - v j)]
    _ = (1 / 2) * ∑ i, ∑ j, v i ^ 2 * fejerGrid θ₀ (pos i - pos j)
          + (1 / 2) * ∑ i, ∑ j, v j ^ 2 * fejerGrid θ₀ (pos i - pos j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ∑ i, v i ^ 2 := by linarith

/-- **Lattice domination on `Fin D`**: `Σ_{ij} v_i v_j φ(i - j) ≤ Σ_i v_i²` (`0 < θ₀ ≤ 2π`). -/
theorem quadForm_fejerGrid_le {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 2 * π) {D : ℕ} (v : Fin D → ℝ) :
    ∑ i, ∑ j, v i * v j * fejerGrid θ₀ ((i : ℤ) - (j : ℤ)) ≤ ∑ i, v i ^ 2 :=
  quadForm_fejerGrid_pos_le h0 h1 (pos := fun j : Fin D => ((j : ℕ) : ℤ))
    (fun a b h => Fin.ext (by simpa using h)) v

end MellinAveraging.BandWhite

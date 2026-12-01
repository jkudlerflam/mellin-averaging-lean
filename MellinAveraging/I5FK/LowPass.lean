import Mathlib

/-!
# The lattice low-pass kernel and its domination by white noise (input I5, §2.1)

The grid-sinc ("low-pass") covariance on the integer lattice,
`lowPass θ₀ m = sin(θ₀ m)/(π m)` (`= θ₀/π` at `m = 0`), is the Fourier transform of the
indicator of the frequency band `|θ| ≤ θ₀`:

* `lowPass_eq_integral`: `lowPass θ₀ m = (1/2π) ∫_{-θ₀}^{θ₀} cos(θ m) dθ`.
* `quadForm_lowPass_eq`: for weights `w` at integer positions `pos`,
  `Σ_{ij} w_i w_j lowPass θ₀ (pos_i - pos_j) = (1/2π) ∫_{-θ₀}^{θ₀} g`, where
  `g θ = (Σ_i w_i cos(θ pos_i))² + (Σ_i w_i sin(θ pos_i))²` (`weightSpectrum`), so the
  quadratic form is nonnegative for `θ₀ ≥ 0` (`quadForm_lowPass_nonneg`).
* Lattice Parseval (`quadForm_lowPass_pi`): at `θ₀ = π` and injective positions the
  quadratic form is `Σ_i w_i²` (the white-noise form).
* `sum_sq_sub_quadForm_lowPass`: the exact high-frequency identity
  `Σ w_i² - Σ_{ij} w_i w_j lowPass θ₀ (pos_i - pos_j)
     = (1/2π) (∫_{-π}^{-θ₀} g + ∫_{θ₀}^{π} g)`.
* **`quadForm_lowPass_le_sum_sq`**: for `0 ≤ θ₀ ≤ π` and injective positions, white noise
  dominates the grid low-pass model: `Σ_{ij} w_i w_j lowPass θ₀ (pos_i - pos_j) ≤ Σ w_i²`
  (only `θ₀ ≤ π` is needed).

Label: `PROOF.md` §2.1 (Lemma 2.1) of input (I5); paper `sec:Tridiag`.
-/

open Real MeasureTheory

namespace MellinAveraging.I5FK

noncomputable section

/-- The lattice low-pass (grid sinc) kernel: `sin(θ₀ m)/(π m)`, and `θ₀/π` at `m = 0`. -/
def lowPass (θ₀ : ℝ) (m : ℤ) : ℝ :=
  if m = 0 then θ₀ / π else Real.sin (θ₀ * m) / (π * m)

/-- `∫_a^b cos(θ x) dθ`, computed. -/
lemma integral_cos_mul_const (a b x : ℝ) :
    ∫ θ in a..b, Real.cos (θ * x) =
      if x = 0 then b - a else (Real.sin (b * x) - Real.sin (a * x)) / x := by
  split_ifs with hx
  · subst hx; simp
  · rw [intervalIntegral.integral_comp_mul_right (fun t => Real.cos t) hx, integral_cos,
      smul_eq_mul]
    field_simp

/-- **The low-pass kernel is the Fourier transform of the band `|θ| ≤ θ₀`.** -/
theorem lowPass_eq_integral (θ₀ : ℝ) (m : ℤ) :
    lowPass θ₀ m = (1 / (2 * π)) * ∫ θ in (-θ₀)..θ₀, Real.cos (θ * m) := by
  rw [integral_cos_mul_const, lowPass]
  by_cases hm : m = 0
  · subst hm
    simp only [ite_true, Int.cast_zero]
    field_simp
    ring
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    rw [ite_eq_right hm, ite_eq_right hm', neg_mul, Real.sin_neg]
    field_simp
    ring

/-- The spectral density of the weights `w` placed at the integer positions `pos`:
`g θ = (Σ_i w_i cos(θ pos_i))² + (Σ_i w_i sin(θ pos_i))² = |Σ_i w_i e^{iθ pos_i}|²`. -/
def weightSpectrum {ι : Type*} [Fintype ι] (pos : ι → ℤ) (w : ι → ℝ) (θ : ℝ) : ℝ :=
  (∑ i, w i * Real.cos (θ * pos i)) ^ 2 + (∑ i, w i * Real.sin (θ * pos i)) ^ 2

lemma weightSpectrum_nonneg {ι : Type*} [Fintype ι] (pos : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    0 ≤ weightSpectrum pos w θ := by
  unfold weightSpectrum; positivity

lemma continuous_weightSpectrum {ι : Type*} [Fintype ι] (pos : ι → ℤ) (w : ι → ℝ) :
    Continuous (weightSpectrum pos w) := by
  unfold weightSpectrum; fun_prop

/-- `Σ_{ij} w_i w_j cos(θ(a_i - a_j)) = (Σ_i w_i cos θa_i)² + (Σ_i w_i sin θa_i)²`. -/
lemma sum_sum_cos_eq {ι : Type*} [Fintype ι] (pos : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    ∑ i, ∑ j, w i * w j * Real.cos (θ * ((pos i - pos j : ℤ) : ℝ)) =
      weightSpectrum pos w θ := by
  rw [weightSpectrum, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [mul_sub, Real.cos_sub]
  ring

/-- The low-pass quadratic form as a band-limited energy (with `weightSpectrum`). -/
theorem quadForm_lowPass_eq_spectrum {ι : Type*} [Fintype ι] (θ₀ : ℝ) (pos : ι → ℤ)
    (w : ι → ℝ) :
    ∑ i, ∑ j, w i * w j * lowPass θ₀ (pos i - pos j)
      = (1 / (2 * π)) * ∫ θ in (-θ₀)..θ₀, weightSpectrum pos w θ := by
  have hfun : weightSpectrum pos w =
      fun θ => ∑ i, ∑ j, w i * w j * Real.cos (θ * ((pos i - pos j : ℤ) : ℝ)) :=
    funext fun θ => (sum_sum_cos_eq pos w θ).symm
  rw [hfun, intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun θ : ℝ =>
      ∑ j, w i * w j * Real.cos (θ * ((pos i - pos j : ℤ) : ℝ))).intervalIntegrable _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    exact (by fun_prop : Continuous fun θ : ℝ =>
      w i * w j * Real.cos (θ * ((pos i - pos j : ℤ) : ℝ))).intervalIntegrable _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lowPass_eq_integral, intervalIntegral.integral_const_mul]
  ring

/-- **The low-pass quadratic form as a band-limited energy**:
`Σ_{ij} w_i w_j lowPass θ₀ (pos_i - pos_j)
   = (1/2π) ∫_{-θ₀}^{θ₀} ((Σ_i w_i cos θ pos_i)² + (Σ_i w_i sin θ pos_i)²) dθ`. -/
theorem quadForm_lowPass_eq {ι : Type*} [Fintype ι] (θ₀ : ℝ) (pos : ι → ℤ) (w : ι → ℝ) :
    ∑ i, ∑ j, w i * w j * lowPass θ₀ (pos i - pos j)
      = (1 / (2 * π)) * ∫ θ in (-θ₀)..θ₀,
          ((∑ i, w i * Real.cos (θ * pos i)) ^ 2 + (∑ i, w i * Real.sin (θ * pos i)) ^ 2) :=
  quadForm_lowPass_eq_spectrum θ₀ pos w

/-- The low-pass kernel is positive semidefinite. -/
theorem quadForm_lowPass_nonneg {ι : Type*} [Fintype ι] {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (pos : ι → ℤ) (w : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * lowPass θ₀ (pos i - pos j) := by
  rw [quadForm_lowPass_eq_spectrum]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith)
    fun θ _ => weightSpectrum_nonneg pos w θ)

lemma lowPass_pi_of_ne_zero {k : ℤ} (hk : k ≠ 0) : lowPass π k = 0 := by
  rw [lowPass, ite_eq_right hk, mul_comm, Real.sin_int_mul_pi, zero_div]

lemma lowPass_pi_zero : lowPass π 0 = 1 := by
  simp [lowPass, Real.pi_ne_zero]

/-- **Lattice Parseval**: at the full band `θ₀ = π` (and distinct positions) the low-pass
form is the white-noise form `Σ_i w_i²`. -/
theorem quadForm_lowPass_pi {ι : Type*} [Fintype ι] {pos : ι → ℤ}
    (hpos : Function.Injective pos) (w : ι → ℝ) :
    ∑ i, ∑ j, w i * w j * lowPass π (pos i - pos j) = ∑ i, w i ^ 2 := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [lowPass_pi_zero, sq]
  · intro j _ hji
    rw [lowPass_pi_of_ne_zero, mul_zero]
    intro h
    exact hji (hpos (by omega)).symm
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **The exact high-frequency identity**: the white-noise form minus the low-pass form is
the spectral energy of the weights outside the band, `θ₀ ≤ |θ| ≤ π`. -/
theorem sum_sq_sub_quadForm_lowPass {ι : Type*} [Fintype ι] {pos : ι → ℤ}
    (hpos : Function.Injective pos) (w : ι → ℝ) (θ₀ : ℝ) :
    ∑ i, w i ^ 2 - ∑ i, ∑ j, w i * w j * lowPass θ₀ (pos i - pos j)
      = (1 / (2 * π)) * ((∫ θ in (-π)..(-θ₀), weightSpectrum pos w θ)
          + ∫ θ in θ₀..π, weightSpectrum pos w θ) := by
  rw [← quadForm_lowPass_pi hpos w, quadForm_lowPass_eq_spectrum,
    quadForm_lowPass_eq_spectrum, ← mul_sub]
  congr 1
  have hint : ∀ a b : ℝ, IntervalIntegrable (weightSpectrum pos w) volume a b :=
    fun a b => (continuous_weightSpectrum pos w).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-π) (-θ₀)) (hint (-θ₀) π),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-θ₀) θ₀) (hint θ₀ π)]
  ring

/-- **White noise dominates the grid low-pass model** (`C^G ⪯ C^W`): for distinct integer
positions and `θ₀ ≤ π` (in particular `0 ≤ θ₀ ≤ π`),
`Σ_{ij} w_i w_j lowPass θ₀ (pos_i - pos_j) ≤ Σ_i w_i²`. -/
theorem quadForm_lowPass_le_sum_sq {ι : Type*} [Fintype ι] {pos : ι → ℤ}
    (hpos : Function.Injective pos) (w : ι → ℝ) {θ₀ : ℝ} (hθπ : θ₀ ≤ π) :
    ∑ i, ∑ j, w i * w j * lowPass θ₀ (pos i - pos j) ≤ ∑ i, w i ^ 2 := by
  have h := sum_sq_sub_quadForm_lowPass hpos w θ₀
  have h1 : 0 ≤ ∫ θ in (-π)..(-θ₀), weightSpectrum pos w θ :=
    intervalIntegral.integral_nonneg (by linarith) fun θ _ => weightSpectrum_nonneg pos w θ
  have h2 : 0 ≤ ∫ θ in θ₀..π, weightSpectrum pos w θ :=
    intervalIntegral.integral_nonneg hθπ fun θ _ => weightSpectrum_nonneg pos w θ
  have h3 : 0 ≤ (1 / (2 * π)) * ((∫ θ in (-π)..(-θ₀), weightSpectrum pos w θ)
      + ∫ θ in θ₀..π, weightSpectrum pos w θ) := mul_nonneg (by positivity) (add_nonneg h1 h2)
  linarith

end

end MellinAveraging.I5FK

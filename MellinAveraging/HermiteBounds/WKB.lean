import Mathlib

/-!
# A monotone WKB-type Sonin function up to the turning point

Let `y'' = (x² - λ) y` with `λ = μ⁶` (so the turning point is `x = μ³`), and write
`q = λ - x²`. For a weight `c(x) > 0`, the quadratic form

  `Z_c = (c q + c''/2) y² - c' y y' + c y'²`

satisfies `Z_c' = (2 c' q + c q' + c'''/2) y²` (the cross terms cancel). We take the WKB weight
of the *shifted* potential, `c = R^{-1/2}` with `R = q + K`, `K = 2μ²`. Then
`2c'q + cq' = -2K c'` and

  `Z_c' = (x / R^{7/2}) (-2K R² + (9R + 15x²)/2) y² ≤ 0`     on `0 ≤ x ≤ μ³`

as soon as `17 μ⁴ ≥ 18`. So `Z_c` is nonincreasing on `[0, μ³]`: no Gronwall factor appears, and
the shift `K ∼ λ^{1/3}` keeps `Z_c` nondegenerate at the turning point. Moreover

  `Z_c - γ y² = c (y' - (c'/2c) y)² ≥ 0`,   `γ = q R^{-1/2} + R^{-3/2}/2 + (5/4) x² R^{-5/2}`,

and `γ ≥ μ/7` on `[0, μ³]` when `μ⁴ ≥ 2`. Hence `y(x)² ≤ 7 Z_c(0)/μ` there.

To avoid fractional powers we work with `P = R^{5/2} Z_c` (a polynomial in `x, y, y'`) and with
`G = R^{5/2} γ`: the statement `Z_c(x) ≤ Z_c(0)` becomes `P(x)² R(0)⁵ ≤ P(0)² R(x)⁵`.

Main result: `wkb_bound`:  `μ² y(x)⁴ R(0)⁵ ≤ 49 P(0)²` for `0 ≤ x ≤ μ³`.
-/

open Real Set Filter Topology

noncomputable section

namespace MellinAveraging.HermiteBounds

/-- `R(x) = μ⁶ + 2μ² - x²` (the shifted `λ + K - x²`, `λ = μ⁶`, `K = 2μ²`). -/
def wkbR (μ x : ℝ) : ℝ := μ ^ 6 + 2 * μ ^ 2 - x ^ 2

/-- `A(x) = (μ⁶ - x²) R² + R/2 + 3x²/2`, the `y²`-coefficient of `P`. -/
def wkbA (μ x : ℝ) : ℝ := (μ ^ 6 - x ^ 2) * wkbR μ x ^ 2 + wkbR μ x / 2 + 3 * x ^ 2 / 2

/-- `P = R^{5/2} Z_c = A y² - x R y y' + R² y'²`. -/
def wkbP (μ x u v : ℝ) : ℝ := wkbA μ x * u ^ 2 - x * wkbR μ x * u * v + wkbR μ x ^ 2 * v ^ 2

/-- `G = R^{5/2} γ = (μ⁶ - x²) R² + R/2 + 5x²/4`. -/
def wkbG (μ x : ℝ) : ℝ := (μ ^ 6 - x ^ 2) * wkbR μ x ^ 2 + wkbR μ x / 2 + 5 * x ^ 2 / 4

/-- Derivative of `P` along a solution of `y'' = (x² - μ⁶) y`. -/
def wkbPDeriv (μ x u v : ℝ) : ℝ :=
  (-(2 * x) * wkbR μ x ^ 2 + (μ ^ 6 - x ^ 2) * (2 * wkbR μ x * (-2 * x)) + (-2 * x) / 2
      + 3 * (2 * x) / 2) * u ^ 2
    + wkbA μ x * (2 * u * v)
    - ((wkbR μ x + x * (-2 * x)) * u * v + x * wkbR μ x * v * v
      + x * wkbR μ x * u * ((x ^ 2 - μ ^ 6) * u))
    + 2 * wkbR μ x * (-2 * x) * v ^ 2 + wkbR μ x ^ 2 * (2 * v * ((x ^ 2 - μ ^ 6) * u))

theorem wkbP_sub_wkbG (μ x u v : ℝ) :
    wkbP μ x u v - wkbG μ x * u ^ 2 = (x * u / 2 - wkbR μ x * v) ^ 2 := by
  unfold wkbP wkbA wkbG; ring

/-- The key identity `P' R + 5 x P = x (-4μ² R² + (9R + 15x²)/2) y²`. -/
theorem wkbPDeriv_identity (μ x u v : ℝ) :
    wkbPDeriv μ x u v * wkbR μ x + 5 * x * wkbP μ x u v =
      x * (-(4 * μ ^ 2 * wkbR μ x ^ 2) + (9 * wkbR μ x + 15 * x ^ 2) / 2) * u ^ 2 := by
  unfold wkbPDeriv wkbP wkbA wkbR; ring

theorem hasDerivAt_wkbR (μ t : ℝ) : HasDerivAt (fun t => wkbR μ t) (-2 * t) t := by
  have h : HasDerivAt (fun x => μ ^ 6 + 2 * μ ^ 2 - x ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub (μ ^ 6 + 2 * μ ^ 2)
  exact h.congr_deriv (by ring)

theorem wkbR_zero_pos {μ : ℝ} (hμ : 0 < μ) : 0 < wkbR μ 0 := by
  unfold wkbR; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  positivity

theorem wkbR_pos {μ x : ℝ} (hμ : 0 < μ) (hx : x ^ 2 ≤ μ ^ 6) : 0 < wkbR μ x := by
  unfold wkbR; have := pow_pos hμ 2; linarith

theorem wkbG_nonneg {μ x : ℝ} (hx : x ^ 2 ≤ μ ^ 6) (hR : 0 ≤ wkbR μ x) : 0 ≤ wkbG μ x := by
  unfold wkbG
  have h1 : 0 ≤ μ ^ 6 - x ^ 2 := by linarith
  have h2 : 0 ≤ (μ ^ 6 - x ^ 2) * wkbR μ x ^ 2 := mul_nonneg h1 (sq_nonneg _)
  have h3 : 0 ≤ 5 * x ^ 2 / 4 := by positivity
  linarith

theorem hasDerivAt_wkbP {μ : ℝ} {y y' : ℝ → ℝ}
    (hy : ∀ x, HasDerivAt y (y' x) x)
    (hy' : ∀ x, HasDerivAt y' ((x ^ 2 - μ ^ 6) * y x) x) (t : ℝ) :
    HasDerivAt (fun t => wkbP μ t (y t) (y' t)) (wkbPDeriv μ t (y t) (y' t)) t := by
  have hR := hasDerivAt_wkbR μ t
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hA : HasDerivAt (fun t => wkbA μ t)
      (-(2 * t) * wkbR μ t ^ 2 + (μ ^ 6 - t ^ 2) * (2 * wkbR μ t * (-2 * t)) + (-2 * t) / 2
        + 3 * (2 * t) / 2) t := by
    have := (((ht2.const_sub (μ ^ 6)).mul (hR.pow 2)).add (hR.div_const 2)).add
      ((ht2.const_mul 3).div_const 2)
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    ring
  have hy2 : HasDerivAt (fun t => y t ^ 2) (2 * y t * y' t) t := by
    refine ((hy t).pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hv2 : HasDerivAt (fun t => y' t ^ 2) (2 * y' t * ((t ^ 2 - μ ^ 6) * y t)) t := by
    refine ((hy' t).pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hxR : HasDerivAt (fun t => t * wkbR μ t) (wkbR μ t + t * (-2 * t)) t := by
    refine ((hasDerivAt_id t).mul hR).congr_deriv ?_
    simp only [id]
    ring
  have hR2 : HasDerivAt (fun t => wkbR μ t ^ 2) (2 * wkbR μ t * (-2 * t)) t := by
    refine (hR.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have := ((hA.mul hy2).sub ((hxR.mul (hy t)).mul (hy' t))).add (hR2.mul hv2)
  refine this.congr_deriv ?_
  unfold wkbPDeriv
  simp only [Pi.mul_apply]
  ring

/-- On `[0, μ³]`, `4K R² ≥ 9R + 15x²` with `K = 2μ²` (needs `17μ⁴ ≥ 18`). -/
theorem wkb_monotone_condition {μ x : ℝ} (hμ : 2 ≤ μ ^ 4) (hx2 : x ^ 2 ≤ μ ^ 6) :
    9 * wkbR μ x + 15 * x ^ 2 ≤ 8 * μ ^ 2 * wkbR μ x ^ 2 := by
  unfold wkbR
  set q := μ ^ 6 - x ^ 2 with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg μ
  have e1 : μ ^ 6 + 2 * μ ^ 2 - x ^ 2 = q + 2 * μ ^ 2 := by rw [hq]; ring
  have e2 : x ^ 2 = μ ^ 6 - q := by rw [hq]; ring
  rw [e1, e2]
  have h6 : μ ^ 6 = μ ^ 2 * μ ^ 4 := by ring
  -- `8μ²(q+2μ²)² - 9(q+2μ²) - 15(μ⁶-q) = 8μ²q² + 32μ⁴q + 6q + 17μ⁶ - 18μ²`
  have h4 : μ ^ 4 = μ ^ 2 * μ ^ 2 := by ring
  nlinarith [mul_nonneg hμ2 (mul_nonneg hq0 hq0), mul_nonneg (mul_nonneg hμ2 hμ2) hq0,
    mul_nonneg hμ2 (sub_nonneg.2 hμ)]

/-- `μ² R⁵ ≤ 49 G²` on `[0, μ³]` when `μ⁴ ≥ 2`, i.e. `γ ≥ μ/7`. -/
theorem wkbG_sq_lower {μ x : ℝ} (hμ0 : 0 < μ) (hμ : 2 ≤ μ ^ 4) (hx2 : x ^ 2 ≤ μ ^ 6) :
    μ ^ 2 * wkbR μ x ^ 5 ≤ 49 * wkbG μ x ^ 2 := by
  set q := μ ^ 6 - x ^ 2 with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hR : wkbR μ x = q + 2 * μ ^ 2 := by unfold wkbR; rw [hq]; ring
  have hRpos : 0 ≤ wkbR μ x := by rw [hR]; have := sq_nonneg μ; linarith
  have hG : wkbG μ x = q * wkbR μ x ^ 2 + wkbR μ x / 2 + 5 * x ^ 2 / 4 := by
    unfold wkbG; rw [hq]
  by_cases hcase : μ ^ 2 / 4 ≤ q
  · -- bulk: `G ≥ q R²` and `49 q² ≥ μ² R`
    have hG1 : q * wkbR μ x ^ 2 ≤ wkbG μ x := by
      rw [hG]; have := sq_nonneg x; linarith [hRpos]
    have hqR : 0 ≤ q * wkbR μ x ^ 2 := mul_nonneg hq0 (sq_nonneg _)
    have hsq : (q * wkbR μ x ^ 2) ^ 2 ≤ wkbG μ x ^ 2 := pow_le_pow_left₀ hqR hG1 2
    have hq2 : μ ^ 2 * wkbR μ x ≤ 49 * q ^ 2 := by
      rw [hR]; nlinarith [mul_nonneg hq0 hμ2.le]
    have hR4 : 0 ≤ wkbR μ x ^ 4 := by positivity
    calc μ ^ 2 * wkbR μ x ^ 5 = (μ ^ 2 * wkbR μ x) * wkbR μ x ^ 4 := by ring
      _ ≤ (49 * q ^ 2) * wkbR μ x ^ 4 := mul_le_mul_of_nonneg_right hq2 hR4
      _ = 49 * (q * wkbR μ x ^ 2) ^ 2 := by ring
      _ ≤ 49 * wkbG μ x ^ 2 := by linarith
  · -- near the turning point: `G ≥ 5x²/4`, `x² ≥ 7μ⁶/8`, `R ≤ 9μ²/4`
    push Not at hcase
    have hx2' : 7 / 8 * μ ^ 6 ≤ x ^ 2 := by
      have : μ ^ 2 / 4 ≤ μ ^ 6 / 8 := by
        have : μ ^ 6 = μ ^ 2 * μ ^ 4 := by ring
        rw [this]; nlinarith
      have : x ^ 2 = μ ^ 6 - q := by rw [hq]; ring
      linarith
    have hG1 : 35 / 32 * μ ^ 6 ≤ wkbG μ x := by
      rw [hG]; nlinarith [mul_nonneg hq0 (sq_nonneg (wkbR μ x))]
    have hR1 : wkbR μ x ≤ 9 / 4 * μ ^ 2 := by rw [hR]; linarith
    have hGsq : (35 / 32 * μ ^ 6) ^ 2 ≤ wkbG μ x ^ 2 :=
      pow_le_pow_left₀ (by positivity) hG1 2
    have hR5 : wkbR μ x ^ 5 ≤ (9 / 4 * μ ^ 2) ^ 5 := pow_le_pow_left₀ hRpos hR1 5
    calc μ ^ 2 * wkbR μ x ^ 5 ≤ μ ^ 2 * (9 / 4 * μ ^ 2) ^ 5 :=
          mul_le_mul_of_nonneg_left hR5 hμ2.le
      _ = 59049 / 1024 * μ ^ 12 := by ring
      _ ≤ 49 * (35 / 32 * μ ^ 6) ^ 2 := by
          have : 0 ≤ μ ^ 12 := by positivity
          nlinarith
      _ ≤ 49 * wkbG μ x ^ 2 := by linarith

/-- **Monotone WKB Sonin function.** For `y'' = (x² - μ⁶) y` with `μ > 0`, `μ⁴ ≥ 2`,
the function `P(x)² / R(x)⁵` (`= Z_c(x)²`) is nonincreasing on `[0, μ³]`. -/
theorem antitoneOn_wkb {μ : ℝ} (hμ0 : 0 < μ) (hμ : 2 ≤ μ ^ 4) {y y' : ℝ → ℝ}
    (hy : ∀ x, HasDerivAt y (y' x) x)
    (hy' : ∀ x, HasDerivAt y' ((x ^ 2 - μ ^ 6) * y x) x) :
    AntitoneOn (fun t => wkbP μ t (y t) (y' t) ^ 2 / wkbR μ t ^ 5) (Icc 0 (μ ^ 3)) := by
  have hsq : ∀ t ∈ Icc 0 (μ ^ 3), t ^ 2 ≤ μ ^ 6 := by
    intro t ht
    have := pow_le_pow_left₀ ht.1 ht.2 2
    rw [← pow_mul] at this; exact this
  have hRpos : ∀ t, t ^ 2 ≤ μ ^ 6 → 0 < wkbR μ t := fun t ht => wkbR_pos hμ0 ht
  have hderiv : ∀ t, t ^ 2 ≤ μ ^ 6 → HasDerivAt
      (fun t => wkbP μ t (y t) (y' t) ^ 2 / wkbR μ t ^ 5)
      (2 * wkbP μ t (y t) (y' t) * wkbR μ t ^ 4 *
        (t * (-(4 * μ ^ 2 * wkbR μ t ^ 2) + (9 * wkbR μ t + 15 * t ^ 2) / 2) * y t ^ 2)
        / (wkbR μ t ^ 5) ^ 2) t := by
    intro t ht
    have hne : wkbR μ t ^ 5 ≠ 0 := pow_ne_zero _ (hRpos t ht).ne'
    have := ((hasDerivAt_wkbP hy hy' t).pow 2).div ((hasDerivAt_wkbR μ t).pow 5) hne
    refine this.congr_deriv ?_
    congr 1
    have key := wkbPDeriv_identity μ t (y t) (y' t)
    simp only [Nat.cast_ofNat]
    norm_num
    linear_combination (2 * wkbP μ t (y t) (y' t) * wkbR μ t ^ 4) * key
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t =>
      2 * wkbP μ t (y t) (y' t) * wkbR μ t ^ 4 *
        (t * (-(4 * μ ^ 2 * wkbR μ t ^ 2) + (9 * wkbR μ t + 15 * t ^ 2) / 2) * y t ^ 2)
        / (wkbR μ t ^ 5) ^ 2) (convex_Icc 0 (μ ^ 3)) ?_ ?_ ?_
  · intro t ht
    exact (hderiv t (hsq t ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (hderiv t (hsq t (Ioo_subset_Icc_self ht))).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht2 := hsq t (Ioo_subset_Icc_self ht)
    have hR := hRpos t ht2
    have hP : 0 ≤ wkbP μ t (y t) (y' t) := by
      have h1 := wkbP_sub_wkbG μ t (y t) (y' t)
      have hG : 0 ≤ wkbG μ t := wkbG_nonneg ht2 hR.le
      nlinarith [sq_nonneg (t * y t / 2 - wkbR μ t * y' t), mul_nonneg hG (sq_nonneg (y t))]
    have hc := wkb_monotone_condition hμ ht2
    have hneg : t * (-(4 * μ ^ 2 * wkbR μ t ^ 2) + (9 * wkbR μ t + 15 * t ^ 2) / 2) * y t ^ 2
        ≤ 0 := by
      have h1 : -(4 * μ ^ 2 * wkbR μ t ^ 2) + (9 * wkbR μ t + 15 * t ^ 2) / 2 ≤ 0 := by linarith
      have := mul_nonpos_of_nonneg_of_nonpos ht.1.le h1
      exact mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) hP) (pow_nonneg hR.le 4)) hneg

/-- **WKB bound up to the turning point.** For `y'' = (x² - μ⁶) y` with `μ > 0`, `μ⁴ ≥ 2`, and
`0 ≤ x ≤ μ³`:  `μ² y(x)⁴ R(0)⁵ ≤ 49 P(0)²`, i.e. `y(x)² ≤ 7 Z_c(0)/μ`. -/
theorem wkb_bound {μ : ℝ} (hμ0 : 0 < μ) (hμ : 2 ≤ μ ^ 4) {y y' : ℝ → ℝ}
    (hy : ∀ x, HasDerivAt y (y' x) x)
    (hy' : ∀ x, HasDerivAt y' ((x ^ 2 - μ ^ 6) * y x) x)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ μ ^ 3) :
    μ ^ 2 * y x ^ 4 * wkbR μ 0 ^ 5 ≤ 49 * wkbP μ 0 (y 0) (y' 0) ^ 2 := by
  have hx2 : x ^ 2 ≤ μ ^ 6 := by
    have := pow_le_pow_left₀ hx0 hx1 2
    rw [← pow_mul] at this; exact this
  have hRx : 0 < wkbR μ x := wkbR_pos hμ0 hx2
  have hR0 : 0 < wkbR μ 0 := wkbR_zero_pos hμ0
  have hmono := antitoneOn_wkb hμ0 hμ hy hy'
  have h0mem : (0 : ℝ) ∈ Icc 0 (μ ^ 3) := ⟨le_rfl, by positivity⟩
  have hV := hmono h0mem ⟨hx0, hx1⟩ hx0
  simp only at hV
  rw [div_le_div_iff₀ (pow_pos hRx 5) (pow_pos hR0 5)] at hV
  -- `G² y⁴ ≤ P²`
  have hG : 0 ≤ wkbG μ x := wkbG_nonneg hx2 hRx.le
  have hGP : wkbG μ x * y x ^ 2 ≤ wkbP μ x (y x) (y' x) := by
    have h1 := wkbP_sub_wkbG μ x (y x) (y' x)
    nlinarith [sq_nonneg (x * y x / 2 - wkbR μ x * y' x)]
  have hGP2 : (wkbG μ x * y x ^ 2) ^ 2 ≤ wkbP μ x (y x) (y' x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hG (sq_nonneg _)) hGP 2
  have hlow := wkbG_sq_lower hμ0 hμ hx2
  have hR05 : 0 < wkbR μ 0 ^ 5 := pow_pos hR0 5
  have hRx5 : 0 < wkbR μ x ^ 5 := pow_pos hRx 5
  have hy4 : 0 ≤ y x ^ 4 := by positivity
  -- chain: `μ² R⁵ y⁴ R₀⁵ ≤ 49 G² y⁴ R₀⁵ ≤ 49 P² R₀⁵ ≤ 49 P₀² R⁵`
  have c1 : μ ^ 2 * wkbR μ x ^ 5 * (y x ^ 4 * wkbR μ 0 ^ 5) ≤
      49 * wkbG μ x ^ 2 * (y x ^ 4 * wkbR μ 0 ^ 5) :=
    mul_le_mul_of_nonneg_right hlow (mul_nonneg hy4 hR05.le)
  have c2 : wkbG μ x ^ 2 * y x ^ 4 * wkbR μ 0 ^ 5 ≤
      wkbP μ x (y x) (y' x) ^ 2 * wkbR μ 0 ^ 5 := by
    have : wkbG μ x ^ 2 * y x ^ 4 = (wkbG μ x * y x ^ 2) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hGP2 hR05.le
  have c3 : wkbR μ x ^ 5 * (μ ^ 2 * y x ^ 4 * wkbR μ 0 ^ 5) ≤
      wkbR μ x ^ 5 * (49 * wkbP μ 0 (y 0) (y' 0) ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left c3 hRx5

/-- Polynomial form of `Z_c(x) ≤ Z_c(0)` combined with `Z_c ≥ γ y²`:
`G(x)² y(x)⁴ R(0)⁵ ≤ P(0)² R(x)⁵` for `0 ≤ x ≤ μ³`. -/
theorem wkb_G_bound {μ : ℝ} (hμ0 : 0 < μ) (hμ : 2 ≤ μ ^ 4) {y y' : ℝ → ℝ}
    (hy : ∀ x, HasDerivAt y (y' x) x)
    (hy' : ∀ x, HasDerivAt y' ((x ^ 2 - μ ^ 6) * y x) x)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ μ ^ 3) :
    wkbG μ x ^ 2 * y x ^ 4 * wkbR μ 0 ^ 5 ≤ wkbP μ 0 (y 0) (y' 0) ^ 2 * wkbR μ x ^ 5 := by
  have hx2 : x ^ 2 ≤ μ ^ 6 := by
    have := pow_le_pow_left₀ hx0 hx1 2
    rw [← pow_mul] at this; exact this
  have hRx := wkbR_pos hμ0 hx2
  have hR0 := wkbR_zero_pos hμ0
  have hV := antitoneOn_wkb hμ0 hμ hy hy' ⟨le_rfl, by positivity⟩ ⟨hx0, hx1⟩ hx0
  simp only at hV
  rw [div_le_div_iff₀ (pow_pos hRx 5) (pow_pos hR0 5)] at hV
  have hG := wkbG_nonneg hx2 hRx.le
  have hGP : wkbG μ x * y x ^ 2 ≤ wkbP μ x (y x) (y' x) := by
    have h1 := wkbP_sub_wkbG μ x (y x) (y' x)
    nlinarith [sq_nonneg (x * y x / 2 - wkbR μ x * y' x)]
  have hGP2 := pow_le_pow_left₀ (mul_nonneg hG (sq_nonneg _)) hGP 2
  calc wkbG μ x ^ 2 * y x ^ 4 * wkbR μ 0 ^ 5 = (wkbG μ x * y x ^ 2) ^ 2 * wkbR μ 0 ^ 5 := by ring
    _ ≤ wkbP μ x (y x) (y' x) ^ 2 * wkbR μ 0 ^ 5 :=
        mul_le_mul_of_nonneg_right hGP2 (pow_pos hR0 5).le
    _ ≤ wkbP μ 0 (y 0) (y' 0) ^ 2 * wkbR μ x ^ 5 := hV

end MellinAveraging.HermiteBounds

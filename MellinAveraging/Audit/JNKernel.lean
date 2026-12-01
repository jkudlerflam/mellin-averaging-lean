import MellinAveraging.Audit.JNDefs
import MellinAveraging.HermiteBounds.Uniform

/-!
# Johansson–Nordenstam kernel: identification with the project's Hermite functions

* `jnPhysHermite_eq`: `H_n(x) = (√2)^n He_n(√2 x)`.
* `jnHermite_natCast`: `h_n(x) = ψ_n(x) e^{x²/2}` (`ψ_n = Hermite.hermiteFun n`).
* `jnKernelWith_of_le`: for `r ≤ s` (any `φ` vanishing there),
  `K(r,ξ;s,η) = ∑_{q=1}^{r} √((s−q)!/(r−q)!) ψ_{r−q}(ξ) ψ_{s−q}(η)`.
* `summable_lowerTerm`: `∑_p √((m₁+p)!/(m₂+p)!) ψ_{m₂+p}(x) ψ_{m₁+p}(y)` converges absolutely
  for `m₂ ≥ m₁ + 2` (Krasikov-type bound `HermiteBounds.abs_hermiteFun_le`).
* `jnPhi_eq_lemma56`: `φ(r',x;r,y) = e^{(y²−x²)/2} (LHS(5.8) − finite sum of (5.8))`.
* `jnKernel_lower`: from Lemma 5.6, for `r + 2 ≤ r'` and `x ≠ y`,
  `K(r',x;r,y) = −∑_{p≥0} √((r+p)!/(r'+p)!) ψ_{r'+p}(x) ψ_{r+p}(y)` (JN eq. (5.7)).
* `jnKernelSeries_of_le`, `jnKernelSeries_lower`: the series form (5.6)/(5.7) of the kernel; for
  `r ≤ s` it is the finite sum, and for gaps `≥ 2` it is the absolutely convergent `tsum`, for all
  `x, y` (no Lemma 5.6).
* `jnKernelSeries_eq_jnKernel`: cross-check — from Lemma 5.6, for every gap `≥ 1` and `x ≠ y`,
  (5.7) equals the (corrected) Definition 1.2.
-/

open MeasureTheory Filter Topology Finset

noncomputable section

namespace MellinAveraging.Audit

open MellinAveraging.Literature MellinAveraging.Hermite

/-! ## Hermite polynomials and functions -/

/-- `H_n(x) = (√2)^n He_n(√2 x)`. -/
theorem jnPhysHermite_eq (n : ℕ) (x : ℝ) :
    jnPhysHermite n x = √2 ^ n * He n (√2 * x) := by
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have key : ∀ n, jnPhysHermite n x = √2 ^ n * He n (√2 * x) ∧
      jnPhysHermite (n + 1) x = √2 ^ (n + 1) * He (n + 1) (√2 * x) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [jnPhysHermite], ?_⟩
      simp only [jnPhysHermite, zero_add, pow_one, He_one]
      linear_combination (-x) * hs
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, jnPhysHermite, ih.1, ih.2, He_succ_succ]
      have e1 : √2 ^ (n + 2) = √2 ^ n * (√2 * √2) := by ring
      have e2 : √2 ^ (n + 1) = √2 ^ n * √2 := by ring
      rw [e1, e2, hs]
      ring
  exact (key n).1

theorem two_rpow_neg_half_mul_sqrt_two_pow (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℝ) / 2) * √2 ^ n = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num)]
  ring_nf
  exact Real.rpow_zero 2

theorem factorial_rpow_mul_pi_rpow (n : ℕ) :
    (n.factorial : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)) = hfConst n := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hpi := Real.pi_pos
  rw [hfConst, Real.sqrt_eq_rpow (√Real.pi * _), Real.sqrt_eq_rpow Real.pi,
    Real.mul_rpow (by positivity) hf.le, ← Real.rpow_mul hpi.le, Real.rpow_neg hf.le,
    Real.rpow_neg hpi.le, mul_inv]
  norm_num
  ring

/-- `h_n(x) e^{−x²/2} = ψ_n(x)`. -/
theorem jnHermite_natCast_mul_exp (n : ℕ) (x : ℝ) :
    jnHermite (n : ℤ) x * Real.exp (-x ^ 2 / 2) = hermiteFun n x := by
  have h1 := two_rpow_neg_half_mul_sqrt_two_pow n
  have h2 := factorial_rpow_mul_pi_rpow n
  simp only [jnHermite, Nat.cast_nonneg, ite_true, Int.toNat_natCast, Int.cast_natCast,
    jnPhysHermite_eq, hermiteFun]
  rw [← h2]
  linear_combination ((n.factorial : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)) *
    He n (√2 * x) * Real.exp (-x ^ 2 / 2)) * h1

/-- `h_n(x) = ψ_n(x) e^{x²/2}`. -/
theorem jnHermite_natCast (n : ℕ) (x : ℝ) :
    jnHermite (n : ℤ) x = hermiteFun n x * Real.exp (x ^ 2 / 2) := by
  rw [← jnHermite_natCast_mul_exp, mul_assoc, ← Real.exp_add]
  ring_nf
  simp

theorem jnHermite_of_neg {k : ℤ} (hk : k < 0) (x : ℝ) : jnHermite k x = 0 := by
  simp [jnHermite, not_le.mpr hk]

/-- `h_a(ξ) h_b(η) e^{−(ξ²+η²)/2} = ψ_a(ξ) ψ_b(η)`. -/
theorem jnHermite_mul_jnHermite_mul_exp (a b : ℕ) (ξ η : ℝ) :
    jnHermite (a : ℤ) ξ * jnHermite (b : ℤ) η * Real.exp (-(ξ ^ 2 + η ^ 2) / 2) =
      hermiteFun a ξ * hermiteFun b η := by
  rw [jnHermite_natCast, jnHermite_natCast]
  have : Real.exp (ξ ^ 2 / 2) * Real.exp (η ^ 2 / 2) * Real.exp (-(ξ ^ 2 + η ^ 2) / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  linear_combination (hermiteFun a ξ * hermiteFun b η) * this

/-- `h_a(y) h_b(x) e^{−y²} = e^{(x²−y²)/2} ψ_a(y) ψ_b(x)`. -/
theorem jnHermite_mul_jnHermite_mul_exp' (a b : ℕ) (x y : ℝ) :
    jnHermite (a : ℤ) y * jnHermite (b : ℤ) x * Real.exp (-y ^ 2) =
      Real.exp ((x ^ 2 - y ^ 2) / 2) * (hermiteFun a y * hermiteFun b x) := by
  rw [jnHermite_natCast, jnHermite_natCast]
  have : Real.exp (y ^ 2 / 2) * Real.exp (x ^ 2 / 2) * Real.exp (-y ^ 2) =
      Real.exp ((x ^ 2 - y ^ 2) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  linear_combination (hermiteFun a y * hermiteFun b x) * this

/-! ## The kernel for `r ≤ s` (finite sums) -/

/-- For `r ≤ s` (and any `φ` vanishing at `(r,ξ;s,η)`):
`K(r,ξ;s,η) = ∑_{q=1}^{r} √((s−q)!/(r−q)!) ψ_{r−q}(ξ) ψ_{s−q}(η)`. -/
theorem jnKernelWith_of_le (φ : ℕ → ℝ → ℕ → ℝ → ℝ) {r s : ℕ} (hrs : r ≤ s) (ξ η : ℝ)
    (hφ : φ r ξ s η = 0) :
    jnKernelWith φ r ξ s η = ∑ q ∈ Icc 1 r,
      √(((s - q).factorial : ℝ) / ((r - q).factorial : ℝ)) * hermiteFun (r - q) ξ *
        hermiteFun (s - q) η := by
  rw [jnKernelWith, hφ, neg_zero, zero_add, tsum_eq_sum (s := range r)]
  · symm
    apply Finset.sum_nbij' (fun q => q - 1) (fun m => m + 1)
    · intro q hq; simp only [mem_Icc] at hq; simp only [mem_range]; omega
    · intro m hm; simp only [mem_range] at hm; simp only [mem_Icc]; omega
    · intro q hq; simp only [mem_Icc] at hq; omega
    · intro m _; simp
    · intro q hq
      simp only [mem_Icc] at hq
      have e1 : ((r : ℤ) + (-((q - 1 : ℕ) : ℤ) - 1)) = ((r - q : ℕ) : ℤ) := by omega
      have e2 : ((s : ℤ) + (-((q - 1 : ℕ) : ℤ) - 1)) = ((s - q : ℕ) : ℤ) := by omega
      rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast]
      have h := jnHermite_mul_jnHermite_mul_exp (r - q) (s - q) ξ η
      linear_combination (-√(((s - q).factorial : ℝ) / ((r - q).factorial : ℝ))) * h
  · intro m hm
    simp only [mem_range, not_lt] at hm
    rw [jnHermite_of_neg (by omega) ξ]
    ring

theorem jnPhi_of_le {r s : ℕ} (h : r ≤ s) (ξ η : ℝ) : jnPhi r ξ s η = 0 := by
  simp [jnPhi, h]

theorem jnPhiAsPrinted_of_le {r s : ℕ} (h : r ≤ s) (ξ η : ℝ) : jnPhiAsPrinted r ξ s η = 0 := by
  simp [jnPhiAsPrinted, h]

/-- For `r ≤ s`: `K^{GUE}(r,ξ;s,η) = ∑_{q=1}^{r} √((s−q)!/(r−q)!) ψ_{r−q}(ξ) ψ_{s−q}(η)`. -/
theorem jnKernel_of_le {r s : ℕ} (hrs : r ≤ s) (ξ η : ℝ) :
    jnKernel r ξ s η = ∑ q ∈ Icc 1 r,
      √(((s - q).factorial : ℝ) / ((r - q).factorial : ℝ)) * hermiteFun (r - q) ξ *
        hermiteFun (s - q) η :=
  jnKernelWith_of_le jnPhi hrs ξ η (jnPhi_of_le hrs ξ η)

/-- The diagonal block: `K^{GUE}(r,ξ;r,η) = ∑_{j<r} ψ_j(ξ) ψ_j(η)`, the Hermite kernel. -/
theorem jnKernel_diag (r : ℕ) (ξ η : ℝ) : jnKernel r ξ r η = hermiteKernel r ξ η := by
  rw [jnKernel_of_le le_rfl, hermiteKernel, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect (fun j => hermiteFun j ξ * hermiteFun j η) r]
  refine sum_congr (by simp) fun i hi => ?_
  simp only [mem_range] at hi
  have e : r - (1 + i) = r - 1 - i := by omega
  rw [e, div_self (by positivity), Real.sqrt_one, one_mul]

/-! ## Absolute convergence of the lower series -/

theorem factorial_ratio_le (m₁ m₂ p : ℕ) (h : m₁ + 2 ≤ m₂) :
    ((m₁ + p).factorial : ℝ) / ((m₂ + p).factorial : ℝ) ≤ (((p : ℝ) + 1)⁻¹) ^ 2 := by
  have hnat : (m₁ + p).factorial * (p + 1) ^ 2 ≤ (m₂ + p).factorial := by
    calc (m₁ + p).factorial * (p + 1) ^ 2
        ≤ (m₁ + p).factorial * ((m₁ + p + 1) * (m₁ + p + 2)) := by
          apply Nat.mul_le_mul_left
          rw [sq]; apply Nat.mul_le_mul <;> omega
      _ = (m₁ + p + 2).factorial := by
          rw [Nat.factorial_succ (m₁ + p + 1), Nat.factorial_succ (m₁ + p)]; ring
      _ ≤ (m₂ + p).factorial := Nat.factorial_le (by omega)
  have hf2 : (0 : ℝ) < (m₂ + p).factorial := by exact_mod_cast Nat.factorial_pos _
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hf2, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact_mod_cast hnat

theorem abs_lowerTerm_le (m₁ m₂ : ℕ) (h : m₁ + 2 ≤ m₂) (x y : ℝ) (p : ℕ) :
    |√(((m₁ + p).factorial : ℝ) / ((m₂ + p).factorial : ℝ)) * hermiteFun (m₂ + p) x *
        hermiteFun (m₁ + p) y| ≤ 7 * (((p : ℝ) + 1) ^ (13 / 12 : ℝ))⁻¹ := by
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hsq : √(((m₁ + p).factorial : ℝ) / ((m₂ + p).factorial : ℝ)) ≤ ((p : ℝ) + 1)⁻¹ := by
    calc _ ≤ √((((p : ℝ) + 1)⁻¹) ^ 2) := Real.sqrt_le_sqrt (factorial_ratio_le m₁ m₂ p h)
      _ = ((p : ℝ) + 1)⁻¹ := Real.sqrt_sq (by positivity)
  have h1 : |hermiteFun (m₂ + p) x| ≤ √7 * ((p : ℝ) + 1) ^ (-(1 / 12 : ℝ)) := by
    refine (HermiteBounds.abs_hermiteFun_le _ x).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp ?_ (by norm_num))
      (Real.sqrt_nonneg _)
    have : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
    push_cast; linarith
  have h2 : |hermiteFun (m₁ + p) y| ≤ √7 := HermiteBounds.abs_hermiteFun_le_uniform _ y
  have h7 : √7 * √7 = (7 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have e : (7 : ℝ) * (((p : ℝ) + 1) ^ (13 / 12 : ℝ))⁻¹ =
      ((p : ℝ) + 1)⁻¹ * (√7 * ((p : ℝ) + 1) ^ (-(1 / 12 : ℝ))) * √7 := by
    rw [show (13 / 12 : ℝ) = 1 + 1 / 12 by norm_num, Real.rpow_add hp, Real.rpow_one, mul_inv,
      Real.rpow_neg hp.le]
    linear_combination (-(((p : ℝ) + 1)⁻¹ * (((p : ℝ) + 1) ^ (1 / 12 : ℝ))⁻¹)) * h7
  rw [e, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (mul_le_mul hsq h1 (abs_nonneg _) (by positivity)) h2 (abs_nonneg _)
    (by positivity)

/-- `∑_p √((m₁+p)!/(m₂+p)!) ψ_{m₂+p}(x) ψ_{m₁+p}(y)` converges absolutely for `m₂ ≥ m₁ + 2`
(terms `≤ 7 (p+1)^{-13/12}` by the Krasikov-type bound). -/
theorem summable_lowerTerm (m₁ m₂ : ℕ) (h : m₁ + 2 ≤ m₂) (x y : ℝ) :
    Summable fun p : ℕ => √(((m₁ + p).factorial : ℝ) / ((m₂ + p).factorial : ℝ)) *
      hermiteFun (m₂ + p) x * hermiteFun (m₁ + p) y := by
  have hs : Summable fun p : ℕ => 7 * (((p : ℝ) + 1) ^ (13 / 12 : ℝ))⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 13 / 12))
    refine (this.mul_left 7).congr fun p => ?_
    push_cast; ring_nf
  exact Summable.of_norm_bounded hs fun p => by
    rw [Real.norm_eq_abs]; exact abs_lowerTerm_le m₁ m₂ h x y p

/-! ## The project's coefficients -/

theorem sqrt_ratio_eq (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    √(a * b / (c * d)) = √b * √(a / d) * (√c)⁻¹ := by
  rw [← Real.sqrt_inv, ← Real.sqrt_mul hb, ← Real.sqrt_mul (mul_nonneg hb (div_nonneg ha hd.le))]
  congr 1
  field_simp

/-- `d_{-q}(r')/d_{-q}(r) = √(r!) √((r'−q)!/(r−q)!) / √(r'!)`. -/
theorem minorUpperCoeff_eq_gauge (r r' q : ℕ) :
    minorUpperCoeff r r' q = √(r.factorial : ℝ) *
      √(((r' - q).factorial : ℝ) / ((r - q).factorial : ℝ)) * (√(r'.factorial : ℝ))⁻¹ := by
  rw [minorUpperCoeff]
  exact sqrt_ratio_eq _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)

/-- `d_p(r)/d_p(r') = √(r'!) √((r+p)!/(r'+p)!) / √(r!)`. -/
theorem minorLowerCoeff_eq_gauge (r r' p : ℕ) :
    minorLowerCoeff r r' p = √(r'.factorial : ℝ) *
      √(((r + p).factorial : ℝ) / ((r' + p).factorial : ℝ)) * (√(r.factorial : ℝ))⁻¹ := by
  rw [minorLowerCoeff, mul_comm ((r' + p).factorial : ℝ)]
  exact sqrt_ratio_eq _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)

/-- The summability conjunct of `Literature.JohanssonNordenstamGUEMinors` (proved). -/
theorem summable_minorLower (r r' : ℕ) (hrr : r + 2 ≤ r') (X Y : ℝ) :
    Summable fun p : ℕ =>
      minorLowerCoeff r r' p * gueHermiteFun (r' + p) Y * gueHermiteFun (r + p) X := by
  refine ((summable_lowerTerm r r' hrr (Y / √2) (X / √2)).mul_left
    (√(r'.factorial : ℝ) * (√(r.factorial : ℝ))⁻¹ * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) *
      (2 : ℝ) ^ (-(1 / 4 : ℝ))))).congr fun p => ?_
  rw [minorLowerCoeff_eq_gauge, gueHermiteFun_eq, gueHermiteFun_eq]
  ring

/-! ## Lemma 5.6 and the lower block -/

/-- Left side of (5.8). -/
def lemma56LHS (k : ℕ) (x y : ℝ) : ℝ :=
  √((2 : ℝ) ^ k) / ((k - 1).factorial : ℝ) * (x - y) ^ (k - 1) * jnHeaviside (x - y)

/-- The finite sum of (5.8), with its prefactor `1/π^{1/4}`. -/
def lemma56Fin (k : ℕ) (x y : ℝ) : ℝ :=
  1 / Real.pi ^ (1 / 4 : ℝ) *
    ∑ n ∈ range k,
      jnHermite (n : ℤ) x * √((2 : ℝ) ^ (k - n)) /
          (√(n.factorial : ℝ) * ((k - 1 - n).factorial : ℝ)) *
        ∫ t in Set.Ioi y, (t - y) ^ (k - 1 - n) * Real.exp (-t ^ 2)

/-- Partial sums `∑_{n=k}^{N}` of the series of (5.8). -/
def lemma56Partial (k : ℕ) (x y : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc k N, √(((n - k).factorial : ℝ) / (n.factorial : ℝ)) *
    jnHermite ((n - k : ℕ) : ℤ) y * jnHermite (n : ℤ) x * Real.exp (-y ^ 2)

theorem JNLemma56.tendsto (h56 : JNLemma56) {k : ℕ} (hk : 1 ≤ k) {x y : ℝ} (hxy : x ≠ y) :
    Tendsto (fun N => lemma56Partial k x y N + lemma56Fin k x y) atTop
      (𝓝 (lemma56LHS k x y)) :=
  h56 k hk x y hxy

/-- Reindexing `∑_{j=−r'}^{−(r+1)} F(j) = ∑_{n<r'−r} F(n − r')`. -/
theorem sum_Icc_neg_eq_sum_range (F : ℤ → ℝ) {r r' : ℕ} (h : r < r') :
    ∑ j ∈ Icc (-(r' : ℤ)) (-((r : ℤ) + 1)), F j = ∑ n ∈ range (r' - r), F ((n : ℤ) - r') := by
  symm
  apply Finset.sum_nbij' (fun n : ℕ => (n : ℤ) - r') (fun j : ℤ => (j + r').toNat)
  · intro n hn; simp only [mem_range] at hn; simp only [mem_Icc]; omega
  · intro j hj; simp only [mem_Icc] at hj; simp only [mem_range]; omega
  · intro n _; simp
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro n _; rfl

/-- The `j`-sum in (corrected) `φ(r',x;r,y)` is the finite sum of (5.8) with `k = r' − r`,
`n = r' + j`. -/
theorem phiSum_eq {r r' : ℕ} (h : r < r') (x y : ℝ) :
    ∑ j ∈ Finset.Icc (-(r' : ℤ)) (-((r : ℤ) + 1)),
        jnHermite ((r' : ℤ) + j) x * √((2 : ℝ) ^ (-(r : ℤ) - j)) /
            (√((((r' : ℤ) + j).toNat.factorial : ℝ)) * ((-(r : ℤ) - j - 1).toNat.factorial : ℝ)) *
          ∫ t in Set.Ioi y, (t - y) ^ (-(r : ℤ) - j - 1).toNat * Real.exp (-t ^ 2) =
      ∑ n ∈ range (r' - r),
        jnHermite (n : ℤ) x * √((2 : ℝ) ^ (r' - r - n)) /
            (√(n.factorial : ℝ) * ((r' - r - 1 - n).factorial : ℝ)) *
          ∫ t in Set.Ioi y, (t - y) ^ (r' - r - 1 - n) * Real.exp (-t ^ 2) := by
  rw [sum_Icc_neg_eq_sum_range _ h]
  refine sum_congr rfl fun n hn => ?_
  simp only [mem_range] at hn
  have e1 : ((r' : ℤ) + ((n : ℤ) - r')) = (n : ℤ) := by ring
  have e2 : (-(r : ℤ) - ((n : ℤ) - r')) = ((r' - r - n : ℕ) : ℤ) := by omega
  have e3 : (-(r : ℤ) - ((n : ℤ) - r') - 1).toNat = r' - r - 1 - n := by omega
  rw [e1, e3, e2, zpow_natCast, Int.toNat_natCast]

/-- `φ(r',x;r,y) = e^{(y²−x²)/2} (LHS(5.8) − finite sum of (5.8))` at `k = r' − r`. -/
theorem jnPhi_eq_lemma56 {r r' : ℕ} (h : r < r') (x y : ℝ) :
    jnPhi r' x r y =
      Real.exp ((y ^ 2 - x ^ 2) / 2) * (lemma56LHS (r' - r) x y - lemma56Fin (r' - r) x y) := by
  simp only [jnPhi, show ¬ r' ≤ r by omega, ↓reduceIte]
  rw [phiSum_eq h, lemma56LHS, lemma56Fin]
  have : Real.exp (1 / 2 * (y ^ 2 - x ^ 2)) = Real.exp ((y ^ 2 - x ^ 2) / 2) := by ring_nf
  rw [this]
  ring

/-- **JN eq. (5.7) from Lemma 5.6**: for `r + 2 ≤ r'` and `x ≠ y`,
`K^{GUE}(r',x;r,y) = −∑_{p≥0} √((r+p)!/(r'+p)!) ψ_{r'+p}(x) ψ_{r+p}(y)`. -/
theorem jnKernel_lower (h56 : JNLemma56) {r r' : ℕ} (hrr : r + 2 ≤ r') {x y : ℝ} (hxy : x ≠ y) :
    jnKernel r' x r y = -∑' p : ℕ, √(((r + p).factorial : ℝ) / ((r' + p).factorial : ℝ)) *
      hermiteFun (r' + p) x * hermiteFun (r + p) y := by
  set k := r' - r with hk
  have hk1 : 1 ≤ k := by omega
  set a : ℕ → ℝ := fun i => √((i.factorial : ℝ) / ((k + i).factorial : ℝ)) *
    hermiteFun (k + i) x * hermiteFun i y with ha
  have hsa : Summable a := by
    have := summable_lowerTerm 0 k (by omega) x y
    simp only [zero_add] at this
    exact this
  set E := Real.exp ((x ^ 2 - y ^ 2) / 2) with hE
  have hS : ∀ N, lemma56Partial k x y N = E * ∑ i ∈ range (N + 1 - k), a i := by
    intro N
    rw [lemma56Partial, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [a, Nat.add_sub_cancel_left]
    have h := jnHermite_mul_jnHermite_mul_exp' i (k + i) x y
    linear_combination √((i.factorial : ℝ) / ((k + i).factorial : ℝ)) * h
  have hT := JNLemma56.tendsto h56 hk1 hxy
  simp only [hS] at hT
  have hT2 : Tendsto (fun N : ℕ => E * ∑ i ∈ range (N + 1 - k), a i + lemma56Fin k x y) atTop
      (𝓝 (E * ∑' i, a i + lemma56Fin k x y)) := by
    have h1 : Tendsto (fun N : ℕ => N + 1 - k) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b + k, fun N hN => by omega⟩
    exact ((hsa.hasSum.tendsto_sum_nat.comp h1).const_mul E).add_const _
  have hlim : lemma56LHS k x y = E * ∑' i, a i + lemma56Fin k x y := tendsto_nhds_unique hT hT2
  have hφ : jnPhi r' x r y = ∑' i, a i := by
    rw [jnPhi_eq_lemma56 (by omega) x y, ← hk, hlim]
    have : Real.exp ((y ^ 2 - x ^ 2) / 2) * E = 1 := by
      rw [hE, ← Real.exp_add]; ring_nf; simp
    linear_combination (∑' i, a i) * this
  have hfin : (∑' m : ℕ,
      √((((r : ℤ) + (-(m : ℤ) - 1)).toNat.factorial : ℝ) /
          (((r' : ℤ) + (-(m : ℤ) - 1)).toNat.factorial : ℝ)) *
        jnHermite ((r' : ℤ) + (-(m : ℤ) - 1)) x * jnHermite ((r : ℤ) + (-(m : ℤ) - 1)) y *
          Real.exp (-(x ^ 2 + y ^ 2) / 2)) = ∑ i ∈ range r, a i := by
    rw [tsum_eq_sum (s := range r), ← Finset.sum_range_reflect a r]
    · refine sum_congr rfl fun m hm => ?_
      simp only [mem_range] at hm
      have e1 : ((r : ℤ) + (-(m : ℤ) - 1)) = ((r - 1 - m : ℕ) : ℤ) := by omega
      have e2 : ((r' : ℤ) + (-(m : ℤ) - 1)) = ((k + (r - 1 - m) : ℕ) : ℤ) := by omega
      rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast]
      have h := jnHermite_mul_jnHermite_mul_exp (k + (r - 1 - m)) (r - 1 - m) x y
      simp only [a]
      linear_combination
        √(((r - 1 - m).factorial : ℝ) / ((k + (r - 1 - m)).factorial : ℝ)) * h
    · intro m hm
      simp only [mem_range, not_lt] at hm
      rw [jnHermite_of_neg (by omega) y]
      ring
  rw [jnKernel, jnKernelWith, hφ, hfin, ← hsa.sum_add_tsum_nat_add r]
  have hb : ∀ p, a (p + r) = √(((r + p).factorial : ℝ) / ((r' + p).factorial : ℝ)) *
      hermiteFun (r' + p) x * hermiteFun (r + p) y := by
    intro p
    simp only [a]
    rw [show k + (p + r) = r' + p by omega, show p + r = r + p by ring]
  rw [tsum_congr hb]
  ring

/-! ## The series form (5.6)/(5.7) of the kernel -/

theorem jnKernelWith_eq_sum56 (φ : ℕ → ℝ → ℕ → ℝ → ℝ) (r : ℕ) (ξ : ℝ) (s : ℕ) (η : ℝ) :
    jnKernelWith φ r ξ s η = -φ r ξ s η + jnSum56 r ξ s η := rfl

/-- For `r ≤ s` the forms (5.6) and Definition 1.2 agree (both are the finite sum). -/
theorem jnKernelSeries_of_le {r s : ℕ} (h : r ≤ s) (ξ η : ℝ) :
    jnKernelSeries r ξ s η = jnKernel r ξ s η := by
  simp only [jnKernelSeries, h, ↓reduceIte]
  rw [jnKernel, jnKernelWith_eq_sum56, jnPhi_of_le h, neg_zero, zero_add]

/-- The partial sums of (5.7) in terms of the Hermite functions `ψ_n = Hermite.hermiteFun n`. -/
theorem jnSum57Partial_eq {r r' : ℕ} (x y : ℝ) (N : ℕ) :
    jnSum57Partial r' x r y N = ∑ j ∈ range N,
      √(((r + j).factorial : ℝ) / ((r' + j).factorial : ℝ)) * hermiteFun (r' + j) x *
        hermiteFun (r + j) y := by
  rw [jnSum57Partial]
  refine sum_congr rfl fun j _ => ?_
  have h := jnHermite_mul_jnHermite_mul_exp (r' + j) (r + j) x y
  linear_combination √(((r + j).factorial : ℝ) / ((r' + j).factorial : ℝ)) * h

/-- **(5.7) for gaps `≥ 2`** (no Lemma 5.6 needed): the series converges absolutely and
`K(r',x;r,y) = −∑_{p≥0} √((r+p)!/(r'+p)!) ψ_{r'+p}(x) ψ_{r+p}(y)` for all `x, y`. -/
theorem jnKernelSeries_lower {r r' : ℕ} (hrr : r + 2 ≤ r') (x y : ℝ) :
    jnKernelSeries r' x r y = -∑' p : ℕ, √(((r + p).factorial : ℝ) / ((r' + p).factorial : ℝ)) *
      hermiteFun (r' + p) x * hermiteFun (r + p) y := by
  simp only [jnKernelSeries, show ¬ r' ≤ r by omega, ↓reduceIte]
  congr 1
  apply Tendsto.limUnder_eq
  exact (summable_lowerTerm r r' hrr x y).hasSum.tendsto_sum_nat.congr fun N =>
    (jnSum57Partial_eq x y N).symm

/-! ## Cross-check: Definition 1.2 (corrected) + Lemma 5.6 give (5.7), all gaps, `x ≠ y` -/

/-- `a_i = √(i!/(k+i)!) ψ_{k+i}(x) ψ_i(y)`. -/
def lowerSeq (k : ℕ) (x y : ℝ) (i : ℕ) : ℝ :=
  √((i.factorial : ℝ) / ((k + i).factorial : ℝ)) * hermiteFun (k + i) x * hermiteFun i y

theorem lemma56Partial_eq (k : ℕ) (x y : ℝ) (N : ℕ) :
    lemma56Partial k x y N =
      Real.exp ((x ^ 2 - y ^ 2) / 2) * ∑ i ∈ range (N + 1 - k), lowerSeq k x y i := by
  rw [lemma56Partial, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [lowerSeq, Nat.add_sub_cancel_left]
  have h := jnHermite_mul_jnHermite_mul_exp' i (k + i) x y
  linear_combination √((i.factorial : ℝ) / ((k + i).factorial : ℝ)) * h

/-- For `r < r'`: `K(r',x;r,y) = −φ(r',x;r,y) + ∑_{i<r} a_i` (Definition 1.2; no Lemma 5.6). -/
theorem jnKernel_eq_neg_phi_add {r r' : ℕ} (h : r < r') (x y : ℝ) :
    jnKernel r' x r y = -jnPhi r' x r y + ∑ i ∈ range r, lowerSeq (r' - r) x y i := by
  rw [jnKernel, jnKernelWith]
  congr 1
  rw [tsum_eq_sum (s := range r), ← Finset.sum_range_reflect (lowerSeq (r' - r) x y) r]
  · refine sum_congr rfl fun m hm => ?_
    simp only [mem_range] at hm
    have e1 : ((r : ℤ) + (-(m : ℤ) - 1)) = ((r - 1 - m : ℕ) : ℤ) := by omega
    have e2 : ((r' : ℤ) + (-(m : ℤ) - 1)) = ((r' - r + (r - 1 - m) : ℕ) : ℤ) := by omega
    rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast]
    have h := jnHermite_mul_jnHermite_mul_exp (r' - r + (r - 1 - m)) (r - 1 - m) x y
    simp only [lowerSeq]
    linear_combination
      √(((r - 1 - m).factorial : ℝ) / ((r' - r + (r - 1 - m)).factorial : ℝ)) * h
  · intro m hm
    simp only [mem_range, not_lt] at hm
    rw [jnHermite_of_neg (by omega) y]
    ring

/-- **Cross-check.** From Lemma 5.6: for every gap `r' > r` (including `r' = r + 1`, where (5.7)
converges only conditionally) and `x ≠ y`, the series form (5.7) equals the (corrected)
Definition 1.2. -/
theorem jnKernelSeries_eq_jnKernel (h56 : JNLemma56) {r r' : ℕ} (h : r < r') {x y : ℝ}
    (hxy : x ≠ y) : jnKernelSeries r' x r y = jnKernel r' x r y := by
  set k := r' - r with hk
  have hk1 : 1 ≤ k := by omega
  have hEE : Real.exp ((y ^ 2 - x ^ 2) / 2) * Real.exp ((x ^ 2 - y ^ 2) / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hT := JNLemma56.tendsto h56 hk1 hxy
  simp only [lemma56Partial_eq] at hT
  have h1 : Tendsto (fun N : ℕ => ∑ i ∈ range (N + 1 - k), lowerSeq k x y i) atTop
      (𝓝 (jnPhi r' x r y)) := by
    rw [jnPhi_eq_lemma56 h, ← hk]
    refine ((hT.sub_const (lemma56Fin k x y)).const_mul
      (Real.exp ((y ^ 2 - x ^ 2) / 2))).congr fun N => ?_
    rw [add_sub_cancel_right, ← mul_assoc, hEE, one_mul]
  have h2 : Tendsto (fun M : ℕ => ∑ i ∈ range M, lowerSeq k x y i) atTop
      (𝓝 (jnPhi r' x r y)) := by
    refine (h1.comp (tendsto_add_atTop_nat (k - 1))).congr fun M => ?_
    simp only [Function.comp_apply]
    rw [show M + (k - 1) + 1 - k = M by omega]
  have h3 : Tendsto (jnSum57Partial r' x r y) atTop
      (𝓝 (jnPhi r' x r y - ∑ i ∈ range r, lowerSeq k x y i)) := by
    refine ((h2.comp (tendsto_add_atTop_nat r)).sub_const _).congr fun N => ?_
    simp only [Function.comp_apply]
    rw [add_comm N r, Finset.sum_range_add, add_sub_cancel_left, jnSum57Partial_eq]
    refine sum_congr rfl fun j _ => ?_
    simp only [lowerSeq]
    rw [show k + (r + j) = r' + j by omega]
  simp only [jnKernelSeries, show ¬ r' ≤ r by omega, ↓reduceIte]
  rw [h3.limUnder_eq, jnKernel_eq_neg_phi_add h, ← hk]
  ring

end MellinAveraging.Audit

import MellinAveraging.Minors.FactorialRatio

/-!
# Size of the off-diagonal blocks of the GUE-minor kernel (eq:minorkernel)

The off-diagonal blocks of eq:minorkernel are, with `r' = r + k`,
`K̂_{r,r'}(x,y) = (rr')^{-1/12} ∑_{q=1}^{r} (d_{-q}(r')/d_{-q}(r)) φ_{r-q}(X_r(x)) φ_{r'-q}(X_{r'}(y))`
and
`K̂_{r',r}(y,x) = -(rr')^{-1/12} ∑_{p≥0} (d_p(r)/d_p(r')) φ_{r'+p}(X_{r'}(y)) φ_{r+p}(X_r(x))`.
App. A.2: "every term is at most `∼ L^{-1/3}` … and the factorial ratios cut both sums off
after `∼ L/k` terms", so each block is `≲ L^{2/3}/k`. Here the Hermite functions `φ`, the edge
maps and the per-term bound `τ` on `|φ φ|` are arbitrary (the Krasikov bound `|φ_j| ≲ j^{-1/12}`
of the paper gives `τ ≲ L^{-1/6}` and so `(rr')^{-1/12} τ ≲ L^{-1/3}`); the mode sums are
controlled by `FactorialRatio.lean`.

## Main statements

* `abs_minorUpper_le`: `|K̂_{r,r'}(x,y)| ≤ (r r')^{-1/12} · τ · 2r'/k`.
* `summable_minorLower_terms`, `abs_minorLower_le`: the series for `K̂_{r',r}` converges for
  `k ≥ 4` and `|K̂_{r',r}(y,x)| ≤ (r r')^{-1/12} · τ · (1 + r'/(⌊k/2⌋ - 1))`.
-/

open Real Finset

namespace MellinAveraging.Minors

/-- The prefactor `(r r')^{-1/12}`. -/
noncomputable def minorPrefactor (r k : ℕ) : ℝ := ((r : ℝ) * (r + k)) ^ (-(1 / 12 : ℝ))

lemma minorPrefactor_nonneg (r k : ℕ) : 0 ≤ minorPrefactor r k :=
  Real.rpow_nonneg (by positivity) _

/-- The upper off-diagonal block of eq:minorkernel, for a family `φ` and edge maps `Xr`, `Xr'`. -/
noncomputable def minorUpper (φ : ℕ → ℝ → ℝ) (Xr Xr' : ℝ → ℝ) (r k : ℕ) (x y : ℝ) : ℝ :=
  minorPrefactor r k * ∑ q ∈ Icc 1 r,
    dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r * (φ (r - q) (Xr x) * φ (r + k - q) (Xr' y))

/-- The terms of the lower off-diagonal block of eq:minorkernel. -/
noncomputable def minorLowerTerm (φ : ℕ → ℝ → ℝ) (Xr Xr' : ℝ → ℝ) (r k : ℕ) (y x : ℝ)
    (p : ℕ) : ℝ :=
  dFac (p : ℤ) r / dFac (p : ℤ) (r + k) * (φ (r + k + p) (Xr' y) * φ (r + p) (Xr x))

/-- The lower off-diagonal block of eq:minorkernel. -/
noncomputable def minorLower (φ : ℕ → ℝ → ℝ) (Xr Xr' : ℝ → ℝ) (r k : ℕ) (y x : ℝ) : ℝ :=
  -(minorPrefactor r k * ∑' p, minorLowerTerm φ Xr Xr' r k y x p)

lemma dFac_neg_ratio_nonneg {q r k : ℕ} (hq : q ≤ r) :
    0 ≤ dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r :=
  div_nonneg (dFac_neg_pos (by omega)).le (dFac_neg_pos hq).le

lemma dFac_nat_ratio_nonneg (p r k : ℕ) : 0 ≤ dFac (p : ℤ) r / dFac (p : ℤ) (r + k) :=
  div_nonneg (dFac_nat_pos _ _).le (dFac_nat_pos _ _).le

/-- The upper block is `≲ (r r')^{-1/12} τ · r'/k`: with `|φ_{r-q} φ_{r'-q}| ≤ τ` on all modes,
`|K̂_{r,r'}(x,y)| ≤ (r r')^{-1/12} · τ · 2r'/k`. -/
theorem abs_minorUpper_le (φ : ℕ → ℝ → ℝ) (Xr Xr' : ℝ → ℝ) {r k : ℕ} (hk : 0 < k) {x y τ : ℝ}
    (hτ : ∀ q ∈ Icc 1 r, |φ (r - q) (Xr x) * φ (r + k - q) (Xr' y)| ≤ τ) (hτ0 : 0 ≤ τ) :
    |minorUpper φ Xr Xr' r k x y| ≤ minorPrefactor r k * τ * (2 * ((r : ℝ) + k) / k) := by
  unfold minorUpper
  rw [abs_mul, abs_of_nonneg (minorPrefactor_nonneg r k), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (minorPrefactor_nonneg r k)
  calc |∑ q ∈ Icc 1 r, dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r
          * (φ (r - q) (Xr x) * φ (r + k - q) (Xr' y))|
      ≤ ∑ q ∈ Icc 1 r, |dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r
          * (φ (r - q) (Xr x) * φ (r + k - q) (Xr' y))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Icc 1 r, τ * (dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r) := by
        apply sum_le_sum
        intro q hq
        have hq' := (mem_Icc.1 hq).2
        rw [abs_mul, abs_of_nonneg (dFac_neg_ratio_nonneg hq'), mul_comm τ]
        exact mul_le_mul_of_nonneg_left (hτ q hq) (dFac_neg_ratio_nonneg hq')
    _ = τ * ∑ q ∈ Icc 1 r, dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r := by rw [mul_sum]
    _ ≤ τ * (2 * ((r : ℝ) + k) / k) :=
        mul_le_mul_of_nonneg_left (sum_dFac_neg_ratio_le r k hk) hτ0

/-- For `k ≥ 4` the lower-block series converges absolutely. -/
theorem summable_minorLower_terms (φ : ℕ → ℝ → ℝ) (Xr Xr' : ℝ → ℝ) {r k : ℕ} (hk : 4 ≤ k)
    {x y τ : ℝ} (hτ : ∀ p, |φ (r + k + p) (Xr' y) * φ (r + p) (Xr x)| ≤ τ) :
    Summable (minorLowerTerm φ Xr Xr' r k y x) := by
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans (hτ 0)
  have hg : Summable fun p : ℕ => τ * (dFac (p : ℤ) r / dFac (p : ℤ) (r + k)) := by
    refine summable_of_sum_range_le (c := τ * (1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1)))
      (fun p => mul_nonneg hτ0 (dFac_nat_ratio_nonneg p r k)) (fun N => ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_dFac_nat_ratio_le r k N hk) hτ0
  refine hg.of_norm_bounded (fun p => ?_)
  rw [Real.norm_eq_abs, minorLowerTerm, abs_mul, abs_of_nonneg (dFac_nat_ratio_nonneg p r k),
    mul_comm τ]
  exact mul_le_mul_of_nonneg_left (hτ p) (dFac_nat_ratio_nonneg p r k)

/-- The lower block is `≲ (r r')^{-1/12} τ · r'/k`: for `k ≥ 4`,
`|K̂_{r',r}(y,x)| ≤ (r r')^{-1/12} · τ · (1 + r'/(⌊k/2⌋ - 1))`. -/
theorem abs_minorLower_le (φ : ℕ → ℝ → ℝ) (Xr Xr' : ℝ → ℝ) {r k : ℕ} (hk : 4 ≤ k)
    {x y τ : ℝ} (hτ : ∀ p, |φ (r + k + p) (Xr' y) * φ (r + p) (Xr x)| ≤ τ) :
    |minorLower φ Xr Xr' r k y x|
      ≤ minorPrefactor r k * τ * (1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1)) := by
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans (hτ 0)
  have hsum := summable_minorLower_terms φ Xr Xr' hk hτ
  unfold minorLower
  rw [abs_neg, abs_mul, abs_of_nonneg (minorPrefactor_nonneg r k), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (minorPrefactor_nonneg r k)
  have hbound : ∀ p, |minorLowerTerm φ Xr Xr' r k y x p|
      ≤ τ * (dFac (p : ℤ) r / dFac (p : ℤ) (r + k)) := fun p => by
    rw [minorLowerTerm, abs_mul, abs_of_nonneg (dFac_nat_ratio_nonneg p r k), mul_comm τ]
    exact mul_le_mul_of_nonneg_left (hτ p) (dFac_nat_ratio_nonneg p r k)
  have hnorm : Summable fun p => ‖minorLowerTerm φ Xr Xr' r k y x p‖ := hsum.norm
  calc |∑' p, minorLowerTerm φ Xr Xr' r k y x p|
      = ‖∑' p, minorLowerTerm φ Xr Xr' r k y x p‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' p, ‖minorLowerTerm φ Xr Xr' r k y x p‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ τ * (1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1)) := by
        apply Real.tsum_le_of_sum_range_le (fun p => norm_nonneg _)
        intro N
        calc ∑ p ∈ range N, ‖minorLowerTerm φ Xr Xr' r k y x p‖
            ≤ ∑ p ∈ range N, τ * (dFac (p : ℤ) r / dFac (p : ℤ) (r + k)) :=
              sum_le_sum fun p _ => by rw [Real.norm_eq_abs]; exact hbound p
          _ = τ * ∑ p ∈ range N, dFac (p : ℤ) r / dFac (p : ℤ) (r + k) := by rw [mul_sum]
          _ ≤ τ * (1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left (sum_dFac_nat_ratio_le r k N hk) hτ0

end MellinAveraging.Minors

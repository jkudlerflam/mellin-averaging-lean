import MellinAveraging.RankAverage
import MellinAveraging.Minors.OffDiagonal

/-!
# The covariance envelope eq:cov2 from its two regimes (App. A.2)

App. A.2 obtains `|Cov(F_{B,L}, F_{B,L-k})| ≲ min(1, L^{4/3}/k²)` from two inputs:
* small separations `k ≲ L^{2/3}`: the moment bound eq:momentbound (`⟨F²⟩ ≲ u^A`);
* large separations: the expansion in determinants of the block kernel, in which every connected
  term contains both off-diagonal blocks, each `≲ L^{2/3}/k`.

This file
* proves the covariance inequality `|Cov(X,Y)| ≤ (Var X + Var Y)/2 ≤ (E X² + E Y²)/2`
  (`abs_covariance_le_half_add`, `abs_covariance_le_moment`);
* proves that the two regimes give exactly the field `GUEInputs.cov` of `Inputs.lean`
  (`cov_envelope_of_moment_and_far`): its conclusion is that field verbatim;
* derives the large-separation bound from a connected-expansion bound `|Cov| ≲ u^p · b · c` and
  block bounds `b, c ≲ u^q L^{2/3}/k` (`far_of_block_bounds`);
* bounds the off-diagonal blocks of eq:minorkernel, weighted by thermal factors `w₁(x)`, `w₂(y)`
  on both sides, from weighted mode bounds `|w φ_j| ≤ κ(j)` with `κ` antitone (Krasikov's uniform
  bound gives `κ(j) = C (j+1)^{-1/12}` for the unweighted modes), separating the edge modes
  `q ≤ r/2` from the far modes, which carry `e^{-k r/(4r')}`: `weighted_minorUpper_eq`,
  `weighted_minorLower_eq`, `abs_weighted_minorUpper_le`, `abs_weighted_minorLower_le` (and the
  unweighted `abs_minorUpper_le_of_antitone`, `abs_minorLower_le_of_antitone`).
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace MellinAveraging.Minors

section Covariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `|Cov(X, Y)| ≤ (Var X + Var Y)/2`, from `Var(X ± Y) ≥ 0`. -/
theorem abs_covariance_le_half_add [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) : |cov[X, Y; μ]| ≤ (Var[X; μ] + Var[Y; μ]) / 2 := by
  have h1 := variance_add hX hY
  have h2 := variance_sub hX hY
  have h3 := variance_nonneg (X + Y) μ
  have h4 := variance_nonneg (X - Y) μ
  rw [abs_le]
  constructor <;> linarith

/-- `|Cov(X, Y)| ≤ (E X² + E Y²)/2` for a probability measure. -/
theorem abs_covariance_le_moment [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) : |cov[X, Y; μ]| ≤ (μ[X ^ 2] + μ[Y ^ 2]) / 2 := by
  refine (abs_covariance_le_half_add hX hY).trans ?_
  have h1 := variance_le_expectation_sq hX.aestronglyMeasurable
  have h2 := variance_le_expectation_sq hY.aestronglyMeasurable
  linarith

/-- **eq:cov2 from its two regimes, in the form of `GUEInputs.cov`.** If the second moments of
`F_{B,L}` grow at most like a power of `u_L` (eq:momentbound) and, for separations
`k = L - L' ≥ L^{2/3}`, `|Cov(F_{B,L}, F_{B,L'})| ≲ u_L^{p} L^{4/3}/k²` (the connected
determinantal expansion), then the covariance envelope field `GUEInputs.cov` holds. -/
theorem cov_envelope_of_moment_and_far [IsProbabilityMeasure μ] (F : Ω → ℕ → ℝ)
    (hL2 : ∀ L, MemLp (fun ω => F ω L) 2 μ)
    (hmom : ∃ A₁ : ℝ, ∃ p₁ : ℕ, ∀ L : ℕ, 1 ≤ L →
      μ[(fun ω => F ω L) ^ 2] ≤ A₁ * (2 + Real.logb 2 L) ^ p₁)
    (hfar : ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => F ω L, fun ω => F ω L'; μ]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2)) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => F ω L, fun ω => F ω L'; μ]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
  obtain ⟨A₁, p₁, hm⟩ := hmom
  obtain ⟨A₂, p₂, hf⟩ := hfar
  refine ⟨max (max A₁ A₂) 0, max p₁ p₂, le_max_right _ _, fun L L' h1 h2 h3 => ?_⟩
  set A := max (max A₁ A₂) 0 with hA
  set p := max p₁ p₂ with hp
  have hL : 1 ≤ L := h1.trans h2
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL'1 : (1 : ℝ) ≤ L' := by exact_mod_cast h1
  have hlog : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two hL1
  have hlog' : 0 ≤ Real.logb 2 L' := Real.logb_nonneg one_lt_two hL'1
  have hlogle : Real.logb 2 L' ≤ Real.logb 2 L :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) (by exact_mod_cast h2)
  set u := 2 + Real.logb 2 L with hu
  have hu1 : 1 ≤ u := by rw [hu]; linarith
  have hA0 : 0 ≤ A := le_max_right _ _
  have hA1 : A₁ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA2 : A₂ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hup1 : u ^ p₁ ≤ u ^ p := pow_le_pow_right₀ hu1 (le_max_left _ _)
  have hup2 : u ^ p₂ ≤ u ^ p := pow_le_pow_right₀ hu1 (le_max_right _ _)
  have hupos : ∀ q : ℕ, 0 ≤ u ^ q := fun q => pow_nonneg (by linarith) q
  -- the moment regime
  have hmom' : |cov[fun ω => F ω L, fun ω => F ω L'; μ]| ≤ A * u ^ p := by
    refine (abs_covariance_le_moment (hL2 L) (hL2 L')).trans ?_
    have e1 := hm L hL
    have e2 := hm L' h1
    have hmono : (2 + Real.logb 2 L') ^ p₁ ≤ u ^ p₁ :=
      pow_le_pow_left₀ (by linarith) (by rw [hu]; linarith) p₁
    have e3 : A₁ * (2 + Real.logb 2 L') ^ p₁ ≤ A * u ^ p := by
      calc A₁ * (2 + Real.logb 2 L') ^ p₁ ≤ A * (2 + Real.logb 2 L') ^ p₁ :=
            mul_le_mul_of_nonneg_right hA1 (pow_nonneg (by linarith) _)
        _ ≤ A * u ^ p := mul_le_mul_of_nonneg_left (hmono.trans hup1) hA0
    have e4 : A₁ * u ^ p₁ ≤ A * u ^ p :=
      (mul_le_mul_of_nonneg_right hA1 (hupos _)).trans (mul_le_mul_of_nonneg_left hup1 hA0)
    rw [← hu] at e1
    linarith
  -- split on the separation
  set k := L - L' with hk
  set M : ℝ := (L : ℝ) ^ ((2 : ℝ) / 3) with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  unfold RankAverage.covEnvelope
  split_ifs with hk0
  · rw [mul_one]; exact hmom'
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    rcases le_or_gt M k with hMk | hMk
    · have hratio : M ^ 2 / (k : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_left₀ hM0 hMk 2
      rw [min_eq_right hratio]
      refine (hf L L' h1 h2 h3 hMk).trans ?_
      rw [← hu]
      have hr0 : 0 ≤ M ^ 2 / (k : ℝ) ^ 2 := by positivity
      calc A₂ * u ^ p₂ * (M ^ 2 / (k : ℝ) ^ 2) ≤ A * u ^ p * (M ^ 2 / (k : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hr0
            exact (mul_le_mul_of_nonneg_right hA2 (hupos _)).trans
              (mul_le_mul_of_nonneg_left hup2 hA0)
        _ = A * u ^ p * (M ^ 2 / (k : ℝ) ^ 2) := rfl
    · have hratio : 1 ≤ M ^ 2 / (k : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_left₀ hkpos.le hMk.le 2
      rw [min_eq_left hratio, mul_one]
      exact hmom'

/-- **The large-separation regime from block bounds.** If the covariance is bounded by the
product of the sizes `b`, `c` of the two off-diagonal kernel blocks (the connected expansion,
continuum version of `abs_cov_prod_stat_le`), and each block is `≲ u^q L^{2/3}/k`, then
`|Cov| ≲ u^{p+2q} L^{4/3}/k²`, which is the hypothesis `hfar` of
`cov_envelope_of_moment_and_far`. -/
theorem far_of_block_bounds (F : Ω → ℕ → ℝ) (b c : ℕ → ℕ → ℝ)
    (hconn : ∃ C : ℝ, ∃ p : ℕ, 0 ≤ C ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => F ω L, fun ω => F ω L'; μ]| ≤ C * (2 + Real.logb 2 L) ^ p * (b L L' * c L L'))
    (hbc : ∃ B : ℝ, ∃ q : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      0 ≤ b L L' ∧ 0 ≤ c L L' ∧
      b L L' ≤ B * (2 + Real.logb 2 L) ^ q * ((L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ)) ∧
      c L L' ≤ B * (2 + Real.logb 2 L) ^ q * ((L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ))) :
    ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => F ω L, fun ω => F ω L'; μ]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) := by
  obtain ⟨C, p, hC, hcv⟩ := hconn
  obtain ⟨B, q, hB⟩ := hbc
  refine ⟨C * B ^ 2, p + 2 * q, fun L L' h1 h2 h3 h4 => ?_⟩
  obtain ⟨hb0, hc0, hbB, hcB⟩ := hB L L' h1 h2 h3 h4
  set u := 2 + Real.logb 2 L with hu
  set e := (L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ) with he
  have hu0 : 0 ≤ u := by
    have : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast h1.trans h2)
    rw [hu]; linarith
  have hBq0 : 0 ≤ B * u ^ q * e := hb0.trans hbB
  refine (hcv L L' h1 h2 h3 h4).trans ?_
  calc C * u ^ p * (b L L' * c L L') ≤ C * u ^ p * ((B * u ^ q * e) * (B * u ^ q * e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hbB hcB hc0 hBq0) (by positivity)
    _ = C * B ^ 2 * u ^ (p + 2 * q) * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) := by
        rw [he]; ring

end Covariance

/-! ## Off-diagonal blocks from a uniform Hermite bound, with thermal weights -/

/-- The upper block of eq:minorkernel with two mode families: `φ₁ j x` stands for the level-`r`
function `w₁(x) φ_j(X_r(x))`, `φ₂ j y` for the level-`r'` function `w₂(y) φ_j(X_{r'}(y))`. -/
noncomputable def blockUpper (φ₁ φ₂ : ℕ → ℝ → ℝ) (r k : ℕ) (x y : ℝ) : ℝ :=
  minorPrefactor r k * ∑ q ∈ Icc 1 r,
    dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r * (φ₁ (r - q) x * φ₂ (r + k - q) y)

/-- The terms of the lower block with two mode families. -/
noncomputable def blockLowerTerm (φ₁ φ₂ : ℕ → ℝ → ℝ) (r k : ℕ) (x y : ℝ) (p : ℕ) : ℝ :=
  dFac (p : ℤ) r / dFac (p : ℤ) (r + k) * (φ₂ (r + k + p) y * φ₁ (r + p) x)

/-- The lower block of eq:minorkernel with two mode families. -/
noncomputable def blockLower (φ₁ φ₂ : ℕ → ℝ → ℝ) (r k : ℕ) (x y : ℝ) : ℝ :=
  -(minorPrefactor r k * ∑' p, blockLowerTerm φ₁ φ₂ r k x y p)

lemma minorUpper_eq_blockUpper (φ : ℕ → ℝ → ℝ) (Xr Xr' : ℝ → ℝ) (r k : ℕ) (x y : ℝ) :
    minorUpper φ Xr Xr' r k x y
      = blockUpper (fun j x => φ j (Xr x)) (fun j y => φ j (Xr' y)) r k x y := rfl

lemma minorLower_eq_blockLower (φ : ℕ → ℝ → ℝ) (Xr Xr' : ℝ → ℝ) (r k : ℕ) (x y : ℝ) :
    minorLower φ Xr Xr' r k y x
      = blockLower (fun j x => φ j (Xr x)) (fun j y => φ j (Xr' y)) r k x y := rfl

/-- **Thermal weights on both sides** (`w₁(x)` at rank `r`, `w₂(y)` at rank `r'`) are absorbed into
the mode families: `w₁(x) K̂_{r,r'}(x,y) w₂(y)` is the upper block of the weighted families. -/
theorem weighted_minorUpper_eq (φ : ℕ → ℝ → ℝ) (Xr Xr' w₁ w₂ : ℝ → ℝ) (r k : ℕ) (x y : ℝ) :
    w₁ x * minorUpper φ Xr Xr' r k x y * w₂ y
      = blockUpper (fun j x => w₁ x * φ j (Xr x)) (fun j y => w₂ y * φ j (Xr' y)) r k x y := by
  unfold minorUpper blockUpper
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun q _ => ?_
  ring

/-- Thermal weights on both sides of the lower block. -/
theorem weighted_minorLower_eq (φ : ℕ → ℝ → ℝ) (Xr Xr' w₁ w₂ : ℝ → ℝ) (r k : ℕ) (x y : ℝ) :
    w₁ x * minorLower φ Xr Xr' r k y x * w₂ y
      = blockLower (fun j x => w₁ x * φ j (Xr x)) (fun j y => w₂ y * φ j (Xr' y)) r k x y := by
  unfold minorLower blockLower
  have h : w₁ x * (∑' p, minorLowerTerm φ Xr Xr' r k y x p) * w₂ y
      = ∑' p, blockLowerTerm (fun j x => w₁ x * φ j (Xr x)) (fun j y => w₂ y * φ j (Xr' y))
          r k x y p := by
    rw [← tsum_mul_left, ← tsum_mul_right]
    congr 1
    funext p
    simp only [minorLowerTerm, blockLowerTerm]
    ring
  calc w₁ x * -(minorPrefactor r k * ∑' p, minorLowerTerm φ Xr Xr' r k y x p) * w₂ y
      = -(minorPrefactor r k * (w₁ x * (∑' p, minorLowerTerm φ Xr Xr' r k y x p) * w₂ y)) := by
        ring
    _ = _ := by rw [h]

/-- **Upper block, edge modes vs. far modes.** If both mode families obey `|φ_j| ≤ κ(j)` with `κ`
antitone (Krasikov: `κ(j) = C (j+1)^{-1/12}`; with thermal weights, see
`weighted_minorUpper_eq`), then
`|K̂_{r,r'}(x,y)| ≤ (rr')^{-1/12} (κ(r/2)² · 2r'/k + κ(0)² · r · e^{-kr/(4r')})`:
the edge modes `q ≤ r/2` give the `L^{2/3}/k` term, the far modes are suppressed by `e^{-ck}`. -/
theorem abs_blockUpper_le_of_antitone (φ₁ φ₂ : ℕ → ℝ → ℝ) {κ : ℕ → ℝ}
    (hκ : Antitone κ) (hφ₁ : ∀ j z, |φ₁ j z| ≤ κ j) (hφ₂ : ∀ j z, |φ₂ j z| ≤ κ j) {r k : ℕ}
    (hk : 0 < k) (x y : ℝ) :
    |blockUpper φ₁ φ₂ r k x y|
      ≤ minorPrefactor r k * (κ (r / 2) ^ 2 * (2 * ((r : ℝ) + k) / k)
          + κ 0 ^ 2 * r * Real.exp (-(k * r / (4 * ((r : ℝ) + k))))) := by
  have hκ0 : ∀ j, 0 ≤ κ j := fun j => (abs_nonneg _).trans (hφ₁ j 0)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set E := Real.exp (-(k * r / (4 * ((r : ℝ) + k)))) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  unfold blockUpper
  rw [abs_mul, abs_of_nonneg (minorPrefactor_nonneg r k)]
  apply mul_le_mul_of_nonneg_left _ (minorPrefactor_nonneg r k)
  have hterm : ∀ q ∈ Icc 1 r,
      |dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r * (φ₁ (r - q) x * φ₂ (r + k - q) y)|
        ≤ κ (r / 2) ^ 2 * (dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r) + κ 0 ^ 2 * E := by
    intro q hq
    have hq1 := (mem_Icc.1 hq).1
    have hqr := (mem_Icc.1 hq).2
    have hR0 := dFac_neg_ratio_nonneg (k := k) hqr
    rw [abs_mul, abs_of_nonneg hR0, abs_mul]
    have hφφ : |φ₁ (r - q) x| * |φ₂ (r + k - q) y| ≤ κ (r - q) * κ (r + k - q) :=
      mul_le_mul (hφ₁ _ _) (hφ₂ _ _) (abs_nonneg _) (hκ0 _)
    have hmono : κ (r + k - q) ≤ κ (r - q) := hκ (by omega)
    by_cases hedge : 2 * q ≤ r
    · -- edge mode: both indices are at least `r/2`
      have h1 : κ (r - q) ≤ κ (r / 2) := hκ (by omega)
      have hsq : κ (r - q) * κ (r + k - q) ≤ κ (r / 2) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 (hmono.trans h1) (hκ0 _) (hκ0 _)
      have := mul_le_mul_of_nonneg_left (hφφ.trans hsq) hR0
      have : 0 ≤ κ 0 ^ 2 * E := by positivity
      nlinarith
    · -- far mode: the factorial ratio is at most `e^{-kr/(4r')}`
      have hratio : dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r ≤ E := by
        refine (dFac_neg_ratio_le hqr).trans (Real.exp_le_exp.2 ?_)
        have hq' : (r : ℝ) ≤ 2 * q := by exact_mod_cast (show r ≤ 2 * q by omega)
        have hrk : (0 : ℝ) < (r : ℝ) + k := by positivity
        rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        have hkk : (0 : ℝ) ≤ k * (2 * ((r : ℝ) + k)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hq' hkk]
      have h0 : κ (r - q) * κ (r + k - q) ≤ κ 0 ^ 2 := by
        rw [sq]; exact mul_le_mul (hκ (Nat.zero_le _)) (hκ (Nat.zero_le _)) (hκ0 _) (hκ0 _)
      have h2 : (dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r)
          * (|φ₁ (r - q) x| * |φ₂ (r + k - q) y|) ≤ E * κ 0 ^ 2 :=
        mul_le_mul hratio (hφφ.trans h0) (by positivity) hE0
      have : 0 ≤ κ (r / 2) ^ 2 * (dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r) := by positivity
      nlinarith
  calc |∑ q ∈ Icc 1 r, dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r
          * (φ₁ (r - q) x * φ₂ (r + k - q) y)|
      ≤ ∑ q ∈ Icc 1 r, |dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r
          * (φ₁ (r - q) x * φ₂ (r + k - q) y)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Icc 1 r, (κ (r / 2) ^ 2 * (dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r)
          + κ 0 ^ 2 * E) := sum_le_sum hterm
    _ = κ (r / 2) ^ 2 * ∑ q ∈ Icc 1 r, dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r
          + κ 0 ^ 2 * r * E := by
        rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast; ring
    _ ≤ κ (r / 2) ^ 2 * (2 * ((r : ℝ) + k) / k) + κ 0 ^ 2 * r * E := by
        gcongr
        exact sum_dFac_neg_ratio_le r k hk

/-- The unweighted upper block of eq:minorkernel. -/
theorem abs_minorUpper_le_of_antitone (φ : ℕ → ℝ → ℝ) (Xr Xr' : ℝ → ℝ) {κ : ℕ → ℝ}
    (hκ : Antitone κ) (hφ : ∀ j z, |φ j z| ≤ κ j) {r k : ℕ} (hk : 0 < k) (x y : ℝ) :
    |minorUpper φ Xr Xr' r k x y|
      ≤ minorPrefactor r k * (κ (r / 2) ^ 2 * (2 * ((r : ℝ) + k) / k)
          + κ 0 ^ 2 * r * Real.exp (-(k * r / (4 * ((r : ℝ) + k))))) :=
  abs_blockUpper_le_of_antitone _ _ hκ (fun j _ => hφ j _) (fun j _ => hφ j _) hk x y

/-- **The thermally weighted upper block.** If the weighted mode functions obey
`|w₁(x) φ_j(X_r(x))| ≤ κ(j)` and `|w₂(y) φ_j(X_{r'}(y))| ≤ κ(j)` with `κ` antitone, then
`|w₁(x) K̂_{r,r'}(x,y) w₂(y)| ≤ (rr')^{-1/12} (κ(r/2)² · 2r'/k + κ(0)² r e^{-kr/(4r')})`. -/
theorem abs_weighted_minorUpper_le (φ : ℕ → ℝ → ℝ) (Xr Xr' w₁ w₂ : ℝ → ℝ) {κ : ℕ → ℝ}
    (hκ : Antitone κ) (hφ₁ : ∀ j x, |w₁ x * φ j (Xr x)| ≤ κ j)
    (hφ₂ : ∀ j y, |w₂ y * φ j (Xr' y)| ≤ κ j) {r k : ℕ} (hk : 0 < k) (x y : ℝ) :
    |w₁ x * minorUpper φ Xr Xr' r k x y * w₂ y|
      ≤ minorPrefactor r k * (κ (r / 2) ^ 2 * (2 * ((r : ℝ) + k) / k)
          + κ 0 ^ 2 * r * Real.exp (-(k * r / (4 * ((r : ℝ) + k))))) := by
  rw [weighted_minorUpper_eq]
  exact abs_blockUpper_le_of_antitone _ _ hκ hφ₁ hφ₂ hk x y

/-- **Lower block with two mode families.** If both families obey `|φ_j| ≤ κ(j)`, `κ` antitone,
then all modes have index `≥ r`, the series converges for `k ≥ 4`, and
`|block| ≤ (rr')^{-1/12} κ(r)² (1 + r'/(⌊k/2⌋ - 1))`. -/
theorem abs_blockLower_le_of_antitone (φ₁ φ₂ : ℕ → ℝ → ℝ) {κ : ℕ → ℝ} (hκ : Antitone κ)
    (hφ₁ : ∀ j z, |φ₁ j z| ≤ κ j) (hφ₂ : ∀ j z, |φ₂ j z| ≤ κ j) {r k : ℕ} (hk : 4 ≤ k)
    (x y : ℝ) :
    |blockLower φ₁ φ₂ r k x y|
      ≤ minorPrefactor r k * κ r ^ 2 * (1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1)) := by
  have hκ0 : ∀ j, 0 ≤ κ j := fun j => (abs_nonneg _).trans (hφ₁ j 0)
  set τ := κ r ^ 2 with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hbound : ∀ p, |blockLowerTerm φ₁ φ₂ r k x y p|
      ≤ τ * (dFac (p : ℤ) r / dFac (p : ℤ) (r + k)) := fun p => by
    rw [blockLowerTerm, abs_mul, abs_of_nonneg (dFac_nat_ratio_nonneg p r k), mul_comm τ,
      abs_mul]
    apply mul_le_mul_of_nonneg_left _ (dFac_nat_ratio_nonneg p r k)
    rw [hτ, sq]
    exact mul_le_mul ((hφ₂ _ _).trans (hκ (by omega))) ((hφ₁ _ _).trans (hκ (by omega)))
      (abs_nonneg _) (hκ0 _)
  have hg : Summable fun p : ℕ => τ * (dFac (p : ℤ) r / dFac (p : ℤ) (r + k)) := by
    refine summable_of_sum_range_le (c := τ * (1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1)))
      (fun p => mul_nonneg hτ0 (dFac_nat_ratio_nonneg p r k)) (fun N => ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_dFac_nat_ratio_le r k N hk) hτ0
  have hsum : Summable (blockLowerTerm φ₁ φ₂ r k x y) :=
    hg.of_norm_bounded (fun p => by rw [Real.norm_eq_abs]; exact hbound p)
  unfold blockLower
  rw [abs_neg, abs_mul, abs_of_nonneg (minorPrefactor_nonneg r k), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (minorPrefactor_nonneg r k)
  calc |∑' p, blockLowerTerm φ₁ φ₂ r k x y p|
      = ‖∑' p, blockLowerTerm φ₁ φ₂ r k x y p‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' p, ‖blockLowerTerm φ₁ φ₂ r k x y p‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ τ * (1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1)) := by
        apply Real.tsum_le_of_sum_range_le (fun p => norm_nonneg _)
        intro N
        calc ∑ p ∈ range N, ‖blockLowerTerm φ₁ φ₂ r k x y p‖
            ≤ ∑ p ∈ range N, τ * (dFac (p : ℤ) r / dFac (p : ℤ) (r + k)) :=
              sum_le_sum fun p _ => by rw [Real.norm_eq_abs]; exact hbound p
          _ = τ * ∑ p ∈ range N, dFac (p : ℤ) r / dFac (p : ℤ) (r + k) := by rw [mul_sum]
          _ ≤ τ * (1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left (sum_dFac_nat_ratio_le r k N hk) hτ0

/-- The unweighted lower block of eq:minorkernel. -/
theorem abs_minorLower_le_of_antitone (φ : ℕ → ℝ → ℝ) (Xr Xr' : ℝ → ℝ) {κ : ℕ → ℝ}
    (hκ : Antitone κ) (hφ : ∀ j z, |φ j z| ≤ κ j) {r k : ℕ} (hk : 4 ≤ k) (x y : ℝ) :
    |minorLower φ Xr Xr' r k y x|
      ≤ minorPrefactor r k * κ r ^ 2 * (1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1)) := by
  rw [minorLower_eq_blockLower]
  exact abs_blockLower_le_of_antitone _ _ hκ (fun j _ => hφ j _) (fun j _ => hφ j _) hk x y

/-- **The thermally weighted lower block**, for weighted mode bounds as in
`abs_weighted_minorUpper_le`. -/
theorem abs_weighted_minorLower_le (φ : ℕ → ℝ → ℝ) (Xr Xr' w₁ w₂ : ℝ → ℝ) {κ : ℕ → ℝ}
    (hκ : Antitone κ) (hφ₁ : ∀ j x, |w₁ x * φ j (Xr x)| ≤ κ j)
    (hφ₂ : ∀ j y, |w₂ y * φ j (Xr' y)| ≤ κ j) {r k : ℕ} (hk : 4 ≤ k) (x y : ℝ) :
    |w₁ x * minorLower φ Xr Xr' r k y x * w₂ y|
      ≤ minorPrefactor r k * κ r ^ 2 * (1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1)) := by
  rw [weighted_minorLower_eq]
  exact abs_blockLower_le_of_antitone _ _ hκ hφ₁ hφ₂ hk x y

end MellinAveraging.Minors

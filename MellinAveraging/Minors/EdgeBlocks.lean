import MellinAveraging.Minors.CovarianceBound
import MellinAveraging.HermiteBounds.Paper

/-!
# The off-diagonal minor blocks are `≲ L^{2/3}/k` (App. A.2, "each off-diagonal block is of
order `1/σ ∼ L^{2/3}/k`")

With mode bounds of Krasikov type, `|φ_j| ≤ K (2j+1)^{-1/12}` (proved in the paper's normalization
by `HermiteBounds.abs_gueHermiteFun_le` with `K = 2^{-1/4} √7`), the two-term bounds of
`CovarianceBound.lean` (edge modes and far modes) give, for corners `r` and `L = r + k` with
`k ≤ r` and `k ≥ L^{2/3}`:
* `abs_blockUpper_le_edge`: `|K̂_{r,L}(x,y)| ≤ 3075 K² L^{2/3}/k`;
* `abs_blockLower_le_edge`: `|K̂_{L,r}(y,x)| ≤ 14 K² L^{2/3}/k`;
and for the paper's Hermite functions (`abs_minorUpper_le_edge_gue`, `abs_minorLower_le_edge_gue`)
the same with `K² = 7/√2`.
-/

open Real Finset

namespace MellinAveraging.Minors

/-- The Krasikov-type mode bound `κ(j) = K (2j+1)^{-1/12}`. -/
noncomputable def krasikovMode (K : ℝ) (j : ℕ) : ℝ := K * (2 * (j : ℝ) + 1) ^ (-(1 / 12 : ℝ))

lemma krasikovMode_antitone {K : ℝ} (hK : 0 ≤ K) : Antitone (krasikovMode K) := by
  intro i j hij
  unfold krasikovMode
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith

lemma krasikovMode_sq (K : ℝ) (j : ℕ) :
    krasikovMode K j ^ 2 = K ^ 2 * (2 * (j : ℝ) + 1) ^ (-(1 / 6 : ℝ)) := by
  unfold krasikovMode
  rw [mul_pow, ← Real.rpow_natCast ((2 * (j : ℝ) + 1) ^ (-(1 / 12 : ℝ))),
    ← Real.rpow_mul (by positivity)]
  norm_num

/-- `κ(j)² ≤ K² r^{-1/6}` whenever `2j + 1 ≥ r ≥ 1`. -/
lemma krasikovMode_sq_le {K : ℝ} {j r : ℕ} (hr : 1 ≤ r) (hjr : r ≤ 2 * j + 1) :
    krasikovMode K j ^ 2 ≤ K ^ 2 * (r : ℝ) ^ (-(1 / 6 : ℝ)) := by
  rw [krasikovMode_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
  apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hr) _ (by norm_num)
  exact_mod_cast hjr

/-- `(r r')^{-1/12} ≤ r^{-1/6}`. -/
lemma minorPrefactor_le {r k : ℕ} (hr : 1 ≤ r) :
    minorPrefactor r k ≤ (r : ℝ) ^ (-(1 / 6 : ℝ)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold minorPrefactor
  calc ((r : ℝ) * (r + k)) ^ (-(1 / 12 : ℝ)) ≤ ((r : ℝ) * r) ^ (-(1 / 12 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
            (by positivity)) (by norm_num)
    _ = (r : ℝ) ^ (-(1 / 6 : ℝ)) := by
        rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num

/-- `2^{1/3} ≤ 3/2`. -/
lemma two_rpow_third_le : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 / 2 := by
  calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ ((3 / 2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 3 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num

/-- `r^{-1/3} ≤ (3/2) L^{-1/3}` for `L ≤ 2r`. -/
lemma rpow_neg_third_le {r L : ℝ} (hL : L ≤ 2 * r) (hL0 : 0 < L) :
    r ^ (-(1 / 3 : ℝ)) ≤ 3 / 2 * L ^ (-(1 / 3 : ℝ)) := by
  calc r ^ (-(1 / 3 : ℝ)) ≤ (L / 2) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    _ = (2 : ℝ) ^ (1 / 3 : ℝ) * L ^ (-(1 / 3 : ℝ)) := by
        rw [Real.div_rpow hL0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]
    _ ≤ 3 / 2 * L ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right two_rpow_third_le (by positivity)

/-- `L^{-1/3} · L = L^{2/3}`. -/
lemma rpow_neg_third_mul_self {L : ℝ} (hL : 0 < L) :
    L ^ (-(1 / 3 : ℝ)) * L = L ^ ((2 : ℝ) / 3) := by
  conv_lhs => rw [show L ^ (-(1 / 3 : ℝ)) * L = L ^ (-(1 / 3 : ℝ)) * L ^ (1 : ℝ) by
    rw [Real.rpow_one]]
  rw [← Real.rpow_add hL]
  norm_num

/-- `k² e^{-k/8} ≤ 3072`. -/
lemma sq_mul_exp_neg_le {k : ℝ} (hk : 0 ≤ k) : k ^ 2 * Real.exp (-(k / 8)) ≤ 3072 := by
  have h := Real.pow_div_factorial_le_exp (k / 8) (by positivity) 3
  have hpos := Real.exp_pos (k / 8)
  have hinv : Real.exp (-(k / 8)) * Real.exp (k / 8) = 1 := by rw [← Real.exp_add]; simp
  norm_num [Nat.factorial] at h
  rcases le_or_gt k 1 with hk1 | hk1
  · have : Real.exp (-(k / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  · -- `k³ ≤ 3072 e^{k/8}`
    have h3 : k ^ 3 ≤ 3072 * Real.exp (k / 8) := by nlinarith
    have hE := Real.exp_pos (-(k / 8))
    have : k ^ 3 * Real.exp (-(k / 8)) ≤ 3072 := by
      calc k ^ 3 * Real.exp (-(k / 8)) ≤ 3072 * Real.exp (k / 8) * Real.exp (-(k / 8)) :=
            mul_le_mul_of_nonneg_right h3 hE.le
        _ = 3072 := by rw [mul_assoc, mul_comm (Real.exp (k / 8)), hinv, mul_one]
    nlinarith

/-- From `L^{2/3} ≤ k ≤ r` (`L = r + k`, `r ≥ 1`): `k ≥ 4`. -/
lemma four_le_of_edge {r k : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r)
    (hkL : ((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ k) : 4 ≤ k := by
  have hL1 : (1 : ℝ) ≤ ((r + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + k)
  have hL0 : (0 : ℝ) ≤ ((r + k : ℕ) : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ k := (Real.one_le_rpow hL1 (by norm_num)).trans hkL
  have h3 : (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = ((r + k : ℕ) : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hcube : ((r + k : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
    rw [← h3]; exact pow_le_pow_left₀ (by positivity) hkL 3
  have h2k : (2 * k : ℝ) ≤ ((r + k : ℕ) : ℝ) := by
    push_cast; exact_mod_cast (by omega : 2 * k ≤ r + k)
  have h4 : (2 * k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 :=
    (pow_le_pow_left₀ (by linarith) h2k 2).trans hcube
  have : (4 : ℝ) ≤ k := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (k : ℝ) ^ 2 * (4 - k) := mul_pos (by positivity) (by linarith)
    nlinarith
  exact_mod_cast this

/-- **Upper block.** With `|φ₁ j|, |φ₂ j| ≤ K (2j+1)^{-1/12}`, `1 ≤ r`, `k ≤ r`, `L = r + k`
and `L^{2/3} ≤ k`: `|K̂_{r,L}(x,y)| ≤ 3075 K² L^{2/3}/k`. -/
theorem abs_blockUpper_le_edge (φ₁ φ₂ : ℕ → ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h₁ : ∀ j z, |φ₁ j z| ≤ krasikovMode K j) (h₂ : ∀ j z, |φ₂ j z| ≤ krasikovMode K j)
    {r k : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r) (hkL : ((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ k)
    (x y : ℝ) :
    |blockUpper φ₁ φ₂ r k x y| ≤ 3075 * K ^ 2 * (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k) := by
  have hk4 := four_le_of_edge hr hkr hkL
  have hk : 0 < k := by omega
  have base := abs_blockUpper_le_of_antitone φ₁ φ₂ (krasikovMode_antitone hK) h₁ h₂ (r := r) hk x y
  refine base.trans ?_
  set R : ℝ := (r : ℝ) with hR
  set L : ℝ := (r : ℝ) + k with hLdef
  have hLcast : ((r + k : ℕ) : ℝ) = L := by push_cast; rfl
  rw [hLcast]
  rw [hLcast] at hkL
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact_mod_cast hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkR : (k : ℝ) ≤ R := by rw [hR]; exact_mod_cast hkr
  have hRL : R ≤ L := by rw [hLdef]; linarith
  have hL2 : L ≤ 2 * R := by rw [hLdef]; linarith
  have hL1 : 1 ≤ L := by linarith
  have hkLe : (k : ℝ) ≤ L := by rw [hLdef]; linarith
  have hP := minorPrefactor_le (k := k) hr
  have hP0 := minorPrefactor_nonneg r k
  have hκ1 : krasikovMode K (r / 2) ^ 2 ≤ K ^ 2 * R ^ (-(1 / 6 : ℝ)) :=
    krasikovMode_sq_le hr (by omega)
  have hκ0 : krasikovMode K 0 ^ 2 = K ^ 2 := by rw [krasikovMode_sq]; norm_num
  set E := Real.exp (-(k * r / (4 * ((r : ℝ) + k)))) with hE
  have hE8 : E ≤ Real.exp (-((k : ℝ) / 8)) := by
    rw [hE]
    apply Real.exp_le_exp.2
    rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (0 : ℝ) ≤ k := by linarith
    nlinarith
  have hR6 : 0 < R ^ (-(1 / 6 : ℝ)) := by positivity
  have hthird : R ^ (-(1 / 6 : ℝ)) * R ^ (-(1 / 6 : ℝ)) = R ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have h13 := rpow_neg_third_le hL2 (by linarith)
  have hL23 := rpow_neg_third_mul_self (by linarith : (0 : ℝ) < L)
  -- term 1: edge modes
  have hT1 : minorPrefactor r k * (krasikovMode K (r / 2) ^ 2 * (2 * L / k))
      ≤ 3 * K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) := by
    calc minorPrefactor r k * (krasikovMode K (r / 2) ^ 2 * (2 * L / k))
        ≤ R ^ (-(1 / 6 : ℝ)) * (K ^ 2 * R ^ (-(1 / 6 : ℝ)) * (2 * L / k)) := by
          gcongr
      _ = 2 * K ^ 2 * (R ^ (-(1 / 6 : ℝ)) * R ^ (-(1 / 6 : ℝ))) * L / k := by ring
      _ = 2 * K ^ 2 * R ^ (-(1 / 3 : ℝ)) * L / k := by rw [hthird]
      _ ≤ 2 * K ^ 2 * (3 / 2 * L ^ (-(1 / 3 : ℝ))) * L / k := by gcongr
      _ = 3 * K ^ 2 * ((L ^ (-(1 / 3 : ℝ)) * L) / k) := by ring
      _ = 3 * K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) := by rw [hL23]
  -- term 2: far modes
  have h56 : R ^ (-(1 / 6 : ℝ)) * R ≤ L ^ ((2 : ℝ) / 3) * k := by
    have e1 : R ^ (-(1 / 6 : ℝ)) * R = R ^ ((5 : ℝ) / 6) := by
      conv_lhs => rw [show R ^ (-(1 / 6 : ℝ)) * R = R ^ (-(1 / 6 : ℝ)) * R ^ (1 : ℝ) by
        rw [Real.rpow_one]]
      rw [← Real.rpow_add (by linarith)]; norm_num
    have e2 : L ^ ((5 : ℝ) / 6) = L ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h16 : L ^ ((1 : ℝ) / 6) ≤ k :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 : ℝ) / 6 ≤ 2 / 3)).trans hkL
    rw [e1]
    calc R ^ ((5 : ℝ) / 6) ≤ L ^ ((5 : ℝ) / 6) :=
          Real.rpow_le_rpow (by linarith) hRL (by norm_num)
      _ = L ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 6) := e2
      _ ≤ L ^ ((2 : ℝ) / 3) * k := mul_le_mul_of_nonneg_left h16 (by positivity)
  have hT2 : minorPrefactor r k * (krasikovMode K 0 ^ 2 * r * E)
      ≤ 3072 * K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) := by
    have hexp := sq_mul_exp_neg_le (by linarith : (0 : ℝ) ≤ k)
    have hEpos : 0 ≤ Real.exp (-((k : ℝ) / 8)) := (Real.exp_pos _).le
    have hL23pos : 0 < L ^ ((2 : ℝ) / 3) := by positivity
    calc minorPrefactor r k * (krasikovMode K 0 ^ 2 * r * E)
        ≤ R ^ (-(1 / 6 : ℝ)) * (K ^ 2 * R * Real.exp (-((k : ℝ) / 8))) := by
          rw [hκ0]
          gcongr
      _ = K ^ 2 * (R ^ (-(1 / 6 : ℝ)) * R) * Real.exp (-((k : ℝ) / 8)) := by ring
      _ ≤ K ^ 2 * (L ^ ((2 : ℝ) / 3) * k) * Real.exp (-((k : ℝ) / 8)) := by gcongr
      _ = K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) * ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) / 8))) := by
          field_simp
      _ ≤ K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) * 3072 := by gcongr
      _ = 3072 * K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) := by ring
  have hsplit : minorPrefactor r k * (krasikovMode K (r / 2) ^ 2 * (2 * ((r : ℝ) + k) / k)
      + krasikovMode K 0 ^ 2 * r * E)
      = minorPrefactor r k * (krasikovMode K (r / 2) ^ 2 * (2 * L / k))
        + minorPrefactor r k * (krasikovMode K 0 ^ 2 * r * E) := by
    rw [hLdef]; ring
  rw [hsplit]
  linarith

/-- **Lower block.** Under the same hypotheses, `|K̂_{L,r}(y,x)| ≤ 14 K² L^{2/3}/k`. -/
theorem abs_blockLower_le_edge (φ₁ φ₂ : ℕ → ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h₁ : ∀ j z, |φ₁ j z| ≤ krasikovMode K j) (h₂ : ∀ j z, |φ₂ j z| ≤ krasikovMode K j)
    {r k : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r) (hkL : ((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ k)
    (x y : ℝ) :
    |blockLower φ₁ φ₂ r k x y| ≤ 14 * K ^ 2 * (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k) := by
  have hk4 := four_le_of_edge hr hkr hkL
  have base := abs_blockLower_le_of_antitone φ₁ φ₂ (krasikovMode_antitone hK) h₁ h₂ (r := r) hk4 x y
  refine base.trans ?_
  set R : ℝ := (r : ℝ) with hR
  set L : ℝ := (r : ℝ) + k with hLdef
  have hLcast : ((r + k : ℕ) : ℝ) = L := by push_cast; rfl
  rw [hLcast]
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact_mod_cast hr
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hkR : (k : ℝ) ≤ R := by rw [hR]; exact_mod_cast hkr
  have hL2 : L ≤ 2 * R := by rw [hLdef]; linarith
  have hkLe : (k : ℝ) ≤ L := by rw [hLdef]; linarith
  have hP := minorPrefactor_le (k := k) hr
  have hκ : krasikovMode K r ^ 2 ≤ K ^ 2 * R ^ (-(1 / 6 : ℝ)) := krasikovMode_sq_le hr (by omega)
  have hthird : R ^ (-(1 / 6 : ℝ)) * R ^ (-(1 / 6 : ℝ)) = R ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have h13 := rpow_neg_third_le hL2 (by linarith)
  have hL23 := rpow_neg_third_mul_self (by linarith : (0 : ℝ) < L)
  -- `⌊k/2⌋ - 1 ≥ k/8`
  have hhalf : (k : ℝ) / 8 ≤ ((k / 2 : ℕ) : ℝ) - 1 := by
    have h2 : k ≤ 2 * (k / 2) + 1 := by omega
    have : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    linarith
  have hfac : 1 + L / (((k / 2 : ℕ) : ℝ) - 1) ≤ 9 * L / k := by
    have hpos : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) - 1 := by linarith
    have h1 : L / (((k / 2 : ℕ) : ℝ) - 1) ≤ L / ((k : ℝ) / 8) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hhalf
    have h2 : L / ((k : ℝ) / 8) = 8 * L / k := by field_simp
    have h3 : (1 : ℝ) ≤ L / k := by rw [le_div_iff₀ (by linarith)]; linarith
    have h4 : 9 * L / k = 8 * L / k + L / k := by ring
    linarith
  calc minorPrefactor r k * krasikovMode K r ^ 2 * (1 + L / (((k / 2 : ℕ) : ℝ) - 1))
      ≤ R ^ (-(1 / 6 : ℝ)) * (K ^ 2 * R ^ (-(1 / 6 : ℝ))) * (9 * L / k) := by
        have hden : 0 < ((k / 2 : ℕ) : ℝ) - 1 := by linarith
        have hnn : 0 ≤ 1 + L / (((k / 2 : ℕ) : ℝ) - 1) :=
          add_nonneg zero_le_one (div_nonneg (by linarith) hden.le)
        exact mul_le_mul (mul_le_mul hP hκ (sq_nonneg _) (by positivity)) hfac hnn
          (by positivity)
    _ = 9 * K ^ 2 * (R ^ (-(1 / 6 : ℝ)) * R ^ (-(1 / 6 : ℝ))) * L / k := by ring
    _ = 9 * K ^ 2 * R ^ (-(1 / 3 : ℝ)) * L / k := by rw [hthird]
    _ ≤ 9 * K ^ 2 * (3 / 2 * L ^ (-(1 / 3 : ℝ))) * L / k := by gcongr
    _ = 27 / 2 * K ^ 2 * ((L ^ (-(1 / 3 : ℝ)) * L) / k) := by ring
    _ = 27 / 2 * K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) := by rw [hL23]
    _ ≤ 14 * K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) := by
        have : 0 ≤ K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) := by positivity
        nlinarith

/-- The paper's Hermite functions satisfy the Krasikov-type mode bound with
`K = 2^{-1/4} √7` (`HermiteBounds.abs_gueHermiteFun_le`). -/
lemma abs_gueHermiteFun_le_krasikovMode (j : ℕ) (X : ℝ) :
    |Hermite.gueHermiteFun j X| ≤ krasikovMode ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) j := by
  have := HermiteBounds.abs_gueHermiteFun_le j X
  unfold krasikovMode
  rw [mul_assoc]
  exact this

/-- **eq:minorkernel, upper block, for GUE minors:** with the paper's Hermite functions and any
edge maps, `|K̂_{r,L}(x,y)| ≤ 3075 K₇² L^{2/3}/k` (`K₇ = 2^{-1/4}√7`) for `k ≤ r`,
`L^{2/3} ≤ k`. -/
theorem abs_minorUpper_le_edge_gue (Xr Xr' : ℝ → ℝ) {r k : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r)
    (hkL : ((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ k) (x y : ℝ) :
    |minorUpper Hermite.gueHermiteFun Xr Xr' r k x y|
      ≤ 3075 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2
          * (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k) := by
  rw [minorUpper_eq_blockUpper]
  exact abs_blockUpper_le_edge _ _ (by positivity)
    (fun j z => abs_gueHermiteFun_le_krasikovMode j _)
    (fun j z => abs_gueHermiteFun_le_krasikovMode j _) hr hkr hkL x y

/-- **eq:minorkernel, lower block, for GUE minors.** -/
theorem abs_minorLower_le_edge_gue (Xr Xr' : ℝ → ℝ) {r k : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r)
    (hkL : ((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ k) (x y : ℝ) :
    |minorLower Hermite.gueHermiteFun Xr Xr' r k y x|
      ≤ 14 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2
          * (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k) := by
  rw [minorLower_eq_blockLower]
  exact abs_blockLower_le_edge _ _ (by positivity)
    (fun j z => abs_gueHermiteFun_le_krasikovMode j _)
    (fun j z => abs_gueHermiteFun_le_krasikovMode j _) hr hkr hkL x y

end MellinAveraging.Minors

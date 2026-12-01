import MellinAveraging.Minors.EnvelopeThermal
import MellinAveraging.Minors.EdgeBlocks
import MellinAveraging.Defect.Cov.Literature

/-!
# eq. (A.8) for gaps up to twice the smaller rank

`Minors.EdgeBlocks` proves the uniform bound (A.8) `|K̂_{r,L}| + |K̂_{L,r}| ≲ L^{2/3}/k`
(`L = r + k`, edge coordinates, Jacobian `(rL)^{-1/12}` included) for `L^{2/3} ≤ k ≤ r`. The
four corners of eq. (6.10) have cross-group gaps up to `j + k(L')`, slightly more than the smaller
rank `L' - k(L')` when `j = L - L'` is close to `L/2`. The same two-term argument (edge modes
`q ≤ r/2` and far modes suppressed by `e^{-kr/(4L)}`) works for `k ≤ 2r` with a larger constant:

* `abs_minorKernelUpper_le_sup`: `|K_{r,r+k}(X,Y)| ≤ (r(r+k))^{1/12} · C_blk (r+k)^{2/3}/k`,
* `abs_minorKernelLower_le_sup`: `|K_{r+k,r}(Y,X)| ≤ (r(r+k))^{1/12} · C_blk (r+k)^{2/3}/k`,

for all `X, Y ∈ ℝ`, `1 ≤ r`, `4 ≤ k ≤ 2r`, `(r+k)^{2/3} ≤ k`, with `C_blk = 6915 · K₇²`,
`K₇ = 2^{-1/4}√7` (Krasikov's bound in the paper's normalisation).
-/

open Real Finset
open MellinAveraging.Literature MellinAveraging.Minors

noncomputable section

namespace MellinAveraging.Defect.Cov

/-- The constant of eq. (A.8) for `k ≤ 2r`. -/
def blkC : ℝ := 6915 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2

lemma blkC_pos : 0 < blkC := by unfold blkC; positivity

/-- `3^{1/3} ≤ 3/2`. -/
lemma three_rpow_third_le : (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 / 2 := by
  calc (3 : ℝ) ^ (1 / 3 : ℝ) ≤ ((3 / 2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 3 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num

/-- `r^{-1/3} ≤ (3/2) L^{-1/3}` for `L ≤ 3r`. -/
lemma rpow_neg_third_le_three {r L : ℝ} (hL : L ≤ 3 * r) (hL0 : 0 < L) :
    r ^ (-(1 / 3 : ℝ)) ≤ 3 / 2 * L ^ (-(1 / 3 : ℝ)) := by
  calc r ^ (-(1 / 3 : ℝ)) ≤ (L / 3) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    _ = (3 : ℝ) ^ (1 / 3 : ℝ) * L ^ (-(1 / 3 : ℝ)) := by
        rw [Real.div_rpow hL0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          div_inv_eq_mul, mul_comm]
    _ ≤ 3 / 2 * L ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right three_rpow_third_le (by positivity)

/-- `k² e^{-k/12} ≤ 6912`. -/
lemma sq_mul_exp_neg_twelfth_le {k : ℝ} (hk : 0 ≤ k) : k ^ 2 * Real.exp (-(k / 12)) ≤ 6912 := by
  have h := Minors.sq_mul_exp_neg_le (k := 2 * k / 3) (by positivity)
  have e : (2 * k / 3) / 8 = k / 12 := by ring
  rw [e] at h
  nlinarith [Real.exp_pos (-(k / 12))]

/-- **Upper block, `k ≤ 2r`.** -/
theorem abs_blockUpper_le_edge_two (φ₁ φ₂ : ℕ → ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h₁ : ∀ j z, |φ₁ j z| ≤ krasikovMode K j) (h₂ : ∀ j z, |φ₂ j z| ≤ krasikovMode K j)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ 2 * r)
    (hkL : ((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ k) (x y : ℝ) :
    |blockUpper φ₁ φ₂ r k x y| ≤ 6915 * K ^ 2 * (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k) := by
  have base := abs_blockUpper_le_of_antitone φ₁ φ₂ (krasikovMode_antitone hK) h₁ h₂ (r := r)
    (k := k) (by omega) x y
  refine base.trans ?_
  set R : ℝ := (r : ℝ) with hR
  set L : ℝ := (r : ℝ) + k with hLdef
  have hLcast : ((r + k : ℕ) : ℝ) = L := by push_cast; rfl
  rw [hLcast]
  rw [hLcast] at hkL
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact_mod_cast hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkR : (k : ℝ) ≤ 2 * R := by rw [hR]; exact_mod_cast hkr
  have hRL : R ≤ L := by rw [hLdef]; linarith
  have hL3 : L ≤ 3 * R := by rw [hLdef]; linarith
  have hL1 : 1 ≤ L := by linarith
  have hP := minorPrefactor_le (k := k) hr
  have hP0 := minorPrefactor_nonneg r k
  have hκ1 : krasikovMode K (r / 2) ^ 2 ≤ K ^ 2 * R ^ (-(1 / 6 : ℝ)) :=
    krasikovMode_sq_le hr (by omega)
  have hκ0 : krasikovMode K 0 ^ 2 = K ^ 2 := by rw [krasikovMode_sq]; norm_num
  set E := Real.exp (-(k * r / (4 * ((r : ℝ) + k)))) with hE
  have hE12 : E ≤ Real.exp (-((k : ℝ) / 12)) := by
    rw [hE]
    apply Real.exp_le_exp.2
    rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (0 : ℝ) ≤ k := by linarith
    nlinarith
  have hR6 : 0 < R ^ (-(1 / 6 : ℝ)) := by positivity
  have hthird : R ^ (-(1 / 6 : ℝ)) * R ^ (-(1 / 6 : ℝ)) = R ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have h13 := rpow_neg_third_le_three hL3 (by linarith)
  have hL23 := rpow_neg_third_mul_self (by linarith : (0 : ℝ) < L)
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
      ≤ 6912 * K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) := by
    have hexp := sq_mul_exp_neg_twelfth_le (by linarith : (0 : ℝ) ≤ k)
    have hL23pos : 0 < L ^ ((2 : ℝ) / 3) := by positivity
    calc minorPrefactor r k * (krasikovMode K 0 ^ 2 * r * E)
        ≤ R ^ (-(1 / 6 : ℝ)) * (K ^ 2 * R * Real.exp (-((k : ℝ) / 12))) := by
          rw [hκ0]
          gcongr
      _ = K ^ 2 * (R ^ (-(1 / 6 : ℝ)) * R) * Real.exp (-((k : ℝ) / 12)) := by ring
      _ ≤ K ^ 2 * (L ^ ((2 : ℝ) / 3) * k) * Real.exp (-((k : ℝ) / 12)) := by gcongr
      _ = K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) * ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) / 12))) := by
          field_simp
      _ ≤ K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) * 6912 := by gcongr
      _ = 6912 * K ^ 2 * (L ^ ((2 : ℝ) / 3) / k) := by ring
  have hsplit : minorPrefactor r k * (krasikovMode K (r / 2) ^ 2 * (2 * ((r : ℝ) + k) / k)
      + krasikovMode K 0 ^ 2 * r * E)
      = minorPrefactor r k * (krasikovMode K (r / 2) ^ 2 * (2 * L / k))
        + minorPrefactor r k * (krasikovMode K 0 ^ 2 * r * E) := by
    rw [hLdef]; ring
  rw [hsplit]
  linarith

/-- **Lower block, `k ≤ 2r`.** -/
theorem abs_blockLower_le_edge_two (φ₁ φ₂ : ℕ → ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h₁ : ∀ j z, |φ₁ j z| ≤ krasikovMode K j) (h₂ : ∀ j z, |φ₂ j z| ≤ krasikovMode K j)
    {r k : ℕ} (hr : 1 ≤ r) (hk4 : 4 ≤ k) (hkr : k ≤ 2 * r) (x y : ℝ) :
    |blockLower φ₁ φ₂ r k x y| ≤ 14 * K ^ 2 * (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k) := by
  have base := abs_blockLower_le_of_antitone φ₁ φ₂ (krasikovMode_antitone hK) h₁ h₂ (r := r) (k := k)
    hk4 x y
  refine base.trans ?_
  set R : ℝ := (r : ℝ) with hR
  set L : ℝ := (r : ℝ) + k with hLdef
  have hLcast : ((r + k : ℕ) : ℝ) = L := by push_cast; rfl
  rw [hLcast]
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact_mod_cast hr
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hkR : (k : ℝ) ≤ 2 * R := by rw [hR]; exact_mod_cast hkr
  have hL3 : L ≤ 3 * R := by rw [hLdef]; linarith
  have hkLe : (k : ℝ) ≤ L := by rw [hLdef]; linarith
  have hP := minorPrefactor_le (k := k) hr
  have hκ : krasikovMode K r ^ 2 ≤ K ^ 2 * R ^ (-(1 / 6 : ℝ)) := krasikovMode_sq_le hr (by omega)
  have hthird : R ^ (-(1 / 6 : ℝ)) * R ^ (-(1 / 6 : ℝ)) = R ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have h13 := rpow_neg_third_le_three hL3 (by linarith)
  have hL23 := rpow_neg_third_mul_self (by linarith : (0 : ℝ) < L)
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

/-! ## From edge coordinates to the kernels of `levelKernel` -/

lemma minorPrefactor_pos {r k : ℕ} (hr : 1 ≤ r) : 0 < minorPrefactor r k := by
  unfold minorPrefactor
  have : (0 : ℝ) < (r : ℝ) * (r + k) := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    positivity
  exact Real.rpow_pos_of_pos this _

lemma minorPrefactor_mul_inv {r k : ℕ} (hr : 1 ≤ r) :
    minorPrefactor r k * ((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ) = 1 := by
  unfold minorPrefactor
  have : (0 : ℝ) < (r : ℝ) * (r + k) := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    positivity
  rw [← Real.rpow_add this]; norm_num

lemma blockUpper_eq_minorKernelUpper (r k : ℕ) (X Y : ℝ) :
    blockUpper Hermite.gueHermiteFun Hermite.gueHermiteFun r k X Y
      = minorPrefactor r k * minorKernelUpper r (r + k) X Y := by
  unfold blockUpper minorKernelUpper
  congr 1
  refine sum_congr rfl fun q hq => ?_
  rw [minorUpperCoeff_eq (mem_Icc.1 hq).2]
  ring

lemma blockLower_eq_minorKernelLower (r k : ℕ) (X Y : ℝ) :
    blockLower Hermite.gueHermiteFun Hermite.gueHermiteFun r k X Y
      = minorPrefactor r k * minorKernelLower r (r + k) Y X := by
  unfold blockLower minorKernelLower blockLowerTerm
  rw [mul_neg]
  congr 2
  refine tsum_congr fun p => ?_
  rw [minorLowerCoeff_eq]
  ring

/-- **(A.8), upper block, in the paper's `X`-units:**
`|K_{r,r+k}(X,Y)| ≤ (r(r+k))^{1/12} · C_blk (r+k)^{2/3}/k` for `4 ≤ k ≤ 2r`, `(r+k)^{2/3} ≤ k`. -/
theorem abs_minorKernelUpper_le_sup {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ 2 * r)
    (hkL : ((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ k) (X Y : ℝ) :
    |minorKernelUpper r (r + k) X Y|
      ≤ ((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ) * (blkC * (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k)) := by
  have h := abs_blockUpper_le_edge_two Hermite.gueHermiteFun Hermite.gueHermiteFun
    (by positivity) (fun j z => abs_gueHermiteFun_le_krasikovMode j z)
    (fun j z => abs_gueHermiteFun_le_krasikovMode j z) hr hk hkr hkL X Y
  rw [blockUpper_eq_minorKernelUpper, abs_mul, abs_of_pos (minorPrefactor_pos hr)] at h
  have hinv := minorPrefactor_mul_inv (k := k) hr
  have hc : (0 : ℝ) ≤ ((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ) := by positivity
  calc |minorKernelUpper r (r + k) X Y|
      = ((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ) *
          (minorPrefactor r k * |minorKernelUpper r (r + k) X Y|) := by
        rw [← mul_assoc, mul_comm (((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ)), hinv, one_mul]
    _ ≤ ((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ) *
          (6915 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2 * (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k)) :=
        mul_le_mul_of_nonneg_left h hc
    _ = _ := by unfold blkC; ring

/-- **(A.8), lower block, in the paper's `X`-units.** -/
theorem abs_minorKernelLower_le_sup {r k : ℕ} (hr : 1 ≤ r) (hk4 : 4 ≤ k) (hkr : k ≤ 2 * r)
    (X Y : ℝ) :
    |minorKernelLower r (r + k) Y X|
      ≤ ((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ) * (blkC * (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k)) := by
  have h := abs_blockLower_le_edge_two Hermite.gueHermiteFun Hermite.gueHermiteFun
    (by positivity) (fun j z => abs_gueHermiteFun_le_krasikovMode j z)
    (fun j z => abs_gueHermiteFun_le_krasikovMode j z) hr hk4 hkr X Y
  rw [blockLower_eq_minorKernelLower, abs_mul, abs_of_pos (minorPrefactor_pos hr)] at h
  have hinv := minorPrefactor_mul_inv (k := k) hr
  have hc : (0 : ℝ) ≤ ((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ) := by positivity
  have hK : 14 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2 ≤ blkC := by
    unfold blkC; nlinarith [sq_nonneg ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7)]
  have hq : 0 ≤ ((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k := by positivity
  calc |minorKernelLower r (r + k) Y X|
      = ((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ) *
          (minorPrefactor r k * |minorKernelLower r (r + k) Y X|) := by
        rw [← mul_assoc, mul_comm (((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ)), hinv, one_mul]
    _ ≤ ((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ) *
          (14 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2 * (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k)) :=
        mul_le_mul_of_nonneg_left h hc
    _ ≤ ((r : ℝ) * (r + k)) ^ (1 / 12 : ℝ) * (blkC * (((r + k : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / k)) := by
        gcongr

/-- The lower-block series converges for `k ≥ 4` (all `X`, `Y`). -/
lemma summable_minorKernelLower_terms {r k : ℕ} (hk4 : 4 ≤ k) (X Y : ℝ) :
    Summable fun p : ℕ => minorLowerCoeff r (r + k) p * Hermite.gueHermiteFun (r + k + p) Y *
      Hermite.gueHermiteFun (r + p) X := by
  have h := summable_minorLower_terms Hermite.gueHermiteFun id id (r := r) hk4 (x := X) (y := Y)
    (τ := ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2) (fun p => by
      rw [abs_mul, sq]
      exact mul_le_mul (abs_gueHermiteFun_le_K₇ _ _) (abs_gueHermiteFun_le_K₇ _ _)
        (abs_nonneg _) (by positivity))
  refine h.congr fun p => ?_
  simp only [minorLowerTerm, id, minorLowerCoeff_eq]
  ring

end MellinAveraging.Defect.Cov

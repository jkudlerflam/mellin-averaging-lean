import MellinAveraging.PlateauDefect
import MellinAveraging.Minors.EdgeBlocks
import MellinAveraging.EdgeBounds.Growth

/-!
# Size of the rank separation `k_μ(L) = ⌊2μ (u_L/2)^{1/3} L^{2/3}⌋` (eq. (6.3))

* `kMu_le_near`: `k_μ(N) ≤ 2μ (2 + u_N) N^{2/3}` (all `N`): the pair spans `d_N ≲ u N^{2/3}` ranks;
* `kMu_bounds_eventually`: for fixed `μ > 0` there is `N₀` with `4 ≤ k_μ(N)`,
  `N^{2/3} ≤ k_μ(N)` and `6 k_μ(N) ≤ N` for all `N ≥ N₀` (the within-pair blocks are in the
  regime of eq. (A.8), "since `k_μ/L^{2/3}` eventually exceeds one", and the pair stays inside
  `[5N/6, N]`).

All with `u_N = log₂ N` (`PlateauDefect.uRank`).
-/

open Real

noncomputable section

namespace MellinAveraging.Defect.Cov

open MellinAveraging.PlateauDefect

/-- The unrounded separation `2μ (u_N/2)^{1/3} N^{2/3}`. -/
def kX (μ : ℝ) (N : ℕ) : ℝ := 2 * μ * (uRank N / 2) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)

lemma uRank_nonneg (N : ℕ) : 0 ≤ uRank N := EdgeBounds.logb_two_nonneg N

lemma kX_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) : 0 ≤ kX μ N := by
  unfold kX; have := uRank_nonneg N; positivity

lemma kMu_eq_floor (μ : ℝ) (N : ℕ) : kMu μ N = ⌊kX μ N⌋₊ := rfl

lemma kMu_le_kX {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) : (kMu μ N : ℝ) ≤ kX μ N :=
  Nat.floor_le (kX_nonneg hμ N)

lemma kX_lt_kMu_add_one (μ : ℝ) (N : ℕ) : kX μ N < kMu μ N + 1 := Nat.lt_floor_add_one _

/-- `(u/2)^{1/3} ≤ 2 + u` for `u ≥ 0`. -/
lemma rpow_third_half_le {u : ℝ} (hu : 0 ≤ u) : (u / 2) ^ (1 / 3 : ℝ) ≤ 2 + u := by
  rcases le_or_gt (u / 2) 1 with h | h
  · calc (u / 2) ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) h (by norm_num)
      _ ≤ 2 + u := by linarith
  · calc (u / 2) ^ (1 / 3 : ℝ) ≤ (u / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
      _ ≤ 2 + u := by rw [Real.rpow_one]; linarith

/-- **Near-regime size:** `k_μ(N) ≤ 2μ (2 + log₂ N) N^{2/3}`. -/
lemma kMu_le_near {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    (kMu μ N : ℝ) ≤ 2 * μ * (2 + Real.logb 2 N) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  refine (kMu_le_kX hμ N).trans ?_
  unfold kX
  have h := rpow_third_half_le (uRank_nonneg N)
  have : uRank N = Real.logb 2 N := rfl
  rw [this] at h
  have h0 : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  calc 2 * μ * (uRank N / 2) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)
      = 2 * μ * (Real.logb 2 N / 2) ^ (1 / 3 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := rfl
    _ ≤ 2 * μ * (2 + Real.logb 2 N) * (N : ℝ) ^ ((2 : ℝ) / 3) := by gcongr

/-- `log₂ N ≤ 3 √N`. -/
lemma logb_two_le_three_sqrt (N : ℕ) : Real.logb 2 N ≤ 3 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hN : (0 : ℝ) ≤ N := by positivity
  have h := Real.log_le_rpow_div hN (by norm_num : (0 : ℝ) < 1 / 2)
  have hl2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl0 : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hl0]
  have hs : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
  calc Real.log N ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := h
    _ = 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
    _ ≤ 3 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log 2 := by nlinarith

/-- `(N^{1/6})^2 = N^{1/3}`, `(N^{1/3})^2 = N^{2/3}` etc. -/
lemma rpow_add_self {x : ℝ} (hx : 0 < x) (a : ℝ) : x ^ a * x ^ a = x ^ (2 * a) := by
  rw [← Real.rpow_add hx]; ring_nf

/-- **Eventual size of `k_μ`.** -/
theorem kMu_bounds_eventually {μ : ℝ} (hμ : 0 < μ) :
    ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      4 ≤ kMu μ N ∧ (N : ℝ) ^ ((2 : ℝ) / 3) ≤ kMu μ N ∧ 6 * kMu μ N ≤ N := by
  set A : ℝ := (2 : ℝ) ^ (2 / μ ^ 3) with hA
  set B : ℝ := (18 * μ) ^ 6 with hB
  refine ⟨max 8 (max ⌈A⌉₊ ⌈B⌉₊), le_max_left _ _, fun N hN => ?_⟩
  have hN8 : 8 ≤ N := le_trans (le_max_left _ _) hN
  have hNA : A ≤ N := (Nat.le_ceil A).trans (by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hNB : B ≤ N := (Nat.le_ceil B).trans (by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set u := uRank N with hu
  have hu0 : 0 ≤ u := uRank_nonneg N
  -- `u ≥ 2/μ³`
  have huA : 2 / μ ^ 3 ≤ u := by
    rw [hu, uRank, Real.le_logb_iff_rpow_le one_lt_two hN0]; exact hNA
  -- `(u/2)^{1/3} ≥ 1/μ`
  have hcube : 1 / μ ≤ (u / 2) ^ (1 / 3 : ℝ) := by
    have h1 : (1 / μ) ^ (3 : ℕ) ≤ u / 2 := by
      rw [div_pow, one_pow, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : 2 / μ ^ 3 = 1 / μ ^ 3 * 2 := by ring
      linarith
    calc 1 / μ = ((1 / μ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (u / 2) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hN23 : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := by positivity
  -- lower bound `k > 2 N^{2/3} - 1`
  have hX2 : 2 * (N : ℝ) ^ (2 / 3 : ℝ) ≤ kX μ N := by
    unfold kX
    have : 2 * μ * (1 / μ) = 2 := by field_simp
    calc 2 * (N : ℝ) ^ (2 / 3 : ℝ) = 2 * μ * (1 / μ) * (N : ℝ) ^ (2 / 3 : ℝ) := by rw [this]
      _ ≤ 2 * μ * (uRank N / 2) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by gcongr
  have hk := kX_lt_kMu_add_one μ N
  have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    calc (4 : ℝ) = (8 : ℝ) ^ (2 / 3 : ℝ) := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN8)
          (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have : (3 : ℝ) < kMu μ N := by linarith
    exact_mod_cast (show 3 < kMu μ N by exact_mod_cast this)
  · show (N : ℝ) ^ (2 / 3 : ℝ) ≤ kMu μ N
    linarith
  · -- upper bound `k ≤ N/6`
    have hkX := kMu_le_kX hμ.le N
    have hlog : u / 2 ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have := logb_two_le_three_sqrt N
      have h0 : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
      rw [hu, uRank]; linarith
    have h16 : (u / 2) ^ (1 / 3 : ℝ) ≤ 3 / 2 * (N : ℝ) ^ (1 / 6 : ℝ) := by
      calc (u / 2) ^ (1 / 3 : ℝ) ≤ (2 * (N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hlog (by norm_num)
        _ = (2 : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN0.le]; norm_num
        _ ≤ 3 / 2 * (N : ℝ) ^ (1 / 6 : ℝ) := by
            gcongr; exact Minors.two_rpow_third_le
    have hN6 : 18 * μ ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
      calc 18 * μ = ((18 * μ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (N : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hNB (by norm_num)
    have e1 : (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) = N := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
    have hX : kX μ N ≤ N / 6 := by
      unfold kX
      have hp6 : 0 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by positivity
      calc 2 * μ * (uRank N / 2) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)
          ≤ 2 * μ * (3 / 2 * (N : ℝ) ^ (1 / 6 : ℝ)) * (N : ℝ) ^ (2 / 3 : ℝ) := by gcongr
        _ = (18 * μ) * ((N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) / 6 := by ring
        _ ≤ (N : ℝ) ^ (1 / 6 : ℝ) * ((N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) / 6 := by
            gcongr
        _ = N / 6 := by linear_combination e1 / 6
    have : (6 * kMu μ N : ℝ) ≤ N := by linarith
    exact_mod_cast this

end MellinAveraging.Defect.Cov

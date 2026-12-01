import Mathlib
import MellinAveraging.BandWhite.SiteModels
import MellinAveraging.BandWhite.FreeMoments
import MellinAveraging.BandWhite.FreeDeep

/-!
# The free single-loop first moment of the high-pass envelope (`notes/band_white/PROOF.md` §6.4)

Notation: `T = L^{1/3}`, `k = rankBand L`, `P = 2^k`, `D = cornerDepth β L = 2N`,
`θ₀ = bandTheta k L = P/T`, `φ = fejerGrid θ₀`, `δ = domErr k L D = D·entErr/T`,
`t = paperTau b L`, `w = 1 + log₂ L`.

* `hp_row_sum_le`: `Σ_i ρ_i G_i` (`G_i = loopG`), split into shallow rows (`2dd < D`, flat part
  `D(2δT + 5De)·42tL^{-2/3}` and Fejér tails `≲ (T/θ₀) log L · tL^{-2/3}`) and deep rows (depth
  `≥ N`, `loopG` exponentially small by `deep_kernel_le`).
* `hp_pair_sum_le`: `Σ_{i,j} κ_{ij} D_{ij}` (`D_{ij} = loopD`), with the row bound
  `Σ_j Φ(i-j) min(1, |i-j|x) ≤ (8x/(πθ₀))(1 + log L) + x/2` (`hp_row_pair_le`).
* `hp_arith_*`: each of the five pieces is `≤ c·w^{12}/P`, given `P^{12} ≤ L`.
* **`highpass_loop_bound_of_twelve`** (conditional on the band size `(2^k)^{12} ≤ L`) and
  **`highpass_loop_bound`**:
  `½ Σ_i ρ_i G_i + ¼ Σ_{i,j} κ_{ij} D_{ij} ≤ K (1 + log₂ L)^A 2^{-k}` for `L ≥ L₀`, all `m ≥ L`.
-/

open Real Finset

namespace MellinAveraging.BandWhite

noncomputable section

/-! ### Summation helpers -/

lemma hp_harm (n : ℕ) : ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  push_cast at h
  simpa [one_div] using h

lemma hp_sum_natAbs_le (G : ℕ → ℝ) (hG : ∀ k, 0 ≤ G k) (s : Finset ℤ) (M : ℕ)
    (hs : ∀ n ∈ s, n.natAbs ≤ M) :
    ∑ n ∈ s, G n.natAbs ≤ 2 * ∑ k ∈ Finset.range (M + 1), G k := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n => 0 ≤ n), two_mul]
  have key : ∀ t : Finset ℤ, t ⊆ s → Set.InjOn Int.natAbs t →
      ∑ n ∈ t, G n.natAbs ≤ ∑ k ∈ Finset.range (M + 1), G k := by
    intro t hts hinj
    rw [← Finset.sum_image (f := G) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hG k
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hs n (hts hn)))
  refine add_le_add (key _ (Finset.filter_subset _ _) ?_) (key _ (Finset.filter_subset _ _) ?_)
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    omega
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    omega

lemma hp_sum_fin_reflect (L : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin L, f (L - 1 - (i : ℕ)) = ∑ j ∈ Finset.range L, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (L - 1 - i)) L, Finset.sum_range_reflect]

lemma hp_sum_range_ite_le (L D : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ j ∈ Finset.range L, (if j < D then c else 0) ≤ D * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have hsub : (Finset.range L).filter (fun j => j < D) ⊆ Finset.range D := by
    intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range D).le

lemma hp_sum_depth_lt_le (L D : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i : Fin L, (if L - 1 - (i : ℕ) < D then c else 0) ≤ D * c := by
  rw [hp_sum_fin_reflect L (fun j => if j < D then c else 0)]
  exact hp_sum_range_ite_le L D hc

lemma hp_sum_depth_le_le (L D : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i : Fin L, (if L - 1 - (i : ℕ) ≤ D then c else 0) ≤ (D + 1) * c := by
  have h := hp_sum_depth_lt_le L (D + 1) hc
  push_cast at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  simp only [Nat.lt_succ_iff]

/-! ### The pair profile summed along a row -/

/-- The pointwise majorant of `φ(n) min(1, |n| x)`: `0` at `n = 0`, `2x/(πθ₀|n|)` otherwise. -/
def hpG (θ₀ x : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else 2 * x / (π * θ₀ * k)

lemma hpG_nonneg {θ₀ x : ℝ} (hθ : 0 < θ₀) (hx : 0 ≤ x) (k : ℕ) : 0 ≤ hpG θ₀ x k := by
  unfold hpG; split_ifs <;> positivity

lemma hp_min_le_add {a b x : ℝ} (hx : 0 ≤ x) (hab : a ≤ b + 1) :
    min 1 (a * x) ≤ min 1 (b * x) + x := by
  rw [← min_add_add_right]
  have : a * x ≤ (b + 1) * x := mul_le_mul_of_nonneg_right hab hx
  exact min_le_min (by linarith) (by linarith)

lemma hp_fejer_min_le {θ₀ x : ℝ} (hθ : 0 < θ₀) (hx : 0 ≤ x) (n : ℤ) :
    fejerGrid θ₀ n * min 1 (|(n : ℝ)| * x) ≤ hpG θ₀ x n.natAbs := by
  by_cases hn : n = 0
  · subst hn; simp [hpG]
  · have hn' : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have habs : 0 < |(n : ℝ)| := abs_pos.mpr hnr
    have hcast : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hpi := Real.pi_pos
    calc fejerGrid θ₀ n * min 1 (|(n : ℝ)| * x)
        ≤ (2 / (π * θ₀ * (n : ℝ) ^ 2)) * (|(n : ℝ)| * x) :=
          mul_le_mul (fejerGrid_le_inv_sq hθ hn) (min_le_right _ _) (by positivity)
            (by positivity)
      _ = 2 * x / (π * θ₀ * |(n : ℝ)|) := by
          rw [← sq_abs]; field_simp
      _ = hpG θ₀ x n.natAbs := by simp only [hpG, hn', ↓reduceIte, hcast]

lemma hp_sum_hpG_le {θ₀ x : ℝ} (hθ : 0 < θ₀) (hx : 0 ≤ x) (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), hpG θ₀ x k ≤ 2 * x / (π * θ₀) * (1 + Real.log L) := by
  rw [Finset.sum_range_succ']
  have h0 : hpG θ₀ x 0 = 0 := by simp [hpG]
  have hpi := Real.pi_pos
  have e : ∑ j ∈ Finset.range L, hpG θ₀ x (j + 1) =
      2 * x / (π * θ₀) * ∑ j ∈ Finset.range L, 1 / ((j : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hpG, Nat.succ_ne_zero, ↓reduceIte]
    push_cast
    field_simp
  rw [h0, add_zero, e]
  exact mul_le_mul_of_nonneg_left (hp_harm L) (by positivity)

lemma hp_sum_shift {L : ℕ} (i : Fin L) (s : ℤ) (F : ℤ → ℝ) :
    ∑ j : Fin L, F ((i : ℤ) - j + s) =
      ∑ n ∈ Finset.univ.image (fun j : Fin L => (i : ℤ) - j + s), F n := by
  rw [Finset.sum_image]
  intro a _ b _ h
  apply Fin.ext
  have h' : ((a : ℕ) : ℤ) = (b : ℕ) := by simp only at h; omega
  exact_mod_cast h'

lemma hp_sum_hpG_shift_le {L : ℕ} (i : Fin L) {s : ℤ} (hs : |s| ≤ 1) {θ₀ x : ℝ} (hθ : 0 < θ₀)
    (hx : 0 ≤ x) :
    ∑ j : Fin L, hpG θ₀ x ((i : ℤ) - j + s).natAbs
      ≤ 2 * (2 * x / (π * θ₀) * (1 + Real.log L)) := by
  rw [hp_sum_shift i s (fun n => hpG θ₀ x n.natAbs)]
  refine (hp_sum_natAbs_le _ (hpG_nonneg hθ hx) _ L ?_).trans
    (mul_le_mul_of_nonneg_left (hp_sum_hpG_le hθ hx L) (by norm_num))
  intro n hn
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
  have hi := i.isLt
  have hj := j.isLt
  rw [abs_le] at hs
  omega

lemma hp_sum_fejer_shift_le {L : ℕ} (i : Fin L) (s : ℤ) {θ₀ : ℝ} (hθ0 : 0 < θ₀)
    (hθ1 : θ₀ ≤ 2 * π) :
    ∑ j : Fin L, fejerGrid θ₀ ((i : ℤ) - j + s) ≤ 1 := by
  rw [hp_sum_shift i s (fejerGrid θ₀)]
  exact sum_fejerGrid_le_one hθ0 hθ1 _

/-- **One row of the pair sum**: `Σ_j Φ(i-j) min(1, |i-j| x) ≤ (8x/(πθ₀))(1 + log L) + x/2`,
`Φ(n) = φ(n) + (φ(n-1) + 2φ(n) + φ(n+1))/4`. -/
lemma hp_row_pair_le {L : ℕ} (i : Fin L) {θ₀ x : ℝ} (hθ0 : 0 < θ₀) (hθ1 : θ₀ ≤ 2 * π)
    (hx : 0 ≤ x) :
    ∑ j : Fin L, (fejerGrid θ₀ ((i : ℤ) - j)
        + (fejerGrid θ₀ ((i : ℤ) - j - 1) + 2 * fejerGrid θ₀ ((i : ℤ) - j)
            + fejerGrid θ₀ ((i : ℤ) - j + 1)) / 4)
        * min 1 (|(((i : ℤ) - j : ℤ) : ℝ)| * x)
      ≤ 8 * x / (π * θ₀) * (1 + Real.log L) + x / 2 := by
  set W := 2 * x / (π * θ₀) * (1 + Real.log L) with hW
  have hφ := fun n : ℤ => fejerGrid_nonneg hθ0.le n
  have hpt : ∀ j : Fin L, (fejerGrid θ₀ ((i : ℤ) - j)
        + (fejerGrid θ₀ ((i : ℤ) - j - 1) + 2 * fejerGrid θ₀ ((i : ℤ) - j)
            + fejerGrid θ₀ ((i : ℤ) - j + 1)) / 4)
        * min 1 (|(((i : ℤ) - j : ℤ) : ℝ)| * x)
      ≤ 3 / 2 * hpG θ₀ x ((i : ℤ) - j + 0).natAbs
        + 1 / 4 * hpG θ₀ x ((i : ℤ) - j + (-1)).natAbs
        + 1 / 4 * hpG θ₀ x ((i : ℤ) - j + 1).natAbs
        + x / 4 * (fejerGrid θ₀ ((i : ℤ) - j + (-1)) + fejerGrid θ₀ ((i : ℤ) - j + 1)) := by
    intro j
    set n : ℤ := (i : ℤ) - j with hn
    have e0 : n + 0 = n := add_zero n
    have em : n - 1 = n + (-1) := sub_eq_add_neg n 1
    rw [e0, ← em]
    have h0 := hp_fejer_min_le hθ0 hx n
    have hm := hp_fejer_min_le hθ0 hx (n - 1)
    have hp := hp_fejer_min_le hθ0 hx (n + 1)
    have sm : min 1 (|(n : ℝ)| * x) ≤ min 1 (|((n - 1 : ℤ) : ℝ)| * x) + x := by
      refine hp_min_le_add hx ?_
      push_cast
      have := abs_sub_abs_le_abs_sub (n : ℝ) ((n : ℝ) - 1)
      rw [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, abs_one] at this
      linarith
    have sp : min 1 (|(n : ℝ)| * x) ≤ min 1 (|((n + 1 : ℤ) : ℝ)| * x) + x := by
      refine hp_min_le_add hx ?_
      push_cast
      have := abs_sub_abs_le_abs_sub (n : ℝ) ((n : ℝ) + 1)
      rw [show (n : ℝ) - ((n : ℝ) + 1) = -1 by ring, abs_neg, abs_one] at this
      linarith
    have m1 := mul_le_mul_of_nonneg_left sm (hφ (n - 1))
    have m2 := mul_le_mul_of_nonneg_left sp (hφ (n + 1))
    calc (fejerGrid θ₀ n + (fejerGrid θ₀ (n - 1) + 2 * fejerGrid θ₀ n
            + fejerGrid θ₀ (n + 1)) / 4) * min 1 (|(n : ℝ)| * x)
        = 3 / 2 * (fejerGrid θ₀ n * min 1 (|(n : ℝ)| * x))
          + 1 / 4 * (fejerGrid θ₀ (n - 1) * min 1 (|(n : ℝ)| * x))
          + 1 / 4 * (fejerGrid θ₀ (n + 1) * min 1 (|(n : ℝ)| * x)) := by ring
      _ ≤ 3 / 2 * hpG θ₀ x n.natAbs
          + 1 / 4 * (fejerGrid θ₀ (n - 1) * min 1 (|((n - 1 : ℤ) : ℝ)| * x)
              + fejerGrid θ₀ (n - 1) * x)
          + 1 / 4 * (fejerGrid θ₀ (n + 1) * min 1 (|((n + 1 : ℤ) : ℝ)| * x)
              + fejerGrid θ₀ (n + 1) * x) := by
          rw [mul_add] at m1 m2
          linarith
      _ ≤ _ := by linarith
  refine (Finset.sum_le_sum fun j _ => hpt j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  have a0 := hp_sum_hpG_shift_le i (s := 0) (by norm_num) hθ0 hx
  have a1 := hp_sum_hpG_shift_le i (s := -1) (by norm_num) hθ0 hx
  have a2 := hp_sum_hpG_shift_le i (s := 1) (by norm_num) hθ0 hx
  have b1 := hp_sum_fejer_shift_le i (-1) hθ0 hθ1
  have b2 := hp_sum_fejer_shift_le i 1 hθ0 hθ1
  rw [← hW] at a0 a1 a2
  have hW' : 8 * x / (π * θ₀) * (1 + Real.log L) = 4 * W := by rw [hW]; ring
  rw [hW']
  nlinarith

/-! ### The pair sum -/

/-- **The pair sum** `Σ_{i,j} κ_{ij} D_{ij}` (`B = 300 t L^{-2/3}`, `x = L^{-1/3}/√t`):
`≤ (D+1)(T B ((8x/(πθ₀))(1 + log L) + x/2) + (D+1) · 5 entErr · B)`. -/
lemma hp_pair_sum_le {k L D : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {m : ℕ}
    (hm : L ≤ m) (hθ1 : bandTheta k L ≤ 2 * π) :
    ∑ i, ∑ j, kapEnv k L D i j * loopD L t m i j ≤
      (D + 1) * ((L : ℝ) ^ ((1 : ℝ) / 3) * (300 * t * (L : ℝ) ^ (-(2 / 3 : ℝ))) *
          (8 * ((L : ℝ) ^ (-(1 / 3 : ℝ)) / Real.sqrt t) / (π * bandTheta k L)
              * (1 + Real.log L) + ((L : ℝ) ^ (-(1 / 3 : ℝ)) / Real.sqrt t) / 2)
        + (D + 1) * (5 * entErr k L D * (300 * t * (L : ℝ) ^ (-(2 / 3 : ℝ))))) := by
  set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hT
  set B := 300 * t * (L : ℝ) ^ (-(2 / 3 : ℝ)) with hB
  set x := (L : ℝ) ^ (-(1 / 3 : ℝ)) / Real.sqrt t with hx
  set θ₀ := bandTheta k L with hθ
  set e := entErr k L D with he
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hT0 : 0 ≤ T := Real.rpow_nonneg hL0.le _
  have hB0 : 0 ≤ B := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hθ0 : 0 < θ₀ := bandTheta_pos k (by omega)
  have he0 : 0 ≤ e := entErr_nonneg k L D
  have hpi := Real.pi_pos
  set S := 8 * x / (π * θ₀) * (1 + Real.log L) + x / 2 with hS
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hS0 : 0 ≤ S := by positivity
  have hφ := fun n : ℤ => fejerGrid_nonneg hθ0.le n
  have hrow : ∀ i : Fin L, ∑ j, kapEnv k L D i j * loopD L t m i j ≤
      if L - 1 - (i : ℕ) ≤ D then T * B * S + (D + 1) * (5 * e * B) else 0 := by
    intro i
    by_cases hi : L - 1 - (i : ℕ) ≤ D
    · rw [ite_eq_left hi]
      have hpt : ∀ j : Fin L, kapEnv k L D i j * loopD L t m i j ≤
          T * B * ((fejerGrid θ₀ ((i : ℤ) - j)
            + (fejerGrid θ₀ ((i : ℤ) - j - 1) + 2 * fejerGrid θ₀ ((i : ℤ) - j)
                + fejerGrid θ₀ ((i : ℤ) - j + 1)) / 4)
            * min 1 (|(((i : ℤ) - j : ℤ) : ℝ)| * x))
          + (if L - 1 - (j : ℕ) ≤ D then 5 * e * B else 0) := by
        intro j
        have hD := loopD_le_explicit hL ht0 ht1 hm i j
        have hmin : |(i : ℝ) - j| * (L : ℝ) ^ (-(1 / 3 : ℝ)) / Real.sqrt t =
            |(((i : ℤ) - j : ℤ) : ℝ)| * x := by
          rw [hx]; push_cast; ring
        rw [hmin, ← hB] at hD
        set M := min 1 (|(((i : ℤ) - j : ℤ) : ℝ)| * x) with hM
        have hM0 : 0 ≤ M := le_min zero_le_one (by positivity)
        have hM1 : M ≤ 1 := min_le_left _ _
        set Φ := fejerGrid θ₀ ((i : ℤ) - j)
            + (fejerGrid θ₀ ((i : ℤ) - j - 1) + 2 * fejerGrid θ₀ ((i : ℤ) - j)
                + fejerGrid θ₀ ((i : ℤ) - j + 1)) / 4 with hΦ
        have hΦ0 : 0 ≤ Φ := by
          have := hφ ((i : ℤ) - j); have := hφ ((i : ℤ) - j - 1)
          have := hφ ((i : ℤ) - j + 1); rw [hΦ]; positivity
        by_cases hj : L - 1 - (j : ℕ) ≤ D
        · rw [ite_eq_left hj]
          have hk : kapEnv k L D i j = T * Φ + 5 * e := by
            unfold kapEnv; rw [ite_eq_left ⟨hi, hj⟩]
          rw [hk]
          have hk0 : 0 ≤ T * Φ + 5 * e := by positivity
          calc (T * Φ + 5 * e) * loopD L t m i j ≤ (T * Φ + 5 * e) * (B * M) :=
                mul_le_mul_of_nonneg_left hD hk0
            _ = T * B * (Φ * M) + 5 * e * B * M := by ring
            _ ≤ T * B * (Φ * M) + 5 * e * B * 1 := by gcongr
            _ = _ := by ring
        · rw [ite_eq_right hj]
          have hk : kapEnv k L D i j = 0 := by
            unfold kapEnv; rw [ite_eq_right (fun h => hj h.2)]
          rw [hk, zero_mul, add_zero]
          positivity
      refine (Finset.sum_le_sum fun j _ => hpt j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := hp_row_pair_le i hθ0 hθ1 hx0
      have h2 : ∑ j : Fin L, (if L - 1 - (j : ℕ) ≤ D then 5 * e * B else 0)
          ≤ (D + 1) * (5 * e * B) := hp_sum_depth_le_le L D (by positivity)
      have hTB : 0 ≤ T * B := mul_nonneg hT0 hB0
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hTB) h2
    · rw [ite_eq_right hi]
      refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
      have hk : kapEnv k L D i j = 0 := by
        unfold kapEnv; rw [ite_eq_right (fun h => hi h.1)]
      rw [hk, zero_mul]
  refine (Finset.sum_le_sum fun i _ => hrow i).trans ?_
  exact hp_sum_depth_le_le L D (by positivity)

/-! ### The row sum -/

lemma hp_fejerTail_le {θ₀ : ℝ} (hθ : 0 < θ₀) (dd : ℕ) :
    fejerTail θ₀ (max dd 1) ≤ 8 / (π * θ₀) * (2 * (1 / ((dd : ℝ) + 1))) := by
  have hpi := Real.pi_pos
  have hM : (dd : ℝ) + 1 ≤ 2 * ((max dd 1 : ℕ) : ℝ) := by
    have : dd + 1 ≤ 2 * max dd 1 := by omega
    exact_mod_cast this
  have hM1 : (1 : ℝ) ≤ ((max dd 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right dd 1
  unfold fejerTail
  rw [show 8 / (π * θ₀) * (2 * (1 / ((dd : ℝ) + 1))) = 16 / (π * θ₀ * ((dd : ℝ) + 1)) by
    field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h0 : 0 ≤ π * θ₀ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hM h0]

/-- **The row sum** `Σ_i ρ_i G_i` (`G₀ = 42 t L^{-2/3}`, `D = 2N`): shallow rows give
`D (2δT + 5D e) G₀` and the Fejér tails `2T (8/(πθ₀)) · 2(1 + log L) G₀`; deep rows (depth
`≥ N`) give `L (2(1+δ)T + 5De) t² · 11 (e^{-t N L^{-1/3}/32} + L² e^{-N²/(32 t L^{2/3})})`. -/
lemma hp_row_sum_le {k L D N : ℕ} (hL : 1 ≤ L) (hDN : D = 2 * N) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) {m : ℕ} (hm : L ≤ m) :
    ∑ i, rhoEnv k L D i * loopG L t m i ≤
      D * ((2 * domErr k L D * (L : ℝ) ^ ((1 : ℝ) / 3) + 5 * D * entErr k L D)
          * (42 * t * (L : ℝ) ^ (-(2 / 3 : ℝ))))
      + 2 * (L : ℝ) ^ ((1 : ℝ) / 3) * (8 / (π * bandTheta k L))
          * (42 * t * (L : ℝ) ^ (-(2 / 3 : ℝ))) * (2 * (1 + Real.log L))
      + L * ((2 * (1 + domErr k L D) * (L : ℝ) ^ ((1 : ℝ) / 3) + 5 * D * entErr k L D)
          * (t ^ 2 * (11 * (Real.exp (-(1 / 32 : ℝ) * t * N * (L : ℝ) ^ (-(1 / 3 : ℝ))) +
            (L : ℝ) ^ 2 * Real.exp (-(1 / 32 : ℝ) * (N : ℝ) ^ 2 /
              (t * (L : ℝ) ^ ((2 : ℝ) / 3))))))) := by
  set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hT
  set G₀ := 42 * t * (L : ℝ) ^ (-(2 / 3 : ℝ)) with hG₀
  set Gd := t ^ 2 * (11 * (Real.exp (-(1 / 32 : ℝ) * t * N * (L : ℝ) ^ (-(1 / 3 : ℝ))) +
            (L : ℝ) ^ 2 * Real.exp (-(1 / 32 : ℝ) * (N : ℝ) ^ 2 /
              (t * (L : ℝ) ^ ((2 : ℝ) / 3))))) with hGd
  set θ₀ := bandTheta k L with hθ
  set δ := domErr k L D with hδ
  set e := entErr k L D with he
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hT0 : 0 ≤ T := Real.rpow_nonneg hL0.le _
  have hG₀0 : 0 ≤ G₀ := by positivity
  have hGd0 : 0 ≤ Gd := by positivity
  have hθ0 : 0 < θ₀ := bandTheta_pos k (by omega)
  have he0 : 0 ≤ e := entErr_nonneg k L D
  have hδ0 : 0 ≤ δ := by rw [hδ]; unfold domErr; positivity
  have hpi := Real.pi_pos
  have hm1 : 1 ≤ m := le_trans hL hm
  set c₁ := (2 * δ * T + 5 * D * e) * G₀ with hc₁
  set c₃ := (2 * (1 + δ) * T + 5 * D * e) * Gd with hc₃
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₃0 : 0 ≤ c₃ := by positivity
  set f : ℕ → ℝ := fun dd => 2 * T * (8 / (π * θ₀)) * G₀ * (2 * (1 / ((dd : ℝ) + 1))) with hf
  have hpt : ∀ i : Fin L, rhoEnv k L D i * loopG L t m i ≤
      (if L - 1 - (i : ℕ) < D then c₁ else 0) + f (L - 1 - (i : ℕ)) + c₃ := by
    intro i
    set dd := L - 1 - (i : ℕ) with hdd
    have hG0 := loopG_nonneg L ht0.le m i
    have hf0 : 0 ≤ f dd := by rw [hf]; positivity
    by_cases hsh : 2 * dd < D
    · have hlt : dd < D := by omega
      rw [ite_eq_left hlt]
      have hr : rhoEnv k L D i = 2 * δ * T + 2 * T * fejerTail θ₀ (max dd 1) + 5 * D * e := by
        unfold rhoEnv; rw [ite_eq_left hsh]
      have hG := loopG_le_explicit hL ht0 ht1 hm i
      rw [← hG₀] at hG
      have hft := hp_fejerTail_le hθ0 dd
      have hft0 : 0 ≤ fejerTail θ₀ (max dd 1) := by unfold fejerTail; positivity
      rw [hr]
      calc (2 * δ * T + 2 * T * fejerTail θ₀ (max dd 1) + 5 * D * e) * loopG L t m i
          ≤ (2 * δ * T + 2 * T * fejerTail θ₀ (max dd 1) + 5 * D * e) * G₀ :=
            mul_le_mul_of_nonneg_left hG (by positivity)
        _ = c₁ + 2 * T * G₀ * fejerTail θ₀ (max dd 1) := by rw [hc₁]; ring
        _ ≤ c₁ + 2 * T * G₀ * (8 / (π * θ₀) * (2 * (1 / ((dd : ℝ) + 1)))) := by gcongr
        _ = c₁ + f dd := by rw [hf]; ring
        _ ≤ c₁ + f dd + c₃ := le_add_of_nonneg_right hc₃0
    · have hr : rhoEnv k L D i = 2 * (1 + δ) * T + 5 * D * e := by
        unfold rhoEnv; rw [ite_eq_right hsh]
      have hNd : N ≤ L - 1 - (i : ℕ) := by omega
      have hG : loopG L t m i ≤ Gd :=
        deep_loopG_le_of ht0 hm1 i (fun s hs1 hs2 => deep_kernel_le ht0 ht1 hNd hs1 hs2)
      have hite : 0 ≤ (if dd < D then c₁ else 0) := by split_ifs <;> linarith
      rw [hr]
      calc (2 * (1 + δ) * T + 5 * D * e) * loopG L t m i ≤ c₃ :=
            mul_le_mul_of_nonneg_left hG (by positivity)
        _ ≤ _ := by linarith
  refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 := hp_sum_depth_lt_le L D hc₁0
  have h2 : ∑ i : Fin L, f (L - 1 - (i : ℕ)) ≤ 2 * T * (8 / (π * θ₀)) * G₀ * (2 * (1 + Real.log L)) := by
    rw [hp_sum_fin_reflect L f, hf]
    simp only
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have := hp_harm L
    have h0 : 0 ≤ 2 * T * (8 / (π * θ₀)) * G₀ := by positivity
    gcongr
  have h3 : ∑ _i : Fin L, c₃ = L * c₃ := by simp
  rw [h3]
  linarith

/-! ### Real arithmetic of the five pieces -/

lemma hp_arith_R1 {T P w xc Kc δ t D e : ℝ} (hT : 0 < T) (hP : 0 < P) (hD0 : 0 ≤ D)
    (hxD : D / T ≤ xc * w ^ 3) (hxc : 0 ≤ xc) (hw : 0 ≤ w) (hδdef : δ = D * e / T)
    (he0 : 0 ≤ e) (hδ : δ ≤ Kc * w ^ 9 / P) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    D * ((2 * δ * T + 5 * D * e) * (42 * t * (1 / T ^ 2))) ≤ 294 * xc * Kc * w ^ 12 / P := by
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hDe : D * e = δ * T := by rw [hδdef]; field_simp
  have e1 : D * ((2 * δ * T + 5 * D * e) * (42 * t * (1 / T ^ 2))) = 294 * t * ((D / T) * δ) := by
    rw [show 5 * D * e = 5 * (D * e) by ring, hDe]; field_simp; ring
  rw [e1]
  have h1 : (D / T) * δ ≤ (xc * w ^ 3) * (Kc * w ^ 9 / P) :=
    mul_le_mul hxD hδ hδ0 (by positivity)
  have h2 : (xc * w ^ 3) * (Kc * w ^ 9 / P) = xc * Kc * w ^ 12 / P := by field_simp
  have h3 : 0 ≤ (D / T) * δ := by positivity
  calc 294 * t * ((D / T) * δ) ≤ 294 * 1 * ((D / T) * δ) := by gcongr
    _ ≤ 294 * (xc * Kc * w ^ 12 / P) := by rw [← h2]; linarith
    _ = _ := by ring

lemma hp_arith_P2 {T P w xc Kc δ t D e : ℝ} (hT : 0 < T) (hP : 0 < P) (hD1 : 1 ≤ D)
    (hxD : D / T ≤ xc * w ^ 3) (hxc : 0 ≤ xc) (hw : 0 ≤ w) (hδdef : δ = D * e / T)
    (he0 : 0 ≤ e) (hδ : δ ≤ Kc * w ^ 9 / P) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (D + 1) * ((D + 1) * (5 * e * (300 * t * (1 / T ^ 2)))) ≤ 6000 * xc * Kc * w ^ 12 / P := by
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have e1 : (D + 1) * ((D + 1) * (5 * e * (300 * t * (1 / T ^ 2)))) =
      1500 * t * ((D + 1) ^ 2 * e / T ^ 2) := by field_simp; ring
  have h4 : (D + 1) ^ 2 * e / T ^ 2 ≤ 4 * ((D / T) * δ) := by
    rw [hδdef]
    have : (D + 1) ^ 2 ≤ 4 * D ^ 2 := by nlinarith
    rw [show 4 * (D / T * (D * e / T)) = 4 * D ^ 2 * e / T ^ 2 by field_simp]
    gcongr
  have h1 : (D / T) * δ ≤ (xc * w ^ 3) * (Kc * w ^ 9 / P) :=
    mul_le_mul hxD hδ hδ0 (by positivity)
  have h2 : (xc * w ^ 3) * (Kc * w ^ 9 / P) = xc * Kc * w ^ 12 / P := by field_simp
  have h3 : 0 ≤ (D + 1) ^ 2 * e / T ^ 2 := by positivity
  rw [e1]
  calc 1500 * t * ((D + 1) ^ 2 * e / T ^ 2) ≤ 1500 * 1 * ((D + 1) ^ 2 * e / T ^ 2) := by gcongr
    _ ≤ 1500 * (4 * (xc * Kc * w ^ 12 / P)) := by rw [← h2]; linarith
    _ = _ := by ring

lemma hp_arith_R2 {T P w t lg : ℝ} (hT : 0 < T) (hP : 0 < P) (hw1 : 1 ≤ w) (hlg0 : 0 ≤ lg)
    (hlg : lg ≤ w) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * T * (8 / (π * (P / T))) * (42 * t * (1 / T ^ 2)) * (2 * (1 + lg)) ≤ 896 * w ^ 12 / P := by
  have hpi := Real.pi_pos
  have hpi3 : 3 ≤ π := Real.pi_gt_three.le
  have e1 : 2 * T * (8 / (π * (P / T))) * (42 * t * (1 / T ^ 2)) * (2 * (1 + lg)) =
      1344 * (t * (1 + lg)) / (π * P) := by field_simp; ring
  rw [e1]
  have ha : t * (1 + lg) ≤ 2 * w := by nlinarith
  have hw12 : w ≤ w ^ 12 := le_self_pow₀ hw1 (by norm_num)
  calc 1344 * (t * (1 + lg)) / (π * P) ≤ 1344 * (2 * w) / (3 * P) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity)
          (mul_le_mul_of_nonneg_right hpi3 hP.le)
    _ = 896 * w / P := by field_simp; ring
    _ ≤ 896 * w ^ 12 / P := by gcongr

lemma hp_arith_R3 {T P w Kc δ t D e Lr E₁ E₂ : ℝ} (hT1 : 1 ≤ T) (hP1 : 1 ≤ P) (hPL : P ≤ Lr)
    (hLr : Lr = T ^ 3) (hw1 : 1 ≤ w) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Kc * w ^ 9 / P) (hKc : 0 ≤ Kc)
    (hDe : D * e = δ * T) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (h1 : Lr ^ 5 * E₁ ≤ 1 / 2) (h2 : Lr ^ 5 * E₂ ≤ 1 / 2) :
    Lr * ((2 * (1 + δ) * T + 5 * D * e) * (t ^ 2 * (11 * (E₁ + Lr ^ 2 * E₂))))
      ≤ 11 * (2 + 7 * Kc) * w ^ 12 / P := by
  have hP0 : 0 < P := by linarith
  have hT0 : 0 < T := by linarith
  have hLr1 : 1 ≤ Lr := by rw [hLr]; exact one_le_pow₀ hT1
  have hTL : T ≤ Lr := by rw [hLr]; nlinarith [one_le_pow₀ (n := 2) hT1]
  set Q := Lr * T * (E₁ + Lr ^ 2 * E₂) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hPQ : P * Q ≤ 1 := by
    have a1 : P * (Lr * T * E₁) ≤ Lr ^ 5 * E₁ := by
      have : P * (Lr * T) ≤ Lr ^ 5 := by
        calc P * (Lr * T) ≤ Lr * (Lr * Lr) := by gcongr
          _ = Lr ^ 3 := by ring
          _ ≤ Lr ^ 5 := pow_le_pow_right₀ hLr1 (by norm_num)
      nlinarith
    have a2 : P * (Lr * T * (Lr ^ 2 * E₂)) ≤ Lr ^ 5 * E₂ := by
      have : P * (Lr * T * Lr ^ 2) ≤ Lr ^ 5 := by
        calc P * (Lr * T * Lr ^ 2) ≤ Lr * (Lr * Lr * Lr ^ 2) := by gcongr
          _ = Lr ^ 5 := by ring
      nlinarith
    have : P * Q = P * (Lr * T * E₁) + P * (Lr * T * (Lr ^ 2 * E₂)) := by rw [hQ]; ring
    linarith
  have hQP : Q ≤ 1 / P := by rw [le_div_iff₀ hP0]; linarith
  have e1 : Lr * ((2 * (1 + δ) * T + 5 * D * e) * (t ^ 2 * (11 * (E₁ + Lr ^ 2 * E₂))))
      = 11 * t ^ 2 * (2 + 7 * δ) * Q := by
    rw [show 5 * D * e = 5 * (D * e) by ring, hDe, hQ]; ring
  rw [e1]
  have hw9 : 1 ≤ w ^ 9 := one_le_pow₀ hw1
  have hδ' : δ ≤ Kc * w ^ 9 := le_trans hδ (div_le_self (by positivity) hP1)
  have hb : 2 + 7 * δ ≤ (2 + 7 * Kc) * w ^ 9 := by nlinarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hw12 : w ^ 9 ≤ w ^ 12 := pow_le_pow_right₀ hw1 (by norm_num)
  calc 11 * t ^ 2 * (2 + 7 * δ) * Q ≤ 11 * 1 * ((2 + 7 * Kc) * w ^ 9) * (1 / P) := by
        gcongr
    _ ≤ 11 * 1 * ((2 + 7 * Kc) * w ^ 12) * (1 / P) := by gcongr
    _ = _ := by ring

lemma hp_arith_P1 {T P w xc t D lg : ℝ} (hT1 : 1 ≤ T) (hP : 0 < P) (hPT : P ≤ T) (hw1 : 1 ≤ w)
    (hlg0 : 0 ≤ lg) (hlg : lg ≤ w) (hD0 : 0 ≤ D) (hxD : D / T ≤ xc * w ^ 3) (hxc : 0 ≤ xc)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (D + 1) * (T * (300 * t * (1 / T ^ 2)) *
        (8 * ((1 / T) / Real.sqrt t) / (π * (P / T)) * (1 + lg) + ((1 / T) / Real.sqrt t) / 2))
      ≤ 1750 * (xc + 1) * w ^ 12 / P := by
  have hpi := Real.pi_pos
  have hpi3 : 3 ≤ π := Real.pi_gt_three.le
  have hT0 : 0 < T := by linarith
  set s := Real.sqrt t with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht0
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hts : t = s ^ 2 := (Real.sq_sqrt ht0.le).symm
  rw [hts]
  have e1 : (D + 1) * (T * (300 * s ^ 2 * (1 / T ^ 2)) *
        (8 * ((1 / T) / s) / (π * (P / T)) * (1 + lg) + ((1 / T) / s) / 2))
      = ((D + 1) / T) * (2400 * (s * (1 + lg)) / (π * P) + 150 * s / T) := by
    field_simp; ring
  rw [e1]
  have ha : s * (1 + lg) ≤ 2 * w := by nlinarith
  have hb : 2400 * (s * (1 + lg)) / (π * P) ≤ 1600 * w / P := by
    calc 2400 * (s * (1 + lg)) / (π * P) ≤ 2400 * (2 * w) / (3 * P) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity)
            (mul_le_mul_of_nonneg_right hpi3 hP.le)
      _ = 1600 * w / P := by field_simp; ring
  have hc : 150 * s / T ≤ 150 * w / P :=
    div_le_div₀ (by positivity) (by nlinarith) hP hPT
  have hd : (D + 1) / T ≤ (xc + 1) * w ^ 3 := by
    have h1T : 1 / T ≤ 1 := by rw [div_le_one hT0]; exact hT1
    have hw3 : 1 ≤ w ^ 3 := one_le_pow₀ hw1
    rw [add_div]
    nlinarith
  have hw12 : w ^ 4 ≤ w ^ 12 := pow_le_pow_right₀ hw1 (by norm_num)
  calc (D + 1) / T * (2400 * (s * (1 + lg)) / (π * P) + 150 * s / T)
      ≤ ((xc + 1) * w ^ 3) * (1600 * w / P + 150 * w / P) :=
        mul_le_mul hd (by linarith) (by positivity) (by positivity)
    _ = 1750 * (xc + 1) * w ^ 4 / P := by field_simp; ring
    _ ≤ 1750 * (xc + 1) * w ^ 12 / P := by gcongr

/-! ### Side facts: temperature, depth, exponentials, domination error -/

lemma hp_paperTau_facts {b : ℝ} (hb : 0 < b) {L : ℕ} (hu2 : 2 ≤ Real.logb 2 L)
    (hub : 2 * b ^ 2 ≤ Real.logb 2 L) :
    0 < EdgeBounds.paperTau b L ∧ EdgeBounds.paperTau b L ≤ 1 ∧
      b / (1 + Real.logb 2 L) ≤ EdgeBounds.paperTau b L := by
  set u := Real.logb 2 (L : ℝ) with hu
  have hu0 : 0 < u := by linarith
  set y := 2 / u with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one hu0]; linarith
  unfold EdgeBounds.paperTau
  rw [← hu, ← hy]
  refine ⟨by positivity, ?_, ?_⟩
  · have h1 : y ^ (2 / 3 : ℝ) ≤ y ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have h2 : y ≤ (1 / b) ^ 2 := by
      rw [hy, div_pow, one_pow, div_le_div_iff₀ hu0 (by positivity)]
      nlinarith
    have h3 : Real.sqrt y ≤ 1 / b := by
      have := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by positivity)] at this
    calc b * y ^ (2 / 3 : ℝ) ≤ b * (1 / b) := by gcongr; exact h1.trans h3
      _ = 1 := by field_simp
  · have h1 : y ^ (1 : ℝ) ≤ y ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by norm_num)
    rw [Real.rpow_one] at h1
    have h2 : b / (1 + u) ≤ b * y := by
      rw [hy, div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    exact h2.trans (by gcongr)

lemma hp_exp_small {Lr Y : ℝ} (hLr : 0 < Lr) (hY : Y ≤ -(5 * Real.log Lr + 1)) :
    Lr ^ 5 * Real.exp Y ≤ 1 / 2 := by
  have e1 : Lr ^ 5 = Real.exp (5 * Real.log Lr) := by
    rw [show (5 : ℝ) * Real.log Lr = ((5 : ℕ) : ℝ) * Real.log Lr by norm_num, Real.exp_nat_mul,
      Real.exp_log hLr]
  rw [e1, ← Real.exp_add]
  have h1 : Real.exp (5 * Real.log Lr + Y) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    norm_num at this ⊢
    linarith
  linarith

lemma hp_deep_exps {Lr T t N κ b w : ℝ} (hT : 0 < T) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htb : b / w ≤ t) (hb : 0 < b) (hw1 : 1 ≤ w) (hwb : 10 / b ≤ w) (hκ : 16 ≤ κ)
    (hN : κ * w ^ 3 * T ≤ N) (hLr : 0 < Lr) (hlog : Real.log Lr ≤ w - 1) :
    Lr ^ 5 * Real.exp (-(1 / 32 : ℝ) * t * N * (1 / T)) ≤ 1 / 2 ∧
      Lr ^ 5 * Real.exp (-(1 / 32 : ℝ) * N ^ 2 / (t * T ^ 2)) ≤ 1 / 2 := by
  have hw0 : 0 < w := by linarith
  have hκ0 : 0 < κ := by linarith
  have hy0 : 0 ≤ κ * w ^ 3 * T := by positivity
  have hN0 : 0 ≤ N := le_trans hy0 hN
  have hbw : 10 ≤ b * w := by rw [div_le_iff₀ hb] at hwb; linarith
  refine ⟨hp_exp_small hLr ?_, hp_exp_small hLr ?_⟩
  · have h1 : (b / w) * (κ * w ^ 3 * T) ≤ t * N := mul_le_mul htb hN hy0 ht0.le
    have h2 : (b / w) * (κ * w ^ 3 * T) = b * κ * w ^ 2 * T := by field_simp
    have h3 : t * N * (1 / T) ≥ b * κ * w ^ 2 := by
      rw [ge_iff_le, mul_one_div, le_div_iff₀ hT]
      linarith
    have h4 : b * κ * w ^ 2 ≥ 160 * w := by
      have : b * κ * w ^ 2 = κ * (b * w) * w := by ring
      rw [this]
      have : 16 * 10 ≤ κ * (b * w) := mul_le_mul hκ hbw (by norm_num) hκ0.le
      nlinarith
    have e : -(1 / 32 : ℝ) * t * N * (1 / T) = -(1 / 32) * (t * N * (1 / T)) := by ring
    rw [e]
    nlinarith
  · have h1 : N ^ 2 / T ^ 2 ≤ N ^ 2 / (t * T ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [sq_nonneg T]
    have h2 : (κ * w ^ 3) ^ 2 ≤ N ^ 2 / T ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ hy0 hN 2
      nlinarith
    have hw6 : w ≤ w ^ 6 := le_self_pow₀ hw1 (by norm_num)
    have h3 : 256 * w ≤ (κ * w ^ 3) ^ 2 := by
      have : (κ * w ^ 3) ^ 2 = κ ^ 2 * w ^ 6 := by ring
      rw [this]
      have : (256 : ℝ) ≤ κ ^ 2 := by nlinarith
      nlinarith
    have e : -(1 / 32 : ℝ) * N ^ 2 / (t * T ^ 2) = -(1 / 32) * (N ^ 2 / (t * T ^ 2)) := by ring
    rw [e]
    nlinarith

lemma hp_depthConst_ge {n : ℕ} (β : Fin n → ℝ) :
    16 ≤ WhiteNoiseLimit.CornerModel.depthConst β := by
  unfold WhiteNoiseLimit.CornerModel.depthConst
  have h0 : 0 ≤ ∑ a, |β a| := Finset.sum_nonneg fun a _ => abs_nonneg (β a)
  have h1 : 0 ≤ Real.log (1 + ∑ a, |β a|) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ ∑ a, |β a|⁻¹ := Finset.sum_nonneg fun a _ => inv_nonneg.mpr (abs_nonneg _)
  have h3 : 0 ≤ |Real.log (1200 * (n : ℝ) ^ 2)| := abs_nonneg _
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h5 : 4 ≤ |Real.log (1200 * (n : ℝ) ^ 2)| + n + 4 + Real.log (1 + ∑ a, |β a|) := by
    linarith
  nlinarith

/-- The constant `x_c = 2|κ_β| + 2` of the depth: `D L^{-1/3} ≤ x_c (1 + log₂ L)³`. -/
def hpXc {n : ℕ} (β : Fin n → ℝ) : ℝ := 2 * |WhiteNoiseLimit.CornerModel.depthConst β| + 2

/-- The constant of the domination error: `δ ≤ K_c (1 + log₂ L)⁹ 2^{-k}`. -/
def hpKc {n : ℕ} (β : Fin n → ℝ) : ℝ := (7 * jyK + 1) * (hpXc β + hpXc β ^ 2 + hpXc β ^ 3)

lemma hpXc_nonneg {n : ℕ} (β : Fin n → ℝ) : 0 ≤ hpXc β := by unfold hpXc; positivity

lemma hpKc_nonneg {n : ℕ} (β : Fin n → ℝ) : 0 ≤ hpKc β := by
  unfold hpKc; have := jyK_nonneg; have := hpXc_nonneg β; positivity

/-- **The domination error at the rank's band**: `δ ≤ K_c (1 + log₂ L)⁹ / 2^k`, given
`(2^k)⁴ ≤ L^{1/3}`. -/
lemma hp_domErr_le {n : ℕ} (β : Fin n → ℝ) {L : ℕ} (hL : 1 ≤ L)
    (hPT : ((2 : ℝ) ^ WhiteNoiseLimit.CornerModel.rankBand L) ^ 4 ≤ (L : ℝ) ^ ((1 : ℝ) / 3)) :
    domErr (WhiteNoiseLimit.CornerModel.rankBand L) L (WhiteNoiseLimit.CornerModel.cornerDepth β L)
      ≤ hpKc β * (1 + Real.logb 2 L) ^ 9 / (2 : ℝ) ^ WhiteNoiseLimit.CornerModel.rankBand L := by
  set k := WhiteNoiseLimit.CornerModel.rankBand L
  set D := WhiteNoiseLimit.CornerModel.cornerDepth β L
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have key := domErr_add_le k L D hL
  have hxw := cornerDepth_mul_le β hL
  rw [← show hpXc β = 2 * |WhiteNoiseLimit.CornerModel.depthConst β| + 2 from rfl] at hxw
  set xc := hpXc β with hxc
  have hxc0 : 0 ≤ xc := hpXc_nonneg β
  set x := (D : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3) with hx
  have hx0 : 0 ≤ x := by positivity
  set u := Real.logb 2 (L : ℝ) with hu
  have hu0 : 0 ≤ u := Real.logb_nonneg one_lt_two hL'
  set w := 1 + u with hw
  have hw1 : 1 ≤ w := by linarith
  have hw3 : 1 ≤ w ^ 3 := one_le_pow₀ hw1
  have hsum : x + x ^ 2 + x ^ 3 ≤ (xc + xc ^ 2 + xc ^ 3) * w ^ 9 := by
    have e9 : w ^ 9 = (w ^ 3) ^ 3 := by ring
    have h1 : x ≤ xc * w ^ 9 := le_trans hxw
      (mul_le_mul_of_nonneg_left (by rw [e9]; exact le_self_pow₀ hw3 (by norm_num)) hxc0)
    have h2 : x ^ 2 ≤ xc ^ 2 * w ^ 9 := by
      have : x ^ 2 ≤ (xc * w ^ 3) ^ 2 := pow_le_pow_left₀ hx0 hxw 2
      have h6 : w ^ 6 ≤ w ^ 9 := pow_le_pow_right₀ hw1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg xc)]
    have h3 : x ^ 3 ≤ xc ^ 3 * w ^ 9 := by
      have : x ^ 3 ≤ (xc * w ^ 3) ^ 3 := pow_le_pow_left₀ hx0 hxw 3
      nlinarith
    linarith
  set P := (2 : ℝ) ^ k with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hP0 : 0 < P := by linarith
  set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hL0 _
  have hh : (L : ℝ) ^ (-(1 : ℝ) / 3) = 1 / T := by
    rw [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by ring, rpow_neg_one_third_eq]
  have h4k : (2 : ℝ) ^ (-(4 * k : ℝ)) = 1 / P ^ 4 := by
    rw [Real.rpow_neg (by norm_num), show (4 * (k : ℝ)) = ((4 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul', one_div]
  have hbr : (2 : ℝ) ^ (-(4 * k : ℝ)) + ((2 : ℝ) ^ k) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 3) ≤ 2 / P := by
    rw [h4k, hh, ← hP]
    have hP4 : P ≤ P ^ 4 := le_self_pow₀ hP1 (by norm_num)
    have a1 : 1 / P ^ 4 ≤ 1 / P := one_div_le_one_div_of_le hP0 hP4
    have a2 : P ^ 2 * (1 / T) ≤ 1 / P := by
      rw [mul_one_div, div_le_div_iff₀ hT0 hP0]
      have : P ^ 3 ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
      nlinarith
    have : 2 / P = 1 / P + 1 / P := by ring
    linarith
  have hK0 : 0 ≤ 7 * jyK + 1 := by have := jyK_nonneg; linarith
  have hδδ : domErr k L D + (D : ℝ) * entErr k L D / (L : ℝ) ^ ((1 : ℝ) / 3) = 2 * domErr k L D := by
    unfold domErr; ring
  rw [hδδ] at key
  have hbr0 : 0 ≤ (2 : ℝ) ^ (-(4 * k : ℝ)) + ((2 : ℝ) ^ k) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 3) := by
    positivity
  have : 2 * domErr k L D ≤ (7 * jyK + 1) * ((xc + xc ^ 2 + xc ^ 3) * w ^ 9) * (2 / P) := by
    calc 2 * domErr k L D ≤ _ := key
      _ ≤ (7 * jyK + 1) * ((xc + xc ^ 2 + xc ^ 3) * w ^ 9) * (2 / P) := by
        gcongr
  have e : hpKc β * w ^ 9 / P = (7 * jyK + 1) * ((xc + xc ^ 2 + xc ^ 3) * w ^ 9) * (2 / P) / 2 := by
    unfold hpKc; rw [← hxc]; field_simp
  rw [e]
  linarith

/-! ### Assembly at a fixed temperature -/

/-- The final constant. -/
def hpK {n : ℕ} (β : Fin n → ℝ) : ℝ :=
  6294 * hpXc β * hpKc β + 896 + 11 * (2 + 7 * hpKc β) + 1750 * (hpXc β + 1)

/-- **The high-pass loop bound at one coupling `b > 0`**, given the band-size bound
`(2^k)^12 ≤ L` (`k = rankBand L`) for `L ≥ 4096`. -/
lemma hp_bound_b {n : ℕ} (β : Fin n → ℝ)
    (h12 : ∀ L : ℕ, 4096 ≤ L → ((2 : ℝ) ^ WhiteNoiseLimit.CornerModel.rankBand L) ^ 12 ≤ L)
    {b : ℝ} (hb : 0 < b) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ m : ℕ, L ≤ m →
      (1 / 2) * ∑ i, rhoEnv (WhiteNoiseLimit.CornerModel.rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i * loopG L (EdgeBounds.paperTau b L) m i
        + (1 / 4) * ∑ i, ∑ j, kapEnv (WhiteNoiseLimit.CornerModel.rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i j *
            loopD L (EdgeBounds.paperTau b L) m i j
      ≤ hpK β * (1 + Real.logb 2 L) ^ 12 / (2 : ℝ) ^ WhiteNoiseLimit.CornerModel.rankBand L := by
  obtain ⟨L₁, hL₁⟩ := band_conditions β
  set M : ℕ := ⌈2 * b ^ 2 + 10 / b⌉₊ + 12 with hM
  refine ⟨max L₁ (2 ^ M), fun L hL m hm => ?_⟩
  have hLM : 2 ^ M ≤ L := le_trans (le_max_right _ _) hL
  have h4096 : 4096 ≤ 2 ^ M := by
    calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL4096 : 4096 ≤ L := le_trans h4096 hLM
  have hL1 : 1 ≤ L := by omega
  obtain ⟨hk1, -, hθπ⟩ := hL₁ L (le_trans (le_max_left _ _) hL)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  -- the logarithmic scale
  have huM : (M : ℝ) ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hL0, Real.rpow_natCast]; exact_mod_cast hLM
  have hMc : 2 * b ^ 2 + 10 / b + 12 ≤ (M : ℝ) := by
    rw [hM]; push_cast; linarith [Nat.le_ceil (2 * b ^ 2 + 10 / b)]
  have hb2 : 0 ≤ 2 * b ^ 2 := by positivity
  have hb10 : 0 ≤ 10 / b := by positivity
  have hu2 : 2 ≤ Real.logb 2 (L : ℝ) := by linarith
  have hub : 2 * b ^ 2 ≤ Real.logb 2 (L : ℝ) := by linarith
  -- the temperature
  obtain ⟨ht0, ht1, htb⟩ := hp_paperTau_facts hb (L := L) hu2 hub
  set t := EdgeBounds.paperTau b L with ht
  set u := Real.logb 2 (L : ℝ) with hu_def
  set w := 1 + u with hw
  have hw1 : 1 ≤ w := by linarith
  have hwb : 10 / b ≤ w := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL'
  have hlog : Real.log L ≤ w - 1 := by
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h2' : 0 < Real.log 2 := Real.log_pos one_lt_two
    have e : Real.log L = u * Real.log 2 := by
      rw [hu_def, Real.logb, div_mul_cancel₀ _ h2'.ne']
    rw [e]; nlinarith
  -- the scale `T = L^{1/3}`
  set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hT
  have hT1 : 1 ≤ T := one_le_rpow_one_third hL1
  have hT0 : 0 < T := by linarith
  have hLT : (L : ℝ) = T ^ 3 := natCast_eq_cube L
  have hA : (L : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / T ^ 2 := rpow_neg_two_thirds_eq L
  have hB : (L : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / T := rpow_neg_one_third_eq L
  have hC : (L : ℝ) ^ ((2 : ℝ) / 3) = T ^ 2 := rpow_two_thirds_eq_sq L
  -- the band
  set k := WhiteNoiseLimit.CornerModel.rankBand L with hk
  set P := (2 : ℝ) ^ k with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hP0 : 0 < P := by linarith
  have hP12 : P ^ 12 ≤ (L : ℝ) := h12 L hL4096
  have hP4T : P ^ 4 ≤ T := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hT0.le (by norm_num : (3 : ℕ) ≠ 0), ← pow_mul,
      ← hLT]
    exact hP12
  have hPT : P ≤ T := le_trans (le_self_pow₀ hP1 (by norm_num)) hP4T
  have hPL : P ≤ (L : ℝ) := by
    rw [hLT]
    have : T ≤ T ^ 3 := le_self_pow₀ hT1 (by norm_num)
    linarith
  have hθ : bandTheta k L = P / T := by
    unfold bandTheta
    rw [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by ring, hB, hP]; ring
  have hθ2π : bandTheta k L ≤ 2 * π := by linarith [Real.pi_pos]
  -- the depth
  set κ := WhiteNoiseLimit.CornerModel.depthConst β with hκ
  have hκ16 : 16 ≤ κ := hp_depthConst_ge β
  set N := ⌈κ * w ^ 3 * T⌉₊ with hNdef
  set D := WhiteNoiseLimit.CornerModel.cornerDepth β L with hD
  have hDN : D = 2 * N := rfl
  have hNy : κ * w ^ 3 * T ≤ (N : ℝ) := Nat.le_ceil _
  have hy0 : 0 < κ * w ^ 3 * T := by positivity
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr hy0
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [hDN]; push_cast; linarith
  have hxD : (D : ℝ) / T ≤ hpXc β * w ^ 3 := by
    have := cornerDepth_mul_le β hL1
    rw [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by ring, hB, mul_one_div] at this
    exact this
  have hδ : domErr k L D ≤ hpKc β * w ^ 9 / P := hp_domErr_le β hL1 hP4T
  have hδdef : domErr k L D = D * entErr k L D / T := rfl
  have hδ0 : 0 ≤ domErr k L D := by rw [hδdef]; have := entErr_nonneg k L D; positivity
  have hDe : (D : ℝ) * entErr k L D = domErr k L D * T := by rw [hδdef]; field_simp
  -- the two sums
  have hrow := hp_row_sum_le (k := k) hL1 hDN ht0 ht1 hm
  have hpair := hp_pair_sum_le (D := D) hL1 ht0 ht1 hm hθ2π
  rw [hA, hB, hC, hθ] at hrow
  rw [hA, hB, hθ] at hpair
  obtain ⟨hE1, hE2⟩ := hp_deep_exps (Lr := L) hT0 ht0 ht1 htb hb hw1 hwb hκ16
    hNy hL0 hlog
  have b1 := hp_arith_R1 (T := T) (P := P) (w := w) (xc := hpXc β) (Kc := hpKc β)
    (δ := domErr k L D) (t := t) (D := (D : ℝ)) (e := entErr k L D) hT0 hP0 (by positivity) hxD
    (hpXc_nonneg β) (by linarith) hδdef (entErr_nonneg k L D) hδ ht0.le ht1
  have b2 := hp_arith_R2 (T := T) (P := P) (w := w) (t := t) (lg := Real.log L) hT0 hP0 hw1
    hlog0 (by linarith) ht0.le ht1
  have b3 := hp_arith_R3 (T := T) (P := P) (w := w) (Kc := hpKc β) (δ := domErr k L D) (t := t)
    (D := (D : ℝ)) (e := entErr k L D) (Lr := L) hT1 hP1 hPL hLT hw1 hδ0 hδ (hpKc_nonneg β) hDe
    ht0.le ht1 (Real.exp_pos _).le (Real.exp_pos _).le hE1 hE2
  have b4 := hp_arith_P1 (T := T) (P := P) (w := w) (xc := hpXc β) (t := t) (D := (D : ℝ))
    (lg := Real.log L) hT1 hP0 hPT hw1 hlog0 (by linarith) (by positivity) hxD (hpXc_nonneg β)
    ht0 ht1
  have b5 := hp_arith_P2 (T := T) (P := P) (w := w) (xc := hpXc β) (Kc := hpKc β)
    (δ := domErr k L D) (t := t) (D := (D : ℝ)) (e := entErr k L D) hT0 hP0 hD1 hxD
    (hpXc_nonneg β) (by linarith) hδdef (entErr_nonneg k L D) hδ ht0.le ht1
  have hxc := hpXc_nonneg β
  have hKc := hpKc_nonneg β
  have hw12 : 0 ≤ w ^ 12 := by positivity
  have n1 : 0 ≤ 294 * hpXc β * hpKc β * w ^ 12 / P := by positivity
  have n2 : 0 ≤ 896 * w ^ 12 / P := by positivity
  have n3 : 0 ≤ 11 * (2 + 7 * hpKc β) * w ^ 12 / P := by positivity
  have n4 : 0 ≤ 1750 * (hpXc β + 1) * w ^ 12 / P := by positivity
  have n5 : 0 ≤ 6000 * hpXc β * hpKc β * w ^ 12 / P := by positivity
  have hsum : 294 * hpXc β * hpKc β * w ^ 12 / P + 896 * w ^ 12 / P
      + 11 * (2 + 7 * hpKc β) * w ^ 12 / P + 1750 * (hpXc β + 1) * w ^ 12 / P
      + 6000 * hpXc β * hpKc β * w ^ 12 / P = hpK β * w ^ 12 / P := by
    unfold hpK; ring
  linarith

/-- **The high-pass loop bound** (PROOF.md §6.4), conditional on the band-size bound
`(2^k)^12 ≤ L` for `L ≥ 4096`. -/
theorem highpass_loop_bound_of_twelve {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    (h12 : ∀ L : ℕ, 4096 ≤ L → ((2 : ℝ) ^ WhiteNoiseLimit.CornerModel.rankBand L) ^ 12 ≤ L) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ a : Fin n, ∀ m : ℕ, L ≤ m →
      (1 / 2) * ∑ i, rhoEnv (WhiteNoiseLimit.CornerModel.rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i *
          loopG L (EdgeBounds.paperTau (β a) L) m i
        + (1 / 4) * ∑ i, ∑ j, kapEnv (WhiteNoiseLimit.CornerModel.rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i j *
          loopD L (EdgeBounds.paperTau (β a) L) m i j
      ≤ K * (1 + Real.logb 2 L) ^ A *
          (2 : ℝ) ^ (-(WhiteNoiseLimit.CornerModel.rankBand L : ℝ)) := by
  have per := fun a => hp_bound_b β h12 (hβ a)
  choose L₀ hL₀ using per
  refine ⟨hpK β, 12, Finset.univ.sup L₀, fun L hL a m hm => ?_⟩
  have h := hL₀ a L (le_trans (Finset.le_sup (Finset.mem_univ a)) hL) m hm
  have e : hpK β * (1 + Real.logb 2 L) ^ (12 : ℝ) *
      (2 : ℝ) ^ (-(WhiteNoiseLimit.CornerModel.rankBand L : ℝ)) =
      hpK β * (1 + Real.logb 2 L) ^ 12 / (2 : ℝ) ^ WhiteNoiseLimit.CornerModel.rankBand L := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast,
      show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  rw [e]
  exact h

/-- The band size `(2^k)^12 ≤ L` at `k = rankBand L` (`L ≥ 4096`). -/
lemma hp_two_pow_rankBand_pow_twelve_le {L : ℕ} (hL : 4096 ≤ L) :
    ((2 : ℝ) ^ WhiteNoiseLimit.CornerModel.rankBand L) ^ 12 ≤ L := by
  have hL' : (4096 : ℝ) ≤ L := by exact_mod_cast hL
  have hy3 : EdgeWindow.rankEdge L ≤ 3 * L := by
    unfold EdgeWindow.rankEdge
    have h1 : ((L : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ (L : ℝ) + 1 := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L + 1)
        (by norm_num : (2 : ℝ) / 3 ≤ 1)
      simpa using this
    linarith
  rcases bandScale_spec' (EdgeWindow.rankEdge L) with h1 | hP
  · unfold WhiteNoiseLimit.CornerModel.rankBand
    rw [h1]
    norm_num
    linarith
  · unfold WhiteNoiseLimit.CornerModel.rankBand
    set m := CornerPhase.bandScale (EdgeWindow.rankEdge L)
    have hm1 : 1 ≤ m := WhiteNoiseLimit.CornerInputs.one_le_bandScale _
    have hexp : 12 * m + 2 ≤ (8 * m) ^ 3 := by
      have : 512 * m ≤ 512 * m ^ 3 := by
        have := Nat.pow_le_pow_left hm1 2
        nlinarith
      nlinarith
    have h4 : ((2 : ℝ) ^ m) ^ 12 * 4 ≤ 3 * L := by
      calc ((2 : ℝ) ^ m) ^ 12 * 4 = 2 ^ (12 * m + 2) := by
            rw [← pow_mul, pow_add]; norm_num; ring_nf
        _ ≤ 2 ^ ((8 * m) ^ 3) := pow_le_pow_right₀ (by norm_num) hexp
        _ ≤ EdgeWindow.rankEdge L := hP
        _ ≤ 3 * L := hy3
    have h0 : (0 : ℝ) ≤ L := by linarith
    nlinarith

/-- **The high-pass loop bound** (PROOF.md §6.4): the free single-loop first moment of the
high-pass envelope is `≤ K (1 + log₂ L)^A 2^{-k}`, `k = rankBand L`, uniformly in `m ≥ L`. -/
theorem highpass_loop_bound {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ a : Fin n, ∀ m : ℕ, L ≤ m →
      (1 / 2) * ∑ i, rhoEnv (WhiteNoiseLimit.CornerModel.rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i *
          loopG L (EdgeBounds.paperTau (β a) L) m i
        + (1 / 4) * ∑ i, ∑ j, kapEnv (WhiteNoiseLimit.CornerModel.rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i j *
          loopD L (EdgeBounds.paperTau (β a) L) m i j
      ≤ K * (1 + Real.logb 2 L) ^ A *
          (2 : ℝ) ^ (-(WhiteNoiseLimit.CornerModel.rankBand L : ℝ)) :=
  highpass_loop_bound_of_twelve β hβ fun _ hL => hp_two_pow_rankBand_pow_twelve_le hL

end

end MellinAveraging.BandWhite

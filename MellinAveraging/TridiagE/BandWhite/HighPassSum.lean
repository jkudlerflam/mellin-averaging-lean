import Mathlib
import MellinAveraging.BandWhite.HighPassSum
import MellinAveraging.TridiagE.BandWhite.SiteModels

/-!
# The free single-loop first moment of the high-pass envelope, `Ω = e^k`

The analogue of `BandWhite.HighPassSum` for the model of `TridiagE.Model` (`P = Ω = e^k`,
`θ₀ = P/T`). Every declaration below shadows the one of the same name in
`MellinAveraging.BandWhite`; the summation helpers, the real arithmetic `hp_arith_*`, the
temperature and depth facts and the constants `hpXc`, `hpKc`, `hpK` are reused.

* `hp_domErr_le`: `δ ≤ K_c (1 + log₂ L)⁹ / e^k`, given `(e^k)⁴ ≤ L^{1/3}`.
* `hp_two_pow_rankBand_pow_twelve_le`: `(e^k)^{12} ≤ L` at `k = TridiagE.rankBand L`, `L ≥ 2^{20}`.
* **`highpass_loop_bound`**: `½ Σ_i ρ_i G_i + ¼ Σ_{i,j} κ_{ij} D_{ij} ≤ K (1 + log₂ L)^A 2^{-k}`
  (the proof gives `e^{-k} ≤ 2^{-k}`).
-/

open Real Finset

namespace MellinAveraging.TridiagE.BandWhite

open MellinAveraging.BandWhite

noncomputable section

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

/-- **The domination error at the rank's band**: `δ ≤ K_c (1 + log₂ L)⁹ / e^k`, given
`(e^k)⁴ ≤ L^{1/3}`. -/
lemma hp_domErr_le {n : ℕ} (β : Fin n → ℝ) {L : ℕ} (hL : 1 ≤ L)
    (hPT : (Real.exp 1 ^ rankBand L) ^ 4 ≤ (L : ℝ) ^ ((1 : ℝ) / 3)) :
    domErr (rankBand L) L (WhiteNoiseLimit.CornerModel.cornerDepth β L)
      ≤ hpKc β * (1 + Real.logb 2 L) ^ 9 / Real.exp 1 ^ rankBand L := by
  set k := rankBand L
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
  set P := Real.exp 1 ^ k with hP
  have hP1 : 1 ≤ P := one_le_pow₀ one_le_exp_one
  have hP0 : 0 < P := by linarith
  set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hL0 _
  have hh : (L : ℝ) ^ (-(1 : ℝ) / 3) = 1 / T := by
    rw [show (-(1 : ℝ) / 3) = -(1 / 3 : ℝ) by ring, rpow_neg_one_third_eq]
  have h4k : (2 : ℝ) ^ (-(4 * k : ℝ)) = 1 / ((2 : ℝ) ^ k) ^ 4 := by
    rw [Real.rpow_neg (by norm_num), show (4 * (k : ℝ)) = ((4 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul', one_div]
  have hbr : (2 : ℝ) ^ (-(4 * k : ℝ)) + (Real.exp 1 ^ k) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 3) ≤ 2 / P := by
    rw [h4k, hh, ← hP]
    have hP4 : P ≤ ((2 : ℝ) ^ k) ^ 4 := by
      calc P ≤ (4 : ℝ) ^ k := ePow_le_four_pow k
        _ ≤ (16 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        _ = ((2 : ℝ) ^ k) ^ 4 := by rw [← pow_mul, pow_mul']; norm_num
    have hP4' : P ≤ P ^ 4 := le_self_pow₀ hP1 (by norm_num)
    have a1 : 1 / ((2 : ℝ) ^ k) ^ 4 ≤ 1 / P := one_div_le_one_div_of_le hP0 hP4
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
  have hbr0 : 0 ≤ (2 : ℝ) ^ (-(4 * k : ℝ)) + (Real.exp 1 ^ k) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 3) := by
    positivity
  have : 2 * domErr k L D ≤ (7 * jyK + 1) * ((xc + xc ^ 2 + xc ^ 3) * w ^ 9) * (2 / P) := by
    calc 2 * domErr k L D ≤ _ := key
      _ ≤ (7 * jyK + 1) * ((xc + xc ^ 2 + xc ^ 3) * w ^ 9) * (2 / P) := by
        gcongr
  have e : hpKc β * w ^ 9 / P = (7 * jyK + 1) * ((xc + xc ^ 2 + xc ^ 3) * w ^ 9) * (2 / P) / 2 := by
    unfold hpKc; rw [← hxc]; field_simp
  rw [e]
  linarith

/-- **The high-pass loop bound at one coupling `b > 0`**, given the band-size bound
`(e^k)^12 ≤ L` (`k = rankBand L`) for `L ≥ 2^20`. -/
lemma hp_bound_b {n : ℕ} (β : Fin n → ℝ)
    (h12 : ∀ L : ℕ, 1048576 ≤ L → (Real.exp 1 ^ rankBand L) ^ 12 ≤ L)
    {b : ℝ} (hb : 0 < b) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ m : ℕ, L ≤ m →
      (1 / 2) * ∑ i, rhoEnv (rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i * loopG L (EdgeBounds.paperTau b L) m i
        + (1 / 4) * ∑ i, ∑ j, kapEnv (rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i j *
            loopD L (EdgeBounds.paperTau b L) m i j
      ≤ hpK β * (1 + Real.logb 2 L) ^ 12 / (2 : ℝ) ^ rankBand L := by
  obtain ⟨L₁, hL₁⟩ := band_conditions β
  set M : ℕ := ⌈2 * b ^ 2 + 10 / b⌉₊ + 20 with hM
  refine ⟨max L₁ (2 ^ M), fun L hL m hm => ?_⟩
  have hLM : 2 ^ M ≤ L := le_trans (le_max_right _ _) hL
  have h4096 : 1048576 ≤ 2 ^ M := by
    calc 1048576 = 2 ^ 20 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL4096 : 1048576 ≤ L := le_trans h4096 hLM
  clear h4096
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
    have hu0' : 0 ≤ u := by linarith
    have := mul_le_mul_of_nonneg_left h2.le hu0'
    rw [e]; linarith
  -- the scale `T = L^{1/3}`
  set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hT
  have hT1 : 1 ≤ T := one_le_rpow_one_third hL1
  have hT0 : 0 < T := by linarith
  have hLT : (L : ℝ) = T ^ 3 := natCast_eq_cube L
  have hA : (L : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / T ^ 2 := rpow_neg_two_thirds_eq L
  have hB : (L : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / T := rpow_neg_one_third_eq L
  have hC : (L : ℝ) ^ ((2 : ℝ) / 3) = T ^ 2 := rpow_two_thirds_eq_sq L
  -- the band
  set k := rankBand L with hk
  set P := Real.exp 1 ^ k with hP
  have hP1 : 1 ≤ P := one_le_pow₀ one_le_exp_one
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
  have hK0 : 0 ≤ hpK β := by unfold hpK; positivity
  have hP2 : hpK β * w ^ 12 / P ≤ hpK β * w ^ 12 / (2 : ℝ) ^ k :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (two_pow_le_ePow k)
  linarith

/-- **The high-pass loop bound** (PROOF.md §6.4), conditional on the band-size bound
`(e^k)^12 ≤ L` for `L ≥ 2^20`. -/
theorem highpass_loop_bound_of_twelve {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    (h12 : ∀ L : ℕ, 1048576 ≤ L → (Real.exp 1 ^ rankBand L) ^ 12 ≤ L) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ a : Fin n, ∀ m : ℕ, L ≤ m →
      (1 / 2) * ∑ i, rhoEnv (rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i *
          loopG L (EdgeBounds.paperTau (β a) L) m i
        + (1 / 4) * ∑ i, ∑ j, kapEnv (rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i j *
          loopD L (EdgeBounds.paperTau (β a) L) m i j
      ≤ K * (1 + Real.logb 2 L) ^ A *
          (2 : ℝ) ^ (-(rankBand L : ℝ)) := by
  have per := fun a => hp_bound_b β h12 (hβ a)
  choose L₀ hL₀ using per
  refine ⟨hpK β, 12, Finset.univ.sup L₀, fun L hL a m hm => ?_⟩
  have h := hL₀ a L (le_trans (Finset.le_sup (Finset.mem_univ a)) hL) m hm
  have e : hpK β * (1 + Real.logb 2 L) ^ (12 : ℝ) *
      (2 : ℝ) ^ (-(rankBand L : ℝ)) =
      hpK β * (1 + Real.logb 2 L) ^ 12 / (2 : ℝ) ^ rankBand L := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast,
      show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  rw [e]
  exact h

/-- The band size `(e^k)^12 ≤ L` at `k = rankBand L` (`L ≥ 2^20`). -/
lemma hp_two_pow_rankBand_pow_twelve_le {L : ℕ} (hL : 1048576 ≤ L) :
    (Real.exp 1 ^ rankBand L) ^ 12 ≤ L := by
  have hL' : (1048576 : ℝ) ≤ L := by exact_mod_cast hL
  have hfl := floor_rankEdge_add_one_le (L := L) (by omega)
  have he := Real.exp_one_gt_d9
  have he2 : (7 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
  rcases bandScale_spec' (EdgeWindow.rankEdge L) with h1 | hP
  · unfold rankBand
    rw [h1, pow_one]
    have h3 : Real.exp 1 ^ 12 ≤ 3 ^ 12 := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three 12
    have h312 : (3 : ℝ) ^ 12 = 531441 := by norm_num
    linarith
  · unfold rankBand
    set m := bandScale (EdgeWindow.rankEdge L)
    have hm1 : 1 ≤ m := one_le_bandScale _
    have hexp : 12 * m + 2 ≤ (8 * m) ^ 3 := by
      have : 512 * m ≤ 512 * m ^ 3 := by
        have := Nat.pow_le_pow_left hm1 2
        nlinarith
      nlinarith
    have h4 : (Real.exp 1 ^ m) ^ 12 * Real.exp 1 ^ 2 ≤ 3 * L := by
      calc (Real.exp 1 ^ m) ^ 12 * Real.exp 1 ^ 2 = Real.exp 1 ^ (12 * m + 2) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ Real.exp 1 ^ ((8 * m) ^ 3) := ePow_mono hexp
        _ ≤ (⌊EdgeWindow.rankEdge L⌋₊ : ℝ) + 1 := hP
        _ ≤ 3 * L := hfl
    have h0 : 0 ≤ (Real.exp 1 ^ m) ^ 12 := by positivity
    nlinarith

/-- **The high-pass loop bound** (PROOF.md §6.4): the free single-loop first moment of the
high-pass envelope is `≤ K (1 + log₂ L)^A 2^{-k}`, `k = rankBand L`, uniformly in `m ≥ L`. -/
theorem highpass_loop_bound {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ a : Fin n, ∀ m : ℕ, L ≤ m →
      (1 / 2) * ∑ i, rhoEnv (rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i *
          loopG L (EdgeBounds.paperTau (β a) L) m i
        + (1 / 4) * ∑ i, ∑ j, kapEnv (rankBand L) L
            (WhiteNoiseLimit.CornerModel.cornerDepth β L) i j *
          loopD L (EdgeBounds.paperTau (β a) L) m i j
      ≤ K * (1 + Real.logb 2 L) ^ A *
          (2 : ℝ) ^ (-(rankBand L : ℝ)) :=
  highpass_loop_bound_of_twelve β hβ fun _ hL => hp_two_pow_rankBand_pow_twelve_le hL

end

end MellinAveraging.TridiagE.BandWhite

import MellinAveraging.TridiagDE.WindowDefs

/-!
# The numerical error budgets of one rank window of the site + bond corner (§4.2)

The analogue of `WhiteNoiseLimit.CornerSize` for the site + bond prime noise: the error terms of one
rank window (`refNormDE · stairErrDE`, the Wick budgets `wickSumDE`, `wickSumSqDE`, the cross-rank
error `crossDE`, the Lipschitz error `lipDE · siteErrDE`) are `≤ poly(log₂ L_r) · 2^{-k}` for all
large bands `k`.

* `MbandDE_le`: `MbandDE k ≤ 2^{32k² + 3k + 6}` (`|primeWindowDE k| ≤ 15·2^{(8k)²}`, the amplitudes
  are `≤ 2^{2k+3} 2^{-32k²}`).
* `refNormDE_le`: `refNormDE ≤ (d+1)(1 + 3 S MbandDE k)^d T` for weights of `ℓ¹` size `S^j/j! · T`.
* `wickSumDE_le`, `wickSumSqDE_le`: explicit, `≈ 2^{O(k²)} 2^{-64k²}`.
* **`window_tiny_DE`**: the four window error terms are `≤ T 2^{-k}` (resp. `T² 2^{-k}`).
* **`cross_tiny_DE`**: `crossDE ≤ |K| (1 + log₂ L_r)^{|A|} 2^{-k}`.
* **`lip_tiny_DE`**: `lipDE · siteErrDE ≤ traceBound (1 + |κ_β|)(1 + log₂ L_r)³ 2^{-k}`.
-/

open Finset

noncomputable section

namespace MellinAveraging.TridiagDE

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerModel

/-! ### 1. The amplitude sum -/

lemma MbandDE_nonneg (k : ℕ) : 0 ≤ MbandDE k :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma ampDE_nonneg (k p : ℕ) : 0 ≤ ampDE k p := Real.sqrt_nonneg _

/-- One amplitude: `α_p · 2^{32k²} ≤ 2^{2k+3}`. -/
lemma ampDE_mul_le {k : ℕ} (hk : 1 ≤ k) (p : primeWindowDE k) :
    ampDE k p * 2 ^ (32 * k ^ 2) ≤ 2 ^ (2 * k + 3) := by
  have ha := ampDE_sq_le hk p
  have h0 : 0 ≤ ampDE k p := ampDE_nonneg k p
  have ht2 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := two_pow_mono hk
  have hkt : (k : ℝ) ≤ 2 ^ k := by
    have : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hQ : (2 : ℝ) ^ ((8 * k) ^ 2) = (2 ^ (32 * k ^ 2)) ^ 2 := by
    rw [← pow_mul]; ring_nf
  have hR : (2 : ℝ) ^ (2 * k + 3) = 8 * ((2 : ℝ) ^ k) ^ 2 := by
    rw [pow_add, pow_mul']; norm_num; ring
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, ← hQ, hR]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hQ2 : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  have hX0 : (0 : ℝ) ≤ 2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) := by positivity
  have h1 : ampDE k p ^ 2 * 2 ^ ((8 * k) ^ 2) ≤ 2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) := by
    have h2 : 2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) ≤
        2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / 2 ^ ((8 * k) ^ 2) :=
      div_le_div_of_nonneg_left hX0 hQ2 (le_mul_of_one_le_left hQ2.le hpi)
    exact (le_div_iff₀ hQ2).mp (ha.trans h2)
  have hk2 : (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hk0 hkt 2
  have key : 2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) ≤ (8 * ((2 : ℝ) ^ k) ^ 2) ^ 2 := by
    set t : ℝ := 2 ^ k with ht
    have ht0 : 0 ≤ t := by linarith
    have ht1 : 1 ≤ t ^ 2 := by nlinarith
    have a1 : t * (k : ℝ) ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left hk2 ht0
    have a2 : t ≤ t * t ^ 2 := le_mul_of_one_le_right ht0 ht1
    have a3 : 2 * (t * t ^ 2) ≤ t * (t * t ^ 2) :=
      mul_le_mul_of_nonneg_right ht2 (by positivity)
    have e : (8 * t ^ 2) ^ 2 = 64 * (t * (t * t ^ 2)) := by ring
    rw [e]
    nlinarith
  linarith

/-- **The amplitude sum**: `MbandDE k ≤ 2^{32k² + 3k + 6}`. -/
theorem MbandDE_le {k : ℕ} (hk : 1 ≤ k) : MbandDE k ≤ 2 ^ (32 * k ^ 2 + 3 * k + 6) := by
  have hQ0 : (0 : ℝ) < 2 ^ (32 * k ^ 2) := by positivity
  have h1 : MbandDE k * 2 ^ (32 * k ^ 2) ≤ 15 * 2 ^ ((8 * k) ^ 2) * 2 ^ (2 * k + 3) := by
    unfold MbandDE
    rw [Finset.sum_mul]
    calc ∑ p ∈ primeWindowDE k, ampDE k p * 2 ^ (32 * k ^ 2)
        ≤ ∑ _p ∈ primeWindowDE k, (2 : ℝ) ^ (2 * k + 3) :=
          Finset.sum_le_sum fun p hp => ampDE_mul_le hk ⟨p, hp⟩
      _ = (primeWindowDE k).card * (2 : ℝ) ^ (2 * k + 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 15 * 2 ^ ((8 * k) ^ 2) * 2 ^ (2 * k + 3) :=
          mul_le_mul_of_nonneg_right (wick_card_primeWindowDE_le k) (by positivity)
  have hQ : (2 : ℝ) ^ ((8 * k) ^ 2) = 2 ^ (32 * k ^ 2) * 2 ^ (32 * k ^ 2) := by
    rw [← pow_add]; ring_nf
  rw [hQ] at h1
  have h2 : MbandDE k ≤ 15 * 2 ^ (32 * k ^ 2) * 2 ^ (2 * k + 3) := by
    have : MbandDE k * 2 ^ (32 * k ^ 2) ≤
        (15 * 2 ^ (32 * k ^ 2) * 2 ^ (2 * k + 3)) * 2 ^ (32 * k ^ 2) := by
      linarith
    exact le_of_mul_le_mul_right this hQ0
  have e : (2 : ℝ) ^ (32 * k ^ 2 + 3 * k + 6) =
      2 ^ (32 * k ^ 2) * 2 ^ (2 * k + 3) * 2 ^ (k + 3) := by
    rw [← pow_add, ← pow_add]; ring_nf
  have hk1 : (16 : ℝ) ≤ 2 ^ (k + 3) := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (k + 3) := two_pow_mono (by omega)
  rw [e]
  have h3 : (0 : ℝ) ≤ 2 ^ (32 * k ^ 2) * 2 ^ (2 * k + 3) := by positivity
  nlinarith

/-! ### 2. The `ℓ¹` norm of the reference polynomial -/

lemma sum_slot_le {Lr D : ℕ} (hLr : 2 * D + 2 < Lr) (k : ℕ) (i : Fin (D + D)) :
    ∑ p : primeWindowDE k, |slotPref Lr D i * slotAmp k D i p| ≤ 3 * MbandDE k := by
  calc ∑ p : primeWindowDE k, |slotPref Lr D i * slotAmp k D i p|
      ≤ ∑ p : primeWindowDE k, 3 * ampDE k p := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul]
        have h1 := abs_slotPref_le hLr i
        have h2 := abs_slotAmp_le k D i p
        rw [abs_of_nonneg (ampDE_nonneg k p)] at h2
        exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = 3 * MbandDE k := by
        rw [← Finset.mul_sum]
        unfold MbandDE
        rw [Finset.sum_coe_sort (primeWindowDE k) (ampDE k)]

lemma prod_slot_le {Lr D : ℕ} (hLr : 2 * D + 2 < Lr) (k : ℕ) {j : ℕ} (z : Fin j → Fin (D + D)) :
    ∏ r, ∑ p : primeWindowDE k, |slotPref Lr D (z r) * slotAmp k D (z r) p| ≤
      (3 * MbandDE k) ^ j := by
  calc ∏ r, ∑ p : primeWindowDE k, |slotPref Lr D (z r) * slotAmp k D (z r) p|
      ≤ ∏ _r : Fin j, 3 * MbandDE k :=
        Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun p _ => abs_nonneg _)
          fun r _ => sum_slot_le hLr k (z r)
    _ = (3 * MbandDE k) ^ j := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma refNormDE_nonneg (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) (d : ℕ) :
    0 ≤ refNormDE k Lr D w d := by
  unfold refNormDE
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun z _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun r _ => Finset.sum_nonneg fun p _ => abs_nonneg _)

/-- **The `ℓ¹` norm of the reference site + bond polynomial**: for weights of `ℓ¹` size
`S^j/j! · T`, `refNormDE ≤ (d+1)(1 + 3 S MbandDE k)^d T`. -/
theorem refNormDE_le {k Lr D : ℕ} (hLr : 2 * D + 2 < Lr)
    {w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ} {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hw : ∀ j, ∑ z, |w j z| ≤ S ^ j / j.factorial * T) (d : ℕ) :
    refNormDE k Lr D w d ≤ (d + 1) * (1 + 3 * S * MbandDE k) ^ d * T := by
  have hM : 0 ≤ 3 * MbandDE k := by have := MbandDE_nonneg k; linarith
  unfold refNormDE
  calc ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin (D + D), |w j z| *
        ∏ r, ∑ p : primeWindowDE k, |slotPref Lr D (z r) * slotAmp k D (z r) p|
      ≤ ∑ j ∈ Finset.range (d + 1),
          (∑ z : Fin j → Fin (D + D), |w j z|) * (3 * MbandDE k) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (prod_slot_le hLr k z) (abs_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (d + 1), S ^ j / j.factorial * T * (3 * MbandDE k) ^ j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw j) (pow_nonneg hM j)
    _ ≤ ∑ _j ∈ Finset.range (d + 1), (1 + S * (3 * MbandDE k)) ^ d * T :=
        Finset.sum_le_sum fun j hj =>
          term_le hS hM hT (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (d + 1) * (1 + 3 * S * MbandDE k) ^ d * T := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-! ### 3. The staircase error -/

lemma stairErrDE_nonneg (k d : ℕ) (y : ℝ) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    0 ≤ stairErrDE k d y y₀ := by
  unfold stairErrDE
  have : 0 ≤ (2 * y₀ / 3) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  positivity

lemma stairErrDE_le_pow {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 * k) {y y₀ : ℝ}
    (hy₀ : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y₀) (hy : y₀ ≤ 2 * y) :
    stairErrDE k d y y₀ ≤ 1 / 2 ^ (112 * k ^ 3) := by
  have h := stairErrDE_le hk hd hy₀ hy
  rwa [show -(112 * (k : ℝ) ^ 3) = -((112 * k ^ 3 : ℕ) : ℝ) by push_cast; ring,
    two_rpow_neg_nat] at h

/-! ### 4. The Wick budgets -/

/-- The amplitude bound `α_p² ≤ 2·2^k(2+45k²)/(π 2^{(8k)²})` (`ampDE_sq_le`). -/
def ampBoundDE (k : ℕ) : ℝ := 2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))

/-- The Wick budget of a site + bond polynomial with weights `w`. -/
def wickSumDE (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin (D + D), |w j z| * wickErrDE k Lr D (ampBoundDE k) z

/-- The Wick budget of the square of a site + bond polynomial with weights `w`. -/
def wickSumSqDE (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) (d : ℕ) : ℝ :=
  ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1), ∑ z₁ : Fin j₁ → Fin (D + D),
    ∑ z₂ : Fin j₂ → Fin (D + D), |w j₁ z₁| * |w j₂ z₂| *
      wickErrDE k Lr D (ampBoundDE k) (Fin.append z₁ z₂)

/-- The collision bound of one monomial, `3^j j² j! B 2^{-(8k)²} (6B)^j`, `B = 2^k(2 + 45k²)`. -/
lemma wickErrDE_le' {k Lr D j : ℕ} (hk : 1 ≤ k) (hLr : 2 * D + 2 < Lr)
    (z : Fin j → Fin (D + D)) :
    wickErrDE k Lr D (ampBoundDE k) z ≤
      3 ^ j * (j : ℝ) ^ 2 * j.factorial * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) / 2 ^ ((8 * k) ^ 2) *
        (6 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ j := by
  have h := wickErrDE_le hk z hLr
  have e : (2 : ℝ) ^ (-((8 * k) ^ 2 : ℝ)) = 1 / 2 ^ ((8 * k) ^ 2) := by
    rw [show -((8 * k) ^ 2 : ℝ) = -(((8 * k) ^ 2 : ℕ) : ℝ) by push_cast; ring, two_rpow_neg_nat]
  rw [e] at h
  unfold ampBoundDE
  refine h.trans (le_of_eq ?_)
  ring

lemma wick_term_le_DE {S B Q T : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (hQ : 0 < Q) (hT : 0 ≤ T)
    {j d : ℕ} (hj : j ≤ d) :
    S ^ j / j.factorial * T * (3 ^ j * (j : ℝ) ^ 2 * j.factorial * B / Q * (6 * B) ^ j) ≤
      (d : ℝ) ^ 2 * B * (1 + 18 * S * B) ^ d / Q * T := by
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  have e : S ^ j / j.factorial * T * (3 ^ j * (j : ℝ) ^ 2 * j.factorial * B / Q * (6 * B) ^ j) =
      (j : ℝ) ^ 2 * B * (18 * S * B) ^ j / Q * T := by
    rw [show 18 * S * B = 3 * S * (6 * B) by ring]
    simp only [mul_pow]
    field_simp
  rw [e]
  have hjd : (j : ℝ) ≤ d := by exact_mod_cast hj
  have hSB : 0 ≤ 18 * S * B := by positivity
  have h2 : (18 * S * B) ^ j ≤ (1 + 18 * S * B) ^ d :=
    (pow_le_pow_left₀ hSB (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
  gcongr

/-- **The Wick budget**: for weights of `ℓ¹` size `S^j/j! · T`,
`wickSumDE ≤ (d+1) d² B (1 + 18 S B)^d 2^{-(8k)²} T`, `B = 2^k(2 + 45k²)`. -/
theorem wickSumDE_le {k Lr D : ℕ} (hk : 1 ≤ k) (hLr : 2 * D + 2 < Lr)
    {w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ} {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hw : ∀ j, ∑ z, |w j z| ≤ S ^ j / j.factorial * T) (d : ℕ) :
    wickSumDE k Lr D w d ≤
      (d + 1) * d ^ 2 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) *
        (1 + 18 * S * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ d / 2 ^ ((8 * k) ^ 2) * T := by
  have hB : (0 : ℝ) ≤ 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) := by positivity
  have hQ : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  unfold wickSumDE
  calc ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin (D + D),
        |w j z| * wickErrDE k Lr D (ampBoundDE k) z
      ≤ ∑ j ∈ Finset.range (d + 1), (∑ z : Fin j → Fin (D + D), |w j z|) *
          (3 ^ j * (j : ℝ) ^ 2 * j.factorial * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) /
            2 ^ ((8 * k) ^ 2) * (6 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (wickErrDE_le' hk hLr z) (abs_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (d + 1), S ^ j / j.factorial * T *
          (3 ^ j * (j : ℝ) ^ 2 * j.factorial * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) /
            2 ^ ((8 * k) ^ 2) * (6 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw j) (by positivity)
    _ ≤ ∑ _j ∈ Finset.range (d + 1), (d : ℝ) ^ 2 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) *
          (1 + 18 * S * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ d / 2 ^ ((8 * k) ^ 2) * T :=
        Finset.sum_le_sum fun j hj =>
          wick_term_le_DE hS hB hQ hT (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

lemma wick2_term_le_DE {S B Q T : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (hQ : 0 < Q) (hT : 0 ≤ T)
    {j₁ j₂ d : ℕ} (h₁ : j₁ ≤ d) (h₂ : j₂ ≤ d) :
    (S ^ j₁ / j₁.factorial * T) * (S ^ j₂ / j₂.factorial * T) *
        (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
          (6 * B) ^ (j₁ + j₂)) ≤
      (2 * d : ℝ) ^ 2 * B * (1 + 36 * S * B) ^ (2 * d) / Q * T ^ 2 := by
  have hf1 : (j₁.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : (j₂.factorial : ℝ) ≠ 0 := by positivity
  have hfac : ((j₁ + j₂).factorial : ℝ) ≤ 2 ^ (j₁ + j₂) * j₁.factorial * j₂.factorial := by
    have e := Nat.add_choose_mul_factorial_mul_factorial j₁ j₂
    have hc := Nat.choose_le_two_pow (j₁ + j₂) j₂
    have : (j₁ + j₂).factorial ≤ 2 ^ (j₁ + j₂) * j₁.factorial * j₂.factorial := by
      rw [← e]; gcongr
    exact_mod_cast this
  have hA : 0 ≤ (S ^ j₁ / j₁.factorial * T) * (S ^ j₂ / j₂.factorial * T) *
      (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2) := by positivity
  have hC : 0 ≤ B / Q * (6 * B) ^ (j₁ + j₂) := by positivity
  calc (S ^ j₁ / j₁.factorial * T) * (S ^ j₂ / j₂.factorial * T) *
        (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
          (6 * B) ^ (j₁ + j₂))
      = (S ^ j₁ / j₁.factorial * T) * (S ^ j₂ / j₂.factorial * T) *
          (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2) * ((j₁ + j₂).factorial : ℝ) *
          (B / Q * (6 * B) ^ (j₁ + j₂)) := by ring
    _ ≤ (S ^ j₁ / j₁.factorial * T) * (S ^ j₂ / j₂.factorial * T) *
          (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2) *
          (2 ^ (j₁ + j₂) * j₁.factorial * j₂.factorial) * (B / Q * (6 * B) ^ (j₁ + j₂)) := by
        gcongr
    _ = ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * B * (2 * 3 * S * (6 * B)) ^ (j₁ + j₂) / Q * T ^ 2 := by
        simp only [mul_pow]
        field_simp
        ring
    _ ≤ (2 * d : ℝ) ^ 2 * B * (1 + 36 * S * B) ^ (2 * d) / Q * T ^ 2 := by
        rw [show 2 * 3 * S * (6 * B) = 36 * S * B by ring]
        have hjd : ((j₁ + j₂ : ℕ) : ℝ) ≤ 2 * d := by
          have : j₁ + j₂ ≤ 2 * d := by omega
          exact_mod_cast this
        have hSB : 0 ≤ 36 * S * B := by positivity
        have h2 : (36 * S * B) ^ (j₁ + j₂) ≤ (1 + 36 * S * B) ^ (2 * d) :=
          (pow_le_pow_left₀ hSB (by linarith) _).trans
            (pow_le_pow_right₀ (by linarith) (by omega))
        gcongr

/-- **The Wick budget of the square**: for weights of `ℓ¹` size `S^j/j! · T`,
`wickSumSqDE ≤ (d+1)² (2d)² B (1 + 36 S B)^{2d} 2^{-(8k)²} T²`, `B = 2^k(2 + 45k²)`. -/
theorem wickSumSqDE_le {k Lr D : ℕ} (hk : 1 ≤ k) (hLr : 2 * D + 2 < Lr)
    {w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ} {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hw : ∀ j, ∑ z, |w j z| ≤ S ^ j / j.factorial * T) (d : ℕ) :
    wickSumSqDE k Lr D w d ≤
      (d + 1) ^ 2 * (2 * d) ^ 2 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) *
        (1 + 36 * S * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ (2 * d) / 2 ^ ((8 * k) ^ 2) *
        T ^ 2 := by
  have hB : (0 : ℝ) ≤ 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) := by positivity
  have hQ : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  set B : ℝ := 2 ^ k * (2 + 45 * (k : ℝ) ^ 2)
  set Q : ℝ := 2 ^ ((8 * k) ^ 2)
  have esum : ∀ {j₁ j₂ : ℕ} (f : (Fin j₁ → Fin (D + D)) → ℝ) (g : (Fin j₂ → Fin (D + D)) → ℝ)
      (W : ℝ), ∑ z₁, ∑ z₂, f z₁ * g z₂ * W = (∑ z₁, f z₁) * (∑ z₂, g z₂) * W := by
    intro j₁ j₂ f g W
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]
  unfold wickSumSqDE
  calc ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1), ∑ z₁ : Fin j₁ → Fin (D + D),
        ∑ z₂ : Fin j₂ → Fin (D + D), |w j₁ z₁| * |w j₂ z₂| * wickErrDE k Lr D (ampBoundDE k)
          (Fin.append z₁ z₂)
      ≤ ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1),
          (S ^ j₁ / j₁.factorial * T) * (S ^ j₂ / j₂.factorial * T) *
          (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
            (6 * B) ^ (j₁ + j₂)) := by
        refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => ?_
        have hW : 0 ≤ 3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
            (6 * B) ^ (j₁ + j₂) := by positivity
        calc ∑ z₁ : Fin j₁ → Fin (D + D), ∑ z₂ : Fin j₂ → Fin (D + D),
              |w j₁ z₁| * |w j₂ z₂| * wickErrDE k Lr D (ampBoundDE k) (Fin.append z₁ z₂)
            ≤ ∑ z₁ : Fin j₁ → Fin (D + D), ∑ z₂ : Fin j₂ → Fin (D + D), |w j₁ z₁| * |w j₂ z₂| *
                (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
                  (6 * B) ^ (j₁ + j₂)) :=
              Finset.sum_le_sum fun z₁ _ => Finset.sum_le_sum fun z₂ _ =>
                mul_le_mul_of_nonneg_left (wickErrDE_le' hk hLr _) (by positivity)
          _ = (∑ z₁ : Fin j₁ → Fin (D + D), |w j₁ z₁|) *
                (∑ z₂ : Fin j₂ → Fin (D + D), |w j₂ z₂|) *
                (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
                  (6 * B) ^ (j₁ + j₂)) := esum _ _ _
          _ ≤ _ := by
              have h1 := hw j₁
              have h2 := hw j₂
              have h10 : 0 ≤ ∑ z₁ : Fin j₁ → Fin (D + D), |w j₁ z₁| :=
                Finset.sum_nonneg fun _ _ => abs_nonneg _
              have h20 : 0 ≤ ∑ z₂ : Fin j₂ → Fin (D + D), |w j₂ z₂| :=
                Finset.sum_nonneg fun _ _ => abs_nonneg _
              exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h20 (h10.trans h1)) hW
    _ ≤ ∑ _j₁ ∈ Finset.range (d + 1), ∑ _j₂ ∈ Finset.range (d + 1),
          (2 * d : ℝ) ^ 2 * B * (1 + 36 * S * B) ^ (2 * d) / Q * T ^ 2 :=
        Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ =>
          wick2_term_le_DE hS hB hQ hT (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁))
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-! ### 5. The four window error terms are eventually `≤ 2^{-k}` -/

/-- `B = 2^k (2 + 45k²) ≤ 2^{3k+6}`. -/
lemma wickBDE_le (k : ℕ) : (2 : ℝ) ^ k * (2 + 45 * (k : ℝ) ^ 2) ≤ 2 ^ (3 * k + 6) := by
  have hkt : (k : ℝ) ≤ 2 ^ k := by
    have : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    exact_mod_cast this
  have ht1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hk2 : (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hkt 2
  have e : (2 : ℝ) ^ (3 * k + 6) = 64 * ((2 : ℝ) ^ k) ^ 3 := by
    rw [pow_add, pow_mul']; norm_num; ring
  rw [e]
  have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := one_le_pow₀ ht1
  have h2 : 0 ≤ (2 : ℝ) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hk2 h2, mul_le_mul_of_nonneg_left h1 h2]

/-- **The four error terms of one rank window are eventually `≤ T 2^{-k}`** (resp. `T² 2^{-k}`),
for weights of `ℓ¹` size `S^j/j! · T`, uniformly in the reference rank `L_r`, the depth `D`, the
weights and the window `(y₀, y₀ + √y]`. -/
theorem window_tiny_gen (S : ℝ) (hS : 0 ≤ S) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ (Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) (T : ℝ),
      0 ≤ T → (∀ j, ∑ z, |w j z| ≤ S ^ j / j.factorial * T) → 2 * D + 2 < Lr →
      ∀ y y₀ : ℝ, (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y₀ → y₀ ≤ 2 * y →
      refNormDE k Lr D w k * stairErrDE k k y y₀ ≤ T * (2 : ℝ) ^ (-(k : ℝ)) ∧
      refNormDE k Lr D w k ^ 2 * stairErrDE k (k + k) y y₀ ≤ T ^ 2 * (2 : ℝ) ^ (-(k : ℝ)) ∧
      wickSumDE k Lr D w k ≤ T * (2 : ℝ) ^ (-(k : ℝ)) ∧
      wickSumSqDE k Lr D w k ≤ T ^ 2 * (2 : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨k₁, hk₁⟩ := eventually_poly_geom_le (1 + 3 * S) (by positivity) 1
  obtain ⟨k₂, hk₂⟩ := eventually_poly_geom_le (1 + 18 * S) (by positivity) 3
  obtain ⟨k₃, hk₃⟩ := eventually_poly_geom_le ((1 + 36 * S) ^ 2) (by positivity) 4
  refine ⟨max 1 (max k₁ (max k₂ k₃)), fun k hk Lr D w T hT hw hLr y y₀ hy₀ hy => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨hk1, hkk₁, hkk₂, hkk₃⟩ := hk
  rw [two_rpow_neg_nat]
  have hy₀0 : 0 ≤ y₀ := le_trans (by positivity) hy₀
  have hk3 := k_le_cube k
  have hk23 := sq_le_cube hk1
  have hk12 := k_le_sq k
  have hM := MbandDE_le hk1
  have hM0 := MbandDE_nonneg k
  -- the reference norm
  have hR : refNormDE k Lr D w k ≤ 2 ^ (k * k + (32 * k ^ 2 + 3 * k + 6) * k) * T := by
    refine (refNormDE_le hLr hS hT hw k).trans ?_
    have h1 : 1 + 3 * S * MbandDE k ≤ (1 + 3 * S) * 2 ^ (32 * k ^ 2 + 3 * k + 6) := by
      have : (1 : ℝ) ≤ 2 ^ (32 * k ^ 2 + 3 * k + 6) := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 3 * S)]
    have h2 : (1 + 3 * S * MbandDE k) ^ k ≤
        (1 + 3 * S) ^ k * 2 ^ ((32 * k ^ 2 + 3 * k + 6) * k) := by
      calc _ ≤ ((1 + 3 * S) * 2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
        _ = _ := by rw [mul_pow, ← pow_mul]
    have h3 := hk₁ k hkk₁
    rw [pow_add]
    calc ((k : ℝ) + 1) * (1 + 3 * S * MbandDE k) ^ k * T
        ≤ ((k : ℝ) + 1) * ((1 + 3 * S) ^ k * 2 ^ ((32 * k ^ 2 + 3 * k + 6) * k)) * T := by
          gcongr
      _ = (((k : ℝ) + 1) ^ 1 * (1 + 3 * S) ^ k) * 2 ^ ((32 * k ^ 2 + 3 * k + 6) * k) * T := by
          ring
      _ ≤ 2 ^ (k * k) * 2 ^ ((32 * k ^ 2 + 3 * k + 6) * k) * T := by gcongr
  have hR0 := refNormDE_nonneg k Lr D w k
  -- the Wick factor `B`
  have hBb := wickBDE_le k
  have hB0 : (0 : ℝ) ≤ 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs := stairErrDE_le_pow hk1 (by omega : k ≤ 2 * k) hy₀ hy
    have hs0 := stairErrDE_nonneg k k y hy₀0
    calc refNormDE k Lr D w k * stairErrDE k k y y₀
        ≤ (2 ^ (k * k + (32 * k ^ 2 + 3 * k + 6) * k) * T) * (1 / 2 ^ (112 * k ^ 3)) :=
          mul_le_mul hR hs hs0 (by positivity)
      _ = 2 ^ (k * k + (32 * k ^ 2 + 3 * k + 6) * k) / 2 ^ (112 * k ^ 3) * T := by ring
      _ ≤ _ := pow_div_le hT (by nlinarith)
  · have hs := stairErrDE_le_pow hk1 (by omega : k + k ≤ 2 * k) hy₀ hy
    have hs0 := stairErrDE_nonneg k (k + k) y hy₀0
    have hR2 := pow_le_pow_left₀ hR0 hR 2
    calc refNormDE k Lr D w k ^ 2 * stairErrDE k (k + k) y y₀
        ≤ (2 ^ (k * k + (32 * k ^ 2 + 3 * k + 6) * k) * T) ^ 2 * (1 / 2 ^ (112 * k ^ 3)) :=
          mul_le_mul hR2 hs hs0 (by positivity)
      _ = 2 ^ (2 * (k * k + (32 * k ^ 2 + 3 * k + 6) * k)) / 2 ^ (112 * k ^ 3) * T ^ 2 := by
          rw [pow_mul']; ring
      _ ≤ _ := pow_div_le (by positivity) (by nlinarith)
  · have hW := wickSumDE_le hk1 hLr hS hT hw k
    have h1 : 1 + 18 * S * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) ≤ (1 + 18 * S) * 2 ^ (3 * k + 6) := by
      have : (1 : ℝ) ≤ 2 ^ (3 * k + 6) := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hBb (by positivity : (0 : ℝ) ≤ 18 * S)]
    have h2 : (1 + 18 * S * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ k ≤
        (1 + 18 * S) ^ k * 2 ^ ((3 * k + 6) * k) := by
      calc _ ≤ ((1 + 18 * S) * 2 ^ (3 * k + 6)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = _ := by rw [mul_pow, ← pow_mul]
    have h3 : ((k : ℝ) + 1) * (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 3 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    have h4 := hk₂ k hkk₂
    refine hW.trans ?_
    calc ((k : ℝ) + 1) * (k : ℝ) ^ 2 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) *
          (1 + 18 * S * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ k / 2 ^ ((8 * k) ^ 2) * T
        ≤ ((k : ℝ) + 1) ^ 3 * 2 ^ (3 * k + 6) *
          ((1 + 18 * S) ^ k * 2 ^ ((3 * k + 6) * k)) / 2 ^ ((8 * k) ^ 2) * T := by
          gcongr ?_ * ?_ * ?_ / _ * _
      _ = (((k : ℝ) + 1) ^ 3 * (1 + 18 * S) ^ k) *
          (2 ^ (3 * k + 6) * 2 ^ ((3 * k + 6) * k)) / 2 ^ ((8 * k) ^ 2) * T := by ring
      _ ≤ 2 ^ (k * k) * (2 ^ (3 * k + 6) * 2 ^ ((3 * k + 6) * k)) / 2 ^ ((8 * k) ^ 2) * T := by
          gcongr
      _ ≤ _ := by
          simp only [← pow_add]
          exact pow_div_le hT (by nlinarith)
  · have hW := wickSumSqDE_le hk1 hLr hS hT hw k
    have h1 : 1 + 36 * S * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) ≤ (1 + 36 * S) * 2 ^ (3 * k + 6) := by
      have : (1 : ℝ) ≤ 2 ^ (3 * k + 6) := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hBb (by positivity : (0 : ℝ) ≤ 36 * S)]
    have h2 : (1 + 36 * S * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ (2 * k) ≤
        ((1 + 36 * S) ^ 2) ^ k * 2 ^ ((3 * k + 6) * (2 * k)) := by
      calc _ ≤ ((1 + 36 * S) * 2 ^ (3 * k + 6)) ^ (2 * k) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]
    have h3 : ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ)) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 4 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * ((k : ℝ) + 1) ^ 2)]
    have h4 := hk₃ k hkk₃
    refine hW.trans ?_
    calc ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ)) ^ 2 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) *
          (1 + 36 * S * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ (2 * k) /
          2 ^ ((8 * k) ^ 2) * T ^ 2
        ≤ (4 * ((k : ℝ) + 1) ^ 4) * 2 ^ (3 * k + 6) *
          (((1 + 36 * S) ^ 2) ^ k * 2 ^ ((3 * k + 6) * (2 * k))) / 2 ^ ((8 * k) ^ 2) *
          T ^ 2 := by gcongr ?_ * ?_ * ?_ / _ * _
      _ = 2 ^ 2 * (((k : ℝ) + 1) ^ 4 * ((1 + 36 * S) ^ 2) ^ k) *
          (2 ^ (3 * k + 6) * 2 ^ ((3 * k + 6) * (2 * k))) / 2 ^ ((8 * k) ^ 2) *
          T ^ 2 := by ring
      _ ≤ 2 ^ 2 * 2 ^ (k * k) * (2 ^ (3 * k + 6) * 2 ^ ((3 * k + 6) * (2 * k))) /
          2 ^ ((8 * k) ^ 2) * T ^ 2 := by gcongr
      _ ≤ _ := by
          simp only [← pow_add]
          exact pow_div_le (by positivity) (by nlinarith)

/-- **The four error terms of one rank window are eventually `≤ T 2^{-k}`** (resp. `T² 2^{-k}`),
for weights of `ℓ¹` size `(3Σβ)^j/j! · T`. -/
theorem window_tiny_DE {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ (Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) (T : ℝ),
      0 ≤ T → (∀ j, ∑ z, |w j z| ≤ (3 * ∑ a, β a) ^ j / j.factorial * T) → 2 * D + 2 < Lr →
      ∀ y y₀ : ℝ, (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y₀ → y₀ ≤ 2 * y →
      refNormDE k Lr D w k * stairErrDE k k y y₀ ≤ T * (2 : ℝ) ^ (-(k : ℝ)) ∧
      refNormDE k Lr D w k ^ 2 * stairErrDE k (k + k) y y₀ ≤ T ^ 2 * (2 : ℝ) ^ (-(k : ℝ)) ∧
      wickSumDE k Lr D w k ≤ T * (2 : ℝ) ^ (-(k : ℝ)) ∧
      wickSumSqDE k Lr D w k ≤ T ^ 2 * (2 : ℝ) ^ (-(k : ℝ)) := by
  have hS : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  exact window_tiny_gen (3 * ∑ a, β a) (by positivity)

/-! ### 6. The cross-rank error -/

lemma pos_of_two_pow_le_rpow {Lr k : ℕ}
    (hkLr : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3)) : 1 ≤ Lr := by
  rcases Nat.eq_zero_or_pos Lr with h | h
  · exfalso
    rw [h, Nat.cast_zero, Real.zero_rpow (by norm_num)] at hkLr
    have : (0 : ℝ) < 2 ^ ((8 * k) ^ 3) := by positivity
    linarith
  · exact h

/-- **The cross-rank error is eventually `≤ |K| (1 + log₂ L_r)^{|A|} 2^{-k}`** across one rank
window (`L ≤ L_r ≤ 2L`, `L_r - L ≤ 4 L_r^{2/3}`) whose band satisfies `2^{(8k)³} ≤ L_r^{2/3}`. -/
theorem cross_tiny_DE {n : ℕ} (β : Fin n → ℝ) (KX AX : ℝ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ L Lr : ℕ, (2 : ℝ) ^ ((8 * k) ^ 3) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3) →
      L ≤ Lr → (Lr : ℝ) ≤ 2 * L → (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3) →
      crossDE β KX AX k L Lr ≤ |KX| * (1 + Real.logb 2 Lr) ^ |AX| * (2 : ℝ) ^ (-(k : ℝ)) := by
  have hS' : 0 ≤ ∑ a, |β a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  obtain ⟨k₁, hk₁⟩ := eventually_poly_geom_le (2 * (1 + ∑ a, |β a|)) (by positivity) 1
  refine ⟨max 1 k₁, fun k hk L Lr hkLr hLLr _hLr2 hLLr4 => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨hk1, hkk₁⟩ := hk
  rw [two_rpow_neg_nat]
  have hLr0 : 0 < Lr := pos_of_two_pow_le_rpow hkLr
  have hk3 := k_le_cube k
  have hk23 := sq_le_cube hk1
  have hk12 := k_le_sq k
  have hM := MbandDE_le hk1
  have hM0 := MbandDE_nonneg k
  have hMb1 : (1 : ℝ) ≤ 2 ^ (32 * k ^ 2 + 3 * k + 6) := one_le_pow₀ (by norm_num)
  have hu0 := logb_nat_nonneg Lr
  have hZ0 : 0 ≤ |KX| * (1 + Real.logb 2 Lr) ^ |AX| :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hKA : KX * (1 + Real.logb 2 Lr) ^ AX ≤ |KX| * (1 + Real.logb 2 Lr) ^ |AX| := by
    have h0 : 0 ≤ (1 + Real.logb 2 Lr) ^ AX := Real.rpow_nonneg (by linarith) _
    calc KX * (1 + Real.logb 2 Lr) ^ AX ≤ |KX| * (1 + Real.logb 2 Lr) ^ AX :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |KX| * (1 + Real.logb 2 Lr) ^ |AX| :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self _)) (abs_nonneg _)
  have hρ := rho_quarter_le hLLr hLr0 hkLr hLLr4
  have hρ0 : 0 ≤ (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
  -- the geometric sum
  have hbase : (1 + ∑ b, |β b|) * (2 * MbandDE k) ≤
      2 * (1 + ∑ b, |β b|) * 2 ^ (32 * k ^ 2 + 3 * k + 6) := by
    nlinarith [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 2 * (1 + ∑ b, |β b|))]
  have hterm : ∀ j ∈ Finset.range (k + 1), ((1 + ∑ b, |β b|) * (2 * MbandDE k)) ^ j ≤
      (2 * (1 + ∑ b, |β b|)) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hbase j).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) hMb1) hjk)
  have hsum : ∑ j ∈ Finset.range (k + 1), ((1 + ∑ b, |β b|) * (2 * MbandDE k)) ^ j ≤
      ((k : ℝ) + 1) * ((2 * (1 + ∑ b, |β b|)) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k) := by
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range (k + 1), ((1 + ∑ b, |β b|) * (2 * MbandDE k)) ^ j :=
    Finset.sum_nonneg fun j _ => by positivity
  have h4 := hk₁ k hkk₁
  unfold crossDE
  calc KX * (1 + Real.logb 2 Lr) ^ AX * (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) *
        ∑ j ∈ Finset.range (k + 1), ((1 + ∑ b, |β b|) * (2 * MbandDE k)) ^ j
      = (KX * (1 + Real.logb 2 Lr) ^ AX) * ((|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) *
        ∑ j ∈ Finset.range (k + 1), ((1 + ∑ b, |β b|) * (2 * MbandDE k)) ^ j) := by ring
    _ ≤ (|KX| * (1 + Real.logb 2 Lr) ^ |AX|) * ((2 / 2 ^ (64 * k ^ 3)) *
        (((k : ℝ) + 1) * ((2 * (1 + ∑ b, |β b|)) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k))) :=
        mul_le_mul hKA (mul_le_mul hρ hsum hsum0 (by positivity)) (mul_nonneg hρ0 hsum0) hZ0
    _ = 2 * ((((k : ℝ) + 1) ^ 1 * (2 * (1 + ∑ b, |β b|)) ^ k) *
          (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k) / 2 ^ (64 * k ^ 3) *
          (|KX| * (1 + Real.logb 2 Lr) ^ |AX|) := by ring
    _ ≤ 2 * (2 ^ (k * k) * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k) / 2 ^ (64 * k ^ 3) *
          (|KX| * (1 + Real.logb 2 Lr) ^ |AX|) := by gcongr
    _ ≤ _ := by
        rw [← pow_mul, ← pow_add, ← pow_succ']
        exact pow_div_le hZ0 (by nlinarith)

/-! ### 7. The Lipschitz error of the reference depth vectors -/

/-- `lipDE ≤ (k+1)(1 + 3Σβ)(1 + 3Σβ · 2 MbandDE k)^k T`. -/
lemma lipDE_le {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ a, 0 < β a) (k Lr : ℕ) :
    lipDE β k Lr ≤ (k + 1) * (1 + 3 * ∑ a, β a) *
      (1 + 3 * (∑ a, β a) * (2 * MbandDE k)) ^ k * traceBound β Lr := by
  have hS0 : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  have hS : 0 ≤ 3 * ∑ a, β a := by positivity
  have hM : 0 ≤ 2 * MbandDE k := by have := MbandDE_nonneg k; linarith
  have hT := traceBound_nonneg hβ Lr
  unfold lipDE
  rw [Finset.sum_mul]
  calc ∑ j ∈ Finset.range (k + 1),
        (3 * ∑ a, β a) ^ j / j.factorial * j * (2 * MbandDE k) ^ (j - 1) * traceBound β Lr
      = ∑ j ∈ Finset.range (k + 1), (3 * ∑ a, β a) ^ j / j.factorial * traceBound β Lr *
          (j * (2 * MbandDE k) ^ (j - 1)) :=
        Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ _j ∈ Finset.range (k + 1), (1 + 3 * ∑ a, β a) *
          (1 + (3 * ∑ a, β a) * (2 * MbandDE k)) ^ k * traceBound β Lr :=
        Finset.sum_le_sum fun j hj =>
          lip_term_le hS hM hT (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **The depth-vector error at the corner depth**: for `L ≤ L_r ≤ 2L`, `L_r - L ≤ 4 L_r^{2/3}`,
`siteErrDE ≤ 8192 · 2^k MbandDE k (1 + |κ_β|)(1 + log₂ L_r)³ / L_r^{1/3}`. -/
lemma siteErrDE_cornerDepth_le {n : ℕ} (β : Fin n → ℝ) {L Lr k : ℕ} (hLLr : L ≤ Lr)
    (hLr1 : 1 ≤ Lr) (hLr2 : (Lr : ℝ) ≤ 2 * L)
    (hLLr4 : (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3)) :
    siteErrDE k Lr (cornerDepth β Lr) L ≤
      8192 * 2 ^ k * MbandDE k * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) /
        (Lr : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨hc2, hc3⟩ := cbrt_pow Lr
  obtain ⟨-, hcL3⟩ := cbrt_pow L
  have hu0 := logb_nat_nonneg Lr
  have hκ0 := depthConst_nonneg β
  set c := (Lr : ℝ) ^ ((1 : ℝ) / 3) with hc_def
  set cL := (L : ℝ) ^ ((1 : ℝ) / 3) with hcL_def
  set u := Real.logb 2 Lr
  set κ := depthConst β
  have hLr : (1 : ℝ) ≤ Lr := by exact_mod_cast hLr1
  have hL0 : (0 : ℝ) < L := by linarith
  have hc1 : 1 ≤ c := Real.one_le_rpow hLr (by norm_num)
  have hc0 : 0 < c := by linarith
  have hM0 := MbandDE_nonneg k
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  -- the depth
  have hD : ((cornerDepth β Lr : ℕ) : ℝ) + 1 ≤ 5 * ((1 + |κ|) * (1 + u) ^ 3 * c) := by
    have hx : 0 ≤ κ * (1 + u) ^ 3 * c := by positivity
    have hceil := Nat.ceil_lt_add_one hx
    have hu3 : 1 ≤ (1 + u) ^ 3 := one_le_pow₀ (by linarith)
    have h1 : 1 ≤ (1 + u) ^ 3 * c := one_le_mul_of_one_le_of_one_le hu3 hc1
    have h2 : 0 ≤ κ * ((1 + u) ^ 3 * c) := mul_nonneg hκ0 (by linarith)
    show (((2 * ⌈κ * (1 + u) ^ 3 * c⌉₊ : ℕ)) : ℝ) + 1 ≤ _
    push_cast
    rw [abs_of_nonneg hκ0]
    have e : κ * (1 + u) ^ 3 * c = κ * ((1 + u) ^ 3 * c) := by ring
    rw [e] at hceil ⊢
    have e2 : 5 * ((1 + κ) * (1 + u) ^ 3 * c) =
        5 * ((1 + u) ^ 3 * c) + 5 * (κ * ((1 + u) ^ 3 * c)) := by
      ring
    rw [e2]
    linarith
  -- the rank distance
  have hLL : |(L : ℝ) - Lr| ≤ 4 * c ^ 2 := by
    have : (L : ℝ) ≤ Lr := by exact_mod_cast hLLr
    rw [abs_sub_comm, abs_of_nonneg (by linarith), hc2]
    exact hLLr4
  -- the bracket
  have hcL : c / 2 ≤ cL := by
    apply LatticePrune.le_of_pow_three_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [hcL3, div_pow, hc3]; linarith
  have hb1 : 24 * MbandDE k / (L : ℝ) ^ 2 ≤ 96 * MbandDE k / c ^ 4 := by
    have hL2 : c ^ 4 / 4 ≤ (L : ℝ) ^ 2 := by
      have h3 : c ^ 3 / 2 ≤ (L : ℝ) := by rw [hc3]; linarith
      have h6 : c ^ 4 ≤ c ^ 6 := pow_le_pow_right₀ hc1 (by norm_num)
      have := pow_le_pow_left₀ (by positivity) h3 2
      nlinarith
    calc 24 * MbandDE k / (L : ℝ) ^ 2 ≤ 24 * MbandDE k / (c ^ 4 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL2
      _ = 96 * MbandDE k / c ^ 4 := by field_simp; ring
  have hb2 : (L : ℝ) ^ (-(4 : ℝ) / 3) ≤ 16 / c ^ 4 := by
    rw [show (-(4 : ℝ) / 3) = -((1 : ℝ) / 3 * ((4 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hL0.le, Real.rpow_mul hL0.le, Real.rpow_natCast]
    calc (cL ^ 4)⁻¹ ≤ ((c / 2) ^ 4)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hcL 4)
      _ = 16 / c ^ 4 := by rw [div_pow]; field_simp; norm_num
  have hrp0 : 0 ≤ (L : ℝ) ^ (-(4 : ℝ) / 3) := Real.rpow_nonneg hL0.le _
  have hbr : 24 * MbandDE k / (L : ℝ) ^ 2 + 18 * 2 ^ k * MbandDE k * (L : ℝ) ^ (-(4 : ℝ) / 3) ≤
      384 * 2 ^ k * MbandDE k / c ^ 4 := by
    have t2 : 18 * 2 ^ k * MbandDE k * (L : ℝ) ^ (-(4 : ℝ) / 3) ≤
        18 * 2 ^ k * MbandDE k * (16 / c ^ 4) :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    have e : 384 * 2 ^ k * MbandDE k / c ^ 4 =
        96 * MbandDE k / c ^ 4 * 2 ^ k + 18 * 2 ^ k * MbandDE k * (16 / c ^ 4) := by
      field_simp; ring
    have t1 : 96 * MbandDE k / c ^ 4 ≤ 96 * MbandDE k / c ^ 4 * 2 ^ k :=
      le_mul_of_one_le_right (by positivity) h2k
    linarith
  have hbr0 : 0 ≤ 24 * MbandDE k / (L : ℝ) ^ 2 +
      18 * 2 ^ k * MbandDE k * (L : ℝ) ^ (-(4 : ℝ) / 3) := by
    positivity
  unfold siteErrDE
  calc (((cornerDepth β Lr : ℕ) : ℝ) + 1) * |(L : ℝ) - Lr| *
        (24 * MbandDE k / (L : ℝ) ^ 2 + 18 * 2 ^ k * MbandDE k * (L : ℝ) ^ (-(4 : ℝ) / 3))
      ≤ (5 * ((1 + |κ|) * (1 + u) ^ 3 * c)) * (4 * c ^ 2) * (384 * 2 ^ k * MbandDE k / c ^ 4) :=
        mul_le_mul (mul_le_mul hD hLL (abs_nonneg _) (by positivity)) hbr hbr0 (by positivity)
    _ = 7680 * 2 ^ k * MbandDE k * ((1 + |κ|) * (1 + u) ^ 3) / c := by field_simp; ring
    _ ≤ 8192 * 2 ^ k * MbandDE k * ((1 + |κ|) * (1 + u) ^ 3) / c := by gcongr; norm_num

/-- **The Lipschitz error of the reference depth vectors is eventually
`≤ T (1 + |κ_β|)(1 + log₂ L_r)³ 2^{-k}`** across one rank window. -/
theorem lip_tiny_DE {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ L Lr : ℕ, (2 : ℝ) ^ 512 ≤ Lr →
      (2 : ℝ) ^ ((8 * k) ^ 3) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3) → L ≤ Lr → (Lr : ℝ) ≤ 2 * L →
      (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3) →
      lipDE β k Lr * siteErrDE k Lr (cornerDepth β Lr) L ≤
        traceBound β Lr * (1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3 *
          (2 : ℝ) ^ (-(k : ℝ)) := by
  have hS : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  obtain ⟨k₁, hk₁⟩ :=
    eventually_poly_geom_le ((1 + 3 * ∑ a, β a) * (1 + 6 * ∑ a, β a)) (by positivity) 1
  refine ⟨max 1 k₁, fun k hk L Lr hL hkLr hLLr hLr2 hLLr4 => ?_⟩
  clear hL
  simp only [max_le_iff] at hk
  obtain ⟨hk1, hkk₁⟩ := hk
  rw [two_rpow_neg_nat]
  have hLr1 : 1 ≤ Lr := pos_of_two_pow_le_rpow hkLr
  have hk3 := k_le_cube k
  have hk23 := sq_le_cube hk1
  have hk12 := k_le_sq k
  have hk13 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hM := MbandDE_le hk1
  have hM0 := MbandDE_nonneg k
  have hu0 := logb_nat_nonneg Lr
  have hT := traceBound_nonneg hβ Lr
  have hc := window_cbrt_ge hkLr
  have hLip := lipDE_le hβ k Lr
  have hsite := siteErrDE_cornerDepth_le β (k := k) hLLr hLr1 hLr2 hLLr4
  have hL0 : (0 : ℝ) < L := by
    have h1 : (1 : ℝ) ≤ Lr := by exact_mod_cast hLr1
    linarith only [h1, hLr2]
  have hsite0 : 0 ≤ siteErrDE k Lr (cornerDepth β Lr) L := by
    unfold siteErrDE
    have := Real.rpow_nonneg hL0.le (-(4 : ℝ) / 3)
    positivity
  have hW0 : 0 ≤ (1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3 := by
    have := abs_nonneg (depthConst β)
    have : 0 ≤ 1 + Real.logb 2 Lr := by linarith
    positivity
  have hTW : 0 ≤ traceBound β Lr * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) :=
    mul_nonneg hT hW0
  have h1 : 1 + 3 * (∑ a, β a) * (2 * MbandDE k) ≤
      (1 + 6 * ∑ a, β a) * 2 ^ (32 * k ^ 2 + 3 * k + 6) := by
    have : (1 : ℝ) ≤ 2 ^ (32 * k ^ 2 + 3 * k + 6) := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 6 * ∑ a, β a)]
  have h2 : (1 + 3 * (∑ a, β a) * (2 * MbandDE k)) ^ k ≤
      (1 + 6 * ∑ a, β a) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 k
  have h3 : 1 + 3 * ∑ a, β a ≤ (1 + 3 * ∑ a, β a) ^ k := le_self_pow₀ (by linarith) (by omega)
  have h4 := hk₁ k hkk₁
  calc lipDE β k Lr * siteErrDE k Lr (cornerDepth β Lr) L
      ≤ ((k + 1) * (1 + 3 * ∑ a, β a) * (1 + 3 * (∑ a, β a) * (2 * MbandDE k)) ^ k *
            traceBound β Lr) *
          (8192 * 2 ^ k * MbandDE k * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) /
            (Lr : ℝ) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul hLip hsite hsite0 (by positivity)
    _ ≤ ((k + 1) * (1 + 3 * ∑ a, β a) ^ k *
            ((1 + 6 * ∑ a, β a) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k) * traceBound β Lr) *
          (8192 * 2 ^ k * 2 ^ (32 * k ^ 2 + 3 * k + 6) *
            ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) / (Lr : ℝ) ^ ((1 : ℝ) / 3)) := by
        gcongr
    _ = 2 ^ 13 * 2 ^ k * ((((k : ℝ) + 1) ^ 1 *
            ((1 + 3 * ∑ a, β a) * (1 + 6 * ∑ a, β a)) ^ k)) *
          (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k * 2 ^ (32 * k ^ 2 + 3 * k + 6) /
          (Lr : ℝ) ^ ((1 : ℝ) / 3) *
          (traceBound β Lr * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3)) := by
        rw [mul_pow]; ring
    _ ≤ 2 ^ 13 * 2 ^ k * 2 ^ (k * k) *
          (2 ^ (32 * k ^ 2 + 3 * k + 6)) ^ k * 2 ^ (32 * k ^ 2 + 3 * k + 6) /
          2 ^ (256 * k ^ 3) *
          (traceBound β Lr * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3)) := by
        gcongr
    _ ≤ traceBound β Lr * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) * (1 / 2 ^ k) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        exact pow_div_le hTW (by nlinarith)
    _ = _ := by ring

end MellinAveraging.TridiagDE

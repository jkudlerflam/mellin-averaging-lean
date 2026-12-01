import Mathlib
import MellinAveraging.WhiteNoiseLimit.CornerWindow

/-!
# The numerical error bounds of one rank window of the deterministic corner (§4.2)

The error terms of `CornerWindow` (`refNorm · stairErr`, `wickSum`, `wickSumSq`) and of
`CornerLocalize` (`eLoc`, `crossErr`) for the reference weights `refWeights β L_r D` are made
explicit and shown to be `≤ poly(log₂ L_r) · 2^{-k}` for all large bands `k`.

* `Mband_le_sharp`: `Mband k ≤ 2^{32k² + 3k + 5}` (the amplitudes are `≈ 2^{-32k²}`, not `≤ 2^k`);
  `Λband_le_sharp`: `Λband k ≤ 2^k Mband k`.
* `traceBound`, `sum_abs_refWeights_le`: `Σ_z |w_j(z)| ≤ (Σβ)^j/j! · Π_a 6 (1+1/β_a)^{3/2}
  (1 + log₂ L)^{5/2}` (`cornerWeights_spec`, `free_trace_paperTau` at `2β`, `freeE_poly`).
* `refNorm_le`, `sitePolyLip_refWeights_le`: `(d+1)(1 + 3 Σβ Mband)^d T`.
* `stairErr_le`: `stairErr ≤ 2^{-120k³}` for `y₀ ≥ 2^{(8k)³}`, `d ≤ 2k`.
* `wickSum_le`, `wickSumSq_le`: explicit, `≈ 2^{O(k²)} 2^{-64k²}`.
* **`window_tiny`**: the four window error terms are `≤ T 2^{-k}` (resp. `T² 2^{-k}`) for `k ≥ k₀(β)`.
* **`eLoc_cornerDepth_le`**: the localization error at the corner depth is `≤ 2^{-k}`.
* **`crossErr_tiny`**: the cross-rank error is `≤ (|K| (1+u)^{|A|} + T (1+|κ_β|)(1+u)³) 2^{-k}`.
-/

open Finset

noncomputable section

namespace MellinAveraging.WhiteNoiseLimit.CornerModel

open MellinAveraging.CornerPhase MellinAveraging.CornerLocalize
  MellinAveraging.WhiteNoiseLimit.CornerInputs

/-! ### Elementary helpers -/

lemma two_pow_mono {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  pow_le_pow_right₀ (by norm_num) h

lemma two_rpow_neg_nat (m : ℕ) : (2 : ℝ) ^ (-(m : ℝ)) = 1 / 2 ^ m := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]

lemma logb_nat_nonneg (L : ℕ) : 0 ≤ Real.logb 2 L := by
  rcases Nat.eq_zero_or_pos L with h | h
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

/-- **Polynomial times geometric is eventually below `2^{k²}`**: `(k+1)^e C^k ≤ 2^{k·k}` for all
large `k`. -/
lemma eventually_poly_geom_le (C : ℝ) (hC : 0 ≤ C) (e : ℕ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ((k : ℝ) + 1) ^ e * C ^ k ≤ 2 ^ (k * k) := by
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (2 ^ e * C) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k₀, fun k hk => ?_⟩
  have h1 : (k : ℝ) + 1 ≤ 2 ^ k := by
    have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ e * C ≤ 2 ^ k := hk₀.le.trans (two_pow_mono hk)
  have h3 : 0 ≤ (2 : ℝ) ^ e * C := by positivity
  calc ((k : ℝ) + 1) ^ e * C ^ k ≤ ((2 : ℝ) ^ k) ^ e * C ^ k := by gcongr
    _ = ((2 : ℝ) ^ e * C) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k e]
    _ ≤ ((2 : ℝ) ^ k) ^ k := by gcongr
    _ = 2 ^ (k * k) := by rw [← pow_mul]

lemma k_le_cube (k : ℕ) : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k

lemma sq_le_cube {k : ℕ} (hk : 1 ≤ k) : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)

lemma k_le_sq (k : ℕ) : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k

/-! ### 1. The sharp amplitude sums -/

lemma amp_mul_le {k : ℕ} (hk : 1 ≤ k) (p : PrimeNoise.primeWindow k) :
    PrimeNoise.amp (2 ^ k) p * 2 ^ (32 * k ^ 2) ≤ 2 ^ (2 * k + 4) := by
  have ha := amp_sq_le_paper hk p
  have h0 : 0 ≤ PrimeNoise.amp (2 ^ k) p := Real.sqrt_nonneg _
  have ht1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hkt : (k : ℝ) ≤ 2 ^ k := by
    have : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hQ : (2 : ℝ) ^ ((8 * k) ^ 2) = (2 ^ (32 * k ^ 2)) ^ 2 := by
    rw [← pow_mul]; ring_nf
  have hR : (2 : ℝ) ^ (2 * k + 4) = 16 * ((2 : ℝ) ^ k) ^ 2 := by
    rw [pow_add, pow_mul']; norm_num; ring
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, ← hQ, hR]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hQ2 : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  have hX0 : (0 : ℝ) ≤ 2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) := by positivity
  have h1 : PrimeNoise.amp (2 ^ k) p ^ 2 * 2 ^ ((8 * k) ^ 2) ≤
      2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) := by
    have h2 : 2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) ≤
        2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) / 2 ^ ((8 * k) ^ 2) :=
      div_le_div_of_nonneg_left hX0 hQ2 (le_mul_of_one_le_left hQ2.le hpi)
    exact (le_div_iff₀ hQ2).mp (ha.trans h2)
  have hk2 : (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hk0 hkt 2
  have : 2 * 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) ≤ (16 * ((2 : ℝ) ^ k) ^ 2) ^ 2 := by
    have ht2 : 1 ≤ ((2 : ℝ) ^ k) ^ 2 := one_le_pow₀ ht1
    nlinarith [mul_le_mul_of_nonneg_left hk2 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ k)]
  linarith

/-- **The sharp amplitude sum**: `Mband k ≤ 2^{32k² + 3k + 5}`. -/
theorem Mband_le_sharp {k : ℕ} (hk : 1 ≤ k) : Mband k ≤ 2 ^ (32 * k ^ 2 + 3 * k + 5) := by
  have hQ0 : (0 : ℝ) < 2 ^ (32 * k ^ 2) := by positivity
  have h1 : Mband k * 2 ^ (32 * k ^ 2) ≤ 3 * 2 ^ ((8 * k) ^ 2) * 2 ^ (2 * k + 4) := by
    unfold Mband
    rw [Finset.sum_mul]
    calc ∑ p ∈ PrimeNoise.primeWindow k, PrimeNoise.amp (2 ^ k) p * 2 ^ (32 * k ^ 2)
        ≤ ∑ _p ∈ PrimeNoise.primeWindow k, (2 : ℝ) ^ (2 * k + 4) :=
          Finset.sum_le_sum fun p hp => amp_mul_le hk ⟨p, hp⟩
      _ = (PrimeNoise.primeWindow k).card * (2 : ℝ) ^ (2 * k + 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * 2 ^ ((8 * k) ^ 2) * 2 ^ (2 * k + 4) :=
          mul_le_mul_of_nonneg_right (card_primeWindow_le k) (by positivity)
  have hQ : (2 : ℝ) ^ ((8 * k) ^ 2) = 2 ^ (32 * k ^ 2) * 2 ^ (32 * k ^ 2) := by
    rw [← pow_add]; ring_nf
  have e : (2 : ℝ) ^ (32 * k ^ 2 + 3 * k + 5) = 2 ^ (32 * k ^ 2) * 2 ^ (2 * k + 4) * 2 ^ (k + 1) := by
    rw [← pow_add, ← pow_add]; ring_nf
  have hk1 : (4 : ℝ) ≤ 2 ^ (k + 1) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := two_pow_mono (by omega)
  rw [hQ] at h1
  have h2 : Mband k ≤ 3 * 2 ^ (32 * k ^ 2) * 2 ^ (2 * k + 4) := by
    have : Mband k * 2 ^ (32 * k ^ 2) ≤ (3 * 2 ^ (32 * k ^ 2) * 2 ^ (2 * k + 4)) * 2 ^ (32 * k ^ 2) := by
      linarith
    exact le_of_mul_le_mul_right this hQ0
  rw [e]
  have h3 : (0 : ℝ) ≤ 2 ^ (32 * k ^ 2) * 2 ^ (2 * k + 4) := by positivity
  nlinarith

/-- `Λband k ≤ 2^k Mband k` (`|ω_p| ≤ 2^k`). -/
theorem Λband_le_sharp (k : ℕ) : Λband k ≤ 2 ^ k * Mband k := by
  unfold Λband Mband
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [mul_comm ((2 : ℝ) ^ k)]
  exact mul_le_mul_of_nonneg_left (abs_omega_le hp) (Real.sqrt_nonneg _)

/-! ### 2. The trace bound and the `ℓ¹` norm of the reference weights -/

/-- The free-trace factor `T = Π_a 6 (1 + 1/β_a)^{3/2} (1 + log₂ L)^{5/2}`. -/
def traceBound {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℝ :=
  ∏ a, 6 * ((1 + 1 / β a) * Real.sqrt (1 + 1 / β a)) * (1 + Real.logb 2 L) ^ ((5 : ℝ) / 2)

lemma traceBound_nonneg {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ a, 0 < β a) (L : ℕ) :
    0 ≤ traceBound β L := by
  unfold traceBound
  refine Finset.prod_nonneg fun a _ => ?_
  have := hβ a
  have := logb_nat_nonneg L
  positivity

open Matrix NormedSpace in
/-- **The `ℓ¹` norm of the reference weights**:
`Σ_z |w_j(z)| ≤ (Σ_a β_a)^j / j! · T`. -/
theorem sum_abs_refWeights_le {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ a, 0 < β a) {L : ℕ}
    (hL : (2 : ℝ) ^ 512 ≤ L)
    (hcond : ∀ a, 4 * (freeE (2 * β a) L + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3)) (D j : ℕ) :
    ∑ z : Fin j → Fin D, |refWeights β L D j z| ≤
      (∑ a, β a) ^ j / j.factorial * traceBound β L := by
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ L := le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) hL
    exact_mod_cast this
  have hspec := (cornerWeights_spec β (fun a => (hβ a).le) (by omega : 0 < L)).1 j
  refine (sum_abs_depthWeights_le _ D j).trans (hspec.trans ?_)
  have hτ0 : 0 ≤ ∑ a, EdgeBounds.paperTau (β a) L :=
    Finset.sum_nonneg fun a _ => paperTau_nonneg (hβ a).le L
  have hτ : ∑ a, EdgeBounds.paperTau (β a) L ≤ ∑ a, β a :=
    Finset.sum_le_sum fun a _ => paperTau_le_self (hβ a).le hL
  have htr : ∀ a, trace (exp ((-(EdgeBounds.paperTau (β a) L)) • paperEdgeOp L)) ≤
      6 * ((1 + 1 / β a) * Real.sqrt (1 + 1 / β a)) * (1 + Real.logb 2 L) ^ ((5 : ℝ) / 2) := by
    intro a
    have hb : 0 < 2 * β a := by linarith [hβ a]
    have e : EdgeBounds.paperTau (β a) L = EdgeBounds.paperTau (2 * β a) L / 2 := by
      unfold EdgeBounds.paperTau; ring
    rw [e]
    refine (free_trace_paperTau hb hL2 (hcond a)).trans ?_
    have h := freeE_poly hb (L := L) (by omega)
    rwa [show 2 / (2 * β a) = 1 / β a by field_simp] at h
  unfold traceBound
  refine mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hτ0 hτ j) (by positivity))
    (Finset.prod_le_prod₀ (fun a _ => (trace_exp_paper_pos L (by omega) _).le)
      fun a _ => htr a)
    (Finset.prod_nonneg fun a _ => (trace_exp_paper_pos L (by omega) _).le)
    (div_nonneg (pow_nonneg (hτ0.trans hτ) _) (by positivity))

/-! ### 3. The `ℓ¹` norm and the Lipschitz constant of the reference site polynomial -/

lemma term_le {S M T : ℝ} (hS : 0 ≤ S) (hM : 0 ≤ M) (hT : 0 ≤ T) {j d : ℕ} (hj : j ≤ d) :
    S ^ j / j.factorial * T * M ^ j ≤ (1 + S * M) ^ d * T := by
  have hf : (1 : ℝ) ≤ j.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos j)
  have hSM : 0 ≤ S * M := mul_nonneg hS hM
  have h1 : S ^ j / j.factorial * M ^ j ≤ (S * M) ^ j := by
    rw [mul_pow, div_mul_eq_mul_div]
    exact div_le_self (by positivity) hf
  have h2 : (S * M) ^ j ≤ (1 + S * M) ^ d :=
    (pow_le_pow_left₀ hSM (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
  calc S ^ j / j.factorial * T * M ^ j = (S ^ j / j.factorial * M ^ j) * T := by ring
    _ ≤ (1 + S * M) ^ d * T := mul_le_mul_of_nonneg_right (h1.trans h2) hT

lemma lip_term_le {S M T : ℝ} (hS : 0 ≤ S) (hM : 0 ≤ M) (hT : 0 ≤ T) {j d : ℕ} (hj : j ≤ d) :
    S ^ j / j.factorial * T * (j * M ^ (j - 1)) ≤ (1 + S) * (1 + S * M) ^ d * T := by
  have hSM : 0 ≤ S * M := mul_nonneg hS hM
  have hR : 0 ≤ (1 + S) * (1 + S * M) ^ d * T := by positivity
  rcases j with _ | i
  · simpa using hR
  · have hf : ((i : ℝ) + 1) / ((i + 1).factorial : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Nat.self_le_factorial (i + 1)
      exact_mod_cast this
    have hf0 : 0 ≤ ((i : ℝ) + 1) / ((i + 1).factorial : ℝ) := by positivity
    have h1 : S * (S * M) ^ i ≤ (1 + S) * (1 + S * M) ^ d :=
      mul_le_mul (by linarith) ((pow_le_pow_left₀ hSM (by linarith) i).trans
        (pow_le_pow_right₀ (by linarith) (by omega))) (by positivity) (by positivity)
    calc S ^ (i + 1) / ((i + 1).factorial : ℝ) * T * (((i + 1 : ℕ) : ℝ) * M ^ (i + 1 - 1))
        = (((i : ℝ) + 1) / ((i + 1).factorial : ℝ)) * (S * (S * M) ^ i) * T := by
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
      _ ≤ 1 * ((1 + S) * (1 + S * M) ^ d) * T := by gcongr
      _ = _ := by ring

lemma prod_refPref_amp_le (k Lr D : ℕ) (hD : 2 * D ≤ Lr) {j : ℕ} (z : Fin j → Fin D) :
    ∏ r, ∑ p : PrimeNoise.primeWindow k, |refPref Lr (z r) * PrimeNoise.amp (2 ^ k) p| ≤
      (3 * Mband k) ^ j := by
  have hM := Mband_nonneg k
  calc ∏ r, ∑ p : PrimeNoise.primeWindow k, |refPref Lr (z r) * PrimeNoise.amp (2 ^ k) p|
      ≤ ∏ _r : Fin j, 3 * Mband k := by
        refine Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun p _ => abs_nonneg _)
          fun r _ => ?_
        obtain ⟨h0, h3⟩ := refPref_le_three (Lr := Lr) (dd := z r)
          (by have := (z r).isLt; omega)
        calc ∑ p : PrimeNoise.primeWindow k, |refPref Lr (z r) * PrimeNoise.amp (2 ^ k) p|
            = refPref Lr (z r) * Mband k := by
              unfold Mband
              rw [← Finset.sum_coe_sort (PrimeNoise.primeWindow k), Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [abs_mul, abs_of_nonneg h0,
                abs_of_nonneg (show 0 ≤ PrimeNoise.amp (2 ^ k) (p : ℕ) from Real.sqrt_nonneg _)]
          _ ≤ 3 * Mband k := mul_le_mul_of_nonneg_right h3 hM
    _ = (3 * Mband k) ^ j := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma refNorm_nonneg (k Lr D : ℕ) (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) :
    0 ≤ refNorm k Lr D w d := by
  unfold refNorm
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun z _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun r _ => Finset.sum_nonneg fun p _ => abs_nonneg _)

/-- **The `ℓ¹` norm of the reference site polynomial**:
`refNorm ≤ (d+1)(1 + 3 Σβ Mband k)^d T`. -/
theorem refNorm_le {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ a, 0 < β a) {Lr : ℕ}
    (hL : (2 : ℝ) ^ 512 ≤ Lr)
    (hcond : ∀ a, 4 * (freeE (2 * β a) Lr + 1) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3))
    {D : ℕ} (hD : 2 * D ≤ Lr) (k d : ℕ) :
    refNorm k Lr D (refWeights β Lr D) d ≤
      (d + 1) * (1 + 3 * (∑ a, β a) * Mband k) ^ d * traceBound β Lr := by
  have hS : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  have hM : 0 ≤ 3 * Mband k := by have := Mband_nonneg k; linarith
  have hT := traceBound_nonneg hβ Lr
  unfold refNorm
  calc ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin D, |refWeights β Lr D j z| *
        ∏ r, ∑ p : PrimeNoise.primeWindow k, |refPref Lr (z r) * PrimeNoise.amp (2 ^ k) p|
      ≤ ∑ j ∈ Finset.range (d + 1),
          (∑ z : Fin j → Fin D, |refWeights β Lr D j z|) * (3 * Mband k) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (prod_refPref_amp_le k Lr D hD z) (abs_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (d + 1),
          (∑ a, β a) ^ j / j.factorial * traceBound β Lr * (3 * Mband k) ^ j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (sum_abs_refWeights_le hβ hL hcond D j) (pow_nonneg hM j)
    _ ≤ ∑ _j ∈ Finset.range (d + 1), (1 + (∑ a, β a) * (3 * Mband k)) ^ d * traceBound β Lr :=
        Finset.sum_le_sum fun j hj =>
          term_le hS hM hT (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (d + 1) * (1 + 3 * (∑ a, β a) * Mband k) ^ d * traceBound β Lr := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- **The Lipschitz constant of the reference site polynomial** on `|a_i| ≤ 3 Mband k`:
`sitePolyLip ≤ (d+1)(1 + Σβ)(1 + 3 Σβ Mband k)^d T`. -/
theorem sitePolyLip_refWeights_le {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ a, 0 < β a) {Lr : ℕ}
    (hL : (2 : ℝ) ^ 512 ≤ Lr)
    (hcond : ∀ a, 4 * (freeE (2 * β a) Lr + 1) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3)) (D k d : ℕ) :
    sitePolyLip (refWeights β Lr D) d (3 * Mband k) ≤
      (d + 1) * (1 + ∑ a, β a) * (1 + 3 * (∑ a, β a) * Mband k) ^ d * traceBound β Lr := by
  have hS : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  have hM : 0 ≤ 3 * Mband k := by have := Mband_nonneg k; linarith
  have hT := traceBound_nonneg hβ Lr
  unfold sitePolyLip
  calc ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin D,
        |refWeights β Lr D j z| * (j * (3 * Mband k) ^ (j - 1))
      = ∑ j ∈ Finset.range (d + 1), (∑ z : Fin j → Fin D, |refWeights β Lr D j z|) *
          (j * (3 * Mband k) ^ (j - 1)) :=
        Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ ≤ ∑ j ∈ Finset.range (d + 1),
          (∑ a, β a) ^ j / j.factorial * traceBound β Lr * (j * (3 * Mband k) ^ (j - 1)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (sum_abs_refWeights_le hβ hL hcond D j) (by positivity)
    _ ≤ ∑ _j ∈ Finset.range (d + 1),
          (1 + ∑ a, β a) * (1 + (∑ a, β a) * (3 * Mband k)) ^ d * traceBound β Lr :=
        Finset.sum_le_sum fun j hj =>
          lip_term_le hS hM hT (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-! ### 4. The staircase error -/

lemma stairErr_nonneg (k d : ℕ) (y : ℝ) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) : 0 ≤ stairErr k d y y₀ := by
  unfold stairErr
  have : 0 ≤ (2 * y₀ / 3) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  positivity

/-- **The staircase error, power form**: `stairErr ≤ 2^{-120k³}` for `y₀ ≥ 2^{(8k)³}`, `y ≥ y₀/2`,
`d ≤ 2k`. -/
theorem stairErr_le_pow {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 * k) {y y₀ : ℝ}
    (hy₀ : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y₀) (hy : y₀ ≤ 2 * y) :
    stairErr k d y y₀ ≤ 1 / 2 ^ (120 * k ^ 3) := by
  have hP0 : (0 : ℝ) < 2 ^ (256 * k ^ 3) := by positivity
  have hY : (2 : ℝ) ^ ((8 * k) ^ 3) = (2 ^ (256 * k ^ 3)) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [hY] at hy₀
  set P : ℝ := 2 ^ (256 * k ^ 3) with hPdef
  have hP2 : 0 < P / 2 := by positivity
  have hP2sq : 0 ≤ P ^ 2 := by positivity
  have hs1 : P / 2 ≤ √(2 * y₀ / 3) := by
    rw [Real.le_sqrt hP2.le (by nlinarith)]
    nlinarith
  have hs2 : P / 2 ≤ √y := by
    rw [Real.le_sqrt hP2.le (by nlinarith)]
    nlinarith
  have hr : (2 * y₀ / 3) ^ (-(1 : ℝ) / 2) ≤ 2 / P := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg (by nlinarith),
      ← Real.sqrt_eq_rpow]
    calc (√(2 * y₀ / 3))⁻¹ ≤ (P / 2)⁻¹ := inv_anti₀ hP2 hs1
      _ = 2 / P := by rw [inv_div]
  have hE1 : 1 ≤ Real.exp 1 * 2 ^ ((8 * k) ^ 2) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (one_le_pow₀ (by norm_num))
  have he2 : Real.exp 1 ^ 2 ≤ 2 ^ 3 := by
    have h := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    nlinarith
  have hEd : (Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d ≤ 2 ^ (3 * k) * 2 ^ (128 * k ^ 3) := by
    calc (Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d ≤ (Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ (2 * k) :=
          pow_le_pow_right₀ hE1 hd
      _ = (Real.exp 1 ^ 2) ^ k * 2 ^ ((8 * k) ^ 2 * (2 * k)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ ((2 : ℝ) ^ 3) ^ k * 2 ^ ((8 * k) ^ 2 * (2 * k)) := by gcongr
      _ = 2 ^ (3 * k) * 2 ^ (128 * k ^ 3) := by rw [← pow_mul]; ring_nf
  have hk2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hkk : (k : ℝ) ≤ 2 ^ k := by
    have : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    exact_mod_cast this
  have hy0 : 0 ≤ √y := Real.sqrt_nonneg _
  have t1 : (2 * k * 2 ^ k) * (2 * (2 * y₀ / 3) ^ (-(1 : ℝ) / 2)) ≤ 8 * k * 2 ^ k / P := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 2 * (2 * k * 2 ^ k))
    rw [le_div_iff₀ (by positivity)]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at this
    nlinarith
  have t2 : 4 * (Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d / (√y * 2 ^ k) ≤
      8 * (2 ^ (3 * k) * 2 ^ (128 * k ^ 3)) / P := by
    have hden : P / 2 ≤ √y * 2 ^ k := hs2.trans (le_mul_of_one_le_right hy0 hk2)
    calc 4 * (Real.exp 1 * 2 ^ ((8 * k) ^ 2)) ^ d / (√y * 2 ^ k)
        ≤ 4 * (2 ^ (3 * k) * 2 ^ (128 * k ^ 3)) / (P / 2) :=
          div_le_div₀ (by positivity) (by linarith) hP2 hden
      _ = 8 * (2 ^ (3 * k) * 2 ^ (128 * k ^ 3)) / P := by field_simp; ring
  unfold stairErr
  refine (add_le_add t1 t2).trans ?_
  rw [← add_div, div_le_div_iff₀ hP0 (by positivity), one_mul]
  have hk3 := k_le_cube k
  have a1 : (2 : ℝ) * (8 * k * 2 ^ k * 2 ^ (120 * k ^ 3)) ≤ P := by
    calc (2 : ℝ) * (8 * k * 2 ^ k * 2 ^ (120 * k ^ 3))
        ≤ 2 * (8 * 2 ^ k * 2 ^ k * 2 ^ (120 * k ^ 3)) := by gcongr
      _ = 2 ^ (4 + k + k + 120 * k ^ 3) := by
          rw [pow_add, pow_add, pow_add]; norm_num; ring
      _ ≤ P := two_pow_mono (by nlinarith)
  have a2 : (2 : ℝ) * (8 * (2 ^ (3 * k) * 2 ^ (128 * k ^ 3)) * 2 ^ (120 * k ^ 3)) ≤ P := by
    calc (2 : ℝ) * (8 * (2 ^ (3 * k) * 2 ^ (128 * k ^ 3)) * 2 ^ (120 * k ^ 3))
        = 2 ^ (4 + 3 * k + 128 * k ^ 3 + 120 * k ^ 3) := by
          rw [pow_add, pow_add, pow_add]; norm_num; ring
      _ ≤ P := two_pow_mono (by nlinarith)
  nlinarith

/-- **The staircase error**: `stairErr ≤ 2^{-120k³}` for `y₀ ≥ 2^{(8k)³}`, `y₀ ≤ 2y`, `d ≤ 2k`. -/
theorem stairErr_le {k d : ℕ} (hk : 1 ≤ k) (hd : d ≤ 2 * k) {y y₀ : ℝ}
    (hy₀ : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y₀) (hy : y₀ ≤ 2 * y) :
    stairErr k d y y₀ ≤ (2 : ℝ) ^ (-(120 * (k : ℝ) ^ 3)) := by
  have h := stairErr_le_pow hk hd hy₀ hy
  rwa [show -(120 * (k : ℝ) ^ 3) = -((120 * k ^ 3 : ℕ) : ℝ) by push_cast; ring,
    two_rpow_neg_nat]

/-! ### 5. The Wick budgets -/

/-- The collision bound of one monomial, `W_j = 3^j j² j! B 2^{-(8k)²} (3B)^j`,
`B = 2^k (1 + 45k²)`, for depths `< D`, `2D ≤ L_r`. -/
lemma wickErrRef_le' {k Lr D j : ℕ} (hk : 1 ≤ k) (hD : 2 * D ≤ Lr) (z : Fin j → Fin D) :
    wickErrRef k Lr D (ampBound k) z ≤
      3 ^ j * (j : ℝ) ^ 2 * j.factorial * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) / 2 ^ ((8 * k) ^ 2) *
        (3 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ j := by
  have h := wickErrRef_le (Lr := Lr) hk z (fun r => by have := (z r).isLt; omega)
  have e : (2 : ℝ) ^ (-((8 * k) ^ 2 : ℝ)) = 1 / 2 ^ ((8 * k) ^ 2) := by
    rw [show -((8 * k) ^ 2 : ℝ) = -(((8 * k) ^ 2 : ℕ) : ℝ) by push_cast; ring, two_rpow_neg_nat]
  rw [e] at h
  unfold ampBound
  refine h.trans (le_of_eq ?_)
  ring

lemma wick_term_le {S B Q T : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (hQ : 0 < Q) (hT : 0 ≤ T)
    {j d : ℕ} (hj : j ≤ d) :
    S ^ j / j.factorial * T * (3 ^ j * (j : ℝ) ^ 2 * j.factorial * B / Q * (3 * B) ^ j) ≤
      (d : ℝ) ^ 2 * B * (1 + 9 * S * B) ^ d / Q * T := by
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  have e : S ^ j / j.factorial * T * (3 ^ j * (j : ℝ) ^ 2 * j.factorial * B / Q * (3 * B) ^ j) =
      (j : ℝ) ^ 2 * B * (3 * S * (3 * B)) ^ j / Q * T := by
    simp only [mul_pow]
    field_simp
  rw [e, show 3 * S * (3 * B) = 9 * S * B by ring]
  have hjd : (j : ℝ) ≤ d := by exact_mod_cast hj
  have hSB : 0 ≤ 9 * S * B := by positivity
  have h2 : (9 * S * B) ^ j ≤ (1 + 9 * S * B) ^ d :=
    (pow_le_pow_left₀ hSB (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
  gcongr

/-- **The Wick budget of the reference site polynomial**:
`wickSum ≤ (d+1) d² B (1 + 9 Σβ B)^d 2^{-(8k)²} T`, `B = 2^k (1 + 45k²)`. -/
theorem wickSum_le {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ a, 0 < β a) {Lr : ℕ}
    (hL : (2 : ℝ) ^ 512 ≤ Lr)
    (hcond : ∀ a, 4 * (freeE (2 * β a) Lr + 1) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3))
    {D : ℕ} (hD : 2 * D ≤ Lr) {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    wickSum k Lr D (refWeights β Lr D) d ≤
      (d + 1) * d ^ 2 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) *
        (1 + 9 * (∑ a, β a) * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ d / 2 ^ ((8 * k) ^ 2) *
        traceBound β Lr := by
  have hS : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  have hB : (0 : ℝ) ≤ 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) := by positivity
  have hQ : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  have hT := traceBound_nonneg hβ Lr
  unfold wickSum
  calc ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin D,
        |refWeights β Lr D j z| * wickErrRef k Lr D (ampBound k) z
      ≤ ∑ j ∈ Finset.range (d + 1), (∑ z : Fin j → Fin D, |refWeights β Lr D j z|) *
          (3 ^ j * (j : ℝ) ^ 2 * j.factorial * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) /
            2 ^ ((8 * k) ^ 2) * (3 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (wickErrRef_le' hk hD z) (abs_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (d + 1), (∑ a, β a) ^ j / j.factorial * traceBound β Lr *
          (3 ^ j * (j : ℝ) ^ 2 * j.factorial * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) /
            2 ^ ((8 * k) ^ 2) * (3 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (sum_abs_refWeights_le hβ hL hcond D j) (by positivity)
    _ ≤ ∑ _j ∈ Finset.range (d + 1), (d : ℝ) ^ 2 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) *
          (1 + 9 * (∑ a, β a) * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ d / 2 ^ ((8 * k) ^ 2) *
          traceBound β Lr :=
        Finset.sum_le_sum fun j hj =>
          wick_term_le hS hB hQ hT (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

lemma wick2_term_le {S B Q T : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (hQ : 0 < Q) (hT : 0 ≤ T)
    {j₁ j₂ d : ℕ} (h₁ : j₁ ≤ d) (h₂ : j₂ ≤ d) :
    (S ^ j₁ / j₁.factorial * T) * (S ^ j₂ / j₂.factorial * T) *
        (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
          (3 * B) ^ (j₁ + j₂)) ≤
      (2 * d : ℝ) ^ 2 * B * (1 + 18 * S * B) ^ (2 * d) / Q * T ^ 2 := by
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
  have hC : 0 ≤ B / Q * (3 * B) ^ (j₁ + j₂) := by positivity
  calc (S ^ j₁ / j₁.factorial * T) * (S ^ j₂ / j₂.factorial * T) *
        (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
          (3 * B) ^ (j₁ + j₂))
      = (S ^ j₁ / j₁.factorial * T) * (S ^ j₂ / j₂.factorial * T) *
          (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2) * ((j₁ + j₂).factorial : ℝ) *
          (B / Q * (3 * B) ^ (j₁ + j₂)) := by ring
    _ ≤ (S ^ j₁ / j₁.factorial * T) * (S ^ j₂ / j₂.factorial * T) *
          (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2) *
          (2 ^ (j₁ + j₂) * j₁.factorial * j₂.factorial) * (B / Q * (3 * B) ^ (j₁ + j₂)) := by
        gcongr
    _ = ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * B * (2 * 3 * S * (3 * B)) ^ (j₁ + j₂) / Q * T ^ 2 := by
        simp only [mul_pow]
        field_simp
        ring
    _ ≤ (2 * d : ℝ) ^ 2 * B * (1 + 18 * S * B) ^ (2 * d) / Q * T ^ 2 := by
        rw [show 2 * 3 * S * (3 * B) = 18 * S * B by ring]
        have hjd : ((j₁ + j₂ : ℕ) : ℝ) ≤ 2 * d := by
          have : j₁ + j₂ ≤ 2 * d := by omega
          exact_mod_cast this
        have hSB : 0 ≤ 18 * S * B := by positivity
        have h2 : (18 * S * B) ^ (j₁ + j₂) ≤ (1 + 18 * S * B) ^ (2 * d) :=
          (pow_le_pow_left₀ hSB (by linarith) _).trans
            (pow_le_pow_right₀ (by linarith) (by omega))
        gcongr

/-- **The Wick budget of the square**:
`wickSumSq ≤ (d+1)² (2d)² B (1 + 18 Σβ B)^{2d} 2^{-(8k)²} T²`. -/
theorem wickSumSq_le {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ a, 0 < β a) {Lr : ℕ}
    (hL : (2 : ℝ) ^ 512 ≤ Lr)
    (hcond : ∀ a, 4 * (freeE (2 * β a) Lr + 1) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3))
    {D : ℕ} (hD : 2 * D ≤ Lr) {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    wickSumSq k Lr D (refWeights β Lr D) d ≤
      (d + 1) ^ 2 * (2 * d) ^ 2 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) *
        (1 + 18 * (∑ a, β a) * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ (2 * d) / 2 ^ ((8 * k) ^ 2) *
        traceBound β Lr ^ 2 := by
  have hS : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  have hB : (0 : ℝ) ≤ 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) := by positivity
  have hQ : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  have hT := traceBound_nonneg hβ Lr
  set B : ℝ := 2 ^ k * (1 + 45 * (k : ℝ) ^ 2)
  set Q : ℝ := 2 ^ ((8 * k) ^ 2)
  set S := ∑ a, β a
  set T := traceBound β Lr
  set w := refWeights β Lr D
  have esum : ∀ {j₁ j₂ : ℕ} (f : (Fin j₁ → Fin D) → ℝ) (g : (Fin j₂ → Fin D) → ℝ) (W : ℝ),
      ∑ z₁, ∑ z₂, f z₁ * g z₂ * W = (∑ z₁, f z₁) * (∑ z₂, g z₂) * W := by
    intro j₁ j₂ f g W
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]
  unfold wickSumSq
  calc ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1), ∑ z₁ : Fin j₁ → Fin D,
        ∑ z₂ : Fin j₂ → Fin D, |w j₁ z₁| * |w j₂ z₂| * wickErrRef k Lr D (ampBound k)
          (Fin.append z₁ z₂)
      ≤ ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1),
          (S ^ j₁ / j₁.factorial * T) * (S ^ j₂ / j₂.factorial * T) *
          (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
            (3 * B) ^ (j₁ + j₂)) := by
        refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => ?_
        have hW : 0 ≤ 3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
            (3 * B) ^ (j₁ + j₂) := by positivity
        calc ∑ z₁ : Fin j₁ → Fin D, ∑ z₂ : Fin j₂ → Fin D,
              |w j₁ z₁| * |w j₂ z₂| * wickErrRef k Lr D (ampBound k) (Fin.append z₁ z₂)
            ≤ ∑ z₁ : Fin j₁ → Fin D, ∑ z₂ : Fin j₂ → Fin D, |w j₁ z₁| * |w j₂ z₂| *
                (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
                  (3 * B) ^ (j₁ + j₂)) :=
              Finset.sum_le_sum fun z₁ _ => Finset.sum_le_sum fun z₂ _ =>
                mul_le_mul_of_nonneg_left (wickErrRef_le' hk hD _) (by positivity)
          _ = (∑ z₁ : Fin j₁ → Fin D, |w j₁ z₁|) * (∑ z₂ : Fin j₂ → Fin D, |w j₂ z₂|) *
                (3 ^ (j₁ + j₂) * ((j₁ + j₂ : ℕ) : ℝ) ^ 2 * (j₁ + j₂).factorial * B / Q *
                  (3 * B) ^ (j₁ + j₂)) := esum _ _ _
          _ ≤ _ := by
              have h1 := sum_abs_refWeights_le hβ hL hcond D j₁
              have h2 := sum_abs_refWeights_le hβ hL hcond D j₂
              have h10 : 0 ≤ ∑ z₁ : Fin j₁ → Fin D, |w j₁ z₁| :=
                Finset.sum_nonneg fun _ _ => abs_nonneg _
              have h20 : 0 ≤ ∑ z₂ : Fin j₂ → Fin D, |w j₂ z₂| :=
                Finset.sum_nonneg fun _ _ => abs_nonneg _
              exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h20 (h10.trans h1)) hW
    _ ≤ ∑ _j₁ ∈ Finset.range (d + 1), ∑ _j₂ ∈ Finset.range (d + 1),
          (2 * d : ℝ) ^ 2 * B * (1 + 18 * S * B) ^ (2 * d) / Q * T ^ 2 :=
        Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ =>
          wick2_term_le hS hB hQ hT (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁))
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-! ### 6. The four window error terms are eventually `≤ 2^{-k}` -/

lemma pow_div_le {T : ℝ} (hT : 0 ≤ T) {a b c : ℕ} (h : a + c ≤ b) :
    (2 : ℝ) ^ a / 2 ^ b * T ≤ T * (1 / 2 ^ c) := by
  rw [div_mul_eq_mul_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (2 : ℝ) ^ a * T * 2 ^ c = T * 2 ^ (a + c) := by rw [pow_add]; ring
    _ ≤ T * 2 ^ b := mul_le_mul_of_nonneg_left (two_pow_mono h) hT

/-- `B = 2^k (1 + 45k²) ≤ 2^{3k+6}`. -/
lemma wickB_le (k : ℕ) : (2 : ℝ) ^ k * (1 + 45 * (k : ℝ) ^ 2) ≤ 2 ^ (3 * k + 6) := by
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

/-- `refNorm ≤ (k+1)(1 + 3Σβ)^k 2^{(32k²+3k+5)k} T` (from `Mband_le_sharp`). -/
lemma refNorm_le_pow {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ a, 0 < β a) {Lr : ℕ}
    (hL : (2 : ℝ) ^ 512 ≤ Lr)
    (hcond : ∀ a, 4 * (freeE (2 * β a) Lr + 1) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3))
    {D : ℕ} (hD : 2 * D ≤ Lr) {k : ℕ} (hk : 1 ≤ k) :
    refNorm k Lr D (refWeights β Lr D) k ≤
      ((k : ℝ) + 1) ^ 1 * (1 + 3 * ∑ a, β a) ^ k * 2 ^ ((32 * k ^ 2 + 3 * k + 5) * k) *
        traceBound β Lr := by
  have hS : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  have hT := traceBound_nonneg hβ Lr
  have hM := Mband_le_sharp hk
  have hM0 := Mband_nonneg k
  have hMb : (1 : ℝ) ≤ 2 ^ (32 * k ^ 2 + 3 * k + 5) := one_le_pow₀ (by norm_num)
  refine (refNorm_le hβ hL hcond hD k k).trans ?_
  have h1 : 1 + 3 * (∑ a, β a) * Mband k ≤
      (1 + 3 * ∑ a, β a) * 2 ^ (32 * k ^ 2 + 3 * k + 5) := by
    nlinarith [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 3 * ∑ a, β a)]
  have h2 : (1 + 3 * (∑ a, β a) * Mband k) ^ k ≤
      (1 + 3 * ∑ a, β a) ^ k * 2 ^ ((32 * k ^ 2 + 3 * k + 5) * k) := by
    calc _ ≤ ((1 + 3 * ∑ a, β a) * 2 ^ (32 * k ^ 2 + 3 * k + 5)) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
      _ = _ := by rw [mul_pow, ← pow_mul]
  calc ((k : ℝ) + 1) * (1 + 3 * (∑ a, β a) * Mband k) ^ k * traceBound β Lr
      ≤ ((k : ℝ) + 1) * ((1 + 3 * ∑ a, β a) ^ k * 2 ^ ((32 * k ^ 2 + 3 * k + 5) * k)) *
          traceBound β Lr := by gcongr
    _ = _ := by ring

/-- **The four error terms of one rank window are eventually `≤ T 2^{-k}`** (resp. `T² 2^{-k}`),
uniformly in the reference rank `L_r`, the depth `D` and the window `(y₀, y₀ + √y]`. -/
theorem window_tiny {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ (Lr D : ℕ) (y y₀ : ℝ), (2 : ℝ) ^ 512 ≤ Lr →
      (∀ a, 4 * (freeE (2 * β a) Lr + 1) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3)) → 2 * D ≤ Lr →
      (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y₀ → y₀ ≤ 2 * y →
      refNorm k Lr D (refWeights β Lr D) k * stairErr k k y y₀ ≤
          traceBound β Lr * (2 : ℝ) ^ (-(k : ℝ)) ∧
      refNorm k Lr D (refWeights β Lr D) k ^ 2 * stairErr k (k + k) y y₀ ≤
          traceBound β Lr ^ 2 * (2 : ℝ) ^ (-(k : ℝ)) ∧
      wickSum k Lr D (refWeights β Lr D) k ≤ traceBound β Lr * (2 : ℝ) ^ (-(k : ℝ)) ∧
      wickSumSq k Lr D (refWeights β Lr D) k ≤ traceBound β Lr ^ 2 * (2 : ℝ) ^ (-(k : ℝ)) := by
  have hS : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  obtain ⟨k₁, hk₁⟩ := eventually_poly_geom_le (1 + 3 * ∑ a, β a) (by positivity) 1
  obtain ⟨k₂, hk₂⟩ := eventually_poly_geom_le (1 + 9 * ∑ a, β a) (by positivity) 3
  obtain ⟨k₃, hk₃⟩ := eventually_poly_geom_le ((1 + 18 * ∑ a, β a) ^ 2) (by positivity) 4
  refine ⟨max 1 (max k₁ (max k₂ k₃)), fun k hk Lr D y y₀ hL hcond hD hy₀ hy => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨hk1, hkk₁, hkk₂, hkk₃⟩ := hk
  rw [two_rpow_neg_nat]
  have hT := traceBound_nonneg hβ Lr
  have hy₀0 : 0 ≤ y₀ := le_trans (by positivity) hy₀
  have hk3 := k_le_cube k
  have hk23 := sq_le_cube hk1
  have hk12 := k_le_sq k
  -- the reference norm
  have hR : refNorm k Lr D (refWeights β Lr D) k ≤
      2 ^ (k * k + (32 * k ^ 2 + 3 * k + 5) * k) * traceBound β Lr := by
    refine (refNorm_le_pow hβ hL hcond hD hk1).trans ?_
    have := hk₁ k hkk₁
    rw [pow_add]
    calc ((k : ℝ) + 1) ^ 1 * (1 + 3 * ∑ a, β a) ^ k * 2 ^ ((32 * k ^ 2 + 3 * k + 5) * k) *
          traceBound β Lr
        = (((k : ℝ) + 1) ^ 1 * (1 + 3 * ∑ a, β a) ^ k) * 2 ^ ((32 * k ^ 2 + 3 * k + 5) * k) *
          traceBound β Lr := by ring
      _ ≤ 2 ^ (k * k) * 2 ^ ((32 * k ^ 2 + 3 * k + 5) * k) * traceBound β Lr := by gcongr
  have hR0 := refNorm_nonneg k Lr D (refWeights β Lr D) k
  -- the Wick factor `B`
  have hBb := wickB_le k
  have hB0 : (0 : ℝ) ≤ 2 ^ k * (1 + 45 * (k : ℝ) ^ 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs := stairErr_le_pow hk1 (by omega : k ≤ 2 * k) hy₀ hy
    have hs0 := stairErr_nonneg k k y hy₀0
    calc refNorm k Lr D (refWeights β Lr D) k * stairErr k k y y₀
        ≤ (2 ^ (k * k + (32 * k ^ 2 + 3 * k + 5) * k) * traceBound β Lr) *
            (1 / 2 ^ (120 * k ^ 3)) := mul_le_mul hR hs hs0 (by positivity)
      _ = 2 ^ (k * k + (32 * k ^ 2 + 3 * k + 5) * k) / 2 ^ (120 * k ^ 3) * traceBound β Lr := by
          ring
      _ ≤ _ := pow_div_le hT (by nlinarith)
  · have hs := stairErr_le_pow hk1 (by omega : k + k ≤ 2 * k) hy₀ hy
    have hs0 := stairErr_nonneg k (k + k) y hy₀0
    have hR2 := pow_le_pow_left₀ hR0 hR 2
    calc refNorm k Lr D (refWeights β Lr D) k ^ 2 * stairErr k (k + k) y y₀
        ≤ (2 ^ (k * k + (32 * k ^ 2 + 3 * k + 5) * k) * traceBound β Lr) ^ 2 *
            (1 / 2 ^ (120 * k ^ 3)) := mul_le_mul hR2 hs hs0 (by positivity)
      _ = 2 ^ (2 * (k * k + (32 * k ^ 2 + 3 * k + 5) * k)) / 2 ^ (120 * k ^ 3) *
            traceBound β Lr ^ 2 := by rw [pow_mul']; ring
      _ ≤ _ := pow_div_le (by positivity) (by nlinarith)
  · have hW := wickSum_le hβ hL hcond hD hk1 k
    have h1 : 1 + 9 * (∑ a, β a) * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) ≤
        (1 + 9 * ∑ a, β a) * 2 ^ (3 * k + 6) := by
      have : (1 : ℝ) ≤ 2 ^ (3 * k + 6) := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hBb (by positivity : (0 : ℝ) ≤ 9 * ∑ a, β a)]
    have h2 : (1 + 9 * (∑ a, β a) * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ k ≤
        (1 + 9 * ∑ a, β a) ^ k * 2 ^ ((3 * k + 6) * k) := by
      calc _ ≤ ((1 + 9 * ∑ a, β a) * 2 ^ (3 * k + 6)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = _ := by rw [mul_pow, ← pow_mul]
    have h3 : ((k : ℝ) + 1) * (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 3 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    have h4 := hk₂ k hkk₂
    refine hW.trans ?_
    calc ((k : ℝ) + 1) * (k : ℝ) ^ 2 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) *
          (1 + 9 * (∑ a, β a) * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ k / 2 ^ ((8 * k) ^ 2) *
          traceBound β Lr
        ≤ ((k : ℝ) + 1) ^ 3 * 2 ^ (3 * k + 6) *
          ((1 + 9 * ∑ a, β a) ^ k * 2 ^ ((3 * k + 6) * k)) / 2 ^ ((8 * k) ^ 2) *
          traceBound β Lr := by gcongr ?_ * ?_ * ?_ / _ * _
      _ = (((k : ℝ) + 1) ^ 3 * (1 + 9 * ∑ a, β a) ^ k) *
          (2 ^ (3 * k + 6) * 2 ^ ((3 * k + 6) * k)) / 2 ^ ((8 * k) ^ 2) * traceBound β Lr := by
          ring
      _ ≤ 2 ^ (k * k) * (2 ^ (3 * k + 6) * 2 ^ ((3 * k + 6) * k)) / 2 ^ ((8 * k) ^ 2) *
          traceBound β Lr := by gcongr
      _ ≤ _ := by
          simp only [← pow_add]
          exact pow_div_le hT (by nlinarith)
  · have hW := wickSumSq_le hβ hL hcond hD hk1 k
    have h1 : 1 + 18 * (∑ a, β a) * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) ≤
        (1 + 18 * ∑ a, β a) * 2 ^ (3 * k + 6) := by
      have : (1 : ℝ) ≤ 2 ^ (3 * k + 6) := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hBb (by positivity : (0 : ℝ) ≤ 18 * ∑ a, β a)]
    have h2 : (1 + 18 * (∑ a, β a) * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ (2 * k) ≤
        ((1 + 18 * ∑ a, β a) ^ 2) ^ k * 2 ^ ((3 * k + 6) * (2 * k)) := by
      calc _ ≤ ((1 + 18 * ∑ a, β a) * 2 ^ (3 * k + 6)) ^ (2 * k) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]
    have h3 : ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ)) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 4 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * ((k : ℝ) + 1) ^ 2)]
    have h4 := hk₃ k hkk₃
    refine hW.trans ?_
    calc ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ)) ^ 2 * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2)) *
          (1 + 18 * (∑ a, β a) * (2 ^ k * (1 + 45 * (k : ℝ) ^ 2))) ^ (2 * k) /
          2 ^ ((8 * k) ^ 2) * traceBound β Lr ^ 2
        ≤ (4 * ((k : ℝ) + 1) ^ 4) * 2 ^ (3 * k + 6) *
          (((1 + 18 * ∑ a, β a) ^ 2) ^ k * 2 ^ ((3 * k + 6) * (2 * k))) / 2 ^ ((8 * k) ^ 2) *
          traceBound β Lr ^ 2 := by gcongr ?_ * ?_ * ?_ / _ * _
      _ = 2 ^ 2 * (((k : ℝ) + 1) ^ 4 * ((1 + 18 * ∑ a, β a) ^ 2) ^ k) *
          (2 ^ (3 * k + 6) * 2 ^ ((3 * k + 6) * (2 * k))) / 2 ^ ((8 * k) ^ 2) *
          traceBound β Lr ^ 2 := by ring
      _ ≤ 2 ^ 2 * 2 ^ (k * k) * (2 ^ (3 * k + 6) * 2 ^ ((3 * k + 6) * (2 * k))) /
          2 ^ ((8 * k) ^ 2) * traceBound β Lr ^ 2 := by gcongr
      _ ≤ _ := by
          simp only [← pow_add]
          exact pow_div_le (by positivity) (by nlinarith)

/-! ### 7. The localization error at the corner depth -/

/-- **The localization error with the cut at depth `2D` and threshold `D`** is `≤ 2^{-k}` under
the depth condition of `cornerZ_localize_two_pow` (the final estimate of its proof, stated for
`CornerLocalize.eLoc`). -/
theorem eLoc_two_le {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) {n : ℕ}
    (β : Fin n → ℝ) {βmin : ℝ} (hβmin0 : 0 ≤ βmin) (hβmin : ∀ a, βmin ≤ β a)
    (ht1 : ∀ a, EdgeBounds.paperTau (β a) L ≤ 1) (D : ℕ) (hD : 2 * D < L) (d k : ℕ)
    (hX : 1200 * (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) * (1 + √(L : ℝ) * ∑ a, β a) ^ d * 2 ^ k ≤
      Real.exp (EdgeBounds.paperTau βmin L * (D * (L : ℝ) ^ (-(1 : ℝ) / 3)))) :
    eLoc β (2 * D) (L - D) d L ≤ 1 / 2 ^ k := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hβ : ∀ a, 0 ≤ β a := fun a => hβmin0.trans (hβmin a)
  have ht0 : ∀ a, 0 ≤ EdgeBounds.paperTau (β a) L := fun a => paperTau_nonneg (hβ a) L
  unfold eLoc
  set α := (L : ℝ) ^ (-(1 : ℝ) / 3)
  have hα0 : 0 ≤ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hα1 : α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  set X := (D : ℝ) * α
  have hX0 : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) hα0
  have hXL : X ≤ L := by
    have : (D : ℝ) ≤ L := by exact_mod_cast (by omega : D ≤ L)
    calc X ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left hα1 (Nat.cast_nonneg _)
      _ ≤ L := by linarith
  set tm := EdgeBounds.paperTau βmin L
  set E := Real.exp (-(tm * X))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hP : (L : ℝ) ^ ((2 : ℝ) / 3) ≤ L := by
    calc (L : ℝ) ^ ((2 : ℝ) / 3) ≤ (L : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one _
  have hP0 : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdec : ∀ a, decBound L (L - 2 * D) (L - D) (EdgeBounds.paperTau (β a) L) ≤
      600 * (L : ℝ) ^ 2 * E := by
    intro a
    refine (decBound_le hD.le (ht0 a) (ht1 a)).trans ?_
    have hte : Real.exp (-(EdgeBounds.paperTau (β a) L * X)) ≤ E :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (paperTau_mono (hβmin a) L) hX0))
    have hpre : (L : ℝ) + 2 * Real.exp 5 * (L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X) ≤
        600 * (L : ℝ) ^ 2 := by
      have h5 := exp_five_le
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have h1X : (1 : ℝ) + X ≤ 1 + L := by linarith
      have h1X0 : (0 : ℝ) ≤ 1 + X := by linarith
      have hPX : (L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X) ≤ L * (1 + L) :=
        mul_le_mul hP h1X h1X0 hL0
      have hPX0 : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X) := mul_nonneg hP0 h1X0
      have h149 : Real.exp 5 * ((L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X)) ≤ 149 * (L * (1 + L)) :=
        mul_le_mul h5 hPX hPX0 (by norm_num)
      have hLL : (L : ℝ) ≤ (L : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hL0 hL1
      have e : (L : ℝ) + 2 * Real.exp 5 * (L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X) =
          L + 2 * (Real.exp 5 * ((L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X))) := by ring
      have e2 : (149 : ℝ) * (L * (1 + L)) = 149 * L + 149 * L ^ 2 := by ring
      rw [e]
      linarith only [h149, hLL, hL0, e2]
    calc _ ≤ 600 * (L : ℝ) ^ 2 * Real.exp (-(EdgeBounds.paperTau (β a) L * X)) :=
          mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
      _ ≤ 600 * (L : ℝ) ^ 2 * E := mul_le_mul_of_nonneg_left hte (by positivity)
  have hsum : ∑ a, decBound L (L - 2 * D) (L - D) (EdgeBounds.paperTau (β a) L) ≤
      n * (600 * (L : ℝ) ^ 2 * E) := by
    calc _ ≤ ∑ _a : Fin n, 600 * (L : ℝ) ^ 2 * E := Finset.sum_le_sum fun a _ => hdec a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM := Mmax_le hL
  have hM0 : 0 ≤ Mmax L := Finset.sum_nonneg fun m _ => Mband_nonneg m
  have hS : ∑ a, EdgeBounds.paperTau (β a) L ≤ ∑ a, β a :=
    Finset.sum_le_sum fun a _ => paperTau_le_self (hβ a) hL
  have hS0 : 0 ≤ ∑ a, EdgeBounds.paperTau (β a) L := Finset.sum_nonneg fun a _ => ht0 a
  have hsix : (L : ℝ) ^ ((1 : ℝ) / 6) * (L : ℝ) ^ ((1 : ℝ) / 3) = √(L : ℝ) := by
    rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num), Real.sqrt_eq_rpow]; norm_num
  have hcoef : √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L ≤ √(L : ℝ) := by
    have hs2 : √2 ≤ 120 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h6 : (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have : 120 * ((L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L) ≤
        (L : ℝ) ^ ((1 : ℝ) / 6) * (L : ℝ) ^ ((1 : ℝ) / 3) := by
      nlinarith
    rw [hsix] at this
    have h7 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L := mul_nonneg h6 hM0
    nlinarith
  have hbase : 1 + √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L * ∑ a, EdgeBounds.paperTau (β a) L ≤
      1 + √(L : ℝ) * ∑ a, β a := by
    have : 0 ≤ √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L := by positivity
    have := mul_le_mul hcoef hS hS0 (Real.sqrt_nonneg _)
    linarith
  have hbase0 : 0 ≤ 1 + √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L *
      ∑ a, EdgeBounds.paperTau (β a) L := by positivity
  have hpowL : (n : ℝ) ^ 2 * ((L : ℝ) ^ (n - 1) * (L : ℝ) ^ 2) ≤
      (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · rw [← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
  set B := 1 + √(L : ℝ) * ∑ a, β a
  have hB0 : 0 ≤ B := by
    have : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => hβ a
    positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hLn : (0 : ℝ) ≤ (L : ℝ) ^ (n - 1) := by positivity
  calc 2 * n * ((L : ℝ) ^ (n - 1) * ∑ a, decBound L (L - 2 * D) (L - D)
          (EdgeBounds.paperTau (β a) L)) *
        (1 + √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L * ∑ a, EdgeBounds.paperTau (β a) L) ^ d
      ≤ 2 * n * ((L : ℝ) ^ (n - 1) * (n * (600 * (L : ℝ) ^ 2 * E))) * B ^ d := by
        gcongr
    _ = 1200 * ((n : ℝ) ^ 2 * ((L : ℝ) ^ (n - 1) * (L : ℝ) ^ 2)) * B ^ d * E := by ring
    _ ≤ 1200 * ((n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1)) * B ^ d * E := by gcongr
    _ = 1200 * (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) * B ^ d * E := by ring
    _ ≤ 1 / 2 ^ k := by
        rw [le_div_iff₀ (by positivity)]
        have hEE : Real.exp (tm * X) * E = 1 := by
          rw [← Real.exp_add]; simp
        calc 1200 * (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) * B ^ d * E * 2 ^ k
            = (1200 * (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) * B ^ d * 2 ^ k) * E := by ring
          _ ≤ Real.exp (tm * X) * E := mul_le_mul_of_nonneg_right hX hE0
          _ = 1 := hEE

lemma depthConst_nonneg {n : ℕ} (β : Fin n → ℝ) : 0 ≤ depthConst β := by
  unfold depthConst
  have hs : 0 ≤ ∑ a, |β a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have h1 : 0 ≤ Real.log (1 + ∑ a, |β a|) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ ∑ a, |β a|⁻¹ := Finset.sum_nonneg fun a _ => inv_nonneg.mpr (abs_nonneg _)
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h4 := abs_nonneg (Real.log (1200 * (n : ℝ) ^ 2))
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)

/-- The polynomial inequality of the depth condition. -/
lemma depth_poly_le {A m ℓ u : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ m) (hℓ : 0 ≤ ℓ) (hu : 0 ≤ u) :
    u * (A + (m + 1) * u + u ^ 2 + u * ℓ + u) ≤ 4 * (A + m + 4 + ℓ) * (1 + u) ^ 3 := by
  have e : 4 * (A + m + 4 + ℓ) * (1 + u) ^ 3 - u * (A + (m + 1) * u + u ^ 2 + u * ℓ + u) =
      4 * A + 11 * A * u + 12 * A * u ^ 2 + 4 * A * u ^ 3 + 4 * m + 12 * m * u +
        11 * m * u ^ 2 + 4 * m * u ^ 3 + 16 + 48 * u + 46 * u ^ 2 + 15 * u ^ 3 + 4 * ℓ +
        12 * ℓ * u + 11 * ℓ * u ^ 2 + 4 * ℓ * u ^ 3 := by ring
  have : 0 ≤ 4 * A + 11 * A * u + 12 * A * u ^ 2 + 4 * A * u ^ 3 + 4 * m + 12 * m * u +
        11 * m * u ^ 2 + 4 * m * u ^ 3 + 16 + 48 * u + 46 * u ^ 2 + 15 * u ^ 3 + 4 * ℓ +
        12 * ℓ * u + 11 * ℓ * u ^ 2 + 4 * ℓ * u ^ 3 := by positivity
  linarith

/-- **The localization error at the corner depth is `≤ 2^{-k}`**: for the depth
`D = cornerDepth β L_r` of a reference rank `L_r ≥ L`, the cut `L - D` and the threshold
`L - D/2`, at Taylor degree `k` with `2^{(8k)³} ≤ L`. -/
theorem eLoc_cornerDepth_le {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) (hn : 1 ≤ n)
    {L Lr k : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) (hLLr : L ≤ Lr) (hk : 1 ≤ k)
    (hkL : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ L) (hD : 4 * cornerDepth β Lr ≤ L)
    (ht1 : ∀ a, EdgeBounds.paperTau (β a) L ≤ 1) :
    CornerLocalize.eLoc β (cornerDepth β Lr) (L - cornerDepth β Lr / 2) k L ≤ 1 / 2 ^ k := by
  set D' := ⌈depthConst β * (1 + Real.logb 2 Lr) ^ 3 * (Lr : ℝ) ^ ((1 : ℝ) / 3)⌉₊ with hD'
  have hcd : cornerDepth β Lr = 2 * D' := rfl
  rw [hcd] at hD
  rw [hcd, Nat.mul_div_cancel_left D' two_pos]
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hLnat : 0 < L := by exact_mod_cast hL0
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ L := le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) hL
    exact_mod_cast this
  -- the smallest inverse temperature
  have hS : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  have hR0 : 0 ≤ ∑ a, |β a|⁻¹ := Finset.sum_nonneg fun a _ => inv_nonneg.mpr (abs_nonneg _)
  set βmin := (1 + ∑ a, |β a|⁻¹)⁻¹ with hβmin_def
  have hβmin0 : 0 < βmin := by positivity
  have hβmin : ∀ a, βmin ≤ β a := by
    intro a
    have h1 : |β a|⁻¹ ≤ 1 + ∑ b, |β b|⁻¹ := by
      have := Finset.single_le_sum (f := fun b => |β b|⁻¹)
        (fun b _ => inv_nonneg.mpr (abs_nonneg _)) (Finset.mem_univ a)
      linarith
    have hpos : 0 < |β a|⁻¹ := inv_pos.mpr (abs_pos.mpr (hβ a).ne')
    calc βmin = (1 + ∑ b, |β b|⁻¹)⁻¹ := rfl
      _ ≤ (|β a|⁻¹)⁻¹ := inv_anti₀ hpos h1
      _ = β a := by rw [inv_inv, abs_of_pos (hβ a)]
  refine eLoc_two_le hL β hβmin0.le hβmin ht1 D' (by omega) k k ?_
  refine depth_condition hL2 hn hS ?_
  -- the band is below `log₂ L`
  set u := Real.logb 2 L with hu_def
  have hu8 : (((8 * k) ^ 3 : ℕ) : ℝ) ≤ u := by
    rw [hu_def, Real.le_logb_iff_rpow_le (by norm_num) hL0, Real.rpow_natCast]; exact hkL
  have hk8 : k ≤ (8 * k) ^ 3 ∧ 2 ≤ (8 * k) ^ 3 := by
    constructor <;> nlinarith [k_le_cube k]
  have hku : (k : ℝ) ≤ u := le_trans (by exact_mod_cast hk8.1) hu8
  have hu2 : (2 : ℝ) ≤ u := le_trans (by exact_mod_cast hk8.2) hu8
  have hu0 : 0 ≤ u := by linarith
  -- `(u/2)^{2/3} ≤ u`
  have hu23 : (u / 2) ^ ((2 : ℝ) / 3) ≤ u := by
    calc (u / 2) ^ ((2 : ℝ) / 3) ≤ (u / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = u / 2 := Real.rpow_one _
      _ ≤ u := by linarith
  -- the constants
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : 0 ≤ Real.log (1200 * (n : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  have hℓ : 0 ≤ Real.log (1 + ∑ a, β a) := Real.log_nonneg (by linarith)
  have hsumabs : ∑ a, |β a| = ∑ a, β a := Finset.sum_congr rfl fun a _ => abs_of_pos (hβ a)
  have hκ : βmin * depthConst β =
      4 * (Real.log (1200 * (n : ℝ) ^ 2) + n + 4 + Real.log (1 + ∑ a, β a)) := by
    unfold depthConst
    rw [abs_of_nonneg hA, hsumabs, hβmin_def]
    field_simp
  -- `X ≥ κ (1 + u)³`
  have hc : (1 : ℝ) ≤ (Lr : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hL0.le, ← div_eq_mul_inv,
      one_le_div (by positivity)]
    exact Real.rpow_le_rpow hL0.le (by exact_mod_cast hLLr) (by norm_num)
  have hur : u ≤ Real.logb 2 Lr :=
    Real.logb_le_logb_of_le (by norm_num) hL0 (by exact_mod_cast hLLr)
  have hκ0 := depthConst_nonneg β
  have hX : depthConst β * (1 + u) ^ 3 ≤ (D' : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3) := by
    calc depthConst β * (1 + u) ^ 3 = depthConst β * (1 + u) ^ 3 * 1 := by ring
      _ ≤ depthConst β * (1 + Real.logb 2 Lr) ^ 3 *
            ((Lr : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ (-(1 : ℝ) / 3)) := by
          gcongr
          exact mul_nonneg hκ0 (pow_nonneg (by linarith [logb_nat_nonneg Lr]) 3)
      _ = (depthConst β * (1 + Real.logb 2 Lr) ^ 3 * (Lr : ℝ) ^ ((1 : ℝ) / 3)) *
            (L : ℝ) ^ (-(1 : ℝ) / 3) := by ring
      _ ≤ (D' : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.rpow_nonneg hL0.le _)
  -- the polynomial inequality
  set A := Real.log (1200 * (n : ℝ) ^ 2)
  set ℓ := Real.log (1 + ∑ a, β a)
  have hQ0 : 0 ≤ A + ((n : ℝ) + 1 + k) * u + k * ℓ + k := by positivity
  have hQ : A + ((n : ℝ) + 1 + k) * u + k * ℓ + k ≤
      A + ((n : ℝ) + 1) * u + u ^ 2 + u * ℓ + u := by
    have h1 : (k : ℝ) * u ≤ u * u := mul_le_mul_of_nonneg_right hku hu0
    have h2 : (k : ℝ) * ℓ ≤ u * ℓ := mul_le_mul_of_nonneg_right hku hℓ
    nlinarith
  calc (u / 2) ^ ((2 : ℝ) / 3) * (A + ((n : ℝ) + 1 + k) * u + k * ℓ + k)
      ≤ u * (A + ((n : ℝ) + 1) * u + u ^ 2 + u * ℓ + u) :=
        mul_le_mul hu23 hQ hQ0 hu0
    _ ≤ 4 * (A + n + 4 + ℓ) * (1 + u) ^ 3 := depth_poly_le hA (Nat.cast_nonneg _) hℓ hu0
    _ = βmin * (depthConst β * (1 + u) ^ 3) := by rw [← mul_assoc, hκ]
    _ ≤ βmin * ((D' : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hX hβmin0.le

/-! ### 8. The cross-rank error -/

lemma cbrt_pow (x : ℕ) : ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (x : ℝ) ^ ((2 : ℝ) / 3) ∧
    ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

/-- `L_r^{2/3} ≥ 2^{(8k)³}` gives `L_r^{1/3} ≥ 2^{256k³}`. -/
lemma window_cbrt_ge {Lr k : ℕ} (hkLr : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3)) :
    (2 : ℝ) ^ (256 * k ^ 3) ≤ (Lr : ℝ) ^ ((1 : ℝ) / 3) := by
  have hc0 : 0 ≤ (Lr : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← (cbrt_pow Lr).1, show (8 * k) ^ 3 = 256 * k ^ 3 * 2 by ring, pow_mul] at hkLr
  exact (pow_le_pow_iff_left₀ (by positivity) hc0 two_ne_zero).mp hkLr

/-- **The relative rank distance across one window**: `(|L - L_r|/L_r)^{1/4} ≤ 2 · 2^{-64k³}`. -/
lemma rho_quarter_le {L Lr k : ℕ} (hLLr : L ≤ Lr) (hLr0 : 0 < Lr)
    (hkLr : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3))
    (hLLr4 : (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3)) :
    (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) ≤ 2 / 2 ^ (64 * k ^ 3) := by
  have hc := window_cbrt_ge hkLr
  obtain ⟨hc2, hc3⟩ := cbrt_pow Lr
  have hP4 : (2 : ℝ) ^ (256 * k ^ 3) = (2 ^ (64 * k ^ 3)) ^ 4 := by rw [← pow_mul]; ring_nf
  set c := (Lr : ℝ) ^ ((1 : ℝ) / 3)
  set P : ℝ := 2 ^ (64 * k ^ 3)
  have hP0 : 0 < P := by positivity
  rw [hP4] at hc
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hLr : (0 : ℝ) < Lr := by exact_mod_cast hLr0
  have hLL : (L : ℝ) ≤ Lr := by exact_mod_cast hLLr
  have habs : |(L : ℝ) - Lr| = Lr - L := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have hρ0 : 0 ≤ |(L : ℝ) - Lr| / Lr := by positivity
  have h1 : |(L : ℝ) - Lr| / Lr ≤ 4 * c ^ 2 / Lr :=
    div_le_div_of_nonneg_right (by rw [habs, hc2]; exact hLLr4) hLr.le
  have h2 : 4 * c ^ 2 / (Lr : ℝ) = 4 / c := by
    rw [← hc3]; field_simp
  have h3 : 4 / c ≤ 16 / P ^ 4 := div_le_div₀ (by norm_num) (by norm_num) (by positivity) hc
  have hρ : |(L : ℝ) - Lr| / Lr ≤ (2 / P) ^ 4 := by
    rw [div_pow]; norm_num; linarith
  calc (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) ≤ ((2 / P) ^ 4) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow hρ0 hρ (by norm_num)
    _ = 2 / P := by
        rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

/-- **The site-value error at the corner depth**: for `L ≤ L_r ≤ 2L`, `L_r - L ≤ 4 L_r^{2/3}`,
`siteErr ≤ 4096 · 2^k Mband k (1 + |κ_β|)(1 + log₂ L_r)³ / L_r^{1/3}`. -/
lemma siteErr_cornerDepth_le {n : ℕ} (β : Fin n → ℝ) {L Lr k : ℕ} (hLLr : L ≤ Lr)
    (hLr1 : 1 ≤ Lr) (hLr2 : (Lr : ℝ) ≤ 2 * L)
    (hLLr4 : (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3)) :
    siteErr k Lr (cornerDepth β Lr) L ≤
      4096 * 2 ^ k * Mband k * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) /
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
  have hM0 := Mband_nonneg k
  have hΛ := Λband_le_sharp k
  have hΛ0 := Λband_nonneg k
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  -- the depth
  have hD : ((cornerDepth β Lr : ℕ) : ℝ) ≤ 2 * ((1 + |κ|) * (1 + u) ^ 3 * c) := by
    have hx : 0 ≤ κ * (1 + u) ^ 3 * c := by positivity
    have hceil := Nat.ceil_lt_add_one hx
    have hu3 : 1 ≤ (1 + u) ^ 3 := one_le_pow₀ (by linarith)
    have h1 : 1 ≤ (1 + u) ^ 3 * c := one_le_mul_of_one_le_of_one_le hu3 hc1
    show (((2 * ⌈κ * (1 + u) ^ 3 * c⌉₊ : ℕ)) : ℝ) ≤ _
    push_cast
    rw [abs_of_nonneg hκ0]
    nlinarith
  -- the rank distance
  have hLL : |(L : ℝ) - Lr| ≤ 4 * c ^ 2 := by
    have : (L : ℝ) ≤ Lr := by exact_mod_cast hLLr
    rw [abs_sub_comm, abs_of_nonneg (by linarith), hc2]
    exact hLLr4
  -- the bracket
  have hcL : c / 2 ≤ cL := by
    apply LatticePrune.le_of_pow_three_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [hcL3, div_pow, hc3]; linarith
  have hb1 : 24 * Mband k / (L : ℝ) ^ 2 ≤ 96 * Mband k / c ^ 4 := by
    have hL2 : c ^ 4 / 4 ≤ (L : ℝ) ^ 2 := by
      have h3 : c ^ 3 / 2 ≤ (L : ℝ) := by rw [hc3]; linarith
      have h6 : c ^ 4 ≤ c ^ 6 := pow_le_pow_right₀ hc1 (by norm_num)
      have := pow_le_pow_left₀ (by positivity) h3 2
      nlinarith
    calc 24 * Mband k / (L : ℝ) ^ 2 ≤ 24 * Mband k / (c ^ 4 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL2
      _ = 96 * Mband k / c ^ 4 := by field_simp; ring
  have hb2 : (L : ℝ) ^ (-(4 : ℝ) / 3) ≤ 16 / c ^ 4 := by
    rw [show (-(4 : ℝ) / 3) = -((1 : ℝ) / 3 * ((4 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hL0.le, Real.rpow_mul hL0.le, Real.rpow_natCast]
    calc (cL ^ 4)⁻¹ ≤ ((c / 2) ^ 4)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hcL 4)
      _ = 16 / c ^ 4 := by rw [div_pow]; field_simp; norm_num
  have hrp0 : 0 ≤ (L : ℝ) ^ (-(4 : ℝ) / 3) := Real.rpow_nonneg hL0.le _
  have hbr : 24 * Mband k / (L : ℝ) ^ 2 + 18 * Λband k * (L : ℝ) ^ (-(4 : ℝ) / 3) ≤
      384 * 2 ^ k * Mband k / c ^ 4 := by
    have t2 : 18 * Λband k * (L : ℝ) ^ (-(4 : ℝ) / 3) ≤ 18 * (2 ^ k * Mband k) * (16 / c ^ 4) :=
      mul_le_mul (by linarith) hb2 hrp0 (by positivity)
    have e : 384 * 2 ^ k * Mband k / c ^ 4 =
        96 * Mband k / c ^ 4 * 2 ^ k + 18 * (2 ^ k * Mband k) * (16 / c ^ 4) := by
      field_simp; ring
    have t1 : 96 * Mband k / c ^ 4 ≤ 96 * Mband k / c ^ 4 * 2 ^ k :=
      le_mul_of_one_le_right (by positivity) h2k
    linarith
  have hbr0 : 0 ≤ 24 * Mband k / (L : ℝ) ^ 2 + 18 * Λband k * (L : ℝ) ^ (-(4 : ℝ) / 3) := by
    positivity
  unfold siteErr
  calc ((cornerDepth β Lr : ℕ) : ℝ) * |(L : ℝ) - Lr| *
        (24 * Mband k / (L : ℝ) ^ 2 + 18 * Λband k * (L : ℝ) ^ (-(4 : ℝ) / 3))
      ≤ (2 * ((1 + |κ|) * (1 + u) ^ 3 * c)) * (4 * c ^ 2) * (384 * 2 ^ k * Mband k / c ^ 4) :=
        mul_le_mul (mul_le_mul hD hLL (abs_nonneg _) (by positivity)) hbr hbr0 (by positivity)
    _ = 3072 * 2 ^ k * Mband k * ((1 + |κ|) * (1 + u) ^ 3) / c := by field_simp; ring
    _ ≤ 4096 * 2 ^ k * Mband k * ((1 + |κ|) * (1 + u) ^ 3) / c := by gcongr; norm_num

/-- **The cross-rank error is eventually `≤ poly(log₂ L_r) 2^{-k}`**, for the cross-rank weight
bound `δ_w(j) = K (1 + log₂ L_r)^A (|L - L_r|/L_r)^{1/4} (1 + Σ|β|)^j` (the form of
`CrossRankStability`), across one rank window (`L ≤ L_r ≤ 2L`, `L_r - L ≤ 4 L_r^{2/3}`) whose band
satisfies `2^{(8k)³} ≤ L_r^{2/3}`. -/
theorem crossErr_tiny {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) (Kx Ax : ℝ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ L Lr : ℕ, (2 : ℝ) ^ 512 ≤ Lr →
      (∀ a, 4 * (freeE (2 * β a) Lr + 1) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3)) →
      (2 : ℝ) ^ ((8 * k) ^ 3) ≤ (Lr : ℝ) ^ ((2 : ℝ) / 3) → L ≤ Lr → (Lr : ℝ) ≤ 2 * L →
      (Lr : ℝ) - L ≤ 4 * (Lr : ℝ) ^ ((2 : ℝ) / 3) → 8 * cornerDepth β Lr ≤ Lr →
      CornerLocalize.crossErr k Lr (cornerDepth β Lr) k (refWeights β Lr (cornerDepth β Lr))
        (fun j => Kx * (1 + Real.logb 2 Lr) ^ Ax * (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) *
          (1 + ∑ a, |β a|) ^ j) L ≤
      (|Kx| * (1 + Real.logb 2 Lr) ^ |Ax| +
        traceBound β Lr * (1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) *
        (2 : ℝ) ^ (-(k : ℝ)) := by
  have hS : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
  have hS' : 0 ≤ ∑ a, |β a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  obtain ⟨k₁, hk₁⟩ := eventually_poly_geom_le (3 * (1 + ∑ a, |β a|)) (by positivity) 1
  obtain ⟨k₂, hk₂⟩ :=
    eventually_poly_geom_le ((1 + ∑ a, β a) * (1 + 3 * ∑ a, β a)) (by positivity) 1
  refine ⟨max 1 (max k₁ k₂), fun k hk L Lr hL hcond hkLr hLLr hLr2 hLLr4 _h8 => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨hk1, hkk₁, hkk₂⟩ := hk
  rw [two_rpow_neg_nat]
  have hLr1 : 1 ≤ Lr := by
    have : (1 : ℝ) ≤ Lr := le_trans (one_le_pow₀ (by norm_num)) hL
    exact_mod_cast this
  have hk3 := k_le_cube k
  have hk23 := sq_le_cube hk1
  have hk12 := k_le_sq k
  have hM := Mband_le_sharp hk1
  have hM0 := Mband_nonneg k
  have hMb1 : (1 : ℝ) ≤ 2 ^ (32 * k ^ 2 + 3 * k + 5) := one_le_pow₀ (by norm_num)
  have hu0 := logb_nat_nonneg Lr
  have hT := traceBound_nonneg hβ Lr
  have hc := window_cbrt_ge hkLr
  unfold crossErr
  rw [add_mul]
  refine add_le_add ?_ ?_
  · -- the word weights
    have hZ0 : 0 ≤ |Kx| * (1 + Real.logb 2 Lr) ^ |Ax| :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
    have hKA : Kx * (1 + Real.logb 2 Lr) ^ Ax ≤ |Kx| * (1 + Real.logb 2 Lr) ^ |Ax| := by
      have h0 : 0 ≤ (1 + Real.logb 2 Lr) ^ Ax := Real.rpow_nonneg (by linarith) _
      calc Kx * (1 + Real.logb 2 Lr) ^ Ax ≤ |Kx| * (1 + Real.logb 2 Lr) ^ Ax :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |Kx| * (1 + Real.logb 2 Lr) ^ |Ax| :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self _)) (abs_nonneg _)
    have hρ := rho_quarter_le hLLr (by omega) hkLr hLLr4
    have hterm : ∀ j ∈ Finset.range (k + 1),
        Kx * (1 + Real.logb 2 Lr) ^ Ax * (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) *
          (1 + ∑ a, |β a|) ^ j * (3 * Mband k) ^ j ≤
        |Kx| * (1 + Real.logb 2 Lr) ^ |Ax| * (2 / 2 ^ (64 * k ^ 3) *
          ((3 * (1 + ∑ a, |β a|)) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 5)) ^ k)) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hX0 : 0 ≤ (1 + ∑ a, |β a|) ^ j * (3 * Mband k) ^ j := by positivity
      have hbase : (1 + ∑ a, |β a|) * (3 * Mband k) ≤
          3 * (1 + ∑ a, |β a|) * 2 ^ (32 * k ^ 2 + 3 * k + 5) := by
        nlinarith [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 3 * (1 + ∑ a, |β a|))]
      have hpow : (1 + ∑ a, |β a|) ^ j * (3 * Mband k) ^ j ≤
          (3 * (1 + ∑ a, |β a|)) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 5)) ^ k := by
        rw [← mul_pow, ← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) hbase j).trans
          (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) hMb1) hjk)
      have hρ0 : 0 ≤ (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) :=
        Real.rpow_nonneg (by positivity) _
      calc Kx * (1 + Real.logb 2 Lr) ^ Ax * (|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) *
            (1 + ∑ a, |β a|) ^ j * (3 * Mband k) ^ j
          = (Kx * (1 + Real.logb 2 Lr) ^ Ax) * ((|(L : ℝ) - Lr| / Lr) ^ ((1 : ℝ) / 4) *
            ((1 + ∑ a, |β a|) ^ j * (3 * Mband k) ^ j)) := by ring
        _ ≤ _ := mul_le_mul hKA (mul_le_mul hρ hpow hX0 (by positivity))
            (mul_nonneg hρ0 hX0) hZ0
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h4 := hk₁ k hkk₁
    calc ((k + 1 : ℕ) : ℝ) * (|Kx| * (1 + Real.logb 2 Lr) ^ |Ax| * (2 / 2 ^ (64 * k ^ 3) *
          ((3 * (1 + ∑ a, |β a|)) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 5)) ^ k)))
        = 2 * ((((k : ℝ) + 1) ^ 1 * (3 * (1 + ∑ a, |β a|)) ^ k) *
            (2 ^ (32 * k ^ 2 + 3 * k + 5)) ^ k) / 2 ^ (64 * k ^ 3) *
            (|Kx| * (1 + Real.logb 2 Lr) ^ |Ax|) := by push_cast; ring
      _ ≤ 2 * (2 ^ (k * k) * (2 ^ (32 * k ^ 2 + 3 * k + 5)) ^ k) / 2 ^ (64 * k ^ 3) *
            (|Kx| * (1 + Real.logb 2 Lr) ^ |Ax|) := by gcongr
      _ ≤ _ := by
          rw [← pow_mul, ← pow_add, ← pow_succ']
          exact pow_div_le hZ0 (by nlinarith)
  · -- the site values
    have hLip := sitePolyLip_refWeights_le hβ hL hcond (cornerDepth β Lr) k k
    have hsite := siteErr_cornerDepth_le β (k := k) hLLr hLr1 hLr2 hLLr4
    have hLr0 : (0 : ℝ) < L := by
      have h1 : (1 : ℝ) ≤ Lr := by exact_mod_cast hLr1
      linarith only [h1, hLr2]
    have hsite0 : 0 ≤ siteErr k Lr (cornerDepth β Lr) L := by
      unfold siteErr
      have := Real.rpow_nonneg hLr0.le (-(4 : ℝ) / 3)
      have := Λband_nonneg k
      positivity
    have hW0 : 0 ≤ (1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3 := by
      have := abs_nonneg (depthConst β)
      have : 0 ≤ 1 + Real.logb 2 Lr := by linarith
      positivity
    have hc0 : (0 : ℝ) < (Lr : ℝ) ^ ((1 : ℝ) / 3) := lt_of_lt_of_le (by positivity) hc
    have h1 : 1 + 3 * (∑ a, β a) * Mband k ≤
        (1 + 3 * ∑ a, β a) * 2 ^ (32 * k ^ 2 + 3 * k + 5) := by
      nlinarith [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 3 * ∑ a, β a)]
    have h2 : (1 + 3 * (∑ a, β a) * Mband k) ^ k ≤
        (1 + 3 * ∑ a, β a) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 5)) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 k
    have h3 : 1 + ∑ a, β a ≤ (1 + ∑ a, β a) ^ k := le_self_pow₀ (by linarith) (by omega)
    have h4 := hk₂ k hkk₂
    calc sitePolyLip (refWeights β Lr (cornerDepth β Lr)) k (3 * Mband k) *
          siteErr k Lr (cornerDepth β Lr) L
        ≤ ((k + 1) * (1 + ∑ a, β a) * (1 + 3 * (∑ a, β a) * Mband k) ^ k * traceBound β Lr) *
            (4096 * 2 ^ k * Mband k * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) /
              (Lr : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul hLip hsite hsite0 (by positivity)
      _ ≤ ((k + 1) * (1 + ∑ a, β a) ^ k *
            ((1 + 3 * ∑ a, β a) ^ k * (2 ^ (32 * k ^ 2 + 3 * k + 5)) ^ k) * traceBound β Lr) *
            (4096 * 2 ^ k * 2 ^ (32 * k ^ 2 + 3 * k + 5) *
              ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) /
              (Lr : ℝ) ^ ((1 : ℝ) / 3)) := by gcongr
      _ = 2 ^ 12 * 2 ^ k * ((((k : ℝ) + 1) ^ 1 * ((1 + ∑ a, β a) * (1 + 3 * ∑ a, β a)) ^ k)) *
            (2 ^ (32 * k ^ 2 + 3 * k + 5)) ^ k * 2 ^ (32 * k ^ 2 + 3 * k + 5) /
            (Lr : ℝ) ^ ((1 : ℝ) / 3) *
            (traceBound β Lr * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3)) := by
          rw [mul_pow]; ring
      _ ≤ 2 ^ 12 * 2 ^ k * 2 ^ (k * k) *
            (2 ^ (32 * k ^ 2 + 3 * k + 5)) ^ k * 2 ^ (32 * k ^ 2 + 3 * k + 5) /
            2 ^ (256 * k ^ 3) *
            (traceBound β Lr * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3)) := by
          gcongr
      _ ≤ traceBound β Lr * ((1 + |depthConst β|) * (1 + Real.logb 2 Lr) ^ 3) * (1 / 2 ^ k) := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
          exact pow_div_le (by positivity) (by nlinarith)
      _ = _ := by ring

end MellinAveraging.WhiteNoiseLimit.CornerModel

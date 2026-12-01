import Mathlib

/-!
# The per-bond moment lemma (input I5′, step 1; PROOF_I5prime.md §3, Lemma 3.1)

For a bond `j` of the tridiagonal model the Dumitriu–Edelman variable `b = χ_{2j}/√2` has even
moments `E b^{2m} = D_j(m) = Π_{k<m}(j+k)` (`dePoch`), and the Gaussian bond `b = μ + √σ r` has
`E b^{2m} = G(μ,σ;m) = Σ_{k≤m} C(2m,2k) μ^{2(m-k)} σ^k (2k-1)!!` (`gaussEvenMom`). With
`μ² + σ = j` (matched second moments) and `¼ - 1/(16j) ≤ σ ≤ ¼` (Lemma 3.0):

* (o) `gaussEvenMom_zero`, `gaussEvenMom_one`, `dePoch_zero`, `dePoch_one`: `ρ(0) = ρ(1) = 1`;
* (a) `pow_le_dePoch`, `dePoch_le`, `pow_le_gaussEvenMom`, `gaussEvenMom_le`;
* (b) **`abs_log_ratio_le`**: `|log(G(m)/D(m))| ≤ 8 m³/j²` for `2 ≤ m`, `m² ≤ j`.

The proof of (b) writes `G(m) = μ^{2m} Σ_k (λ^k/k!) P_k` (`λ = 2m²σ/μ²`,
`P_k = Π_{i<2k}(1 - i/(2m))`, `gaussEvenMom_eq_poisson`) and compares with Poisson sums
`Σ_k (k)_r λ^k/k! = λ^r e^λ` (`hasSum_descFactorial_mul_pow_div`).
-/

open Finset Real

namespace MellinAveraging.I5Compare

/-! ### Definitions and the trivial cases -/

/-- `D_j(m) = Π_{k<m}(j+k) = Γ(j+m)/Γ(j)`, the `m`-th moment of `χ²_{2j}/2`. -/
def dePoch (j : ℝ) (m : ℕ) : ℝ := ∏ k ∈ range m, (j + k)

/-- `G(μ,σ;m) = Σ_{k≤m} C(2m,2k) μ^{2(m-k)} σ^k (2k-1)!!`, the `2m`-th moment of `μ + √σ r`. -/
def gaussEvenMom (μ σ : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1),
    ((2 * m).choose (2 * k) : ℝ) * μ ^ (2 * (m - k)) * σ ^ k * ((2 * k - 1).doubleFactorial : ℝ)

@[simp] lemma dePoch_zero (j : ℝ) : dePoch j 0 = 1 := by simp [dePoch]

@[simp] lemma dePoch_one (j : ℝ) : dePoch j 1 = j := by simp [dePoch]

@[simp] lemma gaussEvenMom_zero (μ σ : ℝ) : gaussEvenMom μ σ 0 = 1 := by simp [gaussEvenMom]

lemma gaussEvenMom_one (μ σ : ℝ) : gaussEvenMom μ σ 1 = μ ^ 2 + σ := by
  simp [gaussEvenMom, Finset.sum_range_succ]

/-! ### Bounds on `D_j(m)` -/

lemma pow_le_dePoch {j : ℝ} (hj : 0 ≤ j) (m : ℕ) : j ^ m ≤ dePoch j m := by
  unfold dePoch
  calc j ^ m = ∏ _k ∈ range m, j := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hj) fun k _ => by
        linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

lemma dePoch_eq (j : ℝ) (hj : 0 < j) (m : ℕ) : dePoch j m = j ^ m * ∏ k ∈ range m, (1 + k / j) := by
  unfold dePoch
  have hc : j ^ m = ∏ _k ∈ range m, j := by rw [Finset.prod_const, Finset.card_range]
  rw [hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  field_simp

lemma log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + x)
  linarith

lemma le_log_one_add {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 ≤ Real.log (1 + x) := by
  have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < 1 + x)
  have h2 : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring]
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx 3]
  linarith

lemma sum_range_id_real (m : ℕ) : ∑ k ∈ range m, (k : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_sq_le (m : ℕ) : ∑ k ∈ range m, (k : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 / 3 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- `log D_j(m) = m log j + m(m-1)/(2j) - θ m³/(3j²)`, `θ ∈ [0,1]`. -/
lemma log_dePoch_bounds {j : ℝ} (hj : 0 < j) (m : ℕ) :
    (m : ℝ) * Real.log j + m * (m - 1) / (2 * j) - (m : ℝ) ^ 3 / (3 * j ^ 2) ≤
      Real.log (dePoch j m) ∧
    Real.log (dePoch j m) ≤ (m : ℝ) * Real.log j + m * (m - 1) / (2 * j) := by
  have hpos : ∀ k ∈ range m, 0 < 1 + (k : ℝ) / j := fun k _ => by positivity
  rw [dePoch_eq j hj, Real.log_mul (by positivity) (Finset.prod_pos hpos).ne', Real.log_pow,
    Real.log_prod (fun k hk => (hpos k hk).ne')]
  have hsum : ∑ k ∈ range m, (k : ℝ) / j = m * (m - 1) / (2 * j) := by
    rw [← Finset.sum_div, sum_range_id_real]; field_simp
  have hsq : ∑ k ∈ range m, ((k : ℝ) / j) ^ 2 ≤ (m : ℝ) ^ 3 / (3 * j ^ 2) := by
    simp_rw [div_pow]
    rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := sum_range_sq_le m
    nlinarith [sq_nonneg j]
  constructor
  · have h1 : ∑ k ∈ range m, ((k : ℝ) / j - ((k : ℝ) / j) ^ 2) ≤
        ∑ k ∈ range m, Real.log (1 + k / j) :=
      Finset.sum_le_sum fun k _ => le_log_one_add (by positivity)
    rw [Finset.sum_sub_distrib, hsum] at h1
    linarith
  · have h1 : ∑ k ∈ range m, Real.log (1 + k / j) ≤ ∑ k ∈ range m, (k : ℝ) / j :=
      Finset.sum_le_sum fun k _ => log_one_add_le (by positivity)
    rw [hsum] at h1
    linarith

/-! ### Combinatorics of the Gaussian moments -/

lemma cast_descFactorial (n r : ℕ) :
    ((n.descFactorial r : ℕ) : ℝ) = ∏ i ∈ range r, ((n : ℝ) - i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
    by_cases h : r ≤ n
    · rw [Nat.cast_sub h]
    · push Not at h
      have h0 : n.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h
      have : ∏ i ∈ range r, ((n : ℝ) - i) = 0 := by rw [← ih, h0, Nat.cast_zero]
      rw [this]; simp

/-- `C(2m,2k)(2k-1)!! · 2^k k! = (2m)_{2k}` (falling factorial). -/
lemma choose_mul_doubleFactorial (m k : ℕ) :
    (2 * m).choose (2 * k) * (2 * k - 1).doubleFactorial * (2 ^ k * k.factorial) =
      (2 * m).descFactorial (2 * k) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h1 : (2 * (k' + 1)).factorial = (2 * (k' + 1)).doubleFactorial * (2 * (k' + 1) - 1).doubleFactorial := by
      have := Nat.factorial_eq_mul_doubleFactorial (2 * k' + 1)
      rw [show 2 * k' + 1 + 1 = 2 * (k' + 1) by ring] at this
      rw [this, show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega]
    rw [h1, Nat.doubleFactorial_two_mul]
    ring

lemma choose_doubleFactorial_real (m k : ℕ) :
    ((2 * m).choose (2 * k) : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) =
      ((2 * m).descFactorial (2 * k) : ℝ) / (2 ^ k * k.factorial) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast choose_mul_doubleFactorial m k

lemma two_pow_mul_descFactorial_le (m : ℕ) : ∀ k, k ≤ m →
    2 ^ k * m.descFactorial k ≤ (2 * m).descFactorial (2 * k)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := two_pow_mul_descFactorial_le m k (by omega)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, pow_succ]
    have h1 : 2 * (m - k) ≤ (2 * m - (2 * k + 1)) * (2 * m - 2 * k) := by
      have : 1 ≤ 2 * m - (2 * k + 1) := by omega
      have : 2 * m - 2 * k = 2 * (m - k) := by omega
      nlinarith
    calc 2 ^ k * 2 * ((m - k) * m.descFactorial k)
        = (2 * (m - k)) * (2 ^ k * m.descFactorial k) := by ring
      _ ≤ ((2 * m - (2 * k + 1)) * (2 * m - 2 * k)) * (2 * m).descFactorial (2 * k) :=
          Nat.mul_le_mul h1 ih
      _ = _ := by ring

/-! ### (a): the two-sided bounds -/

/-- `(μ² + σ)^m ≤ G(μ,σ;m)` (the even moments dominate the powers of the second moment). -/
theorem pow_le_gaussEvenMom {μ σ : ℝ} (hσ : 0 ≤ σ) (m : ℕ) :
    (μ ^ 2 + σ) ^ m ≤ gaussEvenMom μ σ m := by
  rw [add_comm, add_pow]
  unfold gaussEvenMom
  refine Finset.sum_le_sum fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : (m.choose k : ℝ) ≤ ((2 * m).choose (2 * k) : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) := by
    rw [choose_doubleFactorial_real, le_div_iff₀ (by positivity)]
    have h := two_pow_mul_descFactorial_le m k hkm
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    have : (m.choose k : ℝ) * (2 ^ k * k.factorial) =
        ((2 ^ k * (k.factorial * m.choose k) : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact_mod_cast h
  have hpow : (μ ^ 2) ^ (m - k) = μ ^ (2 * (m - k)) := by rw [← pow_mul]
  rw [hpow]
  have h0 : 0 ≤ σ ^ k * μ ^ (2 * (m - k)) := by
    have : 0 ≤ μ ^ (2 * (m - k)) := by rw [pow_mul]; positivity
    positivity
  calc σ ^ k * μ ^ (2 * (m - k)) * (m.choose k : ℝ)
      ≤ σ ^ k * μ ^ (2 * (m - k)) *
          (((2 * m).choose (2 * k) : ℝ) * ((2 * k - 1).doubleFactorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hc h0
    _ = _ := by ring

/-- `G(μ,σ;m) ≤ μ^{2m} e^{2m²σ/μ²}`. -/
theorem gaussEvenMom_le {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 ≤ σ) (m : ℕ) :
    gaussEvenMom μ σ m ≤ μ ^ (2 * m) * Real.exp (2 * m ^ 2 * (σ / μ ^ 2)) := by
  set q : ℝ := σ / μ ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hterm : ∀ k ∈ range (m + 1),
      ((2 * m).choose (2 * k) : ℝ) * μ ^ (2 * (m - k)) * σ ^ k * ((2 * k - 1).doubleFactorial : ℝ)
        ≤ μ ^ (2 * m) * ((2 * m ^ 2 * q) ^ k / k.factorial) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hσk : σ ^ k = μ ^ (2 * k) * q ^ k := by
      rw [hq, div_pow, ← pow_mul]; field_simp
    have hμ2 : μ ^ (2 * (m - k)) * μ ^ (2 * k) = μ ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    have hd : ((2 * m).descFactorial (2 * k) : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ (2 * k) := by
      exact_mod_cast Nat.descFactorial_le_pow _ _
    calc ((2 * m).choose (2 * k) : ℝ) * μ ^ (2 * (m - k)) * σ ^ k *
          ((2 * k - 1).doubleFactorial : ℝ)
        = μ ^ (2 * m) * q ^ k * (((2 * m).descFactorial (2 * k) : ℝ) / (2 ^ k * k.factorial)) := by
          rw [← choose_doubleFactorial_real, hσk, ← hμ2]; ring
      _ ≤ μ ^ (2 * m) * q ^ k * (((2 * m : ℕ) : ℝ) ^ (2 * k) / (2 ^ k * k.factorial)) := by
          gcongr
      _ = μ ^ (2 * m) * ((2 * m ^ 2 * q) ^ k / k.factorial) := by
          push_cast; rw [pow_mul]; field_simp; ring
  calc gaussEvenMom μ σ m ≤ ∑ k ∈ range (m + 1), μ ^ (2 * m) * ((2 * m ^ 2 * q) ^ k / k.factorial) :=
        Finset.sum_le_sum hterm
    _ = μ ^ (2 * m) * ∑ k ∈ range (m + 1), (2 * m ^ 2 * q) ^ k / k.factorial := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _)
        (by rw [pow_mul]; positivity)

/-! ### (b): the Poisson form -/

/-- `P_k = Π_{i<2k}(1 - i/(2m))`. -/
noncomputable def poisP (m k : ℕ) : ℝ := ∏ i ∈ range (2 * k), (1 - (i : ℝ) / (2 * m))

/-- `c_k = k(2k-1)/(2m) = Σ_{i<2k} i/(2m)`. -/
noncomputable def poisC (m k : ℕ) : ℝ := (k : ℝ) * (2 * k - 1) / (2 * m)

lemma sum_range_div (m k : ℕ) : ∑ i ∈ range (2 * k), (i : ℝ) / (2 * m) = poisC m k := by
  rw [← Finset.sum_div, sum_range_id_real, poisC]; push_cast; ring

lemma descFactorial_eq_poisP {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((2 * m).descFactorial (2 * k) : ℝ) = (2 * m : ℝ) ^ (2 * k) * poisP m k := by
  have hm' : (0 : ℝ) < 2 * m := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                   linarith
  rw [cast_descFactorial, poisP]
  push_cast
  calc ∏ i ∈ range (2 * k), (2 * (m : ℝ) - i)
      = ∏ i ∈ range (2 * k), ((2 * m : ℝ) * (1 - (i : ℝ) / (2 * m))) :=
        Finset.prod_congr rfl fun i _ => by field_simp
    _ = (∏ _i ∈ range (2 * k), (2 * m : ℝ)) * ∏ i ∈ range (2 * k), (1 - (i : ℝ) / (2 * m)) :=
        Finset.prod_mul_distrib
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

lemma poisP_eq_zero {m k : ℕ} (hm : 1 ≤ m) (hk : m < k) : poisP m k = 0 := by
  unfold poisP
  refine Finset.prod_eq_zero (i := 2 * m) (Finset.mem_range.mpr (by omega)) ?_
  have : (0 : ℝ) < m := by exact_mod_cast hm
  push_cast
  field_simp
  ring

/-- **Poisson form**: `G(μ,σ;m) = μ^{2m} Σ_{k≤m} (λ^k/k!) P_k`, `λ = 2m²σ/μ²`. -/
theorem gaussEvenMom_eq_poisson {μ σ : ℝ} (hμ : 0 < μ) {m : ℕ} (hm : 1 ≤ m) :
    gaussEvenMom μ σ m = μ ^ (2 * m) *
      ∑ k ∈ range (m + 1), (2 * m ^ 2 * (σ / μ ^ 2)) ^ k / k.factorial * poisP m k := by
  unfold gaussEvenMom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hσk : σ ^ k = μ ^ (2 * k) * (σ / μ ^ 2) ^ k := by
    rw [div_pow, ← pow_mul]; field_simp
  have hμ2 : μ ^ (2 * (m - k)) * μ ^ (2 * k) = μ ^ (2 * m) := by
    rw [← pow_add]; congr 1; omega
  have e1 : ((2 * m).choose (2 * k) : ℝ) * μ ^ (2 * (m - k)) * σ ^ k *
      ((2 * k - 1).doubleFactorial : ℝ) =
      μ ^ (2 * m) * (σ / μ ^ 2) ^ k * (((2 * m).descFactorial (2 * k) : ℝ) / (2 ^ k * k.factorial)) := by
    rw [← choose_doubleFactorial_real, hσk, ← hμ2]; ring
  rw [e1, descFactorial_eq_poisP hm, pow_mul]
  field_simp
  ring

/-! ### Products `Π(1 - a_i)`: Weierstrass and Bonferroni -/

lemma prod_one_sub_bounds (a : ℕ → ℝ) (n : ℕ) (h0 : ∀ i < n, 0 ≤ a i) (h1 : ∀ i < n, a i ≤ 1) :
    1 - ∑ i ∈ range n, a i ≤ ∏ i ∈ range n, (1 - a i) ∧
    ∏ i ∈ range n, (1 - a i) ≤ 1 - ∑ i ∈ range n, a i + (∑ i ∈ range n, a i) ^ 2 / 2 ∧
    0 ≤ ∏ i ∈ range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨l, u, p⟩ := ih (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega))
    have ha0 := h0 n (by omega)
    have ha1 := h1 n (by omega)
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    set P := ∏ i ∈ range n, (1 - a i)
    set s := ∑ i ∈ range n, a i
    have hs : 0 ≤ s := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_range.mp hi |>.trans (by omega))
    refine ⟨?_, ?_, mul_nonneg p (by linarith)⟩
    · nlinarith [mul_le_mul_of_nonneg_right l (by linarith : 0 ≤ 1 - a n)]
    · have := mul_le_mul_of_nonneg_right u (by linarith : 0 ≤ 1 - a n)
      nlinarith [mul_nonneg ha0 (sq_nonneg s)]

lemma poisP_bounds {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    1 - poisC m k ≤ poisP m k ∧ poisP m k ≤ 1 - poisC m k + (if 2 ≤ k then poisC m k ^ 2 / 2 else 0) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hk : k ≤ m
  · have hb := prod_one_sub_bounds (fun i => (i : ℝ) / (2 * m)) (2 * k)
      (fun i _ => by positivity) (fun i hi => by
        rw [div_le_one (by positivity)]
        have : (i : ℝ) < 2 * k := by exact_mod_cast hi
        have : (k : ℝ) ≤ m := by exact_mod_cast hk
        linarith)
    rw [sum_range_div] at hb
    refine ⟨hb.1, ?_⟩
    split_ifs with h2
    · exact hb.2.1
    · interval_cases k
      · simp [poisP, poisC]
      · apply le_of_eq
        simp [poisP, poisC, Finset.prod_range_succ]
        field_simp
        ring
  · push Not at hk
    rw [poisP_eq_zero hm hk]
    have hc : 1 ≤ poisC m k := by
      unfold poisC
      rw [le_div_iff₀ (by positivity)]
      have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
      nlinarith
    refine ⟨by linarith, ?_⟩
    split_ifs <;> nlinarith [sq_nonneg (poisC m k - 1)]

/-! ### Poisson sums `Σ_k (k)_r λ^k/k! = λ^r e^λ` -/

lemma hasSum_exp_div (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  rwa [← Real.exp_eq_exp_ℝ] at h

lemma hasSum_descFactorial_mul_pow_div (r : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ => (k.descFactorial r : ℝ) * x ^ k / k.factorial) (x ^ r * Real.exp x) := by
  rw [← hasSum_nat_add_iff' r]
  have h0 : ∑ i ∈ range r, ((i.descFactorial r : ℕ) : ℝ) * x ^ i / i.factorial = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi)]; simp
  rw [h0, sub_zero]
  have h1 : ∀ n : ℕ, ((n + r).descFactorial r : ℝ) * x ^ (n + r) / (n + r).factorial =
      x ^ r * (x ^ n / n.factorial) := by
    intro n
    have hf := Nat.factorial_mul_descFactorial (n := n + r) (k := r) (by omega)
    rw [Nat.add_sub_cancel] at hf
    have hf' : ((n + r).factorial : ℝ) = n.factorial * ((n + r).descFactorial r : ℝ) := by
      exact_mod_cast hf.symm
    rw [hf', pow_add]
    have : ((n + r).descFactorial r : ℝ) ≠ 0 := by
      have : 0 < (n + r).descFactorial r := Nat.descFactorial_pos.mpr (by omega)
      exact_mod_cast this.ne'
    field_simp
  simp_rw [h1]
  exact (hasSum_exp_div x).mul_left _

lemma cast_descFactorial_two (k : ℕ) : ((k.descFactorial 2 : ℕ) : ℝ) = k * (k - 1) := by
  rw [cast_descFactorial]; simp [Finset.prod_range_succ]

lemma cast_descFactorial_three (k : ℕ) :
    ((k.descFactorial 3 : ℕ) : ℝ) = k * (k - 1) * (k - 2) := by
  rw [cast_descFactorial]; simp [Finset.prod_range_succ]

lemma cast_descFactorial_four (k : ℕ) :
    ((k.descFactorial 4 : ℕ) : ℝ) = k * (k - 1) * (k - 2) * (k - 3) := by
  rw [cast_descFactorial]; simp [Finset.prod_range_succ]

/-- `Σ_k c_k λ^k/k! = (2λ² + λ) e^λ/(2m)`. -/
lemma hasSum_poisC (m : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ => poisC m k * (x ^ k / k.factorial))
      ((2 * x ^ 2 + x) * Real.exp x / (2 * m)) := by
  have h2 := hasSum_descFactorial_mul_pow_div 2 x
  have h1 := hasSum_descFactorial_mul_pow_div 1 x
  have h := ((h2.mul_left 2).add h1).div_const (2 * m)
  convert h using 1
  · funext k
    rw [cast_descFactorial_two]
    simp only [Nat.descFactorial_one, poisC]
    ring
  · ring

/-- The weights of the fourth-order remainder: `Σ_k ((k)_4 + 6(k)_3 + 8(k)_2) λ^k/k!`. -/
lemma hasSum_rem (x : ℝ) :
    HasSum (fun k : ℕ => ((k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ) +
      8 * (k.descFactorial 2 : ℝ)) * (x ^ k / k.factorial))
      ((x ^ 4 + 6 * x ^ 3 + 8 * x ^ 2) * Real.exp x) := by
  have h := ((hasSum_descFactorial_mul_pow_div 4 x).add
    ((hasSum_descFactorial_mul_pow_div 3 x).mul_left 6)).add
    ((hasSum_descFactorial_mul_pow_div 2 x).mul_left 8)
  convert h using 1
  · funext k; ring
  · ring

lemma poisC_sq_le {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    poisC m k ^ 2 ≤ ((k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ) +
      8 * (k.descFactorial 2 : ℝ)) / (m : ℝ) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [cast_descFactorial_two, cast_descFactorial_three, cast_descFactorial_four, poisC,
    div_pow, le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((k : ℝ)), mul_pos hm' hm', sq_nonneg ((m : ℝ) * k)]

/-! ### The Poisson sum `A = Σ_k (λ^k/k!) P_k` -/

/-- `A = Σ_{k≤m} (λ^k/k!) P_k`. -/
noncomputable def poisA (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), x ^ k / k.factorial * poisP m k

lemma hasSum_poisA {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / k.factorial * poisP m k) (poisA m x) := by
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [poisP_eq_zero hm (by simpa using hk), mul_zero]

/-- `e^λ(1 - y) ≤ A ≤ e^λ(1 - y + z)`, `y = (2λ²+λ)/(2m)`, `z = (λ⁴+6λ³+8λ²)/(2m²)`. -/
theorem poisA_bounds {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x * (1 - (2 * x ^ 2 + x) / (2 * m)) ≤ poisA m x ∧
    poisA m x ≤ Real.exp x * (1 - (2 * x ^ 2 + x) / (2 * m) +
      (x ^ 4 + 6 * x ^ 3 + 8 * x ^ 2) / (2 * (m : ℝ) ^ 2)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : ∀ k : ℕ, 0 ≤ x ^ k / k.factorial := fun k => by positivity
  have hlow : HasSum (fun k : ℕ => x ^ k / k.factorial - poisC m k * (x ^ k / k.factorial))
      (Real.exp x - (2 * x ^ 2 + x) * Real.exp x / (2 * m)) :=
    (hasSum_exp_div x).sub (hasSum_poisC m x)
  constructor
  · have := hasSum_le (fun k => by
      have hb := (poisP_bounds hm k).1
      have : x ^ k / k.factorial - poisC m k * (x ^ k / k.factorial) =
          x ^ k / k.factorial * (1 - poisC m k) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hb (hw k)) hlow (hasSum_poisA hm x)
    calc _ = Real.exp x - (2 * x ^ 2 + x) * Real.exp x / (2 * m) := by ring
      _ ≤ _ := this
  · have hup := hlow.add ((hasSum_rem x).div_const (2 * (m : ℝ) ^ 2))
    have := hasSum_le (fun k => by
      have hb := (poisP_bounds hm k).2
      have hrem : (if 2 ≤ k then poisC m k ^ 2 / 2 else 0) ≤
          ((k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ) +
            8 * (k.descFactorial 2 : ℝ)) / (2 * (m : ℝ) ^ 2) := by
        split_ifs with h2
        · have := poisC_sq_le hm h2
          rw [show ((k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ) +
            8 * (k.descFactorial 2 : ℝ)) / (2 * (m : ℝ) ^ 2) =
            (((k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ) +
            8 * (k.descFactorial 2 : ℝ)) / (m : ℝ) ^ 2) / 2 by field_simp]
          linarith
        · positivity
      have e : x ^ k / k.factorial - poisC m k * (x ^ k / k.factorial) +
          ((k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ) +
            8 * (k.descFactorial 2 : ℝ)) * (x ^ k / k.factorial) / (2 * (m : ℝ) ^ 2) =
          x ^ k / k.factorial * (1 - poisC m k + ((k.descFactorial 4 : ℝ) +
            6 * (k.descFactorial 3 : ℝ) + 8 * (k.descFactorial 2 : ℝ)) / (2 * (m : ℝ) ^ 2)) := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (hw k)) (hasSum_poisA hm x) hup
    calc poisA m x ≤ _ := this
      _ = _ := by ring

/-! ### (b): assembly -/

lemma log_one_sub_ge {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) : -a - 2 * a ^ 2 ≤ Real.log (1 - a) := by
  have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < 1 - a)
  have h2 : -a - 2 * a ^ 2 ≤ 1 - (1 - a)⁻¹ := by
    have ha : (1:ℝ) - a ≠ 0 := by linarith
    rw [show 1 - (1 - a)⁻¹ = -a / (1 - a) by field_simp; ring]
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg a, mul_nonneg h0 (sq_nonneg a)]
  linarith

lemma E_identity {M j σ x : ℝ} (hM : 0 < M) (hj : 0 < j) (hjs : 0 < j - σ)
    (hx : x = 2 * M ^ 2 * σ / (j - σ)) :
    -(M * (σ / j)) + x - (2 * x ^ 2 + x) / (2 * M) - M * (M - 1) / (2 * j) =
      M ^ 2 * ((2 * σ - 1 / 2) * j + σ / 2) / (j * (j - σ)) +
      M * ((1 / 2 - 2 * σ) * j - σ / 2 + σ ^ 2) / (j * (j - σ)) - x ^ 2 / M := by
  subst hx
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- The real-variable core of Lemma 3.1(b). -/
lemma log_ratio_core {M j σ x A logA logD : ℝ} (hM2 : 2 ≤ M) (hj : 1 ≤ j) (hmj : M ^ 2 ≤ j)
    (hσl : 1 / 4 - 1 / (16 * j) ≤ σ) (hσu : σ ≤ 1 / 4) (hx : x = 2 * M ^ 2 * σ / (j - σ))
    (hAl : Real.exp x * (1 - (2 * x ^ 2 + x) / (2 * M)) ≤ A)
    (hAu : A ≤ Real.exp x * (1 - (2 * x ^ 2 + x) / (2 * M) +
      (x ^ 4 + 6 * x ^ 3 + 8 * x ^ 2) / (2 * M ^ 2)))
    (hlogA : logA = Real.log A)
    (hDl : M * Real.log j + M * (M - 1) / (2 * j) - M ^ 3 / (3 * j ^ 2) ≤ logD)
    (hDu : logD ≤ M * Real.log j + M * (M - 1) / (2 * j)) :
    0 < A ∧ |M * Real.log j + M * Real.log (1 - σ / j) + logA - logD| ≤ 8 * M ^ 3 / j ^ 2 := by
  have hj0 : 0 < j := by linarith
  have hM0 : 0 < M := by linarith
  have hj16 : 1 / (16 * j) * j = 1 / 16 := by field_simp
  have hσl' : 1 / 4 * j - 1 / 16 ≤ σ * j := by
    have h := mul_le_mul_of_nonneg_right hσl hj0.le
    rw [sub_mul, hj16] at h; linarith
  have hσ0 : 3 / 16 ≤ σ := by nlinarith
  have hjs : 3 * j / 4 ≤ j - σ := by linarith
  have hjs0 : 0 < j - σ := by linarith
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxle : x ≤ 2 * M ^ 2 / (3 * j) := by
    have h : σ * (3 * j) ≤ j - σ := by nlinarith
    rw [hx, div_le_div_iff₀ hjs0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2 * M ^ 2)]
  have hxle' : x ≤ 2 / 3 := by
    refine hxle.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨y, hydef⟩ : ∃ y, y = (2 * x ^ 2 + x) / (2 * M) := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z, z = (x ^ 4 + 6 * x ^ 3 + 8 * x ^ 2) / (2 * M ^ 2) := ⟨_, rfl⟩
  rw [← hydef] at hAl hAu
  rw [← hzdef] at hAu
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hyx : y ≤ 7 * x / (6 * M) := by
    rw [hydef, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hxle' (by positivity : (0:ℝ) ≤ 12 * M * x)]
  have hyle : y ≤ 7 / 18 := by
    refine hyx.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hz0 : 0 ≤ z := by rw [hzdef]; positivity
  have hA0 : 0 < A := lt_of_lt_of_le (by have := Real.exp_pos x; nlinarith) hAl
  refine ⟨hA0, ?_⟩
  have hσj1 : σ / j < 1 := by rw [div_lt_one hj0]; linarith
  have hlog1l : -(σ / j) - 2 * (σ / j) ^ 2 ≤ Real.log (1 - σ / j) :=
    log_one_sub_ge (by positivity) (by rw [div_le_iff₀ hj0]; linarith)
  have hlog1u : Real.log (1 - σ / j) ≤ -(σ / j) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 - σ / j)
    linarith
  have hlogAl : x - y - 2 * y ^ 2 ≤ logA := by
    have h1 := Real.log_le_log (by have := Real.exp_pos x; nlinarith) hAl
    rw [Real.log_mul (Real.exp_pos x).ne' (by linarith), Real.log_exp] at h1
    have h2 := log_one_sub_ge hy0 (by linarith)
    rw [hlogA]; linarith
  have hlogAu : logA ≤ x - y + z := by
    have h1 := Real.log_le_log hA0 hAu
    rw [Real.log_mul (Real.exp_pos x).ne' (by linarith), Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 - y + z)
    rw [hlogA]; linarith
  have hM1l := mul_le_mul_of_nonneg_left hlog1l hM0.le
  have hM1u := mul_le_mul_of_nonneg_left hlog1u hM0.le
  have hEid := E_identity hM0 hj0 hjs0 hx
  rw [← hydef] at hEid
  have hden : 3 * j ^ 2 / 4 ≤ j * (j - σ) := by
    have := mul_le_mul_of_nonneg_left hjs hj0.le
    linarith [show j * (3 * j / 4) = 3 * j ^ 2 / 4 by ring]
  have hσju : σ * j ≤ 1 / 4 * j := mul_le_mul_of_nonneg_right hσu hj0.le
  have hs2u : σ ^ 2 ≤ 1 / 16 := by
    have := mul_le_mul hσu hσu (by linarith) (by norm_num); nlinarith
  have hs2l : (3 / 16) ^ 2 ≤ σ ^ 2 := by
    have := mul_le_mul hσ0 hσ0 (by norm_num) (by linarith); nlinarith
  have hn1 : |(2 * σ - 1 / 2) * j + σ / 2| ≤ 1 / 8 := by
    have e : (2 * σ - 1 / 2) * j + σ / 2 = 2 * (σ * j) - 1 / 2 * j + σ / 2 := by ring
    rw [e, abs_le]; constructor <;> linarith
  have hn2 : |(1 / 2 - 2 * σ) * j - σ / 2 + σ ^ 2| ≤ 1 / 8 := by
    have e : (1 / 2 - 2 * σ) * j - σ / 2 + σ ^ 2 = 1 / 2 * j - 2 * (σ * j) - σ / 2 + σ ^ 2 := by
      ring
    rw [e, abs_le]; constructor <;> linarith
  have hT1 : |M ^ 2 * ((2 * σ - 1 / 2) * j + σ / 2) / (j * (j - σ))| ≤ M ^ 2 / (6 * j ^ 2) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ M ^ 2),
      abs_of_pos (by positivity : 0 < j * (j - σ))]
    calc M ^ 2 * |(2 * σ - 1 / 2) * j + σ / 2| / (j * (j - σ))
        ≤ M ^ 2 * (1 / 8) / (3 * j ^ 2 / 4) := by gcongr
      _ = M ^ 2 / (6 * j ^ 2) := by field_simp; ring
  have hT2 : |M * ((1 / 2 - 2 * σ) * j - σ / 2 + σ ^ 2) / (j * (j - σ))| ≤ M / (6 * j ^ 2) := by
    rw [abs_div, abs_mul, abs_of_nonneg hM0.le, abs_of_pos (by positivity : 0 < j * (j - σ))]
    calc M * |(1 / 2 - 2 * σ) * j - σ / 2 + σ ^ 2| / (j * (j - σ))
        ≤ M * (1 / 8) / (3 * j ^ 2 / 4) := by gcongr
      _ = M / (6 * j ^ 2) := by field_simp; ring
  have hx2 : x ^ 2 / M ≤ 4 * M ^ 3 / (9 * j ^ 2) := by
    calc x ^ 2 / M ≤ (2 * M ^ 2 / (3 * j)) ^ 2 / M := by gcongr
      _ = 4 * M ^ 3 / (9 * j ^ 2) := by field_simp; ring
  have hx2' : 0 ≤ x ^ 2 / M := by positivity
  have hT1' := abs_le.mp hT1
  have hT2' := abs_le.mp hT2
  have hy2 : 2 * y ^ 2 ≤ 2 * M ^ 2 / j ^ 2 := by
    have h1 : y ≤ 7 * M / (9 * j) :=
      calc y ≤ 7 * x / (6 * M) := hyx
        _ ≤ 7 * (2 * M ^ 2 / (3 * j)) / (6 * M) := by gcongr
        _ = 7 * M / (9 * j) := by field_simp; ring
    calc 2 * y ^ 2 ≤ 2 * (7 * M / (9 * j)) ^ 2 := by gcongr
      _ = 2 * M ^ 2 / j ^ 2 * (49 / 81) := by field_simp; ring
      _ ≤ 2 * M ^ 2 / j ^ 2 := by
        have : 0 ≤ 2 * M ^ 2 / j ^ 2 := by positivity
        nlinarith
  have hσ2 : 2 * M * (σ / j) ^ 2 ≤ M / (8 * j ^ 2) := by
    have hs : σ ^ 2 ≤ 1 / 16 := by nlinarith
    calc 2 * M * (σ / j) ^ 2 = 2 * M * σ ^ 2 / j ^ 2 := by rw [div_pow]; ring
      _ ≤ 2 * M * (1 / 16) / j ^ 2 := by gcongr
      _ = M / (8 * j ^ 2) := by field_simp; ring
  have hzb : z ≤ 3 * M ^ 2 / j ^ 2 := by
    have hq : x ^ 2 + 6 * x ≤ 5 := by nlinarith
    have h1 : x ^ 4 + 6 * x ^ 3 + 8 * x ^ 2 ≤ 13 * x ^ 2 :=
      calc x ^ 4 + 6 * x ^ 3 + 8 * x ^ 2 = x ^ 2 * (x ^ 2 + 6 * x) + 8 * x ^ 2 := by ring
        _ ≤ x ^ 2 * 5 + 8 * x ^ 2 := by gcongr
        _ = 13 * x ^ 2 := by ring
    calc z ≤ 13 * x ^ 2 / (2 * M ^ 2) := by rw [hzdef]; gcongr
      _ ≤ 13 * (2 * M ^ 2 / (3 * j)) ^ 2 / (2 * M ^ 2) := by gcongr
      _ = 3 * M ^ 2 / j ^ 2 * (26 / 27) := by field_simp; ring
      _ ≤ 3 * M ^ 2 / j ^ 2 := by
        have : 0 ≤ 3 * M ^ 2 / j ^ 2 := by positivity
        nlinarith
  have hMM : M ≤ M ^ 3 := by nlinarith
  have hMM2 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have c1 : M ^ 2 / (6 * j ^ 2) ≤ M ^ 3 / (6 * j ^ 2) := by gcongr
  have c2 : M / (6 * j ^ 2) ≤ M ^ 3 / (6 * j ^ 2) := by gcongr
  have c3 : 2 * M ^ 2 / j ^ 2 ≤ 2 * M ^ 3 / j ^ 2 := by gcongr
  have c4 : M / (8 * j ^ 2) ≤ M ^ 3 / (8 * j ^ 2) := by gcongr
  have c5 : 3 * M ^ 2 / j ^ 2 ≤ 3 * M ^ 3 / j ^ 2 := by gcongr
  obtain ⟨W, hWdef⟩ : ∃ W, W = M ^ 3 / j ^ 2 := ⟨_, rfl⟩
  have hW : 0 ≤ W := by rw [hWdef]; positivity
  have d1 : M ^ 2 / (6 * j ^ 2) ≤ W / 6 := c1.trans (le_of_eq (by rw [hWdef]; ring))
  have d2 : M / (6 * j ^ 2) ≤ W / 6 := c2.trans (le_of_eq (by rw [hWdef]; ring))
  have d3 : 2 * y ^ 2 ≤ 2 * W := hy2.trans (c3.trans (le_of_eq (by rw [hWdef]; ring)))
  have d4 : 2 * M * (σ / j) ^ 2 ≤ W / 8 := hσ2.trans (c4.trans (le_of_eq (by rw [hWdef]; ring)))
  have d5 : z ≤ 3 * W := hzb.trans (c5.trans (le_of_eq (by rw [hWdef]; ring)))
  have d6 : x ^ 2 / M ≤ 4 * W / 9 := hx2.trans (le_of_eq (by rw [hWdef]; ring))
  have d7 : M ^ 3 / (3 * j ^ 2) = W / 3 := by rw [hWdef]; ring
  have d8 : 8 * M ^ 3 / j ^ 2 = 8 * W := by rw [hWdef]; ring
  obtain ⟨T1, hT1d⟩ : ∃ T, T = M ^ 2 * ((2 * σ - 1 / 2) * j + σ / 2) / (j * (j - σ)) := ⟨_, rfl⟩
  obtain ⟨T2, hT2d⟩ : ∃ T, T = M * ((1 / 2 - 2 * σ) * j - σ / 2 + σ ^ 2) / (j * (j - σ)) :=
    ⟨_, rfl⟩
  rw [← hT1d] at hT1'
  rw [← hT2d] at hT2'
  rw [← hT1d, ← hT2d] at hEid
  rw [d7] at hDl
  rw [d8, abs_le]
  constructor
  · linarith only [hM1l, hlogAl, hDu, hEid, hT1'.1, hT2'.1, d1, d2, d3, d4, d6, hx2', hW]
  · linarith only [hM1u, hlogAu, hDl, hEid, hT1'.2, hT2'.2, d1, d2, d5, d6, hx2', hW]

/-- **Lemma 3.1(b)**: `|log(G(m)/D(m))| ≤ 8 m³/j²` for `2 ≤ m`, `m² ≤ j`, when `μ² = j - σ` and
`¼ - 1/(16j) ≤ σ ≤ ¼`. -/
theorem abs_log_ratio_le {j σ μ : ℝ} (hj : 1 ≤ j) (hμ : 0 < μ) (hμσ : μ ^ 2 = j - σ)
    (hσl : 1 / 4 - 1 / (16 * j) ≤ σ) (hσu : σ ≤ 1 / 4) {m : ℕ} (hm2 : 2 ≤ m)
    (hmj : (m : ℝ) ^ 2 ≤ j) :
    |Real.log (gaussEvenMom μ σ m / dePoch j m)| ≤ 8 * (m : ℝ) ^ 3 / j ^ 2 := by
  have hj0 : 0 < j := by linarith
  have hm1 : 1 ≤ m := by omega
  have hM2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hx : 2 * (m : ℝ) ^ 2 * (σ / μ ^ 2) = 2 * (m : ℝ) ^ 2 * σ / (j - σ) := by rw [hμσ]; ring
  have hG := gaussEvenMom_eq_poisson (σ := σ) hμ hm1
  obtain ⟨hAl, hAu⟩ := poisA_bounds hm1 (x := 2 * (m : ℝ) ^ 2 * (σ / μ ^ 2)) (by
    have : 3 / 16 ≤ σ := by
      have h16 : 1 / (16 * j) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have : 0 < μ ^ 2 := by positivity
    positivity)
  obtain ⟨hDl, hDu⟩ := log_dePoch_bounds hj0 m
  obtain ⟨hA0, hcore⟩ := log_ratio_core hM2 hj hmj hσl hσu hx hAl hAu rfl hDl hDu
  have hD0 : 0 < dePoch j m := lt_of_lt_of_le (by positivity) (pow_le_dePoch hj0.le m)
  change gaussEvenMom μ σ m = μ ^ (2 * m) * poisA m (2 * (m : ℝ) ^ 2 * (σ / μ ^ 2)) at hG
  have hG0 : 0 < gaussEvenMom μ σ m := by rw [hG]; positivity
  have hσj1 : 0 < 1 - σ / j := by
    have : σ / j < 1 := by rw [div_lt_one hj0]; linarith
    linarith
  have hlogG : Real.log (gaussEvenMom μ σ m) = (m : ℝ) * Real.log j +
      (m : ℝ) * Real.log (1 - σ / j) + Real.log (poisA m (2 * (m : ℝ) ^ 2 * (σ / μ ^ 2))) := by
    rw [hG, Real.log_mul (by positivity) hA0.ne', pow_mul, Real.log_pow, hμσ,
      show j - σ = j * (1 - σ / j) by field_simp, Real.log_mul hj0.ne' hσj1.ne']
    ring
  rw [Real.log_div hG0.ne' hD0.ne', hlogG]
  exact hcore

end MellinAveraging.I5Compare

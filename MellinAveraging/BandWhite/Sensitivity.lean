import Mathlib
import MellinAveraging.BandWhite.Sandwich
import MellinAveraging.I4.GrowthTarget

/-!
# Sensitivity of the Gaussian thermal product in the sandwich parameters (PROOF.md §5)

The sandwich (`thermal_sandwich`) replaces `H₀ + N` by `H₀ + diag(ξ/c)` at the temperatures `c τ`,
`c = 1 ± η`. Here: for Gaussian site noise `ξ = M g` with covariance at most `λ L^{1/3}` times
lattice white noise and `c ∈ [9/10, 11/10]`,

    |E 𝔷(H₀ + diag(ξ/c); cτ) - E 𝔷(H₀ + diag ξ; τ)| ≤ K (1 + log₂ L)^A |c - 1|

(**`thermal_rescale_sensitivity`**), given the growth estimate `I4.UniformGaussGrowth`.

* temperature (`abs_thermalRe_temp_le`, `abs_integral_thermalRe_temp_le`): spectrally,
  `|e^{-cy} - e^{-y}| ≤ 5|c-1|(e^{-y/2} + e^{-2y})` (from `|y|e^{-sy} ≤ (5/2)(e^{-y/2} + e^{-2y})`,
  `s ∈ [9/10, 8/5]`), so `|Tr e^{-cτH} - Tr e^{-τH}| ≤ 5|c-1|(Tr e^{-τH/2} + Tr e^{-2τH})`;
  telescoping the product over the temperatures leaves `2n` thermal products at temperatures in
  `[τ/2, 2τ]` (`mixT`), each bounded by the growth estimate;
* noise scale (`abs_integral_thermalRe_scale_le`): in Feynman–Kac form
  `E trot_m(a ξ) = Σ_P w_P e^{a² q_P/2}` (`I4.integral_trot_gauss`, `w_P, q_P ≥ 0`) and
  `|e^{aq/2} - e^{bq/2}| ≤ |a - b| e^{3q/2}` (`a, b ≤ 2`), so
  `|E 𝔷(aξ) - E 𝔷(bξ)| ≤ |a² - b²| E 𝔷(√3 ξ)` after `m → ∞`; the right side is a growth bound
  at the covariance `3λ`.
-/

open Matrix NormedSpace Finset MeasureTheory ProbabilityTheory Filter Topology

namespace MellinAveraging.BandWhite.Sens

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit

variable {N : ℕ}

/-! ### Scalar inequalities -/

/-- `|e^u - e^v| ≤ |u - v| max(e^u, e^v)`. -/
lemma abs_exp_sub_exp_le_max (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ |u - v| * max (Real.exp u) (Real.exp v) := by
  rcases le_total v u with h | h
  · have e : Real.exp v = Real.exp u * Real.exp (v - u) := by rw [← Real.exp_add]; ring_nf
    have h1 := Real.add_one_le_exp (v - u)
    have h2 : Real.exp v ≤ Real.exp u := Real.exp_le_exp.mpr h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_left h2]
    have hu := Real.exp_pos u
    nlinarith
  · have e : Real.exp u = Real.exp v * Real.exp (u - v) := by rw [← Real.exp_add]; ring_nf
    have h1 := Real.add_one_le_exp (u - v)
    have h2 : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), max_eq_right h2]
    have hv := Real.exp_pos v
    nlinarith

/-- `|y| e^{-sy} ≤ (5/2)(e^{-y/2} + e^{-2y})` for `s ∈ [9/10, 8/5]` and all real `y`. -/
lemma abs_mul_exp_neg_le {s : ℝ} (hs1 : 9 / 10 ≤ s) (hs2 : s ≤ 8 / 5) (y : ℝ) :
    |y| * Real.exp (-(s * y)) ≤ 5 / 2 * (Real.exp (-(y / 2)) + Real.exp (-(2 * y))) := by
  have hp1 := Real.exp_pos (-(y / 2))
  have hp2 := Real.exp_pos (-(2 * y))
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    have h1 : y ≤ 5 / 2 * Real.exp (2 / 5 * y) := by
      have := Real.add_one_le_exp (2 / 5 * y); linarith
    have h2 : Real.exp (-(s * y)) ≤ Real.exp (-(9 / 10 * y)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h3 : Real.exp (2 / 5 * y) * Real.exp (-(9 / 10 * y)) = Real.exp (-(y / 2)) := by
      rw [← Real.exp_add]; ring_nf
    calc y * Real.exp (-(s * y)) ≤ (5 / 2 * Real.exp (2 / 5 * y)) * Real.exp (-(9 / 10 * y)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = 5 / 2 * Real.exp (-(y / 2)) := by rw [mul_assoc, h3]
      _ ≤ _ := by nlinarith
  · rw [abs_of_neg hy]
    have h1 : -y ≤ 5 / 2 * Real.exp (2 / 5 * -y) := by
      have := Real.add_one_le_exp (2 / 5 * -y); linarith
    have h2 : Real.exp (-(s * y)) ≤ Real.exp (8 / 5 * -y) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h3 : Real.exp (2 / 5 * -y) * Real.exp (8 / 5 * -y) = Real.exp (-(2 * y)) := by
      rw [← Real.exp_add]; ring_nf
    calc -y * Real.exp (-(s * y)) ≤ (5 / 2 * Real.exp (2 / 5 * -y)) * Real.exp (8 / 5 * -y) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = 5 / 2 * Real.exp (-(2 * y)) := by rw [mul_assoc, h3]
      _ ≤ _ := by nlinarith

/-- **Temperature derivative, scalar form**: for `c ∈ [9/10, 11/10]`,
`|e^{-cy} - e^{-y}| ≤ 5|c - 1|(e^{-y/2} + e^{-2y})`. -/
lemma abs_exp_temp_le {c : ℝ} (hc1 : 9 / 10 ≤ c) (hc2 : c ≤ 11 / 10) (y : ℝ) :
    |Real.exp (-(c * y)) - Real.exp (-y)| ≤
      5 * |c - 1| * (Real.exp (-(y / 2)) + Real.exp (-(2 * y))) := by
  have h := abs_exp_sub_exp_le_max (-(c * y)) (-y)
  have e : -(c * y) - -y = -((c - 1) * y) := by ring
  rw [e, abs_neg, abs_mul] at h
  have hA := abs_mul_exp_neg_le hc1 (by linarith) y
  have hB := abs_mul_exp_neg_le (s := 1) (by norm_num) (by norm_num) y
  rw [one_mul] at hB
  have hmax : max (Real.exp (-(c * y))) (Real.exp (-y)) ≤
      Real.exp (-(c * y)) + Real.exp (-y) :=
    max_le_add_of_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hc := abs_nonneg (c - 1)
  have hy := abs_nonneg y
  calc |Real.exp (-(c * y)) - Real.exp (-y)|
      ≤ |c - 1| * |y| * max (Real.exp (-(c * y))) (Real.exp (-y)) := h
    _ ≤ |c - 1| * |y| * (Real.exp (-(c * y)) + Real.exp (-y)) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = |c - 1| * (|y| * Real.exp (-(c * y)) + |y| * Real.exp (-y)) := by ring
    _ ≤ |c - 1| * (5 / 2 * (Real.exp (-(y / 2)) + Real.exp (-(2 * y))) +
          5 / 2 * (Real.exp (-(y / 2)) + Real.exp (-(2 * y)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) hc
    _ = 5 * |c - 1| * (Real.exp (-(y / 2)) + Real.exp (-(2 * y))) := by ring

/-- **Noise scale, scalar form**: for `q ≥ 0`, `a, b ∈ [0, 2]`,
`|e^{aq/2} - e^{bq/2}| ≤ |a - b| e^{3q/2}`. -/
lemma abs_exp_scale_le {q a b : ℝ} (hq : 0 ≤ q) (ha : a ≤ 2) (hb : b ≤ 2) :
    |Real.exp (a * q / 2) - Real.exp (b * q / 2)| ≤ |a - b| * Real.exp (3 * q / 2) := by
  have h := abs_exp_sub_exp_le_max (a * q / 2) (b * q / 2)
  have e : a * q / 2 - b * q / 2 = (a - b) * (q / 2) := by ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ q / 2)] at h
  have hmax : max (Real.exp (a * q / 2)) (Real.exp (b * q / 2)) ≤ Real.exp q :=
    max_le (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_le_exp.mpr (by nlinarith))
  have hq2 : q / 2 ≤ Real.exp (q / 2) := by have := Real.add_one_le_exp (q / 2); linarith
  have e2 : Real.exp (3 * q / 2) = Real.exp (q / 2) * Real.exp q := by
    rw [← Real.exp_add]; ring_nf
  rw [e2]
  have hab := abs_nonneg (a - b)
  calc |Real.exp (a * q / 2) - Real.exp (b * q / 2)|
      ≤ |a - b| * (q / 2) * max (Real.exp (a * q / 2)) (Real.exp (b * q / 2)) := h
    _ ≤ |a - b| * Real.exp (q / 2) * Real.exp q := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hq2 hab) hmax (by positivity) (by positivity)
    _ = |a - b| * (Real.exp (q / 2) * Real.exp q) := by ring

/-! ### Spectral form of the thermal trace -/

lemma trace_exp_smul_eq_sum {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (s : ℝ) :
    trace (exp (s • M)) = ∑ i, Real.exp (s * hM.eigenvalues i) := by
  have hspec := hM.spectral_theorem
  set u := hM.eigenvectorUnitary
  set U := Unitary.toUnits u
  have h1 : (u : Matrix (Fin N) (Fin N) ℝ) = (U : Matrix (Fin N) (Fin N) ℝ) := rfl
  have h2 : star (U : Matrix (Fin N) (Fin N) ℝ) =
      ((U⁻¹ : (Matrix (Fin N) (Fin N) ℝ)ˣ) : Matrix (Fin N) (Fin N) ℝ) := rfl
  rw [Unitary.conjStarAlgAut_apply, h1, h2] at hspec
  conv_lhs => rw [hspec]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_units_conj, Matrix.trace_units_conj,
    ← diagonal_smul, Matrix.exp_diagonal, trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.exp_eq_exp_ℝ]

/-- **Temperature sensitivity of a thermal trace** (spectral): for `c ∈ [9/10, 11/10]`,
`|Tr e^{-cτM} - Tr e^{-τM}| ≤ 5|c-1|(Tr e^{-(τ/2)M} + Tr e^{-2τM})`. -/
lemma abs_trace_exp_temp_le {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) (τ : ℝ) {c : ℝ}
    (hc1 : 9 / 10 ≤ c) (hc2 : c ≤ 11 / 10) :
    |trace (exp ((-(c * τ)) • M)) - trace (exp ((-τ) • M))| ≤
      5 * |c - 1| * (trace (exp ((-(1 / 2 * τ)) • M)) + trace (exp ((-(2 * τ)) • M))) := by
  simp only [trace_exp_smul_eq_sum hM]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := abs_exp_temp_le hc1 hc2 (τ * hM.eigenvalues i)
  convert h using 4 <;> ring_nf


/-! ### Telescoping for products -/

lemma prod_sub_prod_eq_sum {n : ℕ} (A B : Fin n → ℝ) :
    ∏ a, A a - ∏ a, B a =
      ∑ k, (A k - B k) * ∏ b ∈ univ.erase k, (if b < k then A b else B b) := by
  set P : ℕ → ℝ := fun m => ∏ b : Fin n, (if (b : ℕ) < m then A b else B b) with hP
  have hn : P n = ∏ a, A a := Finset.prod_congr rfl fun b _ => ite_eq_left b.isLt
  have h0 : P 0 = ∏ a, B a := Finset.prod_congr rfl fun b _ => ite_eq_right (Nat.not_lt_zero _)
  rw [← hn, ← h0, ← Finset.sum_range_sub P n,
    ← Fin.sum_univ_eq_sum_range (fun m => P (m + 1) - P m) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hQ : ∀ m : ℕ, (m = (k : ℕ) ∨ m = (k : ℕ) + 1) →
      ∏ b ∈ univ.erase k, (if (b : ℕ) < m then A b else B b) =
        ∏ b ∈ univ.erase k, (if b < k then A b else B b) := by
    intro m hm
    refine Finset.prod_congr rfl fun b hb => ?_
    have hbk : (b : ℕ) ≠ k := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hb)
    have hiff : ((b : ℕ) < m ↔ b < k) := by
      rw [Fin.lt_def]
      rcases hm with hm | hm <;> subst hm <;> constructor <;> intro h <;> omega
    by_cases h : b < k
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  have e1 : P ((k : ℕ) + 1) = A k * ∏ b ∈ univ.erase k, (if b < k then A b else B b) := by
    simp only [hP]
    rw [← Finset.mul_prod_erase univ _ (mem_univ k), ite_eq_left (Nat.lt_succ_self _),
      hQ _ (Or.inr rfl)]
  have e2 : P (k : ℕ) = B k * ∏ b ∈ univ.erase k, (if b < k then A b else B b) := by
    simp only [hP]
    rw [← Finset.mul_prod_erase univ _ (mem_univ k), ite_eq_right (lt_irrefl _), hQ _ (Or.inl rfl)]
  rw [e1, e2]
  ring

lemma abs_prod_sub_prod_le {n : ℕ} (A B C D : Fin n → ℝ) (hA : ∀ a, 0 ≤ A a)
    (hB : ∀ a, 0 ≤ B a) {ε : ℝ} (hAB : ∀ a, |A a - B a| ≤ ε * (C a + D a)) :
    |∏ a, A a - ∏ a, B a| ≤
      ε * ∑ k, (C k + D k) * ∏ b ∈ univ.erase k, (if b < k then A b else B b) := by
  rw [prod_sub_prod_eq_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hQ : 0 ≤ ∏ b ∈ univ.erase k, (if b < k then A b else B b) :=
    Finset.prod_nonneg fun b _ => by split_ifs; exacts [hA b, hB b]
  rw [abs_mul, abs_of_nonneg hQ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hAB k) hQ

/-! ### Temperature sensitivity of the thermal product -/

/-- The mixed temperatures of the telescoping: `c τ_b` before `k`, `r τ_k` at `k`, `τ_b` after. -/
def mixT {n : ℕ} (c : ℝ) (τ : Fin n → ℝ) (k : Fin n) (r : ℝ) (b : Fin n) : ℝ :=
  if b = k then r * τ k else if b < k then c * τ b else τ b

lemma thermalRe_mixT {n : ℕ} (H₀ : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) (c : ℝ)
    (τ : Fin n → ℝ) (k : Fin n) (r : ℝ) :
    I4.thermalRe H₀ (mixT c τ k r) x = trace (exp ((-(r * τ k)) • (H₀ + diagonal x))) *
      ∏ b ∈ univ.erase k, (if b < k then trace (exp ((-(c * τ b)) • (H₀ + diagonal x)))
        else trace (exp ((-(τ b)) • (H₀ + diagonal x)))) := by
  unfold I4.thermalRe
  rw [← Finset.mul_prod_erase univ _ (mem_univ k)]
  congr 1
  · simp [mixT]
  · refine Finset.prod_congr rfl fun b hb => ?_
    have hbk := Finset.ne_of_mem_erase hb
    simp only [mixT, ite_eq_right hbk]
    split_ifs <;> rfl

lemma mixT_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (k : Fin n)
    {r : ℝ} (hr : 0 ≤ r) (b : Fin n) : 0 ≤ mixT c τ k r b := by
  unfold mixT
  split_ifs
  · exact mul_nonneg hr (hτ k)
  · exact mul_nonneg hc (hτ b)
  · exact hτ b

/-- **Temperature sensitivity, pointwise**: for `c ∈ [9/10, 11/10]`,
`|𝔷(cτ) - 𝔷(τ)| ≤ 5|c - 1| Σ_k (𝔷(t^{k,1/2}) + 𝔷(t^{k,2}))` with the mixed temperatures
`t^{k,r} = mixT c τ k r`. -/
theorem abs_thermalRe_temp_le {n : ℕ} {H₀ : Matrix (Fin N) (Fin N) ℝ} (hH₀ : H₀.IsHermitian)
    (x : Fin N → ℝ) (τ : Fin n → ℝ) {c : ℝ} (hc1 : 9 / 10 ≤ c) (hc2 : c ≤ 11 / 10) :
    |I4.thermalRe H₀ (fun a => c * τ a) x - I4.thermalRe H₀ τ x| ≤
      5 * |c - 1| * ∑ k, (I4.thermalRe H₀ (mixT c τ k (1 / 2)) x +
        I4.thermalRe H₀ (mixT c τ k 2) x) := by
  have hM : (H₀ + diagonal x).IsHermitian := hH₀.add (I5Compare.isHermitian_diagonal_real x)
  set f : ℝ → ℝ := fun s => trace (exp ((-s) • (H₀ + diagonal x))) with hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => trace_exp_nonneg (hM.smul (IsSelfAdjoint.all (-s)))
  have h := abs_prod_sub_prod_le (fun a => f (c * τ a)) (fun a => f (τ a))
    (fun a => f (1 / 2 * τ a)) (fun a => f (2 * τ a)) (fun a => hf0 _) (fun a => hf0 _)
    (ε := 5 * |c - 1|) (fun a => abs_trace_exp_temp_le hM (τ a) hc1 hc2)
  have eL : I4.thermalRe H₀ (fun a => c * τ a) x - I4.thermalRe H₀ τ x =
      ∏ a, f (c * τ a) - ∏ a, f (τ a) := rfl
  have eR : ∑ k, (I4.thermalRe H₀ (mixT c τ k (1 / 2)) x + I4.thermalRe H₀ (mixT c τ k 2) x) =
      ∑ k, (f (1 / 2 * τ k) + f (2 * τ k)) *
        ∏ b ∈ univ.erase k, (if b < k then f (c * τ b) else f (τ b)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [thermalRe_mixT, thermalRe_mixT, add_mul]
  rw [eL, eR]
  exact h

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

local notation "μG" => CorrelatedDiag.stdGauss Λ

omit [DecidableEq Λ] in
/-- **Temperature sensitivity of the Gaussian thermal product.** -/
theorem abs_integral_thermalRe_temp_le {n : ℕ} {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hHs : H₀.IsHermitian) (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (τ : Fin n → ℝ)
    (hτ : ∀ a, 0 ≤ τ a) (M : Fin N → Λ → ℝ) (s : ℝ) {c : ℝ} (hc1 : 9 / 10 ≤ c)
    (hc2 : c ≤ 11 / 10) :
    |(∫ g, I4.thermalRe H₀ (fun a => c * τ a) (fun j => s * I4.gaussPot M g j) ∂μG) -
        ∫ g, I4.thermalRe H₀ τ (fun j => s * I4.gaussPot M g j) ∂μG| ≤
      5 * |c - 1| * ∑ k, ((∫ g, I4.thermalRe H₀ (mixT c τ k (1 / 2))
          (fun j => s * I4.gaussPot M g j) ∂μG) +
        ∫ g, I4.thermalRe H₀ (mixT c τ k 2) (fun j => s * I4.gaussPot M g j) ∂μG) := by
  have hc0 : 0 ≤ c := by linarith
  have hi1 := I4.integrable_thermalRe_gauss hH (t := fun a => c * τ a)
    (fun a => mul_nonneg hc0 (hτ a)) M s
  have hi0 := I4.integrable_thermalRe_gauss hH hτ M s
  have hik : ∀ (k : Fin n) (r : ℝ), 0 ≤ r → Integrable (fun g => I4.thermalRe H₀ (mixT c τ k r)
      (fun j => s * I4.gaussPot M g j)) μG := fun k r hr =>
    I4.integrable_thermalRe_gauss hH (mixT_nonneg hc0 hτ k hr) M s
  rw [← integral_sub hi1 hi0]
  refine (abs_integral_le_integral_abs).trans ?_
  have eR : ∫ g, 5 * |c - 1| * ∑ k, (I4.thermalRe H₀ (mixT c τ k (1 / 2))
        (fun j => s * I4.gaussPot M g j) + I4.thermalRe H₀ (mixT c τ k 2)
          (fun j => s * I4.gaussPot M g j)) ∂μG =
      5 * |c - 1| * ∑ k, ((∫ g, I4.thermalRe H₀ (mixT c τ k (1 / 2))
          (fun j => s * I4.gaussPot M g j) ∂μG) +
        ∫ g, I4.thermalRe H₀ (mixT c τ k 2) (fun j => s * I4.gaussPot M g j) ∂μG) := by
    rw [integral_const_mul, integral_finsetSum (f := fun k g =>
      I4.thermalRe H₀ (mixT c τ k (1 / 2)) (fun j => s * I4.gaussPot M g j) +
        I4.thermalRe H₀ (mixT c τ k 2) (fun j => s * I4.gaussPot M g j)) _ fun k _ =>
      (hik k (1 / 2) (by norm_num)).add (hik k 2 (by norm_num))]
    congr 1
    exact Finset.sum_congr rfl fun k _ =>
      integral_add (hik k (1 / 2) (by norm_num)) (hik k 2 (by norm_num))
  rw [← eR]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => abs_nonneg _) ?_
    (Filter.Eventually.of_forall fun g => abs_thermalRe_temp_le hHs _ τ hc1 hc2)
  exact (integrable_finsetSum _ fun k _ =>
    (hik k (1 / 2) (by norm_num)).add (hik k 2 (by norm_num))).const_mul _

/-! ### Noise-scale sensitivity (Feynman–Kac) -/

omit [DecidableEq Λ] in
lemma covQ_eq_sumSq (M : Fin N → Λ → ℝ) (ℓ : Fin N → ℝ) :
    I4.covQ M ℓ = ∑ l, (∑ i, ℓ i * M i l) ^ 2 := by
  unfold I4.covQ CorrelatedDiag.cov
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq Λ] in
lemma covQ_nonneg (M : Fin N → Λ → ℝ) (ℓ : Fin N → ℝ) : 0 ≤ I4.covQ M ℓ := by
  rw [covQ_eq_sumSq]
  positivity

omit [DecidableEq Λ] in
lemma covQ_smul (s : ℝ) (M : Fin N → Λ → ℝ) (ℓ : Fin N → ℝ) :
    I4.covQ (fun i l => s * M i l) ℓ = s ^ 2 * I4.covQ M ℓ := by
  unfold I4.covQ CorrelatedDiag.cov
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq Λ] in
lemma gaussPot_smul (s : ℝ) (M : Fin N → Λ → ℝ) (g : Λ → ℝ) :
    I4.gaussPot (fun i l => s * M i l) g = fun j => s * I4.gaussPot M g j := by
  funext j
  unfold I4.gaussPot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq Λ] in
/-- The Trotter approximants of the Gaussian thermal product converge. -/
lemma tendsto_integral_trot {nb : ℕ} {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a)
    (M : Fin N → Λ → ℝ) (s : ℝ) :
    Tendsto (fun m : ℕ => ∫ g, I4.trot H₀ t (m + 1) (fun j => s * I4.gaussPot M g j) ∂μG)
      atTop (𝓝 (∫ g, I4.thermalRe H₀ t (fun j => s * I4.gaussPot M g j) ∂μG)) := by
  refine tendsto_integral_of_dominated_convergence (I4.gaussMajorant H₀ M t |s|)
    (fun m => ((I4.continuous_trot H₀ t (m + 1)).comp
      (I4.continuous_smul_gaussPot M s)).aestronglyMeasurable)
    (I4.integrable_gaussMajorant M t |s|) (fun m => Filter.Eventually.of_forall fun g => ?_)
    (Filter.Eventually.of_forall fun g =>
      (I4.tendsto_trot H₀ t _).comp (tendsto_add_atTop_nat 1))
  rw [Real.norm_eq_abs, abs_of_nonneg (I4.trot_nonneg hH ht _ _)]
  refine (I4.trot_le hH ht (by omega) _).trans ?_
  unfold I4.gaussMajorant
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (I4.freeProd_nonneg hH t ht)
  have hT0 : 0 ≤ ∑ a, t a := Finset.sum_nonneg fun a _ => ht a
  have h1 : ∑ j, |s * I4.gaussPot M g j| ≤ |s| * ∑ l, I4.colAbs M l * |g l| := by
    simp_rw [abs_mul]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (I4.sum_abs_gaussPot_le M g) (abs_nonneg _)
  calc (∑ a, t a) * ∑ j, |s * I4.gaussPot M g j|
      ≤ (∑ a, t a) * (|s| * ∑ l, I4.colAbs M l * |g l|) := mul_le_mul_of_nonneg_left h1 hT0
    _ = (∑ a, t a) * |s| * ∑ l, I4.colAbs M l * |g l| := by ring

/-- Noise-scale sensitivity at a fixed Trotter level. -/
lemma abs_integral_trot_scale_le {nb : ℕ} {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a)
    (M : Fin N → Λ → ℝ) (m : ℕ) {a b : ℝ} (ha : a ^ 2 ≤ 2) (hb : b ^ 2 ≤ 2) :
    |(∫ g, I4.trot H₀ t m (fun j => a * I4.gaussPot M g j) ∂μG) -
        ∫ g, I4.trot H₀ t m (fun j => b * I4.gaussPot M g j) ∂μG| ≤
      |a ^ 2 - b ^ 2| * ∫ g, I4.trot H₀ t m (fun j => √3 * I4.gaussPot M g j) ∂μG := by
  rw [I4.integral_trot_gauss, I4.integral_trot_gauss, I4.integral_trot_gauss,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ => ?_)
  have hw := I4.fkW_nonneg hH ht m P
  have hq := covQ_nonneg M (I4.fkL t m P)
  rw [← mul_sub, abs_mul, abs_of_nonneg hw, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h := abs_exp_scale_le hq ha hb
  calc I4.fkW H₀ t m P * |Real.exp (a ^ 2 * I4.covQ M (I4.fkL t m P) / 2) -
        Real.exp (b ^ 2 * I4.covQ M (I4.fkL t m P) / 2)|
      ≤ I4.fkW H₀ t m P * (|a ^ 2 - b ^ 2| * Real.exp (3 * I4.covQ M (I4.fkL t m P) / 2)) :=
        mul_le_mul_of_nonneg_left h hw
    _ = |a ^ 2 - b ^ 2| * (I4.fkW H₀ t m P * Real.exp (3 * I4.covQ M (I4.fkL t m P) / 2)) := by
        ring

/-- **Noise-scale sensitivity of the Gaussian thermal product** (Feynman–Kac, `m → ∞`):
`|E 𝔷(a ξ) - E 𝔷(b ξ)| ≤ |a² - b²| E 𝔷(√3 ξ)` for `a², b² ≤ 2`. -/
theorem abs_integral_thermalRe_scale_le {nb : ℕ} {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a)
    (M : Fin N → Λ → ℝ) {a b : ℝ} (ha : a ^ 2 ≤ 2) (hb : b ^ 2 ≤ 2) :
    |(∫ g, I4.thermalRe H₀ t (fun j => a * I4.gaussPot M g j) ∂μG) -
        ∫ g, I4.thermalRe H₀ t (fun j => b * I4.gaussPot M g j) ∂μG| ≤
      |a ^ 2 - b ^ 2| * ∫ g, I4.thermalRe H₀ t (fun j => √3 * I4.gaussPot M g j) ∂μG :=
  le_of_tendsto_of_tendsto'
    (((tendsto_integral_trot hH ht M a).sub (tendsto_integral_trot hH ht M b)).abs)
    ((tendsto_integral_trot hH ht M √3).const_mul _)
    fun m => abs_integral_trot_scale_le hH ht M (m + 1) ha hb


end MellinAveraging.BandWhite.Sens

namespace MellinAveraging.BandWhite

open MellinAveraging.WhiteNoiseLimit Sens

/-- **Sensitivity in the rescaled temperature and noise** (PROOF.md §5): for Gaussian site noise
with covariance at most `λ L^{1/3}` times lattice white noise and `c ∈ [9/10, 11/10]`,
`|E 𝔷(H₀ + diag(ξ/c); cτ) - E 𝔷(H₀ + diag ξ; τ)| ≤ K(1 + log₂ L)^A |c - 1|`, given the uniform
growth estimate `I4.UniformGaussGrowth`. -/
theorem thermal_rescale_sensitivity (hG : I4.UniformGaussGrowth) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ a, 0 < β a) (lam : ℝ) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (M : Fin L → Λ → ℝ),
        (∀ ℓ : Fin L → ℝ, I4.covQ M ℓ ≤ lam * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2) →
        ∀ c : ℝ, 9 / 10 ≤ c → c ≤ 11 / 10 →
          |(∫ g, I4.thermalRe (paperEdgeOp L) (fun a => c * EdgeBounds.paperTau (β a) L)
              (fun j => I4.gaussPot M g j / c) ∂CorrelatedDiag.stdGauss Λ) -
            ∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
              (I4.gaussPot M g) ∂CorrelatedDiag.stdGauss Λ| ≤
            K * (1 + Real.logb 2 L) ^ A * |c - 1| := by
  obtain ⟨K, A, L₀, hKL⟩ := hG β hβ (3 * |lam|)
  refine ⟨(10 * n + 3) * K, A, max L₀ 1, fun L hL Λ _ _ M hcov c hc1 hc2 => ?_⟩
  have hL0 : L₀ ≤ L := le_of_max_le_left hL
  have hL1 : 1 ≤ L := le_of_max_le_right hL
  set τ : Fin n → ℝ := fun a => EdgeBounds.paperTau (β a) L with hτdef
  set G : ℝ := K * (1 + Real.logb 2 L) ^ A with hGdef
  have hτ : ∀ a, 0 ≤ τ a := by
    intro a
    have hlog : 0 ≤ Real.logb 2 L :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hL1)
    exact mul_nonneg (hβ a).le (Real.rpow_nonneg (div_nonneg (by norm_num) hlog) _)
  have hH : ∀ j k : Fin L, j ≠ k → paperEdgeOp L j k ≤ 0 :=
    fun j k hjk => paperEdgeOp_offdiag L (by omega) j k hjk
  have hHs := paperEdgeOp_isHermitian L
  -- the growth estimate for the rescaled noises
  have hgrow : ∀ s : ℝ, s ^ 2 ≤ 3 → ∀ t' : Fin n → ℝ,
      (∀ a, τ a / 2 ≤ t' a ∧ t' a ≤ 2 * τ a) →
      ∫ g, I4.thermalRe (paperEdgeOp L) t' (fun j => s * I4.gaussPot M g j)
        ∂CorrelatedDiag.stdGauss Λ ≤ G := by
    intro s hs t' ht'
    have hcov' : ∀ ℓ : Fin L → ℝ, I4.covQ (fun i l => s * M i l) ℓ ≤
        3 * |lam| * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 := by
      intro ℓ
      rw [covQ_smul]
      have hX : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 := by positivity
      have h1 := hcov ℓ
      have h2 : lam * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2 ≤
          |lam| * ((L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self lam)
          (by positivity)) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have hq := covQ_nonneg M ℓ
      have h3 := mul_le_mul_of_nonneg_right hs hq
      nlinarith
    have h := hKL L hL0 Λ (fun i l => s * M i l) hcov' t' ht'
    simp_rw [gaussPot_smul] at h
    exact h
  have hG0 : 0 ≤ G := by
    refine le_trans ?_ (hgrow 1 (by norm_num) τ fun a => ⟨by linarith [hτ a], by linarith [hτ a]⟩)
    exact integral_nonneg fun g => I4.thermalRe_nonneg hH hτ _
  -- the mixed temperatures stay in `[τ/2, 2τ]`
  have hmix : ∀ (k : Fin n) (r : ℝ), (r = 1 / 2 ∨ r = 2) →
      ∀ b, τ b / 2 ≤ mixT c τ k r b ∧ mixT c τ k r b ≤ 2 * τ b := by
    intro k r hr b
    have := hτ b
    unfold mixT
    split_ifs with h1 h2
    · subst h1
      rcases hr with hr | hr <;> subst hr <;> constructor <;> linarith
    · constructor <;> nlinarith
    · constructor <;> linarith
  have hc0 : 0 < c := by linarith
  have hcinv2 : c⁻¹ ^ 2 ≤ 2 := by
    rw [inv_pow]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  -- temperature term
  have hT : |(∫ g, I4.thermalRe (paperEdgeOp L) (fun a => c * τ a)
        (fun j => c⁻¹ * I4.gaussPot M g j) ∂CorrelatedDiag.stdGauss Λ) -
      ∫ g, I4.thermalRe (paperEdgeOp L) τ (fun j => c⁻¹ * I4.gaussPot M g j)
        ∂CorrelatedDiag.stdGauss Λ| ≤ 10 * n * |c - 1| * G := by
    refine (abs_integral_thermalRe_temp_le hHs hH τ hτ M c⁻¹ hc1 hc2).trans ?_
    have hsum : ∑ k : Fin n, ((∫ g, I4.thermalRe (paperEdgeOp L) (mixT c τ k (1 / 2))
          (fun j => c⁻¹ * I4.gaussPot M g j) ∂CorrelatedDiag.stdGauss Λ) +
        ∫ g, I4.thermalRe (paperEdgeOp L) (mixT c τ k 2) (fun j => c⁻¹ * I4.gaussPot M g j)
          ∂CorrelatedDiag.stdGauss Λ) ≤ ∑ k : Fin n, (G + G) :=
      Finset.sum_le_sum fun k _ => add_le_add
        (hgrow c⁻¹ (by linarith) _ (hmix k _ (Or.inl rfl)))
        (hgrow c⁻¹ (by linarith) _ (hmix k _ (Or.inr rfl)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 5 * |c - 1|)
    linarith
  -- noise-scale term
  have hS : |(∫ g, I4.thermalRe (paperEdgeOp L) τ (fun j => c⁻¹ * I4.gaussPot M g j)
        ∂CorrelatedDiag.stdGauss Λ) -
      ∫ g, I4.thermalRe (paperEdgeOp L) τ (fun j => 1 * I4.gaussPot M g j)
        ∂CorrelatedDiag.stdGauss Λ| ≤ 3 * |c - 1| * G := by
    refine (abs_integral_thermalRe_scale_le hH hτ M hcinv2 (by norm_num)).trans ?_
    have hE := hgrow √3 (by rw [Real.sq_sqrt (by norm_num)]) τ
      fun a => ⟨by linarith [hτ a], by linarith [hτ a]⟩
    have hd : |c⁻¹ ^ 2 - 1 ^ 2| ≤ 3 * |c - 1| := by
      have e : c⁻¹ ^ 2 - 1 ^ 2 = (1 - c) * (1 + c) / c ^ 2 := by field_simp; ring
      rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < c ^ 2),
        abs_of_pos (by linarith : (0 : ℝ) < 1 + c), abs_sub_comm, div_le_iff₀ (by positivity)]
      have h1c : 1 + c ≤ 3 * c ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h1c (abs_nonneg (c - 1))
      linarith
    calc |c⁻¹ ^ 2 - 1 ^ 2| * ∫ g, I4.thermalRe (paperEdgeOp L) τ
          (fun j => √3 * I4.gaussPot M g j) ∂CorrelatedDiag.stdGauss Λ
        ≤ |c⁻¹ ^ 2 - 1 ^ 2| * G := mul_le_mul_of_nonneg_left hE (abs_nonneg _)
      _ ≤ 3 * |c - 1| * G := mul_le_mul_of_nonneg_right hd hG0
  have e1 : (fun g => I4.thermalRe (paperEdgeOp L) (fun a => c * EdgeBounds.paperTau (β a) L)
      (fun j => I4.gaussPot M g j / c)) = fun g => I4.thermalRe (paperEdgeOp L)
        (fun a => c * τ a) (fun j => c⁻¹ * I4.gaussPot M g j) := by
    funext g
    congr 1
    funext j
    rw [div_eq_inv_mul]
  have e0 : (fun g => I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
      (I4.gaussPot M g)) = fun g => I4.thermalRe (paperEdgeOp L) τ
        (fun j => 1 * I4.gaussPot M g j) := by
    funext g
    simp only [one_mul]
    rfl
  rw [e1, e0]
  calc _ ≤ _ := abs_sub_le _ (∫ g, I4.thermalRe (paperEdgeOp L) τ
          (fun j => c⁻¹ * I4.gaussPot M g j) ∂CorrelatedDiag.stdGauss Λ) _
    _ ≤ 10 * n * |c - 1| * G + 3 * |c - 1| * G := add_le_add hT hS
    _ = (10 * n + 3) * K * (1 + Real.logb 2 L) ^ A * |c - 1| := by rw [hGdef]; ring

end MellinAveraging.BandWhite

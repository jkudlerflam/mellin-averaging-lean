import Mathlib
import MellinAveraging.WhiteNoiseLimit.WordExpansion

/-!
# Small on a real segment and bounded on a disc ⇒ small Taylor coefficients

`notes/crossrank/PROOF.md` §2 (Lemma C). For an entire `g` with `|g| ≤ B` on `|z| ≤ 128 r` and
`|g(x)| ≤ ε` for real `x ∈ [0, r]` (`0 < ε`):

  `|g_j| ≤ (3 + 30 B) √ε / r^j`   for every `j`.

Proof: truncate the Taylor series at the degree `n` with `(4e)^{2n} ≤ 1/ε < (4e)^{2(n+1)}`; the
truncation `p` is `ε + B 128^{-n}`-small at the `n + 1` nodes `r i/(n+1)`, so by Lagrange
interpolation `|p| ≤ e (4e)^n (ε + B 128^{-n})` on `|z| ≤ r`, and Cauchy's estimate on `|z| = r`
gives the low coefficients; the high ones are bounded by Cauchy on `|z| = 128 r`.

* `norm_taylorCoeff_le_of_bound`: Cauchy's estimate on the circle of radius `R`.
* `prod_erase_abs_sub`: `Π_{j ≤ n, j ≠ i} |i - j| = i! (n - i)!`.
* `sum_lagrange_le`: `Σ_{i ≤ n} (2(n+1))^n/(i!(n-i)!) ≤ e (4e)^n`.
* `norm_eval_le_of_nodes`: the Lagrange bound.
* **`coeff_le_of_real_small`**: Lemma C.
-/

open Polynomial Finset

noncomputable section

namespace MellinAveraging.CrossRank

open MellinAveraging.WhiteNoiseLimit

/-- **Cauchy's estimate** on the circle of radius `R`. -/
theorem norm_taylorCoeff_le_of_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R A : ℝ}
    (hR : 0 < R) (hA : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ A) (k : ℕ) :
    ‖PrimeNoise.taylorCoeff f k‖ ≤ A / R ^ k := by
  have hcl : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) := hf.diffContOnCl
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hcl
    (fun z hz => hA z (mem_sphere_zero_iff_norm.mp hz).le)
  rw [PrimeNoise.taylorCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖
      ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * A / R ^ k) := by gcongr
    _ = A / R ^ k := by field_simp

/-! ### The Lagrange constant -/

lemma prod_range_abs_sub (i : ℕ) : ∏ j ∈ range i, |(i : ℝ) - j| = i.factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ', Nat.factorial_succ]
    have e : ∀ j ∈ range i, |((i + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)| = |(i : ℝ) - j| := by
      intro j _
      push_cast
      ring_nf
    rw [prod_congr rfl e, ih]
    have h0 : |((i + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)| = (i : ℝ) + 1 := by
      push_cast
      rw [sub_zero, abs_of_nonneg (by positivity)]
    rw [h0]
    push_cast
    ring

/-- `Π_{j ≤ i + k, j ≠ i} |i - j| = i! k!`. -/
lemma prod_erase_abs_sub (i : ℕ) : ∀ k : ℕ,
    ∏ j ∈ (range (i + k + 1)).erase i, |(i : ℝ) - j| = i.factorial * k.factorial
  | 0 => by
    rw [add_zero, range_add_one, erase_insert (by simp), prod_range_abs_sub]
    simp
  | k + 1 => by
    have hmem : i + k + 1 ∉ (range (i + k + 1)).erase i := by simp
    rw [show i + (k + 1) + 1 = (i + k + 1) + 1 by ring, range_add_one,
      erase_insert_of_ne (by omega : i + k + 1 ≠ i), prod_insert hmem, prod_erase_abs_sub i k,
      Nat.factorial_succ]
    push_cast
    rw [show (i : ℝ) - (i + k + 1) = -((k : ℝ) + 1) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    ring

/-- `Σ_{i ≤ n} (2(n+1))^n / (i!(n-i)!) ≤ e (4e)^n`. -/
lemma sum_lagrange_le (n : ℕ) :
    ∑ i ∈ range (n + 1), (2 * ((n : ℝ) + 1)) ^ n / (i.factorial * (n - i).factorial) ≤
      Real.exp 1 * (4 * Real.exp 1) ^ n := by
  have hnf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hterm : ∀ i ∈ range (n + 1), (2 * ((n : ℝ) + 1)) ^ n / (i.factorial * (n - i).factorial) =
      (2 * ((n : ℝ) + 1)) ^ n / n.factorial * (n.choose i : ℝ) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h := Nat.choose_mul_factorial_mul_factorial hin
    have h' : (n.choose i : ℝ) * i.factorial * (n - i).factorial = n.factorial := by
      exact_mod_cast h
    have hi0 : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
    have hni0 : (0 : ℝ) < (n - i).factorial := by exact_mod_cast (n - i).factorial_pos
    field_simp
    rw [← h']
    ring
  rw [sum_congr rfl hterm, ← mul_sum]
  have hsum : ∑ i ∈ range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hsum]
  have hexp := Real.pow_div_factorial_le_exp ((n : ℝ) + 1) (by positivity) (n + 1)
  have e1 : ((n : ℝ) + 1) ^ (n + 1) / ((n + 1).factorial : ℕ) =
      ((n : ℝ) + 1) ^ n / n.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp
    ring
  rw [e1, show (n : ℝ) + 1 = 1 + n by ring, Real.exp_add] at hexp
  rw [show (1 : ℝ) + n = (n : ℝ) + 1 by ring] at hexp
  have hen : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [hen] at hexp
  calc (2 * ((n : ℝ) + 1)) ^ n / n.factorial * 2 ^ n
      = 4 ^ n * (((n : ℝ) + 1) ^ n / n.factorial) := by
        rw [mul_pow, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
        ring
    _ ≤ 4 ^ n * (Real.exp 1 * Real.exp 1 ^ n) := by gcongr
    _ = Real.exp 1 * (4 * Real.exp 1) ^ n := by rw [mul_pow]; ring

/-- The nodes `r i/(n+1)`. -/
def node (r : ℝ) (n i : ℕ) : ℂ := ((r * i / ((n : ℝ) + 1) : ℝ) : ℂ)

lemma node_injOn {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Set.InjOn (node r n) (range (n + 1) : Finset ℕ) := by
  intro i _ j _ hij
  simp only [node, Complex.ofReal_inj] at hij
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp at hij
  exact_mod_cast hij

lemma norm_node_sub (r : ℝ) (hr : 0 < r) (n i j : ℕ) :
    ‖node r n i - node r n j‖ = r * |(i : ℝ) - j| / ((n : ℝ) + 1) := by
  simp only [node, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [show r * i / ((n : ℝ) + 1) - r * j / ((n : ℝ) + 1) = r * ((i : ℝ) - j) / ((n : ℝ) + 1) by
    ring, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hn]

lemma norm_node_le {r : ℝ} (hr : 0 < r) {n i : ℕ} (hi : i ≤ n) : ‖node r n i‖ ≤ r := by
  simp only [node, Complex.norm_real, Real.norm_eq_abs]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hn]
  have : (i : ℝ) ≤ n := by exact_mod_cast hi
  nlinarith

/-- **The Lagrange bound**: a polynomial of degree `≤ n` that is `η`-small at the nodes
`r i/(n+1)` is `e (4e)^n η`-small on the disc `|z| ≤ r`. -/
theorem norm_eval_le_of_nodes {f : ℂ[X]} {n : ℕ} (hf : f.natDegree ≤ n) {r η : ℝ} (hr : 0 < r)
    (hη : 0 ≤ η) (hnodes : ∀ i ≤ n, ‖f.eval (node r n i)‖ ≤ η) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f.eval z‖ ≤ Real.exp 1 * (4 * Real.exp 1) ^ n * η := by
  set s : Finset ℕ := range (n + 1)
  have hvs := node_injOn hr n
  have hdeg : f.degree < (#s : ℕ) := by
    rw [card_range]
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    exact_mod_cast Nat.lt_succ_of_le hf
  have hint := Lagrange.eq_interpolate hvs hdeg
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [hint, Lagrange.interpolate_apply, eval_finsetSum]
  have hbasis : ∀ i ∈ s, ‖eval z (C (f.eval (node r n i)) * Lagrange.basis s (node r n) i)‖ ≤
      η * ((2 * ((n : ℝ) + 1)) ^ n / (i.factorial * (n - i).factorial)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [eval_mul, eval_C, norm_mul]
    refine mul_le_mul (hnodes i hin) ?_ (norm_nonneg _) hη
    simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub,
      eval_X]
    rw [norm_prod]
    have hfac : ∏ j ∈ s.erase i, |(i : ℝ) - j| = i.factorial * (n - i).factorial := by
      have := prod_erase_abs_sub i (n - i)
      rwa [show i + (n - i) + 1 = n + 1 by omega] at this
    have hpos : ∀ j ∈ s.erase i, 0 < |(i : ℝ) - j| := by
      intro j hj
      have hji : j ≠ i := ne_of_mem_erase hj
      exact abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hji.symm))
    have hterm : ∀ j ∈ s.erase i, ‖(node r n i - node r n j)⁻¹ * (z - node r n j)‖ ≤
        (2 * ((n : ℝ) + 1)) / |(i : ℝ) - j| := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hj))
      rw [norm_mul, norm_inv, norm_node_sub r hr]
      have h1 : ‖z - node r n j‖ ≤ 2 * r := by
        refine (norm_sub_le _ _).trans ?_
        linarith [norm_node_le hr hjn]
      have hp := hpos j hj
      rw [inv_div]
      calc ((n : ℝ) + 1) / (r * |(i : ℝ) - j|) * ‖z - node r n j‖
          ≤ ((n : ℝ) + 1) / (r * |(i : ℝ) - j|) * (2 * r) := by gcongr
        _ = (2 * ((n : ℝ) + 1)) / |(i : ℝ) - j| := by field_simp
    calc ∏ j ∈ s.erase i, ‖(node r n i - node r n j)⁻¹ * (z - node r n j)‖
        ≤ ∏ j ∈ s.erase i, (2 * ((n : ℝ) + 1)) / |(i : ℝ) - j| :=
          Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) hterm
      _ = (2 * ((n : ℝ) + 1)) ^ n / (i.factorial * (n - i).factorial) := by
          rw [prod_div_distrib, prod_const, card_erase_of_mem hi, card_range, hfac,
            Nat.add_sub_cancel]
  calc ‖∑ i ∈ s, eval z (C (f.eval (node r n i)) * Lagrange.basis s (node r n) i)‖
      ≤ ∑ i ∈ s, η * ((2 * ((n : ℝ) + 1)) ^ n / (i.factorial * (n - i).factorial)) :=
        (norm_sum_le _ _).trans (sum_le_sum hbasis)
    _ = η * ∑ i ∈ s, (2 * ((n : ℝ) + 1)) ^ n / (i.factorial * (n - i).factorial) := by
        rw [mul_sum]
    _ ≤ η * (Real.exp 1 * (4 * Real.exp 1) ^ n) := by
        gcongr
        exact sum_lagrange_le n
    _ = Real.exp 1 * (4 * Real.exp 1) ^ n * η := by ring

/-! ### Lemma C -/

lemma four_exp_sq_le : (4 * Real.exp 1) ^ 2 ≤ 128 := by
  have := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  nlinarith

/-- The truncated Taylor polynomial. -/
def truncPoly (c : ℕ → ℂ) (n : ℕ) : ℂ[X] := ∑ k ∈ range (n + 1), C (c k) * X ^ k

lemma truncPoly_natDegree (c : ℕ → ℂ) (n : ℕ) : (truncPoly c n).natDegree ≤ n := by
  unfold truncPoly
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  exact (natDegree_C_mul_X_pow_le _ _).trans hkn

lemma truncPoly_eval (c : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    (truncPoly c n).eval z = ∑ k ∈ range (n + 1), c k * z ^ k := by
  simp [truncPoly, eval_finsetSum]

/-- **Lemma C.** -/
theorem coeff_le_of_real_small {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r B ε : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hε : 0 < ε) (hbig : ∀ z : ℂ, ‖z‖ ≤ 128 * r → ‖g z‖ ≤ B)
    (hsmall : ∀ x : ℝ, 0 ≤ x → x ≤ r → ‖g x‖ ≤ ε) (j : ℕ) :
    ‖PrimeNoise.taylorCoeff g j‖ ≤ (3 + 30 * B) * √ε / r ^ j := by
  set c : ℕ → ℂ := fun k => PrimeNoise.taylorCoeff g k with hcdef
  have hr128 : 0 < 128 * r := by positivity
  have hc : ∀ k, ‖c k‖ ≤ B / (128 * r) ^ k := fun k =>
    norm_taylorCoeff_le_of_bound hg hr128 hbig k
  have hrj : 0 < r ^ j := pow_pos hr j
  have hsε := Real.sqrt_nonneg ε
  have hc' : ∀ k, ‖c k‖ ≤ B * (1 / 128) ^ k / r ^ k := by
    intro k
    refine (hc k).trans (le_of_eq ?_)
    rw [mul_pow, div_pow, one_pow]
    field_simp
  -- the case `ε > 1`
  by_cases hε1 : 1 < ε
  · have h1 : 1 ≤ √ε := by rw [Real.one_le_sqrt]; linarith
    refine (hc' j).trans ?_
    rw [div_le_div_iff_of_pos_right hrj]
    have : (1 / 128 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  push Not at hε1
  -- the degree of the truncation
  set q : ℝ := 4 * Real.exp 1 with hq
  have hq1 : 1 < q := by have := Real.add_one_le_exp 1; simp only [hq]; linarith
  have hq0 : 0 < q := by linarith
  have hex : ∃ m : ℕ, 1 / ε < q ^ (2 * (m + 1)) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / ε) hq1
    exact ⟨m, hm.trans_le (pow_le_pow_right₀ hq1.le (by omega))⟩
  classical
  set n := Nat.find hex with hn
  have hn1 : 1 / ε < q ^ (2 * (n + 1)) := Nat.find_spec hex
  have hn2 : q ^ (2 * n) ≤ 1 / ε := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, mul_zero, pow_zero, le_div_iff₀ hε, one_mul]; exact hε1
    · have := Nat.find_min hex (show n - 1 < n by omega)
      push Not at this
      rwa [show n - 1 + 1 = n by omega] at this
  -- numerical consequences
  have hqn_sq : q ^ n * √ε ≤ 1 := by
    have h1 : (q ^ n * √ε) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hε.le, ← pow_mul, mul_comm n 2]
      rw [le_div_iff₀ hε] at hn2
      exact hn2
    nlinarith [sq_nonneg (q ^ n * √ε - 1), pow_pos hq0 n]
  have hqn1 : 1 ≤ q ^ (n + 1) * √ε := by
    have h1 : 1 < (q ^ (n + 1) * √ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε.le, ← pow_mul, mul_comm (n + 1) 2]
      rwa [div_lt_iff₀ hε] at hn1
    have h0 : 0 ≤ q ^ (n + 1) * √ε := mul_nonneg (pow_pos hq0 (n + 1)).le hsε
    nlinarith
  have h128 : ∀ m : ℕ, (1 / 128 : ℝ) ^ m ≤ (q ^ m)⁻¹ ^ 2 := by
    intro m
    have h1 : (q ^ m)⁻¹ ^ 2 = ((q ^ 2) ^ m)⁻¹ := by rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [h1, one_div, inv_pow]
    exact inv_anti₀ (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) four_exp_sq_le m)
  -- high coefficients
  by_cases hjn : n < j
  · refine (hc' j).trans ?_
    rw [div_le_div_iff_of_pos_right hrj]
    have h1 : (1 / 128 : ℝ) ^ j ≤ (1 / 128) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hjn
    have h2 := h128 (n + 1)
    have hinv : (q ^ (n + 1))⁻¹ ≤ √ε := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hq0 _)]; linarith
    have hinv1 : (q ^ (n + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq1.le)
    have hinv0 : 0 ≤ (q ^ (n + 1))⁻¹ := by positivity
    have h3 : (q ^ (n + 1))⁻¹ ^ 2 ≤ √ε := by nlinarith
    nlinarith
  push Not at hjn
  -- the truncated polynomial
  set p := truncPoly c n
  have hg_sum : ∀ z : ℂ, HasSum (fun k => c k * z ^ k) (g z) := fun z =>
    PrimeNoise.taylor_hasSum (R := ‖z‖ + 1) hg.differentiableOn (by linarith)
  have htail : ∀ z : ℂ, ‖z‖ ≤ r → ‖g z - p.eval z‖ ≤ B * (1 / 128) ^ n := by
    intro z hz
    have h1 := (hasSum_nat_add_iff' (n + 1)).mpr (hg_sum z)
    rw [truncPoly_eval]
    have hgeo : HasSum (fun k : ℕ => B * (1 / 128) ^ (k + (n + 1)))
        (B * (1 / 128) ^ (n + 1) * (1 - 1 / 128)⁻¹) := by
      have := (hasSum_geometric_of_lt_one (r := (1 / 128 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (B * (1 / 128) ^ (n + 1))
      convert this using 1
      funext k
      rw [pow_add]; ring
    have hb : ∀ k : ℕ, ‖c (k + (n + 1)) * z ^ (k + (n + 1))‖ ≤ B * (1 / 128) ^ (k + (n + 1)) := by
      intro k
      rw [norm_mul, norm_pow]
      have hzk : ‖z‖ ^ (k + (n + 1)) ≤ r ^ (k + (n + 1)) := pow_le_pow_left₀ (norm_nonneg _) hz _
      have hck := hc' (k + (n + 1))
      have hrk : 0 < r ^ (k + (n + 1)) := pow_pos hr _
      calc ‖c (k + (n + 1))‖ * ‖z‖ ^ (k + (n + 1))
          ≤ B * (1 / 128) ^ (k + (n + 1)) / r ^ (k + (n + 1)) * r ^ (k + (n + 1)) :=
            mul_le_mul hck hzk (by positivity) (by positivity)
        _ = B * (1 / 128) ^ (k + (n + 1)) := by field_simp
    have h2 := h1.norm_le_of_bounded hgeo hb
    refine h2.trans (le_of_eq_of_le rfl ?_)
    rw [pow_succ]
    have : (0 : ℝ) ≤ B * (1 / 128) ^ n := by positivity
    norm_num
    nlinarith
  set η := ε + B * (1 / 128) ^ n with hη
  have hη0 : 0 ≤ η := by positivity
  have hnodes : ∀ i ≤ n, ‖p.eval (node r n i)‖ ≤ η := by
    intro i hi
    have hz := norm_node_le hr hi
    have h1 := htail _ hz
    have hx0 : 0 ≤ r * i / ((n : ℝ) + 1) := by positivity
    have hxr : r * i / ((n : ℝ) + 1) ≤ r := by
      have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hn0]
      have : (i : ℝ) ≤ n := by exact_mod_cast hi
      nlinarith
    have h2 := hsmall _ hx0 hxr
    have h3 : p.eval (node r n i) = g (node r n i) - (g (node r n i) - p.eval (node r n i)) := by
      ring
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    simp only [node] at h1 ⊢
    linarith
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ r → ‖p.eval z‖ ≤ Real.exp 1 * q ^ n * η := fun z hz =>
    norm_eval_le_of_nodes (truncPoly_natDegree c n) hr hη0 hnodes hz
  -- the coefficients of the truncation
  have hpc : PrimeNoise.taylorCoeff (fun z => p.eval z) j = c j := by
    have hd : ∀ z : ℂ, HasSum (fun k => (if k < n + 1 then c k else 0) * z ^ k) (p.eval z) := by
      intro z
      rw [truncPoly_eval]
      have : HasSum (fun k => (if k < n + 1 then c k else 0) * z ^ k)
          (∑ k ∈ range (n + 1), (if k < n + 1 then c k else 0) * z ^ k) :=
        hasSum_sum_of_ne_finset_zero (fun k hk => by
          simp only [mem_range] at hk; simp [hk])
      convert this using 1
      refine sum_congr rfl fun k hk => ?_
      simp [mem_range.mp hk]
    rw [taylorCoeff_eq_of_hasSum (Polynomial.differentiable p) _ hd j]
    simp [Nat.lt_succ_of_le hjn]
  have hcj := norm_taylorCoeff_le_of_bound (Polynomial.differentiable p) hr hdisc j
  rw [hpc] at hcj
  refine hcj.trans ?_
  rw [div_le_div_iff_of_pos_right hrj]
  -- `e q^n (ε + B 128^{-n}) ≤ (3 + 30B) √ε`
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hA : q ^ n * ε ≤ √ε := by
    have : q ^ n * ε = (q ^ n * √ε) * √ε := by
      rw [mul_assoc, Real.mul_self_sqrt hε.le]
    rw [this]
    nlinarith
  have hB' : q ^ n * (1 / 128) ^ n ≤ q * √ε := by
    have h1 := h128 n
    have hqn : 0 < q ^ n := pow_pos hq0 n
    have h2 : q ^ n * (q ^ n)⁻¹ ^ 2 = (q ^ n)⁻¹ := by field_simp
    have h3 : (q ^ n)⁻¹ ≤ q * √ε := by
      rw [inv_le_iff_one_le_mul₀ hqn]
      calc (1 : ℝ) ≤ q ^ (n + 1) * √ε := hqn1
        _ = q * √ε * q ^ n := by rw [pow_succ]; ring
    calc q ^ n * (1 / 128) ^ n ≤ q ^ n * (q ^ n)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left h1 hqn.le
      _ = (q ^ n)⁻¹ := h2
      _ ≤ q * √ε := h3
  have hqe : Real.exp 1 * q ≤ 30 := by
    have := Real.exp_one_lt_d9
    simp only [hq]
    nlinarith
  calc Real.exp 1 * q ^ n * η
      = Real.exp 1 * (q ^ n * ε) + Real.exp 1 * B * (q ^ n * (1 / 128) ^ n) := by
        simp only [hη]; ring
    _ ≤ Real.exp 1 * √ε + Real.exp 1 * B * (q * √ε) := by gcongr
    _ = Real.exp 1 * √ε + (Real.exp 1 * q) * B * √ε := by ring
    _ ≤ 3 * √ε + 30 * B * √ε := by gcongr
    _ = (3 + 30 * B) * √ε := by ring

end MellinAveraging.CrossRank

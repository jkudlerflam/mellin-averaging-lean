import Mathlib
import MellinAveraging.BandWhite.FreeKernelSums

/-!
# The homogeneous cycle `ℤ/(L+1)` and its heat kernel (`notes/band_white/PROOF.md` §6.1–6.2)

`Hom = 2L^{2/3} - L^{2/3} A` on the cycle `ℤ/(L+1)` (`A` = adjacency, `cycAdj`). Its heat kernel
is computed exactly by the discrete Fourier transform, without diagonalizing any matrix: the
walk counts `A^k(x,y)` satisfy the recursion `A^{k+1}(x,y) = A^k(x,y-1) + A^k(x,y+1)` with
`A^0 = δ`, as do their Fourier forms `cycW` (`2cos θ cos(θz) = cos(θ(z-1)) + cos(θ(z+1))` and the
root-of-unity sum `sum_cos_eq`); summing the exponential series gives `exp_cycHom_apply`:
`e^{-s Hom}(x,y) = cycKer L s z` for any lift `z` of `y - x`.

* `cycKer_zero_le`: `κ_s(0) ≤ 1/(L+1) + (π/(8 s L^{2/3}))^{1/2}` (`1 - cos θ ≥ 2θ²/π²`, sum vs
  integral);
* `cycRho`, `cycRho_le`, `cycKer_mul_sub_le`: `κ_a(0)κ_b(0) - κ_a(n)κ_b(n) ≤ (n²/2)(ρ_a κ_b(0) +
  κ_a(0) ρ_b)`, `ρ_s ≤ (2/(sL^{2/3}))(π/(8sL^{2/3}))^{1/2}`;
* `cycKer_le_gauss`: `κ_s(n) ≤ 2 e^{-|n|ξ + 2sL^{2/3}(cosh ξ - 1)}` for `ξ ≥ 0`, `2|n| ≤ L+1`
  (the potential `cosh(ξ |n|_{cycle})` is `2cosh ξ`-subharmonic for the walk).

Generic tools (any finite index): `hasSum_exp_apply_gen`, `exp_smul_one_add_gen`,
`exp_smul_apply_le_comp` (entrywise domination along an injection passes to `e^{sB}`),
`pow_apply_le_rowSum` (row sums bound powers).
-/

open Finset Matrix NormedSpace Real

namespace MellinAveraging.BandWhite

noncomputable section

/-! ### Matrix exponential series over an arbitrary finite index -/

section ExpSeries

open scoped Matrix.Norms.Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma hasSum_exp_apply_gen (A : Matrix κ κ ℝ) (j k : κ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (A ^ n) j k) (exp A j k) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  exact Pi.hasSum.mp (Pi.hasSum.mp h j) k

lemma exp_smul_one_add_gen (s : ℝ) (B : Matrix κ κ ℝ) :
    exp (s • (1 : Matrix κ κ ℝ) + B) = Real.exp s • exp B := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left B).smul_left s)]
  have hd : s • (1 : Matrix κ κ ℝ) = diagonal (fun _ => s) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hd, Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  ext i j
  simp [Matrix.diagonal_mul]

/-- `(e^{-τH})^g = e^{-gτ H}`. -/
lemma exp_smul_pow (H : Matrix κ κ ℝ) (τ : ℝ) (g : ℕ) :
    exp ((-τ) • H) ^ g = exp ((-((g : ℝ) * τ)) • H) := by
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 2
  ring

lemma pow_apply_nonneg_gen {A : Matrix κ κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : κ) :
    0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

lemma exp_smul_apply_nonneg {A : Matrix κ κ ℝ} (hA : ∀ i j, 0 ≤ A i j) {s : ℝ} (hs : 0 ≤ s)
    (i j : κ) : 0 ≤ exp (s • A) i j := by
  refine (hasSum_exp_apply_gen (s • A) i j).nonneg fun n => ?_
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hs n) (pow_apply_nonneg_gen hA n i j))

/-- Entrywise domination along an injection passes to powers. -/
lemma pow_apply_le_comp {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    {A : Matrix κ κ ℝ} {e : ι → κ} (he : Function.Injective e) (hB : ∀ i j, 0 ≤ B i j)
    (hA : ∀ x y, 0 ≤ A x y) (hBA : ∀ i j, B i j ≤ A (e i) (e j)) (k : ℕ) (i j : ι) :
    (B ^ k) i j ≤ (A ^ k) (e i) (e j) := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ l, (B ^ k) i l * B l j ≤ ∑ l, (A ^ k) (e i) (e l) * A (e l) (e j) :=
          Finset.sum_le_sum fun l _ => mul_le_mul (ih l) (hBA l j) (hB l j)
            (pow_apply_nonneg_gen hA k _ _)
      _ = ∑ z ∈ Finset.univ.map ⟨e, he⟩, (A ^ k) (e i) z * A z (e j) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ z, (A ^ k) (e i) z * A z (e j) :=
          Finset.sum_le_univ_sum_of_nonneg fun z =>
            mul_nonneg (pow_apply_nonneg_gen hA k _ _) (hA _ _)

/-- Entrywise domination along an injection passes to `e^{sB}`, `s ≥ 0`. -/
lemma exp_smul_apply_le_comp {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    {A : Matrix κ κ ℝ} {e : ι → κ} (he : Function.Injective e) (hB : ∀ i j, 0 ≤ B i j)
    (hA : ∀ x y, 0 ≤ A x y) (hBA : ∀ i j, B i j ≤ A (e i) (e j)) {s : ℝ} (hs : 0 ≤ s)
    (i j : ι) : exp (s • B) i j ≤ exp (s • A) (e i) (e j) := by
  refine hasSum_le (fun n => ?_) (hasSum_exp_apply_gen (s • B) i j)
    (hasSum_exp_apply_gen (s • A) (e i) (e j))
  rw [smul_pow, smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_apply_le_comp he hB hA hBA n i j) (pow_nonneg hs n)) (by positivity)

/-- Row sums bound the powers of a nonnegative matrix. -/
lemma sum_pow_apply_le_rowSum {A : Matrix κ κ ℝ} (hA : ∀ i j, 0 ≤ A i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, ∑ j, A i j ≤ ρ) (k : ℕ) (i : κ) : ∑ j, (A ^ k) i j ≤ ρ ^ k := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      le_refl]
  | succ k ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ l, ∑ j, A i l * (A ^ k) l j = ∑ l, A i l * ∑ j, (A ^ k) l j := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ l, A i l * ρ ^ k := Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (ih l) (hA i l)
      _ = (∑ l, A i l) * ρ ^ k := by rw [Finset.sum_mul]
      _ ≤ ρ * ρ ^ k := mul_le_mul_of_nonneg_right (hρ i) (pow_nonneg hρ0 k)

lemma pow_apply_le_rowSum {A : Matrix κ κ ℝ} (hA : ∀ i j, 0 ≤ A i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i, ∑ j, A i j ≤ ρ) (k : ℕ) (i j : κ) : (A ^ k) i j ≤ ρ ^ k :=
  (Finset.single_le_sum (f := fun j => (A ^ k) i j)
    (fun j _ => pow_apply_nonneg_gen hA k i j) (Finset.mem_univ j)).trans
    (sum_pow_apply_le_rowSum hA hρ0 hρ k i)

end ExpSeries

/-! ### The cycle `ℤ/n`: walk counts and their Fourier form -/

/-- The adjacency matrix of the cycle `ℤ/n`. -/
def cycAdj (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ :=
  fun x y => (if y = x + 1 then 1 else 0) + (if y = x - 1 then 1 else 0)

lemma cycAdj_nonneg (n : ℕ) (x y : ZMod n) : 0 ≤ cycAdj n x y := by
  unfold cycAdj; split_ifs <;> norm_num

/-- The Fourier form of the walk counts of the cycle `ℤ/n`. -/
def cycW (n k : ℕ) (z : ℤ) : ℝ :=
  (1 / (n : ℝ)) * ∑ q : Fin n, (2 * Real.cos (2 * π * q / n)) ^ k * Real.cos (2 * π * q * z / n)

section Cycle

variable {n : ℕ} [NeZero n]

lemma sum_mul_cycAdj (f : ZMod n → ℝ) (y : ZMod n) :
    ∑ x, f x * cycAdj n x y = f (y - 1) + f (y + 1) := by
  have e1 : ∀ x : ZMod n, (y = x + 1) ↔ (x = y - 1) := fun x => by
    constructor <;> intro h
    · rw [h]; ring
    · rw [h]; ring
  have e2 : ∀ x : ZMod n, (y = x - 1) ↔ (x = y + 1) := fun x => by
    constructor <;> intro h
    · rw [h]; ring
    · rw [h]; ring
  simp only [cycAdj, e1, e2, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma cycAdj_mul_sum (x : ZMod n) (f : ZMod n → ℝ) :
    ∑ y, cycAdj n x y * f y = f (x + 1) + f (x - 1) := by
  simp only [cycAdj, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma natCast_ne_zero_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)

/-- `cos(2πqz/n)` depends only on `z mod n`. -/
lemma cos_periodic_int (q : ℕ) {z z' : ℤ} (h : (z : ZMod n) = z') :
    Real.cos (2 * π * q * z / n) = Real.cos (2 * π * q * z' / n) := by
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z z' n).mp h
  have hn : (n : ℝ) ≠ 0 := natCast_ne_zero_real
  have hz' : (z' : ℝ) = z + n * j := by
    have : z' = z + n * j := by linarith
    exact_mod_cast this
  have e : 2 * π * q * z' / n = 2 * π * q * z / n + ((q * j : ℤ) : ℝ) * (2 * π) := by
    rw [hz']; push_cast; field_simp
  rw [e, Real.cos_add_int_mul_two_pi]

/-- **Root-of-unity sum**: `Σ_{q<n} cos(2πqz/n) = n [n ∣ z]`. -/
lemma sum_cos_eq (z : ℤ) :
    ∑ q : Fin n, Real.cos (2 * π * q * z / n) = if (n : ℤ) ∣ z then (n : ℝ) else 0 := by
  have hn : (n : ℝ) ≠ 0 := natCast_ne_zero_real
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    have hq : ∀ q : Fin n, Real.cos (2 * π * q * ((n * j : ℤ) : ℝ) / n) = 1 := fun q => by
      have : 2 * π * q * ((n * j : ℤ) : ℝ) / n = (((q : ℕ) * j : ℤ) : ℝ) * (2 * π) := by
        push_cast; field_simp
      rw [this, Real.cos_int_mul_two_pi]
    rw [Finset.sum_congr rfl fun q _ => hq q]
    simp
  · set θ := 2 * π * z / n with hθ
    have hsin : Real.sin (θ / 2) ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      apply h
      refine ⟨k, ?_⟩
      have : (z : ℝ) = n * k := by
        rw [hθ] at hk
        field_simp at hk
        nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hc : ∀ q : Fin n, Real.cos (2 * π * q * z / n) = Real.cos ((q : ℕ) * θ) := fun q => by
      rw [hθ]; congr 1; ring
    simp_rw [hc]
    rw [Fin.sum_univ_eq_sum_range (fun q => Real.cos (q * θ)) n]
    set f : ℕ → ℝ := fun q => Real.sin (((q : ℝ) - 1 / 2) * θ) with hf
    have hstep : ∀ q : ℕ, 2 * Real.sin (θ / 2) * Real.cos (q * θ) = f (q + 1) - f q := fun q => by
      simp only [hf, Real.sin_sub_sin]
      push_cast
      congr 2 <;> ring_nf
    have htel := Finset.sum_range_sub f n
    have hfn : f n = - Real.sin (θ / 2) := by
      simp only [hf]
      have : ((n : ℝ) - 1 / 2) * θ = (z : ℝ) * (2 * π) - θ / 2 := by
        rw [hθ]; field_simp
      rw [this, Real.sin_int_mul_two_pi_sub]
    have hf0 : f 0 = - Real.sin (θ / 2) := by
      simp only [hf]; push_cast
      rw [show ((0 : ℝ) - 1 / 2) * θ = -(θ / 2) by ring, Real.sin_neg]
    have hsum : 2 * Real.sin (θ / 2) * ∑ q ∈ Finset.range n, Real.cos (q * θ) = 0 := by
      rw [Finset.mul_sum]
      simp_rw [hstep]
      rw [htel, hfn, hf0, sub_self]
    have h2 : (2 * Real.sin (θ / 2)) ≠ 0 := mul_ne_zero two_ne_zero hsin
    exact (mul_eq_zero.mp hsum).resolve_left h2

lemma cycW_succ (k : ℕ) (z : ℤ) : cycW n (k + 1) z = cycW n k (z - 1) + cycW n k (z + 1) := by
  unfold cycW
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : Real.cos (2 * π * q * ((z - 1 : ℤ) : ℝ) / n) =
      Real.cos (2 * π * q * z / n - 2 * π * q / n) := by congr 1; push_cast; ring
  have h2 : Real.cos (2 * π * q * ((z + 1 : ℤ) : ℝ) / n) =
      Real.cos (2 * π * q * z / n + 2 * π * q / n) := by congr 1; push_cast; ring
  rw [h1, h2, Real.cos_sub, Real.cos_add, pow_succ]
  ring

/-- **Walk counts of the cycle in Fourier form**: `A^k(x,y) = cycW n k z` for any lift `z` of
`y - x`. -/
theorem cycAdj_pow_apply (k : ℕ) (x y : ZMod n) (z : ℤ) (hz : (z : ZMod n) = y - x) :
    (cycAdj n ^ k) x y = cycW n k z := by
  induction k generalizing y z with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    unfold cycW
    simp only [pow_zero, one_mul]
    rw [sum_cos_eq]
    have hn : (n : ℝ) ≠ 0 := natCast_ne_zero_real
    have hiff : (x = y) ↔ ((n : ℤ) ∣ z) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hz, sub_eq_zero, eq_comm]
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]; field_simp
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    rw [sum_mul_cycAdj (fun w => (cycAdj n ^ k) x w) y]
    rw [ih (y - 1) (z - 1) (by push_cast; rw [hz]; ring),
      ih (y + 1) (z + 1) (by push_cast; rw [hz]; ring), cycW_succ]

/-! ### Gaussian decay of the walk counts (potential `cosh(ξ |·|_{cycle})`) -/

lemma abs_valMinAbs_add_le (v : ZMod n) (d : ℤ) :
    |(((v + d : ZMod n)).valMinAbs : ℝ)| ≤ |(v.valMinAbs : ℝ) + d| := by
  have h := ZMod.natAbs_min_of_le_div_two n (v + d : ZMod n).valMinAbs (v.valMinAbs + d)
    (by simp) (ZMod.natAbs_valMinAbs_le _)
  have e1 : |(((v + d : ZMod n)).valMinAbs : ℝ)| = (((v + d : ZMod n)).valMinAbs.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have e2 : |(v.valMinAbs : ℝ) + d| = ((v.valMinAbs + d).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rfl
  rw [e1, e2]
  exact_mod_cast h

lemma cosh_valMinAbs_add_le {ξ : ℝ} (hξ : 0 ≤ ξ) (v : ZMod n) (d : ℤ) :
    Real.cosh (ξ * ((v + d : ZMod n)).valMinAbs) ≤ Real.cosh (ξ * ((v.valMinAbs : ℝ) + d)) := by
  rw [Real.cosh_le_cosh, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_valMinAbs_add_le v d) (abs_nonneg ξ)

lemma cosh_step_le {ξ : ℝ} (hξ : 0 ≤ ξ) (v : ZMod n) :
    Real.cosh (ξ * ((v + 1 : ZMod n)).valMinAbs) + Real.cosh (ξ * ((v - 1 : ZMod n)).valMinAbs) ≤
      2 * Real.cosh ξ * Real.cosh (ξ * v.valMinAbs) := by
  have h1 := cosh_valMinAbs_add_le hξ v 1
  have h2 := cosh_valMinAbs_add_le hξ v (-1)
  have e2 : (v + ((-1 : ℤ) : ZMod n)) = v - 1 := by push_cast; ring
  rw [e2] at h2
  push_cast at h1 h2
  have e : Real.cosh (ξ * ((v.valMinAbs : ℝ) + 1)) + Real.cosh (ξ * ((v.valMinAbs : ℝ) + -1)) =
      2 * Real.cosh ξ * Real.cosh (ξ * v.valMinAbs) := by
    rw [show ξ * ((v.valMinAbs : ℝ) + 1) = ξ * v.valMinAbs + ξ by ring,
      show ξ * ((v.valMinAbs : ℝ) + -1) = ξ * v.valMinAbs - ξ by ring, Real.cosh_add,
      Real.cosh_sub]
    ring
  linarith

/-- The potential bound: `Σ_y A^k(x,y) cosh(ξ |y - x|_{cycle}) ≤ (2 cosh ξ)^k`. -/
lemma cycAdj_pow_cosh_le {ξ : ℝ} (hξ : 0 ≤ ξ) (k : ℕ) (x : ZMod n) :
    ∑ y, (cycAdj n ^ k) x y * Real.cosh (ξ * ((y - x : ZMod n)).valMinAbs) ≤
      (2 * Real.cosh ξ) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, sub_self, ZMod.valMinAbs_zero, Int.cast_zero, mul_zero,
      Real.cosh_zero, le_refl]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hc : 0 ≤ 2 * Real.cosh ξ := by positivity
    calc ∑ w, ∑ y, (cycAdj n ^ k) x w * cycAdj n w y *
          Real.cosh (ξ * ((y - x : ZMod n)).valMinAbs)
        = ∑ w, (cycAdj n ^ k) x w * (Real.cosh (ξ * ((w - x + 1 : ZMod n)).valMinAbs) +
            Real.cosh (ξ * ((w - x - 1 : ZMod n)).valMinAbs)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]
          rw [cycAdj_mul_sum w (fun y => Real.cosh (ξ * ((y - x : ZMod n)).valMinAbs))]
          congr 3 <;> ring
      _ ≤ ∑ w, (cycAdj n ^ k) x w *
            (2 * Real.cosh ξ * Real.cosh (ξ * ((w - x : ZMod n)).valMinAbs)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (cosh_step_le hξ _)
            (pow_apply_nonneg_gen (cycAdj_nonneg n) k x w)
      _ = 2 * Real.cosh ξ * ∑ w, (cycAdj n ^ k) x w *
            Real.cosh (ξ * ((w - x : ZMod n)).valMinAbs) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_; ring
      _ ≤ 2 * Real.cosh ξ * (2 * Real.cosh ξ) ^ k := mul_le_mul_of_nonneg_left ih hc
      _ = (2 * Real.cosh ξ) ^ (k + 1) := by ring

/-- Gaussian (Chernoff) decay of the cycle walk counts. -/
lemma cycAdj_pow_le_exp {ξ : ℝ} (hξ : 0 ≤ ξ) (k : ℕ) (x y : ZMod n) :
    (cycAdj n ^ k) x y ≤
      2 * (2 * Real.cosh ξ) ^ k * Real.exp (-(ξ * |(((y - x : ZMod n)).valMinAbs : ℝ)|)) := by
  set V : ℝ := ((((y - x : ZMod n)).valMinAbs : ℤ) : ℝ)
  have h0 := pow_apply_nonneg_gen (cycAdj_nonneg n) k x y
  have h1 : (cycAdj n ^ k) x y * Real.cosh (ξ * V) ≤ (2 * Real.cosh ξ) ^ k :=
    (Finset.single_le_sum (f := fun y => (cycAdj n ^ k) x y *
      Real.cosh (ξ * ((y - x : ZMod n)).valMinAbs))
      (fun y _ => mul_nonneg (pow_apply_nonneg_gen (cycAdj_nonneg n) k x y)
        (Real.cosh_pos _).le) (Finset.mem_univ y)).trans (cycAdj_pow_cosh_le hξ k x)
  have h2 : Real.exp (ξ * |V|) ≤ 2 * Real.cosh (ξ * V) := by
    have := exp_abs_le_two_cosh (ξ * V)
    rwa [abs_mul, abs_of_nonneg hξ] at this
  have h3 : Real.exp (ξ * |V|) * Real.exp (-(ξ * |V|)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (cycAdj n ^ k) x y = (cycAdj n ^ k) x y * Real.exp (ξ * |V|) * Real.exp (-(ξ * |V|)) := by
        rw [mul_assoc, h3, mul_one]
    _ ≤ (cycAdj n ^ k) x y * (2 * Real.cosh (ξ * V)) * Real.exp (-(ξ * |V|)) := by
        gcongr
    _ = 2 * ((cycAdj n ^ k) x y * Real.cosh (ξ * V)) * Real.exp (-(ξ * |V|)) := by ring
    _ ≤ 2 * (2 * Real.cosh ξ) ^ k * Real.exp (-(ξ * |V|)) := by gcongr

end Cycle

/-! ### The homogeneous cycle Hamiltonian and its heat kernel -/

/-- The homogeneous cycle `ℤ/(L+1)`: diagonal `2L^{2/3}`, bonds `-L^{2/3}`. -/
def cycHom (L : ℕ) : Matrix (ZMod (L + 1)) (ZMod (L + 1)) ℝ :=
  (2 * (L : ℝ) ^ ((2 : ℝ) / 3)) • (1 : Matrix (ZMod (L + 1)) (ZMod (L + 1)) ℝ) -
    (L : ℝ) ^ ((2 : ℝ) / 3) • cycAdj (L + 1)

/-- The heat kernel of the homogeneous cycle `ℤ/(L+1)` (diagonal `2L^{2/3}`, bonds `-L^{2/3}`),
by the discrete Fourier transform: `κ_s(n) = e^{-s Hom}(x, x + n)`. -/
def cycKer (L : ℕ) (s : ℝ) (n : ℤ) : ℝ :=
  (1 / ((L : ℝ) + 1)) * ∑ q : Fin (L + 1),
    Real.exp (-(2 * s * (L : ℝ) ^ ((2 : ℝ) / 3)) * (1 - Real.cos (2 * π * q / ((L : ℝ) + 1)))) *
      Real.cos (2 * π * q * n / ((L : ℝ) + 1))

lemma exp_cycHom_eq (L : ℕ) (s : ℝ) :
    exp ((-s) • cycHom L) = Real.exp (-(2 * s * (L : ℝ) ^ ((2 : ℝ) / 3))) •
      exp ((s * (L : ℝ) ^ ((2 : ℝ) / 3)) • cycAdj (L + 1)) := by
  rw [← exp_smul_one_add_gen]
  congr 1
  unfold cycHom
  rw [smul_sub, smul_smul, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2 <;> ring

lemma cycKer_hasSum (L : ℕ) (s : ℝ) (z : ℤ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ))⁻¹ * (s * (L : ℝ) ^ ((2 : ℝ) / 3)) ^ k *
        cycW (L + 1) k z)
      (Real.exp (2 * s * (L : ℝ) ^ ((2 : ℝ) / 3)) * cycKer L s z) := by
  set a := (L : ℝ) ^ ((2 : ℝ) / 3) with ha
  set M : ℝ := (L : ℝ) + 1 with hM
  have hq : ∀ q : Fin (L + 1), HasSum (fun k : ℕ => ((k.factorial : ℝ))⁻¹ *
      (s * a * (2 * Real.cos (2 * π * q / M))) ^ k * ((1 / M) * Real.cos (2 * π * q * z / M)))
      (Real.exp (s * a * (2 * Real.cos (2 * π * q / M))) *
        ((1 / M) * Real.cos (2 * π * q * z / M))) := fun q => by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s * a * (2 * Real.cos (2 * π * q / M)))
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [smul_eq_mul] using h.mul_right ((1 / M) * Real.cos (2 * π * q * z / M))
  have hs := hasSum_sum (s := Finset.univ) fun q _ => hq q
  convert hs using 1
  · funext k
    unfold cycW
    have hM' : ((L + 1 : ℕ) : ℝ) = M := by rw [hM]; push_cast; ring
    rw [hM', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_pow]
    ring
  · unfold cycKer
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have he : Real.exp (2 * s * a) * Real.exp (-(2 * s * a) * (1 - Real.cos (2 * π * q / M))) =
        Real.exp (s * a * (2 * Real.cos (2 * π * q / M))) := by
      rw [← Real.exp_add]; ring_nf
    rw [← he]
    ring

/-- **The cycle heat kernel**: `e^{-s Hom}(x, y) = κ_s(z)` for any lift `z` of `y - x`. -/
theorem exp_cycHom_apply (L : ℕ) (s : ℝ) (x y : ZMod (L + 1)) (z : ℤ)
    (hz : (z : ZMod (L + 1)) = y - x) : exp ((-s) • cycHom L) x y = cycKer L s z := by
  set a := (L : ℝ) ^ ((2 : ℝ) / 3) with ha
  rw [exp_cycHom_eq, Matrix.smul_apply, smul_eq_mul]
  have h1 := hasSum_exp_apply_gen ((s * a) • cycAdj (L + 1)) x y
  have h2 : HasSum (fun k : ℕ => ((k.factorial : ℝ))⁻¹ * (((s * a) • cycAdj (L + 1)) ^ k) x y)
      (Real.exp (2 * s * a) * cycKer L s z) := by
    convert cycKer_hasSum L s z using 1
    funext k
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, cycAdj_pow_apply k x y z hz]
    ring
  rw [h1.unique h2, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The entries of the cycle heat kernel: `κ_s(z) = e^{-2sL^{2/3}} e^{s L^{2/3} A}(0, z)`. -/
lemma cycKer_eq_exp_adj (L : ℕ) (s : ℝ) (z : ℤ) :
    cycKer L s z = Real.exp (-(2 * s * (L : ℝ) ^ ((2 : ℝ) / 3))) *
      exp ((s * (L : ℝ) ^ ((2 : ℝ) / 3)) • cycAdj (L + 1)) 0 (z : ZMod (L + 1)) := by
  rw [← exp_cycHom_apply L s 0 z z (by simp), exp_cycHom_eq, Matrix.smul_apply, smul_eq_mul]

lemma cycKer_nonneg (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (z : ℤ) : 0 ≤ cycKer L s z := by
  rw [cycKer_eq_exp_adj]
  exact mul_nonneg (Real.exp_pos _).le
    (exp_smul_apply_nonneg (cycAdj_nonneg (L + 1)) (mul_nonneg hs (by positivity)) _ _)

lemma cycKer_neg (L : ℕ) (s : ℝ) (z : ℤ) : cycKer L s (-z) = cycKer L s z := by
  unfold cycKer
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [show 2 * π * q * ((-z : ℤ) : ℝ) / ((L : ℝ) + 1) = -(2 * π * q * z / ((L : ℝ) + 1)) by
    push_cast; ring, Real.cos_neg]

lemma cycKer_congr (L : ℕ) (s : ℝ) {z z' : ℤ} (h : (z : ZMod (L + 1)) = z') :
    cycKer L s z = cycKer L s z' := by
  unfold cycKer
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  have := cos_periodic_int (n := L + 1) (q : ℕ) h
  push_cast at this
  exact this

lemma cycKer_le_zero (L : ℕ) (s : ℝ) (z : ℤ) : cycKer L s z ≤ cycKer L s 0 := by
  unfold cycKer
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by positivity)
  simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)

lemma exp_cycTerm_le_one (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (q : ℕ) :
    Real.exp (-(2 * s * (L : ℝ) ^ ((2 : ℝ) / 3)) * (1 - Real.cos (2 * π * q / ((L : ℝ) + 1)))) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ 1 - Real.cos (2 * π * q / ((L : ℝ) + 1)) := by linarith [Real.cos_le_one (2 * π * q / ((L : ℝ) + 1))]
  have h2 : 0 ≤ 2 * s * (L : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  nlinarith

lemma cycKer_zero_le_one (L : ℕ) {s : ℝ} (hs : 0 ≤ s) : cycKer L s 0 ≤ 1 := by
  unfold cycKer
  simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
  have hM : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  calc 1 / ((L : ℝ) + 1) * ∑ q : Fin (L + 1), Real.exp (-(2 * s * (L : ℝ) ^ ((2 : ℝ) / 3)) *
        (1 - Real.cos (2 * π * q / ((L : ℝ) + 1))))
      ≤ 1 / ((L : ℝ) + 1) * ∑ _q : Fin (L + 1), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => exp_cycTerm_le_one L hs q)
          (by positivity)
    _ = 1 := by simp; field_simp

lemma cycKer_le_one (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (z : ℤ) : cycKer L s z ≤ 1 :=
  (cycKer_le_zero L s z).trans (cycKer_zero_le_one L hs)

lemma cycKer_zero_anti (L : ℕ) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') :
    cycKer L s' 0 ≤ cycKer L s 0 := by
  unfold cycKer
  simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by positivity)
  rw [Real.exp_le_exp]
  have h1 : 0 ≤ 1 - Real.cos (2 * π * q / ((L : ℝ) + 1)) := by
    linarith [Real.cos_le_one (2 * π * q / ((L : ℝ) + 1))]
  have ha : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hss ha) h1
  nlinarith

lemma cycKer_zero_time (L : ℕ) : cycKer L 0 0 = 1 := by
  unfold cycKer
  simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, Int.cast_zero, zero_div,
    Real.cos_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_mul]
  push_cast
  field_simp


/-! ### Folded angles and the Gaussian bounds on `κ_s(0)` and `ρ_s` -/

/-- The angle `θ_q = 2πq/n` folded into `[0, π]`. -/
def thAbs (n q : ℕ) : ℝ := 2 * π * ((min q (n - q) : ℕ) : ℝ) / n

lemma thAbs_nonneg (n q : ℕ) : 0 ≤ thAbs n q := by unfold thAbs; positivity

lemma thAbs_le_pi {n : ℕ} (q : ℕ) (hn : 0 < n) : thAbs n q ≤ π := by
  unfold thAbs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : 2 * (min q (n - q)) ≤ n := by omega
  have h2' : 2 * ((min q (n - q) : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
  rw [div_le_iff₀ hn']
  nlinarith [Real.pi_pos]

lemma thAbs_zero (n : ℕ) : thAbs n 0 = 0 := by simp [thAbs]

lemma cos_eq_cos_thAbs {n q : ℕ} (hn : 0 < n) (hq : q ≤ n) (z : ℤ) :
    Real.cos (2 * π * q * z / n) = Real.cos (thAbs n q * z) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold thAbs
  rcases le_total q (n - q) with h | h
  · rw [min_eq_left h]; congr 1; ring
  · rw [min_eq_right h, Nat.cast_sub hq]
    rw [show 2 * π * ((n : ℝ) - q) / n * z = (z : ℝ) * (2 * π) - 2 * π * q * z / n by
      field_simp; try ring]
    rw [Real.cos_int_mul_two_pi_sub]

lemma cos_le_one_sub_thAbs {n q : ℕ} (hn : 0 < n) (hq : q ≤ n) :
    Real.cos (2 * π * q / n) ≤ 1 - 2 / π ^ 2 * thAbs n q ^ 2 := by
  have h := cos_eq_cos_thAbs hn hq 1
  simp only [Int.cast_one, mul_one] at h
  rw [h]
  exact Real.cos_le_one_sub_mul_cos_sq
    (abs_le.mpr ⟨by linarith [thAbs_nonneg n q, Real.pi_pos], thAbs_le_pi q hn⟩)

/-- `(1/n) Σ_{q ≠ 0} e^{-γ θ_q²} ≤ 1/(2√(πγ))` (sum vs Gaussian integral). -/
lemma sum_exp_thAbs_le {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) :
    (1 / (n : ℝ)) * ∑ q : Fin n, (if (q : ℕ) = 0 then 0 else Real.exp (-γ * thAbs n q ^ 2)) ≤
      1 / (2 * √(π * γ)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hn' : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  set c : ℝ := γ * (2 * π / ((N + 1 : ℕ) : ℝ)) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set g : ℕ → ℝ := fun r => Real.exp (-c * (r : ℝ) ^ 2) with hg
  have hterm : ∀ q : ℕ, (if q = 0 then 0 else Real.exp (-γ * thAbs (N + 1) q ^ 2)) ≤
      (if q = 0 then 0 else g q + g (N + 1 - q)) := by
    intro q
    split_ifs with h0
    · exact le_rfl
    · have e : -γ * thAbs (N + 1) q ^ 2 = -c * ((min q (N + 1 - q) : ℕ) : ℝ) ^ 2 := by
        simp only [thAbs, hc]; field_simp
      rw [e]
      rcases le_total q (N + 1 - q) with h | h
      · rw [min_eq_left h]
        have := (Real.exp_pos (-c * ((N + 1 - q : ℕ) : ℝ) ^ 2)).le
        simp only [hg]; linarith
      · rw [min_eq_right h]
        have := (Real.exp_pos (-c * ((q : ℕ) : ℝ) ^ 2)).le
        simp only [hg]; linarith
  have hsum1 : ∑ q : Fin (N + 1), (if (q : ℕ) = 0 then 0 else
        Real.exp (-γ * thAbs (N + 1) q ^ 2)) ≤
      ∑ q ∈ Finset.range (N + 1), (if q = 0 then 0 else g q + g (N + 1 - q)) := by
    rw [Fin.sum_univ_eq_sum_range (fun q => if q = 0 then (0 : ℝ) else
      Real.exp (-γ * thAbs (N + 1) q ^ 2)) (N + 1)]
    exact Finset.sum_le_sum fun q _ => hterm q
  have hsum2 : ∑ q ∈ Finset.range (N + 1), (if q = 0 then 0 else g q + g (N + 1 - q)) =
      2 * ∑ q ∈ Finset.range N, Real.exp (-c * ((q : ℝ) + 1) ^ 2) := by
    rw [Finset.sum_range_succ', if_pos rfl, add_zero]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ q ∈ Finset.range N, g (q + 1) =
        ∑ q ∈ Finset.range N, Real.exp (-c * ((q : ℝ) + 1) ^ 2) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [hg]
    have h2 : ∑ q ∈ Finset.range N, g (N + 1 - (q + 1)) = ∑ q ∈ Finset.range N, g (q + 1) := by
      rw [← Finset.sum_range_reflect (fun q => g (q + 1)) N]
      refine Finset.sum_congr rfl fun q hq => ?_
      have := Finset.mem_range.mp hq
      congr 1; omega
    rw [h2, h1]; ring
  have hgs := sum_range_exp_neg_sq_le hc0 N
  have hsq : √(π / c) = ((N + 1 : ℕ) : ℝ) / (2 * √(π * γ)) := by
    have hpg : 0 < π * γ := by positivity
    have e : π / c = (((N + 1 : ℕ) : ℝ) / (2 * √(π * γ))) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hpg.le, hc]
      field_simp
      try ring
    rw [e, Real.sqrt_sq (by positivity)]
  calc (1 / ((N + 1 : ℕ) : ℝ)) * ∑ q : Fin (N + 1), (if (q : ℕ) = 0 then 0 else
          Real.exp (-γ * thAbs (N + 1) q ^ 2))
      ≤ (1 / ((N + 1 : ℕ) : ℝ)) * (2 * (√(π / c) / 2)) := by
        refine mul_le_mul_of_nonneg_left (hsum1.trans ?_) (by positivity)
        rw [hsum2]; linarith
    _ = 1 / (2 * √(π * γ)) := by
        rw [hsq]; field_simp

/-- **Return probability of the cycle**: `κ_s(0) ≤ 1/(L+1) + (π/(8sL^{2/3}))^{1/2}`. -/
theorem cycKer_zero_le {L : ℕ} (hL : 1 ≤ L) {s : ℝ} (hs : 0 < s) :
    cycKer L s 0 ≤ 1 / ((L : ℝ) + 1) + Real.sqrt (π / (8 * s * (L : ℝ) ^ ((2 : ℝ) / 3))) := by
  set a := (L : ℝ) ^ ((2 : ℝ) / 3) with ha
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have ha0 : 0 < a := Real.rpow_pos_of_pos hL' _
  set γ := 4 * s * a / π ^ 2 with hγ
  have hγ0 : 0 < γ := by positivity
  have hM : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
  have hterm : ∀ q : Fin (L + 1), Real.exp (-(2 * s * a) *
      (1 - Real.cos (2 * π * q / ((L : ℝ) + 1)))) * Real.cos (2 * π * q * ((0 : ℤ) : ℝ) /
        ((L : ℝ) + 1)) ≤ (if (q : ℕ) = 0 then 1 else 0) +
      (if (q : ℕ) = 0 then 0 else Real.exp (-γ * thAbs (L + 1) q ^ 2)) := by
    intro q
    simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
    have hc := cos_le_one_sub_thAbs (n := L + 1) (q := q) (by omega) q.isLt.le
    rw [hM] at hc
    have hb : Real.exp (-(2 * s * a) * (1 - Real.cos (2 * π * q / ((L : ℝ) + 1)))) ≤
        Real.exp (-γ * thAbs (L + 1) q ^ 2) := by
      rw [Real.exp_le_exp]
      have h1 : 2 / π ^ 2 * thAbs (L + 1) q ^ 2 ≤ 1 - Real.cos (2 * π * q / ((L : ℝ) + 1)) := by
        linarith
      have h2sa : 0 ≤ 2 * s * a := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 h2sa
      have e : γ * thAbs (L + 1) q ^ 2 = 2 * s * a * (2 / π ^ 2 * thAbs (L + 1) q ^ 2) := by
        rw [hγ]; field_simp; try ring
      nlinarith
    split_ifs with h0
    · have hq0 : ((q : ℕ) : ℝ) = 0 := by exact_mod_cast h0
      simp [hq0]
    · simpa using hb
  have hsum0 : ∑ q : Fin (L + 1), (if (q : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun q => if q = 0 then (1 : ℝ) else 0) (L + 1)]
    simp
  have hmain := sum_exp_thAbs_le (n := L + 1) (by omega) hγ0
  rw [hM] at hmain
  have hfin : 1 / (2 * √(π * γ)) ≤ Real.sqrt (π / (8 * s * a)) := by
    have hpg : 0 < π * γ := by positivity
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow, mul_pow, Real.sq_sqrt hpg.le]
    have e : π * γ = 4 * s * a / π := by rw [hγ]; field_simp; try ring
    rw [e]
    rw [show (1 : ℝ) ^ 2 / (2 ^ 2 * (4 * s * a / π)) = π / (16 * s * a) by field_simp; try ring]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith)
  unfold cycKer
  calc 1 / ((L : ℝ) + 1) * ∑ q : Fin (L + 1), Real.exp (-(2 * s * a) *
        (1 - Real.cos (2 * π * q / ((L : ℝ) + 1)))) * Real.cos (2 * π * q * ((0 : ℤ) : ℝ) /
          ((L : ℝ) + 1))
      ≤ 1 / ((L : ℝ) + 1) * ∑ q : Fin (L + 1), ((if (q : ℕ) = 0 then 1 else 0) +
          (if (q : ℕ) = 0 then 0 else Real.exp (-γ * thAbs (L + 1) q ^ 2))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hterm q) (by positivity)
    _ = 1 / ((L : ℝ) + 1) + 1 / ((L : ℝ) + 1) * ∑ q : Fin (L + 1),
          (if (q : ℕ) = 0 then 0 else Real.exp (-γ * thAbs (L + 1) q ^ 2)) := by
        rw [Finset.sum_add_distrib, hsum0, mul_add, mul_one]
    _ ≤ 1 / ((L : ℝ) + 1) + Real.sqrt (π / (8 * s * a)) := by linarith

/-- The second moment of the folded frequency under the cycle kernel:
`ρ_s = (1/(L+1)) Σ_q θ_q² e^{-2sL^{2/3}(1 - cos θ_q)}`. -/
def cycRho (L : ℕ) (s : ℝ) : ℝ :=
  (1 / ((L : ℝ) + 1)) * ∑ q : Fin (L + 1), thAbs (L + 1) q ^ 2 *
    Real.exp (-(2 * s * (L : ℝ) ^ ((2 : ℝ) / 3)) * (1 - Real.cos (2 * π * q / ((L : ℝ) + 1))))

lemma cycRho_nonneg (L : ℕ) (s : ℝ) : 0 ≤ cycRho L s := by unfold cycRho; positivity

lemma cycRho_anti (L : ℕ) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') : cycRho L s' ≤ cycRho L s := by
  unfold cycRho
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Real.exp_le_exp]
  have h1 : 0 ≤ 1 - Real.cos (2 * π * q / ((L : ℝ) + 1)) := by
    linarith [Real.cos_le_one (2 * π * q / ((L : ℝ) + 1))]
  have ha : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hss ha) h1
  nlinarith

lemma exp_neg_one_mul_pi_sq_le : Real.exp (-1) * π ^ 2 ≤ 4 := by
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos 1)]
  have h1 := Real.pi_lt_d2
  have h2 := Real.exp_one_gt_d9
  have h3 := Real.pi_pos
  nlinarith

/-- `ρ_s ≤ (2/(sL^{2/3})) (π/(8sL^{2/3}))^{1/2}`. -/
theorem cycRho_le {L : ℕ} (hL : 1 ≤ L) {s : ℝ} (hs : 0 < s) :
    cycRho L s ≤ 2 / (s * (L : ℝ) ^ ((2 : ℝ) / 3)) *
      Real.sqrt (π / (8 * s * (L : ℝ) ^ ((2 : ℝ) / 3))) := by
  set a := (L : ℝ) ^ ((2 : ℝ) / 3) with ha
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have ha0 : 0 < a := Real.rpow_pos_of_pos hL' _
  set γ := 4 * s * a / π ^ 2 with hγ
  have hγ0 : 0 < γ := by positivity
  have hM : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
  have hterm : ∀ q : Fin (L + 1), thAbs (L + 1) q ^ 2 * Real.exp (-(2 * s * a) *
      (1 - Real.cos (2 * π * q / ((L : ℝ) + 1)))) ≤
      2 * Real.exp (-1) / γ * (if (q : ℕ) = 0 then 0 else
        Real.exp (-(γ / 2) * thAbs (L + 1) q ^ 2)) := by
    intro q
    have hc := cos_le_one_sub_thAbs (n := L + 1) (q := q) (by omega) q.isLt.le
    rw [hM] at hc
    have hb : Real.exp (-(2 * s * a) * (1 - Real.cos (2 * π * q / ((L : ℝ) + 1)))) ≤
        Real.exp (-γ * thAbs (L + 1) q ^ 2) := by
      rw [Real.exp_le_exp]
      have h1 : 2 / π ^ 2 * thAbs (L + 1) q ^ 2 ≤ 1 - Real.cos (2 * π * q / ((L : ℝ) + 1)) := by
        linarith
      have h2sa : 0 ≤ 2 * s * a := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 h2sa
      have e : γ * thAbs (L + 1) q ^ 2 = 2 * s * a * (2 / π ^ 2 * thAbs (L + 1) q ^ 2) := by
        rw [hγ]; field_simp; try ring
      nlinarith
    split_ifs with h0
    · rw [h0, thAbs_zero]; simp
    · set T := thAbs (L + 1) q
      have hT := mul_exp_neg_le (γ / 2 * T ^ 2)
      have hsplit : Real.exp (-γ * T ^ 2) =
          Real.exp (-(γ / 2 * T ^ 2)) * Real.exp (-(γ / 2) * T ^ 2) := by
        rw [← Real.exp_add]; ring_nf
      calc T ^ 2 * Real.exp (-(2 * s * a) * (1 - Real.cos (2 * π * q / ((L : ℝ) + 1))))
          ≤ T ^ 2 * Real.exp (-γ * T ^ 2) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ = (2 / γ) * ((γ / 2 * T ^ 2) * Real.exp (-(γ / 2 * T ^ 2))) *
              Real.exp (-(γ / 2) * T ^ 2) := by
            rw [hsplit]; field_simp
        _ ≤ (2 / γ) * Real.exp (-1) * Real.exp (-(γ / 2) * T ^ 2) := by
            gcongr
        _ = 2 * Real.exp (-1) / γ * Real.exp (-(γ / 2) * T ^ 2) := by ring
  have hmain := sum_exp_thAbs_le (n := L + 1) (by omega) (half_pos hγ0)
  rw [hM] at hmain
  have hfin : 1 / (2 * √(π * (γ / 2))) ≤ Real.sqrt (π / (8 * s * a)) := by
    have hpg : 0 < π * (γ / 2) := by positivity
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow, mul_pow, Real.sq_sqrt hpg.le]
    have e : π * (γ / 2) = 2 * s * a / π := by rw [hγ]; field_simp; try ring
    rw [e]
    rw [show (1 : ℝ) ^ 2 / (2 ^ 2 * (2 * s * a / π)) = π / (8 * s * a) by field_simp; try ring]
  have hcoef : 2 * Real.exp (-1) / γ ≤ 2 / (s * a) := by
    have hsa : 0 < s * a := mul_pos hs ha0
    have e : 2 * Real.exp (-1) / γ = Real.exp (-1) * π ^ 2 / (2 * (s * a)) := by
      rw [hγ]; field_simp; try ring
    rw [e, div_le_div_iff₀ (by positivity) hsa]
    have := mul_le_mul_of_nonneg_right exp_neg_one_mul_pi_sq_le hsa.le
    nlinarith
  unfold cycRho
  calc 1 / ((L : ℝ) + 1) * ∑ q : Fin (L + 1), thAbs (L + 1) q ^ 2 * Real.exp (-(2 * s * a) *
        (1 - Real.cos (2 * π * q / ((L : ℝ) + 1))))
      ≤ 1 / ((L : ℝ) + 1) * ∑ q : Fin (L + 1), 2 * Real.exp (-1) / γ * (if (q : ℕ) = 0 then 0
          else Real.exp (-(γ / 2) * thAbs (L + 1) q ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hterm q) (by positivity)
    _ = 2 * Real.exp (-1) / γ * (1 / ((L : ℝ) + 1) * ∑ q : Fin (L + 1),
          (if (q : ℕ) = 0 then 0 else Real.exp (-(γ / 2) * thAbs (L + 1) q ^ 2))) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 2 / (s * a) * Real.sqrt (π / (8 * s * a)) := by
        refine mul_le_mul hcoef (hmain.trans hfin) ?_ (by positivity)
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => ?_)
        split_ifs <;> positivity

/-! ### The difference `κ_a(0)κ_b(0) - κ_a(n)κ_b(n)` -/

lemma one_sub_cos_mul_cos_le (A B : ℝ) :
    1 - Real.cos A * Real.cos B ≤ A ^ 2 / 2 + B ^ 2 / 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := A)
  have h2 := Real.one_sub_sq_div_two_le_cos (x := B)
  have h3 := Real.cos_le_one A
  have h4 := Real.cos_le_one B
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)]

lemma sum_mul_sub_le_aux {ι : Type*} (s : Finset ι) (E₁ E₂ C T : ι → ℝ) (w : ℝ)
    (h₁ : ∀ q ∈ s, 0 ≤ E₁ q) (h₂ : ∀ q ∈ s, 0 ≤ E₂ q)
    (hC : ∀ q ∈ s, ∀ q' ∈ s, 1 - C q * C q' ≤ w / 2 * (T q ^ 2 + T q' ^ 2)) :
    (∑ q ∈ s, E₁ q) * (∑ q ∈ s, E₂ q) - (∑ q ∈ s, E₁ q * C q) * (∑ q ∈ s, E₂ q * C q) ≤
      w / 2 * ((∑ q ∈ s, T q ^ 2 * E₁ q) * (∑ q ∈ s, E₂ q) +
        (∑ q ∈ s, E₁ q) * (∑ q ∈ s, T q ^ 2 * E₂ q)) := by
  have hL : (∑ q ∈ s, E₁ q) * (∑ q ∈ s, E₂ q) - (∑ q ∈ s, E₁ q * C q) * (∑ q ∈ s, E₂ q * C q) =
      ∑ q ∈ s, ∑ q' ∈ s, (E₁ q * E₂ q' - E₁ q * C q * (E₂ q' * C q')) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_sub_distrib]
  have hR : w / 2 * ((∑ q ∈ s, T q ^ 2 * E₁ q) * (∑ q ∈ s, E₂ q) +
        (∑ q ∈ s, E₁ q) * (∑ q ∈ s, T q ^ 2 * E₂ q)) =
      ∑ q ∈ s, ∑ q' ∈ s, (w / 2 * (T q ^ 2 * E₁ q * E₂ q' + E₁ q * (T q' ^ 2 * E₂ q'))) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [hL, hR]
  refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun q' hq' => ?_
  have h0 : 0 ≤ E₁ q * E₂ q' := mul_nonneg (h₁ q hq) (h₂ q' hq')
  calc E₁ q * E₂ q' - E₁ q * C q * (E₂ q' * C q') = E₁ q * E₂ q' * (1 - C q * C q') := by ring
    _ ≤ E₁ q * E₂ q' * (w / 2 * (T q ^ 2 + T q' ^ 2)) :=
        mul_le_mul_of_nonneg_left (hC q hq q' hq') h0
    _ = w / 2 * (T q ^ 2 * E₁ q * E₂ q' + E₁ q * (T q' ^ 2 * E₂ q')) := by ring

/-- **Lipschitz bound of the two-time kernel product**:
`κ_a(0)κ_b(0) - κ_a(n)κ_b(n) ≤ (n²/2)(ρ_a κ_b(0) + κ_a(0) ρ_b)`. -/
theorem cycKer_mul_sub_le (L : ℕ) (a b : ℝ) (z : ℤ) :
    cycKer L a 0 * cycKer L b 0 - cycKer L a z * cycKer L b z ≤
      ((z : ℝ) ^ 2 / 2) * (cycRho L a * cycKer L b 0 + cycKer L a 0 * cycRho L b) := by
  set M' := 1 / ((L : ℝ) + 1) with hM'
  set E : ℝ → Fin (L + 1) → ℝ := fun s q => Real.exp (-(2 * s * (L : ℝ) ^ ((2 : ℝ) / 3)) *
    (1 - Real.cos (2 * π * q / ((L : ℝ) + 1)))) with hE
  set T : Fin (L + 1) → ℝ := fun q => thAbs (L + 1) q with hT
  set C : Fin (L + 1) → ℝ := fun q => Real.cos (thAbs (L + 1) q * z) with hCdef
  have hk0 : ∀ s, cycKer L s 0 = M' * ∑ q, E s q := by
    intro s; unfold cycKer; simp [hE, hM']
  have hkz : ∀ s, cycKer L s z = M' * ∑ q, E s q * C q := by
    intro s; unfold cycKer
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    have := cos_eq_cos_thAbs (n := L + 1) (q := q) (by omega) q.isLt.le z
    push_cast at this
    simp only [hE, hCdef]
    rw [this]
  have hkr : ∀ s, cycRho L s = M' * ∑ q, T q ^ 2 * E s q := fun s => rfl
  rw [hk0, hk0, hkz, hkz, hkr, hkr]
  have aux := sum_mul_sub_le_aux Finset.univ (E a) (E b) C T ((z : ℝ) ^ 2)
    (fun q _ => (Real.exp_pos _).le) (fun q _ => (Real.exp_pos _).le) (fun q _ q' _ => by
      have := one_sub_cos_mul_cos_le (T q * z) (T q' * z)
      simp only [hCdef, hT] at this ⊢
      nlinarith [this])
  have hM : 0 ≤ M' ^ 2 := sq_nonneg _
  calc (M' * ∑ q, E a q) * (M' * ∑ q, E b q) - (M' * ∑ q, E a q * C q) * (M' * ∑ q, E b q * C q)
      = M' ^ 2 * ((∑ q, E a q) * (∑ q, E b q) - (∑ q, E a q * C q) * (∑ q, E b q * C q)) := by
        ring
    _ ≤ M' ^ 2 * ((z : ℝ) ^ 2 / 2 * ((∑ q, T q ^ 2 * E a q) * (∑ q, E b q) +
          (∑ q, E a q) * (∑ q, T q ^ 2 * E b q))) := mul_le_mul_of_nonneg_left aux hM
    _ = (z : ℝ) ^ 2 / 2 * ((M' * ∑ q, T q ^ 2 * E a q) * (M' * ∑ q, E b q) +
          (M' * ∑ q, E a q) * (M' * ∑ q, T q ^ 2 * E b q)) := by ring

lemma cycKer_mul_sub_nonneg (L : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℤ) :
    0 ≤ cycKer L a 0 * cycKer L b 0 - cycKer L a z * cycKer L b z :=
  sub_nonneg.mpr (mul_le_mul (cycKer_le_zero L a z) (cycKer_le_zero L b z)
    (cycKer_nonneg L hb z) (cycKer_nonneg L ha 0))

/-! ### Gaussian off-diagonal decay -/

/-- **Off-diagonal (Chernoff) decay of the cycle kernel**: for `ξ ≥ 0` and `2|n| ≤ L + 1`,
`κ_s(n) ≤ 2 e^{-|n|ξ + 2sL^{2/3}(cosh ξ - 1)}`. With `ξ ≤ 1`, `cosh ξ - 1 ≤ ξ²`
(`cosh_sub_one_le_sq`) this is the Gaussian bound `2e^{-n²/(8sL^{2/3})}` at `ξ = |n|/(4sL^{2/3})`. -/
theorem cycKer_le_gauss (L : ℕ) {s : ℝ} (hs : 0 ≤ s) {ξ : ℝ} (hξ : 0 ≤ ξ) (z : ℤ)
    (hz : 2 * |z| ≤ (L : ℤ) + 1) :
    cycKer L s z ≤
      2 * Real.exp (-|(z : ℝ)| * ξ + 2 * s * (L : ℝ) ^ ((2 : ℝ) / 3) * (Real.cosh ξ - 1)) := by
  set a := (L : ℝ) ^ ((2 : ℝ) / 3) with ha
  have ha0 : 0 ≤ a := by positivity
  rw [cycKer_eq_exp_adj]
  set V : ℝ := ((((z : ZMod (L + 1)) - 0 : ZMod (L + 1)).valMinAbs : ℤ) : ℝ) with hVdef
  have hV : |(z : ℝ)| ≤ |V| := by
    have hnat : z.natAbs ≤ (L + 1) / 2 := by
      have := Int.natCast_natAbs z
      omega
    have h := ZMod.natAbs_min_of_le_div_two (L + 1) z
      (((z : ZMod (L + 1)) - 0 : ZMod (L + 1)).valMinAbs) (by simp) hnat
    rw [hVdef, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs]
    exact_mod_cast h
  have hexp : exp ((s * a) • cycAdj (L + 1)) 0 (z : ZMod (L + 1)) ≤
      Real.exp (s * a * (2 * Real.cosh ξ)) * (2 * Real.exp (-(ξ * |V|))) := by
    have h1 := hasSum_exp_apply_gen ((s * a) • cycAdj (L + 1)) 0 (z : ZMod (L + 1))
    have h2 : HasSum (fun k : ℕ => ((k.factorial : ℝ))⁻¹ * (s * a * (2 * Real.cosh ξ)) ^ k *
        (2 * Real.exp (-(ξ * |V|))))
        (Real.exp (s * a * (2 * Real.cosh ξ)) * (2 * Real.exp (-(ξ * |V|)))) := by
      have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s * a * (2 * Real.cosh ξ))
      rw [← Real.exp_eq_exp_ℝ] at h
      simpa [smul_eq_mul] using h.mul_right (2 * Real.exp (-(ξ * |V|)))
    refine hasSum_le (fun k => ?_) h1 h2
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    have hA := cycAdj_pow_le_exp hξ k (0 : ZMod (L + 1)) (z : ZMod (L + 1))
    have hk : 0 ≤ ((k.factorial : ℝ))⁻¹ * (s * a) ^ k := by positivity
    calc ((k.factorial : ℝ))⁻¹ * ((s * a) ^ k * (cycAdj (L + 1) ^ k) 0 (z : ZMod (L + 1)))
        = (((k.factorial : ℝ))⁻¹ * (s * a) ^ k) * (cycAdj (L + 1) ^ k) 0 (z : ZMod (L + 1)) := by
          ring
      _ ≤ (((k.factorial : ℝ))⁻¹ * (s * a) ^ k) *
            (2 * (2 * Real.cosh ξ) ^ k * Real.exp (-(ξ * |V|))) :=
          mul_le_mul_of_nonneg_left hA hk
      _ = ((k.factorial : ℝ))⁻¹ * (s * a * (2 * Real.cosh ξ)) ^ k *
            (2 * Real.exp (-(ξ * |V|))) := by rw [mul_pow]; ring
  calc Real.exp (-(2 * s * a)) * exp ((s * a) • cycAdj (L + 1)) 0 (z : ZMod (L + 1))
      ≤ Real.exp (-(2 * s * a)) * (Real.exp (s * a * (2 * Real.cosh ξ)) *
          (2 * Real.exp (-(ξ * |V|)))) := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ = 2 * Real.exp (-(ξ * |V|) + 2 * s * a * (Real.cosh ξ - 1)) := by
        rw [show Real.exp (-(2 * s * a)) * (Real.exp (s * a * (2 * Real.cosh ξ)) *
          (2 * Real.exp (-(ξ * |V|)))) = 2 * (Real.exp (-(2 * s * a)) *
            Real.exp (s * a * (2 * Real.cosh ξ)) * Real.exp (-(ξ * |V|))) by ring,
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ ≤ 2 * Real.exp (-|(z : ℝ)| * ξ + 2 * s * a * (Real.cosh ξ - 1)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left hV hξ]

end

end MellinAveraging.BandWhite

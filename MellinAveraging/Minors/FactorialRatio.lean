import Mathlib

/-!
# Factorial ratios of the GUE-minor kernel (App. A.2)

The off-diagonal blocks of the GUE-minor kernel, eq:minorkernel, carry the ratios
`d_{-q}(r')/d_{-q}(r)` and `d_p(r)/d_p(r')` with `d_ℓ(r) = √(Γ(r+ℓ+1)/Γ(r+1))` and
`r' = r + k`. The paper uses `d_{-q}(r')/d_{-q}(r) ≃ e^{-kq/(2L)}`, `d_p(r)/d_p(r') ≃ e^{-kp/(2L)}`
for `q, p ≪ L`, "smaller still" for larger `q, p`, and that both sums are cut off after
`∼ L/k` terms. This file proves these with explicit two-sided bounds, valid for all `q, p`.

## Main statements

* `dFac`, `dFac_neg_eq` (`d_{-q}(r)² = 1/r^{(q)}`, falling factorial), `dFac_nat_eq`
  (`d_p(r)² = (r+p)^{(p)}`).
* Negative index (`q ≤ r`):
  `exp_le_dFac_neg_ratio`: `e^{-kq/(2(r-q+1))} ≤ d_{-q}(r+k)/d_{-q}(r)`;
  `dFac_neg_ratio_le`: `d_{-q}(r+k)/d_{-q}(r) ≤ e^{-kq/(2(r+k))}`.
* Positive index:
  `exp_le_dFac_nat_ratio`: `e^{-kp/(2(r+1))} ≤ d_p(r)/d_p(r+k)`;
  `dFac_nat_ratio_le`: `d_p(r)/d_p(r+k) ≤ e^{-kp/(2(r+k+p))}`;
  `dFac_nat_ratio_sq_le_pow`: `(d_p(r)/d_p(r+k))² ≤ ((r+k)/(r+k+p))^k` (decay in `p` for large `p`).
* Sums ("cut off after `∼ L/k` terms"), with `r' = r + k`:
  `sum_dFac_neg_ratio_le`: `∑_{q=1}^{r} d_{-q}(r')/d_{-q}(r) ≤ 2r'/k`;
  `sum_dFac_neg_ratio_sq_le`: `∑_{q=1}^{r} (d_{-q}(r')/d_{-q}(r))² ≤ r'/k`;
  `sum_dFac_nat_ratio_sq_le`: `∑_{p<N} (d_p(r)/d_p(r'))² ≤ 1 + r'/(k-1)` for `k ≥ 2`;
  `sum_dFac_nat_ratio_le`: `∑_{p<N} d_p(r)/d_p(r') ≤ 1 + r'/(k/2 - 1)` for `k ≥ 4`.
-/

open Real Finset
open scoped Nat

namespace MellinAveraging.Minors

/-- `d_ℓ(r) = √(Γ(r+ℓ+1)/Γ(r+1))` of eq:minorkernel. -/
noncomputable def dFac (ℓ : ℤ) (r : ℕ) : ℝ :=
  √(Real.Gamma ((r : ℝ) + ℓ + 1) / Real.Gamma ((r : ℝ) + 1))

lemma descFactorial_pos_real {n k : ℕ} (h : k ≤ n) : (0 : ℝ) < n.descFactorial k := by
  exact_mod_cast Nat.descFactorial_pos.2 h

/-- `d_{-q}(r) = (r(r-1)⋯(r-q+1))^{-1/2}` for `q ≤ r`. -/
lemma dFac_neg_eq {q r : ℕ} (hq : q ≤ r) :
    dFac (-(q : ℤ)) r = √(1 / (r.descFactorial q : ℝ)) := by
  unfold dFac
  have h1 : (r : ℝ) + ((-(q : ℤ) : ℤ) : ℝ) + 1 = ((r - q : ℕ) : ℝ) + 1 := by
    push_cast [Nat.cast_sub hq]; ring
  rw [h1, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  congr 1
  have h := Nat.factorial_mul_descFactorial hq
  have hpos := descFactorial_pos_real hq
  have hf : (0 : ℝ) < ((r - q)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [← h]
  push_cast
  field_simp

/-- `d_p(r) = ((r+1)(r+2)⋯(r+p))^{1/2}`. -/
lemma dFac_nat_eq (p r : ℕ) : dFac (p : ℤ) r = √((r + p).descFactorial p : ℝ) := by
  unfold dFac
  have h1 : (r : ℝ) + ((p : ℤ) : ℝ) + 1 = ((r + p : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [h1, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  congr 1
  have h := Nat.factorial_mul_descFactorial (n := r + p) (k := p) (by omega)
  rw [Nat.add_sub_cancel] at h
  have hf : (0 : ℝ) < (r ! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [← h]
  push_cast
  field_simp

lemma dFac_neg_pos {q r : ℕ} (hq : q ≤ r) : 0 < dFac (-(q : ℤ)) r := by
  rw [dFac_neg_eq hq]
  exact Real.sqrt_pos.2 (by have := descFactorial_pos_real hq; positivity)

lemma dFac_nat_pos (p r : ℕ) : 0 < dFac (p : ℤ) r := by
  rw [dFac_nat_eq]
  exact Real.sqrt_pos.2 (descFactorial_pos_real (by omega))

/-- `(d_{-q}(r')/d_{-q}(r))² = r^{(q)}/r'^{(q)}` (falling factorials), for `q ≤ r ≤ r'`. -/
lemma dFac_neg_ratio_sq {q r r' : ℕ} (hq : q ≤ r) (hr : r ≤ r') :
    (dFac (-(q : ℤ)) r' / dFac (-(q : ℤ)) r) ^ 2
      = (r.descFactorial q : ℝ) / r'.descFactorial q := by
  have h1 := descFactorial_pos_real hq
  have h2 := descFactorial_pos_real (hq.trans hr)
  rw [div_pow, dFac_neg_eq hq, dFac_neg_eq (hq.trans hr), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

/-- `(d_p(r)/d_p(r'))² = (r+p)^{(p)}/(r'+p)^{(p)}`. -/
lemma dFac_nat_ratio_sq (p r r' : ℕ) :
    (dFac (p : ℤ) r / dFac (p : ℤ) r') ^ 2
      = ((r + p).descFactorial p : ℝ) / (r' + p).descFactorial p := by
  rw [div_pow, dFac_nat_eq, dFac_nat_eq, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]

/-! ## Falling-factorial ratios -/

/-- `a^{(m)}/b^{(m)} ≤ (a/b)^m` for `m ≤ a ≤ b`. -/
lemma descFactorial_div_le {m a b : ℕ} (hma : m ≤ a) (hab : a ≤ b) :
    (a.descFactorial m : ℝ) / b.descFactorial m ≤ ((a : ℝ) / b) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : m < a := hma
    have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hbm : (0 : ℝ) < (b : ℝ) - m := by
      have : (m : ℝ) < b := by exact_mod_cast (show m < b by omega)
      linarith
    have hdb := descFactorial_pos_real (show m ≤ b by omega)
    have hda := descFactorial_pos_real (show m ≤ a by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    push_cast [Nat.cast_sub (show m ≤ a by omega), Nat.cast_sub (show m ≤ b by omega)]
    have hfac : ((a : ℝ) - m) / ((b : ℝ) - m) ≤ (a : ℝ) / b := by
      rw [div_le_div_iff₀ hbm hb]
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hfac0 : 0 ≤ ((a : ℝ) - m) / ((b : ℝ) - m) := by
      apply div_nonneg _ hbm.le
      have : (m : ℝ) < a := by exact_mod_cast hm
      linarith
    calc ((a : ℝ) - m) * a.descFactorial m / (((b : ℝ) - m) * b.descFactorial m)
        = ((a : ℝ) - m) / ((b : ℝ) - m) * ((a.descFactorial m : ℝ) / b.descFactorial m) := by
          field_simp
      _ ≤ (a : ℝ) / b * ((a : ℝ) / b) ^ m :=
          mul_le_mul hfac (ih (by omega)) (by positivity) (by positivity)
      _ = ((a : ℝ) / b) ^ (m + 1) := by ring

/-- `((a-m+1)/(b-m+1))^m ≤ a^{(m)}/b^{(m)}` for `m ≤ a ≤ b`. -/
lemma le_descFactorial_div {m a b : ℕ} (hma : m ≤ a) (hab : a ≤ b) :
    (((a : ℝ) - m + 1) / ((b : ℝ) - m + 1)) ^ m
      ≤ (a.descFactorial m : ℝ) / b.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : m < a := hma
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hma' : (m : ℝ) < a := by exact_mod_cast hm
    have hbm : (0 : ℝ) < (b : ℝ) - m := by linarith
    have hdb := descFactorial_pos_real (show m ≤ b by omega)
    have hda := descFactorial_pos_real (show m ≤ a by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    push_cast [Nat.cast_sub (show m ≤ a by omega), Nat.cast_sub (show m ≤ b by omega)]
    have e : (a : ℝ) - ((m : ℝ) + 1) + 1 = a - m := by ring
    have e' : (b : ℝ) - ((m : ℝ) + 1) + 1 = b - m := by ring
    rw [e, e']
    have hmono : ((a : ℝ) - m) / ((b : ℝ) - m) ≤ ((a : ℝ) - m + 1) / ((b : ℝ) - m + 1) := by
      rw [div_le_div_iff₀ hbm (by linarith)]
      nlinarith
    have h0 : 0 ≤ ((a : ℝ) - m) / ((b : ℝ) - m) := div_nonneg (by linarith) hbm.le
    calc (((a : ℝ) - m) / ((b : ℝ) - m)) ^ (m + 1)
        = (((a : ℝ) - m) / ((b : ℝ) - m)) ^ m * (((a : ℝ) - m) / ((b : ℝ) - m)) := pow_succ _ _
      _ ≤ (((a : ℝ) - m + 1) / ((b : ℝ) - m + 1)) ^ m * (((a : ℝ) - m) / ((b : ℝ) - m)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hmono m) h0
      _ ≤ ((a.descFactorial m : ℝ) / b.descFactorial m) * (((a : ℝ) - m) / ((b : ℝ) - m)) :=
          mul_le_mul_of_nonneg_right (ih (by omega)) h0
      _ = ((a : ℝ) - m) * a.descFactorial m / (((b : ℝ) - m) * b.descFactorial m) := by
          field_simp

/-- Symmetry of the positive-index ratio:
`(r+p)^{(p)}/(r+k+p)^{(p)} = (r+k)^{(k)}/(r+k+p)^{(k)}`, i.e.
`Γ(r+p+1)Γ(r+k+1)/(Γ(r+1)Γ(r+k+p+1))` is symmetric in `p ↔ k`. -/
lemma descFactorial_ratio_symm (r k p : ℕ) :
    ((r + p).descFactorial p : ℝ) / (r + k + p).descFactorial p
      = ((r + k).descFactorial k : ℝ) / (r + k + p).descFactorial k := by
  have h1 : r ! * (r + p).descFactorial p = (r + p)! := by
    have := Nat.factorial_mul_descFactorial (n := r + p) (k := p) (by omega)
    rwa [Nat.add_sub_cancel] at this
  have h2 : (r + p)! * (r + k + p).descFactorial k = (r + k + p)! := by
    have := Nat.factorial_mul_descFactorial (n := r + k + p) (k := k) (by omega)
    rwa [show r + k + p - k = r + p by omega] at this
  have h3 : r ! * (r + k).descFactorial k = (r + k)! := by
    have := Nat.factorial_mul_descFactorial (n := r + k) (k := k) (by omega)
    rwa [Nat.add_sub_cancel] at this
  have h4 : (r + k)! * (r + k + p).descFactorial p = (r + k + p)! := by
    have := Nat.factorial_mul_descFactorial (n := r + k + p) (k := p) (by omega)
    rwa [Nat.add_sub_cancel] at this
  have key : (r + p).descFactorial p * (r + k + p).descFactorial k
      = (r + k).descFactorial k * (r + k + p).descFactorial p := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r)
    calc r ! * ((r + p).descFactorial p * (r + k + p).descFactorial k)
        = (r ! * (r + p).descFactorial p) * (r + k + p).descFactorial k := by ring
      _ = (r + k + p)! := by rw [h1, h2]
      _ = (r ! * (r + k).descFactorial k) * (r + k + p).descFactorial p := by rw [h3, h4]
      _ = r ! * ((r + k).descFactorial k * (r + k + p).descFactorial p) := by ring
  have hA := descFactorial_pos_real (show p ≤ r + k + p by omega)
  have hB := descFactorial_pos_real (show k ≤ r + k + p by omega)
  rw [div_eq_div_iff hA.ne' hB.ne']
  exact_mod_cast key

/-! ## Elementary exponential bounds -/

/-- `(1 - x)^m ≤ e^{-m x}` for `x ≤ 1`. -/
lemma one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m * x)) := by
  have h := Real.add_one_le_exp (-x)
  calc (1 - x) ^ m ≤ Real.exp (-x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
    _ = Real.exp (-(m * x)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- `e^{-m x/(1-x)} ≤ (1 - x)^m` for `x < 1`. -/
lemma exp_le_one_sub_pow {x : ℝ} (hx1 : x < 1) (m : ℕ) :
    Real.exp (-(m * (x / (1 - x)))) ≤ (1 - x) ^ m := by
  have hpos : 0 < 1 - x := by linarith
  have hlog : -(x / (1 - x)) ≤ Real.log (1 - x) := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
    linarith
  have h1 : Real.exp (-(x / (1 - x))) ≤ 1 - x :=
    calc Real.exp (-(x / (1 - x))) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.2 hlog
      _ = 1 - x := Real.exp_log hpos
  calc Real.exp (-(m * (x / (1 - x)))) = Real.exp (-(x / (1 - x))) ^ m := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ (1 - x) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h1 m

/-- From a bound on the square to a bound on a nonnegative number. -/
lemma le_exp_half_of_sq_le {R y : ℝ} (hR : 0 ≤ R) (h : R ^ 2 ≤ Real.exp (-y)) :
    R ≤ Real.exp (-(y / 2)) := by
  have e : Real.exp (-(y / 2)) ^ 2 = Real.exp (-y) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [← e] at h
  exact (pow_le_pow_iff_left₀ hR (Real.exp_pos _).le two_ne_zero).1 h

lemma exp_half_le_of_le_sq {R y : ℝ} (hR : 0 ≤ R) (h : Real.exp (-y) ≤ R ^ 2) :
    Real.exp (-(y / 2)) ≤ R := by
  have e : Real.exp (-(y / 2)) ^ 2 = Real.exp (-y) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [← e] at h
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le hR two_ne_zero).1 h

/-! ## The two-sided per-term estimates -/

/-- Negative index, upper bound: `d_{-q}(r+k)/d_{-q}(r) ≤ e^{-kq/(2(r+k))}` for `q ≤ r`. -/
theorem dFac_neg_ratio_le {q r k : ℕ} (hq : q ≤ r) :
    dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r ≤ Real.exp (-(k * q / (2 * (r + k)))) := by
  have hR : 0 ≤ dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r :=
    div_nonneg (dFac_neg_pos (by omega)).le (dFac_neg_pos hq).le
  rcases Nat.eq_zero_or_pos (r + k) with h0 | hpos
  · have hr : r = 0 := by omega
    have hk : k = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hr hk hq0
    rw [div_self (dFac_neg_pos le_rfl).ne']
    simp
  have hrk : (0 : ℝ) < (r : ℝ) + k := by exact_mod_cast hpos
  rw [show k * (q : ℝ) / (2 * (r + k)) = (q * ((k : ℝ) / (r + k))) / 2 by
    field_simp]
  apply le_exp_half_of_sq_le hR
  rw [dFac_neg_ratio_sq hq (by omega)]
  have h1 := descFactorial_div_le (m := q) (a := r) (b := r + k) hq (by omega)
  have h2 := one_sub_pow_le_exp (x := (k : ℝ) / (r + k))
    (by rw [div_le_one hrk]; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) q
  have e : (1 : ℝ) - k / (r + k) = (r : ℝ) / ((r + k : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [e] at h2
  exact h1.trans h2

/-- Negative index, lower bound: `e^{-kq/(2(r-q+1))} ≤ d_{-q}(r+k)/d_{-q}(r)` for `q ≤ r`. -/
theorem exp_le_dFac_neg_ratio {q r k : ℕ} (hq : q ≤ r) :
    Real.exp (-(k * q / (2 * ((r : ℝ) - q + 1)))) ≤
      dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r := by
  have hR : 0 ≤ dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r :=
    div_nonneg (dFac_neg_pos (by omega)).le (dFac_neg_pos hq).le
  have hq' : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hD : (0 : ℝ) < (r : ℝ) - q + 1 := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set x : ℝ := (k : ℝ) / ((r : ℝ) + k - q + 1) with hx
  have hD' : (0 : ℝ) < (r : ℝ) + k - q + 1 := by linarith
  have hx0 : 0 ≤ x := div_nonneg hk0 hD'.le
  have hx1 : x < 1 := by rw [hx, div_lt_one hD']; linarith
  have e : 1 - x = ((r : ℝ) - q + 1) / (((r + k : ℕ) : ℝ) - q + 1) := by
    rw [hx]; push_cast; field_simp; ring
  have hxx : x / (1 - x) = (k : ℝ) / ((r : ℝ) - q + 1) := by
    rw [e, hx]; push_cast
    rw [show (r : ℝ) + k - q + 1 = (r : ℝ) + k - q + 1 from rfl, div_div_div_cancel_right₀ hD'.ne']
  rw [show k * (q : ℝ) / (2 * ((r : ℝ) - q + 1)) = (q * ((k : ℝ) / ((r : ℝ) - q + 1))) / 2 by
    field_simp]
  apply exp_half_le_of_le_sq hR
  rw [dFac_neg_ratio_sq hq (by omega)]
  have h1 := le_descFactorial_div (m := q) (a := r) (b := r + k) hq (by omega)
  have h2 := exp_le_one_sub_pow hx1 q
  rw [hxx, e] at h2
  exact h2.trans h1

/-- Positive index, upper bound: `d_p(r)/d_p(r+k) ≤ e^{-kp/(2(r+k+p))}`. -/
theorem dFac_nat_ratio_le (p r k : ℕ) :
    dFac (p : ℤ) r / dFac (p : ℤ) (r + k) ≤ Real.exp (-(k * p / (2 * ((r : ℝ) + k + p)))) := by
  have hR : 0 ≤ dFac (p : ℤ) r / dFac (p : ℤ) (r + k) :=
    div_nonneg (dFac_nat_pos _ _).le (dFac_nat_pos _ _).le
  rcases Nat.eq_zero_or_pos (r + k + p) with h0 | hpos
  · have hp : p = 0 := by omega
    have hk : k = 0 := by omega
    subst hp hk
    rw [Nat.add_zero, div_self (dFac_nat_pos 0 r).ne']
    simp
  have hrkp : (0 : ℝ) < (r : ℝ) + k + p := by exact_mod_cast hpos
  rw [show k * (p : ℝ) / (2 * ((r : ℝ) + k + p)) = (p * ((k : ℝ) / (r + k + p))) / 2 by
    field_simp]
  apply le_exp_half_of_sq_le hR
  rw [dFac_nat_ratio_sq]
  have h1 := descFactorial_div_le (m := p) (a := r + p) (b := r + k + p) (by omega) (by omega)
  have h2 := one_sub_pow_le_exp (x := (k : ℝ) / (r + k + p))
    (by rw [div_le_one hrkp]; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]) p
  have e : (1 : ℝ) - k / (r + k + p) = ((r + p : ℕ) : ℝ) / ((r + k + p : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [e] at h2
  rw [show r + k + p = (r + k) + p by ring] at h1
  exact h1.trans h2

/-- Positive index, lower bound: `e^{-kp/(2(r+1))} ≤ d_p(r)/d_p(r+k)`. -/
theorem exp_le_dFac_nat_ratio (p r k : ℕ) :
    Real.exp (-(k * p / (2 * ((r : ℝ) + 1)))) ≤ dFac (p : ℤ) r / dFac (p : ℤ) (r + k) := by
  have hR : 0 ≤ dFac (p : ℤ) r / dFac (p : ℤ) (r + k) :=
    div_nonneg (dFac_nat_pos _ _).le (dFac_nat_pos _ _).le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set x : ℝ := (k : ℝ) / ((r : ℝ) + k + 1) with hx
  have hx0 : 0 ≤ x := div_nonneg hk0 (by positivity)
  have hx1 : x < 1 := by rw [hx, div_lt_one (by positivity)]; linarith
  have e : 1 - x = (((r + p : ℕ) : ℝ) - p + 1) / (((r + k + p : ℕ) : ℝ) - p + 1) := by
    rw [hx]; push_cast
    rw [show (r : ℝ) + p - p + 1 = (r : ℝ) + 1 by ring,
      show (r : ℝ) + k + p - p + 1 = (r : ℝ) + k + 1 by ring]
    field_simp; ring
  have hD : (0 : ℝ) < (r : ℝ) + k + 1 := by positivity
  have hxx : x / (1 - x) = (k : ℝ) / ((r : ℝ) + 1) := by
    rw [e, hx]; push_cast
    rw [show (r : ℝ) + p - p + 1 = (r : ℝ) + 1 by ring,
      show (r : ℝ) + k + p - p + 1 = (r : ℝ) + k + 1 by ring, div_div_div_cancel_right₀ hD.ne']
  rw [show k * (p : ℝ) / (2 * ((r : ℝ) + 1)) = (p * ((k : ℝ) / ((r : ℝ) + 1))) / 2 by
    field_simp]
  apply exp_half_le_of_le_sq hR
  rw [dFac_nat_ratio_sq]
  have h1 := le_descFactorial_div (m := p) (a := r + p) (b := r + k + p) (by omega) (by omega)
  have h2 := exp_le_one_sub_pow hx1 p
  rw [hxx, e] at h2
  rw [show r + k + p = (r + k) + p by ring] at h1
  exact h2.trans h1

/-- Positive index, polynomial decay in `p`: `(d_p(r)/d_p(r+k))² ≤ ((r+k)/(r+k+p))^k`. -/
theorem dFac_nat_ratio_sq_le_pow (p r k : ℕ) :
    (dFac (p : ℤ) r / dFac (p : ℤ) (r + k)) ^ 2 ≤ (((r : ℝ) + k) / ((r : ℝ) + k + p)) ^ k := by
  rw [dFac_nat_ratio_sq, show r + k + p = (r + k) + p by ring]
  rw [show (r + k) + p = r + k + p by ring, descFactorial_ratio_symm r k p]
  have h := descFactorial_div_le (m := k) (a := r + k) (b := r + k + p) (by omega) (by omega)
  push_cast at h
  exact h

/-! ## Sums over the Hermite modes -/

/-- `∑_{q=1}^{N} e^{-a q} ≤ 1/a` for `a > 0`. -/
lemma sum_Icc_exp_neg_mul_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ q ∈ Icc 1 N, Real.exp (-(a * q)) ≤ 1 / a := by
  set x := Real.exp (-a) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e : ∀ q : ℕ, Real.exp (-(a * q)) = x ^ q := fun q => by
    rw [hx, ← Real.exp_nat_mul]; ring_nf
  simp_rw [e]
  have hIcc : Icc 1 N = Ico 1 (N + 1) := by ext q; simp
  rw [hIcc]
  refine (geom_sum_Ico_le_of_lt_one hx0 hx1).trans ?_
  rw [pow_one, div_le_div_iff₀ (by linarith) ha, one_mul]
  have h := Real.add_one_le_exp a
  have hmul : x * Real.exp a = 1 := by rw [hx, ← Real.exp_add]; simp
  nlinarith

/-- The negative-index sum is cut off after `∼ r'/k` terms:
`∑_{q=1}^{r} d_{-q}(r')/d_{-q}(r) ≤ 2r'/k`, `r' = r + k`, `k > 0`. -/
theorem sum_dFac_neg_ratio_le (r k : ℕ) (hk : 0 < k) :
    ∑ q ∈ Icc 1 r, dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r
      ≤ 2 * ((r : ℝ) + k) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hrk : (0 : ℝ) < (r : ℝ) + k := by positivity
  calc ∑ q ∈ Icc 1 r, dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r
      ≤ ∑ q ∈ Icc 1 r, Real.exp (-(((k : ℝ) / (2 * (r + k))) * q)) := by
        apply Finset.sum_le_sum
        intro q hq
        refine (dFac_neg_ratio_le (Finset.mem_Icc.1 hq).2).trans (le_of_eq ?_)
        congr 1; ring
    _ ≤ 1 / ((k : ℝ) / (2 * (r + k))) := sum_Icc_exp_neg_mul_le (by positivity) r
    _ = 2 * ((r : ℝ) + k) / k := by field_simp

/-- Hilbert–Schmidt form of the negative-index sum:
`∑_{q=1}^{r} (d_{-q}(r')/d_{-q}(r))² ≤ r'/k`. -/
theorem sum_dFac_neg_ratio_sq_le (r k : ℕ) (hk : 0 < k) :
    ∑ q ∈ Icc 1 r, (dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r) ^ 2 ≤ ((r : ℝ) + k) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hrk : (0 : ℝ) < (r : ℝ) + k := by positivity
  calc ∑ q ∈ Icc 1 r, (dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r) ^ 2
      ≤ ∑ q ∈ Icc 1 r, Real.exp (-(((k : ℝ) / (r + k)) * q)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq' := (Finset.mem_Icc.1 hq).2
        have hR : 0 ≤ dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r :=
          div_nonneg (dFac_neg_pos (by omega)).le (dFac_neg_pos hq').le
        have h := dFac_neg_ratio_le (k := k) hq'
        calc (dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r) ^ 2
            ≤ Real.exp (-(k * q / (2 * (r + k)))) ^ 2 := pow_le_pow_left₀ hR h 2
          _ = Real.exp (-(((k : ℝ) / (r + k)) * q)) := by
              rw [← Real.exp_nat_mul]; congr 1; field_simp; ring
    _ ≤ 1 / ((k : ℝ) / (r + k)) := sum_Icc_exp_neg_mul_le (by positivity) r
    _ = ((r : ℝ) + k) / k := by field_simp

/-- Bernoulli step: `m/(y+1) ≤ (1 + 1/y)^m - 1` for `y > 0`. -/
lemma div_succ_le_one_add_inv_pow_sub_one {y : ℝ} (hy : 0 < y) (m : ℕ) :
    (m : ℝ) / (y + 1) ≤ (1 + 1 / y) ^ m - 1 := by
  have hy' : (-2 : ℝ) ≤ 1 / y := by
    have h0 : 0 < 1 / y := by positivity
    linarith
  have h := one_add_mul_le_pow hy' m
  have : (m : ℝ) / (y + 1) ≤ m * (1 / y) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hy (by linarith)
  linarith

/-- Telescoping bound `∑_{p<N} (n/(n+p))^{m+1} ≤ 1 + n/m` for `n, m ≥ 1`
(the sum is dominated by `∫_0^∞ (n/(n+x))^{m+1} dx = n/m`). -/
lemma sum_range_div_add_pow_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (N : ℕ) :
    ∑ p ∈ range N, ((n : ℝ) / (n + p)) ^ (m + 1) ≤ 1 + n / m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set t : ℕ → ℝ := fun p => (n : ℝ) / (n + p) with ht
  have ht0 : ∀ p, 0 ≤ t p := fun p => by simp only [ht]; positivity
  have ht1 : ∀ p, t p ≤ 1 := fun p => by
    simp only [ht]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  -- one telescoping step
  have step : ∀ p : ℕ, (m : ℝ) * t (p + 1) ^ (m + 1) ≤ n * (t p ^ m - t (p + 1) ^ m) := by
    intro p
    set y : ℝ := (n : ℝ) + p with hy
    have hy0 : 0 < y := by rw [hy]; positivity
    have htp : t p = (1 + 1 / y) * t (p + 1) := by
      simp only [ht, hy]; push_cast; field_simp; ring
    have htp1 : t (p + 1) = n / (y + 1) := by simp only [ht, hy]; push_cast; ring
    have hB := div_succ_le_one_add_inv_pow_sub_one hy0 m
    rw [htp, mul_pow]
    have hA : 0 ≤ t (p + 1) ^ m := pow_nonneg (ht0 _) m
    calc (m : ℝ) * t (p + 1) ^ (m + 1) = t (p + 1) ^ m * (n * ((m : ℝ) / (y + 1))) := by
          rw [pow_succ, htp1]; ring
      _ ≤ t (p + 1) ^ m * (n * ((1 + 1 / y) ^ m - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hn'.le) hA
      _ = n * ((1 + 1 / y) ^ m * t (p + 1) ^ m - t (p + 1) ^ m) := by ring
  -- partial sums
  have hpartial : ∀ M : ℕ, ∑ p ∈ range (M + 1), t p ^ (m + 1) ≤ 1 + n / m * (1 - t M ^ m) := by
    intro M
    induction M with
    | zero =>
      simp only [zero_add, Finset.sum_range_one]
      have : t 0 = 1 := by simp only [ht]; push_cast; rw [add_zero]; exact div_self hn'.ne'
      rw [this]; simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hs := step M
      have : t (M + 1) ^ (m + 1) ≤ n / m * (t M ^ m - t (M + 1) ^ m) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm']; linarith
      linarith
  calc ∑ p ∈ range N, t p ^ (m + 1) ≤ ∑ p ∈ range (N + 1), t p ^ (m + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          (fun p _ _ => pow_nonneg (ht0 p) _)
    _ ≤ 1 + n / m * (1 - t N ^ m) := hpartial N
    _ ≤ 1 + n / m := by
        have : 0 ≤ t N ^ m := pow_nonneg (ht0 N) m
        have : 0 ≤ (n : ℝ) / m := by positivity
        nlinarith

/-- Hilbert–Schmidt form of the positive-index sum:
`∑_{p<N} (d_p(r)/d_p(r'))² ≤ 1 + r'/(k-1)` for `k ≥ 2`, `r' = r + k`. -/
theorem sum_dFac_nat_ratio_sq_le (r k N : ℕ) (hk : 2 ≤ k) :
    ∑ p ∈ range N, (dFac (p : ℤ) r / dFac (p : ℤ) (r + k)) ^ 2
      ≤ 1 + ((r : ℝ) + k) / ((k : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := sum_range_div_add_pow_le (n := r + (m + 1)) (m := m) (by omega) (by omega) N
  push_cast at h ⊢
  calc ∑ p ∈ range N, (dFac (p : ℤ) r / dFac (p : ℤ) (r + (m + 1))) ^ 2
      ≤ ∑ p ∈ range N, (((r : ℝ) + (m + 1)) / ((r : ℝ) + (m + 1) + p)) ^ (m + 1) := by
        apply Finset.sum_le_sum
        intro p _
        have := dFac_nat_ratio_sq_le_pow p r (m + 1)
        push_cast at this
        exact this
    _ ≤ 1 + ((r : ℝ) + (m + 1)) / m := h
    _ = 1 + ((r : ℝ) + (m + 1)) / ((m : ℝ) + 1 - 1) := by ring_nf

/-- The positive-index sum is cut off after `∼ r'/k` terms:
`∑_{p<N} d_p(r)/d_p(r') ≤ 1 + r'/(⌊k/2⌋ - 1)` for `k ≥ 4`, `r' = r + k`. -/
theorem sum_dFac_nat_ratio_le (r k N : ℕ) (hk : 4 ≤ k) :
    ∑ p ∈ range N, dFac (p : ℤ) r / dFac (p : ℤ) (r + k)
      ≤ 1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, k / 2 = m + 1 := ⟨k / 2 - 1, by omega⟩
  have hm1 : 0 < m := by omega
  have h := sum_range_div_add_pow_le (n := r + k) (m := m) (by omega) hm1 N
  push_cast at h
  rw [hm]
  push_cast
  calc ∑ p ∈ range N, dFac (p : ℤ) r / dFac (p : ℤ) (r + k)
      ≤ ∑ p ∈ range N, (((r : ℝ) + k) / ((r : ℝ) + k + p)) ^ (m + 1) := by
        apply Finset.sum_le_sum
        intro p _
        set t : ℝ := ((r : ℝ) + k) / ((r : ℝ) + k + p) with ht
        have ht0 : 0 ≤ t := by rw [ht]; positivity
        have ht1 : t ≤ 1 := by
          rw [ht, div_le_one (by positivity)]
          linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
        have hR : 0 ≤ dFac (p : ℤ) r / dFac (p : ℤ) (r + k) :=
          div_nonneg (dFac_nat_pos _ _).le (dFac_nat_pos _ _).le
        have hsq := dFac_nat_ratio_sq_le_pow p r k
        rw [← ht] at hsq
        have hk2 : 2 * (m + 1) ≤ k := by omega
        have : t ^ k ≤ (t ^ (m + 1)) ^ 2 := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one ht0 ht1 (by omega)
        exact (pow_le_pow_iff_left₀ hR (pow_nonneg ht0 _) two_ne_zero).1 (hsq.trans this)
    _ ≤ 1 + ((r : ℝ) + k) / m := h
    _ = 1 + ((r : ℝ) + k) / ((m : ℝ) + 1 - 1) := by ring_nf

end MellinAveraging.Minors

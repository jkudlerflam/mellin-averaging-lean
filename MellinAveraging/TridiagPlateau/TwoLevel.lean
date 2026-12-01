import Mathlib
import MellinAveraging.PrimeNoise
import MellinAveraging.TridiagPlateau.Domination

/-!
# Two levels: the complex-coupling bound and the Taylor truncation fail at long times

The smallest example of what goes wrong with the truncation in the noise coupling at complex
temperature `t = s + iσ` (`notes/tridiag_plateau/PROOF.md`, §3.1). Take two degenerate levels,
`H₀ = 0`, split by the noise, `N = diag(a, -a)`. Then

    𝔷(z) = Tr e^{-t zN} Tr e^{-t̄ zN} = 2 cosh(2 s a z) + 2 cos(2 σ a z)        (`plateauZ_twoLevel`).

The second term is the cross term `e^{-iσ(E₁(z) - E₂(z))} + c.c.` of the form factor; its phase
moves at the rate `2σa` in the coupling.

* `norm_plateauZ_twoLevel_I`: at the imaginary coupling `z = iR`,
  `|𝔷(iR)| ≥ 2 cosh(2σaR) - 2`. So no bound of the form `|𝔷(z)| ≤ A` on `|z| ≤ R` can hold with
  `A < 2cosh(2σaR) - 2`: the domination bound `norm_plateauZ_le`
  (`= 4cosh²(σaR) = 2cosh(2σaR) + 2` here) is sharp, and the complex-coupling bound necessarily
  grows like `e^{2R·Im t·a}`.
* **`twoLevel_truncation_fails`**: if `|2σa| ≥ 4n`, the Taylor polynomial of degree `2n+1` at
  coupling `1` misses `𝔷(1)` by at least `(4/3) 4^n - 2 - 2cosh(2sa)`: the truncation error
  *grows* geometrically in the degree instead of decaying like `2^{-degree}`.

At the plateau scale `σ = 2^{2/3} τ u^{1/3}` and the degree available from rank averaging is
`2m ≈ 0.22 u^{1/3}`, so the hypothesis `|2σa| ≥ 4m` reads `|a| ≥ 0.14/τ`: a level splitting of
order one.
-/

open Matrix NormedSpace

noncomputable section

namespace MellinAveraging.TridiagPlateau

/-- The two-level noise `N = diag(a, -a)`. -/
def twoLevelN (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, -a]

lemma twoLevelN_isHermitian (a : ℝ) : (twoLevelN a).IsHermitian := by
  unfold twoLevelN
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)

/-- `Tr e^{-t zN} = e^{-tza} + e^{tza}`. -/
theorem traceExpC_twoLevel (a : ℝ) (t z : ℂ) :
    traceExpC 0 (twoLevelN a) t z = Complex.exp (-(t * z * a)) + Complex.exp (t * z * a) := by
  unfold traceExpC twoLevelN
  have hd : (-t) • ((0 : Matrix (Fin 2) (Fin 2) ℝ).map (fun x : ℝ => (x : ℂ)) +
      z • (Matrix.diagonal ![a, -a]).map (fun x : ℝ => (x : ℂ))) =
      Matrix.diagonal ![-(t * z * a), t * z * a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> ring
  rw [hd, Matrix.exp_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two, Pi.coe_exp, Pi.coe_exp,
    ← Complex.exp_eq_exp_ℂ]
  simp

/-- **The two-level form factor at coupling `z`**:
`𝔷(z) = e^{-2saz} + e^{2saz} + e^{-2iσaz} + e^{2iσaz} = 2cosh(2saz) + 2cos(2σaz)`,
`s = Re t`, `σ = Im t`. -/
theorem plateauZ_twoLevel (a : ℝ) (t z : ℂ) :
    plateauZ 0 (twoLevelN a) t z =
      Complex.exp (-(2 * t.re * a : ℝ) * z) + Complex.exp ((2 * t.re * a : ℝ) * z) +
        Complex.exp (-((2 * t.im * a : ℝ) * Complex.I) * z) +
        Complex.exp (((2 * t.im * a : ℝ) * Complex.I) * z) := by
  unfold plateauZ
  rw [traceExpC_twoLevel, traceExpC_twoLevel, add_mul, mul_add, mul_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have h1 : t + (starRingEnd ℂ) t = ((2 * t.re : ℝ) : ℂ) := Complex.add_conj t
  have h2 : t - (starRingEnd ℂ) t = ((2 * t.im : ℝ) : ℂ) * Complex.I := Complex.sub_conj t
  have e1 : -(t * z * a) + -((starRingEnd ℂ) t * z * a) = -((2 * t.re * a : ℝ) : ℂ) * z := by
    push_cast at h1 ⊢
    linear_combination (-(z * a)) * h1
  have e2 : -(t * z * a) + (starRingEnd ℂ) t * z * a =
      -(((2 * t.im * a : ℝ) : ℂ) * Complex.I) * z := by
    push_cast at h2 ⊢
    linear_combination (-(z * a)) * h2
  have e3 : t * z * a + -((starRingEnd ℂ) t * z * a) =
      (((2 * t.im * a : ℝ) : ℂ) * Complex.I) * z := by
    push_cast at h2 ⊢
    linear_combination (z * a) * h2
  have e4 : t * z * a + (starRingEnd ℂ) t * z * a = ((2 * t.re * a : ℝ) : ℂ) * z := by
    push_cast at h1 ⊢
    linear_combination (z * a) * h1
  rw [e1, e2, e3, e4]
  ring

/-- **The complex-coupling bound grows exponentially in `Im t`**: at `z = iR`,
`|𝔷(iR)| ≥ 2cosh(2 Im t · a R) - 2`. -/
theorem norm_plateauZ_twoLevel_I (a : ℝ) (t : ℂ) (R : ℝ) :
    2 * Real.cosh (2 * t.im * a * R) - 2 ≤ ‖plateauZ 0 (twoLevelN a) t (Complex.I * R)‖ := by
  rw [plateauZ_twoLevel]
  set α : ℝ := 2 * t.re * a with hα
  set x : ℝ := 2 * t.im * a with hx
  have e1 : -(α : ℂ) * (Complex.I * R) = ((-(α * R) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e2 : (α : ℂ) * (Complex.I * R) = ((α * R : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e3 : -((x : ℂ) * Complex.I) * (Complex.I * R) = ((x * R : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(x : ℂ) * R) * Complex.I_sq
  have e4 : ((x : ℂ) * Complex.I) * (Complex.I * R) = ((-(x * R) : ℝ) : ℂ) := by
    push_cast
    linear_combination ((x : ℂ) * R) * Complex.I_sq
  rw [e1, e2, e3, e4]
  have hre : (Complex.exp (((-(α * R) : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((α * R : ℝ) : ℂ) * Complex.I) + Complex.exp ((x * R : ℝ) : ℂ) +
      Complex.exp ((-(x * R) : ℝ) : ℂ)).re =
      2 * Real.cos (α * R) + 2 * Real.cosh (x * R) := by
    simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_re,
      Real.cos_neg, Real.cosh_eq]
    ring
  have hcos := Real.neg_one_le_cos (α * R)
  calc 2 * Real.cosh (x * R) - 2 ≤ 2 * Real.cos (α * R) + 2 * Real.cosh (x * R) := by linarith
    _ = _ := hre.symm
    _ ≤ _ := Complex.re_le_norm _

/-! ### Taylor coefficients -/

lemma iteratedDeriv_cexp_mul_zero (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => Complex.exp (c * z)) 0 = c ^ k := by
  rw [iteratedDeriv_cexp_const_mul]
  simp

lemma contDiff_cexp_mul (c : ℂ) (k : ℕ) :
    ContDiff ℂ k (fun z : ℂ => Complex.exp (c * z)) :=
  Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)

lemma taylorCoeff_four_exp (c₁ c₂ c₃ c₄ : ℂ) (k : ℕ) :
    PrimeNoise.taylorCoeff (fun z : ℂ => Complex.exp (c₁ * z) + Complex.exp (c₂ * z) +
        Complex.exp (c₃ * z) + Complex.exp (c₄ * z)) k =
      (c₁ ^ k + c₂ ^ k + c₃ ^ k + c₄ ^ k) / k.factorial := by
  unfold PrimeNoise.taylorCoeff
  have h1 := (contDiff_cexp_mul c₁ k).contDiffAt (x := (0 : ℂ))
  have h2 := (contDiff_cexp_mul c₂ k).contDiffAt (x := (0 : ℂ))
  have h3 := (contDiff_cexp_mul c₃ k).contDiffAt (x := (0 : ℂ))
  have h4 := (contDiff_cexp_mul c₄ k).contDiffAt (x := (0 : ℂ))
  have e1 : iteratedDeriv k (fun z : ℂ => Complex.exp (c₁ * z) + Complex.exp (c₂ * z)) 0 =
      c₁ ^ k + c₂ ^ k := by
    have := iteratedDeriv_add (n := k) h1 h2
    rw [iteratedDeriv_cexp_mul_zero, iteratedDeriv_cexp_mul_zero] at this
    exact this
  have e2 : iteratedDeriv k (fun z : ℂ => Complex.exp (c₁ * z) + Complex.exp (c₂ * z) +
      Complex.exp (c₃ * z)) 0 = c₁ ^ k + c₂ ^ k + c₃ ^ k := by
    have := iteratedDeriv_add (n := k) (h1.add h2) h3
    rw [iteratedDeriv_cexp_mul_zero] at this
    exact this.trans (by rw [e1])
  have e3 : iteratedDeriv k (fun z : ℂ => Complex.exp (c₁ * z) + Complex.exp (c₂ * z) +
      Complex.exp (c₃ * z) + Complex.exp (c₄ * z)) 0 = c₁ ^ k + c₂ ^ k + c₃ ^ k + c₄ ^ k := by
    have := iteratedDeriv_add (n := k) ((h1.add h2).add h3) h4
    rw [iteratedDeriv_cexp_mul_zero] at this
    exact this.trans (by rw [e2])
  rw [e3]
  field_simp

/-- The Taylor polynomial of degree `2n+1` at coupling `1` of the two-level form factor:
`2 Σ_{j≤n} α^{2j}/(2j)! + 2 Σ_{j≤n} (-1)^j x^{2j}/(2j)!`, `α = 2sa`, `x = 2σa`. -/
theorem twoLevel_taylor_sum (a : ℝ) (t : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * (n + 1)),
        PrimeNoise.taylorCoeff (plateauZ 0 (twoLevelN a) t) k =
      ((∑ j ∈ Finset.range (n + 1), (2 * (2 * t.re * a) ^ (2 * j) / (2 * j).factorial +
        2 * (-1) ^ j * (2 * t.im * a) ^ (2 * j) / (2 * j).factorial) : ℝ) : ℂ) := by
  have hf : plateauZ 0 (twoLevelN a) t = fun z : ℂ =>
      Complex.exp (-(2 * t.re * a : ℝ) * z) + Complex.exp ((2 * t.re * a : ℝ) * z) +
        Complex.exp (-((2 * t.im * a : ℝ) * Complex.I) * z) +
        Complex.exp (((2 * t.im * a : ℝ) * Complex.I) * z) := funext (plateauZ_twoLevel a t)
  rw [hf]
  simp_rw [taylorCoeff_four_exp]
  set α : ℝ := 2 * t.re * a with hα
  set x : ℝ := 2 * t.im * a with hx
  induction n with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ n ih =>
    rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n + 1)]
    have hI : Complex.I ^ (2 * (n + 1)) = (-1) ^ (n + 1) := by
      rw [pow_mul, Complex.I_sq]
    have hodd : (-(α : ℂ)) ^ (2 * (n + 1) + 1) + (α : ℂ) ^ (2 * (n + 1) + 1) +
        (-((x : ℂ) * Complex.I)) ^ (2 * (n + 1) + 1) +
        ((x : ℂ) * Complex.I) ^ (2 * (n + 1) + 1) = 0 := by
      rw [Odd.neg_pow ⟨n + 1, by ring⟩, Odd.neg_pow ⟨n + 1, by ring⟩]
      ring
    have heven : (-(α : ℂ)) ^ (2 * (n + 1)) + (α : ℂ) ^ (2 * (n + 1)) +
        (-((x : ℂ) * Complex.I)) ^ (2 * (n + 1)) + ((x : ℂ) * Complex.I) ^ (2 * (n + 1)) =
        2 * (α : ℂ) ^ (2 * (n + 1)) + 2 * (-1) ^ (n + 1) * (x : ℂ) ^ (2 * (n + 1)) := by
      rw [Even.neg_pow ⟨n + 1, by ring⟩, Even.neg_pow ⟨n + 1, by ring⟩, mul_pow, hI]
      ring
    rw [hodd, heven, zero_div, add_zero]
    push_cast
    ring

/-! ### The alternating partial sums of `cos` at large argument -/

/-- If `|x| ≥ 4n`, the terms `x^{2j}/(2j)!`, `j ≤ n`, grow at least by factors of `4`, so the
earlier ones sum to at most a third of the `n`-th. -/
lemma sum_lt_le_third {x : ℝ} {n : ℕ} (hx : 4 * (n : ℝ) ≤ |x|) :
    ∀ j ≤ n, ∑ i ∈ Finset.range j, x ^ (2 * i) / (2 * i).factorial ≤
      x ^ (2 * j) / (2 * j).factorial / 3 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    have hfac : ((2 * (j + 1)).factorial : ℝ) =
        ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) * (2 * j).factorial := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hjn : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
    have hx2 : 16 * (n : ℝ) ^ 2 ≤ x ^ 2 := by
      have h0 : (0 : ℝ) ≤ 4 * n := by positivity
      have := mul_self_le_mul_self h0 hx
      rw [← sq, ← sq, sq_abs] at this
      nlinarith
    have hc0 : 0 ≤ x ^ (2 * j) / (2 * j).factorial := by
      rw [pow_mul]; positivity
    have hstep : 4 * (x ^ (2 * j) / (2 * j).factorial) ≤
        x ^ (2 * (j + 1)) / (2 * (j + 1)).factorial := by
      rw [hfac, show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]
      have hden : (0 : ℝ) < ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) := by positivity
      have hden' : ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
        push_cast
        nlinarith
      have hf0 : (0 : ℝ) < (2 * j).factorial := by exact_mod_cast Nat.factorial_pos _
      rw [le_div_iff₀ (by positivity)]
      have hx2j : 0 ≤ x ^ (2 * j) := by rw [pow_mul]; positivity
      have key : 4 * (((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) ≤ x ^ 2 := by nlinarith
      calc 4 * (x ^ (2 * j) / (2 * j).factorial) *
            (((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) * (2 * j).factorial)
          = x ^ (2 * j) * (4 * (((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ))) := by
            field_simp
        _ ≤ x ^ (2 * j) * x ^ 2 := mul_le_mul_of_nonneg_left key hx2j
    linarith

/-- `x^{2n}/(2n)! ≥ 4^n` if `|x| ≥ 4n`. -/
lemma four_pow_le_term {x : ℝ} {n : ℕ} (hx : 4 * (n : ℝ) ≤ |x|) :
    (4 : ℝ) ^ n ≤ x ^ (2 * n) / (2 * n).factorial := by
  have hf0 : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [le_div_iff₀ hf0]
  have h1 : ((2 * n).factorial : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (2 * n) := by
    exact_mod_cast Nat.factorial_le_pow (2 * n)
  have h2 : (4 * (n : ℝ)) ^ (2 * n) ≤ x ^ (2 * n) := by
    rw [show x ^ (2 * n) = |x| ^ (2 * n) by rw [pow_mul, pow_mul, sq_abs]]
    exact pow_le_pow_left₀ (by positivity) hx _
  calc (4 : ℝ) ^ n * (2 * n).factorial ≤ (4 : ℝ) ^ n * ((2 * n : ℕ) : ℝ) ^ (2 * n) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (4 * (n : ℝ)) ^ (2 * n) := by
        push_cast
        rw [show (4 * (n : ℝ)) = 2 * (2 * n) by ring, mul_pow (2 : ℝ) (2 * (n : ℝ)) (2 * n),
          pow_mul (2 : ℝ) 2 n]
        norm_num
    _ ≤ x ^ (2 * n) := h2

/-- **The partial sums of the cosine series are large at large argument**:
`|Σ_{j≤n} (-1)^j x^{2j}/(2j)!| ≥ (2/3) 4^n` if `|x| ≥ 4n`. -/
theorem abs_cos_partial_ge {x : ℝ} {n : ℕ} (hx : 4 * (n : ℝ) ≤ |x|) :
    (2 / 3 : ℝ) * 4 ^ n ≤
      |∑ j ∈ Finset.range (n + 1), (-1) ^ j * x ^ (2 * j) / (2 * j).factorial| := by
  rw [Finset.sum_range_succ]
  have h3 := sum_lt_le_third hx n le_rfl
  have h4 := four_pow_le_term hx
  set c : ℕ → ℝ := fun j => x ^ (2 * j) / (2 * j).factorial with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    simp only [hc]; rw [pow_mul]; positivity
  have hlow : |∑ j ∈ Finset.range n, (-1) ^ j * x ^ (2 * j) / (2 * j).factorial| ≤ c n / 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) h3)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_of_nonneg (hc0 j)
  have htop : |(-1) ^ n * x ^ (2 * n) / (2 * n).factorial| = c n := by
    rw [mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_of_nonneg (hc0 n)
  have habs := abs_sub_abs_le_abs_add ((-1) ^ n * x ^ (2 * n) / (2 * n).factorial)
    (∑ j ∈ Finset.range n, (-1) ^ j * x ^ (2 * j) / (2 * j).factorial)
  rw [htop] at habs
  rw [add_comm]
  have : (4 : ℝ) ^ n ≤ c n := h4
  linarith

/-! ### The truncation fails -/

/-- **The Taylor truncation in the coupling fails for two levels at long times.** If
`|2 Im t · a| ≥ 4n`, then the Taylor polynomial of degree `2n+1` of
`𝔷(z) = Tr e^{-t zN} Tr e^{-t̄ zN}`, `N = diag(a, -a)`, at `z = 1` misses `𝔷(1)` by at least
`(4/3) 4^n - 2 - 2 cosh(2 Re t · a)`. -/
theorem twoLevel_truncation_fails (a : ℝ) (t : ℂ) {n : ℕ} (hx : 4 * (n : ℝ) ≤ |2 * t.im * a|) :
    (4 / 3 : ℝ) * 4 ^ n - 2 - 2 * Real.cosh (2 * t.re * a) ≤
      ‖plateauZ 0 (twoLevelN a) t 1 - ∑ k ∈ Finset.range (2 * (n + 1)),
        PrimeNoise.taylorCoeff (plateauZ 0 (twoLevelN a) t) k‖ := by
  rw [twoLevel_taylor_sum, plateauZ_twoLevel]
  set α : ℝ := 2 * t.re * a with hα
  set x : ℝ := 2 * t.im * a with hxdef
  have hval : Complex.exp (-(α : ℂ) * 1) + Complex.exp ((α : ℂ) * 1) +
      Complex.exp (-((x : ℂ) * Complex.I) * 1) + Complex.exp (((x : ℂ) * Complex.I) * 1) =
      ((2 * Real.cosh α + 2 * Real.cos x : ℝ) : ℂ) := by
    rw [mul_one, mul_one, mul_one, mul_one]
    push_cast
    rw [Complex.cosh, Complex.cos]
    ring_nf
  rw [hval, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Finset.sum_add_distrib]
  set A : ℝ := ∑ j ∈ Finset.range (n + 1), 2 * α ^ (2 * j) / (2 * j).factorial with hA
  set B : ℝ := ∑ j ∈ Finset.range (n + 1), 2 * (-1) ^ j * x ^ (2 * j) / (2 * j).factorial
    with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => by
    rw [pow_mul]; positivity
  have hAle : A ≤ 2 * Real.cosh α := by
    have hs := (Real.hasSum_cosh α).mul_left 2
    have := sum_le_hasSum (Finset.range (n + 1)) (fun j _ => by
      rw [pow_mul]; positivity) hs
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun j _ => by ring
  have hBabs : (4 / 3 : ℝ) * 4 ^ n ≤ |B| := by
    have h := abs_cos_partial_ge hx
    have e : B = 2 * ∑ j ∈ Finset.range (n + 1), (-1) ^ j * x ^ (2 * j) / (2 * j).factorial := by
      rw [hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcos := Real.abs_cos_le_one x
  have hcosh : 0 ≤ Real.cosh α := (Real.cosh_pos α).le
  have h1 : |B| ≤ |2 * Real.cosh α + 2 * Real.cos x - (A + B)| +
      |2 * Real.cosh α + 2 * Real.cos x - A| := by
    have e : B = (2 * Real.cosh α + 2 * Real.cos x - A) -
        (2 * Real.cosh α + 2 * Real.cos x - (A + B)) := by ring
    calc |B| = |(2 * Real.cosh α + 2 * Real.cos x - A) -
          (2 * Real.cosh α + 2 * Real.cos x - (A + B))| := by rw [← e]
      _ ≤ |2 * Real.cosh α + 2 * Real.cos x - A| +
          |2 * Real.cosh α + 2 * Real.cos x - (A + B)| := abs_sub _ _
      _ = _ := add_comm _ _
  have h2 : |2 * Real.cosh α + 2 * Real.cos x - A| ≤ 2 * Real.cosh α + 2 := by
    rw [abs_le]
    have := abs_le.mp hcos
    constructor <;> linarith
  linarith

end MellinAveraging.TridiagPlateau

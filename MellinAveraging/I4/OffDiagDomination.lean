import Mathlib
import MellinAveraging.WhiteNoiseLimit.ComplexCoupling

/-!
# Complex coupling with off-diagonal noise: domination by moduli

`WhiteNoiseLimit.norm_prod_trace_exp_coupling_le` assumes a real `H₀` with nonpositive
off-diagonal entries and a *diagonal* perturbation `zV`: then `|Tr e^{-t(H₀+zV)}| ≤
Tr e^{-t(H₀ + Re(z) V)}`. With off-diagonal noise (the Dumitriu–Edelman-type model,
`b_i = μ_i + v s_i r_i`) the off-diagonal entries become complex and that bound is no longer
available. The correct general statement replaces the off-diagonal entries by minus their
moduli and the diagonal by its real part:

* **`norm_trace_exp_le_modulus`**: for any complex matrix `C` and `t ≥ 0`,
  `|Tr e^{-tC}| ≤ Tr e^{-t C'}`, `C'_{jj} = Re C_{jj}`, `C'_{jk} = -|C_{jk}|` (`j ≠ k`).
* `norm_prod_trace_exp_le_modulus`: the same for products over temperatures.

(For the edge operator `L^{1/6}(2√L - G(v))` this gives the real tridiagonal operator with
diagonal `L^{1/6}(2√L - Re(v) g_i)` and off-diagonals `-L^{1/6}|μ_i + v s_i r_i|`.)
-/

open Matrix NormedSpace Filter Topology

namespace MellinAveraging.I4

open MellinAveraging.WhiteNoiseLimit

variable {N : ℕ}

/-- The modulus matrix: real part on the diagonal, minus the modulus off the diagonal. -/
noncomputable def modMat (C : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k => if j = k then (C j j).re else -‖C j k‖

/-- **Domination by moduli**: `|Tr e^{-tC}| ≤ Tr e^{-t C'}` for `t ≥ 0`. -/
theorem norm_trace_exp_le_modulus (C : Matrix (Fin N) (Fin N) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖trace (exp ((-(t : ℂ)) • C))‖ ≤ trace (exp ((-t) • modMat C)) := by
  set M := modMat C with hMdef
  set R := trace (exp ((-t) • M)) with hR
  have key : ∀ ε : ℝ, 0 < ε → ‖trace (exp ((-(t : ℂ)) • C))‖ ≤ Real.exp (t * ε) * R := by
    intro ε hε
    set c' : ℝ := ∑ j, |(C j j).re| + ∑ j, (C j j).im ^ 2 / (2 * ε) + 1 with hc'
    have hc1 : ∀ j, (C j j).im ^ 2 / (2 * ε) + 1 ≤ c' - (C j j).re := by
      intro j
      have h1 : |(C j j).re| ≤ ∑ j, |(C j j).re| :=
        Finset.single_le_sum (f := fun j => |(C j j).re|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      have h2 : (C j j).im ^ 2 / (2 * ε) ≤ ∑ j, (C j j).im ^ 2 / (2 * ε) :=
        Finset.single_le_sum (f := fun j => (C j j).im ^ 2 / (2 * ε)) (fun _ _ => by positivity)
          (Finset.mem_univ j)
      have h3 := le_abs_self (C j j).re
      linarith
    set A : Matrix (Fin N) (Fin N) ℂ := (t : ℂ) • ((c' : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - C)
      with hA
    set A' : Matrix (Fin N) (Fin N) ℝ := t • ((c' + ε) • (1 : Matrix (Fin N) (Fin N) ℝ) - M)
      with hA'
    have hdom : ∀ j k, ‖A j k‖ ≤ A' j k := by
      intro j k
      by_cases hjk : j = k
      · subst hjk
        simp only [hA, hA', hMdef, modMat, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, ite_true]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
        apply mul_le_mul_of_nonneg_left _ ht
        set z : ℂ := (c' : ℂ) - C j j with hz
        have hz2 : ‖z‖ ^ 2 = (c' - (C j j).re) ^ 2 + (C j j).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [hz]
          ring
        have hsq : (c' - (C j j).re) ^ 2 + (C j j).im ^ 2 ≤ (c' + ε - (C j j).re) ^ 2 := by
          have h4 := hc1 j
          have h5 : (C j j).im ^ 2 ≤ 2 * ε * (c' - (C j j).re) := by
            have : (C j j).im ^ 2 / (2 * ε) ≤ c' - (C j j).re := by linarith
            rwa [div_le_iff₀ (by positivity), mul_comm] at this
          nlinarith
        have hpos : 0 ≤ c' + ε - (C j j).re := by
          linarith [hc1 j, (by positivity : (0 : ℝ) ≤ (C j j).im ^ 2 / (2 * ε))]
        by_contra hcon
        have hlt := lt_of_not_ge hcon
        nlinarith [norm_nonneg z]
      · simp only [hA, hA', hMdef, modMat, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.one_apply_ne hjk, smul_zero, zero_sub, smul_eq_mul, mul_zero, if_neg hjk]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, norm_neg, neg_neg]
    have hC : exp ((-(t : ℂ)) • C) = Complex.exp (-((t : ℂ) * c')) • exp A := by
      rw [← exp_smul_one_add_complex]
      congr 1
      ext i j
      simp only [hA, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    have hR' : exp A' = Real.exp (t * (c' + ε)) • exp ((-t) • M) := by
      rw [← exp_smul_one_add_real]
      congr 1
      ext i j
      simp only [hA', Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    calc ‖trace (exp ((-(t : ℂ)) • C))‖
        = Real.exp (-(t * c')) * ‖trace (exp A)‖ := by
          rw [hC, Matrix.trace_smul, norm_smul, Complex.norm_exp]
          congr 2
          simp
      _ ≤ Real.exp (-(t * c')) * ∑ j, exp A' j j := by
          gcongr
          rw [Matrix.trace]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact norm_exp_apply_le A A' hdom j j
      _ = Real.exp (-(t * c')) * (Real.exp (t * (c' + ε)) * R) := by
          have htr : ∑ j, exp A' j j = Real.exp (t * (c' + ε)) * R := by
            change trace (exp A') = _
            rw [hR', Matrix.trace_smul, smul_eq_mul]
          rw [htr]
      _ = Real.exp (t * ε) * R := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hlim : Tendsto (fun ε : ℝ => Real.exp (t * ε) * R) (𝓝[>] 0) (𝓝 R) := by
    have hc : Continuous fun ε : ℝ => Real.exp (t * ε) * R := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- Products over temperatures `t_a ≥ 0`. -/
theorem norm_prod_trace_exp_le_modulus {n : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) :
    ‖∏ a, trace (exp ((-(t a : ℂ)) • C))‖ ≤ ∏ a, trace (exp ((-(t a)) • modMat C)) := by
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun a _ => norm_nonneg _)
    fun a _ => norm_trace_exp_le_modulus C (ht a)

end MellinAveraging.I4

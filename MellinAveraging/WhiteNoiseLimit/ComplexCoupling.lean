import Mathlib
import MellinAveraging.PrimeNoise

/-!
# Complex coupling: Feynman–Kac domination for matrices (input I1)

For the thermal product `𝔷(z) = Π_a Tr e^{-t_a (H₀ + z V)}` the Cauchy truncation needs
`|𝔷(z)| ≤ A` for complex `|z| ≤ 2`, while the energy bound only controls real couplings. For a
real matrix `H₀` with nonpositive off-diagonal entries (the edge operator
`L^{1/6}(2√L - G_L)` has off-diagonals `-L^{1/6}√i ≤ 0`) and a real diagonal potential `V`, the
imaginary part of the coupling only produces phases (Feynman–Kac), so
`|Tr e^{-t(H₀ + zV)}| ≤ Tr e^{-t(H₀ + (Re z) V)}`.

The proof is finite-dimensional and uses no Trotter formula: after the shift
`e^{-tM} = e^{-tc} e^{t(c - M)}` the matrix `c - M` has nonnegative entries, the imaginary
diagonal is absorbed by `|c - m_j - i d_j| ≤ c - m_j + ε` for `c` large, entrywise domination of
the exponential series gives the bound with an extra factor `e^{tε}`, and `ε → 0`.

* `norm_pow_apply_le`, `norm_exp_apply_le`: entrywise domination `|A_{jk}| ≤ A'_{jk}` passes to
  powers and to the matrix exponential.
* `exp_smul_one_add_complex`, `exp_smul_one_add_real`: `e^{s + B} = e^s e^B`.
* **`norm_trace_exp_le`**: `|Tr e^{-t(M + i diag(d))}| ≤ Tr e^{-tM}` for `M` with nonpositive
  off-diagonals and `t ≥ 0`.
* **`norm_trace_exp_coupling_le`**: `|Tr e^{-t(H₀ + zV)}| ≤ Tr e^{-t(H₀ + (Re z)V)}`.
* **`norm_prod_trace_exp_coupling_le`**: the same for products of traces at temperatures `t_a`.
* `thermalZ`, `differentiable_thermalZ`: `𝔷(z) = Π_a Tr e^{-t_a(H₀ + zV)}` is entire.
* **`cauchy_truncation_of_real_bound`**: input I1 reduced to real couplings — if
  `Π_a Tr e^{-t_a(H₀ + vV)} ≤ A` for all real `v ∈ [-2,2]`, then the entire function `𝔷(z)`
  satisfies `|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ A 2^{-m}`.
* `quadForm_le_schur`: the Schur test for the variance `xᵀCx` of `Σ_i a_i x_i` (input I4).
-/

open Matrix NormedSpace Filter Topology

namespace MellinAveraging.WhiteNoiseLimit

section Domination

open scoped Matrix.Norms.Operator

variable {N : ℕ}

/-- Entrywise domination passes to powers. -/
lemma norm_pow_apply_le (A : Matrix (Fin N) (Fin N) ℂ) (A' : Matrix (Fin N) (Fin N) ℝ)
    (h : ∀ j k, ‖A j k‖ ≤ A' j k) : ∀ (n : ℕ) (j k : Fin N), ‖(A ^ n) j k‖ ≤ (A' ^ n) j k
  | 0, j, k => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | n + 1, j, k => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul]
    have h1 := norm_pow_apply_le A A' h n j l
    exact mul_le_mul h1 (h l k) (norm_nonneg _) (le_trans (norm_nonneg _) h1)

lemma hasSum_exp_apply_complex (A : Matrix (Fin N) (Fin N) ℂ) (j k : Fin N) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ * (A ^ n) j k) (exp A j k) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  exact Pi.hasSum.mp (Pi.hasSum.mp h j) k

lemma hasSum_exp_apply_real (A : Matrix (Fin N) (Fin N) ℝ) (j k : Fin N) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (A ^ n) j k) (exp A j k) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  exact Pi.hasSum.mp (Pi.hasSum.mp h j) k

/-- **Entrywise domination of the matrix exponential.** -/
theorem norm_exp_apply_le (A : Matrix (Fin N) (Fin N) ℂ) (A' : Matrix (Fin N) (Fin N) ℝ)
    (h : ∀ j k, ‖A j k‖ ≤ A' j k) (j k : Fin N) : ‖exp A j k‖ ≤ exp A' j k :=
  (hasSum_exp_apply_complex A j k).norm_le_of_bounded (hasSum_exp_apply_real A' j k) fun n => by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_pow_apply_le A A' h n j k) (by positivity)

end Domination

variable {N : ℕ}

lemma exp_smul_one_add_complex (s : ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    exp (s • (1 : Matrix (Fin N) (Fin N) ℂ) + B) = Complex.exp s • exp B := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left B).smul_left s)]
  have hd : s • (1 : Matrix (Fin N) (Fin N) ℂ) = diagonal (fun _ => s) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hd, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  ext i j
  simp [Matrix.diagonal_mul]

lemma exp_smul_one_add_real (s : ℝ) (B : Matrix (Fin N) (Fin N) ℝ) :
    exp (s • (1 : Matrix (Fin N) (Fin N) ℝ) + B) = Real.exp s • exp B := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left B).smul_left s)]
  have hd : s • (1 : Matrix (Fin N) (Fin N) ℝ) = diagonal (fun _ => s) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hd, Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  ext i j
  simp [Matrix.diagonal_mul]

/-- **Feynman–Kac domination for matrices**: for a real matrix `M` with nonpositive off-diagonal
entries, a real `d` and `t ≥ 0`, `|Tr e^{-t(M + i diag d)}| ≤ Tr e^{-tM}`. -/
theorem norm_trace_exp_le (M : Matrix (Fin N) (Fin N) ℝ) (hM : ∀ j k, j ≠ k → M j k ≤ 0)
    (d : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖trace (exp ((-(t : ℂ)) • (M.map (fun x : ℝ => (x : ℂ)) +
        diagonal fun j => Complex.I * d j)))‖ ≤ trace (exp ((-t) • M)) := by
  set R := trace (exp ((-t) • M)) with hR
  have key : ∀ ε : ℝ, 0 < ε → ‖trace (exp ((-(t : ℂ)) • (M.map (fun x : ℝ => (x : ℂ)) +
        diagonal fun j => Complex.I * d j)))‖ ≤ Real.exp (t * ε) * R := by
    intro ε hε
    set c' : ℝ := ∑ j, |M j j| + ∑ j, d j ^ 2 / (2 * ε) + 1 with hc'
    have hc1 : ∀ j, d j ^ 2 / (2 * ε) + 1 ≤ c' - M j j := by
      intro j
      have h1 : |M j j| ≤ ∑ j, |M j j| :=
        Finset.single_le_sum (f := fun j => |M j j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : d j ^ 2 / (2 * ε) ≤ ∑ j, d j ^ 2 / (2 * ε) :=
        Finset.single_le_sum (f := fun j => d j ^ 2 / (2 * ε)) (fun _ _ => by positivity)
          (Finset.mem_univ j)
      have h3 := le_abs_self (M j j)
      linarith
    set A : Matrix (Fin N) (Fin N) ℂ := (t : ℂ) • ((c' : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      M.map (fun x : ℝ => (x : ℂ)) - diagonal fun j => Complex.I * d j) with hA
    set A' : Matrix (Fin N) (Fin N) ℝ := t • ((c' + ε) • (1 : Matrix (Fin N) (Fin N) ℝ) - M)
      with hA'
    have hdom : ∀ j k, ‖A j k‖ ≤ A' j k := by
      intro j k
      by_cases hjk : j = k
      · subst hjk
        simp only [hA, hA', Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.map_apply, Matrix.diagonal_apply_eq, smul_eq_mul, mul_one]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
        apply mul_le_mul_of_nonneg_left _ ht
        set z : ℂ := (c' : ℂ) - (M j j : ℂ) - Complex.I * (d j : ℂ) with hz
        have hz2 : ‖z‖ ^ 2 = (c' - M j j) ^ 2 + d j ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [hz]
          ring
        have hpos : 0 ≤ c' + ε - M j j := by linarith [hc1 j, sq_nonneg (d j),
          (by positivity : (0 : ℝ) ≤ d j ^ 2 / (2 * ε))]
        have hsq : (c' - M j j) ^ 2 + d j ^ 2 ≤ (c' + ε - M j j) ^ 2 := by
          have h4 := hc1 j
          have h5 : d j ^ 2 ≤ 2 * ε * (c' - M j j) := by
            have : d j ^ 2 / (2 * ε) ≤ c' - M j j := by linarith
            rwa [div_le_iff₀ (by positivity), mul_comm] at this
          nlinarith
        by_contra hcon
        have hlt := lt_of_not_ge hcon
        nlinarith [norm_nonneg z]
      · simp only [hA, hA', Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hjk,
          Matrix.map_apply, Matrix.diagonal_apply_ne _ hjk, smul_eq_mul, mul_zero, zero_sub,
          sub_zero]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonpos (hM j k hjk)]
    have hC : exp ((-(t : ℂ)) • (M.map (fun x : ℝ => (x : ℂ)) +
        diagonal fun j => Complex.I * d j)) =
        Complex.exp (-((t : ℂ) * c')) • exp A := by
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
    calc ‖trace (exp ((-(t : ℂ)) • (M.map (fun x : ℝ => (x : ℂ)) +
          diagonal fun j => Complex.I * d j)))‖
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

/-- **Complex coupling**: `|Tr e^{-t(H₀ + zV)}| ≤ Tr e^{-t(H₀ + (Re z)V)}` for a real matrix `H₀`
with nonpositive off-diagonals, a real potential `V` and `t ≥ 0`. -/
theorem norm_trace_exp_coupling_le (H₀ : Matrix (Fin N) (Fin N) ℝ)
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (V : Fin N → ℝ) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖trace (exp ((-(t : ℂ)) • (H₀.map (fun x : ℝ => (x : ℂ)) +
        z • diagonal fun j => (V j : ℂ))))‖ ≤
      trace (exp ((-t) • (H₀ + z.re • diagonal V))) := by
  have hM : ∀ j k, j ≠ k → (H₀ + z.re • diagonal V) j k ≤ 0 := by
    intro j k hjk
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hjk, smul_zero,
      add_zero]
    exact hH j k hjk
  have h := norm_trace_exp_le (H₀ + z.re • diagonal V) hM (fun j => z.im * V j) ht
  convert h using 5
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  split_ifs with hij
  · push_cast
    conv_lhs => rw [← Complex.re_add_im z]
    ring
  · simp

/-- Products of traces at temperatures `t_a ≥ 0`. -/
theorem norm_prod_trace_exp_coupling_le {n : ℕ} (H₀ : Matrix (Fin N) (Fin N) ℝ)
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (V : Fin N → ℝ) (z : ℂ) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) :
    ‖∏ a, trace (exp ((-(t a : ℂ)) • (H₀.map (fun x : ℝ => (x : ℂ)) +
        z • diagonal fun j => (V j : ℂ))))‖ ≤
      ∏ a, trace (exp ((-(t a)) • (H₀ + z.re • diagonal V))) := by
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun a _ => norm_nonneg _)
    fun a _ => norm_trace_exp_coupling_le H₀ hH V z (ht a)

section Analytic

open scoped Matrix.Norms.Operator

/-- The thermal product with complex coupling, `𝔷(z) = Π_a Tr e^{-t_a(H₀ + zV)}`. -/
noncomputable def thermalZ {n : ℕ} (H₀ : Matrix (Fin N) (Fin N) ℝ) (V : Fin N → ℝ)
    (t : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∏ a, trace (exp ((-(t a : ℂ)) • (H₀.map (fun x : ℝ => (x : ℂ)) +
    z • diagonal fun j => (V j : ℂ))))

/-- `𝔷` is entire. -/
theorem differentiable_thermalZ {n : ℕ} (H₀ : Matrix (Fin N) (Fin N) ℝ) (V : Fin N → ℝ)
    (t : Fin n → ℝ) : Differentiable ℂ (thermalZ H₀ V t) := by
  have hexp : ∀ X : Matrix (Fin N) (Fin N) ℂ, DifferentiableAt ℂ exp X := fun X =>
    ((exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := Matrix (Fin N) (Fin N) ℂ)).analyticAt_of_mem
      (by simp)).differentiableAt
  have htr : Differentiable ℂ (fun X : Matrix (Fin N) (Fin N) ℂ => trace X) := by
    have := (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin N) ℂ ℂ)).differentiable
    exact this
  intro z
  unfold thermalZ
  refine DifferentiableAt.fun_finsetProd fun a _ => ?_
  have haff : DifferentiableAt ℂ (fun z : ℂ => (-(t a : ℂ)) • (H₀.map (fun x : ℝ => (x : ℂ)) +
      z • diagonal fun j => (V j : ℂ))) z := by fun_prop
  exact (htr _).comp z ((hexp _).comp z haff)

end Analytic

/-- **Input I1 reduced to real couplings.** If the thermal products at real couplings
`v ∈ [-2, 2]` are at most `A` (the energy bound), then the entire function
`𝔷(z) = Π_a Tr e^{-t_a(H₀ + zV)}` satisfies `|𝔷(z)| ≤ A` on `|z| ≤ 2`, hence the Cauchy
truncation `|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ A 2^{-m}`. -/
theorem cauchy_truncation_of_real_bound {n : ℕ} (H₀ : Matrix (Fin N) (Fin N) ℝ)
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (V : Fin N → ℝ) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a)
    {A : ℝ} (hA : ∀ v : ℝ, |v| ≤ 2 → ∏ a, trace (exp ((-(t a)) • (H₀ + v • diagonal V))) ≤ A)
    (m : ℕ) :
    ‖thermalZ H₀ V t 1 - ∑ k ∈ Finset.range (m + 1),
        PrimeNoise.taylorCoeff (thermalZ H₀ V t) k‖ ≤ A / 2 ^ m := by
  refine PrimeNoise.cauchy_truncation (R := 3) (by norm_num)
    (differentiable_thermalZ H₀ V t).differentiableOn (fun v hv => ?_) m
  refine (norm_prod_trace_exp_coupling_le H₀ hH V v t ht).trans (hA v.re ?_)
  exact (Complex.abs_re_le_norm v).trans hv

/-! ### Input I4: what the Gaussian growth bound needs -/

/-- **Schur test**: `Σ_{ij} C_{ij} x_i x_j ≤ R Σ_i x_i²` if all row and column sums of `|C|` are
at most `R`. (For the prime kernel the row sums of `|C|` grow like `log Ω`, because
`|sin(Ωz)/(πz)|` is not integrable uniformly in `Ω`; an `Ω`-uniform bound on the quadratic form
must use the spectral side, `‖C‖_op ≲ sup of the spectral density`.) -/
theorem quadForm_le_schur {ι : Type*} [Fintype ι] (C : ι → ι → ℝ) (x : ι → ℝ) {R : ℝ}
    (hrow : ∀ i, ∑ j, |C i j| ≤ R) (hcol : ∀ j, ∑ i, |C i j| ≤ R) :
    ∑ i, ∑ j, C i j * x i * x j ≤ R * ∑ i, x i ^ 2 := by
  have hpt : ∀ i j, C i j * x i * x j ≤ |C i j| * (x i ^ 2 + x j ^ 2) / 2 := by
    intro i j
    have h1 : C i j * x i * x j ≤ |C i j| * |x i * x j| := by
      calc C i j * x i * x j ≤ |C i j * x i * x j| := le_abs_self _
        _ = |C i j| * |x i * x j| := by rw [mul_assoc, abs_mul]
    have h2 : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    calc C i j * x i * x j ≤ |C i j| * |x i * x j| := h1
      _ ≤ |C i j| * ((x i ^ 2 + x j ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |C i j| * (x i ^ 2 + x j ^ 2) / 2 := by ring
  have h0 : ∑ i, ∑ j, C i j * x i * x j ≤ ∑ i, ∑ j, |C i j| * (x i ^ 2 + x j ^ 2) / 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  have e1 : ∑ i, ∑ j, |C i j| * (x i ^ 2 + x j ^ 2) / 2 =
      ((∑ i, ∑ j, |C i j| * x i ^ 2) + ∑ i, ∑ j, |C i j| * x j ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have b1 : ∑ i, ∑ j, |C i j| * x i ^ 2 ≤ R * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have b2 : ∑ i, ∑ j, |C i j| * x j ^ 2 ≤ R * ∑ i, x i ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
  linarith

end MellinAveraging.WhiteNoiseLimit

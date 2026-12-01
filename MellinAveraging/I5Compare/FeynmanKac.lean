import Mathlib
import MellinAveraging.I5Compare.Trotter
import MellinAveraging.WhiteNoiseLimit.GaussianTail
import MellinAveraging.WhiteNoiseLimit.ComplexCoupling

/-!
# Feynman–Kac covariance comparison for Gaussian site potentials (Theorem A of PROOF.md)

For a real symmetric `H₀` with nonpositive off-diagonal entries (the paper's free edge operator
`WhiteNoiseLimit.paperEdgeOp L`), temperatures `t_a ≥ 0` and a site potential `x`, let
`thermalR H₀ t x = Π_a Tr e^{-t_a(H₀ + diag x)}`. For a Gaussian site potential `x = M g`
(`g` standard Gaussian, covariance `C = cov M`) let `gaussThermal H₀ t M = E thermalR H₀ t (M g)`.

By the Lie product formula (`Trotter.lean`) `thermalR` is the pointwise limit of the Trotter
products `trotterF`, which are finite **nonnegative** combinations of exponentials of linear
forms in `x` (`IsPosExp`): this is the matrix Feynman–Kac formula, with the linear forms the
(negative) occupation times of the lattice paths. For such a combination
`f(x) = Σ_k w_k e^{⟨ℓ_k, x⟩}` the Gaussian average is `Σ_k w_k e^{ℓ_kᵀ C ℓ_k / 2}`, so the
dependence on the covariance is explicit and monotone. Passing to the limit:

* `gaussThermal_eq_of_cov_eq`: `gaussThermal` depends only on `cov M`;
* **`fk_compare`**: if `cov M_W = cov M_P + cov M_Z` then
  (i) `E_P ≤ E_W`;
  (ii) `E_W - E_P ≥ E_Z - 𝔷₀` (adding noise on top of `M_P` costs at least its effect on the
       free operator, `𝔷₀ = thermalR H₀ t 0`);
  (iii) `E_W - E_P ≤ √(E_{√2 M_W}) · √((2/λ²)(E_{√λ M_Z} - 𝔷₀))` for every `λ > 0`.
-/

open Matrix NormedSpace Filter Topology MeasureTheory ProbabilityTheory

namespace MellinAveraging.I5Compare

open scoped Matrix.Norms.Operator

/-! ### Nonnegative exponential sums -/

section PosExp

variable {ι : Type*} [Fintype ι]

/-- `f` is a finite nonnegative combination of exponentials of linear forms. -/
def IsPosExp (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (ℓ : κ → ι → ℝ), (∀ k, 0 ≤ w k) ∧
    ∀ x, f x = ∑ k, w k * Real.exp (∑ i, ℓ k i * x i)

lemma IsPosExp.const {c : ℝ} (hc : 0 ≤ c) : IsPosExp (fun _ : ι → ℝ => c) :=
  ⟨Unit, inferInstance, fun _ => c, fun _ _ => 0, fun _ => hc, fun x => by simp⟩

lemma IsPosExp.expLin (c : ℝ) (ℓ : ι → ℝ) :
    IsPosExp (fun x : ι → ℝ => c * 0 + Real.exp (∑ i, ℓ i * x i)) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => ℓ, fun _ => zero_le_one, fun x => by simp⟩

lemma IsPosExp.add {f g : (ι → ℝ) → ℝ} (hf : IsPosExp f) (hg : IsPosExp g) :
    IsPosExp (fun x => f x + g x) := by
  obtain ⟨κ₁, _, w₁, ℓ₁, hw₁, hf⟩ := hf
  obtain ⟨κ₂, _, w₂, ℓ₂, hw₂, hg⟩ := hg
  refine ⟨κ₁ ⊕ κ₂, inferInstance, Sum.elim w₁ w₂, Sum.elim ℓ₁ ℓ₂, ?_, fun x => ?_⟩
  · rintro (k | k)
    · exact hw₁ k
    · exact hw₂ k
  · show f x + g x = _
    rw [hf, hg, Fintype.sum_sum_type]
    rfl

lemma IsPosExp.mul {f g : (ι → ℝ) → ℝ} (hf : IsPosExp f) (hg : IsPosExp g) :
    IsPosExp (fun x => f x * g x) := by
  obtain ⟨κ₁, _, w₁, ℓ₁, hw₁, hf⟩ := hf
  obtain ⟨κ₂, _, w₂, ℓ₂, hw₂, hg⟩ := hg
  refine ⟨κ₁ × κ₂, inferInstance, fun k => w₁ k.1 * w₂ k.2, fun k i => ℓ₁ k.1 i + ℓ₂ k.2 i,
    fun k => mul_nonneg (hw₁ _) (hw₂ _), fun x => ?_⟩
  show f x * g x = _
  rw [hf, hg, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  have : ∑ i, (ℓ₁ k₁ i + ℓ₂ k₂ i) * x i = ∑ i, ℓ₁ k₁ i * x i + ∑ i, ℓ₂ k₂ i * x i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, Real.exp_add]
  ring

lemma IsPosExp.zero : IsPosExp (fun _ : ι → ℝ => (0 : ℝ)) := IsPosExp.const le_rfl

lemma IsPosExp.sum {σ : Type*} (s : Finset σ) {f : σ → (ι → ℝ) → ℝ}
    (hf : ∀ j ∈ s, IsPosExp (f j)) : IsPosExp (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsPosExp.zero (ι := ι))
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma IsPosExp.prod {σ : Type*} (s : Finset σ) {f : σ → (ι → ℝ) → ℝ}
    (hf : ∀ j ∈ s, IsPosExp (f j)) : IsPosExp (fun x => ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsPosExp.const (ι := ι) zero_le_one)
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma IsPosExp.single_mul_exp {c : ℝ} (hc : 0 ≤ c) (ℓ : ι → ℝ) :
    IsPosExp (fun x : ι → ℝ => c * Real.exp (∑ i, ℓ i * x i)) :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => ℓ, fun _ => hc, fun x => by simp⟩

lemma IsPosExp.continuous {f : (ι → ℝ) → ℝ} (hf : IsPosExp f) : Continuous f := by
  obtain ⟨κ, _, w, ℓ, -, hf⟩ := hf
  rw [show f = fun x => ∑ k, w k * Real.exp (∑ i, ℓ k i * x i) from funext hf]
  fun_prop

end PosExp

/-! ### Entrywise nonnegativity of `e^B` for `B` with nonnegative off-diagonal entries -/

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

lemma exp_nonneg_of_offdiag_nonneg (B : Mat) (hB : ∀ i j, i ≠ j → 0 ≤ B i j) (i j : Fin n) :
    0 ≤ exp B i j := by
  set c : ℝ := ∑ k, |B k k| with hc
  have hB' : ∀ i j, 0 ≤ (c • (1 : Mat) + B) i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have h1 : |B i i| ≤ c :=
        Finset.single_le_sum (f := fun k => |B k k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 := neg_abs_le (B i i)
      linarith
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, zero_add]
      exact hB i j h
  have hpow : ∀ (k : ℕ) (i j : Fin n), 0 ≤ ((c • (1 : Mat) + B) ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hB' l j)
  have hexp : 0 ≤ exp (c • (1 : Mat) + B) i j :=
    (WhiteNoiseLimit.hasSum_exp_apply_real _ i j).nonneg fun k =>
      mul_nonneg (by positivity) (hpow k i j)
  have e : B = (-c) • (1 : Mat) + (c • (1 : Mat) + B) := by
    rw [← add_assoc, ← add_smul, neg_add_cancel, zero_smul, zero_add]
  rw [e, WhiteNoiseLimit.exp_smul_one_add_real, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le hexp

/-! ### The thermal product and its Trotter approximants -/

/-- The real thermal product `Π_a Tr e^{-t_a(H₀ + diag x)}`. -/
noncomputable def thermalR {k : ℕ} (H₀ : Mat) (t : Fin k → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ a, trace (exp ((-(t a)) • (H₀ + diagonal x)))

/-- The Trotter approximants `Π_a Tr (e^{-t_a H₀/N} e^{-t_a diag(x)/N})^N`. -/
noncomputable def trotterF {k : ℕ} (H₀ : Mat) (t : Fin k → ℝ) (N : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ a, trace ((exp ((N : ℝ)⁻¹ • ((-(t a)) • H₀)) *
    exp ((N : ℝ)⁻¹ • ((-(t a)) • diagonal x))) ^ N)

lemma exp_smul_diagonal (s : ℝ) (x : Fin n → ℝ) :
    exp (s • diagonal x) = diagonal (fun j => Real.exp (s * x j)) := by
  rw [← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext j
  simp only [Pi.exp_def, Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ]

/-- **Matrix Feynman–Kac**: the Trotter approximants are nonnegative exponential sums. -/
lemma isPosExp_trotterF {k : ℕ} (H₀ : Mat) (hH : ∀ i j, i ≠ j → H₀ i j ≤ 0)
    (t : Fin k → ℝ) (ht : ∀ a, 0 ≤ t a) (N : ℕ) : IsPosExp (trotterF H₀ t N) := by
  unfold trotterF
  refine IsPosExp.prod _ fun a _ => ?_
  set P : Mat := exp ((N : ℝ)⁻¹ • ((-(t a)) • H₀)) with hPdef
  have hP : ∀ i j, 0 ≤ P i j := by
    refine exp_nonneg_of_offdiag_nonneg _ fun i j hij => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    have := hH i j hij
    have := ht a
    have : 0 ≤ (N : ℝ)⁻¹ := by positivity
    nlinarith [mul_nonneg this (mul_nonneg (ht a) (neg_nonneg.mpr (hH i j hij)))]
  set s : ℝ := (N : ℝ)⁻¹ * (-(t a))
  have hD : ∀ x : Fin n → ℝ, exp ((N : ℝ)⁻¹ • ((-(t a)) • diagonal x)) =
      diagonal (fun j => Real.exp (s * x j)) := by
    intro x
    rw [smul_smul, exp_smul_diagonal]
  simp_rw [hD]
  -- entries of `P * diag(e^{s x})` are positive exponential sums
  have hent : ∀ i j, IsPosExp (fun x : Fin n → ℝ => (P * diagonal fun j => Real.exp (s * x j)) i j) := by
    intro i j
    have := IsPosExp.single_mul_exp (ι := Fin n) (hP i j) (fun l => if l = j then s else 0)
    refine (show (fun x : Fin n → ℝ => (P * diagonal fun j => Real.exp (s * x j)) i j) =
      (fun x => P i j * Real.exp (∑ l, (if l = j then s else 0) * x l)) from ?_) ▸ this
    funext x
    rw [Matrix.mul_diagonal]
    congr 2
    simp
  have hpow : ∀ (m : ℕ) (i j : Fin n),
      IsPosExp (fun x : Fin n → ℝ => ((P * diagonal fun j => Real.exp (s * x j)) ^ m) i j) := by
    intro m
    induction m with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split_ifs
      · exact IsPosExp.const zero_le_one
      · exact IsPosExp.zero
    | succ m ih =>
      intro i j
      simp only [pow_succ, Matrix.mul_apply]
      exact IsPosExp.sum _ fun l _ => (ih i l).mul (hent l j)
  simp only [Matrix.trace]
  exact IsPosExp.sum _ fun i _ => hpow N i i

/-! ### Convergence and domination -/

lemma abs_apply_le_norm (A : Mat) (i j : Fin n) : |A i j| ≤ ‖A‖ := by
  have h := linfty_opNorm_mulVec A (Pi.single j 1)
  have h1 : ‖(Pi.single j 1 : Fin n → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl]
  have h2 : |A i j| ≤ ‖A *ᵥ Pi.single j 1‖ := by
    have := norm_le_pi_norm (A *ᵥ Pi.single j 1) i
    rw [Matrix.mulVec_single_one] at this ⊢
    simpa [Real.norm_eq_abs] using this
  calc |A i j| ≤ ‖A *ᵥ Pi.single j 1‖ := h2
    _ ≤ ‖A‖ * ‖(Pi.single j 1 : Fin n → ℝ)‖ := h
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖A‖ := mul_one _

lemma abs_trace_sub_le (A B : Mat) : |trace A - trace B| ≤ n * ‖A - B‖ := by
  rw [← Matrix.trace_sub, Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(A - B).diag i| ≤ ∑ _i : Fin n, ‖A - B‖ :=
        Finset.sum_le_sum fun i _ => abs_apply_le_norm (A - B) i i
    _ = n * ‖A - B‖ := by simp

lemma abs_trace_le (A : Mat) : |trace A| ≤ n * ‖A‖ := by
  simpa using abs_trace_sub_le A 0

/-- The Trotter approximants converge to the thermal product. -/
lemma tendsto_trotterF {k : ℕ} (H₀ : Mat) (t : Fin k → ℝ) (x : Fin n → ℝ) :
    Tendsto (fun N => trotterF H₀ t N x) atTop (𝓝 (thermalR H₀ t x)) := by
  unfold trotterF thermalR
  refine tendsto_finsetProd _ fun a _ => ?_
  have hlie := tendsto_lie_product ((-(t a)) • H₀) ((-(t a)) • diagonal x)
  rw [← smul_add] at hlie
  have h2 := hlie.const_mul (n : ℝ)
  rw [mul_zero] at h2
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) h2
  rw [Real.dist_eq]
  exact abs_trace_sub_le _ _

/-- Domination of the Trotter approximants: `|trotterF| ≤ Π_a n e^{t_a(‖H₀‖ + ‖x‖)}`. -/
lemma abs_trotterF_le {k : ℕ} (H₀ : Mat) (t : Fin k → ℝ) (ht : ∀ a, 0 ≤ t a) (N : ℕ)
    (x : Fin n → ℝ) :
    |trotterF H₀ t N x| ≤ ∏ a, (n * Real.exp (t a * (‖H₀‖ + ‖x‖))) := by
  unfold trotterF
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => ?_
  refine (abs_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set c : ℝ := (N : ℝ)⁻¹
  have hc0 : 0 ≤ c := by positivity
  have hP : ‖exp (c • ((-(t a)) • H₀))‖ ≤ Real.exp (c * (t a * ‖H₀‖)) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (le_of_eq ?_))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc0, abs_neg,
      abs_of_nonneg (ht a)]
  have hD : ‖exp (c • ((-(t a)) • diagonal x))‖ ≤ Real.exp (c * (t a * ‖x‖)) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (le_of_eq ?_))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc0, abs_neg,
      abs_of_nonneg (ht a), linfty_opNorm_diagonal]
  have hprod : ‖exp (c • ((-(t a)) • H₀)) * exp (c • ((-(t a)) • diagonal x))‖ ≤
      Real.exp (c * (t a * (‖H₀‖ + ‖x‖))) := by
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ Real.exp (c * (t a * ‖H₀‖)) * Real.exp (c * (t a * ‖x‖)) :=
          mul_le_mul hP hD (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  calc ‖(exp (c • ((-(t a)) • H₀)) * exp (c • ((-(t a)) • diagonal x))) ^ N‖
      ≤ ‖exp (c • ((-(t a)) • H₀)) * exp (c • ((-(t a)) • diagonal x))‖ ^ N :=
        norm_pow_le_pow _ N
    _ ≤ Real.exp (c * (t a * (‖H₀‖ + ‖x‖))) ^ N := pow_le_pow_left₀ (norm_nonneg _) hprod N
    _ = Real.exp (N * c * (t a * (‖H₀‖ + ‖x‖))) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (t a * (‖H₀‖ + ‖x‖)) := by
        refine Real.exp_le_exp.mpr ?_
        have hNc : (N : ℝ) * c ≤ 1 := by
          rcases Nat.eq_zero_or_pos N with h | h
          · simp [h]
          · rw [mul_inv_cancel₀ (by exact_mod_cast h.ne')]
        have : 0 ≤ t a * (‖H₀‖ + ‖x‖) := mul_nonneg (ht a) (by positivity)
        nlinarith

/-! ### The elementary inequalities for nonnegative exponential sums -/

section Elementary

variable {κ : Type*} [Fintype κ]

/-- The three comparison inequalities for `Σ_k w_k e^{a_k}` with `w, a, b ≥ 0`. -/
lemma posExp_ineq (w a b : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) {lam : ℝ} (hlam : 0 < lam) :
    (∑ k, w k * Real.exp (a k) ≤ ∑ k, w k * Real.exp (a k + b k)) ∧
    (∑ k, w k * Real.exp (b k) - ∑ k, w k ≤
      ∑ k, w k * Real.exp (a k + b k) - ∑ k, w k * Real.exp (a k)) ∧
    (∑ k, w k * Real.exp (a k + b k) - ∑ k, w k * Real.exp (a k) ≤
      √(∑ k, w k * Real.exp (2 * (a k + b k))) *
        √(2 / lam ^ 2 * (∑ k, w k * Real.exp (lam * b k) - ∑ k, w k))) := by
  refine ⟨Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [hb k])) (hw k), ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have key : Real.exp (b k) - 1 ≤ Real.exp (a k + b k) - Real.exp (a k) := by
      rw [Real.exp_add]
      have h1 : 1 ≤ Real.exp (a k) := Real.one_le_exp (ha k)
      have h2 : 1 ≤ Real.exp (b k) := Real.one_le_exp (hb k)
      nlinarith
    have h := mul_le_mul_of_nonneg_left key (hw k)
    rw [mul_sub, mul_sub, mul_one] at h
    exact h
  · -- `e^{a+b} - e^a ≤ e^{a+b} b`, Cauchy–Schwarz, and `b² ≤ (2/λ²)(e^{λb} - 1)`
    have hstep : ∑ k, w k * Real.exp (a k + b k) - ∑ k, w k * Real.exp (a k) ≤
        ∑ k, (√(w k) * Real.exp (a k + b k)) * (√(w k) * b k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hsq : √(w k) * Real.exp (a k + b k) * (√(w k) * b k) =
          w k * (Real.exp (a k + b k) * b k) := by
        rw [show √(w k) * Real.exp (a k + b k) * (√(w k) * b k) =
          (√(w k) * √(w k)) * (Real.exp (a k + b k) * b k) by ring,
          Real.mul_self_sqrt (hw k)]
      rw [hsq, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hw k)
      have e1 : Real.exp (a k) = Real.exp (a k + b k) * Real.exp (-b k) := by
        rw [← Real.exp_add]; ring_nf
      rw [e1]
      have h3 : 1 - b k ≤ Real.exp (-b k) := by
        have := Real.add_one_le_exp (-b k); linarith
      have h4 : 0 ≤ Real.exp (a k + b k) := (Real.exp_pos _).le
      nlinarith
    refine hstep.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
    refine mul_le_mul (le_of_eq ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw k), ← Real.exp_nat_mul]
      push_cast
      ring_nf
    · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw k)]
      have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hlam.le (hb k))
      have hb2 : b k ^ 2 ≤ 2 / lam ^ 2 * (Real.exp (lam * b k) - 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg hlam.le (hb k)]
      calc w k * b k ^ 2 ≤ w k * (2 / lam ^ 2 * (Real.exp (lam * b k) - 1)) :=
            mul_le_mul_of_nonneg_left hb2 (hw k)
        _ = 2 / lam ^ 2 * (w k * Real.exp (lam * b k) - w k) := by ring

end Elementary

/-! ### Gaussian averages -/

section Gaussian

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The Gaussian site potential `x_i = Σ_l M(i,l) g_l`. -/
def gaussPot (M : Fin n → Λ → ℝ) (g : Λ → ℝ) : Fin n → ℝ := fun i => ∑ l, M i l * g l

/-- `E_G Π_a Tr e^{-t_a(H₀ + diag(Mg))}`, `g` standard Gaussian. -/
noncomputable def gaussThermal {k : ℕ} (H₀ : Mat) (t : Fin k → ℝ) (M : Fin n → Λ → ℝ) : ℝ :=
  ∫ g, thermalR H₀ t (gaussPot M g) ∂(CorrelatedDiag.stdGauss Λ)

/-- The quadratic form `ℓᵀ C ℓ` of the covariance `C = cov M`. -/
def quadCov (M : Fin n → Λ → ℝ) (ℓ : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ℓ i * ℓ j * CorrelatedDiag.cov M i j

lemma quadCov_eq_sum_sq (M : Fin n → Λ → ℝ) (ℓ : Fin n → ℝ) :
    quadCov M ℓ = ∑ l, (∑ i, ℓ i * M i l) ^ 2 := by
  unfold quadCov CorrelatedDiag.cov
  have h1 : ∀ i j, ℓ i * ℓ j * ∑ l, M i l * M j l = ∑ l, (ℓ i * M i l) * (ℓ j * M j l) := by
    intro i j; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [h1]
  have h2 : ∀ i, ∑ j, ∑ l, (ℓ i * M i l) * (ℓ j * M j l) =
      ∑ l, ∑ j, (ℓ i * M i l) * (ℓ j * M j l) := fun i => Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq, Finset.sum_mul_sum]

lemma quadCov_nonneg (M : Fin n → Λ → ℝ) (ℓ : Fin n → ℝ) : 0 ≤ quadCov M ℓ := by
  rw [quadCov_eq_sum_sq]
  positivity

lemma integrable_exp_gaussPot (M : Fin n → Λ → ℝ) (ℓ : Fin n → ℝ) :
    Integrable (fun g => Real.exp (∑ i, ℓ i * gaussPot M g i)) (CorrelatedDiag.stdGauss Λ) := by
  have e : ∀ g : Λ → ℝ, Real.exp (∑ i, ℓ i * gaussPot M g i) =
      ∏ l, Real.exp ((∑ i, ℓ i * M i l) * g l) := by
    intro g
    rw [← Real.exp_sum]
    congr 1
    unfold gaussPot
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  unfold CorrelatedDiag.stdGauss
  exact Integrable.fintype_prod (f := fun l (y : ℝ) => Real.exp ((∑ i, ℓ i * M i l) * y))
    fun l => integrable_exp_mul_gaussianReal _

lemma integral_exp_gaussPot (M : Fin n → Λ → ℝ) (ℓ : Fin n → ℝ) :
    ∫ g, Real.exp (∑ i, ℓ i * gaussPot M g i) ∂(CorrelatedDiag.stdGauss Λ) =
      Real.exp (quadCov M ℓ / 2) :=
  WhiteNoiseLimit.integral_exp_gaussLin M ℓ

/-- The Gaussian average of a nonnegative exponential sum. -/
lemma integral_posExp_gaussPot {κ : Type} [Fintype κ] (w : κ → ℝ) (ℓ : κ → Fin n → ℝ)
    (M : Fin n → Λ → ℝ) :
    ∫ g, (∑ k, w k * Real.exp (∑ i, ℓ k i * gaussPot M g i)) ∂(CorrelatedDiag.stdGauss Λ) =
      ∑ k, w k * Real.exp (quadCov M (ℓ k) / 2) := by
  rw [integral_finsetSum _ fun k _ => (integrable_exp_gaussPot M (ℓ k)).const_mul (w k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_exp_gaussPot]

lemma continuous_gaussPot (M : Fin n → Λ → ℝ) : Continuous (gaussPot M) := by
  unfold gaussPot
  fun_prop

lemma norm_gaussPot_le (M : Fin n → Λ → ℝ) (g : Λ → ℝ) :
    ‖gaussPot M g‖ ≤ ∑ l, (∑ i, |M i l|) * |g l| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  unfold gaussPot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact Finset.single_le_sum (f := fun i => |M i l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- The integrable dominating function. -/
noncomputable def gaussDom {k : ℕ} (H₀ : Mat) (t : Fin k → ℝ) (M : Fin n → Λ → ℝ)
    (g : Λ → ℝ) : ℝ :=
  (∏ a, (n * Real.exp (t a * ‖H₀‖))) *
    ∏ l, (Real.exp ((∑ a, t a) * (∑ i, |M i l|) * g l) +
      Real.exp (-((∑ a, t a) * (∑ i, |M i l|)) * g l))

lemma integrable_gaussDom {k : ℕ} (H₀ : Mat) (t : Fin k → ℝ) (M : Fin n → Λ → ℝ) :
    Integrable (gaussDom H₀ t M) (CorrelatedDiag.stdGauss Λ) := by
  unfold gaussDom CorrelatedDiag.stdGauss
  refine Integrable.const_mul ?_ _
  exact Integrable.fintype_prod
    (f := fun l (y : ℝ) => Real.exp ((∑ a, t a) * (∑ i, |M i l|) * y) +
      Real.exp (-((∑ a, t a) * (∑ i, |M i l|)) * y))
    fun l => (integrable_exp_mul_gaussianReal _).add (integrable_exp_mul_gaussianReal _)

lemma abs_trotterF_gaussPot_le {k : ℕ} (H₀ : Mat) (t : Fin k → ℝ) (ht : ∀ a, 0 ≤ t a)
    (M : Fin n → Λ → ℝ) (N : ℕ) (g : Λ → ℝ) :
    |trotterF H₀ t N (gaussPot M g)| ≤ gaussDom H₀ t M g := by
  refine (abs_trotterF_le H₀ t ht N _).trans ?_
  set T : ℝ := ∑ a, t a
  have hT : 0 ≤ T := Finset.sum_nonneg fun a _ => ht a
  set x := gaussPot M g
  have e1 : ∏ a, ((n : ℝ) * Real.exp (t a * (‖H₀‖ + ‖x‖))) =
      (∏ a, ((n : ℝ) * Real.exp (t a * ‖H₀‖))) * Real.exp (T * ‖x‖) := by
    rw [show T * ‖x‖ = ∑ a, t a * ‖x‖ by rw [Finset.sum_mul], Real.exp_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [e1]
  unfold gaussDom
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun a _ => by positivity)
  have h1 : Real.exp (T * ‖x‖) ≤ Real.exp (∑ l, T * (∑ i, |M i l|) * |g l|) := by
    refine Real.exp_le_exp.mpr ?_
    calc T * ‖x‖ ≤ T * ∑ l, (∑ i, |M i l|) * |g l| :=
          mul_le_mul_of_nonneg_left (norm_gaussPot_le M g) hT
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  refine h1.trans ?_
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun l _ => (Real.exp_pos _).le) fun l _ => ?_
  rcases le_total 0 (g l) with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.exp_pos (-(T * ∑ i, |M i l|) * g l)]
  · rw [abs_of_nonpos h]
    have : T * (∑ i, |M i l|) * -g l = -(T * ∑ i, |M i l|) * g l := by ring
    rw [this]
    linarith [Real.exp_pos (T * (∑ i, |M i l|) * g l)]

/-- **The Gaussian averages of the Trotter approximants converge** (dominated convergence). -/
lemma tendsto_integral_trotterF {k : ℕ} (H₀ : Mat) (hH : ∀ i j, i ≠ j → H₀ i j ≤ 0)
    (t : Fin k → ℝ) (ht : ∀ a, 0 ≤ t a) (M : Fin n → Λ → ℝ) :
    Tendsto (fun N => ∫ g, trotterF H₀ t N (gaussPot M g) ∂(CorrelatedDiag.stdGauss Λ)) atTop
      (𝓝 (gaussThermal H₀ t M)) := by
  refine tendsto_integral_of_dominated_convergence (gaussDom H₀ t M) (fun N => ?_)
    (integrable_gaussDom H₀ t M) (fun N => Eventually.of_forall fun g => ?_)
    (Eventually.of_forall fun g => tendsto_trotterF H₀ t _)
  · exact ((isPosExp_trotterF H₀ hH t ht N).continuous.comp
      (continuous_gaussPot M)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_trotterF_gaussPot_le H₀ t ht M N g

/-- The Trotter approximants' Gaussian averages in closed form: there are weights `w ≥ 0` and
linear forms `ℓ`, independent of `M`, with `E trotterF_N(Mg) = Σ_k w_k e^{ℓ_kᵀ (cov M) ℓ_k/2}`
and `trotterF_N(0) = Σ_k w_k`. -/
lemma trotterF_gauss_repr {k : ℕ} (H₀ : Mat) (hH : ∀ i j, i ≠ j → H₀ i j ≤ 0)
    (t : Fin k → ℝ) (ht : ∀ a, 0 ≤ t a) (N : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (ℓ : κ → Fin n → ℝ), (∀ k, 0 ≤ w k) ∧
      trotterF H₀ t N 0 = ∑ k, w k ∧
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (M : Fin n → Λ → ℝ),
        ∫ g, trotterF H₀ t N (gaussPot M g) ∂(CorrelatedDiag.stdGauss Λ) =
          ∑ k, w k * Real.exp (quadCov M (ℓ k) / 2) := by
  obtain ⟨κ, _, w, ℓ, hw, hf⟩ := isPosExp_trotterF H₀ hH t ht N
  refine ⟨κ, inferInstance, w, ℓ, hw, by rw [hf]; simp, fun M => ?_⟩
  simp_rw [hf]
  exact integral_posExp_gaussPot w ℓ M

end Gaussian

/-! ### Theorem A -/

section TheoremA

variable {Λ₁ Λ₂ Λ₃ : Type} [Fintype Λ₁] [DecidableEq Λ₁] [Fintype Λ₂] [DecidableEq Λ₂]
  [Fintype Λ₃] [DecidableEq Λ₃]

/-- `M` scaled by `c`. -/
def smulM {Λ : Type*} (c : ℝ) (M : Fin n → Λ → ℝ) : Fin n → Λ → ℝ := fun i l => c * M i l

lemma quadCov_smulM {Λ : Type*} [Fintype Λ] (c : ℝ) (M : Fin n → Λ → ℝ) (ℓ : Fin n → ℝ) :
    quadCov (smulM c M) ℓ = c ^ 2 * quadCov M ℓ := by
  unfold quadCov CorrelatedDiag.cov smulM
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => by ring

lemma quadCov_of_cov_add {MP : Fin n → Λ₁ → ℝ} {MZ : Fin n → Λ₂ → ℝ} {MW : Fin n → Λ₃ → ℝ}
    (hcov : ∀ i j, CorrelatedDiag.cov MW i j = CorrelatedDiag.cov MP i j + CorrelatedDiag.cov MZ i j)
    (ℓ : Fin n → ℝ) : quadCov MW ℓ = quadCov MP ℓ + quadCov MZ ℓ := by
  unfold quadCov
  simp_rw [hcov, mul_add, Finset.sum_add_distrib]

/-- `gaussThermal` depends only on the covariance. -/
theorem gaussThermal_eq_of_cov_eq {k : ℕ} (H₀ : Mat) (hH : ∀ i j, i ≠ j → H₀ i j ≤ 0)
    (t : Fin k → ℝ) (ht : ∀ a, 0 ≤ t a) {M : Fin n → Λ₁ → ℝ} {M' : Fin n → Λ₂ → ℝ}
    (hcov : ∀ i j, CorrelatedDiag.cov M i j = CorrelatedDiag.cov M' i j) :
    gaussThermal H₀ t M = gaussThermal H₀ t M' := by
  refine tendsto_nhds_unique (tendsto_integral_trotterF H₀ hH t ht M) ?_
  refine (tendsto_integral_trotterF H₀ hH t ht M').congr fun N => ?_
  obtain ⟨κ, _, w, ℓ, -, -, hrep⟩ := trotterF_gauss_repr H₀ hH t ht N
  rw [hrep M, hrep M']
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold quadCov
  simp_rw [hcov]

/-- **Theorem A (Feynman–Kac covariance comparison).** Let `H₀` have nonpositive off-diagonal
entries, `t_a ≥ 0`, and let the Gaussian site potentials `M_P g`, `M_Z g`, `M_W g` have
covariances with `cov M_W = cov M_P + cov M_Z`. With `E_M = gaussThermal H₀ t M` and
`𝔷₀ = thermalR H₀ t 0` (the free thermal product):
(i) `E_{M_P} ≤ E_{M_W}`;
(ii) `E_{M_Z} - 𝔷₀ ≤ E_{M_W} - E_{M_P}`;
(iii) `E_{M_W} - E_{M_P} ≤ √(E_{√2 M_W}) · √((2/λ²)(E_{√λ M_Z} - 𝔷₀))` for every `λ > 0`. -/
theorem fk_compare {k : ℕ} (H₀ : Mat) (hH : ∀ i j, i ≠ j → H₀ i j ≤ 0)
    (t : Fin k → ℝ) (ht : ∀ a, 0 ≤ t a) (MP : Fin n → Λ₁ → ℝ) (MZ : Fin n → Λ₂ → ℝ)
    (MW : Fin n → Λ₃ → ℝ)
    (hcov : ∀ i j, CorrelatedDiag.cov MW i j = CorrelatedDiag.cov MP i j + CorrelatedDiag.cov MZ i j)
    {lam : ℝ} (hlam : 0 < lam) :
    gaussThermal H₀ t MP ≤ gaussThermal H₀ t MW ∧
    gaussThermal H₀ t MZ - thermalR H₀ t 0 ≤ gaussThermal H₀ t MW - gaussThermal H₀ t MP ∧
    gaussThermal H₀ t MW - gaussThermal H₀ t MP ≤
      √(gaussThermal H₀ t (smulM (√2) MW)) *
        √(2 / lam ^ 2 * (gaussThermal H₀ t (smulM (√lam) MZ) - thermalR H₀ t 0)) := by
  -- the level-`N` statements
  have hN : ∀ N : ℕ,
      (∫ g, trotterF H₀ t N (gaussPot MP g) ∂(CorrelatedDiag.stdGauss Λ₁) ≤
        ∫ g, trotterF H₀ t N (gaussPot MW g) ∂(CorrelatedDiag.stdGauss Λ₃)) ∧
      ((∫ g, trotterF H₀ t N (gaussPot MZ g) ∂(CorrelatedDiag.stdGauss Λ₂)) - trotterF H₀ t N 0 ≤
        (∫ g, trotterF H₀ t N (gaussPot MW g) ∂(CorrelatedDiag.stdGauss Λ₃)) -
          ∫ g, trotterF H₀ t N (gaussPot MP g) ∂(CorrelatedDiag.stdGauss Λ₁)) ∧
      ((∫ g, trotterF H₀ t N (gaussPot MW g) ∂(CorrelatedDiag.stdGauss Λ₃)) -
          ∫ g, trotterF H₀ t N (gaussPot MP g) ∂(CorrelatedDiag.stdGauss Λ₁) ≤
        √(∫ g, trotterF H₀ t N (gaussPot (smulM (√2) MW) g) ∂(CorrelatedDiag.stdGauss Λ₃)) *
          √(2 / lam ^ 2 * ((∫ g, trotterF H₀ t N (gaussPot (smulM (√lam) MZ) g)
            ∂(CorrelatedDiag.stdGauss Λ₂)) - trotterF H₀ t N 0))) := by
    intro N
    obtain ⟨κ, _, w, ℓ, hw, h0, hrep⟩ := trotterF_gauss_repr H₀ hH t ht N
    rw [hrep MP, hrep MZ, hrep MW, hrep (smulM (√2) MW), hrep (smulM (√lam) MZ), h0]
    have hW : ∀ j, quadCov MW (ℓ j) / 2 = quadCov MP (ℓ j) / 2 + quadCov MZ (ℓ j) / 2 := by
      intro j; rw [quadCov_of_cov_add hcov]; ring
    have h2 : ∀ j, quadCov (smulM (√2) MW) (ℓ j) / 2 =
        2 * (quadCov MP (ℓ j) / 2 + quadCov MZ (ℓ j) / 2) := by
      intro j
      rw [quadCov_smulM, Real.sq_sqrt (by norm_num), ← hW]
      ring
    have hl : ∀ j, quadCov (smulM (√lam) MZ) (ℓ j) / 2 = lam * (quadCov MZ (ℓ j) / 2) := by
      intro j
      rw [quadCov_smulM, Real.sq_sqrt hlam.le]
      ring
    simp_rw [hW, h2, hl]
    obtain ⟨i1, i2, i3⟩ := posExp_ineq w (fun j => quadCov MP (ℓ j) / 2)
      (fun j => quadCov MZ (ℓ j) / 2) hw (fun j => by have := quadCov_nonneg MP (ℓ j); positivity)
      (fun j => by have := quadCov_nonneg MZ (ℓ j); positivity) hlam
    exact ⟨i1, by simpa using i2, i3⟩
  have tP := tendsto_integral_trotterF H₀ hH t ht MP
  have tZ := tendsto_integral_trotterF H₀ hH t ht MZ
  have tW := tendsto_integral_trotterF H₀ hH t ht MW
  have t2 := tendsto_integral_trotterF H₀ hH t ht (smulM (√2) MW)
  have tl := tendsto_integral_trotterF H₀ hH t ht (smulM (√lam) MZ)
  have t0 := tendsto_trotterF H₀ t (0 : Fin n → ℝ)
  refine ⟨le_of_tendsto_of_tendsto' tP tW fun N => (hN N).1,
    le_of_tendsto_of_tendsto' (tZ.sub t0) (tW.sub tP) fun N => (hN N).2.1,
    le_of_tendsto_of_tendsto' (tW.sub tP) ?_ fun N => (hN N).2.2⟩
  exact t2.sqrt.mul (((tl.sub t0).const_mul (2 / lam ^ 2)).sqrt)

end TheoremA

end MellinAveraging.I5Compare

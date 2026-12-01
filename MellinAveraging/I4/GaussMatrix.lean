import Mathlib
import MellinAveraging.I4.Exchange

/-!
# Input (I4) for a Gaussian *matrix* perturbation (the Dumitriu–Edelman-type model)

The tridiagonal construction is `H(v) = A + v B(ξ)` with `A` deterministic and the noise
`B(ξ) = Σ_l ξ_l B_l` linear in independent standard Gaussians `ξ_l` (diagonal entries `g_i` and
off-diagonal entries `s_i r_i`); nothing is assumed about the shape of the `B_l` (diagonal or
not). For temperatures `t_a ≥ 0` let

    𝔷(v; ξ) = Π_a Tr e^{-t_a (A + v B(ξ))},        Z(v) = E_ξ 𝔷(v; ξ).

* `matZ`, `gaussMatZ`: `𝔷` and `Z`.
* `norm_matZ_le`: `|𝔷(v; ξ)| ≤ N^{n} e^{T(α + |v| Σ_l β_l |ξ_l|)}` (`α`, `β_l` the entry sums of
  `|A|`, `|B_l|`, `T = Σ_a t_a`), by entrywise domination of the matrix exponential.
* `taylorCoeff_matZ_eq`: the Taylor coefficients of `𝔷(·; ξ)` are circle integrals, hence
  continuous in `ξ` (`continuous_taylorCoeff_matZ`).
* **`hasSum_gaussMatZ`**, **`differentiable_gaussMatZ`**, **`taylorCoeff_gaussMatZ`**,
  **`sum_taylorCoeff_gaussMatZ`**: `Z(v) = Σ_k v^k E_ξ 𝔷_k(ξ)` for every complex `v`, `Z` is
  entire, its Taylor coefficients are the Gaussian averages of those of `𝔷`, and its Taylor
  polynomial of degree `m` is the Gaussian average of the Taylor polynomial of `𝔷` (the
  `gauss_entire` and `gauss_taylor` clauses of I4 for this model).
* **`norm_gaussMatZ_le`**: the Gaussian growth bound `|Z(v)| ≤ C e^{c |v|²}` with
  `C = N^n e^{Tα} 2^{|Λ|}`, `c = T² Σ_l β_l² / 2` (valid at every fixed size; see PROOF.md for
  why `c` cannot be taken independent of the size).
-/

open MeasureTheory ProbabilityTheory Finset Matrix NormedSpace Filter Topology
open MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag
open MellinAveraging.PrimeNoise (taylorCoeff)

namespace MellinAveraging.I4

noncomputable section

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

/-- The noise matrix `B(ξ) = Σ_l ξ_l B_l`. -/
def noiseMat (B : Λ → Mat) (ξ : Λ → ℝ) : Mat := ∑ l, ξ l • B l

/-- The complexified coupled matrix `A + v B(ξ)`. -/
def coupledMat (A : Mat) (B : Λ → Mat) (ξ : Λ → ℝ) (v : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  A.map (fun x : ℝ => (x : ℂ)) + v • (noiseMat B ξ).map (fun x : ℝ => (x : ℂ))

/-- `𝔷(v; ξ) = Π_a Tr e^{-t_a (A + v B(ξ))}`. -/
def matZ {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (ξ : Λ → ℝ) (v : ℂ) : ℂ :=
  ∏ a, trace (exp ((-(t a : ℂ)) • coupledMat A B ξ v))

/-- `Z(v) = E_ξ 𝔷(v; ξ)`. -/
def gaussMatZ {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (v : ℂ) : ℂ :=
  ∫ ξ, matZ A B t ξ v ∂(stdGauss Λ)

/-! ### Regularity in `v` and `ξ` -/

section Regularity

open scoped Matrix.Norms.Operator

lemma differentiableAt_exp_mat (X : Matrix (Fin N) (Fin N) ℂ) : DifferentiableAt ℂ exp X :=
  ((exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := Matrix (Fin N) (Fin N) ℂ)).analyticAt_of_mem
    (by simp)).differentiableAt

lemma differentiable_trace_mat :
    Differentiable ℂ (fun X : Matrix (Fin N) (Fin N) ℂ => trace X) :=
  (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℂ ℂ)).differentiable

/-- `𝔷(·; ξ)` is entire. -/
theorem differentiable_matZ {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (ξ : Λ → ℝ) :
    Differentiable ℂ (matZ A B t ξ) := by
  intro z
  unfold matZ
  refine DifferentiableAt.fun_finsetProd fun a _ => ?_
  have haff : DifferentiableAt ℂ (fun z : ℂ => (-(t a : ℂ)) • coupledMat A B ξ z) z := by
    unfold coupledMat; fun_prop
  exact (differentiable_trace_mat _).comp z ((differentiableAt_exp_mat _).comp z haff)

/-- `𝔷` is jointly continuous in `(ξ, v)`. -/
theorem continuous_matZ {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) :
    Continuous fun p : (Λ → ℝ) × ℂ => matZ A B t p.1 p.2 := by
  unfold matZ
  refine continuous_finsetProd _ fun a _ => ?_
  have hM : Continuous fun p : (Λ → ℝ) × ℂ => (-(t a : ℂ)) • coupledMat A B p.1 p.2 := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [coupledMat, noiseMat, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.sum_apply, smul_eq_mul]
    push_cast
    fun_prop
  have hexp : Continuous (exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) :=
    continuous_iff_continuousAt.mpr fun X => (differentiableAt_exp_mat X).continuousAt
  exact (differentiable_trace_mat.continuous.comp hexp).comp hM

end Regularity

/-! ### The size bound -/

lemma matPow_nonneg {X : Mat} (hX : ∀ i j, 0 ≤ X i j) (m : ℕ) (i j : Fin N) :
    0 ≤ (X ^ m) i j := by
  induction m generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hX l j)

/-- Row sums of powers of a nonnegative matrix: `Σ_k (X^m)_{jk} ≤ r^m`. -/
lemma rowSum_pow_le {X : Mat} (hX : ∀ i j, 0 ≤ X i j) {r : ℝ} (hr : 0 ≤ r)
    (hrow : ∀ j, ∑ k, X j k ≤ r) : ∀ (m : ℕ) (j : Fin N), ∑ k, (X ^ m) j k ≤ r ^ m := by
  intro m
  induction m with
  | zero =>
    intro j
    simp only [pow_zero, Matrix.one_apply]
    rw [Finset.sum_ite_eq]; simp
  | succ m ih =>
    intro j
    have hnn : ∀ i k, 0 ≤ (X ^ m) i k := matPow_nonneg hX m
    calc ∑ k, (X ^ (m + 1)) j k = ∑ l, (X ^ m) j l * ∑ k, X l k := by
          simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ l, (X ^ m) j l * r :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hrow l) (hnn j l)
      _ = (∑ l, (X ^ m) j l) * r := by rw [Finset.sum_mul]
      _ ≤ r ^ m * r := mul_le_mul_of_nonneg_right (ih j) hr
      _ = r ^ (m + 1) := by rw [pow_succ]

/-- `|Tr e^X| ≤ N e^r` if every row of `|X|` sums to at most `r`. -/
lemma norm_trace_exp_le_rowSum (X : Matrix (Fin N) (Fin N) ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hrow : ∀ j, ∑ k, ‖X j k‖ ≤ r) : ‖trace (exp X)‖ ≤ N * Real.exp r := by
  set X' : Mat := fun j k => ‖X j k‖
  have hX' : ∀ i j, 0 ≤ X' i j := fun i j => norm_nonneg _
  have hdom := norm_exp_apply_le X X' (fun j k => le_rfl)
  have hdiag : ∀ j, exp X' j j ≤ Real.exp r := by
    intro j
    have h1 : ∀ m : ℕ, ((m.factorial : ℝ))⁻¹ * (X' ^ m) j j ≤ ((m.factorial : ℝ))⁻¹ * r ^ m :=
      fun m => mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (f := fun k => (X' ^ m) j k)
          (fun k _ => matPow_nonneg hX' m j k)
          (Finset.mem_univ j)).trans (rowSum_pow_le hX' hr (fun j => hrow j) m j)) (by positivity)
    have hs := hasSum_exp_apply_real X' j j
    have hr' : HasSum (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * r ^ m) (Real.exp r) := by
      have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r
      rw [← Real.exp_eq_exp_ℝ] at h
      simpa [smul_eq_mul] using h
    exact hasSum_le h1 hs hr'
  calc ‖trace (exp X)‖ ≤ ∑ j, ‖exp X j j‖ := norm_sum_le _ _
    _ ≤ ∑ j, exp X' j j := Finset.sum_le_sum fun j _ => hdom j j
    _ ≤ ∑ _j : Fin N, Real.exp r := Finset.sum_le_sum fun j _ => hdiag j
    _ = N * Real.exp r := by simp

/-- The entry sum `Σ_{jk} |X_{jk}|`. -/
def entrySum (X : Mat) : ℝ := ∑ j, ∑ k, |X j k|

lemma entrySum_nonneg (X : Mat) : 0 ≤ entrySum X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_apply_le_entrySum (X : Mat) (j : Fin N) : ∑ k, |X j k| ≤ entrySum X :=
  Finset.single_le_sum (f := fun j => ∑ k, |X j k|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

/-- **Size bound**: `|𝔷(v; ξ)| ≤ N^n e^{T(α + |v| Σ_l β_l |ξ_l|)}`. -/
theorem norm_matZ_le {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a)
    (ξ : Λ → ℝ) (v : ℂ) :
    ‖matZ A B t ξ v‖ ≤ (N : ℝ) ^ n *
      Real.exp ((∑ a, t a) * (entrySum A + ‖v‖ * ∑ l, entrySum (B l) * |ξ l|)) := by
  set S := entrySum A + ‖v‖ * ∑ l, entrySum (B l) * |ξ l| with hS
  have hS0 : 0 ≤ S := add_nonneg (entrySum_nonneg _)
    (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun l _ =>
      mul_nonneg (entrySum_nonneg _) (abs_nonneg _)))
  unfold matZ
  rw [norm_prod]
  have hfac : ∀ a, ‖trace (exp ((-(t a : ℂ)) • coupledMat A B ξ v))‖ ≤
      N * Real.exp (t a * S) := by
    intro a
    refine norm_trace_exp_le_rowSum _ (mul_nonneg (ht a) hS0) fun j => ?_
    have hent : ∀ k, ‖((-(t a : ℂ)) • coupledMat A B ξ v) j k‖ ≤
        t a * (|A j k| + ‖v‖ * ∑ l, |ξ l| * |B l j k|) := by
      intro k
      simp only [coupledMat, noiseMat, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply,
        smul_eq_mul, Matrix.sum_apply]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (ht a)]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (ht a)
      · rw [Complex.norm_real, Real.norm_eq_abs]
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        push_cast
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc ∑ k, ‖((-(t a : ℂ)) • coupledMat A B ξ v) j k‖
        ≤ ∑ k, t a * (|A j k| + ‖v‖ * ∑ l, |ξ l| * |B l j k|) := Finset.sum_le_sum fun k _ => hent k
      _ = t a * (∑ k, |A j k| + ‖v‖ * ∑ l, |ξ l| * ∑ k, |B l j k|) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          congr 3
          exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
      _ ≤ t a * S := by
          refine mul_le_mul_of_nonneg_left (add_le_add (abs_apply_le_entrySum A j) ?_) (ht a)
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (norm_nonneg _)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_apply_le_entrySum (B l) j) (abs_nonneg _)
  calc ∏ a, ‖trace (exp ((-(t a : ℂ)) • coupledMat A B ξ v))‖ ≤ ∏ a, (N * Real.exp (t a * S)) :=
        Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => hfac a
    _ = (N : ℝ) ^ n * Real.exp ((∑ a, t a) * S) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_mul]

/-! ### Taylor coefficients as circle integrals -/

/-- `taylorCoeff f k = (2πi)⁻¹ ∮_{|z|=1} f(z)/z^{k+1} dz` for entire `f`. -/
lemma taylorCoeff_eq_circle {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    taylorCoeff f k = (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, 1), (1 / z ^ (k + 1)) * f z := by
  have h := Complex.circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
    (f := f) (c := 0) (R := 1) one_pos k Set.countable_empty hf.continuous.continuousOn
    (fun z _ => hf z)
  simp only [sub_zero, smul_eq_mul] at h
  rw [h, taylorCoeff]
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have hk : ((k.factorial : ℂ)) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

/-- The integrand of the Cauchy formula for the `k`-th coefficient on the unit circle. -/
def circleIntegrand {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (k : ℕ) (ξ : Λ → ℝ)
    (θ : ℝ) : ℂ :=
  (circleMap 0 1 θ * Complex.I) * ((1 / circleMap (0 : ℂ) 1 θ ^ (k + 1)) *
    matZ A B t ξ (circleMap 0 1 θ))

lemma taylorCoeff_matZ_eq {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (k : ℕ)
    (ξ : Λ → ℝ) :
    taylorCoeff (matZ A B t ξ) k = (2 * Real.pi * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, circleIntegrand A B t k ξ θ := by
  rw [taylorCoeff_eq_circle (differentiable_matZ A B t ξ)]
  congr 1
  unfold circleIntegral
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [circleIntegrand, deriv_circleMap, smul_eq_mul]

attribute [local irreducible] matZ in
lemma continuous_circleIntegrand {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (k : ℕ) :
    Continuous (Function.uncurry (circleIntegrand A B t k)) := by
  show Continuous fun p : (Λ → ℝ) × ℝ => circleIntegrand A B t k p.1 p.2
  unfold circleIntegrand
  have hc : Continuous (circleMap (0 : ℂ) 1) := continuous_circleMap 0 1
  have hne : ∀ θ, circleMap (0 : ℂ) 1 θ ≠ 0 := fun θ => by
    rw [← norm_ne_zero_iff, norm_circleMap_zero]; norm_num
  have hpow : Continuous fun θ : ℝ => 1 / circleMap (0 : ℂ) 1 θ ^ (k + 1) :=
    continuous_const.div (hc.pow _) fun θ => pow_ne_zero _ (hne θ)
  have h3 : Continuous fun p : (Λ → ℝ) × ℝ => matZ A B t p.1 (circleMap 0 1 p.2) :=
    (continuous_matZ A B t).comp (continuous_fst.prodMk (hc.comp continuous_snd))
  have h1 : Continuous fun p : (Λ → ℝ) × ℝ => circleMap (0 : ℂ) 1 p.2 * Complex.I :=
    (hc.comp continuous_snd).mul continuous_const
  have h2 : Continuous fun p : (Λ → ℝ) × ℝ => 1 / circleMap (0 : ℂ) 1 p.2 ^ (k + 1) :=
    hpow.comp continuous_snd
  exact h1.mul (h2.mul h3)

/-- The Taylor coefficients of `𝔷(·; ξ)` are continuous in `ξ`. -/
theorem continuous_taylorCoeff_matZ {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (k : ℕ) :
    Continuous fun ξ : Λ → ℝ => taylorCoeff (matZ A B t ξ) k := by
  have e : (fun ξ : Λ → ℝ => taylorCoeff (matZ A B t ξ) k) =
      fun ξ => (2 * Real.pi * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, circleIntegrand A B t k ξ θ :=
    funext (taylorCoeff_matZ_eq A B t k)
  rw [e]
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_circleIntegrand A B t k) _ _)

/-! ### Exchange of `E_ξ` with the coupling series -/

/-- The majorant `N^n e^{T(α + R Σ_l β_l |ξ_l|)}`. -/
def matMajorant {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (R : ℝ) (ξ : Λ → ℝ) : ℝ :=
  (N : ℝ) ^ n * Real.exp ((∑ a, t a) * (entrySum A + R * ∑ l, entrySum (B l) * |ξ l|))

lemma integrable_matMajorant {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (R : ℝ) :
    Integrable (matMajorant A B t R) (stdGauss Λ) := by
  unfold matMajorant
  refine Integrable.const_mul ?_ _
  have := (integrable_exp_sum_abs (Λ := Λ)
    fun l => (∑ a, t a) * R * entrySum (B l)).const_mul (Real.exp ((∑ a, t a) * entrySum A))
  refine this.congr (Eventually.of_forall fun ξ => ?_)
  have h : (∑ a, t a) * entrySum A + ∑ l, (∑ a, t a) * R * entrySum (B l) * |ξ l| =
      (∑ a, t a) * (entrySum A + R * ∑ l, entrySum (B l) * |ξ l|) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only
  rw [← Real.exp_add, h]

/-- Cauchy estimate on the circle of radius `R = 2‖v‖ + 1`:
`|𝔷_k(ξ) v^k| ≤ 2^{-k} · majorant(ξ)`. -/
lemma norm_coeff_mul_pow_le {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a)
    (v : ℂ) (ξ : Λ → ℝ) (k : ℕ) :
    ‖taylorCoeff (matZ A B t ξ) k * v ^ k‖ ≤
      matMajorant A B t (2 * ‖v‖ + 1) ξ * (1 / 2) ^ k := by
  set R := 2 * ‖v‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  have hc := WhiteNoiseLimit.cauchy_coeff_le_R (f := matZ A B t ξ) (R' := R + 1) hR0
    (by linarith) (differentiable_matZ A B t ξ).differentiableOn
    (A := matMajorant A B t R ξ) (fun w hw => by
      refine (norm_matZ_le A B t ht ξ w).trans (le_of_eq ?_)
      rw [hw]; rfl) k
  rw [norm_mul, norm_pow]
  have hM0 : 0 ≤ matMajorant A B t R ξ := by unfold matMajorant; positivity
  calc ‖taylorCoeff (matZ A B t ξ) k‖ * ‖v‖ ^ k ≤ matMajorant A B t R ξ / R ^ k * ‖v‖ ^ k :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = matMajorant A B t R ξ * (‖v‖ / R) ^ k := by rw [div_pow]; ring
    _ ≤ matMajorant A B t R ξ * (1 / 2) ^ k := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hM0
        rw [div_le_iff₀ hR0]; linarith [norm_nonneg v]

/-- **Exchange of the Gaussian expectation and the coupling series** (matrix noise):
`Z(v) = Σ_k v^k E_ξ 𝔷_k(ξ)` for every complex `v`, with absolutely summable terms. -/
theorem hasSum_gaussMatZ {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a)
    (v : ℂ) :
    Summable (fun k => ‖(∫ ξ, taylorCoeff (matZ A B t ξ) k ∂(stdGauss Λ)) * v ^ k‖) ∧
    HasSum (fun k => (∫ ξ, taylorCoeff (matZ A B t ξ) k ∂(stdGauss Λ)) * v ^ k)
      (gaussMatZ A B t v) := by
  set f : ℕ → (Λ → ℝ) → ℂ := fun k ξ => taylorCoeff (matZ A B t ξ) k * v ^ k with hf
  set Bd := matMajorant A B t (2 * ‖v‖ + 1) with hBd
  have hBi : Integrable Bd (stdGauss Λ) := integrable_matMajorant A B t _
  have hcont : ∀ k, Continuous (f k) := fun k =>
    (continuous_taylorCoeff_matZ A B t k).mul continuous_const
  have hfB : ∀ k ξ, ‖f k ξ‖ ≤ Bd ξ * (1 / 2) ^ k := fun k ξ =>
    norm_coeff_mul_pow_le A B t ht v ξ k
  have hB0 : ∀ ξ, 0 ≤ Bd ξ := fun ξ => by simp only [hBd, matMajorant]; positivity
  have hpart : ∀ K ξ, ∑ k ∈ range K, ‖f k ξ‖ ≤ 2 * Bd ξ := fun K ξ => by
    calc ∑ k ∈ range K, ‖f k ξ‖ ≤ ∑ k ∈ range K, Bd ξ * (1 / 2) ^ k :=
          Finset.sum_le_sum fun k _ => hfB k ξ
      _ = Bd ξ * ∑ k ∈ range K, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ Bd ξ * 2 := mul_le_mul_of_nonneg_left (by
          have := sum_geometric_two_le K
          simpa using this) (hB0 ξ)
      _ = 2 * Bd ξ := by ring
  have hfi : ∀ k, Integrable (f k) (stdGauss Λ) := fun k =>
    (hBi.const_mul 2).mono' (hcont k).aestronglyMeasurable (Eventually.of_forall fun ξ => by
      have := hpart (k + 1) ξ
      rw [Finset.sum_range_succ] at this
      exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)) this)
  have hint : ∀ k, ∫ ξ, f k ξ ∂(stdGauss Λ) =
      (∫ ξ, taylorCoeff (matZ A B t ξ) k ∂(stdGauss Λ)) * v ^ k := fun k => by
    simp only [hf]; rw [integral_mul_const]
  have hsum : Summable fun k => ‖∫ ξ, f k ξ ∂(stdGauss Λ)‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => norm_integral_le_integral_norm _) ?_
    refine summable_of_sum_range_le (c := ∫ ξ, 2 * Bd ξ ∂(stdGauss Λ))
      (fun k => integral_nonneg fun _ => norm_nonneg _) fun K => ?_
    rw [← integral_finsetSum _ fun k _ => (hfi k).norm]
    exact integral_mono (integrable_finsetSum _ fun k _ => (hfi k).norm) (hBi.const_mul 2)
      fun ξ => hpart K ξ
  refine ⟨by simpa [hint] using hsum, ?_⟩
  simp_rw [← hint]
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  have hlim : Tendsto (fun K => ∫ ξ, ∑ k ∈ range K, f k ξ ∂(stdGauss Λ)) atTop
      (𝓝 (gaussMatZ A B t v)) := by
    refine tendsto_integral_of_dominated_convergence (fun ξ => 2 * Bd ξ)
      (fun K => (continuous_finsetSum _ fun k _ => hcont k).aestronglyMeasurable)
      (hBi.const_mul 2)
      (fun K => Eventually.of_forall fun ξ => (norm_sum_le _ _).trans (hpart K ξ))
      (Eventually.of_forall fun ξ => ?_)
    have h := (PrimeNoise.taylor_hasSum (R := ‖v‖ + 1)
      (differentiable_matZ A B t ξ).differentiableOn (v := v) (by simp)).tendsto_sum_nat
    simpa [hf] using h
  exact hlim.congr fun K => integral_finsetSum _ fun k _ => hfi k

/-- **`Z` is entire** (matrix noise). -/
theorem differentiable_gaussMatZ {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) : Differentiable ℂ (gaussMatZ A B t) := by
  set a : ℕ → ℂ := fun k => ∫ ξ, taylorCoeff (matZ A B t ξ) k ∂(stdGauss Λ)
  intro z
  set R : ℝ := ‖z‖ + 1
  have hsR := (hasSum_gaussMatZ A B t ht (R : ℂ)).1
  have hU : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' k, a k * w ^ k) (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsR (fun k => ?_) hU fun k w hw => ?_
    · exact (differentiable_const _ |>.mul (differentiable_pow k)).differentiableOn
    · rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have hR0 : 0 ≤ R := by positivity
      have : ‖w‖ ≤ ‖(R : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hR0]
        exact (mem_ball_zero_iff.mp hw).le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) this k) (norm_nonneg _)
  have heq : Set.EqOn (gaussMatZ A B t) (fun w : ℂ => ∑' k, a k * w ^ k) (Metric.ball 0 R) :=
    fun w _ => ((hasSum_gaussMatZ A B t ht w).2.tsum_eq).symm
  have hz : z ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  exact (hd.congr heq).differentiableAt (hU.mem_nhds hz)

/-- **The Taylor coefficients of `Z` are the Gaussian averages of the `𝔷_k`** (matrix noise). -/
theorem taylorCoeff_gaussMatZ {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) (k : ℕ) :
    taylorCoeff (gaussMatZ A B t) k = ∫ ξ, taylorCoeff (matZ A B t ξ) k ∂(stdGauss Λ) :=
  taylorCoeff_eq_of_hasSum (differentiable_gaussMatZ A B t ht) _
    (fun z => (hasSum_gaussMatZ A B t ht z).2) k

/-- **The `gauss_taylor` clause** (matrix noise): the Taylor polynomial of `Z` of degree `m` is
the Gaussian average of the Taylor polynomial of `𝔷(·; ξ)`. -/
theorem sum_taylorCoeff_gaussMatZ {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) (m : ℕ) :
    ∑ k ∈ range (m + 1), taylorCoeff (gaussMatZ A B t) k =
      ∫ ξ, ∑ k ∈ range (m + 1), taylorCoeff (matZ A B t ξ) k ∂(stdGauss Λ) := by
  simp_rw [taylorCoeff_gaussMatZ A B t ht]
  refine (integral_finsetSum _ fun k _ => ?_).symm
  have h := (hasSum_gaussMatZ A B t ht 1)
  refine (integrable_matMajorant A B t (2 * ‖(1 : ℂ)‖ + 1)).mono'
    (continuous_taylorCoeff_matZ A B t k).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  have := norm_coeff_mul_pow_le A B t ht 1 ξ k
  rw [one_pow, mul_one] at this
  refine this.trans ?_
  have h0 : 0 ≤ matMajorant A B t (2 * ‖(1 : ℂ)‖ + 1) ξ := by unfold matMajorant; positivity
  exact mul_le_of_le_one_right h0 (pow_le_one₀ (by norm_num) (by norm_num))

/-! ### The Gaussian growth bound -/

lemma integral_exp_abs_gaussianReal_le (c : ℝ) :
    ∫ x, Real.exp (c * |x|) ∂(gaussianReal 0 1) ≤ 2 * Real.exp (c ^ 2 / 2) := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c)
  have hm : ∀ s : ℝ, ∫ x, Real.exp (s * x) ∂(gaussianReal 0 1) = Real.exp (s ^ 2 / 2) := by
    intro s
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) s
    rw [mgf] at h
    simp only [id] at h
    rw [h]; congr 1; push_cast; ring
  calc ∫ x, Real.exp (c * |x|) ∂(gaussianReal 0 1)
      ≤ ∫ x, (Real.exp (c * x) + Real.exp (-c * x)) ∂(gaussianReal 0 1) := by
        refine integral_mono (integrable_exp_abs_gaussianReal c) (h1.add h2) fun x => ?_
        rcases le_total 0 x with hx | hx
        · simp only; rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-c * x)]
        · simp only; rw [abs_of_nonpos hx, show c * -x = -c * x by ring]
          linarith [Real.exp_pos (c * x)]
    _ = 2 * Real.exp (c ^ 2 / 2) := by
        rw [integral_add h1 h2, hm, hm, neg_sq]; ring

/-- **Gaussian growth of `Z`** (matrix noise): `|Z(v)| ≤ C e^{c|v|²}` with
`C = N^n e^{Tα} 2^{|Λ|}` and `c = T² Σ_l β_l²/2` (`α`, `β_l` the entry sums of `|A|`, `|B_l|`). -/
theorem norm_gaussMatZ_le {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a)
    (v : ℂ) :
    ‖gaussMatZ A B t v‖ ≤
      ((N : ℝ) ^ n * Real.exp ((∑ a, t a) * entrySum A) * 2 ^ Fintype.card Λ) *
        Real.exp ((∑ a, t a) ^ 2 * (∑ l, entrySum (B l) ^ 2) / 2 * ‖v‖ ^ 2) := by
  set T := ∑ a, t a with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => ht a
  have hint := integrable_matMajorant A B t ‖v‖
  have e : ∀ ξ : Λ → ℝ, matMajorant A B t ‖v‖ ξ = (N : ℝ) ^ n * Real.exp (T * entrySum A) *
      ∏ l, Real.exp (T * ‖v‖ * entrySum (B l) * |ξ l|) := by
    intro ξ
    have h : T * (entrySum A + ‖v‖ * ∑ l, entrySum (B l) * |ξ l|) =
        T * entrySum A + ∑ l, T * ‖v‖ * entrySum (B l) * |ξ l| := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    unfold matMajorant
    rw [h, Real.exp_add, Real.exp_sum]
    ring
  have hI : ∫ ξ, matMajorant A B t ‖v‖ ξ ∂(stdGauss Λ) = (N : ℝ) ^ n * Real.exp (T * entrySum A) *
      ∏ l, ∫ x, Real.exp (T * ‖v‖ * entrySum (B l) * |x|) ∂(gaussianReal 0 1) := by
    simp_rw [e]
    rw [integral_const_mul, stdGauss,
      integral_fintype_prod_eq_prod (f := fun l (x : ℝ) => Real.exp (T * ‖v‖ * entrySum (B l) * |x|))]
  have hP : ∏ l, ∫ x, Real.exp (T * ‖v‖ * entrySum (B l) * |x|) ∂(gaussianReal 0 1) ≤
      ∏ l : Λ, (2 * Real.exp ((T * ‖v‖ * entrySum (B l)) ^ 2 / 2)) :=
    Finset.prod_le_prod₀ (fun l _ => integral_nonneg fun _ => (Real.exp_pos _).le)
      fun l _ => integral_exp_abs_gaussianReal_le _
  have hP' : ∏ l : Λ, (2 * Real.exp ((T * ‖v‖ * entrySum (B l)) ^ 2 / 2)) =
      2 ^ Fintype.card Λ * Real.exp (T ^ 2 * (∑ l, entrySum (B l) ^ 2) / 2 * ‖v‖ ^ 2) := by
    have hsum : ∀ T' : ℝ, ∑ l, (T' * ‖v‖ * entrySum (B l)) ^ 2 / 2 =
        T' ^ 2 * (∑ l, entrySum (B l) ^ 2) / 2 * ‖v‖ ^ 2 := by
      intro T'
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, hsum T]
  calc ‖gaussMatZ A B t v‖ ≤ ∫ ξ, ‖matZ A B t ξ v‖ ∂(stdGauss Λ) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, matMajorant A B t ‖v‖ ξ ∂(stdGauss Λ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint
          (Eventually.of_forall fun ξ => norm_matZ_le A B t ht ξ v)
    _ = (N : ℝ) ^ n * Real.exp (T * entrySum A) *
          ∏ l, ∫ x, Real.exp (T * ‖v‖ * entrySum (B l) * |x|) ∂(gaussianReal 0 1) := hI
    _ ≤ (N : ℝ) ^ n * Real.exp (T * entrySum A) *
          (2 ^ Fintype.card Λ * Real.exp (T ^ 2 * (∑ l, entrySum (B l) ^ 2) / 2 * ‖v‖ ^ 2)) := by
        rw [← hP']; gcongr
    _ = _ := by ring

end

end MellinAveraging.I4

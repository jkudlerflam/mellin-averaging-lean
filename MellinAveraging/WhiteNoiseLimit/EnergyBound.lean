import Mathlib
import MellinAveraging.SAO.Weyl
import MellinAveraging.WhiteNoiseLimit.ComplexCoupling

/-!
# The discrete energy bound (remainder of input I1)

The lattice version of `EdgeOperator.energy_bound_pruned`: if the site potential is
`U = Ū + ∇g` (a bounded part plus a discrete derivative, the lattice form of `V = V̄ + g'`) and
`H₀` dominates the discrete Dirichlet form, then summation by parts gives, for `|v| ≤ 2`,
`H₀ + v·diag(U) ≥ ½ H₀ - K` as quadratic forms with `K = 2B₁ + 8G` (`B₁ = sup|Ū|`,
`G = sup g²/b`). By Courant–Fischer (`SAO.eigenvalues_le_add`) the sorted eigenvalues are
ordered accordingly, hence `Tr e^{-t(H₀ + vU)} ≤ e^{tK} Tr e^{-tH₀/2}`, and with
`cauchy_truncation_of_real_bound` the Cauchy truncation of the thermal product holds with
`A = Π_a e^{t_a K} Tr e^{-t_a H₀/2}`.

* `trace_exp_eq_sum_eigenvalues₀`: `Tr e^M = Σ_k e^{λ_k(M)}` for symmetric `M`.
* **`trace_exp_le_of_quadForm`**: `xᵀMx ≤ xᵀM'x + C|x|²` for all `x` implies
  `Tr e^M ≤ e^C Tr e^{M'}`.
* `sum_sbp`: discrete summation by parts.
* **`energy_bound_discrete`**: `xᵀ(H₀ + v diag U)x ≥ ½ xᵀH₀x - (2B₁ + 8G)|x|²` for `|v| ≤ 2`.
* **`trace_exp_coupling_le_energy`**: `Tr e^{-t(H₀ + vU)} ≤ e^{t(2B₁+8G)} Tr e^{-tH₀/2}`.
* **`cauchy_truncation_of_energy`**: input I1 at the finite-dimensional level.
-/

open Matrix NormedSpace Finset
open scoped InnerProductSpace

namespace MellinAveraging.WhiteNoiseLimit

variable {N : ℕ}

/-! ### Traces of exponentials and the Loewner order -/

lemma trace_exp_eq_sum_eigenvalues {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    trace (exp M) = ∑ i, Real.exp (hM.eigenvalues i) := by
  have hspec := hM.spectral_theorem
  set u := hM.eigenvectorUnitary
  set U := Unitary.toUnits u
  have h1 : (u : Matrix (Fin N) (Fin N) ℝ) = (U : Matrix (Fin N) (Fin N) ℝ) := rfl
  have h2 : star (U : Matrix (Fin N) (Fin N) ℝ) =
      ((U⁻¹ : (Matrix (Fin N) (Fin N) ℝ)ˣ) : Matrix (Fin N) (Fin N) ℝ) := rfl
  rw [Unitary.conjStarAlgAut_apply, h1, h2] at hspec
  conv_lhs => rw [hspec]
  rw [Matrix.exp_units_conj, Matrix.trace_units_conj, Matrix.exp_diagonal, trace_diagonal]
  simp [Real.exp_eq_exp_ℝ]

/-- `Tr e^M = Σ_k e^{λ_k(M)}` with the sorted eigenvalues. -/
lemma trace_exp_eq_sum_eigenvalues₀ {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    trace (exp M) = ∑ k, Real.exp (hM.eigenvalues₀ k) := by
  rw [trace_exp_eq_sum_eigenvalues hM]
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun k => Real.exp (hM.eigenvalues₀ k))

lemma trace_exp_nonneg {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    0 ≤ trace (exp M) := by
  rw [trace_exp_eq_sum_eigenvalues hM]
  exact Finset.sum_nonneg fun i _ => (Real.exp_pos _).le

lemma inner_toEuclideanLin_eq (A : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, toEuclideanLin A x⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, mul_comm]

/-- **Loewner order and traces of exponentials**: if `xᵀMx ≤ xᵀM'x + C|x|²` for all `x`
(`M`, `M'` symmetric), then `Tr e^M ≤ e^C Tr e^{M'}`. -/
theorem trace_exp_le_of_quadForm {M M' : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (hM' : M'.IsHermitian) {C : ℝ}
    (h : ∀ x : Fin N → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ (M' *ᵥ x) + C * (x ⬝ᵥ x)) :
    trace (exp M) ≤ Real.exp C * trace (exp M') := by
  rw [trace_exp_eq_sum_eigenvalues₀ hM, trace_exp_eq_sum_eigenvalues₀ hM', Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk : hM.eigenvalues₀ k ≤ hM'.eigenvalues₀ k + C := by
    refine SAO.eigenvalues_le_add (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM)
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM') finrank_euclideanSpace (fun x => ?_) k
    simp only [RCLike.re_to_real]
    rw [inner_toEuclideanLin_eq, inner_toEuclideanLin_eq, EuclideanSpace.real_norm_sq_eq]
    have hxx : ∑ i, x i ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by simp [dotProduct, sq]
    rw [hxx]
    exact h x.ofLp
  rw [← Real.exp_add, add_comm C]
  exact Real.exp_le_exp.mpr hk

/-! ### Discrete summation by parts -/

/-- `Σ_{j ≤ n} (g_{j+1} - g_j) φ_j = g_{n+1} φ_n - g_0 φ_0 + Σ_{j<n} g_{j+1}(φ_j - φ_{j+1})`. -/
lemma sum_sbp (g φ : ℕ → ℝ) :
    ∀ n, ∑ j ∈ range (n + 1), (g (j + 1) - g j) * φ j =
      g (n + 1) * φ n - g 0 * φ 0 + ∑ j ∈ range n, g (j + 1) * (φ j - φ (j + 1))
  | 0 => by simp; ring
  | n + 1 => by
    rw [sum_range_succ, sum_sbp g φ n, sum_range_succ]
    ring

/-- Summation by parts with `φ_n = 0` (the Dirichlet end of the chain). -/
lemma sum_sbp' (g φ : ℕ → ℝ) (n : ℕ) (hφ : φ n = 0) :
    ∑ j ∈ range n, (g (j + 1) - g j) * φ j =
      -(g 0 * φ 0) + ∑ j ∈ range n, g (j + 1) * (φ j - φ (j + 1)) := by
  rcases n with _ | n
  · simp at hφ ⊢
    simp [hφ]
  · rw [sum_sbp g φ n, sum_range_succ _ n, hφ]
    ring

/-- AM–GM in the form used for the gradient term. -/
lemma amgm_grad {p q r b G : ℝ} (hb : 0 < b) (hG : p ^ 2 ≤ G * b) :
    p * q * r ≤ b / 4 * q ^ 2 + G * r ^ 2 := by
  have h1 : b * (p * q * r) ≤ b * (b / 4 * q ^ 2) + p ^ 2 * r ^ 2 := by
    nlinarith [sq_nonneg (b * q - 2 * p * r)]
  have h2 : p ^ 2 * r ^ 2 ≤ b * (G * r ^ 2) := by nlinarith [sq_nonneg r]
  have : b * (p * q * r) ≤ b * (b / 4 * q ^ 2 + G * r ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left this hb

/-- The extension of a vector on `Fin N` by zero to `ℕ` (`ψ_N = 0` is the Dirichlet end). -/
def extZ (ψ : Fin N → ℝ) (j : ℕ) : ℝ := if h : j < N then ψ ⟨j, h⟩ else 0

lemma extZ_coe (ψ : Fin N → ℝ) (i : Fin N) : extZ ψ i = ψ i := by
  simp [extZ, i.isLt]

lemma extZ_of_le (ψ : Fin N → ℝ) {j : ℕ} (hj : N ≤ j) : extZ ψ j = 0 := by
  simp [extZ, not_lt.mpr hj]

lemma sum_fin_eq_sum_range (F : ℕ → ℝ) : ∑ i : Fin N, F i = ∑ j ∈ range N, F j :=
  Fin.sum_univ_eq_sum_range F N

/-- The discrete Dirichlet form with bond weights `b`, including the bond from the last site to
the Dirichlet end `ψ_N = 0`. -/
def dirichletForm (b : ℕ → ℝ) (ψ : Fin N → ℝ) : ℝ :=
  ∑ j ∈ range N, b j * (extZ ψ j - extZ ψ (j + 1)) ^ 2

/-- **Summation by parts on the lattice.** Let `U_i = Ū_i + (g_{i+1} - g_i)` with `g_0 = 0`,
`|Ū_i| ≤ B₁ + W_i/16`, and on every bond `g_{j+1}² ≤ b_j (G + min(W_j, W_{j+1})/32)` for a
nonnegative confining potential `W` (zero beyond the chain). Then
`|Σ_i U_i ψ_i²| ≤ B₁|ψ|² + ¼ D_b(ψ) + 4G|ψ|² + (3/16) Σ_i W_i ψ_i²`. -/
theorem abs_potential_le (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) (W : Fin N → ℝ) (hW : ∀ i, 0 ≤ W i)
    (U Ubar : Fin N → ℝ) (g : ℕ → ℝ) (hg0 : g 0 = 0)
    (hU : ∀ i : Fin N, U i = Ubar i + (g (i + 1) - g i))
    {B₁ G : ℝ} (hB₁ : ∀ i, |Ubar i| ≤ B₁ + W i / 16) (hG0 : 0 ≤ G)
    (hG : ∀ j < N, g (j + 1) ^ 2 ≤ b j * (G + min (extZ W j) (extZ W (j + 1)) / 32))
    (ψ : Fin N → ℝ) :
    |∑ i, U i * ψ i ^ 2| ≤ B₁ * ∑ i, ψ i ^ 2 + dirichletForm b ψ / 4 + 4 * G * ∑ i, ψ i ^ 2 +
      3 * (∑ i, W i * ψ i ^ 2) / 16 := by
  have hsplit : ∑ i, U i * ψ i ^ 2 =
      ∑ i, Ubar i * ψ i ^ 2 + ∑ i : Fin N, (g (i + 1) - g i) * ψ i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hU]
    ring
  have hbar : |∑ i, Ubar i * ψ i ^ 2| ≤ B₁ * ∑ i, ψ i ^ 2 + (∑ i, W i * ψ i ^ 2) / 16 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ψ i))]
    have := mul_le_mul_of_nonneg_right (hB₁ i) (sq_nonneg (ψ i))
    linarith
  set φ : ℕ → ℝ := fun j => extZ ψ j ^ 2 with hφdef
  set ω : ℕ → ℝ := fun j => extZ W j with hωdef
  have hφN : φ N = 0 := by simp [hφdef, extZ_of_le ψ le_rfl]
  have hωN : ω N = 0 := by simp [hωdef, extZ_of_le W le_rfl]
  have hω0 : ∀ j, 0 ≤ ω j := fun j => by
    simp only [hωdef, extZ]
    split_ifs
    · exact hW _
    · exact le_rfl
  have hS : ∑ i, ψ i ^ 2 = ∑ j ∈ range N, φ j := by
    rw [← sum_fin_eq_sum_range]
    simp [hφdef, extZ_coe]
  have hWS : ∑ i, W i * ψ i ^ 2 = ∑ j ∈ range N, ω j * φ j := by
    rw [← sum_fin_eq_sum_range]
    simp [hφdef, hωdef, extZ_coe]
  have hgrad : |∑ i : Fin N, (g (i + 1) - g i) * ψ i ^ 2| ≤
      dirichletForm b ψ / 4 + 4 * G * ∑ i, ψ i ^ 2 + (∑ i, W i * ψ i ^ 2) / 8 := by
    have hconv : ∑ i : Fin N, (g (i + 1) - g i) * ψ i ^ 2 =
        ∑ j ∈ range N, (g (j + 1) - g j) * φ j := by
      rw [← sum_fin_eq_sum_range]
      simp [hφdef, extZ_coe]
    rw [hconv, sum_sbp' g φ N hφN, hg0, zero_mul, neg_zero, zero_add, hS, hWS]
    have hpt : ∀ j ∈ range N, |g (j + 1) * (φ j - φ (j + 1))| ≤
        b j / 4 * (extZ ψ j - extZ ψ (j + 1)) ^ 2 + 2 * G * (φ j + φ (j + 1)) +
          (ω j * φ j + ω (j + 1) * φ (j + 1)) / 16 := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have hfac : φ j - φ (j + 1) =
          (extZ ψ j - extZ ψ (j + 1)) * (extZ ψ j + extZ ψ (j + 1)) := by
        simp only [hφdef]; ring
      rw [hfac, abs_mul, abs_mul, ← mul_assoc]
      have hr : |extZ ψ j + extZ ψ (j + 1)| ^ 2 ≤ 2 * (φ j + φ (j + 1)) := by
        rw [sq_abs]
        simp only [hφdef]
        nlinarith [sq_nonneg (extZ ψ j - extZ ψ (j + 1))]
      set μ := min (ω j) (ω (j + 1)) with hμ
      have hμ0 : 0 ≤ μ := le_min (hω0 j) (hω0 (j + 1))
      have hgj : |g (j + 1)| ^ 2 ≤ (G + μ / 32) * b j := by
        rw [sq_abs, mul_comm]
        exact hG j hjN
      have h1 := amgm_grad (q := |extZ ψ j - extZ ψ (j + 1)|)
        (r := |extZ ψ j + extZ ψ (j + 1)|) (hb j) hgj
      rw [sq_abs] at h1
      have hφ0 : 0 ≤ φ j := by simp only [hφdef]; positivity
      have hφ1 : 0 ≤ φ (j + 1) := by simp only [hφdef]; positivity
      have hμa : μ * φ j ≤ ω j * φ j := mul_le_mul_of_nonneg_right (min_le_left _ _) hφ0
      have hμb : μ * φ (j + 1) ≤ ω (j + 1) * φ (j + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hφ1
      have h2 : (G + μ / 32) * |extZ ψ j + extZ ψ (j + 1)| ^ 2 ≤
          (G + μ / 32) * (2 * (φ j + φ (j + 1))) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      nlinarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have hD : ∑ j ∈ range N, b j / 4 * (extZ ψ j - extZ ψ (j + 1)) ^ 2 =
        dirichletForm b ψ / 4 := by
      simp only [dirichletForm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hshift : ∀ F : ℕ → ℝ, 0 ≤ F 0 → F N = 0 →
        ∑ j ∈ range N, F (j + 1) ≤ ∑ j ∈ range N, F j := by
      intro F h0 hN
      have := Finset.sum_range_succ' F N
      rw [Finset.sum_range_succ, hN, add_zero] at this
      linarith
    have hpair : ∑ j ∈ range N, (φ j + φ (j + 1)) ≤ 2 * ∑ j ∈ range N, φ j := by
      rw [Finset.sum_add_distrib, two_mul]
      have := hshift φ (by simp only [hφdef]; positivity) hφN
      linarith
    have hWpair : ∑ j ∈ range N, (ω j * φ j + ω (j + 1) * φ (j + 1)) ≤
        2 * ∑ j ∈ range N, ω j * φ j := by
      rw [Finset.sum_add_distrib, two_mul]
      have := hshift (fun j => ω j * φ j) (mul_nonneg (hω0 0) (by simp only [hφdef]; positivity))
        (by simp [hωN])
      linarith
    have : 2 * G * ∑ j ∈ range N, (φ j + φ (j + 1)) ≤ 4 * G * ∑ j ∈ range N, φ j := by
      nlinarith
    linarith
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

lemma quadForm_coupling (H₀ : Matrix (Fin N) (Fin N) ℝ) (U : Fin N → ℝ) (v : ℝ)
    (ψ : Fin N → ℝ) :
    ψ ⬝ᵥ ((H₀ + v • diagonal U) *ᵥ ψ) = ψ ⬝ᵥ (H₀ *ᵥ ψ) + v * ∑ i, U i * ψ i ^ 2 := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 2
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The hypotheses of the discrete energy bound: `H₀` dominates the Dirichlet form plus a
nonnegative confining potential `W`, and the site potential is `U = Ū + ∇g` with `g_0 = 0`,
`|Ū_i| ≤ B₁ + W_i/16` and `g_{j+1}² ≤ b_j (G + min(W_j, W_{j+1})/32)` on every bond. -/
structure EnergyHyp (H₀ : Matrix (Fin N) (Fin N) ℝ) (U : Fin N → ℝ) (B₁ G : ℝ) : Prop where
  exists_data : ∃ (b : ℕ → ℝ) (W Ubar : Fin N → ℝ) (g : ℕ → ℝ), (∀ j, 0 < b j) ∧ (∀ i, 0 ≤ W i) ∧
    (∀ ψ : Fin N → ℝ, dirichletForm b ψ + ∑ i, W i * ψ i ^ 2 ≤ ψ ⬝ᵥ (H₀ *ᵥ ψ)) ∧
    g 0 = 0 ∧ (∀ i : Fin N, U i = Ubar i + (g (i + 1) - g i)) ∧ (∀ i, |Ubar i| ≤ B₁ + W i / 16) ∧
    (∀ j < N, g (j + 1) ^ 2 ≤ b j * (G + min (extZ W j) (extZ W (j + 1)) / 32))
  G_nonneg : 0 ≤ G

/-- **The discrete energy bound**: `xᵀ(H₀ + v diag U)x ≥ ½ xᵀH₀x - (2B₁ + 8G)|x|²` for
`|v| ≤ 2`. -/
theorem energy_bound_discrete {H₀ : Matrix (Fin N) (Fin N) ℝ} {U : Fin N → ℝ} {B₁ G : ℝ}
    (hE : EnergyHyp H₀ U B₁ G) {v : ℝ} (hv : |v| ≤ 2) (ψ : Fin N → ℝ) :
    (1 / 2 : ℝ) * (ψ ⬝ᵥ (H₀ *ᵥ ψ)) - (2 * B₁ + 8 * G) * (ψ ⬝ᵥ ψ) ≤
      ψ ⬝ᵥ ((H₀ + v • diagonal U) *ᵥ ψ) := by
  obtain ⟨⟨b, W, Ubar, g, hb, hW, hH, hg0, hU, hB₁, hG⟩, hG0⟩ := hE
  rw [quadForm_coupling]
  have hpot := abs_potential_le b hb W hW U Ubar g hg0 hU hB₁ hG0 hG ψ
  have hS : ψ ⬝ᵥ ψ = ∑ i, ψ i ^ 2 := by simp [dotProduct, sq]
  have hD := hH ψ
  have hS0 : 0 ≤ ∑ i, ψ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hWS0 : 0 ≤ ∑ i, W i * ψ i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hW i) (sq_nonneg _)
  have hvU : |v * ∑ i, U i * ψ i ^ 2| ≤ 2 * (B₁ * ∑ i, ψ i ^ 2 + dirichletForm b ψ / 4 +
      4 * G * ∑ i, ψ i ^ 2 + 3 * (∑ i, W i * ψ i ^ 2) / 16) := by
    rw [abs_mul]
    exact mul_le_mul hv hpot (abs_nonneg _) (by norm_num)
  have := neg_abs_le (v * ∑ i, U i * ψ i ^ 2)
  rw [hS]
  nlinarith

lemma isHermitian_coupling {H₀ : Matrix (Fin N) (Fin N) ℝ} (hH : H₀.IsHermitian)
    (U : Fin N → ℝ) (s v : ℝ) : (s • (H₀ + v • diagonal U)).IsHermitian := by
  have hD : (diagonal U).IsHermitian := isHermitian_diagonal U
  exact (hH.add (hD.smul (IsSelfAdjoint.all v))).smul (IsSelfAdjoint.all s)

/-- **Thermal traces under the energy bound**: `Tr e^{-t(H₀ + vU)} ≤ e^{t(2B₁+8G)} Tr e^{-tH₀/2}`
for `|v| ≤ 2` and `t ≥ 0`. -/
theorem trace_exp_coupling_le_energy {H₀ : Matrix (Fin N) (Fin N) ℝ} (hHs : H₀.IsHermitian)
    {U : Fin N → ℝ} {B₁ G : ℝ} (hE : EnergyHyp H₀ U B₁ G) {v : ℝ} (hv : |v| ≤ 2) {t : ℝ}
    (ht : 0 ≤ t) :
    trace (exp ((-t) • (H₀ + v • diagonal U))) ≤
      Real.exp (t * (2 * B₁ + 8 * G)) * trace (exp ((-(t / 2)) • H₀)) := by
  have hM := isHermitian_coupling hHs U (-t) v
  have hM' : ((-(t / 2)) • H₀).IsHermitian := hHs.smul (IsSelfAdjoint.all _)
  refine trace_exp_le_of_quadForm hM hM' fun x => ?_
  have h := energy_bound_discrete hE hv x
  rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  nlinarith

/-- **Input I1 at the finite-dimensional level**: under the energy-bound hypotheses the entire
function `𝔷(z) = Π_a Tr e^{-t_a(H₀ + zU)}` satisfies the Cauchy truncation
`|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ A 2^{-m}` with `A = Π_a e^{t_a(2B₁+8G)} Tr e^{-t_a H₀/2}`. -/
theorem cauchy_truncation_of_energy {n : ℕ} {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hHs : H₀.IsHermitian) (hoff : ∀ j k, j ≠ k → H₀ j k ≤ 0) {U : Fin N → ℝ} {B₁ G : ℝ}
    (hE : EnergyHyp H₀ U B₁ G) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) (m : ℕ) :
    ‖thermalZ H₀ U t 1 - ∑ k ∈ Finset.range (m + 1),
        PrimeNoise.taylorCoeff (thermalZ H₀ U t) k‖ ≤
      (∏ a, Real.exp (t a * (2 * B₁ + 8 * G)) * trace (exp ((-(t a / 2)) • H₀))) / 2 ^ m := by
  refine cauchy_truncation_of_real_bound H₀ hoff U t ht (fun v hv => ?_) m
  refine Finset.prod_le_prod₀ (fun a _ => trace_exp_nonneg (isHermitian_coupling hHs U _ v))
    fun a _ => ?_
  exact trace_exp_coupling_le_energy hHs hE hv (ht a)

/-! ### The decomposition `U = Ū + ∇g` from bounded window sums (the lattice pruning) -/

/-- The forward window average `Ū_i = (1/w) Σ_{s<w} U_{i+s}`. -/
noncomputable def windowAvg (U : ℕ → ℝ) (w : ℕ) (i : ℕ) : ℝ :=
  (w : ℝ)⁻¹ * ∑ s ∈ range w, U (i + s)

/-- `g_i = Σ_{l<i} (U_l - Ū_l)`. -/
noncomputable def windowPrim (U : ℕ → ℝ) (w : ℕ) (i : ℕ) : ℝ :=
  ∑ l ∈ range i, (U l - windowAvg U w l)

lemma windowPrim_succ (U : ℕ → ℝ) (w i : ℕ) :
    U i = windowAvg U w i + (windowPrim U w (i + 1) - windowPrim U w i) := by
  simp only [windowPrim, sum_range_succ]
  ring

/-- **Lattice pruning gives the decomposition**: if every window sum of length `≤ w` is at most
`S`, then `|Ū| ≤ S/w` and `|g| ≤ 2S` (and `g_0 = 0`). -/
theorem windowPrim_bound (U : ℕ → ℝ) {w : ℕ} (hw : 0 < w) {S : ℝ}
    (hS : ∀ a s, s ≤ w → |∑ l ∈ range s, U (a + l)| ≤ S) :
    (∀ i, |windowAvg U w i| ≤ S / w) ∧ windowPrim U w 0 = 0 ∧ ∀ i, |windowPrim U w i| ≤ 2 * S := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  refine ⟨fun i => ?_, by simp [windowPrim], fun i => ?_⟩
  · rw [windowAvg, abs_mul, abs_inv, abs_of_pos hw', inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hS i w le_rfl) hw'.le
  · -- `g_i = (1/w) Σ_{s<w} (Σ_{l<s} U_l - Σ_{l<s} U_{i+l})`
    have hshift : ∀ s, ∑ l ∈ range i, U (l + s) =
        ∑ l ∈ range i, U l + ∑ l ∈ range s, U (i + l) - ∑ l ∈ range s, U l := by
      intro s
      have h1 := Finset.sum_range_add U i s
      have h2 := Finset.sum_range_add U s i
      rw [add_comm s i] at h2
      have h3 : ∑ l ∈ range i, U (s + l) = ∑ l ∈ range i, U (l + s) :=
        Finset.sum_congr rfl fun l _ => by rw [add_comm]
      linarith
    have hg : windowPrim U w i = (w : ℝ)⁻¹ *
        ∑ s ∈ range w, (∑ l ∈ range s, U l - ∑ l ∈ range s, U (i + l)) := by
      simp only [windowPrim, windowAvg, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := range i) (t := range w)]
      simp only [hshift, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp
      ring
    rw [hg, abs_mul, abs_inv, abs_of_pos hw']
    have hb : |∑ s ∈ range w, (∑ l ∈ range s, U l - ∑ l ∈ range s, U (i + l))| ≤ w * (2 * S) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ s ∈ range w, |∑ l ∈ range s, U l - ∑ l ∈ range s, U (i + l)| ≤ 2 * S := by
        intro s hs
        have hsw : s ≤ w := (Finset.mem_range.mp hs).le
        have e1 := hS 0 s hsw
        simp only [zero_add] at e1
        have e2 := hS i s hsw
        exact (abs_sub _ _).trans (by linarith)
      refine (Finset.sum_le_sum this).trans ?_
      simp
    rw [inv_mul_le_iff₀ hw']
    exact hb

end MellinAveraging.WhiteNoiseLimit

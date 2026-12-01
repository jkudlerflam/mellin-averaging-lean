import MellinAveraging.GUE.Vandermonde
import MellinAveraging.Hermite.Kernel

/-!
# The GUE eigenvalue density is determinantal with the Hermite kernel

Paper conventions (`dH ∝ e^{-Tr H²/2}`, `⟨|G_ij|²⟩ = 1`): the eigenvalue density is
`p_N(x) = Z_N⁻¹ ∏_{i<j} (x_j - x_i)² e^{-∑ x_i²/2}` (`gueDensity`), and the Hermite functions are
`φ_j(X) = He_j(X) e^{-X²/4} / ((2π)^{1/4} √(j!))` (`gueFun`).

The joint eigenvalue density itself (Weyl integration formula) is not derived here: `gueDensity`
is the paper's formula. Proved from it:

* `integral_gueFun_mul`: orthonormality of the `φ_j`, from the orthonormality of the physicists'
  Hermite functions `ψ_j` of `MellinAveraging/Hermite/Functions.lean` (`φ_j(X) = 2^{-1/4} ψ_j(X/√2)`).
* `gueDensity_eq_detDensity`: `p_N(x) = det[φ_a(x_b)]² / N!` (Vandermonde determinant of the monic
  `He_j`).
* `integral_gueDensity`: the normalization `∫ p_N = 1`, i.e. Mehta's integral
  `∫ ∏_{i<j}(x_j - x_i)² e^{-∑ x_i²/2} = N! (2π)^{N/2} ∏_{n<N} n!`.
* `gue_correlation`, `gue_density_one_point`: `ρ_k(y) = det[K_N(y_i, y_j)]_{k×k}` and
  `ρ_1(s) = K_N(s,s)`, with `K_N(X,Y) = ∑_{j<N} φ_j(X) φ_j(Y)` (`gueKernel`).
* `gueKernel_eq_hermiteKernel`: `K_N(X,Y) = 2^{-1/2} K^ψ_N(X/√2, Y/√2)`.
-/

open MeasureTheory Matrix Finset Real Polynomial
open MellinAveraging.Hermite

namespace MellinAveraging.GUE

noncomputable section

/-- The normalization constant of `gueFun n`: `(2π)^{1/4} √(n!)`. -/
def gueConst (n : ℕ) : ℝ := √(√(2 * π) * (n.factorial : ℝ))

lemma gueConst_pos (n : ℕ) : 0 < gueConst n := by
  unfold gueConst
  have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  positivity

lemma gueConst_sq (n : ℕ) : gueConst n ^ 2 = √(2 * π) * (n.factorial : ℝ) := by
  unfold gueConst
  rw [Real.sq_sqrt]
  have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- The GUE-normalized Hermite functions of the paper,
`φ_n(X) = He_n(X) e^{-X²/4} / ((2π)^{1/4} √(n!))`, orthonormal in `L²(ℝ, dX)`. -/
def gueFun (n : ℕ) (X : ℝ) : ℝ := (gueConst n)⁻¹ * He n X * Real.exp (-(X ^ 2) / 4)

/-- `φ_n(X) = 2^{-1/4} ψ_n(X/√2)` in terms of the physicists' Hermite functions `ψ_n`. -/
lemma gueFun_eq_hermiteFun (n : ℕ) (X : ℝ) :
    gueFun n X = (√(√2))⁻¹ * hermiteFun n (X / √2) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold gueFun hermiteFun hfConst gueConst
  have e1 : √2 * (X / √2) = X := by field_simp
  have e2 : -((X / √2) ^ 2) / 2 = -(X ^ 2) / 4 := by
    rw [div_pow, h2sq]
    ring
  rw [e1, e2]
  have e3 : √(√(2 * π) * (n.factorial : ℝ)) = √(√2) * √(√π * (n.factorial : ℝ)) := by
    rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← mul_assoc,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [e3, mul_inv]
  ring

/-- Orthonormality of the GUE-normalized Hermite functions. -/
theorem integral_gueFun_mul (m n : ℕ) :
    ∫ X, gueFun m X * gueFun n X = if m = n then 1 else 0 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : (√(√(2 : ℝ)))⁻¹ * (√(√2))⁻¹ = (√2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h2.le]
  simp_rw [gueFun_eq_hermiteFun]
  have : ∀ X : ℝ, (√(√(2 : ℝ)))⁻¹ * hermiteFun m (X / √2) * ((√(√2))⁻¹ * hermiteFun n (X / √2))
      = (√2)⁻¹ * (fun x => hermiteFun m x * hermiteFun n x) (X / √2) := by
    intro X
    rw [← h22]
    ring
  simp_rw [this]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => hermiteFun m x * hermiteFun n x),
    integral_hermiteFun_mul, abs_of_pos h2, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h2.ne',
    one_mul]

lemma integrable_gueFun_mul (m n : ℕ) :
    Integrable (fun X => gueFun m X * gueFun n X) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  simp_rw [gueFun_eq_hermiteFun]
  have := ((integrable_hermiteFun_mul m n).comp_div h2.ne').const_mul ((√(√(2 : ℝ)))⁻¹ ^ 2)
  refine this.congr (Filter.Eventually.of_forall fun X => ?_)
  simp only
  ring

/-- The GUE kernel of the paper, `K_N(X,Y) = ∑_{j<N} φ_j(X) φ_j(Y)`. -/
def gueKernel (N : ℕ) (X Y : ℝ) : ℝ := ∑ n ∈ range N, gueFun n X * gueFun n Y

/-- In terms of the physicists' Hermite kernel: `K_N(X,Y) = 2^{-1/2} K^ψ_N(X/√2, Y/√2)`. -/
lemma gueKernel_eq_hermiteKernel (N : ℕ) (X Y : ℝ) :
    gueKernel N X Y = (√2)⁻¹ * hermiteKernel N (X / √2) (Y / √2) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : (√(√(2 : ℝ)))⁻¹ * (√(√2))⁻¹ = (√2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h2.le]
  unfold gueKernel hermiteKernel
  rw [Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [gueFun_eq_hermiteFun, gueFun_eq_hermiteFun, ← h22]
  ring

/-! ### The GUE joint eigenvalue density -/

/-- The Vandermonde product `Δ(x) = ∏_{i<j} (x_j - x_i)`. -/
def vandermondeProd {N : ℕ} (x : Fin N → ℝ) : ℝ := ∏ i : Fin N, ∏ j ∈ Ioi i, (x j - x i)

/-- The normalization `Z_N = N! (2π)^{N/2} ∏_{n<N} n!` of the GUE eigenvalue density. -/
def gueNorm (N : ℕ) : ℝ :=
  (N.factorial : ℝ) * √(2 * π) ^ N * ∏ n ∈ range N, (n.factorial : ℝ)

lemma gueNorm_pos (N : ℕ) : 0 < gueNorm N := by
  unfold gueNorm
  have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have : 0 < ∏ n ∈ range N, (n.factorial : ℝ) :=
    Finset.prod_pos fun n _ => by exact_mod_cast n.factorial_pos
  have : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  positivity

/-- The joint density of the eigenvalues of an `N × N` GUE matrix in the paper's normalization
(`dH ∝ e^{-Tr H²/2}`, `⟨G_ii²⟩ = ⟨|G_ij|²⟩ = 1`), with respect to Lebesgue measure on `ℝ^N`:
`p_N(x) = Z_N⁻¹ ∏_{i<j} (x_j - x_i)² e^{-∑ x_i²/2}`. -/
def gueDensity (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  vandermondeProd x ^ 2 * Real.exp (-(∑ i, x i ^ 2) / 2) / gueNorm N

lemma gueDensity_nonneg (N : ℕ) (x : Fin N → ℝ) : 0 ≤ gueDensity N x := by
  unfold gueDensity
  have := gueNorm_pos N
  positivity

/-- `det[He_a(x_b)] = Δ(x)`, since the `He_a` are monic of degree `a`. -/
lemma det_He {N : ℕ} (x : Fin N → ℝ) :
    (Matrix.of fun a b : Fin N => He a (x b)).det = vandermondeProd x := by
  rw [vandermondeProd, ← det_vandermonde,
    det_eval_matrixOfPolynomials_eq_det_vandermonde x
      (fun j => (hermite (j : ℕ)).map (Int.castRingHom ℝ))
      (fun i => by rw [(hermite_monic _).natDegree_map, natDegree_hermite])
      (fun i => (hermite_monic _).map _),
    ← det_transpose]
  congr 1
  ext a b
  simp [He_eq_eval]

/-- `det[φ_a(x_b)] = (∏_a (2π)^{-1/4} (a!)^{-1/2}) e^{-∑ x_b²/4} Δ(x)`. -/
lemma det_gueFun {N : ℕ} (x : Fin N → ℝ) :
    (Matrix.of fun a b : Fin N => gueFun a (x b)).det
      = (∏ a : Fin N, (gueConst a)⁻¹) *
        ((∏ b : Fin N, Real.exp (-(x b ^ 2) / 4)) * vandermondeProd x) := by
  have : (Matrix.of fun a b : Fin N => gueFun a (x b))
      = Matrix.of fun a b : Fin N => (gueConst a)⁻¹ *
          (Matrix.of fun a b : Fin N => Real.exp (-(x b ^ 2) / 4) *
            (Matrix.of fun a b : Fin N => He a (x b)) a b) a b := by
    ext a b
    simp only [of_apply, gueFun]
    ring
  rw [this, det_mul_column, det_mul_row, det_He]

/-- **The GUE eigenvalue density is the determinantal density of the Hermite functions**:
`p_N(x) = det[φ_a(x_b)]² / N!`. -/
theorem gueDensity_eq_detDensity (N : ℕ) (x : Fin N → ℝ) :
    gueDensity N x = detDensity (fun a : Fin N => gueFun a) x := by
  unfold detDensity gueDensity gueNorm
  rw [det_gueFun, Fintype.card_fin]
  have hv : (∏ a : Fin N, (gueConst a)⁻¹) ^ 2
      = (√(2 * π) ^ N * ∏ n ∈ range N, (n.factorial : ℝ))⁻¹ := by
    rw [← Finset.prod_pow]
    simp_rw [inv_pow, gueConst_sq]
    rw [Finset.prod_inv_distrib,
      Fin.prod_univ_eq_prod_range (fun n => √(2 * π) * (n.factorial : ℝ)) N,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hw : (∏ b : Fin N, Real.exp (-(x b ^ 2) / 4)) ^ 2
      = Real.exp (-(∑ i, x i ^ 2) / 2) := by
    have hb : ∀ b, Real.exp (-(x b ^ 2) / 4) ^ 2 = Real.exp (-(x b ^ 2) / 2) := fun b => by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [← Finset.prod_pow]
    simp_rw [hb]
    rw [← Real.exp_sum]
    congr 1
    simp only [neg_div, Finset.sum_neg_distrib, Finset.sum_div]
  rw [mul_pow, mul_pow, hv, hw]
  have h1 : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < ∏ n ∈ range N, (n.factorial : ℝ) :=
    Finset.prod_pos fun n _ => by exact_mod_cast n.factorial_pos
  have h3 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  field_simp

/-- The GUE eigenvalue density is normalized: `∫ p_N = 1`. Equivalently,
`∫ ∏_{i<j}(x_j - x_i)² e^{-∑ x_i²/2} d^N x = N! (2π)^{N/2} ∏_{n<N} n!`. -/
theorem integral_gueDensity (N : ℕ) : ∫ x, gueDensity N x = 1 := by
  simp_rw [gueDensity_eq_detDensity]
  exact integral_detDensity (μ := volume) _ (fun a b => integrable_gueFun_mul a b)
    (fun a b => by rw [integral_gueFun_mul]; simp [Fin.val_inj])

/-- Reindexing the functions and the variables of a determinantal density together. -/
lemma detDensity_reindex {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {α : Type*} (e : X ≃ Y) (φ : Y → α → ℝ) (w : Y → α) :
    detDensity (fun a => φ (e a)) (w ∘ e) = detDensity φ w := by
  unfold detDensity
  rw [Fintype.card_congr e]
  congr 2
  rw [← det_reindex_self e.symm (Matrix.of fun a b => φ a (w b))]
  congr 1

/-- **GUE correlation functions.** For `N = k + m`, the `k`-point correlation function of the GUE
eigenvalues, `ρ_k(y) = N!/(N-k)! ∫ p_N(y, z) d^{N-k} z`, is the `k × k` determinant of the
Hermite kernel `K_N(X,Y) = ∑_{j<N} φ_j(X) φ_j(Y)`. -/
theorem gue_correlation (k m : ℕ) (y : Fin k → ℝ) :
    ((k + m).factorial / m.factorial : ℝ) * ∫ z : Fin m → ℝ, gueDensity (k + m) (Fin.append y z)
      = (Matrix.of fun i j => gueKernel (k + m) (y i) (y j)).det := by
  set e : Fin k ⊕ Fin m ≃ Fin (k + m) := finSumFinEquiv with he
  set ψ : Fin k ⊕ Fin m → ℝ → ℝ := fun a => gueFun (e a) with hψ
  have horth : ∀ a b, ∫ x, ψ a x * ψ b x = if a = b then 1 else 0 := by
    intro a b
    rw [hψ, integral_gueFun_mul]
    simp [Fin.val_inj, e.injective.eq_iff]
  have key := correlation_eq_det_kernel (μ := volume) ψ
    (fun a b => integrable_gueFun_mul _ _) horth y
  unfold correlation at key
  have hdens : ∀ z : Fin m → ℝ, detDensity ψ (Sum.elim y z) = gueDensity (k + m) (Fin.append y z) := by
    intro z
    have hz : Sum.elim y z = Fin.append y z ∘ e := by
      funext b
      rcases b with i | j
      · simp [he, Fin.append_left]
      · simp [he, Fin.append_right]
    rw [gueDensity_eq_detDensity, hz, hψ]
    exact detDensity_reindex e (fun n : Fin (k + m) => gueFun n) (Fin.append y z)
  have hker : ∀ s t, kernel ψ ψ s t = gueKernel (k + m) s t := by
    intro s t
    unfold kernel gueKernel
    rw [hψ]
    simp only
    rw [Equiv.sum_comp e (fun n : Fin (k + m) => gueFun n s * gueFun n t),
      Fin.sum_univ_eq_sum_range (fun n => gueFun n s * gueFun n t)]
  simp only [hdens, hker, Fintype.card_sum, Fintype.card_fin] at key
  exact key

/-- **GUE eigenvalue density** (one-point function): `ρ_1(s) = K_N(s,s)`. -/
theorem gue_density_one_point (m : ℕ) (s : ℝ) :
    ((1 + m).factorial / m.factorial : ℝ) *
        ∫ z : Fin m → ℝ, gueDensity (1 + m) (Fin.append (fun _ => s) z)
      = gueKernel (1 + m) s s := by
  rw [gue_correlation, det_unique]
  rfl

end

end MellinAveraging.GUE

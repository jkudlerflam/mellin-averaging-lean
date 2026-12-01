import Mathlib

/-!
# Jacobi matrices: Krylov vectors, moments, and the Vandermonde identity

A Jacobi matrix `T` of size `n+1` has diagonal `a_0, …, a_n` and off-diagonal
`b_0, …, b_{n-1}` (`b_k` sits at positions `(k, k+1)` and `(k+1, k)`).

Main results:
* `kry a b k = T^k e_0`, supported on indices `≤ k`, with top entry `b_0 ⋯ b_{k-1}`;
* `(T^(p+q))₀₀ = ⟨T^p e_0, T^q e_0⟩`;
* `eigvec_recursion`: an eigenvector `v` (eigenvalue `μ`) satisfies
  `(b_0 ⋯ b_{k-1}) v_k = Q_k(μ) v_0` with `Q_k` monic of degree `k`;
* `vandermonde_identity` (Dumitriu–Edelman): if `T U = U diag(λ)` with `U` orthogonal, then
  `∏_{i<j} (λ_j - λ_i)² · ∏_i U_{0i}² = ∏_{j<n} b_j^{2(n-j)}`.
  (With Dumitriu–Edelman's bottom-up labelling `b'_i = b_{n-i}` this reads
  `Δ(λ)² ∏ q_i² = ∏_{i=1}^{n} b'_i^{2i}`.)
-/

open Matrix Finset Polynomial

namespace MellinAveraging.TridiagJacobian

noncomputable section

/-! ### Zero extension -/

/-- Zero-extension of a `Fin m`-indexed vector to `ℕ`. -/
def ext0 {m : ℕ} (v : Fin m → ℝ) (k : ℕ) : ℝ := if h : k < m then v ⟨k, h⟩ else 0

lemma ext0_of_lt {m : ℕ} (v : Fin m → ℝ) {k : ℕ} (h : k < m) : ext0 v k = v ⟨k, h⟩ := dif_pos h

lemma ext0_of_le {m : ℕ} (v : Fin m → ℝ) {k : ℕ} (h : m ≤ k) : ext0 v k = 0 :=
  dif_neg (not_lt.2 h)

@[simp] lemma ext0_fin {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : ext0 v i = v i := by
  simp [ext0]

lemma ext0_add {m : ℕ} (v w : Fin m → ℝ) (k : ℕ) : ext0 (v + w) k = ext0 v k + ext0 w k := by
  unfold ext0; split_ifs <;> simp

lemma ext0_smul {m : ℕ} (t : ℝ) (v : Fin m → ℝ) (k : ℕ) : ext0 (t • v) k = t * ext0 v k := by
  unfold ext0; split_ifs <;> simp

@[simp] lemma ext0_zero {m : ℕ} (k : ℕ) : ext0 (0 : Fin m → ℝ) k = 0 := by
  unfold ext0; split_ifs <;> simp

lemma ext0_single {m : ℕ} (i : Fin m) (t : ℝ) (k : ℕ) :
    ext0 (Pi.single i t) k = if k = i then t else 0 := by
  unfold ext0
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [Pi.single_apply, if_neg]; intro h; exact h2 (by rw [← h])
  · exact absurd (h2 ▸ i.isLt) h1
  · rfl

/-- A vector is determined by its zero extension. -/
lemma funext_ext0 {m : ℕ} {v w : Fin m → ℝ} (h : ∀ k, ext0 v k = ext0 w k) : v = w := by
  funext i; simpa using h i

/-- Sum over `Fin m` of a function concentrated at the natural number `k`. -/
lemma sum_fin_ite_eq (m k : ℕ) (f : ℕ → ℝ) (hf : m ≤ k → f k = 0) :
    (∑ j : Fin m, if (j : ℕ) = k then f j else 0) = f k := by
  rcases lt_or_ge k m with h | h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro hj'; exact hj (Fin.ext hj')
    · simp
  · rw [hf h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    have := j.isLt; omega

/-! ### The Jacobi matrix -/

variable {n : ℕ}

/-- The Jacobi matrix with diagonal `a_0, …, a_n` and off-diagonal `b_0, …, b_{n-1}`. -/
def jacobi (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    (if i = j then a i else 0) + (if (j : ℕ) = i + 1 then ext0 b i else 0)
      + (if (i : ℕ) = j + 1 then ext0 b j else 0)

lemma jacobi_transpose (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    (jacobi a b)ᵀ = jacobi a b := by
  ext i j
  simp only [transpose_apply, jacobi, of_apply]
  by_cases h : i = j
  · subst h; ring
  · rw [if_neg (Ne.symm h), if_neg h]; ring

lemma jacobi_isSymm (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) : (jacobi a b).IsSymm :=
  jacobi_transpose a b

lemma jacobi_add (a a' : Fin (n + 1) → ℝ) (b b' : Fin n → ℝ) :
    jacobi (a + a') (b + b') = jacobi a b + jacobi a' b' := by
  ext i j
  simp only [jacobi, of_apply, Matrix.add_apply, Pi.add_apply, ext0_add]
  split_ifs <;> ring

lemma jacobi_smul (t : ℝ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    jacobi (t • a) (t • b) = t • jacobi a b := by
  ext i j
  simp only [jacobi, of_apply, Matrix.smul_apply, Pi.smul_apply, ext0_smul, smul_eq_mul]
  split_ifs <;> ring

/-- The action of a Jacobi matrix, in zero-extended coordinates (valid at every `m : ℕ`). -/
lemma ext0_jacobi_mulVec (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (v : Fin (n + 1) → ℝ) (m : ℕ) :
    ext0 (jacobi a b *ᵥ v) m = ext0 a m * ext0 v m + ext0 b m * ext0 v (m + 1)
      + (if m = 0 then 0 else ext0 b (m - 1) * ext0 v (m - 1)) := by
  rcases lt_or_ge m (n + 1) with hm | hm
  · rw [ext0_of_lt _ hm]
    simp only [mulVec, dotProduct, jacobi, of_apply, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ j : Fin (n + 1), (if (⟨m, hm⟩ : Fin (n + 1)) = j then a ⟨m, hm⟩ else 0) * v j)
        = ext0 a m * ext0 v m := by
      rw [ext0_of_lt _ hm, ext0_of_lt _ hm]
      simp [ite_mul]
    have h2 : (∑ j : Fin (n + 1),
        (if (j : ℕ) = (⟨m, hm⟩ : Fin (n + 1)) + 1 then ext0 b (⟨m, hm⟩ : Fin (n + 1)) else 0) * v j)
        = ext0 b m * ext0 v (m + 1) := by
      simp only [ite_mul, zero_mul]
      have := sum_fin_ite_eq (n + 1) (m + 1) (fun k => ext0 b m * ext0 v k)
        (fun h => by simp [ext0_of_le v h])
      simpa using this
    have h3 : (∑ j : Fin (n + 1),
        (if ((⟨m, hm⟩ : Fin (n + 1)) : ℕ) = j + 1 then ext0 b j else 0) * v j)
        = if m = 0 then 0 else ext0 b (m - 1) * ext0 v (m - 1) := by
      simp only [ite_mul, zero_mul]
      split_ifs with h0
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        intro h
        have : ((⟨m, hm⟩ : Fin (n + 1)) : ℕ) = m := rfl
        omega
      · have := sum_fin_ite_eq (n + 1) (m - 1) (fun k => ext0 b k * ext0 v k)
          (fun h => by simp [ext0_of_le v h])
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e : (m = (j : ℕ) + 1) ↔ ((j : ℕ) = m - 1) := by omega
        simp only [e]
        split_ifs <;> simp
    rw [h1, h2, h3]
  · rw [ext0_of_le _ hm, ext0_of_le a hm, ext0_of_le b (by omega), if_neg (by omega),
      ext0_of_le b (by omega)]
    ring

/-! ### Krylov vectors `T^k e_0` -/

/-- The Krylov vectors `T^k e_0`. -/
def kry (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) : ℕ → Fin (n + 1) → ℝ
  | 0 => Pi.single 0 1
  | k + 1 => jacobi a b *ᵥ kry a b k

lemma kry_succ (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (k : ℕ) :
    kry a b (k + 1) = jacobi a b *ᵥ kry a b k := rfl

lemma kry_eq_pow (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (k : ℕ) :
    kry a b k = (jacobi a b ^ k) *ᵥ Pi.single 0 1 := by
  induction k with
  | zero => rw [pow_zero, one_mulVec]; rfl
  | succ k ih => rw [kry_succ, ih, mulVec_mulVec, ← pow_succ']

lemma ext0_kry_zero (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (m : ℕ) :
    ext0 (kry a b 0) m = if m = 0 then 1 else 0 := by
  simp only [kry]
  rw [ext0_single]
  by_cases h : m = 0 <;> simp [h]

/-- `T^k e_0` is supported on indices `≤ k`. -/
lemma ext0_kry_of_lt (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) {k m : ℕ} (h : k < m) :
    ext0 (kry a b k) m = 0 := by
  induction k generalizing m with
  | zero => rw [ext0_kry_zero, if_neg (by omega)]
  | succ k ih =>
    rw [kry_succ, ext0_jacobi_mulVec, ih (by omega), ih (by omega), if_neg (by omega),
      ih (by omega)]
    ring

/-- The top entry of `T^k e_0` is `b_0 ⋯ b_{k-1}`. -/
lemma ext0_kry_self (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (k : ℕ) :
    ext0 (kry a b k) k = ∏ j ∈ range k, ext0 b j := by
  induction k with
  | zero => simp [ext0_kry_zero]
  | succ k ih =>
    rw [kry_succ, ext0_jacobi_mulVec, ext0_kry_of_lt a b (by omega : k < k + 1),
      ext0_kry_of_lt a b (by omega : k < k + 1 + 1), if_neg (by omega),
      Nat.add_sub_cancel, ih, prod_range_succ]
    ring

lemma kry_apply_zero_eq (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (r : ℕ) :
    kry a b r 0 = (jacobi a b ^ r) 0 0 := by
  rw [kry_eq_pow]
  simp [mulVec, dotProduct, Pi.single_apply]

lemma dotProduct_jacobi_mulVec (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (v w : Fin (n + 1) → ℝ) :
    v ⬝ᵥ (jacobi a b *ᵥ w) = (jacobi a b *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec]
  congr 1
  conv_lhs => rw [← jacobi_transpose a b]
  rw [vecMul_transpose]

/-- Moments as inner products of Krylov vectors: `(T^(p+q))₀₀ = ⟨T^p e_0, T^q e_0⟩`. -/
lemma pow_apply_zero_zero (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (p q : ℕ) :
    (jacobi a b ^ (p + q)) 0 0 = kry a b p ⬝ᵥ kry a b q := by
  rw [← kry_apply_zero_eq]
  induction p generalizing q with
  | zero =>
    simp only [zero_add, kry]
    simp [dotProduct, Pi.single_apply]
  | succ p ih =>
    rw [show p + 1 + q = p + (q + 1) by ring, ih, kry_succ a b q, dotProduct_jacobi_mulVec,
      ← kry_succ]

/-- Changing the entries of a Jacobi matrix with index `> k` does not affect its action on
vectors supported on `≤ k`. -/
lemma jacobi_mulVec_congr {a a' : Fin (n + 1) → ℝ} {b b' : Fin n → ℝ} {v : Fin (n + 1) → ℝ}
    {k : ℕ} (hv : ∀ m, k < m → ext0 v m = 0) (ha : ∀ j ≤ k, ext0 a j = ext0 a' j)
    (hb : ∀ j ≤ k, ext0 b j = ext0 b' j) :
    jacobi a b *ᵥ v = jacobi a' b' *ᵥ v := by
  refine funext_ext0 fun m => ?_
  rw [ext0_jacobi_mulVec, ext0_jacobi_mulVec]
  have t1 : ext0 a m * ext0 v m = ext0 a' m * ext0 v m := by
    rcases le_or_gt m k with h | h
    · rw [ha m h]
    · rw [hv m h]; ring
  have t2 : ext0 b m * ext0 v (m + 1) = ext0 b' m * ext0 v (m + 1) := by
    rcases le_or_gt m k with h | h
    · rw [hb m h]
    · rw [hv (m + 1) (by omega)]; ring
  have t3 : (if m = 0 then 0 else ext0 b (m - 1) * ext0 v (m - 1))
      = if m = 0 then 0 else ext0 b' (m - 1) * ext0 v (m - 1) := by
    split_ifs with h0
    · rfl
    · rcases le_or_gt (m - 1) k with h | h
      · rw [hb (m - 1) h]
      · rw [hv (m - 1) h]; ring
  rw [t1, t2, t3]

/-- `T^k e_0` only depends on the entries `a_j, b_j` with `j < k`. -/
lemma kry_congr {a a' : Fin (n + 1) → ℝ} {b b' : Fin n → ℝ} {k : ℕ}
    (ha : ∀ j < k, ext0 a j = ext0 a' j) (hb : ∀ j < k, ext0 b j = ext0 b' j) :
    kry a b k = kry a' b' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [kry_succ, kry_succ, ih (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))]
    exact jacobi_mulVec_congr (fun m hm => ext0_kry_of_lt a' b' hm)
      (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))

/-! ### Eigenvectors and the three-term recursion -/

/-- The monic polynomials `Q_k` of the three-term recursion:
`Q_0 = 1`, `Q_1 = X - a_0`, `Q_{k+2} = (X - a_{k+1}) Q_{k+1} - b_k² Q_k`. -/
def Qpoly (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (ext0 a 0)
  | k + 2 => (X - C (ext0 a (k + 1))) * Qpoly a b (k + 1) - C (ext0 b k ^ 2) * Qpoly a b k

lemma Qpoly_monic_natDegree (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) (k : ℕ) :
    (Qpoly a b k).Monic ∧ (Qpoly a b k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => exact ⟨monic_one, natDegree_one⟩
    | 1, _ => exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
    | k + 2, ih =>
      obtain ⟨m1, d1⟩ := ih (k + 1) (by omega)
      obtain ⟨m0, d0⟩ := ih k (by omega)
      have hm : ((X - C (ext0 a (k + 1))) * Qpoly a b (k + 1)).Monic :=
        (monic_X_sub_C _).mul m1
      have hd : ((X - C (ext0 a (k + 1))) * Qpoly a b (k + 1)).natDegree = k + 2 := by
        rw [(monic_X_sub_C _).natDegree_mul m1, natDegree_X_sub_C, d1]; ring
      have hlt : (C (ext0 b k ^ 2) * Qpoly a b k).natDegree <
          ((X - C (ext0 a (k + 1))) * Qpoly a b (k + 1)).natDegree := by
        rw [hd]
        exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
      refine ⟨?_, ?_⟩
      · show ((X - C (ext0 a (k + 1))) * Qpoly a b (k + 1) - C (ext0 b k ^ 2) * Qpoly a b k).Monic
        exact hm.sub_of_left (degree_lt_degree hlt)
      · show ((X - C (ext0 a (k + 1))) * Qpoly a b (k + 1)
          - C (ext0 b k ^ 2) * Qpoly a b k).natDegree = k + 2
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hd]

/-- **Eigenvector recursion.** If `T v = μ v` then `(b_0 ⋯ b_{k-1}) v_k = Q_k(μ) v_0`. -/
lemma eigvec_recursion (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) {v : Fin (n + 1) → ℝ} {μ : ℝ}
    (hv : jacobi a b *ᵥ v = μ • v) (k : ℕ) :
    (∏ j ∈ range k, ext0 b j) * ext0 v k = (Qpoly a b k).eval μ * v 0 := by
  have row : ∀ m, μ * ext0 v m = ext0 a m * ext0 v m + ext0 b m * ext0 v (m + 1)
      + (if m = 0 then 0 else ext0 b (m - 1) * ext0 v (m - 1)) := by
    intro m
    rw [← ext0_jacobi_mulVec, hv, ext0_smul]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [Qpoly, ext0_of_lt v (Nat.succ_pos n)]
    | 1, _ =>
      have r0 := row 0
      simp only [if_true, add_zero] at r0
      simp only [Qpoly, prod_range_one, eval_sub, eval_X, eval_C]
      rw [show (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ from rfl, ← ext0_of_lt v]
      linear_combination -r0
    | k + 2, ih =>
      have i1 := ih (k + 1) (by omega)
      have i0 := ih k (by omega)
      have r1 := row (k + 1)
      rw [if_neg (by omega), Nat.add_sub_cancel, show k + 1 + 1 = k + 2 from rfl] at r1
      simp only [Qpoly, eval_sub, eval_mul, eval_X, eval_C] at i1 i0 ⊢
      rw [prod_range_succ, prod_range_succ] at *
      linear_combination (-(∏ j ∈ range k, ext0 b j) * ext0 b k) * r1
        + (μ - ext0 a (k + 1)) * i1 - ext0 b k ^ 2 * i0

/-! ### The Vandermonde identity -/

lemma prod_range_prod_range (f : ℕ → ℝ) (m : ℕ) :
    ∏ k ∈ range (m + 1), ∏ j ∈ range k, f j = ∏ j ∈ range m, f j ^ (m - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, prod_range_succ (fun j => f j ^ (m + 1 - j)),
      Nat.add_sub_cancel_left, pow_one, prod_range_succ (fun j => f j) m, ← mul_assoc,
      ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have : j < m := mem_range.1 hj
    rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]

/-- `∏_{k ≤ n} ∏_{j < k} b_j = ∏_{j < n} b_j^{n-j}`. -/
lemma prod_prefix_eq (b : Fin n → ℝ) :
    ∏ k : Fin (n + 1), ∏ j ∈ range k, ext0 b j = ∏ j : Fin n, b j ^ (n - j) := by
  rw [Fin.prod_univ_eq_prod_range (fun k => ∏ j ∈ range k, ext0 b j), prod_range_prod_range,
    ← Fin.prod_univ_eq_prod_range (fun j => ext0 b j ^ (n - j))]
  simp

lemma mul_eq_mul_diagonal_iff (A U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (l : Fin (n + 1) → ℝ) :
    A * U = U * diagonal l ↔ ∀ i, A *ᵥ (fun k => U k i) = l i • (fun k => U k i) := by
  constructor
  · intro h i
    funext k
    have := congrFun (congrFun h k) i
    rw [mul_diagonal, mul_apply] at this
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [this, mul_comm]
  · intro h
    ext k i
    have := congrFun (h i) k
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_diagonal, mul_apply]
    rw [this, mul_comm]

/-- **Vandermonde identity for Jacobi matrices** (Dumitriu–Edelman). If `T U = U diag(λ)`
with `U` orthogonal (so the columns of `U` are orthonormal eigenvectors and `q_i = U_{0i}`
are their first components), then
`∏_{i<j} (λ_j - λ_i)² · ∏_i q_i² = ∏_{j<n} b_j^{2(n-j)}`. -/
theorem vandermonde_identity (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (l : Fin (n + 1) → ℝ)
    (hU : Uᵀ * U = 1) (hT : jacobi a b * U = U * diagonal l) :
    (∏ i, ∏ j ∈ Ioi i, (l j - l i)) ^ 2 * ∏ i, U 0 i ^ 2
      = ∏ j : Fin n, b j ^ (2 * (n - j)) := by
  -- columns are eigenvectors
  have hcol : ∀ i, jacobi a b *ᵥ (fun k => U k i) = l i • (fun k => U k i) :=
    (mul_eq_mul_diagonal_iff _ _ _).1 hT
  set c : Fin (n + 1) → ℝ := fun k => ∏ j ∈ range k, ext0 b j with hc
  have key : diagonal c * U
      = (Matrix.of fun (k i : Fin (n + 1)) => (Qpoly a b k).eval (l i)) * diagonal (fun i => U 0 i) := by
    ext k i
    rw [diagonal_mul, mul_diagonal, of_apply]
    have := eigvec_recursion a b (hcol i) k
    simpa [hc] using this
  have hdet := congrArg det key
  rw [det_mul, det_mul, det_diagonal, det_diagonal] at hdet
  have hV : (Matrix.of fun (k i : Fin (n + 1)) => (Qpoly a b k).eval (l i)).det
      = ∏ i, ∏ j ∈ Ioi i, (l j - l i) := by
    rw [← det_vandermonde, det_eval_matrixOfPolynomials_eq_det_vandermonde l (fun k => Qpoly a b k)
      (fun k => (Qpoly_monic_natDegree a b k).2) (fun k => (Qpoly_monic_natDegree a b k).1),
      ← det_transpose]
    rfl
  have hU2 : U.det ^ 2 = 1 := by
    have := congrArg det hU
    rw [det_mul, det_transpose, det_one] at this
    rw [sq, this]
  rw [hV] at hdet
  have hc' : ∏ k, c k = ∏ j : Fin n, b j ^ (n - j) := prod_prefix_eq b
  rw [hc'] at hdet
  have : (∏ j : Fin n, b j ^ (n - j)) ^ 2 = ∏ j : Fin n, b j ^ (2 * (n - j)) := by
    rw [← prod_pow]
    refine prod_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm]
  calc (∏ i, ∏ j ∈ Ioi i, (l j - l i)) ^ 2 * ∏ i, U 0 i ^ 2
      = ((∏ i, ∏ j ∈ Ioi i, (l j - l i)) * ∏ i, U 0 i) ^ 2 := by
        rw [mul_pow, prod_pow]
    _ = ((∏ j : Fin n, b j ^ (n - j)) * U.det) ^ 2 := by rw [hdet]
    _ = (∏ j : Fin n, b j ^ (n - j)) ^ 2 := by rw [mul_pow, hU2, mul_one]
    _ = ∏ j : Fin n, b j ^ (2 * (n - j)) := this

end

end MellinAveraging.TridiagJacobian

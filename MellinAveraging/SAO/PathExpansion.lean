import Mathlib

/-!
# Path expansion of `Tr G^k` for a tridiagonal matrix

Step (1) of the moment-method route to the edge of the matrix `G_L` of `eq:Jinfty`
(§4.1, `sec:Tridiag`): exact, purely combinatorial expansions.

* `pathProd`, `pow_apply_eq_sum_paths`, `trace_pow_eq_sum_paths`,
  `prod_trace_pow_eq_sum_paths` — for any square matrix over a commutative semiring,
  `(M^k)_{ij}`, `Tr M^k` and `∏_c Tr M^{k_c}` are sums over lattice paths of products of
  matrix entries along the steps.
* `hopStep`, `tridiag` — the tridiagonal (Jacobi) matrix on the sites `{0, …, L-1}` with
  diagonal `a_i` and off-diagonal `b_m` on the bond `m ~ m+1` (`tridiag_transpose`: symmetric).
* `IsMotzkin`, `closedMotzkin`, `pathProd_tridiag_eq_zero`, `trace_tridiag_pow` — only
  Motzkin-type paths (steps `+1`, `-1`, `0`) contribute: `Tr G^k = ∑_{closed Motzkin p} ∏ weights`.
* `flatCount`, `hopWt`, `pathProd_tridiag`, `trace_tridiag_pow_eq` — a path weight factorizes as
  (product of `b`'s over up/down steps) × `∏_i a_i^{n_i(p)}`, `n_i(p)` = number of flat steps
  at `i`; `flatCount_le`: `n_i(p) ≤ k`.
* `prod_trace_tridiag_pow` — the same for products of traces: flat counts of the loops add.
-/

open Finset Matrix

namespace MellinAveraging.SAO

section General

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommSemiring R]

/-- The weight `∏_t M(p_t, p_{t+1})` of a lattice path `p_0, …, p_k`. -/
def pathProd (M : Matrix n n R) {k : ℕ} (p : Fin (k + 1) → n) : R :=
  ∏ t : Fin k, M (p t.castSucc) (p t.succ)

omit [Fintype n] [DecidableEq n] in
lemma pathProd_cons (M : Matrix n n R) {k : ℕ} (x : n) (q : Fin (k + 1) → n) :
    pathProd M (Fin.cons x q : Fin (k + 2) → n) = M x (q 0) * pathProd M q := by
  unfold pathProd
  rw [Fin.prod_univ_succ]
  congr 1

omit [DecidableEq n] in
lemma sum_fun_fin_succ {β : Type*} [AddCommMonoid β] {k : ℕ} (f : (Fin (k + 1) → n) → β) :
    ∑ p, f p = ∑ x : n, ∑ q : Fin k → n, f (Fin.cons x q) := by
  rw [← (Fin.consEquiv fun _ => n).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Path expansion of a matrix power**: `(M^k)_{ij} = ∑_{p_0 = i, p_k = j} ∏_t M(p_t, p_{t+1})`. -/
theorem pow_apply_eq_sum_paths (M : Matrix n n R) (k : ℕ) (i j : n) :
    (M ^ k) i j =
      ∑ p : Fin (k + 1) → n, if p 0 = i ∧ p (Fin.last k) = j then pathProd M p else 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, one_apply]
    rw [← (Equiv.funUnique (Fin 1) n).symm.sum_comp]
    simp only [Equiv.funUnique_symm_apply, Fin.isValue, Fin.last_zero, pathProd]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · exact absurd (hx.1.symm.trans hx.2) h
      · rfl
  | succ k ih =>
    rw [pow_succ', mul_apply]
    simp_rw [ih]
    rw [sum_fun_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_last, pathProd_cons]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (q 0), Finset.sum_eq_single i]
    · simp only [true_and]
      split_ifs <;> simp_all
    · intro x _ hx; simp [hx]
    · simp
    · intro m _ hm
      simp [Ne.symm hm]
    · simp

/-- **Path expansion of a trace**: `Tr M^k = ∑_{closed paths} ∏_t M(p_t, p_{t+1})`. -/
theorem trace_pow_eq_sum_paths (M : Matrix n n R) (k : ℕ) :
    trace (M ^ k) =
      ∑ p : Fin (k + 1) → n, if p 0 = p (Fin.last k) then pathProd M p else 0 := by
  unfold trace
  simp only [diag_apply]
  simp_rw [pow_apply_eq_sum_paths]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (p 0)]
  · simp only [true_and]
    split_ifs <;> simp_all
  · intro x _ hx; simp [Ne.symm hx]
  · simp

/-- **Path expansion of a product of traces**:
`∏_a Tr M^{k_a} = ∑_{(p_a)} ∏_a [p_a closed] ∏_t M(p_a(t), p_a(t+1))`. -/
theorem prod_trace_pow_eq_sum_paths (M : Matrix n n R) {m : ℕ} (k : Fin m → ℕ) :
    ∏ c, trace (M ^ k c) =
      ∑ P : (c : Fin m) → (Fin (k c + 1) → n),
        ∏ c, if P c 0 = P c (Fin.last (k c)) then pathProd M (P c) else 0 := by
  simp_rw [trace_pow_eq_sum_paths]
  exact Fintype.prod_sum _

end General

section Tridiagonal

variable {R : Type*} [CommSemiring R] {L : ℕ}

/-- Hopping weight of a single step `i → j` between sites of `{0, …, L-1}`: bond `m` joins the
sites `m` and `m + 1` and carries the weight `b m` (in the paper, sites are numbered from `1`
and `b m = √(m+1)`). Steps of length `≠ 1` have weight `0`. -/
def hopStep (b : ℕ → R) (i j : Fin L) : R :=
  if (j : ℕ) = i + 1 then b i else if (i : ℕ) = j + 1 then b j else 0

/-- The tridiagonal (Jacobi) matrix with diagonal `a` and off-diagonal `b`
(`eq:Jinfty` truncated to `L` sites): `G_{ii} = a_i`, `G_{i,i+1} = G_{i+1,i} = b_i`. -/
def tridiag (a : Fin L → R) (b : ℕ → R) : Matrix (Fin L) (Fin L) R :=
  fun i j => if i = j then a i else hopStep b i j

lemma tridiag_transpose (a : Fin L → R) (b : ℕ → R) : (tridiag a b)ᵀ = tridiag a b := by
  ext i j
  simp only [transpose_apply, tridiag, hopStep]
  by_cases h : i = j
  · subst h; simp
  · simp only [h, Ne.symm h, ↓reduceIte]
    split_ifs <;> first | rfl | omega

/-- Lattice paths whose consecutive sites differ by at most one (Motzkin-type paths: up, down
and flat steps). -/
def IsMotzkin {k : ℕ} (p : Fin (k + 1) → Fin L) : Prop :=
  ∀ t : Fin k, (p t.succ : ℕ) ≤ p t.castSucc + 1 ∧ (p t.castSucc : ℕ) ≤ p t.succ + 1

instance {k : ℕ} : DecidablePred (IsMotzkin (L := L) (k := k)) := fun p => by
  unfold IsMotzkin; infer_instance

/-- Closed Motzkin-type paths of length `k` on the sites `{0, …, L-1}`. -/
def closedMotzkin (L k : ℕ) : Finset (Fin (k + 1) → Fin L) :=
  univ.filter fun p => p 0 = p (Fin.last k) ∧ IsMotzkin p

lemma pathProd_tridiag_eq_zero {a : Fin L → R} {b : ℕ → R} {k : ℕ} {p : Fin (k + 1) → Fin L}
    (h : ¬ IsMotzkin p) : pathProd (tridiag a b) p = 0 := by
  unfold IsMotzkin at h
  push Not at h
  obtain ⟨t, ht⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
  have hne : p t.castSucc ≠ p t.succ := by
    intro he
    by_cases h1 : (p t.succ : ℕ) ≤ p t.castSucc + 1
    · have := ht h1; rw [he] at this; omega
    · rw [he] at h1; omega
  simp only [tridiag, hne, ↓reduceIte, hopStep]
  split_ifs with h1 h2
  · exfalso
    by_cases h3 : (p t.succ : ℕ) ≤ p t.castSucc + 1
    · have := ht h3; omega
    · omega
  · exfalso
    by_cases h3 : (p t.succ : ℕ) ≤ p t.castSucc + 1
    · have := ht h3; omega
    · omega
  · rfl

/-- **Motzkin path expansion of a tridiagonal trace**: `Tr G^k` is the sum over closed
Motzkin-type paths of the products of step weights (`a_i` for a flat step at `i`, `b_m` for a
step across bond `m`). -/
theorem trace_tridiag_pow (a : Fin L → R) (b : ℕ → R) (k : ℕ) :
    trace ((tridiag a b) ^ k) = ∑ p ∈ closedMotzkin L k, pathProd (tridiag a b) p := by
  rw [trace_pow_eq_sum_paths, closedMotzkin, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hm : IsMotzkin p
  · simp [hm]
  · simp [hm, pathProd_tridiag_eq_zero hm]

/-- Number of flat steps of the path `p` at the site `i`. -/
def flatCount {k : ℕ} (p : Fin (k + 1) → Fin L) (i : Fin L) : ℕ :=
  #{t : Fin k | p t.castSucc = i ∧ p t.succ = i}

/-- Product of the hopping weights along the non-flat steps of `p`. -/
def hopWt (b : ℕ → R) {k : ℕ} (p : Fin (k + 1) → Fin L) : R :=
  ∏ t : Fin k, if p t.castSucc = p t.succ then 1 else hopStep b (p t.castSucc) (p t.succ)

/-- **Factorization of a path weight**: hopping part times `∏_i a_i^{(# flat steps at i)}`. -/
theorem pathProd_tridiag (a : Fin L → R) (b : ℕ → R) {k : ℕ} (p : Fin (k + 1) → Fin L) :
    pathProd (tridiag a b) p = hopWt b p * ∏ i, a i ^ flatCount p i := by
  unfold pathProd hopWt
  have h1 : ∀ t : Fin k, tridiag a b (p t.castSucc) (p t.succ) =
      (if p t.castSucc = p t.succ then 1 else hopStep b (p t.castSucc) (p t.succ)) *
        (if p t.castSucc = p t.succ then a (p t.castSucc) else 1) := by
    intro t
    simp only [tridiag]
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter, ← Finset.prod_fiberwise _ (fun t => p t.castSucc)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.filter_filter]
  have : ∀ t ∈ ({t : Fin k | p t.castSucc = p t.succ ∧ p t.castSucc = i} : Finset (Fin k)),
      a (p t.castSucc) = a i := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [ht.2]
  rw [Finset.prod_congr rfl this, Finset.prod_const]
  congr 1
  unfold flatCount
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩

/-- A path has at most `k` flat steps at any site. -/
lemma flatCount_le {k : ℕ} (p : Fin (k + 1) → Fin L) (i : Fin L) : flatCount p i ≤ k := by
  unfold flatCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The `a`-independent form: `Tr G^k = ∑_{closed Motzkin p} hopWt(p) ∏_i a_i^{n_i(p)}`. -/
theorem trace_tridiag_pow_eq (a : Fin L → R) (b : ℕ → R) (k : ℕ) :
    trace ((tridiag a b) ^ k) =
      ∑ p ∈ closedMotzkin L k, hopWt b p * ∏ i, a i ^ flatCount p i := by
  rw [trace_tridiag_pow]
  exact Finset.sum_congr rfl fun p _ => pathProd_tridiag a b p

/-- **Product of traces** (multi-boundary moments): flat counts of the loops add up,
`∏_c Tr G^{k_c} = ∑_{(p_c)} (∏_c hopWt(p_c)) ∏_i a_i^{∑_c n_i(p_c)}` over families of closed
Motzkin-type paths. -/
theorem prod_trace_tridiag_pow (a : Fin L → R) (b : ℕ → R) {m : ℕ} (k : Fin m → ℕ) :
    ∏ c, trace ((tridiag a b) ^ k c) =
      ∑ P ∈ Fintype.piFinset fun c => closedMotzkin L (k c),
        (∏ c, hopWt b (P c)) * ∏ i, a i ^ (∑ c, flatCount (P c) i) := by
  simp_rw [trace_tridiag_pow_eq]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Finset.prod_pow_eq_pow_sum _ _ _

end Tridiagonal

end MellinAveraging.SAO

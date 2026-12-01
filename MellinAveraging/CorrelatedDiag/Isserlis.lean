import Mathlib
import MellinAveraging.SAO.GaussianMoments

/-!
# Wick (Isserlis) formula for a correlated Gaussian vector

Step (1) of the comparison of the paper's correlated diagonal with an i.i.d. Gaussian diagonal
(§4.2, "With independent uniform phases ... `V₀` is ... Gaussian, with two-point function ...").

A centred Gaussian vector with covariance `C = M Mᵀ` is realized as `X_a = Σ_l M a l · g_l` with
`g` a standard Gaussian vector (`stdGauss Λ`, independent `N(0,1)` coordinates). Every covariance
used below is of this form (`CorrelatedDiag/PrimeKernel.lean`).

* `gm j = E[g^j]`, `gm_add_two : gm (j+2) = (j+1) gm j`.
* `integral_monomial`: `E[Π_r g_{ℓ_r}] = Π_l gm (#{r : ℓ_r = l})`;
  `monoP_cons`: the Gaussian integration-by-parts recursion
  `E[g_{l₀} Π_r g_{ℓ_r}] = Σ_{s : ℓ_s = l₀} E[Π_{r ≠ s} g_{ℓ_r}]`.
* `wickRec C n x`: the Wick sum over pairings of `x_0, …, x_{n-1}` with weights `C`, in recursive
  form (pair `x_0` with each `x_s`, recurse on the rest).
* `isserlis`: `E[Π_{r<n} X_{x_r}] = wickRec (cov M) n x` — **Isserlis' theorem**
  (the matching form, `Σ_{perfect matchings} Π_{pairs} C`, is `isserlis_matching` in
  `CorrelatedDiag/MatchingRec.lean`).
-/

open Finset MeasureTheory ProbabilityTheory

namespace MellinAveraging.CorrelatedDiag

noncomputable section

/-! ### One-dimensional standard Gaussian moments -/

/-- `gm j = E[g^j]` for a standard Gaussian `g`. -/
def gm (j : ℕ) : ℝ := ∫ x, x ^ j ∂(gaussianReal 0 1)

lemma gm_zero : gm 0 = 1 := by simp [gm]

lemma gm_one : gm 1 = 0 := by
  have := SAO.integral_pow_odd_gaussianReal 1 0
  simp only [mul_zero, zero_add, pow_one] at this
  simp [gm, this]

/-- The Gaussian moment recursion `E[g^{j+2}] = (j+1) E[g^j]`. -/
lemma gm_add_two (j : ℕ) : gm (j + 2) = (j + 1) * gm j := by
  unfold gm
  rw [SAO.integral_pow_gaussianReal_eq, SAO.integral_pow_gaussianReal_eq, SAO.gaussMGF_coeff_rec]
  push_cast
  ring

/-- `E[g^{N+1}] = N E[g^{N-1}]`. -/
lemma gm_succ (N : ℕ) : gm (N + 1) = N * gm (N - 1) := by
  rcases N with _ | j
  · simp [gm_one]
  · rw [show j + 1 + 1 = j + 2 by ring, gm_add_two]
    push_cast
    simp

/-! ### Standard Gaussian vectors and monomials -/

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The standard Gaussian vector on `Λ`: independent `N(0,1)` coordinates. -/
def stdGauss (Λ : Type*) [Fintype Λ] : Measure (Λ → ℝ) :=
  Measure.pi fun _ : Λ => gaussianReal 0 1

instance (Λ : Type*) [Fintype Λ] : IsProbabilityMeasure (stdGauss Λ) := by
  unfold stdGauss; infer_instance

/-- Number of factors carrying the label `l`. -/
def cnt {n : ℕ} (ℓ : Fin n → Λ) (l : Λ) : ℕ := #{r | ℓ r = l}

omit [Fintype Λ] in
lemma cnt_eq_sum {n : ℕ} (ℓ : Fin n → Λ) (l : Λ) :
    cnt ℓ l = ∑ r, if ℓ r = l then 1 else 0 := by
  rw [cnt, Finset.card_filter]

omit [Fintype Λ] in
lemma cnt_cons {n : ℕ} (l₀ : Λ) (ℓ : Fin n → Λ) (l : Λ) :
    cnt (Fin.cons l₀ ℓ : Fin (n + 1) → Λ) l = cnt ℓ l + if l₀ = l then 1 else 0 := by
  rw [cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

omit [Fintype Λ] in
lemma cnt_succAbove {n : ℕ} (ℓ : Fin (n + 1) → Λ) (s : Fin (n + 1)) (l : Λ) :
    cnt (ℓ ∘ s.succAbove) l + (if ℓ s = l then 1 else 0) = cnt ℓ l := by
  rw [cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_succAbove _ s]
  simp only [Function.comp]
  ring

lemma prod_eq_prod_pow {n : ℕ} (g : Λ → ℝ) (ℓ : Fin n → Λ) :
    ∏ r, g (ℓ r) = ∏ l, g l ^ cnt ℓ l := by
  rw [← Finset.prod_fiberwise' univ ℓ g]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.prod_const]
  rfl

lemma integrable_monomial {n : ℕ} (ℓ : Fin n → Λ) :
    Integrable (fun g : Λ → ℝ => ∏ r, g (ℓ r)) (stdGauss Λ) := by
  simp_rw [prod_eq_prod_pow]
  exact Integrable.fintype_prod (f := fun l (x : ℝ) => x ^ cnt ℓ l)
    fun l => SAO.integrable_pow_gaussianReal 1 _

/-- The Gaussian expectation of a monomial: `E[Π_r g_{ℓ_r}] = Π_l E[g^{#{r : ℓ_r = l}}]`. -/
def monoP {n : ℕ} (ℓ : Fin n → Λ) : ℝ := ∏ l, gm (cnt ℓ l)

lemma integral_monomial {n : ℕ} (ℓ : Fin n → Λ) :
    ∫ g, ∏ r, g (ℓ r) ∂(stdGauss Λ) = monoP ℓ := by
  simp_rw [prod_eq_prod_pow]
  rw [stdGauss, integral_fintype_prod_eq_prod (f := fun l (x : ℝ) => x ^ cnt ℓ l)]
  rfl

/-- **Gaussian integration by parts for monomials**:
`E[g_{l₀} Π_r g_{ℓ_r}] = Σ_{s : ℓ_s = l₀} E[Π_{r ≠ s} g_{ℓ_r}]`. -/
lemma monoP_cons {n : ℕ} (l₀ : Λ) (ℓ : Fin (n + 1) → Λ) :
    monoP (Fin.cons l₀ ℓ : Fin (n + 2) → Λ) =
      ∑ s, if ℓ s = l₀ then monoP (ℓ ∘ s.succAbove) else 0 := by
  set N := cnt ℓ l₀ with hN
  set R := ∏ l ∈ univ.erase l₀, gm (cnt ℓ l) with hR
  have hL : monoP (Fin.cons l₀ ℓ : Fin (n + 2) → Λ) = gm (N + 1) * R := by
    rw [monoP, ← Finset.mul_prod_erase univ _ (mem_univ l₀), cnt_cons, ite_eq_left rfl, hR]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [cnt_cons, ite_eq_right (Ne.symm (ne_of_mem_erase hl)), add_zero]
  have hS : ∀ s, ℓ s = l₀ → monoP (ℓ ∘ s.succAbove) = gm (N - 1) * R := by
    intro s hs
    rw [monoP, ← Finset.mul_prod_erase univ _ (mem_univ l₀), hR]
    have h1 := cnt_succAbove ℓ s l₀
    rw [ite_eq_left hs] at h1
    congr 1
    · congr 1
      omega
    · refine Finset.prod_congr rfl fun l hl => ?_
      have h2 := cnt_succAbove ℓ s l
      rw [ite_eq_right (by rw [hs]; exact Ne.symm (ne_of_mem_erase hl)), add_zero] at h2
      rw [h2]
  have hsum : (∑ s, if ℓ s = l₀ then monoP (ℓ ∘ s.succAbove) else 0)
      = ∑ s, if ℓ s = l₀ then gm (N - 1) * R else 0 :=
    Finset.sum_congr rfl fun s _ => by
      split_ifs with h
      · exact hS s h
      · rfl
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hL,
    gm_succ]
  have hcard : ((#{s | ℓ s = l₀} : ℕ) : ℝ) = (N : ℝ) := by rw [hN, cnt]
  rw [hcard]
  ring

/-! ### Isserlis' theorem -/

/-- The covariance `C(a,b) = Σ_l M(a,l) M(b,l)` of `X_a = Σ_l M(a,l) g_l`. -/
def cov {ι : Type*} (M : ι → Λ → ℝ) (a b : ι) : ℝ := ∑ l, M a l * M b l

/-- **The Wick sum over pairings** of `x_0, …, x_{n-1}` with weights `C`, in recursive form:
`x_0` is paired with each `x_s` (weight `C(x_0, x_s)`) and the remaining `n - 2` points are
paired recursively. (Odd `n` gives `0`.) -/
def wickRec {ι : Type*} (C : ι → ι → ℝ) : (n : ℕ) → (Fin n → ι) → ℝ
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, x => ∑ s : Fin (n + 1), C (x 0) (x s.succ) *
      wickRec C n (fun r => x (s.succAbove r).succ)

/-- The multi-index form of the Gaussian moment `E[Π_r X_{x_r}]`. -/
def multiIdx {ι : Type*} (M : ι → Λ → ℝ) {n : ℕ} (x : Fin n → ι) : ℝ :=
  ∑ ℓ : Fin n → Λ, (∏ r, M (x r) (ℓ r)) * monoP ℓ

lemma integral_prod_lin {ι : Type*} (M : ι → Λ → ℝ) {n : ℕ} (x : Fin n → ι) :
    ∫ g, ∏ r, (∑ l, M (x r) l * g l) ∂(stdGauss Λ) = multiIdx M x := by
  have hexp : ∀ g : Λ → ℝ, ∏ r, (∑ l, M (x r) l * g l) =
      ∑ ℓ : Fin n → Λ, (∏ r, M (x r) (ℓ r)) * ∏ r, g (ℓ r) := by
    intro g
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun ℓ _ => (integrable_monomial ℓ).const_mul _]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [integral_const_mul, integral_monomial]

omit [DecidableEq Λ] in
lemma sum_cons {β : Type*} [AddCommMonoid β] {n : ℕ} (f : (Fin (n + 1) → Λ) → β) :
    ∑ ℓ, f ℓ = ∑ l, ∑ ℓ' : Fin n → Λ, f (Fin.cons l ℓ') := by
  rw [← (Fin.consEquiv fun _ => Λ).sum_comp, Fintype.sum_prod_type]
  rfl

omit [DecidableEq Λ] in
lemma sum_insertNth {β : Type*} [AddCommMonoid β] {n : ℕ} (s : Fin (n + 1))
    (f : (Fin (n + 1) → Λ) → β) :
    ∑ ℓ, f ℓ = ∑ l, ∑ ℓ' : Fin n → Λ, f (Fin.insertNth s l ℓ') := by
  rw [← (Fin.insertNthEquiv (fun _ => Λ) s).sum_comp, Fintype.sum_prod_type]
  rfl

lemma multiIdx_add_two {ι : Type*} (M : ι → Λ → ℝ) {n : ℕ} (x : Fin (n + 2) → ι) :
    multiIdx M x = ∑ s : Fin (n + 1), cov M (x 0) (x s.succ) *
      multiIdx M (fun r => x (s.succAbove r).succ) := by
  unfold multiIdx
  rw [sum_cons]
  set G : (Fin (n + 1) → Λ) → Fin (n + 1) → ℝ := fun ℓ' s =>
    M (x 0) (ℓ' s) * ((∏ r, M (x r.succ) (ℓ' r)) * monoP (ℓ' ∘ s.succAbove)) with hG
  have hterm : ∀ (l : Λ) (ℓ' : Fin (n + 1) → Λ),
      (∏ r, M (x r) ((Fin.cons l ℓ' : Fin (n + 2) → Λ) r)) *
        monoP (Fin.cons l ℓ' : Fin (n + 2) → Λ) =
      ∑ s, if ℓ' s = l then G ℓ' s else 0 := by
    intro l ℓ'
    rw [Fin.prod_univ_succ, monoP_cons, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Fin.cons_zero, Fin.cons_succ, hG]
    split_ifs with h
    · rw [h]; ring
    · ring
  simp_rw [hterm]
  have h2 : ∀ ℓ' : Fin (n + 1) → Λ,
      (∑ l, ∑ s, if ℓ' s = l then G ℓ' s else 0) = ∑ s, G ℓ' s := by
    intro ℓ'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_comm]
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_insertNth s, cov, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ'' _ => ?_
  have hc : (Fin.insertNth s l₁ ℓ'' : Fin (n + 1) → Λ) ∘ s.succAbove = ℓ'' := by
    funext r
    simp [Fin.insertNth_apply_succAbove]
  simp only [hG, Fin.insertNth_apply_same, hc]
  rw [Fin.prod_univ_succAbove _ s]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

/-- **Isserlis' theorem** (Wick's formula): for `X_a = Σ_l M(a,l) g_l` with `g` standard
Gaussian, `E[Π_{r<n} X_{x_r}] = wickRec (cov M) n x`. -/
theorem isserlis {ι : Type*} (M : ι → Λ → ℝ) : ∀ (n : ℕ) (x : Fin n → ι),
    ∫ g, ∏ r, (∑ l, M (x r) l * g l) ∂(stdGauss Λ) = wickRec (cov M) n x
  | 0, x => by
    rw [integral_prod_lin, multiIdx, wickRec]
    simp [monoP, cnt, gm_zero]
  | 1, x => by
    rw [integral_prod_lin, multiIdx, wickRec]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    have : monoP ℓ = 0 := by
      refine Finset.prod_eq_zero (mem_univ (ℓ 0)) ?_
      have : cnt ℓ (ℓ 0) = 1 := by
        rw [cnt]
        have : ({r | ℓ r = ℓ 0} : Finset (Fin 1)) = univ := by
          ext r; simp [Fin.fin_one_eq_zero r]
        rw [this]; simp
      rw [this, gm_one]
    rw [this, mul_zero]
  | n + 2, x => by
    rw [integral_prod_lin, multiIdx_add_two, wickRec]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← isserlis M n, integral_prod_lin]

end

end MellinAveraging.CorrelatedDiag

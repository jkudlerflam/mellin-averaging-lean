import Mathlib
import MellinAveraging.QuasiRandom
import MellinAveraging.PhaseWick.PhaseAverage

/-!
# Mixed moments of uniform-phase entries vs. Gaussian Wick sums

§4.3 of the paper (text after eq:Gij): each entry of the matrix is a normalized sum of `P`
independent uniform phases,
`X_j = P^{-1/2} ∑_α e^{iθ_{jα}}` (complex entries) and `D_j = √(2/P) ∑_α cos θ_{jα}` (real
entries), with independent phases for different entries `j ∈ J` (`θ : J × Fin P → ℝ`,
average `phaseAvg (J × Fin P)`).  The paper's claim: the phase average of a product of entries
has the same Wick pairings as independent Gaussian entries, except when two pairs reuse the same
phase label; there are `O(q²)` such collisions, each suppressed by `1/P`.

## Complex entries (`cEntry`)
For `X_{j_1} ⋯ X_{j_q} X̄_{k_1} ⋯ X̄_{k_{q'}}`:
* `integral_cMoment`: the phase average is `P^{-(q+q')/2} · #{balanced label assignments}`;
* `integral_cMoment_eq_zero`: it vanishes if `q ≠ q'`;
* `card_cBal_le`, `le_card_cBal`: `W · P(P-1)⋯(P-q+1) ≤ #balanced ≤ W · P^q`, where
  `W = cWick j k = #{σ ∈ S_q : j_r = k_{σ(r)}}` is the complex-Gaussian Wick count
  (`E[Z_{j_1}⋯Z_{j_q} Z̄_{k_1}⋯Z̄_{k_q}]` for independent standard complex Gaussians `Z_j`);
* `pow_le_descFactorial_add`: `P^q ≤ P(P-1)⋯(P-q+1) + C(q,2) P^{q-1}`;
* **`cMoment_bounds`**: `(1 - C(q,2)/P) W ≤ ⟨∏ X ∏ X̄⟩ ≤ W` (the average is real), hence
  **`norm_cMoment_sub_cWick_le`**: `|⟨∏ X ∏ X̄⟩ - W| ≤ C(q,2)/P · W ≤ C(q,2) q!/P`.

## Real entries (`rEntry`)
For `D_{j_1} ⋯ D_{j_n}`, against independent real `N(0,1)` entries:
* `rWick j = #{perfect matchings π of the factors with j_{π(r)} = j_r}` is the real Gaussian
  Wick (Isserlis) count;
* **`rMoment_bounds`**: `(1 - C(n/2,2)/P) rWick ≤ ⟨∏ D⟩ ≤ rWick`.

## Replicas
* `perLabel_le_of_replica`: if two factors' weights do not depend on the replica index
  `α ∈ Fin P` of the label, one label carries exactly `1/P` of their covariance.  This is the
  input `ρ = 1/P` of the general comparison theorem.
-/

open Finset MeasureTheory ComplexConjugate

noncomputable section

namespace MellinAveraging.PhaseWick

open MellinAveraging.QuasiRandom

/-! ## Replicated labels -/

section Replica

variable {K : Type*} [Fintype K] [DecidableEq K] {P : ℕ}

/-- **Replica bound.**  If the nonnegative weights `u`, `v` on atoms `((κ, α), s)` do not depend
on the replica index `α ∈ Fin P`, then each single label carries at most `1/P` of the covariance:
`∑_s u(ℓ,s) v(ℓ,-s) ≤ (1/P) ∑_a u(a) v(ā)`. -/
theorem perLabel_le_of_replica (hP : 0 < P) (u v : (K × Fin P) × Bool → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a)
    (hu' : ∀ κ α α' s, u ((κ, α), s) = u ((κ, α'), s))
    (hv' : ∀ κ α α' s, v ((κ, α), s) = v ((κ, α'), s)) (l : K × Fin P) :
    ∑ b, u (l, b) * v (l, !b) ≤ (1 / P : ℝ) * pairCov u v := by
  obtain ⟨κ, α⟩ := l
  let f : K → Fin P → ℝ := fun κ α => ∑ b, u ((κ, α), b) * v ((κ, α), !b)
  have hf : ∀ κ α α', f κ α = f κ α' := by
    intro κ α α'
    simp only [f, hu' κ α α', hv' κ α α']
  have hfnn : ∀ κ α, 0 ≤ f κ α := fun κ α =>
    sum_nonneg fun b _ => mul_nonneg (hu _) (hv _)
  have hcov : pairCov u v = ∑ κ', (P : ℝ) * f κ' α := by
    rw [pairCov, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun κ' _ => ?_
    rw [show (P : ℝ) * f κ' α = ∑ _α' : Fin P, f κ' α by simp]
    refine sum_congr rfl fun α' _ => ?_
    rw [← hf κ' α' α]
    rfl
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  rw [hcov, ← mul_sum, ← mul_assoc, one_div_mul_cancel hP'.ne', one_mul]
  exact single_le_sum (f := fun κ' => f κ' α) (fun κ' _ => hfnn κ' α) (mem_univ κ)

end Replica

variable {J : Type*} [Fintype J] [DecidableEq J] {P : ℕ}

/-! ## Complex entries -/

section Complex

/-- The complex entry `X_j(θ) = P^{-1/2} ∑_α e^{iθ_{jα}}` of eq:Gij. -/
def cEntry (P : ℕ) (j : J) (θ : J × Fin P → ℝ) : ℂ :=
  (Real.sqrt P : ℂ)⁻¹ * ∑ α : Fin P, Complex.exp (θ (j, α) * Complex.I)

omit [Fintype J] [DecidableEq J] in
/-- `X_j` is `QuasiRandom.offDiagEntry` evaluated on the phases of entry `j`. -/
lemma cEntry_eq_offDiagEntry (j : J) (θ : J × Fin P → ℝ) :
    cEntry P j θ = offDiagEntry (fun α : Fin P => θ (j, α)) := by
  simp [cEntry, offDiagEntry]

omit [DecidableEq J] in
lemma prod_cEntry {q : ℕ} (j : Fin q → J) (θ : J × Fin P → ℝ) :
    ∏ r, cEntry P (j r) θ = (Real.sqrt P : ℂ)⁻¹ ^ q *
      ∑ α : Fin q → Fin P, ∏ r, Complex.exp (θ (j r, α r) * Complex.I) := by
  simp only [cEntry]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.prod_sum]

omit [Fintype J] [DecidableEq J] in
lemma conj_cEntry (j : J) (θ : J × Fin P → ℝ) :
    conj (cEntry P j θ) =
      (Real.sqrt P : ℂ)⁻¹ * ∑ α : Fin P, Complex.exp (-(θ (j, α) * Complex.I)) := by
  simp only [cEntry, map_mul, map_inv₀, Complex.conj_ofReal, map_sum, ← Complex.exp_conj,
    Complex.conj_I, mul_neg]

omit [DecidableEq J] in
lemma prod_conj_cEntry {q : ℕ} (k : Fin q → J) (θ : J × Fin P → ℝ) :
    ∏ s, conj (cEntry P (k s) θ) = (Real.sqrt P : ℂ)⁻¹ ^ q *
      ∑ β : Fin q → Fin P, ∏ s, Complex.exp (-(θ (k s, β s) * Complex.I)) := by
  simp only [conj_cEntry]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.prod_sum]

lemma sum_fiber_card {ι Λ : Type*} [Fintype ι] [Fintype Λ] [DecidableEq Λ] (f : ι → Λ)
    (h : Λ → ℂ) : ∑ r, h (f r) = ∑ l, (#{r | f r = l} : ℂ) * h l := by
  rw [← sum_fiberwise univ f (fun r => h (f r))]
  refine sum_congr rfl fun l _ => ?_
  have : ∀ r ∈ ({r | f r = l} : Finset ι), h (f r) = h l := fun r hr => by
    rw [(mem_filter.mp hr).2]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]

/-- The phase average of `∏_r e^{iθ_{f(r)}} ∏_s e^{-iθ_{g(s)}}` is `1` if every label occurs
equally often in `f` and in `g`, and `0` otherwise. -/
lemma integral_prod_exp_mul_prod_exp_neg {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q q' : ℕ}
    (f : Fin q → Λ) (g : Fin q' → Λ) :
    ∫ θ, (∏ r, Complex.exp (θ (f r) * Complex.I)) *
        ∏ s, Complex.exp (-(θ (g s) * Complex.I)) ∂phaseAvg Λ =
      if ∀ l, #{r | f r = l} = #{s | g s = l} then 1 else 0 := by
  have h : ∀ θ : Λ → ℝ, (∏ r, Complex.exp (θ (f r) * Complex.I)) *
      ∏ s, Complex.exp (-(θ (g s) * Complex.I)) =
      ∏ l, Complex.exp ((((#{r | f r = l} : ℤ) - #{s | g s = l} : ℤ) : ℂ) * Complex.I *
        (θ l : ℂ)) := by
    intro θ
    simp only [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have e1 : ∑ r, (θ (f r) : ℂ) * Complex.I =
        ∑ l, (#{r | f r = l} : ℂ) * ((θ l : ℂ) * Complex.I) :=
      sum_fiber_card f (fun l => (θ l : ℂ) * Complex.I)
    have e2 : ∑ s, -((θ (g s) : ℂ) * Complex.I) =
        ∑ l, (#{s | g s = l} : ℂ) * -((θ l : ℂ) * Complex.I) :=
      sum_fiber_card g (fun l => -((θ l : ℂ) * Complex.I))
    rw [e1, e2, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    push_cast
    ring
  simp_rw [h]
  rw [integral_prod_exp_int]
  simp only [sub_eq_zero, Nat.cast_inj]

/-- Label assignments `(α, β)` to the factors of `∏ X_{j_r} ∏ X̄_{k_s}` that are balanced: each
phase `(j, α)` occurs as often among the `X` as among the `X̄`. -/
def cBal {q q' : ℕ} (P : ℕ) (j : Fin q → J) (k : Fin q' → J) :
    Finset ((Fin q → Fin P) × (Fin q' → Fin P)) :=
  {p | ∀ l : J × Fin P, #{r | (j r, p.1 r) = l} = #{s | (k s, p.2 s) = l}}

/-- **The phase average of `∏_r X_{j_r} ∏_s X̄_{k_s}`** counts balanced label assignments. -/
theorem integral_cMoment {q q' : ℕ} (j : Fin q → J) (k : Fin q' → J) :
    ∫ θ, (∏ r, cEntry P (j r) θ) * ∏ s, conj (cEntry P (k s) θ) ∂phaseAvg (J × Fin P) =
      (Real.sqrt P : ℂ)⁻¹ ^ (q + q') * #(cBal P j k) := by
  simp_rw [prod_cEntry, prod_conj_cEntry]
  have h : ∀ θ : J × Fin P → ℝ,
      ((Real.sqrt P : ℂ)⁻¹ ^ q *
        ∑ α : Fin q → Fin P, ∏ r, Complex.exp (θ (j r, α r) * Complex.I)) *
      ((Real.sqrt P : ℂ)⁻¹ ^ q' *
        ∑ β : Fin q' → Fin P, ∏ s, Complex.exp (-(θ (k s, β s) * Complex.I))) =
      (Real.sqrt P : ℂ)⁻¹ ^ (q + q') * ∑ p : (Fin q → Fin P) × (Fin q' → Fin P),
        (∏ r, Complex.exp (θ (j r, p.1 r) * Complex.I)) *
          ∏ s, Complex.exp (-(θ (k s, p.2 s) * Complex.I)) := by
    intro θ
    rw [pow_add, Fintype.sum_prod_type, mul_mul_mul_comm, sum_mul_sum]
  simp_rw [h]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    rw [sum_congr rfl fun p _ => integral_prod_exp_mul_prod_exp_neg
      (fun r => (j r, p.1 r)) (fun s => (k s, p.2 s))]
    rw [sum_boole]
    rfl
  · intro p _
    refine integrable_phaseAvg_of_continuous
      ((continuous_finset_prod _ fun r _ => by fun_prop).mul
        (continuous_finset_prod _ fun s _ => by fun_prop)) 1 fun θ => ?_
    rw [norm_mul, norm_prod, norm_prod]
    simp [Complex.norm_exp]

/-- The phase average vanishes unless there are as many `X` as `X̄`. -/
theorem integral_cMoment_eq_zero {q q' : ℕ} (j : Fin q → J) (k : Fin q' → J) (h : q ≠ q') :
    ∫ θ, (∏ r, cEntry P (j r) θ) * ∏ s, conj (cEntry P (k s) θ) ∂phaseAvg (J × Fin P) = 0 := by
  rw [integral_cMoment]
  have : cBal P j k = ∅ := by
    rw [cBal, filter_eq_empty_iff]
    intro p _ hp
    apply h
    have e1 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin q)))
      (t := (univ : Finset (J × Fin P))) (f := fun r => (j r, p.1 r)) (fun r _ => mem_univ _)
    have e2 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin q')))
      (t := (univ : Finset (J × Fin P))) (f := fun s => (k s, p.2 s)) (fun s _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at e1 e2
    exact e1.trans ((sum_congr rfl fun l _ => hp l).trans e2.symm)
  rw [this, card_empty]
  simp

/-- **The complex Gaussian Wick count**: pairings `σ` of the factors `X_{j_r}` with the conjugate
factors `X̄_{k_s}` joining equal entries, `k_{σ(r)} = j_r`.  It equals
`E[Z_{j_1} ⋯ Z_{j_q} Z̄_{k_1} ⋯ Z̄_{k_q}]` for independent standard complex Gaussians. -/
def cWick {q : ℕ} (j k : Fin q → J) : ℕ := #{σ : Equiv.Perm (Fin q) | ∀ r, k (σ r) = j r}

omit [Fintype J] in
lemma cWick_le_factorial {q : ℕ} (j k : Fin q → J) : cWick j k ≤ q.factorial := by
  calc cWick j k ≤ #(univ : Finset (Equiv.Perm (Fin q))) := card_filter_le _ _
    _ = q.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Every balanced assignment comes from a Wick pairing: `#balanced ≤ W · P^q`. -/
theorem card_cBal_le {q : ℕ} (j k : Fin q → J) : #(cBal P j k) ≤ cWick j k * P ^ q := by
  classical
  have hsurj : #(cBal P j k) ≤
      #(({σ : Equiv.Perm (Fin q) | ∀ r, k (σ r) = j r} : Finset _) ×ˢ
        (univ : Finset (Fin q → Fin P))) := by
    apply card_le_card_of_surjOn
      (fun p : Equiv.Perm (Fin q) × (Fin q → Fin P) => (p.2, p.2 ∘ p.1.symm))
    rintro ⟨α, β⟩ hab
    simp only [cBal, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hab
    have hcard : ∀ l, Fintype.card {r // (j r, α r) = l} = Fintype.card {s // (k s, β s) = l} := by
      intro l
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hab l
    let τ : Fin q ≃ Fin q := Equiv.ofFiberEquiv (fun l => Fintype.equivOfCardEq (hcard l))
    have hτ : ∀ r, (k (τ r), β (τ r)) = (j r, α r) :=
      Equiv.ofFiberEquiv_map (fun l => Fintype.equivOfCardEq (hcard l))
    refine ⟨(τ, α), ?_, ?_⟩
    · simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
        coe_univ, Set.mem_univ, and_true]
      intro r
      exact congrArg Prod.fst (hτ r)
    · simp only
      refine Prod.ext rfl (funext fun s => ?_)
      have := congrArg Prod.snd (hτ (τ.symm s))
      simp only [Equiv.apply_symm_apply] at this
      simp [this]
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hsurj
  exact hsurj

/-- Distinct labels on all factors give balanced assignments injectively:
`W · P(P-1)⋯(P-q+1) ≤ #balanced`. -/
theorem le_card_cBal {q : ℕ} (j k : Fin q → J) :
    cWick j k * P.descFactorial q ≤ #(cBal P j k) := by
  classical
  have hI : #({α | Function.Injective α} : Finset (Fin q → Fin P)) = P.descFactorial q := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hinj : #(({σ : Equiv.Perm (Fin q) | ∀ r, k (σ r) = j r} : Finset _) ×ˢ
      ({α | Function.Injective α} : Finset (Fin q → Fin P))) ≤ #(cBal P j k) := by
    apply card_le_card_of_injOn
      (fun p : Equiv.Perm (Fin q) × (Fin q → Fin P) => (p.2, p.2 ∘ p.1.symm))
    · rintro ⟨σ, α⟩ hp
      simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
        Set.mem_ofPred_eq] at hp
      simp only [cBal, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Function.comp_apply]
      intro l
      apply card_nbij' σ σ.symm
      · intro r hr
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
        rw [hp.1 r, Equiv.symm_apply_apply, hr]
      · intro s hs
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
        rw [← hs]
        have := hp.1 (σ.symm s)
        rw [Equiv.apply_symm_apply] at this
        rw [this]
      · intro r _; exact σ.symm_apply_apply r
      · intro s _; exact σ.apply_symm_apply s
    · rintro ⟨σ, α⟩ hp ⟨σ', α'⟩ _ heq
      simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
        Set.mem_ofPred_eq] at hp
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, h2⟩ := heq
      have : σ.symm = σ'.symm := Equiv.ext fun s => hp.2 (congrFun h2 s)
      simp only [Prod.mk.injEq, and_true]
      simpa using congrArg Equiv.symm this
  rw [card_product, hI] at hinj
  exact hinj

/-- `P^q ≤ P(P-1)⋯(P-q+1) + C(q,2) P^{q-1}`: at most `C(q,2)/P` of the label assignments have a
repeated label. -/
theorem pow_le_descFactorial_add (P q : ℕ) :
    P ^ q ≤ P.descFactorial q + q.choose 2 * P ^ (q - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : P * P.descFactorial q ≤ P.descFactorial (q + 1) + q * P ^ q := by
      rw [Nat.descFactorial_succ]
      rcases le_or_gt q P with h | h
      · calc P * P.descFactorial q = ((P - q) + q) * P.descFactorial q := by
              rw [Nat.sub_add_cancel h]
          _ = (P - q) * P.descFactorial q + q * P.descFactorial q := add_mul _ _ _
          _ ≤ (P - q) * P.descFactorial q + q * P ^ q :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow P q)) _
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
        simp
    have h2 : P * (q.choose 2 * P ^ (q - 1)) ≤ q.choose 2 * P ^ q := by
      rcases q with _ | q
      · simp
      · rw [Nat.add_sub_cancel]
        exact le_of_eq (by ring)
    calc P ^ (q + 1) = P * P ^ q := by ring
      _ ≤ P * (P.descFactorial q + q.choose 2 * P ^ (q - 1)) := Nat.mul_le_mul_left _ ih
      _ = P * P.descFactorial q + P * (q.choose 2 * P ^ (q - 1)) := by ring
      _ ≤ (P.descFactorial (q + 1) + q * P ^ q) + q.choose 2 * P ^ q := add_le_add h1 h2
      _ = P.descFactorial (q + 1) + (q + 1).choose 2 * P ^ (q + 1 - 1) := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel]
          ring

lemma one_sub_mul_pow_le_descFactorial (hP : 0 < P) (q : ℕ) :
    (1 - (q.choose 2 : ℝ) / P) * (P : ℝ) ^ q ≤ P.descFactorial q := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hD : ((P : ℝ) ^ q - q.choose 2 * (P : ℝ) ^ (q - 1)) ≤ P.descFactorial q := by
    have := pow_le_descFactorial_add P q
    have : ((P ^ q : ℕ) : ℝ) ≤ ((P.descFactorial q + q.choose 2 * P ^ (q - 1) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at this
    linarith
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hpow : (P : ℝ) ^ q = (P : ℝ) ^ (q - 1) * P := by
      rw [← pow_succ, Nat.sub_add_cancel hq]
    have hPP : (P : ℝ) / P = 1 := div_self hP'.ne'
    calc (1 - (q.choose 2 : ℝ) / P) * (P : ℝ) ^ q
        = (P : ℝ) ^ q - q.choose 2 * (P : ℝ) ^ (q - 1) := by
          rw [hpow]
          linear_combination (-(q.choose 2 : ℝ) * (P : ℝ) ^ (q - 1)) * hPP
      _ ≤ P.descFactorial q := hD

/-- With `q = q'`, the phase average is the real number `#balanced / P^q`. -/
theorem integral_cMoment_eq {q : ℕ} (hP : 0 < P) (j k : Fin q → J) :
    ∫ θ, (∏ r, cEntry P (j r) θ) * ∏ s, conj (cEntry P (k s) θ) ∂phaseAvg (J × Fin P) =
      (((#(cBal P j k) : ℝ) / (P : ℝ) ^ q : ℝ) : ℂ) := by
  rw [integral_cMoment]
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have : ((Real.sqrt P : ℂ)⁻¹) ^ (q + q) = ((((P : ℝ) ^ q)⁻¹ : ℝ) : ℂ) := by
    rw [← two_mul, pow_mul, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hP'.le]
    push_cast
    try rw [inv_pow]
  rw [this]
  push_cast
  ring

/-- **Complex entries: phase average vs. Wick count.**
`(1 - C(q,2)/P) · W ≤ ⟨X_{j_1}⋯X_{j_q} X̄_{k_1}⋯X̄_{k_q}⟩ ≤ W`, with `W = cWick j k`. -/
theorem cMoment_bounds {q : ℕ} (hP : 0 < P) (j k : Fin q → J) :
    (1 - (q.choose 2 : ℝ) / P) * cWick j k ≤ (#(cBal P j k) : ℝ) / (P : ℝ) ^ q ∧
      (#(cBal P j k) : ℝ) / (P : ℝ) ^ q ≤ cWick j k := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hPq : (0 : ℝ) < (P : ℝ) ^ q := pow_pos hP' q
  have hup : (#(cBal P j k) : ℝ) ≤ cWick j k * (P : ℝ) ^ q := by
    exact_mod_cast card_cBal_le (P := P) j k
  have hlow : (cWick j k : ℝ) * P.descFactorial q ≤ #(cBal P j k) := by
    exact_mod_cast le_card_cBal (P := P) j k
  constructor
  · rw [le_div_iff₀ hPq]
    calc (1 - (q.choose 2 : ℝ) / P) * cWick j k * (P : ℝ) ^ q
        = ((1 - (q.choose 2 : ℝ) / P) * (P : ℝ) ^ q) * cWick j k := by ring
      _ ≤ (P.descFactorial q : ℝ) * cWick j k :=
          mul_le_mul_of_nonneg_right (one_sub_mul_pow_le_descFactorial hP q) (Nat.cast_nonneg _)
      _ ≤ #(cBal P j k) := by linarith
  · rw [div_le_iff₀ hPq]
    exact hup

/-- **Complex entries, error bound**: `|⟨∏ X ∏ X̄⟩ - W| ≤ C(q,2)/P · W`. -/
theorem norm_cMoment_sub_cWick_le {q : ℕ} (hP : 0 < P) (j k : Fin q → J) :
    ‖(∫ θ, (∏ r, cEntry P (j r) θ) * ∏ s, conj (cEntry P (k s) θ) ∂phaseAvg (J × Fin P)) -
        cWick j k‖ ≤ (q.choose 2 : ℝ) / P * cWick j k := by
  rw [integral_cMoment_eq hP]
  obtain ⟨h1, h2⟩ := cMoment_bounds hP j k
  rw [show (((#(cBal P j k) : ℝ) / (P : ℝ) ^ q : ℝ) : ℂ) - (cWick j k : ℂ) =
      ((((#(cBal P j k) : ℝ) / (P : ℝ) ^ q) - cWick j k : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-- **Complex entries, explicit constant**: `|⟨∏ X ∏ X̄⟩ - W| ≤ C(q,2) · q! / P`. -/
theorem norm_cMoment_sub_cWick_le' {q : ℕ} (hP : 0 < P) (j k : Fin q → J) :
    ‖(∫ θ, (∏ r, cEntry P (j r) θ) * ∏ s, conj (cEntry P (k s) θ) ∂phaseAvg (J × Fin P)) -
        cWick j k‖ ≤ (q.choose 2 : ℝ) * q.factorial / P := by
  refine (norm_cMoment_sub_cWick_le hP j k).trans ?_
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hW : (cWick j k : ℝ) ≤ q.factorial := by exact_mod_cast cWick_le_factorial j k
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hP']
  exact mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)

end Complex

/-! ## Real entries -/

section Real

/-- The real entry `D_j(θ) = √(2/P) ∑_α cos θ_{jα}` of eq:Gij. -/
def rEntry (P : ℕ) (j : J) (θ : J × Fin P → ℝ) : ℝ :=
  Real.sqrt (2 / P) * ∑ α : Fin P, Real.cos (θ (j, α))

omit [Fintype J] [DecidableEq J] in
/-- `D_j` is `QuasiRandom.diagEntry` evaluated on the phases of entry `j`. -/
lemma rEntry_eq_diagEntry (j : J) (θ : J × Fin P → ℝ) :
    rEntry P j θ = diagEntry (fun α : Fin P => θ (j, α)) := by
  simp [rEntry, diagEntry]

/-- The weights of `D_j`: `(2P)^{-1/2}` on both signs of each of its phases. -/
def rW (P : ℕ) (j : J) (a : (J × Fin P) × Bool) : ℝ :=
  if a.1.1 = j then (Real.sqrt (2 * P))⁻¹ else 0

lemma sqrt_two_mul_inv_mul_two (hP : 0 < P) :
    (Real.sqrt (2 * P))⁻¹ * 2 = Real.sqrt (2 / P) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP'
  have hs2 : 0 < Real.sqrt 2 := by positivity
  field_simp
  nlinarith [h2]

lemma sqrt_two_mul_inv_sq (hP : 0 < P) :
    (Real.sqrt (2 * P))⁻¹ * (Real.sqrt (2 * P))⁻¹ = 1 / (2 * P) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]

omit [Fintype J] [DecidableEq J] in
lemma atomPhase_add_atomPhase {Λ : Type*} (θ : Λ → ℝ) (l : Λ) :
    atomPhase θ (l, true) + atomPhase θ (l, false) = 2 * Complex.cos (θ l : ℂ) := by
  rw [Complex.cos]
  simp only [atomPhase, sgn, Int.cast_one, Int.cast_neg]
  ring_nf

lemma factor_rW (hP : 0 < P) (j : J) (θ : J × Fin P → ℝ) :
    factor (fun a => (rW P j a : ℂ)) θ = (rEntry P j θ : ℂ) := by
  simp only [factor, rW, rEntry]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_eq_single j]
  · simp only [Fintype.sum_bool, eq_self_iff_true, if_true]
    rw [← sqrt_two_mul_inv_mul_two hP]
    push_cast
    rw [mul_assoc, mul_sum, mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [← mul_add, atomPhase_add_atomPhase] <;> ring_nf
  · intro j' _ hj'
    simp [hj']
  · simp

lemma pairCov_rW (hP : 0 < P) (j j' : J) :
    pairCov (rW P j) (rW P j') = if j = j' then 1 else 0 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hP0 : (P : ℝ) ≠ 0 := hP'.ne'
  simp only [pairCov, rW, flipAtom_fst]
  set c := (Real.sqrt (2 * (P : ℝ)))⁻¹ with hc
  have hcc : (P : ℝ) * (c * c) = 1 / 2 := by
    rw [hc, sqrt_two_mul_inv_sq hP]
    field_simp <;> ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_eq_single j]
  · simp only [Fintype.sum_bool]
    by_cases h : j = j' <;> simp [h] <;> linear_combination 2 * hcc
  · intro j'' _ h
    simp [h]
  · simp

/-- The real Gaussian Wick (Isserlis) count: perfect matchings of the factors that pair equal
entries.  It equals `E[g_{j_1} ⋯ g_{j_n}]` for independent standard real Gaussians `g_j`. -/
def rWick {n : ℕ} (j : Fin n → J) : ℕ := #{π ∈ matchings n | ∀ r, j (π r) = j r}

lemma wick_rW {n : ℕ} (hP : 0 < P) (j : Fin n → J) :
    wick (fun r => rW P (j r)) = rWick j := by
  rw [wick, rWick, ← sum_boole]
  refine sum_congr rfl fun π hπ => ?_
  have hπ' := mem_matchings.mp hπ
  simp_rw [pairCov_rW hP]
  rw [prod_boole]
  congr 1
  apply propext
  constructor
  · intro h r
    by_cases hr : r < π r
    · exact (h r (mem_firsts.mpr hr)).symm
    · have := h (π r) (mem_firsts.mpr (hπ'.lt_of_not_lt hr))
      rwa [hπ'.apply_apply] at this
  · intro h r _
    exact (h r).symm

/-- **Real entries: phase average vs. Wick count.**
`(1 - C(n/2,2)/P) · rWick j ≤ ⟨D_{j_1} ⋯ D_{j_n}⟩ ≤ rWick j`. -/
theorem rMoment_bounds {n : ℕ} (hP : 0 < P) (j : Fin n → J) :
    (∫ θ, ∏ r, rEntry P (j r) θ ∂phaseAvg (J × Fin P)) ≤ rWick j ∧
      (rWick j : ℝ) - ∫ θ, ∏ r, rEntry P (j r) θ ∂phaseAvg (J × Fin P) ≤
        ((n / 2).choose 2 : ℝ) / P * rWick j := by
  set v : Fin n → (J × Fin P) × Bool → ℝ := fun r => rW P (j r) with hv
  have hvnn : ∀ r a, 0 ≤ v r a := fun r a => by
    simp only [hv, rW]; split_ifs <;> positivity
  have hM : ∫ θ, ∏ r, rEntry P (j r) θ ∂phaseAvg (J × Fin P) = phaseSum v := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_prod_factor_ofReal v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [hv, Complex.ofReal_prod]
    exact prod_congr rfl fun r _ => (factor_rW hP (j r) θ).symm
  have hW : wick v = rWick j := wick_rW hP j
  have hH : ∀ r s l, ∑ b, v r (l, b) * v s (l, !b) ≤ (1 / P : ℝ) * pairCov (v r) (v s) := by
    intro r s l
    apply perLabel_le_of_replica hP _ _ (hvnn r) (hvnn s)
    · intro κ α α' b; rfl
    · intro κ α α' b; rfl
  rw [hM, ← hW]
  refine ⟨phaseSum_le_wick v hvnn, ?_⟩
  have := wick_sub_phaseSum_le v hvnn (1 / P) hH
  calc wick v - phaseSum v ≤ ((n / 2).choose 2 : ℝ) * (1 / P) * wick v := this
    _ = ((n / 2).choose 2 : ℝ) / P * wick v := by ring

end Real

end MellinAveraging.PhaseWick

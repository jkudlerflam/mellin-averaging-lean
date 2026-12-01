import Mathlib

/-!
# The secular polynomial and the Dixon–Anderson map: algebra

Fix `r` distinct reals `μ_0 < ⋯ < μ_{r-1}` (the spectrum of the `r × r` corner). For a bordered
Hermitian matrix `[[diag μ, w], [w†, a]]` the characteristic polynomial is the *secular
polynomial*
`(X - a) ∏_i (X - μ_i) - ∑_i q_i ∏_{l ≠ i} (X - μ_l)`, `q_i = |w_i|²`
(see `Secular.lean`). Here we study the inverse problem: given the `r + 1` roots `λ`, the data
`(q, a)` are recovered by the *Dixon–Anderson map*
`q_i(λ) = -∏_j (μ_i - λ_j) / ∏_{l ≠ i} (μ_i - μ_l)`, `a(λ) = ∑ λ_j - ∑ μ_i`.

Main results:
* `prod_X_sub_C_eq_secularPoly`: `∏_j (X - λ_j)` is the secular polynomial of `(q(λ), a(λ))`.
* `qOf_pos`: on the open interlacing chamber `λ_0 < μ_0 < λ_1 < ⋯ < μ_{r-1} < λ_r` all `q_i > 0`.
* `injOn_daMap`, `exists_daMap_eq`, `image_daMap_chamber`: the map is a bijection from the chamber
  onto `(0, ∞)^r × ℝ`.
* `sum_sq_eq`: the trace identity `∑ λ_j² = ∑ μ_i² + 2 ∑ q_i + a²`.
-/

open Polynomial Finset

namespace MellinAveraging.MinorsDensity

noncomputable section

/-! ### Elementary symmetric data of `∏ (X - x_j)` -/

section Coeff

variable {ι : Type*}

lemma monic_X_sq_mul_prod (s : Finset ι) (x : ι → ℝ) :
    (X ^ 2 * ∏ j ∈ s, (X - C (x j))).Monic :=
  (monic_X_pow 2).mul (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (x j))

lemma natDegree_X_sq_mul_prod (s : Finset ι) (x : ι → ℝ) :
    (X ^ 2 * ∏ j ∈ s, (X - C (x j))).natDegree = s.card + 2 := by
  rw [(monic_X_pow 2).natDegree_mul (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (x j)),
    natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (x j)]
  simp [add_comm]

variable [DecidableEq ι] in
/-- The two subleading coefficients of `∏ (X - x_j)` (shifted by `X²` to avoid truncated
subtraction): `-e₁` and `e₂ = ((∑ x)² - ∑ x²)/2`. -/
lemma coeff_X_sq_mul_prod (s : Finset ι) (x : ι → ℝ) :
    (X ^ 2 * ∏ j ∈ s, (X - C (x j))).coeff (s.card + 1) = -∑ j ∈ s, x j ∧
      (X ^ 2 * ∏ j ∈ s, (X - C (x j))).coeff s.card =
        ((∑ j ∈ s, x j) ^ 2 - ∑ j ∈ s, x j ^ 2) / 2 := by
  induction s using Finset.induction_on with
  | empty =>
    simp [coeff_X_pow]
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have htop : (X ^ 2 * ∏ j ∈ s, (X - C (x j))).coeff (s.card + 2) = 1 := by
      have := (monic_X_sq_mul_prod s x).coeff_natDegree
      rwa [natDegree_X_sq_mul_prod] at this
    have hrw : X ^ 2 * ∏ j ∈ insert a s, (X - C (x j)) =
        (X ^ 2 * ∏ j ∈ s, (X - C (x j))) * (X - C (x a)) := by
      rw [prod_insert ha]; ring
    rw [hrw, card_insert_of_notMem ha, sum_insert ha, sum_insert ha]
    constructor
    · rw [show s.card + 1 + 1 = (s.card + 1) + 1 by rfl, coeff_mul_X_sub_C, ih1,
        show s.card + 1 + 1 = s.card + 2 by rfl, htop]
      ring
    · rw [coeff_mul_X_sub_C, ih1, ih2]
      ring

end Coeff

/-! ### Definitions -/

variable {r : ℕ}

/-- The Vandermonde product `Δ(x) = ∏_{i<j} (x_j - x_i)`. -/
def vdm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∏ i, ∏ j ∈ Ioi i, (x j - x i)

/-- `w_i = ∏_{l ≠ i} (μ_i - μ_l)`. -/
def wgt (μ : Fin r → ℝ) (i : Fin r) : ℝ := ∏ l ∈ univ.erase i, (μ i - μ l)

/-- The weights `q_i(λ) = -∏_j (μ_i - λ_j) / w_i`. -/
def qOf (μ : Fin r → ℝ) (lam : Fin (r + 1) → ℝ) (i : Fin r) : ℝ :=
  -(∏ j, (μ i - lam j)) / wgt μ i

/-- `a(λ) = ∑ λ_j - ∑ μ_i` (the trace of the new diagonal entry). -/
def aOf (μ : Fin r → ℝ) (lam : Fin (r + 1) → ℝ) : ℝ := ∑ j, lam j - ∑ i, μ i

/-- The **Dixon–Anderson map** `λ ↦ (q_0(λ), …, q_{r-1}(λ), a(λ))`. -/
def daMap (μ : Fin r → ℝ) (lam : Fin (r + 1) → ℝ) : Fin (r + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (qOf μ lam) (aOf μ lam)

/-- The open interlacing chamber `λ_0 < μ_0 < λ_1 < μ_1 < ⋯ < μ_{r-1} < λ_r`. -/
def chamber (μ : Fin r → ℝ) : Set (Fin (r + 1) → ℝ) :=
  {lam | ∀ i : Fin r, lam i.castSucc < μ i ∧ μ i < lam i.succ}

/-- `(0, ∞)^r × ℝ`, with the last coordinate the unconstrained one. -/
def posOrthant (r : ℕ) : Set (Fin (r + 1) → ℝ) := {x | ∀ i : Fin r, 0 < x i.castSucc}

/-- The **secular polynomial** `(X - a) ∏_i (X - μ_i) - ∑_i q_i ∏_{l ≠ i} (X - μ_l)`. -/
def secularPoly (μ : Fin r → ℝ) (q : Fin r → ℝ) (a : ℝ) : ℝ[X] :=
  (X - C a) * ∏ i, (X - C (μ i)) - ∑ i, C (q i) * ∏ l ∈ univ.erase i, (X - C (μ l))

@[simp] lemma daMap_castSucc (μ : Fin r → ℝ) (lam : Fin (r + 1) → ℝ) (i : Fin r) :
    daMap μ lam i.castSucc = qOf μ lam i := by
  simp [daMap]

@[simp] lemma daMap_last (μ : Fin r → ℝ) (lam : Fin (r + 1) → ℝ) :
    daMap μ lam (Fin.last r) = aOf μ lam := by
  simp [daMap]

/-! ### Basic facts -/

lemma wgt_ne_zero {μ : Fin r → ℝ} (hμ : Function.Injective μ) (i : Fin r) : wgt μ i ≠ 0 := by
  rw [wgt, prod_ne_zero_iff]
  intro l hl
  exact sub_ne_zero.mpr fun h => (mem_erase.mp hl).1 (hμ h).symm

lemma eval_secularPoly_mu {μ : Fin r → ℝ} (q : Fin r → ℝ) (a : ℝ)
    (k : Fin r) : (secularPoly μ q a).eval (μ k) = -(q k * wgt μ k) := by
  have h1 : ∏ i, (μ k - μ i) = 0 := prod_eq_zero (mem_univ k) (sub_self _)
  have h2 : ∀ i ∈ univ, i ≠ k → q i * ∏ l ∈ univ.erase i, (μ k - μ l) = 0 := by
    intro i _ hik
    rw [prod_eq_zero (mem_erase.mpr ⟨fun h => hik h.symm, mem_univ k⟩) (sub_self _), mul_zero]
  simp only [secularPoly, eval_sub, eval_mul, eval_X, eval_C, eval_prod, eval_finsetSum, h1,
    mul_zero, zero_sub]
  rw [sum_eq_single k h2 (fun h => absurd (mem_univ k) h), wgt]

lemma secularPoly_monic (μ : Fin r → ℝ) (q : Fin r → ℝ) (a : ℝ) :
    (secularPoly μ q a).Monic ∧ (secularPoly μ q a).natDegree = r + 1 := by
  have hm : ((X - C a) * ∏ i, (X - C (μ i))).Monic :=
    (monic_X_sub_C a).mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (μ i))
  have hd : ((X - C a) * ∏ i, (X - C (μ i))).natDegree = r + 1 := by
    rw [(monic_X_sub_C a).natDegree_mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _),
      natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp [add_comm]
  have hlow : (∑ i, C (q i) * ∏ l ∈ univ.erase i, (X - C (μ l))).degree <
      ((X - C a) * ∏ i, (X - C (μ i))).degree := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    rw [degree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]
    simp only [degree_X_sub_C, sum_const, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    refine lt_of_le_of_lt (add_le_add degree_C_le le_rfl) ?_
    rw [zero_add]
    have : ((r - 1 : ℕ) : WithBot ℕ) < (r + 1 : ℕ) := by exact_mod_cast (by omega)
    simpa using this
  refine ⟨hm.sub_of_left hlow, ?_⟩
  rw [secularPoly, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlow), hd]

lemma secularPoly_injective {μ : Fin r → ℝ} (hμ : Function.Injective μ) {q q' : Fin r → ℝ}
    {a a' : ℝ} (h : secularPoly μ q a = secularPoly μ q' a') : q = q' ∧ a = a' := by
  have hq : q = q' := by
    funext k
    have h1 := congrArg (eval (μ k)) h
    rw [eval_secularPoly_mu, eval_secularPoly_mu, neg_inj] at h1
    exact mul_right_cancel₀ (wgt_ne_zero hμ k) h1
  subst hq
  refine ⟨rfl, ?_⟩
  have h2 : C (a' - a) * ∏ i, (X - C (μ i)) = 0 := by
    have := sub_eq_zero.mpr h
    rw [← this, secularPoly, secularPoly, C_sub]
    ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rw [C_eq_zero, sub_eq_zero] at h3
    exact h3.symm
  · exact absurd h3 (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (μ i)).ne_zero

/-- Two monic polynomials of the same degree `N + 1` with the same subleading coefficient
differ by a polynomial of degree `< N`. -/
lemma degree_sub_lt_of_nextCoeff_eq {p q : ℝ[X]} {N : ℕ} (hp : p.Monic) (hq : q.Monic)
    (hpd : p.natDegree = N + 1) (hqd : q.natDegree = N + 1) (h : p.nextCoeff = q.nextCoeff) :
    (p - q).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, sub_eq_zero]
  rcases lt_trichotomy m (N + 1) with h1 | h1 | h1
  · have hmN : m = N := by omega
    subst hmN
    rw [nextCoeff_of_natDegree_pos (by omega), nextCoeff_of_natDegree_pos (by omega), hpd,
      hqd] at h
    simpa using h
  · subst h1
    rw [show p.coeff (N + 1) = 1 by rw [← hpd]; exact hp.coeff_natDegree,
      show q.coeff (N + 1) = 1 by rw [← hqd]; exact hq.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- **The secular identity.** For any `λ`, the monic polynomial with roots `λ_j` is the secular
polynomial of `(q(λ), a(λ))`. -/
theorem prod_X_sub_C_eq_secularPoly {μ : Fin r → ℝ} (hμ : Function.Injective μ)
    (lam : Fin (r + 1) → ℝ) :
    ∏ j, (X - C (lam j)) = secularPoly μ (qOf μ lam) (aOf μ lam) := by
  set P : ℝ[X] := ∏ j, (X - C (lam j))
  set D := P - secularPoly μ (qOf μ lam) (aOf μ lam)
  have hPm : P.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (lam j)
  have hPd : P.natDegree = r + 1 := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp
  have hQm : ((X - C (aOf μ lam)) * ∏ i, (X - C (μ i))).Monic :=
    (monic_X_sub_C _).mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (μ i))
  have hQd : ((X - C (aOf μ lam)) * ∏ i, (X - C (μ i))).natDegree = r + 1 := by
    rw [(monic_X_sub_C _).natDegree_mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _),
      natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp [add_comm]
  have hnext : P.nextCoeff = ((X - C (aOf μ lam)) * ∏ i, (X - C (μ i))).nextCoeff := by
    rw [(monic_X_sub_C _).nextCoeff_mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _),
      nextCoeff_X_sub_C, prod_X_sub_C_nextCoeff, prod_X_sub_C_nextCoeff, aOf]
    ring
  have hD1 := degree_sub_lt_of_nextCoeff_eq hPm hQm hPd hQd hnext
  have hD2 : (∑ i, C (qOf μ lam i) * ∏ l ∈ univ.erase i, (X - C (μ l))).degree < r := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    rw [degree_prod_of_monic _ _ fun l _ => monic_X_sub_C _]
    simp only [degree_X_sub_C, sum_const, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    refine lt_of_le_of_lt (add_le_add degree_C_le le_rfl) ?_
    rw [zero_add]
    have hr : 0 < r := Fin.pos i
    have : ((r - 1 : ℕ) : WithBot ℕ) < (r : ℕ) := by exact_mod_cast (by omega)
    simpa using this
  have hDeq : D = (P - (X - C (aOf μ lam)) * ∏ i, (X - C (μ i))) +
      ∑ i, C (qOf μ lam i) * ∏ l ∈ univ.erase i, (X - C (μ l)) := by
    simp only [D, secularPoly]; ring
  have hDdeg : D.degree < r := by
    rw [hDeq]
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hD1 hD2)
  have hDeval : ∀ k, D.eval (μ k) = 0 := by
    intro k
    simp only [D, eval_sub, eval_secularPoly_mu, P, eval_prod, eval_sub, eval_X, eval_C]
    rw [qOf, div_mul_cancel₀ _ (wgt_ne_zero hμ k)]
    ring
  have hD0 : D = 0 := by
    by_contra hne
    refine hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero D hμ hDeval ?_)
    rw [Fintype.card_fin]
    exact (natDegree_lt_iff_degree_lt hne).mpr hDdeg
  exact sub_eq_zero.mp hD0

/-- **The trace identity** `∑ λ_j² = ∑ μ_i² + 2 ∑ q_i(λ) + a(λ)²`. -/
theorem sum_sq_eq {μ : Fin r → ℝ} (hμ : Function.Injective μ) (lam : Fin (r + 1) → ℝ) :
    ∑ j, lam j ^ 2 = ∑ i, μ i ^ 2 + 2 * ∑ i, qOf μ lam i + aOf μ lam ^ 2 := by
  have hid := congrArg (fun p => (X ^ 2 * p).coeff (r + 1)) (prod_X_sub_C_eq_secularPoly hμ lam)
  have hL := (coeff_X_sq_mul_prod (univ : Finset (Fin (r + 1))) lam).2
  rw [card_univ, Fintype.card_fin] at hL
  rw [hL] at hid
  have hQ := coeff_X_sq_mul_prod (univ : Finset (Fin r)) μ
  rw [card_univ, Fintype.card_fin] at hQ
  have hsum : (X ^ 2 * ∑ i, C (qOf μ lam i) * ∏ l ∈ univ.erase i, (X - C (μ l))).coeff (r + 1)
      = ∑ i, qOf μ lam i := by
    rw [mul_sum, finsetSum_coeff]
    refine sum_congr rfl fun i _ => ?_
    have hr : 0 < r := Fin.pos i
    have hmon := (monic_X_sq_mul_prod (univ.erase i) μ).coeff_natDegree
    rw [natDegree_X_sq_mul_prod, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      show r - 1 + 2 = r + 1 by omega] at hmon
    rw [show X ^ 2 * (C (qOf μ lam i) * ∏ l ∈ univ.erase i, (X - C (μ l))) =
      C (qOf μ lam i) * (X ^ 2 * ∏ l ∈ univ.erase i, (X - C (μ l))) by ring, coeff_C_mul, hmon,
      mul_one]
  have hmain : (X ^ 2 * ((X - C (aOf μ lam)) * ∏ i, (X - C (μ i)))).coeff (r + 1) =
      ((∑ i, μ i) ^ 2 - ∑ i, μ i ^ 2) / 2 + aOf μ lam * ∑ i, μ i := by
    rw [show X ^ 2 * ((X - C (aOf μ lam)) * ∏ i, (X - C (μ i))) =
      (X ^ 2 * ∏ i, (X - C (μ i))) * (X - C (aOf μ lam)) by ring, coeff_mul_X_sub_C, hQ.1, hQ.2]
    ring
  rw [secularPoly, mul_sub, coeff_sub, hmain, hsum] at hid
  have ha : ∑ j, lam j = aOf μ lam + ∑ i, μ i := by rw [aOf]; ring
  rw [ha] at hid
  nlinarith [hid]

/-! ### Signs on the chamber -/

lemma prod_eq_neg_one_pow_mul_abs {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ s, f j ≠ 0) :
    ∏ j ∈ s, f j = (-1) ^ (s.filter fun j => f j < 0).card * ∏ j ∈ s, |f j| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, filter_insert,
      ih fun j hj => hf j (mem_insert_of_mem hj)]
    have hfa := hf a (mem_insert_self a s)
    by_cases hneg : f a < 0
    · rw [if_pos hneg, card_insert_of_notMem (fun h => ha (mem_filter.mp h).1),
        abs_of_neg hneg, pow_succ]
      ring
    · rw [if_neg hneg, abs_of_nonneg (not_lt.mp hneg)]
      ring

lemma strictMono_of_mem_chamber {μ : Fin r → ℝ} {lam : Fin (r + 1) → ℝ}
    (hlam : lam ∈ chamber μ) : StrictMono lam :=
  Fin.strictMono_iff_lt_succ.mpr fun i => (hlam i).1.trans (hlam i).2

/-- `w_i` has sign `(-1)^(r - 1 - i)`. -/
lemma wgt_eq_sign {μ : Fin r → ℝ} (hμ : StrictMono μ) (i : Fin r) :
    wgt μ i = (-1) ^ (r - 1 - (i : ℕ)) * ∏ l ∈ univ.erase i, |μ i - μ l| := by
  rw [wgt, prod_eq_neg_one_pow_mul_abs]
  · congr 2
    have : ((univ.erase i).filter fun l => μ i - μ l < 0) = Ioi i := by
      ext l
      simp only [mem_filter, mem_erase, mem_univ, and_true, sub_neg, mem_Ioi]
      constructor
      · rintro ⟨-, h⟩; exact hμ.lt_iff_lt.mp h
      · intro h; exact ⟨(ne_of_lt h).symm, hμ h⟩
    rw [this, Fin.card_Ioi]
  · intro l hl
    exact sub_ne_zero.mpr fun h => (mem_erase.mp hl).1 (hμ.injective h).symm

lemma mu_sub_lam_ne_zero {μ : Fin r → ℝ} {lam : Fin (r + 1) → ℝ} (hlam : lam ∈ chamber μ)
    (i : Fin r) (j : Fin (r + 1)) : μ i - lam j ≠ 0 := by
  have hmono := strictMono_of_mem_chamber hlam
  refine sub_ne_zero.mpr fun h => ?_
  rcases le_or_gt j i.castSucc with hj | hj
  · exact (lt_irrefl (lam j)) (h ▸ (hmono.monotone hj).trans_lt (hlam i).1)
  · have := (hlam i).2.trans_le (hmono.monotone (Fin.castSucc_lt_iff_succ_le.mp hj))
    exact (lt_irrefl (μ i)) (h ▸ this)

/-- On the chamber, `∏_j (μ_i - λ_j)` has sign `(-1)^(r - i)`. -/
lemma prod_mu_sub_lam_eq_sign {μ : Fin r → ℝ} {lam : Fin (r + 1) → ℝ} (hlam : lam ∈ chamber μ)
    (i : Fin r) :
    ∏ j, (μ i - lam j) = (-1) ^ (r - (i : ℕ)) * ∏ j, |μ i - lam j| := by
  have hmono := strictMono_of_mem_chamber hlam
  have key : ∀ j, μ i < lam j ↔ i.castSucc < j := by
    intro j
    constructor
    · intro h
      by_contra hj
      exact absurd h (not_lt.mpr ((hmono.monotone (not_lt.mp hj)).trans (hlam i).1.le))
    · intro h
      exact (hlam i).2.trans_le (hmono.monotone (Fin.castSucc_lt_iff_succ_le.mp h))
  rw [prod_eq_neg_one_pow_mul_abs _ _ fun j _ => mu_sub_lam_ne_zero hlam i j]
  congr 2
  have : (univ.filter fun j => μ i - lam j < 0) = Ioi i.castSucc := by
    ext j
    simp [key]
  rw [this, Fin.card_Ioi]
  simp

/-- On the interlacing chamber all weights `q_i(λ)` are positive. -/
theorem qOf_pos {μ : Fin r → ℝ} (hμ : StrictMono μ) {lam : Fin (r + 1) → ℝ}
    (hlam : lam ∈ chamber μ) (i : Fin r) : 0 < qOf μ lam i := by
  have hA : 0 < ∏ j, |μ i - lam j| :=
    prod_pos fun j _ => abs_pos.mpr (mu_sub_lam_ne_zero hlam i j)
  have hB : 0 < ∏ l ∈ univ.erase i, |μ i - μ l| :=
    prod_pos fun l hl => abs_pos.mpr (sub_ne_zero.mpr fun h =>
      (mem_erase.mp hl).1 (hμ.injective h).symm)
  have hs : ((-1 : ℝ) ^ (r - 1 - (i : ℕ))) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hi : r - (i : ℕ) = (r - 1 - (i : ℕ)) + 1 := by have := i.2; omega
  rw [qOf, prod_mu_sub_lam_eq_sign hlam i, wgt_eq_sign hμ i, hi, pow_succ]
  rw [show -((-1 : ℝ) ^ (r - 1 - (i : ℕ)) * -1 * ∏ j, |μ i - lam j|) =
    (-1) ^ (r - 1 - (i : ℕ)) * ∏ j, |μ i - lam j| by ring, mul_div_mul_left _ _ hs]
  exact div_pos hA hB

/-! ### Injectivity and surjectivity -/

/-- The Dixon–Anderson map is injective on the chamber. -/
theorem injOn_daMap {μ : Fin r → ℝ} (hμ : Function.Injective μ) :
    Set.InjOn (daMap μ) (chamber μ) := by
  intro lam hlam lam' hlam' h
  have hq : qOf μ lam = qOf μ lam' := funext fun i => by
    simpa using congrFun h i.castSucc
  have ha : aOf μ lam = aOf μ lam' := by simpa using congrFun h (Fin.last r)
  have hP : ∏ j, (X - C (lam j)) = ∏ j, (X - C (lam' j)) := by
    rw [prod_X_sub_C_eq_secularPoly hμ, prod_X_sub_C_eq_secularPoly hμ, hq, ha]
  have hsub : ∀ l l' : Fin (r + 1) → ℝ, ∏ j, (X - C (l j)) = ∏ j, (X - C (l' j)) →
      Set.range l' ⊆ Set.range l := by
    rintro l l' hll' _ ⟨k, rfl⟩
    have h1 := congrArg (eval (l' k)) hll'
    have h0 : ∏ j, eval (l' k) (X - C (l' j)) = 0 :=
      prod_eq_zero (mem_univ k) (by simp)
    rw [eval_prod, eval_prod, h0, prod_eq_zero_iff] at h1
    obtain ⟨j, _, hj⟩ := h1
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩
  exact (StrictMono.range_inj_of_wellFoundedLT (strictMono_of_mem_chamber hlam)
    (strictMono_of_mem_chamber hlam')).mp (subset_antisymm (hsub _ _ hP.symm) (hsub _ _ hP))

/-- A polynomial taking values of opposite signs at `p < p'` has a root strictly between. -/
lemma exists_root_of_mul_neg (f : ℝ[X]) {p p' : ℝ} (hpp : p < p')
    (h : f.eval p * f.eval p' < 0) : ∃ z ∈ Set.Ioo p p', f.eval z = 0 := by
  have hc : ContinuousOn (fun x => f.eval x) (Set.Icc p p') := f.continuous.continuousOn
  rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Ioo' hpp.le hc ⟨h2, h1⟩
  · exact intermediate_value_Ioo hpp.le hc ⟨h1, h2⟩

/-- A monic polynomial of positive degree is eventually positive. -/
lemma exists_gt_eval_pos (f : ℝ[X]) (hf : f.Monic) (hd : 0 < f.natDegree) (c : ℝ) :
    ∃ M, c < M ∧ 0 < f.eval M := by
  have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg f
    (by rw [degree_eq_natDegree hf.ne_zero]; exact_mod_cast hd)
    (by rw [hf.leadingCoeff]; norm_num)
  exact ((Filter.eventually_gt_atTop c).and (ht.eventually (Filter.eventually_gt_atTop 0))).exists

/-- At `-∞` a monic polynomial of degree `N` has the sign of `(-1)^N`. -/
lemma exists_lt_eval_sign (f : ℝ[X]) (hf : f.Monic) (hd : 0 < f.natDegree) (c : ℝ) :
    ∃ M, M < c ∧ 0 < (-1) ^ f.natDegree * f.eval M := by
  set N := f.natDegree
  set g : ℝ[X] := C ((-1) ^ N) * f.comp (-X)
  have hX : (-X : ℝ[X]).natDegree = 1 := by rw [natDegree_neg, natDegree_X]
  have hcomp_deg : (f.comp (-X)).natDegree = N := by rw [natDegree_comp, hX, mul_one]
  have hcomp_lc : (f.comp (-X)).leadingCoeff = (-1) ^ N := by
    rw [leadingCoeff_comp (by rw [hX]; norm_num), hf.leadingCoeff, leadingCoeff_neg,
      leadingCoeff_X, one_mul]
  have hs : ((-1 : ℝ) ^ N) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hg_monic : g.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hcomp_lc, ← mul_pow]
    norm_num
  have hg_deg : g.natDegree = N := by rw [natDegree_C_mul hs, hcomp_deg]
  obtain ⟨M, hM, hgM⟩ := exists_gt_eval_pos g hg_monic (by rw [hg_deg]; exact hd) (-c)
  refine ⟨-M, by linarith, ?_⟩
  simpa [g, eval_comp] using hgM

/-- **Surjectivity**: every `(q, a)` with all `q_i > 0` is the image of a point of the chamber. -/
theorem exists_daMap_eq {μ : Fin r → ℝ} (hμ : StrictMono μ) {x : Fin (r + 1) → ℝ}
    (hx : x ∈ posOrthant r) : ∃ lam ∈ chamber μ, daMap μ lam = x := by
  set q : Fin r → ℝ := fun i => x i.castSucc
  set a := x (Fin.last r)
  set f := secularPoly μ q a
  obtain ⟨hfm, hfd⟩ := secularPoly_monic μ q a
  have hsq : ∀ m : ℕ, ((-1 : ℝ) ^ m) ^ 2 = 1 := fun m => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  -- the sign of `f` at `μ_k` is `(-1)^(r-k)`
  have hsignμ : ∀ k : Fin r, 0 < (-1) ^ (r - (k : ℕ)) * f.eval (μ k) := by
    intro k
    have hB : 0 < ∏ l ∈ univ.erase k, |μ k - μ l| :=
      prod_pos fun l hl => abs_pos.mpr (sub_ne_zero.mpr fun h =>
        (mem_erase.mp hl).1 (hμ.injective h).symm)
    have hk : r - (k : ℕ) = (r - 1 - (k : ℕ)) + 1 := by have := k.2; omega
    rw [eval_secularPoly_mu, wgt_eq_sign hμ k, hk, pow_succ]
    have hqk : 0 < q k := hx k
    have : (-1 : ℝ) ^ (r - 1 - (k : ℕ)) * -1 *
        -(q k * ((-1) ^ (r - 1 - (k : ℕ)) * ∏ l ∈ univ.erase k, |μ k - μ l|)) =
        ((-1 : ℝ) ^ (r - 1 - (k : ℕ))) ^ 2 * (q k * ∏ l ∈ univ.erase k, |μ k - μ l|) := by
      ring
    rw [this, hsq, one_mul]
    exact mul_pos hqk hB
  -- far points
  set c := ∑ i, |μ i|
  have hμc : ∀ i, μ i ≤ c := fun i =>
    (le_abs_self _).trans (single_le_sum (fun j _ => abs_nonneg (μ j)) (mem_univ i))
  have hμc' : ∀ i, -c ≤ μ i := fun i => by
    have := (neg_abs_le (μ i)).trans' (neg_le_neg
      (single_le_sum (fun j _ => abs_nonneg (μ j)) (mem_univ i)))
    exact this
  have hc0 : 0 ≤ c := sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨M, hM, hfM⟩ := exists_gt_eval_pos f hfm (by rw [show f.natDegree = r + 1 from hfd]; omega) c
  obtain ⟨M', hM', hfM'⟩ := exists_lt_eval_sign f hfm
    (by rw [show f.natDegree = r + 1 from hfd]; omega) (-c)
  rw [hfd] at hfM'
  -- the brackets
  let lower : Fin (r + 1) → ℝ := fun k =>
    if h : (k : ℕ) = 0 then M' else μ ⟨(k : ℕ) - 1, by have := k.2; omega⟩
  let upper : Fin (r + 1) → ℝ := fun k =>
    if h : (k : ℕ) = r then M else μ ⟨k, by have := k.2; omega⟩
  have hlow_sign : ∀ k : Fin (r + 1), 0 < (-1) ^ (r - (k : ℕ)) * (-1) * f.eval (lower k) := by
    intro k
    by_cases hk : (k : ℕ) = 0
    · simp only [lower, hk, ↓reduceDIte, Nat.sub_zero]
      rw [← pow_succ]; exact hfM'
    · simp only [lower, hk, ↓reduceDIte]
      have := hsignμ ⟨(k : ℕ) - 1, by omega⟩
      have hk' : r - ((k : ℕ) - 1) = (r - (k : ℕ)) + 1 := by have := k.2; omega
      simp only [hk'] at this
      rw [← pow_succ]; exact this
  have hup_sign : ∀ k : Fin (r + 1), 0 < (-1) ^ (r - (k : ℕ)) * f.eval (upper k) := by
    intro k
    by_cases hk : (k : ℕ) = r
    · simp only [upper, hk, ↓reduceDIte, Nat.sub_self, pow_zero, one_mul]
      exact hfM
    · simp only [upper, hk, ↓reduceDIte]
      exact hsignμ ⟨k, by omega⟩
  have hlu : ∀ k : Fin (r + 1), lower k < upper k := by
    intro k
    simp only [lower, upper]
    split_ifs with h1 h2 h2
    · linarith
    · linarith [hμc' ⟨k, by omega⟩]
    · linarith [hμc ⟨(k : ℕ) - 1, by omega⟩]
    · exact hμ (Fin.mk_lt_mk.mpr (by omega))
  have hroot : ∀ k : Fin (r + 1), ∃ z ∈ Set.Ioo (lower k) (upper k), f.eval z = 0 := by
    intro k
    refine exists_root_of_mul_neg f (hlu k) ?_
    have h1 := hlow_sign k
    have h2 := hup_sign k
    have h3 := mul_pos h1 h2
    have : (-1) ^ (r - (k : ℕ)) * (-1) * f.eval (lower k) *
        ((-1) ^ (r - (k : ℕ)) * f.eval (upper k)) =
        -(((-1 : ℝ) ^ (r - (k : ℕ))) ^ 2 * (f.eval (lower k) * f.eval (upper k))) := by ring
    rw [this, hsq, one_mul] at h3
    linarith
  choose lam hlam hlam0 using hroot
  have hch : lam ∈ chamber μ := by
    intro i
    constructor
    · have := (hlam i.castSucc).2
      simpa [upper, i.2.ne] using this
    · have := (hlam i.succ).1
      simpa [lower] using this
  -- `f` is the monic polynomial with roots `λ`
  have hmono := strictMono_of_mem_chamber hch
  have hfP : f = ∏ j, (X - C (lam j)) := by
    have hPm : (∏ j, (X - C (lam j))).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    have hPd : (∏ j, (X - C (lam j))).natDegree = r + 1 := by
      rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]; simp
    set g := f - ∏ j, (X - C (lam j))
    have hgdeg : g.degree < (r + 1 : ℕ) := by
      have := degree_sub_lt_left (p := f) (q := ∏ j, (X - C (lam j)))
        (by rw [degree_eq_natDegree hfm.ne_zero, degree_eq_natDegree hPm.ne_zero, hfd, hPd])
        hfm.ne_zero (by rw [hfm.leadingCoeff, hPm.leadingCoeff])
      rwa [degree_eq_natDegree hfm.ne_zero, hfd] at this
    have hgev : ∀ k, g.eval (lam k) = 0 := by
      intro k
      simp only [g, eval_sub, hlam0 k, eval_prod, eval_X, eval_C, zero_sub, neg_eq_zero]
      exact prod_eq_zero (mem_univ k) (sub_self _)
    by_contra hne
    have hg0 : g ≠ 0 := fun h => hne (sub_eq_zero.mp h)
    refine hg0 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero g hmono.injective hgev ?_)
    rw [Fintype.card_fin]
    exact (natDegree_lt_iff_degree_lt hg0).mpr hgdeg
  rw [prod_X_sub_C_eq_secularPoly hμ.injective] at hfP
  obtain ⟨hq, ha⟩ := secularPoly_injective hμ.injective hfP
  refine ⟨lam, hch, ?_⟩
  funext k
  induction k using Fin.lastCases with
  | last => simp [← ha, a]
  | cast i => simp [← hq, q]

/-- The Dixon–Anderson map sends the chamber onto `(0, ∞)^r × ℝ`. -/
theorem image_daMap_chamber {μ : Fin r → ℝ} (hμ : StrictMono μ) :
    daMap μ '' chamber μ = posOrthant r := by
  ext x
  constructor
  · rintro ⟨lam, hlam, rfl⟩ i
    simpa using qOf_pos hμ hlam i
  · intro hx
    obtain ⟨lam, hlam, h⟩ := exists_daMap_eq hμ hx
    exact ⟨lam, hlam, h⟩

end

end MellinAveraging.MinorsDensity

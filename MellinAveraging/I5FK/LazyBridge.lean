import Mathlib

/-!
# Lazy random-walk bridges (work in progress)
-/

open Real MeasureTheory

noncomputable section

namespace MellinAveraging.I5FK

/-- Step values `-1, 0, +1`. -/
def stepVal : Fin 3 → ℤ := ![-1, 0, 1]

/-- Step weights of the lazy walk: `p/2, 1-p, p/2`. -/
def stepWt (p : ℝ) : Fin 3 → ℝ := ![p / 2, 1 - p, p / 2]

/-- Weight of a step sequence. -/
def pathWt (p : ℝ) {N : ℕ} (ε : Fin N → Fin 3) : ℝ := ∏ j, stepWt p (ε j)

/-- Position `S_j` after `j` steps (`S_0 = 0`). -/
def pos {N : ℕ} (ε : Fin N → Fin 3) (j : ℕ) : ℤ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N => (k : ℕ) < j), stepVal (ε k)

/-- One-step characteristic function. -/
def chi (p ξ : ℝ) : ℝ := 1 - p + p * Real.cos ξ

/-- Return probability `P(S_N = 0)`. -/
def retProb (p : ℝ) (N : ℕ) : ℝ :=
  ∑ ε : Fin N → Fin 3, pathWt p ε * (if pos ε N = 0 then 1 else 0)

/-- Unnormalised two-point function of the bridge. -/
def twoPoint (p θ : ℝ) (N j j' : ℕ) : ℂ :=
  ∑ ε : Fin N → Fin 3, ((pathWt p ε : ℂ) * (if pos ε N = 0 then 1 else 0)) *
    Complex.exp (Complex.I * θ * (((pos ε j : ℝ) : ℂ) - ((pos ε j' : ℝ) : ℂ)))

/-- Unnormalised Fourier transform of the occupation measure. -/
def ellHat (θ : ℝ) {N : ℕ} (ε : Fin N → Fin 3) : ℂ :=
  ∑ j : Fin N, Complex.exp (Complex.I * θ * ((pos ε j : ℝ) : ℂ))

/-! ## 1. Bounds on the one-step characteristic function -/

lemma chi_eq (p ξ : ℝ) : chi p ξ = 1 - p * (1 - Real.cos ξ) := by unfold chi; ring

lemma chi_le_exp (p ξ : ℝ) : chi p ξ ≤ Real.exp (-p * (1 - Real.cos ξ)) := by
  rw [chi_eq]; have := Real.add_one_le_exp (-p * (1 - Real.cos ξ)); linarith

lemma exp_neg_two_mul_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    Real.exp (-2 * y) ≤ 1 - y := by
  have h := Real.add_one_le_exp (2 * y)
  have hpos := Real.exp_pos (2 * y)
  rw [show -2 * y = -(2 * y) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ hpos]
  nlinarith

lemma one_sub_cos_nonneg (ξ : ℝ) : 0 ≤ 1 - Real.cos ξ := by
  linarith [Real.cos_le_one ξ]

lemma one_sub_cos_le_two (ξ : ℝ) : 1 - Real.cos ξ ≤ 2 := by
  linarith [Real.neg_one_le_cos ξ]

theorem chi_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 4) (ξ : ℝ) :
    Real.exp (-2 * p * (1 - Real.cos ξ)) ≤ chi p ξ ∧
      chi p ξ ≤ Real.exp (-p * (1 - Real.cos ξ)) ∧ 1 / 2 ≤ chi p ξ := by
  have h0 := one_sub_cos_nonneg ξ
  have h2 := one_sub_cos_le_two ξ
  refine ⟨?_, chi_le_exp p ξ, ?_⟩
  · rw [chi_eq, mul_assoc]
    exact exp_neg_two_mul_le (mul_nonneg hp0 h0) (by nlinarith)
  · rw [chi_eq]; nlinarith

lemma chi_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 4) (ξ : ℝ) : 0 < chi p ξ := by
  linarith [(chi_bounds hp0 hp1 ξ).2.2]

lemma continuous_chi (p : ℝ) : Continuous (chi p) := by
  unfold chi; fun_prop

/-! ## 2. Fourier formulas -/

/-- `∫_{-π}^{π} e^{iφn} dφ = 2π·1{n=0}`. -/
lemma integral_exp_int (n : ℤ) :
    ∫ φ in (-π)..π, Complex.exp (Complex.I * φ * n) = if n = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp; ring
  · have hc : Complex.I * n ≠ 0 := by simp [hn]
    have key := integral_exp_mul_complex (a := -π) (b := π) hc
    have hfun : (fun φ : ℝ => Complex.exp (Complex.I * φ * n)) =
        fun φ : ℝ => Complex.exp (Complex.I * n * φ) := by ext φ; ring_nf
    rw [hfun, key]
    have : Complex.exp (Complex.I * n * (π : ℝ)) = Complex.exp (Complex.I * n * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

/-- `1{n = 0} = (1/2π) ∫_{-π}^{π} e^{iφn} dφ`. -/
lemma indicator_eq_integral (n : ℤ) :
    (if n = 0 then (1 : ℂ) else 0) =
      (1 / (2 * π) : ℂ) * ∫ φ in (-π)..π, Complex.exp (Complex.I * φ * n) := by
  rw [integral_exp_int]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  split_ifs
  · field_simp
  · simp

/-- One-step characteristic function as a sum over the three steps. -/
lemma sum_step (p ξ : ℝ) :
    ∑ e : Fin 3, (stepWt p e : ℂ) * Complex.exp (Complex.I * (ξ * stepVal e)) =
      (chi p ξ : ℂ) := by
  rw [Fin.sum_univ_three]
  simp only [stepWt, stepVal, chi, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  rw [Complex.cos]
  simp only [mul_zero, Complex.exp_zero, mul_one, mul_neg]
  ring_nf

/-- Product formula: `∑_ε w(ε) e^{i Σ_k ξ_k v(ε_k)} = ∏_k χ(ξ_k)`. -/
lemma sum_pathWt_exp (p : ℝ) {N : ℕ} (ξ : Fin N → ℝ) :
    ∑ ε : Fin N → Fin 3, (pathWt p ε : ℂ) *
        Complex.exp (Complex.I * ∑ k, (ξ k * stepVal (ε k) : ℂ)) =
      ∏ k, (chi p (ξ k) : ℂ) := by
  simp_rw [← sum_step, Fintype.prod_sum, pathWt, Complex.ofReal_prod, Finset.mul_sum,
    Complex.exp_sum, ← Finset.prod_mul_distrib]

lemma pos_eq_sum_ite {N : ℕ} (ε : Fin N → Fin 3) (j : ℕ) :
    pos ε j = ∑ k : Fin N, if (k : ℕ) < j then stepVal (ε k) else 0 := by
  unfold pos; rw [Finset.sum_filter]

lemma pos_N {N : ℕ} (ε : Fin N → Fin 3) : pos ε N = ∑ k : Fin N, stepVal (ε k) := by
  rw [pos_eq_sum_ite]; exact Finset.sum_congr rfl (fun k _ => if_pos k.isLt)

/-- The phase identity `φ S_N + θ (S_j - S_{j'}) = Σ_k (φ - θ·1{j ≤ k < j'}) v(ε_k)`. -/
lemma phase_eq {N : ℕ} (ε : Fin N → Fin 3) {j j' : ℕ} (hjj : j ≤ j') (φ θ : ℝ) :
    φ * (pos ε N : ℝ) + θ * ((pos ε j : ℝ) - pos ε j') =
      ∑ k : Fin N, (φ - if j ≤ (k : ℕ) ∧ (k : ℕ) < j' then θ else 0) * (stepVal (ε k) : ℝ) := by
  rw [pos_N, pos_eq_sum_ite ε j, pos_eq_sum_ite ε j']
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> first | ring1 | (exfalso; omega)

lemma card_filter_Ico {N j j' : ℕ} (hj' : j' ≤ N) :
    (Finset.univ.filter (fun k : Fin N => j ≤ (k : ℕ) ∧ (k : ℕ) < j')).card = j' - j := by
  rw [← Nat.card_Ico j j']
  apply Finset.card_bij (fun k _ => (k : ℕ))
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_Ico]; omega
  · intro a _ b _ h; exact Fin.ext h
  · intro b hb; simp only [Finset.mem_Ico] at hb
    exact ⟨⟨b, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩

lemma prod_chi_ite (p φ θ : ℝ) {N j j' : ℕ} (hj' : j' ≤ N) :
    ∏ k : Fin N, chi p (φ - if j ≤ (k : ℕ) ∧ (k : ℕ) < j' then θ else 0) =
      chi p φ ^ (N - (j' - j)) * chi p (φ - θ) ^ (j' - j) := by
  have h : ∀ k : Fin N, chi p (φ - if j ≤ (k : ℕ) ∧ (k : ℕ) < j' then θ else 0) =
      if j ≤ (k : ℕ) ∧ (k : ℕ) < j' then chi p (φ - θ) else chi p φ := by
    intro k; split_ifs <;> simp
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, card_filter_Ico hj', mul_comm]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun k : Fin N => j ≤ (k : ℕ) ∧ (k : ℕ) < j')
  rw [card_filter_Ico hj', Finset.card_univ, Fintype.card_fin] at this
  omega

lemma twoPoint_eq_integral_prod (p θ : ℝ) {N j j' : ℕ} (hjj : j ≤ j') :
    twoPoint p θ N j j' = (1 / (2 * π) : ℂ) * ∫ φ in (-π)..π,
      ∏ k : Fin N, (chi p (φ - if j ≤ (k : ℕ) ∧ (k : ℕ) < j' then θ else 0) : ℂ) := by
  have step1 : twoPoint p θ N j j' = ∑ ε : Fin N → Fin 3, (1 / (2 * π) : ℂ) *
      ∫ φ in (-π)..π, (pathWt p ε : ℂ) * Complex.exp (Complex.I * ∑ k,
        (((φ - if j ≤ (k : ℕ) ∧ (k : ℕ) < j' then θ else 0 : ℝ) : ℂ) * (stepVal (ε k) : ℂ))) := by
    unfold twoPoint
    refine Finset.sum_congr rfl (fun ε _ => ?_)
    have hcongr : ∀ φ : ℝ, (pathWt p ε : ℂ) * Complex.exp (Complex.I * ∑ k,
        (((φ - if j ≤ (k : ℕ) ∧ (k : ℕ) < j' then θ else 0 : ℝ) : ℂ) * (stepVal (ε k) : ℂ))) =
        (pathWt p ε : ℂ) * Complex.exp (Complex.I * φ * (pos ε N : ℤ)) *
          Complex.exp (Complex.I * θ * (((pos ε j : ℝ) : ℂ) - ((pos ε j' : ℝ) : ℂ))) := by
      intro φ
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      have h := congrArg (fun x : ℝ => (x : ℂ)) (phase_eq ε hjj φ θ)
      push_cast at h ⊢
      linear_combination (-Complex.I) * h
    simp_rw [hcongr]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      indicator_eq_integral]
    ring
  rw [step1, ← Finset.mul_sum, ← intervalIntegral.integral_finsetSum]
  · congr 1
    refine intervalIntegral.integral_congr (fun φ _ => ?_)
    exact sum_pathWt_exp p (fun k => φ - if j ≤ (k : ℕ) ∧ (k : ℕ) < j' then θ else 0)
  · intro ε _
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

/-- **Fourier formula for the two-point function** (`j ≤ j' ≤ N`). -/
theorem twoPoint_eq (p θ : ℝ) {N j j' : ℕ} (hjj : j ≤ j') (hj' : j' ≤ N) :
    twoPoint p θ N j j' = (((1 / (2 * π)) * ∫ φ in (-π)..π,
      chi p φ ^ (N - (j' - j)) * chi p (φ - θ) ^ (j' - j) : ℝ) : ℂ) := by
  rw [twoPoint_eq_integral_prod p θ hjj]
  have hprod : ∀ φ : ℝ, ∏ k : Fin N,
      (chi p (φ - if j ≤ (k : ℕ) ∧ (k : ℕ) < j' then θ else 0) : ℂ) =
      ((chi p φ ^ (N - (j' - j)) * chi p (φ - θ) ^ (j' - j) : ℝ) : ℂ) := by
    intro φ
    rw [← prod_chi_ite p φ θ hj', Complex.ofReal_prod]
  simp_rw [hprod]
  rw [intervalIntegral.integral_ofReal]
  push_cast; ring

lemma twoPoint_diag (p θ : ℝ) (N j : ℕ) : twoPoint p θ N j j = (retProb p N : ℂ) := by
  unfold twoPoint retProb
  push_cast
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  split_ifs <;> simp

/-- **Fourier formula for the return probability.** -/
theorem retProb_eq (p : ℝ) (N : ℕ) :
    retProb p N = (1 / (2 * π)) * ∫ φ in (-π)..π, chi p φ ^ N := by
  have h := twoPoint_eq p 0 (N := N) (le_refl 0) (Nat.zero_le N)
  rw [twoPoint_diag] at h
  simpa using h

end MellinAveraging.I5FK

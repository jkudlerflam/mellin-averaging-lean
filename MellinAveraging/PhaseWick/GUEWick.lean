import Mathlib
import MellinAveraging.GUE.Householder
import MellinAveraging.PhaseWick.GaussWick
import MellinAveraging.PhaseWick.Trace

/-!
# Wick's theorem for the GUE

`MellinAveraging.GUE.gue L` is the law of `hermOfCoords c` for independent `c_k ~ N(0,1)`:
`H_aa = c_a`, `H_ab = (x_ab + i y_ab)/√2` (`a < b`), `H_ba = conj H_ab`.  Each entry is a linear
form `∑_k gueCoef a b k · c_k` (`sum_gueCoef_mul`), and the pair covariances are
`∑_k gueCoef a b k · gueCoef c d k = δ_{ad} δ_{bc}` (`sum_gueCoef_mul_gueCoef`), so Wick's theorem
(`GaussWick.lean`) gives

* **`integral_gue_prod`**: `E_GUE[∏_r G_{a_r b_r}] = #{perfect matchings π :
  a_r = b_{π r}, b_r = a_{π r} ∀ r}`;
* **`integral_gue_traceWord`**: `E_GUE traceWord γ G = gueWick L γ`;
* **`integral_gue_trace_pow`**: `E_GUE Tr G^{m+1} = gueWick L (finRotate (m+1))`;
* **`integral_gue_prod_trace_pow`**: `E_GUE ∏_c Tr G^{k_c+1} = gueWick L (prodRot k)`.

So the combinatorial GUE side of `Trace.lean` is the actual GUE expectation.  Also:

* **`card_descents_prodRot`**: `#{t : prodRot k t ≤ t} = K`, the number of traces, hence
  **`gueWick_prodRot_le'`**: `gueWick L (prodRot k) ≤ #matchings(N) · L^{N/2 + K}`.
-/

open Finset MeasureTheory ProbabilityTheory Matrix Complex
open MellinAveraging.GUE

noncomputable section

namespace MellinAveraging.PhaseWick

variable {L : ℕ}

/-! ## Entries as linear forms -/

/-- `hermOfCoords` with complex coordinates. -/
def hermC (z : HIdx L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j =>
    if h : i < j then (z (Sum.inr (Sum.inl ⟨(i, j), h⟩)) + z (Sum.inr (Sum.inr ⟨(i, j), h⟩)) * I) / √2
    else if h' : j < i then
      (z (Sum.inr (Sum.inl ⟨(j, i), h'⟩)) - z (Sum.inr (Sum.inr ⟨(j, i), h'⟩)) * I) / √2
    else z (Sum.inl i)

lemma hermOfCoords_eq_hermC (c : HIdx L → ℝ) : hermOfCoords c = hermC (fun k => (c k : ℂ)) :=
  rfl

/-- The coefficients of the entry `G_ab` in the coordinates `c`. -/
def gueCoef (a b : Fin L) : HIdx L → ℂ
  | Sum.inl i => if a = i ∧ b = i then 1 else 0
  | Sum.inr (Sum.inl p) => if p.1 = (a, b) ∨ p.1 = (b, a) then (√2 : ℂ)⁻¹ else 0
  | Sum.inr (Sum.inr p) => if p.1 = (a, b) then I / √2 else if p.1 = (b, a) then -I / √2 else 0

lemma UT_lt (p : UT L) {x y : Fin L} (h : p.1 = (x, y)) : x < y := by
  have := p.2
  rw [h] at this
  exact this

/-- **Entries as linear forms**: `∑_k gueCoef a b k · z_k = (hermC z)_ab`. -/
theorem sum_gueCoef_mul (a b : Fin L) (z : HIdx L → ℂ) :
    ∑ k, gueCoef a b k * z k = hermC z a b := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gueCoef, hermC, Matrix.of_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [dif_pos h]
    have e1 : ∑ i, (if a = i ∧ b = i then (1 : ℂ) else 0) * z (Sum.inl i) = 0 :=
      sum_eq_zero fun i _ => by rw [if_neg (fun hh => h.ne (hh.1.trans hh.2.symm)), zero_mul]
    have e2 : ∑ p : UT L, (if p.1 = (a, b) ∨ p.1 = (b, a) then (√2 : ℂ)⁻¹ else 0) *
        z (Sum.inr (Sum.inl p)) = (√2 : ℂ)⁻¹ * z (Sum.inr (Sum.inl ⟨(a, b), h⟩)) := by
      rw [Fintype.sum_eq_single ⟨(a, b), h⟩]
      · simp
      · intro p hp
        rw [if_neg, zero_mul]
        rintro (hp' | hp')
        · exact hp (Subtype.ext hp')
        · exact lt_asymm h (UT_lt p hp')
    have e3 : ∑ p : UT L, (if p.1 = (a, b) then I / √2 else if p.1 = (b, a) then -I / √2 else 0) *
        z (Sum.inr (Sum.inr p)) = I / √2 * z (Sum.inr (Sum.inr ⟨(a, b), h⟩)) := by
      rw [Fintype.sum_eq_single ⟨(a, b), h⟩]
      · simp
      · intro p hp
        rw [if_neg (fun hp' => hp (Subtype.ext hp')), if_neg (fun hp' => lt_asymm h (UT_lt p hp')),
          zero_mul]
    rw [e1, e2, e3]
    ring
  · rw [dif_neg (lt_irrefl a), dif_neg (lt_irrefl a)]
    have e1 : ∑ i, (if a = i ∧ a = i then (1 : ℂ) else 0) * z (Sum.inl i) = z (Sum.inl a) := by
      rw [Fintype.sum_eq_single a]
      · simp
      · intro i hi
        rw [if_neg (fun hh => hi hh.1.symm), zero_mul]
    have e2 : ∑ p : UT L, (if p.1 = (a, a) ∨ p.1 = (a, a) then (√2 : ℂ)⁻¹ else 0) *
        z (Sum.inr (Sum.inl p)) = 0 :=
      sum_eq_zero fun p _ => by
        rw [if_neg, zero_mul]
        rintro (hp' | hp') <;> exact lt_irrefl a (UT_lt p hp')
    have e3 : ∑ p : UT L, (if p.1 = (a, a) then I / √2 else if p.1 = (a, a) then -I / √2 else 0) *
        z (Sum.inr (Sum.inr p)) = 0 :=
      sum_eq_zero fun p _ => by
        rw [if_neg (fun hp' => lt_irrefl a (UT_lt p hp')),
          if_neg (fun hp' => lt_irrefl a (UT_lt p hp')), zero_mul]
    rw [e1, e2, e3]
    ring
  · rw [dif_neg (not_lt.mpr h.le), dif_pos h]
    have e1 : ∑ i, (if a = i ∧ b = i then (1 : ℂ) else 0) * z (Sum.inl i) = 0 :=
      sum_eq_zero fun i _ => by rw [if_neg (fun hh => h.ne (hh.2.trans hh.1.symm)), zero_mul]
    have e2 : ∑ p : UT L, (if p.1 = (a, b) ∨ p.1 = (b, a) then (√2 : ℂ)⁻¹ else 0) *
        z (Sum.inr (Sum.inl p)) = (√2 : ℂ)⁻¹ * z (Sum.inr (Sum.inl ⟨(b, a), h⟩)) := by
      rw [Fintype.sum_eq_single ⟨(b, a), h⟩]
      · simp
      · intro p hp
        rw [if_neg, zero_mul]
        rintro (hp' | hp')
        · exact lt_asymm h (UT_lt p hp')
        · exact hp (Subtype.ext hp')
    have e3 : ∑ p : UT L, (if p.1 = (a, b) then I / √2 else if p.1 = (b, a) then -I / √2 else 0) *
        z (Sum.inr (Sum.inr p)) = -I / √2 * z (Sum.inr (Sum.inr ⟨(b, a), h⟩)) := by
      rw [Fintype.sum_eq_single ⟨(b, a), h⟩]
      · simp [h.ne, h.ne']
      · intro p hp
        rw [if_neg (fun hp' => lt_asymm h (UT_lt p hp')), if_neg (fun hp' => hp (Subtype.ext hp')),
          zero_mul]
    rw [e1, e2, e3]
    ring

lemma sqrt_two_inv_mul_self : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- **The GUE covariance in coordinates**: `∑_k gueCoef a b k · gueCoef c d k = δ_{ad} δ_{bc}`. -/
theorem sum_gueCoef_mul_gueCoef (a b c d : Fin L) :
    ∑ k, gueCoef a b k * gueCoef c d k = if a = d ∧ b = c then 1 else 0 := by
  rw [sum_gueCoef_mul]
  have hs := sqrt_two_inv_mul_self
  have hI := Complex.I_sq
  simp only [hermC, Matrix.of_apply, gueCoef]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [dif_pos h]
    by_cases h1 : (a, b) = (c, d)
    · have h2 : ¬ (a, b) = (d, c) := by
        intro h2
        simp only [Prod.mk.injEq] at h1 h2
        exact h.ne (h2.1.trans h1.2.symm)
      have h3 : ¬ (a = d ∧ b = c) := by
        rintro ⟨e1, e2⟩
        simp only [Prod.mk.injEq] at h1
        exact h.ne (e1.trans (h1.2.symm))
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h3]
      linear_combination (1 + I ^ 2) * hs + (1 / 2) * hI
    · by_cases h2 : (a, b) = (d, c)
      · have h3 : a = d ∧ b = c := by simpa using h2
        rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, if_pos h3]
        linear_combination (1 - I ^ 2) * hs - (1 / 2) * hI
      · have h3 : ¬ (a = d ∧ b = c) := fun h3 => h2 (by rw [h3.1, h3.2])
        rw [if_neg (by tauto), if_neg h1, if_neg h2, if_neg h3]
        ring
  · rw [dif_neg (lt_irrefl a), dif_neg (lt_irrefl a)]
    by_cases h1 : c = a ∧ d = a
    · rw [if_pos h1, if_pos ⟨h1.2.symm, h1.1.symm⟩]
    · rw [if_neg h1, if_neg (fun h3 => h1 ⟨h3.2.symm, h3.1.symm⟩)]
  · rw [dif_neg (not_lt.mpr h.le), dif_pos h]
    by_cases h1 : (b, a) = (c, d)
    · have h2 : ¬ (b, a) = (d, c) := by
        intro h2
        simp only [Prod.mk.injEq] at h1 h2
        exact h.ne (h1.1.trans h2.2.symm)
      have h3 : a = d ∧ b = c := by
        simp only [Prod.mk.injEq] at h1
        exact ⟨h1.2, h1.1⟩
      rw [if_pos (Or.inl h1), if_pos h1, if_pos h3]
      linear_combination (1 - I ^ 2) * hs - (1 / 2) * hI
    · by_cases h2 : (b, a) = (d, c)
      · have h3 : ¬ (a = d ∧ b = c) := by
          rintro ⟨e1, e2⟩
          simp only [Prod.mk.injEq] at h2
          exact h.ne (h2.1.trans e1.symm)
        rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, if_neg h3]
        linear_combination (1 + I ^ 2) * hs + (1 / 2) * hI
      · have h3 : ¬ (a = d ∧ b = c) := fun h3 => h1 (by rw [h3.1, h3.2])
        rw [if_neg (by tauto), if_neg h1, if_neg h2, if_neg h3]
        ring

/-! ## Wick's theorem for the GUE -/

lemma continuous_prod_entries {n : ℕ} (a b : Fin n → Fin L) :
    Continuous fun G : Matrix (Fin L) (Fin L) ℂ => ∏ r, G (a r) (b r) :=
  continuous_finset_prod _ fun r _ => (continuous_apply (b r)).comp (continuous_apply (a r))

lemma integrable_gue_prod {n : ℕ} (a b : Fin n → Fin L) :
    Integrable (fun G : Matrix (Fin L) (Fin L) ℂ => ∏ r, G (a r) (b r)) (gue L) := by
  rw [gue, integrable_map_measure (continuous_prod_entries a b).aestronglyMeasurable
    measurable_hermOfCoords.aemeasurable]
  have : (fun G : Matrix (Fin L) (Fin L) ℂ => ∏ r, G (a r) (b r)) ∘ hermOfCoords =
      fun c => ∏ r, ∑ k, gueCoef (a r) (b r) k * (c k : ℂ) := by
    funext c
    simp only [Function.comp_apply, hermOfCoords_eq_hermC, sum_gueCoef_mul]
  rw [this]
  exact integrable_prod_linear _

/-- **Wick's theorem for the GUE**: `E_GUE[∏_r G_{a_r b_r}]` is the number of perfect matchings
`π` of the factors with `a_r = b_{π r}` and `b_r = a_{π r}` for all `r`. -/
theorem integral_gue_prod {n : ℕ} (a b : Fin n → Fin L) :
    ∫ G, ∏ r, G (a r) (b r) ∂gue L =
      #{π ∈ matchings n | ∀ r, a r = b (π r) ∧ b r = a (π r)} := by
  rw [gue, integral_map measurable_hermOfCoords.aemeasurable
    (continuous_prod_entries a b).aestronglyMeasurable]
  simp_rw [hermOfCoords_eq_hermC, ← sum_gueCoef_mul]
  rw [integral_prod_linear]
  simp_rw [sum_gueCoef_mul_gueCoef]
  rw [← sum_boole]
  refine sum_congr rfl fun π hπ => ?_
  have hπ' := mem_matchings.mp hπ
  rw [prod_boole]
  congr 1
  apply propext
  constructor
  · intro h r
    by_cases hr : r < π r
    · exact h r (mem_firsts.mpr hr)
    · have := h (π r) (mem_firsts.mpr (hπ'.lt_of_not_lt hr))
      rw [hπ'.apply_apply] at this
      exact ⟨this.2.symm, this.1.symm⟩
  · intro h r _
    exact h r

/-- **`E_GUE traceWord γ G = gueWick L γ`**: the combinatorial GUE side of `Trace.lean` is the
GUE expectation. -/
theorem integral_gue_traceWord {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    ∫ G, traceWord γ G ∂gue L = gueWick L γ := by
  unfold traceWord
  rw [integral_finset_sum _ fun i _ => integrable_gue_prod (fun r => i r) (fun r => i (γ r)),
    gueWick, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_gue_prod (fun r => i r) (fun r => i (γ r))]
  congr 2
  ext π
  simp only [mem_filter, mem_matchings]
  constructor
  · rintro ⟨hπ, h⟩
    exact ⟨hπ, fun r => (h r).2⟩
  · rintro ⟨hπ, h⟩
    refine ⟨hπ, fun r => ⟨?_, h r⟩⟩
    have := h (π r)
    rw [hπ.apply_apply] at this
    exact this.symm

/-- **`E_GUE Tr G^{m+1} = gueWick L (finRotate (m+1))`**. -/
theorem integral_gue_trace_pow (m : ℕ) :
    ∫ G, trace (G ^ (m + 1)) ∂gue L = gueWick L (finRotate (m + 1)) := by
  simp_rw [trace_pow_eq_traceWord]
  exact integral_gue_traceWord _

/-- **`E_GUE ∏_c Tr G^{k_c+1} = gueWick L (prodRot k)`**. -/
theorem integral_gue_prod_trace_pow {K : ℕ} (k : Fin K → ℕ) :
    ∫ G, ∏ c, trace (G ^ (k c + 1)) ∂gue L = gueWick L (prodRot k) := by
  simp_rw [prod_trace_pow_eq_traceWord]
  exact integral_gue_traceWord _

/-! ## The exponent for products of traces -/

lemma finRotate_le_iff {m : ℕ} (s : Fin (m + 1)) : finRotate (m + 1) s ≤ s ↔ s = Fin.last m := by
  constructor
  · intro h
    by_contra hne
    have := coe_finRotate_of_ne_last hne
    rw [Fin.le_iff_val_le_val, this] at h
    omega
  · rintro rfl
    rw [finRotate_last]
    exact Fin.zero_le _

/-- **The number of descents of `prodRot k` is the number of traces `K`.** -/
theorem card_descents_prodRot {K : ℕ} (k : Fin K → ℕ) :
    #{t | prodRot k t ≤ t} = K := by
  have key : ∀ x : (c : Fin K) × Fin (k c + 1),
      finSigmaFinEquiv (n := fun c => k c + 1) (blockRot k x) ≤
        finSigmaFinEquiv (n := fun c => k c + 1) x ↔ x.2 = Fin.last (k x.1) := by
    rintro ⟨c, s⟩
    show finSigmaFinEquiv (n := fun c => k c + 1) ⟨c, finRotate _ s⟩ ≤
      finSigmaFinEquiv (n := fun c => k c + 1) ⟨c, s⟩ ↔ s = Fin.last (k c)
    rw [Fin.le_iff_val_le_val, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    dsimp only
    rw [Nat.add_le_add_iff_left, ← Fin.le_iff_val_le_val]
    exact finRotate_le_iff s
  have h1 : #{t | prodRot k t ≤ t} =
      #{x : (c : Fin K) × Fin (k c + 1) | x.2 = Fin.last (k x.1)} := by
    apply card_nbij' (finSigmaFinEquiv (n := fun c => k c + 1)).symm
      (finSigmaFinEquiv (n := fun c => k c + 1))
    · intro t ht
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      rw [← key, Equiv.apply_symm_apply]
      exact ht
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [← key] at hx
      simpa [prodRot] using hx
    · intro t _; exact Equiv.apply_symm_apply _ t
    · intro x _; exact Equiv.symm_apply_apply _ x
  rw [h1]
  have h2 : #{x : (c : Fin K) × Fin (k c + 1) | x.2 = Fin.last (k x.1)} =
      #(univ : Finset (Fin K)) := by
    apply card_nbij' Sigma.fst (fun c => ⟨c, Fin.last (k c)⟩)
    · intro x _; simp
    · intro c _; simp
    · rintro ⟨c, s⟩ hs
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs
      subst hs
      rfl
    · intro c _; rfl
  rw [h2, card_univ, Fintype.card_fin]

/-- **Products of traces, absolute bound**:
`E_GUE ∏_c Tr G^{k_c+1} = gueWick L (prodRot k) ≤ #matchings(N) · L^{N/2 + K}`. -/
theorem gueWick_prodRot_le' (hL : 0 < L) {K : ℕ} (k : Fin K → ℕ) :
    gueWick L (prodRot k) ≤ #(matchings (∑ c, (k c + 1))) * L ^ ((∑ c, (k c + 1)) / 2 + K) := by
  have := gueWick_prodRot_le hL k
  rwa [card_descents_prodRot] at this

end MellinAveraging.PhaseWick

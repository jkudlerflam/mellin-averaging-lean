import Mathlib
import MellinAveraging.QuasiRandom
import MellinAveraging.PhaseWick.Entries

/-!
# Traces of the uniform-phase matrix vs. GUE Wick sums

§4.3 of the paper: the Hermitian matrix `D(θ)` of eq:Gij has entries
`D_{ab} = P^{-1/2} ∑_α e^{iθ_{abα}}` (`a < b`), `D_{aa} = √(2/P) ∑_α cos θ_{aaα}`,
`D_{ba} = conj D_{ab}`, all phases independent and uniform.  The paper states (before
eq:degree) that, path by path, the phase weight of a closed path of degree `2m` is between
`1 - m²/(2P)` and `1` times its Gaussian weight.

## Words in the entries
Positions `r ∈ Fin n`, a successor permutation `γ` of the positions and an index map
`i : Fin n → Fin L` give the word `∏_r D_{i_r, i_{γ r}}`; `traceWord γ D = ∑_i ∏_r D_{i_r i_{γ r}}`.
For `γ = finRotate n` this is `Tr D^n` (`trace_pow_eq_traceWord`); a product of traces is
`traceWord γ` for `γ` with one cycle per trace.

* `phaseMatrix`, `phaseMatrix_isHermitian`: the matrix of eq:Gij;
* `entW`, `factor_entW`, `pairCov_entW`: each entry is a factor in the sense of
  `PhaseAverage.lean`, with the GUE covariance `⟨D_{ab} D_{cd}⟩ = δ_{ad} δ_{bc}`;
* `gueWick L γ = ∑_i #{matchings π : i_{γ r} = i_{π r} ∀ r}`: the Wick (genus) expansion of
  `E_GUE traceWord γ G` for the GUE normalized by `E|G_{ab}|² = E G_{aa}² = 1`
  (`E[G_{ab} G_{cd}] = δ_{ad} δ_{bc}`);
* **`traceWord_bounds`**: `E_θ traceWord γ D` is real and
  `(1 - C(n/2,2)/P) gueWick ≤ E_θ traceWord γ D ≤ gueWick`;
  **`norm_integral_traceWord_sub_gueWick_le`**: `|E_θ - gueWick| ≤ C(n/2,2)/P · gueWick`;
* `card_admissible_le`, **`gueWick_le`**: path counting,
  `gueWick L γ ≤ #matchings(n) · L^{n/2 + #{t : γ t ≤ t}}`;
* **`trace_pow_phase_vs_gue`**: for `Tr D^{m+1}`,
  `|E_θ Tr D^{m+1} - gueWick| ≤ C((m+1)/2, 2)/P · #matchings(m+1) · L^{(m+1)/2 + 1}`.
-/

open Finset MeasureTheory ComplexConjugate Matrix

noncomputable section

namespace MellinAveraging.PhaseWick

open MellinAveraging.QuasiRandom

/-! ## Weights of complex entries and their conjugates -/

section CW

variable {J : Type*} [Fintype J] [DecidableEq J] {P : ℕ}

/-- Weights of `X_j` (`s = true`) or of `X̄_j` (`s = false`): `P^{-1/2}` on the atoms
`((j, α), s)`. -/
def cW (P : ℕ) (j : J) (s : Bool) (a : (J × Fin P) × Bool) : ℝ :=
  if a.1.1 = j ∧ a.2 = s then (Real.sqrt P)⁻¹ else 0

omit [Fintype J] [DecidableEq J] in
lemma atomPhase_true {Λ : Type*} (θ : Λ → ℝ) (l : Λ) :
    atomPhase θ (l, true) = Complex.exp (θ l * Complex.I) := by
  rw [atomPhase]
  congr 1
  simp only [sgn, Int.cast_one, one_mul]
  ring

omit [Fintype J] [DecidableEq J] in
lemma atomPhase_false {Λ : Type*} (θ : Λ → ℝ) (l : Λ) :
    atomPhase θ (l, false) = Complex.exp (-(θ l * Complex.I)) := by
  rw [atomPhase]
  congr 1
  simp only [sgn, Int.cast_neg, Int.cast_one]
  ring

lemma factor_cW (j : J) (s : Bool) (θ : J × Fin P → ℝ) :
    factor (fun a => (cW P j s a : ℂ)) θ =
      (Real.sqrt P : ℂ)⁻¹ * ∑ α : Fin P, atomPhase θ ((j, α), s) := by
  simp only [factor, cW]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_eq_single j, mul_sum]
  · refine sum_congr rfl fun α _ => ?_
    rw [Fintype.sum_eq_single s]
    · simp
    · intro b hb
      simp [hb]
  · intro j' _ hj'
    refine sum_eq_zero fun α _ => sum_eq_zero fun b _ => ?_
    simp [hj']
  · simp

lemma factor_cW_true (j : J) (θ : J × Fin P → ℝ) :
    factor (fun a => (cW P j true a : ℂ)) θ = cEntry P j θ := by
  rw [factor_cW]
  simp only [atomPhase_true]
  rfl

lemma factor_cW_false (j : J) (θ : J × Fin P → ℝ) :
    factor (fun a => (cW P j false a : ℂ)) θ = conj (cEntry P j θ) := by
  rw [factor_cW, conj_cEntry]
  simp only [atomPhase_false]

lemma sqrt_inv_mul_self (hP : 0 < P) : (Real.sqrt P)⁻¹ * (Real.sqrt P)⁻¹ = 1 / (P : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), one_div]

lemma pairCov_cW (hP : 0 < P) (j j' : J) (s s' : Bool) :
    pairCov (cW P j s) (cW P j' s') = if j = j' ∧ s' = !s then 1 else 0 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hP0 : (P : ℝ) ≠ 0 := hP'.ne'
  simp only [pairCov, cW, flipAtom_fst, flipAtom_snd]
  set c := (Real.sqrt (P : ℝ))⁻¹ with hc
  have hcc : (P : ℝ) * (c * c) = 1 := by
    rw [hc, sqrt_inv_mul_self hP]
    field_simp
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_eq_single j]
  · simp only [Fintype.sum_bool]
    by_cases hj : j = j' <;> cases s <;> cases s' <;> simp [hj] <;> linear_combination hcc
  · intro j'' _ h
    simp [h]
  · simp

lemma pairCov_cW_rW {j j' : J} (h : j ≠ j') (s : Bool) : pairCov (cW P j s) (rW P j') = 0 := by
  refine sum_eq_zero fun x _ => ?_
  simp only [cW, rW, flipAtom_fst]
  by_cases h1 : x.1.1 = j
  · have h2 : x.1.1 ≠ j' := by rw [h1]; exact h
    simp [h2]
  · simp [h1]

lemma pairCov_rW_cW {j j' : J} (h : j ≠ j') (s : Bool) : pairCov (rW P j') (cW P j s) = 0 := by
  refine sum_eq_zero fun x _ => ?_
  simp only [cW, rW, flipAtom_fst, flipAtom_snd]
  by_cases h1 : x.1.1 = j
  · have h2 : x.1.1 ≠ j' := by rw [h1]; exact h
    simp [h2]
  · simp [h1]

end CW

/-! ## The phase matrix -/

variable {L P : ℕ}

/-- Phase labels `((i, k), α)`: entry `(i, k)` (used with `i ≤ k`), replica `α ∈ Fin P`. -/
abbrev MLab (L P : ℕ) := (Fin L × Fin L) × Fin P

/-- **The Hermitian phase matrix of eq:Gij**: `D_{ab} = X_{(a,b)}` for `a < b`,
`D_{aa} = D_{(a,a)}` (real), `D_{ba} = conj D_{ab}`. -/
def phaseMatrix (P : ℕ) (θ : MLab L P → ℝ) : Matrix (Fin L) (Fin L) ℂ := fun a b =>
  if a < b then cEntry P (a, b) θ
  else if a = b then (rEntry P (a, a) θ : ℂ)
  else conj (cEntry P (b, a) θ)

lemma phaseMatrix_isHermitian (θ : MLab L P → ℝ) : (phaseMatrix P θ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  rcases lt_trichotomy a b with h | rfl | h
  · simp [phaseMatrix, h, not_lt.mpr h.le, h.ne']
  · simp [phaseMatrix]
  · simp [phaseMatrix, h, not_lt.mpr h.le, h.ne']

/-- The weights of the entry `D_{ab}`. -/
def entW (P : ℕ) (a b : Fin L) : MLab L P × Bool → ℝ :=
  if a < b then cW P (a, b) true else if a = b then rW P (a, a) else cW P (b, a) false

lemma factor_entW (hP : 0 < P) (θ : MLab L P → ℝ) (a b : Fin L) :
    factor (fun x => (entW P a b x : ℂ)) θ = phaseMatrix P θ a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [entW, phaseMatrix, if_pos h]
    exact factor_cW_true _ _
  · simp only [entW, phaseMatrix, lt_irrefl, if_false, if_true]
    exact factor_rW hP _ _
  · simp only [entW, phaseMatrix, if_neg (not_lt.mpr h.le), if_neg h.ne']
    exact factor_cW_false _ _

lemma entW_nonneg (a b : Fin L) (x : MLab L P × Bool) : 0 ≤ entW P a b x := by
  unfold entW cW rW
  split_ifs <;> positivity

lemma entW_replica (a b : Fin L) (κ : Fin L × Fin L) (α α' : Fin P) (s : Bool) :
    entW P a b ((κ, α), s) = entW P a b ((κ, α'), s) := by
  unfold entW
  split_ifs <;> rfl

/-- **The GUE covariance**: `⟨D_{ab} D_{cd}⟩ = δ_{ad} δ_{bc}`. -/
lemma pairCov_entW (hP : 0 < P) (a b c d : Fin L) :
    pairCov (entW P a b) (entW P c d) = if a = d ∧ b = c then 1 else 0 := by
  rcases lt_trichotomy a b with h1 | rfl | h1 <;> rcases lt_trichotomy c d with h2 | rfl | h2
  · simp only [entW, if_pos h1, if_pos h2]
    rw [pairCov_cW hP, if_neg (by simp), if_neg (by rintro ⟨rfl, rfl⟩; exact lt_asymm h1 h2)]
  · simp only [entW, if_pos h1, lt_irrefl, if_false, if_true]
    rw [pairCov_cW_rW (by intro h; simp only [Prod.mk.injEq] at h; exact h1.ne (h.1.trans h.2.symm)),
      if_neg (by rintro ⟨rfl, h⟩; exact h1.ne h.symm)]
  · simp only [entW, if_pos h1, if_neg (not_lt.mpr h2.le), if_neg h2.ne']
    rw [pairCov_cW hP]
    simp [Prod.ext_iff]
  · simp only [entW, lt_irrefl, if_false, if_true, if_pos h2]
    rw [pairCov_rW_cW (by intro h; simp only [Prod.mk.injEq] at h; exact h2.ne (h.1.trans h.2.symm)),
      if_neg (by rintro ⟨rfl, h⟩; exact h2.ne h.symm)]
  · simp only [entW, lt_irrefl, if_false, if_true]
    rw [pairCov_rW hP]
    simp [Prod.ext_iff]
  · simp only [entW, lt_irrefl, if_false, if_true, if_neg (not_lt.mpr h2.le), if_neg h2.ne']
    rw [pairCov_rW_cW (by intro h; simp only [Prod.mk.injEq] at h; exact h2.ne (h.1.trans h.2.symm)),
      if_neg (by rintro ⟨rfl, h⟩; exact h2.ne' h.symm)]
  · simp only [entW, if_neg (not_lt.mpr h1.le), if_neg h1.ne', if_pos h2]
    rw [pairCov_cW hP]
    simp [Prod.ext_iff, and_comm]
  · simp only [entW, if_neg (not_lt.mpr h1.le), if_neg h1.ne', lt_irrefl, if_false, if_true]
    rw [pairCov_cW_rW (by intro h; simp only [Prod.mk.injEq] at h; exact h1.ne (h.1.trans h.2.symm)),
      if_neg (by rintro ⟨rfl, h⟩; exact h1.ne' h.symm)]
  · simp only [entW, if_neg (not_lt.mpr h1.le), if_neg h1.ne', if_neg (not_lt.mpr h2.le),
      if_neg h2.ne']
    rw [pairCov_cW hP, if_neg (by simp), if_neg (by rintro ⟨rfl, rfl⟩; exact lt_asymm h1 h2)]

/-! ## Words and their phase averages -/

/-- The word sum `∑_i ∏_r M_{i_r, i_{γ r}}` (`traceWord (finRotate n) M = Tr M^n`). -/
def traceWord {n : ℕ} (γ : Equiv.Perm (Fin n)) (M : Matrix (Fin L) (Fin L) ℂ) : ℂ :=
  ∑ i : Fin n → Fin L, ∏ r, M (i r) (i (γ r))

/-- **The GUE Wick (genus) expansion** of `E_GUE traceWord γ G` with `E[G_{ab} G_{cd}] =
δ_{ad} δ_{bc}`: pairs `(i, π)` of an index map and a perfect matching such that every pair
`{r, π r}` uses one entry and its transpose (`i_{γ r} = i_{π r}` for all `r`). -/
def gueWick (L : ℕ) {n : ℕ} (γ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n → Fin L, #{π ∈ matchings n | ∀ r, i (γ r) = i (π r)}

lemma wick_entW (hP : 0 < P) {n : ℕ} (γ : Equiv.Perm (Fin n)) (i : Fin n → Fin L) :
    wick (fun r => entW P (i r) (i (γ r))) = #{π ∈ matchings n | ∀ r, i (γ r) = i (π r)} := by
  rw [wick, ← sum_boole]
  refine sum_congr rfl fun π hπ => ?_
  have hπ' := mem_matchings.mp hπ
  simp_rw [pairCov_entW hP]
  rw [prod_boole]
  congr 1
  apply propext
  constructor
  · intro h r
    by_cases hr : r < π r
    · exact (h r (mem_firsts.mpr hr)).2
    · have := (h (π r) (mem_firsts.mpr (hπ'.lt_of_not_lt hr))).1
      rw [hπ'.apply_apply] at this
      exact this.symm
  · intro h r _
    refine ⟨?_, h r⟩
    have := h (π r)
    rw [hπ'.apply_apply] at this
    exact this.symm

lemma norm_factor_le {Λ : Type*} [Fintype Λ] (u : Λ × Bool → ℂ) (θ : Λ → ℝ) :
    ‖factor u θ‖ ≤ ∑ a, ‖u a‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun a _ => by rw [norm_mul, norm_atomPhase, mul_one])

lemma continuous_factor {Λ : Type*} [Fintype Λ] (u : Λ × Bool → ℂ) :
    Continuous (factor u) :=
  continuous_finset_sum _ fun a _ => continuous_const.mul (continuous_atomPhase a)

lemma integrable_prod_factor {Λ : Type*} [Fintype Λ] {n : ℕ} (w : Fin n → Λ × Bool → ℂ) :
    Integrable (fun θ => ∏ r, factor (w r) θ) (phaseAvg Λ) :=
  integrable_phaseAvg_of_continuous (continuous_finset_prod _ fun r _ => continuous_factor (w r))
    (∏ r, ∑ a, ‖w r a‖) fun θ => by
      rw [norm_prod]
      gcongr with r
      exact norm_factor_le _ _

/-- The phase average of a word, as a sum over index maps of phase sums. -/
theorem integral_traceWord (hP : 0 < P) {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    ∫ θ, traceWord γ (phaseMatrix P θ) ∂phaseAvg (MLab L P) =
      ((∑ i : Fin n → Fin L, phaseSum (fun r => entW P (i r) (i (γ r))) : ℝ) : ℂ) := by
  have h : ∀ θ, traceWord γ (phaseMatrix P θ) =
      ∑ i : Fin n → Fin L, ∏ r, factor (fun x => (entW P (i r) (i (γ r)) x : ℂ)) θ := by
    intro θ
    simp only [traceWord, factor_entW hP]
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ => integrable_prod_factor _]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  exact integral_prod_factor_ofReal (fun r => entW P (i r) (i (γ r)))

/-- **Words in the phase matrix vs. GUE** (eq:degree, path by path):
`(1 - C(n/2,2)/P) · gueWick ≤ E_θ traceWord γ D ≤ gueWick`, the average being the real
number `∑_i phaseSum`. -/
theorem traceWord_bounds (hP : 0 < P) {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n → Fin L, phaseSum (fun r => entW P (i r) (i (γ r)))) ≤ gueWick L γ ∧
      (gueWick L γ : ℝ) - ∑ i : Fin n → Fin L, phaseSum (fun r => entW P (i r) (i (γ r))) ≤
        ((n / 2).choose 2 : ℝ) / P * gueWick L γ := by
  have hW : (gueWick L γ : ℝ) = ∑ i : Fin n → Fin L, wick (fun r => entW P (i r) (i (γ r))) := by
    rw [gueWick, Nat.cast_sum]
    exact sum_congr rfl fun i _ => (wick_entW hP γ i).symm
  have hnn : ∀ (i : Fin n → Fin L) r x, 0 ≤ entW P (i r) (i (γ r)) x :=
    fun i r x => entW_nonneg _ _ _
  have hH : ∀ (i : Fin n → Fin L) (r s : Fin n) l,
      ∑ b, entW P (i r) (i (γ r)) (l, b) * entW P (i s) (i (γ s)) (l, !b) ≤
        (1 / P : ℝ) * pairCov (entW P (i r) (i (γ r))) (entW P (i s) (i (γ s))) := by
    intro i r s l
    exact perLabel_le_of_replica hP _ _ (hnn i r) (hnn i s)
      (fun κ α α' b => entW_replica _ _ κ α α' b) (fun κ α α' b => entW_replica _ _ κ α α' b) l
  rw [hW]
  refine ⟨sum_le_sum fun i _ => phaseSum_le_wick _ (hnn i), ?_⟩
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have := wick_sub_phaseSum_le _ (hnn i) (1 / P) (hH i)
  calc _ ≤ ((n / 2).choose 2 : ℝ) * (1 / P) * wick (fun r => entW P (i r) (i (γ r))) := this
    _ = _ := by ring

/-- **Words in the phase matrix vs. GUE, error bound**:
`|E_θ traceWord γ D - gueWick| ≤ C(n/2,2)/P · gueWick`. -/
theorem norm_integral_traceWord_sub_gueWick_le (hP : 0 < P) {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    ‖(∫ θ, traceWord γ (phaseMatrix P θ) ∂phaseAvg (MLab L P)) - gueWick L γ‖ ≤
      ((n / 2).choose 2 : ℝ) / P * gueWick L γ := by
  rw [integral_traceWord hP]
  obtain ⟨h1, h2⟩ := traceWord_bounds (L := L) hP γ
  set x := ∑ i : Fin n → Fin L, phaseSum (fun r => entW P (i r) (i (γ r)))
  rw [show (x : ℂ) - (gueWick L γ : ℂ) = ((x - gueWick L γ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-! ## Counting paths: `gueWick L γ ≤ #matchings · L^{n/2 + #descents(γ)}` -/

/-- For a fixed matching, the index maps compatible with it are determined by their values on
at most `n/2 + #{t : γ t ≤ t}` positions. -/
theorem card_admissible_le (hL : 0 < L) {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsMatching π)
    (γ : Equiv.Perm (Fin n)) :
    #{i : Fin n → Fin L | ∀ r, i (γ r) = i (π r)} ≤ L ^ (n / 2 + #{t | γ t ≤ t}) := by
  classical
  set F : Finset (Fin n) := {k | ¬ π (γ.symm k) < k} with hF
  have hinj : Set.InjOn (fun (i : Fin n → Fin L) (k : F) => i k)
      ↑({i : Fin n → Fin L | ∀ r, i (γ r) = i (π r)} : Finset _) := by
    intro i hi i' hi' heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
    have key : ∀ m : ℕ, ∀ k : Fin n, k.val = m → i k = i' k := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro k hk
        by_cases hkF : k ∈ F
        · exact congrFun heq ⟨k, hkF⟩
        · have hlt : π (γ.symm k) < k := by
            simpa [hF] using hkF
          have e1 : i k = i (π (γ.symm k)) := by
            have := hi (γ.symm k)
            rwa [Equiv.apply_symm_apply] at this
          have e2 : i' k = i' (π (γ.symm k)) := by
            have := hi' (γ.symm k)
            rwa [Equiv.apply_symm_apply] at this
          rw [e1, e2]
          have hm : (π (γ.symm k)).val < m := by rw [← hk]; exact hlt
          exact ih _ hm _ rfl
    funext k
    exact key k.val k rfl
  have h1 := card_le_card_of_injOn (t := (univ : Finset (F → Fin L))) _
    (fun i _ => by simp) hinj
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h1
  have h2 : #F ≤ n / 2 + #{t | γ t ≤ t} := by
    have e : #F = #{t | ¬ π t < γ t} := by
      apply card_nbij' γ.symm γ
      · intro k hk
        simp only [hF, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk ⊢
        rwa [Equiv.apply_symm_apply]
      · intro t ht
        simp only [hF, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
        rwa [Equiv.symm_apply_apply]
      · intro k _; exact γ.apply_symm_apply k
      · intro t _; exact γ.symm_apply_apply t
    rw [e, ← hπ.card_firsts]
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro t ht
    simp only [mem_filter, mem_univ, true_and, not_lt, mem_union, mem_firsts] at ht ⊢
    by_cases h : γ t ≤ t
    · exact Or.inr h
    · exact Or.inl (lt_of_lt_of_le (not_le.mp h) ht)
  exact h1.trans (Nat.pow_le_pow_right hL h2)

/-- **Path counting**: `gueWick L γ ≤ #matchings(n) · L^{n/2 + #{t : γ t ≤ t}}`. -/
theorem gueWick_le (hL : 0 < L) {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    gueWick L γ ≤ #(matchings n) * L ^ (n / 2 + #{t | γ t ≤ t}) := by
  have : gueWick L γ = ∑ π ∈ matchings n, #{i : Fin n → Fin L | ∀ r, i (γ r) = i (π r)} := by
    rw [gueWick]
    simp_rw [card_filter]
    exact sum_comm
  rw [this, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun π hπ => card_admissible_le hL (mem_matchings.mp hπ) γ

/-! ## Traces -/

/-- The weight `∏_t M(p_t, p_{t+1})` of a path `p_0, …, p_k`. -/
def pathProd (M : Matrix (Fin L) (Fin L) ℂ) {k : ℕ} (p : Fin (k + 1) → Fin L) : ℂ :=
  ∏ t : Fin k, M (p t.castSucc) (p t.succ)

lemma pathProd_cons (M : Matrix (Fin L) (Fin L) ℂ) {k : ℕ} (x : Fin L) (q : Fin (k + 1) → Fin L) :
    pathProd M (Fin.cons x q : Fin (k + 2) → Fin L) = M x (q 0) * pathProd M q := by
  unfold pathProd
  rw [Fin.prod_univ_succ]
  congr 1

lemma sum_fun_fin_succ {β : Type*} [AddCommMonoid β] {k : ℕ} (f : (Fin (k + 1) → Fin L) → β) :
    ∑ p, f p = ∑ x : Fin L, ∑ q : Fin k → Fin L, f (Fin.cons x q) := by
  rw [← (Fin.consEquiv fun _ => Fin L).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Path expansion of a matrix power. -/
theorem pow_apply_eq_sum_paths (M : Matrix (Fin L) (Fin L) ℂ) (k : ℕ) (i j : Fin L) :
    (M ^ k) i j =
      ∑ p : Fin (k + 1) → Fin L, if p 0 = i ∧ p (Fin.last k) = j then pathProd M p else 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, one_apply]
    rw [← (Equiv.funUnique (Fin 1) (Fin L)).symm.sum_comp]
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

/-- Path expansion of a trace. -/
theorem trace_pow_eq_sum_paths (M : Matrix (Fin L) (Fin L) ℂ) (k : ℕ) :
    trace (M ^ k) =
      ∑ p : Fin (k + 1) → Fin L, if p 0 = p (Fin.last k) then pathProd M p else 0 := by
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

/-- **`Tr M^{m+1}` is the cyclic word** `∑_i ∏_t M_{i_t, i_{t+1 mod (m+1)}}`. -/
theorem trace_pow_eq_traceWord (M : Matrix (Fin L) (Fin L) ℂ) (m : ℕ) :
    trace (M ^ (m + 1)) = traceWord (finRotate (m + 1)) M := by
  rw [trace_pow_eq_sum_paths, sum_fun_fin_succ]
  simp only [Fin.cons_zero, pathProd_cons]
  have hlast : ∀ (x : Fin L) (q : Fin (m + 1) → Fin L),
      (Fin.cons x q : Fin (m + 2) → Fin L) (Fin.last (m + 1)) = q (Fin.last m) := by
    intro x q
    rw [← Fin.succ_last, Fin.cons_succ]
  simp_rw [hlast]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_ite_eq']
  simp only [mem_univ, if_true]
  have hrot : ∀ s : Fin m, finRotate (m + 1) s.castSucc = s.succ := by
    intro s
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last s).ne]
    simp
  rw [Fin.prod_univ_castSucc, finRotate_last, mul_comm]
  congr 1
  refine prod_congr rfl fun s _ => ?_
  rw [hrot]

lemma card_descents_finRotate (m : ℕ) :
    #{t : Fin (m + 1) | finRotate (m + 1) t ≤ t} = 1 := by
  rw [card_eq_one]
  refine ⟨Fin.last m, ?_⟩
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    by_contra hne
    have := coe_finRotate_of_ne_last hne
    rw [Fin.le_iff_val_le_val, this] at h
    omega
  · rintro rfl
    rw [finRotate_last]
    exact Fin.zero_le _

/-- **Thermal traces, term by term**: for the phase matrix of eq:Gij,
`|E_θ Tr D^{m+1} - E_GUE Tr G^{m+1}| ≤ C((m+1)/2, 2)/P · E_GUE Tr G^{m+1}
  ≤ C((m+1)/2, 2)/P · #matchings(m+1) · L^{(m+1)/2 + 1}`,
where `E_GUE Tr G^{m+1}` is the Wick (genus) expansion `gueWick L (finRotate (m+1))`. -/
theorem trace_pow_phase_vs_gue (hP : 0 < P) (hL : 0 < L) (m : ℕ) :
    ‖(∫ θ, trace (phaseMatrix P θ ^ (m + 1)) ∂phaseAvg (MLab L P)) -
        gueWick L (finRotate (m + 1))‖ ≤
      (((m + 1) / 2).choose 2 : ℝ) / P * gueWick L (finRotate (m + 1)) ∧
    (gueWick L (finRotate (m + 1)) : ℝ) ≤ #(matchings (m + 1)) * (L : ℝ) ^ ((m + 1) / 2 + 1) := by
  constructor
  · simp_rw [trace_pow_eq_traceWord]
    exact norm_integral_traceWord_sub_gueWick_le hP _
  · have := gueWick_le hL (finRotate (m + 1))
    rw [card_descents_finRotate] at this
    exact_mod_cast this

/-- The same with an explicit constant: the error is at most
`C((m+1)/2, 2) · #matchings(m+1) · L^{(m+1)/2+1} / P`. -/
theorem norm_trace_pow_phase_sub_gue_le (hP : 0 < P) (hL : 0 < L) (m : ℕ) :
    ‖(∫ θ, trace (phaseMatrix P θ ^ (m + 1)) ∂phaseAvg (MLab L P)) -
        gueWick L (finRotate (m + 1))‖ ≤
      (((m + 1) / 2).choose 2 : ℝ) * #(matchings (m + 1)) * (L : ℝ) ^ ((m + 1) / 2 + 1) / P := by
  obtain ⟨h1, h2⟩ := trace_pow_phase_vs_gue (L := L) hP hL m
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hP', mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-! ## Products of traces -/

/-- Rotation inside each block of `Σ c, Fin (k c + 1)`: the successor map of a product of traces
`∏_c Tr M^{k c + 1}`. -/
def blockRot {K : ℕ} (k : Fin K → ℕ) : Equiv.Perm (Σ c, Fin (k c + 1)) where
  toFun x := ⟨x.1, finRotate _ x.2⟩
  invFun x := ⟨x.1, (finRotate _).symm x.2⟩
  left_inv x := by simp
  right_inv x := by simp

/-- The successor permutation of `∏_c Tr M^{k c + 1}` on the `N = ∑_c (k c + 1)` positions. -/
def prodRot {K : ℕ} (k : Fin K → ℕ) : Equiv.Perm (Fin (∑ c, (k c + 1))) :=
  ((finSigmaFinEquiv (n := fun c => k c + 1)).symm.trans (blockRot k)).trans finSigmaFinEquiv

lemma traceWord_reindex {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (e : X ≃ Fin N)
    (γ : Equiv.Perm X) (M : Matrix (Fin L) (Fin L) ℂ) :
    ∑ J : X → Fin L, ∏ x, M (J x) (J (γ x)) = traceWord ((e.symm.trans γ).trans e) M := by
  unfold traceWord
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ (fun J => ?_)
  refine Fintype.prod_equiv e _ _ (fun x => ?_)
  simp [Equiv.arrowCongr_apply]

/-- **A product of traces is a word**: `∏_c Tr M^{k c + 1} = traceWord (prodRot k) M`. -/
theorem prod_trace_pow_eq_traceWord {K : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) (k : Fin K → ℕ) :
    ∏ c, trace (M ^ (k c + 1)) = traceWord (prodRot k) M := by
  rw [prodRot, ← traceWord_reindex]
  simp_rw [trace_pow_eq_traceWord]
  unfold traceWord
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piCurry (fun c (_ : Fin (k c + 1)) => Fin L)).symm _ _
    (fun I => ?_)
  rw [Fintype.prod_sigma]
  rfl

/-- **Products of traces of the phase matrix vs. GUE**:
`|E_θ ∏_c Tr D^{k c + 1} - gueWick| ≤ C(N/2, 2)/P · gueWick`, `N = ∑_c (k c + 1)`, where
`gueWick L (prodRot k)` is the Wick (genus) expansion of `E_GUE ∏_c Tr G^{k c + 1}`. -/
theorem prod_trace_pow_phase_vs_gue (hP : 0 < P) {K : ℕ} (k : Fin K → ℕ) :
    ‖(∫ θ, ∏ c, trace (phaseMatrix P θ ^ (k c + 1)) ∂phaseAvg (MLab L P)) -
        gueWick L (prodRot k)‖ ≤
      (((∑ c, (k c + 1)) / 2).choose 2 : ℝ) / P * gueWick L (prodRot k) := by
  simp_rw [prod_trace_pow_eq_traceWord]
  exact norm_integral_traceWord_sub_gueWick_le hP _

/-- ... and the GUE side of a product of `K` traces is at most
`#matchings(N) · L^{N/2 + #{t : prodRot k t ≤ t}}`. -/
theorem gueWick_prodRot_le (hL : 0 < L) {K : ℕ} (k : Fin K → ℕ) :
    gueWick L (prodRot k) ≤ #(matchings (∑ c, (k c + 1))) *
      L ^ ((∑ c, (k c + 1)) / 2 + #{t | prodRot k t ≤ t}) :=
  gueWick_le hL _

end MellinAveraging.PhaseWick

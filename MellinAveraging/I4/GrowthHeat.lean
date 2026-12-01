import Mathlib
import MellinAveraging.I4.FKBound
import MellinAveraging.WhiteNoiseLimit.PaperOperator
import MellinAveraging.WhiteNoiseLimit.FreeTrace

/-!
# Heat kernel of the free edge operator (PROOF.md §D, (HK))

For `H₀ = paperEdgeOp L` (diagonal `2L^{2/3}`, hoppings `L^{1/6}√(j+1) ≤ L^{2/3}`):

* `pathAdj_pow_self_le`: closed walks of length `n` on the path graph number at most
  `C(n, ⌊n/2⌋)` (injection into the sets of up-steps);
* `choose_half_sq_le`: `C(n, ⌊n/2⌋)² (⌊n/2⌋ + 1) ≤ 4ⁿ`;
* `exp_pathAdj_apply_le`: `[e^{sA}]_{xx} ≤ e^{2s}/√s` (AM–GM against `Σ rⁿ/(n+1)! ≤ e^r/r`);
* **`exp_paperEdgeOp_apply_le`**: `[e^{-τH₀}]_{xx} ≤ (τ σ_L)^{-1/2}`, `σ_L = L^{1/6}√L = L^{2/3}`;
* `exp_neg_smul_apply_eq`, **`exp_paperEdgeOp_apply_anti`**: in the eigenbasis,
  `[e^{-τH₀}]_{xx} = Σ_k U_{xk}² e^{-τλ_k}` with `λ_k ≥ 0`, so it is antitone in `τ ≥ 0`,
  nonnegative and at most `1`;
* **`trace_exp_paperEdgeOp_le`**: `Tr e^{-sH₀} ≤ 16 (2 + log L / s)² + 2` for every `s > 0`
  (`free_trace_le_log` where it applies, `Tr e^{-sH₀} ≤ L` otherwise).
-/

open Matrix NormedSpace Finset

namespace MellinAveraging.I4

noncomputable section

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit

/-! ### Closed walks on the path -/

/-- The adjacency matrix of the path `0 — 1 — ⋯ — (L-1)`. -/
def pathAdj (L : ℕ) : Matrix (Fin L) (Fin L) ℝ := tridiag 0 (fun _ => (1 : ℝ))

lemma pathAdj_apply {L : ℕ} (i j : Fin L) :
    pathAdj L i j = if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then 1 else 0 := by
  unfold pathAdj tridiag hopStep
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_neg (by omega)]
    rfl
  · rw [if_neg h]
    by_cases h1 : (j : ℕ) = i + 1
    · rw [if_pos h1, if_pos (Or.inl h1)]
    · rw [if_neg h1]
      by_cases h2 : (i : ℕ) = j + 1
      · rw [if_pos h2, if_pos (Or.inr h2)]
      · rw [if_neg h2, if_neg (by tauto)]

/-- Telescoping along a path indexed by `Fin (n+1)`. -/
lemma sum_fin_succ_sub_castSucc (n : ℕ) (f : Fin (n + 1) → ℤ) :
    ∑ t : Fin n, (f t.succ - f t.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => f i.castSucc)
    simp only [Fin.succ_castSucc] at h ⊢
    rw [h, Fin.succ_last, Fin.castSucc_zero]
    ring

/-- **Closed walks on the path**: `[Aⁿ]_{xx} ≤ C(n, ⌊n/2⌋)`. -/
theorem pathAdj_pow_self_le (L n : ℕ) (x : Fin L) :
    ((pathAdj L) ^ n) x x ≤ (n.choose (n / 2) : ℝ) := by
  classical
  rw [pow_apply_eq_sum_paths]
  set S : Finset (Fin (n + 1) → Fin L) := Finset.univ.filter (fun p => p 0 = x ∧
    p (Fin.last n) = x ∧ ∀ t : Fin n, (p t.succ : ℕ) = p t.castSucc + 1 ∨
      (p t.castSucc : ℕ) = p t.succ + 1) with hS
  have hfac : ∀ (p : Fin (n + 1) → Fin L) (t : Fin n),
      0 ≤ pathAdj L (p t.castSucc) (p t.succ) ∧ pathAdj L (p t.castSucc) (p t.succ) ≤ 1 := by
    intro p t; rw [pathAdj_apply]; split_ifs <;> norm_num
  have h1 : ∀ p : Fin (n + 1) → Fin L,
      (if p 0 = x ∧ p (Fin.last n) = x then pathProd (pathAdj L) p else 0) ≤
        if p ∈ S then 1 else 0 := by
    intro p
    by_cases hp : p ∈ S
    · rw [if_pos hp]
      split_ifs
      · exact Finset.prod_le_one₀ (fun t _ => (hfac p t).1) (fun t _ => (hfac p t).2)
      · norm_num
    · rw [if_neg hp]
      split_ifs with hc
      · have hnot : ¬ ∀ t : Fin n, (p t.succ : ℕ) = p t.castSucc + 1 ∨
            (p t.castSucc : ℕ) = p t.succ + 1 := by
          intro hall
          exact hp (by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc.1, hc.2, hall⟩)
        push_neg at hnot
        obtain ⟨t, ht1, ht2⟩ := hnot
        refine le_of_eq (Finset.prod_eq_zero (Finset.mem_univ t) ?_)
        rw [pathAdj_apply, if_neg]
        rintro (h | h)
        · exact ht1 h
        · exact ht2 h
      · exact le_rfl
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- injection into the sets of up-steps
  set U : (Fin (n + 1) → Fin L) → Finset (Fin n) := fun p =>
    Finset.univ.filter (fun t : Fin n => (p t.succ : ℕ) = p t.castSucc + 1) with hU
  have hmaps : Set.MapsTo U (S : Set (Fin (n + 1) → Fin L))
      (Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n))) := by
    intro p hp
    rw [Finset.mem_coe, hS, Finset.mem_filter] at hp
    obtain ⟨-, hp0, hpn, hstep⟩ := hp
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have htele := sum_fin_succ_sub_castSucc n (fun i => ((p i : ℕ) : ℤ))
    simp only [hp0, hpn, sub_self] at htele
    have hterm : ∀ t : Fin n, (((p t.succ : ℕ) : ℤ) - ((p t.castSucc : ℕ) : ℤ)) =
        2 * (if (p t.succ : ℕ) = p t.castSucc + 1 then (1 : ℤ) else 0) - 1 := by
      intro t
      rcases hstep t with h | h
      · rw [if_pos h]; omega
      · have h' : ¬ ((p t.succ : ℕ) = p t.castSucc + 1) := by omega
        rw [if_neg h']; omega
    simp_rw [hterm] at htele
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin] at htele
    simp only [nsmul_eq_mul, mul_one] at htele
    have : 2 * (U p).card = n := by
      have h2 : (2 : ℤ) * ((U p).card : ℤ) = (n : ℤ) := by
        simp only [hU]; linarith
      exact_mod_cast h2
    omega
  have hinj : Set.InjOn U (S : Set (Fin (n + 1) → Fin L)) := by
    intro p hp p' hp' hpp'
    rw [Finset.mem_coe, hS, Finset.mem_filter] at hp hp'
    obtain ⟨-, hp0, -, hstep⟩ := hp
    obtain ⟨-, hp'0, -, hstep'⟩ := hp'
    have key : ∀ k (hk : k < n + 1), p ⟨k, hk⟩ = p' ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro hk; exact hp0.trans hp'0.symm
      | succ k ih =>
        intro hk
        have hkn : k < n := by omega
        have hih := ih (by omega)
        set t : Fin n := ⟨k, hkn⟩ with ht
        have e1 : (⟨k + 1, hk⟩ : Fin (n + 1)) = t.succ := rfl
        have e0 : (⟨k, by omega⟩ : Fin (n + 1)) = t.castSucc := rfl
        rw [e0] at hih
        have hc : (p t.castSucc : ℕ) = p' t.castSucc := congrArg Fin.val hih
        have hmem : t ∈ U p ↔ t ∈ U p' := by rw [hpp']
        simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [e1]
        apply Fin.ext
        have hs := hstep t
        have hs' := hstep' t
        by_cases hup : (p t.succ : ℕ) = p t.castSucc + 1
        · have hup' := hmem.mp hup
          omega
        · have hup' : ¬ ((p' t.succ : ℕ) = p' t.castSucc + 1) := fun h => hup (hmem.mpr h)
          omega
    funext i
    exact key i.val i.isLt
  have hcard := Finset.card_le_card_of_injOn U hmaps hinj
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
  exact_mod_cast hcard

/-! ### Central binomial coefficients -/

lemma centralBinom_sq_le (k : ℕ) : (k.centralBinom : ℝ) ^ 2 * ((k : ℝ) + 1) ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h' : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) =
        2 * (2 * k + 1) * (k.centralBinom : ℝ) := by exact_mod_cast h
    have hk : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    have hpoly : (2 * (k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ≤ 4 * ((k : ℝ) + 1) ^ 3 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hcb : (0 : ℝ) ≤ (k.centralBinom : ℝ) ^ 2 := by positivity
    have key : ((k : ℝ) + 1) ^ 2 * (((k + 1).centralBinom : ℝ) ^ 2 * (((k + 1 : ℕ) : ℝ) + 1)) ≤
        ((k : ℝ) + 1) ^ 2 * 16 ^ (k + 1) := by
      calc ((k : ℝ) + 1) ^ 2 * (((k + 1).centralBinom : ℝ) ^ 2 * (((k + 1 : ℕ) : ℝ) + 1))
          = (((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ)) ^ 2 * ((k : ℝ) + 2) := by
            push_cast; ring
        _ = 4 * ((2 * (k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)) * (k.centralBinom : ℝ) ^ 2 := by
            rw [h']; ring
        _ ≤ 4 * (4 * ((k : ℝ) + 1) ^ 3) * (k.centralBinom : ℝ) ^ 2 := by gcongr
        _ = 16 * ((k : ℝ) + 1) ^ 2 * ((k.centralBinom : ℝ) ^ 2 * ((k : ℝ) + 1)) := by ring
        _ ≤ 16 * ((k : ℝ) + 1) ^ 2 * 16 ^ k := by gcongr
        _ = ((k : ℝ) + 1) ^ 2 * 16 ^ (k + 1) := by ring
    exact le_of_mul_le_mul_left key hk

/-- `C(n, ⌊n/2⌋)² (⌊n/2⌋ + 1) ≤ 4ⁿ`. -/
lemma choose_half_sq_le (n : ℕ) :
    (n.choose (n / 2) : ℝ) ^ 2 * (((n / 2 : ℕ) : ℝ) + 1) ≤ 4 ^ n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have e : 2 * k / 2 = k := by omega
    rw [e, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    norm_num
    exact centralBinom_sq_le k
  · have e : (2 * k + 1) / 2 = k := by omega
    rw [e]
    have hle : (2 * k + 1).choose k ≤ 2 * k.centralBinom := by
      rw [← Nat.choose_symm_half, Nat.choose_succ_succ, Nat.centralBinom_eq_two_mul_choose]
      have := Nat.choose_le_middle (k + 1) (2 * k)
      rw [show 2 * k / 2 = k by omega] at this
      simp only [Nat.succ_eq_add_one] at this ⊢
      omega
    have hle' : ((2 * k + 1).choose k : ℝ) ≤ 2 * (k.centralBinom : ℝ) := by exact_mod_cast hle
    have h0 : (0 : ℝ) ≤ ((2 * k + 1).choose k : ℝ) := Nat.cast_nonneg _
    calc ((2 * k + 1).choose k : ℝ) ^ 2 * ((k : ℝ) + 1)
        ≤ (2 * (k.centralBinom : ℝ)) ^ 2 * ((k : ℝ) + 1) := by gcongr
      _ = 4 * ((k.centralBinom : ℝ) ^ 2 * ((k : ℝ) + 1)) := by ring
      _ ≤ 4 * 16 ^ k := by gcongr; exact centralBinom_sq_le k
      _ = 4 ^ (2 * k + 1) := by rw [pow_succ, pow_mul]; norm_num; ring

/-- **The return probability of the path walk**: `[e^{sA}]_{xx} ≤ e^{2s}/√s` for `s > 0`. -/
theorem exp_pathAdj_apply_le (L : ℕ) (x : Fin L) {s : ℝ} (hs : 0 < s) :
    exp (s • pathAdj L) x x ≤ Real.exp (2 * s) / √s := by
  have hser := hasSum_exp_apply_real (s • pathAdj L) x x
  set r : ℝ := 2 * s with hr
  set lam : ℝ := √s with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr hs
  have hr0 : 0 < r := by rw [hr]; linarith
  have hf : HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
    have := NormedSpace.expSeries_div_hasSum_exp r
    rwa [← Real.exp_eq_exp_ℝ] at this
  have hf1 : HasSum (fun n : ℕ => r ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp r - 1) := by
    have := (hasSum_nat_add_iff' 1).mpr hf
    simpa using this
  have hb := (hf1.mul_left (lam / r)).add (hf.mul_left (1 / (2 * lam)))
  refine (hasSum_le (fun n => ?_) hser hb).trans ?_
  · -- termwise
    show ((n.factorial : ℝ))⁻¹ * ((s • pathAdj L) ^ n) x x ≤ _
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    set C : ℝ := (n.choose (n / 2) : ℝ) with hC
    have hc := pathAdj_pow_self_le L n x
    have hC0 : 0 ≤ C := Nat.cast_nonneg _
    have hfact : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    -- `C/2ⁿ ≤ λ/(n+1) + 1/(2λ)`
    have hCsq := choose_half_sq_le n
    have hhalf : ((n : ℝ) + 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) + 1 := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq : (C / 2 ^ n) ^ 2 ≤ 2 / ((n : ℝ) + 1) := by
      have hC2 : C ^ 2 * (((n : ℝ) + 1) / 2) ≤ 4 ^ n :=
        le_trans (mul_le_mul_of_nonneg_left hhalf (sq_nonneg C)) (by rw [hC]; exact hCsq)
      have h4 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, h4, div_le_div_iff₀ (by positivity) hn1]
      linarith
    have hamgm : 2 / ((n : ℝ) + 1) ≤ (lam / ((n : ℝ) + 1) + 1 / (2 * lam)) ^ 2 := by
      have e : (lam / ((n : ℝ) + 1) + 1 / (2 * lam)) ^ 2 =
          (lam / ((n : ℝ) + 1) - 1 / (2 * lam)) ^ 2 + 2 / ((n : ℝ) + 1) := by
        field_simp; ring
      rw [e]; nlinarith [sq_nonneg (lam / ((n : ℝ) + 1) - 1 / (2 * lam))]
    have hCb : C / 2 ^ n ≤ lam / ((n : ℝ) + 1) + 1 / (2 * lam) := by
      have h0 : 0 ≤ lam / ((n : ℝ) + 1) + 1 / (2 * lam) := by positivity
      exact (pow_le_pow_iff_left₀ (by positivity) h0 two_ne_zero).mp (hq.trans hamgm)
    have hsn : s ^ n = r ^ n / 2 ^ n := by
      rw [hr, mul_pow]; field_simp
    calc ((n.factorial : ℝ))⁻¹ * (s ^ n * ((pathAdj L) ^ n) x x)
        ≤ ((n.factorial : ℝ))⁻¹ * (s ^ n * C) := by gcongr
      _ = r ^ n / (n.factorial : ℝ) * (C / 2 ^ n) := by rw [hsn]; field_simp
      _ ≤ r ^ n / (n.factorial : ℝ) * (lam / ((n : ℝ) + 1) + 1 / (2 * lam)) := by gcongr
      _ = lam / r * (r ^ (n + 1) / ((n + 1).factorial : ℝ)) +
            1 / (2 * lam) * (r ^ n / (n.factorial : ℝ)) := by
          rw [Nat.factorial_succ]; push_cast; field_simp; ring
  · -- the sum
    have he : 0 < Real.exp r := Real.exp_pos r
    have hlr : lam / r = 1 / (2 * lam) := by
      rw [hr, hlam]
      have hss : √s * √s = s := Real.mul_self_sqrt hs.le
      field_simp
      nlinarith [hss]
    rw [hlr]
    have : 1 / (2 * lam) * (Real.exp r - 1) + 1 / (2 * lam) * Real.exp r ≤ Real.exp r / lam := by
      have h1 : 1 / (2 * lam) * (Real.exp r - 1) ≤ 1 / (2 * lam) * Real.exp r :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 1 / (2 * lam) * Real.exp r + 1 / (2 * lam) * Real.exp r = Real.exp r / lam := by
        field_simp; ring
      linarith
    exact this

/-! ### Domination of `e^{-τH₀}` by the path walk -/

/-- `σ_L = L^{1/6} √L` (`= L^{2/3}`), the scale of the hoppings near the edge. -/
def edgeScale (L : ℕ) : ℝ := (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ)

lemma edgeScale_pos {L : ℕ} (hL : 0 < L) : 0 < edgeScale L := by
  unfold edgeScale
  have : (0 : ℝ) < L := by exact_mod_cast hL
  positivity

lemma paperEdgeOp_eq (L : ℕ) :
    paperEdgeOp L = (2 * edgeScale L) • (1 : Matrix (Fin L) (Fin L) ℝ) - tridiag 0 (paperBond L) := by
  unfold paperEdgeOp edgeScale; congr 2; ring

lemma tridiag_paperBond_nonneg (L : ℕ) (i j : Fin L) : 0 ≤ tridiag 0 (paperBond L) i j := by
  rw [tridiag_zero_apply]
  unfold hopStep paperBond paperHop
  split_ifs <;> positivity

lemma tridiag_paperBond_le (L : ℕ) (i j : Fin L) :
    tridiag 0 (paperBond L) i j ≤ edgeScale L * pathAdj L i j := by
  rw [tridiag_zero_apply, pathAdj_apply]
  have hc : (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  have hb : ∀ k : ℕ, k + 1 ≤ L → paperBond L k ≤ edgeScale L := by
    intro k hk
    unfold paperBond paperHop edgeScale
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc
    exact_mod_cast hk
  have hj := j.isLt
  have hi := i.isLt
  unfold hopStep
  by_cases h1 : (j : ℕ) = i + 1
  · rw [if_pos h1, if_pos (Or.inl h1), mul_one]; exact hb _ (by omega)
  · rw [if_neg h1]
    by_cases h2 : (i : ℕ) = j + 1
    · rw [if_pos h2, if_pos (Or.inr h2), mul_one]; exact hb _ (by omega)
    · rw [if_neg h2, if_neg (by tauto), mul_zero]

/-- Entrywise monotonicity of the exponential of nonnegative matrices. -/
lemma exp_apply_mono_of_nonneg {N : ℕ} {B B' : Matrix (Fin N) (Fin N) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hBB : ∀ i j, B i j ≤ B' i j) (i j : Fin N) :
    exp B i j ≤ exp B' i j :=
  hasSum_le (fun n => mul_le_mul_of_nonneg_left (pow_apply_mono hB hBB n i j) (by positivity))
    (hasSum_exp_apply_real B i j) (hasSum_exp_apply_real B' i j)

/-- **Heat kernel bound (HK)**: `[e^{-τH₀}]_{xx} ≤ (τ σ_L)^{-1/2}` for `τ > 0`. -/
theorem exp_paperEdgeOp_apply_le {L : ℕ} (hL : 0 < L) (x : Fin L) {τ : ℝ} (hτ : 0 < τ) :
    exp ((-τ) • paperEdgeOp L) x x ≤ 1 / √(τ * edgeScale L) := by
  have hσ := edgeScale_pos hL
  have e : (-τ) • paperEdgeOp L = (-(τ * (2 * edgeScale L))) • (1 : Matrix (Fin L) (Fin L) ℝ) +
      τ • tridiag 0 (paperBond L) := by
    rw [paperEdgeOp_eq]; module
  have hmono : exp (τ • tridiag 0 (paperBond L)) x x ≤ exp ((τ * edgeScale L) • pathAdj L) x x := by
    refine exp_apply_mono_of_nonneg (fun i j => ?_) (fun i j => ?_) x x
    · rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hτ.le (tridiag_paperBond_nonneg L i j)
    · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (tridiag_paperBond_le L i j) hτ.le
  have hwalk := exp_pathAdj_apply_le L x (mul_pos hτ hσ)
  rw [e, exp_smul_one_add_real, Matrix.smul_apply, smul_eq_mul]
  calc Real.exp (-(τ * (2 * edgeScale L))) * exp (τ • tridiag 0 (paperBond L)) x x
      ≤ Real.exp (-(τ * (2 * edgeScale L))) * (Real.exp (2 * (τ * edgeScale L)) /
          √(τ * edgeScale L)) :=
        mul_le_mul_of_nonneg_left (hmono.trans hwalk) (Real.exp_pos _).le
    _ = 1 / √(τ * edgeScale L) := by
        rw [mul_div_assoc', ← Real.exp_add, show -(τ * (2 * edgeScale L)) +
          2 * (τ * edgeScale L) = 0 by ring, Real.exp_zero]

/-! ### Spectral representation of the diagonal -/

/-- `[e^{-τH}]_{xx} = Σ_k U_{xk}² e^{-τλ_k}` in the eigenbasis of a symmetric `H`. -/
lemma exp_neg_smul_apply_eq {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian) (τ : ℝ)
    (x : Fin N) :
    exp ((-τ) • H) x x = ∑ k, (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) x k ^ 2 *
      Real.exp (-τ * hH.eigenvalues k) := by
  have hspec := hH.spectral_theorem
  set u := hH.eigenvectorUnitary
  set U := Unitary.toUnits u
  have h1 : (u : Matrix (Fin N) (Fin N) ℝ) = (U : Matrix (Fin N) (Fin N) ℝ) := rfl
  have h2 : star (U : Matrix (Fin N) (Fin N) ℝ) =
      ((U⁻¹ : (Matrix (Fin N) (Fin N) ℝ)ˣ) : Matrix (Fin N) (Fin N) ℝ) := rfl
  rw [Unitary.conjStarAlgAut_apply, h1, h2] at hspec
  have e : (-τ) • H = (U : Matrix (Fin N) (Fin N) ℝ) *
      ((-τ) • diagonal (RCLike.ofReal ∘ hH.eigenvalues)) *
        ((U⁻¹ : (Matrix (Fin N) (Fin N) ℝ)ˣ) : Matrix (Fin N) (Fin N) ℝ) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Matrix.exp_units_conj, exp_smul_diagonal', ← h2, ← h1]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id]
  ring

/-- The eigenvalues of a symmetric matrix with nonnegative quadratic form are nonnegative. -/
lemma eigenvalues_nonneg_of_quadForm {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian)
    (hpos : ∀ v : Fin N → ℝ, 0 ≤ v ⬝ᵥ (H *ᵥ v)) (k : Fin N) : 0 ≤ hH.eigenvalues k := by
  rw [hH.eigenvalues_eq]
  simp only [star_trivial, RCLike.re_to_real]
  exact hpos _

lemma sum_eigenvectorUnitary_sq {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian)
    (x : Fin N) : ∑ k, (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) x k ^ 2 = 1 := by
  have h := exp_neg_smul_apply_eq hH 0 x
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_apply_eq, zero_mul,
    Real.exp_zero, mul_one] at h
  exact h.symm

/-- The diagonal of `e^{-τH}` (`H` symmetric with nonnegative form) is antitone in `τ ≥ 0`. -/
lemma exp_neg_smul_apply_anti {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian)
    (hpos : ∀ v : Fin N → ℝ, 0 ≤ v ⬝ᵥ (H *ᵥ v)) (x : Fin N) {τ τ' : ℝ} (hττ : τ ≤ τ') :
    exp ((-τ') • H) x x ≤ exp ((-τ) • H) x x := by
  rw [exp_neg_smul_apply_eq hH, exp_neg_smul_apply_eq hH]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (sq_nonneg _)
  have := eigenvalues_nonneg_of_quadForm hH hpos k
  nlinarith

lemma exp_neg_smul_apply_nonneg {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian)
    (τ : ℝ) (x : Fin N) : 0 ≤ exp ((-τ) • H) x x := by
  rw [exp_neg_smul_apply_eq hH]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

lemma exp_neg_smul_apply_le_one {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian)
    (hpos : ∀ v : Fin N → ℝ, 0 ≤ v ⬝ᵥ (H *ᵥ v)) (x : Fin N) {τ : ℝ} (hτ : 0 ≤ τ) :
    exp ((-τ) • H) x x ≤ 1 := by
  have h := exp_neg_smul_apply_anti hH hpos x hτ
  simpa using h

lemma paperEdgeOp_quadForm_nonneg (L : ℕ) (v : Fin L → ℝ) : 0 ≤ v ⬝ᵥ (paperEdgeOp L *ᵥ v) := by
  rw [paperEdgeOp_quadForm]
  refine add_nonneg ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (paperPot_nonneg L i) (sq_nonneg _))
  unfold dirichletForm
  refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
  unfold paperBond paperHop
  positivity

/-- The diagonal of `e^{-τH₀}` is antitone in `τ ≥ 0`. -/
theorem exp_paperEdgeOp_apply_anti (L : ℕ) (x : Fin L) {τ τ' : ℝ} (hττ : τ ≤ τ') :
    exp ((-τ') • paperEdgeOp L) x x ≤ exp ((-τ) • paperEdgeOp L) x x :=
  exp_neg_smul_apply_anti (paperEdgeOp_isHermitian L) (paperEdgeOp_quadForm_nonneg L) x hττ

lemma exp_paperEdgeOp_apply_nonneg (L : ℕ) (x : Fin L) (τ : ℝ) :
    0 ≤ exp ((-τ) • paperEdgeOp L) x x :=
  exp_neg_smul_apply_nonneg (paperEdgeOp_isHermitian L) τ x

lemma exp_paperEdgeOp_apply_le_one (L : ℕ) (x : Fin L) {τ : ℝ} (hτ : 0 ≤ τ) :
    exp ((-τ) • paperEdgeOp L) x x ≤ 1 :=
  exp_neg_smul_apply_le_one (paperEdgeOp_isHermitian L) (paperEdgeOp_quadForm_nonneg L) x hτ

lemma trace_exp_paperEdgeOp_le_card (L : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    trace (exp ((-τ) • paperEdgeOp L)) ≤ L := by
  unfold Matrix.trace
  calc ∑ i, (exp ((-τ) • paperEdgeOp L)).diag i ≤ ∑ _i : Fin L, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => exp_paperEdgeOp_apply_le_one L i hτ
    _ = L := by simp

/-! ### The free trace at all temperatures -/

/-- **Free trace bound** valid for every `s > 0`: `Tr e^{-sH₀} ≤ 16 (2 + log L / s)² + 2`. -/
theorem trace_exp_paperEdgeOp_le (L : ℕ) (hL : 1 ≤ L) {s : ℝ} (hs : 0 < s) :
    trace (exp ((-s) • paperEdgeOp L)) ≤ 16 * (2 + Real.log L / s) ^ 2 + 2 := by
  set E := max 1 (Real.log L / s) with hE
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log L / s := div_nonneg (Real.log_nonneg (by exact_mod_cast hL)) hs.le
  have hE1 : 1 ≤ E := le_max_left _ _
  have hE2 : E + 1 ≤ 2 + Real.log L / s := by
    have : E ≤ 1 + Real.log L / s := max_le (by linarith) (by linarith)
    linarith
  have hsq : 0 ≤ E + 1 := by linarith
  by_cases hcond : 4 * (E + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3)
  · have h := free_trace_le_log L hL hs hcond
    have hsE : √E ≤ E := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have : 4 * E * √E ≤ 16 * (2 + Real.log L / s) ^ 2 := by
      have h1 : 4 * E * √E ≤ 4 * E * E := mul_le_mul_of_nonneg_left hsE (by linarith)
      nlinarith
    linarith
  · push_neg at hcond
    have hTr := trace_exp_paperEdgeOp_le_card L hs.le
    set y := (L : ℝ) ^ ((1 : ℝ) / 3) with hy
    have hy1 : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast hL) (by norm_num)
    have hy2 : (L : ℝ) ^ ((2 : ℝ) / 3) = y ^ 2 := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
    have hy3 : (L : ℝ) = y ^ 3 := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
    rw [hy2] at hcond
    have hL16 : (L : ℝ) ≤ 16 * (E + 1) ^ 2 := by
      rw [hy3]
      have h1 : y ^ 3 ≤ y ^ 4 := pow_le_pow_right₀ hy1 (by norm_num)
      have h2 : y ^ 4 = (y ^ 2) ^ 2 := by ring
      have h3 : (y ^ 2) ^ 2 ≤ (4 * (E + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcond.le 2
      nlinarith
    have : 16 * (E + 1) ^ 2 ≤ 16 * (2 + Real.log L / s) ^ 2 := by
      have := pow_le_pow_left₀ hsq hE2 2
      linarith
    linarith

end

end MellinAveraging.I4

import Mathlib
import MellinAveraging.CrossRank.Depth

/-!
# The free operators of two ranks on the common depths

`notes/crossrank/PROOF.md` §4.2. On the depths `dd < D'` (`2D' ≤ L`, `2D' ≤ L_r`), with
`λ = c₀^{L_r}/c₀^L = (L_r/L)^{2/3}` and `κ = 2|L - L_r|/L_r`:

  `|ψᵀ F_{L_r} ψ - λ ψᵀ F_L ψ| ≤ κ λ ψᵀ F_L ψ`,   `ψᵀ F_L ψ ≥ 0`,

`F_N = depthFree N D'`. Writing `ψᵀF_Nψ = Σ_dd b^N_dd (ψ_dd - ψ_{dd+1})² + Σ_dd V^N_dd ψ_dd²`
(`quadForm_free`), each coefficient is compared:
`|b^{L_r}_dd - λ b^L_dd| ≤ κ λ b^L_dd` and `|V^{L_r}_dd - λ V^L_dd| ≤ κ λ V^L_dd`, from
`b^N_dd = N^{1/6} √(N - 1 - dd)`, `V^L_dd ≥ L^{1/6}(2dd+1)/(2√L)`.
-/

open Matrix Finset

noncomputable section

namespace MellinAveraging.CrossRank

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit

/-! ### Square-root inequalities -/

lemma sqrt_sub_sqrt_ge {X k : ℝ} (hX : 0 < X) (hk0 : 0 ≤ k) (hkX : k ≤ X) :
    k / (2 * √X) ≤ √X - √(X - k) := by
  have hsX : 0 < √X := Real.sqrt_pos.mpr hX
  have hs : √(X - k) ≤ √X := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 ≤ √(X - k) := Real.sqrt_nonneg _
  have hprod : (√X - √(X - k)) * (√X + √(X - k)) = k := by
    have h1 := Real.sq_sqrt hX.le
    have h2 := Real.sq_sqrt (show 0 ≤ X - k by linarith)
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma abs_sqrt_one_sub_sub_le {p q : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 2) : |√(1 - p) - √(1 - q)| ≤ |p - q| := by
  have hhalf : (1 : ℝ) / 2 ≤ √(1 / 2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpp : (1 : ℝ) / 2 ≤ √(1 - p) := hhalf.trans (Real.sqrt_le_sqrt (by linarith))
  have hqq : (1 : ℝ) / 2 ≤ √(1 - q) := hhalf.trans (Real.sqrt_le_sqrt (by linarith))
  have hprod : (√(1 - p) - √(1 - q)) * (√(1 - p) + √(1 - q)) = q - p := by
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - p by linarith)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - q by linarith)
    nlinarith
  have habs : |√(1 - p) - √(1 - q)| * (√(1 - p) + √(1 - q)) = |p - q| := by
    rw [← abs_of_pos (show 0 < √(1 - p) + √(1 - q) by linarith), ← abs_mul, hprod, abs_sub_comm]
  have h0 := abs_nonneg (√(1 - p) - √(1 - q))
  nlinarith

/-! ### The coefficients -/

/-- `b^N_dd = N^{1/6} √(N - 1 - dd)`. -/
lemma depthBond_eq {N dd : ℕ} (h : dd + 2 ≤ N) :
    depthBond N dd = (N : ℝ) ^ ((1 : ℝ) / 6) * √((N : ℝ) - 1 - dd) := by
  unfold depthBond paperBond paperHop
  congr 2
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The potential of the depth form: `V^N_dd = c₀ - b_dd - [dd ≥ 1] b_{dd-1}`. -/
def depthPot (N : ℕ) (dd : ℕ) : ℝ :=
  cZero N - depthBond N dd - (if dd = 0 then 0 else depthBond N (dd - 1))

/-- The split of the depth form. -/
lemma quadForm_depthFree (N D' : ℕ) (ψ : Fin D' → ℝ) :
    ψ ⬝ᵥ (depthFree N D' *ᵥ ψ) =
      dirichletForm (depthBond N) ψ + ∑ i : Fin D', depthPot N i * ψ i ^ 2 := by
  unfold depthFree depthPot
  exact quadForm_free _ _ ψ

/-- `λ = c₀^{L_r}/c₀^L`. -/
def lam (L Lr : ℕ) : ℝ := cZero Lr / cZero L

section Compare

variable {L Lr D' : ℕ}

lemma cZero_pos {N : ℕ} (hN : 1 ≤ N) : 0 < cZero N := by
  unfold cZero
  have : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

/-- `λ b^L_dd = K √(1 - a/L)` and `b^{L_r}_dd = K √(1 - a/L_r)`, `K = L_r^{1/6} √L_r`,
`a = dd + 1`. -/
lemma bond_forms (hL : 1 ≤ L) (hLr : 1 ≤ Lr) {dd : ℕ} (h1 : dd + 2 ≤ L) (h2 : dd + 2 ≤ Lr) :
    lam L Lr * depthBond L dd =
        (Lr : ℝ) ^ ((1 : ℝ) / 6) * √(Lr : ℝ) * √(1 - ((dd : ℝ) + 1) / L) ∧
      depthBond Lr dd = (Lr : ℝ) ^ ((1 : ℝ) / 6) * √(Lr : ℝ) * √(1 - ((dd : ℝ) + 1) / Lr) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast hLr
  have hsL : 0 < (L : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hL0 _
  have hqL : 0 < √(L : ℝ) := Real.sqrt_pos.mpr hL0
  have hqLr : 0 < √(Lr : ℝ) := Real.sqrt_pos.mpr hLr0
  have key : ∀ {N : ℝ}, 0 < N → √(N - 1 - dd) = √N * √(1 - ((dd : ℝ) + 1) / N) := by
    intro N hN
    rw [← Real.sqrt_mul hN.le]
    congr 1
    field_simp
    ring
  constructor
  · rw [depthBond_eq h1, lam, cZero, cZero, key hL0]
    field_simp
  · rw [depthBond_eq h2, key hLr0]
    ring

/-- `|b^{L_r}_dd - λ b^L_dd| ≤ K a |L - L_r|/(L L_r)`, `a = dd + 1 ≤ min(L, L_r)/2`. -/
lemma abs_bond_sub_le (hL : 1 ≤ L) (hLr : 1 ≤ Lr) {dd : ℕ} (h1 : 2 * (dd + 1) ≤ L)
    (h2 : 2 * (dd + 1) ≤ Lr) :
    |depthBond Lr dd - lam L Lr * depthBond L dd| ≤
      (Lr : ℝ) ^ ((1 : ℝ) / 6) * √(Lr : ℝ) * (((dd : ℝ) + 1) * |(L : ℝ) - Lr| / (L * Lr)) := by
  obtain ⟨e1, e2⟩ := bond_forms hL hLr (dd := dd) (by omega) (by omega)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast hLr
  have hK : 0 ≤ (Lr : ℝ) ^ ((1 : ℝ) / 6) * √(Lr : ℝ) := by positivity
  have ha1 : ((dd : ℝ) + 1) / L ≤ 1 / 2 := by
    rw [div_le_iff₀ hL0]
    have : ((2 * (dd + 1) : ℕ) : ℝ) ≤ L := by exact_mod_cast h1
    push_cast at this
    linarith
  have ha2 : ((dd : ℝ) + 1) / Lr ≤ 1 / 2 := by
    rw [div_le_iff₀ hLr0]
    have : ((2 * (dd + 1) : ℕ) : ℝ) ≤ Lr := by exact_mod_cast h2
    push_cast at this
    linarith
  rw [e1, e2, ← mul_sub, abs_mul, abs_of_nonneg hK]
  refine mul_le_mul_of_nonneg_left ?_ hK
  refine (abs_sqrt_one_sub_sub_le (by positivity) ha2 (by positivity) ha1).trans (le_of_eq ?_)
  rw [show ((dd : ℝ) + 1) / Lr - ((dd : ℝ) + 1) / L = ((dd : ℝ) + 1) * ((L : ℝ) - Lr) / (L * Lr) by
    field_simp, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (dd : ℝ) + 1),
    abs_of_pos (by positivity : (0 : ℝ) < L * Lr)]

/-- **Bond comparison**: `|b^{L_r}_dd - λ b^L_dd| ≤ κ λ b^L_dd`. -/
lemma abs_bond_sub_le_rel (hL : 1 ≤ L) (hLr : 1 ≤ Lr) {dd : ℕ} (h1 : 2 * (dd + 1) ≤ L)
    (h2 : 2 * (dd + 1) ≤ Lr) :
    |depthBond Lr dd - lam L Lr * depthBond L dd| ≤
      2 * |(L : ℝ) - Lr| / Lr * (lam L Lr * depthBond L dd) := by
  refine (abs_bond_sub_le hL hLr h1 h2).trans ?_
  obtain ⟨e1, -⟩ := bond_forms hL hLr (dd := dd) (by omega) (by omega)
  rw [e1]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast hLr
  have hK : 0 ≤ (Lr : ℝ) ^ ((1 : ℝ) / 6) * √(Lr : ℝ) := by positivity
  have ha1 : ((dd : ℝ) + 1) / L ≤ 1 / 2 := by
    rw [div_le_iff₀ hL0]
    have : ((2 * (dd + 1) : ℕ) : ℝ) ≤ L := by exact_mod_cast h1
    push_cast at this
    linarith
  have hu : (1 : ℝ) / 2 ≤ √(1 - ((dd : ℝ) + 1) / L) := by
    have hhalf : (1 : ℝ) / 2 ≤ √(1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact hhalf.trans (Real.sqrt_le_sqrt (by linarith))
  have ha : ((dd : ℝ) + 1) / L ≤ 1 := by linarith
  have hX : 0 ≤ |(L : ℝ) - Lr| / Lr := by positivity
  -- `a|L-Lr|/(L Lr) = (a/L)(|L-Lr|/Lr) ≤ 2 · (1/2) · (|L-Lr|/Lr)`
  have e : ((dd : ℝ) + 1) * |(L : ℝ) - Lr| / (L * Lr) =
      (((dd : ℝ) + 1) / L) * (|(L : ℝ) - Lr| / Lr) := by
    field_simp
  rw [e]
  have h3 : (((dd : ℝ) + 1) / L) * (|(L : ℝ) - Lr| / Lr) ≤
      2 * (|(L : ℝ) - Lr| / Lr) * √(1 - ((dd : ℝ) + 1) / L) := by
    have h4 : (((dd : ℝ) + 1) / L) * (|(L : ℝ) - Lr| / Lr) ≤ |(L : ℝ) - Lr| / Lr :=
      mul_le_of_le_one_left hX ha
    nlinarith
  calc (Lr : ℝ) ^ ((1 : ℝ) / 6) * √(Lr : ℝ) * ((((dd : ℝ) + 1) / L) * (|(L : ℝ) - Lr| / Lr))
      ≤ (Lr : ℝ) ^ ((1 : ℝ) / 6) * √(Lr : ℝ) *
          (2 * (|(L : ℝ) - Lr| / Lr) * √(1 - ((dd : ℝ) + 1) / L)) :=
        mul_le_mul_of_nonneg_left h3 hK
    _ = 2 * |(L : ℝ) - Lr| / Lr *
          ((Lr : ℝ) ^ ((1 : ℝ) / 6) * √(Lr : ℝ) * √(1 - ((dd : ℝ) + 1) / L)) := by ring

/-- `V^L_dd ≥ L^{1/6}(2dd+1)/(2√L)` for `dd + 2 ≤ L`. -/
lemma depthPot_ge (hL : 1 ≤ L) {dd : ℕ} (h : dd + 2 ≤ L) :
    (L : ℝ) ^ ((1 : ℝ) / 6) * ((2 * (dd : ℝ) + 1) / (2 * √(L : ℝ))) ≤ depthPot L dd := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : 0 < (L : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hL0 _
  have hdd : (dd : ℝ) + 2 ≤ L := by exact_mod_cast h
  have hA := sqrt_sub_sqrt_ge hL0 (show (0 : ℝ) ≤ (dd : ℝ) + 1 by positivity) (by linarith)
  unfold depthPot
  rw [depthBond_eq h, cZero]
  split_ifs with h0
  · subst h0
    simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero] at hA ⊢
    have hq : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    have h2 : 1 / (2 * √(L : ℝ)) ≤ 2 * √(L : ℝ) - √((L : ℝ) - 1) := by linarith
    have := mul_le_mul_of_nonneg_left h2 hs.le
    linarith
  · have hB := sqrt_sub_sqrt_ge hL0 (show (0 : ℝ) ≤ (dd : ℝ) by positivity) (by linarith)
    rw [depthBond_eq (by omega : dd - 1 + 2 ≤ L)]
    have e1 : ((dd - 1 : ℕ) : ℝ) = (dd : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [e1, show (L : ℝ) - 1 - ((dd : ℝ) - 1) = (L : ℝ) - dd by ring,
      show (L : ℝ) - 1 - (dd : ℝ) = (L : ℝ) - ((dd : ℝ) + 1) by ring]
    have hsum : (2 * (dd : ℝ) + 1) / (2 * √(L : ℝ)) ≤
        2 * √(L : ℝ) - √((L : ℝ) - ((dd : ℝ) + 1)) - √((L : ℝ) - dd) := by
      have e2 : (2 * (dd : ℝ) + 1) / (2 * √(L : ℝ)) =
          ((dd : ℝ) + 1) / (2 * √(L : ℝ)) + (dd : ℝ) / (2 * √(L : ℝ)) := by ring
      rw [e2]
      linarith
    have := mul_le_mul_of_nonneg_left hsum hs.le
    linarith

/-- **Potential comparison**: `|V^{L_r}_dd - λ V^L_dd| ≤ κ λ V^L_dd`. -/
lemma abs_pot_sub_le_rel (hL : 1 ≤ L) (hLr : 1 ≤ Lr) {dd : ℕ} (h1 : 2 * (dd + 1) ≤ L)
    (h2 : 2 * (dd + 1) ≤ Lr) :
    |depthPot Lr dd - lam L Lr * depthPot L dd| ≤
      2 * |(L : ℝ) - Lr| / Lr * (lam L Lr * depthPot L dd) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast hLr
  have hsL : 0 < (L : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hL0 _
  have hqL : 0 < √(L : ℝ) := Real.sqrt_pos.mpr hL0
  set K := (Lr : ℝ) ^ ((1 : ℝ) / 6) * √(Lr : ℝ) with hKdef
  have hK : 0 ≤ K := by positivity
  have hlamK : lam L Lr = K / ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ)) := by
    unfold lam cZero; rw [hKdef]; field_simp
  have hc : cZero Lr = lam L Lr * cZero L := by
    unfold lam; field_simp [(cZero_pos hL).ne']
  -- the difference is a sum of at most two bond differences
  have hdiff : |depthPot Lr dd - lam L Lr * depthPot L dd| ≤
      K * ((2 * (dd : ℝ) + 1) * |(L : ℝ) - Lr| / (L * Lr)) := by
    have hb := abs_bond_sub_le hL hLr h1 h2
    unfold depthPot
    rw [hc]
    split_ifs with h0
    · subst h0
      rw [show lam L Lr * cZero L - depthBond Lr 0 - 0 - lam L Lr * (cZero L - depthBond L 0 - 0)
        = -(depthBond Lr 0 - lam L Lr * depthBond L 0) by ring, abs_neg]
      calc _ ≤ _ := hb
        _ = _ := by rw [hKdef]; push_cast; ring
    · have hb' := abs_bond_sub_le hL hLr (dd := dd - 1) (by omega) (by omega)
      have e1 : ((dd - 1 : ℕ) : ℝ) + 1 = dd := by rw [Nat.cast_sub (by omega)]; simp
      rw [e1] at hb'
      rw [show lam L Lr * cZero L - depthBond Lr dd - depthBond Lr (dd - 1) -
          lam L Lr * (cZero L - depthBond L dd - depthBond L (dd - 1)) =
          -(depthBond Lr dd - lam L Lr * depthBond L dd) -
            (depthBond Lr (dd - 1) - lam L Lr * depthBond L (dd - 1)) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      have e2 : K * ((2 * (dd : ℝ) + 1) * |(L : ℝ) - Lr| / (L * Lr)) =
          K * (((dd : ℝ) + 1) * |(L : ℝ) - Lr| / (L * Lr)) +
            K * ((dd : ℝ) * |(L : ℝ) - Lr| / (L * Lr)) := by ring
      rw [e2]
      exact add_le_add hb hb'
  refine hdiff.trans ?_
  have hV := depthPot_ge hL (dd := dd) (by omega)
  have hlow : K * ((2 * (dd : ℝ) + 1) / (2 * L)) ≤ lam L Lr * depthPot L dd := by
    rw [hlamK]
    have hden : 0 < (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) := by positivity
    calc K * ((2 * (dd : ℝ) + 1) / (2 * L))
        = K / ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ)) *
          ((L : ℝ) ^ ((1 : ℝ) / 6) * ((2 * (dd : ℝ) + 1) / (2 * √(L : ℝ)))) := by
          field_simp
          rw [Real.sq_sqrt hL0.le]
      _ ≤ K / ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ)) * depthPot L dd :=
          mul_le_mul_of_nonneg_left hV (by positivity)
  have hX : 0 ≤ 2 * |(L : ℝ) - Lr| / Lr := by positivity
  calc K * ((2 * (dd : ℝ) + 1) * |(L : ℝ) - Lr| / (L * Lr))
      = 2 * |(L : ℝ) - Lr| / Lr * (K * ((2 * (dd : ℝ) + 1) / (2 * L))) := by
        field_simp
    _ ≤ 2 * |(L : ℝ) - Lr| / Lr * (lam L Lr * depthPot L dd) :=
        mul_le_mul_of_nonneg_left hlow hX

lemma depthBond_nonneg (N dd : ℕ) : 0 ≤ depthBond N dd := paperBond_nonneg N _

lemma depthPot_nonneg (hL : 1 ≤ L) {dd : ℕ} (h : dd + 2 ≤ L) : 0 ≤ depthPot L dd := by
  refine le_trans ?_ (depthPot_ge hL h)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  positivity

lemma lam_pos (hL : 1 ≤ L) (hLr : 1 ≤ Lr) : 0 < lam L Lr :=
  div_pos (cZero_pos hLr) (cZero_pos hL)

/-- **The free form is nonnegative** on the depths `< D'` (`D' + 1 ≤ L`). -/
theorem quadForm_depthFree_nonneg (hL : 1 ≤ L) (hD : D' + 1 ≤ L) (ψ : Fin D' → ℝ) :
    0 ≤ ψ ⬝ᵥ (depthFree L D' *ᵥ ψ) := by
  rw [quadForm_depthFree]
  refine add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (depthBond_nonneg _ _)
    (sq_nonneg _)) (Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _))
  exact depthPot_nonneg hL (by have := i.isLt; omega)

/-- **Relative comparison of the free forms of two ranks.** -/
theorem abs_quadForm_depthFree_sub_le (hL : 1 ≤ L) (hLr : 1 ≤ Lr) (h1 : 2 * D' ≤ L)
    (h2 : 2 * D' ≤ Lr) (ψ : Fin D' → ℝ) :
    |ψ ⬝ᵥ (depthFree Lr D' *ᵥ ψ) - lam L Lr * (ψ ⬝ᵥ (depthFree L D' *ᵥ ψ))| ≤
      2 * |(L : ℝ) - Lr| / Lr * (lam L Lr * (ψ ⬝ᵥ (depthFree L D' *ᵥ ψ))) := by
  rw [quadForm_depthFree, quadForm_depthFree]
  set κ := 2 * |(L : ℝ) - Lr| / Lr
  have hdir : dirichletForm (depthBond Lr) ψ - lam L Lr * dirichletForm (depthBond L) ψ =
      ∑ j ∈ range D', (depthBond Lr j - lam L Lr * depthBond L j) *
        (extZ ψ j - extZ ψ (j + 1)) ^ 2 := by
    unfold dirichletForm
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hpot : ∑ i : Fin D', depthPot Lr i * ψ i ^ 2 -
      lam L Lr * ∑ i : Fin D', depthPot L i * ψ i ^ 2 =
      ∑ i : Fin D', (depthPot Lr i - lam L Lr * depthPot L i) * ψ i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  have e : dirichletForm (depthBond Lr) ψ + ∑ i : Fin D', depthPot Lr i * ψ i ^ 2 -
      lam L Lr * (dirichletForm (depthBond L) ψ + ∑ i : Fin D', depthPot L i * ψ i ^ 2) =
      (dirichletForm (depthBond Lr) ψ - lam L Lr * dirichletForm (depthBond L) ψ) +
      (∑ i : Fin D', depthPot Lr i * ψ i ^ 2 - lam L Lr * ∑ i : Fin D', depthPot L i * ψ i ^ 2) := by
    ring
  rw [e, hdir, hpot]
  have hb : |∑ j ∈ range D', (depthBond Lr j - lam L Lr * depthBond L j) *
      (extZ ψ j - extZ ψ (j + 1)) ^ 2| ≤
      κ * (lam L Lr * dirichletForm (depthBond L) ψ) := by
    unfold dirichletForm
    rw [mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have hjD : j < D' := mem_range.mp hj
    rw [abs_mul, abs_of_nonneg (sq_nonneg (extZ ψ j - extZ ψ (j + 1)))]
    have := abs_bond_sub_le_rel hL hLr (dd := j) (by omega) (by omega)
    calc |depthBond Lr j - lam L Lr * depthBond L j| * (extZ ψ j - extZ ψ (j + 1)) ^ 2
        ≤ κ * (lam L Lr * depthBond L j) * (extZ ψ j - extZ ψ (j + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = κ * (lam L Lr * (depthBond L j * (extZ ψ j - extZ ψ (j + 1)) ^ 2)) := by ring
  have hp : |∑ i : Fin D', (depthPot Lr i - lam L Lr * depthPot L i) * ψ i ^ 2| ≤
      κ * (lam L Lr * ∑ i : Fin D', depthPot L i * ψ i ^ 2) := by
    rw [mul_sum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ψ i))]
    have := abs_pot_sub_le_rel hL hLr (dd := i) (by have := i.isLt; omega)
      (by have := i.isLt; omega)
    calc |depthPot Lr i - lam L Lr * depthPot L i| * ψ i ^ 2
        ≤ κ * (lam L Lr * depthPot L i) * ψ i ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = κ * (lam L Lr * (depthPot L i * ψ i ^ 2)) := by ring
  calc |(∑ j ∈ range D', (depthBond Lr j - lam L Lr * depthBond L j) *
        (extZ ψ j - extZ ψ (j + 1)) ^ 2) +
        ∑ i : Fin D', (depthPot Lr i - lam L Lr * depthPot L i) * ψ i ^ 2|
      ≤ κ * (lam L Lr * dirichletForm (depthBond L) ψ) +
          κ * (lam L Lr * ∑ i : Fin D', depthPot L i * ψ i ^ 2) :=
        (abs_add_le _ _).trans (add_le_add hb hp)
    _ = κ * (lam L Lr * (dirichletForm (depthBond L) ψ +
          ∑ i : Fin D', depthPot L i * ψ i ^ 2)) := by ring

end Compare

end MellinAveraging.CrossRank

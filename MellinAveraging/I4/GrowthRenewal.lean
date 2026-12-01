import Mathlib
import MellinAveraging.I4.GrowthHeat

/-!
# Rank-one renewal and the largest-gap bound (PROOF.md §C6–C7)

For the rank-one slice `X = K diag(1 + ε e_x)` (`K = e^{-δH₀}`) the diagonal entries
`R_n = [Xⁿ]_{xx}` satisfy the renewal identity (`rankOne_renewal`)

    R_n = (1+ε) κ_n + ε Σ_{1≤g<n} κ_g R_{n-g},      κ_g = [K^g]_{xx}.

Iterating it (`renewal_le_gapConv`) bounds `R_n` by the iterated convolutions `gapConv κ q n`
(compositions of `n` into `q+1` gaps `≥ 1`), whose total mass is `S^{q+1}`
(`sum_gapConv_le`, `S = Σ_{1≤g≤N} κ_g`). One gap is at least `n/(q+1)`; for antitone `κ` this
gives `gapConv κ q n ≤ (q+1) κ_{⌊n/(q+1)⌋} S^q` (`gapConv_le`). Altogether (`renewal_le`):

    R_n ≤ (1+ε) Σ_{q<n} (q+1) (εS)^q κ_{⌊n/(q+1)⌋}.

For `H₀ = paperEdgeOp L` (`rkX_paperEdgeOp_apply_le`): with `δ = t/m`, `δμ' ≤ 1/2` and the heat
kernel bound, `εS ≤ θ := 4μ'√t/√σ_L`, and `κ_{⌊m/(q+1)⌋} ≤ [e^{-(t/(2q+2))H₀}]_{xx}`, so

    [X^m]_{xx} ≤ 2 Σ_{q<m} (q+1) θ^q [e^{-(t/(2q+2))H₀}]_{xx}.
-/

open Matrix NormedSpace Finset

namespace MellinAveraging.I4

noncomputable section

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit

/-! ### Abstract renewal sequences -/

/-- Iterated convolutions with gaps `≥ 1`: `c₀ = κ`, `c_{q+1}(n) = Σ_{1 ≤ g < n} κ_g c_q(n-g)`. -/
def gapConv (κ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => κ n
  | q + 1, n => ∑ g ∈ Ico 1 n, κ g * gapConv κ q (n - g)

lemma gapConv_nonneg {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) : ∀ q n, 0 ≤ gapConv κ q n
  | 0, n => hκ n
  | q + 1, n => Finset.sum_nonneg fun g _ => mul_nonneg (hκ g) (gapConv_nonneg hκ q (n - g))

/-- Total mass: `Σ_{1≤n≤N} c_q(n) ≤ S^{q+1}`, `S = Σ_{1≤g≤N} κ_g`. -/
lemma sum_gapConv_le {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (N : ℕ) : ∀ q,
    ∑ n ∈ Ico 1 (N + 1), gapConv κ q n ≤ (∑ g ∈ Ico 1 (N + 1), κ g) ^ (q + 1)
  | 0 => by simp [gapConv]
  | q + 1 => by
    have ih := sum_gapConv_le hκ N q
    set S := ∑ g ∈ Ico 1 (N + 1), κ g with hS
    simp only [gapConv]
    rw [Finset.sum_comm' (t' := Ico 1 (N + 1)) (s' := fun g => Ico (g + 1) (N + 1))]
    · calc ∑ g ∈ Ico 1 (N + 1), ∑ n ∈ Ico (g + 1) (N + 1), κ g * gapConv κ q (n - g)
          ≤ ∑ g ∈ Ico 1 (N + 1), κ g * S ^ (q + 1) := by
            refine Finset.sum_le_sum fun g hg => ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (hκ g)
            refine le_trans ?_ ih
            have hg' := Finset.mem_Ico.mp hg
            rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
            calc ∑ i ∈ range (N + 1 - (g + 1)), gapConv κ q (g + 1 + i - g)
                = ∑ i ∈ range (N - g), gapConv κ q (1 + i) := by
                  rw [show N + 1 - (g + 1) = N - g by omega]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  congr 1; omega
              _ ≤ ∑ i ∈ range (N + 1 - 1), gapConv κ q (1 + i) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                    (fun i _ _ => gapConv_nonneg hκ q _)
                  intro i hi
                  rw [Finset.mem_range] at hi ⊢
                  omega
        _ = S ^ (q + 1 + 1) := by rw [← Finset.sum_mul, ← hS]; ring
    · intro n g
      simp only [Finset.mem_Ico]
      omega

/-- **Largest gap**: if `κ ≥ 0` is antitone on `[1, ∞)`, `p ≥ 1` and `(q+1)p ≤ n ≤ N`, then
`c_q(n) ≤ (q+1) κ_p S^q`. -/
lemma gapConv_le {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (hanti : ∀ a b, 1 ≤ a → a ≤ b → κ b ≤ κ a)
    (N : ℕ) : ∀ q n p, 1 ≤ p → (q + 1) * p ≤ n → n ≤ N →
      gapConv κ q n ≤ ((q : ℝ) + 1) * κ p * (∑ g ∈ Ico 1 (N + 1), κ g) ^ q
  | 0, n, p, hp, hpn, _ => by
    simp only [gapConv, Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one]
    exact hanti p n hp (by omega)
  | q + 1, n, p, hp, hpn, hnN => by
    set S := ∑ g ∈ Ico 1 (N + 1), κ g with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun g _ => hκ g
    have hκp : 0 ≤ κ p := hκ p
    obtain ⟨P, hP⟩ : ∃ P, P = (q + 1) * p := ⟨_, rfl⟩
    have hpn' : P + p ≤ n := by rw [hP]; nlinarith
    have hterm : ∀ g ∈ Ico 1 n, κ g * gapConv κ q (n - g) ≤
        κ p * gapConv κ q (n - g) + κ g * (((q : ℝ) + 1) * κ p * S ^ q) := by
      intro g hg
      have hg' := Finset.mem_Ico.mp hg
      have h0 := gapConv_nonneg hκ q (n - g)
      have h1 : 0 ≤ κ g * (((q : ℝ) + 1) * κ p * S ^ q) := by
        have := hκ g; positivity
      by_cases hgp : p ≤ g
      · have := mul_le_mul_of_nonneg_right (hanti p g hp hgp) h0
        linarith
      · push_neg at hgp
        have hih := gapConv_le hκ hanti N q (n - g) p hp (by rw [← hP]; omega) (by omega)
        have := mul_le_mul_of_nonneg_left hih (hκ g)
        linarith [mul_nonneg hκp h0]
    simp only [gapConv]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hrefl : ∑ g ∈ Ico 1 n, gapConv κ q (n - g) ≤ S ^ (q + 1) := by
      rw [Finset.sum_Ico_reflect _ 1 (show n ≤ n + 1 by omega),
        show n + 1 - n = 1 by omega, show n + 1 - 1 = n by omega]
      refine le_trans ?_ (sum_gapConv_le hκ N q)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => gapConv_nonneg hκ q _)
      exact Finset.Ico_subset_Ico le_rfl (by omega)
    have hκsum : ∑ g ∈ Ico 1 n, κ g ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
        (fun g _ _ => hκ g)
    have hq0 : (0 : ℝ) ≤ ((q : ℝ) + 1) * κ p * S ^ q := by positivity
    calc κ p * ∑ g ∈ Ico 1 n, gapConv κ q (n - g) +
          (∑ g ∈ Ico 1 n, κ g) * (((q : ℝ) + 1) * κ p * S ^ q)
        ≤ κ p * S ^ (q + 1) + S * (((q : ℝ) + 1) * κ p * S ^ q) := by
          gcongr
      _ = (((q + 1 : ℕ) : ℝ) + 1) * κ p * S ^ (q + 1) := by push_cast; ring

/-- Iterating the renewal inequality. -/
lemma renewal_le_gapConv {κ R : ℕ → ℝ} {ε : ℝ} (hκ : ∀ n, 0 ≤ κ n) (hε : 0 ≤ ε)
    (hR : ∀ n, 1 ≤ n → R n ≤ (1 + ε) * κ n + ε * ∑ g ∈ Ico 1 n, κ g * R (n - g)) :
    ∀ n, 1 ≤ n → ∀ Q, n ≤ Q → R n ≤ (1 + ε) * ∑ q ∈ range Q, ε ^ q * gapConv κ q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn Q hQ
    have hrec : ∀ g ∈ Ico 1 n, κ g * R (n - g) ≤
        κ g * ((1 + ε) * ∑ q ∈ range (Q - 1), ε ^ q * gapConv κ q (n - g)) := by
      intro g hg
      have hg' := Finset.mem_Ico.mp hg
      exact mul_le_mul_of_nonneg_left (ih (n - g) (by omega) (by omega) (Q - 1) (by omega)) (hκ g)
    have e : ∑ g ∈ Ico 1 n, κ g * ((1 + ε) * ∑ q ∈ range (Q - 1), ε ^ q * gapConv κ q (n - g)) =
        (1 + ε) * ∑ q ∈ range (Q - 1), ε ^ q * gapConv κ (q + 1) n := by
      simp only [gapConv]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g _ => by ring
    have e2 : ∑ q ∈ range Q, ε ^ q * gapConv κ q n =
        κ n + ε * ∑ q ∈ range (Q - 1), ε ^ q * gapConv κ (q + 1) n := by
      rw [show Q = (Q - 1) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum,
        show Q - 1 + 1 - 1 = Q - 1 by omega]
      simp only [pow_zero, one_mul, gapConv]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun q _ => by ring
    refine (hR n hn).trans ?_
    calc (1 + ε) * κ n + ε * ∑ g ∈ Ico 1 n, κ g * R (n - g)
        ≤ (1 + ε) * κ n + ε * ∑ g ∈ Ico 1 n,
            κ g * ((1 + ε) * ∑ q ∈ range (Q - 1), ε ^ q * gapConv κ q (n - g)) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrec) hε)
      _ = (1 + ε) * ∑ q ∈ range Q, ε ^ q * gapConv κ q n := by
          rw [e, e2]; ring

/-- **The renewal bound**: `R_n ≤ (1+ε) Σ_{q<n} (q+1) (εS)^q κ_{⌊n/(q+1)⌋}`,
`S = Σ_{1≤g≤n} κ_g`. -/
theorem renewal_le {κ R : ℕ → ℝ} {ε : ℝ} (hκ : ∀ n, 0 ≤ κ n)
    (hanti : ∀ a b, 1 ≤ a → a ≤ b → κ b ≤ κ a) (hε : 0 ≤ ε)
    (hR : ∀ n, 1 ≤ n → R n ≤ (1 + ε) * κ n + ε * ∑ g ∈ Ico 1 n, κ g * R (n - g))
    {n : ℕ} (hn : 1 ≤ n) :
    R n ≤ (1 + ε) * ∑ q ∈ range n,
      ((q : ℝ) + 1) * (ε * ∑ g ∈ Ico 1 (n + 1), κ g) ^ q * κ (n / (q + 1)) := by
  refine (renewal_le_gapConv hκ hε hR n hn n le_rfl).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) (by linarith)
  have hq' := Finset.mem_range.mp hq
  have h := gapConv_le hκ hanti n q n (n / (q + 1)) (Nat.div_pos (by omega) (by omega))
    (Nat.mul_div_le n (q + 1)) le_rfl
  calc ε ^ q * gapConv κ q n
      ≤ ε ^ q * (((q : ℝ) + 1) * κ (n / (q + 1)) * (∑ g ∈ Ico 1 (n + 1), κ g) ^ q) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hε q)
    _ = ((q : ℝ) + 1) * (ε * ∑ g ∈ Ico 1 (n + 1), κ g) ^ q * κ (n / (q + 1)) := by
        rw [mul_pow]; ring

/-! ### The matrix renewal identity -/

variable {N : ℕ}

lemma mul_single_mul_apply (A Y : Matrix (Fin N) (Fin N) ℝ) (x : Fin N) :
    (A * diagonal (Pi.single x (1 : ℝ)) * Y) x x = A x x * Y x x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.mul_diagonal]; simp
  · intro b _ hb
    rw [Matrix.mul_diagonal]; simp [hb]
  · simp

/-- The rank-one slice `K diag(1 + ε e_x)`. -/
def rkY (K : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) (x : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  K * diagonal (fun j => 1 + ε * (Pi.single x 1 : Fin N → ℝ) j)

/-- **Renewal identity**: `[Xⁿ]_{xx} = (1+ε)[Kⁿ]_{xx} + ε Σ_{1≤g<n} [K^g]_{xx} [X^{n-g}]_{xx}`. -/
theorem rankOne_renewal (K : Matrix (Fin N) (Fin N) ℝ) (x : Fin N) (ε : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    ((rkY K ε x) ^ n) x x =
      (1 + ε) * (K ^ n) x x + ε * ∑ g ∈ Ico 1 n, (K ^ g) x x * ((rkY K ε x) ^ (n - g)) x x := by
  set X := rkY K ε x with hX
  have hXK : K - X = (-ε) • (K * diagonal (Pi.single x (1 : ℝ))) := by
    ext a b
    simp only [hX, rkY, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    ring
  have hsum := pow_sub_pow_eq_sum K X n
  have hentry := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M x x) hsum
  simp only [Matrix.sub_apply, Matrix.sum_apply] at hentry
  have hterm : ∀ i ∈ range n, (K ^ i * (K - X) * X ^ (n - 1 - i)) x x =
      -ε * ((K ^ (i + 1)) x x * (X ^ (n - 1 - i)) x x) := by
    intro i _
    rw [hXK, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← Matrix.mul_assoc,
      ← pow_succ, mul_single_mul_apply]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hentry
  have hreidx : ∑ i ∈ range n, (K ^ (i + 1)) x x * (X ^ (n - 1 - i)) x x =
      ∑ g ∈ Ico 1 n, (K ^ g) x x * (X ^ (n - g)) x x + (K ^ n) x x := by
    have h1 : ∑ g ∈ Ico 1 (n + 1), (K ^ g) x x * (X ^ (n - g)) x x =
        ∑ i ∈ range n, (K ^ (i + 1)) x x * (X ^ (n - 1 - i)) x x := by
      rw [Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [show 1 + i = i + 1 by ring, show n - (i + 1) = n - 1 - i by omega]
    rw [← h1, Finset.sum_Ico_succ_top hn, Nat.sub_self, pow_zero, Matrix.one_apply_eq, mul_one]
  rw [hreidx] at hentry
  linarith

/-- `rkX` is a rank-one slice: `e^{-δH₀} diag(e^{δμ 1_x}) = rkY K (e^{δμ} - 1) x`. -/
lemma rkX_eq_rkY (H₀ : Matrix (Fin N) (Fin N) ℝ) (δ μ : ℝ) (x : Fin N) :
    rkX H₀ δ μ x = rkY (sliceK H₀ δ) (Real.exp (δ * μ) - 1) x := by
  unfold rkX rkY
  rw [sliceD_rank_eq]
  congr 2
  funext j
  by_cases hj : j = x
  · subst hj; simp
  · simp [hj]

/-- `[(e^{-δH})^g]_{xx} = [e^{-gδH}]_{xx}`. -/
lemma sliceK_pow (H₀ : Matrix (Fin N) (Fin N) ℝ) (δ : ℝ) (g : ℕ) :
    (sliceK H₀ δ) ^ g = exp ((-(g * δ)) • H₀) := by
  unfold sliceK
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 2
  ring

/-! ### Sums of `g^{-1/2}` -/

lemma sum_inv_sqrt_le (m : ℕ) : ∑ g ∈ Ico 1 (m + 1), 1 / √(g : ℝ) ≤ 2 * √(m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega), Nat.cast_add_one]
    set a := √(m : ℝ)
    set b := √((m : ℝ) + 1)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
    have hb2 : b ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have : 2 * a + 1 / b ≤ 2 * b := by
      have e : 2 * b - (2 * a + 1 / b) = (2 * b ^ 2 - 2 * a * b - 1) / b := by
        field_simp; ring
      have h1 : 2 * a * b + 1 ≤ 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have : 0 ≤ (2 * b ^ 2 - 2 * a * b - 1) / b := div_nonneg (by linarith) hb.le
      linarith
    linarith

/-! ### The rank-one bound for the free edge operator -/

/-- **Rank-one bound** for `H₀ = paperEdgeOp L`, at `m` slices of the temperature `t > 0`
(`δ = t/m`, `δμ ≤ 1/2`):
`[X^m]_{xx} ≤ 2 Σ_{q<m} (q+1) θ^q [e^{-(t/(2q+2))H₀}]_{xx}` for every `θ ≥ 4μ√t/√σ_L`. -/
theorem rkX_paperEdgeOp_apply_le {L : ℕ} (hL : 0 < L) (x : Fin L) {t μ θ : ℝ} (ht : 0 < t)
    (hμ : 0 ≤ μ) {m : ℕ} (hm : 1 ≤ m) (hδ : t / m * μ ≤ 1 / 2)
    (hθ : 4 * μ * √t / √(edgeScale L) ≤ θ) :
    ((rkX (paperEdgeOp L) (t / m) μ x) ^ m) x x ≤
      2 * ∑ q ∈ range m, ((q : ℝ) + 1) * θ ^ q *
        exp ((-(t / (2 * ((q : ℝ) + 1)))) • paperEdgeOp L) x x := by
  set δ := t / m with hδdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ0 : 0 < δ := div_pos ht hm0
  have hmδ : (m : ℝ) * δ = t := by rw [hδdef]; field_simp
  set ε := Real.exp (δ * μ) - 1 with hεdef
  have hδμ0 : 0 ≤ δ * μ := mul_nonneg hδ0.le hμ
  have hε0 : 0 ≤ ε := by rw [hεdef]; linarith [Real.add_one_le_exp (δ * μ)]
  have hexp2 : Real.exp (δ * μ) ≤ 2 := by
    have h1 : Real.exp (δ * μ) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hδ
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 := Real.exp_pos (1 / 2)
    nlinarith
  have hεle : ε ≤ 2 * (δ * μ) := by
    have h1 := Real.add_one_le_exp (-(δ * μ))
    have h2 : Real.exp (δ * μ) * Real.exp (-(δ * μ)) = 1 := by rw [← Real.exp_add]; simp
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (δ * μ)).le
    have h4 : Real.exp (δ * μ) - 1 ≤ δ * μ * Real.exp (δ * μ) := by nlinarith
    rw [hεdef]; nlinarith [mul_le_mul_of_nonneg_left hexp2 hδμ0]
  have hε1 : 1 + ε ≤ 2 := by linarith
  set κ : ℕ → ℝ := fun g => ((sliceK (paperEdgeOp L) δ) ^ g) x x with hκdef
  have hκ_eq : ∀ g : ℕ, κ g = exp ((-(g * δ)) • paperEdgeOp L) x x := fun g => by
    simp only [hκdef, sliceK_pow]
  have hκ0 : ∀ g, 0 ≤ κ g := fun g => by rw [hκ_eq]; exact exp_paperEdgeOp_apply_nonneg L x _
  have hanti : ∀ a b, 1 ≤ a → a ≤ b → κ b ≤ κ a := by
    intro a b _ hab
    rw [hκ_eq, hκ_eq]
    refine exp_paperEdgeOp_apply_anti L x (mul_le_mul_of_nonneg_right ?_ hδ0.le)
    exact_mod_cast hab
  have hσ := edgeScale_pos hL
  have hκle : ∀ g : ℕ, 1 ≤ g → κ g ≤ 1 / √(δ * edgeScale L) * (1 / √(g : ℝ)) := by
    intro g hg
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
    rw [hκ_eq]
    refine (exp_paperEdgeOp_apply_le hL x (mul_pos hg0 hδ0)).trans (le_of_eq ?_)
    rw [show (g : ℝ) * δ * edgeScale L = (g : ℝ) * (δ * edgeScale L) by ring,
      Real.sqrt_mul hg0.le]
    field_simp
  -- the renewal inequality
  have hR : ∀ n, 1 ≤ n → ((rkY (sliceK (paperEdgeOp L) δ) ε x) ^ n) x x ≤ (1 + ε) * κ n +
      ε * ∑ g ∈ Ico 1 n, κ g * ((rkY (sliceK (paperEdgeOp L) δ) ε x) ^ (n - g)) x x :=
    fun n hn => le_of_eq (rankOne_renewal _ x ε hn)
  have hmain := renewal_le hκ0 hanti hε0 hR hm
  rw [rkX_eq_rkY]
  refine hmain.trans ?_
  -- `εS ≤ θ`
  have hS : ε * ∑ g ∈ Ico 1 (m + 1), κ g ≤ θ := by
    have h1 : ∑ g ∈ Ico 1 (m + 1), κ g ≤ 1 / √(δ * edgeScale L) * (2 * √(m : ℝ)) := by
      calc ∑ g ∈ Ico 1 (m + 1), κ g
          ≤ ∑ g ∈ Ico 1 (m + 1), 1 / √(δ * edgeScale L) * (1 / √(g : ℝ)) :=
            Finset.sum_le_sum fun g hg => hκle g (Finset.mem_Ico.mp hg).1
        _ = 1 / √(δ * edgeScale L) * ∑ g ∈ Ico 1 (m + 1), 1 / √(g : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ 1 / √(δ * edgeScale L) * (2 * √(m : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_le m) (by positivity)
    have h2 : ε * (1 / √(δ * edgeScale L) * (2 * √(m : ℝ))) ≤ 4 * μ * √t / √(edgeScale L) := by
      have hsδ : 0 < √δ := Real.sqrt_pos.mpr hδ0
      have hsσ : 0 < √(edgeScale L) := Real.sqrt_pos.mpr hσ
      have ht' : √t = √(m : ℝ) * √δ := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg m), hmδ]
      have hδsq : √δ * √δ = δ := Real.mul_self_sqrt hδ0.le
      rw [Real.sqrt_mul hδ0.le, ht']
      calc ε * (1 / (√δ * √(edgeScale L)) * (2 * √(m : ℝ)))
          ≤ 2 * (δ * μ) * (1 / (√δ * √(edgeScale L)) * (2 * √(m : ℝ))) :=
            mul_le_mul_of_nonneg_right hεle (by positivity)
        _ = 4 * μ * √(m : ℝ) * (δ / (√δ * √(edgeScale L))) := by ring
        _ = 4 * μ * √(m : ℝ) * (√δ / √(edgeScale L)) := by
            congr 1
            calc δ / (√δ * √(edgeScale L)) = (√δ * √δ) / (√δ * √(edgeScale L)) := by rw [hδsq]
              _ = √δ / √(edgeScale L) := mul_div_mul_left _ _ hsδ.ne'
        _ = 4 * μ * (√(m : ℝ) * √δ) / √(edgeScale L) := by ring
    calc ε * ∑ g ∈ Ico 1 (m + 1), κ g ≤ ε * (1 / √(δ * edgeScale L) * (2 * √(m : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hε0
      _ ≤ 4 * μ * √t / √(edgeScale L) := h2
      _ ≤ θ := hθ
  have hS0 : 0 ≤ ε * ∑ g ∈ Ico 1 (m + 1), κ g :=
    mul_nonneg hε0 (Finset.sum_nonneg fun g _ => hκ0 g)
  calc (1 + ε) * ∑ q ∈ range m,
        ((q : ℝ) + 1) * (ε * ∑ g ∈ Ico 1 (m + 1), κ g) ^ q * κ (m / (q + 1))
      ≤ 2 * ∑ q ∈ range m, ((q : ℝ) + 1) * θ ^ q *
          exp ((-(t / (2 * ((q : ℝ) + 1)))) • paperEdgeOp L) x x := by
        refine mul_le_mul hε1 (Finset.sum_le_sum fun q hq => ?_)
          (Finset.sum_nonneg fun q _ => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hS0 q))
            (hκ0 _)) (by norm_num)
        have hq' := Finset.mem_range.mp hq
        have hpow : (ε * ∑ g ∈ Ico 1 (m + 1), κ g) ^ q ≤ θ ^ q := pow_le_pow_left₀ hS0 hS q
        have hκq : κ (m / (q + 1)) ≤ exp ((-(t / (2 * ((q : ℝ) + 1)))) • paperEdgeOp L) x x := by
          rw [hκ_eq]
          refine exp_paperEdgeOp_apply_anti L x ?_
          have hp1 : 1 ≤ m / (q + 1) := Nat.div_pos (by omega) (by omega)
          have hmod := Nat.div_add_mod m (q + 1)
          have hlt := Nat.mod_lt m (show q + 1 > 0 by omega)
          have hle : m ≤ 2 * (q + 1) * (m / (q + 1)) := by nlinarith
          have hle' : (m : ℝ) ≤ 2 * ((q : ℝ) + 1) * ((m / (q + 1) : ℕ) : ℝ) := by
            exact_mod_cast hle
          rw [div_le_iff₀ (by positivity), ← hmδ]
          nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hκq (hκ0 _)
          (mul_nonneg (by positivity) (pow_nonneg (hS0.trans hS) q))

end

end MellinAveraging.I4

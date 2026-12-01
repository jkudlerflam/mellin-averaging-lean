import Mathlib
import MellinAveraging.BandWhite.FreeKernelLoop

/-!
# Second moments of the free single-loop path measure (`notes/band_white/PROOF.md` §6.3)

For one loop of time `t ∈ (0, 1]` with `m ≥ L` Trotter slices (`τ = t/m`, `u = L^{1/3}`):

* **`loopG_le`**: `Σ_P w ℓ_i² ≤ C t L^{-2/3}`. Operator level: by the two-point formula
  `loopG = τ² Σ_{r,r'} e^{-dτH₀}(i,i) e^{-(m-d)τH₀}(i,i)` and `e^{-sH₀}(i,i) ≤ κ_s(0)`
  (`exp_paperEdgeOp_nonneg_le_cycKer`); one of the two times is `≥ t/2`, and the Riemann sum of
  `κ_s(0) ≤ 1/L + (sL^{2/3})^{-1/2}` is `≲ (t/L^{2/3})^{1/2}`, uniformly in `m`.
* **`loopD_le`**: `Σ_P w (ℓ_i - ℓ_j)² ≤ C t L^{-2/3} min(1, |i-j| L^{-1/3} t^{-1/2})`. For
  `|i - j| ≥ (tL^{2/3})^{1/2}` from `loopG_le`; otherwise path-level domination by the cycle
  (`w^{H₀}_p ≤ w^{Hom}_{ι p}`, extension to all cycle paths), the exact cycle formula
  `Σ_p w^{Hom}_p (ℓ_x - ℓ_y)² = 2τ² Σ_{r,r'} (κ_a(0)κ_b(0) - κ_a(n)κ_b(n))` (`a = dτ`,
  `b = t - a`), `cycKer_mul_sub_le` and the uniform Riemann bound `riemann_min_le`.

**Number of slices.** Both bounds are stated for `m ≥ L` (instead of `m ≥ 1`): for small `m`
they are false (`m = 1`: `loopG = t² e^{-tH₀}(i,i) ≍ t^{3/2} L^{-1/3}`), because the diagonal
slice term `τ t κ_t(0)` is only small once `τ = t/m ≲ (t/L^{2/3})^{1/2}` (`loopG`) resp.
`τ ≲ L^{-2/3}` (`loopD`). Uniformity in large `m` is what matters (`m → ∞`).
-/

open Finset Matrix NormedSpace Real
open MellinAveraging.WhiteNoiseLimit MellinAveraging.SAO

namespace MellinAveraging.BandWhite

noncomputable section

/-! ### Kernel bounds in the variable `u = L^{1/3}` -/

lemma sqrt_pi_div_le {u s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    √(π / (8 * s * u ^ 2)) ≤ 1 / u / √s := by
  have hy : 0 ≤ 1 / u / √s := by positivity
  have hsq : (1 / u / √s) ^ 2 = 1 / (u ^ 2 * s) := by
    rw [div_pow, div_pow, Real.sq_sqrt hs.le, one_pow, div_div]
  calc √(π / (8 * s * u ^ 2)) ≤ √((1 / u / √s) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [hsq, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_lt_d2, mul_pos (pow_pos hu 2) hs]
    _ = 1 / u / √s := Real.sqrt_sq hy

lemma kerU {L : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu1 : 1 ≤ u) (hua : (L : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2)
    (huL : (L : ℝ) = u ^ 3) {s : ℝ} (hs : 0 < s) : cycKer L s 0 ≤ 1 / u ^ 3 + 1 / u / √s := by
  have hu0 : 0 < u := by linarith
  have h := cycKer_zero_le hL hs
  rw [hua] at h
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h1 : 1 / ((L : ℝ) + 1) ≤ 1 / u ^ 3 := by
    rw [← huL]; exact one_div_le_one_div_of_le hL0 (by linarith)
  linarith [sqrt_pi_div_le hu0 hs]

lemma rhoU {L : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu1 : 1 ≤ u) (hua : (L : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2)
    {s : ℝ} (hs : 0 < s) : cycRho L s ≤ 2 / u ^ 3 / (s * √s) := by
  have hu0 : 0 < u := by linarith
  have h := cycRho_le hL hs
  rw [hua] at h
  have h2 := sqrt_pi_div_le hu0 hs
  have hss := Real.sqrt_pos.mpr hs
  refine h.trans ?_
  calc 2 / (s * u ^ 2) * √(π / (8 * s * u ^ 2)) ≤ 2 / (s * u ^ 2) * (1 / u / √s) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 / u ^ 3 / (s * √s) := by field_simp

lemma riemann_ker_le {L : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu1 : 1 ≤ u)
    (hua : (L : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2) (huL : (L : ℝ) = u ^ 3) {τ : ℝ} (hτ : 0 < τ)
    (m : ℕ) :
    τ * ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0 ≤ m * τ / u ^ 3 + 2 * √(m * τ) / u := by
  have hu0 : 0 < u := by linarith
  have hb : ∀ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0 ≤ 1 / u ^ 3 + 1 / u * (1 / √(g * τ)) := by
    intro g hg
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (Finset.mem_Icc.mp hg).1
    have := kerU hL hu1 hua huL (show 0 < (g : ℝ) * τ by positivity)
    calc cycKer L (g * τ) 0 ≤ 1 / u ^ 3 + 1 / u / √(g * τ) := this
      _ = 1 / u ^ 3 + 1 / u * (1 / √(g * τ)) := by ring
  have hr := riemann_inv_sqrt_le hτ m
  calc τ * ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0
      ≤ τ * ∑ g ∈ Finset.Icc 1 m, (1 / u ^ 3 + 1 / u * (1 / √(g * τ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) hτ.le
    _ = m * τ / u ^ 3 + 1 / u * (τ * ∑ g ∈ Finset.Icc 1 m, 1 / √(g * τ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ m * τ / u ^ 3 + 1 / u * (2 * √(m * τ)) := by gcongr
    _ = m * τ / u ^ 3 + 2 * √(m * τ) / u := by ring

lemma kstar_le {L : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu1 : 1 ≤ u)
    (hua : (L : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2) (huL : (L : ℝ) = u ^ 3) {t v : ℝ} (ht0 : 0 < t)
    (hv : v = √t) (hv1 : v ≤ 1) : cycKer L (t / 2) 0 ≤ 3 / (u * v) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by rw [hv]; exact Real.sqrt_pos.mpr ht0
  have h := kerU hL hu1 hua huL (show 0 < t / 2 by positivity)
  have hs2 : v / 2 ≤ √(t / 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow, hv, Real.sq_sqrt ht0.le]
    linarith
  have hs2' := Real.sqrt_pos.mpr (show 0 < t / 2 by positivity)
  have h1 : 1 / u / √(t / 2) ≤ 2 / (u * v) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs2 hu0.le]
  have h2 : 1 / u ^ 3 ≤ 1 / (u * v) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hv1 hu0.le, mul_le_mul_of_nonneg_left hu1 hu0.le]
  have h3 : 2 / (u * v) + 1 / (u * v) = 3 / (u * v) := by ring
  linarith

lemma rstar_le {L : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu1 : 1 ≤ u)
    (hua : (L : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2) {t v : ℝ} (ht0 : 0 < t) (hv : v = √t) :
    cycRho L (t / 2) ≤ 8 / (u ^ 3 * v ^ 3) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by rw [hv]; exact Real.sqrt_pos.mpr ht0
  have htv : t = v ^ 2 := by rw [hv, Real.sq_sqrt ht0.le]
  have h := rhoU hL hu1 hua (show 0 < t / 2 by positivity)
  have hs2 : v / 2 ≤ √(t / 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow, hv, Real.sq_sqrt ht0.le]
    linarith
  have hden : v ^ 3 / 4 ≤ t / 2 * √(t / 2) := by
    have := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ t / 2 by positivity)
    rw [htv] at this ⊢
    nlinarith
  refine h.trans ?_
  calc 2 / u ^ 3 / (t / 2 * √(t / 2)) ≤ 2 / u ^ 3 / (v ^ 3 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 8 / (u ^ 3 * v ^ 3) := by field_simp; ring

/-! ### `loopG` -/

lemma loopG_arith {u v : ℝ} (hu : 1 ≤ u) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    2 * v ^ 2 * (3 / (u * v)) * (3 * v ^ 2 / u ^ 3 + 4 * v / u) ≤ 42 * v ^ 2 * (1 / u ^ 2) := by
  have hu0 : 0 < u := by linarith
  have e : 2 * v ^ 2 * (3 / (u * v)) * (3 * v ^ 2 / u ^ 3 + 4 * v / u) =
      18 * (v ^ 3 / u ^ 4) + 24 * (v ^ 2 / u ^ 2) := by
    field_simp; ring
  have h1 : v ^ 3 / u ^ 4 ≤ v ^ 2 / u ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hv3 : v ^ 3 ≤ v ^ 2 := by nlinarith [pow_pos hv0 2]
    have hu2 : 1 ≤ u ^ 2 := by nlinarith
    have hu4 : u ^ 2 ≤ u ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hu2 (sq_nonneg u)]
    nlinarith [mul_le_mul_of_nonneg_right hv3 (sq_nonneg u),
      mul_le_mul_of_nonneg_left hu4 (sq_nonneg v)]
  rw [e]
  have : 42 * v ^ 2 * (1 / u ^ 2) = 42 * (v ^ 2 / u ^ 2) := by ring
  linarith

/-- **`loopG` with explicit constant**: for `m ≥ L`, `Σ_P w ℓ_i² ≤ 42 t L^{-2/3}`. -/
theorem loopG_le_explicit {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {m : ℕ}
    (hm : L ≤ m) (i : Fin L) : loopG L t m i ≤ 42 * t * (L : ℝ) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨u, hu1, hua, huL⟩ : ∃ u : ℝ, 1 ≤ u ∧ (L : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2 ∧
      (L : ℝ) = u ^ 3 :=
    ⟨_, one_le_rpow_one_third hL, rpow_two_thirds_eq_sq L, natCast_eq_cube L⟩
  have hu0 : 0 < u := by linarith
  have hLm : (L : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / u ^ 2 := by
    rw [Real.rpow_neg (Nat.cast_nonneg L), show (2 / 3 : ℝ) = (2 : ℝ) / 3 by norm_num, hua]
    ring
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = √t := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; exact Real.sqrt_pos.mpr ht0
  have hv1 : v ≤ 1 := by rw [hv, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
  have htv : t = v ^ 2 := by rw [hv, Real.sq_sqrt ht0.le]
  have hm1 : 1 ≤ m := le_trans hL hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set τ := t / m with hτ
  have hτ0 : 0 < τ := div_pos ht0 hm0
  have hmτ : (m : ℝ) * τ = t := by rw [hτ]; field_simp
  have hτle : τ ≤ t / u ^ 3 := by
    rw [hτ, ← huL]
    exact div_le_div_of_nonneg_left ht0.le hL0 (by exact_mod_cast hm)
  -- the kernel `k(s) = κ_s(0)`
  set Ks := cycKer L (t / 2) 0 with hKs
  have hKs0 : 0 ≤ Ks := cycKer_nonneg L (by positivity) 0
  have hKs3 : Ks ≤ 3 / (u * v) := kstar_le hL hu1 hua huL ht0 hv hv1
  set f : ℕ → ℝ := fun g => cycKer L (g * τ) 0 * cycKer L (((m - g : ℕ) : ℝ) * τ) 0 with hf
  have hf0 : ∀ g, 0 ≤ f g := fun g =>
    mul_nonneg (cycKer_nonneg L (by positivity) 0) (cycKer_nonneg L (by positivity) 0)
  -- step 1: the two-point formula and `e^{-sH₀}(i,i) ≤ κ_s(0)`
  have step1 : loopG L t m i ≤ τ ^ 2 * (2 * m * ∑ g ∈ Finset.range m, f g) := by
    rw [loopG_eq_kernel]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg τ)
    refine le_trans (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => ?_)
      (sum_sum_dist_le f hf0)
    exact mul_le_mul (exp_paperEdgeOp_diag_le (by positivity) i)
      (exp_paperEdgeOp_diag_le (by positivity) i) (exp_paperEdgeOp_nonneg (by positivity) i i)
      (cycKer_nonneg L (by positivity) 0)
  -- step 2: one of the two times is `≥ t/2`
  have step2 : ∀ g ∈ Finset.range m, f g ≤ Ks * (cycKer L (g * τ) 0 +
      cycKer L (((m - g : ℕ) : ℝ) * τ) 0) := by
    intro g hg
    have hgm := Finset.mem_range.mp hg
    have hcast : ((m - g : ℕ) : ℝ) * τ = t - g * τ := by
      rw [Nat.cast_sub hgm.le, sub_mul, hmτ]
    have ha0 := cycKer_nonneg L (show 0 ≤ (g : ℝ) * τ by positivity) 0
    have hb0 := cycKer_nonneg L (show 0 ≤ ((m - g : ℕ) : ℝ) * τ by positivity) 0
    simp only [hf]
    rcases le_total (t / 2) (g * τ) with h | h
    · have hk := cycKer_zero_anti L (show 0 ≤ t / 2 by positivity) h
      nlinarith
    · have hk := cycKer_zero_anti L (show 0 ≤ t / 2 by positivity)
        (show t / 2 ≤ ((m - g : ℕ) : ℝ) * τ by rw [hcast]; linarith)
      nlinarith
  -- step 3: the sums
  have hsa : ∑ g ∈ Finset.range m, cycKer L (g * τ) 0 ≤
      1 + ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0 := by
    have := sum_range_le_zero_add_Icc (fun g => cycKer L (g * τ) 0)
      (fun g => cycKer_nonneg L (by positivity) 0) m
    have h0 : cycKer L ((0 : ℕ) * τ) 0 ≤ 1 := cycKer_zero_le_one L (by simp)
    linarith
  have hsb : ∑ g ∈ Finset.range m, cycKer L (((m - g : ℕ) : ℝ) * τ) 0 =
      ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0 :=
    sum_range_reflect_Icc (fun g => cycKer L (g * τ) 0) m
  have hri := riemann_ker_le hL hu1 hua huL hτ0 m
  rw [hmτ, ← hv] at hri
  have hS0 : 0 ≤ ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0 :=
    Finset.sum_nonneg fun g _ => cycKer_nonneg L (by positivity) 0
  have step3 : ∑ g ∈ Finset.range m, f g ≤
      Ks * (1 + 2 * ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0) := by
    refine (Finset.sum_le_sum step2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsb]
    exact mul_le_mul_of_nonneg_left (by linarith) hKs0
  -- assemble
  have hY : τ * (1 + 2 * ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0) ≤
      3 * v ^ 2 / u ^ 3 + 4 * v / u := by
    have : τ * (1 + 2 * ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0) =
        τ + 2 * (τ * ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0) := by ring
    rw [this]
    rw [htv] at hτle hri
    have e : 3 * v ^ 2 / u ^ 3 + 4 * v / u = v ^ 2 / u ^ 3 + 2 * (v ^ 2 / u ^ 3 + 2 * v / u) := by
      ring
    rw [e]
    linarith
  have hY0 : 0 ≤ τ * (1 + 2 * ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0) := by positivity
  calc loopG L t m i ≤ τ ^ 2 * (2 * m * ∑ g ∈ Finset.range m, f g) := step1
    _ ≤ τ ^ 2 * (2 * m * (Ks * (1 + 2 * ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0))) := by
        gcongr
    _ = 2 * (m * τ) * Ks * (τ * (1 + 2 * ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0)) := by ring
    _ ≤ 2 * v ^ 2 * (3 / (u * v)) * (3 * v ^ 2 / u ^ 3 + 4 * v / u) := by
        rw [hmτ, htv]
        gcongr
    _ ≤ 42 * v ^ 2 * (1 / u ^ 2) := loopG_arith hu1 hv0 hv1
    _ = 42 * t * (L : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [hLm, htv]

/-- **Second occupation moment of the free loop** (`PROOF.md` §6.3): `Σ_P w ℓ_i² ≤ C t L^{-2/3}`,
uniformly in the number of slices `m ≥ L`. -/
theorem loopG_le : ∃ (C : ℝ) (L₀ : ℕ), ∀ L ≥ L₀, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ m : ℕ, L ≤ m →
    ∀ i : Fin L, loopG L t m i ≤ C * t * (L : ℝ) ^ (-(2 / 3 : ℝ)) :=
  ⟨42, 1, fun _ hL _ ht0 ht1 _ hm i => loopG_le_explicit hL ht0 ht1 hm i⟩


/-! ### `loopD`: path-level domination by the cycle and the exact cycle formula -/

/-- The two-time kernel difference `κ_a(0)κ_b(0) - κ_a(n)κ_b(n)`, `a = gτ`, `b = (m - g)τ`. -/
def phiD (L : ℕ) (τ : ℝ) (m : ℕ) (n : ℤ) (g : ℕ) : ℝ :=
  cycKer L (g * τ) 0 * cycKer L (((m - g : ℕ) : ℝ) * τ) 0 -
    cycKer L (g * τ) n * cycKer L (((m - g : ℕ) : ℝ) * τ) n

lemma phiD_nonneg (L : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (n : ℤ) (g : ℕ) : 0 ≤ phiD L τ m n g :=
  cycKer_mul_sub_nonneg L (by positivity) (by positivity) n

lemma cycHom_pow_apply (L : ℕ) (τ : ℝ) (g : ℕ) (a b : ZMod (L + 1)) (z : ℤ)
    (hz : (z : ZMod (L + 1)) = b - a) :
    (exp ((-τ) • cycHom L) ^ g) a b = cycKer L (g * τ) z := by
  rw [exp_smul_pow, exp_cycHom_apply L _ a b z hz]

/-- **Path-level domination and the cycle formula**:
`loopD ≤ τ² Σ_{r,r'} 2(κ_a(0)κ_b(0) - κ_a(n)κ_b(n)) ≤ τ² · 2m Σ_{g<m} 2 φ(g)`. -/
theorem loopD_le_cycle {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (i j : Fin L) :
    loopD L t m i j ≤ (t / m) ^ 2 *
      (2 * m * ∑ g ∈ Finset.range m, 2 * phiD L (t / m) m ((i : ℤ) - j) g) := by
  rw [loopD_eq]
  set τ := t / m with hτ
  have hτ0 : 0 ≤ τ := by positivity
  set K := I4.sliceK (paperEdgeOp L) τ with hK
  set Kc := exp ((-τ) • cycHom L) with hKc
  have hK0 : ∀ a b, 0 ≤ K a b := fun a b => exp_paperEdgeOp_nonneg hτ0 a b
  have hKK : ∀ a b, K a b ≤ Kc (cycEmb L a) (cycEmb L b) := fun a b =>
    exp_paperEdgeOp_le_cycHom L hτ0 a b
  have hKc0 : ∀ a b, 0 ≤ Kc a b := by
    intro a b
    rw [hKc, exp_cycHom_eq, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.exp_pos _).le
      (exp_smul_apply_nonneg (cycAdj_nonneg (L + 1)) (by positivity) a b)
  have hcw : ∀ p : Fin (m + 1) → Fin L, cw K p ≤ cw Kc (cycEmb L ∘ p) := by
    intro p
    unfold cw
    simp only [Function.comp_apply, (cycEmb_injective L).eq_iff]
    split_ifs
    · unfold pathProd
      exact Finset.prod_le_prod₀ (fun r _ => hK0 _ _) (fun r _ => hKK _ _)
    · exact le_rfl
  have hpocc : ∀ (p : Fin (m + 1) → Fin L) (a : Fin L),
      pocc (cycEmb L ∘ p) (cycEmb L a) = pocc p a := by
    intro p a
    unfold pocc
    simp only [Function.comp_apply, (cycEmb_injective L).eq_iff]
  obtain ⟨x, hx⟩ : ∃ x, x = cycEmb L i := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = cycEmb L j := ⟨_, rfl⟩
  have hF0 : ∀ q : Fin (m + 1) → ZMod (L + 1), 0 ≤ cw Kc q * (pocc q x - pocc q y) ^ 2 :=
    fun q => mul_nonneg (cw_nonneg hKc0 q) (sq_nonneg _)
  have step1 : ∑ p : Fin (m + 1) → Fin L, cw K p * (pocc p i - pocc p j) ^ 2 ≤
      ∑ p : Fin (m + 1) → Fin L, (fun q : Fin (m + 1) → ZMod (L + 1) =>
        cw Kc q * (pocc q x - pocc q y) ^ 2) (cycEmb L ∘ p) := by
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [hx, hy, hpocc]
    exact mul_le_mul_of_nonneg_right (hcw p) (sq_nonneg _)
  have step2 := sum_comp_le_of_injective (cycEmb_injective L)
    (fun q : Fin (m + 1) → ZMod (L + 1) => cw Kc q * (pocc q x - pocc q y) ^ 2) hF0
  -- the cycle second moments
  have hS : ∀ (a b : ZMod (L + 1)) (z : ℤ), (z : ZMod (L + 1)) = b - a →
      ∑ q : Fin (m + 1) → ZMod (L + 1), cw Kc q * (pocc q a * pocc q b) =
        ∑ r : Fin m, ∑ r' : Fin m, cycKer L (tdist r r' * τ) z *
          cycKer L (((m - tdist r r' : ℕ) : ℝ) * τ) z := by
    intro a b z hz
    have hz' : ((-z : ℤ) : ZMod (L + 1)) = a - b := by push_cast; rw [hz]; ring
    rw [sum_cw_pocc_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    unfold tdist
    split_ifs
    · rw [cycHom_pow_apply L τ _ a b z hz, cycHom_pow_apply L τ _ b a (-z) hz', cycKer_neg]
    · rw [cycHom_pow_apply L τ _ b a (-z) hz', cycHom_pow_apply L τ _ a b z hz, cycKer_neg]
  have hxx : ((0 : ℤ) : ZMod (L + 1)) = x - x := by simp
  have hyy : ((0 : ℤ) : ZMod (L + 1)) = y - y := by simp
  have hxy : ((-((i : ℤ) - j) : ℤ) : ZMod (L + 1)) = y - x := by
    rw [hx, hy]; unfold cycEmb; push_cast; ring
  have hyx : (((i : ℤ) - j : ℤ) : ZMod (L + 1)) = x - y := by
    rw [hx, hy]; unfold cycEmb; push_cast; ring
  have hexp : ∑ q : Fin (m + 1) → ZMod (L + 1), cw Kc q * (pocc q x - pocc q y) ^ 2 =
      ∑ q : Fin (m + 1) → ZMod (L + 1), cw Kc q * (pocc q x * pocc q x) +
        ∑ q : Fin (m + 1) → ZMod (L + 1), cw Kc q * (pocc q y * pocc q y) -
        ∑ q : Fin (m + 1) → ZMod (L + 1), cw Kc q * (pocc q x * pocc q y) -
        ∑ q : Fin (m + 1) → ZMod (L + 1), cw Kc q * (pocc q y * pocc q x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hS x x 0 hxx, hS y y 0 hyy, hS x y _ hxy, hS y x _ hyx] at hexp
  simp only [cycKer_neg] at hexp
  have hcomb : ∑ q : Fin (m + 1) → ZMod (L + 1), cw Kc q * (pocc q x - pocc q y) ^ 2 =
      ∑ r : Fin m, ∑ r' : Fin m, 2 * phiD L τ m ((i : ℤ) - j) (tdist r r') := by
    rw [hexp]
    have e : ∀ r r' : Fin m, 2 * phiD L τ m ((i : ℤ) - j) (tdist r r') =
        cycKer L (tdist r r' * τ) 0 * cycKer L (((m - tdist r r' : ℕ) : ℝ) * τ) 0 +
        cycKer L (tdist r r' * τ) 0 * cycKer L (((m - tdist r r' : ℕ) : ℝ) * τ) 0 -
        cycKer L (tdist r r' * τ) ((i : ℤ) - j) *
          cycKer L (((m - tdist r r' : ℕ) : ℝ) * τ) ((i : ℤ) - j) -
        cycKer L (tdist r r' * τ) ((i : ℤ) - j) *
          cycKer L (((m - tdist r r' : ℕ) : ℝ) * τ) ((i : ℤ) - j) := by
      intro r r'; unfold phiD; ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum := sum_sum_dist_le (m := m) (fun g => 2 * phiD L τ m ((i : ℤ) - j) g)
    (fun g => mul_nonneg two_pos.le (phiD_nonneg L hτ0 m _ g))
  have hmain := (step1.trans step2).trans_eq hcomb
  calc τ ^ 2 * ∑ p : Fin (m + 1) → Fin L, cw K p * (pocc p i - pocc p j) ^ 2
      ≤ τ ^ 2 * ∑ r : Fin m, ∑ r' : Fin m, 2 * phiD L τ m ((i : ℤ) - j) (tdist r r') :=
        mul_le_mul_of_nonneg_left hmain (sq_nonneg τ)
    _ ≤ τ ^ 2 * (2 * m * ∑ g ∈ Finset.range m, 2 * phiD L τ m ((i : ℤ) - j) g) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg τ)

/-! ### `loopD`: the analytic bound -/

lemma phi_le_of {ka kb kna knb ra rb Ks Rs N : ℝ} (hka : 0 ≤ ka) (hknn : 0 ≤ kna * knb)
    (hra : 0 ≤ ra) (hN : 0 ≤ N) (hRs : 0 ≤ Rs) (hkbK : kb ≤ Ks) (hrbR : rb ≤ Rs)
    (h1 : ka * kb - kna * knb ≤ N / 2 * (ra * kb + ka * rb)) :
    ka * kb - kna * knb ≤ Ks * min ka (N * ra / 2) + N / 2 * ka * Rs := by
  have hR : 0 ≤ N / 2 * ka * Rs := by positivity
  have f1 := mul_le_mul_of_nonneg_left hkbK hka
  have f2 := mul_le_mul_of_nonneg_left hkbK hra
  have f3 := mul_le_mul_of_nonneg_left hrbR hka
  have hN2 : 0 ≤ N / 2 := by positivity
  rcases le_total ka (N * ra / 2) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    have e0 : ra * kb + ka * rb ≤ ra * Ks + ka * Rs := by linarith
    have e3 := mul_le_mul_of_nonneg_left e0 hN2
    linarith

lemma min_le_add_min {k r A X Y : ℝ} (hk : k ≤ A + X) (hr : r ≤ Y) (hA : 0 ≤ A) :
    min k r ≤ A + min X Y := by
  rcases le_total X Y with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans hk
  · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)

lemma loopD_arith {Ks Rs τ Smin Sk n u v : ℝ} (hu1 : 1 ≤ u) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hn1 : 1 ≤ n) (hnuv : n ≤ u * v) (hKs0 : 0 ≤ Ks) (hKs : Ks ≤ 3 / (u * v)) (hRs0 : 0 ≤ Rs)
    (hRs : Rs ≤ 8 / (u ^ 3 * v ^ 3)) (_hτ0 : 0 ≤ τ) (hτ : τ ≤ v ^ 2 / u ^ 3) (hSmin0 : 0 ≤ Smin)
    (hSmin : Smin ≤ v ^ 2 / u ^ 3 + 5 * n / u ^ 2) (hSk0 : 0 ≤ Sk)
    (hSk : Sk ≤ v ^ 2 / u ^ 3 + 2 * v / u) :
    4 * v ^ 2 * (τ * (Ks + n ^ 2 / 2 * Rs) + 2 * (Ks * Smin + n ^ 2 / 2 * Rs * Sk)) ≤
      300 * v ^ 2 * (1 / u ^ 2) * (n * (1 / u) / v) := by
  have hu0 : 0 < u := by linarith
  have hn0 : 0 < n := by linarith
  have hT1 : τ * (Ks + n ^ 2 / 2 * Rs) ≤
      v ^ 2 / u ^ 3 * (3 / (u * v) + n ^ 2 / 2 * (8 / (u ^ 3 * v ^ 3))) := by
    have : Ks + n ^ 2 / 2 * Rs ≤ 3 / (u * v) + n ^ 2 / 2 * (8 / (u ^ 3 * v ^ 3)) := by
      have := mul_le_mul_of_nonneg_left hRs (show 0 ≤ n ^ 2 / 2 by positivity)
      linarith
    exact mul_le_mul hτ this (by positivity) (by positivity)
  have hT2 : Ks * Smin ≤ 3 / (u * v) * (v ^ 2 / u ^ 3 + 5 * n / u ^ 2) :=
    mul_le_mul hKs hSmin hSmin0 (by positivity)
  have hT3 : n ^ 2 / 2 * Rs * Sk ≤ n ^ 2 / 2 * (8 / (u ^ 3 * v ^ 3)) * (v ^ 2 / u ^ 3 + 2 * v / u) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hRs (by positivity)) hSk hSk0 (by positivity)
  have hE : 4 * v ^ 2 * (v ^ 2 / u ^ 3 * (3 / (u * v) + n ^ 2 / 2 * (8 / (u ^ 3 * v ^ 3))) +
      2 * (3 / (u * v) * (v ^ 2 / u ^ 3 + 5 * n / u ^ 2) +
        n ^ 2 / 2 * (8 / (u ^ 3 * v ^ 3)) * (v ^ 2 / u ^ 3 + 2 * v / u))) =
      (36 * v ^ 3 * u ^ 2 + 48 * n ^ 2 * v + 120 * n * v * u ^ 3 + 64 * n ^ 2 * u ^ 2) / u ^ 6 := by
    field_simp
    ring
  have hR : 300 * v ^ 2 * (1 / u ^ 2) * (n * (1 / u) / v) = 300 * n * v * u ^ 3 / u ^ 6 := by
    field_simp
  have hpoly : 36 * v ^ 3 * u ^ 2 + 48 * n ^ 2 * v + 120 * n * v * u ^ 3 + 64 * n ^ 2 * u ^ 2 ≤
      300 * n * v * u ^ 3 := by
    have hu23 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu1 (by norm_num)
    have huv : u * v ≤ u ^ 3 := by
      calc u * v ≤ u * 1 := mul_le_mul_of_nonneg_left hv1 hu0.le
        _ = u := mul_one u
        _ ≤ u ^ 3 := le_self_pow₀ hu1 (by norm_num)
    have hnn : n ^ 2 ≤ n * (u * v) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hnuv hn0.le
    have hnv : 0 ≤ n * v := by positivity
    have a1 := mul_le_mul_of_nonneg_right hnn hv0.le
    have a2 := mul_le_mul_of_nonneg_left huv hnv
    have b1 := mul_le_mul_of_nonneg_right hnn (sq_nonneg u)
    have c1 : v ^ 3 ≤ n * v := by
      have : v ^ 2 ≤ 1 := pow_le_one₀ hv0.le hv1
      have : v ^ 3 = v ^ 2 * v := by ring
      nlinarith
    have c2 := mul_le_mul c1 hu23 (sq_nonneg u) hnv
    nlinarith
  calc 4 * v ^ 2 * (τ * (Ks + n ^ 2 / 2 * Rs) + 2 * (Ks * Smin + n ^ 2 / 2 * Rs * Sk))
      ≤ 4 * v ^ 2 * (v ^ 2 / u ^ 3 * (3 / (u * v) + n ^ 2 / 2 * (8 / (u ^ 3 * v ^ 3))) +
        2 * (3 / (u * v) * (v ^ 2 / u ^ 3 + 5 * n / u ^ 2) +
          n ^ 2 / 2 * (8 / (u ^ 3 * v ^ 3)) * (v ^ 2 / u ^ 3 + 2 * v / u))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (36 * v ^ 3 * u ^ 2 + 48 * n ^ 2 * v + 120 * n * v * u ^ 3 + 64 * n ^ 2 * u ^ 2) /
          u ^ 6 := hE
    _ ≤ 300 * n * v * u ^ 3 / u ^ 6 := div_le_div_of_nonneg_right hpoly (by positivity)
    _ = 300 * v ^ 2 * (1 / u ^ 2) * (n * (1 / u) / v) := hR.symm

/-- **`loopD` with explicit constant**: for `m ≥ L`,
`Σ_P w (ℓ_i - ℓ_j)² ≤ 300 t L^{-2/3} min(1, |i - j| L^{-1/3}/√t)`. -/
theorem loopD_le_explicit {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {m : ℕ}
    (hm : L ≤ m) (i j : Fin L) :
    loopD L t m i j ≤ 300 * t * (L : ℝ) ^ (-(2 / 3 : ℝ)) *
      min 1 (|(i : ℝ) - j| * (L : ℝ) ^ (-(1 / 3 : ℝ)) / Real.sqrt t) := by
  obtain ⟨u, hu13, hu1⟩ : ∃ u : ℝ, (L : ℝ) ^ ((1 : ℝ) / 3) = u ∧ 1 ≤ u :=
    ⟨_, rfl, one_le_rpow_one_third hL⟩
  have hua : (L : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2 := by rw [rpow_two_thirds_eq_sq, hu13]
  have huL : (L : ℝ) = u ^ 3 := by rw [← hu13]; exact natCast_eq_cube L
  have hu0 : 0 < u := by linarith
  have hLm : (L : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / u ^ 2 := by rw [rpow_neg_two_thirds_eq, hu13]
  have hL13 : (L : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / u := by rw [rpow_neg_one_third_eq, hu13]
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = √t := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; exact Real.sqrt_pos.mpr ht0
  have hv1 : v ≤ 1 := by rw [hv, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
  have htv : t = v ^ 2 := by rw [hv, Real.sq_sqrt ht0.le]
  have hG : ∀ k : Fin L, loopG L t m k ≤ 42 * t * (1 / u ^ 2) := fun k => by
    have := loopG_le_explicit hL ht0 ht1 hm k
    rwa [hLm] at this
  rw [hLm, hL13, ← hv]
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = |(i : ℝ) - j| := ⟨_, rfl⟩
  rw [← hn]
  have hn0 : 0 ≤ n := by rw [hn]; exact abs_nonneg _
  have htu : 0 ≤ t * (1 / u ^ 2) := by positivity
  by_cases hA : u * v ≤ n
  · have hmin : min 1 (n * (1 / u) / v) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ hv0, one_mul, mul_one_div, le_div_iff₀ hu0]
      linarith
    rw [hmin]
    have h0 := loopD_le_loopG L ht0.le m i j
    have h1 := hG i
    have h2 := hG j
    linarith
  · push Not at hA
    have hmin : min 1 (n * (1 / u) / v) = n * (1 / u) / v := by
      apply min_eq_right
      rw [div_le_one hv0, mul_one_div, div_le_iff₀ hu0]
      linarith
    rw [hmin]
    by_cases hij : i = j
    · subst hij
      have : loopD L t m i i = 0 := by unfold loopD; simp
      rw [this]
      positivity
    have hn1 : 1 ≤ n := by
      have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      rw [hn]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        exact le_abs.mpr (Or.inr (by linarith))
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        exact le_abs.mpr (Or.inl (by linarith))
    have hm1 : 1 ≤ m := le_trans hL hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    have hcyc := loopD_le_cycle hL ht0.le m i j
    set τ := t / m with hτ
    have hτ0 : 0 < τ := div_pos ht0 hm0
    have hmτ : (m : ℝ) * τ = t := by rw [hτ]; field_simp
    have hτle : τ ≤ v ^ 2 / u ^ 3 := by
      rw [hτ, ← huL, ← htv]
      exact div_le_div_of_nonneg_left ht0.le hL0 (by exact_mod_cast hm)
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℤ, n₀ = (i : ℤ) - j := ⟨_, rfl⟩
    rw [← hn₀] at hcyc
    have hN : ((n₀ : ℤ) : ℝ) ^ 2 = n ^ 2 := by
      rw [hn, sq_abs, hn₀]; push_cast; ring
    obtain ⟨Ks, hKsd⟩ : ∃ K : ℝ, K = cycKer L (t / 2) 0 := ⟨_, rfl⟩
    obtain ⟨Rs, hRsd⟩ : ∃ R : ℝ, R = cycRho L (t / 2) := ⟨_, rfl⟩
    have hKs0 : 0 ≤ Ks := by rw [hKsd]; exact cycKer_nonneg L (by positivity) 0
    have hRs0 : 0 ≤ Rs := by rw [hRsd]; exact cycRho_nonneg L _
    have hKs3 : Ks ≤ 3 / (u * v) := by rw [hKsd]; exact kstar_le hL hu1 hua huL ht0 hv hv1
    have hRs8 : Rs ≤ 8 / (u ^ 3 * v ^ 3) := by rw [hRsd]; exact rstar_le hL hu1 hua ht0 hv
    obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, ∀ s, h s = Ks * min (cycKer L s 0) (n ^ 2 * cycRho L s / 2) +
        n ^ 2 / 2 * cycKer L s 0 * Rs := ⟨_, fun s => rfl⟩
    have hh0 : ∀ s, 0 ≤ s → 0 ≤ h s := by
      intro s hs
      rw [hh]
      have := cycKer_nonneg L hs 0
      have := cycRho_nonneg L s
      have : 0 ≤ min (cycKer L s 0) (n ^ 2 * cycRho L s / 2) := le_min (by assumption)
        (by positivity)
      positivity
    -- one of the two times is `≥ t/2`
    have hphi : ∀ g ∈ Finset.range m,
        phiD L τ m n₀ g ≤ h (g * τ) + h (((m - g : ℕ) : ℝ) * τ) := by
      intro g hg
      have hgm := Finset.mem_range.mp hg
      have hcast : ((m - g : ℕ) : ℝ) * τ = t - g * τ := by
        rw [Nat.cast_sub hgm.le, sub_mul, hmτ]
      have ha0 : 0 ≤ (g : ℝ) * τ := by positivity
      have hb0 : 0 ≤ ((m - g : ℕ) : ℝ) * τ := by positivity
      have hab := cycKer_mul_sub_le L ((g : ℝ) * τ) (((m - g : ℕ) : ℝ) * τ) n₀
      have hba := cycKer_mul_sub_le L (((m - g : ℕ) : ℝ) * τ) ((g : ℝ) * τ) n₀
      rw [hN] at hab hba
      have hknn : 0 ≤ cycKer L ((g : ℝ) * τ) n₀ * cycKer L (((m - g : ℕ) : ℝ) * τ) n₀ :=
        mul_nonneg (cycKer_nonneg L ha0 _) (cycKer_nonneg L hb0 _)
      have hha := hh0 _ ha0
      have hhb := hh0 _ hb0
      unfold phiD
      rcases le_total (t / 2) (((m - g : ℕ) : ℝ) * τ) with hbt | hbt
      · have h1 := phi_le_of (Ks := Ks) (Rs := Rs) (cycKer_nonneg L ha0 0) hknn
          (cycRho_nonneg L _) (sq_nonneg n) hRs0
          (by rw [hKsd]; exact cycKer_zero_anti L (by positivity) hbt)
          (by rw [hRsd]; exact cycRho_anti L (by positivity) hbt) hab
        rw [← hh] at h1
        linarith
      · have hat : t / 2 ≤ (g : ℝ) * τ := by linarith
        have hknn' : 0 ≤ cycKer L (((m - g : ℕ) : ℝ) * τ) n₀ * cycKer L ((g : ℝ) * τ) n₀ := by
          rw [mul_comm]; exact hknn
        have h1 := phi_le_of (Ks := Ks) (Rs := Rs) (cycKer_nonneg L hb0 0) hknn' (cycRho_nonneg L _) (sq_nonneg n) hRs0
          (by rw [hKsd]; exact cycKer_zero_anti L (by positivity) hat)
          (by rw [hRsd]; exact cycRho_anti L (by positivity) hat) hba
        rw [← hh] at h1
        linarith
    have hsum1 : ∑ g ∈ Finset.range m, phiD L τ m n₀ g ≤
        h (((0 : ℕ) : ℝ) * τ) + 2 * ∑ g ∈ Finset.Icc 1 m, h (g * τ) := by
      refine (Finset.sum_le_sum hphi).trans ?_
      rw [Finset.sum_add_distrib, sum_range_reflect_Icc (fun g => h (g * τ)) m]
      have := sum_range_le_zero_add_Icc (fun g => h (g * τ)) (fun g => hh0 _ (by positivity)) m
      linarith
    have hh00 : h (((0 : ℕ) : ℝ) * τ) ≤ Ks + n ^ 2 / 2 * Rs := by
      rw [hh]
      have hk1 : cycKer L (((0 : ℕ) : ℝ) * τ) 0 ≤ 1 := cycKer_zero_le_one L (by simp)
      have hk0 : 0 ≤ cycKer L (((0 : ℕ) : ℝ) * τ) 0 := cycKer_nonneg L (by simp) 0
      have hmn : min (cycKer L (((0 : ℕ) : ℝ) * τ) 0)
          (n ^ 2 * cycRho L (((0 : ℕ) : ℝ) * τ) / 2) ≤ 1 := (min_le_left _ _).trans hk1
      have e1 := mul_le_mul_of_nonneg_left hmn hKs0
      have e2 := mul_le_mul_of_nonneg_left hk1 (show 0 ≤ n ^ 2 / 2 * Rs by positivity)
      nlinarith
    -- the Riemann sums
    obtain ⟨Smin, hSmind⟩ : ∃ S : ℝ, S = τ * ∑ g ∈ Finset.Icc 1 m,
        min (cycKer L (g * τ) 0) (n ^ 2 * cycRho L (g * τ) / 2) := ⟨_, rfl⟩
    obtain ⟨Sk, hSkd⟩ : ∃ S : ℝ, S = τ * ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0 := ⟨_, rfl⟩
    have hSmin0 : 0 ≤ Smin := by
      rw [hSmind]
      refine mul_nonneg hτ0.le (Finset.sum_nonneg fun g _ => le_min
        (cycKer_nonneg L (by positivity) 0) (by have := cycRho_nonneg L ((g : ℝ) * τ); positivity))
    have hSk0 : 0 ≤ Sk := by
      rw [hSkd]
      exact mul_nonneg hτ0.le (Finset.sum_nonneg fun g _ => cycKer_nonneg L (by positivity) 0)
    have hSk : Sk ≤ v ^ 2 / u ^ 3 + 2 * v / u := by
      rw [hSkd]
      have := riemann_ker_le hL hu1 hua huL hτ0 m
      rwa [hmτ, ← hv, htv] at this
    have hSmin : Smin ≤ v ^ 2 / u ^ 3 + 5 * n / u ^ 2 := by
      rw [hSmind]
      have hn0' : 0 < n := by linarith
      have hpt : ∀ g ∈ Finset.Icc 1 m, min (cycKer L (g * τ) 0) (n ^ 2 * cycRho L (g * τ) / 2) ≤
          1 / u ^ 3 + min (1 / u / √((g : ℝ) * τ))
            (n ^ 2 / u ^ 3 / (((g : ℝ) * τ) * √((g : ℝ) * τ))) := by
        intro g hg
        have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (Finset.mem_Icc.mp hg).1
        have hs : 0 < (g : ℝ) * τ := by positivity
        refine min_le_add_min (kerU hL hu1 hua huL hs) ?_ (by positivity)
        have hr := rhoU hL hu1 hua hs
        calc n ^ 2 * cycRho L (g * τ) / 2
            ≤ n ^ 2 * (2 / u ^ 3 / ((g : ℝ) * τ * √((g : ℝ) * τ))) / 2 := by gcongr
          _ = n ^ 2 / u ^ 3 / (((g : ℝ) * τ) * √((g : ℝ) * τ)) := by ring
      have hr := riemann_min_le (A := 1 / u) (B := n ^ 2 / u ^ 3) (by positivity)
        (div_pos (pow_pos hn0' 2) (pow_pos hu0 3)) hτ0 m
      have hsq : √(1 / u * (n ^ 2 / u ^ 3)) = n / u ^ 2 := by
        rw [show 1 / u * (n ^ 2 / u ^ 3) = (n / u ^ 2) ^ 2 by ring]
        exact Real.sqrt_sq (by positivity)
      rw [hsq] at hr
      calc τ * ∑ g ∈ Finset.Icc 1 m, min (cycKer L (g * τ) 0) (n ^ 2 * cycRho L (g * τ) / 2)
          ≤ τ * ∑ g ∈ Finset.Icc 1 m, (1 / u ^ 3 + min (1 / u / √((g : ℝ) * τ))
              (n ^ 2 / u ^ 3 / (((g : ℝ) * τ) * √((g : ℝ) * τ)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hτ0.le
        _ = m * τ / u ^ 3 + τ * ∑ g ∈ Finset.Icc 1 m, min (1 / u / √((g : ℝ) * τ))
              (n ^ 2 / u ^ 3 / (((g : ℝ) * τ) * √((g : ℝ) * τ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
              nsmul_eq_mul]
            ring
        _ ≤ v ^ 2 / u ^ 3 + 5 * n / u ^ 2 := by
            rw [hmτ, htv]
            have : 5 * (n / u ^ 2) = 5 * n / u ^ 2 := by ring
            linarith
    have hSh : τ * ∑ g ∈ Finset.Icc 1 m, h (g * τ) = Ks * Smin + n ^ 2 / 2 * Rs * Sk := by
      rw [hSmind, hSkd]
      simp only [hh]
      rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
      have e : ∑ g ∈ Finset.Icc 1 m, n ^ 2 / 2 * cycKer L (g * τ) 0 * Rs =
          n ^ 2 / 2 * Rs * ∑ g ∈ Finset.Icc 1 m, cycKer L (g * τ) 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      rw [e]
      ring
    have hphiS : τ * ∑ g ∈ Finset.range m, phiD L τ m n₀ g ≤
        τ * (Ks + n ^ 2 / 2 * Rs) + 2 * (Ks * Smin + n ^ 2 / 2 * Rs * Sk) := by
      have e1 := mul_le_mul_of_nonneg_left hsum1 hτ0.le
      have e2 := mul_le_mul_of_nonneg_left hh00 hτ0.le
      have e3 : τ * (h (((0 : ℕ) : ℝ) * τ) + 2 * ∑ g ∈ Finset.Icc 1 m, h (g * τ)) =
          τ * h (((0 : ℕ) : ℝ) * τ) + 2 * (τ * ∑ g ∈ Finset.Icc 1 m, h (g * τ)) := by ring
      rw [e3, hSh] at e1
      linarith
    have hnuv : n ≤ u * v := hA.le
    calc loopD L t m i j
        ≤ τ ^ 2 * (2 * m * ∑ g ∈ Finset.range m, 2 * phiD L τ m n₀ g) := hcyc
      _ = 4 * (m * τ) * (τ * ∑ g ∈ Finset.range m, phiD L τ m n₀ g) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * v ^ 2 * (τ * (Ks + n ^ 2 / 2 * Rs) + 2 * (Ks * Smin + n ^ 2 / 2 * Rs * Sk)) := by
          rw [hmτ, htv]
          exact mul_le_mul_of_nonneg_left hphiS (by positivity)
      _ ≤ 300 * v ^ 2 * (1 / u ^ 2) * (n * (1 / u) / v) :=
          loopD_arith hu1 hv0 hv1 hn1 hnuv hKs0 hKs3 hRs0 hRs8 hτ0.le hτle hSmin0 hSmin hSk0 hSk
      _ = 300 * t * (1 / u ^ 2) * (n * (1 / u) / v) := by rw [htv]

/-- **Occupation differences of the free loop** (`PROOF.md` §6.3):
`Σ_P w (ℓ_i - ℓ_j)² ≤ C t L^{-2/3} min(1, |i - j| L^{-1/3}/√t)`, uniformly in `m ≥ L`. -/
theorem loopD_le : ∃ (C : ℝ) (L₀ : ℕ), ∀ L ≥ L₀, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ m : ℕ, L ≤ m →
    ∀ i j : Fin L, loopD L t m i j ≤
      C * t * (L : ℝ) ^ (-(2 / 3 : ℝ)) *
        min 1 (|(i : ℝ) - j| * (L : ℝ) ^ (-(1 / 3 : ℝ)) / Real.sqrt t) :=
  ⟨300, 1, fun _ hL _ ht0 ht1 _ hm i j => loopD_le_explicit hL ht0 ht1 hm i j⟩

end

end MellinAveraging.BandWhite

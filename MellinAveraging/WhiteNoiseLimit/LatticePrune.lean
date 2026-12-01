import Mathlib
import MellinAveraging.EdgeOperator
import MellinAveraging.WhiteNoiseLimit.PaperOperator

/-!
# The lattice decomposition `U = Ū + ∇g` of the pruned potential

The diagonal of the paper's matrix is `a_i = -√2 i^{-1/6} V(y_i)` with `y_i = (3/2) i^{2/3}`, so
the site potential of `L^{1/6}(2√L - G_L)` at the (0-indexed) site `l` is
`U_l = √2 (L/(l+1))^{1/6} V(y_{l+1})` (`latticePot`, cf. `diag_term_rescaled`). Here `V` is the
pruned potential `prune V₀ B` (the pruning rule on unit cells).

We discharge the hypotheses of `cauchy_truncation_paper` for this `U`, i.e. we write
`U = Ū + ∇g` with `g_0 = 0`, `|Ū_i| ≤ B₁ + W_i/16` and `g_{j+1}² ≤ b_j (G + min(W_j, W_{j+1})/32)`.

The construction (with `ℓ = L^{1/6}`, `π_l = (l+1)^{1/6}`, `Δ_l = y_{l+1} - y_l`):
* deep sites `l < L/4`: there the confining potential is `W_l ≥ ℓ⁴`, which dominates `|U_l|`;
  we take `Ū_l = U_l`, `g = 0`;
* near sites `l ≥ L/4`: with the continuum decomposition `V = V̄ + g'` (`avgPot`, `corrPot`) and
  the weight `c_l = √2 ℓ π_l` we write
  `U_l = c_l (g(y_{l+1}) - g(y_l)) + c_l ∫_{cell} V̄ + c_l r_l + q_l`, where `r_l` is the Riemann
  error of the cell and `q_l` the error of `c_l Δ_l ≈ (L/(l+1))^{1/6}`; summation by parts moves
  `c_l` inside the difference. The Riemann errors of the cells containing an integer (where the
  pruned `V` may jump) are not small, but there are at most `O(1)` of them per window of
  `w ≈ ℓ²` sites, so they are absorbed through the lattice window decomposition
  (`windowAvg`, `windowPrim`).

Main results: `latticePot_decomp` and `cauchy_truncation_paper_pruned`.
-/

open MeasureTheory Matrix NormedSpace
open scoped Interval

namespace MellinAveraging.WhiteNoiseLimit

open MellinAveraging.EdgeOperator MellinAveraging.SAO

noncomputable section

/-- The rescaled site potential `L^{1/6}(-a_{l+1}) = √2 (L/(l+1))^{1/6} V(y_{l+1})` at the
0-indexed site `l` (paper site `l + 1`). -/
def latticePot (L : ℕ) (V : ℝ → ℝ) (l : ℕ) : ℝ :=
  √2 * ((L:ℝ)/(l+1))^((1:ℝ)/6) * V (ycoord (l+1))

namespace LatticePrune

/-! ### Sixth roots -/

lemma rpow_sixth_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ ((1:ℝ) / 6)) ^ k = x ^ ((k:ℝ) / 6) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

lemma rpow_sixth_pow_six {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1:ℝ) / 6)) ^ 6 = x := by
  rw [rpow_sixth_pow hx]
  norm_num

lemma le_of_pow_six_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 6 ≤ b ^ 6) : a ≤ b := by
  by_contra hab
  replace hab := not_le.mp hab
  have : b ^ 6 < a ^ 6 := pow_lt_pow_left₀ hab hb (by norm_num)
  linarith

lemma le_of_pow_three_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hab
  replace hab := not_le.mp hab
  have : b ^ 3 < a ^ 3 := pow_lt_pow_left₀ hab hb (by norm_num)
  linarith

lemma sqrt_two_le : √2 ≤ 3 / 2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-! ### The grid -/

/-- `ℓ = L^{1/6}`. -/
def ell (L : ℕ) : ℝ := (L : ℝ) ^ ((1:ℝ) / 6)

/-- `π_l = (l+1)^{1/6}`. -/
def pw (l : ℕ) : ℝ := ((l : ℝ) + 1) ^ ((1:ℝ) / 6)

/-- The position `y_{l+1} = (3/2)(l+1)^{2/3}` of the 0-indexed site `l`. -/
def ys (l : ℕ) : ℝ := ycoord ((l : ℝ) + 1)

/-- The lattice spacing `Δ_l = y_{l+2} - y_{l+1}` in the `y` variable. -/
def dy (l : ℕ) : ℝ := ys (l + 1) - ys l

/-- The prefactor `√2 (L/(l+1))^{1/6}` of the site potential. -/
def kap (L l : ℕ) : ℝ := √2 * ((L : ℝ) / ((l : ℝ) + 1)) ^ ((1:ℝ) / 6)

/-- The weight `c_l = √2 ℓ π_l` (so that `c_l Δ_l ≈ kap L l`). -/
def cw (L l : ℕ) : ℝ := √2 * ell L * pw l

lemma ell_nonneg (L : ℕ) : 0 ≤ ell L := Real.rpow_nonneg (Nat.cast_nonneg L) _

lemma ell_pow_six (L : ℕ) : ell L ^ 6 = L := rpow_sixth_pow_six (Nat.cast_nonneg L)

lemma rpow_third_eq (L : ℕ) : (L : ℝ) ^ ((1:ℝ) / 3) = ell L ^ 2 := by
  rw [ell, rpow_sixth_pow (Nat.cast_nonneg _)]
  congr 1
  norm_num

lemma sqrt_L (L : ℕ) : √(L : ℝ) = ell L ^ 3 := by
  rw [← ell_pow_six L, show ell L ^ 6 = (ell L ^ 3) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (ell_nonneg L) 3)]

lemma pw_pos (l : ℕ) : 0 < pw l := Real.rpow_pos_of_pos (by positivity) _

lemma pw_pow_six (l : ℕ) : pw l ^ 6 = (l : ℝ) + 1 := rpow_sixth_pow_six (by positivity)

lemma pw_succ_pow_six (l : ℕ) : pw (l + 1) ^ 6 = pw l ^ 6 + 1 := by
  rw [pw_pow_six, pw_pow_six]
  push_cast
  ring

lemma one_le_pw (l : ℕ) : 1 ≤ pw l :=
  Real.one_le_rpow (by linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)]) (by norm_num)

lemma pw_le_pw_succ (l : ℕ) : pw l ≤ pw (l + 1) := by
  unfold pw
  exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by norm_num)

lemma kap_eq (L l : ℕ) : kap L l = √2 * ell L / pw l := by
  unfold kap ell pw
  rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity)]
  ring

lemma kap_nonneg (L l : ℕ) : 0 ≤ kap L l := by
  rw [kap_eq]
  have := pw_pos l
  have := ell_nonneg L
  positivity

lemma cw_eq_kap (L l : ℕ) : cw L l = kap L l * pw l ^ 2 := by
  rw [kap_eq]
  unfold cw
  have := (pw_pos l).ne'
  field_simp

lemma cw_nonneg (L l : ℕ) : 0 ≤ cw L l := by
  unfold cw
  have := pw_pos l
  have := ell_nonneg L
  positivity

/-- Mean value theorem for `y = (3/2) i^{2/3}`: `(p+1)^{-1/3} ≤ y(p+1) - y(p) ≤ p^{-1/3}`. -/
lemma ycoord_step_bounds {p : ℝ} (hp : 0 < p) :
    (p + 1) ^ (-(1:ℝ) / 3) ≤ ycoord (p + 1) - ycoord p ∧
      ycoord (p + 1) - ycoord p ≤ p ^ (-(1:ℝ) / 3) := by
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope ycoord (fun ξ => ξ ^ (-(1:ℝ) / 3))
    (by linarith : p < p + 1)
    (fun x hx => (hasDerivAt_ycoord (hp.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_ycoord (hp.trans hx.1))
  rw [show p + 1 - p = 1 by ring, div_one] at hEq
  rw [← hEq]
  exact ⟨Real.rpow_le_rpow_of_nonpos (hp.trans hξ.1) hξ.2.le (by norm_num),
    Real.rpow_le_rpow_of_nonpos hp hξ.1.le (by norm_num)⟩

lemma rpow_neg_third_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(1:ℝ) / 3) = 1 / (x ^ ((1:ℝ) / 6)) ^ 2 := by
  rw [rpow_sixth_pow hx.le, one_div, ← Real.rpow_neg hx.le]
  congr 1
  push_cast
  ring

/-- `1/π_{l+1}² ≤ Δ_l ≤ 1/π_l²`. -/
lemma dy_bounds (l : ℕ) : 1 / pw (l + 1) ^ 2 ≤ dy l ∧ dy l ≤ 1 / pw l ^ 2 := by
  have hp : (0:ℝ) < (l:ℝ) + 1 := by positivity
  obtain ⟨h1, h2⟩ := ycoord_step_bounds hp
  have hd : dy l = ycoord ((l:ℝ) + 1 + 1) - ycoord ((l:ℝ) + 1) := by
    unfold dy ys
    push_cast
    ring_nf
  rw [hd]
  rw [rpow_neg_third_eq hp] at h2
  rw [rpow_neg_third_eq (by positivity)] at h1
  refine ⟨?_, h2⟩
  have hpw : pw (l + 1) = ((l:ℝ) + 1 + 1) ^ ((1:ℝ) / 6) := by
    unfold pw
    push_cast
    ring_nf
  rw [hpw]
  exact h1

lemma dy_nonneg (l : ℕ) : 0 ≤ dy l :=
  le_trans (by have := pw_pos (l + 1); positivity) (dy_bounds l).1

lemma ys_le_succ (l : ℕ) : ys l ≤ ys (l + 1) := by
  have := dy_nonneg l
  unfold dy at this
  linarith

lemma ys_add_sub (m s : ℕ) : ys (m + s) - ys m = ∑ k ∈ Finset.range s, dy (m + k) := by
  have := Finset.sum_range_sub (fun k => ys (m + k)) s
  simp only [add_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold dy
  rw [add_assoc]

/-! ### Grid inequalities at the near sites `L ≤ 4(l+1)` -/

lemma ell_le_two_pw {L l : ℕ} (hf : (L:ℝ) ≤ 4 * ((l:ℝ) + 1)) : ell L ≤ 2 * pw l := by
  apply le_of_pow_six_le (by linarith [pw_pos l])
  have : (2 * pw l) ^ 6 = 64 * ((l:ℝ) + 1) := by rw [mul_pow, pw_pow_six]; norm_num
  rw [ell_pow_six, this]
  linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)]

lemma ell_sq_le_two_pw_sq {L l : ℕ} (hf : (L:ℝ) ≤ 4 * ((l:ℝ) + 1)) :
    ell L ^ 2 ≤ 2 * pw l ^ 2 := by
  apply le_of_pow_three_le (by have := pw_pos l; positivity)
  have h1 : (2 * pw l ^ 2) ^ 3 = 8 * pw l ^ 6 := by ring
  have h2 : (ell L ^ 2) ^ 3 = ell L ^ 6 := by ring
  rw [h1, h2, pw_pow_six, ell_pow_six]
  linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)]

lemma kap_le_three {L l : ℕ} (hf : (L:ℝ) ≤ 4 * ((l:ℝ) + 1)) : kap L l ≤ 3 := by
  rw [kap_eq]
  have h1 := ell_le_two_pw hf
  have hp := pw_pos l
  rw [div_le_iff₀ hp]
  nlinarith [sqrt_two_le, Real.sqrt_nonneg 2, ell_nonneg L]

lemma kap_le_sqrt_two_ell (L l : ℕ) : kap L l ≤ √2 * ell L := by
  rw [kap_eq]
  have := one_le_pw l
  have : 0 ≤ √2 * ell L := mul_nonneg (Real.sqrt_nonneg 2) (ell_nonneg L)
  exact div_le_self this (one_le_pw l)

lemma cw_dy_le_kap (L l : ℕ) : cw L l * dy l ≤ kap L l := by
  rw [cw_eq_kap]
  have h := (dy_bounds l).2
  have hp := pw_pos l
  have hk := kap_nonneg L l
  calc kap L l * pw l ^ 2 * dy l ≤ kap L l * pw l ^ 2 * (1 / pw l ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = kap L l := by field_simp

lemma dy_le_far {L l : ℕ} (hℓ : 0 < ell L) (hf : (L:ℝ) ≤ 4 * ((l:ℝ) + 1)) :
    dy l ≤ 2 / ell L ^ 2 := by
  refine (dy_bounds l).2.trans ?_
  have hp := pw_pos l
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [ell_sq_le_two_pw_sq hf]

lemma pw_diff (l : ℕ) : 6 * pw l ^ 5 * (pw (l + 1) - pw l) ≤ 1 := by
  have h6 := pw_succ_pow_six l
  have hle := pw_le_pw_succ l
  have hp := (pw_pos l).le
  set a := pw l
  set b := pw (l + 1)
  have h1 : a ^ 4 * a ≤ b ^ 4 * a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hle 4) hp
  have h2 : a ^ 3 * a ^ 2 ≤ b ^ 3 * a ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hle 3) (by positivity)
  have h3 : a ^ 2 * a ^ 3 ≤ b ^ 2 * a ^ 3 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hle 2) (by positivity)
  have h4 : a * a ^ 4 ≤ b * a ^ 4 := mul_le_mul_of_nonneg_right hle (by positivity)
  have h5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hp hle 5
  have hk : 6 * a ^ 5 ≤ b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5 := by
    nlinarith
  calc 6 * a ^ 5 * (b - a)
      ≤ (b ^ 5 + b ^ 4 * a + b ^ 3 * a ^ 2 + b ^ 2 * a ^ 3 + b * a ^ 4 + a ^ 5) * (b - a) :=
        mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hle)
    _ = b ^ 6 - a ^ 6 := by ring
    _ = 1 := by linarith

/-- `c_{l+1} - c_l ∈ [0, 1]` at the near sites. -/
lemma cw_succ_sub_le {L l : ℕ} (hℓ : 2 ≤ ell L) (hf : (L:ℝ) ≤ 4 * ((l:ℝ) + 1)) :
    0 ≤ cw L (l + 1) - cw L l ∧ cw L (l + 1) - cw L l ≤ 1 := by
  have hd := pw_diff l
  have hle := pw_le_pw_succ l
  have hp := (pw_pos l).le
  have h2 := ell_le_two_pw hf
  have hs := sqrt_two_le
  have hs0 := Real.sqrt_nonneg 2
  have hcw : cw L (l + 1) - cw L l = √2 * ell L * (pw (l + 1) - pw l) := by unfold cw; ring
  rw [hcw]
  set a := pw l
  set b := pw (l + 1)
  set e := ell L
  have hba : 0 ≤ b - a := sub_nonneg.mpr hle
  refine ⟨by positivity, ?_⟩
  have h5 : e ^ 5 ≤ (2 * a) ^ 5 := pow_le_pow_left₀ (by linarith) h2 5
  have h5' : e ^ 5 * (b - a) ≤ 32 * a ^ 5 * (b - a) := by
    have : (2 * a) ^ 5 = 32 * a ^ 5 := by ring
    rw [this] at h5
    exact mul_le_mul_of_nonneg_right h5 hba
  have h4 : 16 ≤ e ^ 4 := by
    have : (2:ℝ) ^ 4 ≤ e ^ 4 := pow_le_pow_left₀ (by norm_num) hℓ 4
    norm_num at this
    linarith
  have hed : 0 ≤ e * (b - a) := mul_nonneg (by linarith) hba
  have key : e * (b - a) * 16 ≤ 16 / 3 := by
    calc e * (b - a) * 16 ≤ e * (b - a) * e ^ 4 := mul_le_mul_of_nonneg_left h4 hed
      _ = e ^ 5 * (b - a) := by ring
      _ ≤ 32 * a ^ 5 * (b - a) := h5'
      _ ≤ 16 / 3 := by nlinarith
  have : e * (b - a) ≤ 1 / 3 := by linarith
  calc √2 * e * (b - a) = √2 * (e * (b - a)) := by ring
    _ ≤ 3 / 2 * (1 / 3) := mul_le_mul hs this hed (by norm_num)
    _ ≤ 1 := by norm_num

lemma pw_le_two_ell {L l : ℕ} (hl : (l:ℝ) + 1 ≤ 64 * L) : pw l ≤ 2 * ell L := by
  apply le_of_pow_six_le (by linarith [ell_nonneg L])
  have : (2 * ell L) ^ 6 = 64 * (L:ℝ) := by rw [mul_pow, ell_pow_six]; norm_num
  rw [pw_pow_six, this]
  exact hl

lemma cw_le {L l : ℕ} (hl : (l:ℝ) + 1 ≤ 64 * L) : cw L l ≤ 3 * ell L ^ 2 := by
  have h := pw_le_two_ell hl
  have hs := sqrt_two_le
  have hs0 := Real.sqrt_nonneg 2
  have he := ell_nonneg L
  have hp := (pw_pos l).le
  unfold cw
  calc √2 * ell L * pw l ≤ 3 / 2 * ell L * (2 * ell L) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hs he) h hp (by positivity)
    _ = 3 * ell L ^ 2 := by ring

/-- `0 ≤ 1 - π_l² Δ_l ≤ 1/π_{l+1}⁶ = 1/(l+2)`. -/
lemma one_sub_pw_dy (l : ℕ) :
    0 ≤ 1 - pw l ^ 2 * dy l ∧ (1 - pw l ^ 2 * dy l) * pw (l + 1) ^ 6 ≤ 1 := by
  obtain ⟨hd1, hd2⟩ := dy_bounds l
  have h6 := pw_succ_pow_six l
  have hle := pw_le_pw_succ l
  have ha := pw_pos l
  have hb := pw_pos (l + 1)
  set a := pw l
  set b := pw (l + 1)
  set d := dy l
  constructor
  · have : a ^ 2 * d ≤ a ^ 2 * (1 / a ^ 2) := mul_le_mul_of_nonneg_left hd2 (by positivity)
    rw [mul_one_div_cancel (by positivity)] at this
    linarith
  · have hdb : 1 ≤ d * b ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hd1
      linarith
    have h4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha.le hle 4
    have e1 : a ^ 2 * b ^ 4 * 1 ≤ a ^ 2 * b ^ 4 * (d * b ^ 2) :=
      mul_le_mul_of_nonneg_left hdb (by positivity)
    have e2 : a ^ 2 * a ^ 4 ≤ a ^ 2 * b ^ 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
    nlinarith

lemma far_of_ge {L l : ℕ} (h : L / 4 ≤ l) : (L:ℝ) ≤ 4 * ((l:ℝ) + 1) := by
  have h' : L ≤ 4 * (l + 1) := by omega
  have : ((L:ℕ):ℝ) ≤ ((4 * (l + 1) : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast at this
  linarith

lemma deep_of_lt {L l : ℕ} (h : l < L / 4) : 4 * ((l:ℝ) + 1) ≤ L := by
  have h' : 4 * (l + 1) ≤ L := by omega
  have : ((4 * (l + 1) : ℕ) : ℝ) ≤ (L:ℝ) := by exact_mod_cast h'
  push_cast at this
  linarith

/-! ### The free operator: bonds and confining potential in terms of `ℓ` -/

lemma paperBond_eq (L j : ℕ) : paperBond L j = ell L * √((j:ℝ) + 1) := rfl

lemma sqrt_le_half {L j : ℕ} (h : 4 * ((j:ℝ) + 1) ≤ L) : √((j:ℝ) + 1) ≤ ell L ^ 3 / 2 := by
  have hsq : (ell L ^ 3 / 2) ^ 2 = (L:ℝ) / 4 := by rw [← ell_pow_six L]; ring
  calc √((j:ℝ) + 1) ≤ √((ell L ^ 3 / 2) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; linarith)
    _ = ell L ^ 3 / 2 := Real.sqrt_sq (by have := ell_nonneg L; positivity)

lemma half_le_sqrt {L j : ℕ} (h : (L:ℝ) ≤ 4 * ((j:ℝ) + 1)) : ell L ^ 3 / 2 ≤ √((j:ℝ) + 1) := by
  have hsq : (ell L ^ 3 / 2) ^ 2 = (L:ℝ) / 4 := by rw [← ell_pow_six L]; ring
  calc ell L ^ 3 / 2 = √((ell L ^ 3 / 2) ^ 2) :=
        (Real.sqrt_sq (by have := ell_nonneg L; positivity)).symm
    _ ≤ √((j:ℝ) + 1) := Real.sqrt_le_sqrt (by rw [hsq]; linarith)

/-- Near the edge the bonds are `b_j ≥ ℓ⁴/2`. -/
lemma paperBond_far {L j : ℕ} (h : (L:ℝ) ≤ 4 * ((j:ℝ) + 1)) : ell L ^ 4 / 2 ≤ paperBond L j := by
  rw [paperBond_eq]
  have := half_le_sqrt h
  calc ell L ^ 4 / 2 = ell L * (ell L ^ 3 / 2) := by ring
    _ ≤ ell L * √((j:ℝ) + 1) := mul_le_mul_of_nonneg_left this (ell_nonneg L)

/-- Deep in the bulk the confining potential is `W_i ≥ ℓ⁴`. -/
lemma paperPot_deep {L : ℕ} (i : Fin L) (h : 4 * (((i:ℕ):ℝ) + 1) ≤ L) :
    ell L ^ 4 ≤ paperPot L i := by
  have hb : ∀ j : ℕ, 4 * ((j:ℝ) + 1) ≤ L → paperBond L j ≤ ell L ^ 4 / 2 := by
    intro j hj
    rw [paperBond_eq]
    calc ell L * √((j:ℝ) + 1) ≤ ell L * (ell L ^ 3 / 2) :=
          mul_le_mul_of_nonneg_left (sqrt_le_half hj) (ell_nonneg L)
      _ = ell L ^ 4 / 2 := by ring
  have h1 := hb i h
  have hpp : paperPot L i = ell L * (2 * ell L ^ 3) - paperBond L i -
      (if (i:ℕ) = 0 then 0 else paperBond L ((i:ℕ) - 1)) := by
    unfold paperPot
    rw [sqrt_L]
    try rfl
  have he : ell L * (2 * ell L ^ 3) = 2 * ell L ^ 4 := by ring
  have h4 := pow_nonneg (ell_nonneg L) 4
  rw [hpp, he]
  split_ifs with h0
  · linarith
  · have h2 := hb ((i:ℕ) - 1) (by
      have : (((i:ℕ) - 1 : ℕ) : ℝ) ≤ ((i:ℕ):ℝ) := by exact_mod_cast Nat.sub_le _ _
      linarith)
    linarith

lemma extZ_paperPot_nonneg (L j : ℕ) : 0 ≤ extZ (paperPot L) j := by
  unfold extZ
  split_ifs
  · exact paperPot_nonneg L _
  · exact le_rfl

/-! ### The pruned potential on a lattice cell -/

variable {V₀ : ℝ → ℝ} {B M Λ : ℝ}

/-- A potential that is locally integrable, satisfies the pruning bound `B` on every unit cell,
is bounded by `M`, and is `Λ`-Lipschitz inside every unit cell `[n, n+1)` (it may jump at the
integers). The pruned prime potential has these properties band by band. -/
structure CellPot (V : ℝ → ℝ) (B M Λ : ℝ) : Prop where
  locInt : LocallyIntegrable V volume
  pruned : PrunedBound V B
  bdd : ∀ y, |V y| ≤ M
  lip : ∀ a t, ⌊a⌋ = ⌊t⌋ → |V a - V t| ≤ Λ * |a - t|
  lip_nonneg : 0 ≤ Λ

lemma CellPot.M_nonneg {V : ℝ → ℝ} (hV : CellPot V B M Λ) : 0 ≤ M :=
  (abs_nonneg _).trans (hV.bdd 0)

/-- **Riemann error on a cell without an integer** for a cell potential. -/
lemma riemann_nonjump_cell {V : ℝ → ℝ} (hV : CellPot V B M Λ)
    {a b : ℝ} (hab : a ≤ b) (hb : b < ⌊a⌋ + 1) :
    |V a * (b - a) - ∫ t in a..b, V t| ≤ Λ * (b - a) ^ 2 := by
  have hΛ := hV.lip_nonneg
  have hii := intervalIntegrable_of_locallyIntegrable hV.locInt
  have hrw : V a * (b - a) - ∫ t in a..b, V t = ∫ t in a..b, (V a - V t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hii a b),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hrw]
  have hbound : ∀ t ∈ Ι a b, ‖V a - V t‖ ≤ Λ * (b - a) := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have hfl : ⌊a⌋ = ⌊t⌋ := by
      symm
      rw [Int.floor_eq_iff]
      exact ⟨(Int.floor_le a).trans ht.1.le, lt_of_le_of_lt ht.2 hb⟩
    rw [Real.norm_eq_abs]
    refine (hV.lip a t hfl).trans ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hΛ
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
  calc _ ≤ Λ * (b - a) * (b - a) := this
    _ = Λ * (b - a) ^ 2 := by ring

/-- **Riemann error on any cell** for a cell potential: `|V(a)(b-a) - ∫_a^b V| ≤ 2M(b-a)`. -/
lemma riemann_jump_cell {V : ℝ → ℝ} (hV : CellPot V B M Λ) {a b : ℝ} (hab : a ≤ b) :
    |V a * (b - a) - ∫ t in a..b, V t| ≤ 2 * M * (b - a) := by
  have h1 : |V a * (b - a)| ≤ M * (b - a) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ b - a)]
    exact mul_le_mul_of_nonneg_right (hV.bdd a) (by linarith)
  have h2 : |∫ t in a..b, V t| ≤ M * (b - a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
      (f := V) (fun t _ => by rw [Real.norm_eq_abs]; exact hV.bdd t)
    rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
  calc _ ≤ |V a * (b - a)| + |∫ t in a..b, V t| := abs_sub _ _
    _ ≤ M * (b - a) + M * (b - a) := add_le_add h1 h2
    _ = 2 * M * (b - a) := by ring

lemma abs_prune_le (hM : ∀ y, |V₀ y| ≤ M) (y : ℝ) : |prune V₀ B y| ≤ M := by
  have hy : y ∈ Set.Ico (⌊y⌋ : ℝ) (⌊y⌋ + 1) := ⟨Int.floor_le y, Int.lt_floor_add_one y⟩
  by_cases hg : GoodCell V₀ B ⌊y⌋
  · rw [prune_of_good hg hy]
    exact hM y
  · rw [prune_of_bad hg hy, abs_zero]
    exact (abs_nonneg _).trans (hM y)

lemma lip_nonneg (hLip : ∀ x y, |V₀ x - V₀ y| ≤ Λ * |x - y|) : 0 ≤ Λ := by
  have := hLip 1 0
  norm_num at this
  exact (abs_nonneg _).trans this

/-- **Riemann error on a cell without an integer**: if `[a, b]` lies inside one unit cell
`[n, n+1)`, the pruned potential is `Λ`-Lipschitz there (it is `V₀` or `0`), so
`|V(a)(b-a) - ∫_a^b V| ≤ Λ(b-a)²`. -/
lemma riemann_nonjump (hV₀ : Continuous V₀) (hLip : ∀ x y, |V₀ x - V₀ y| ≤ Λ * |x - y|)
    {a b : ℝ} (hab : a ≤ b) (hb : b < ⌊a⌋ + 1) :
    |prune V₀ B a * (b - a) - ∫ t in a..b, prune V₀ B t| ≤ Λ * (b - a) ^ 2 := by
  have hΛ := lip_nonneg hLip
  have hii := intervalIntegrable_of_locallyIntegrable
    (locallyIntegrable_prune hV₀.locallyIntegrable B)
  have hrw : prune V₀ B a * (b - a) - ∫ t in a..b, prune V₀ B t =
      ∫ t in a..b, (prune V₀ B a - prune V₀ B t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hii a b),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hrw]
  have ha : a ∈ Set.Ico (⌊a⌋ : ℝ) (⌊a⌋ + 1) := ⟨Int.floor_le a, Int.lt_floor_add_one a⟩
  have hbound : ∀ t ∈ Ι a b, ‖prune V₀ B a - prune V₀ B t‖ ≤ Λ * (b - a) := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have htc : t ∈ Set.Ico (⌊a⌋ : ℝ) (⌊a⌋ + 1) := ⟨ha.1.trans ht.1.le, lt_of_le_of_lt ht.2 hb⟩
    rw [Real.norm_eq_abs]
    by_cases hg : GoodCell V₀ B ⌊a⌋
    · rw [prune_of_good hg ha, prune_of_good hg htc]
      refine (hLip a t).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hΛ
    · rw [prune_of_bad hg ha, prune_of_bad hg htc, sub_zero, abs_zero]
      exact mul_nonneg hΛ (by linarith)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
  calc _ ≤ Λ * (b - a) * (b - a) := this
    _ = Λ * (b - a) ^ 2 := by ring

/-- **Riemann error on any cell**: `|V(a)(b-a) - ∫_a^b V| ≤ 2M(b-a)`. -/
lemma riemann_jump (hM : ∀ y, |V₀ y| ≤ M) {a b : ℝ} (hab : a ≤ b) :
    |prune V₀ B a * (b - a) - ∫ t in a..b, prune V₀ B t| ≤ 2 * M * (b - a) := by
  have h1 : |prune V₀ B a * (b - a)| ≤ M * (b - a) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ b - a)]
    exact mul_le_mul_of_nonneg_right (abs_prune_le hM a) (by linarith)
  have h2 : |∫ t in a..b, prune V₀ B t| ≤ M * (b - a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
      (f := prune V₀ B) (fun t _ => by rw [Real.norm_eq_abs]; exact abs_prune_le hM t)
    rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
  calc _ ≤ |prune V₀ B a * (b - a)| + |∫ t in a..b, prune V₀ B t| := abs_sub _ _
    _ ≤ M * (b - a) + M * (b - a) := add_le_add h1 h2
    _ = 2 * M * (b - a) := by ring

/-- **`V = V̄ + g'` integrated over an interval**: `g(b) - g(a) = ∫_a^b V - ∫_a^b V̄`. -/
lemma corrPot_sub {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) (a b : ℝ) :
    corrPot V b - corrPot V a = (∫ t in a..b, V t) - ∫ u in a..b, avgPot V u := by
  have hii := intervalIntegrable_of_locallyIntegrable hV
  set F : ℝ → ℝ := fun u => ∫ t in (0:ℝ)..u, V t with hFdef
  have hFc : Continuous F := continuous_primitive' hV
  have hFi : ∀ a b, IntervalIntegrable F volume a b := fun a b => hFc.intervalIntegrable a b
  have hav : ∀ u, avgPot V u = F (u + 1) - F u := fun u => avgPot_eq hV u
  have hco : ∀ y, corrPot V y = F y - ((∫ u in (0:ℝ)..y + 1, F u) - ∫ u in (0:ℝ)..y, F u) :=
    fun y => corrPot_eq hV y
  have h1 : ∫ t in a..b, V t = F b - F a :=
    (intervalIntegral.integral_interval_sub_left (hii 0 b) (hii 0 a)).symm
  have hF1 : IntervalIntegrable (fun u => F (u + 1)) volume a b :=
    (hFc.comp (continuous_id.add continuous_const)).intervalIntegrable a b
  have h2 : ∫ u in a..b, avgPot V u =
      ((∫ u in (0:ℝ)..b + 1, F u) - ∫ u in (0:ℝ)..a + 1, F u) -
        ((∫ u in (0:ℝ)..b, F u) - ∫ u in (0:ℝ)..a, F u) := by
    simp_rw [hav]
    rw [intervalIntegral.integral_sub hF1 (hFi a b), intervalIntegral.integral_comp_add_right F 1,
      intervalIntegral.integral_interval_sub_left (hFi 0 (b + 1)) (hFi 0 (a + 1)),
      intervalIntegral.integral_interval_sub_left (hFi 0 b) (hFi 0 a)]
  rw [hco, hco, h1, h2]
  ring

lemma abs_integral_avgPot_le {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hB : PrunedBound V B) {a b : ℝ} (hab : a ≤ b) :
    |∫ u in a..b, avgPot V u| ≤ 2 * B * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 2 * B)
    (f := avgPot V) (fun u _ => by rw [Real.norm_eq_abs]; exact abs_avgPot_le hV hB u)
  rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this

/-! ### The lattice pieces -/

/-- The corrector at the sites, `g(y_l)`. -/
def Gs (V : ℝ → ℝ) (l : ℕ) : ℝ := corrPot V (ys l)

/-- The smooth part of a cell, `∫_{y_l}^{y_{l+1}} V̄`. -/
def Js (V : ℝ → ℝ) (l : ℕ) : ℝ := ∫ u in ys l..ys (l + 1), avgPot V u

/-- The Riemann error of a cell, `V(y_l) Δ_l - ∫_{y_l}^{y_{l+1}} V`. -/
def rs (V : ℝ → ℝ) (l : ℕ) : ℝ := V (ys l) * dy l - ∫ t in ys l..ys (l + 1), V t

/-- The weighted Riemann error on cells containing an integer (the jump cells). -/
def eErr (L : ℕ) (V : ℝ → ℝ) (l : ℕ) : ℝ :=
  if (⌊ys l⌋ : ℝ) + 1 ≤ ys (l + 1) then cw L l * rs V l else 0

/-- The weighted Riemann error on the other cells. -/
def sErr (L : ℕ) (V : ℝ → ℝ) (l : ℕ) : ℝ :=
  if (⌊ys l⌋ : ℝ) + 1 ≤ ys (l + 1) then 0 else cw L l * rs V l

/-- The error of the weight, `(kap - c_l Δ_l) V(y_l)`. -/
def qErr (L : ℕ) (V : ℝ → ℝ) (l : ℕ) : ℝ := (kap L l - cw L l * dy l) * V (ys l)

/-- The window length `w = ⌈ℓ²⌉`. -/
def win (L : ℕ) : ℕ := ⌈ell L ^ 2⌉₊

/-- The jump errors, shifted to start at the first near site `L/4`. -/
def eS (L : ℕ) (V : ℝ → ℝ) (k : ℕ) : ℝ := eErr L V (L / 4 + k)

/-- The lattice corrector: `0` at the deep sites, `c_l g(y_l) - c_{i₀} g(y_{i₀}) + h_{l-i₀}`
at the near sites (`i₀ = L/4`, `h` the window primitive of the jump errors). -/
def gP (L : ℕ) (V : ℝ → ℝ) (l : ℕ) : ℝ :=
  if l ≤ L / 4 then 0 else
    cw L l * Gs V l - cw L (L / 4) * Gs V (L / 4) + windowPrim (eS L V) (win L) (l - L / 4)

/-- The bounded part `Ū = U - ∇g`. -/
def UbarP (L : ℕ) (V : ℝ → ℝ) (l : ℕ) : ℝ := latticePot L V l - (gP L V (l + 1) - gP L V l)

lemma latticePot_eq (L : ℕ) (V : ℝ → ℝ) (l : ℕ) : latticePot L V l = kap L l * V (ys l) := rfl

lemma gP_of_ge {L : ℕ} (V : ℝ → ℝ) {l : ℕ} (hl : L / 4 ≤ l) :
    gP L V l = cw L l * Gs V l - cw L (L / 4) * Gs V (L / 4) +
      windowPrim (eS L V) (win L) (l - L / 4) := by
  unfold gP
  split_ifs with h
  · have : l = L / 4 := le_antisymm h hl
    subst this
    simp [windowPrim]
  · rfl

/-- **The near-site identity**: `Ū_l = c_l ∫_{cell} V̄ - (c_{l+1} - c_l) g(y_{l+1}) + s_l + q_l + ē`. -/
lemma UbarP_near {L : ℕ} {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {l : ℕ}
    (hl : L / 4 ≤ l) :
    UbarP L V l = cw L l * Js V l - (cw L (l + 1) - cw L l) * Gs V (l + 1) + sErr L V l +
      qErr L V l + windowAvg (eS L V) (win L) (l - L / 4) := by
  have hFTC : Gs V (l + 1) - Gs V l = (∫ t in ys l..ys (l + 1), V t) - Js V l :=
    corrPot_sub hV _ _
  have hsplit : cw L l * rs V l = sErr L V l + eErr L V l := by
    unfold sErr eErr
    split_ifs <;> ring
  have he : eErr L V l = windowAvg (eS L V) (win L) (l - L / 4) +
      (windowPrim (eS L V) (win L) (l - L / 4 + 1) - windowPrim (eS L V) (win L) (l - L / 4)) := by
    have h := windowPrim_succ (eS L V) (win L) (l - L / 4)
    have h' : eS L V (l - L / 4) = eErr L V l := by
      unfold eS
      congr 1
      omega
    rw [h'] at h
    exact h
  have hg1 := gP_of_ge V (show L / 4 ≤ l + 1 by omega)
  have hg0 := gP_of_ge V hl
  rw [show l + 1 - L / 4 = l - L / 4 + 1 by omega] at hg1
  unfold UbarP
  rw [latticePot_eq, hg1, hg0]
  unfold rs at hsplit
  unfold qErr
  linear_combination hsplit + he - (cw L l) * hFTC

/-! ### Bounds on the pieces -/

lemma abs_Js_le {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) (hB : PrunedBound V B) (l : ℕ) :
    |Js V l| ≤ 2 * B * dy l :=
  abs_integral_avgPot_le hV hB (ys_le_succ l)

lemma abs_sErr_le {V : ℝ → ℝ} (hV : CellPot V B M Λ)
    {L l : ℕ} (hℓ : 2 ≤ ell L) (hf : (L:ℝ) ≤ 4 * ((l:ℝ) + 1)) (hΛL : 6 * Λ ≤ ell L ^ 2) :
    |sErr L V l| ≤ 1 := by
  unfold sErr
  split_ifs with hj
  · simp
  · have hb : ys (l + 1) < ⌊ys l⌋ + 1 := not_le.mp hj
    have hr' : |rs V l| ≤ Λ * dy l ^ 2 :=
      riemann_nonjump_cell hV (ys_le_succ l) hb
    have hΛ := hV.lip_nonneg
    have hd := dy_nonneg l
    have hcd := cw_dy_le_kap L l
    have hk := kap_le_three hf
    have hdf := dy_le_far (by linarith) hf
    have hc := cw_nonneg L l
    have hℓ2 : 0 < ell L ^ 2 := by positivity
    rw [abs_mul, abs_of_nonneg hc]
    calc cw L l * |rs V l| ≤ cw L l * (Λ * dy l ^ 2) :=
          mul_le_mul_of_nonneg_left hr' hc
      _ = (cw L l * dy l) * (Λ * dy l) := by ring
      _ ≤ 3 * (Λ * (2 / ell L ^ 2)) :=
          mul_le_mul (hcd.trans hk) (mul_le_mul_of_nonneg_left hdf hΛ) (mul_nonneg hΛ hd)
            (by norm_num)
      _ = 6 * Λ / ell L ^ 2 := by ring
      _ ≤ 1 := by rw [div_le_one hℓ2]; exact hΛL

lemma abs_qErr_le {V : ℝ → ℝ} (hV' : CellPot V B M Λ) {L l : ℕ} (hℓ : 2 ≤ ell L)
    (hf : (L:ℝ) ≤ 4 * ((l:ℝ) + 1)) (hML : 120 * M ≤ ell L ^ 2) :
    |qErr L V l| ≤ 1 := by
  obtain ⟨h0, h1⟩ := one_sub_pw_dy l
  have hk := kap_le_three hf
  have hk0 := kap_nonneg L l
  have hV := hV'.bdd (ys l)
  have hM0 : 0 ≤ M := hV'.M_nonneg
  have hq : kap L l - cw L l * dy l = kap L l * (1 - pw l ^ 2 * dy l) := by
    rw [cw_eq_kap]
    ring
  have h6 : pw (l + 1) ^ 6 = (l:ℝ) + 2 := by
    rw [pw_pow_six]
    push_cast
    ring
  set X := 1 - pw l ^ 2 * dy l
  have hX : X * ell L ^ 6 ≤ 4 := by
    rw [ell_pow_six]
    have : X * (L:ℝ) ≤ X * (4 * ((l:ℝ) + 2)) := mul_le_mul_of_nonneg_left (by linarith) h0
    rw [h6] at h1
    linarith
  have hℓ6 : ell L ^ 2 ≤ ell L ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hℓpos : 0 < ell L ^ 6 := by positivity
  unfold qErr
  rw [hq, abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_nonneg h0]
  have h2 : kap L l * X * |V (ys l)| ≤ 3 * X * M :=
    mul_le_mul (mul_le_mul_of_nonneg_right hk h0) hV (abs_nonneg _) (mul_nonneg (by norm_num) h0)
  have h3 : 3 * X * M * ell L ^ 6 ≤ 1 * ell L ^ 6 := by
    have := mul_le_mul_of_nonneg_left hX (by linarith : 0 ≤ 3 * M)
    linarith
  have h4 : 3 * X * M ≤ 1 := le_of_mul_le_mul_right h3 hℓpos
  linarith

/-- On a jump cell the weighted error is `≤ 6M`, and the floor of `y` increases there. -/
lemma abs_eErr_le {V : ℝ → ℝ} (hV : CellPot V B M Λ) {L l : ℕ} (hf : (L:ℝ) ≤ 4 * ((l:ℝ) + 1)) :
    |eErr L V l| ≤ 6 * M * ((⌊ys (l + 1)⌋ : ℝ) - ⌊ys l⌋) := by
  have hM0 : 0 ≤ M := hV.M_nonneg
  have hmono : (⌊ys l⌋ : ℝ) ≤ ⌊ys (l + 1)⌋ := by exact_mod_cast Int.floor_mono (ys_le_succ l)
  unfold eErr
  split_ifs with hj
  · have hfl : (⌊ys l⌋ : ℝ) + 1 ≤ ⌊ys (l + 1)⌋ := by
      have : ⌊ys l⌋ + 1 ≤ ⌊ys (l + 1)⌋ := Int.le_floor.mpr (by push_cast; exact hj)
      exact_mod_cast this
    have hr : |rs V l| ≤ 2 * M * dy l := riemann_jump_cell hV (ys_le_succ l)
    have hc := cw_nonneg L l
    have hcd := (cw_dy_le_kap L l).trans (kap_le_three hf)
    rw [abs_mul, abs_of_nonneg hc]
    calc cw L l * |rs V l| ≤ cw L l * (2 * M * dy l) :=
          mul_le_mul_of_nonneg_left hr hc
      _ = 2 * M * (cw L l * dy l) := by ring
      _ ≤ 2 * M * 3 := mul_le_mul_of_nonneg_left hcd (by linarith)
      _ = 6 * M * 1 := by ring
      _ ≤ 6 * M * ((⌊ys (l + 1)⌋ : ℝ) - ⌊ys l⌋) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · rw [abs_zero]
    exact mul_nonneg (by linarith) (by linarith)

lemma win_pos {L : ℕ} (hℓ : 2 ≤ ell L) : 0 < win L := Nat.ceil_pos.mpr (by positivity)

lemma ell_sq_le_win (L : ℕ) : ell L ^ 2 ≤ win L := Nat.le_ceil _

lemma win_le {L : ℕ} (hℓ : 2 ≤ ell L) : (win L : ℝ) ≤ 2 * ell L ^ 2 := by
  have h := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ ell L ^ 2)
  have : (4:ℝ) ≤ ell L ^ 2 := by nlinarith
  unfold win
  linarith

/-- **Few jumps per window**: every window sum of the shifted jump errors over at most `w`
consecutive near sites is at most `30M` (at most five cells of a window contain an integer). -/
lemma window_sum_le {V : ℝ → ℝ} (hV : CellPot V B M Λ) {L : ℕ} (hℓ : 2 ≤ ell L) (a s : ℕ)
    (hs : s ≤ win L) :
    |∑ k ∈ Finset.range s, eS L V (a + k)| ≤ 30 * M := by
  have hM0 : 0 ≤ M := hV.M_nonneg
  set m := L / 4 + a with hm
  have hfar : ∀ k, (L:ℝ) ≤ 4 * (((m + k : ℕ) : ℝ) + 1) := fun k => far_of_ge (by omega)
  have h1 : ∀ k, eS L V (a + k) = eErr L V (m + k) := fun k => by
    unfold eS
    congr 1
    omega
  simp_rw [h1]
  have htel : ∑ k ∈ Finset.range s, ((⌊ys (m + k + 1)⌋ : ℝ) - ⌊ys (m + k)⌋) =
      (⌊ys (m + s)⌋ : ℝ) - ⌊ys m⌋ := by
    have := Finset.sum_range_sub (fun k => (⌊ys (m + k)⌋ : ℝ)) s
    simp only [add_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [add_assoc]
  have hfl : (⌊ys (m + s)⌋ : ℝ) - ⌊ys m⌋ ≤ ys (m + s) - ys m + 1 := by
    have := Int.floor_le (ys (m + s))
    have := Int.lt_floor_add_one (ys m)
    linarith
  have hℓ2 : 0 < ell L ^ 2 := by positivity
  have hys : ys (m + s) - ys m ≤ 4 := by
    rw [ys_add_sub]
    calc ∑ k ∈ Finset.range s, dy (m + k) ≤ ∑ k ∈ Finset.range s, 2 / ell L ^ 2 :=
          Finset.sum_le_sum fun k _ => dy_le_far (by linarith) (hfar k)
      _ = (s : ℝ) * (2 / ell L ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * ell L ^ 2) * (2 / ell L ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (Nat.cast_le.mpr hs).trans (win_le hℓ)
      _ = 4 := by field_simp; ring
  calc |∑ k ∈ Finset.range s, eErr L V (m + k)|
      ≤ ∑ k ∈ Finset.range s, |eErr L V (m + k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range s, 6 * M * ((⌊ys (m + k + 1)⌋ : ℝ) - ⌊ys (m + k)⌋) :=
        Finset.sum_le_sum fun k _ => abs_eErr_le hV (hfar k)
    _ = 6 * M * ((⌊ys (m + s)⌋ : ℝ) - ⌊ys m⌋) := by rw [← Finset.mul_sum, htel]
    _ ≤ 6 * M * (4 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = 30 * M := by ring

/-- **The bounded part at the near sites**: `|Ū_l| ≤ 8B + 3`. -/
lemma abs_UbarP_near {V : ℝ → ℝ} (hV : CellPot V B M Λ) {L l : ℕ} (hℓ : 2 ≤ ell L)
    (hML : 120 * M ≤ ell L ^ 2) (hΛL : 6 * Λ ≤ ell L ^ 2)
    (havg : ∀ i, |windowAvg (eS L V) (win L) i| ≤ 1) (hl : L / 4 ≤ l) :
    |UbarP L V l| ≤ 8 * B + 3 := by
  have hVi := hV.locInt
  have hPB := hV.pruned
  have hB : 0 ≤ B := hV.pruned.nonneg
  have hf := far_of_ge hl
  rw [UbarP_near hVi hl]
  have t1 : |cw L l * Js V l| ≤ 6 * B := by
    have hJ := abs_Js_le hVi hPB l
    have hc := cw_nonneg L l
    have hcd := (cw_dy_le_kap L l).trans (kap_le_three hf)
    rw [abs_mul, abs_of_nonneg hc]
    calc cw L l * |Js V l| ≤ cw L l * (2 * B * dy l) :=
          mul_le_mul_of_nonneg_left hJ hc
      _ = 2 * B * (cw L l * dy l) := by ring
      _ ≤ 2 * B * 3 := mul_le_mul_of_nonneg_left hcd (by linarith)
      _ = 6 * B := by ring
  have t2 : |(cw L (l + 1) - cw L l) * Gs V (l + 1)| ≤ 2 * B := by
    obtain ⟨h0, h1⟩ := cw_succ_sub_le hℓ hf
    have hG : |Gs V (l + 1)| ≤ 2 * B := abs_corrPot_le hVi hPB _
    rw [abs_mul, abs_of_nonneg h0]
    calc _ ≤ 1 * (2 * B) := mul_le_mul h1 hG (abs_nonneg _) (by norm_num)
      _ = 2 * B := one_mul _
  have t3 := abs_sErr_le hV hℓ hf hΛL
  have t4 := abs_qErr_le hV hℓ hf hML
  have t5 := havg (l - L / 4)
  rw [abs_le] at t1 t2 t3 t4 t5 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]

/-- **The bounded part at the deep sites**: `Ū_l = U_l` and `|U_l| ≤ W_l/16`. -/
lemma abs_UbarP_deep {V : ℝ → ℝ} (hV' : CellPot V B M Λ) {L : ℕ} (i : Fin L) (hℓ : 2 ≤ ell L)
    (hML : 120 * M ≤ ell L ^ 2) (hi : (i:ℕ) < L / 4) :
    |UbarP L V i| ≤ paperPot L i / 16 := by
  have hg1 : gP L V ((i:ℕ) + 1) = 0 := by
    unfold gP
    rw [ite_eq_left (by omega)]
  have hg0 : gP L V (i:ℕ) = 0 := by
    unfold gP
    rw [ite_eq_left (by omega)]
  unfold UbarP
  rw [hg1, hg0, sub_zero, sub_zero, latticePot_eq, abs_mul, abs_of_nonneg (kap_nonneg _ _)]
  have hW := paperPot_deep i (deep_of_lt hi)
  have hk := kap_le_sqrt_two_ell L i
  have hV := hV'.bdd (ys i)
  have hM0 : 0 ≤ M := hV'.M_nonneg
  have he := ell_nonneg L
  have h1 : kap L i * |V (ys i)| ≤ 3 / 2 * ell L * M := by
    calc _ ≤ (√2 * ell L) * M :=
          mul_le_mul hk hV (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) he)
      _ ≤ 3 / 2 * ell L * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sqrt_two_le he) hM0
  have h2 : 3 / 2 * ell L * M ≤ ell L ^ 4 / 16 := by
    have hℓ3 : ell L ^ 2 ≤ ell L ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h24 : 24 * M ≤ ell L ^ 3 := by linarith
    have := mul_le_mul_of_nonneg_left h24 he
    have e : ell L * ell L ^ 3 = ell L ^ 4 := by ring
    linarith
  linarith

/-- **The corrector bound**: `g_{j+1}² ≤ b_j (576 B² + 1 + min(W_j, W_{j+1})/32)`. -/
lemma gP_sq_le {V : ℝ → ℝ} (hV : CellPot V B M Λ) {L : ℕ}
    (hℓ : 2 ≤ ell L) (hML : 120 * M ≤ ell L ^ 2) {j : ℕ} (hj : j < L)
    (hprim : ∀ i, |windowPrim (eS L V) (win L) i| ≤ 60 * M) :
    gP L V (j + 1) ^ 2 ≤ paperBond L j *
      ((576 * B ^ 2 + 1) + min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)) / 32) := by
  have hmin : 0 ≤ min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)) :=
    le_min (extZ_paperPot_nonneg _ _) (extZ_paperPot_nonneg _ _)
  have hbond := paperBond_pos L (by omega) j
  have hfac0 : 0 ≤ (576 * B ^ 2 + 1) + min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)) / 32 :=
    by positivity
  by_cases hd : j + 1 ≤ L / 4
  · have : gP L V (j + 1) = 0 := by
      unfold gP
      rw [ite_eq_left hd]
    rw [this]
    norm_num
    exact mul_nonneg hbond.le hfac0
  · have hl : L / 4 ≤ j := by omega
    have hf := far_of_ge hl
    have hVi := hV.locInt
    have hPB := hV.pruned
    have hB : 0 ≤ B := hV.pruned.nonneg
    have hM0 : 0 ≤ M := hV.M_nonneg
    rw [gP_of_ge _ (by omega : L / 4 ≤ j + 1)]
    have hL1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have hjL : (j:ℝ) + 1 ≤ L := by exact_mod_cast (show j + 1 ≤ L by omega)
    have hc1 : cw L (j + 1) ≤ 3 * ell L ^ 2 := cw_le (by push_cast; linarith)
    have hc0 : cw L (L / 4) ≤ 3 * ell L ^ 2 := by
      apply cw_le
      have : ((L / 4 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.div_le_self L 4
      linarith
    have hG1 : |Gs V (j + 1)| ≤ 2 * B := abs_corrPot_le hVi hPB _
    have hG0 : |Gs V (L / 4)| ≤ 2 * B := abs_corrPot_le hVi hPB _
    have hh := hprim (j + 1 - L / 4)
    have hℓ2 : 0 ≤ 3 * ell L ^ 2 := by positivity
    have e1 : |cw L (j + 1) * Gs V (j + 1)| ≤ 3 * ell L ^ 2 * (2 * B) := by
      rw [abs_mul, abs_of_nonneg (cw_nonneg _ _)]
      exact mul_le_mul hc1 hG1 (abs_nonneg _) hℓ2
    have e0 : |cw L (L / 4) * Gs V (L / 4)| ≤ 3 * ell L ^ 2 * (2 * B) := by
      rw [abs_mul, abs_of_nonneg (cw_nonneg _ _)]
      exact mul_le_mul hc0 hG0 (abs_nonneg _) hℓ2
    set g := cw L (j + 1) * Gs V (j + 1) - cw L (L / 4) * Gs V (L / 4) +
      windowPrim (eS L V) (win L) (j + 1 - L / 4)
    have hg : |g| ≤ 12 * ell L ^ 2 * B + 60 * M := by
      rw [abs_le] at e1 e0 hh ⊢
      constructor <;> linarith [e1.1, e1.2, e0.1, e0.2, hh.1, hh.2]
    have hsq : g ^ 2 ≤ (12 * ell L ^ 2 * B + 60 * M) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hg 2
    have h2 : (12 * ell L ^ 2 * B + 60 * M) ^ 2 ≤ 288 * ell L ^ 4 * B ^ 2 + 7200 * M ^ 2 := by
      nlinarith [sq_nonneg (12 * ell L ^ 2 * B - 60 * M)]
    have h3 : 14400 * M ^ 2 ≤ ell L ^ 4 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ 120 * M) hML 2
      nlinarith
    have hb := paperBond_far hf
    have hfac : 576 * B ^ 2 + 1 ≤
        (576 * B ^ 2 + 1) + min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)) / 32 := by
      linarith
    calc g ^ 2 ≤ 288 * ell L ^ 4 * B ^ 2 + 7200 * M ^ 2 := hsq.trans h2
      _ ≤ ell L ^ 4 / 2 * (576 * B ^ 2 + 1) := by nlinarith
      _ ≤ paperBond L j * (576 * B ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac hbond.le

end LatticePrune

open LatticePrune in
/-- **The lattice decomposition of a cell potential** (`V = V̄ + g'` on the lattice, plus the
window decomposition of the jump errors): for `V` a cell potential (`CellPot V B M Λ`) and `L`
large (`L ≥ 64`, `120 M ≤ L^{1/3}`, `6Λ ≤ L^{1/3}`), the site potential
`U_l = √2 (L/(l+1))^{1/6} V(y_{l+1})` is `Ū + ∇g` with `g_0 = 0`, `|Ū_i| ≤ 8B + 3 + W_i/16` and
`g_{j+1}² ≤ b_j (576 B² + 1 + min(W_j, W_{j+1})/32)`. -/
theorem latticePot_decomp_cell (L : ℕ) (hL : 64 ≤ L) {V : ℝ → ℝ} {M Λ B : ℝ}
    (hV : CellPot V B M Λ) (hML : 120 * M ≤ (L : ℝ) ^ ((1:ℝ) / 3))
    (hΛL : 6 * Λ ≤ (L : ℝ) ^ ((1:ℝ) / 3)) :
    ∃ (Ubar : Fin L → ℝ) (g : ℕ → ℝ), g 0 = 0 ∧
      (∀ i : Fin L, latticePot L V i = Ubar i + (g (i + 1) - g i)) ∧
      (∀ i, |Ubar i| ≤ (8 * B + 3) + paperPot L i / 16) ∧
      ∀ j < L, g (j + 1) ^ 2 ≤ paperBond L j *
        ((576 * B ^ 2 + 1) + min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)) / 32) := by
  have hℓ : 2 ≤ ell L := by
    apply le_of_pow_six_le (ell_nonneg L)
    rw [ell_pow_six]
    have : ((64 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    norm_num at this ⊢
    exact this
  have hML' : 120 * M ≤ ell L ^ 2 := by rw [← rpow_third_eq]; exact hML
  have hΛL' : 6 * Λ ≤ ell L ^ 2 := by rw [← rpow_third_eq]; exact hΛL
  have hM0 : 0 ≤ M := hV.M_nonneg
  have hB : 0 ≤ B := hV.pruned.nonneg
  have hw := win_pos hℓ
  obtain ⟨havg, -, hprim⟩ := windowPrim_bound (eS L V) hw (S := 30 * M)
    (fun a s hs => window_sum_le hV hℓ a s hs)
  have hℓ2 : 0 < ell L ^ 2 := by positivity
  have havg1 : ∀ i, |windowAvg (eS L V) (win L) i| ≤ 1 := by
    intro i
    refine (havg i).trans ?_
    calc 30 * M / (win L : ℝ) ≤ 30 * M / ell L ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) hℓ2 (ell_sq_le_win L)
      _ ≤ 1 := by rw [div_le_one hℓ2]; linarith
  have hprim' : ∀ i, |windowPrim (eS L V) (win L) i| ≤ 60 * M := by
    intro i
    have := hprim i
    linarith
  refine ⟨fun i => UbarP L V i, gP L V, ?_, ?_, ?_, ?_⟩
  · unfold gP
    rw [ite_eq_left (Nat.zero_le _)]
  · intro i
    simp only [UbarP]
    ring
  · intro i
    have hW := paperPot_nonneg L i
    by_cases hi : (i:ℕ) < L / 4
    · have := abs_UbarP_deep hV i hℓ hML' hi
      simp only
      linarith
    · have := abs_UbarP_near hV hℓ hML' hΛL' havg1 (not_lt.mp hi)
      simp only
      linarith
  · intro j hj
    exact gP_sq_le hV hℓ hML' hj hprim'

/-- The pruned potential of a continuous, bounded, Lipschitz `V₀` is a cell potential. -/
lemma LatticePrune.cellPot_prune {V₀ : ℝ → ℝ} {M Λ B : ℝ} (hV₀ : Continuous V₀)
    (hM : ∀ y, |V₀ y| ≤ M) (hLip : ∀ x y, |V₀ x - V₀ y| ≤ Λ * |x - y|) (hB : 0 ≤ B) :
    LatticePrune.CellPot (prune V₀ B) B M Λ where
  locInt := locallyIntegrable_prune hV₀.locallyIntegrable B
  pruned := prunedBound_prune hV₀.locallyIntegrable hB
  bdd := LatticePrune.abs_prune_le hM
  lip := fun a t h => by
    have ha : a ∈ Set.Ico (⌊a⌋ : ℝ) (⌊a⌋ + 1) := ⟨Int.floor_le a, Int.lt_floor_add_one a⟩
    have ht : t ∈ Set.Ico (⌊a⌋ : ℝ) (⌊a⌋ + 1) := by
      rw [h]; exact ⟨Int.floor_le t, Int.lt_floor_add_one t⟩
    by_cases hg : GoodCell V₀ B ⌊a⌋
    · rw [prune_of_good hg ha, prune_of_good hg ht]
      exact hLip a t
    · rw [prune_of_bad hg ha, prune_of_bad hg ht, sub_zero, abs_zero]
      exact mul_nonneg (LatticePrune.lip_nonneg hLip) (abs_nonneg _)
  lip_nonneg := LatticePrune.lip_nonneg hLip

/-- **The lattice decomposition of the pruned potential** (the case `V = prune V₀ B` of
`latticePot_decomp_cell`). -/
theorem latticePot_decomp (L : ℕ) (hL : 64 ≤ L) {V₀ : ℝ → ℝ} (hV₀ : Continuous V₀)
    {M Λ B : ℝ} (hM : ∀ y, |V₀ y| ≤ M) (hLip : ∀ x y, |V₀ x - V₀ y| ≤ Λ * |x - y|)
    (hB : 0 ≤ B) (hML : 120 * M ≤ (L : ℝ) ^ ((1:ℝ) / 3))
    (hΛL : 6 * Λ ≤ (L : ℝ) ^ ((1:ℝ) / 3)) :
    ∃ (Ubar : Fin L → ℝ) (g : ℕ → ℝ), g 0 = 0 ∧
      (∀ i : Fin L, latticePot L (prune V₀ B) i = Ubar i + (g (i + 1) - g i)) ∧
      (∀ i, |Ubar i| ≤ (8 * B + 3) + paperPot L i / 16) ∧
      ∀ j < L, g (j + 1) ^ 2 ≤ paperBond L j *
        ((576 * B ^ 2 + 1) + min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)) / 32) :=
  latticePot_decomp_cell L hL (LatticePrune.cellPot_prune hV₀ hM hLip hB) hML hΛL

/-- **Input I1 for the paper's matrix with the pruned potential**: for `V₀` continuous,
bounded by `M` and `Λ`-Lipschitz, threshold `B ≥ 0`, and `L ≥ 64` with `120 M ≤ L^{1/3}`,
`6Λ ≤ L^{1/3}`, the thermal product `𝔷(z) = Π_a Tr e^{-t_a(H₀ + zU)}` of the paper's free edge
operator and the site potential `U_l = √2 (L/(l+1))^{1/6} V(y_{l+1})`, `V = prune V₀ B`, obeys
`|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ Π_a e^{t_a(2(8B+3) + 8(576B²+1))} Tr e^{-t_a H₀/2} · 2^{-m}`. -/
theorem cauchy_truncation_paper_pruned {n : ℕ} (L : ℕ) (hL : 64 ≤ L) {V₀ : ℝ → ℝ}
    (hV₀ : Continuous V₀) {M Λ B : ℝ} (hM : ∀ y, |V₀ y| ≤ M)
    (hLip : ∀ x y, |V₀ x - V₀ y| ≤ Λ * |x - y|) (hB : 0 ≤ B)
    (hML : 120 * M ≤ (L : ℝ) ^ ((1:ℝ) / 3)) (hΛL : 6 * Λ ≤ (L : ℝ) ^ ((1:ℝ) / 3))
    (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) (m : ℕ) :
    ‖thermalZ (paperEdgeOp L) (fun i : Fin L => latticePot L (prune V₀ B) i) t 1 -
        ∑ k ∈ Finset.range (m + 1), PrimeNoise.taylorCoeff
          (thermalZ (paperEdgeOp L) (fun i : Fin L => latticePot L (prune V₀ B) i) t) k‖ ≤
      (∏ a, Real.exp (t a * (2 * (8 * B + 3) + 8 * (576 * B ^ 2 + 1))) *
        trace (exp ((-(t a / 2)) • paperEdgeOp L))) / 2 ^ m := by
  obtain ⟨Ubar, g, hg0, hU, hB₁, hG⟩ := latticePot_decomp L hL hV₀ hM hLip hB hML hΛL
  exact cauchy_truncation_paper L (by omega) _ Ubar g hg0 hU hB₁ (by positivity) hG t ht m

/-! ### Finite cosine sums (the prime potential before pruning) -/

/-- A finite cosine sum `V₀(y) = Σ_{p∈S} α_p cos(ω_p y)` is continuous, bounded by `Σ|α_p|`, and
Lipschitz with constant `Σ|α_p||ω_p|`. -/
lemma cosineSum_bounds (S : Finset ℕ) (α ω : ℕ → ℝ) :
    Continuous (fun y => ∑ p ∈ S, α p * Real.cos (ω p * y)) ∧
    (∀ y, |∑ p ∈ S, α p * Real.cos (ω p * y)| ≤ ∑ p ∈ S, |α p|) ∧
    ∀ x y, |(∑ p ∈ S, α p * Real.cos (ω p * x)) - ∑ p ∈ S, α p * Real.cos (ω p * y)| ≤
      (∑ p ∈ S, |α p| * |ω p|) * |x - y| := by
  refine ⟨by fun_prop, fun y => ?_, fun x y => ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul]
    calc |α p| * |Real.cos (ω p * y)| ≤ |α p| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |α p| := mul_one _
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [← mul_sub, abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc |Real.cos (ω p * x) - Real.cos (ω p * y)| ≤ |ω p * x - ω p * y| :=
          Real.abs_cos_sub_cos_le _ _
      _ = |ω p| * |x - y| := by rw [← mul_sub, abs_mul]

/-- **Input I1 for a pruned finite cosine sum**: `cauchy_truncation_paper_pruned` for
`V₀(y) = Σ_{p∈S} α_p cos(ω_p y)`, with `M = Σ|α_p|` and `Λ = Σ|α_p||ω_p|`. -/
theorem cauchy_truncation_paper_cosine {n : ℕ} (L : ℕ) (hL : 64 ≤ L) (S : Finset ℕ)
    (α ω : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hML : 120 * ∑ p ∈ S, |α p| ≤ (L : ℝ) ^ ((1:ℝ) / 3))
    (hΛL : 6 * ∑ p ∈ S, |α p| * |ω p| ≤ (L : ℝ) ^ ((1:ℝ) / 3))
    (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) (m : ℕ) :
    ‖thermalZ (paperEdgeOp L) (fun i : Fin L =>
          latticePot L (prune (fun y => ∑ p ∈ S, α p * Real.cos (ω p * y)) B) i) t 1 -
        ∑ k ∈ Finset.range (m + 1), PrimeNoise.taylorCoeff
          (thermalZ (paperEdgeOp L) (fun i : Fin L =>
            latticePot L (prune (fun y => ∑ p ∈ S, α p * Real.cos (ω p * y)) B) i) t) k‖ ≤
      (∏ a, Real.exp (t a * (2 * (8 * B + 3) + 8 * (576 * B ^ 2 + 1))) *
        trace (exp ((-(t a / 2)) • paperEdgeOp L))) / 2 ^ m := by
  obtain ⟨hc, hb, hl⟩ := cosineSum_bounds S α ω
  exact cauchy_truncation_paper_pruned L hL hc hb hl hB hML hΛL t ht m

/-- **Input I1 for the pruned prime potential**: the paper's
`V₀(y) = Σ_{p∈S} α_p cos(ω_p y)` with `α_p = √(2Ω log p/(π p))` (`PrimeNoise.amp`) and
`ω_p = Ω log(p/Q)` (`PrimeNoise.omega`), for any finite set `S` of indices (the primes in
`(Q, eQ)`), pruned at threshold `B ≥ 0`. -/
theorem cauchy_truncation_paper_primes {n : ℕ} (L : ℕ) (hL : 64 ≤ L) (S : Finset ℕ)
    (Ω Q : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hML : 120 * ∑ p ∈ S, PrimeNoise.amp Ω p ≤ (L : ℝ) ^ ((1:ℝ) / 3))
    (hΛL : 6 * ∑ p ∈ S, PrimeNoise.amp Ω p * |PrimeNoise.omega Ω Q p| ≤
      (L : ℝ) ^ ((1:ℝ) / 3))
    (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) (m : ℕ) :
    ‖thermalZ (paperEdgeOp L) (fun i : Fin L => latticePot L
          (prune (fun y => ∑ p ∈ S, PrimeNoise.amp Ω p *
            Real.cos (PrimeNoise.omega Ω Q p * y)) B) i) t 1 -
        ∑ k ∈ Finset.range (m + 1), PrimeNoise.taylorCoeff
          (thermalZ (paperEdgeOp L) (fun i : Fin L => latticePot L
            (prune (fun y => ∑ p ∈ S, PrimeNoise.amp Ω p *
              Real.cos (PrimeNoise.omega Ω Q p * y)) B) i) t) k‖ ≤
      (∏ a, Real.exp (t a * (2 * (8 * B + 3) + 8 * (576 * B ^ 2 + 1))) *
        trace (exp ((-(t a / 2)) • paperEdgeOp L))) / 2 ^ m := by
  have habs : ∀ p, |PrimeNoise.amp Ω p| = PrimeNoise.amp Ω p :=
    fun p => abs_of_nonneg (Real.sqrt_nonneg _)
  refine cauchy_truncation_paper_cosine L hL S _ _ hB ?_ ?_ t ht m
  · simp_rw [habs]
    exact hML
  · simp_rw [habs]
    exact hΛL

end

end MellinAveraging.WhiteNoiseLimit

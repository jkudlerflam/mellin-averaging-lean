import Mathlib
import MellinAveraging.BandWhite.FreeKernelLoop
import MellinAveraging.WhiteNoiseLimit.Decoupling

/-!
# Deep sites: the free loop second moment is exponentially small (`PROOF.md` §6.3)

For a site `i` at depth `≥ d` (`i + d ≤ L - 1`) the single-loop second moment satisfies
`loopG L t m i ≤ C t² (e^{-c t d L^{-1/3}} + L² e^{-c d²/(t L^{2/3})})`, uniformly in `m ≥ 1`.

Proof (`a = L^{2/3}`, `B = tridiag(0, h) ≥ 0`, `H₀ = 2a - B`, so `e^{-sH₀} = e^{-2as} e^{sB}`):

* each factor of the two-point formula `loopG_eq_kernel` lies in `[0,1]` and one of the two
  times is `≥ t/2`, so `loopG ≤ t² sup_{s ∈ [t/2,t]} e^{-sH₀}(i,i)` (`deep_loopG_le_of`);
* on the deep set `S = {x : x + e < L}` (`e = ⌈d/2⌉`) the potential is `≥ w = e L^{-1/3}`, so the
  restriction `B_S` has row sums `≤ 2a - w` (`deepBS_rowSum_le`);
* discrete Duhamel `B^k - B_S^k = Σ_r B^r (B - B_S) B_S^{k-1-r}`: only the bond crossing the cut
  `c = L - e` contributes (`deep_term_le`), and `B^r(i,c) ≤ 2(2a cosh ξ)^r e^{-ξ(c-i)}` by the
  `2a cosh ξ`-subharmonic potential `cosh(ξ(x - i))` (`deep_pow_apply_le`);
* summing the exponential series: `e^{-sH₀}(i,i) ≤ e^{-sw} + 4as e^{1-ξδ+2as(cosh ξ-1)}`
  (`deep_exp_diag_le`), and the choice `ξ = min(1, d/(8ta))` (`deep_kernel_le`).
-/

open Finset Matrix NormedSpace Real
open MellinAveraging.WhiteNoiseLimit MellinAveraging.SAO

namespace MellinAveraging.BandWhite

noncomputable section

/-! ### The real exponential series -/

lemma deep_hasSum_rexp (x : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * x ^ n) (Real.exp x) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa [smul_eq_mul] using h

/-! ### Row sums and the subharmonic potential of the bond matrix -/

/-- Row sums of the bond matrix: `Σ_y B(x,y) ≤ 2a - W_x`. -/
lemma deep_rowSum_le (L : ℕ) (x : Fin L) :
    ∑ y, tridiag 0 (paperBond L) x y ≤ 2 * (L : ℝ) ^ ((2 : ℝ) / 3) - paperPot L x := by
  have h := tridiag_mulVec (paperBond L) (fun _ : Fin L => (1 : ℝ)) x
  have hsum : (tridiag 0 (paperBond L) *ᵥ fun _ : Fin L => (1 : ℝ)) x =
      ∑ y, tridiag 0 (paperBond L) x y := by
    simp [mulVec, dotProduct]
  have he : ∀ j, extZ (fun _ : Fin L => (1 : ℝ)) j ≤ 1 := by
    intro j; unfold extZ; split_ifs <;> norm_num
  have hpot : paperPot L x = 2 * (L : ℝ) ^ ((2 : ℝ) / 3) - paperBond L x -
      (if (x : ℕ) = 0 then 0 else paperBond L ((x : ℕ) - 1)) := by
    unfold paperPot; rw [rpow_one_sixth_mul_two_sqrt]
  rw [← hsum, h, hpot]
  have h1 := mul_le_mul_of_nonneg_left (he ((x : ℕ) + 1)) (paperBond_nonneg L x)
  split_ifs with h0
  · linarith
  · have h2 := mul_le_mul_of_nonneg_left (he ((x : ℕ) - 1)) (paperBond_nonneg L ((x : ℕ) - 1))
    linarith

/-- On the deep set the row sums are at most `2a - e L^{-1/3}`. -/
lemma deep_rowSum_le_deep (L e : ℕ) (x : Fin L) (hx : (x : ℕ) + e < L) :
    ∑ y, tridiag 0 (paperBond L) x y ≤
      2 * (L : ℝ) ^ ((2 : ℝ) / 3) - (e : ℝ) * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have h2 := deep_rowSum_le L x
  have h3 := paperPot_ge_depth L x
  have hν : (L : ℝ) ^ (-(1 : ℝ) / 3) = (L : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [neg_div]
  rw [hν] at h3
  have hν0 : 0 ≤ (L : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have hxe : (e : ℝ) ≤ (L : ℝ) - 1 - ((x : ℕ) : ℝ) := by
    have h' : (x : ℕ) + e + 1 ≤ L := by omega
    have h'' : ((x : ℕ) : ℝ) + e + 1 ≤ L := by exact_mod_cast h'
    linarith
  have h4 := mul_le_mul_of_nonneg_right hxe hν0
  linarith

lemma deep_extZ_cosh_le (L : ℕ) (ξ : ℝ) (i : Fin L) (j : ℕ) :
    extZ (fun x : Fin L => Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) j ≤
      Real.cosh (ξ * ((j : ℝ) - ((i : ℕ) : ℝ))) := by
  unfold extZ
  split_ifs with h
  · exact le_rfl
  · exact (Real.cosh_pos _).le

/-- `cosh(ξ(x - i))` is `2a cosh ξ`-subharmonic for the bond matrix. -/
lemma deep_mulVec_cosh_le (L : ℕ) (ξ : ℝ) (i w : Fin L) :
    ∑ x, tridiag 0 (paperBond L) w x * Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))) ≤
      2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ *
        Real.cosh (ξ * (((w : ℕ) : ℝ) - ((i : ℕ) : ℝ))) := by
  set a := (L : ℝ) ^ ((2 : ℝ) / 3) with ha
  have ha0 : 0 ≤ a := by positivity
  have hsum : (tridiag 0 (paperBond L) *ᵥ
      (fun x : Fin L => Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))))) w =
      ∑ x, tridiag 0 (paperBond L) w x * Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))) := by
    simp [mulVec, dotProduct]
  have hw := w.isLt
  rw [← hsum, tridiag_mulVec]
  have hb1 : paperBond L w ≤ a := paperBond_le (by omega)
  have hb0 := paperBond_nonneg L w
  have he1 := deep_extZ_cosh_le L ξ i ((w : ℕ) + 1)
  have hc1 : 0 ≤ Real.cosh (ξ * ((((w : ℕ) + 1 : ℕ) : ℝ) - ((i : ℕ) : ℝ))) :=
    (Real.cosh_pos _).le
  have t1 : paperBond L w * extZ (fun x : Fin L => Real.cosh (ξ * (((x : ℕ) : ℝ) -
      ((i : ℕ) : ℝ)))) ((w : ℕ) + 1) ≤
      a * Real.cosh (ξ * (((w : ℕ) : ℝ) + 1 - ((i : ℕ) : ℝ))) := by
    calc _ ≤ paperBond L w * Real.cosh (ξ * ((((w : ℕ) + 1 : ℕ) : ℝ) - ((i : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left he1 hb0
      _ ≤ a * Real.cosh (ξ * ((((w : ℕ) + 1 : ℕ) : ℝ) - ((i : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hb1 hc1
      _ = a * Real.cosh (ξ * (((w : ℕ) : ℝ) + 1 - ((i : ℕ) : ℝ))) := by push_cast; ring_nf
  have hid : a * Real.cosh (ξ * (((w : ℕ) : ℝ) + 1 - ((i : ℕ) : ℝ))) +
      a * Real.cosh (ξ * (((w : ℕ) : ℝ) - 1 - ((i : ℕ) : ℝ))) =
      2 * a * Real.cosh ξ * Real.cosh (ξ * (((w : ℕ) : ℝ) - ((i : ℕ) : ℝ))) := by
    rw [show ξ * (((w : ℕ) : ℝ) + 1 - ((i : ℕ) : ℝ)) =
        ξ * (((w : ℕ) : ℝ) - ((i : ℕ) : ℝ)) + ξ by ring,
      show ξ * (((w : ℕ) : ℝ) - 1 - ((i : ℕ) : ℝ)) =
        ξ * (((w : ℕ) : ℝ) - ((i : ℕ) : ℝ)) - ξ by ring, Real.cosh_add, Real.cosh_sub]
    ring
  have hcm : 0 ≤ a * Real.cosh (ξ * (((w : ℕ) : ℝ) - 1 - ((i : ℕ) : ℝ))) :=
    mul_nonneg ha0 (Real.cosh_pos _).le
  split_ifs with h0
  · linarith
  · have hb1' : paperBond L ((w : ℕ) - 1) ≤ a := paperBond_le (by omega)
    have hb0' := paperBond_nonneg L ((w : ℕ) - 1)
    have he2 := deep_extZ_cosh_le L ξ i ((w : ℕ) - 1)
    have hcast : (((w : ℕ) - 1 : ℕ) : ℝ) = ((w : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at he2
    have t2 : paperBond L ((w : ℕ) - 1) * extZ (fun x : Fin L => Real.cosh (ξ * (((x : ℕ) : ℝ) -
        ((i : ℕ) : ℝ)))) ((w : ℕ) - 1) ≤
        a * Real.cosh (ξ * (((w : ℕ) : ℝ) - 1 - ((i : ℕ) : ℝ))) :=
      (mul_le_mul_of_nonneg_left he2 hb0').trans
        (mul_le_mul_of_nonneg_right hb1' (Real.cosh_pos _).le)
    linarith

/-- The potential bound: `Σ_x B^r(i,x) cosh(ξ(x - i)) ≤ (2a cosh ξ)^r`. -/
lemma deep_pow_cosh_le (L : ℕ) (ξ : ℝ) (i : Fin L) (r : ℕ) :
    ∑ x, (tridiag 0 (paperBond L) ^ r) i x * Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))) ≤
      (2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ) ^ r := by
  induction r with
  | zero =>
    simp [Matrix.one_apply]
  | succ r ih =>
    have hP : 0 ≤ 2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ := by positivity
    simp only [pow_succ, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ w, ∑ x, (tridiag 0 (paperBond L) ^ r) i w * tridiag 0 (paperBond L) w x *
          Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ)))
        = ∑ w, (tridiag 0 (paperBond L) ^ r) i w * ∑ x, tridiag 0 (paperBond L) w x *
          Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ ≤ ∑ w, (tridiag 0 (paperBond L) ^ r) i w * (2 * (L : ℝ) ^ ((2 : ℝ) / 3) *
          Real.cosh ξ * Real.cosh (ξ * (((w : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (deep_mulVec_cosh_le L ξ i w)
            (pow_apply_nonneg_gen (tridiag_bond_nonneg L) r i w)
      _ = 2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ * ∑ w, (tridiag 0 (paperBond L) ^ r) i w *
          Real.cosh (ξ * (((w : ℕ) : ℝ) - ((i : ℕ) : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          ring
      _ ≤ 2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ *
          (2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ) ^ r := mul_le_mul_of_nonneg_left ih hP
      _ = (2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ) ^ r *
          (2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ) := by ring

/-- Chernoff bound on the walk weights: `B^r(i,x) ≤ 2(2a cosh ξ)^r e^{-ξ(x - i)}`. -/
lemma deep_pow_apply_le (L : ℕ) (ξ : ℝ) (r : ℕ) (i x : Fin L) :
    (tridiag 0 (paperBond L) ^ r) i x ≤
      2 * (2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ) ^ r *
        Real.exp (-(ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) := by
  have h0 := pow_apply_nonneg_gen (tridiag_bond_nonneg L) r i x
  have h1 : (tridiag 0 (paperBond L) ^ r) i x *
      Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))) ≤
      (2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ) ^ r :=
    (Finset.single_le_sum (f := fun x => (tridiag 0 (paperBond L) ^ r) i x *
      Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))))
      (fun x _ => mul_nonneg (pow_apply_nonneg_gen (tridiag_bond_nonneg L) r i x)
        (Real.cosh_pos _).le) (Finset.mem_univ x)).trans (deep_pow_cosh_le L ξ i r)
  have h2 : Real.exp (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))) ≤
      2 * Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))))]
  have h3 : Real.exp (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))) *
      Real.exp (-(ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he0 := (Real.exp_pos (-(ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))))).le
  calc (tridiag 0 (paperBond L) ^ r) i x
      = (tridiag 0 (paperBond L) ^ r) i x * Real.exp (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ))) *
          Real.exp (-(ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) := by rw [mul_assoc, h3, mul_one]
    _ ≤ (tridiag 0 (paperBond L) ^ r) i x *
          (2 * Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) *
          Real.exp (-(ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h0) he0
    _ = 2 * ((tridiag 0 (paperBond L) ^ r) i x *
          Real.cosh (ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) *
          Real.exp (-(ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) := by ring
    _ ≤ 2 * (2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ) ^ r *
          Real.exp (-(ξ * (((x : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) he0

/-! ### The bond matrix restricted to the deep set -/

/-- The bond matrix restricted to the deep set `S = {x : x + e < L}`. -/
def deepBS (L e : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun x y =>
    if (x : ℕ) + e < L ∧ (y : ℕ) + e < L then tridiag 0 (paperBond L) x y else 0

lemma deepBS_nonneg (L e : ℕ) (x y : Fin L) : 0 ≤ deepBS L e x y := by
  unfold deepBS; rw [Matrix.of_apply]; split_ifs
  · exact tridiag_bond_nonneg L x y
  · exact le_rfl

lemma deepBS_le (L e : ℕ) (x y : Fin L) : deepBS L e x y ≤ tridiag 0 (paperBond L) x y := by
  unfold deepBS; rw [Matrix.of_apply]; split_ifs
  · exact le_rfl
  · exact tridiag_bond_nonneg L x y

lemma deepBS_rowSum_le (L e : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : 2 * (L : ℝ) ^ ((2 : ℝ) / 3) - (e : ℝ) * (L : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ρ) (x : Fin L) :
    ∑ y, deepBS L e x y ≤ ρ := by
  by_cases hx : (x : ℕ) + e < L
  · have h1 : ∑ y, deepBS L e x y ≤ ∑ y, tridiag 0 (paperBond L) x y :=
      Finset.sum_le_sum fun y _ => deepBS_le L e x y
    linarith [deep_rowSum_le_deep L e x hx]
  · have h0 : ∀ y, deepBS L e x y = 0 := fun y => by
      unfold deepBS; rw [Matrix.of_apply]
      split_ifs with h
      · exact absurd h.1 hx
      · rfl
    simp only [h0, Finset.sum_const_zero]
    exact hρ0

lemma deepBS_pow_apply_eq_zero (L e : ℕ) {i y : Fin L} (hi : (i : ℕ) + e < L)
    (hy : ¬ (y : ℕ) + e < L) (n : ℕ) : (deepBS L e ^ n) y i = 0 := by
  cases n with
  | zero =>
    have hne : y ≠ i := by
      rintro rfl
      exact hy hi
    rw [pow_zero, Matrix.one_apply_ne hne]
  | succ n =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    unfold deepBS
    rw [Matrix.of_apply]
    split_ifs with h
    · exact absurd h.1 hy
    · rw [zero_mul]

/-- **One Duhamel term**: only the bond crossing the cut `c = L - e` contributes. -/
lemma deep_term_le (L e : ℕ) {i c : Fin L} (hi : (i : ℕ) + e < L) (hc : (c : ℕ) + e = L)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ x, ∑ y, deepBS L e x y ≤ ρ) (r n : ℕ) :
    ((tridiag 0 (paperBond L) ^ r * (tridiag 0 (paperBond L) - deepBS L e) *
      deepBS L e ^ n : Matrix (Fin L) (Fin L) ℝ)) i i ≤
      (tridiag 0 (paperBond L) ^ r) i c * (2 * (L : ℝ) ^ ((2 : ℝ) / 3)) * ρ ^ n := by
  have hBn : ∀ x y, 0 ≤ tridiag 0 (paperBond L) x y := tridiag_bond_nonneg L
  have hS : ∀ x y, 0 ≤ deepBS L e x y := deepBS_nonneg L e
  have hcut : ∀ x y : Fin L, x ≠ c → (y : ℕ) + e < L →
      ((tridiag 0 (paperBond L) - deepBS L e : Matrix (Fin L) (Fin L) ℝ)) x y = 0 := by
    intro x y hxc hy
    rw [Matrix.sub_apply]
    unfold deepBS
    rw [Matrix.of_apply]
    split_ifs with hxy
    · exact sub_self _
    · have hx : ¬ (x : ℕ) + e < L := fun hx => hxy ⟨hx, hy⟩
      rw [sub_zero, tridiag_zero_apply]
      unfold hopStep
      have hxc' : (x : ℕ) ≠ (c : ℕ) := fun h => hxc (Fin.ext h)
      split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
  have hP0 : 0 ≤ (tridiag 0 (paperBond L) ^ r) i c := pow_apply_nonneg_gen hBn r i c
  have hρn : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
  rw [Matrix.mul_apply]
  calc ∑ y, ((tridiag 0 (paperBond L) ^ r * (tridiag 0 (paperBond L) - deepBS L e) :
        Matrix (Fin L) (Fin L) ℝ)) i y * (deepBS L e ^ n) y i
      ≤ ∑ y, (tridiag 0 (paperBond L) ^ r) i c * tridiag 0 (paperBond L) c y * ρ ^ n := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hy : (y : ℕ) + e < L
        · have hsingle : ((tridiag 0 (paperBond L) ^ r * (tridiag 0 (paperBond L) -
              deepBS L e) : Matrix (Fin L) (Fin L) ℝ)) i y =
              (tridiag 0 (paperBond L) ^ r) i c *
                ((tridiag 0 (paperBond L) - deepBS L e : Matrix (Fin L) (Fin L) ℝ)) c y := by
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_single c (fun x _ hxc => ?_)
              (fun h => absurd (Finset.mem_univ c) h)
            rw [hcut x y hxc hy, mul_zero]
          rw [hsingle]
          have h2 := pow_apply_nonneg_gen hS n y i
          have h3 := pow_apply_le_rowSum hS hρ0 hρ n y i
          have h4 : ((tridiag 0 (paperBond L) - deepBS L e : Matrix (Fin L) (Fin L) ℝ)) c y ≤
              tridiag 0 (paperBond L) c y := by
            rw [Matrix.sub_apply]; linarith [hS c y]
          calc (tridiag 0 (paperBond L) ^ r) i c *
                ((tridiag 0 (paperBond L) - deepBS L e : Matrix (Fin L) (Fin L) ℝ)) c y *
                (deepBS L e ^ n) y i
              ≤ (tridiag 0 (paperBond L) ^ r) i c * tridiag 0 (paperBond L) c y *
                (deepBS L e ^ n) y i :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hP0) h2
            _ ≤ (tridiag 0 (paperBond L) ^ r) i c * tridiag 0 (paperBond L) c y * ρ ^ n :=
                mul_le_mul_of_nonneg_left h3 (mul_nonneg hP0 (hBn c y))
        · rw [deepBS_pow_apply_eq_zero L e hi hy n, mul_zero]
          exact mul_nonneg (mul_nonneg hP0 (hBn c y)) hρn
    _ = (tridiag 0 (paperBond L) ^ r) i c * (∑ y, tridiag 0 (paperBond L) c y) * ρ ^ n := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (tridiag 0 (paperBond L) ^ r) i c * (2 * (L : ℝ) ^ ((2 : ℝ) / 3)) * ρ ^ n := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hP0) hρn
        have h := deep_rowSum_le L c
        have := paperPot_nonneg L c
        linarith

/-- **Discrete Duhamel bound** on the return weights:
`B^k(i,i) ≤ ρ^k + k · 4a e^{-ξδ} (2a cosh ξ)^{k-1}`. -/
lemma deep_pow_diag_le (L e : ℕ) {i c : Fin L} (hi : (i : ℕ) + e < L) (hc : (c : ℕ) + e = L)
    {ρ ξ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ x, ∑ y, deepBS L e x y ≤ ρ)
    (hρP : ρ ≤ 2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ)
    (hδ : δ ≤ ((c : ℕ) : ℝ) - ((i : ℕ) : ℝ)) (hξ : 0 ≤ ξ) (k : ℕ) :
    (tridiag 0 (paperBond L) ^ k) i i ≤ ρ ^ k +
      (k : ℝ) * (4 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.exp (-(ξ * δ)) *
        (2 * (L : ℝ) ^ ((2 : ℝ) / 3) * Real.cosh ξ) ^ (k - 1)) := by
  set a := (L : ℝ) ^ ((2 : ℝ) / 3) with ha
  set P := 2 * a * Real.cosh ξ with hP
  have ha0 : 0 ≤ a := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hsum := MellinAveraging.I4.pow_sub_pow_eq_sum (tridiag 0 (paperBond L)) (deepBS L e) k
  have hentry : (tridiag 0 (paperBond L) ^ k) i i = (deepBS L e ^ k) i i +
      ∑ r ∈ Finset.range k, ((tridiag 0 (paperBond L) ^ r *
        (tridiag 0 (paperBond L) - deepBS L e) * deepBS L e ^ (k - 1 - r) :
          Matrix (Fin L) (Fin L) ℝ)) i i := by
    have h := congrFun (congrFun hsum i) i
    rw [Matrix.sub_apply, Matrix.sum_apply] at h
    linarith
  rw [hentry]
  have h1 : (deepBS L e ^ k) i i ≤ ρ ^ k :=
    pow_apply_le_rowSum (deepBS_nonneg L e) hρ0 hρ k i i
  have h2 : ∀ r ∈ Finset.range k, ((tridiag 0 (paperBond L) ^ r *
      (tridiag 0 (paperBond L) - deepBS L e) * deepBS L e ^ (k - 1 - r) :
        Matrix (Fin L) (Fin L) ℝ)) i i ≤
      4 * a * Real.exp (-(ξ * δ)) * P ^ (k - 1) := by
    intro r hr
    have hrk := Finset.mem_range.mp hr
    have ht := deep_term_le L e hi hc hρ0 hρ r (k - 1 - r)
    have hcb := deep_pow_apply_le L ξ r i c
    have hexp : Real.exp (-(ξ * (((c : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) ≤ Real.exp (-(ξ * δ)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hδ hξ
      linarith
    have hρn : ρ ^ (k - 1 - r) ≤ P ^ (k - 1 - r) := pow_le_pow_left₀ hρ0 hρP _
    have hPr : P ^ r * P ^ (k - 1 - r) = P ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have hcb' : (tridiag 0 (paperBond L) ^ r) i c ≤ 2 * P ^ r * Real.exp (-(ξ * δ)) :=
      hcb.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    calc _ ≤ (tridiag 0 (paperBond L) ^ r) i c * (2 * a) * ρ ^ (k - 1 - r) := ht
      _ ≤ (2 * P ^ r * Real.exp (-(ξ * δ))) * (2 * a) * P ^ (k - 1 - r) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcb' (by positivity)) hρn
            (pow_nonneg hρ0 _) (by positivity)
      _ = 4 * a * Real.exp (-(ξ * δ)) * (P ^ r * P ^ (k - 1 - r)) := by ring
      _ = 4 * a * Real.exp (-(ξ * δ)) * P ^ (k - 1) := by rw [hPr]
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  linarith

/-- **The deep heat-kernel bound**: for `ξ ≥ 0`, `δ ≤ c - i`, `s > 0`,
`e^{-sH₀}(i,i) ≤ e^{-s e L^{-1/3}} + 4as e^{1 - ξδ + 2as(cosh ξ - 1)}`. -/
lemma deep_exp_diag_le (L e : ℕ) {i c : Fin L} (hi : (i : ℕ) + e < L) (hc : (c : ℕ) + e = L)
    {ξ δ s : ℝ} (hξ : 0 ≤ ξ) (hδ : δ ≤ ((c : ℕ) : ℝ) - ((i : ℕ) : ℝ)) (hs : 0 < s) :
    NormedSpace.exp ((-s) • paperEdgeOp L) i i ≤
      Real.exp (-(s * ((e : ℝ) * (L : ℝ) ^ (-(1 / 3 : ℝ))))) +
        4 * (L : ℝ) ^ ((2 : ℝ) / 3) * s *
          Real.exp (1 - ξ * δ + 2 * (L : ℝ) ^ ((2 : ℝ) / 3) * s * (Real.cosh ξ - 1)) := by
  set a := (L : ℝ) ^ ((2 : ℝ) / 3) with ha
  set w := (e : ℝ) * (L : ℝ) ^ (-(1 / 3 : ℝ)) with hw
  have ha0 : 0 ≤ a := by positivity
  have hρ0 : 0 ≤ 2 * a - w := by
    have h1 := deep_rowSum_le_deep L e i hi
    have h0 : 0 ≤ ∑ y, tridiag 0 (paperBond L) i y :=
      Finset.sum_nonneg fun y _ => tridiag_bond_nonneg L i y
    linarith
  have hρ : ∀ x, ∑ y, deepBS L e x y ≤ 2 * a - w := deepBS_rowSum_le L e hρ0 le_rfl
  have hw0 : 0 ≤ w := by positivity
  have hρP : 2 * a - w ≤ 2 * a * Real.cosh ξ := by
    have := Real.one_le_cosh ξ
    nlinarith
  have hP0 : 0 ≤ 2 * a * Real.cosh ξ := by positivity
  have e1 : (-s) • paperEdgeOp L = (-(2 * s * a)) • (1 : Matrix (Fin L) (Fin L) ℝ) +
      s • tridiag 0 (paperBond L) := by
    rw [paperEdgeOp_eq]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [e1, exp_smul_one_add_gen, Matrix.smul_apply, smul_eq_mul]
  set K := 4 * a * Real.exp (-(ξ * δ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hser := hasSum_exp_apply_gen (s • tridiag 0 (paperBond L)) i i
  have hcmp : HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (s * (2 * a - w)) ^ n +
      K * s * (((n.factorial : ℝ))⁻¹ * (s * (2 * a * Real.cosh ξ) + 1) ^ n))
      (Real.exp (s * (2 * a - w)) + K * s * Real.exp (s * (2 * a * Real.cosh ξ) + 1)) :=
    (deep_hasSum_rexp (s * (2 * a - w))).add
      ((deep_hasSum_rexp (s * (2 * a * Real.cosh ξ) + 1)).mul_left (K * s))
  have hle : NormedSpace.exp (s • tridiag 0 (paperBond L)) i i ≤
      Real.exp (s * (2 * a - w)) + K * s * Real.exp (s * (2 * a * Real.cosh ξ) + 1) := by
    refine hasSum_le (fun n => ?_) hser hcmp
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    have hk := deep_pow_diag_le L e hi hc hρ0 hρ hρP hδ hξ n
    have hnp := nat_mul_pow_le hP0 hs n
    have hfac : 0 ≤ ((n.factorial : ℝ))⁻¹ := by positivity
    have hsn : 0 ≤ s ^ n := pow_nonneg hs.le n
    have e2 : s ^ n * (s * (2 * a * Real.cosh ξ + 1 / s) ^ n) =
        s * (s * (2 * a * Real.cosh ξ) + 1) ^ n := by
      rw [show s * (2 * a * Real.cosh ξ) + 1 = s * (2 * a * Real.cosh ξ + 1 / s) by
        field_simp, mul_pow]
      ring
    have key : s ^ n * (tridiag 0 (paperBond L) ^ n) i i ≤
        (s * (2 * a - w)) ^ n + K * s * (s * (2 * a * Real.cosh ξ) + 1) ^ n := by
      calc s ^ n * (tridiag 0 (paperBond L) ^ n) i i
          ≤ s ^ n * ((2 * a - w) ^ n +
            (n : ℝ) * (K * (2 * a * Real.cosh ξ) ^ (n - 1))) :=
            mul_le_mul_of_nonneg_left hk hsn
        _ = (s * (2 * a - w)) ^ n +
            K * (s ^ n * ((n : ℝ) * (2 * a * Real.cosh ξ) ^ (n - 1))) := by
            rw [mul_pow s (2 * a - w) n]; ring
        _ ≤ (s * (2 * a - w)) ^ n +
            K * (s ^ n * (s * (2 * a * Real.cosh ξ + 1 / s) ^ n)) := by
            linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnp hsn) hK0]
        _ = (s * (2 * a - w)) ^ n + K * s * (s * (2 * a * Real.cosh ξ) + 1) ^ n := by
            rw [e2]; ring
    calc ((n.factorial : ℝ))⁻¹ * (s ^ n * (tridiag 0 (paperBond L) ^ n) i i)
        ≤ ((n.factorial : ℝ))⁻¹ * ((s * (2 * a - w)) ^ n +
          K * s * (s * (2 * a * Real.cosh ξ) + 1) ^ n) := mul_le_mul_of_nonneg_left key hfac
      _ = _ := by ring
  calc Real.exp (-(2 * s * a)) * NormedSpace.exp (s • tridiag 0 (paperBond L)) i i
      ≤ Real.exp (-(2 * s * a)) * (Real.exp (s * (2 * a - w)) +
          K * s * Real.exp (s * (2 * a * Real.cosh ξ) + 1)) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-(2 * s * a) + s * (2 * a - w)) +
          4 * a * s * Real.exp (-(2 * s * a) + -(ξ * δ) + (s * (2 * a * Real.cosh ξ) + 1)) := by
        rw [hK]; simp only [Real.exp_add]; ring
    _ = Real.exp (-(s * w)) +
          4 * a * s * Real.exp (1 - ξ * δ + 2 * a * s * (Real.cosh ξ - 1)) := by
        congr 2
        · ring
        · congr 1; ring

/-! ### The choice of `ξ` -/

/-- Gaussian regime of the kernel bound (`ξ = d/(8ta) ≤ 1`). -/
lemma deep_gauss_regime {a t s d M : ℝ} (ha1 : 1 ≤ a) (ht0 : 0 < t) (hs0 : 0 < s)
    (hs2 : s ≤ t) (ht1 : t ≤ 1) (hd0 : 0 ≤ d) (hcase : d ≤ 8 * t * a) (haM : a ≤ M) :
    4 * a * s * Real.exp (1 - d / (8 * t * a) * (d / 2) +
        2 * a * s * (Real.cosh (d / (8 * t * a)) - 1)) ≤
      11 * (M * Real.exp (-(1 / 32 : ℝ) * d ^ 2 / (t * a))) := by
  have ha0 : 0 < a := by linarith
  have ht' : t ≠ 0 := ht0.ne'
  have ha' : a ≠ 0 := ha0.ne'
  have hta : 0 < 8 * t * a := by positivity
  set ξ := d / (8 * t * a) with hξdef
  have hξ0 : 0 ≤ ξ := div_nonneg hd0 hta.le
  have hξ1 : ξ ≤ 1 := by rw [hξdef, div_le_one hta]; exact hcase
  have h8 : 8 * t * a * ξ = d := by rw [hξdef]; field_simp
  have hch := cosh_sub_one_le_sq (show |ξ| ≤ 1 by rw [abs_of_nonneg hξ0]; exact hξ1)
  have hch0 : 0 ≤ Real.cosh ξ - 1 := by linarith [Real.one_le_cosh ξ]
  have hR : -(1 / 32 : ℝ) * d ^ 2 / (t * a) = -(ξ * d / 4) := by
    rw [div_eq_iff (by positivity), ← h8]; ring
  have hA1 : 2 * a * s * (Real.cosh ξ - 1) ≤ 2 * a * t * (Real.cosh ξ - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (by linarith)) hch0
  have hA2 : 2 * a * t * (Real.cosh ξ - 1) ≤ 2 * a * t * ξ ^ 2 :=
    mul_le_mul_of_nonneg_left hch (by positivity)
  have hA3 : 2 * a * t * ξ ^ 2 = ξ * d / 4 := by rw [← h8]; ring
  have hX : 1 - ξ * (d / 2) + 2 * a * s * (Real.cosh ξ - 1) ≤
      1 + -(1 / 32 : ℝ) * d ^ 2 / (t * a) := by
    rw [hR]; linarith
  have h1 : Real.exp (1 - ξ * (d / 2) + 2 * a * s * (Real.cosh ξ - 1)) ≤
      Real.exp 1 * Real.exp (-(1 / 32 : ℝ) * d ^ 2 / (t * a)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hX
  have h2 : a * s ≤ M := by
    have : a * s ≤ a * 1 := mul_le_mul_of_nonneg_left (by linarith) ha0.le
    linarith
  have h3 := Real.exp_one_lt_d9
  have h4 : 0 ≤ a * s := by positivity
  have hE := Real.exp_pos (-(1 / 32 : ℝ) * d ^ 2 / (t * a))
  have hM : 0 ≤ M := by linarith
  calc 4 * a * s * Real.exp (1 - ξ * (d / 2) + 2 * a * s * (Real.cosh ξ - 1))
      ≤ 4 * (a * s) * (Real.exp 1 * Real.exp (-(1 / 32 : ℝ) * d ^ 2 / (t * a))) := by
        rw [show 4 * a * s = 4 * (a * s) by ring]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 4 * M * (Real.exp 1 * Real.exp (-(1 / 32 : ℝ) * d ^ 2 / (t * a))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 4 * M * (2.75 * Real.exp (-(1 / 32 : ℝ) * d ^ 2 / (t * a))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) hE.le
    _ = 11 * (M * Real.exp (-(1 / 32 : ℝ) * d ^ 2 / (t * a))) := by ring

/-- Exponential regime of the kernel bound (`ξ = 1`, `d > 8ta`). -/
lemma deep_exp_regime {a t s d ν : ℝ} (ha0 : 0 ≤ a) (ht1 : t ≤ 1) (hs0 : 0 < s)
    (hs2 : s ≤ t) (hd0 : 0 ≤ d) (hcase : 8 * t * a < d) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    4 * a * s * Real.exp (1 - 1 * (d / 2) + 2 * a * s * (Real.cosh 1 - 1)) ≤
      4 * Real.exp (-(1 / 32 : ℝ) * t * d * ν) := by
  have hch := cosh_sub_one_le_sq (show |(1 : ℝ)| ≤ 1 by norm_num)
  have hch1 : Real.cosh 1 - 1 ≤ 1 := by norm_num at hch; linarith
  have has : a * s ≤ a * t := mul_le_mul_of_nonneg_left hs2 ha0
  have h0 : 0 ≤ 2 * a * s := by positivity
  have h1 : 2 * a * s * (Real.cosh 1 - 1) ≤ 2 * a * s := mul_le_of_le_one_right h0 hch1
  have hX : 1 - 1 * (d / 2) + 2 * a * s * (Real.cosh 1 - 1) ≤ 1 - d / 4 := by linarith
  have hexp1 : Real.exp (1 - 1 * (d / 2) + 2 * a * s * (Real.cosh 1 - 1)) ≤
      Real.exp (1 - d / 4) := Real.exp_le_exp.mpr hX
  have h2 : 4 * a * s ≤ d / 2 := by linarith
  have hm := mul_exp_neg_le (d / 8)
  have hsplit : Real.exp (1 - d / 4) =
      Real.exp 1 * Real.exp (-(d / 8)) * Real.exp (-(d / 8)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h11 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have hE : Real.exp (-(d / 8)) ≤ Real.exp (-(1 / 32 : ℝ) * t * d * ν) := by
    apply Real.exp_le_exp.mpr
    have h5 : t * ν ≤ 1 := by
      have : t * ν ≤ 1 * 1 := mul_le_mul ht1 hν1 hν0 zero_le_one
      linarith
    have h6 : t * ν * d ≤ d := by
      have := mul_le_mul_of_nonneg_right h5 hd0
      linarith
    linarith
  have hexp0 := (Real.exp_pos (-(d / 8))).le
  have he1 := (Real.exp_pos 1).le
  have h6 := mul_le_mul_of_nonneg_left hm he1
  calc 4 * a * s * Real.exp (1 - 1 * (d / 2) + 2 * a * s * (Real.cosh 1 - 1))
      ≤ d / 2 * Real.exp (1 - d / 4) := mul_le_mul h2 hexp1 (Real.exp_pos _).le (by positivity)
    _ = 4 * (Real.exp 1 * (d / 8 * Real.exp (-(d / 8)))) * Real.exp (-(d / 8)) := by
        rw [hsplit]; ring
    _ ≤ 4 * (Real.exp 1 * Real.exp (-1)) * Real.exp (-(d / 8)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by norm_num)) hexp0
    _ = 4 * Real.exp (-(d / 8)) := by rw [h11, mul_one]
    _ ≤ 4 * Real.exp (-(1 / 32 : ℝ) * t * d * ν) := by linarith

/-- Uniform bound on the diagonal heat kernel at a deep site for times `s ∈ [t/2, t]`. -/
lemma deep_kernel_le {L : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {i : Fin L} {d : ℕ}
    (hd : d ≤ L - 1 - (i : ℕ)) {s : ℝ} (hs1 : t / 2 ≤ s) (hs2 : s ≤ t) :
    NormedSpace.exp ((-s) • paperEdgeOp L) i i ≤
      11 * (Real.exp (-(1 / 32 : ℝ) * t * d * (L : ℝ) ^ (-(1 / 3 : ℝ))) +
        (L : ℝ) ^ 2 * Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 2 / (t * (L : ℝ) ^ ((2 : ℝ) / 3)))) := by
  have hL : 1 ≤ L := by have := i.isLt; omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hs0 : 0 < s := by linarith
  have hν0 : 0 ≤ (L : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have hν1 : (L : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hLr (by norm_num)
  have ha1 : 1 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hLr (by norm_num)
  have haL : (L : ℝ) ^ ((2 : ℝ) / 3) ≤ (L : ℝ) ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hLr (by norm_num)
  have hE1p := Real.exp_pos (-(1 / 32 : ℝ) * t * d * (L : ℝ) ^ (-(1 / 3 : ℝ)))
  have hLE2 : 0 ≤ (L : ℝ) ^ 2 *
      Real.exp (-(1 / 32 : ℝ) * (d : ℝ) ^ 2 / (t * (L : ℝ) ^ ((2 : ℝ) / 3))) := by positivity
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · -- `d = 0`: the kernel is at most `1`.
    subst hd0
    have h1 : Real.exp (-(1 / 32 : ℝ) * t * ((0 : ℕ) : ℝ) * (L : ℝ) ^ (-(1 / 3 : ℝ))) = 1 := by
      simp
    have := exp_paperEdgeOp_le_one hs0.le i i
    linarith
  · set e := (d + 1) / 2 with he
    have h2e : d ≤ 2 * e := by omega
    have hi : (i : ℕ) + e < L := by omega
    obtain ⟨c, hc⟩ : ∃ c : Fin L, (c : ℕ) + e = L :=
      ⟨⟨L - e, by omega⟩, by show L - e + e = L; omega⟩
    have hci : (d : ℝ) / 2 ≤ ((c : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
      have h' : 2 * (i : ℕ) + d ≤ 2 * (c : ℕ) := by omega
      have h'' : 2 * ((i : ℕ) : ℝ) + d ≤ 2 * ((c : ℕ) : ℝ) := by exact_mod_cast h'
      linarith
    have hd0' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hT1 : Real.exp (-(s * ((e : ℝ) * (L : ℝ) ^ (-(1 / 3 : ℝ))))) ≤
        Real.exp (-(1 / 32 : ℝ) * t * d * (L : ℝ) ^ (-(1 / 3 : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have he' : (d : ℝ) / 2 ≤ (e : ℝ) := by
        have : (d : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast h2e
        linarith
      have h1 : t / 2 * ((d : ℝ) / 2) ≤ s * (e : ℝ) :=
        mul_le_mul hs1 he' (by positivity) hs0.le
      have h2 := mul_le_mul_of_nonneg_right h1 hν0
      have h3 : 0 ≤ t * d * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
      linarith
    by_cases hcase : (d : ℝ) ≤ 8 * t * (L : ℝ) ^ ((2 : ℝ) / 3)
    · -- Gaussian regime: `ξ = d/(8ta) ≤ 1`.
      have hξ0 : 0 ≤ (d : ℝ) / (8 * t * (L : ℝ) ^ ((2 : ℝ) / 3)) := by positivity
      have hm := deep_exp_diag_le L e hi hc hξ0 hci hs0
      have hg := deep_gauss_regime ha1 ht0 hs0 hs2 ht1 hd0' hcase haL
      linarith
    · -- Exponential regime: `ξ = 1`.
      have hcase' := not_le.mp hcase
      have hm := deep_exp_diag_le L e hi hc zero_le_one hci hs0
      have hb := deep_exp_regime (by linarith) ht1 hs0 hs2 hd0' hcase' hν0 hν1
      linarith

/-! ### Reduction of the loop moment to one time -/

lemma deep_loopG_le_of {L : ℕ} {t : ℝ} (ht0 : 0 < t) {m : ℕ} (hm : 1 ≤ m) (i : Fin L) {D : ℝ}
    (hD : ∀ s, t / 2 ≤ s → s ≤ t → NormedSpace.exp ((-s) • paperEdgeOp L) i i ≤ D) :
    loopG L t m i ≤ t ^ 2 * D := by
  rw [loopG_eq_kernel]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : 0 ≤ D :=
    (exp_paperEdgeOp_nonneg (s := t) ht0.le i i).trans (hD t (by linarith) le_rfl)
  have hterm : ∀ r r' : Fin m,
      NormedSpace.exp ((-((tdist r r' : ℝ) * (t / m))) • paperEdgeOp L) i i *
        NormedSpace.exp ((-(((m - tdist r r' : ℕ) : ℝ) * (t / m))) • paperEdgeOp L) i i ≤ D := by
    intro r r'
    have hlt := tdist_lt r r'
    have hcast : (((m - tdist r r' : ℕ) : ℝ)) = m - (tdist r r' : ℝ) := by
      rw [Nat.cast_sub hlt.le]
    have hs1 : 0 ≤ (tdist r r' : ℝ) * (t / m) := by positivity
    have hs2 : 0 ≤ (((m - tdist r r' : ℕ) : ℝ)) * (t / m) := by positivity
    have hsum : (tdist r r' : ℝ) * (t / m) + (((m - tdist r r' : ℕ) : ℝ)) * (t / m) = t := by
      rw [hcast]; field_simp; ring
    have f0 := exp_paperEdgeOp_nonneg hs1 i i
    have f1 := exp_paperEdgeOp_le_one hs1 i i
    have g0 := exp_paperEdgeOp_nonneg hs2 i i
    have g1 := exp_paperEdgeOp_le_one hs2 i i
    by_cases h : t / 2 ≤ (tdist r r' : ℝ) * (t / m)
    · have := hD ((tdist r r' : ℝ) * (t / m)) h (by linarith)
      nlinarith [mul_nonneg f0 (sub_nonneg.mpr g1)]
    · have := hD ((((m - tdist r r' : ℕ) : ℝ)) * (t / m)) (by linarith) (by linarith)
      nlinarith [mul_nonneg g0 (sub_nonneg.mpr f1)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => Finset.sum_le_sum
    fun r' _ => hterm r r') (by positivity)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### The deep-site bound -/

theorem loopG_deep_le : ∃ (C c : ℝ) (L₀ : ℕ), ∀ L ≥ L₀, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ m : ℕ, 1 ≤ m →
    ∀ (i : Fin L) (d : ℕ), 4 * d ≤ L → d ≤ L - 1 - (i : ℕ) →
    loopG L t m i ≤ C * t ^ 2 * (Real.exp (-c * t * d * (L : ℝ) ^ (-(1 / 3 : ℝ))) +
      (L : ℝ) ^ 2 * Real.exp (-c * (d : ℝ) ^ 2 / (t * (L : ℝ) ^ ((2 : ℝ) / 3)))) := by
  refine ⟨11, 1 / 32, 1, fun L _ t ht0 ht1 m hm i d _ hd => ?_⟩
  refine (deep_loopG_le_of ht0 hm i
    (fun s hs1 hs2 => deep_kernel_le ht0 ht1 hd hs1 hs2)).trans (le_of_eq ?_)
  ring

end

end MellinAveraging.BandWhite

import Mathlib
import MellinAveraging.BandWhite.Domination
import MellinAveraging.TridiagE.BandWhite.FejerCov

/-!
# Domination of the band-limited covariance by white noise, `Ω = e^k`

The analogue of `BandWhite.Domination` for the model of `TridiagE.Model`. Every declaration below
shadows the one of the same name in `MellinAveraging.BandWhite`; `quadForm_split`,
`quadForm_abs_le`, `domErr_algebra`, `cornerDepth_mul_le`, `four_cornerDepth_le` are reused.

* `domErr k L D = D · entErr k L D / L^{1/3}`; entries `abs_cov_site_le`, `abs_cov_bond_le`;
  domination `site_domination`, `bond_domination`; row sums `rowsum_site_ge`, `rowsum_bond_ge`.
* `two_pow_sq_mul_pntEta_le`: `(e^k)² η_k ≤ 2^{-4k}`, hence `domErr_add_le`
  (`≤ (7K_JY + 1)(x + x² + x³)(2^{-4k} + (e^k)² L^{-1/3})`).
* Band size at the rank's band (`TridiagE.rankBand`, threshold `e^{(8m)³}`):
  `two_pow_rankBand_cube_le` (`(e^k)³ ≤ 3L`, `L ≥ 9`), `bandTheta_rankBand_le_pi`
  (`θ₀ = e^k L^{-1/3} ≤ π`), `band_conditions`.
-/

open Real Finset

noncomputable section

namespace MellinAveraging.TridiagE.BandWhite

open MellinAveraging.TridiagDE MellinAveraging.BandWhite

/-- **The domination error** `δ = D · entErr / L^{1/3}`. -/
def domErr (k L D : ℕ) : ℝ := D * entErr k L D / (L : ℝ) ^ ((1 : ℝ) / 3)

/-- **Site and bond fields are uncorrelated** (their primes are disjoint). -/
theorem cov_site_bond_eq_zero (k L D : ℕ) (dd dd' : Fin D) :
    CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.natAdd D dd') = 0 :=
  cov_site_bond_eq_zero' k L D dd dd'

lemma bandTheta_pos (k : ℕ) {L : ℕ} (hL : 0 < L) : 0 < bandTheta k L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold bandTheta
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos hL' _)

/-- **Site entries**: `|C_{dd,dd'}| ≤ L^{1/3} φ(dd - dd') + entErr`. -/
theorem abs_cov_site_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (dd dd' : Fin D) :
    |CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd')|
      ≤ (L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ))
        + entErr k L D := by
  have hD : 0 < D := Nat.pos_of_ne_zero (fun h => by subst h; exact dd.elim0)
  have h := abs_cov_site_sub_le hPNT hk hDL dd dd'
  have hφ : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ)) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)
      (fejerGrid_nonneg (bandTheta_pos k (by omega)).le _)
  have := abs_sub_abs_le_abs_sub
    (CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd'))
    ((L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ)))
  rw [abs_of_nonneg hφ] at this
  linarith

/-- **Bond entries**: `|C^B_{dd,dd'}| ≤ (L^{1/3}/4) φ(dd - dd') + entErr`. -/
theorem abs_cov_bond_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (dd dd' : Fin D) :
    |CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd')|
      ≤ (L : ℝ) ^ ((1 : ℝ) / 3) / 4 * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ))
        + entErr k L D := by
  have hD : 0 < D := Nat.pos_of_ne_zero (fun h => by subst h; exact dd.elim0)
  have h := abs_cov_bond_sub_le hPNT hk hDL dd dd'
  have hφ : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) / 4 * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ)) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _) (by norm_num))
      (fejerGrid_nonneg (bandTheta_pos k (by omega)).le _)
  have := abs_sub_abs_le_abs_sub
    (CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd'))
    ((L : ℝ) ^ ((1 : ℝ) / 3) / 4 * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ)))
  rw [abs_of_nonneg hφ] at this
  have := entErr_nonneg k L D
  linarith

/-- **Site domination**: `Σ_{dd,dd'} v_dd v_dd' C_{dd,dd'} ≤ (1 + domErr) L^{1/3} Σ v²`. -/
theorem site_domination (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * π) (v : Fin D → ℝ) :
    ∑ dd, ∑ dd', v dd * v dd' *
        CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd')
      ≤ (1 + domErr k L D) * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ dd, v dd ^ 2 := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD; simp
  have hLpos : 0 < L := by omega
  have hL : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hT : 0 < (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hL _
  set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hTdef
  have hs := quadForm_split v
    (fun dd dd' => CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd'))
    (fun dd dd' : Fin D => fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ))) T
  have h1 := quadForm_fejerGrid_le (bandTheta_pos k hLpos) hθ v
  have h2 := quadForm_abs_le v
    (fun dd dd' : Fin D => CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd')
      - T * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ))) (entErr_nonneg k L D)
    (fun i j => abs_cov_site_sub_le hPNT hk hDL i j)
  have h3 := le_abs_self (∑ i, ∑ j, v i * v j *
    (CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D i) (Fin.castAdd D j)
      - T * fejerGrid (bandTheta k L) ((i : ℤ) - (j : ℤ))))
  have hdom : (1 + domErr k L D) * T = T + D * entErr k L D := by
    unfold domErr; rw [← hTdef]; field_simp
  have h4 := mul_le_mul_of_nonneg_left h1 hT.le
  rw [hs, hdom]
  nlinarith

/-- **Bond domination**: `Σ_{dd,dd'} v_dd v_dd' C^B_{dd,dd'} ≤ (1 + domErr) (L^{1/3}/4) Σ v²`. -/
theorem bond_domination (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * π) (v : Fin D → ℝ) :
    ∑ dd, ∑ dd', v dd * v dd' *
        CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd')
      ≤ (1 + domErr k L D) * ((L : ℝ) ^ ((1 : ℝ) / 3) / 4) * ∑ dd, v dd ^ 2 := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD; simp
  have hLpos : 0 < L := by omega
  have hL : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hT : 0 < (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hL _
  set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hTdef
  have hs := quadForm_split v
    (fun dd dd' => CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd'))
    (fun dd dd' : Fin D => fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ))) (T / 4)
  have h1 := quadForm_fejerGrid_le (bandTheta_pos k hLpos) hθ v
  have h2 := quadForm_abs_le v
    (fun dd dd' : Fin D => CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd')
      - T / 4 * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ)))
    (div_nonneg (entErr_nonneg k L D) (by norm_num : (0 : ℝ) ≤ 4))
    (fun i j => abs_cov_bond_sub_le hPNT hk hDL i j)
  have h3 := le_abs_self (∑ i, ∑ j, v i * v j *
    (CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D i) (Fin.natAdd D j)
      - T / 4 * fejerGrid (bandTheta k L) ((i : ℤ) - (j : ℤ))))
  have hdom : (1 + domErr k L D) * (T / 4) = T / 4 + D * (entErr k L D / 4) := by
    unfold domErr; rw [← hTdef]; field_simp
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ T / 4)
  rw [hs, hdom]
  nlinarith

/-- **Site row sums**: `Σ_{dd'} C_{dd,dd'} ≥ L^{1/3}(1 - fejerTail θ₀ (min dd (D-1-dd) + 1)) - D·entErr`. -/
theorem rowsum_site_ge (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * π) (dd : Fin D) :
    ∑ dd', CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd')
      ≥ (L : ℝ) ^ ((1 : ℝ) / 3) *
          (1 - fejerTail (bandTheta k L) (min (dd : ℕ) (D - 1 - dd) + 1))
        - D * entErr k L D := by
  have hD : 0 < D := Nat.pos_of_ne_zero (fun h => by subst h; exact dd.elim0)
  have hLpos : 0 < L := by omega
  have hT : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hrow := sum_fejerGrid_row_ge (bandTheta_pos k hLpos) hθ dd
  have hentry : ∀ dd' : Fin D,
      (L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ)) - entErr k L D
        ≤ CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd') := by
    intro dd'
    have := abs_cov_site_sub_le hPNT hk hDL dd dd'
    rw [abs_le] at this
    linarith [this.1]
  calc (L : ℝ) ^ ((1 : ℝ) / 3) * (1 - fejerTail (bandTheta k L) (min (dd : ℕ) (D - 1 - dd) + 1))
        - D * entErr k L D
      ≤ (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ dd' : Fin D, fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ))
          - D * entErr k L D := by gcongr
    _ = ∑ dd' : Fin D, ((L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ))
          - entErr k L D) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun dd' _ => hentry dd'

/-- **Bond row sums**:
`Σ_{dd'} C^B_{dd,dd'} ≥ (L^{1/3}/4)(1 - fejerTail θ₀ (min dd (D-1-dd) + 1)) - D·entErr/4`. -/
theorem rowsum_bond_ge (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * π) (dd : Fin D) :
    ∑ dd', CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd')
      ≥ (L : ℝ) ^ ((1 : ℝ) / 3) / 4 *
          (1 - fejerTail (bandTheta k L) (min (dd : ℕ) (D - 1 - dd) + 1))
        - D * entErr k L D / 4 := by
  have hD : 0 < D := Nat.pos_of_ne_zero (fun h => by subst h; exact dd.elim0)
  have hLpos : 0 < L := by omega
  have hT : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) / 4 :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _) (by norm_num)
  have hrow := sum_fejerGrid_row_ge (bandTheta_pos k hLpos) hθ dd
  have hentry : ∀ dd' : Fin D,
      (L : ℝ) ^ ((1 : ℝ) / 3) / 4 * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ))
          - entErr k L D / 4
        ≤ CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd') := by
    intro dd'
    have := abs_cov_bond_sub_le hPNT hk hDL dd dd'
    rw [abs_le] at this
    linarith [this.1]
  calc (L : ℝ) ^ ((1 : ℝ) / 3) / 4 *
          (1 - fejerTail (bandTheta k L) (min (dd : ℕ) (D - 1 - dd) + 1)) - D * entErr k L D / 4
      ≤ (L : ℝ) ^ ((1 : ℝ) / 3) / 4 *
          ∑ dd' : Fin D, fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ))
          - D * entErr k L D / 4 := by gcongr
    _ = ∑ dd' : Fin D, ((L : ℝ) ^ ((1 : ℝ) / 3) / 4 *
          fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ)) - entErr k L D / 4) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun dd' _ => hentry dd'

/-- `Ω² η_k ≤ 2^{-4k}` for `Ω = e^k` (`2 + 4 log 2 ≤ (32/5) √(log 2)`). -/
lemma two_pow_sq_mul_pntEta_le (k : ℕ) :
    (Real.exp 1 ^ k) ^ 2 * pntEta k ≤ (2 : ℝ) ^ (-(4 * k : ℝ)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2k : (Real.exp 1 ^ k) ^ 2 = Real.exp (2 * k) := by
    rw [ePow_eq_exp, ← Real.exp_nat_mul]
    congr 1
  rw [Real.rpow_def_of_pos (by norm_num), h2k, pntEta, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  set s := Real.sqrt (Real.log 2) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = Real.log 2 := Real.mul_self_sqrt hl.le
  have hs1 : 0.8 ≤ s := by nlinarith
  have hs2 : s ≤ 0.84 := by nlinarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hf : 0 ≤ 32 / 5 * s - 2 - 4 * (s * s) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (by linarith : (0 : ℝ) ≤ 1.2 - s)]
  have key : 0 ≤ (k : ℝ) * (32 / 5 * s - 2 - 4 * (s * s)) := mul_nonneg hk hf
  rw [← hss]
  nlinarith

/-- **General size of the domination error**: for `L ≥ 1`, with `x = D L^{-1/3}`,
`domErr + D·entErr/L^{1/3} ≤ (7 K_JY + 1)(x + x² + x³)(2^{-4k} + 2^{2k} L^{-1/3})`. -/
theorem domErr_add_le (k L D : ℕ) (hL : 1 ≤ L) :
    domErr k L D + (D : ℝ) * entErr k L D / (L : ℝ) ^ ((1 : ℝ) / 3)
      ≤ (7 * jyK + 1) *
          ((D : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3) + ((D : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2
            + ((D : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3) *
          ((2 : ℝ) ^ (-(4 * k : ℝ)) + (Real.exp 1 ^ k) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 3)) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hh0 : 0 < (L : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
  have hh1 : (L : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL' (by norm_num)
  have hT0 : 0 < (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
  have hTh : (L : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hL0]; norm_num
  have hLh : (L : ℝ) * ((L : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hL0.ne'
  have halg := domErr_algebra (K := jyK) (a := Real.exp 1 ^ k) (e := pntEta k)
    (e' := (2 : ℝ) ^ (-(4 * k : ℝ))) (h := (L : ℝ) ^ (-(1 : ℝ) / 3))
    (x := (D : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3)) jyK_nonneg (one_le_pow₀ one_le_exp_one)
    (pntEta_nonneg k) (two_pow_sq_mul_pntEta_le k) hh0 hh1 (by positivity)
  refine le_trans (le_of_eq ?_) halg
  unfold domErr entErr
  generalize (L : ℝ) ^ (-(1 : ℝ) / 3) = h at hh0 hTh hLh ⊢
  generalize (L : ℝ) ^ ((1 : ℝ) / 3) = T at hT0 hTh ⊢
  have hLe : (L : ℝ) = 1 / h ^ 3 := by field_simp; linarith
  have hTe : T = 1 / h := by field_simp; linarith
  rw [hTe, hLe]
  field_simp
  ring

/-! ### The side conditions at the band of the rank -/

/-- The band is `1` or satisfies `e^{(8m)³} ≤ ⌊y⌋ + 1`. -/
lemma bandScale_spec' (y : ℝ) :
    bandScale y = 1 ∨ Real.exp 1 ^ ((8 * bandScale y) ^ 3) ≤ (⌊y⌋₊ : ℝ) + 1 := by
  have key : ∀ inst : DecidablePred
      (fun m : ℕ => Real.exp 1 ^ ((8 * m) ^ 3) ≤ (⌊y⌋₊ : ℝ) + 1),
      max 1 (@Nat.findGreatest _ inst ⌊y⌋₊) = 1 ∨
        Real.exp 1 ^ ((8 * max 1 (@Nat.findGreatest _ inst ⌊y⌋₊)) ^ 3) ≤ (⌊y⌋₊ : ℝ) + 1 := by
    intro inst
    rcases Nat.eq_zero_or_pos (@Nat.findGreatest _ inst ⌊y⌋₊) with h | h
    · left; rw [h]; rfl
    · right; rw [max_eq_right h]; exact Nat.findGreatest_of_ne_zero rfl h.ne'
  unfold bandScale
  exact key _

/-- `⌊y_{L+1}⌋ + 1 ≤ 3L` for the edge `y_{L+1}` of the rank `L ≥ 2`. -/
lemma floor_rankEdge_add_one_le {L : ℕ} (hL : 2 ≤ L) :
    (⌊EdgeWindow.rankEdge L⌋₊ : ℝ) + 1 ≤ 3 * L := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hy0 : 0 ≤ EdgeWindow.rankEdge L := by unfold EdgeWindow.rankEdge; positivity
  have hy3 : EdgeWindow.rankEdge L + 1 ≤ 3 * L := by
    unfold EdgeWindow.rankEdge
    have h1 : ((L : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ (L : ℝ) + 1 := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L + 1)
        (by norm_num : (2 : ℝ) / 3 ≤ 1)
      simpa using this
    linarith
  have := Nat.floor_le hy0
  linarith

/-- `(e^k)³ ≤ 3L` at the band `k = rankBand L` of the rank (`L ≥ 9`). -/
lemma two_pow_rankBand_cube_le {L : ℕ} (hL : 9 ≤ L) :
    (Real.exp 1 ^ rankBand L) ^ 3 ≤ 3 * L := by
  have hL' : (9 : ℝ) ≤ L := by exact_mod_cast hL
  have hfl := floor_rankEdge_add_one_le (L := L) (by omega)
  rcases bandScale_spec' (EdgeWindow.rankEdge L) with h1 | hP
  · unfold rankBand
    rw [h1, pow_one]
    have h3 : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three 3
    have h27 : (3 : ℝ) ^ 3 = 27 := by norm_num
    linarith
  · unfold rankBand
    set m := bandScale (EdgeWindow.rankEdge L)
    have h3m : 3 * m ≤ (8 * m) ^ 3 := by
      calc 3 * m ≤ 8 * m := by omega
        _ ≤ (8 * m) ^ 3 := Nat.le_self_pow (by norm_num) _
    calc (Real.exp 1 ^ m) ^ 3 = Real.exp 1 ^ (3 * m) := by rw [← pow_mul, mul_comm]
      _ ≤ Real.exp 1 ^ ((8 * m) ^ 3) := ePow_mono h3m
      _ ≤ (⌊EdgeWindow.rankEdge L⌋₊ : ℝ) + 1 := hP
      _ ≤ 3 * L := hfl

/-- **The band condition** `θ₀ = e^k L^{-1/3} ≤ π` at the band of the rank (`L ≥ 9`). -/
lemma bandTheta_rankBand_le_pi {L : ℕ} (hL : 9 ≤ L) :
    bandTheta (rankBand L) L ≤ π := by
  have hL' : (9 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hθ0 : 0 ≤ bandTheta (rankBand L) L :=
    (bandTheta_pos _ (by omega)).le
  rw [← pow_le_pow_iff_left₀ hθ0 Real.pi_pos.le (by norm_num : (3 : ℕ) ≠ 0)]
  have hh3 : ((L : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 * L = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hL0.ne'
  have hc := two_pow_rankBand_cube_le hL
  have hpi : 3 ≤ π := Real.pi_gt_three.le
  have hpi3 : (27 : ℝ) ≤ π ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hpi 3
    norm_num at this
    linarith
  unfold bandTheta
  rw [mul_pow]
  have hb0 : 0 ≤ ((L : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 := by positivity
  calc (Real.exp 1 ^ rankBand L) ^ 3 * ((L : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3
      ≤ (3 * L) * ((L : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 := mul_le_mul_of_nonneg_right hc hb0
    _ = 3 := by linarith [hh3]
    _ ≤ π ^ 3 := by linarith

/-- **All side conditions hold at the rank's band and depth** for large `L`:
`1 ≤ k`, `4D ≤ L`, `θ₀ ≤ π` (`k = rankBand L`, `D = cornerDepth β L`). -/
theorem band_conditions {n : ℕ} (β : Fin n → ℝ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      1 ≤ rankBand L ∧
      4 * WhiteNoiseLimit.CornerModel.cornerDepth β L ≤ L ∧
      bandTheta (rankBand L) L ≤ π := by
  obtain ⟨L₀, hL₀⟩ := four_cornerDepth_le β
  refine ⟨max 9 L₀, fun L hL => ⟨one_le_bandScale _,
    hL₀ L (le_trans (le_max_right _ _) hL),
    bandTheta_rankBand_le_pi (le_trans (le_max_left _ _) hL)⟩⟩

end MellinAveraging.TridiagE.BandWhite

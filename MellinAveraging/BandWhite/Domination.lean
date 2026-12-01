import Mathlib
import MellinAveraging.BandWhite.FejerCov
import MellinAveraging.WhiteNoiseLimit.CornerModel

/-!
# Domination of the band-limited covariance by white noise (band vs white, §2–§3)

`C = cov (refMDE k L D)` is the covariance of the band-limited (Fejér) Gaussian model at the
depths `< D` below the edge (rows `Fin.castAdd D dd`: sites, rows `Fin.natAdd D dd`: bonds),
`Ω = 2^k`, `h̄ = L^{-1/3}`, `θ₀ = Ω h̄` (`bandTheta k L`), `φ = fejerGrid θ₀` the lattice Fejér
kernel, `entErr k L D` the explicit entrywise error of `FejerCov`, and
`domErr k L D = D · entErr k L D / L^{1/3}`.

Hypotheses: Johnston–Yang (`PNTJohnstonYang`), `1 ≤ k`, `4D ≤ L`; for the quadratic forms and row
sums also `θ₀ ≤ 2π` (`bandTheta k L ≤ 2π`, implied by the band condition `θ₀ ≤ π`).

* `cov_site_bond_eq_zero`: site and bond fields are uncorrelated (disjoint prime windows).
* Entries: `abs_cov_site_le`, `abs_cov_bond_le` (`|C| ≤ L^{1/3} φ + entErr`, resp. `L^{1/3}/4`);
  the sharper difference bounds are `abs_cov_site_sub_le`, `abs_cov_bond_sub_le` (`FejerCov`).
* **Domination** `site_domination`, `bond_domination`:
  `vᵀ C_site v ≤ (1 + domErr) L^{1/3} |v|²`, `vᵀ C_bond v ≤ (1 + domErr) (L^{1/3}/4) |v|²`
  (lattice Fejér domination `quadForm_fejerGrid_le` plus `D · entErr` for the entry errors).
* Row sums: `rowsum_site_ge`, `rowsum_bond_ge`
  (`Σ_{dd'} C_{dd,dd'} ≥ L^{1/3}(1 - fejerTail θ₀ (min dd (D-1-dd) + 1)) - D · entErr`).
* **Size**: `domErr_entErr_small`: at the band `k = rankBand L` and depth `D = cornerDepth β L`,
  `domErr + D·entErr/L^{1/3} ≤ K (1 + log₂ L)^9 (2^{-4k} + 2^{2k} L^{-1/3})`
  (general form `domErr_add_le`, with `D L^{-1/3} ≤ (2|κ_β| + 2)(1 + log₂ L)³`).

Labels: `notes/band_white/PROOF.md` §2 (Domination), §3.
-/

open Real Finset

noncomputable section

namespace MellinAveraging.BandWhite

open MellinAveraging.TridiagDE

/-- **The domination error** `δ = D · entErr / L^{1/3}`. -/
def domErr (k L D : ℕ) : ℝ := D * entErr k L D / (L : ℝ) ^ ((1 : ℝ) / 3)

/-! ### Entries -/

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

/-! ### Quadratic forms -/

/-- `Σ_{ij} v_i v_j A_{ij} = c Σ_{ij} v_i v_j B_{ij} + Σ_{ij} v_i v_j (A_{ij} - c B_{ij})`. -/
lemma quadForm_split {ι : Type*} [Fintype ι] (v : ι → ℝ) (A B : ι → ι → ℝ) (c : ℝ) :
    ∑ i, ∑ j, v i * v j * A i j
      = c * ∑ i, ∑ j, v i * v j * B i j + ∑ i, ∑ j, v i * v j * (A i j - c * B i j) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A quadratic form with entries bounded by `E ≥ 0` on `Fin D`: `|vᵀAv| ≤ D E |v|²`. -/
lemma quadForm_abs_le {D : ℕ} (v : Fin D → ℝ) (A : Fin D → Fin D → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ i j, |A i j| ≤ E) :
    |∑ i, ∑ j, v i * v j * A i j| ≤ D * E * ∑ i, v i ^ 2 := by
  have hcs : (∑ i, |v i|) ^ 2 ≤ D * ∑ i, v i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin D))) (f := fun i => |v i|)
    simpa [sq_abs] using this
  calc |∑ i, ∑ j, v i * v j * A i j| ≤ ∑ i, |∑ j, v i * v j * A i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i * v j * A i j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i| * |v j| * E := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (h i j) (by positivity)
    _ = E * (∑ i, |v i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ E * (D * ∑ i, v i ^ 2) := mul_le_mul_of_nonneg_left hcs hE
    _ = D * E * ∑ i, v i ^ 2 := by ring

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

/-! ### Row sums -/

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

/-! ### The size of the errors -/

/-- `Ω² η_k ≤ 2^{-4k}` (`8 · (4/5) √(log 2) ≥ 6 log 2`). -/
lemma two_pow_sq_mul_pntEta_le (k : ℕ) :
    ((2 : ℝ) ^ k) ^ 2 * pntEta k ≤ (2 : ℝ) ^ (-(4 * k : ℝ)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h2k : ((2 : ℝ) ^ k) ^ 2 = Real.exp (2 * k * Real.log 2) := by
    rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    congr 1; push_cast; ring
  rw [Real.rpow_def_of_pos (by norm_num), h2k, pntEta, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hs0 : 0 ≤ Real.sqrt (Real.log 2) := Real.sqrt_nonneg _
  have hss : Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) = Real.log 2 :=
    Real.mul_self_sqrt hl.le
  have hs1 : Real.sqrt (Real.log 2) ≤ 1 := Real.sqrt_le_one.mpr hl1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key : 0 ≤ (k : ℝ) * Real.sqrt (Real.log 2) * (32 / 5 - 6 * Real.sqrt (Real.log 2)) :=
    mul_nonneg (mul_nonneg hk hs0) (by linarith)
  nlinarith

/-- The algebra behind `domErr_add_le`: for `K ≥ 0`, `a ≥ 1`, `e ≥ 0`, `a²e ≤ e'`, `0 < h ≤ 1`,
`x ≥ 0`. -/
lemma domErr_algebra {K a e e' h x : ℝ} (hK0 : 0 ≤ K) (ha1 : 1 ≤ a) (he0 : 0 ≤ e)
    (hee : a ^ 2 * e ≤ e') (hh0 : 0 < h) (hh1 : h ≤ 1) (hx0 : 0 ≤ x) :
    4 * K / π * (a * e) * (4 * x) + 9 / 2 * K / π * (a ^ 2 * e) * x ^ 2
        + a * h ^ 2 * x ^ 2 / (2 * π) + a ^ 2 * h ^ 2 * x ^ 3 / (6 * π)
      ≤ (7 * K + 1) * (x + x ^ 2 + x ^ 3) * (e' + a ^ 2 * h) := by
  have hpi : 3 ≤ π := Real.pi_gt_three.le
  have hpi0 : 0 < π := Real.pi_pos
  have haa : a ≤ a ^ 2 := by nlinarith
  have hae : a * e ≤ e' := le_trans (mul_le_mul_of_nonneg_right haa he0) hee
  have he'0 : 0 ≤ e' := le_trans (by positivity) hee
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx3 : 0 ≤ x ^ 3 := by positivity
  have ha0 : 0 ≤ a := by linarith
  have t1 : 4 * K / π * (a * e) * (4 * x) ≤ 6 * K * e' * x := by
    have h16 : 16 / π ≤ 6 := by rw [div_le_iff₀ hpi0]; linarith
    have e1 : 4 * K / π * (a * e) * (4 * x) = 16 / π * K * (a * e) * x := by ring
    rw [e1]
    have := mul_le_mul (mul_le_mul h16 (le_refl K) hK0 (by norm_num)) hae (by positivity)
      (by positivity)
    exact mul_le_mul_of_nonneg_right this hx0
  have t2 : 9 / 2 * K / π * (a ^ 2 * e) * x ^ 2 ≤ 2 * K * e' * x ^ 2 := by
    have h9 : 9 / 2 / π ≤ 2 := by rw [div_le_iff₀ hpi0]; linarith
    have e1 : 9 / 2 * K / π * (a ^ 2 * e) * x ^ 2 = 9 / 2 / π * K * (a ^ 2 * e) * x ^ 2 := by ring
    rw [e1]
    have := mul_le_mul (mul_le_mul h9 (le_refl K) hK0 (by norm_num)) hee (by positivity)
      (by positivity)
    exact mul_le_mul_of_nonneg_right this hx2
  have t3 : a * h ^ 2 * x ^ 2 / (2 * π) ≤ a ^ 2 * h * x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : a * h ^ 2 ≤ a ^ 2 * h := mul_le_mul haa hh2 (by positivity) (by positivity)
    have h2 : a * h ^ 2 * x ^ 2 ≤ a ^ 2 * h * x ^ 2 := mul_le_mul_of_nonneg_right h1 hx2
    have h3 : 0 ≤ a ^ 2 * h * x ^ 2 := by positivity
    nlinarith
  have t4 : a ^ 2 * h ^ 2 * x ^ 3 / (6 * π) ≤ a ^ 2 * h * x ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : a ^ 2 * h ^ 2 ≤ a ^ 2 * h := mul_le_mul_of_nonneg_left hh2 (by positivity)
    have h2 : a ^ 2 * h ^ 2 * x ^ 3 ≤ a ^ 2 * h * x ^ 3 := mul_le_mul_of_nonneg_right h1 hx3
    have h3 : 0 ≤ a ^ 2 * h * x ^ 3 := by positivity
    nlinarith
  have expand : (7 * K + 1) * (x + x ^ 2 + x ^ 3) * (e' + a ^ 2 * h)
      = 6 * K * e' * x + 2 * K * e' * x ^ 2 + a ^ 2 * h * x ^ 2 + a ^ 2 * h * x ^ 3
        + (K * e' * x + 5 * K * e' * x ^ 2 + 7 * K * e' * x ^ 3 + e' * (x + x ^ 2 + x ^ 3)
          + 7 * K * (a ^ 2 * h) * (x + x ^ 2 + x ^ 3) + a ^ 2 * h * x) := by ring
  have rest : 0 ≤ K * e' * x + 5 * K * e' * x ^ 2 + 7 * K * e' * x ^ 3 + e' * (x + x ^ 2 + x ^ 3)
      + 7 * K * (a ^ 2 * h) * (x + x ^ 2 + x ^ 3) + a ^ 2 * h * x := by positivity
  rw [expand]
  linarith

/-- **General size of the domination error**: for `L ≥ 1`, with `x = D L^{-1/3}`,
`domErr + D·entErr/L^{1/3} ≤ (7 K_JY + 1)(x + x² + x³)(2^{-4k} + 2^{2k} L^{-1/3})`. -/
theorem domErr_add_le (k L D : ℕ) (hL : 1 ≤ L) :
    domErr k L D + (D : ℝ) * entErr k L D / (L : ℝ) ^ ((1 : ℝ) / 3)
      ≤ (7 * jyK + 1) *
          ((D : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3) + ((D : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2
            + ((D : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3) *
          ((2 : ℝ) ^ (-(4 * k : ℝ)) + ((2 : ℝ) ^ k) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 3)) := by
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
  have halg := domErr_algebra (K := jyK) (a := (2 : ℝ) ^ k) (e := pntEta k)
    (e' := (2 : ℝ) ^ (-(4 * k : ℝ))) (h := (L : ℝ) ^ (-(1 : ℝ) / 3))
    (x := (D : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3)) jyK_nonneg (one_le_pow₀ (by norm_num))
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

/-- The edge depth: `D L^{-1/3} ≤ (2|κ_β| + 2)(1 + log₂ L)³` for `D = cornerDepth β L`, `L ≥ 1`. -/
lemma cornerDepth_mul_le {n : ℕ} (β : Fin n → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    (WhiteNoiseLimit.CornerModel.cornerDepth β L : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3)
      ≤ (2 * |WhiteNoiseLimit.CornerModel.depthConst β| + 2) * (1 + Real.logb 2 L) ^ 3 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set h := (L : ℝ) ^ (-(1 : ℝ) / 3) with hh
  set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hT
  have hh0 : 0 < h := Real.rpow_pos_of_pos hL0 _
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL' (by norm_num)
  have hT0 : 0 ≤ T := Real.rpow_nonneg hL0.le _
  have hTh : T * h = 1 := by
    rw [hT, hh, ← Real.rpow_add hL0]; norm_num
  set κ := WhiteNoiseLimit.CornerModel.depthConst β
  set u := Real.logb 2 (L : ℝ) with hu
  have hu0 : 0 ≤ u := Real.logb_nonneg one_lt_two hL'
  set w := (1 + u) ^ 3 with hw
  have hw1 : 1 ≤ w := one_le_pow₀ (by linarith)
  set y := κ * w * T with hy
  have hceil : (⌈y⌉₊ : ℝ) ≤ |κ| * w * T + 1 := by
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [Nat.ceil_eq_zero.mpr hy0]; push_cast; positivity
    · have := Nat.ceil_lt_add_one hy0.le
      have hyabs : y ≤ |κ| * w * T := by
        rw [hy]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self κ)
          (by linarith)) hT0
      linarith
  have hD : (WhiteNoiseLimit.CornerModel.cornerDepth β L : ℝ) = 2 * (⌈y⌉₊ : ℝ) := by
    unfold WhiteNoiseLimit.CornerModel.cornerDepth
    push_cast
    rfl
  rw [hD]
  calc 2 * (⌈y⌉₊ : ℝ) * h ≤ 2 * (|κ| * w * T + 1) * h := by gcongr
    _ = 2 * |κ| * w * (T * h) + 2 * h := by ring
    _ = 2 * |κ| * w + 2 * h := by rw [hTh]; ring
    _ ≤ 2 * |κ| * w + 2 * w := by linarith
    _ = (2 * |κ| + 2) * w := by ring

/-- **The domination and entry errors are small** at the band `k = rankBand L` and the depth
`D = cornerDepth β L`:
`domErr + D · entErr / L^{1/3} ≤ K (1 + log₂ L)^A (2^{-4k} + 2^{2k} L^{-1/3})` (with `A = 9`). -/
theorem domErr_entErr_small {n : ℕ} (β : Fin n → ℝ) (_hβ : ∀ a, 0 < β a) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      domErr (WhiteNoiseLimit.CornerModel.rankBand L) L (WhiteNoiseLimit.CornerModel.cornerDepth β L)
        + (WhiteNoiseLimit.CornerModel.cornerDepth β L : ℝ) *
            entErr (WhiteNoiseLimit.CornerModel.rankBand L) L
              (WhiteNoiseLimit.CornerModel.cornerDepth β L) / (L : ℝ) ^ ((1 : ℝ) / 3)
      ≤ K * (1 + Real.logb 2 L) ^ A *
          ((2 : ℝ) ^ (-(4 * WhiteNoiseLimit.CornerModel.rankBand L : ℝ))
            + (2 : ℝ) ^ (2 * WhiteNoiseLimit.CornerModel.rankBand L : ℝ) *
                (L : ℝ) ^ (-(1 / 3 : ℝ))) := by
  set C₁ := 2 * |WhiteNoiseLimit.CornerModel.depthConst β| + 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨(7 * jyK + 1) * (C₁ + C₁ ^ 2 + C₁ ^ 3), 9, 1, fun L hL => ?_⟩
  set k := WhiteNoiseLimit.CornerModel.rankBand L
  set D := WhiteNoiseLimit.CornerModel.cornerDepth β L
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have key := domErr_add_le k L D hL
  set x := (D : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxw := cornerDepth_mul_le β hL
  rw [← hx] at hxw
  set u := Real.logb 2 (L : ℝ) with hu
  have hu0 : 0 ≤ u := Real.logb_nonneg one_lt_two hL'
  set w := (1 + u) ^ 3 with hw
  have hw1 : 1 ≤ w := one_le_pow₀ (by linarith)
  have hpow : (1 + u) ^ (9 : ℝ) = w ^ 3 := by
    rw [hw, ← pow_mul, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsum : x + x ^ 2 + x ^ 3 ≤ (C₁ + C₁ ^ 2 + C₁ ^ 3) * w ^ 3 := by
    have h1 : x ≤ C₁ * w ^ 3 := le_trans hxw
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hw1 (by norm_num)) hC₁0)
    have h2 : x ^ 2 ≤ C₁ ^ 2 * w ^ 3 := by
      have : x ^ 2 ≤ (C₁ * w) ^ 2 := pow_le_pow_left₀ hx0 hxw 2
      nlinarith [mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hw1 (by norm_num : 2 ≤ 3)) (sq_nonneg C₁)]
    have h3 : x ^ 3 ≤ C₁ ^ 3 * w ^ 3 := by
      have : x ^ 3 ≤ (C₁ * w) ^ 3 := pow_le_pow_left₀ hx0 hxw 3
      nlinarith
    linarith
  have hrhs : (2 : ℝ) ^ (-(4 * k : ℝ)) + ((2 : ℝ) ^ k) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 3)
      = (2 : ℝ) ^ (-(4 * k : ℝ)) + (2 : ℝ) ^ (2 * k : ℝ) * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
    congr 1
    rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul',
      show -(1 / 3 : ℝ) = -(1 : ℝ) / 3 by ring]
  have hpos : 0 ≤ (2 : ℝ) ^ (-(4 * k : ℝ)) + ((2 : ℝ) ^ k) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 3) := by
    positivity
  have hK0 : 0 ≤ 7 * jyK + 1 := by have := jyK_nonneg; linarith
  rw [hpow, ← hrhs]
  calc _ ≤ (7 * jyK + 1) * (x + x ^ 2 + x ^ 3) *
          ((2 : ℝ) ^ (-(4 * k : ℝ)) + ((2 : ℝ) ^ k) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 3)) := key
    _ ≤ (7 * jyK + 1) * ((C₁ + C₁ ^ 2 + C₁ ^ 3) * w ^ 3) *
          ((2 : ℝ) ^ (-(4 * k : ℝ)) + ((2 : ℝ) ^ k) ^ 2 * (L : ℝ) ^ (-(1 : ℝ) / 3)) := by
        gcongr
    _ = _ := by ring

/-! ### The side conditions at the band of the rank -/

/-- `D ≤ 2 (|κ_β| (1 + log₂ L)³ L^{1/3} + 1)` for `D = cornerDepth β L`, `L ≥ 1`. -/
lemma cornerDepth_le {n : ℕ} (β : Fin n → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    (WhiteNoiseLimit.CornerModel.cornerDepth β L : ℝ)
      ≤ 2 * (|WhiteNoiseLimit.CornerModel.depthConst β| * (1 + Real.logb 2 L) ^ 3
          * (L : ℝ) ^ ((1 : ℝ) / 3) + 1) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hT0 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  have hu0 : 0 ≤ Real.logb 2 (L : ℝ) := Real.logb_nonneg one_lt_two hL'
  have hw0 : 0 ≤ (1 + Real.logb 2 (L : ℝ)) ^ 3 := by positivity
  set y := WhiteNoiseLimit.CornerModel.depthConst β * (1 + Real.logb 2 L) ^ 3
    * (L : ℝ) ^ ((1 : ℝ) / 3) with hy
  have hceil : (⌈y⌉₊ : ℝ) ≤ |WhiteNoiseLimit.CornerModel.depthConst β| *
      (1 + Real.logb 2 L) ^ 3 * (L : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [Nat.ceil_eq_zero.mpr hy0]; push_cast; positivity
    · have := Nat.ceil_lt_add_one hy0.le
      have hyabs : y ≤ |WhiteNoiseLimit.CornerModel.depthConst β| *
          (1 + Real.logb 2 L) ^ 3 * (L : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [hy]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hw0) hT0
      linarith
  have hD : (WhiteNoiseLimit.CornerModel.cornerDepth β L : ℝ) = 2 * (⌈y⌉₊ : ℝ) := by
    unfold WhiteNoiseLimit.CornerModel.cornerDepth
    push_cast
    rfl
  rw [hD]
  linarith

/-- **The depth is small**: `4 · cornerDepth β L ≤ L` for all large `L`. -/
theorem four_cornerDepth_le {n : ℕ} (β : Fin n → ℝ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 4 * WhiteNoiseLimit.CornerModel.cornerDepth β L ≤ L := by
  set κ := |WhiteNoiseLimit.CornerModel.depthConst β| with hκ
  have hκ0 : 0 ≤ κ := abs_nonneg _
  set c : ℝ := 21952 * κ + 8 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨max 1 ⌈c ^ 3⌉₊, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLc : c ^ 3 ≤ (L : ℝ) := le_trans (Nat.le_ceil _)
    (by exact_mod_cast le_trans (le_max_right _ _) hL)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  set t := (L : ℝ) ^ ((1 : ℝ) / 9) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hL' (by norm_num)
  have ht9 : t ^ 9 = L := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have ht3 : (L : ℝ) ^ ((1 : ℝ) / 3) = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hlog : Real.log L ≤ 9 * t := by
    have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 1 / 9)
    rw [← ht] at this
    linarith [show t / (1 / 9) = 9 * t by ring]
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hu : Real.logb 2 L ≤ 13 * t := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hu0 : 0 ≤ Real.logb 2 (L : ℝ) := Real.logb_nonneg one_lt_two hL'
  have hw : (1 + Real.logb 2 L) ^ 3 ≤ 2744 * t ^ 3 := by
    have h1 : 1 + Real.logb 2 L ≤ 14 * t := by linarith
    calc (1 + Real.logb 2 L) ^ 3 ≤ (14 * t) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
      _ = 2744 * t ^ 3 := by ring
  have hD := cornerDepth_le β hL1
  rw [← hκ, ht3] at hD
  have hct : c ≤ t ^ 3 := by
    rw [← pow_le_pow_iff_left₀ hc0 (by positivity) (by norm_num : (3 : ℕ) ≠ 0)]
    calc c ^ 3 ≤ L := hLc
      _ = (t ^ 3) ^ 3 := by rw [← pow_mul]; exact ht9.symm
  have ht6 : 1 ≤ t ^ 6 := one_le_pow₀ ht1
  have key : 4 * (WhiteNoiseLimit.CornerModel.cornerDepth β L : ℝ) ≤ L := by
    calc 4 * (WhiteNoiseLimit.CornerModel.cornerDepth β L : ℝ)
        ≤ 8 * (κ * (1 + Real.logb 2 L) ^ 3 * t ^ 3 + 1) := by linarith
      _ ≤ 8 * (κ * (2744 * t ^ 3) * t ^ 3 + 1) := by gcongr
      _ = 21952 * κ * t ^ 6 + 8 := by ring
      _ ≤ c * t ^ 6 := by rw [hc]; nlinarith
      _ ≤ t ^ 3 * t ^ 6 := mul_le_mul_of_nonneg_right hct (by positivity)
      _ = L := by rw [← pow_add]; exact ht9
  exact_mod_cast key

/-- The band is `1` or satisfies `2^{(8m)³} ≤ y`. -/
lemma bandScale_spec' (y : ℝ) :
    CornerPhase.bandScale y = 1 ∨ (2 : ℝ) ^ ((8 * CornerPhase.bandScale y) ^ 3) ≤ y := by
  have key : ∀ inst : DecidablePred (fun m : ℕ => (2 : ℝ) ^ ((8 * m) ^ 3) ≤ y),
      max 1 (@Nat.findGreatest _ inst ⌊y⌋₊) = 1 ∨
        (2 : ℝ) ^ ((8 * max 1 (@Nat.findGreatest _ inst ⌊y⌋₊)) ^ 3) ≤ y := by
    intro inst
    rcases Nat.eq_zero_or_pos (@Nat.findGreatest _ inst ⌊y⌋₊) with h | h
    · left; rw [h]; rfl
    · right; rw [max_eq_right h]; exact Nat.findGreatest_of_ne_zero rfl h.ne'
  unfold CornerPhase.bandScale
  exact key _

/-- `(2^k)³ ≤ 3L` at the band `k = rankBand L` of the rank (`L ≥ 3`). -/
lemma two_pow_rankBand_cube_le {L : ℕ} (hL : 3 ≤ L) :
    ((2 : ℝ) ^ WhiteNoiseLimit.CornerModel.rankBand L) ^ 3 ≤ 3 * L := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hy3 : EdgeWindow.rankEdge L ≤ 3 * L := by
    unfold EdgeWindow.rankEdge
    have h1 : ((L : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ (L : ℝ) + 1 := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L + 1)
        (by norm_num : (2 : ℝ) / 3 ≤ 1)
      simpa using this
    linarith
  rcases bandScale_spec' (EdgeWindow.rankEdge L) with h1 | hP
  · unfold WhiteNoiseLimit.CornerModel.rankBand
    rw [h1]
    norm_num
    linarith
  · unfold WhiteNoiseLimit.CornerModel.rankBand
    set m := CornerPhase.bandScale (EdgeWindow.rankEdge L)
    have h3m : 3 * m ≤ (8 * m) ^ 3 := by
      calc 3 * m ≤ 8 * m := by omega
        _ ≤ (8 * m) ^ 3 := Nat.le_self_pow (by norm_num) _
    calc ((2 : ℝ) ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ ((8 * m) ^ 3) := pow_le_pow_right₀ (by norm_num) h3m
      _ ≤ EdgeWindow.rankEdge L := hP
      _ ≤ 3 * L := hy3

/-- **The band condition** `θ₀ = 2^k L^{-1/3} ≤ π` at the band of the rank (`L ≥ 3`). -/
lemma bandTheta_rankBand_le_pi {L : ℕ} (hL : 3 ≤ L) :
    bandTheta (WhiteNoiseLimit.CornerModel.rankBand L) L ≤ π := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hθ0 : 0 ≤ bandTheta (WhiteNoiseLimit.CornerModel.rankBand L) L :=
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
  calc ((2 : ℝ) ^ WhiteNoiseLimit.CornerModel.rankBand L) ^ 3 * ((L : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3
      ≤ (3 * L) * ((L : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 := mul_le_mul_of_nonneg_right hc hb0
    _ = 3 := by linarith [hh3]
    _ ≤ π ^ 3 := by linarith

/-- **All side conditions hold at the rank's band and depth** for large `L`:
`1 ≤ k`, `4D ≤ L`, `θ₀ ≤ π` (`k = rankBand L`, `D = cornerDepth β L`). -/
theorem band_conditions {n : ℕ} (β : Fin n → ℝ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      1 ≤ WhiteNoiseLimit.CornerModel.rankBand L ∧
      4 * WhiteNoiseLimit.CornerModel.cornerDepth β L ≤ L ∧
      bandTheta (WhiteNoiseLimit.CornerModel.rankBand L) L ≤ π := by
  obtain ⟨L₀, hL₀⟩ := four_cornerDepth_le β
  refine ⟨max 3 L₀, fun L hL => ⟨WhiteNoiseLimit.CornerInputs.one_le_bandScale _,
    hL₀ L (le_trans (le_max_right _ _) hL),
    bandTheta_rankBand_le_pi (le_trans (le_max_left _ _) hL)⟩⟩

end MellinAveraging.BandWhite

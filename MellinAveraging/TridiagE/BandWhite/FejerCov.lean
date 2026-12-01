import Mathlib
import MellinAveraging.BandWhite.FejerCov
import MellinAveraging.TridiagE.Model

/-!
# The covariance of the band-limited Gaussian model with `Ω = e^k`, entry by entry

The analogue of `BandWhite.FejerCov` for the model of `TridiagE.Model` (`Ω = e^k`,
`Q = 2^{(8k)²}`, `h̄ = L^{-1/3}`, `θ₀ = Ω h̄`). Every declaration below shadows the one of the
same name in `MellinAveraging.BandWhite`; the window geometry (`abs_ySpacing_window_le`,
`pref_prod_bounds`, `entry_core`, …), the prime windows and the PNT factor `pntEta` (it involves
only `Q`) are reused.

* Exact covariances `cov_site_eq`, `cov_bond_eq` (kernels `κ^F_Q`, `κ^F_{4Q}` at `Ω = e^k`),
  `cov_site_bond_eq_zero'`.
* `bandTheta k L = e^k L^{-1/3}`, `entErr` (the same formula with `Ω = e^k`).
* `abs_cov_site_sub_le`, `abs_cov_bond_sub_le`: `|C - L^{1/3} φ| ≤ entErr`, `|C^B - (L^{1/3}/4) φ| ≤
  entErr/4`, `φ = fejerGrid θ₀`.
-/

open Real Finset

noncomputable section

namespace MellinAveraging.TridiagE.BandWhite

open MellinAveraging.TridiagDE MellinAveraging.BandWhite

/-- On the site primes: `α_p²/2 = (Ω/π)(log p/p)(1 - log(p/Q))`, `ω_p = Ω log(p/Q)`. -/
lemma ampV_sq_of_mem {k p : ℕ} (hp : p ∈ PrimeNoise.primeWindow k) :
    ampV k p ^ 2 / 2 = Real.exp 1 ^ k / π *
        (Real.log p / p * (1 - Real.log (p / (2 : ℝ) ^ ((8 * k) ^ 2)))) ∧
      omegaDE k p = Real.exp 1 ^ k * Real.log (p / (2 : ℝ) ^ ((8 * k) ^ 2)) := by
  have hW := not_mem_primeWindowW_of_mem hp
  have hom : omegaDE k p = Real.exp 1 ^ k * Real.log (p / (2 : ℝ) ^ ((8 * k) ^ 2)) := by
    unfold omegaDE; simp only [hW, ↓reduceIte]; rfl
  refine ⟨?_, hom⟩
  have hQ : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  have hp' := hp
  unfold PrimeNoise.primeWindow at hp'
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
  have h1 : (p : ℝ) ≤ Real.exp 1 * 2 ^ ((8 * k) ^ 2) :=
    le_trans (by exact_mod_cast hp'.1.2) (Nat.floor_le (by positivity))
  have hlog1 : Real.log (p / (2 : ℝ) ^ ((8 * k) ^ 2)) ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hQ]; linarith)
  have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  unfold ampV ampDE
  simp only [hp, ↓reduceIte]
  rw [Real.sq_sqrt, hom]
  · have h2k : Real.exp 1 ^ k ≠ 0 := by positivity
    field_simp
  · rw [hom, mul_div_cancel_left₀ _ (by positivity : Real.exp 1 ^ k ≠ 0)]
    have : 0 ≤ 1 - Real.log (p / (2 : ℝ) ^ ((8 * k) ^ 2)) := by linarith
    positivity

/-- On the bond primes: `α_p²/2 = (Ω/π)(log p/p)(1 - log(p/4Q))`, `ω_p = Ω log(p/4Q)`. -/
lemma ampW_sq_of_mem {k p : ℕ} (hp : p ∈ primeWindowW k) :
    ampW k p ^ 2 / 2 = Real.exp 1 ^ k / π *
        (Real.log p / p * (1 - Real.log (p / ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))))) ∧
      omegaDE k p = Real.exp 1 ^ k * Real.log (p / ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))) := by
  have hom : omegaDE k p = Real.exp 1 ^ k * Real.log (p / ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))) := by
    unfold omegaDE; simp only [hp, ↓reduceIte]; rfl
  refine ⟨?_, hom⟩
  have hQ : (0 : ℝ) < 4 * 2 ^ ((8 * k) ^ 2) := by positivity
  have hp' := hp
  unfold primeWindowW at hp'
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
  have h1 : (p : ℝ) ≤ 4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) :=
    le_trans (by exact_mod_cast hp'.1.2) (Nat.floor_le (by positivity))
  have hlog1 : Real.log (p / ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))) ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hQ]; linarith)
  have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  unfold ampW ampDE
  simp only [hp, ↓reduceIte]
  rw [Real.sq_sqrt, hom]
  · have h2k : Real.exp 1 ^ k ≠ 0 := by positivity
    field_simp
  · rw [hom, mul_div_cancel_left₀ _ (by positivity : Real.exp 1 ^ k ≠ 0)]
    have : 0 ≤ 1 - Real.log (p / ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))) := by linarith
    positivity

lemma ampV_eq_zero {k p : ℕ} (hp : p ∉ PrimeNoise.primeWindow k) : ampV k p = 0 := by
  unfold ampV; simp only [hp, ↓reduceIte]

lemma ampW_eq_zero {k p : ℕ} (hp : p ∉ primeWindowW k) : ampW k p = 0 := by
  unfold ampW; simp only [hp, ↓reduceIte]

lemma ampV_mul_ampW (k p : ℕ) : ampV k p * ampW k p = 0 := by
  by_cases hp : p ∈ PrimeNoise.primeWindow k
  · rw [ampW_eq_zero (not_mem_primeWindowW_of_mem hp), mul_zero]
  · rw [ampV_eq_zero hp, zero_mul]

/-- **Site–site covariance**: `C_{dd,dd'} = c_dd c_dd' κ^F_Q(y_dd - y_dd')`. -/
theorem cov_site_eq (k L D : ℕ) (dd dd' : Fin D) :
    CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd') =
      prefS L dd * prefS L dd' * fejerKappa (Real.exp 1 ^ k) ((2 : ℝ) ^ ((8 * k) ^ 2))
        (PrimeNoise.primeWindow k) (posS L dd - posS L dd') := by
  unfold CorrelatedDiag.cov refMDE
  simp only [Fin.append_left]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ p : primeWindowDE k,
      ∑ t : Bool, (prefS L dd * (ampV k p / √2) *
          (if t then Real.sin (omegaDE k p * posS L dd) else Real.cos (omegaDE k p * posS L dd))) *
        (prefS L dd' * (ampV k p / √2) *
          (if t then Real.sin (omegaDE k p * posS L dd') else Real.cos (omegaDE k p * posS L dd')))
      = prefS L dd * prefS L dd' *
          (ampV k p ^ 2 / 2 * Real.cos (omegaDE k p * (posS L dd - posS L dd'))) := by
    intro p
    have := pair_sum_bool (ampV k p) (ampV k p) (omegaDE k p * posS L dd)
      (omegaDE k p * posS L dd')
    rw [show omegaDE k p * posS L dd - omegaDE k p * posS L dd'
      = omegaDE k p * (posS L dd - posS L dd') by ring] at this
    calc _ = prefS L dd * prefS L dd' * ∑ t : Bool, (ampV k p / √2 *
            (if t then Real.sin (omegaDE k p * posS L dd)
              else Real.cos (omegaDE k p * posS L dd))) *
          (ampV k p / √2 * (if t then Real.sin (omegaDE k p * posS L dd')
              else Real.cos (omegaDE k p * posS L dd'))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
      _ = _ := by rw [this]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  set z := posS L dd - posS L dd'
  set g : ℕ → ℝ := fun p => ampV k p ^ 2 / 2 * Real.cos (omegaDE k p * z) with hg
  change ∑ p : primeWindowDE k, g p = _
  rw [Finset.sum_coe_sort (primeWindowDE k) g]
  have hsub : PrimeNoise.primeWindow k ⊆ primeWindowDE k := Finset.subset_union_left
  rw [← Finset.sum_subset hsub (fun p _ hp => by simp only [hg, ampV_eq_zero hp]; ring)]
  unfold fejerKappa
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := ampV_sq_of_mem hp
  simp only [hg]
  rw [h1, h2]
  ring

/-- **Bond–bond covariance**: `C^B_{dd,dd'} = c^B_dd c^B_dd' κ^F_{4Q}(y^B_dd - y^B_dd')`. -/
theorem cov_bond_eq (k L D : ℕ) (dd dd' : Fin D) :
    CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd') =
      prefB L dd * prefB L dd' * fejerKappa (Real.exp 1 ^ k) ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))
        (primeWindowW k) (posB L dd - posB L dd') := by
  unfold CorrelatedDiag.cov refMDE
  simp only [Fin.append_right]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ p : primeWindowDE k,
      ∑ t : Bool, (prefB L dd * (ampW k p / √2) *
          (if t then Real.sin (omegaDE k p * posB L dd) else Real.cos (omegaDE k p * posB L dd))) *
        (prefB L dd' * (ampW k p / √2) *
          (if t then Real.sin (omegaDE k p * posB L dd') else Real.cos (omegaDE k p * posB L dd')))
      = prefB L dd * prefB L dd' *
          (ampW k p ^ 2 / 2 * Real.cos (omegaDE k p * (posB L dd - posB L dd'))) := by
    intro p
    have := pair_sum_bool (ampW k p) (ampW k p) (omegaDE k p * posB L dd)
      (omegaDE k p * posB L dd')
    rw [show omegaDE k p * posB L dd - omegaDE k p * posB L dd'
      = omegaDE k p * (posB L dd - posB L dd') by ring] at this
    calc _ = prefB L dd * prefB L dd' * ∑ t : Bool, (ampW k p / √2 *
            (if t then Real.sin (omegaDE k p * posB L dd)
              else Real.cos (omegaDE k p * posB L dd))) *
          (ampW k p / √2 * (if t then Real.sin (omegaDE k p * posB L dd')
              else Real.cos (omegaDE k p * posB L dd'))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
      _ = _ := by rw [this]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  set z := posB L dd - posB L dd'
  set g : ℕ → ℝ := fun p => ampW k p ^ 2 / 2 * Real.cos (omegaDE k p * z) with hg
  change ∑ p : primeWindowDE k, g p = _
  rw [Finset.sum_coe_sort (primeWindowDE k) g]
  have hsub : primeWindowW k ⊆ primeWindowDE k := Finset.subset_union_right
  rw [← Finset.sum_subset hsub (fun p _ hp => by simp only [hg, ampW_eq_zero hp]; ring)]
  unfold fejerKappa
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := ampW_sq_of_mem hp
  simp only [hg]
  rw [h1, h2]
  ring

/-- **Site–bond covariance vanishes** (disjoint prime windows). -/
theorem cov_site_bond_eq_zero' (k L D : ℕ) (dd dd' : Fin D) :
    CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.natAdd D dd') = 0 := by
  unfold CorrelatedDiag.cov refMDE
  simp only [Fin.append_left, Fin.append_right]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h := ampV_mul_ampW k l.1
  calc _ = (ampV k l.1 * ampW k l.1) * (prefS L dd * prefB L dd' / (√2 * √2) *
        (if l.2 then Real.sin (omegaDE k l.1 * posS L dd) else Real.cos (omegaDE k l.1 * posS L dd)) *
        (if l.2 then Real.sin (omegaDE k l.1 * posB L dd') else Real.cos (omegaDE k l.1 * posB L dd'))) := by
        ring
    _ = 0 := by rw [h, zero_mul]

/-- `θ₀ = e^k L^{-1/3}`. -/
def bandTheta (k L : ℕ) : ℝ := Real.exp 1 ^ k * (L : ℝ) ^ (-(1 : ℝ) / 3)

/-- **The explicit entrywise error** (`Ω = e^k`, `h̄ = L^{-1/3}`):
`entErr = 2 (Ω/π) K_JY η_k (4 + (9/8) Ω h̄ D) + (D/(2L)) Ω/(2π) + Ω²/(6π) · h̄ D²/(2L)`
(PNT piece, prefactor piece, spacing piece). -/
def entErr (k L D : ℕ) : ℝ :=
  2 * (Real.exp 1 ^ k / π * jyK * pntEta k *
      (4 + Real.exp 1 ^ k * (9 / 8 * (L : ℝ) ^ (-(1 : ℝ) / 3) * D)))
    + D / (2 * L) * (Real.exp 1 ^ k / (2 * π))
    + (Real.exp 1 ^ k) ^ 2 / (6 * π) * ((L : ℝ) ^ (-(1 : ℝ) / 3) * D ^ 2 / (2 * L))

lemma entErr_nonneg (k L D : ℕ) : 0 ≤ entErr k L D := by
  unfold entErr
  have := jyK_nonneg
  have := pntEta_nonneg k
  positivity

/-- The Johnston–Yang PNT comparison for the site window. -/
lemma abs_fejerKappa_site_le (hPNT : PNTJohnstonYang) {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    |fejerKappa (Real.exp 1 ^ k) ((2 : ℝ) ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) z
        - fejer (Real.exp 1 ^ k) z|
      ≤ Real.exp 1 ^ k / π * jyK * pntEta k * (4 + Real.exp 1 ^ k * |z|) := by
  have h := abs_fejerKappa_sub_fejer_le (pntErrorTerm_jy hPNT) (by norm_num) (two_le_Q k hk)
    (by positivity : (0 : ℝ) < Real.exp 1 ^ k) z
  rw [← primeWindow_eq, PrimeNoise.sqrt_log_Q] at h
  unfold pntEta
  exact h

/-- The Johnston–Yang PNT comparison for the bond window (`Q' = 4Q`). -/
lemma abs_fejerKappa_bond_le (hPNT : PNTJohnstonYang) {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    |fejerKappa (Real.exp 1 ^ k) ((4 : ℝ) * 2 ^ ((8 * k) ^ 2)) (primeWindowW k) z
        - fejer (Real.exp 1 ^ k) z|
      ≤ Real.exp 1 ^ k / π * jyK * pntEta k * (4 + Real.exp 1 ^ k * |z|) := by
  have hQ := two_le_Q k hk
  have h := abs_fejerKappa_sub_fejer_le (pntErrorTerm_jy hPNT) (by norm_num)
    (by linarith : (2 : ℝ) ≤ 4 * 2 ^ ((8 * k) ^ 2)) (by positivity : (0 : ℝ) < Real.exp 1 ^ k) z
  rw [← primeWindowW_eq] at h
  refine le_trans h ?_
  have hη : Real.exp (-(4 / 5) * Real.sqrt (Real.log ((4 : ℝ) * 2 ^ ((8 * k) ^ 2)))) ≤ pntEta k := by
    unfold pntEta
    rw [← PrimeNoise.sqrt_log_Q]
    refine Real.exp_le_exp.mpr ?_
    have : Real.sqrt (Real.log ((2 : ℝ) ^ ((8 * k) ^ 2)))
        ≤ Real.sqrt (Real.log ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))
    linarith
  have hK := jyK_nonneg
  have h4 : 0 ≤ 4 + Real.exp 1 ^ k * |z| := by positivity
  have hc : 0 ≤ Real.exp 1 ^ k / π * jyK := by positivity
  calc Real.exp 1 ^ k / π * jyK *
        Real.exp (-(4 / 5) * Real.sqrt (Real.log ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))))
        * (4 + Real.exp 1 ^ k * |z|)
      ≤ Real.exp 1 ^ k / π * jyK * pntEta k * (4 + Real.exp 1 ^ k * |z|) := by gcongr

/-- `L^{1/3} φ_{θ₀}(n) = F_Ω(h̄ n)` with `h̄ = L^{-1/3}`, `θ₀ = Ω h̄`. -/
lemma rpow_third_mul_fejerGrid {k L : ℕ} (hL : 0 < L) (n : ℤ) :
    (L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) n
      = fejer (Real.exp 1 ^ k) ((L : ℝ) ^ (-(1 : ℝ) / 3) * n) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hb : (0 : ℝ) < (L : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hL' _
  unfold bandTheta
  rw [fejerGrid_eq_fejer (by positivity) hb, ← mul_assoc, ← Real.rpow_add hL']
  norm_num

/-- **Site entries**: `|C_{dd,dd'} - L^{1/3} φ_{θ₀}(dd - dd')| ≤ entErr k L D`
(`k ≥ 1`, `4D ≤ L`). -/
theorem abs_cov_site_sub_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (dd dd' : Fin D) :
    |CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd')
        - (L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ))|
      ≤ entErr k L D := by
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact dd.elim0)
  have hLpos : 0 < L := by omega
  have hL : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hDr : (D : ℝ) ≤ L / 4 := by
    have : (4 * D : ℝ) ≤ L := by exact_mod_cast hDL
    linarith
  have hdd : (dd : ℕ) < D := dd.isLt
  have hdd' : (dd' : ℕ) < D := dd'.isLt
  have hddr : ((dd : ℕ) : ℝ) ≤ D := by exact_mod_cast hdd.le
  have hddr' : ((dd' : ℕ) : ℝ) ≤ D := by exact_mod_cast hdd'.le
  set Ω : ℝ := Real.exp 1 ^ k with hΩ
  have hΩ0 : 0 < Ω := by positivity
  set hb : ℝ := (L : ℝ) ^ (-(1 : ℝ) / 3) with hhb
  have hb0 : 0 < hb := Real.rpow_pos_of_pos hL _
  rw [cov_site_eq, rpow_third_mul_fejerGrid hLpos]
  -- the grid point, with `m = dd' - dd`
  have hgrid : fejer Ω (hb * (((dd : ℤ) - (dd' : ℤ) : ℤ) : ℝ))
      = fejer Ω (hb * (((dd' : ℕ) : ℝ) - ((dd : ℕ) : ℝ))) := by
    rw [← fejer_neg]; congr 1; push_cast; ring
  rw [hgrid]
  -- positions
  set z := posS L dd - posS L dd' with hz
  have hzpos : z = 3 / 2 * ((L : ℝ) - (dd : ℕ)) ^ ((2 : ℝ) / 3)
      - 3 / 2 * ((L : ℝ) - (dd' : ℕ)) ^ ((2 : ℝ) / 3) := by
    rw [hz]; unfold posS
    rw [ySite_depth (by omega), ySite_depth (by omega)]
    ring
  have hsp := abs_ySpacing_window_le hL (by positivity : (0 : ℝ) ≤ D) hDr
    (s := (L : ℝ) - (dd : ℕ)) (t := (L : ℝ) - (dd' : ℕ)) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [← hhb] at hsp
  have hzm : |z - hb * (((dd' : ℕ) : ℝ) - ((dd : ℕ) : ℝ))| ≤ hb * (D : ℝ) ^ 2 / (2 * L) := by
    rw [hzpos]
    calc _ = |3 / 2 * ((L : ℝ) - (dd : ℕ)) ^ ((2 : ℝ) / 3)
            - 3 / 2 * ((L : ℝ) - (dd' : ℕ)) ^ ((2 : ℝ) / 3)
            - hb * (((L : ℝ) - (dd : ℕ)) - ((L : ℝ) - (dd' : ℕ)))| := by congr 1; ring
      _ ≤ hb * ((D : ℝ) / (2 * L)) * D := hsp
      _ = hb * (D : ℝ) ^ 2 / (2 * L) := by ring
  -- prefactors
  have hP := pref_prod_bounds hL hDr (Nat.cast_nonneg (dd : ℕ)) hddr (Nat.cast_nonneg (dd' : ℕ))
    hddr'
  have hPdef : prefS L dd * prefS L dd'
      = ((L : ℝ) / ((L : ℝ) - (dd : ℕ))) ^ ((1 : ℝ) / 6)
        * ((L : ℝ) / ((L : ℝ) - (dd' : ℕ))) ^ ((1 : ℝ) / 6) := rfl
  have hDL8 : (D : ℝ) / (2 * L) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hP1 : |prefS L dd * prefS L dd' - 1| ≤ (D : ℝ) / (2 * L) := by
    rw [hPdef, abs_of_nonneg (by linarith [hP.1])]; linarith [hP.2]
  have hP3 : prefS L dd * prefS L dd' ≤ 2 := by rw [hPdef]; linarith [hP.2]
  have hP2 : 0 ≤ prefS L dd * prefS L dd' := by rw [hPdef]; linarith [hP.1]
  -- the PNT piece
  have hκ := abs_fejerKappa_site_le hPNT hk z
  have hzabs : |z| ≤ 9 / 8 * hb * D := by
    have hm : |((dd' : ℕ) : ℝ) - ((dd : ℕ) : ℝ)| ≤ D := abs_sub_le_iff.2
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) (dd : ℕ)],
        by linarith [Nat.cast_nonneg (α := ℝ) (dd' : ℕ)]⟩
    have h1 : |z| ≤ |hb * (((dd' : ℕ) : ℝ) - ((dd : ℕ) : ℝ))|
        + |z - hb * (((dd' : ℕ) : ℝ) - ((dd : ℕ) : ℝ))| := by
      have := abs_add_le (hb * (((dd' : ℕ) : ℝ) - ((dd : ℕ) : ℝ)))
        (z - hb * (((dd' : ℕ) : ℝ) - ((dd : ℕ) : ℝ)))
      rwa [add_sub_cancel] at this
    rw [abs_mul, abs_of_pos hb0] at h1
    have h2 : hb * (D : ℝ) ^ 2 / (2 * L) ≤ hb * (1 / 8) * D := by
      rw [show hb * (D : ℝ) ^ 2 / (2 * L) = hb * ((D : ℝ) / (2 * L)) * D by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDL8 hb0.le) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hm hb0.le]
  have hκ' : |fejerKappa Ω ((2 : ℝ) ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) z - fejer Ω z|
      ≤ Ω / π * jyK * pntEta k * (4 + Ω * (9 / 8 * hb * D)) := by
    refine le_trans hκ ?_
    have := jyK_nonneg
    have := pntEta_nonneg k
    gcongr
  have := entry_core hΩ0 hP1 hP2 hP3 hκ' hzm
  refine le_trans this (le_of_eq ?_)
  unfold entErr
  rw [← hΩ, ← hhb]

/-- **Bond entries**: `|C^B_{dd,dd'} - (L^{1/3}/4) φ_{θ₀}(dd - dd')| ≤ entErr k L D / 4`. -/
theorem abs_cov_bond_sub_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (dd dd' : Fin D) :
    |CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd')
        - (L : ℝ) ^ ((1 : ℝ) / 3) / 4 * fejerGrid (bandTheta k L) ((dd : ℤ) - (dd' : ℤ))|
      ≤ entErr k L D / 4 := by
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact dd.elim0)
  have hLpos : 0 < L := by omega
  have hL : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hDr : (D : ℝ) ≤ L / 4 := by
    have : (4 * D : ℝ) ≤ L := by exact_mod_cast hDL
    linarith
  have hdd : (dd : ℕ) < D := dd.isLt
  have hdd' : (dd' : ℕ) < D := dd'.isLt
  have hddr : ((dd : ℕ) : ℝ) + 1 ≤ D := by exact_mod_cast hdd
  have hddr' : ((dd' : ℕ) : ℝ) + 1 ≤ D := by exact_mod_cast hdd'
  have hd0 : (0 : ℝ) ≤ (dd : ℕ) := Nat.cast_nonneg _
  have hd0' : (0 : ℝ) ≤ (dd' : ℕ) := Nat.cast_nonneg _
  set Ω : ℝ := Real.exp 1 ^ k with hΩ
  have hΩ0 : 0 < Ω := by positivity
  set hb : ℝ := (L : ℝ) ^ (-(1 : ℝ) / 3) with hhb
  have hb0 : 0 < hb := Real.rpow_pos_of_pos hL _
  rw [cov_bond_eq, mul_comm ((L : ℝ) ^ ((1 : ℝ) / 3) / 4), div_eq_mul_inv, ← mul_assoc,
    mul_comm _ ((L : ℝ) ^ ((1 : ℝ) / 3)), rpow_third_mul_fejerGrid hLpos]
  have hgrid : fejer Ω (hb * (((dd : ℤ) - (dd' : ℤ) : ℤ) : ℝ))
      = fejer Ω (hb * ((((dd' : ℕ) : ℝ) + 1) - (((dd : ℕ) : ℝ) + 1))) := by
    rw [← fejer_neg]; congr 1; push_cast; ring
  rw [hgrid]
  set z := posB L dd - posB L dd' with hz
  have hzpos : z = 3 / 2 * ((L : ℝ) - (((dd : ℕ) : ℝ) + 1)) ^ ((2 : ℝ) / 3)
      - 3 / 2 * ((L : ℝ) - (((dd' : ℕ) : ℝ) + 1)) ^ ((2 : ℝ) / 3) := by
    rw [hz]; unfold posB
    rw [ySite_depth_bond (by omega), ySite_depth_bond (by omega)]
    ring
  have hsp := abs_ySpacing_window_le hL (by positivity : (0 : ℝ) ≤ D) hDr
    (s := (L : ℝ) - (((dd : ℕ) : ℝ) + 1)) (t := (L : ℝ) - (((dd' : ℕ) : ℝ) + 1)) (by linarith)
    (by linarith) (by linarith) (by linarith)
  rw [← hhb] at hsp
  have hzm : |z - hb * ((((dd' : ℕ) : ℝ) + 1) - (((dd : ℕ) : ℝ) + 1))|
      ≤ hb * (D : ℝ) ^ 2 / (2 * L) := by
    rw [hzpos]
    calc _ = |3 / 2 * ((L : ℝ) - (((dd : ℕ) : ℝ) + 1)) ^ ((2 : ℝ) / 3)
            - 3 / 2 * ((L : ℝ) - (((dd' : ℕ) : ℝ) + 1)) ^ ((2 : ℝ) / 3)
            - hb * (((L : ℝ) - (((dd : ℕ) : ℝ) + 1)) - ((L : ℝ) - (((dd' : ℕ) : ℝ) + 1)))| := by
          congr 1; ring
      _ ≤ hb * ((D : ℝ) / (2 * L)) * D := hsp
      _ = hb * (D : ℝ) ^ 2 / (2 * L) := by ring
  have hP := pref_prod_bounds hL hDr (by positivity : (0 : ℝ) ≤ ((dd : ℕ) : ℝ) + 1) hddr
    (by positivity : (0 : ℝ) ≤ ((dd' : ℕ) : ℝ) + 1) hddr'
  have hPdef : 4 * (prefB L dd * prefB L dd')
      = ((L : ℝ) / ((L : ℝ) - (((dd : ℕ) : ℝ) + 1))) ^ ((1 : ℝ) / 6)
        * ((L : ℝ) / ((L : ℝ) - (((dd' : ℕ) : ℝ) + 1))) ^ ((1 : ℝ) / 6) := by
    unfold prefB
    rw [show (L : ℝ) - ((dd : ℕ) : ℝ) - 1 = (L : ℝ) - (((dd : ℕ) : ℝ) + 1) by ring,
      show (L : ℝ) - ((dd' : ℕ) : ℝ) - 1 = (L : ℝ) - (((dd' : ℕ) : ℝ) + 1) by ring]
    ring
  have hDL8 : (D : ℝ) / (2 * L) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hP1 : |4 * (prefB L dd * prefB L dd') - 1| ≤ (D : ℝ) / (2 * L) := by
    rw [hPdef, abs_of_nonneg (by linarith [hP.1])]; linarith [hP.2]
  have hP3 : 4 * (prefB L dd * prefB L dd') ≤ 2 := by rw [hPdef]; linarith [hP.2]
  have hP2 : 0 ≤ 4 * (prefB L dd * prefB L dd') := by rw [hPdef]; linarith [hP.1]
  have hκ := abs_fejerKappa_bond_le hPNT hk z
  have hzabs : |z| ≤ 9 / 8 * hb * D := by
    have hm : |(((dd' : ℕ) : ℝ) + 1) - (((dd : ℕ) : ℝ) + 1)| ≤ D := abs_sub_le_iff.2
      ⟨by linarith, by linarith⟩
    have h1 : |z| ≤ |hb * ((((dd' : ℕ) : ℝ) + 1) - (((dd : ℕ) : ℝ) + 1))|
        + |z - hb * ((((dd' : ℕ) : ℝ) + 1) - (((dd : ℕ) : ℝ) + 1))| := by
      have := abs_add_le (hb * ((((dd' : ℕ) : ℝ) + 1) - (((dd : ℕ) : ℝ) + 1)))
        (z - hb * ((((dd' : ℕ) : ℝ) + 1) - (((dd : ℕ) : ℝ) + 1)))
      rwa [add_sub_cancel] at this
    rw [abs_mul, abs_of_pos hb0] at h1
    have h2 : hb * (D : ℝ) ^ 2 / (2 * L) ≤ hb * (1 / 8) * D := by
      rw [show hb * (D : ℝ) ^ 2 / (2 * L) = hb * ((D : ℝ) / (2 * L)) * D by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDL8 hb0.le) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hm hb0.le]
  have hκ' : |fejerKappa Ω ((4 : ℝ) * 2 ^ ((8 * k) ^ 2)) (primeWindowW k) z - fejer Ω z|
      ≤ Ω / π * jyK * pntEta k * (4 + Ω * (9 / 8 * hb * D)) := by
    refine le_trans hκ ?_
    have := jyK_nonneg
    have := pntEta_nonneg k
    gcongr
  have key := entry_core hΩ0 hP1 hP2 hP3 hκ' hzm
  have e : prefB L dd * prefB L dd' * fejerKappa Ω ((4 : ℝ) * 2 ^ ((8 * k) ^ 2)) (primeWindowW k) z
      - fejer Ω (hb * ((((dd' : ℕ) : ℝ) + 1) - (((dd : ℕ) : ℝ) + 1))) * 4⁻¹
      = (4 * (prefB L dd * prefB L dd') *
          fejerKappa Ω ((4 : ℝ) * 2 ^ ((8 * k) ^ 2)) (primeWindowW k) z
        - fejer Ω (hb * ((((dd' : ℕ) : ℝ) + 1) - (((dd : ℕ) : ℝ) + 1)))) / 4 := by ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine div_le_div_of_nonneg_right (le_trans key (le_of_eq ?_)) (by norm_num)
  unfold entErr
  rw [← hΩ, ← hhb]

end MellinAveraging.TridiagE.BandWhite

import Mathlib
import MellinAveraging.BandWhite.Fejer
import MellinAveraging.BandWhite.PNTJY
import MellinAveraging.TridiagDE.Model

/-!
# The covariance of the band-limited Gaussian model, entry by entry (band vs white, §3)

For the coefficient matrix `refMDE k L D` of the band-limited (Fejér) Gaussian model
(`TridiagDE.Model`): `Ω = 2^k`, `Q = 2^{(8k)²}`, `h̄ = L^{-1/3}`, `θ₀ = Ω h̄` (`bandTheta`).

* Exact covariances (`cov_site_eq`, `cov_bond_eq`, `cov_site_bond_eq_zero'`):
  site–site `c_dd c_dd' κ^F_Q(y_dd - y_dd')`, bond–bond `c^B c^B κ^F_{4Q}(…)`, site–bond `0`
  (the two prime windows are disjoint, `not_mem_primeWindowW_of_mem`).
* Window geometry (adapted from `I5FK.KernelCompare`, whose build is independent):
  `abs_ySpacing_window_le`, and the prefactor bounds `pref_prod_bounds`
  (`1 ≤ c c' ≤ 1 + D/(2L)` for depths `≤ D ≤ L/4`).
* The explicit entrywise error `entErr k L D` (PNT piece + amplitude piece + spacing piece) and
  the entry comparisons `abs_cov_site_sub_le`, `abs_cov_bond_sub_le`:
  `|C_{dd,dd'} - L^{1/3} φ(dd - dd')| ≤ entErr`, `|C^B_{dd,dd'} - (L^{1/3}/4) φ(dd - dd')| ≤ entErr/4`,
  `φ = fejerGrid θ₀` the lattice Fejér kernel.

Labels: `notes/band_white/PROOF.md` §3.
-/

open Real Finset

noncomputable section

namespace MellinAveraging.BandWhite

open MellinAveraging.TridiagDE

/-! ### Window geometry -/

lemma rpow_neg_third_cube_mul' {a : ℝ} (ha : 0 < a) : (a ^ (-(1 : ℝ) / 3)) ^ 3 * a = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le,
    show (-(1 : ℝ) / 3 * ((3 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
    inv_mul_cancel₀ ha.ne']

/-- The cubic inequality `1 ≤ (1 + x/2)³ (1 - x)` for `0 ≤ x ≤ 1/4`. -/
lemma one_le_cube_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) : 1 ≤ (1 + x / 2) ^ 3 * (1 - x) := by
  have h14 : 0 ≤ 1 / 4 - x := by linarith
  nlinarith [mul_nonneg hx0 h14, mul_nonneg (mul_nonneg hx0 hx0) h14,
    mul_nonneg (mul_nonneg (mul_nonneg hx0 hx0) hx0) h14, mul_nonneg hx0 hx0,
    mul_nonneg (mul_nonneg hx0 hx0) hx0]

/-- `(1 - x)^{-1/3} ≤ 1 + x/2` for `0 ≤ x ≤ 1/4`. -/
lemma one_sub_rpow_neg_third_le' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    (1 - x) ^ (-(1 : ℝ) / 3) ≤ 1 + x / 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hu0 : 0 ≤ (1 - x) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg h1x.le _
  have hcube := rpow_neg_third_cube_mul' h1x
  rw [← pow_le_pow_iff_left₀ hu0 (by linarith) (by norm_num : (3 : ℕ) ≠ 0)]
  exact le_of_mul_le_mul_right (by rw [hcube]; exact one_le_cube_mul hx0 hx1) h1x

/-- On `[L - M, L]`, `0 ≤ M ≤ L/4`: `L^{-1/3} ≤ t^{-1/3} ≤ L^{-1/3}(1 + M/(2L))`. -/
lemma rpow_neg_third_window' {L M : ℝ} (hL : 0 < L) (hM0 : 0 ≤ M) (hML : M ≤ L / 4) {t : ℝ}
    (ht1 : L - M ≤ t) (ht2 : t ≤ L) :
    L ^ (-(1 : ℝ) / 3) ≤ t ^ (-(1 : ℝ) / 3) ∧
      t ^ (-(1 : ℝ) / 3) ≤ L ^ (-(1 : ℝ) / 3) * (1 + M / (2 * L)) := by
  have hLM : 0 < L - M := by linarith
  have ht : 0 < t := by linarith
  have hx1 : M / L ≤ 1 / 4 := by rw [div_le_iff₀ hL]; linarith
  have hx0 : 0 ≤ M / L := div_nonneg hM0 hL.le
  constructor
  · exact Real.rpow_le_rpow_of_nonpos ht ht2 (by norm_num)
  · calc t ^ (-(1 : ℝ) / 3) ≤ (L - M) ^ (-(1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_nonpos hLM ht1 (by norm_num)
      _ = L ^ (-(1 : ℝ) / 3) * (1 - M / L) ^ (-(1 : ℝ) / 3) := by
          rw [← Real.mul_rpow hL.le (by linarith)]
          congr 1
          field_simp
      _ ≤ L ^ (-(1 : ℝ) / 3) * (1 + M / L / 2) :=
          mul_le_mul_of_nonneg_left (one_sub_rpow_neg_third_le' hx0 hx1) (by positivity)
      _ = L ^ (-(1 : ℝ) / 3) * (1 + M / (2 * L)) := by ring

/-- **Spacing of the rank coordinates near the edge** (mean value theorem): for
`s, t ∈ [L - M, L]`, `|(3/2)s^{2/3} - (3/2)t^{2/3} - L^{-1/3}(s - t)| ≤ L^{-1/3} (M/(2L)) M`. -/
lemma abs_ySpacing_window_le {L M : ℝ} (hL : 0 < L) (hM0 : 0 ≤ M) (hML : M ≤ L / 4) {s t : ℝ}
    (hs1 : L - M ≤ s) (hs2 : s ≤ L) (ht1 : L - M ≤ t) (ht2 : t ≤ L) :
    |3 / 2 * s ^ ((2 : ℝ) / 3) - 3 / 2 * t ^ ((2 : ℝ) / 3) - L ^ (-(1 : ℝ) / 3) * (s - t)|
      ≤ L ^ (-(1 : ℝ) / 3) * (M / (2 * L)) * M := by
  set hb := L ^ (-(1 : ℝ) / 3) with hhb
  set f : ℝ → ℝ := fun x => 3 / 2 * x ^ ((2 : ℝ) / 3) - hb * x with hf
  have hderiv : ∀ x ∈ Set.Icc (L - M) L,
      HasDerivWithinAt f (x ^ (-(1 : ℝ) / 3) - hb) (Set.Icc (L - M) L) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 := Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl hx0.ne')
    have h2 := (h1.const_mul (3 / 2)).sub ((hasDerivAt_id' x).const_mul hb)
    have e : 3 / 2 * ((2 : ℝ) / 3 * x ^ ((2 : ℝ) / 3 - 1)) - hb * 1
        = x ^ (-(1 : ℝ) / 3) - hb := by
      rw [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num]
      ring
    rw [e] at h2
    exact h2.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (L - M) L, ‖x ^ (-(1 : ℝ) / 3) - hb‖ ≤ hb * (M / (2 * L)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := rpow_neg_third_window' hL hM0 hML hx.1 hx.2
    rw [← hhb] at h1 h2
    have e : hb * (1 + M / (2 * L)) = hb + hb * (M / (2 * L)) := by ring
    rw [Real.norm_eq_abs, abs_le]
    have hb0 : 0 ≤ hb * (M / (2 * L)) := by positivity
    constructor <;> linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc _ _)
    ⟨ht1, ht2⟩ ⟨hs1, hs2⟩
  simp only [hf, Real.norm_eq_abs] at key
  have hst : |s - t| ≤ M := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  calc |3 / 2 * s ^ ((2 : ℝ) / 3) - 3 / 2 * t ^ ((2 : ℝ) / 3) - hb * (s - t)|
      = |3 / 2 * s ^ ((2 : ℝ) / 3) - hb * s - (3 / 2 * t ^ ((2 : ℝ) / 3) - hb * t)| := by
        congr 1; ring
    _ ≤ hb * (M / (2 * L)) * |s - t| := key
    _ ≤ hb * (M / (2 * L)) * M := mul_le_mul_of_nonneg_left hst (by positivity)

/-- **Prefactors near the edge**: for `0 ≤ a, b ≤ D ≤ L/4`,
`1 ≤ (L/(L-a))^{1/6} (L/(L-b))^{1/6} ≤ 1 + D/(2L)`. -/
lemma pref_prod_bounds {L D a b : ℝ} (hL : 0 < L) (hD : D ≤ L / 4) (ha0 : 0 ≤ a) (ha : a ≤ D)
    (hb0 : 0 ≤ b) (hb : b ≤ D) :
    1 ≤ (L / (L - a)) ^ ((1 : ℝ) / 6) * (L / (L - b)) ^ ((1 : ℝ) / 6) ∧
      (L / (L - a)) ^ ((1 : ℝ) / 6) * (L / (L - b)) ^ ((1 : ℝ) / 6) ≤ 1 + D / (2 * L) := by
  have hLD : 0 < L - D := by linarith
  have hLa : 0 < L - a := by linarith
  have hLb : 0 < L - b := by linarith
  have h1a : 1 ≤ L / (L - a) := by rw [one_le_div hLa]; linarith
  have h1b : 1 ≤ L / (L - b) := by rw [one_le_div hLb]; linarith
  have hfa : 1 ≤ (L / (L - a)) ^ ((1 : ℝ) / 6) := Real.one_le_rpow h1a (by norm_num)
  have hfb : 1 ≤ (L / (L - b)) ^ ((1 : ℝ) / 6) := Real.one_le_rpow h1b (by norm_num)
  refine ⟨by nlinarith, ?_⟩
  set X := L / (L - D) with hX
  have hX0 : 0 < X := by positivity
  have haX : (L / (L - a)) ^ ((1 : ℝ) / 6) ≤ X ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hL.le hLD (by linarith)) (by norm_num)
  have hbX : (L / (L - b)) ^ ((1 : ℝ) / 6) ≤ X ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hL.le hLD (by linarith)) (by norm_num)
  have hprod : (L / (L - a)) ^ ((1 : ℝ) / 6) * (L / (L - b)) ^ ((1 : ℝ) / 6)
      ≤ X ^ ((1 : ℝ) / 3) := by
    calc (L / (L - a)) ^ ((1 : ℝ) / 6) * (L / (L - b)) ^ ((1 : ℝ) / 6)
        ≤ X ^ ((1 : ℝ) / 6) * X ^ ((1 : ℝ) / 6) :=
          mul_le_mul haX hbX (by positivity) (by positivity)
      _ = X ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_add hX0]; norm_num
  refine le_trans hprod ?_
  have hw0 : 0 ≤ X ^ ((1 : ℝ) / 3) := by positivity
  have hcube : (X ^ ((1 : ℝ) / 3)) ^ 3 = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hD0 : 0 ≤ D := le_trans ha0 ha
  have hx0 : 0 ≤ D / L := by positivity
  rw [← pow_le_pow_iff_left₀ hw0 (by positivity) (by norm_num : (3 : ℕ) ≠ 0), hcube]
  have hx1 : D / L ≤ 1 / 4 := by rw [div_le_iff₀ hL]; linarith
  have hpoly := one_le_cube_mul hx0 hx1
  have e1 : D / (2 * L) = D / L / 2 := by ring
  rw [e1, hX, div_le_iff₀ hLD]
  have e2 : L - D = L * (1 - D / L) := by field_simp
  rw [e2]
  nlinarith

/-! ### The prime windows -/

lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have := Real.exp_one_lt_d9; linarith

/-- The site and bond prime windows are disjoint (`e < 4`). -/
lemma not_mem_primeWindowW_of_mem {k p : ℕ} (hp : p ∈ PrimeNoise.primeWindow k) :
    p ∉ primeWindowW k := by
  intro hW
  unfold PrimeNoise.primeWindow at hp
  unfold primeWindowW at hW
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp hW
  have hQ : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  have h1 : (p : ℝ) ≤ Real.exp 1 * 2 ^ ((8 * k) ^ 2) :=
    le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le (by positivity))
  have h2 : (4 : ℝ) * 2 ^ ((8 * k) ^ 2) < p := by exact_mod_cast hW.1.1
  have := exp_one_lt_four
  nlinarith

lemma two_le_Q (k : ℕ) (hk : 1 ≤ k) : (2 : ℝ) ≤ 2 ^ ((8 * k) ^ 2) := by
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ ((8 * k) ^ 2) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ (by omega))

lemma floor_Q (k : ℕ) : ⌊(2 : ℝ) ^ ((8 * k) ^ 2)⌋₊ = 2 ^ ((8 * k) ^ 2) := by
  rw [show (2 : ℝ) ^ ((8 * k) ^ 2) = ((2 ^ ((8 * k) ^ 2) : ℕ) : ℝ) by push_cast; rfl,
    Nat.floor_natCast]

lemma floor_four_Q (k : ℕ) : ⌊(4 : ℝ) * 2 ^ ((8 * k) ^ 2)⌋₊ = 4 * 2 ^ ((8 * k) ^ 2) := by
  rw [show (4 : ℝ) * 2 ^ ((8 * k) ^ 2) = ((4 * 2 ^ ((8 * k) ^ 2) : ℕ) : ℝ) by push_cast; rfl,
    Nat.floor_natCast]

lemma primeWindow_eq (k : ℕ) : PrimeNoise.primeWindow k =
    Finset.filter Nat.Prime (Finset.Ioc ⌊(2 : ℝ) ^ ((8 * k) ^ 2)⌋₊
      ⌊Real.exp 1 * (2 : ℝ) ^ ((8 * k) ^ 2)⌋₊) := by
  rw [floor_Q]; rfl

lemma primeWindowW_eq (k : ℕ) : primeWindowW k =
    Finset.filter Nat.Prime (Finset.Ioc ⌊(4 : ℝ) * 2 ^ ((8 * k) ^ 2)⌋₊
      ⌊Real.exp 1 * ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))⌋₊) := by
  rw [floor_four_Q]
  unfold primeWindowW
  congr 3
  ring_nf

/-- On the site primes: `α_p²/2 = (Ω/π)(log p/p)(1 - log(p/Q))`, `ω_p = Ω log(p/Q)`. -/
lemma ampV_sq_of_mem {k p : ℕ} (hp : p ∈ PrimeNoise.primeWindow k) :
    ampV k p ^ 2 / 2 = (2 : ℝ) ^ k / π *
        (Real.log p / p * (1 - Real.log (p / (2 : ℝ) ^ ((8 * k) ^ 2)))) ∧
      omegaDE k p = (2 : ℝ) ^ k * Real.log (p / (2 : ℝ) ^ ((8 * k) ^ 2)) := by
  have hW := not_mem_primeWindowW_of_mem hp
  have hom : omegaDE k p = (2 : ℝ) ^ k * Real.log (p / (2 : ℝ) ^ ((8 * k) ^ 2)) := by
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
  · have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  · rw [hom, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]
    have : 0 ≤ 1 - Real.log (p / (2 : ℝ) ^ ((8 * k) ^ 2)) := by linarith
    positivity

/-- On the bond primes: `α_p²/2 = (Ω/π)(log p/p)(1 - log(p/4Q))`, `ω_p = Ω log(p/4Q)`. -/
lemma ampW_sq_of_mem {k p : ℕ} (hp : p ∈ primeWindowW k) :
    ampW k p ^ 2 / 2 = (2 : ℝ) ^ k / π *
        (Real.log p / p * (1 - Real.log (p / ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))))) ∧
      omegaDE k p = (2 : ℝ) ^ k * Real.log (p / ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))) := by
  have hom : omegaDE k p = (2 : ℝ) ^ k * Real.log (p / ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))) := by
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
  · have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  · rw [hom, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0)]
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

/-! ### Exact covariances -/

/-- The two-mode identity `(a/√2) sin·(b/√2) sin + (a/√2) cos·(b/√2) cos = (ab/2) cos(x - y)`. -/
lemma pair_sum_bool (a b x y : ℝ) :
    ∑ t : Bool, (a / √2 * (if t then Real.sin x else Real.cos x)) *
        (b / √2 * (if t then Real.sin y else Real.cos y))
      = a * b / 2 * Real.cos (x - y) := by
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : (√2 : ℝ) ≠ 0 := by positivity
  rw [Real.cos_sub]
  field_simp
  rw [h2]
  ring

/-- **Site–site covariance**: `C_{dd,dd'} = c_dd c_dd' κ^F_Q(y_dd - y_dd')`. -/
theorem cov_site_eq (k L D : ℕ) (dd dd' : Fin D) :
    CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd') =
      prefS L dd * prefS L dd' * fejerKappa ((2 : ℝ) ^ k) ((2 : ℝ) ^ ((8 * k) ^ 2))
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
      prefB L dd * prefB L dd' * fejerKappa ((2 : ℝ) ^ k) ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))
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

/-! ### The explicit entrywise error -/

/-- `θ₀ = 2^k L^{-1/3}`. -/
def bandTheta (k L : ℕ) : ℝ := (2 : ℝ) ^ k * (L : ℝ) ^ (-(1 : ℝ) / 3)

/-- The PNT factor `η_k = e^{-(4/5)·8√(log 2)·k} = e^{-(4/5)√(log Q)}`. -/
def pntEta (k : ℕ) : ℝ := Real.exp (-(4 / 5) * (8 * Real.sqrt (Real.log 2) * k))

/-- **The explicit entrywise error** (`Ω = 2^k`, `h̄ = L^{-1/3}`):
`entErr = 2 (Ω/π) K_JY η_k (4 + (9/8) Ω h̄ D) + (D/(2L)) Ω/(2π) + Ω²/(6π) · h̄ D²/(2L)`
(PNT piece, prefactor piece, spacing piece). -/
def entErr (k L D : ℕ) : ℝ :=
  2 * ((2 : ℝ) ^ k / π * jyK * pntEta k *
      (4 + (2 : ℝ) ^ k * (9 / 8 * (L : ℝ) ^ (-(1 : ℝ) / 3) * D)))
    + D / (2 * L) * ((2 : ℝ) ^ k / (2 * π))
    + ((2 : ℝ) ^ k) ^ 2 / (6 * π) * ((L : ℝ) ^ (-(1 : ℝ) / 3) * D ^ 2 / (2 * L))

lemma pntEta_nonneg (k : ℕ) : 0 ≤ pntEta k := (Real.exp_pos _).le

lemma entErr_nonneg (k L D : ℕ) : 0 ≤ entErr k L D := by
  unfold entErr
  have := jyK_nonneg
  have := pntEta_nonneg k
  positivity

/-- The Johnston–Yang PNT comparison for the site window. -/
lemma abs_fejerKappa_site_le (hPNT : PNTJohnstonYang) {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    |fejerKappa ((2 : ℝ) ^ k) ((2 : ℝ) ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) z
        - fejer ((2 : ℝ) ^ k) z|
      ≤ (2 : ℝ) ^ k / π * jyK * pntEta k * (4 + (2 : ℝ) ^ k * |z|) := by
  have h := abs_fejerKappa_sub_fejer_le (pntErrorTerm_jy hPNT) (by norm_num) (two_le_Q k hk)
    (by positivity : (0 : ℝ) < 2 ^ k) z
  rw [← primeWindow_eq, PrimeNoise.sqrt_log_Q] at h
  unfold pntEta
  exact h

/-- The Johnston–Yang PNT comparison for the bond window (`Q' = 4Q`). -/
lemma abs_fejerKappa_bond_le (hPNT : PNTJohnstonYang) {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    |fejerKappa ((2 : ℝ) ^ k) ((4 : ℝ) * 2 ^ ((8 * k) ^ 2)) (primeWindowW k) z
        - fejer ((2 : ℝ) ^ k) z|
      ≤ (2 : ℝ) ^ k / π * jyK * pntEta k * (4 + (2 : ℝ) ^ k * |z|) := by
  have hQ := two_le_Q k hk
  have h := abs_fejerKappa_sub_fejer_le (pntErrorTerm_jy hPNT) (by norm_num)
    (by linarith : (2 : ℝ) ≤ 4 * 2 ^ ((8 * k) ^ 2)) (by positivity : (0 : ℝ) < 2 ^ k) z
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
  have h4 : 0 ≤ 4 + (2 : ℝ) ^ k * |z| := by positivity
  have hc : 0 ≤ (2 : ℝ) ^ k / π * jyK := by positivity
  calc (2 : ℝ) ^ k / π * jyK *
        Real.exp (-(4 / 5) * Real.sqrt (Real.log ((4 : ℝ) * 2 ^ ((8 * k) ^ 2))))
        * (4 + (2 : ℝ) ^ k * |z|)
      ≤ (2 : ℝ) ^ k / π * jyK * pntEta k * (4 + (2 : ℝ) ^ k * |z|) := by gcongr

/-- **The generic entry comparison**: with a prefactor `P` (`|P - 1| ≤ D/(2L)`, `0 ≤ P ≤ 2`), a
kernel `κ` within `E` of `F_Ω(z)`, and a position `z` within `h̄D²/(2L)` of the grid point `h̄m`:
`|Pκ - F_Ω(h̄m)| ≤ 2E + (D/(2L)) Ω/(2π) + Ω²/(6π) · h̄D²/(2L)`. -/
lemma entry_core {Ω hb E P κ z m D L : ℝ} (hΩ : 0 < Ω) (hP1 : |P - 1| ≤ D / (2 * L))
    (hP2 : 0 ≤ P) (hP3 : P ≤ 2) (hκ : |κ - fejer Ω z| ≤ E)
    (hz : |z - hb * m| ≤ hb * D ^ 2 / (2 * L)) :
    |P * κ - fejer Ω (hb * m)|
      ≤ 2 * E + D / (2 * L) * (Ω / (2 * π)) + Ω ^ 2 / (6 * π) * (hb * D ^ 2 / (2 * L)) := by
  have e : P * κ - fejer Ω (hb * m)
      = P * (κ - fejer Ω z) + (P - 1) * fejer Ω z + (fejer Ω z - fejer Ω (hb * m)) := by ring
  rw [e]
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hκ
  have t1 : |P * (κ - fejer Ω z)| ≤ 2 * E := by
    rw [abs_mul, abs_of_nonneg hP2]
    exact mul_le_mul hP3 hκ (abs_nonneg _) (by norm_num)
  have t2 : |(P - 1) * fejer Ω z| ≤ D / (2 * L) * (Ω / (2 * π)) := by
    rw [abs_mul]
    exact mul_le_mul hP1 (abs_fejer_le hΩ z) (abs_nonneg _) (le_trans (abs_nonneg _) hP1)
  have t3 : |fejer Ω z - fejer Ω (hb * m)| ≤ Ω ^ 2 / (6 * π) * (hb * D ^ 2 / (2 * L)) :=
    le_trans (abs_fejer_sub_le hΩ _ _) (mul_le_mul_of_nonneg_left hz (by positivity))
  calc |P * (κ - fejer Ω z) + (P - 1) * fejer Ω z + (fejer Ω z - fejer Ω (hb * m))|
      ≤ |P * (κ - fejer Ω z)| + |(P - 1) * fejer Ω z| + |fejer Ω z - fejer Ω (hb * m)| :=
        abs_add_three _ _ _
    _ ≤ _ := by linarith

/-- `L^{1/3} φ_{θ₀}(n) = F_Ω(h̄ n)` with `h̄ = L^{-1/3}`, `θ₀ = Ω h̄`. -/
lemma rpow_third_mul_fejerGrid {k L : ℕ} (hL : 0 < L) (n : ℤ) :
    (L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) n
      = fejer ((2 : ℝ) ^ k) ((L : ℝ) ^ (-(1 : ℝ) / 3) * n) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hb : (0 : ℝ) < (L : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hL' _
  unfold bandTheta
  rw [fejerGrid_eq_fejer (by positivity) hb, ← mul_assoc, ← Real.rpow_add hL']
  norm_num

/-- The position of the site at depth `a < L` (as a real), `y = (3/2)(L - a)^{2/3}` relative. -/
lemma ySite_depth {L a : ℕ} (h : a + 1 ≤ L) :
    CorrelatedDiag.ySite (L - 1 - a) = 3 / 2 * ((L : ℝ) - a) ^ ((2 : ℝ) / 3) := by
  unfold CorrelatedDiag.ySite
  have e : L - 1 - a + 1 + a = L := by omega
  have e' : ((L - 1 - a : ℕ) : ℝ) + 1 + a = L := by exact_mod_cast e
  congr 2
  linarith

lemma ySite_depth_bond {L a : ℕ} (h : a + 2 ≤ L) :
    CorrelatedDiag.ySite (L - 2 - a) = 3 / 2 * ((L : ℝ) - (a + 1)) ^ ((2 : ℝ) / 3) := by
  unfold CorrelatedDiag.ySite
  have e : L - 2 - a + 1 + (a + 1) = L := by omega
  have e' : ((L - 2 - a : ℕ) : ℝ) + 1 + (a + 1) = L := by exact_mod_cast e
  congr 2
  linarith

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
  set Ω : ℝ := (2 : ℝ) ^ k with hΩ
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
  set Ω : ℝ := (2 : ℝ) ^ k with hΩ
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

end MellinAveraging.BandWhite

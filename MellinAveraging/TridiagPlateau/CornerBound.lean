import Mathlib
import MellinAveraging.BondNoise.CornerBound
import MellinAveraging.WhiteNoiseLimit.GaussianTail
import MellinAveraging.TridiagPlateau.Domination

/-!
# I1′ and the Taylor truncation for the tridiagonal corner at complex temperature

For the corner of eq:cl-abprime in edge units, `L^{1/6}(2√L - G_L) = H₀ + N`
(`H₀ = paperEdgeOp L`, `N = noiseMatDE C L`), at a complex temperature `t`, `Re t > 0`:

* `trace_exp_cornerDE_coupling_le`: the energy bound at an arbitrary **real** coupling `λ`,
  `|λ| ≤ 2κ` (`0 < κ ≤ L^{1/6}`):
  `Tr e^{-s(H₀ + λN)} ≤ e^{s K(κ)} Tr e^{-(s/4)H₀}`, `K(κ) = bondK(κ √2 Bmax)`
  (the energy bound `BondNoise.trace_exp_bond_le` applied to the rescaled potential `κ(V+W)/√2`).
* `norm_traceExpC_cornerDE_le`: at complex `t` and complex coupling `z` with
  `|t||z| ≤ 2κ Re t`: `|Tr e^{-t(H₀ + zN)}| ≤ e^{Re t · K(κ)} Tr e^{-(Re t/4)H₀}`
  (domination, `norm_traceExpC_le_real`, then the previous bound at `λ = effCoupling t z`).
* `norm_plateauZ_cornerDE_le`, **`plateauZ_cornerDE_truncation`**: the two-boundary product
  `𝔷(z) = Tr e^{-t(H₀+zN)} Tr e^{-t̄(H₀+zN)}` and its Taylor truncation at coupling `1`:
  for `R > 1`, `R|t| ≤ 2κ Re t`,
  `|𝔷(1) - Σ_{k≤d} 𝔷_k| ≤ (e^{Re t · K(κ)} Tr e^{-(Re t/4)H₀})² R^{-(d+1)} R/(R-1)`.
* `bondK_scaled_le`, `re_mul_bondK_le`: `K(κ) ≤ κ² m c₁(C)` (`m = mY L` the top band) and, at
  `Re t = β(2/u)^{2/3}`, `Re t · K(κ) ≤ κ² β c₁(C)/(4 u^{1/3})`, `u = log₂ L`,
  `c₁(C) = plateauKappa C`.

The admissible `κ` is `R|t|/(2 Re t)`. At real temperature `|t|/Re t = 1`; at `t = (β + iT)(2/u)^{2/3}`
it is `√(β² + T²)/β`, so the exponent is `≈ c₁ R² (β² + T²)/(8β u^{1/3})` per pair of traces: of
order one for `T ≲ √β u^{1/6}`, below the gain `d log R` (`d ≤ 2m ≈ 0.22 u^{1/3}`) for
`T ≲ √β u^{1/3}`, and of order `τ² u^{5/3}` at the plateau scale `T = τu`. See
`notes/tridiag_plateau/PROOF.md`.
-/

open Matrix NormedSpace Finset

noncomputable section

namespace MellinAveraging.TridiagPlateau

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerInputs
  MellinAveraging.SAO MellinAveraging.TridiagDE MellinAveraging.BondNoise

/-! ### Scaling of cell potentials and of the noise matrix -/

lemma cellPot_const_mul {V : ℝ → ℝ} {B M Λ : ℝ} (hV : LatticePrune.CellPot V B M Λ) {c : ℝ}
    (hc : 0 ≤ c) : LatticePrune.CellPot (fun y => c * V y) (c * B) (c * M) (c * Λ) where
  locInt := by
    have := hV.locInt.smul c
    convert this using 1
  pruned := by
    intro n y' hy' y'' hy''
    beta_reduce
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hV.pruned n y' hy' y'' hy'') hc
  bdd := fun y => by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hV.bdd y) hc
  lip := fun a t h => by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hV.lip a t h) hc
  lip_nonneg := mul_nonneg hc hV.lip_nonneg

lemma smul_tridiag {L : ℕ} (c : ℝ) (U : Fin L → ℝ) (B : ℕ → ℝ) :
    c • tridiag U B = tridiag (fun i => c * U i) (fun j => c * B j) := by
  ext i j
  simp only [Matrix.smul_apply, tridiag, hopStep, smul_eq_mul]
  split_ifs <;> simp

lemma latticePot_const_mul (L : ℕ) (c : ℝ) (V : ℝ → ℝ) (l : ℕ) :
    latticePot L (fun y => c * V y) l = c * latticePot L V l := by
  unfold latticePot
  ring

/-! ### The energy bound at an arbitrary real coupling -/

/-- **Energy bound at real coupling `λ`, `|λ| ≤ 2κ`**: for `L ≥ 2^{512}`, `C ≥ -1`,
`0 < κ ≤ L^{1/6}` and `s ≥ 0`,
`Tr e^{-s(H₀ + λN)} ≤ e^{s · bondK(κ √2 Bmax)} Tr e^{-(s/4)H₀}`. -/
theorem trace_exp_cornerDE_coupling_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ (L : ℝ) ^ ((1 : ℝ) / 6)) {lam : ℝ} (hlam : |lam| ≤ 2 * κ)
    {s : ℝ} (hs : 0 ≤ s) :
    trace (exp ((-s) • (paperEdgeOp L + lam • noiseMatDE C L))) ≤
      Real.exp (s * bondK (κ * (√2 * Bmax C L))) *
        trace (exp ((-(s / 4)) • paperEdgeOp L)) := by
  have h64 := two_pow_512_le_64 hL
  have hM := MmaxDE_le hL
  have hΛ := ΛmaxDE_le hL
  have hM0 := MmaxDE_nonneg L
  have hΛ0 := ΛmaxDE_nonneg L
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set ℓ : ℝ := (L : ℝ) ^ ((1 : ℝ) / 6) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.rpow_nonneg hL0 _
  have h6 : ℓ * ℓ = (L : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [hℓ, ← Real.rpow_add' hL0 (by norm_num)]
    norm_num
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have hκM : κ * MmaxDE L ≤ ℓ * ℓ / 1000 := by
    have := mul_le_mul hκ hM (by positivity) hℓ0
    nlinarith
  have hκΛ : κ * ΛmaxDE L ≤ ℓ * ℓ / 1000 := by
    have := mul_le_mul hκ hΛ (by positivity) hℓ0
    nlinarith
  have hκM0 : 0 ≤ κ * MmaxDE L := mul_nonneg hκ0.le hM0
  have hκΛ0 : 0 ≤ κ * ΛmaxDE L := mul_nonneg hκ0.le hΛ0
  have hML : 120 * (κ * (√2 * MmaxDE L)) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← h6]
    have : κ * (√2 * MmaxDE L) ≤ 2 * (κ * MmaxDE L) := by nlinarith
    nlinarith
  have hΛL : 6 * (κ * (√2 * ΛmaxDE L)) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← h6]
    have : κ * (√2 * ΛmaxDE L) ≤ 2 * (κ * ΛmaxDE L) := by nlinarith
    nlinarith
  have hMW : 64 * (κ * MmaxDE L) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← h6]; nlinarith
  have hσ : |lam / κ| ≤ 2 := by
    rw [abs_div, abs_of_pos hκ0, div_le_iff₀ hκ0]
    exact hlam
  have hrew : lam • noiseMatDE C L =
      (lam / κ) • tridiag (fun i : Fin L => κ * siteCoupDE C L i)
        (fun j => κ * bondCoupDE C L j) := by
    rw [← smul_tridiag, smul_smul, div_mul_cancel₀ _ hκ0.ne']
    rfl
  rw [hrew]
  refine trace_exp_bond_le h64 (cellPot_const_mul (cellPot_VWcut hC L) hκ0.le) hML hΛL _ _
    (fun i => ?_) (fun j hj => ?_) hMW hσ hs
  · rw [latticePot_const_mul, ← siteCoup_add_bondCoup (C := C) (by omega) i i.isLt]
    ring
  · rw [abs_mul, abs_of_pos hκ0]
    have := mul_le_mul_of_nonneg_left (abs_bondCoupDE_le hC (by omega : 4 ≤ L) hj) hκ0.le
    linarith

/-! ### Complex temperature and complex coupling -/

/-- **I1′ at complex temperature** (one trace): for `Re t > 0` and `|t||z| ≤ 2κ Re t`,
`|Tr e^{-t(H₀ + zN)}| ≤ e^{Re t · bondK(κ √2 Bmax)} Tr e^{-(Re t/4)H₀}`. -/
theorem norm_traceExpC_cornerDE_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L)
    {t : ℂ} (ht : 0 < t.re) (z : ℂ) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : κ ≤ (L : ℝ) ^ ((1 : ℝ) / 6)) (hz : ‖t‖ * ‖z‖ ≤ 2 * κ * t.re) :
    ‖traceExpC (paperEdgeOp L) (noiseMatDE C L) t z‖ ≤
      Real.exp (t.re * bondK (κ * (√2 * Bmax C L))) *
        trace (exp ((-(t.re / 4)) • paperEdgeOp L)) := by
  refine (norm_traceExpC_le_real _ _ (paperEdgeOp_isHermitian L) (BondNoise.isHermitian_tridiag _ _) ht
    z).trans ?_
  refine trace_exp_cornerDE_coupling_le hC hL hκ0 hκ ?_ ht.le
  refine (abs_effCoupling_le ht z).trans ?_
  rw [div_le_iff₀ ht]
  exact hz

/-- The common bound `e^{Re t · K(κ)} Tr e^{-(Re t/4)H₀}` of one trace. -/
def traceBoundC (C : ℝ) (L : ℕ) (κ s : ℝ) : ℝ :=
  Real.exp (s * bondK (κ * (√2 * Bmax C L))) * trace (exp ((-(s / 4)) • paperEdgeOp L))

lemma traceBoundC_nonneg (C : ℝ) {L : ℕ} (hL : 0 < L) (κ s : ℝ) : 0 ≤ traceBoundC C L κ s :=
  mul_nonneg (Real.exp_pos _).le (trace_exp_paper_pos L hL _).le

/-- **I1′ at complex temperature for the two-boundary product**
`𝔷(z) = Tr e^{-t(H₀+zN)} Tr e^{-t̄(H₀+zN)}`: `|𝔷(z)| ≤ (e^{Re t · K(κ)} Tr e^{-(Re t/4)H₀})²`
for `|t||z| ≤ 2κ Re t`. -/
theorem norm_plateauZ_cornerDE_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L)
    {t : ℂ} (ht : 0 < t.re) (z : ℂ) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : κ ≤ (L : ℝ) ^ ((1 : ℝ) / 6)) (hz : ‖t‖ * ‖z‖ ≤ 2 * κ * t.re) :
    ‖plateauZ (paperEdgeOp L) (noiseMatDE C L) t z‖ ≤ traceBoundC C L κ t.re ^ 2 := by
  have h64 := two_pow_512_le_64 hL
  unfold plateauZ
  rw [norm_mul, sq]
  have h1 := norm_traceExpC_cornerDE_le hC hL ht z hκ0 hκ hz
  have ht' : 0 < (starRingEnd ℂ t).re := by simpa using ht
  have e : (starRingEnd ℂ t).re = t.re := by simp
  have hz' : ‖starRingEnd ℂ t‖ * ‖z‖ ≤ 2 * κ * (starRingEnd ℂ t).re := by
    rw [e, Complex.norm_conj]; exact hz
  have h2 := norm_traceExpC_cornerDE_le hC hL ht' z hκ0 hκ hz'
  rw [e] at h2
  exact mul_le_mul h1 h2 (norm_nonneg _) (traceBoundC_nonneg C (by omega) κ t.re)

/-- **Taylor truncation in the coupling at complex temperature.** For `R > 1` and `κ` with
`R|t| ≤ 2κ Re t`, `0 < κ ≤ L^{1/6}`:
`|𝔷(1) - Σ_{k≤d} 𝔷_k| ≤ (e^{Re t · K(κ)} Tr e^{-(Re t/4)H₀})² R^{-(d+1)} R/(R-1)`. -/
theorem plateauZ_cornerDE_truncation {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L)
    {t : ℂ} (ht : 0 < t.re) {R κ : ℝ} (hR : 1 < R) (hκ0 : 0 < κ)
    (hκ : κ ≤ (L : ℝ) ^ ((1 : ℝ) / 6)) (hRκ : R * ‖t‖ ≤ 2 * κ * t.re) (d : ℕ) :
    ‖plateauZ (paperEdgeOp L) (noiseMatDE C L) t 1 -
        ∑ k ∈ Finset.range (d + 1),
          PrimeNoise.taylorCoeff (plateauZ (paperEdgeOp L) (noiseMatDE C L) t) k‖ ≤
      traceBoundC C L κ t.re ^ 2 / R ^ (d + 1) * (R / (R - 1)) := by
  refine cauchy_truncation_R (R' := R + 1) hR (by linarith)
    (differentiable_plateauZ _ _ t).differentiableOn (fun v hv => ?_) d
  refine norm_plateauZ_cornerDE_le hC hL ht v hκ0 hκ ?_
  rw [hv, mul_comm]
  exact hRκ

/-! ### The size of the exponent -/

/-- The constant `c₁(C) = 11943936 (C+1)² + 1152 (C+1) + 18`. -/
def plateauKappa (C : ℝ) : ℝ := 11943936 * (C + 1) ^ 2 + 1152 * (C + 1) + 18

lemma plateauKappa_pos {C : ℝ} (hC : -1 ≤ C) : 0 < plateauKappa C := by
  unfold plateauKappa
  have : 0 ≤ C + 1 := by linarith
  positivity

/-- `bondK(κ √2 Bmax) ≤ κ² m c₁(C)` for `κ ≥ 1` (`m = mY L ≥ 1` the top band). -/
theorem bondK_scaled_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) {κ : ℝ}
    (hκ : 1 ≤ κ) :
    bondK (κ * (√2 * Bmax C L)) ≤ κ ^ 2 * (mY L : ℝ) * plateauKappa C := by
  obtain ⟨hm1, -⟩ := mY_spec hL
  have hm : (1 : ℝ) ≤ (mY L : ℝ) := by exact_mod_cast hm1
  set r : ℝ := √(mY L : ℝ) with hr
  have hr2 : r ^ 2 = (mY L : ℝ) := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.mpr hm
  have hrm : r ≤ (mY L : ℝ) := by nlinarith
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : 0 ≤ C + 1 := by linarith
  have hκ2 : κ ≤ κ ^ 2 := by nlinarith
  have hκ21 : 1 ≤ κ ^ 2 := by nlinarith
  have hx : κ * (√2 * Bmax C L) = κ * √2 * (36 * (C + 1) * r) := by
    unfold Bmax Bband; ring
  rw [hx]
  unfold bondK plateauKappa
  have e1 : (κ * √2 * (36 * (C + 1) * r)) ^ 2 = 2592 * κ ^ 2 * (C + 1) ^ 2 * (mY L : ℝ) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq, hr2]; ring
  have e2 : κ * √2 * (36 * (C + 1) * r) ≤ 72 * κ ^ 2 * (C + 1) * (mY L : ℝ) := by
    have h1 : κ * √2 ≤ κ ^ 2 * 2 := mul_le_mul hκ2 hs2 hs0 (by positivity)
    have h2 : 36 * (C + 1) * r ≤ 36 * (C + 1) * (mY L : ℝ) :=
      mul_le_mul_of_nonneg_left hrm (by positivity)
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  have e3 : (18 : ℝ) ≤ 18 * (κ ^ 2 * (mY L : ℝ)) := by nlinarith
  rw [e1]
  nlinarith

/-- `(8 mY L)³ ≤ log₂ L`. -/
lemma mY_cube_le_logb {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    ((8 * mY L : ℕ) : ℝ) ^ 3 ≤ Real.logb 2 L := by
  obtain ⟨-, hm⟩ := mY_spec hL
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hm
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  exact_mod_cast this

lemma logb_ge_512 {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) : (512 : ℝ) ≤ Real.logb 2 L := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hL
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  exact_mod_cast this

/-- `mY L ≤ u^{1/3}/8`, `u = log₂ L`. -/
lemma mY_le_cbrt {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    (mY L : ℝ) ≤ Real.logb 2 L ^ ((1 : ℝ) / 3) / 8 := by
  have h := mY_cube_le_logb hL
  have h0 : (0 : ℝ) ≤ ((8 * mY L : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((8 * mY L : ℕ) : ℝ) ≤ Real.logb 2 L ^ ((1 : ℝ) / 3) := by
    have := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul h0, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at this
  push_cast at h1
  linarith

/-- `(2/u)^{2/3} u^{1/3} ≤ 2 / u^{1/3}` for `u > 0`. -/
lemma kappa_mul_cbrt_le {u : ℝ} (hu : 0 < u) :
    (2 / u) ^ ((2 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) ≤ 2 / u ^ ((1 : ℝ) / 3) := by
  have hc : 0 < u ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hu _
  have h23 : u ^ ((2 : ℝ) / 3) = u ^ ((1 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hu]; norm_num
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (by norm_num : (2 : ℝ) / 3 ≤ 1)
    simpa using this
  rw [Real.div_rpow (by norm_num) hu.le, h23, le_div_iff₀ hc]
  have e : (2 : ℝ) ^ ((2 : ℝ) / 3) / (u ^ ((1 : ℝ) / 3) * u ^ ((1 : ℝ) / 3)) *
      u ^ ((1 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    field_simp
  rw [e]
  exact h2

/-- **The exponent at `s = β (2/u)^{2/3}`**: for `κ ≥ 1`, `β ≥ 0`,
`s · bondK(κ √2 Bmax) ≤ κ² β c₁(C) / (4 u^{1/3})`, `u = log₂ L`. -/
theorem re_mul_bondK_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) {κ : ℝ}
    (hκ : 1 ≤ κ) {β : ℝ} (hβ : 0 ≤ β) :
    EdgeBounds.paperTau β L * bondK (κ * (√2 * Bmax C L)) ≤
      κ ^ 2 * β * plateauKappa C / (4 * Real.logb 2 L ^ ((1 : ℝ) / 3)) := by
  have hu := logb_ge_512 hL
  have hu0 : 0 < Real.logb 2 L := by linarith
  have hc : 0 < Real.logb 2 L ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hu0 _
  have hK := bondK_scaled_le hC hL hκ
  have hm := mY_le_cbrt hL
  have hkc := kappa_mul_cbrt_le hu0
  have hp := plateauKappa_pos hC
  have hτ0 : 0 ≤ (2 / Real.logb 2 L) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
  have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg κ
  unfold EdgeBounds.paperTau
  rw [show (2 / 3 : ℝ) = (2 : ℝ) / 3 by norm_num]
  calc β * (2 / Real.logb 2 L) ^ ((2 : ℝ) / 3) * bondK (κ * (√2 * Bmax C L))
      ≤ β * (2 / Real.logb 2 L) ^ ((2 : ℝ) / 3) * (κ ^ 2 * (mY L : ℝ) * plateauKappa C) :=
        mul_le_mul_of_nonneg_left hK (mul_nonneg hβ hτ0)
    _ ≤ β * (2 / Real.logb 2 L) ^ ((2 : ℝ) / 3) *
          (κ ^ 2 * (Real.logb 2 L ^ ((1 : ℝ) / 3) / 8) * plateauKappa C) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hβ hτ0)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hκ2) hp.le
    _ = κ ^ 2 * β * plateauKappa C / 8 *
          ((2 / Real.logb 2 L) ^ ((2 : ℝ) / 3) * Real.logb 2 L ^ ((1 : ℝ) / 3)) := by ring
    _ ≤ κ ^ 2 * β * plateauKappa C / 8 * (2 / Real.logb 2 L ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hkc (by positivity)
    _ = κ ^ 2 * β * plateauKappa C / (4 * Real.logb 2 L ^ ((1 : ℝ) / 3)) := by
        field_simp; ring

end MellinAveraging.TridiagPlateau

import Mathlib
import MellinAveraging.ThermalMoments.Plateau
import MellinAveraging.TridiagPlateau.CornerBound

/-!
# The tridiagonal corner along `b = β + iT`: what holds and where it stops

Notation: `u = log₂ L`, `t = b (2/u)^{2/3}` (`ThermalMoments.paperTauC b u`) the temperature in
edge units, `h_L = L^{1/6}(2√L - G_L) = H₀ + N` with `G_L = cornerMatDE C L` the corner of
eq:cl-abprime (`edgeOp_eq_cornerMatDE`), `Z_L(b) = Tr e^{-t h_L}` (`cornerZc`), and
`𝔷_L(z) = Tr e^{-t(H₀ + zN)} Tr e^{-t̄(H₀ + zN)}` (`plateauZ`), so that `𝔷_L(1) = |Z_L(b)|²`
(`plateauZ_one_eq`); at `b = β + iτu_L` this is the paper's `F^{(2)}_{τ,L}` (`plateauF2DE`).

## What holds at every complex temperature
* `norm_cornerZc_le`: `|Z_L(b)| ≤ e^{τ_L(β) K} Tr e^{-(τ_L(β)/4)H₀}` with `β = Re b` — the
  real-coupling bound depends on the temperature only through `Re b`; in particular
  `F^{(2)}_{τ,L} ≤ (e^{τ_L(β)K} Tr e^{-(τ_L(β)/4)H₀})²` on every rank (`plateauF2DE_le`).

## The truncation in the coupling
* **`cornerDE_truncation_complex`**: for `R ≥ 2` and `R|b|/(2β) ≤ L^{1/6}`,
  `|𝔷_L(1) - Σ_{k≤d} 𝔷_{L,k}| ≤ exp(c₁(C) R² |b|² / (8β u^{1/3})) (Tr e^{-(τ_L(β)/4)H₀})²
     R^{-(d+1)} R/(R-1)`.
* **`preplateau_truncation`**: if `c₁(C) |b|² ≤ log 2 · β u^{1/3} d`, the error of the degree-`d`
  Taylor polynomial is at most `(Tr e^{-(τ_L(β)/4)H₀})² 2^{-d/2}` — the paper's `A 2^{-m}` at
  `d = 2m`. With `|b|² = β² + T²` and `m ≈ 0.109 u^{1/3}` this covers times `T ≤ c √β u^{1/3}`.
* `plateau_normSq`, `plateau_exponent_ge`, `plateau_kappa_ge`: at the plateau temperature
  `b = β + iτu`, `|b|² = β² + τ²u²`; every admissible `κ` is at least `Rτu/(2β)` and the exponent
  of `cornerDE_truncation_complex` is at least `c₁(C) R² τ² u^{5/3}/(8β)`: the bound is useless
  for degrees `d = O(u^{1/3})`. This is where the tridiagonal argument stops; see
  `notes/tridiag_plateau/PROOF.md` §3 for why this is not an artefact of the bound.
-/

open Matrix NormedSpace Finset

noncomputable section

namespace MellinAveraging.TridiagPlateau

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerInputs
  MellinAveraging.SAO MellinAveraging.TridiagDE MellinAveraging.BondNoise
  MellinAveraging.ThermalMoments

/-! ### The corner of eq:cl-abprime in edge units -/

/-- **`L^{1/6}(2√L - G_L) = H₀ + N`** for the corner `G_L = cornerMatDE C L` of eq:cl-abprime. -/
theorem edgeOp_eq_cornerMatDE (C : ℝ) (L : ℕ) :
    paperEdgeOp L + noiseMatDE C L =
      (L : ℝ) ^ ((1 : ℝ) / 6) •
        ((2 * √(L : ℝ)) • (1 : Matrix (Fin L) (Fin L) ℝ) - cornerMatDE C L) := by
  have hr : ∀ k : ℕ, ((L : ℝ) / ((k : ℝ) + 1)) ^ ((1 : ℝ) / 6) =
      (L : ℝ) ^ ((1 : ℝ) / 6) * ((k : ℝ) + 1) ^ (-(1 : ℝ) / 6) := by
    intro k
    rw [Real.div_rpow (Nat.cast_nonneg L) (by positivity),
      show (-(1 : ℝ) / 6) = -((1 : ℝ) / 6) by ring, Real.rpow_neg (by positivity),
      div_eq_mul_inv]
  ext i j
  simp only [paperEdgeOp, noiseMatDE, cornerMatDE, tridiag, hopStep, siteCoupDE, bondCoupDE,
    paperBond, paperHop, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Pi.zero_apply, hr]
  split_ifs <;> ring

/-- The thermal trace of the corner at the complex temperature `b`:
`Z_L(b) = Tr exp(-b (2/u_L)^{2/3} L^{1/6}(2√L - G_L))` (eq:ZL with eq:cl-abprime). -/
def cornerZc (C : ℝ) (L : ℕ) (b : ℂ) : ℂ :=
  trace (exp ((-(paperTauC b (Real.logb 2 L))) •
    ((L : ℝ) ^ ((1 : ℝ) / 6) •
      ((2 * √(L : ℝ)) • (1 : Matrix (Fin L) (Fin L) ℝ) - cornerMatDE C L)).map
        (fun x : ℝ => (x : ℂ))))

theorem cornerZc_eq (C : ℝ) (L : ℕ) (b : ℂ) :
    cornerZc C L b =
      traceExpC (paperEdgeOp L) (noiseMatDE C L) (paperTauC b (Real.logb 2 L)) 1 := by
  unfold cornerZc traceExpC
  rw [← edgeOp_eq_cornerMatDE]
  congr 3
  ext i j
  simp

/-- The form factor of the tridiagonal corner, `F^{(2)}_{τ,L} = |Z_L(β + iτu_L)|²`. -/
def plateauF2DE (C β τ : ℝ) (L : ℕ) : ℝ := ‖cornerZc C L (plateauTemp β τ L)‖ ^ 2

/-- `𝔷_L(1) = |Z_L(b)|²`. -/
theorem plateauZ_one_eq (C : ℝ) (L : ℕ) (b : ℂ) :
    plateauZ (paperEdgeOp L) (noiseMatDE C L) (paperTauC b (Real.logb 2 L)) 1 =
      ((‖cornerZc C L b‖ ^ 2 : ℝ) : ℂ) := by
  have hM : (noiseMatDE C L).IsHermitian := BondNoise.isHermitian_tridiag _ _
  rw [plateauZ_one (paperEdgeOp L) (noiseMatDE C L) (paperEdgeOp_isHermitian L) hM, cornerZc_eq]

/-! ### The temperature in edge units -/

lemma kappaU_nonneg (L : ℕ) : 0 ≤ (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) :=
  Real.rpow_nonneg (div_nonneg (by norm_num) (EdgeBounds.logb_two_nonneg L)) _

lemma re_paperTauC_eq (b : ℂ) (L : ℕ) :
    (paperTauC b (Real.logb 2 L)).re = EdgeBounds.paperTau b.re L := by
  rw [re_paperTauC]; rfl

lemma norm_paperTauC (b : ℂ) (L : ℕ) :
    ‖paperTauC b (Real.logb 2 L)‖ = ‖b‖ * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) := by
  unfold paperTauC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kappaU_nonneg L)]

lemma kappaU_pos {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) : 0 < (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) := by
  have := logb_ge_512 hL
  exact Real.rpow_pos_of_pos (by positivity) _

lemma paperTau_pos' {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    0 < EdgeBounds.paperTau β L := mul_pos hβ (kappaU_pos hL)

/-! ### Real coupling: nothing is lost -/

/-- **The thermal trace at complex temperature is bounded through `Re b` alone**: for
`β = Re b > 0`, `|Z_L(b)| ≤ e^{τ_L(β) bondK(√2 Bmax)} Tr e^{-(τ_L(β)/4)H₀}`. -/
theorem norm_cornerZc_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) {b : ℂ}
    (hb : 0 < b.re) :
    ‖cornerZc C L b‖ ≤ traceBoundC C L 1 (EdgeBounds.paperTau b.re L) := by
  have ht : 0 < (paperTauC b (Real.logb 2 L)).re := by
    rw [re_paperTauC_eq]; exact paperTau_pos' hb hL
  rw [cornerZc_eq]
  refine (norm_traceExpC_le_real _ _ (paperEdgeOp_isHermitian L)
    (BondNoise.isHermitian_tridiag _ _) ht 1).trans ?_
  have hlam : effCoupling (paperTauC b (Real.logb 2 L)) 1 = 1 := by
    rw [effCoupling_eq ht.ne']; simp
  have hκ : (1 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by
    refine Real.one_le_rpow ?_ (by norm_num)
    exact le_trans (one_le_pow₀ (by norm_num)) hL
  have h := trace_exp_cornerDE_coupling_le hC hL (κ := 1) one_pos hκ (lam := 1)
    (by norm_num) ht.le
  rw [hlam]
  unfold traceBoundC
  rw [re_paperTauC_eq] at h ⊢
  exact h

/-- The form factor is bounded on every rank by its real-temperature counterpart. -/
theorem plateauF2DE_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) {β : ℝ}
    (hβ : 0 < β) (τ : ℝ) :
    plateauF2DE C β τ L ≤ traceBoundC C L 1 (EdgeBounds.paperTau β L) ^ 2 := by
  have h := norm_cornerZc_le hC hL (b := plateauTemp β τ L) (by rw [plateauTemp_re]; exact hβ)
  rw [plateauTemp_re] at h
  unfold plateauF2DE
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-! ### The truncation in the coupling along `b` -/

/-- **Taylor truncation at the complex temperature `b`.** For `β = Re b > 0`, `R ≥ 2` and
`R|b|/(2β) ≤ L^{1/6}`,
`|𝔷_L(1) - Σ_{k≤d} 𝔷_{L,k}| ≤ exp(c₁(C) R² |b|²/(8β u^{1/3})) (Tr e^{-(τ_L(β)/4)H₀})²
  R^{-(d+1)} R/(R-1)`, `u = log₂ L`. -/
theorem cornerDE_truncation_complex {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L)
    {b : ℂ} (hb : 0 < b.re) {R : ℝ} (hR : 2 ≤ R)
    (hRL : R * ‖b‖ / (2 * b.re) ≤ (L : ℝ) ^ ((1 : ℝ) / 6)) (d : ℕ) :
    ‖plateauZ (paperEdgeOp L) (noiseMatDE C L) (paperTauC b (Real.logb 2 L)) 1 -
        ∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff
          (plateauZ (paperEdgeOp L) (noiseMatDE C L) (paperTauC b (Real.logb 2 L))) k‖ ≤
      Real.exp (plateauKappa C * R ^ 2 * ‖b‖ ^ 2 /
          (8 * b.re * Real.logb 2 L ^ ((1 : ℝ) / 3))) *
        trace (exp ((-(EdgeBounds.paperTau b.re L / 4)) • paperEdgeOp L)) ^ 2 /
          R ^ (d + 1) * (R / (R - 1)) := by
  set t := paperTauC b (Real.logb 2 L) with ht
  set κ : ℝ := R * ‖b‖ / (2 * b.re) with hκdef
  have h64 := two_pow_512_le_64 hL
  have htre : t.re = EdgeBounds.paperTau b.re L := re_paperTauC_eq b L
  have ht0 : 0 < t.re := by rw [htre]; exact paperTau_pos' hb hL
  have hbn : b.re ≤ ‖b‖ := Complex.re_le_norm b
  have hκ1 : 1 ≤ κ := by
    rw [hκdef, le_div_iff₀ (by positivity)]
    nlinarith
  have hκ0 : 0 < κ := by linarith
  have hRκ : R * ‖t‖ ≤ 2 * κ * t.re := by
    rw [htre, ht, norm_paperTauC, hκdef]
    unfold EdgeBounds.paperTau
    have : 2 * (R * ‖b‖ / (2 * b.re)) * (b.re * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ)) =
        R * (‖b‖ * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ)) := by
      field_simp
    rw [this]
  have hR1 : 1 < R := by linarith
  have htrunc := plateauZ_cornerDE_truncation hC hL ht0 hR1 hκ0 hRL hRκ d
  refine htrunc.trans ?_
  have hu := logb_ge_512 hL
  have hc : 0 < Real.logb 2 L ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have hexp := re_mul_bondK_le hC hL hκ1 hb.le
  have htr0 : 0 < trace (exp ((-(EdgeBounds.paperTau b.re L / 4)) • paperEdgeOp L)) :=
    trace_exp_paper_pos L (by omega) _
  have hTB : traceBoundC C L κ t.re ^ 2 ≤
      Real.exp (plateauKappa C * R ^ 2 * ‖b‖ ^ 2 /
          (8 * b.re * Real.logb 2 L ^ ((1 : ℝ) / 3))) *
        trace (exp ((-(EdgeBounds.paperTau b.re L / 4)) • paperEdgeOp L)) ^ 2 := by
    unfold traceBoundC
    rw [htre, mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have e : κ ^ 2 * b.re * plateauKappa C / (4 * Real.logb 2 L ^ ((1 : ℝ) / 3)) * 2 =
        plateauKappa C * R ^ 2 * ‖b‖ ^ 2 / (8 * b.re * Real.logb 2 L ^ ((1 : ℝ) / 3)) := by
      rw [hκdef]; field_simp; ring
    push_cast
    linarith
  have hRpos : 0 < R ^ (d + 1) := by positivity
  have hRR : 0 ≤ R / (R - 1) := div_nonneg (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hTB hRpos.le) hRR

/-- **The truncation step of §4.2 before the plateau.** If
`c₁(C) |b|² ≤ log 2 · β u^{1/3} d` (`β = Re b`, `u = log₂ L`) and `|b|/β ≤ L^{1/6}`, the Taylor
polynomial of degree `d` in the noise coupling satisfies
`|𝔷_L(1) - Σ_{k≤d} 𝔷_{L,k}| ≤ (Tr e^{-(τ_L(β)/4)H₀})² 2^{-d/2}`. -/
theorem preplateau_truncation {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L)
    {b : ℂ} (hb : 0 < b.re) (hbL : ‖b‖ / b.re ≤ (L : ℝ) ^ ((1 : ℝ) / 6)) (d : ℕ)
    (hd : plateauKappa C * ‖b‖ ^ 2 ≤
      Real.log 2 * b.re * Real.logb 2 L ^ ((1 : ℝ) / 3) * d) :
    ‖plateauZ (paperEdgeOp L) (noiseMatDE C L) (paperTauC b (Real.logb 2 L)) 1 -
        ∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff
          (plateauZ (paperEdgeOp L) (noiseMatDE C L) (paperTauC b (Real.logb 2 L))) k‖ ≤
      trace (exp ((-(EdgeBounds.paperTau b.re L / 4)) • paperEdgeOp L)) ^ 2 *
        (2 : ℝ) ^ (-((d : ℝ) / 2)) := by
  have h64 := two_pow_512_le_64 hL
  have hRL : (2 : ℝ) * ‖b‖ / (2 * b.re) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact hbL
  refine (cornerDE_truncation_complex hC hL hb (le_refl 2) hRL d).trans ?_
  have hu := logb_ge_512 hL
  have hc : 0 < Real.logb 2 L ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  set Tr := trace (exp ((-(EdgeBounds.paperTau b.re L / 4)) • paperEdgeOp L)) with hTr
  have hE : plateauKappa C * 2 ^ 2 * ‖b‖ ^ 2 / (8 * b.re * Real.logb 2 L ^ ((1 : ℝ) / 3)) ≤
      (d : ℝ) / 2 * Real.log 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hexp : Real.exp (plateauKappa C * 2 ^ 2 * ‖b‖ ^ 2 /
      (8 * b.re * Real.logb 2 L ^ ((1 : ℝ) / 3))) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
    exact Real.exp_le_exp.mpr hE
  have h2d : (2 : ℝ) ^ ((d : ℝ) / 2) / 2 ^ d = (2 : ℝ) ^ (-((d : ℝ) / 2)) := by
    rw [← Real.rpow_natCast 2 d, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hTr2 : 0 ≤ Tr ^ 2 := sq_nonneg _
  calc Real.exp (plateauKappa C * 2 ^ 2 * ‖b‖ ^ 2 /
          (8 * b.re * Real.logb 2 L ^ ((1 : ℝ) / 3))) * Tr ^ 2 / 2 ^ (d + 1) * (2 / (2 - 1))
      = Tr ^ 2 * (Real.exp (plateauKappa C * 2 ^ 2 * ‖b‖ ^ 2 /
          (8 * b.re * Real.logb 2 L ^ ((1 : ℝ) / 3))) / 2 ^ d) := by
        rw [pow_succ]; field_simp; ring
    _ ≤ Tr ^ 2 * ((2 : ℝ) ^ ((d : ℝ) / 2) / 2 ^ d) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp (by positivity)) hTr2
    _ = Tr ^ 2 * (2 : ℝ) ^ (-((d : ℝ) / 2)) := by rw [h2d]

/-! ### The plateau scale -/

/-- `|β + iτu|² = β² + τ²u²`. -/
theorem plateau_normSq (β τ : ℝ) (L : ℕ) :
    ‖plateauTemp β τ L‖ ^ 2 = β ^ 2 + (τ * Real.logb 2 L) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, plateauTemp, Complex.normSq_add_mul_I]

/-- **At the plateau temperature the admissible `κ` grows like `u`**: if
`R |t| ≤ 2κ Re t` at `t = (β + iτu)(2/u)^{2/3}` (`β, τ, R > 0`), then `κ ≥ R τ u/(2β)`. -/
theorem plateau_kappa_ge {β τ R κ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (hR : 0 ≤ R) {L : ℕ}
    (hL : (2 : ℝ) ^ 512 ≤ L)
    (h : R * ‖paperTauC (plateauTemp β τ L) (Real.logb 2 L)‖ ≤
      2 * κ * (paperTauC (plateauTemp β τ L) (Real.logb 2 L)).re) :
    R * τ * Real.logb 2 L / (2 * β) ≤ κ := by
  have hk := kappaU_pos hL
  have hu := logb_ge_512 hL
  rw [norm_paperTauC, re_paperTauC, plateauTemp_re] at h
  have h1 : R * ‖plateauTemp β τ L‖ ≤ 2 * κ * β := by
    have : R * ‖plateauTemp β τ L‖ * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) ≤
        2 * κ * β * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) := by nlinarith
    exact le_of_mul_le_mul_right this hk
  have h2 : τ * Real.logb 2 L ≤ ‖plateauTemp β τ L‖ := by
    have hsq := plateau_normSq β τ L
    have h0 : 0 ≤ τ * Real.logb 2 L := mul_nonneg hτ (by linarith)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hsq]; nlinarith [sq_nonneg β]
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h2 hR
  nlinarith

/-- **The exponent of `cornerDE_truncation_complex` at the plateau temperature** is at least
`c₁(C) R² τ² u^{5/3}/(8β)`. -/
theorem plateau_exponent_ge {C : ℝ} (hC : -1 ≤ C) {β τ R : ℝ} (hβ : 0 < β) {L : ℕ}
    (hL : (2 : ℝ) ^ 512 ≤ L) :
    plateauKappa C * R ^ 2 * τ ^ 2 * Real.logb 2 L ^ ((5 : ℝ) / 3) / (8 * β) ≤
      plateauKappa C * R ^ 2 * ‖plateauTemp β τ L‖ ^ 2 /
        (8 * (plateauTemp β τ L).re * Real.logb 2 L ^ ((1 : ℝ) / 3)) := by
  have hu := logb_ge_512 hL
  have hu0 : 0 < Real.logb 2 L := by linarith
  have hc : 0 < Real.logb 2 L ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hu0 _
  have hp := plateauKappa_pos hC
  have h53 : Real.logb 2 L ^ ((5 : ℝ) / 3) * Real.logb 2 L ^ ((1 : ℝ) / 3) =
      Real.logb 2 L ^ 2 := by
    rw [← Real.rpow_add hu0, ← Real.rpow_natCast]; norm_num
  rw [plateau_normSq, plateauTemp_re, div_le_div_iff₀ (by positivity) (by positivity)]
  have hR2 : 0 ≤ plateauKappa C * R ^ 2 := mul_nonneg hp.le (sq_nonneg R)
  have key : τ ^ 2 * Real.logb 2 L ^ ((5 : ℝ) / 3) * Real.logb 2 L ^ ((1 : ℝ) / 3) ≤
      β ^ 2 + (τ * Real.logb 2 L) ^ 2 := by
    rw [mul_assoc, h53]; nlinarith [sq_nonneg β]
  have := mul_le_mul_of_nonneg_left key (mul_nonneg hR2 (by positivity : (0 : ℝ) ≤ 8 * β))
  nlinarith

end MellinAveraging.TridiagPlateau

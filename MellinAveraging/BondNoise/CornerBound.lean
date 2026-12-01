import Mathlib
import MellinAveraging.BondNoise.HermDomination
import MellinAveraging.BondNoise.Energy
import MellinAveraging.BondNoise.Bands

/-!
# I1′ for the corner with site and bond noise

`‖𝔷_L(v)‖ ≤ Π_a e^{τ_a K} Tr e^{-(τ_a/4) H₀}` for `|v| ≤ 2` (`norm_cornerZDE_le`): the complex
coupling is reduced to the real coupling `Re v` by `norm_thermalZM_le` (Schur domination), and the
real coupling by the energy bound `trace_exp_bond_le` with `f = (V + W)/√2`. In polynomial form
(`norm_cornerZDE_le_poly`, `cornerZDE_bound`): `‖𝔷_L(v)‖ ≤ K (1 + log₂ L)^{5n/2}` for all large `L`.
-/

open Matrix NormedSpace Finset Filter

noncomputable section

namespace MellinAveraging.BondNoise

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerInputs
  MellinAveraging.SAO MellinAveraging.TridiagDE

lemma two_pow_512_le_64 {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) : 64 ≤ L := by
  have : (64 : ℝ) ≤ L := le_trans (le_trans (by norm_num : (64 : ℝ) ≤ 2 ^ 6)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hL
  exact_mod_cast this

lemma rpow_sixth_le_third {L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) ^ ((1 : ℝ) / 6) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL) (by norm_num)

/-- The largeness conditions of the energy bound for the corner, for `L ≥ 2^{512}`. -/
lemma corner_energy_conds {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    120 * (√2 * MmaxDE L) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) ∧
      6 * (√2 * ΛmaxDE L) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) ∧
      64 * MmaxDE L ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := by
  have h64 := two_pow_512_le_64 hL
  have h3 := rpow_sixth_le_third (L := L) (by omega)
  have hM := MmaxDE_le hL
  have hΛ := ΛmaxDE_le hL
  have hM0 := MmaxDE_nonneg L
  have hΛ0 : 0 ≤ ΛmaxDE L := by
    have := hΛ; have := (cellPot_VWcut (C := 0) (by norm_num) L).lip_nonneg
    have hs : 0 < √2 := by positivity
    nlinarith
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **I1′ for the corner**: for `L ≥ 2^{512}`, `C ≥ -1`, temperatures `≥ 0` and `|v| ≤ 2`,
`‖𝔷_L(v)‖ ≤ Π_a e^{τ_a K} Tr e^{-(τ_a/4) H₀}`, `K = bondK (√2 Bmax C L)`. -/
theorem norm_cornerZDE_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) {n : ℕ}
    (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a) (v : ℂ) (hv : ‖v‖ ≤ 2) :
    ‖cornerZDE C β L v‖ ≤ ∏ a, Real.exp (EdgeBounds.paperTau (β a) L * bondK (√2 * Bmax C L)) *
      trace (exp ((-(EdgeBounds.paperTau (β a) L / 4)) • paperEdgeOp L)) := by
  have h64 := two_pow_512_le_64 hL
  obtain ⟨hML, hΛL, hMW⟩ := corner_energy_conds hL
  have hσ : |v.re| ≤ 2 := (Complex.abs_re_le_norm v).trans hv
  unfold cornerZDE
  refine (norm_thermalZM_le _ _ (paperEdgeOp_isHermitian L) (isHermitian_tridiag _ _) _ v).trans ?_
  refine Finset.prod_le_prod₀ (fun a _ => trace_exp_nonneg
    (((paperEdgeOp_isHermitian L).add ((isHermitian_tridiag _ _).smul (IsSelfAdjoint.all _))).smul
      (IsSelfAdjoint.all _))) fun a _ => ?_
  exact trace_exp_bond_le h64 (cellPot_VWcut hC L) hML hΛL (fun j : Fin L => siteCoupDE C L j)
    (bondCoupDE C L) (fun i => siteCoup_add_bondCoup (by omega) i i.isLt)
    (fun j hj => abs_bondCoupDE_le hC (by omega) hj) hMW hσ
    (paperTau_nonneg (hβ a) L)

lemma bondK_le_cornerK {C : ℝ} (hC : -1 ≤ C) (L : ℕ) :
    bondK (√2 * Bmax C L) ≤ 2 * cornerK C L + 4 := by
  have hB : 0 ≤ Bmax C L := by
    unfold Bmax Bband
    have := Real.sqrt_nonneg ((mY L : ℕ) : ℝ)
    nlinarith
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold bondK cornerK
  rw [mul_pow, hsq]
  nlinarith

/-- **I1′ in polynomial form**: for `L ≥ 2^{512}` with the free-trace condition at `β_a/2`,
`‖𝔷_L(v)‖ ≤ Π_a e^{β_a (2κ(C) + 4)} · 6(1 + 4/β_a)^{3/2} (1 + log₂ L)^{5/2}` for `|v| ≤ 2`. -/
theorem norm_cornerZDE_le_poly {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) {n : ℕ}
    (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    (hcond : ∀ a, 4 * (freeE (β a / 2) L + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3)) (v : ℂ) (hv : ‖v‖ ≤ 2) :
    ‖cornerZDE C β L v‖ ≤ ∏ a, Real.exp (β a * (2 * cornerKappa C + 4)) *
      (6 * ((1 + 2 / (β a / 2)) * √(1 + 2 / (β a / 2))) * (1 + Real.logb 2 L) ^ ((5 : ℝ) / 2)) := by
  have h64 := two_pow_512_le_64 hL
  refine (norm_cornerZDE_le hC hL β (fun a => (hβ a).le) v hv).trans ?_
  refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg (Real.exp_pos _).le
    (trace_exp_paper_pos L (by omega) _).le) fun a _ => ?_
  have hτ0 := paperTau_nonneg (hβ a).le L
  have hτK : EdgeBounds.paperTau (β a) L * bondK (√2 * Bmax C L) ≤ β a * (2 * cornerKappa C + 4) := by
    have h1 := paperTau_mul_cornerK_le hC (hβ a).le hL
    have h2 := paperTau_le_self (hβ a).le hL
    have h3 := mul_le_mul_of_nonneg_left (bondK_le_cornerK hC L) hτ0
    nlinarith
  have htr : trace (exp ((-(EdgeBounds.paperTau (β a) L / 4)) • paperEdgeOp L)) ≤
      6 * ((1 + 2 / (β a / 2)) * √(1 + 2 / (β a / 2))) * (1 + Real.logb 2 L) ^ ((5 : ℝ) / 2) := by
    have hb : 0 < β a / 2 := by linarith [hβ a]
    have e : EdgeBounds.paperTau (β a) L / 4 = EdgeBounds.paperTau (β a / 2) L / 2 := by
      unfold EdgeBounds.paperTau; ring
    rw [e]
    exact (free_trace_paperTau hb (by omega) (hcond a)).trans (freeE_poly hb (by omega))
  exact mul_le_mul (Real.exp_le_exp.mpr hτK) htr (trace_exp_paper_pos L (by omega) _).le
    (Real.exp_pos _).le

/-- **The `bound` field of `DECornerInputs`**: `‖𝔷_L(v)‖ ≤ K (1 + log₂ L)^A` for all large `L` and
`|v| ≤ 2`, with `A = 5n/2`. -/
theorem cornerZDE_bound {C : ℝ} (hC : -1 ≤ C) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ v : ℂ, ‖v‖ ≤ 2 →
      ‖cornerZDE C β L v‖ ≤ K * (1 + Real.logb 2 L) ^ A := by
  have hev : ∀ᶠ L : ℕ in atTop, ∀ a, 4 * (freeE (β a / 2) L + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3) :=
    eventually_all.mpr fun a => eventually_free_trace_cond (by linarith [hβ a])
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hev
  obtain ⟨L₂, hL₂⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ 512) (by norm_num : (1 : ℝ) < 2)
  refine ⟨∏ a, Real.exp (β a * (2 * cornerKappa C + 4)) *
      (6 * ((1 + 2 / (β a / 2)) * √(1 + 2 / (β a / 2)))), (5 : ℝ) / 2 * n,
    max L₁ (2 ^ L₂), fun L hL v hv => ?_⟩
  have hL512 : (2 : ℝ) ^ 512 ≤ L := by
    have h1 : (2 : ℝ) ^ 512 ≤ 2 ^ L₂ := hL₂.le
    have h2 : ((2 ^ L₂ : ℕ) : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
    push_cast at h2
    linarith
  refine (norm_cornerZDE_le_poly hC hL512 β hβ (hL₁ L ((le_max_left _ _).trans hL)) v hv).trans
    (le_of_eq ?_)
  have h64 := two_pow_512_le_64 hL512
  have hu : 0 ≤ 1 + Real.logb 2 L := by
    have := Real.logb_nonneg (b := 2) (by norm_num) (show (1 : ℝ) ≤ L by exact_mod_cast (by omega : 1 ≤ L))
    linarith
  calc ∏ a, Real.exp (β a * (2 * cornerKappa C + 4)) *
        (6 * ((1 + 2 / (β a / 2)) * √(1 + 2 / (β a / 2))) * (1 + Real.logb 2 L) ^ ((5 : ℝ) / 2))
      = ∏ a, ((Real.exp (β a * (2 * cornerKappa C + 4)) *
          (6 * ((1 + 2 / (β a / 2)) * √(1 + 2 / (β a / 2))))) * (1 + Real.logb 2 L) ^ ((5 : ℝ) / 2)) :=
        Finset.prod_congr rfl fun a _ => by ring
    _ = (∏ a, Real.exp (β a * (2 * cornerKappa C + 4)) *
          (6 * ((1 + 2 / (β a / 2)) * √(1 + 2 / (β a / 2))))) *
          ((1 + Real.logb 2 L) ^ ((5 : ℝ) / 2)) ^ n := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := by rw [Real.rpow_mul hu, Real.rpow_natCast]

end MellinAveraging.BondNoise

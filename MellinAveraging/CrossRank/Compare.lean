import Mathlib
import MellinAveraging.CrossRank.Forms
import MellinAveraging.CrossRank.Decouple

/-!
# Real-coupling comparison of the thermal traces of two ranks

`notes/crossrank/PROOF.md` §4.2–4.3. For real coupling `x ≥ 0` (`xM ≤ 1`), with
`ρ = |L - L_r|/L_r ≤ 1/64`, the thermal traces on the common depths `< D'` satisfy

  `|Tr e^{-τ_r G_{L_r}} - Tr e^{-τ_L G_L}| ≤ C_cmp ρ Tr e^{-τ_L F_L/4}`,

`G_N = F_N + x Q`, by the sandwich `σ₋B - e ≤ τ_r G_{L_r} ≤ σ₊B + e` (`B = τ_L G_L`,
`|σ± - 1| ≤ 14ρ`, `e ≤ 18ρ`), Courant–Fischer and the scaling lemma. With the truncation at the
depth `D'` (`Decouple`), the full traces of the two ranks differ by `C_cmp ρ Tr e^{-τ_L H^L/4} +
truncErr_L + truncErr_{L_r}`.
-/

open Matrix NormedSpace Finset

noncomputable section

namespace MellinAveraging.CrossRank

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.TridiagDE
  MellinAveraging.WhiteNoiseLimit.CornerInputs

/-! ### Scalar facts -/

lemma abs_rpow_two_thirds_sub_one_le {q : ℝ} (hq : 0 < q) :
    |q ^ ((2 : ℝ) / 3) - 1| ≤ |q - 1| := by
  rcases le_or_gt 1 q with h1 | h1
  · have ha : 1 ≤ q ^ ((2 : ℝ) / 3) := Real.one_le_rpow h1 (by norm_num)
    have hb : q ^ ((2 : ℝ) / 3) ≤ q ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [Real.rpow_one] at hb
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have ha : q ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hq.le h1.le (by norm_num)
    have hb : q ^ (1 : ℝ) ≤ q ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hq h1.le (by norm_num)
    rw [Real.rpow_one] at hb
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

lemma cZero_eq {N : ℕ} (hN : 1 ≤ N) : cZero N = 2 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold cZero
  rw [Real.sqrt_eq_rpow, show (2 : ℝ) / 3 = 1 / 6 + 1 / 2 by norm_num, Real.rpow_add hN0]
  ring

lemma lam_eq {L Lr : ℕ} (hL : 1 ≤ L) (hLr : 1 ≤ Lr) :
    lam L Lr = ((Lr : ℝ) / L) ^ ((2 : ℝ) / 3) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast hLr
  unfold lam
  rw [cZero_eq hL, cZero_eq hLr, Real.div_rpow hLr0.le hL0.le]
  have : (0 : ℝ) < (L : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
  field_simp

/-- The window ratio `ρ = |L - L_r|/L_r`. -/
def rho (L Lr : ℕ) : ℝ := |(L : ℝ) - Lr| / Lr

lemma rho_nonneg (L Lr : ℕ) : 0 ≤ rho L Lr := by unfold rho; positivity

section Window

variable {L Lr : ℕ}

lemma window_L_ge (hLr : 1 ≤ Lr) (h : 2 * |(L : ℝ) - Lr| ≤ Lr) : (Lr : ℝ) / 2 ≤ L := by
  have := neg_abs_le ((L : ℝ) - Lr)
  linarith

lemma window_L_le (h : 2 * |(L : ℝ) - Lr| ≤ Lr) : (L : ℝ) ≤ 3 * Lr / 2 := by
  have := le_abs_self ((L : ℝ) - Lr)
  linarith

lemma abs_sub_div_L_le (hLr : 1 ≤ Lr) (h : 2 * |(L : ℝ) - Lr| ≤ Lr) :
    |(L : ℝ) - Lr| / L ≤ 2 * rho L Lr := by
  have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast hLr
  have hLge := window_L_ge hLr h
  have hL0 : (0 : ℝ) < L := by linarith
  unfold rho
  rw [div_le_iff₀ hL0]
  have : 0 ≤ |(L : ℝ) - Lr| := abs_nonneg _
  have e : 2 * (|(L : ℝ) - Lr| / Lr) * L = |(L : ℝ) - Lr| * (2 * L / Lr) := by
    field_simp
  rw [e]
  have h2 : 1 ≤ 2 * (L : ℝ) / Lr := by rw [le_div_iff₀ hLr0]; linarith
  nlinarith

lemma abs_lam_sub_one_le (hL : 1 ≤ L) (hLr : 1 ≤ Lr) (h : 2 * |(L : ℝ) - Lr| ≤ Lr) :
    |lam L Lr - 1| ≤ 2 * rho L Lr := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast hLr
  rw [lam_eq hL hLr]
  refine (abs_rpow_two_thirds_sub_one_le (by positivity)).trans ?_
  rw [show (Lr : ℝ) / L - 1 = -(((L : ℝ) - Lr) / L) by field_simp; ring, abs_neg, abs_div,
    abs_of_pos hL0]
  exact abs_sub_div_L_le hLr h

lemma abs_log_sub_log_le (hL : 1 ≤ L) (hLr : 1 ≤ Lr) (h : 2 * |(L : ℝ) - Lr| ≤ Lr) :
    |Real.log L - Real.log Lr| ≤ 2 * rho L Lr := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast hLr
  have h1 := abs_sub_div_L_le hLr h
  rw [abs_le]
  constructor
  · -- `log Lr - log L ≤ Lr/L - 1 ≤ |L - Lr|/L`
    have := Real.log_le_sub_one_of_pos (show 0 < (Lr : ℝ) / L by positivity)
    rw [Real.log_div hLr0.ne' hL0.ne'] at this
    have h2 : (Lr : ℝ) / L - 1 ≤ |(L : ℝ) - Lr| / L := by
      rw [show (Lr : ℝ) / L - 1 = ((Lr : ℝ) - L) / L by field_simp]
      exact div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) hL0.le
    linarith
  · have := Real.log_le_sub_one_of_pos (show 0 < (L : ℝ) / Lr by positivity)
    rw [Real.log_div hL0.ne' hLr0.ne'] at this
    have h2 : (L : ℝ) / Lr - 1 ≤ 2 * rho L Lr := by
      rw [show (L : ℝ) / Lr - 1 = ((L : ℝ) - Lr) / Lr by field_simp]
      unfold rho
      have : ((L : ℝ) - Lr) / Lr ≤ |(L : ℝ) - Lr| / Lr :=
        div_le_div_of_nonneg_right (le_abs_self _) hLr0.le
      have : 0 ≤ |(L : ℝ) - Lr| / Lr := by positivity
      linarith
    linarith

/-- `|τ_r/τ_L - 1| ≤ 2ρ` for `L, L_r ≥ 3`. -/
lemma abs_tau_ratio_sub_one_le {β : ℝ} (hβ : 0 < β) (hL : 3 ≤ L) (hLr : 3 ≤ Lr)
    (h : 2 * |(L : ℝ) - Lr| ≤ Lr) :
    |EdgeBounds.paperTau β Lr / EdgeBounds.paperTau β L - 1| ≤ 2 * rho L Lr := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLr3 : (3 : ℝ) ≤ Lr := by exact_mod_cast hLr
  have hlogLr : 1 ≤ Real.log Lr := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL
    linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have huL : 0 < Real.logb 2 L := by rw [Real.logb]; positivity
  have hlogLr0 : (0 : ℝ) < Real.log Lr := by linarith
  have huLr : 0 < Real.logb 2 Lr := by rw [Real.logb]; positivity
  have hratio : EdgeBounds.paperTau β Lr / EdgeBounds.paperTau β L =
      (Real.log L / Real.log Lr) ^ ((2 : ℝ) / 3) := by
    unfold EdgeBounds.paperTau
    rw [show (2 / 3 : ℝ) = (2 : ℝ) / 3 by norm_num, mul_div_mul_left _ _ hβ.ne',
      ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    rw [Real.logb, Real.logb]
    field_simp
  rw [hratio]
  refine (abs_rpow_two_thirds_sub_one_le (by positivity)).trans ?_
  rw [show Real.log L / Real.log Lr - 1 = (Real.log L - Real.log Lr) / Real.log Lr by
    field_simp, abs_div, abs_of_pos (by linarith : (0 : ℝ) < Real.log Lr)]
  refine (div_le_self (abs_nonneg _) hlogLr).trans ?_
  exact abs_log_sub_log_le (by omega) (by omega) h

end Window

/-! ### The comparison of the top blocks -/

/-- The comparison constant. -/
def Ccmp : ℝ := 300 * Real.exp 7

/-- Scalar bookkeeping of the sandwich. -/
lemma combine_bounds {T T' S Tm Tp e δ : ℝ} (hT0 : 0 ≤ T) (hT'0 : 0 ≤ T') (he0 : 0 ≤ e)
    (he1 : e ≤ 1 / 2) (hδS : 0 ≤ δ * S) (hup : T' ≤ Real.exp e * Tm)
    (hlo : Tp ≤ Real.exp e * T') (hTm : Tm ≤ T + δ * S) (hTp : T - δ * S ≤ Tp)
    (hTS : T ≤ Real.exp 3 * S) :
    |T' - T| ≤ (3 * δ + 4 * e * Real.exp 3) * S := by
  have hexp : Real.exp e ≤ 1 + 2 * e := exp_le_one_add_two_mul he0 he1
  have hE0 := Real.exp_pos e
  have hTd : 0 ≤ T + δ * S := by linarith
  have h1 : T' ≤ (1 + 2 * e) * (T + δ * S) := by
    calc T' ≤ Real.exp e * Tm := hup
      _ ≤ Real.exp e * (T + δ * S) := mul_le_mul_of_nonneg_left hTm hE0.le
      _ ≤ (1 + 2 * e) * (T + δ * S) := mul_le_mul_of_nonneg_right hexp hTd
  have h2 : T - δ * S ≤ (1 + 2 * e) * T' :=
    hTp.trans (hlo.trans (mul_le_mul_of_nonneg_right hexp hT'0))
  have h3 : 2 * e * T ≤ 2 * e * (Real.exp 3 * S) := mul_le_mul_of_nonneg_left hTS (by linarith)
  have h4 : 2 * e * (δ * S) ≤ δ * S := by
    have := mul_le_mul_of_nonneg_right (show 2 * e ≤ 1 by linarith) hδS
    linarith
  have h5 : 2 * e * T' ≤ 2 * e * ((1 + 2 * e) * (T + δ * S)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h6 : 2 * e * ((1 + 2 * e) * (T + δ * S)) ≤ 4 * e * (T + δ * S) := by
    have hle : 1 + 2 * e ≤ 2 := by linarith
    calc 2 * e * ((1 + 2 * e) * (T + δ * S)) = (2 * e * (T + δ * S)) * (1 + 2 * e) := by ring
      _ ≤ (2 * e * (T + δ * S)) * 2 :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (by linarith) hTd)
      _ = 4 * e * (T + δ * S) := by ring
  have h7 : 2 * e * T' = (1 + 2 * e) * T' - T' := by ring
  have h8 : (1 + 2 * e) * (T + δ * S) = T + δ * S + 2 * e * T + 2 * e * (δ * S) := by ring
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- **Thermal traces of a form sandwich**: if `σ₋B - 18ρ ≤ A' ≤ σ₊B + 18ρ` with
`|σ± - 1| ≤ 14ρ`, `ρ ≤ 1/64`, and `B ≥ -c₁`, `c₁ ≤ 3`, then
`|Tr e^{-A'} - Tr e^{-B}| ≤ 282 e^6 ρ Tr e^{-B/4}`. -/
theorem trace_compare_of_sandwich {m : ℕ} {B A' : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsHermitian)
    (hA' : A'.IsHermitian) {c₁ σp σm ρ e : ℝ} (hc₁0 : 0 ≤ c₁) (hc₁3 : c₁ ≤ 3) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 64) (he : e = 18 * ρ) (hσp : |σp - 1| ≤ 14 * ρ) (hσm : |σm - 1| ≤ 14 * ρ)
    (hBlow : ∀ ψ : Fin m → ℝ, -c₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ (B *ᵥ ψ))
    (hsand : ∀ ψ : Fin m → ℝ,
      ψ ⬝ᵥ (A' *ᵥ ψ) ≤ σp * (ψ ⬝ᵥ (B *ᵥ ψ)) + e * (ψ ⬝ᵥ ψ) ∧
      σm * (ψ ⬝ᵥ (B *ᵥ ψ)) - e * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ (A' *ᵥ ψ)) :
    |trace (exp ((-1 : ℝ) • A')) - trace (exp ((-1 : ℝ) • B))| ≤
      282 * Real.exp 6 * ρ * trace (exp ((-(1 / 4) : ℝ) • B)) := by
  have hdot : ∀ ψ : Fin m → ℝ, 0 ≤ ψ ⬝ᵥ ψ := fun ψ => by
    simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _
  have hup : trace (exp ((-1 : ℝ) • A')) ≤ Real.exp e * trace (exp ((-σm) • B)) := by
    refine trace_exp_le_of_quadForm (hA'.smul (IsSelfAdjoint.all _)) (hB.smul (IsSelfAdjoint.all _))
      fun ψ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith [(hsand ψ).2]
  have hlo : trace (exp ((-σp) • B)) ≤ Real.exp e * trace (exp ((-1 : ℝ) • A')) := by
    refine trace_exp_le_of_quadForm (hB.smul (IsSelfAdjoint.all _)) (hA'.smul (IsSelfAdjoint.all _))
      fun ψ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith [(hsand ψ).1]
  have hρs : 14 * ρ ≤ 1 / 2 := by linarith
  have hsc_p := abs_trace_exp_smul_sub_le hB hc₁0 hBlow (hσp.trans hρs)
  have hsc_m := abs_trace_exp_smul_sub_le hB hc₁0 hBlow (hσm.trans hρs)
  set S := trace (exp ((-(1 / 4) : ℝ) • B)) with hSdef
  set T := trace (exp ((-1 : ℝ) • B)) with hTdef
  set T' := trace (exp ((-1 : ℝ) • A')) with hT'def
  have hS0 : 0 ≤ S := trace_exp_nonneg (hB.smul (IsSelfAdjoint.all _))
  have hT0 : 0 ≤ T := trace_exp_nonneg (hB.smul (IsSelfAdjoint.all _))
  have hT'0 : 0 ≤ T' := trace_exp_nonneg (hA'.smul (IsSelfAdjoint.all _))
  have hC1 : 2 + c₁ * Real.exp (2 * c₁) ≤ 2 + 3 * Real.exp 6 := by
    have h1 : Real.exp (2 * c₁) ≤ Real.exp 6 := Real.exp_le_exp.mpr (by linarith)
    have h2 := mul_le_mul hc₁3 h1 (Real.exp_pos _).le (by norm_num)
    linarith
  have hTS : T ≤ Real.exp 3 * S := by
    refine trace_exp_le_of_quadForm (C := 3) (hB.smul (IsSelfAdjoint.all (-1 : ℝ)))
      (hB.smul (IsSelfAdjoint.all (-(1 / 4) : ℝ))) fun ψ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 := hBlow ψ
    have h2 := mul_le_mul_of_nonneg_right hc₁3 (hdot ψ)
    have h3 := hdot ψ
    linarith
  set δ := 14 * ρ * (2 + 3 * Real.exp 6) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hTm : trace (exp ((-σm) • B)) ≤ T + δ * S := by
    have h1 := (abs_le.mp hsc_m).2
    have h3 : |σm - 1| * (2 + c₁ * Real.exp (2 * c₁)) * S ≤ δ * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul hσm hC1 (by positivity) (by positivity)) hS0
    linarith
  have hTp : T - δ * S ≤ trace (exp ((-σp) • B)) := by
    have h1 := (abs_le.mp hsc_p).1
    have h3 : |σp - 1| * (2 + c₁ * Real.exp (2 * c₁)) * S ≤ δ * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul hσp hC1 (by positivity) (by positivity)) hS0
    linarith
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he1 : e ≤ 1 / 2 := by rw [he]; linarith
  have hcomb := combine_bounds hT0 hT'0 he0 he1 (mul_nonneg hδ0 hS0) hup hlo hTm hTp hTS
  refine hcomb.trans ?_
  have he3 : Real.exp 3 ≤ Real.exp 6 := Real.exp_le_exp.mpr (by norm_num)
  have he6 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have hk : 3 * δ + 4 * e * Real.exp 3 ≤ 282 * Real.exp 6 * ρ := by
    rw [hδdef, he]
    nlinarith [mul_le_mul_of_nonneg_left he3 hρ0, mul_le_mul_of_nonneg_left he6 hρ0]
  exact mul_le_mul_of_nonneg_right hk hS0

set_option maxHeartbeats 1000000 in
/-- **Top blocks of two ranks**: for `ρ ≤ 1/64`, `τ_L, τ_r ≤ 1`, real `x ∈ [0, 1/M]`,
`|Tr e^{-τ_r G_{L_r}} - Tr e^{-τ_L G_L}| ≤ C_cmp ρ Tr e^{-τ_L F_L/4}`. -/
theorem abs_trace_top_sub_le {β : ℝ} (hβ : 0 < β) {L Lr D' D : ℕ} (a : Fin (D + D) → ℝ)
    {M x : ℝ} (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (hx : 0 ≤ x) (hxM : x * M ≤ 1)
    (hL3 : 3 ≤ L) (hLr3 : 3 ≤ Lr) (h1 : 2 * D' ≤ L) (h2 : 2 * D' ≤ Lr)
    (hw : 2 * |(L : ℝ) - Lr| ≤ Lr) (hρ : rho L Lr ≤ 1 / 64)
    (hτL : EdgeBounds.paperTau β L ≤ 1) (hτr : EdgeBounds.paperTau β Lr ≤ 1) :
    |trace (exp ((-EdgeBounds.paperTau β Lr) • (depthFree Lr D' + x • noiseDepth D' a))) -
      trace (exp ((-EdgeBounds.paperTau β L) • (depthFree L D' + x • noiseDepth D' a)))| ≤
      Ccmp * rho L Lr *
        trace (exp ((-(EdgeBounds.paperTau β L / 4)) • depthFree L D')) := by
  have hL1 : 1 ≤ L := by omega
  have hLr1 : 1 ≤ Lr := by omega
  set τL := EdgeBounds.paperTau β L with hτLdef
  set τr := EdgeBounds.paperTau β Lr with hτrdef
  have hτL0 : 0 < τL := paperTau_pos hβ (by omega)
  have hτr0 : 0 < τr := paperTau_pos hβ (by omega)
  set ρ := rho L Lr with hρdef
  have hρ0 : 0 ≤ ρ := rho_nonneg L Lr
  set lm := lam L Lr with hlmdef
  have hlm0 : 0 < lm := lam_pos hL1 hLr1
  have hlm1 : |lm - 1| ≤ 2 * ρ := abs_lam_sub_one_le hL1 hLr1 hw
  have hlm2 : lm ≤ 2 := by have := le_abs_self (lm - 1); linarith
  have hτ1 : |τr / τL - 1| ≤ 2 * ρ := abs_tau_ratio_sub_one_le hβ hL3 hLr3 hw
  set κ := 2 * |(L : ℝ) - Lr| / Lr with hκdef
  have hκ : κ = 2 * ρ := by simp only [hκdef, hρdef, rho]; ring
  set μ := τr * lm / τL with hμdef
  have hμ : |μ - 1| ≤ 6 * ρ := by
    have e : μ - 1 = (τr / τL - 1) * lm + (lm - 1) := by
      simp only [hμdef]; field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hlm0]
    nlinarith
  set σp := (1 + κ) * μ with hσp
  set σm := (1 - κ) * μ with hσm
  have hμ2 : μ ≤ 4 := by have := le_abs_self (μ - 1); linarith
  have hσp1 : |σp - 1| ≤ 14 * ρ := by
    have e : σp - 1 = (μ - 1) + κ * μ := by simp only [hσp]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hμ0 : 0 ≤ μ := by simp only [hμdef]; positivity
    have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
    rw [abs_mul, abs_of_nonneg hκ0, abs_of_nonneg hμ0, hκ]
    nlinarith
  have hσm1 : |σm - 1| ≤ 14 * ρ := by
    have e : σm - 1 = (μ - 1) - κ * μ := by simp only [hσm]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have hμ0 : 0 ≤ μ := by simp only [hμdef]; positivity
    have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
    rw [abs_mul, abs_of_nonneg hκ0, abs_of_nonneg hμ0, hκ]
    nlinarith
  -- the matrices
  set F := depthFree L D' with hFdef
  set Fr := depthFree Lr D' with hFrdef
  set Q := noiseDepth D' a with hQdef
  obtain ⟨B, hBdef⟩ : ∃ B : Matrix (Fin D') (Fin D') ℝ, B = τL • (F + x • Q) := ⟨_, rfl⟩
  obtain ⟨A', hA'def⟩ : ∃ A' : Matrix (Fin D') (Fin D') ℝ, A' = τr • (Fr + x • Q) := ⟨_, rfl⟩
  have hF : F.IsHermitian := depthFree_isHermitian L D'
  have hFr : Fr.IsHermitian := depthFree_isHermitian Lr D'
  have hQ : Q.IsHermitian := noiseDepth_isHermitian D' a
  have hGh : ∀ (N' : Matrix (Fin D') (Fin D') ℝ), N'.IsHermitian → ∀ c : ℝ,
      (c • (N' + x • Q)).IsHermitian := fun N' hN c =>
    (hN.add (hQ.smul (IsSelfAdjoint.all x))).smul (IsSelfAdjoint.all c)
  have hB : B.IsHermitian := hBdef ▸ hGh F hF τL
  have hA' : A'.IsHermitian := hA'def ▸ hGh Fr hFr τr
  have hquad : ∀ (N' : Matrix (Fin D') (Fin D') ℝ) (c : ℝ) (ψ : Fin D' → ℝ),
      ψ ⬝ᵥ ((c • (N' + x • Q)) *ᵥ ψ) = c * (ψ ⬝ᵥ (N' *ᵥ ψ) + x * (ψ ⬝ᵥ (Q *ᵥ ψ))) := by
    intro N' c ψ
    rw [smul_mulVec, add_mulVec, smul_mulVec, dotProduct_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  have hFF := abs_quadForm_depthFree_sub_le hL1 hLr1 h1 h2
  have hF0 := quadForm_depthFree_nonneg hL1 (by omega : D' + 1 ≤ L)
  have hQb := abs_quadForm_noiseDepth_le D' hM0 ha
  have hxQ : ∀ ψ : Fin D' → ℝ, |x * (ψ ⬝ᵥ (Q *ᵥ ψ))| ≤ 3 * (ψ ⬝ᵥ ψ) := by
    intro ψ
    rw [abs_mul, abs_of_nonneg hx]
    have hψ : 0 ≤ ψ ⬝ᵥ ψ := by simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _
    calc x * |ψ ⬝ᵥ (Q *ᵥ ψ)| ≤ x * (3 * M * (ψ ⬝ᵥ ψ)) := mul_le_mul_of_nonneg_left (hQb ψ) hx
      _ = 3 * (x * M) * (ψ ⬝ᵥ ψ) := by ring
      _ ≤ 3 * 1 * (ψ ⬝ᵥ ψ) := by gcongr
      _ = 3 * (ψ ⬝ᵥ ψ) := by ring
  -- the error constants of the sandwich
  set e := 18 * ρ with hedef
  have he0 : 0 ≤ e := by positivity
  have hlmκ : |1 - (1 + κ) * lm| ≤ 6 * ρ ∧ |1 - (1 - κ) * lm| ≤ 6 * ρ := by
    rw [hκ]
    constructor
    · rw [show 1 - (1 + 2 * ρ) * lm = -((lm - 1) + 2 * ρ * lm) by ring, abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ρ * lm)]
      nlinarith
    · rw [show 1 - (1 - 2 * ρ) * lm = -((lm - 1) - 2 * ρ * lm) by ring, abs_neg]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ρ * lm)]
      nlinarith
  have hsand : ∀ ψ : Fin D' → ℝ,
      ψ ⬝ᵥ (A' *ᵥ ψ) ≤ σp * (ψ ⬝ᵥ (B *ᵥ ψ)) + e * (ψ ⬝ᵥ ψ) ∧
      σm * (ψ ⬝ᵥ (B *ᵥ ψ)) - e * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ (A' *ᵥ ψ) := by
    intro ψ
    rw [hA'def, hBdef, hquad, hquad]
    have hψ : 0 ≤ ψ ⬝ᵥ ψ := by simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _
    have hf := hFF ψ
    have hf0 := hF0 ψ
    have hq := hxQ ψ
    rw [abs_le] at hf hq
    set f := ψ ⬝ᵥ (F *ᵥ ψ)
    set fr := ψ ⬝ᵥ (Fr *ᵥ ψ)
    set q := x * (ψ ⬝ᵥ (Q *ᵥ ψ))
    have hστ : σp * τL = τr * (1 + κ) * lm ∧ σm * τL = τr * (1 - κ) * lm := by
      simp only [hσp, hσm, hμdef]; constructor <;> field_simp
    -- `τr q - σ τL q = τr (1 - (1 ± κ)λ) q`, bounded by `τr · 6ρ · 3 |ψ|² ≤ 18ρ |ψ|²`
    have hq1 : |τr * (1 - (1 + κ) * lm) * q| ≤ e * (ψ ⬝ᵥ ψ) := by
      rw [abs_mul, abs_mul, abs_of_pos hτr0]
      have hq' : |q| ≤ 3 * (ψ ⬝ᵥ ψ) := abs_le.mpr hq
      calc τr * |1 - (1 + κ) * lm| * |q| ≤ 1 * (6 * ρ) * (3 * (ψ ⬝ᵥ ψ)) := by
            gcongr
            exact hlmκ.1
        _ = e * (ψ ⬝ᵥ ψ) := by simp only [hedef]; ring
    have hq2 : |τr * (1 - (1 - κ) * lm) * q| ≤ e * (ψ ⬝ᵥ ψ) := by
      rw [abs_mul, abs_mul, abs_of_pos hτr0]
      have hq' : |q| ≤ 3 * (ψ ⬝ᵥ ψ) := abs_le.mpr hq
      calc τr * |1 - (1 - κ) * lm| * |q| ≤ 1 * (6 * ρ) * (3 * (ψ ⬝ᵥ ψ)) := by
            gcongr
            exact hlmκ.2
        _ = e * (ψ ⬝ᵥ ψ) := by simp only [hedef]; ring
    rw [abs_le] at hq1 hq2
    have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
    constructor
    · have : τr * fr ≤ τr * ((1 + κ) * lm * f) := by
        refine mul_le_mul_of_nonneg_left ?_ hτr0.le
        nlinarith
      nlinarith [hστ.1]
    · have : τr * ((1 - κ) * lm * f) ≤ τr * fr := by
        refine mul_le_mul_of_nonneg_left ?_ hτr0.le
        nlinarith
      nlinarith [hστ.2]
  -- the generic comparison
  set c₁ := 3 * τL with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₁3 : c₁ ≤ 3 := by simp only [hc₁]; linarith
  have hBlow : ∀ ψ : Fin D' → ℝ, -c₁ * (ψ ⬝ᵥ ψ) ≤ ψ ⬝ᵥ (B *ᵥ ψ) := by
    intro ψ
    rw [hBdef, hquad]
    have h1 := (abs_le.mp (hxQ ψ)).1
    have h2 := hF0 ψ
    have h3 := mul_le_mul_of_nonneg_left (show -(3 * (ψ ⬝ᵥ ψ)) ≤ x * (ψ ⬝ᵥ (Q *ᵥ ψ)) by linarith)
      hτL0.le
    have h4 := mul_nonneg hτL0.le h2
    simp only [hc₁]
    nlinarith
  have hcmp := trace_compare_of_sandwich hB hA' hc₁0 hc₁3 hρ0 hρ hedef hσp1 hσm1 hBlow hsand
  -- `Tr e^{-B/4} ≤ e Tr e^{-τ_L F/4}`
  have hSF : trace (exp ((-(1 / 4) : ℝ) • B)) ≤ Real.exp 1 * trace (exp ((-(τL / 4)) • F)) := by
    refine trace_exp_le_of_quadForm (C := 1) (hB.smul (IsSelfAdjoint.all (-(1 / 4) : ℝ)))
      (hF.smul (IsSelfAdjoint.all (-(τL / 4)))) fun ψ => ?_
    rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hBdef, hquad]
    have h1 := (abs_le.mp (hxQ ψ)).1
    have hψ : 0 ≤ ψ ⬝ᵥ ψ := by
      simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _
    have h3 := mul_le_mul_of_nonneg_left (show -(3 * (ψ ⬝ᵥ ψ)) ≤ x * (ψ ⬝ᵥ (Q *ᵥ ψ)) by linarith)
      hτL0.le
    have h4 := mul_le_mul_of_nonneg_right hτL hψ
    nlinarith
  have hA'e : trace (exp ((-τr) • (Fr + x • Q))) = trace (exp ((-1 : ℝ) • A')) := by
    rw [hA'def, smul_smul, neg_one_mul]
  have hBe : trace (exp ((-τL) • (F + x • Q))) = trace (exp ((-1 : ℝ) • B)) := by
    rw [hBdef, smul_smul, neg_one_mul]
  rw [hA'e, hBe]
  refine hcmp.trans ?_
  have hS0 : 0 ≤ trace (exp ((-(1 / 4) : ℝ) • B)) := trace_exp_nonneg (hB.smul (IsSelfAdjoint.all _))
  have hTF0 : 0 ≤ trace (exp ((-(τL / 4)) • F)) := trace_exp_nonneg (hF.smul (IsSelfAdjoint.all _))
  have hk : 282 * Real.exp 6 * ρ * Real.exp 1 ≤ Ccmp * ρ := by
    unfold Ccmp
    have : Real.exp 6 * Real.exp 1 = Real.exp 7 := by rw [← Real.exp_add]; norm_num
    have h7 : 0 ≤ Real.exp 7 * ρ := by positivity
    nlinarith
  calc 282 * Real.exp 6 * ρ * trace (exp ((-(1 / 4) : ℝ) • B))
      ≤ 282 * Real.exp 6 * ρ * (Real.exp 1 * trace (exp ((-(τL / 4)) • F))) :=
        mul_le_mul_of_nonneg_left hSF (by positivity)
    _ = (282 * Real.exp 6 * ρ * Real.exp 1) * trace (exp ((-(τL / 4)) • F)) := by ring
    _ ≤ Ccmp * ρ * trace (exp ((-(τL / 4)) • F)) := mul_le_mul_of_nonneg_right hk hTF0

end MellinAveraging.CrossRank

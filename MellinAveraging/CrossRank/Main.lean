import Mathlib
import MellinAveraging.CrossRank.Traces
import MellinAveraging.CrossRank.Interp
import MellinAveraging.TridiagDE.Inputs

/-!
# Cross-rank stability (§4.2 rank window): `DECrossRank` and `CrossRankStability`

`notes/crossrank/PROOF.md`. For two ranks `L`, `L_r` of one window (`2|L - L_r| ≤ L_r`,
`8D ≤ L_r`, `L_r ≥ L₀(β)`) and a depth vector `|a_i| ≤ M`, the entire function
`g(z) = 𝔷_L(a; z) - 𝔷_{L_r}(a; z)` is

* bounded by `B = 2 P^n` on `|z| ≤ 128 r`, `r = 1/((1 + Σ|β|) M)` (`norm_nearZDE_le`),
* `ε = C₁ P^n ρ`-small on the real segment `[0, r]` (`real_diff_le`: the min–max comparison of
  the free operators of the two ranks, `Compare`, and the truncation at depth `⌊L_r/4⌋`),

`P = 6 e^{384} Θ_β (1 + log₂ L_r)^{5/2}`, so by `coeff_le_of_real_small` its Taylor coefficients are
`≤ 63 √C₁ P^{2n} √ρ ((1 + Σ|β|) M)^j`, and `√ρ ≤ ρ^{1/4}`.

* **`deCrossRank`**: `TridiagDE.DECrossRank β` for `β > 0`.
* **`crossRankStability`**: `WhiteNoiseLimit.CornerModel.CrossRankStability β` for `β > 0` (the
  √2·V model is the bond-free case `a = append a_site 0`).
-/

open Matrix NormedSpace Finset Filter Topology

noncomputable section

namespace MellinAveraging.CrossRank

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.TridiagDE
  MellinAveraging.WhiteNoiseLimit.CornerInputs MellinAveraging.WhiteNoiseLimit.CornerModel
  MellinAveraging.CornerLocalize

variable {n : ℕ}

/-! ### Constants and largeness -/

/-- `Θ_β = 1 + Σ_b 6 (1 + 4/β_b)^{3/2}`. -/
def thetaB (β : Fin n → ℝ) : ℝ := 1 + ∑ b, 6 * ((1 + 4 / β b) * √(1 + 4 / β b))

lemma one_le_thetaB {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) : 1 ≤ thetaB β := by
  unfold thetaB
  have : 0 ≤ ∑ b, 6 * ((1 + 4 / β b) * √(1 + 4 / β b)) :=
    sum_nonneg fun b _ => by have := hβ b; positivity
  linarith

lemma le_thetaB {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) (b : Fin n) :
    6 * ((1 + 4 / β b) * √(1 + 4 / β b)) ≤ thetaB β := by
  unfold thetaB
  have := single_le_sum (f := fun b => 6 * ((1 + 4 / β b) * √(1 + 4 / β b)))
    (fun b _ => by have := hβ b; positivity) (mem_univ b)
  linarith

/-- The largeness conditions at one rank `N`. -/
structure LargeN (β : Fin n → ℝ) (N : ℕ) : Prop where
  ge : 64 ≤ N
  tau : ∀ b, EdgeBounds.paperTau (β b) N ≤ 1
  cond : ∀ b, 4 * (freeE (β b / 2) N + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3)

lemma eventually_largeN {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) : ∀ᶠ N : ℕ in atTop, LargeN β N := by
  have h1 : ∀ᶠ N : ℕ in atTop, ∀ b, EdgeBounds.paperTau (β b) N ≤ 1 :=
    eventually_all.mpr fun b => eventually_paperTau_le (hβ b) 1 one_pos
  have h2 : ∀ᶠ N : ℕ in atTop, ∀ b, 4 * (freeE (β b / 2) N + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
    eventually_all.mpr fun b => eventually_free_trace_cond (by linarith [hβ b])
  filter_upwards [h1, h2, eventually_ge_atTop 64] with N hA hB hC
  exact ⟨hC, hA, hB⟩

/-- The largeness conditions at the reference rank `L_r` (covering all ranks `N ≥ L_r/2`). -/
structure LargeR (β : Fin n → ℝ) (Lr : ℕ) : Prop where
  ge : 64 ≤ Lr
  ranks : ∀ N, Lr ≤ 2 * N → LargeN β N
  big : ∀ b, 10 * Real.exp 15 * (Lr : ℝ) ^ 2 ≤
    Real.exp (β b * (Lr : ℝ) ^ ((2 : ℝ) / 3) / (64 * (1 + Real.logb 2 Lr) ^ ((2 : ℝ) / 3)))

lemma exists_largeR {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) : ∃ L₀ : ℕ, ∀ Lr, L₀ ≤ Lr → LargeR β Lr := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_largeN hβ)
  have hbig : ∀ᶠ Lr : ℕ in atTop, ∀ b, 10 * Real.exp 15 * (Lr : ℝ) ^ 2 ≤
      Real.exp (β b * (Lr : ℝ) ^ ((2 : ℝ) / 3) / (64 * (1 + Real.logb 2 Lr) ^ ((2 : ℝ) / 3))) :=
    eventually_all.mpr fun b => tendsto_natCast_atTop_atTop.eventually
      (eventually_exp_dominates (hβ b))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hbig
  refine ⟨max (2 * N₀) (max N₁ 64), fun Lr hLr => ?_⟩
  simp only [max_le_iff] at hLr
  exact ⟨hLr.2.2, fun N hN => hN₀ N (by omega), hN₁ Lr hLr.2.1⟩

/-! ### Trace bounds -/

/-- The free-trace bound `TF = 6 Θ_β (1 + log₂ L_r)^{5/2}`. -/
def TF (β : Fin n → ℝ) (Lr : ℕ) : ℝ := 6 * thetaB β * (1 + Real.logb 2 Lr) ^ ((5 : ℝ) / 2)

lemma one_le_TF {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) (Lr : ℕ) : 1 ≤ TF β Lr := by
  unfold TF
  have h1 := one_le_thetaB hβ
  have h2 : 1 ≤ (1 + Real.logb 2 Lr) ^ ((5 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith [EdgeBounds.logb_two_nonneg Lr]) (by norm_num)
  nlinarith

lemma free_trace_le_TF {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) {N Lr : ℕ} (hN : LargeN β N)
    (hNL : N ≤ 2 * Lr) (b : Fin n) :
    trace (exp ((-(EdgeBounds.paperTau (β b) N / 4)) • paperEdgeOp N)) ≤ TF β Lr := by
  have hN2 : 2 ≤ N := by have := hN.ge; omega
  refine (free_trace_quarter_le (hβ b) hN2 (hN.cond b)).trans ?_
  have hu0 := EdgeBounds.logb_two_nonneg Lr
  have hlogN : 1 + Real.logb 2 N ≤ 2 * (1 + Real.logb 2 Lr) := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hLr1 : (1 : ℝ) ≤ Lr := by exact_mod_cast (show 1 ≤ Lr by omega)
    have : (N : ℝ) ≤ 2 * Lr := by exact_mod_cast hNL
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hN0 this
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at h
    linarith
  have hN1 : 0 ≤ 1 + Real.logb 2 N := by linarith [EdgeBounds.logb_two_nonneg N]
  have h1 : (1 + Real.logb 2 N) ^ ((5 : ℝ) / 2) ≤ 6 * (1 + Real.logb 2 Lr) ^ ((5 : ℝ) / 2) := by
    calc (1 + Real.logb 2 N) ^ ((5 : ℝ) / 2) ≤ (2 * (1 + Real.logb 2 Lr)) ^ ((5 : ℝ) / 2) :=
          Real.rpow_le_rpow hN1 hlogN (by norm_num)
      _ = 2 ^ ((5 : ℝ) / 2) * (1 + Real.logb 2 Lr) ^ ((5 : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 6 * (1 + Real.logb 2 Lr) ^ ((5 : ℝ) / 2) := by
          gcongr
          have hs : √(2 : ℝ) ≤ 3 / 2 :=
            (Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (3 / 2) ^ 2 by norm_num)).trans
              (le_of_eq (Real.sqrt_sq (by norm_num)))
          have he : (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * √2 := by
            rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
              Real.sqrt_eq_rpow]
            norm_num
          linarith
  have h2 := le_thetaB hβ b
  have h3 : 0 ≤ 6 * ((1 + 4 / β b) * √(1 + 4 / β b)) := by have := hβ b; positivity
  unfold TF
  calc 6 * ((1 + 4 / β b) * √(1 + 4 / β b)) * (1 + Real.logb 2 N) ^ ((5 : ℝ) / 2)
      ≤ thetaB β * (6 * (1 + Real.logb 2 Lr) ^ ((5 : ℝ) / 2)) :=
        mul_le_mul h2 h1 (Real.rpow_nonneg hN1 _) (by linarith [one_le_thetaB hβ])
    _ = 6 * thetaB β * (1 + Real.logb 2 Lr) ^ ((5 : ℝ) / 2) := by ring

lemma trace_full_le_TF {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) {N Lr D : ℕ} {a : Fin (D + D) → ℝ}
    (hN : LargeN β N) (hNL : N ≤ 2 * Lr) {M x : ℝ} (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M)
    (hx : 0 ≤ x) (hxM : x * M ≤ 1) (b : Fin n) :
    trace (exp ((-EdgeBounds.paperTau (β b) N) • (paperEdgeOp N + x • nearNoiseDE N D a))) ≤
      Real.exp 3 * TF β Lr := by
  have hτ0 := (paperTau_pos (hβ b) (by have := hN.ge; omega : 2 ≤ N)).le
  refine (trace_corner_le hM0 ha hx hxM hτ0).trans ?_
  have h1 : Real.exp (3 * EdgeBounds.paperTau (β b) N) ≤ Real.exp 3 :=
    Real.exp_le_exp.mpr (by linarith [hN.tau b])
  have h2 := (trace_free_le_quarter N hτ0).trans (free_trace_le_TF hβ hN hNL b)
  exact mul_le_mul h1 h2 (trace_exp_nonneg ((paperEdgeOp_isHermitian N).smul
    (IsSelfAdjoint.all _))) (Real.exp_pos _).le

/-! ### The real-coupling difference -/

/-- `ε`-constant: `C₁ = n (C_cmp + 2) + 128`. -/
def C1 (n : ℕ) : ℝ := n * (Ccmp + 2) + 128

/-- `P = e^{384} TF`. -/
def PP (β : Fin n → ℝ) (Lr : ℕ) : ℝ := Real.exp 384 * TF β Lr

lemma one_le_PP {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) (Lr : ℕ) : 1 ≤ PP β Lr := by
  unfold PP
  have := one_le_TF hβ Lr
  have := Real.one_le_exp (show (0 : ℝ) ≤ 384 by norm_num)
  nlinarith

lemma window_nat {L Lr : ℕ} (hw : 2 * |(L : ℝ) - Lr| ≤ Lr) : Lr ≤ 2 * L ∧ L ≤ 2 * Lr := by
  have h1 := le_abs_self ((L : ℝ) - Lr)
  have h2 := neg_abs_le ((L : ℝ) - Lr)
  constructor
  · have : (Lr : ℝ) ≤ 2 * L := by linarith
    exact_mod_cast this
  · have : (L : ℝ) ≤ 2 * Lr := by linarith
    exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- **The real-coupling difference**: for `L ≠ L_r` in one window, `x ∈ [0, 1/M]`,
`|𝔷_L(a; x) - 𝔷_{L_r}(a; x)| ≤ C₁ P^n ρ`. -/
theorem real_diff_le {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) {L Lr D : ℕ} (hR : LargeR β Lr)
    (hw : 2 * |(L : ℝ) - Lr| ≤ Lr) (h8 : 8 * D ≤ Lr) (hne : L ≠ Lr) {a : Fin (D + D) → ℝ}
    {M x : ℝ} (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (hx : 0 ≤ x) (hxM : x * M ≤ 1) :
    ‖nearZDE β L D a x - nearZDE β Lr D a x‖ ≤ C1 n * PP β Lr ^ n * rho L Lr := by
  obtain ⟨hw1, hw2⟩ := window_nat hw
  have hLr64 := hR.ge
  have hLN : LargeN β L := hR.ranks L hw1
  have hLrN : LargeN β Lr := hR.ranks Lr (by omega)
  rw [nearZDE_ofReal, nearZDE_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set T : Fin n → ℝ := fun b => trace (exp ((-EdgeBounds.paperTau (β b) L) •
    (paperEdgeOp L + x • nearNoiseDE L D a))) with hTdef
  set T' : Fin n → ℝ := fun b => trace (exp ((-EdgeBounds.paperTau (β b) Lr) •
    (paperEdgeOp Lr + x • nearNoiseDE Lr D a))) with hT'def
  have hρ0 := rho_nonneg L Lr
  have hρ1 : 1 / (Lr : ℝ) ≤ rho L Lr := by
    have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast (show 0 < Lr by omega)
    unfold rho
    refine div_le_div_of_nonneg_right ?_ hLr0.le
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (L : ℝ) + 1 ≤ Lr := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (Lr : ℝ) + 1 ≤ L := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  set Tb := Real.exp 3 * TF β Lr
  have hTF1 := one_le_TF hβ Lr
  have hTb : 0 ≤ Tb := by positivity
  have hT : ∀ b, |T b| ≤ Tb := fun b => by
    rw [abs_of_nonneg (trace_exp_nonneg ((corner_isHermitian x).smul (IsSelfAdjoint.all _)))]
    exact trace_full_le_TF hβ hLN hw2 hM0 ha hx hxM b
  have hT' : ∀ b, |T' b| ≤ Tb := fun b => by
    rw [abs_of_nonneg (trace_exp_nonneg ((corner_isHermitian x).smul (IsSelfAdjoint.all _)))]
    exact trace_full_le_TF hβ hLrN (by omega : Lr ≤ 2 * Lr) hM0 ha hx hxM b
  have hP1 := one_le_PP hβ Lr
  have hTbP : Tb ≤ PP β Lr := by
    unfold PP
    have : Real.exp 3 ≤ Real.exp 384 := Real.exp_le_exp.mpr (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hprod_le : ∀ (f : Fin n → ℝ), (∀ b, |f b| ≤ Tb) → |∏ b, f b| ≤ Tb ^ n := by
    intro f hf
    rw [Finset.abs_prod]
    calc ∏ b, |f b| ≤ ∏ _b : Fin n, Tb := Finset.prod_le_prod₀ (fun b _ => abs_nonneg _) fun b _ => hf b
      _ = Tb ^ n := by rw [prod_const, card_univ, Fintype.card_fin]
  have hC1 : (128 : ℝ) ≤ C1 n := by
    have : 0 ≤ (n : ℝ) * (Ccmp + 2) := by unfold Ccmp; positivity
    unfold C1; linarith
  by_cases hρ : rho L Lr ≤ 1 / 64
  · -- the main case: termwise comparison
    have hδ : ∀ b, |T b - T' b| ≤ (Ccmp * TF β Lr + 2) * rho L Lr := by
      intro b
      rw [abs_sub_comm]
      have hcmp := abs_trace_corner_sub_le (hβ b) (a := a) (D' := Lr / 4) hM0 ha hx hxM
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw hρ
        (hLN.tau b) (hLrN.tau b)
      have hfree := free_trace_le_TF hβ hLN hw2 b
      have htrL := truncErr_le_inv (hβ b) (N := L) (Lr := Lr) (by omega) hw1 hw2 (hR.big b)
      have htrR := truncErr_le_inv (hβ b) (N := Lr) (Lr := Lr) (by omega) (by omega) (by omega)
        (hR.big b)
      have hC : 0 ≤ Ccmp * rho L Lr := mul_nonneg (by unfold Ccmp; positivity) hρ0
      have := mul_le_mul_of_nonneg_left hfree hC
      calc |T' b - T b| ≤ Ccmp * rho L Lr * TF β Lr + 1 / Lr + 1 / Lr := by
            simp only [hTdef, hT'def]; linarith
        _ ≤ (Ccmp * TF β Lr + 2) * rho L Lr := by nlinarith
    have hmain := CornerLocalize.abs_prod_fin_sub_le n hT hT' hδ
    refine hmain.trans ?_
    have hδ0 : 0 ≤ (Ccmp * TF β Lr + 2) * rho L Lr := by
      have : 0 ≤ Ccmp := by unfold Ccmp; positivity
      positivity
    have hTFP : TF β Lr ≤ PP β Lr := by
      unfold PP; have := Real.one_le_exp (show (0 : ℝ) ≤ 384 by norm_num); nlinarith
    -- `n Tb^{n-1} (C TF + 2) ≤ n (C + 2) P^n`
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp; nlinarith [hC1, hρ0]
    · have h1 : Tb ^ (n - 1) ≤ PP β Lr ^ (n - 1) := pow_le_pow_left₀ hTb hTbP _
      have h2 : Ccmp * TF β Lr + 2 ≤ (Ccmp + 2) * PP β Lr := by
        have : 0 ≤ Ccmp := by unfold Ccmp; positivity
        nlinarith
      have h3 : PP β Lr ^ (n - 1) * PP β Lr = PP β Lr ^ n := by
        rw [← pow_succ]; congr 1; omega
      have h4 : (n : ℝ) * Tb ^ (n - 1) * ((Ccmp * TF β Lr + 2) * rho L Lr) ≤
          (n : ℝ) * (Ccmp + 2) * PP β Lr ^ n * rho L Lr := by
        calc (n : ℝ) * Tb ^ (n - 1) * ((Ccmp * TF β Lr + 2) * rho L Lr)
            ≤ (n : ℝ) * PP β Lr ^ (n - 1) * (((Ccmp + 2) * PP β Lr) * rho L Lr) := by
              gcongr
          _ = (n : ℝ) * (Ccmp + 2) * (PP β Lr ^ (n - 1) * PP β Lr) * rho L Lr := by ring
          _ = _ := by rw [h3]
      have hP0 : 0 ≤ PP β Lr ^ n * rho L Lr := by positivity
      unfold C1
      nlinarith
  · -- `ρ > 1/64`: both products are at most `Tb^n`
    push Not at hρ
    have h1 := hprod_le T hT
    have h2 := hprod_le T' hT'
    have hP : Tb ^ n ≤ PP β Lr ^ n := pow_le_pow_left₀ hTb hTbP _
    have hPn : 0 ≤ PP β Lr ^ n := by positivity
    have h2C : 2 ≤ C1 n * rho L Lr := by nlinarith
    calc |∏ b, T b - ∏ b, T' b| ≤ |∏ b, T b| + |∏ b, T' b| := abs_sub _ _
      _ ≤ 2 * PP β Lr ^ n := by linarith
      _ ≤ C1 n * PP β Lr ^ n * rho L Lr := by
          nlinarith [mul_le_mul_of_nonneg_left h2C hPn]

/-! ### Taylor coefficients -/

lemma taylorCoeff_sub' {f h : ℂ → ℂ} (hf : Differentiable ℂ f) (hh : Differentiable ℂ h) (k : ℕ) :
    PrimeNoise.taylorCoeff (fun z => f z - h z) k =
      PrimeNoise.taylorCoeff f k - PrimeNoise.taylorCoeff h k := by
  refine taylorCoeff_eq_of_hasSum (hf.sub hh)
    (fun k => PrimeNoise.taylorCoeff f k - PrimeNoise.taylorCoeff h k) (fun z => ?_) k
  have h1 := PrimeNoise.taylor_hasSum (R := ‖z‖ + 1) hf.differentiableOn (v := z) (by linarith)
  have h2 := PrimeNoise.taylor_hasSum (R := ‖z‖ + 1) hh.differentiableOn (v := z) (by linarith)
  simpa [sub_mul] using h1.sub h2

lemma sumAbsBeta_nonneg (β : Fin n → ℝ) : 0 ≤ ∑ b, |β b| := sum_nonneg fun b _ => abs_nonneg _

/-- **One Taylor coefficient** of the difference of the two ranks. -/
theorem coeff_diff_le {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) {L Lr D : ℕ} (hR : LargeR β Lr)
    (hw : 2 * |(L : ℝ) - Lr| ≤ Lr) (h8 : 8 * D ≤ Lr) (hne : L ≠ Lr) {a : Fin (D + D) → ℝ}
    {M : ℝ} (hM : 0 < M) (ha : ∀ i, |a i| ≤ M) (j : ℕ) :
    ‖PrimeNoise.taylorCoeff (nearZDE β L D a) j - PrimeNoise.taylorCoeff (nearZDE β Lr D a) j‖ ≤
      (3 + 30 * (2 * PP β Lr ^ n)) * √(C1 n * PP β Lr ^ n * rho L Lr) *
        ((1 + ∑ b, |β b|) * M) ^ j := by
  obtain ⟨hw1, hw2⟩ := window_nat hw
  have hLr64 := hR.ge
  have hLN : LargeN β L := hR.ranks L hw1
  have hLrN : LargeN β Lr := hR.ranks Lr (by omega)
  have hS := sumAbsBeta_nonneg β
  set X := (1 + ∑ b, |β b|) * M with hXdef
  have hX : 0 < X := by positivity
  set r := 1 / X with hrdef
  have hr : 0 < r := by positivity
  have hrM : r * M ≤ 1 := by
    have e : r * M = 1 / (1 + ∑ b, |β b|) := by rw [hrdef, hXdef]; field_simp
    rw [e, div_le_one (by positivity)]; linarith
  have hrM' : 128 * r * M ≤ 128 := by nlinarith
  have hM0 := hM.le
  have hg : Differentiable ℂ (fun z => nearZDE β L D a z - nearZDE β Lr D a z) :=
    (differentiable_nearZDE β L D a).sub (differentiable_nearZDE β Lr D a)
  have hP1 := one_le_PP hβ Lr
  -- the bound on the disc
  have hZ : ∀ {N : ℕ}, LargeN β N → N ≤ 2 * Lr → ∀ z : ℂ, ‖z‖ ≤ 128 * r →
      ‖nearZDE β N D a z‖ ≤ PP β Lr ^ n := by
    intro N hN hNL z hz
    refine (norm_nearZDE_le hβ (by have := hN.ge; omega) hM0 ha z).trans ?_
    rw [show PP β Lr ^ n = ∏ _b : Fin n, PP β Lr by rw [prod_const, card_univ, Fintype.card_fin]]
    refine Finset.prod_le_prod₀ (fun b _ => mul_nonneg (Real.exp_pos _).le
      (trace_exp_nonneg ((paperEdgeOp_isHermitian N).smul
        (IsSelfAdjoint.all (-EdgeBounds.paperTau (β b) N))))) fun b _ => ?_
    have hτ0 := (paperTau_pos (hβ b) (by have := hN.ge; omega : 2 ≤ N)).le
    have hτ1 := hN.tau b
    have hzM : ‖z‖ * M ≤ 128 := by
      have := mul_le_mul_of_nonneg_right hz hM0
      linarith
    have hzM0 : 0 ≤ ‖z‖ * M := mul_nonneg (norm_nonneg z) hM0
    have h1 : Real.exp (3 * (EdgeBounds.paperTau (β b) N * (‖z‖ * M))) ≤ Real.exp 384 :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul hτ1 hzM hzM0 (by norm_num : (0:ℝ) ≤ 1)])
    have h2 := (trace_free_le_quarter N hτ0).trans (free_trace_le_TF hβ hN hNL b)
    unfold PP
    exact mul_le_mul h1 h2 (trace_exp_nonneg ((paperEdgeOp_isHermitian N).smul
      (IsSelfAdjoint.all _))) (Real.exp_pos _).le
  have hbig : ∀ z : ℂ, ‖z‖ ≤ 128 * r →
      ‖nearZDE β L D a z - nearZDE β Lr D a z‖ ≤ 2 * PP β Lr ^ n := by
    intro z hz
    refine (norm_sub_le _ _).trans ?_
    have := hZ hLN hw2 z hz
    have := hZ hLrN (by omega) z hz
    linarith
  have hsmall : ∀ x : ℝ, 0 ≤ x → x ≤ r →
      ‖nearZDE β L D a x - nearZDE β Lr D a x‖ ≤ C1 n * PP β Lr ^ n * rho L Lr := by
    intro x hx hxr
    exact real_diff_le hβ hR hw h8 hne hM0 ha hx (by nlinarith)
  have hρpos : 0 < rho L Lr := by
    unfold rho
    have : (L : ℝ) ≠ Lr := by exact_mod_cast hne
    have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast (show 0 < Lr by omega)
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr this)) hLr0
  have hC1 : 0 < C1 n := by unfold C1 Ccmp; positivity
  have hε : 0 < C1 n * PP β Lr ^ n * rho L Lr := by positivity
  have hcoef := coeff_le_of_real_small hg hr (by positivity) hε hbig hsmall j
  rw [taylorCoeff_sub' (differentiable_nearZDE β L D a) (differentiable_nearZDE β Lr D a)] at hcoef
  refine hcoef.trans (le_of_eq ?_)
  rw [hrdef, one_div, inv_pow, div_inv_eq_mul]

/-- The final constant `K = 63 √C₁ (6 e^{384} Θ_β)^{2n}`. -/
def KK (n : ℕ) (β : Fin n → ℝ) : ℝ := 63 * √(C1 n) * (6 * Real.exp 384 * thetaB β) ^ (2 * n)

lemma KK_nonneg {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) : 0 ≤ KK n β := by
  unfold KK
  have := one_le_thetaB hβ
  positivity

/-- `(3 + 60 P^n) √(C₁ P^n ρ) ≤ K (1 + log₂ L_r)^{5n} ρ^{1/4}`. -/
lemma const_le {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) (Lr : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    (3 + 30 * (2 * PP β Lr ^ n)) * √(C1 n * PP β Lr ^ n * ρ) ≤
      KK n β * (1 + Real.logb 2 Lr) ^ ((5 * n : ℕ) : ℝ) * ρ ^ ((1 : ℝ) / 4) := by
  have hP1 := one_le_PP hβ Lr
  have hPn : 1 ≤ PP β Lr ^ n := one_le_pow₀ hP1
  have hC1 : 0 ≤ C1 n := by unfold C1 Ccmp; positivity
  have hu0 : 0 ≤ 1 + Real.logb 2 Lr := by linarith [EdgeBounds.logb_two_nonneg Lr]
  have h1 : 3 + 30 * (2 * PP β Lr ^ n) ≤ 63 * PP β Lr ^ n := by linarith
  have h2 : √(C1 n * PP β Lr ^ n * ρ) ≤ √(C1 n) * PP β Lr ^ n * √ρ := by
    rw [Real.sqrt_mul (mul_nonneg hC1 (by positivity)), Real.sqrt_mul hC1]
    have : √(PP β Lr ^ n) ≤ PP β Lr ^ n :=
      (Real.sqrt_le_sqrt (by nlinarith : PP β Lr ^ n ≤ (PP β Lr ^ n) ^ 2)).trans
        (le_of_eq (Real.sqrt_sq (by positivity)))
    gcongr
  have h3 : √ρ ≤ ρ ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    rcases hρ0.eq_or_lt with h0 | hpos
    · subst h0; simp
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hρ1 (by norm_num)
  have h4 : PP β Lr ^ n * PP β Lr ^ n =
      (6 * Real.exp 384 * thetaB β) ^ (2 * n) * (1 + Real.logb 2 Lr) ^ ((5 * n : ℕ) : ℝ) := by
    unfold PP TF
    rw [← pow_add, show n + n = 2 * n by ring]
    have e1 : Real.exp 384 * (6 * thetaB β * (1 + Real.logb 2 Lr) ^ ((5 : ℝ) / 2)) =
        (6 * Real.exp 384 * thetaB β) * (1 + Real.logb 2 Lr) ^ ((5 : ℝ) / 2) := by ring
    rw [e1, mul_pow, ← Real.rpow_natCast ((1 + Real.logb 2 Lr) ^ ((5 : ℝ) / 2)),
      ← Real.rpow_mul hu0]
    congr 2
    push_cast
    ring
  calc (3 + 30 * (2 * PP β Lr ^ n)) * √(C1 n * PP β Lr ^ n * ρ)
      ≤ (63 * PP β Lr ^ n) * (√(C1 n) * PP β Lr ^ n * √ρ) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = 63 * √(C1 n) * (PP β Lr ^ n * PP β Lr ^ n) * √ρ := by ring
    _ ≤ 63 * √(C1 n) * (PP β Lr ^ n * PP β Lr ^ n) * ρ ^ ((1 : ℝ) / 4) := by gcongr
    _ = KK n β * (1 + Real.logb 2 Lr) ^ ((5 * n : ℕ) : ℝ) * ρ ^ ((1 : ℝ) / 4) := by
        rw [h4]; unfold KK; ring

lemma rho_le_half {L Lr : ℕ} (hLr : 1 ≤ Lr) (hw : 2 * |(L : ℝ) - Lr| ≤ Lr) : rho L Lr ≤ 1 / 2 := by
  have hLr0 : (0 : ℝ) < Lr := by exact_mod_cast hLr
  unfold rho
  rw [div_le_iff₀ hLr0]
  linarith

/-- **Cross-rank stability of the Taylor polynomials** (positive `M`). -/
theorem taylorPolyDE_diff_le_pos {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) {L Lr D : ℕ}
    (hR : LargeR β Lr) (hw : 2 * |(L : ℝ) - Lr| ≤ Lr) (h8 : 8 * D ≤ Lr) (d : ℕ)
    {a : Fin (D + D) → ℝ} {M : ℝ} (hM : 0 < M) (ha : ∀ i, |a i| ≤ M) :
    |taylorPolyDE β L D d a - taylorPolyDE β Lr D d a| ≤
      KK n β * (1 + Real.logb 2 Lr) ^ ((5 * n : ℕ) : ℝ) * rho L Lr ^ ((1 : ℝ) / 4) *
        ∑ j ∈ range (d + 1), ((1 + ∑ b, |β b|) * M) ^ j := by
  have hS := sumAbsBeta_nonneg β
  have hK : 0 ≤ KK n β * (1 + Real.logb 2 Lr) ^ ((5 * n : ℕ) : ℝ) * rho L Lr ^ ((1 : ℝ) / 4) := by
    have := KK_nonneg hβ (n := n)
    have := EdgeBounds.logb_two_nonneg Lr
    have := rho_nonneg L Lr
    positivity
  by_cases hne : L = Lr
  · subst hne
    simp only [sub_self, abs_zero]
    exact mul_nonneg hK (sum_nonneg fun j _ => by positivity)
  have hρ1 : rho L Lr ≤ 1 := (rho_le_half (by have := hR.ge; omega) hw).trans (by norm_num)
  unfold taylorPolyDE
  rw [← Complex.sub_re, ← sum_sub_distrib, mul_sum]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  refine (coeff_diff_le hβ hR hw h8 hne hM ha j).trans ?_
  exact mul_le_mul_of_nonneg_right (const_le hβ Lr (rho_nonneg L Lr) hρ1) (by positivity)

/-- **Cross-rank stability of the Taylor polynomials** (all `M ≥ 0`). -/
theorem taylorPolyDE_diff_le {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) {L Lr D : ℕ}
    (hR : LargeR β Lr) (hw : 2 * |(L : ℝ) - Lr| ≤ Lr) (h8 : 8 * D ≤ Lr) (d : ℕ)
    {a : Fin (D + D) → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) :
    |taylorPolyDE β L D d a - taylorPolyDE β Lr D d a| ≤
      KK n β * (1 + Real.logb 2 Lr) ^ ((5 * n : ℕ) : ℝ) * rho L Lr ^ ((1 : ℝ) / 4) *
        ∑ j ∈ range (d + 1), ((1 + ∑ b, |β b|) * M) ^ j := by
  rcases hM0.eq_or_lt with h0 | hpos
  · -- `M = 0`: the bound for every `M' > 0` and continuity in `M'`
    subst h0
    set f : ℝ → ℝ := fun M' => KK n β * (1 + Real.logb 2 Lr) ^ ((5 * n : ℕ) : ℝ) *
      rho L Lr ^ ((1 : ℝ) / 4) * ∑ j ∈ range (d + 1), ((1 + ∑ b, |β b|) * M') ^ j with hf
    have hcont : Continuous f := by
      simp only [hf]
      fun_prop
    have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hcont.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun M' (hM' : 0 < M') =>
      taylorPolyDE_diff_le_pos hβ hR hw h8 d hM' fun i => (ha i).trans hM'.le)
  · exact taylorPolyDE_diff_le_pos hβ hR hw h8 d hpos ha

/-! ### The two named inputs -/

/-- **`DECrossRank`** for the site + bond noise model (eq:cl-abprime), `β > 0`. -/
theorem deCrossRank {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) : DECrossRank β := by
  obtain ⟨L₀, hL₀⟩ := exists_largeR hβ
  refine ⟨⟨KK n β, ((5 * n : ℕ) : ℝ), L₀, fun L Lr D d hLr h8 hw a M hM0 ha => ?_⟩⟩
  exact taylorPolyDE_diff_le hβ (hL₀ Lr hLr) hw h8 d hM0 ha

/-! ### The √2·V model -/

lemma nearNoiseDE_append_zero (N D : ℕ) (a : Fin D → ℝ) :
    nearNoiseDE N D (Fin.append a (0 : Fin D → ℝ)) = diagonal (depthEmbed N D a) := by
  ext i j
  unfold nearNoiseDE tridiag
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, diagonal_apply_eq]
    show depthSiteN N D (Fin.append a (0 : Fin D → ℝ)) i = depthEmbed N D a i
    unfold depthSiteN depthEmbed
    by_cases h : N - 1 - (i : ℕ) < D
    · rw [dif_pos (And.intro h i.isLt), dif_pos h, Fin.append_left]
    · rw [dif_neg (fun hh => h hh.1), dif_neg h]
  · rw [if_neg hij, diagonal_apply_ne _ hij]
    have hb : depthBondN N D (Fin.append a (0 : Fin D → ℝ)) = fun _ => 0 := by
      funext k
      unfold depthBondN
      split_ifs
      · rw [Fin.append_right]; rfl
      · rfl
    rw [hb]
    unfold hopStep
    split_ifs <;> rfl

lemma nearZDE_append_zero {β : Fin n → ℝ} (N D : ℕ) (a : Fin D → ℝ) :
    nearZDE β N D (Fin.append a (0 : Fin D → ℝ)) =
      thermalZ (paperEdgeOp N) (depthEmbed N D a) (fun b => EdgeBounds.paperTau (β b) N) := by
  funext z
  unfold nearZDE thermalZM thermalZ
  rw [nearNoiseDE_append_zero, Matrix.diagonal_map (by simp)]

/-- The reference site polynomial of the √2·V model is the bond-free Taylor polynomial. -/
lemma sitePoly_refWeights_eq {β : Fin n → ℝ} (hβ : ∀ b, 0 ≤ β b) {N D : ℕ} (hN : 0 < N)
    (hD : D ≤ N) (d : ℕ) (a : Fin D → ℝ) :
    sitePoly (refWeights β N D) d a = taylorPolyDE β N D d (Fin.append a (0 : Fin D → ℝ)) := by
  unfold taylorPolyDE
  rw [nearZDE_append_zero, (cornerWeights_spec β hβ hN).2, Complex.ofReal_re,
    sitePoly_depthEmbed hD]
  rfl

/-- **`CrossRankStability`** for the √2·V model, `β > 0` (site-polynomial form). -/
theorem crossRankStability {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) : CrossRankStability β := by
  obtain ⟨L₀, hL₀⟩ := exists_largeR hβ
  refine ⟨⟨KK n β, ((5 * n : ℕ) : ℝ), L₀, fun L Lr D d hLr h8 hw a M hM0 ha => ?_⟩⟩
  have hR := hL₀ Lr hLr
  obtain ⟨hw1, hw2⟩ := window_nat hw
  have hLr64 := hR.ge
  have hβ0 : ∀ b, 0 ≤ β b := fun b => (hβ b).le
  rw [sitePoly_refWeights_eq hβ0 (by omega) (by omega), sitePoly_refWeights_eq hβ0 (by omega)
    (by omega)]
  have ha' : ∀ i, |Fin.append a (0 : Fin D → ℝ) i| ≤ M := by
    intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact ha k
    · rw [Fin.append_right]; simpa using hM0
  refine (taylorPolyDE_diff_le hβ hR hw h8 d hM0 ha').trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold rho
  rw [mul_pow]
  ring

end MellinAveraging.CrossRank

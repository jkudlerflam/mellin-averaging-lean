import Mathlib
import MellinAveraging.BondNoise.Weights
import MellinAveraging.BondNoise.ShiftDecoupling

/-!
# I3′: edge localization with site and bond noise

All noise of the rank-`L` corner is written in the depth letters of full depth `L`
(`noiseMatDE_eq_near`): sites `L-1-dd` and bonds `(L-2-dd, L-1-dd)`, `dd < L`. Keeping only the
depths `< D` (`maskD`) gives the near noise of `nearZDE` (`nearNoiseDE_maskD`).

* `taylor_sub_mask_le`: by the letter series with nonnegative weights, the truncated Taylor
  polynomials of the full and the masked thermal product differ by at most
  `(1 + M)^d (Z(1) - Z_near(1))`, where `Z(1) = Π_a Tr e^{-τ_a(H₀ - S)}` with all letters switched
  on (`S = Σ_l P_l`) and `Z_near(1)` with the near letters only; `M` bounds the noise.
* `prod_sub_prod_le`, `trace_exp_sub_one`, `dirichletTrace_sub_one`: with all letters on,
  `H₀ - S = shiftEdgeOp L 1 - 1`; the near part dominates the Dirichlet trace of the cut at depth
  `D`, so `Z(1) - Z_near(1) ≤ (Σ_a e^{τ_a} Dec_a) (e³L)^n`, `Dec_a` the Dirichlet decoupling of
  `shiftEdgeOp L 1` (`far_trace_le`).
-/

open Matrix NormedSpace Finset Filter

noncomputable section

namespace MellinAveraging.BondNoise

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerInputs
  MellinAveraging.WhiteNoiseLimit.CornerModel MellinAveraging.SAO MellinAveraging.TridiagDE

/-! ### Depth letters of full depth -/

lemma depthSiteN_full {L : ℕ} (a : Fin (L + L) → ℝ) {j : ℕ} (hj : j < L) :
    depthSiteN L L a j = a (Fin.castAdd L ⟨L - 1 - j, by omega⟩) := by
  unfold depthSiteN
  rw [dif_pos ⟨by omega, hj⟩]

lemma depthBondN_full {L : ℕ} (a : Fin (L + L) → ℝ) {j : ℕ} (hj : j + 2 ≤ L) :
    depthBondN L L a j = a (Fin.natAdd L ⟨L - 2 - j, by omega⟩) := by
  unfold depthBondN
  rw [dif_pos ⟨by omega, hj⟩]

/-- The corner's noise matrix in the depth letters of full depth. -/
theorem noiseMatDE_eq_near (C : ℝ) (L : ℕ) :
    noiseMatDE C L = nearNoiseDE L L (nearValsDE C L L) := by
  ext r c
  simp only [noiseMatDE, nearNoiseDE, tridiag, hopStep]
  split_ifs with h1 h2 h3
  · rw [depthSiteN_full _ r.isLt, nearValsDE, Fin.append_left]
    congr 1
    simp only
    omega
  · have hr : (r : ℕ) + 2 ≤ L := by have := c.isLt; omega
    rw [depthBondN_full _ hr, nearValsDE, Fin.append_right]
    simp only
    rw [if_pos (by omega)]
    congr 1
    omega
  · have hc : (c : ℕ) + 2 ≤ L := by have := r.isLt; omega
    rw [depthBondN_full _ hc, nearValsDE, Fin.append_right]
    simp only
    rw [if_pos (by omega)]
    congr 1
    omega
  · rfl

/-- Keep the depth slots `< D` of a full-depth vector. -/
def maskD (L D : ℕ) (a : Fin (L + L) → ℝ) : Fin (L + L) → ℝ :=
  Fin.append (fun dd : Fin L => if (dd : ℕ) < D then a (Fin.castAdd L dd) else 0)
    (fun dd : Fin L => if (dd : ℕ) < D then a (Fin.natAdd L dd) else 0)

lemma maskD_eq_mul (L D : ℕ) (a : Fin (L + L) → ℝ) (i : Fin (L + L)) :
    maskD L D a i = a i * maskD L D (fun _ => 1) i := by
  induction i using Fin.addCases with
  | left dd => simp only [maskD, Fin.append_left]; split_ifs <;> simp
  | right dd => simp only [maskD, Fin.append_right]; split_ifs <;> simp

lemma maskD_one_cases (L D : ℕ) (i : Fin (L + L)) :
    maskD L D (fun _ => 1) i = 0 ∨ maskD L D (fun _ => 1) i = 1 := by
  induction i using Fin.addCases with
  | left dd => simp only [maskD, Fin.append_left]; split_ifs <;> simp
  | right dd => simp only [maskD, Fin.append_right]; split_ifs <;> simp

/-- The near noise of `nearZDE` is the masked full-depth noise. -/
theorem nearNoiseDE_maskD (C : ℝ) {L D : ℕ} (hD : D ≤ L) :
    nearNoiseDE L D (nearValsDE C L D) = nearNoiseDE L L (maskD L D (nearValsDE C L L)) := by
  ext r c
  simp only [nearNoiseDE, tridiag, hopStep]
  split_ifs with h1 h2 h3
  · rw [depthSiteN_full _ r.isLt, maskD, Fin.append_left]
    unfold depthSiteN
    simp only
    by_cases h : L - 1 - (r : ℕ) < D
    · rw [dif_pos ⟨h, r.isLt⟩, if_pos h, nearValsDE, nearValsDE, Fin.append_left, Fin.append_left]
    · rw [dif_neg (fun h' => h h'.1), if_neg h]
  · have hr : (r : ℕ) + 2 ≤ L := by have := c.isLt; omega
    rw [depthBondN_full _ hr, maskD, Fin.append_right]
    unfold depthBondN
    simp only
    by_cases h : L - 2 - (r : ℕ) < D
    · rw [dif_pos ⟨h, hr⟩, if_pos h, nearValsDE, nearValsDE, Fin.append_right, Fin.append_right]
    · rw [dif_neg (fun h' => h h'.1), if_neg h]
  · have hc : (c : ℕ) + 2 ≤ L := by have := r.isLt; omega
    rw [depthBondN_full _ hc, maskD, Fin.append_right]
    unfold depthBondN
    simp only
    by_cases h : L - 2 - (c : ℕ) < D
    · rw [dif_pos ⟨h, hc⟩, if_pos h, nearValsDE, nearValsDE, Fin.append_right, Fin.append_right]
    · rw [dif_neg (fun h' => h h'.1), if_neg h]
  · rfl

/-- With every letter switched on, `H₀ - S = shiftEdgeOp L 1 - 1`. -/
theorem paperEdgeOp_sub_one_letters (L : ℕ) :
    paperEdgeOp L - nearNoiseDE L L (fun _ => 1) = shiftEdgeOp L 1 - 1 := by
  ext r c
  simp only [paperEdgeOp, shiftEdgeOp, nearNoiseDE, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, tridiag, hopStep, Pi.zero_apply]
  split_ifs with h1 h2 h3
  · rw [depthSiteN_full _ r.isLt]
  · have hr : (r : ℕ) + 2 ≤ L := by have := c.isLt; omega
    rw [depthBondN_full _ hr]; ring
  · have hc : (c : ℕ) + 2 ≤ L := by have := r.isLt; omega
    rw [depthBondN_full _ hc]; ring
  · ring

/-- On the near block (depth `< D`) the masked letters are all the letters. -/
theorem near_compress_maskD {L D : ℕ} :
    nearProj (cutSet L (L - D)) * (paperEdgeOp L - nearNoiseDE L L (maskD L D (fun _ => 1))) *
        nearProj (cutSet L (L - D)) =
      nearProj (cutSet L (L - D)) * (paperEdgeOp L - nearNoiseDE L L (fun _ => 1)) *
        nearProj (cutSet L (L - D)) := by
  ext r c
  rw [near_compress_apply, near_compress_apply]
  unfold nearInd
  by_cases hr : r ∈ cutSet L (L - D)
  · simp [hr]
  by_cases hc : c ∈ cutSet L (L - D)
  · simp [hc]
  simp only [hr, hc, ↓reduceIte, one_mul, mul_one]
  have hr' : L - D ≤ (r : ℕ) := by simpa [cutSet] using hr
  have hc' : L - D ≤ (c : ℕ) := by simpa [cutSet] using hc
  simp only [Matrix.sub_apply, nearNoiseDE, tridiag, hopStep]
  split_ifs with h1 h2 h3
  · rw [depthSiteN_full _ r.isLt, depthSiteN_full _ r.isLt, maskD, Fin.append_left]
    simp only
    rw [if_pos (by have := r.isLt; omega)]
  · have hr2 : (r : ℕ) + 2 ≤ L := by have := c.isLt; omega
    rw [depthBondN_full _ hr2, depthBondN_full _ hr2, maskD, Fin.append_right]
    simp only
    rw [if_pos (by have := c.isLt; omega)]
  · have hc2 : (c : ℕ) + 2 ≤ L := by have := r.isLt; omega
    rw [depthBondN_full _ hc2, depthBondN_full _ hc2, maskD, Fin.append_right]
    simp only
    rw [if_pos (by have := r.isLt; omega)]
  · rfl

/-! ### The far words: truncated Taylor polynomials -/

variable {N n : ℕ} {Λ : Type*} [Fintype Λ]

/-- **Masking the noise changes the truncated Taylor polynomial by at most
`(1+M)^d (Z(1) - Z_near(1))`.** -/
theorem taylor_sub_mask_le (H₀ : Matrix (Fin N) (Fin N) ℝ) (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    (P : Λ → Matrix (Fin N) (Fin N) ℝ) (hP : ∀ l i j, 0 ≤ P l i j) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) (ξ m : Λ → ℝ) (hm : ∀ l, m l = 0 ∨ m l = 1) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, |ξ l| ≤ M) (d : ℕ) :
    ‖∑ k ∈ range (d + 1), PrimeNoise.taylorCoeff (TridiagDE.thermalZM H₀ (∑ l, ξ l • P l) t) k -
        ∑ k ∈ range (d + 1),
          PrimeNoise.taylorCoeff (TridiagDE.thermalZM H₀ (∑ l, (ξ l * m l) • P l) t) k‖ ≤
      (1 + M) ^ d * ((∏ a, trace (exp ((-(t a)) • (H₀ - (1 : ℝ) • ∑ l, (fun _ => (1 : ℝ)) l • P l)))) -
        ∏ a, trace (exp ((-(t a)) • (H₀ - (1 : ℝ) • ∑ l, m l • P l)))) := by
  obtain ⟨w, hw0, hcoef, hser⟩ := letter_series H₀ hH P hP t ht
  have hm01 : ∀ l, 0 ≤ m l ∧ m l ≤ 1 := fun l => by
    rcases hm l with h | h <;> rw [h] <;> norm_num
  set f : ℕ → ℝ := fun k => ∑ x : Fin k → Λ, w k x * (1 - ∏ r, m (x r)) with hfdef
  have hf0 : ∀ k, 0 ≤ f k := fun k => Finset.sum_nonneg fun x _ => mul_nonneg (hw0 k x)
    (sub_nonneg.mpr (Finset.prod_le_one₀ (fun r _ => (hm01 _).1) fun r _ => (hm01 _).2))
  -- the series of `f`
  have hfser : HasSum f ((∏ a, trace (exp ((-(t a)) •
      (H₀ - (1 : ℝ) • ∑ l, (fun _ => (1 : ℝ)) l • P l)))) -
        ∏ a, trace (exp ((-(t a)) • (H₀ - (1 : ℝ) • ∑ l, m l • P l)))) := by
    have h := (hser (fun _ => 1) 1).sub (hser m 1)
    convert h using 1
    funext k
    simp only [hfdef, one_pow, mul_one, Finset.prod_const_one, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  -- one degree
  have hdeg : ∀ k, ‖PrimeNoise.taylorCoeff (TridiagDE.thermalZM H₀ (∑ l, ξ l • P l) t) k -
      PrimeNoise.taylorCoeff (TridiagDE.thermalZM H₀ (∑ l, (ξ l * m l) • P l) t) k‖ ≤
        M ^ k * f k := by
    intro k
    rw [hcoef ξ k, hcoef (fun l => ξ l * m l) k, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      ← Finset.sum_sub_distrib, hfdef, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [← mul_sub, Finset.prod_mul_distrib, abs_mul, abs_of_nonneg (hw0 k x)]
    have hpm0 : 0 ≤ ∏ r, m (x r) := Finset.prod_nonneg fun r _ => (hm01 _).1
    have hpm1 : ∏ r, m (x r) ≤ 1 := Finset.prod_le_one₀ (fun r _ => (hm01 _).1) fun r _ => (hm01 _).2
    have hpξ : |∏ r, ξ (x r)| ≤ M ^ k := by
      rw [Finset.abs_prod]
      calc ∏ r, |ξ (x r)| ≤ ∏ _r : Fin k, M :=
            Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) fun r _ => hM _
        _ = M ^ k := by simp
    have : |∏ r, ξ (x r) - (∏ r, ξ (x r)) * ∏ r, m (x r)| ≤ M ^ k * (1 - ∏ r, m (x r)) := by
      rw [show ∏ r, ξ (x r) - (∏ r, ξ (x r)) * ∏ r, m (x r) =
        (∏ r, ξ (x r)) * (1 - ∏ r, m (x r)) by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hpm1)]
      exact mul_le_mul_of_nonneg_right hpξ (sub_nonneg.mpr hpm1)
    calc w k x * |∏ r, ξ (x r) - (∏ r, ξ (x r)) * ∏ r, m (x r)|
        ≤ w k x * (M ^ k * (1 - ∏ r, m (x r))) := mul_le_mul_of_nonneg_left this (hw0 k x)
      _ = M ^ k * (w k x * (1 - ∏ r, m (x r))) := by ring
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hdeg k).trans ?_)
  calc ∑ k ∈ range (d + 1), M ^ k * f k ≤ ∑ k ∈ range (d + 1), (1 + M) ^ d * f k :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ hM0 (by linarith) k).trans (pow_le_pow_right₀ (by linarith)
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))) (hf0 k)
    _ = (1 + M) ^ d * ∑ k ∈ range (d + 1), f k := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun k _ => hf0 k) hfser)
        (by positivity)

/-! ### The far trace -/

/-- `Π A - Π B ≤ (Σ (A - B)) K^n` for `0 ≤ B ≤ A ≤ K`, `K ≥ 1`. -/
lemma prod_sub_prod_le {ι : Type*} (s : Finset ι) {A B : ι → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hB0 : ∀ a ∈ s, 0 ≤ B a) (hBA : ∀ a ∈ s, B a ≤ A a) (hAK : ∀ a ∈ s, A a ≤ K) :
    ∏ a ∈ s, A a - ∏ a ∈ s, B a ≤ (∑ a ∈ s, (A a - B a)) * K ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun b hb => hB0 b (Finset.mem_insert_of_mem hb))
      (fun b hb => hBA b (Finset.mem_insert_of_mem hb)) (fun b hb => hAK b (Finset.mem_insert_of_mem hb))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha]
    have hBa := hB0 a (Finset.mem_insert_self a s)
    have hAa := hBA a (Finset.mem_insert_self a s)
    have hAK' := hAK a (Finset.mem_insert_self a s)
    have hPB : 0 ≤ ∏ b ∈ s, B b := Finset.prod_nonneg fun b hb => hB0 b (Finset.mem_insert_of_mem hb)
    have hPA : ∏ b ∈ s, A b ≤ K ^ s.card := by
      calc ∏ b ∈ s, A b ≤ ∏ _b ∈ s, K := Finset.prod_le_prod₀
            (fun b hb => (hB0 b (Finset.mem_insert_of_mem hb)).trans
              (hBA b (Finset.mem_insert_of_mem hb)))
            fun b hb => hAK b (Finset.mem_insert_of_mem hb)
        _ = K ^ s.card := by simp
    have hPBA : ∏ b ∈ s, B b ≤ ∏ b ∈ s, A b :=
      Finset.prod_le_prod₀ (fun b hb => hB0 b (Finset.mem_insert_of_mem hb))
        fun b hb => hBA b (Finset.mem_insert_of_mem hb)
    have hS0 : 0 ≤ ∑ b ∈ s, (A b - B b) := Finset.sum_nonneg fun b hb =>
      sub_nonneg.mpr (hBA b (Finset.mem_insert_of_mem hb))
    have hKs : K ^ s.card ≤ K ^ (s.card + 1) := pow_le_pow_right₀ hK (by omega)
    have hK0 : 0 ≤ K ^ s.card := by positivity
    have e : A a * ∏ b ∈ s, A b - B a * ∏ b ∈ s, B b =
        (A a - B a) * ∏ b ∈ s, A b + B a * (∏ b ∈ s, A b - ∏ b ∈ s, B b) := by ring
    rw [e]
    have h1 : (A a - B a) * ∏ b ∈ s, A b ≤ (A a - B a) * K ^ (s.card + 1) :=
      mul_le_mul_of_nonneg_left (hPA.trans hKs) (sub_nonneg.mpr hAa)
    have h2 : B a * (∏ b ∈ s, A b - ∏ b ∈ s, B b) ≤
        K * ((∑ b ∈ s, (A b - B b)) * K ^ s.card) :=
      mul_le_mul (hAa.trans hAK') ih' (sub_nonneg.mpr hPBA) (by linarith)
    rw [pow_succ] at h1 ⊢
    nlinarith [h1, h2]

lemma trace_exp_sub_one {L : ℕ} (K : Matrix (Fin L) (Fin L) ℝ) (t : ℝ) :
    trace (exp ((-t) • (K - 1))) = Real.exp t * trace (exp ((-t) • K)) := by
  have : (-t) • (K - 1) = t • (1 : Matrix (Fin L) (Fin L) ℝ) + (-t) • K := by
    rw [smul_sub]; simp [sub_eq_add_neg, add_comm]
  rw [this, exp_smul_one_add_real, trace_smul, smul_eq_mul]

lemma dirichletTrace_sub_one {L : ℕ} (K : Matrix (Fin L) (Fin L) ℝ) (Y : Finset (Fin L)) (t : ℝ) :
    dirichletTrace (K - 1) Y t = Real.exp t * dirichletTrace K Y t := by
  unfold dirichletTrace
  set P := nearProj Y
  have hPP : P * P = P := nearProj_mul_self Y
  have hsplit : (-t) • (P * (K - 1) * P) = (-t) • (P * K * P) + t • P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP, smul_sub]
    simp [sub_eq_add_neg]
  have hcomm : Commute ((-t) • (P * K * P)) (t • P) :=
    ((commute_near_compress Y K).smul_left _).smul_right _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_assoc]
  have hP : exp (t • P) * P = Real.exp t • P := by
    have hd : t • P = diagonal (fun j => t * nearInd Y j) := by
      ext i j; simp [P, nearProj, diagonal_apply]
    rw [hd, Matrix.exp_diagonal, show P = nearProj Y from rfl, nearProj, diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul, Function.comp]
    split_ifs with h
    · subst h
      unfold nearInd
      split_ifs with hY <;> simp [hY, Real.exp_eq_exp_ℝ]
    · simp
  rw [hP, Matrix.mul_smul, trace_smul, smul_eq_mul]

/-- **The far trace bound**: with all letters on and the near letters only,
`Z(1) - Z_near(1) ≤ (Σ_a e^{τ_a} Dec_a) (e³ L)^n`, `Dec_a` the Dirichlet decoupling of
`shiftEdgeOp L 1` at the cut `L - D`, for `0 ≤ τ_a ≤ 1`. -/
theorem far_trace_le {L D : ℕ} (hL : 1 ≤ L) {n : ℕ} (τ : Fin n → ℝ) (hτ0 : ∀ a, 0 ≤ τ a)
    (hτ1 : ∀ a, τ a ≤ 1) :
    (∏ a, trace (exp ((-(τ a)) • (paperEdgeOp L - nearNoiseDE L L (fun _ => 1))))) -
        ∏ a, trace (exp ((-(τ a)) • (paperEdgeOp L - nearNoiseDE L L (maskD L D (fun _ => 1))))) ≤
      (∑ a, Real.exp (τ a) * (trace (exp ((-(τ a)) • shiftEdgeOp L 1)) -
        dirichletTrace (shiftEdgeOp L 1) (cutSet L (L - D)) (τ a))) *
          (Real.exp 3 * L) ^ n := by
  set Y := cutSet L (L - D)
  set S := nearNoiseDE L L (fun _ => 1)
  set Sm := nearNoiseDE L L (maskD L D (fun _ => 1))
  have hHSm : (paperEdgeOp L - Sm).IsHermitian :=
    (paperEdgeOp_isHermitian L).sub (isHermitian_nearNoiseDE L L _)
  have hA : ∀ a, trace (exp ((-(τ a)) • (paperEdgeOp L - S))) =
      Real.exp (τ a) * trace (exp ((-(τ a)) • shiftEdgeOp L 1)) := fun a => by
    rw [paperEdgeOp_sub_one_letters, trace_exp_sub_one]
  have hB : ∀ a, Real.exp (τ a) * dirichletTrace (shiftEdgeOp L 1) Y (τ a) ≤
      trace (exp ((-(τ a)) • (paperEdgeOp L - Sm))) := fun a => by
    rw [← dirichletTrace_sub_one, ← paperEdgeOp_sub_one_letters]
    have h := CrossRank.dirichletTrace_le_trace hHSm Y (τ a)
    unfold dirichletTrace at h ⊢
    rw [near_compress_maskD] at h
    exact h
  -- entrywise `Sm ≤ S`
  have hSmS : ∀ r c, Sm r c ≤ S r c := by
    intro r c
    simp only [Sm, S, nearNoiseDE, tridiag, hopStep]
    have hm : ∀ i, maskD L D (fun _ => 1) i ≤ 1 := fun i => by
      rcases maskD_one_cases L D i with h | h <;> rw [h] <;> norm_num
    split_ifs
    · unfold depthSiteN; split_ifs <;> simp [hm]
    · unfold depthBondN; split_ifs <;> simp [hm]
    · unfold depthBondN; split_ifs <;> simp [hm]
    · exact le_rfl
  have hBA : ∀ a, trace (exp ((-(τ a)) • (paperEdgeOp L - Sm))) ≤
      trace (exp ((-(τ a)) • (paperEdgeOp L - S))) := by
    intro a
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_le_sum fun i _ => CrossRank.exp_apply_le_of_le (fun r c hrc => ?_)
      (fun r c => ?_) i i
    · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      have h1 := paperEdgeOp_offdiag L (by omega) r c hrc
      have h2 : 0 ≤ Sm r c := by
        simp only [Sm, nearNoiseDE, tridiag, hopStep]
        have hm : ∀ i, 0 ≤ maskD L D (fun _ => 1) i := fun i => by
          rcases maskD_one_cases L D i with h | h <;> rw [h] <;> norm_num
        split_ifs
        · unfold depthSiteN; split_ifs <;> simp [hm]
        · unfold depthBondN; split_ifs <;> simp [hm]
        · unfold depthBondN; split_ifs <;> simp [hm]
        · exact le_rfl
      nlinarith [hτ0 a]
    · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      nlinarith [hSmS r c, hτ0 a]
  have hAK : ∀ a, trace (exp ((-(τ a)) • (paperEdgeOp L - S))) ≤ Real.exp 3 * L := by
    intro a
    have h := trace_exp_sub_le_of_quadForm (paperEdgeOp_isHermitian L)
      (isHermitian_nearNoiseDE L L (fun _ => 1)) (nearNoiseDE_one_quadForm L L) zero_le_one (hτ0 a)
    rw [one_smul] at h
    refine h.trans ?_
    have h2 := trace_exp_paper_le L (τ a) (hτ0 a)
    have h3 : Real.exp (3 * 1 * 1 * τ a) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by nlinarith [hτ1 a])
    exact mul_le_mul h3 h2 (trace_exp_nonneg ((paperEdgeOp_isHermitian L).smul
      (IsSelfAdjoint.all _))) (Real.exp_pos _).le
  have hK : 1 ≤ Real.exp 3 * L := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [Real.add_one_le_exp 3]
  have h := prod_sub_prod_le Finset.univ hK (fun a _ => trace_exp_nonneg (hHSm.smul
    (IsSelfAdjoint.all _))) (fun a _ => hBA a) (fun a _ => hAK a)
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (by positivity))
  rw [hA a, mul_sub]
  linarith [hB a]

end MellinAveraging.BondNoise

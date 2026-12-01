import MellinAveraging.I5Compare.CoupleIntegral

/-!
# Input I5′, composed (PROOF_I5prime.md §7)

At the paper's temperatures `τ_a = paperTau(β_a, L)·L^{1/6}` (`paperTauL`) and shift `2√L`, i.e.
`𝔷 = Π_a Tr e^{-t_a H}`, `H = L^{1/6}(2√L - G)`, `t_a = paperTau(β_a, L)`:

* **`latticeW_sub_DE`**: `|E_W 𝔷 - E_DE 𝔷| ≤ K (1 + log₂ L)^A L^{-1/3}` for `L ≥ L₀`, where `E_W` is
  the lattice-white model (`N(0,1)` diagonal, bonds `√(j+1) + r_j/2`) and `E_DE` the
  Dumitriu–Edelman model (bonds `χ_{2(j+1)}/√2`). Inputs: the quantile coupling
  (`ChiCoupling`, `GammaGauss`), localization (`Localize`), coupling moments (`CouplingMoments`),
  and the GUE second moment through `Literature.DumitriuEdelmanGUE` (`DEGUE`).
* **`latticeW_sub_airyMomentB`**: with EFBL (`DE_thermProd_sub_airyMomentB`, from
  `Literature.OlverUniformEdge`): `|E_W 𝔷 - m_B(log₂ L)| ≤ K (1 + log₂ L)^A L^{-1/3}`.
-/

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped Nat

noncomputable section

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

/-! ### Integrability of the lattice-white thermal product -/

lemma abs_thermProd_randTri_le_dom {L n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ)
    (x : Fin L ⊕ Fin L → ℝ) : |thermProd τ c (randTri x)| ≤ thermDom τ c x :=
  le_of_tendsto' (tendsto_thermK τ c (randTri x)).abs fun K => abs_thermK_randTri_le hτ c K x

lemma integrable_thermProd_W {L n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) :
    Integrable (fun y => thermProd τ c (randTri (L := L) y)) (jointLaw diagLaw bondLawW) :=
  (integrable_thermDom diagLaw bondLawW (fun _ => hasExpMoments_gaussianReal 0 1)
    (fun _ => hasExpMoments_gaussianReal _ _) hτ c).mono'
    (measurable_thermProd_randTri' τ c).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_thermProd_randTri_le_dom hτ c x)

/-! ### Elementary bounds in `L` -/

lemma logb_two_ge_two {L : ℕ} (hL : 4 ≤ L) : 2 ≤ Real.logb 2 L := by
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  norm_num
  linarith

lemma paperTau_ge {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 4 ≤ L) :
    2 * β / Real.logb 2 L ≤ EdgeBounds.paperTau β L := by
  have hu := logb_two_ge_two hL
  set u := Real.logb 2 L
  have h0 : 0 < 2 / u := by positivity
  have h1 : 2 / u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h := Real.rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
  rw [Real.rpow_one] at h
  unfold EdgeBounds.paperTau
  calc 2 * β / u = β * (2 / u) := by ring
    _ ≤ β * (2 / u) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left h hβ.le

lemma sqrt_inv_le_rpow {L : ℕ} (hL : 1 ≤ L) : √((L : ℝ)⁻¹) ≤ (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [Real.sqrt_eq_rpow, Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hL' (by norm_num)

lemma one_add_log_le_logb {L : ℕ} (hL : 1 ≤ L) : 1 + Real.log L ≤ 1 + Real.logb 2 L := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL'
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  rw [Real.logb, add_le_add_iff_left, le_div_iff₀ h2]
  nlinarith

lemma rpow_neg_three_halves_pow_le {σ s : ℝ} (hs : 0 < s) (hsσ : s ≤ σ) (hσ1 : σ ≤ 1) (k : ℕ) :
    (σ ^ (-(3 / 2 : ℝ))) ^ k ≤ ((1 / s) ^ 2) ^ k := by
  have hσ : 0 < σ := lt_of_lt_of_le hs hsσ
  have h1 : σ ^ (-(3 / 2 : ℝ)) ≤ σ ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hσ hσ1 (by norm_num)
  have h2 : σ ^ (-(2 : ℝ)) ≤ (1 / s) ^ 2 := by
    rw [Real.rpow_neg hσ.le, Real.rpow_two, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hs.le hsσ 2)
  exact pow_le_pow_left₀ (Real.rpow_nonneg hσ.le _) (h1.trans h2) k

/-! ### The comparison of the lattice-white and Dumitriu–Edelman models -/

set_option maxHeartbeats 1000000 in
/-- **I5′: lattice-white vs Dumitriu–Edelman.** For `β_a > 0` there are `K`, `A`, `L₀` with
`|E_W 𝔷 - E_DE 𝔷| ≤ K (1 + log₂ L)^A L^{-1/3}` for `L ≥ L₀` (`𝔷 = Π_a Tr e^{τ_a(G - 2√L)}`,
`τ_a = paperTau(β_a, L) L^{1/6}`). -/
theorem latticeW_sub_DE (hDE : Literature.DumitriuEdelmanGUE) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ a, 0 < β a) :
    ∃ K : ℝ, ∃ A : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      |(∫ y, thermProd (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) y)
            ∂(jointLaw diagLaw bondLawW)) -
          ∫ y, thermProd (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) y)
            ∂(jointLaw diagLaw bondLawDE)| ≤
        K * (1 + Real.logb 2 L) ^ A * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨0, 0, 0, fun L _ => ?_⟩
    simp [thermProd]
  obtain ⟨L₁, h₁⟩ := deepErr_sq_W β hβ
  obtain ⟨L₂, h₂⟩ := deepErr_sq_DE β hβ
  obtain ⟨K₃, hK₃, L₃, h₃⟩ := edgeDev_moments β hβ
  -- the temperatures are eventually `≤ 1`
  set B := 1 + ∑ a, β a with hB
  have hβle : ∀ a, β a ≤ B := fun a => by
    have := Finset.single_le_sum (f := β) (fun b _ => (hβ b).le) (Finset.mem_univ a)
    rw [hB]; linarith
  have hB1 : 1 ≤ B := by
    have := Finset.sum_nonneg fun b (_ : b ∈ (Finset.univ : Finset (Fin n))) => (hβ b).le
    rw [hB]; linarith
  set δ := 1 / B with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; exact hB1
  set L₄ := ⌈(2 : ℝ) ^ (2 / δ ^ 2)⌉₊
  -- constants
  set m := ∑ b, 1 / (2 * β b) with hm
  have hm_ge : ∀ a, 1 / (2 * β a) ≤ m := fun a =>
    Finset.single_le_sum (f := fun b => 1 / (2 * β b)) (fun b _ => by have := hβ b; positivity)
      (Finset.mem_univ a)
  have hm0 : 0 ≤ m := (by have := hβ ⟨0, hn⟩; positivity : (0 : ℝ) ≤ 1 / (2 * β ⟨0, hn⟩)).trans
    (hm_ge ⟨0, hn⟩)
  set Cn : ℝ := ((2 * n) ! : ℝ) * Real.exp (Real.exp 1) *
    Real.exp ((2 * n : ℕ) * (((2 * n : ℕ) : ℝ) ^ 3 / 4 + 3 * (2 * n : ℕ) / 4)) with hCn
  have hCn0 : 0 ≤ Cn := by positivity
  set Q := √(Cn * (n * m ^ (4 * n))) with hQ
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  refine ⟨2 + √K₃ * (Q + 1), 2 * n + 1, max (max (max L₁ L₂) (max L₃ L₄)) 4, fun L hL => ?_⟩
  have hL1 : L₁ ≤ L := by omega
  have hL2 : L₂ ≤ L := by omega
  have hL3 : L₃ ≤ L := by omega
  have hL4 : L₄ ≤ L := by omega
  have hL5 : 4 ≤ L := by omega
  have hLone : 1 ≤ L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hLone
  have hu2 := logb_two_ge_two hL5
  set u := Real.logb 2 L with hu
  -- temperatures
  have hw : (2 / u) ^ (2 / 3 : ℝ) ≤ δ := by
    refine paperTau_factor_le hδ0 hδ1 ?_
    exact (Nat.le_ceil _).trans (by exact_mod_cast hL4)
  have hσ : ∀ a, 0 < EdgeBounds.paperTau (β a) L ∧ EdgeBounds.paperTau (β a) L ≤ 1 := by
    intro a
    have hlow := paperTau_ge (hβ a) hL5
    refine ⟨lt_of_lt_of_le (by have := hβ a; positivity) hlow, ?_⟩
    unfold EdgeBounds.paperTau
    calc β a * (2 / u) ^ (2 / 3 : ℝ) ≤ B * δ :=
          mul_le_mul (hβle a) hw (Real.rpow_nonneg (by positivity) _) (by linarith)
      _ = 1 := by rw [hδ]; field_simp
  have hτ : ∀ a, 0 ≤ paperTauL β L a := fun a => by
    unfold paperTauL; have := (hσ a).1; positivity
  have hτdef : paperTauL β L = fun a => EdgeBounds.paperTau (β a) L * (L : ℝ) ^ (1 / 6 : ℝ) := rfl
  -- the four inputs
  obtain ⟨hW2, hW2b⟩ := h₁ L hL1
  obtain ⟨hD2, hD2b⟩ := h₂ L hL2
  obtain ⟨_, _, hE2, hE2b⟩ := h₃ L hL3
  have hZ2 := integrable_thermProd_pow_DE hDE hLone (fun a => EdgeBounds.paperTau (β a) L) 2
  have hZ2b := integral_thermProd_sq_DE_le hDE hLone hn (fun a => EdgeBounds.paperTau (β a) L) hσ
  rw [← hτdef] at hZ2 hZ2b
  have ha : 0 ≤ K₃ * (1 + Real.log L) / Real.sqrt L := by
    have := Real.log_nonneg hLR; positivity
  have main := abs_integral_W_sub_DE_le hτ (2 * Real.sqrt L) ha hW2 hD2 hZ2
    (integrable_thermProd_W hτ _) hE2
  refine main.trans ?_
  -- bounding the right side
  set P := (L : ℝ) ^ (-(1 / 3 : ℝ)) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos (by linarith) _
  have hP1 : P ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLR (by norm_num)
  set U := 1 + u with hU
  have hU1 : 1 ≤ U := by rw [hU]; linarith
  set R := U ^ (2 * n) with hR
  have hR1 : 1 ≤ R := one_le_pow₀ hU1
  have hsqW : √(∫ y, deepErr (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) y) ^ 2
      ∂(jointLaw diagLaw bondLawW)) ≤ P :=
    (Real.sqrt_le_sqrt hW2b).trans (sqrt_inv_le_rpow hLone)
  have hsqD : √(∫ y, deepErr (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) y) ^ 2
      ∂(jointLaw diagLaw bondLawDE)) ≤ P :=
    (Real.sqrt_le_sqrt hD2b).trans (sqrt_inv_le_rpow hLone)
  have hsqE : √(∫ x, (Real.exp (2 * (∑ b, paperTauL β L b) *
      edgeDev (K₃ * (1 + Real.log L) / Real.sqrt L) x) - 1) ^ 2 ∂(couplingLaw L)) ≤
      √K₃ * U * P := by
    refine (Real.sqrt_le_sqrt hE2b).trans ?_
    have hX0 : 0 ≤ (1 + Real.log L) * P := by have := Real.log_nonneg hLR; positivity
    rw [Real.sqrt_mul hK₃.le, Real.sqrt_sq hX0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (one_add_log_le_logb hLone) hP0.le
  have hsqZ : √(∫ y, thermProd (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) y) ^ 2
      ∂(jointLaw diagLaw bondLawDE)) ≤ Q * R := by
    refine (Real.sqrt_le_sqrt hZ2b).trans ?_
    have hsum : ∑ a, (EdgeBounds.paperTau (β a) L ^ (-(3 / 2 : ℝ))) ^ (2 * n) ≤
        n * m ^ (4 * n) * R ^ 2 := by
      have hterm : ∀ a, (EdgeBounds.paperTau (β a) L ^ (-(3 / 2 : ℝ))) ^ (2 * n) ≤
          (U * m) ^ (4 * n) := by
        intro a
        have hs : 0 < 2 * β a / u := by have := hβ a; positivity
        refine (rpow_neg_three_halves_pow_le hs (paperTau_ge (hβ a) hL5) (hσ a).2 _).trans ?_
        rw [← pow_mul, show 2 * (2 * n) = 4 * n by ring]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have e1 : 1 / (2 * β a / u) = u * (1 / (2 * β a)) := by
          have := hβ a; field_simp
        rw [e1]
        exact mul_le_mul (by rw [hU]; linarith) (hm_ge a) (by have := hβ a; positivity)
          (by linarith)
      calc ∑ a, (EdgeBounds.paperTau (β a) L ^ (-(3 / 2 : ℝ))) ^ (2 * n)
          ≤ ∑ _a : Fin n, (U * m) ^ (4 * n) := Finset.sum_le_sum fun a _ => hterm a
        _ = n * m ^ (4 * n) * R ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hR, mul_pow,
              ← pow_mul, show 2 * n * 2 = 4 * n by ring]
            ring
    calc √(Cn * ∑ a, (EdgeBounds.paperTau (β a) L ^ (-(3 / 2 : ℝ))) ^ (2 * n))
        ≤ √(Cn * (n * m ^ (4 * n) * R ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum hCn0)
      _ = Q * R := by
          rw [hQ, ← mul_assoc Cn, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith),
            mul_assoc]
  -- assemble
  have hE0 : 0 ≤ √K₃ * U * P := by positivity
  have hpow : U ^ (2 * n + 1) = U * R := by rw [hR, pow_succ, mul_comm]
  rw [hpow]
  have hsqD1 := hsqD.trans hP1
  have hstep := add_le_add (add_le_add hsqW hsqD)
    (mul_le_mul hsqE (add_le_add hsqZ hsqD1)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hE0)
  refine hstep.trans ?_
  have hUR : 1 ≤ U * R := one_le_mul_of_one_le_of_one_le hU1 hR1
  have h1 : P + P ≤ 2 * (U * R) * P := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) * 1 ≤ 2 * (U * R)) hP0.le
    linarith
  have h2 : Q * R + 1 ≤ (Q + 1) * R := by
    have e : (Q + 1) * R = Q * R + R := by ring
    linarith
  have h3 : √K₃ * U * P * (Q * R + 1) ≤ √K₃ * U * P * ((Q + 1) * R) :=
    mul_le_mul_of_nonneg_left h2 hE0
  have e4 : (2 + √K₃ * (Q + 1)) * (U * R) * P =
      2 * (U * R) * P + √K₃ * U * P * ((Q + 1) * R) := by ring
  rw [e4]
  linarith

/-- **I5′ composed with EFBL**: the lattice-white thermal product is the Airy moment
`m_B(log₂ L)` up to `K (1 + log₂ L)^A L^{-1/3}`. Literature inputs: Dumitriu–Edelman (`hDE`) and
the uniform Olver asymptotics behind EFBL (`hO`). -/
theorem latticeW_sub_airyMomentB (hO : Literature.OlverUniformEdge)
    (hDE : Literature.DumitriuEdelmanGUE) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ K : ℝ, ∃ A : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      |(∫ y, thermProd (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) y)
            ∂(jointLaw diagLaw bondLawW)) - AiryExpansion.airyMomentB β (Real.logb 2 L)| ≤
        K * (1 + Real.logb 2 L) ^ A * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨K, A, L₀, h⟩ := latticeW_sub_DE hDE β hβ
  obtain ⟨A', p, h'⟩ := DE_thermProd_sub_airyMomentB hO hDE β hβ
  refine ⟨K + |A'| * 2 ^ p, A + p, max L₀ 2, fun L hL => ?_⟩
  have hL0 : L₀ ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hL
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hu : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hLR
  set U := 1 + Real.logb 2 L with hU
  have hU1 : 1 ≤ U := by rw [hU]; linarith
  set P := (L : ℝ) ^ (-(1 / 3 : ℝ))
  have hP0 : 0 < P := Real.rpow_pos_of_pos (by linarith) _
  have h1 := h L hL0
  have h2 := h' L hL2
  have hτdef : paperTauL β L = fun a => EdgeBounds.paperTau (β a) L * (L : ℝ) ^ (1 / 6 : ℝ) := rfl
  rw [← hτdef] at h2
  have hP23 : (L : ℝ) ^ (-(2 : ℝ) / 3) ≤ P :=
    Real.rpow_le_rpow_of_exponent_le hLR (by norm_num)
  have h2U : 2 + Real.logb 2 L ≤ 2 * U := by rw [hU]; linarith
  have hpow1 : U ^ A ≤ U ^ (A + p) := pow_le_pow_right₀ hU1 (by omega)
  have hpow2 : U ^ p ≤ U ^ (A + p) := pow_le_pow_right₀ hU1 (by omega)
  have hK : 0 ≤ K := by
    have hpos : 0 < (1 + Real.logb 2 L) ^ A * P := by positivity
    by_contra hneg
    have : K * (1 + Real.logb 2 L) ^ A * P < 0 := by
      rw [mul_assoc]; exact mul_neg_of_neg_of_pos (by linarith) hpos
    linarith [abs_nonneg ((∫ y, thermProd (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) y)
        ∂(jointLaw diagLaw bondLawW)) -
      ∫ y, thermProd (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) y)
        ∂(jointLaw diagLaw bondLawDE))]
  have hB2 : A' * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3) ≤
      |A'| * 2 ^ p * U ^ (A + p) * P := by
    have hb0 : 0 ≤ (2 + Real.logb 2 L) ^ p := by positivity
    calc A' * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3)
        ≤ |A'| * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3) := by
          gcongr; exact le_abs_self _
      _ ≤ |A'| * (2 * U) ^ p * P := by
          gcongr
      _ = |A'| * 2 ^ p * U ^ p * P := by rw [mul_pow]; ring
      _ ≤ |A'| * 2 ^ p * U ^ (A + p) * P := by gcongr
  calc _ ≤ |(∫ y, thermProd (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) y)
            ∂(jointLaw diagLaw bondLawW)) -
          ∫ y, thermProd (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) y)
            ∂(jointLaw diagLaw bondLawDE)| +
        |(∫ y, thermProd (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) y)
            ∂(jointLaw diagLaw bondLawDE)) - AiryExpansion.airyMomentB β (Real.logb 2 L)| :=
        abs_sub_le _ _ _
    _ ≤ K * U ^ A * P + |A'| * 2 ^ p * U ^ (A + p) * P := add_le_add h1 (h2.trans hB2)
    _ ≤ (K + |A'| * 2 ^ p) * U ^ (A + p) * P := by
        have := mul_le_mul_of_nonneg_left hpow1 hK
        nlinarith

end MellinAveraging.I5Compare

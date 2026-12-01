import Mathlib
import MellinAveraging.BondNoise.LetterWords
import MellinAveraging.BondNoise.CornerBound
import MellinAveraging.CrossRank.Matrix

/-!
# I2′: the word weights of the near thermal product in site and bond variables

`letter_series`: for a Metzler `H₀`, entrywise nonnegative letters `P_l` and `t_a ≥ 0`, the Taylor
coefficients of `z ↦ Π_a Tr e^{-t_a(H₀ + z Σ_l ξ_l P_l)}` are `(-1)^k Σ_x w_k(x) Π_r ξ_{x_r}` with
`w ≥ 0` independent of `ξ`, and at real `R` the series `Σ_k (Σ_x w_k(x) Π ξ) R^k` sums to the real
product `Π_a Tr e^{-t_a(H₀ - R Σ_l ξ_l P_l)}` (the sign flip `z ↦ -z` makes all terms
nonnegative for `ξ ≥ 0`).

For the depth letters of `nearNoiseDE` (`depthLetter`, `nearNoiseDE_eq_sum`): the `ℓ¹` weight of
degree `j` is the `j`-th coefficient of the series at `ξ = 1`, hence `≤ e^{3Rτ} F₀ / R^j` for every
`R ≥ 0` (`‖Σ_l P_l‖ ≤ 3`), and at `R = j/(3T')` it is `≤ (3Σβ)^j/j! · traceBound β L`
(`nearZDE_weights`, the `weights` field of `DECornerInputs`).
-/

open Matrix NormedSpace Finset Filter

noncomputable section

namespace MellinAveraging.BondNoise

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerInputs
  MellinAveraging.WhiteNoiseLimit.CornerModel MellinAveraging.SAO MellinAveraging.TridiagDE

/-! ### The real letter series -/

lemma taylorCoeff_comp_neg (g : ℂ → ℂ) (k : ℕ) :
    PrimeNoise.taylorCoeff (fun z => g (-z)) k = (-1) ^ k * PrimeNoise.taylorCoeff g k := by
  unfold PrimeNoise.taylorCoeff
  rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]
  ring

lemma thermalZM_neg {N n : ℕ} (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : Fin n → ℝ) (z : ℂ) :
    TridiagDE.thermalZM H₀ M t z = TridiagDE.thermalZM H₀ (-M) t (-z) := by
  unfold TridiagDE.thermalZM
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 3
  ext i j
  simp

lemma thermalZM_ofReal {N n : ℕ} (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : Fin n → ℝ) (R : ℝ) :
    TridiagDE.thermalZM H₀ M t (R : ℂ) =
      ((∏ a, trace (exp ((-(t a)) • (H₀ + R • M))) : ℝ) : ℂ) := by
  unfold TridiagDE.thermalZM
  push_cast
  exact Finset.prod_congr rfl fun a _ => CrossRank.trace_exp_map_ofReal H₀ M (t a) R

variable {N n : ℕ} {Λ : Type*} [Fintype Λ]

/-- **The letter series**: nonnegative weights, the Taylor coefficients, and the real series. -/
theorem letter_series (H₀ : Matrix (Fin N) (Fin N) ℝ) (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    (P : Λ → Matrix (Fin N) (Fin N) ℝ) (hP : ∀ l i j, 0 ≤ P l i j) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) :
    ∃ w : (k : ℕ) → (Fin k → Λ) → ℝ, (∀ k x, 0 ≤ w k x) ∧
      (∀ (ξ : Λ → ℝ) (k : ℕ),
        PrimeNoise.taylorCoeff (TridiagDE.thermalZM H₀ (∑ l, ξ l • P l) t) k =
          (((-1) ^ k * ∑ x : Fin k → Λ, w k x * ∏ r, ξ (x r) : ℝ) : ℂ)) ∧
      ∀ (ξ : Λ → ℝ) (R : ℝ),
        HasSum (fun k => (∑ x : Fin k → Λ, w k x * ∏ r, ξ (x r)) * R ^ k)
          (∏ a, trace (exp ((-(t a)) • (H₀ - R • ∑ l, ξ l • P l)))) := by
  obtain ⟨w, hw0, hexp⟩ := thermalZM_letter_expansion H₀ hH P hP t ht
  have hcast : ∀ (ξ : Λ → ℝ) (k : ℕ), PrimeNoise.taylorCoeff
      (TridiagDE.thermalZM H₀ (-(∑ l, ξ l • P l)) t) k =
        ((∑ x : Fin k → Λ, w k x * ∏ r, ξ (x r) : ℝ) : ℂ) := by
    intro ξ k
    rw [hexp ξ k]
    push_cast
    rfl
  refine ⟨w, hw0, fun ξ k => ?_, fun ξ R => ?_⟩
  · have hfun : TridiagDE.thermalZM H₀ (∑ l, ξ l • P l) t =
        fun z => TridiagDE.thermalZM H₀ (-(∑ l, ξ l • P l)) t (-z) :=
      funext fun z => thermalZM_neg H₀ _ t z
    rw [hfun, taylorCoeff_comp_neg, hcast]
    push_cast
    ring
  · set g := TridiagDE.thermalZM H₀ (-(∑ l, ξ l • P l)) t
    have h1 := PrimeNoise.taylor_hasSum (R := ‖(R : ℂ)‖ + 1)
      (differentiable_thermalZM H₀ (-(∑ l, ξ l • P l)) t).differentiableOn (v := (R : ℂ)) (by linarith)
    rw [thermalZM_ofReal] at h1
    have h2 : (fun k => PrimeNoise.taylorCoeff g k * (R : ℂ) ^ k) =
        fun k => (((∑ x : Fin k → Λ, w k x * ∏ r, ξ (x r)) * R ^ k : ℝ) : ℂ) := by
      funext k
      rw [hcast]
      push_cast
      rfl
    rw [h2, Complex.hasSum_ofReal] at h1
    convert h1 using 3
    funext a
    congr 3
    rw [smul_neg, sub_eq_add_neg]

/-- Coefficients times powers are bounded by the real product (nonnegative terms). -/
lemma coeff_mul_pow_le {w : (k : ℕ) → (Fin k → Λ) → ℝ} (hw0 : ∀ k x, 0 ≤ w k x)
    {ξ : Λ → ℝ} (hξ : ∀ l, 0 ≤ ξ l) {R Z : ℝ} (hR : 0 ≤ R)
    (hs : HasSum (fun k => (∑ x : Fin k → Λ, w k x * ∏ r, ξ (x r)) * R ^ k) Z) (k : ℕ) :
    (∑ x : Fin k → Λ, w k x * ∏ r, ξ (x r)) * R ^ k ≤ Z :=
  le_hasSum hs k fun j _ => mul_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hw0 j x) (Finset.prod_nonneg fun r _ => hξ _)) (pow_nonneg hR j)

/-! ### Depth letters -/

lemma dite_eq_sum_single {m : ℕ} (p : Prop) [Decidable p] (idx : p → Fin m) (a : Fin m → ℝ) :
    (if h : p then a (idx h) else 0) =
      ∑ i, a i * (if h : p then (Pi.single i 1 : Fin m → ℝ) (idx h) else 0) := by
  by_cases h : p
  · simp only [h, dite_true, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  · simp [h]

/-- The letter of the depth slot `i`: the noise matrix of the unit depth vector. -/
def depthLetter (L D : ℕ) (i : Fin (D + D)) : Matrix (Fin L) (Fin L) ℝ :=
  nearNoiseDE L D (Pi.single i 1)

lemma depthSiteN_eq_sum (L D : ℕ) (a : Fin (D + D) → ℝ) (j : ℕ) :
    depthSiteN L D a j = ∑ i, a i * depthSiteN L D (Pi.single i 1) j := by
  unfold depthSiteN
  exact dite_eq_sum_single _ _ a

lemma depthBondN_eq_sum (L D : ℕ) (a : Fin (D + D) → ℝ) (j : ℕ) :
    depthBondN L D a j = ∑ i, a i * depthBondN L D (Pi.single i 1) j := by
  unfold depthBondN
  exact dite_eq_sum_single _ _ a

/-- `nearNoiseDE` is linear in the depth vector. -/
theorem nearNoiseDE_eq_sum (L D : ℕ) (a : Fin (D + D) → ℝ) :
    nearNoiseDE L D a = ∑ i, a i • depthLetter L D i := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, depthLetter, nearNoiseDE, tridiag,
    hopStep]
  split_ifs
  · exact depthSiteN_eq_sum L D a r
  · exact depthBondN_eq_sum L D a r
  · exact depthBondN_eq_sum L D a c
  · simp

lemma depthSiteN_single_nonneg (L D : ℕ) (i : Fin (D + D)) (j : ℕ) :
    0 ≤ depthSiteN L D (Pi.single i 1) j := by
  unfold depthSiteN
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> norm_num
  · exact le_rfl

lemma depthBondN_single_nonneg (L D : ℕ) (i : Fin (D + D)) (j : ℕ) :
    0 ≤ depthBondN L D (Pi.single i 1) j := by
  unfold depthBondN
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> norm_num
  · exact le_rfl

lemma depthLetter_nonneg (L D : ℕ) (i : Fin (D + D)) (r c : Fin L) : 0 ≤ depthLetter L D i r c := by
  simp only [depthLetter, nearNoiseDE, tridiag, hopStep]
  split_ifs
  · exact depthSiteN_single_nonneg L D i r
  · exact depthBondN_single_nonneg L D i r
  · exact depthBondN_single_nonneg L D i c
  · exact le_rfl

lemma abs_depthSiteN_le {L D : ℕ} {a : Fin (D + D) → ℝ} {m : ℝ} (hm0 : 0 ≤ m)
    (ha : ∀ i, |a i| ≤ m) (j : ℕ) : |depthSiteN L D a j| ≤ m := by
  unfold depthSiteN
  split_ifs
  · exact ha _
  · simpa using hm0

lemma abs_depthBondN_le {L D : ℕ} {a : Fin (D + D) → ℝ} {m : ℝ} (hm0 : 0 ≤ m)
    (ha : ∀ i, |a i| ≤ m) (j : ℕ) : |depthBondN L D a j| ≤ m := by
  unfold depthBondN
  split_ifs
  · exact ha _
  · simpa using hm0

/-- Entries of a tridiagonal matrix are bounded by the bounds of its diagonal and bonds. -/
lemma abs_tridiag_apply_le {L : ℕ} {d : Fin L → ℝ} {b : ℕ → ℝ} {m : ℝ} (hm0 : 0 ≤ m)
    (hd : ∀ j, |d j| ≤ m) (hb : ∀ j, |b j| ≤ m) (r c : Fin L) : |tridiag d b r c| ≤ m := by
  simp only [tridiag, hopStep]
  split_ifs
  · exact hd r
  · exact hb r
  · exact hb c
  · simpa using hm0

lemma tridiag_band {L : ℕ} (d : Fin L → ℝ) (b : ℕ → ℝ) (r c : Fin L)
    (h : (r : ℕ) + 1 < c ∨ (c : ℕ) + 1 < r) : tridiag d b r c = 0 := by
  simp only [tridiag, hopStep]
  have h1 : r ≠ c := fun hrc => by subst hrc; omega
  have h2 : ¬ ((c : ℕ) = r + 1) := by omega
  have h3 : ¬ ((r : ℕ) = c + 1) := by omega
  simp [h1, h2, h3]

/-- `xᵀ tridiag(d, b) x ≤ 3m |x|²` for entries bounded by `m`. -/
lemma quadForm_tridiag_le {L : ℕ} {d : Fin L → ℝ} {b : ℕ → ℝ} {m : ℝ} (hm0 : 0 ≤ m)
    (hd : ∀ j, |d j| ≤ m) (hb : ∀ j, |b j| ≤ m) (x : Fin L → ℝ) :
    x ⬝ᵥ (tridiag d b *ᵥ x) ≤ 3 * m * (x ⬝ᵥ x) :=
  (le_abs_self _).trans (CrossRank.abs_quadForm_le_of_band _ (tridiag_band d b)
    (abs_tridiag_apply_le hm0 hd hb) x)

/-- `Tr e^{-t(H₀ - R M)} ≤ e^{3 m R t} Tr e^{-t H₀}` for `xᵀMx ≤ 3m|x|²`, `R, t ≥ 0`. -/
lemma trace_exp_sub_le_of_quadForm {L : ℕ} {H₀ M : Matrix (Fin L) (Fin L) ℝ}
    (hH : H₀.IsHermitian) (hM : M.IsHermitian) {m : ℝ}
    (hq : ∀ x, x ⬝ᵥ (M *ᵥ x) ≤ 3 * m * (x ⬝ᵥ x)) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    trace (exp ((-t) • (H₀ - R • M))) ≤ Real.exp (3 * m * R * t) * trace (exp ((-t) • H₀)) := by
  refine trace_exp_le_of_quadForm ((hH.sub (hM.smul (IsSelfAdjoint.all R))).smul
    (IsSelfAdjoint.all _)) (hH.smul (IsSelfAdjoint.all _)) fun x => ?_
  rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have := hq x
  have hRt : 0 ≤ R * t := mul_nonneg hR ht
  nlinarith

lemma isHermitian_nearNoiseDE (L D : ℕ) (a : Fin (D + D) → ℝ) : (nearNoiseDE L D a).IsHermitian :=
  isHermitian_tridiag _ _

lemma nearNoiseDE_one_quadForm (L D : ℕ) (x : Fin L → ℝ) :
    x ⬝ᵥ (nearNoiseDE L D (fun _ => 1) *ᵥ x) ≤ 3 * 1 * (x ⬝ᵥ x) :=
  quadForm_tridiag_le (by norm_num)
    (fun j => abs_depthSiteN_le (by norm_num) (fun _ => by norm_num) j)
    (fun j => abs_depthBondN_le (by norm_num) (fun _ => by norm_num) j) x

/-! ### The `weights` field -/

/-- `e · τ_L(β) ≤ β` for `L ≥ 2^{512}`. -/
lemma exp_one_mul_paperTau_le {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    Real.exp 1 * EdgeBounds.paperTau β L ≤ β := by
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hu : (512 : ℝ) ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hL0]
    exact_mod_cast hL
  set x := 2 / Real.logb 2 L
  have hx0 : 0 < x := by positivity
  have hx : x ≤ 1 / 256 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hx1 : x ≤ 1 := by linarith
  have h1 : x ^ (2 / 3 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
  have h2 : x ^ (1 / 2 : ℝ) ≤ 1 / 16 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
    linarith
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  unfold EdgeBounds.paperTau
  have hp : 0 ≤ x ^ (2 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  calc Real.exp 1 * (β * x ^ (2 / 3 : ℝ)) = β * (Real.exp 1 * x ^ (2 / 3 : ℝ)) := by ring
    _ ≤ β * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hβ
        nlinarith [Real.exp_pos 1]
    _ = β := mul_one β

/-- The free trace at `τ_L(β)` is bounded by the factor of `traceBound`. -/
lemma free_trace_le_traceFactor {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 2 ≤ L)
    (hcond : 4 * (freeE (2 * β) L + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3)) :
    trace (exp ((-(EdgeBounds.paperTau β L)) • paperEdgeOp L)) ≤
      6 * ((1 + 1 / β) * Real.sqrt (1 + 1 / β)) * (1 + Real.logb 2 L) ^ ((5 : ℝ) / 2) := by
  have hb : 0 < 2 * β := by linarith
  have e : EdgeBounds.paperTau β L = EdgeBounds.paperTau (2 * β) L / 2 := by
    unfold EdgeBounds.paperTau; ring
  rw [e]
  refine (free_trace_paperTau hb hL hcond).trans ?_
  have h := freeE_poly hb (L := L) (by omega)
  rwa [show 2 / (2 * β) = 1 / β by field_simp] at h

/-- **I2′ (the `weights` field)**: the Taylor polynomials of the near thermal product are site
polynomials in the depth vector (sites and bonds) with `ℓ¹` weights
`≤ (3 Σ_a β_a)^j/j! · traceBound β L`. -/
theorem nearZDE_weights {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ D, 4 * D ≤ L →
      ∃ w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ,
        (∀ j, ∑ z : Fin j → Fin (D + D), |w j z| ≤
          (3 * ∑ a, β a) ^ j / j.factorial * traceBound β L) ∧
        ∀ (a : Fin (D + D) → ℝ) (d : ℕ), taylorPolyDE β L D d a = sitePoly w d a := by
  have hev : ∀ᶠ L : ℕ in atTop, ∀ a, 4 * (freeE (2 * β a) L + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3) :=
    eventually_all.mpr fun a => eventually_free_trace_cond (by linarith [hβ a])
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hev
  obtain ⟨L₂, hL₂⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ 512) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max L₁ (2 ^ L₂), fun L hL D _ => ?_⟩
  have hL512 : (2 : ℝ) ^ 512 ≤ L := by
    have h1 : (2 : ℝ) ^ 512 ≤ 2 ^ L₂ := hL₂.le
    have h2 : ((2 ^ L₂ : ℕ) : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
    push_cast at h2
    linarith
  have h64 := two_pow_512_le_64 hL512
  have hcond := hL₁ L ((le_max_left _ _).trans hL)
  set τ : Fin n → ℝ := fun a => EdgeBounds.paperTau (β a) L with hτdef
  have hτ0 : ∀ a, 0 ≤ τ a := fun a => paperTau_nonneg (hβ a).le L
  obtain ⟨w, hw0, hcoef, hser⟩ := letter_series (paperEdgeOp L) (paperEdgeOp_offdiag L (by omega))
    (depthLetter L D) (depthLetter_nonneg L D) τ hτ0
  refine ⟨fun j z => (-1) ^ j * w j z, fun j => ?_, fun a d => ?_⟩
  · -- the `ℓ¹` bound
    have habs : ∑ z : Fin j → Fin (D + D), |(-1 : ℝ) ^ j * w j z| =
        ∑ z : Fin j → Fin (D + D), w j z * ∏ r, (fun _ : Fin (D + D) => (1 : ℝ)) (z r) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hw0 j z)]
      simp
    rw [habs]
    set c := ∑ z : Fin j → Fin (D + D), w j z * ∏ r, (fun _ : Fin (D + D) => (1 : ℝ)) (z r)
    have hc0 : 0 ≤ c := Finset.sum_nonneg fun z _ =>
      mul_nonneg (hw0 j z) (Finset.prod_nonneg fun r _ => by norm_num)
    have hS : ∑ l, (fun _ : Fin (D + D) => (1 : ℝ)) l • depthLetter L D l =
        nearNoiseDE L D (fun _ => 1) := (nearNoiseDE_eq_sum L D _).symm
    set F₀ := ∏ a, trace (exp ((-(τ a)) • paperEdgeOp L))
    have hF0 : 0 ≤ F₀ := Finset.prod_nonneg fun a _ => trace_exp_nonneg
      ((paperEdgeOp_isHermitian L).smul (IsSelfAdjoint.all _))
    -- `c R^j ≤ e^{3 R T'} F₀`
    have hcR : ∀ R : ℝ, 0 ≤ R → c * R ^ j ≤ Real.exp (3 * R * ∑ a, τ a) * F₀ := by
      intro R hR
      have h1 := coeff_mul_pow_le hw0 (fun _ => zero_le_one) hR (hser (fun _ => 1) R) j
      refine h1.trans ?_
      have hexpS : Real.exp (3 * R * ∑ a, τ a) = ∏ a, Real.exp (3 * R * τ a) := by
        rw [Finset.mul_sum, Real.exp_sum]
      rw [hS, hexpS, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun a _ => trace_exp_nonneg
        (((paperEdgeOp_isHermitian L).sub ((isHermitian_nearNoiseDE L D _).smul
          (IsSelfAdjoint.all R))).smul (IsSelfAdjoint.all _))) fun a _ => ?_
      have := trace_exp_sub_le_of_quadForm (paperEdgeOp_isHermitian L)
        (isHermitian_nearNoiseDE L D (fun _ => 1)) (nearNoiseDE_one_quadForm L D) hR (hτ0 a)
      refine this.trans (le_of_eq ?_)
      congr 2
      ring
    have hF0T : F₀ ≤ traceBound β L := by
      unfold traceBound
      exact Finset.prod_le_prod₀ (fun a _ => trace_exp_nonneg
        ((paperEdgeOp_isHermitian L).smul (IsSelfAdjoint.all _)))
        fun a _ => free_trace_le_traceFactor (hβ a) (by omega) (hcond a)
    have hT0 : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => (hβ a).le
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have := hcR 0 le_rfl
      simp only [pow_zero, mul_one, mul_zero, zero_mul, Real.exp_zero, one_mul] at this
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      linarith
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · -- no boundaries: the thermal product is constant
        subst hn
        have hconst : TridiagDE.thermalZM (paperEdgeOp L)
            (∑ l, (fun _ : Fin (D + D) => (1 : ℝ)) l • depthLetter L D l) τ = fun _ => 1 := by
          funext z; simp [TridiagDE.thermalZM]
        have h := hcoef (fun _ => 1) j
        rw [hconst, taylorCoeff_const_one, ite_eq_right_iff.mpr (fun h0 => absurd h0 hj.ne')] at h
        have hc : c = 0 := by
          have h'' := Complex.ofReal_eq_zero.mp h.symm
          have h' : ((-1 : ℝ) ^ j * c) = 0 := by simpa [c] using h''
          rcases mul_eq_zero.mp h' with h1 | h1
          · exact absurd h1 (pow_ne_zero _ (by norm_num))
          · exact h1
        rw [hc]
        have : 0 ≤ traceBound β L := traceBound_nonneg hβ L
        positivity
      · -- `R = j/(3T')`
        set T' := ∑ a, τ a
        have hT'0 : 0 < T' := lt_of_lt_of_le (paperTau_pos (hβ ⟨0, hn⟩) (by omega))
          (Finset.single_le_sum (f := τ) (fun a _ => hτ0 a) (Finset.mem_univ _))
        have heT : Real.exp 1 * T' ≤ ∑ a, β a := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun a _ => exp_one_mul_paperTau_le (hβ a).le hL512
        set R := (j : ℝ) / (3 * T')
        have hj' : (0 : ℝ) < j := by exact_mod_cast hj
        have hR0 : 0 < R := by positivity
        have h1 := hcR R hR0.le
        have hRT : 3 * R * T' = j := by simp only [R]; field_simp
        rw [hRT, ← Real.exp_one_pow] at h1
        -- `c ≤ e^j F₀ / R^j = (3 e T'/j)^j F₀ ≤ (3T)^j/j^j F₀ ≤ (3T)^j/j! F₀`
        have hRj : 0 < R ^ j := pow_pos hR0 j
        have hc : c ≤ Real.exp 1 ^ j * F₀ / R ^ j := by rw [le_div_iff₀ hRj]; exact h1
        have hkey : Real.exp 1 ^ j / R ^ j = (3 * (Real.exp 1 * T')) ^ j / (j : ℝ) ^ j := by
          simp only [R]; rw [div_pow]; field_simp; ring
        have hfac : ((j.factorial : ℕ) : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
        have hfac0 : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
        calc c ≤ Real.exp 1 ^ j * F₀ / R ^ j := hc
          _ = (3 * (Real.exp 1 * T')) ^ j / (j : ℝ) ^ j * F₀ := by
              rw [← hkey]; ring
          _ ≤ (3 * ∑ a, β a) ^ j / (j.factorial : ℝ) * traceBound β L := by
              apply mul_le_mul _ hF0T hF0 (by positivity)
              calc (3 * (Real.exp 1 * T')) ^ j / (j : ℝ) ^ j
                  ≤ (3 * ∑ a, β a) ^ j / (j : ℝ) ^ j := by
                    gcongr
                _ ≤ (3 * ∑ a, β a) ^ j / (j.factorial : ℝ) :=
                    div_le_div_of_nonneg_left (by positivity) hfac0 hfac
  · -- the site polynomial
    unfold taylorPolyDE nearZDE
    rw [nearNoiseDE_eq_sum, Complex.re_sum]
    unfold sitePoly
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoef a j, Complex.ofReal_re, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring

end MellinAveraging.BondNoise

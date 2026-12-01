import Mathlib
import MellinAveraging.BondNoise.Localize

/-!
# I3′ at the corner depth: the `localize` field

With the cut at depth `D = cornerDepth β L_r = 2D'` and the threshold at depth `D'`, the shifted
decoupling (`shift_decoupling_airy`, `r = 1`) is `≤ 10⁷ L² e^{-τ X₁}`, `X₁ = D' L^{-1/3}`
(`shift_dec_le`). Combined with `taylor_sub_mask_le` and `far_trace_le`, the truncated Taylor
polynomials of `𝔷_L` and of the near thermal product differ by at most
`(1 + √L)^k · n e 10⁷ L² e^{-τ_min X₁} (e³ L)^n`, and the corner depth makes
`τ_min X₁ ≥ 8(n+4)(1 + log₂ L)²`, which beats every factor (`cornerZDE_localize`).
-/

open Matrix NormedSpace Finset Filter

noncomputable section

namespace MellinAveraging.BondNoise

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerInputs
  MellinAveraging.WhiteNoiseLimit.CornerModel MellinAveraging.SAO MellinAveraging.TridiagDE

lemma exp_le_three_pow (m : ℕ) : Real.exp m ≤ 3 ^ m := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) m

lemma exp_two_le' : Real.exp 2 ≤ 9 := by
  have := exp_le_three_pow 2; norm_num at this; exact this

lemma exp_ten_le : Real.exp 10 ≤ 59049 := by
  have := exp_le_three_pow 10; norm_num at this; exact this

lemma exp_twelve_le : Real.exp 12 ≤ 531441 := by
  have := exp_le_three_pow 12; norm_num at this; exact this

set_option maxHeartbeats 1000000 in
/-- **The shifted decoupling at depth `2D'` with threshold `D'`**, for `t ≤ 1`. -/
lemma shift_dec_le {L D' : ℕ} (hD : 2 * D' < L) (hD1 : 1 ≤ D') {t : ℝ} (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hX₁ : 2 ≤ (D' : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3)) :
    trace (exp ((-t) • shiftEdgeOp L 1)) -
        dirichletTrace (shiftEdgeOp L 1) (cutSet L (L - 2 * D')) t ≤
      10 ^ 7 * (L : ℝ) ^ 2 * Real.exp (-(t * ((D' : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3)))) := by
  have hX₁' : 2 ≤ ((L : ℝ) - ((L - D' : ℕ) : ℝ)) * (L : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [Nat.cast_sub (by omega)]; simpa using hX₁
  have h := shift_decoupling_airy L (L - 2 * D') (L - D') (by omega) (by omega) (by omega)
    (by omega) ht zero_le_one le_rfl hX₁'
  have c1 : (L : ℝ) - ((L - 2 * D' : ℕ) : ℝ) = 2 * D' := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : (L : ℝ) - ((L - D' : ℕ) : ℝ) = D' := by rw [Nat.cast_sub (by omega)]; ring
  have c3 : ((L - D' : ℕ) : ℝ) - ((L - 2 * D' : ℕ) : ℝ) = D' := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [c1, c2, c3] at h
  refine h.trans ?_
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  set α := (L : ℝ) ^ (-(1 : ℝ) / 3) with hα
  have hα0 : 0 ≤ α := Real.rpow_nonneg (by positivity) _
  have hα1 : α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  set X := (D' : ℝ) * α with hX
  have hX0 : 0 ≤ X := by positivity
  have hXL : X ≤ L := by
    have : (D' : ℝ) ≤ L := by exact_mod_cast (by omega : D' ≤ L)
    nlinarith
  set E := Real.exp (-(t * X))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hP : (L : ℝ) ^ ((2 : ℝ) / 3) ≤ L := by
    calc (L : ℝ) ^ ((2 : ℝ) / 3) ≤ (L : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one _
  have hP0 : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
  have e2 := exp_two_le'
  have e10 := exp_ten_le
  have e12 := exp_twelve_le
  -- the three terms
  have t1 : Real.exp (-(t * (2 * (D' : ℝ) * α - 2))) ≤ Real.exp 2 * E := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : t * X ≤ 2 * t * X := by nlinarith
    nlinarith
  have t2 : Real.exp (-(t * ((D' : ℝ) * α - 12))) * Real.exp (-α) ≤ Real.exp 12 * E := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have t3 : Real.exp (t * 10) * Real.exp (-(α * (2 * (D' : ℝ) + 1))) ≤ Real.exp 10 * E := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : t * X ≤ 2 * X := by nlinarith
    nlinarith
  have hpre : 2 * t * ((L : ℝ) ^ ((2 : ℝ) / 3) + 1) ≤ 4 * L := by nlinarith
  have hpre0 : 0 ≤ 2 * t * ((L : ℝ) ^ ((2 : ℝ) / 3) + 1) := by positivity
  have inner : Real.exp (-(t * ((D' : ℝ) * α - 12))) * Real.exp (-α) +
      (D' : ℝ) * α * t * Real.exp (t * 10) * Real.exp (-(α * (2 * (D' : ℝ) + 1))) ≤
        531441 * E + L * (59049 * E) := by
    have hA : Real.exp (-(t * ((D' : ℝ) * α - 12))) * Real.exp (-α) ≤ 531441 * E :=
      t2.trans (mul_le_mul_of_nonneg_right e12 hE0)
    have hB : (D' : ℝ) * α * t * Real.exp (t * 10) * Real.exp (-(α * (2 * (D' : ℝ) + 1))) ≤
        L * (59049 * E) := by
      have hXt : X * t ≤ L := by
        calc X * t ≤ X * 1 := mul_le_mul_of_nonneg_left ht1 hX0
          _ ≤ L := by linarith
      calc (D' : ℝ) * α * t * Real.exp (t * 10) * Real.exp (-(α * (2 * (D' : ℝ) + 1)))
          = (X * t) * (Real.exp (t * 10) * Real.exp (-(α * (2 * (D' : ℝ) + 1)))) := by ring
        _ ≤ L * (59049 * E) := mul_le_mul hXt (t3.trans (mul_le_mul_of_nonneg_right e10 hE0))
            (by positivity) (by positivity)
    exact add_le_add hA hB
  have inner0 : 0 ≤ Real.exp (-(t * ((D' : ℝ) * α - 12))) * Real.exp (-α) +
      (D' : ℝ) * α * t * Real.exp (t * 10) * Real.exp (-(α * (2 * (D' : ℝ) + 1))) := by
    positivity
  have hLL : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by positivity) hL1
  have t1' : Real.exp (-(t * (2 * (D' : ℝ) * α - 2))) ≤ 9 * E :=
    t1.trans (mul_le_mul_of_nonneg_right e2 hE0)
  have hfin : (L : ℝ) * (9 * E) + 4 * L * (531441 * E + L * (59049 * E)) ≤
      10 ^ 7 * (L : ℝ) ^ 2 * E := by
    have h1 : (L : ℝ) * (9 * E) + 4 * L * (531441 * E + L * (59049 * E)) =
        (2125773 * L + 236196 * L ^ 2) * E := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by have := sq_nonneg (L : ℝ); linarith) hE0
  calc (L : ℝ) * Real.exp (-(t * (2 * (D' : ℝ) * α - 2))) +
        2 * t * ((L : ℝ) ^ ((2 : ℝ) / 3) + 1) *
          (Real.exp (-(t * ((D' : ℝ) * α - 12))) * Real.exp (-α) +
            (D' : ℝ) * α * t * Real.exp (t * 10) * Real.exp (-(α * (2 * (D' : ℝ) + 1))))
      ≤ L * (9 * E) + 4 * L * (531441 * E + L * (59049 * E)) :=
        add_le_add (mul_le_mul_of_nonneg_left t1' (by positivity))
          (mul_le_mul hpre inner inner0 (by positivity))
    _ ≤ 10 ^ 7 * (L : ℝ) ^ 2 * E := hfin

/-- The noise bound `M = L^{1/6} M_max` is below `L - 1`. -/
lemma one_add_M_le {L : ℕ} (hL512 : (2 : ℝ) ^ 512 ≤ L) :
    1 + (L : ℝ) ^ ((1 : ℝ) / 6) * MmaxDE L ≤ L := by
  have h64 := two_pow_512_le_64 hL512
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h6 := MmaxDE_le hL512
  have h60 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  have hM : (L : ℝ) ^ ((1 : ℝ) / 6) * MmaxDE L ≤
      (L : ℝ) ^ ((1 : ℝ) / 6) * ((L : ℝ) ^ ((1 : ℝ) / 6) / 1000) :=
    mul_le_mul_of_nonneg_left (by linarith) h60
  have hs : (L : ℝ) ^ ((1 : ℝ) / 6) * (L : ℝ) ^ ((1 : ℝ) / 6) = (L : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hL0]; norm_num
  have h3 : (L : ℝ) ^ ((1 : ℝ) / 3) ≤ L := by
    calc (L : ℝ) ^ ((1 : ℝ) / 3) ≤ (L : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one _
  have h64' : (64 : ℝ) ≤ L := by exact_mod_cast h64
  have e : (L : ℝ) ^ ((1 : ℝ) / 6) * ((L : ℝ) ^ ((1 : ℝ) / 6) / 1000) =
      (L : ℝ) ^ ((1 : ℝ) / 3) / 1000 := by rw [← hs]; ring
  calc 1 + (L : ℝ) ^ ((1 : ℝ) / 6) * MmaxDE L ≤ 1 + (L : ℝ) ^ ((1 : ℝ) / 3) / 1000 := by
        rw [← e]; linarith [hM]
    _ ≤ 1 + (L : ℝ) / 1000 := by linarith [h3]
    _ ≤ L := by
        rw [show (1 : ℝ) + L / 1000 = (1000 + L) / 1000 by ring, div_le_iff₀ (by norm_num)]
        linarith only [h64']

/-- `x ≤ e^x` for natural numbers, as a real inequality. -/
lemma nat_le_exp (m : ℕ) : (m : ℝ) ≤ Real.exp m := by
  have := Real.add_one_le_exp (m : ℝ); linarith

set_option maxHeartbeats 1000000 in
/-- **I3′ (the `localize` field)**: at the corner depth `cornerDepth β L_r` the truncated Taylor
polynomial of `𝔷_L` of degree `k` is that of the near thermal product of the corner's own depth
vector up to `2^{-k}`. -/
theorem cornerZDE_localize {C : ℝ} (hC : -1 ≤ C) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ L₀ : ℕ, ∀ L Lr k : ℕ, L₀ ≤ L → L ≤ Lr → 1 ≤ k →
      (2 : ℝ) ^ ((8 * k) ^ 3) ≤ L → 4 * cornerDepth β Lr ≤ L →
      ‖∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff (cornerZDE C β L) j -
        ∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff
          (nearZDE β L (cornerDepth β Lr) (nearValsDE C L (cornerDepth β Lr))) j‖ ≤ 1 / 2 ^ k := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- no boundaries: both products are `1`
    subst hn
    refine ⟨0, fun L Lr k _ _ _ _ _ => ?_⟩
    have h1 : cornerZDE C β L = fun _ => 1 := by funext z; simp [cornerZDE, TridiagDE.thermalZM]
    have h2 : nearZDE β L (cornerDepth β Lr) (nearValsDE C L (cornerDepth β Lr)) = fun _ => 1 := by
      funext z; simp [nearZDE, TridiagDE.thermalZM]
    rw [h1, h2, sub_self, norm_zero]
    positivity
  set S := ∑ a, β a with hSdef
  have hS0 : 0 < S := lt_of_lt_of_le (hβ ⟨0, hn⟩)
    (Finset.single_le_sum (f := β) (fun a _ => (hβ a).le) (Finset.mem_univ _))
  refine ⟨2 ^ (512 + ⌈2 * S ^ 2⌉₊), fun L Lr k hL hLLr hk hkL hD => ?_⟩
  -- sizes
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) (show ((2 ^ (512 + ⌈2 * S ^ 2⌉₊) : ℕ) : ℝ) ≤ L
    by exact_mod_cast hL)
  have hLpow : (2 : ℝ) ^ (512 + ⌈2 * S ^ 2⌉₊) ≤ L := by exact_mod_cast hL
  set u := Real.logb 2 L with hudef
  have hu : (512 : ℝ) + 2 * S ^ 2 ≤ u := by
    rw [hudef, Real.le_logb_iff_rpow_le (by norm_num) hL0]
    calc (2 : ℝ) ^ ((512 : ℝ) + 2 * S ^ 2) ≤ (2 : ℝ) ^ (((512 + ⌈2 * S ^ 2⌉₊ : ℕ) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          linarith [Nat.le_ceil (2 * S ^ 2)]
      _ ≤ L := by rw [Real.rpow_natCast]; exact hLpow
  have hL512 : (2 : ℝ) ^ 512 ≤ L :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hLpow
  have h64 := two_pow_512_le_64 hL512
  have hu0 : 0 ≤ u := by nlinarith
  have hu2 : 2 ≤ u := by nlinarith
  -- temperatures
  set τ : Fin n → ℝ := fun a => EdgeBounds.paperTau (β a) L with hτdef
  have hτ0 : ∀ a, 0 ≤ τ a := fun a => paperTau_nonneg (hβ a).le L
  have hτ1 : ∀ a, τ a ≤ 1 := by
    intro a
    have hx0 : 0 < 2 / u := by positivity
    have hx1 : 2 / u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h1 : (2 / u) ^ (2 / 3 : ℝ) ≤ (2 / u) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
    have h2 : (2 / u) ^ (1 / 2 : ℝ) * S ≤ 1 := by
      rw [← Real.sqrt_eq_rpow]
      have hs : √(2 / u) ≤ 1 / S := by
        rw [Real.sqrt_le_left (by positivity), div_pow, one_pow, le_div_iff₀ (by positivity),
          div_mul_eq_mul_div, div_le_one (by linarith)]
        linarith
      calc √(2 / u) * S ≤ 1 / S * S := mul_le_mul_of_nonneg_right hs hS0.le
        _ = 1 := by field_simp
    have hβS : β a ≤ S := Finset.single_le_sum (f := β) (fun a _ => (hβ a).le) (Finset.mem_univ a)
    show β a * (2 / u) ^ (2 / 3 : ℝ) ≤ 1
    have hp : 0 ≤ (2 / u) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
    have hp' : 0 ≤ (2 / u) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    calc β a * (2 / u) ^ (2 / 3 : ℝ) ≤ S * (2 / u) ^ (1 / 2 : ℝ) :=
          mul_le_mul hβS h1 hp hS0.le
      _ ≤ 1 := by linarith
  -- the corner depth
  set κ := depthConst β with hκdef
  set D' := ⌈κ * (1 + Real.logb 2 Lr) ^ 3 * (Lr : ℝ) ^ ((1 : ℝ) / 3)⌉₊ with hD'def
  have hcd : cornerDepth β Lr = 2 * D' := rfl
  rw [hcd] at hD ⊢
  have hR0 : 0 ≤ ∑ a, |β a|⁻¹ := Finset.sum_nonneg fun a _ => inv_nonneg.mpr (abs_nonneg _)
  set βmin := (1 + ∑ a, |β a|⁻¹)⁻¹ with hβmin_def
  have hβmin0 : 0 < βmin := by positivity
  have hβmin : ∀ a, βmin ≤ β a := by
    intro a
    have h1 : |β a|⁻¹ ≤ 1 + ∑ b, |β b|⁻¹ := by
      have := Finset.single_le_sum (f := fun b => |β b|⁻¹)
        (fun b _ => inv_nonneg.mpr (abs_nonneg _)) (Finset.mem_univ a)
      linarith
    have hpos : 0 < |β a|⁻¹ := inv_pos.mpr (abs_pos.mpr (hβ a).ne')
    calc βmin = (1 + ∑ b, |β b|⁻¹)⁻¹ := rfl
      _ ≤ (|β a|⁻¹)⁻¹ := inv_anti₀ hpos h1
      _ = β a := by rw [inv_inv, abs_of_pos (hβ a)]
  have hA0 : 0 ≤ |Real.log (1200 * (n : ℝ) ^ 2)| := abs_nonneg _
  have hℓ0 : 0 ≤ Real.log (1 + ∑ a, |β a|) :=
    Real.log_nonneg (by have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => abs_nonneg (β a); linarith)
  have hκβ : βmin * κ = 4 * (|Real.log (1200 * (n : ℝ) ^ 2)| + n + 4 + Real.log (1 + ∑ a, |β a|)) := by
    rw [hκdef, depthConst, hβmin_def]
    field_simp
  have hκ0 : 0 < κ := by
    have : 0 < βmin * κ := by rw [hκβ]; positivity
    exact pos_of_mul_pos_right this hβmin0.le
  have hLr0 : (0 : ℝ) < Lr := lt_of_lt_of_le hL0 (by exact_mod_cast hLLr)
  have hur : u ≤ Real.logb 2 Lr := Real.logb_le_logb_of_le (by norm_num) hL0 (by exact_mod_cast hLLr)
  have hc : (1 : ℝ) ≤ (Lr : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hL0.le, ← div_eq_mul_inv,
      one_le_div (by positivity)]
    exact Real.rpow_le_rpow hL0.le (by exact_mod_cast hLLr) (by norm_num)
  set α := (L : ℝ) ^ (-(1 : ℝ) / 3) with hαdef
  have hα0 : 0 ≤ α := Real.rpow_nonneg hL0.le _
  set X₁ := (D' : ℝ) * α with hX₁def
  have hX : κ * (1 + u) ^ 3 ≤ X₁ := by
    calc κ * (1 + u) ^ 3 = κ * (1 + u) ^ 3 * 1 := by ring
      _ ≤ κ * (1 + Real.logb 2 Lr) ^ 3 * ((Lr : ℝ) ^ ((1 : ℝ) / 3) * α) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
            (by linarith) 3) hκ0.le) hc (by norm_num) ?_
          have : 0 ≤ 1 + Real.logb 2 Lr := by linarith
          positivity
      _ = (κ * (1 + Real.logb 2 Lr) ^ 3 * (Lr : ℝ) ^ ((1 : ℝ) / 3)) * α := by ring
      _ ≤ X₁ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hα0
  have hκ16 : 16 ≤ κ := by
    have h1 : 16 ≤ βmin * κ := by rw [hκβ]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : βmin ≤ 1 := by
      rw [hβmin_def]; exact inv_le_one_of_one_le₀ (by linarith)
    nlinarith
  have hX₁16 : 16 ≤ X₁ := by
    have : 1 ≤ (1 + u) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hD'1 : 1 ≤ D' := by
    by_contra h0
    have h00 : (D' : ℝ) = 0 := by exact_mod_cast (by omega : D' = 0)
    have : X₁ = 0 := by rw [hX₁def, h00, zero_mul]
    linarith
  have h2D : 2 * D' < L := by omega
  -- the masked representation
  set P := depthLetter L L
  set ξ := nearValsDE C L L
  set m := maskD L (2 * D') (fun _ => 1)
  have hcorner : cornerZDE C β L = TridiagDE.thermalZM (paperEdgeOp L) (∑ l, ξ l • P l) τ := by
    rw [cornerZDE, noiseMatDE_eq_near, nearNoiseDE_eq_sum]
  have hnear : nearZDE β L (2 * D') (nearValsDE C L (2 * D')) =
      TridiagDE.thermalZM (paperEdgeOp L) (∑ l, (ξ l * m l) • P l) τ := by
    rw [nearZDE, nearNoiseDE_maskD C (by omega), nearNoiseDE_eq_sum]
    congr 3
    funext l
    rw [maskD_eq_mul]
  rw [hcorner, hnear]
  -- the noise bound
  set M := (L : ℝ) ^ ((1 : ℝ) / 6) * MmaxDE L with hMdef
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (MmaxDE_nonneg L)
  have hM : ∀ l, |ξ l| ≤ M := by
    intro l
    have hsix : ∀ j : ℕ, ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) :=
      fun j => Real.rpow_le_rpow (by positivity) (div_le_self hL0.le (by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; linarith)) (by norm_num)
    have hMm := MmaxDE_nonneg L
    induction l using Fin.addCases with
    | left dd =>
      simp only [ξ, nearValsDE, Fin.append_left]
      exact (abs_siteCoupDE_le hC (by omega) (by omega)).trans
        (mul_le_mul_of_nonneg_right (hsix _) hMm)
    | right dd =>
      simp only [ξ, nearValsDE, Fin.append_right]
      split_ifs
      · refine (abs_bondCoupDE_le hC (by omega) (by omega)).trans ?_
        have := hsix (L - 2 - dd)
        have h6 : 0 ≤ ((L : ℝ) / (((L - 2 - dd : ℕ) : ℝ) + 1)) ^ ((1 : ℝ) / 6) := by positivity
        nlinarith
      · simpa using hM0
  have hloc := taylor_sub_mask_le (paperEdgeOp L) (paperEdgeOp_offdiag L (by omega)) P
    (depthLetter_nonneg L L) τ hτ0 ξ m (maskD_one_cases L (2 * D')) hM0 hM k
  have hS1 : (1 : ℝ) • ∑ l, (fun _ => (1 : ℝ)) l • P l = nearNoiseDE L L (fun _ => 1) := by
    rw [one_smul, ← nearNoiseDE_eq_sum]
  have hSm : (1 : ℝ) • ∑ l, m l • P l = nearNoiseDE L L m := by
    rw [one_smul, ← nearNoiseDE_eq_sum]
  rw [hS1, hSm] at hloc
  refine hloc.trans ?_
  have hfar := far_trace_le (D := 2 * D') (by omega : 1 ≤ L) τ hτ0 hτ1
  -- the decoupling of each boundary
  set E := Real.exp (-(EdgeBounds.paperTau βmin L * X₁))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hdec : ∀ a, Real.exp (τ a) * (trace (exp ((-(τ a)) • shiftEdgeOp L 1)) -
      dirichletTrace (shiftEdgeOp L 1) (cutSet L (L - 2 * D')) (τ a)) ≤
        Real.exp 1 * (10 ^ 7 * (L : ℝ) ^ 2 * E) := by
    intro a
    have hX2 : (2 : ℝ) ≤ (D' : ℝ) * (L : ℝ) ^ (-(1 : ℝ) / 3) := by
      have := hX₁16; rw [hX₁def, hαdef] at this; linarith
    have h1 := shift_dec_le h2D hD'1 (hτ0 a) (hτ1 a) hX2
    have h2 : Real.exp (-(τ a * X₁)) ≤ E := Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (paperTau_mono (hβmin a) L) (by linarith)))
    have h3 : Real.exp (τ a) ≤ Real.exp 1 := Real.exp_le_exp.mpr (hτ1 a)
    have hd0 : 0 ≤ trace (exp ((-(τ a)) • shiftEdgeOp L 1)) -
        dirichletTrace (shiftEdgeOp L 1) (cutSet L (L - 2 * D')) (τ a) :=
      sub_nonneg.mpr (CrossRank.dirichletTrace_le_trace (shiftEdgeOp_isHermitian L 1) _ _)
    calc Real.exp (τ a) * (trace (exp ((-(τ a)) • shiftEdgeOp L 1)) -
          dirichletTrace (shiftEdgeOp L 1) (cutSet L (L - 2 * D')) (τ a))
        ≤ Real.exp 1 * (10 ^ 7 * (L : ℝ) ^ 2 * Real.exp (-(τ a * X₁))) :=
          mul_le_mul h3 h1 hd0 (Real.exp_pos _).le
      _ ≤ Real.exp 1 * (10 ^ 7 * (L : ℝ) ^ 2 * E) := by gcongr
  have hsum : ∑ a, Real.exp (τ a) * (trace (exp ((-(τ a)) • shiftEdgeOp L 1)) -
      dirichletTrace (shiftEdgeOp L 1) (cutSet L (L - 2 * D')) (τ a)) ≤
        n * (Real.exp 1 * (10 ^ 7 * (L : ℝ) ^ 2 * E)) := by
    refine (Finset.sum_le_sum fun a _ => hdec a).trans (le_of_eq ?_)
    simp
  have hK0 : 0 ≤ (Real.exp 3 * L) ^ n := by positivity
  have hdiff0 : 0 ≤ (1 + M) ^ k := by positivity
  refine (mul_le_mul_of_nonneg_left (hfar.trans (mul_le_mul_of_nonneg_right hsum hK0)) hdiff0).trans ?_
  -- the numbers
  have hlogL : Real.log L ≤ u := by
    have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have : Real.log L ≤ Real.log L / Real.log 2 := le_div_self (Real.log_nonneg hL1') hl20 hl2.le
    show Real.log L ≤ Real.logb 2 L
    exact this
  have hLexp : ∀ j : ℕ, (L : ℝ) ^ j ≤ Real.exp (j * u) := by
    intro j
    calc (L : ℝ) ^ j = Real.exp (Real.log L) ^ j := by rw [Real.exp_log hL0]
      _ = Real.exp (j * Real.log L) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (j * u) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlogL (by positivity))
  have hM1 : 1 + M ≤ L := one_add_M_le hL512
  -- `k ≤ u`
  have hku : (k : ℝ) ≤ u := by
    have hu8 : (((8 * k) ^ 3 : ℕ) : ℝ) ≤ u := by
      rw [hudef, Real.le_logb_iff_rpow_le (by norm_num) hL0, Real.rpow_natCast]; exact hkL
    have : k ≤ (8 * k) ^ 3 := by nlinarith [k_le_cube k]
    exact le_trans (by exact_mod_cast this) hu8
  -- `τ_min X₁ ≥ 8(n+4)(1+u)²`
  have htm : 8 * ((n : ℝ) + 4) * (1 + u) ^ 2 ≤ EdgeBounds.paperTau βmin L * X₁ := by
    have hx0 : 0 < 2 / u := by positivity
    have hx1 : 2 / u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hpow : 2 / u ≤ (2 / u) ^ (2 / 3 : ℝ) := by
      calc 2 / u = (2 / u) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (2 / u) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
    have h1 : 4 * ((n : ℝ) + 4) ≤ βmin * κ := by rw [hκβ]; linarith
    have h2 : βmin * (2 / u) * (κ * (1 + u) ^ 3) ≤ EdgeBounds.paperTau βmin L * X₁ := by
      unfold EdgeBounds.paperTau
      rw [← hudef]
      have : βmin * (2 / u) ≤ βmin * (2 / u) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow hβmin0.le
      exact mul_le_mul this hX (by positivity) (by positivity)
    have h3 : 8 * ((n : ℝ) + 4) * (1 + u) ^ 2 ≤ βmin * (2 / u) * (κ * (1 + u) ^ 3) := by
      have e : βmin * (2 / u) * (κ * (1 + u) ^ 3) = (βmin * κ) * (2 * (1 + u) ^ 3 / u) := by
        field_simp
      rw [e]
      have h4 : 2 * (1 + u) ^ 2 ≤ 2 * (1 + u) ^ 3 / u := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (1 + u)]
      have h5 : 0 ≤ 2 * (1 + u) ^ 2 := by positivity
      calc 8 * ((n : ℝ) + 4) * (1 + u) ^ 2 = (4 * ((n : ℝ) + 4)) * (2 * (1 + u) ^ 2) := by ring
        _ ≤ (βmin * κ) * (2 * (1 + u) ^ 3 / u) := mul_le_mul h1 h4 h5 (by positivity)
    linarith
  -- assemble: `(1+M)^k · n e 10⁷ L² E (e³L)^n · 2^k ≤ 1`
  rw [le_div_iff₀ (by positivity)]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have f1 : (1 + M) ^ k ≤ Real.exp (k * u) := (pow_le_pow_left₀ (by linarith) hM1 k).trans (hLexp k)
  have f2 : (n : ℝ) ≤ Real.exp n := nat_le_exp n
  have f3 : (10 : ℝ) ^ 7 ≤ Real.exp 17 := by
    rw [show Real.exp 17 = Real.exp 1 ^ 17 by rw [Real.exp_one_pow]; norm_num]
    exact (by norm_num : (10 : ℝ) ^ 7 ≤ 2.7 ^ 17).trans
      (pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.le.trans' (by norm_num)) 17)
  have f4 : (L : ℝ) ^ 2 ≤ Real.exp (2 * u) := by have := hLexp 2; push_cast at this; exact this
  have f5 : (Real.exp 3 * L) ^ n ≤ Real.exp (n * 3) * Real.exp (n * u) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (hLexp n) (Real.exp_pos _).le
  have f6 : (2 : ℝ) ^ k ≤ Real.exp k := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) k
  have hprod : (1 + M) ^ k * ((n : ℝ) * (Real.exp 1 * (10 ^ 7 * (L : ℝ) ^ 2 * E)) *
      (Real.exp 3 * L) ^ n) * 2 ^ k ≤
        Real.exp (k * u) * (Real.exp n * (Real.exp 1 * (Real.exp 17 * Real.exp (2 * u) * E)) *
          (Real.exp (n * 3) * Real.exp (n * u))) * Real.exp k := by
    gcongr
  refine hprod.trans ?_
  have hEe : E = Real.exp (-(EdgeBounds.paperTau βmin L * X₁)) := rfl
  rw [hEe]
  simp only [← Real.exp_add]
  rw [Real.exp_le_one_iff]
  have hku2 : (k : ℝ) * u ≤ u * u := mul_le_mul_of_nonneg_right hku hu0
  have hnu : 0 ≤ (n : ℝ) * u := mul_nonneg hn0 hu0
  have hnu2 : 0 ≤ (n : ℝ) * (u * u) := mul_nonneg hn0 (mul_nonneg hu0 hu0)
  have hexp : 8 * ((n : ℝ) + 4) * (1 + u) ^ 2 =
      8 * n + 16 * (n * u) + 8 * (n * (u * u)) + 32 + 64 * u + 32 * (u * u) := by ring
  have huu := mul_self_nonneg u
  linarith

end MellinAveraging.BondNoise

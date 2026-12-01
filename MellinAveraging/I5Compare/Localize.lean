import MellinAveraging.I5Compare.LocalizeProb

/-!
# Localization of the thermal product (PROOF_I5prime.md §7, steps 2–3)

For `G = randTri x` under the lattice-white (`bondLawW`) or the Dumitriu–Edelman (`bondLawDE`) law,
`τ = paperTauL β L` (`τ_a = β_a (2/log₂ L)^{2/3} L^{1/6}`) and `c = 2√L`:

  **`E |𝔷(G) - 𝔷(PGP)|² ≤ L⁻¹` for all large `L`** (`deepErr_sq_W`, `deepErr_sq_DE`).

From `integral_deepErr_sq_le` (`E deepErr² ≤ D² · 6L e^{2304T²}`) with `w = L^{1/6}`,
`T = Σ τ_a ≤ (Σβ) w`, `τ_a ≥ 2β_a/9` (since `log₂ L ≤ 9w`): `L · D² · 6L e^{2304T²} ≤ F(w)`,
`F(w) = 48n² w^{12n+24}(e^{2304B²w² + 16Bw⁴ - (w⁶-7)/8} + e^{2304B²w² - bw³}) → 0` (`locF`).
-/

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace MellinAveraging.I5Compare

/-! ### The scale `w = L^{1/6}` -/

/-- The majorant `F(w)` of `L · E deepErr²`. -/
def locF (n : ℕ) (B b w : ℝ) : ℝ :=
  48 * n ^ 2 * w ^ (12 * n + 24) *
    (Real.exp (2304 * B ^ 2 * w ^ 2 + 16 * B * w ^ 4 - (w ^ 6 - 7) / 8) +
      Real.exp (2304 * B ^ 2 * w ^ 2 - b * w ^ 3))

lemma tendsto_pow_mul_exp_of_le {p : ℕ} {g : ℝ → ℝ} (hg : ∀ᶠ w in atTop, g w ≤ -w) :
    Tendsto (fun w => w ^ p * Real.exp (g w)) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with w hw
    positivity
  · filter_upwards [hg, eventually_ge_atTop 0] with w hw hw0
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) (by positivity)

lemma tendsto_locF (n : ℕ) {B b : ℝ} (hB : 0 ≤ B) (hb : 0 < b) :
    Tendsto (locF n B b) atTop (𝓝 0) := by
  have h1 : Tendsto (fun w : ℝ => w ^ (12 * n + 24) *
      Real.exp (2304 * B ^ 2 * w ^ 2 + 16 * B * w ^ 4 - (w ^ 6 - 7) / 8)) atTop (𝓝 0) := by
    refine tendsto_pow_mul_exp_of_le ?_
    set C := 2304 * B ^ 2 + 16 * B + 2 with hC
    have hC0 : 0 < C := by positivity
    filter_upwards [eventually_ge_atTop (max 1 (8 * C))] with w hw
    have hw1 : 1 ≤ w := le_of_max_le_left hw
    have hw8 : 8 * C ≤ w := le_of_max_le_right hw
    have h2 : w ≤ w ^ 2 := by nlinarith
    have h4 : w ^ 2 ≤ w ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1) hw1 2]
    have h41 : 1 ≤ w ^ 4 := one_le_pow₀ hw1
    have e1 : 2304 * B ^ 2 * w ^ 2 ≤ 2304 * B ^ 2 * w ^ 4 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have e2 : 8 * C * w ^ 4 ≤ w ^ 2 * w ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e3 : w ^ 6 = w ^ 2 * w ^ 4 := by ring
    have e4 : C * w ^ 4 = 2304 * B ^ 2 * w ^ 4 + 16 * B * w ^ 4 + 2 * w ^ 4 := by
      rw [hC]; ring
    nlinarith
  have h2 : Tendsto (fun w : ℝ => w ^ (12 * n + 24) *
      Real.exp (2304 * B ^ 2 * w ^ 2 - b * w ^ 3)) atTop (𝓝 0) := by
    refine tendsto_pow_mul_exp_of_le ?_
    filter_upwards [eventually_ge_atTop (max 1 ((2304 * B ^ 2 + 1) / b))] with w hw
    have hw1 : 1 ≤ w := le_of_max_le_left hw
    have hwb : 2304 * B ^ 2 + 1 ≤ b * w := by
      have := le_of_max_le_right hw
      rw [div_le_iff₀ hb] at this
      linarith
    have h2 : w ≤ w ^ 2 := by nlinarith
    have e1 : (2304 * B ^ 2 + 1) * w ^ 2 ≤ b * w * w ^ 2 :=
      mul_le_mul_of_nonneg_right hwb (by positivity)
    have e3 : b * w ^ 3 = b * w * w ^ 2 := by ring
    nlinarith
  have h := (h1.const_mul (48 * (n : ℝ) ^ 2)).add (h2.const_mul (48 * (n : ℝ) ^ 2))
  simp only [mul_zero, add_zero] at h
  refine h.congr fun w => ?_
  unfold locF
  ring

/-! ### The temperatures -/

lemma paperTauL_bounds {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 4 ≤ L) :
    0 ≤ EdgeBounds.paperTau β L * (L : ℝ) ^ (1 / 6 : ℝ) ∧
      EdgeBounds.paperTau β L * (L : ℝ) ^ (1 / 6 : ℝ) ≤ β * (L : ℝ) ^ (1 / 6 : ℝ) ∧
      2 * β / 9 ≤ EdgeBounds.paperTau β L * (L : ℝ) ^ (1 / 6 : ℝ) := by
  set w := (L : ℝ) ^ (1 / 6 : ℝ) with hw
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  set u := Real.logb 2 L with hu
  have hu2 : 2 ≤ u := by
    rw [hu, Real.le_logb_iff_rpow_le (by norm_num) hLpos]
    norm_num
    exact_mod_cast hL
  have hu9 : u ≤ 9 * w := by
    have hlog := Real.log_le_rpow_div (x := (L : ℝ)) (ε := 1 / 6) (Nat.cast_nonneg _)
      (by norm_num)
    have hl2 := Real.log_two_gt_d9
    rw [hu, Real.logb, div_le_iff₀ (by linarith)]
    rw [← hw] at hlog
    nlinarith
  set x := 2 / u with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by linarith)]; exact hu2
  have hxw : 2 / (9 * w) ≤ x := div_le_div_of_nonneg_left (by norm_num) (by linarith) hu9
  have hr1 : x ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by norm_num)
  have hr2 : x ≤ x ^ (2 / 3 : ℝ) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
  have hr0 : 0 ≤ x ^ (2 / 3 : ℝ) := by positivity
  unfold EdgeBounds.paperTau
  rw [← hu, ← hx]
  refine ⟨by positivity, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hr1 hβ.le
    nlinarith
  · have h1 : 2 / (9 * w) * w = 2 / 9 := by field_simp
    have h2 : β * (2 / (9 * w)) * w ≤ β * x ^ (2 / 3 : ℝ) * w := by
      have := mul_le_mul_of_nonneg_left (hxw.trans hr2) hβ.le
      exact mul_le_mul_of_nonneg_right this (by linarith)
    calc 2 * β / 9 = β * (2 / (9 * w)) * w := by rw [mul_assoc, h1]; ring
      _ ≤ _ := h2

/-! ### The final estimate -/

lemma locBound_le {n : ℕ} {B b : ℝ} {L : ℕ} (hL : 4 ≤ L) {T : ℝ}
    (hT0 : 0 ≤ T) (hTB : T ≤ B * (L : ℝ) ^ (1 / 6 : ℝ)) :
    (2 * n * (L : ℝ) ^ (n + 1) * ((1 / 2) ^ (L / 8) * Real.exp (8 * T * √(L : ℝ)) +
        Real.exp (-(b * √(L : ℝ) / 2)))) ^ 2 * (6 * L * Real.exp (2304 * T ^ 2)) * L ≤
      locF n B b ((L : ℝ) ^ (1 / 6 : ℝ)) := by
  set w := (L : ℝ) ^ (1 / 6 : ℝ) with hw
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hw0 : 0 ≤ w := by linarith
  have hL6 : (L : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hsq : √(L : ℝ) = w ^ 3 := by
    rw [hL6, show w ^ 6 = (w ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set k := L / 8 with hk
  have hk7 : w ^ 6 ≤ 8 * (k : ℝ) + 7 := by
    rw [← hL6]
    have : L ≤ 8 * k + 7 := by omega
    exact_mod_cast this
  rw [hsq]
  set X := (1 / 2 : ℝ) ^ k * Real.exp (8 * T * w ^ 3) with hX
  set Y := Real.exp (-(b * w ^ 3 / 2)) with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hTw : T * w ^ 3 ≤ B * w ^ 4 := by
    have := mul_le_mul_of_nonneg_right hTB (by positivity : (0 : ℝ) ≤ w ^ 3)
    calc T * w ^ 3 ≤ B * w * w ^ 3 := this
      _ = B * w ^ 4 := by ring
  have hX2 : X ^ 2 ≤ Real.exp (16 * B * w ^ 4 - (w ^ 6 - 7) / 8) := by
    have h14 : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ Real.exp (-(k : ℝ)) := by
      rw [← pow_mul, mul_comm, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
      have hq : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, show (1 / 4 : ℝ) = 4⁻¹ by norm_num]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      calc (1 / 4 : ℝ) ^ k ≤ Real.exp (-1) ^ k := pow_le_pow_left₀ (by norm_num) hq k
        _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hE : Real.exp (8 * T * w ^ 3) ^ 2 = Real.exp (16 * (T * w ^ 3)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    calc X ^ 2 = ((1 / 2 : ℝ) ^ k) ^ 2 * Real.exp (8 * T * w ^ 3) ^ 2 := by rw [hX, mul_pow]
      _ ≤ Real.exp (-(k : ℝ)) * Real.exp (16 * (T * w ^ 3)) := by
          rw [hE]; exact mul_le_mul_of_nonneg_right h14 (by positivity)
      _ = Real.exp (16 * (T * w ^ 3) - k) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (16 * B * w ^ 4 - (w ^ 6 - 7) / 8) := Real.exp_le_exp.mpr (by linarith)
  have hY2 : Y ^ 2 = Real.exp (-(b * w ^ 3)) := by
    rw [hY, ← Real.exp_nat_mul]; ring_nf
  have hE : Real.exp (2304 * T ^ 2) ≤ Real.exp (2304 * B ^ 2 * w ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : T ^ 2 ≤ (B * w) ^ 2 := pow_le_pow_left₀ hT0 hTB 2
    nlinarith
  have hXY : (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by nlinarith [sq_nonneg (X - Y)]
  have hP : (0 : ℝ) ≤ 24 * n ^ 2 * w ^ (12 * n + 24) := by positivity
  have hEp : 0 < Real.exp (2304 * T ^ 2) := Real.exp_pos _
  calc (2 * n * (L : ℝ) ^ (n + 1) * (X + Y)) ^ 2 * (6 * L * Real.exp (2304 * T ^ 2)) * L
      = 24 * n ^ 2 * w ^ (12 * n + 24) * ((X + Y) ^ 2 * Real.exp (2304 * T ^ 2)) := by
        rw [hL6]; ring
    _ ≤ 24 * n ^ 2 * w ^ (12 * n + 24) * (2 * (Real.exp (16 * B * w ^ 4 - (w ^ 6 - 7) / 8) +
          Real.exp (-(b * w ^ 3))) * Real.exp (2304 * B ^ 2 * w ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hP
        refine mul_le_mul (hXY.trans ?_) hE hEp.le (by positivity)
        rw [← hY2]
        linarith
    _ = locF n B b w := by
        unfold locF
        rw [show 2304 * B ^ 2 * w ^ 2 + 16 * B * w ^ 4 - (w ^ 6 - 7) / 8 =
            (16 * B * w ^ 4 - (w ^ 6 - 7) / 8) + 2304 * B ^ 2 * w ^ 2 by ring,
          show 2304 * B ^ 2 * w ^ 2 - b * w ^ 3 = -(b * w ^ 3) + 2304 * B ^ 2 * w ^ 2 by ring,
          Real.exp_add, Real.exp_add]
        ring

/-- **Localization, any sub-Gaussian bond law** (`BondDev`): for all large `L`, the localization
error `|𝔷(G) - 𝔷(PGP)|` has second moment `≤ L⁻¹`. -/
theorem deepErr_sq_of_bondDev {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ (ν : Fin L → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)],
      BondDev ν →
      Integrable (fun x => deepErr (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) x) ^ 2)
        (jointLaw diagLaw ν) ∧
      ∫ x, deepErr (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) x) ^ 2
        ∂(jointLaw diagLaw ν) ≤ (L : ℝ)⁻¹ := by
  obtain ⟨β₀, hβ₀, hβ₀le⟩ : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ a, β₀ ≤ β a := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun a => (IsEmpty.false a).elim⟩
    · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ β Finset.univ_nonempty
      exact ⟨β a₀, hβ a₀, fun a => ha₀ a (Finset.mem_univ a)⟩
  set B := ∑ a, β a with hBdef
  have hB : 0 ≤ B := Finset.sum_nonneg fun a _ => (hβ a).le
  set b := 2 * β₀ / 9 with hbdef
  have hb : 0 < b := by positivity
  have hw : Tendsto (fun L : ℕ => (L : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ L : ℕ in atTop, locF n B b ((L : ℝ) ^ (1 / 6 : ℝ)) ≤ 1 :=
    hw.eventually ((tendsto_locF n hB hb).eventually (eventually_le_nhds one_pos))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 4))
  refine ⟨L₀, fun L hL ν _ hν => ?_⟩
  obtain ⟨hF, hL4⟩ := hL₀ L hL
  have hτ : ∀ a, 0 ≤ paperTauL β L a := fun a => (paperTauL_bounds (hβ a) hL4).1
  have hτb : ∀ a, b ≤ paperTauL β L a := fun a =>
    le_trans (by rw [hbdef]; linarith [hβ₀le a]) (paperTauL_bounds (hβ a) hL4).2.2
  have hTB : ∑ a, paperTauL β L a ≤ B * (L : ℝ) ^ (1 / 6 : ℝ) := by
    rw [hBdef, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => (paperTauL_bounds (hβ a) hL4).2.1
  obtain ⟨hInt, hle⟩ := integral_deepErr_sq_le hν hτ hτb (by omega : 1 ≤ L)
  refine ⟨hInt, hle.trans ?_⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h := (locBound_le (B := B) (b := b) hL4 (Finset.sum_nonneg fun a _ => hτ a) hTB).trans hF
  rw [← one_div, le_div_iff₀ hLpos]
  exact h

/-- **Localization for the lattice-white model**: `E_W |𝔷(G) - 𝔷(PGP)|² ≤ L⁻¹` for large `L`. -/
theorem deepErr_sq_W {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      Integrable (fun x => deepErr (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) x) ^ 2)
        (jointLaw diagLaw bondLawW) ∧
      ∫ x, deepErr (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) x) ^ 2
        ∂(jointLaw diagLaw bondLawW) ≤ (L : ℝ)⁻¹ := by
  obtain ⟨L₀, h⟩ := deepErr_sq_of_bondDev β hβ
  exact ⟨L₀, fun L hL => h L hL bondLawW bondDev_W⟩

/-- **Localization for the Dumitriu–Edelman model**: `E_DE |𝔷(G) - 𝔷(PGP)|² ≤ L⁻¹` for large
`L`. -/
theorem deepErr_sq_DE {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      Integrable (fun x => deepErr (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) x) ^ 2)
        (jointLaw diagLaw bondLawDE) ∧
      ∫ x, deepErr (paperTauL β L) (2 * Real.sqrt L) (randTri (L := L) x) ^ 2
        ∂(jointLaw diagLaw bondLawDE) ≤ (L : ℝ)⁻¹ := by
  obtain ⟨L₀, h⟩ := deepErr_sq_of_bondDev β hβ
  exact ⟨L₀, fun L hL => h L hL bondLawDE bondDev_DE⟩

end MellinAveraging.I5Compare

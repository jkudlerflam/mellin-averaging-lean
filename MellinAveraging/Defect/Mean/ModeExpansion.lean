import MellinAveraging.Defect.Mean.Defs

/-!
# Mode expansion of the finite-rank connected pair integral, with truncation (§6, App. A.2)

`connFin β₁ β₂ r L = ∫∫ w_r w_L (-K_{r,L} K_{L,r})` equals the truncated double mode sum
`modeSum β₁ β₂ r L H` up to the coefficient tails `∑_{q > H} c_q` and `∑_{p > H} d_p`
(`abs_connFin_sub_modeSum_le`), which are bounded explicitly (`sum_minorUpperCoeff_tail_le`,
`tsum_minorLowerCoeff_tail_le`).
-/

open MeasureTheory Real Set
open MellinAveraging.Literature

noncomputable section

namespace MellinAveraging.Defect.Mean

namespace ModeExpansionAux

local notation "φ" => Hermite.gueHermiteFun

/-! ## The uniform Hermite bound `K₇ = 2^{-1/4} √7` -/

/-- `K₇ = 2^{-1/4} √7`, the uniform bound on `|φ_j|`. -/
def K7 : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7

lemma K7_nonneg : 0 ≤ K7 := by unfold K7; positivity

lemma abs_le_K7 (j : ℕ) (X : ℝ) : |φ j X| ≤ K7 := Minors.abs_gueHermiteFun_le_K₇ j X

lemma K7_sq_le : K7 ^ 2 ≤ 7 := by
  unfold K7
  have h1 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h0 : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

/-! ## Coefficients and series -/

lemma minorLowerCoeff_le_one (r k p : ℕ) : minorLowerCoeff r (r + k) p ≤ 1 := by
  rw [Minors.minorLowerCoeff_eq]
  refine (Minors.dFac_nat_ratio_le p r k).trans ?_
  rw [Real.exp_le_one_iff, neg_nonpos]
  positivity

lemma norm_coeff_mul_le {d : ℝ} (hd : 0 ≤ d) (a b : ℕ) (Y X : ℝ) :
    ‖d * φ a Y * φ b X‖ ≤ K7 ^ 2 * d := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hd]
  have h1 := abs_le_K7 a Y
  have h2 := abs_le_K7 b X
  have hK := K7_nonneg
  calc d * |φ a Y| * |φ b X| ≤ d * K7 * K7 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hd) h2 (abs_nonneg _) (mul_nonneg hd hK)
    _ = K7 ^ 2 * d := by ring

lemma summable_coeff_mul {d : ℕ → ℝ} (hd0 : ∀ p, 0 ≤ d p) (hd : Summable d) (a b : ℕ → ℕ)
    (Y X : ℝ) : Summable fun p => d p * φ (a p) Y * φ (b p) X :=
  (hd.mul_left (K7 ^ 2)).of_norm_bounded fun p => norm_coeff_mul_le (hd0 p) _ _ _ _

lemma abs_tsum_coeff_mul_le {d : ℕ → ℝ} (hd0 : ∀ p, 0 ≤ d p) (hd : Summable d) (a b : ℕ → ℕ)
    (Y X : ℝ) : |∑' p, d p * φ (a p) Y * φ (b p) X| ≤ K7 ^ 2 * ∑' p, d p := by
  rw [← Real.norm_eq_abs, ← tsum_mul_left]
  exact tsum_of_norm_bounded (hd.mul_left _).hasSum fun p => norm_coeff_mul_le (hd0 p) _ _ _ _

/-! ## One-variable thermal bounds -/

lemma integral_sq_eq_one (j : ℕ) : ∫ X, φ j X ^ 2 = 1 := by
  have h := Hermite.integral_gueHermiteFun_mul j j
  simpa [sq] using h

lemma integrable_sq (j : ℕ) : Integrable (fun X => φ j X ^ 2) := by
  have h := EdgeBounds.integrable_gueHermiteFun_sq_mul_exp j 0
  simpa using h

/-- `∫ φ_i² w_{n,σ} ≤ e^9 τ⁻²` for `i < n`, `τ ≤ σ ≤ 3`, `0 < τ ≤ 1`. -/
lemma integral_sq_edgeWeight_le_inv {n i : ℕ} (hi : i < n) {τ σ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hσ : τ ≤ σ) (hσ3 : σ ≤ 3) :
    ∫ X, φ i X ^ 2 * EdgeBounds.edgeWeight n σ X ≤ Real.exp 9 * τ⁻¹ ^ 2 := by
  have hσ0 : 0 < σ := lt_of_lt_of_le hτ hσ
  have h1 : ∫ X, φ i X ^ 2 * EdgeBounds.edgeWeight n σ X ≤
      ∫ X, Hermite.gueKernel n X X * EdgeBounds.edgeWeight n σ X := by
    refine integral_mono (Minors.integrable_sq_edgeWeight n i σ)
      (Minors.integrable_gueKernel_edgeWeight n σ) fun X => ?_
    refine mul_le_mul_of_nonneg_right ?_ (EdgeBounds.edgeWeight_pos n σ X).le
    unfold Hermite.gueKernel
    rw [sq]
    exact Finset.single_le_sum (f := fun j => φ j X * φ j X) (fun j _ => mul_self_nonneg _)
      (Finset.mem_range.2 hi)
  have h2 := EdgeBounds.integral_gueKernel_edgeWeight_le n hσ0
  have h3 : σ ^ (-(3 / 2 : ℝ)) ≤ τ⁻¹ ^ 2 := by
    calc σ ^ (-(3 / 2 : ℝ)) ≤ τ ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hτ hσ (by norm_num)
      _ ≤ τ ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by norm_num)
      _ = τ⁻¹ ^ 2 := by rw [Real.rpow_neg hτ.le, Real.rpow_two, inv_pow]
  have h4 : Real.exp (σ ^ 3 / 4 + 3 * σ / 4) ≤ Real.exp 9 := by
    apply Real.exp_le_exp.2
    have : σ ^ 3 ≤ 27 := by nlinarith [pow_le_pow_left₀ hσ0.le hσ3 3]
    linarith
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ τ⁻¹ ^ 2 * Real.exp 9 := mul_le_mul h3 h4 (by positivity) (by positivity)
    _ = _ := by ring

/-- `|⟨φ_i, φ_j⟩_{w_{n,τ}}| ≤ e^9 τ⁻²` for `i < n`, `0 < τ ≤ 1`. -/
lemma abs_modeElt_le {n i : ℕ} (j : ℕ) (hi : i < n) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    |modeElt n τ i j| ≤ Real.exp 9 * τ⁻¹ ^ 2 := by
  have hE := integral_sq_edgeWeight_le_inv (σ := 2 * τ) hi hτ hτ1 (by linarith) (by linarith)
  have hI1 := Minors.integrable_sq_edgeWeight n i (2 * τ)
  have hI2 := integrable_sq j
  have hg : Integrable (fun X => (φ i X ^ 2 * EdgeBounds.edgeWeight n (2 * τ) X + φ j X ^ 2) / 2) :=
    (hI1.add hI2).div_const 2
  unfold modeElt
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun X => ?_)).trans ?_
  · have hw : EdgeBounds.edgeWeight n τ X ^ 2 = EdgeBounds.edgeWeight n (2 * τ) X := by
      rw [EdgeBounds.edgeWeight_pow]; norm_num
    have hw0 := (EdgeBounds.edgeWeight_pos n τ X).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw0, ← hw, ← sq_abs (φ i X),
      ← sq_abs (φ j X)]
    nlinarith [sq_nonneg (EdgeBounds.edgeWeight n τ X * |φ i X| - |φ j X|)]
  · rw [integral_div, integral_add hI1 hI2, integral_sq_eq_one]
    have h1 : (1 : ℝ) ≤ τ⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hτ).2 hτ1)
    have h2 : (1 : ℝ) ≤ Real.exp 9 := Real.one_le_exp (by norm_num)
    nlinarith

/-- AM–GM against a Cauchy density: `e^v |f| ≤ (3/2)(e^{3v} + e^v) f² + (1+v²)⁻¹/2`. -/
lemma exp_mul_abs_le (v f : ℝ) :
    Real.exp v * |f| ≤ 3 / 2 * (Real.exp (3 * v) + Real.exp v) * f ^ 2 + (1 + v ^ 2)⁻¹ / 2 := by
  have hs : 0 < 1 + v ^ 2 := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.exp v * |f| := ⟨_, rfl⟩
  rw [← ha]
  have hamgm : 2 * a ≤ (1 + v ^ 2) * a ^ 2 + (1 + v ^ 2)⁻¹ := by
    have e : (1 + v ^ 2) * a ^ 2 + (1 + v ^ 2)⁻¹ - 2 * a
        = ((1 + v ^ 2) * a - 1) ^ 2 / (1 + v ^ 2) := by
      field_simp; ring
    have : 0 ≤ ((1 + v ^ 2) * a - 1) ^ 2 / (1 + v ^ 2) := by positivity
    linarith
  have ha2 : a ^ 2 = Real.exp (2 * v) * f ^ 2 := by
    rw [ha, mul_pow, sq_abs, sq (Real.exp v), ← Real.exp_add, two_mul]
  have hk := Minors.one_add_sq_mul_exp_le v
  have : (1 + v ^ 2) * a ^ 2 ≤ 3 * (Real.exp (3 * v) + Real.exp v) * f ^ 2 := by
    rw [ha2, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hk (sq_nonneg f)
  linarith

/-- `∫ w_{n,τ} |φ_i| ≤ 5 e^9 τ⁻²` for `i < n`, `0 < τ ≤ 1`. -/
lemma integral_edgeWeight_abs_le {n i : ℕ} (hn : 1 ≤ n) (hi : i < n) {τ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) :
    Integrable (fun X => EdgeBounds.edgeWeight n τ X * |φ i X|) ∧
      ∫ X, EdgeBounds.edgeWeight n τ X * |φ i X| ≤ 5 * Real.exp 9 * τ⁻¹ ^ 2 := by
  have hn6 : 1 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = τ * (n : ℝ) ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hτl : τ ≤ l := by rw [hl]; exact le_mul_of_one_le_right hτ.le hn6
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = 2 * √(n : ℝ) := ⟨_, rfl⟩
  obtain ⟨hCi, hCv⟩ := Minors.integral_cauchy_shift hl0 t₀
  have hw : ∀ X, EdgeBounds.edgeWeight n τ X = Real.exp (l * (X - t₀)) := fun X => by
    rw [hl, ht₀]; rfl
  have hw3 : ∀ X, EdgeBounds.edgeWeight n (3 * τ) X = Real.exp (3 * (l * (X - t₀))) := fun X => by
    unfold EdgeBounds.edgeWeight; congr 1; rw [hl, ht₀]; ring
  have hI1 := Minors.integrable_sq_edgeWeight n i τ
  have hI3 := Minors.integrable_sq_edgeWeight n i (3 * τ)
  have hA : Integrable (fun X => 3 / 2 * (φ i X ^ 2 * EdgeBounds.edgeWeight n (3 * τ) X +
      φ i X ^ 2 * EdgeBounds.edgeWeight n τ X)) := (hI3.add hI1).const_mul _
  have hB : Integrable (fun X => (1 + (l * (X - t₀)) ^ 2)⁻¹ / 2) := hCi.div_const 2
  have hgi : Integrable (fun X => 3 / 2 * (φ i X ^ 2 * EdgeBounds.edgeWeight n (3 * τ) X +
      φ i X ^ 2 * EdgeBounds.edgeWeight n τ X) + (1 + (l * (X - t₀)) ^ 2)⁻¹ / 2) := hA.add hB
  have hpt : ∀ X, EdgeBounds.edgeWeight n τ X * |φ i X| ≤
      3 / 2 * (φ i X ^ 2 * EdgeBounds.edgeWeight n (3 * τ) X +
        φ i X ^ 2 * EdgeBounds.edgeWeight n τ X) + (1 + (l * (X - t₀)) ^ 2)⁻¹ / 2 := fun X => by
    have h := exp_mul_abs_le (l * (X - t₀)) (φ i X)
    rw [hw3, hw]
    calc Real.exp (l * (X - t₀)) * |φ i X|
        ≤ 3 / 2 * (Real.exp (3 * (l * (X - t₀))) + Real.exp (l * (X - t₀))) * φ i X ^ 2
          + (1 + (l * (X - t₀)) ^ 2)⁻¹ / 2 := h
      _ = _ := by ring
  have hint : Integrable (fun X => EdgeBounds.edgeWeight n τ X * |φ i X|) :=
    hgi.mono' ((EdgeBounds.continuous_edgeWeight n τ).mul
        (EdgeBounds.continuous_gueHermiteFun i).abs).aestronglyMeasurable
      (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (EdgeBounds.edgeWeight_pos n τ X).le
          (abs_nonneg _))]
        exact hpt X)
  refine ⟨hint, (integral_mono hint hgi hpt).trans ?_⟩
  rw [integral_add hA hB, integral_const_mul, integral_add hI3 hI1, integral_div, hCv]
  have hE1 := integral_sq_edgeWeight_le_inv hi hτ hτ1 le_rfl (by linarith)
  have hE3 := integral_sq_edgeWeight_le_inv (σ := 3 * τ) hi hτ hτ1 (by linarith) (by linarith)
  have hτi : (1 : ℝ) ≤ τ⁻¹ := (one_le_inv₀ hτ).2 hτ1
  have hπ : π / l / 2 ≤ 2 * τ⁻¹ ^ 2 := by
    have h1 : π / l ≤ π / τ := div_le_div_of_nonneg_left Real.pi_pos.le hτ hτl
    have h3 : π / τ = π * τ⁻¹ := div_eq_mul_inv _ _
    have h4 := Real.pi_le_four
    have h5 : τ⁻¹ ≤ τ⁻¹ ^ 2 := by nlinarith
    nlinarith
  have he : (1 : ℝ) ≤ Real.exp 9 := Real.one_le_exp (by norm_num)
  have h6 := mul_le_mul_of_nonneg_right he (sq_nonneg τ⁻¹)
  linarith

/-! ## Splitting the `q`-sum -/

lemma sum_Icc_split {r H : ℕ} (hH : H ≤ r) (f : ℕ → ℝ) :
    ∑ q ∈ Finset.Icc 1 r, f q = ∑ q ∈ Finset.Icc 1 H, f q + ∑ q ∈ Finset.Icc (H + 1) r, f q := by
  have e1 : Finset.Icc 1 r = Finset.Ico 1 (r + 1) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have e2 : Finset.Icc 1 H = Finset.Ico 1 (H + 1) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have e3 : Finset.Icc (H + 1) r = Finset.Ico (H + 1) (r + 1) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [e1, e2, e3, Finset.sum_Ico_consecutive _ (by omega) (by omega)]

/-! ## The core estimate, for general temperatures -/

theorem core {r k H : ℕ} (hr : 1 ≤ r) (hk : 4 ≤ k) (hH : H ≤ r) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₁1 : τ₁ ≤ 1) (hτ₂ : 0 < τ₂) (hτ₂1 : τ₂ ≤ 1) :
    |(∫ z : ℝ × ℝ, EdgeBounds.edgeWeight r τ₂ z.1 * EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
        (-(minorKernelUpper r (r + k) z.1 z.2 * minorKernelLower r (r + k) z.2 z.1))) -
      ∑ q ∈ Finset.Icc 1 H, ∑ p ∈ Finset.range (H + 1),
        minorUpperCoeff r (r + k) q * minorLowerCoeff r (r + k) p *
          (modeElt r τ₂ (r - q) (r + p) * modeElt (r + k) τ₁ (r + k - q) (r + k + p))| ≤
      ((H : ℝ) + 1) * (∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r (r + k) q) *
          ((Real.exp 9 * τ₂⁻¹ ^ 2) * (Real.exp 9 * τ₁⁻¹ ^ 2)) +
        K7 ^ 2 * (∑' p, minorLowerCoeff r (r + k) (p + (H + 1))) *
          ((∑ q ∈ Finset.Icc 1 r, minorUpperCoeff r (r + k) q) *
            ((5 * Real.exp 9 * τ₂⁻¹ ^ 2) * (5 * Real.exp 9 * τ₁⁻¹ ^ 2))) := by
  -- coefficient facts
  have hcn : ∀ q, 0 ≤ minorUpperCoeff r (r + k) q := fun q => Minors.minorUpperCoeff_nonneg _ _ _
  have hdn : ∀ p, 0 ≤ minorLowerCoeff r (r + k) p := fun p => Minors.minorLowerCoeff_nonneg _ _ _
  have hd1 : ∀ p, minorLowerCoeff r (r + k) p ≤ 1 := minorLowerCoeff_le_one r k
  have hds : Summable fun p => minorLowerCoeff r (r + k) p := Minors.summable_minorLowerCoeff r k hk
  have hdsH : Summable fun p => minorLowerCoeff r (r + k) (p + (H + 1)) :=
    (summable_nat_add_iff (H + 1)).2 hds
  have hts : ∀ X Y : ℝ, Summable fun p =>
      minorLowerCoeff r (r + k) p * φ (r + k + p) Y * φ (r + p) X := fun X Y =>
    summable_coeff_mul hdn hds (fun p => r + k + p) (fun p => r + p) Y X
  -- one-variable functions
  obtain ⟨fX, hfX⟩ : ∃ f : ℕ → ℕ → ℝ → ℝ,
      f = fun q p X => EdgeBounds.edgeWeight r τ₂ X * (φ (r - q) X * φ (r + p) X) := ⟨_, rfl⟩
  obtain ⟨gY, hgY⟩ : ∃ g : ℕ → ℕ → ℝ → ℝ, g = fun q p Y =>
      EdgeBounds.edgeWeight (r + k) τ₁ Y * (φ (r + k - q) Y * φ (r + k + p) Y) := ⟨_, rfl⟩
  obtain ⟨aX, haX⟩ : ∃ a : ℕ → ℝ → ℝ,
      a = fun q X => EdgeBounds.edgeWeight r τ₂ X * |φ (r - q) X| := ⟨_, rfl⟩
  obtain ⟨bY, hbY⟩ : ∃ b : ℕ → ℝ → ℝ,
      b = fun q Y => EdgeBounds.edgeWeight (r + k) τ₁ Y * |φ (r + k - q) Y| := ⟨_, rfl⟩
  have hfi : ∀ q p, Integrable (fX q p) := fun q p => by
    simp only [hfX]
    exact (EdgeBounds.integrable_mul_edgeWeight (r - q) (r + p) r τ₂ 1).congr
      (ae_of_all _ fun X => by simp only [one_mul]; ring)
  have hgi : ∀ q p, Integrable (gY q p) := fun q p => by
    simp only [hgY]
    exact (EdgeBounds.integrable_mul_edgeWeight (r + k - q) (r + k + p) (r + k) τ₁ 1).congr
      (ae_of_all _ fun X => by simp only [one_mul]; ring)
  have hai : ∀ q ∈ Finset.Icc 1 r,
      Integrable (aX q) ∧ ∫ X, aX q X ≤ 5 * Real.exp 9 * τ₂⁻¹ ^ 2 := by
    intro q hq
    have hq' := Finset.mem_Icc.1 hq
    simp only [haX]
    exact integral_edgeWeight_abs_le hr (by omega) hτ₂ hτ₂1
  have hbi : ∀ q ∈ Finset.Icc 1 r,
      Integrable (bY q) ∧ ∫ Y, bY q Y ≤ 5 * Real.exp 9 * τ₁⁻¹ ^ 2 := by
    intro q hq
    have hq' := Finset.mem_Icc.1 hq
    simp only [hbY]
    exact integral_edgeWeight_abs_le (by omega) (by omega) hτ₁ hτ₁1
  -- functions on the product
  obtain ⟨F₁, hF₁⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun z =>
      ∑ q ∈ Finset.Icc 1 r, ∑ p ∈ Finset.range (H + 1),
        minorUpperCoeff r (r + k) q * minorLowerCoeff r (r + k) p * (fX q p z.1 * gY q p z.2) :=
    ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun z =>
      EdgeBounds.edgeWeight r τ₂ z.1 * EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
        (minorKernelUpper r (r + k) z.1 z.2 *
          ∑' p, minorLowerCoeff r (r + k) (p + (H + 1)) * φ (r + k + (p + (H + 1))) z.2 *
            φ (r + (p + (H + 1))) z.1) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ, G = fun z =>
      ∑ q ∈ Finset.Icc 1 r, minorUpperCoeff r (r + k) q * (aX q z.1 * bY q z.2) := ⟨_, rfl⟩
  -- pointwise splitting of the integrand
  have hpt : ∀ z : ℝ × ℝ, EdgeBounds.edgeWeight r τ₂ z.1 * EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
      (-(minorKernelUpper r (r + k) z.1 z.2 * minorKernelLower r (r + k) z.2 z.1)) =
        F₁ z + F₂ z := by
    intro z
    have hsplit := (hts z.1 z.2).sum_add_tsum_nat_add (H + 1)
    have hlow : minorKernelLower r (r + k) z.2 z.1 =
        -((∑ p ∈ Finset.range (H + 1),
            minorLowerCoeff r (r + k) p * φ (r + k + p) z.2 * φ (r + p) z.1) +
          ∑' p, minorLowerCoeff r (r + k) (p + (H + 1)) * φ (r + k + (p + (H + 1))) z.2 *
            φ (r + (p + (H + 1))) z.1) := by
      unfold minorKernelLower; rw [hsplit]
    have e1 : EdgeBounds.edgeWeight r τ₂ z.1 * EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
        (minorKernelUpper r (r + k) z.1 z.2 *
          ∑ p ∈ Finset.range (H + 1),
            minorLowerCoeff r (r + k) p * φ (r + k + p) z.2 * φ (r + p) z.1) = F₁ z := by
      simp only [hF₁, hfX, hgY, minorKernelUpper]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have e2 : EdgeBounds.edgeWeight r τ₂ z.1 * EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
        (minorKernelUpper r (r + k) z.1 z.2 *
          ∑' p, minorLowerCoeff r (r + k) (p + (H + 1)) * φ (r + k + (p + (H + 1))) z.2 *
            φ (r + (p + (H + 1))) z.1) = F₂ z := by
      simp only [hF₂]
    rw [hlow, ← e1, ← e2]
    ring
  -- pointwise bounds
  have hU : ∀ z : ℝ × ℝ, EdgeBounds.edgeWeight r τ₂ z.1 * EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
      |minorKernelUpper r (r + k) z.1 z.2| ≤ G z := by
    intro z
    have hw := (EdgeBounds.edgeWeight_pos r τ₂ z.1).le
    have hw' := (EdgeBounds.edgeWeight_pos (r + k) τ₁ z.2).le
    have h1 : |minorKernelUpper r (r + k) z.1 z.2| ≤ ∑ q ∈ Finset.Icc 1 r,
        minorUpperCoeff r (r + k) q * (|φ (r - q) z.1| * |φ (r + k - q) z.2|) := by
      unfold minorKernelUpper
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_))
      rw [abs_mul, abs_mul, abs_of_nonneg (hcn q), mul_assoc]
    calc _ ≤ EdgeBounds.edgeWeight r τ₂ z.1 * EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
          ∑ q ∈ Finset.Icc 1 r,
            minorUpperCoeff r (r + k) q * (|φ (r - q) z.1| * |φ (r + k - q) z.2|) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hw hw')
      _ = G z := by
          simp only [hG, haX, hbY]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
  have hG0 : ∀ z, 0 ≤ G z := fun z =>
    (mul_nonneg (mul_nonneg (EdgeBounds.edgeWeight_pos r τ₂ z.1).le
      (EdgeBounds.edgeWeight_pos (r + k) τ₁ z.2).le) (abs_nonneg _)).trans (hU z)
  have hLow : ∀ z : ℝ × ℝ, |minorKernelLower r (r + k) z.2 z.1| ≤
      K7 ^ 2 * ∑' p, minorLowerCoeff r (r + k) p := by
    intro z
    unfold minorKernelLower
    rw [abs_neg]
    exact abs_tsum_coeff_mul_le hdn hds (fun p => r + k + p) (fun p => r + p) z.2 z.1
  have hR : ∀ z : ℝ × ℝ, |∑' p, minorLowerCoeff r (r + k) (p + (H + 1)) *
      φ (r + k + (p + (H + 1))) z.2 * φ (r + (p + (H + 1))) z.1| ≤
        K7 ^ 2 * ∑' p, minorLowerCoeff r (r + k) (p + (H + 1)) := fun z =>
    abs_tsum_coeff_mul_le (fun p => hdn _) hdsH (fun p => r + k + (p + (H + 1)))
      (fun p => r + (p + (H + 1))) z.2 z.1
  -- integrability
  have hti : ∀ q p, Integrable (fun z : ℝ × ℝ => minorUpperCoeff r (r + k) q *
      minorLowerCoeff r (r + k) p * (fX q p z.1 * gY q p z.2)) := by
    intro q p
    refine Integrable.const_mul ?_ _
    rw [Measure.volume_eq_prod]
    exact (hfi q p).mul_prod (hgi q p)
  have hF₁i : Integrable F₁ := by
    rw [hF₁]
    exact integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun p _ => hti q p
  have hGt : ∀ q ∈ Finset.Icc 1 r, Integrable (fun z : ℝ × ℝ =>
      minorUpperCoeff r (r + k) q * (aX q z.1 * bY q z.2)) := by
    intro q hq
    refine Integrable.const_mul ?_ _
    rw [Measure.volume_eq_prod]
    exact (hai q hq).1.mul_prod (hbi q hq).1
  have hGi : Integrable G := by
    rw [hG]
    exact integrable_finsetSum _ hGt
  have hFi : Integrable (fun z : ℝ × ℝ => EdgeBounds.edgeWeight r τ₂ z.1 *
      EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
        (-(minorKernelUpper r (r + k) z.1 z.2 * minorKernelLower r (r + k) z.2 z.1))) := by
    have hUm : Measurable (fun z : ℝ × ℝ => minorKernelUpper r (r + k) z.1 z.2) := by
      have h := Minors.measurable_minorKernelUpper r (r + k)
      rw [Function.uncurry_def] at h
      exact h
    have hLm : Measurable (fun z : ℝ × ℝ => minorKernelLower r (r + k) z.2 z.1) := by
      have h := Minors.measurable_minorKernelLower r (r + k) hts
      rw [Function.uncurry_def] at h
      have h' := h.comp measurable_swap
      simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using h'
    have hm : Measurable (fun z : ℝ × ℝ => EdgeBounds.edgeWeight r τ₂ z.1 *
        EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
          (-(minorKernelUpper r (r + k) z.1 z.2 * minorKernelLower r (r + k) z.2 z.1))) :=
      (((EdgeBounds.continuous_edgeWeight r τ₂).measurable.comp measurable_fst).mul
        ((EdgeBounds.continuous_edgeWeight (r + k) τ₁).measurable.comp measurable_snd)).mul
        (hUm.mul hLm).neg
    refine (hGi.const_mul (K7 ^ 2 * ∑' p, minorLowerCoeff r (r + k) p)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hw := (EdgeBounds.edgeWeight_pos r τ₂ z.1).le
    have hw' := (EdgeBounds.edgeWeight_pos (r + k) τ₁ z.2).le
    have e : ‖EdgeBounds.edgeWeight r τ₂ z.1 * EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
        (-(minorKernelUpper r (r + k) z.1 z.2 * minorKernelLower r (r + k) z.2 z.1))‖ =
        EdgeBounds.edgeWeight r τ₂ z.1 * EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
          |minorKernelUpper r (r + k) z.1 z.2| * |minorKernelLower r (r + k) z.2 z.1| := by
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hw, abs_of_nonneg hw',
        mul_assoc]
    rw [e]
    calc _ ≤ G z * (K7 ^ 2 * ∑' p, minorLowerCoeff r (r + k) p) :=
          mul_le_mul (hU z) (hLow z) (abs_nonneg _) (hG0 z)
      _ = _ := by ring
  have hF₂i : Integrable F₂ := by
    have h : ∀ z : ℝ × ℝ, F₂ z = EdgeBounds.edgeWeight r τ₂ z.1 *
        EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
          (-(minorKernelUpper r (r + k) z.1 z.2 * minorKernelLower r (r + k) z.2 z.1)) - F₁ z :=
      fun z => by rw [hpt z]; ring
    exact (hFi.sub hF₁i).congr (ae_of_all _ fun z => (h z).symm)
  -- the integral of the main part
  have hIF₁ : ∫ z, F₁ z = ∑ q ∈ Finset.Icc 1 r, ∑ p ∈ Finset.range (H + 1),
      minorUpperCoeff r (r + k) q * minorLowerCoeff r (r + k) p *
        (modeElt r τ₂ (r - q) (r + p) * modeElt (r + k) τ₁ (r + k - q) (r + k + p)) := by
    simp only [hF₁]
    rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun p _ => hti q p]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_finsetSum _ fun p _ => hti q p]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul]
    simp only [hfX, hgY, modeElt]
  -- assemble
  simp only [hpt]
  rw [integral_add hF₁i hF₂i, hIF₁, sum_Icc_split hH,
    show ∀ a b c : ℝ, a + b + c - a = b + c from fun a b c => by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the `q`-tail of the main part
    calc |∑ q ∈ Finset.Icc (H + 1) r, ∑ p ∈ Finset.range (H + 1),
          minorUpperCoeff r (r + k) q * minorLowerCoeff r (r + k) p *
            (modeElt r τ₂ (r - q) (r + p) * modeElt (r + k) τ₁ (r + k - q) (r + k + p))|
        ≤ ∑ q ∈ Finset.Icc (H + 1) r, ∑ p ∈ Finset.range (H + 1),
          |minorUpperCoeff r (r + k) q * minorLowerCoeff r (r + k) p *
            (modeElt r τ₂ (r - q) (r + p) * modeElt (r + k) τ₁ (r + k - q) (r + k + p))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun q _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ q ∈ Finset.Icc (H + 1) r, ∑ p ∈ Finset.range (H + 1),
          minorUpperCoeff r (r + k) q * ((Real.exp 9 * τ₂⁻¹ ^ 2) * (Real.exp 9 * τ₁⁻¹ ^ 2)) := by
          refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun p _ => ?_
          have hq' := Finset.mem_Icc.1 hq
          have hM₂ := abs_modeElt_le (n := r) (i := r - q) (r + p) (by omega) hτ₂ hτ₂1
          have hM₁ := abs_modeElt_le (n := r + k) (i := r + k - q) (r + k + p) (by omega) hτ₁ hτ₁1
          have h1 : minorLowerCoeff r (r + k) p * (|modeElt r τ₂ (r - q) (r + p)| *
              |modeElt (r + k) τ₁ (r + k - q) (r + k + p)|) ≤
              1 * ((Real.exp 9 * τ₂⁻¹ ^ 2) * (Real.exp 9 * τ₁⁻¹ ^ 2)) :=
            mul_le_mul (hd1 p) (mul_le_mul hM₂ hM₁ (abs_nonneg _) (by positivity)) (by positivity)
              zero_le_one
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hcn q), abs_of_nonneg (hdn p)]
          calc _ = minorUpperCoeff r (r + k) q * (minorLowerCoeff r (r + k) p *
                (|modeElt r τ₂ (r - q) (r + p)| *
                  |modeElt (r + k) τ₁ (r + k - q) (r + k + p)|)) := by ring
            _ ≤ minorUpperCoeff r (r + k) q *
                (1 * ((Real.exp 9 * τ₂⁻¹ ^ 2) * (Real.exp 9 * τ₁⁻¹ ^ 2))) :=
                mul_le_mul_of_nonneg_left h1 (hcn q)
            _ = _ := by ring
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          push_cast
          ring
  · -- the `p`-tail
    have hTp0 : 0 ≤ ∑' p, minorLowerCoeff r (r + k) (p + (H + 1)) := tsum_nonneg fun p => hdn _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (hGi.const_mul (K7 ^ 2 * ∑' p, minorLowerCoeff r (r + k) (p + (H + 1))))
      (ae_of_all _ fun z => ?_)).trans ?_
    · have hw := (EdgeBounds.edgeWeight_pos r τ₂ z.1).le
      have hw' := (EdgeBounds.edgeWeight_pos (r + k) τ₁ z.2).le
      have e : ‖F₂ z‖ = EdgeBounds.edgeWeight r τ₂ z.1 * EdgeBounds.edgeWeight (r + k) τ₁ z.2 *
          |minorKernelUpper r (r + k) z.1 z.2| *
            |∑' p, minorLowerCoeff r (r + k) (p + (H + 1)) * φ (r + k + (p + (H + 1))) z.2 *
              φ (r + (p + (H + 1))) z.1| := by
        simp only [hF₂, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_of_nonneg hw', mul_assoc]
      rw [e]
      calc _ ≤ G z * (K7 ^ 2 * ∑' p, minorLowerCoeff r (r + k) (p + (H + 1))) :=
            mul_le_mul (hU z) (hR z) (abs_nonneg _) (hG0 z)
        _ = _ := by ring
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hTp0)
      simp only [hG]
      rw [integral_finsetSum _ hGt, Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul]
      have hb0 : 0 ≤ ∫ Y, bY q Y := integral_nonneg fun Y => by
        simp only [hbY]; exact mul_nonneg (EdgeBounds.edgeWeight_pos _ _ _).le (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hai q hq).2 (hbi q hq).2 hb0 (by positivity)) (hcn q)

end ModeExpansionAux

open ModeExpansionAux in
/-- Truncation of the mode expansion of `connFin`. -/
theorem abs_connFin_sub_modeSum_le : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (β₁ β₂ : ℝ) (r L H : ℕ), 1 ≤ r → r + 4 ≤ L → L ≤ 2 * r → H ≤ r →
      0 < EdgeBounds.paperTau β₁ L → EdgeBounds.paperTau β₁ L ≤ 1 →
      0 < EdgeBounds.paperTau β₂ r → EdgeBounds.paperTau β₂ r ≤ 1 →
      |connFin β₁ β₂ r L - modeSum β₁ β₂ r L H| ≤
        C₀ * (1 + (EdgeBounds.paperTau β₁ L)⁻¹ + (EdgeBounds.paperTau β₂ r)⁻¹) ^ 4 * L *
          ((H + 1) * ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r L q +
            ∑' p : ℕ, minorLowerCoeff r L (p + (H + 1))) := by
  refine ⟨200 * Real.exp 9 ^ 2, by positivity, ?_⟩
  intro β₁ β₂ r L H hr hrL hL2 hH hτ₁ hτ₁1 hτ₂ hτ₂1
  obtain ⟨k, rfl⟩ : ∃ k, L = r + k := ⟨L - r, by omega⟩
  have hk : 4 ≤ k := by omega
  have hcore := core hr hk hH hτ₁ hτ₁1 hτ₂ hτ₂1
  unfold connFin modeSum
  refine hcore.trans ?_
  have hTq0 : 0 ≤ ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r (r + k) q :=
    Finset.sum_nonneg fun q _ => Minors.minorUpperCoeff_nonneg _ _ _
  have hTp0 : 0 ≤ ∑' p, minorLowerCoeff r (r + k) (p + (H + 1)) :=
    tsum_nonneg fun p => Minors.minorLowerCoeff_nonneg _ _ _
  have hSc0 : 0 ≤ ∑ q ∈ Finset.Icc 1 r, minorUpperCoeff r (r + k) q :=
    Finset.sum_nonneg fun q _ => Minors.minorUpperCoeff_nonneg _ _ _
  set Tq := ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r (r + k) q with hTq
  set Tp := ∑' p, minorLowerCoeff r (r + k) (p + (H + 1)) with hTp
  set Sc := ∑ q ∈ Finset.Icc 1 r, minorUpperCoeff r (r + k) q with hSc
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hL1 : (1 : ℝ) ≤ ((r + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + k)
  have hScL : Sc ≤ ((r + k : ℕ) : ℝ) := by
    have h := Minors.sum_minorUpperCoeff_le r k (by omega)
    have h2 : 2 * ((r : ℝ) + k) / k ≤ (r : ℝ) + k := by
      have hk2 : (2 : ℝ) ≤ k := by linarith
      rw [div_le_iff₀ hk0]
      nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast
    linarith
  have hK : K7 ^ 2 ≤ 7 := K7_sq_le
  set τ₁ := EdgeBounds.paperTau β₁ (r + k) with hτ₁def
  set τ₂ := EdgeBounds.paperTau β₂ r with hτ₂def
  set T := 1 + τ₁⁻¹ + τ₂⁻¹ with hT
  set E := Real.exp 9 with hE
  have hE0 : 0 ≤ E := (Real.exp_pos 9).le
  have hx0 : 0 ≤ τ₁⁻¹ := inv_nonneg.2 hτ₁.le
  have hy0 : 0 ≤ τ₂⁻¹ := inv_nonneg.2 hτ₂.le
  have hxT : τ₁⁻¹ ≤ T := by rw [hT]; linarith
  have hyT : τ₂⁻¹ ≤ T := by rw [hT]; linarith
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hP : τ₂⁻¹ ^ 2 * τ₁⁻¹ ^ 2 ≤ T ^ 4 := by
    have h1 : τ₂⁻¹ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hy0 hyT 2
    have h2 : τ₁⁻¹ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hx0 hxT 2
    calc τ₂⁻¹ ^ 2 * τ₁⁻¹ ^ 2 ≤ T ^ 2 * T ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = T ^ 4 := by ring
  have hT40 : 0 ≤ T ^ 4 := by positivity
  have hP0 : 0 ≤ τ₂⁻¹ ^ 2 * τ₁⁻¹ ^ 2 := by positivity
  have h1 : ((H : ℝ) + 1) * Tq * ((E * τ₂⁻¹ ^ 2) * (E * τ₁⁻¹ ^ 2)) ≤
      200 * E ^ 2 * T ^ 4 * ((r + k : ℕ) : ℝ) * (((H : ℝ) + 1) * Tq) := by
    have hA : 0 ≤ ((H : ℝ) + 1) * Tq := by positivity
    have hX : 0 ≤ E ^ 2 * T ^ 4 * (((H : ℝ) + 1) * Tq) := by positivity
    calc ((H : ℝ) + 1) * Tq * ((E * τ₂⁻¹ ^ 2) * (E * τ₁⁻¹ ^ 2))
        = E ^ 2 * ((τ₂⁻¹ ^ 2 * τ₁⁻¹ ^ 2) * (((H : ℝ) + 1) * Tq)) := by ring
      _ ≤ E ^ 2 * (T ^ 4 * (((H : ℝ) + 1) * Tq)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP hA) (by positivity)
      _ = 1 * (E ^ 2 * T ^ 4 * (((H : ℝ) + 1) * Tq)) := by ring
      _ ≤ (200 * ((r + k : ℕ) : ℝ)) * (E ^ 2 * T ^ 4 * (((H : ℝ) + 1) * Tq)) :=
          mul_le_mul_of_nonneg_right (by linarith) hX
      _ = _ := by ring
  have h2 : K7 ^ 2 * Tp * (Sc * ((5 * E * τ₂⁻¹ ^ 2) * (5 * E * τ₁⁻¹ ^ 2))) ≤
      200 * E ^ 2 * T ^ 4 * ((r + k : ℕ) : ℝ) * Tp := by
    have hKS : K7 ^ 2 * Sc ≤ 7 * ((r + k : ℕ) : ℝ) := mul_le_mul hK hScL hSc0 (by norm_num)
    have h3 : (K7 ^ 2 * Sc) * (τ₂⁻¹ ^ 2 * τ₁⁻¹ ^ 2) ≤ (7 * ((r + k : ℕ) : ℝ)) * T ^ 4 :=
      mul_le_mul hKS hP hP0 (by positivity)
    have hX : 0 ≤ E ^ 2 * T ^ 4 * ((r + k : ℕ) : ℝ) * Tp := by positivity
    calc K7 ^ 2 * Tp * (Sc * ((5 * E * τ₂⁻¹ ^ 2) * (5 * E * τ₁⁻¹ ^ 2)))
        = 25 * E ^ 2 * ((K7 ^ 2 * Sc) * (τ₂⁻¹ ^ 2 * τ₁⁻¹ ^ 2)) * Tp := by ring
      _ ≤ 25 * E ^ 2 * ((7 * ((r + k : ℕ) : ℝ)) * T ^ 4) * Tp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hTp0
      _ = 175 * (E ^ 2 * T ^ 4 * ((r + k : ℕ) : ℝ) * Tp) := by ring
      _ ≤ 200 * (E ^ 2 * T ^ 4 * ((r + k : ℕ) : ℝ) * Tp) := by linarith
      _ = _ := by ring
  calc _ ≤ 200 * E ^ 2 * T ^ 4 * ((r + k : ℕ) : ℝ) * (((H : ℝ) + 1) * Tq) +
        200 * E ^ 2 * T ^ 4 * ((r + k : ℕ) : ℝ) * Tp := add_le_add h1 h2
    _ = _ := by ring

/-- Tail of the upper coefficients: `∑_{q > H} c_q ≤ (4L/k) e^{-k(H+1)/(2L)}`, `L = r + k`. -/
theorem sum_minorUpperCoeff_tail_le {r k : ℕ} (hk : 0 < k) (H : ℕ) :
    ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r (r + k) q ≤
      4 * ((r : ℝ) + k) / k * Real.exp (-((k : ℝ) * (H + 1) / (2 * ((r : ℝ) + k)))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrk : (0 : ℝ) < (r : ℝ) + k := by positivity
  have hk'' : (k : ℝ) ≠ 0 := hk'.ne'
  have hrk' : (r : ℝ) + k ≠ 0 := hrk.ne'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (k : ℝ) / (2 * ((r : ℝ) + k)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 / 2 := by
    rw [ha, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-a) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact (Real.exp_pos _).le
  have hx1 : x < 1 := by rw [hx]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hpow : ∀ q : ℕ, Real.exp (-(a * q)) = x ^ q := fun q => by
    rw [hx, ← Real.exp_nat_mul]; ring_nf
  have hterm : ∀ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r (r + k) q ≤ x ^ q := by
    intro q hq
    rw [Minors.minorUpperCoeff_eq (Finset.mem_Icc.1 hq).2, ← hpow]
    refine (Minors.dFac_neg_ratio_le (Finset.mem_Icc.1 hq).2).trans (le_of_eq ?_)
    rw [ha]; congr 1; ring
  have hIcc : Finset.Icc (H + 1) r = Finset.Ico (H + 1) (r + 1) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have h1x : a / 2 ≤ 1 - x := by
    have hq := Real.quadratic_le_exp_of_nonneg ha0.le
    have hmul : x * Real.exp a = 1 := by rw [hx, ← Real.exp_add]; simp
    have h2 : 1 ≤ (1 - a / 2) * Real.exp a := by
      have h3 := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 1 - a / 2 by linarith)
      have h4 : 0 ≤ a * (2 - a ^ 2) := mul_nonneg ha0.le (by nlinarith)
      nlinarith
    have h5 : x * ((1 - a / 2) * Real.exp a) = 1 - a / 2 := by
      rw [show x * ((1 - a / 2) * Real.exp a) = (1 - a / 2) * (x * Real.exp a) by ring, hmul,
        mul_one]
    have h6 := mul_le_mul_of_nonneg_left h2 hx0
    linarith
  have hE : Real.exp (-((k : ℝ) * (H + 1) / (2 * ((r : ℝ) + k)))) = x ^ (H + 1) := by
    rw [← hpow]; congr 1; rw [ha]; push_cast; ring
  rw [hE]
  calc ∑ q ∈ Finset.Icc (H + 1) r, minorUpperCoeff r (r + k) q
      ≤ ∑ q ∈ Finset.Icc (H + 1) r, x ^ q := Finset.sum_le_sum hterm
    _ ≤ x ^ (H + 1) / (1 - x) := by rw [hIcc]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ ≤ x ^ (H + 1) / (a / 2) :=
        div_le_div_of_nonneg_left (pow_nonneg hx0 _) (by positivity) h1x
    _ = 4 * ((r : ℝ) + k) / k * x ^ (H + 1) := by rw [ha]; field_simp; ring

/-- Tail of the lower coefficients: with `m = ⌊k/2⌋ ≥ 2`, `N = L + H + 1`,
`∑_{p > H} d_p ≤ (1 + N/(m-1)) (L/N)^m`, `L = r + k`. -/
theorem tsum_minorLowerCoeff_tail_le {r k : ℕ} (hk : 4 ≤ k) (H : ℕ) :
    ∑' p : ℕ, minorLowerCoeff r (r + k) (p + (H + 1)) ≤
      (1 + ((r : ℝ) + k + H + 1) / (((k / 2 : ℕ) : ℝ) - 1)) *
        (((r : ℝ) + k) / ((r : ℝ) + k + H + 1)) ^ (k / 2) := by
  obtain ⟨m, hm⟩ : ∃ m, k / 2 = m + 1 := ⟨k / 2 - 1, by omega⟩
  have hm1 : 0 < m := by omega
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hL : (0 : ℝ) < (r : ℝ) + k := by linarith
  have hN : (0 : ℝ) < (r : ℝ) + k + H + 1 := by linarith
  -- per-term bound
  have hterm : ∀ p : ℕ, minorLowerCoeff r (r + k) p ≤
      (((r : ℝ) + k) / ((r : ℝ) + k + p)) ^ (m + 1) := by
    intro p
    rw [Minors.minorLowerCoeff_eq]
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((r : ℝ) + k) / ((r : ℝ) + k + p) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; linarith
    have hR : 0 ≤ Minors.dFac (p : ℤ) r / Minors.dFac (p : ℤ) (r + k) :=
      div_nonneg (Minors.dFac_nat_pos _ _).le (Minors.dFac_nat_pos _ _).le
    have hsq := Minors.dFac_nat_ratio_sq_le_pow p r k
    rw [← ht] at hsq
    have : t ^ k ≤ (t ^ (m + 1)) ^ 2 := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one ht0 ht1 (by omega)
    rw [← ht]
    exact (pow_le_pow_iff_left₀ hR (pow_nonneg ht0 _) two_ne_zero).1 (hsq.trans this)
  have hsum : ∀ M : ℕ, ∑ p ∈ Finset.range M, minorLowerCoeff r (r + k) (p + (H + 1)) ≤
      (1 + ((r : ℝ) + k + H + 1) / m) * (((r : ℝ) + k) / ((r : ℝ) + k + H + 1)) ^ (m + 1) := by
    intro M
    have h := Minors.sum_range_div_add_pow_le (n := r + k + H + 1) (m := m) (by omega) hm1 M
    push_cast at h
    calc ∑ p ∈ Finset.range M, minorLowerCoeff r (r + k) (p + (H + 1))
        ≤ ∑ p ∈ Finset.range M, (((r : ℝ) + k) / ((r : ℝ) + k + H + 1)) ^ (m + 1) *
            (((r : ℝ) + k + H + 1) / ((r : ℝ) + k + H + 1 + p)) ^ (m + 1) := by
          refine Finset.sum_le_sum fun p _ => (hterm _).trans (le_of_eq ?_)
          rw [← mul_pow]
          congr 1
          have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
          have hd1 : (r : ℝ) + k + H + 1 + p ≠ 0 := by positivity
          have hd2 : (r : ℝ) + k + ((p : ℝ) + (H + 1)) ≠ 0 := by positivity
          have hd3 : (r : ℝ) + k + H + 1 ≠ 0 := hN.ne'
          push_cast
          field_simp
          ring
      _ = (((r : ℝ) + k) / ((r : ℝ) + k + H + 1)) ^ (m + 1) *
            ∑ p ∈ Finset.range M, (((r : ℝ) + k + H + 1) / ((r : ℝ) + k + H + 1 + p)) ^ (m + 1) := by
          rw [Finset.mul_sum]
      _ ≤ (((r : ℝ) + k) / ((r : ℝ) + k + H + 1)) ^ (m + 1) * (1 + ((r : ℝ) + k + H + 1) / m) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  rw [hm]
  have e : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  rw [e]
  exact Real.tsum_le_of_sum_range_le (fun p => Minors.minorLowerCoeff_nonneg _ _ _) hsum

end MellinAveraging.Defect.Mean

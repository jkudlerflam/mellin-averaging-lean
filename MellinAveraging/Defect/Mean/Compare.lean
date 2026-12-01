import MellinAveraging.Defect.Mean.Coeff
import MellinAveraging.Defect.Mean.MatrixElement
import MellinAveraging.Defect.Mean.AiryPair

/-!
# The truncated mode sum is the extended-Airy Riemann sum (§6, Finding 10 step 3)

`modeSum_sub_airySum`: for `r = L - k_μ(L)`, cutoff `H = cutoff D L`, step `h = L^{-1/3}`,
`|modeSum β₁ β₂ r L H - airySum t₁ t₂ σ h H| ≤ C (2 + u)^p L^{-1/3}` with `t_i = edgeTime β_i u`,
`σ = sigmaOf μ u`, `u = log₂ L`. Term by term: the coefficients `c_q, d_p` are `e^{-σqh}, e^{-σph}`
up to `O(u³ L^{-1/3})` (`Coeff.lean`, and the rounding in `k_μ(L)`), the matrix elements are
`h · airyElt` up to `O(u^p L^{-1/3}) h` (`MatrixElement.lean`), and there are `O(u² h^{-2})` terms.
-/

open Real
open MellinAveraging.Literature

noncomputable section

namespace MellinAveraging.Defect.Mean

namespace CompareAux

/-- Telescoping one term of the double sum. -/
theorem abs_term_le {c d A B E F G₂ G₁ h ε K : ℝ} (_hc : |c| ≤ 1) (hd : |d| ≤ 1) (hE : |E| ≤ 1)
    (hF : |F| ≤ 1) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hh : 0 ≤ h) (hG₂ : |G₂| ≤ K) (hG₁ : |G₁| ≤ K)
    (h1 : |c - E| ≤ ε) (h2 : |d - F| ≤ ε) (h3 : |A - h * G₂| ≤ h * ε)
    (h4 : |B - h * G₁| ≤ h * ε) :
    |c * d * (A * B) - h ^ 2 * (E * F * (G₂ * G₁))| ≤ h ^ 2 * (ε * (4 * (K + ε + 1) ^ 2)) := by
  have hA : |A| ≤ h * (K + ε) := by
    calc |A| = |(A - h * G₂) + h * G₂| := by ring_nf
      _ ≤ |A - h * G₂| + |h * G₂| := abs_add_le _ _
      _ ≤ h * ε + h * K := by
          rw [abs_mul, abs_of_nonneg hh]
          exact add_le_add h3 (mul_le_mul_of_nonneg_left hG₂ hh)
      _ = h * (K + ε) := by ring
  have hB : |B| ≤ h * (K + ε) := by
    calc |B| = |(B - h * G₁) + h * G₁| := by ring_nf
      _ ≤ |B - h * G₁| + |h * G₁| := abs_add_le _ _
      _ ≤ h * ε + h * K := by
          rw [abs_mul, abs_of_nonneg hh]
          exact add_le_add h4 (mul_le_mul_of_nonneg_left hG₁ hh)
      _ = h * (K + ε) := by ring
  have hX : 0 ≤ h * (K + ε) := by positivity
  have hAB : |A * B| ≤ h ^ 2 * (K + ε) ^ 2 := by
    rw [abs_mul]
    calc |A| * |B| ≤ (h * (K + ε)) * (h * (K + ε)) :=
          mul_le_mul hA hB (abs_nonneg _) hX
      _ = h ^ 2 * (K + ε) ^ 2 := by ring
  have e : c * d * (A * B) - h ^ 2 * (E * F * (G₂ * G₁)) =
      (c - E) * d * (A * B) + E * (d - F) * (A * B) + E * F * ((A - h * G₂) * B) +
        E * F * (h * G₂ * (B - h * G₁)) := by ring
  rw [e]
  have t1 : |(c - E) * d * (A * B)| ≤ ε * (h ^ 2 * (K + ε) ^ 2) := by
    rw [abs_mul, abs_mul]
    calc |c - E| * |d| * |A * B| ≤ ε * 1 * (h ^ 2 * (K + ε) ^ 2) := by
          gcongr
      _ = _ := by ring
  have t2 : |E * (d - F) * (A * B)| ≤ ε * (h ^ 2 * (K + ε) ^ 2) := by
    rw [abs_mul, abs_mul]
    calc |E| * |d - F| * |A * B| ≤ 1 * ε * (h ^ 2 * (K + ε) ^ 2) := by
          gcongr
      _ = _ := by ring
  have t3 : |E * F * ((A - h * G₂) * B)| ≤ (h * ε) * (h * (K + ε)) := by
    rw [abs_mul, abs_mul, abs_mul]
    calc |E| * |F| * (|A - h * G₂| * |B|) ≤ 1 * 1 * ((h * ε) * (h * (K + ε))) := by
          gcongr
      _ = _ := by ring
  have t4 : |E * F * (h * G₂ * (B - h * G₁))| ≤ (h * K) * (h * ε) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hh]
    calc |E| * |F| * (h * |G₂| * |B - h * G₁|) ≤ 1 * 1 * (h * K * (h * ε)) := by
          gcongr
      _ = _ := by ring
  calc _ ≤ |(c - E) * d * (A * B)| + |E * (d - F) * (A * B)| + |E * F * ((A - h * G₂) * B)| +
        |E * F * (h * G₂ * (B - h * G₁))| := by
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
    _ ≤ ε * (h ^ 2 * (K + ε) ^ 2) + ε * (h ^ 2 * (K + ε) ^ 2) + (h * ε) * (h * (K + ε)) +
        (h * K) * (h * ε) := by linarith
    _ ≤ h ^ 2 * (ε * (4 * (K + ε + 1) ^ 2)) := by
        have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
        have : 2 * (K + ε) ^ 2 + (K + ε) + K ≤ 4 * (K + ε + 1) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left this (mul_nonneg hh2 hε)
        nlinarith

/-- `x^{1/3} ≤ 1 + x` and `x^{2/3} ≤ 1 + x` for `x ≥ 0`. -/
theorem rpow_le_one_add {x a : ℝ} (hx : 0 ≤ x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    x ^ a ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h ha0; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h ha1
    rw [Real.rpow_one] at this; linarith

/-- The scale `ℓ = L^{1/3}`. -/
theorem ell_facts {L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) = ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ∧ (L : ℝ) ^ (2 / 3 : ℝ) = ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 2 ∧
      (L : ℝ) ^ (-(1 / 3 : ℝ)) = ((L : ℝ) ^ (1 / 3 : ℝ))⁻¹ ∧ 1 ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine ⟨?_, ?_, Real.rpow_neg hL0 _, Real.one_le_rpow (by exact_mod_cast hL) (by norm_num)⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num

/-- `Kt (edgeTime β u) ≤ e^{β³/3}(1 + 1/β)(2 + u)` for `u ≥ 2`. -/
theorem Kt_edgeTime_le {β u : ℝ} (hβ : 0 < β) (hu : 2 ≤ u) :
    AiryPairAux.Kt (edgeTime β u) ≤ Real.exp (β ^ 3 / 3) * (1 + 1 / β) * (2 + u) := by
  have hu0 : 0 < u := by linarith
  set t := edgeTime β u with ht
  have hw : (2 / u) ^ ((2 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by rw [div_le_one hu0]; linarith) (by norm_num)
  have hw0 : 0 < (2 / u) ^ ((2 : ℝ) / 3) := by positivity
  have ht0 : 0 < t := by rw [ht, edgeTime]; positivity
  have htβ : t ≤ β := by
    rw [ht, edgeTime]; calc β * (2 / u) ^ ((2 : ℝ) / 3) ≤ β * 1 := by gcongr
      _ = β := mul_one β
  have hinv : 1 / t ≤ (1 + u) / β := by
    rw [ht, edgeTime, div_le_div_iff₀ (by positivity) hβ]
    have h1 : (u / 2) ^ ((2 : ℝ) / 3) ≤ 1 + u / 2 := rpow_le_one_add (by positivity)
      (by norm_num) (by norm_num)
    have h2 : (2 / u) ^ ((2 : ℝ) / 3) * (u / 2) ^ ((2 : ℝ) / 3) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      rw [show 2 / u * (u / 2) = 1 by field_simp]; simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hw0.le]
  unfold AiryPairAux.Kt
  have hs : 1 / (2 * √(π * t)) ≤ 1 + 1 / t := by
    have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
    have h1 : √t ≤ √(π * t) := Real.sqrt_le_sqrt (by nlinarith)
    have h2 := AiryPairAux.one_div_sqrt_le ht0
    have h3 : 1 / (2 * √(π * t)) ≤ 1 / √t := by
      apply one_div_le_one_div_of_le (Real.sqrt_pos.2 ht0)
      have : 0 ≤ √(π * t) := Real.sqrt_nonneg _
      linarith
    linarith
  have hexp : Real.exp (t ^ 3 / 3) ≤ Real.exp (β ^ 3 / 3) := by
    apply Real.exp_le_exp.2
    have := pow_le_pow_left₀ ht0.le htβ 3
    linarith
  calc Real.exp (t ^ 3 / 3) / (2 * √(π * t)) = Real.exp (t ^ 3 / 3) * (1 / (2 * √(π * t))) := by
        ring
    _ ≤ Real.exp (β ^ 3 / 3) * (1 + (1 + u) / β) := by
        gcongr
        linarith
    _ ≤ Real.exp (β ^ 3 / 3) * (1 + 1 / β) * (2 + u) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [add_div, one_div, div_eq_mul_inv u]
        have : 0 ≤ β⁻¹ := by positivity
        nlinarith


/-- The factorial-ratio error, in the scale `ℓ = L^{1/3}`. -/
theorem coeff_err {k j R L ℓ w μ D : ℝ} (hk0 : 0 ≤ k) (hj0 : 0 ≤ j) (hℓ : 1 ≤ ℓ) (hw : 1 ≤ w)
    (hμ : 0 < μ) (hD : 0 < D) (hk : k ≤ 2 * μ * w * ℓ ^ 2) (hj : j ≤ (D + 1) * ℓ * w)
    (hR : ℓ ^ 3 / 4 ≤ R) (hL : L = ℓ ^ 3) :
    k * j * (k + j) / (2 * R * L) ≤ 4 * μ * (D + 1) * (2 * μ + D + 1) * w ^ 3 / ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hj' : j ≤ (D + 1) * w * ℓ ^ 2 := by
    have : ℓ ≤ ℓ ^ 2 := by nlinarith
    calc j ≤ (D + 1) * ℓ * w := hj
      _ ≤ (D + 1) * ℓ ^ 2 * w := by gcongr
      _ = _ := by ring
  have hkj : k + j ≤ (2 * μ + D + 1) * w * ℓ ^ 2 := by nlinarith
  have hnum : k * j * (k + j) ≤ (2 * μ * w * ℓ ^ 2) * ((D + 1) * ℓ * w) *
      ((2 * μ + D + 1) * w * ℓ ^ 2) := by
    apply mul_le_mul (mul_le_mul hk hj hj0 (by positivity)) hkj (by positivity) (by positivity)
  have hden : 2 * (ℓ ^ 3 / 4) * ℓ ^ 3 ≤ 2 * R * L := by
    rw [hL]; gcongr
  calc k * j * (k + j) / (2 * R * L)
      ≤ (2 * μ * w * ℓ ^ 2) * ((D + 1) * ℓ * w) * ((2 * μ + D + 1) * w * ℓ ^ 2) /
          (2 * (ℓ ^ 3 / 4) * ℓ ^ 3) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 4 * μ * (D + 1) * (2 * μ + D + 1) * w ^ 3 / ℓ := by
        field_simp

/-- The rounding error of `k_μ(L)`. -/
theorem floor_err {k j σ ℓ L h w D : ℝ} (hk : k ≤ 2 * σ * ℓ ^ 2) (hk' : 2 * σ * ℓ ^ 2 - 1 < k)
    (hj0 : 0 ≤ j) (hj : j ≤ (D + 1) * ℓ * w) (hL : L = ℓ ^ 3) (hh : h = ℓ⁻¹) (hℓ : 1 ≤ ℓ)
    (hD : 0 < D) (hw : 0 ≤ w) :
    |k * j / (2 * L) - σ * (j * h)| ≤ (D + 1) * w / ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  have e : k * j / (2 * L) - σ * (j * h) = j * (k - 2 * σ * ℓ ^ 2) / (2 * ℓ ^ 3) := by
    rw [hL, hh]; field_simp
  rw [e, abs_div, abs_mul, abs_of_nonneg hj0, abs_of_pos (by positivity : (0 : ℝ) < 2 * ℓ ^ 3)]
  have h1 : |k - 2 * σ * ℓ ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc j * |k - 2 * σ * ℓ ^ 2| / (2 * ℓ ^ 3) ≤ ((D + 1) * ℓ * w) * 1 / (2 * ℓ ^ 3) := by
        gcongr
    _ ≤ (D + 1) * w / ℓ := by
        rw [div_le_div_iff₀ (by positivity) hℓ0]
        have : 0 ≤ (D + 1) * w * ℓ ^ 2 := by positivity
        nlinarith [mul_nonneg this (by nlinarith : (0 : ℝ) ≤ 2 * ℓ ^ 2 - 1)]

/-- One term of `modeSum - airySum`, from the coefficient and matrix-element errors. -/
theorem term_le {c d A B σ q p h t₁ t₂ ε K : ℝ} (hc : |c| ≤ 1) (hd : |d| ≤ 1) (hσ : 0 ≤ σ)
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hh : 0 ≤ h) (hε : 0 ≤ ε) (hK0 : 0 ≤ K) (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) (hK₁ : AiryPairAux.Kt t₁ ≤ K) (hK₂ : AiryPairAux.Kt t₂ ≤ K)
    (hce : |c - Real.exp (-(σ * (q * h)))| ≤ ε) (hde : |d - Real.exp (-(σ * (p * h)))| ≤ ε)
    (hA : |A - h * airyElt t₂ (q * h) (-(p * h))| ≤ h * ε)
    (hB : |B - h * airyElt t₁ (q * h) (-(p * h))| ≤ h * ε) :
    |c * d * (A * B) - h ^ 2 * pairDensity t₁ t₂ σ (q * h) (-(p * h))| ≤
      h ^ 2 * (ε * (4 * (K + ε + 1) ^ 2)) := by
  have hE1 : |Real.exp (-(σ * (q * h)))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_one_iff.2
    have : 0 ≤ σ * (q * h) := by positivity
    linarith
  have hF1 : |Real.exp (-(σ * (p * h)))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_one_iff.2
    have : 0 ≤ σ * (p * h) := by positivity
    linarith
  have hqh : 0 ≤ q * h := by positivity
  have hph : -(p * h) ≤ 0 := by have : 0 ≤ p * h := by positivity
                                linarith
  have hG₂ : |airyElt t₂ (q * h) (-(p * h))| ≤ K := by
    rw [abs_of_nonneg (AiryPairAux.airyElt_nonneg _ _ _)]
    exact (AiryPairAux.airyElt_le_Kt ht₂ hqh hph).trans hK₂
  have hG₁ : |airyElt t₁ (q * h) (-(p * h))| ≤ K := by
    rw [abs_of_nonneg (AiryPairAux.airyElt_nonneg _ _ _)]
    exact (AiryPairAux.airyElt_le_Kt ht₁ hqh hph).trans hK₁
  have key := abs_term_le hc hd hE1 hF1 hε hK0 hh hG₂ hG₁ hce hde hA hB
  have hpd : pairDensity t₁ t₂ σ (q * h) (-(p * h)) = Real.exp (-(σ * (q * h))) *
      Real.exp (-(σ * (p * h))) * (airyElt t₂ (q * h) (-(p * h)) * airyElt t₁ (q * h) (-(p * h))) := by
    unfold pairDensity
    rw [← Real.exp_add]; congr 2; ring
  rw [hpd]
  exact key

/-- The total coefficient error `|c - e^{-σ j h}|`. -/
theorem coef_total {c k j R L ℓ w μ D σ h ε : ℝ} (hk0 : 0 ≤ k) (hj0 : 0 ≤ j) (hℓ : 1 ≤ ℓ)
    (hw : 1 ≤ w) (hμ : 0 < μ) (hD : 0 < D) (hσ : 0 ≤ σ) (hh : h = ℓ⁻¹) (hL : L = ℓ ^ 3)
    (hk : k ≤ 2 * μ * w * ℓ ^ 2) (hkσ : k ≤ 2 * σ * ℓ ^ 2) (hkσ' : 2 * σ * ℓ ^ 2 - 1 < k)
    (hj : j ≤ (D + 1) * ℓ * w) (hR : ℓ ^ 3 / 4 ≤ R)
    (hc : |c - Real.exp (-(k * j / (2 * L)))| ≤ k * j * (k + j) / (2 * R * L))
    (hε : 4 * μ * (D + 1) * (2 * μ + D + 1) * w ^ 3 / ℓ + (D + 1) * w / ℓ ≤ ε) :
    |c - Real.exp (-(σ * (j * h)))| ≤ ε := by
  have hℓ0 : 0 < ℓ := by linarith
  have h2 : k * j * (k + j) / (2 * R * L) ≤ 4 * μ * (D + 1) * (2 * μ + D + 1) * w ^ 3 / ℓ :=
    coeff_err hk0 hj0 hℓ hw hμ hD hk hj hR hL
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have h3 := abs_exp_neg_sub_exp_neg_le (x := k * j / (2 * L)) (y := σ * (j * h))
    (by positivity) (by positivity)
  have h4 := floor_err (j := j) (h := h) (D := D) (w := w) hkσ hkσ' hj0 hj hL hh hℓ hD
    (by linarith)
  calc |c - Real.exp (-(σ * (j * h)))|
      ≤ |c - Real.exp (-(k * j / (2 * L)))| +
        |Real.exp (-(k * j / (2 * L))) - Real.exp (-(σ * (j * h)))| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (hc.trans h2) (h3.trans h4)
    _ ≤ ε := hε

/-- One term of `modeSum - airySum`. -/
def termDiff (β₁ β₂ : ℝ) (r L : ℕ) (t₁ t₂ σ h : ℝ) (q p : ℕ) : ℝ :=
  minorUpperCoeff r L q * minorLowerCoeff r L p *
      (modeElt r (EdgeBounds.paperTau β₂ r) (r - q) (r + p) *
        modeElt L (EdgeBounds.paperTau β₁ L) (L - q) (L + p)) -
    h ^ 2 * pairDensity t₁ t₂ σ (q * h) (-(p * h))

theorem modeSum_sub_airySum_eq (β₁ β₂ : ℝ) (r L H : ℕ) (t₁ t₂ σ h : ℝ) :
    modeSum β₁ β₂ r L H - airySum t₁ t₂ σ h H =
      ∑ q ∈ Finset.Icc 1 H, ∑ p ∈ Finset.range (H + 1), termDiff β₁ β₂ r L t₁ t₂ σ h q p := by
  unfold modeSum airySum termDiff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_sub_distrib]

theorem abs_sum_sum_le {f : ℕ → ℕ → ℝ} {B : ℝ} {H : ℕ}
    (hf : ∀ q ∈ Finset.Icc 1 H, ∀ p ∈ Finset.range (H + 1), |f q p| ≤ B) :
    |∑ q ∈ Finset.Icc 1 H, ∑ p ∈ Finset.range (H + 1), f q p| ≤ (H : ℝ) * ((H : ℝ) + 1) * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ q ∈ Finset.Icc 1 H, |∑ p ∈ Finset.range (H + 1), f q p| ≤ ((H : ℝ) + 1) * B := by
    intro q hq
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p hp => hf q hq p hp).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; ring

end CompareAux

open CompareAux

set_option maxHeartbeats 2000000 in
/-- **The mode sum is the extended-Airy Riemann sum**, at rate `L^{-1/3}`. -/
theorem modeSum_sub_airySum (hO : OlverUniformEdge) {β₁ β₂ μ D : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hμ : 0 < μ) (hD : 0 < D) :
    ∃ C : ℝ, ∃ p : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      |modeSum β₁ β₂ (L - PlateauDefect.kMu μ L) L (cutoff D L) -
          airySum (edgeTime β₁ (Real.logb 2 L)) (edgeTime β₂ (Real.logb 2 L))
            (sigmaOf μ (Real.logb 2 L)) ((L : ℝ) ^ (-(1 / 3 : ℝ))) (cutoff D L)| ≤
        C * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨C₂, p₂, L₂, hME₂⟩ := modeElt_sub_airyElt hO hβ₂ (D := D + 1) (by linarith)
  obtain ⟨C₁, p₁, L₁, hME₁⟩ := modeElt_sub_airyElt hO hβ₁ (D := D + 1) (by linarith)
  obtain ⟨L₃, hL₃⟩ := Filter.eventually_atTop.1 (PlateauDefect.eventually_two_kMu_le hμ.le)
  obtain ⟨L₄, hL₄⟩ := ThermalMoments.polylog_window (K := 4 * (D + 1)) (by positivity)
    (δ := 2 / 3) (by norm_num)
  set cc := 4 * μ * (D + 1) * (2 * μ + D + 1) + (D + 1) with hcc
  set ε₀ := cc + |C₁| + |C₂| * (1 + 2 * μ) with hε₀
  set P := p₁ + p₂ + 3 with hP
  set cK := Real.exp (β₁ ^ 3 / 3) * (1 + 1 / β₁) + Real.exp (β₂ ^ 3 / 3) * (1 + 1 / β₂)
    with hcK
  have hcc0 : 0 ≤ cc := by positivity
  have hε₀0 : 0 ≤ ε₀ := by positivity
  have hcK0 : 0 ≤ cK := by positivity
  refine ⟨(D + 1) * (D + 2) * (4 * ε₀ * (cK + ε₀ + 1) ^ 2), 3 * P + 2,
    max (max L₁ L₂) (max (max L₃ L₄) 16), fun L hL => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL3 : L₃ ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL4 : L₄ ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL16 : 16 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLR : (16 : ℝ) ≤ L := by exact_mod_cast hL16
  -- scales
  set u := Real.logb 2 L with hu
  have hu4 : 4 ≤ u := by
    rw [hu, Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; norm_num; linarith
  set w := 2 + u with hw
  have hw1 : 1 ≤ w := by linarith
  have huw : u ≤ w := by linarith
  obtain ⟨hLℓ, hL23, hhℓ, hℓ1⟩ := ell_facts (L := L) (by omega)
  set ℓ := (L : ℝ) ^ (1 / 3 : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  set h := (L : ℝ) ^ (-(1 / 3 : ℝ)) with hh
  have hh0 : 0 ≤ h := by rw [hhℓ]; positivity
  -- the separation
  set k := PlateauDefect.kMu μ L with hk
  have hk2 : 2 * k ≤ L := hL₃ L hL3
  have hkL : k ≤ L := by omega
  set σ := sigmaOf μ u with hσ
  set s := (u / 2) ^ ((1 : ℝ) / 3) with hs
  have hs0 : 0 ≤ s := by positivity
  have hσs : σ = μ * s := rfl
  have hsw : s ≤ w := (rpow_le_one_add (by positivity) (by norm_num) (by norm_num)).trans
    (by linarith)
  have hσ0 : 0 ≤ σ := by rw [hσs]; positivity
  have hσw : σ ≤ μ * w := by rw [hσs]; exact mul_le_mul_of_nonneg_left hsw hμ.le
  have hkx : (PlateauDefect.kMu μ L : ℝ) = ⌊2 * σ * ℓ ^ 2⌋₊ := by
    rw [PlateauDefect.kMu, PlateauDefect.uRank, ← hL23, hσs]
    congr 2; ring
  have hk_le : (k : ℝ) ≤ 2 * σ * ℓ ^ 2 := by rw [hkx]; exact Nat.floor_le (by positivity)
  have hk_ge : 2 * σ * ℓ ^ 2 - 1 < k := by rw [hkx]; linarith [Nat.lt_floor_add_one (2 * σ * ℓ ^ 2)]
  have hk_le' : (k : ℝ) ≤ 2 * μ * w * ℓ ^ 2 := by
    calc (k : ℝ) ≤ 2 * σ * ℓ ^ 2 := hk_le
      _ ≤ 2 * (μ * w) * ℓ ^ 2 := by gcongr
      _ = _ := by ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- the cutoff
  set H := cutoff D L with hH
  have hHlt : (H : ℝ) < D * ℓ * u + 1 := by
    rw [hH, cutoff]; exact Nat.ceil_lt_add_one (by positivity)
  have hHQ : (H : ℝ) ≤ (D + 1) * ℓ * w := by
    have : D * ℓ * u + 1 ≤ (D + 1) * ℓ * w := by
      have a := mul_le_mul_of_nonneg_left huw (by positivity : (0 : ℝ) ≤ D * ℓ)
      have b : 1 ≤ ℓ * w := one_le_mul_of_one_le_of_one_le hℓ1 hw1
      have e : (D + 1) * ℓ * w = D * ℓ * w + ℓ * w := by ring
      linarith
    linarith
  have hpoly := hL₄ L hL4
  rw [hL23, ← hu, ← hw] at hpoly
  have hwpoly : 4 * (D + 1) * w ≤ ℓ ^ 2 := by
    have hww : w ≤ w ^ 2 := le_self_pow₀ hw1 two_ne_zero
    have := mul_le_mul_of_nonneg_left hww (by positivity : (0 : ℝ) ≤ 4 * (D + 1))
    linarith
  have hQℓ : (D + 1) * ℓ * w ≤ ℓ ^ 3 / 4 := by
    have h := mul_le_mul_of_nonneg_left hwpoly hℓ0.le
    have e1 : ℓ * (4 * (D + 1) * w) = 4 * ((D + 1) * ℓ * w) := by ring
    have e2 : ℓ * ℓ ^ 2 = ℓ ^ 3 := by ring
    linarith
  -- the smaller rank
  set r := L - k with hr
  have hrR : (r : ℝ) = L - k := by rw [hr, Nat.cast_sub hkL]
  have hk2R : 2 * (k : ℝ) ≤ L := by exact_mod_cast hk2
  have hrL2 : ℓ ^ 3 / 2 ≤ (r : ℝ) := by rw [hrR, ← hLℓ]; linarith
  have hrk : (r : ℝ) + k = L := by rw [hrR]; ring
  have hHr : H ≤ r := by
    have : (H : ℝ) ≤ r := by linarith
    exact_mod_cast this
  -- the uniform error `ε`
  set ε := ε₀ * w ^ P / ℓ with hε
  have hwP : 1 ≤ w ^ P := one_le_pow₀ hw1
  have hε0 : 0 ≤ ε := by positivity
  have hwle : ∀ a : ℕ, a ≤ P → w ^ a ≤ w ^ P := fun a ha => pow_le_pow_right₀ hw1 ha
  -- the Airy bound `K`
  set K := cK * w with hK
  have hK0 : 0 ≤ K := by positivity
  set t₁ := edgeTime β₁ u with ht₁
  set t₂ := edgeTime β₂ u with ht₂
  have ht₁0 : 0 < t₁ := by rw [ht₁, edgeTime]; have : 0 < u := by linarith
                           positivity
  have ht₂0 : 0 < t₂ := by rw [ht₂, edgeTime]; have : 0 < u := by linarith
                           positivity
  have hKt₁ : AiryPairAux.Kt t₁ ≤ K := (Kt_edgeTime_le hβ₁ (by linarith)).trans (by
    rw [hK, hcK, add_mul]; have := (Real.exp_pos (β₂ ^ 3 / 3)).le
    have : 0 ≤ Real.exp (β₂ ^ 3 / 3) * (1 + 1 / β₂) * w := by positivity
    linarith)
  have hKt₂ : AiryPairAux.Kt t₂ ≤ K := (Kt_edgeTime_le hβ₂ (by linarith)).trans (by
    rw [hK, hcK, add_mul]
    have : 0 ≤ Real.exp (β₁ ^ 3 / 3) * (1 + 1 / β₁) * w := by positivity
    linarith)
  -- the uniform errors
  have hcoef : 4 * μ * (D + 1) * (2 * μ + D + 1) * w ^ 3 / ℓ + (D + 1) * w / ℓ ≤ ε := by
    rw [hε, ← add_div]
    apply div_le_div_of_nonneg_right _ hℓ0.le
    have h3 : w ^ 3 ≤ w ^ P := hwle 3 (by omega)
    have hw3 : w ≤ w ^ P := (le_self_pow₀ hw1 (by omega : P ≠ 0))
    have hcε : cc ≤ ε₀ := by
      rw [hε₀]; have := abs_nonneg C₁
      have : 0 ≤ |C₂| * (1 + 2 * μ) := mul_nonneg (abs_nonneg C₂) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right hcε (by positivity : (0 : ℝ) ≤ w ^ P)
    have h4 : 4 * μ * (D + 1) * (2 * μ + D + 1) * w ^ 3 ≤
        4 * μ * (D + 1) * (2 * μ + D + 1) * w ^ P := by gcongr
    have h5 : (D + 1) * w ≤ (D + 1) * w ^ P := by gcongr
    rw [hcc] at this
    have e : (4 * μ * (D + 1) * (2 * μ + D + 1) + (D + 1)) * w ^ P =
        4 * μ * (D + 1) * (2 * μ + D + 1) * w ^ P + (D + 1) * w ^ P := by ring
    linarith
  have hkLℓ : (k : ℝ) / L ≤ 2 * μ * w / ℓ := by
    rw [div_le_div_iff₀ (by linarith) hℓ0, hLℓ]
    have a := mul_le_mul_of_nonneg_right hk_le' hℓ0.le
    have e : 2 * μ * w * ℓ ^ 2 * ℓ = 2 * μ * w * ℓ ^ 3 := by ring
    linarith
  have hAerr : C₂ * w ^ p₂ * (h + (k : ℝ) / L) ≤ ε := by
    rw [hhℓ, hε]
    have e1 : C₂ * w ^ p₂ * (ℓ⁻¹ + (k : ℝ) / L) ≤ |C₂| * w ^ p₂ * (ℓ⁻¹ + 2 * μ * w / ℓ) := by
      have : 0 ≤ ℓ⁻¹ + (k : ℝ) / L := by positivity
      calc C₂ * w ^ p₂ * (ℓ⁻¹ + (k : ℝ) / L) ≤ |C₂| * w ^ p₂ * (ℓ⁻¹ + (k : ℝ) / L) := by
            gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr
    refine e1.trans ?_
    have e2 : |C₂| * w ^ p₂ * (ℓ⁻¹ + 2 * μ * w / ℓ) =
        |C₂| * (w ^ p₂ + 2 * μ * w ^ (p₂ + 1)) / ℓ := by
      rw [pow_succ]; field_simp
    rw [e2]
    apply div_le_div_of_nonneg_right _ hℓ0.le
    have h2 : w ^ (p₂ + 1) ≤ w ^ P := hwle _ (by omega)
    have h1 : w ^ p₂ ≤ w ^ P := hwle _ (by omega)
    have hC₂ := abs_nonneg C₂
    have h3' : w ^ p₂ + 2 * μ * w ^ (p₂ + 1) ≤ (1 + 2 * μ) * w ^ P := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * μ)
      have e : (1 + 2 * μ) * w ^ P = w ^ P + 2 * μ * w ^ P := by ring
      linarith
    have h3 : |C₂| * (w ^ p₂ + 2 * μ * w ^ (p₂ + 1)) ≤ |C₂| * (1 + 2 * μ) * w ^ P := by
      have := mul_le_mul_of_nonneg_left h3' hC₂
      have e : |C₂| * ((1 + 2 * μ) * w ^ P) = |C₂| * (1 + 2 * μ) * w ^ P := by ring
      linarith
    have h4 : |C₂| * (1 + 2 * μ) * w ^ P ≤ ε₀ * w ^ P := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hε₀]; have := abs_nonneg C₁; linarith
    linarith
  have hBerr : C₁ * w ^ p₁ * h ≤ ε := by
    rw [hhℓ, hε]
    have e1 : C₁ * w ^ p₁ * ℓ⁻¹ ≤ |C₁| * w ^ P / ℓ := by
      rw [div_eq_mul_inv]
      gcongr
      · exact le_abs_self _
      · omega
    refine e1.trans (div_le_div_of_nonneg_right ?_ hℓ0.le)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hε₀]
    have : 0 ≤ |C₂| * (1 + 2 * μ) := mul_nonneg (abs_nonneg C₂) (by positivity)
    linarith
  -- one term
  have hterm : ∀ q ∈ Finset.Icc 1 H, ∀ p ∈ Finset.range (H + 1),
      |termDiff β₁ β₂ r L t₁ t₂ σ h q p| ≤ h ^ 2 * (ε * (4 * (K + ε + 1) ^ 2)) := by
    intro q hq p hp
    unfold termDiff
    rw [Finset.mem_Icc] at hq
    rw [Finset.mem_range] at hp
    have hq1 := hq.1
    have hqH : (q : ℝ) ≤ H := by exact_mod_cast hq.2
    have hpH : (p : ℝ) ≤ H := by exact_mod_cast (by omega : p ≤ H)
    have hqr : q ≤ r := le_trans hq.2 hHr
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hqQ : (q : ℝ) ≤ (D + 1) * ℓ * w := hqH.trans hHQ
    have hpQ : (p : ℝ) ≤ (D + 1) * ℓ * w := hpH.trans hHQ
    have hLrk : r + k = L := by omega
    -- coefficients
    have hc1 : |minorUpperCoeff r L q| ≤ 1 := by
      have h1 := minorUpperCoeff_le_one (r := r) (k := k) hqr
      rw [hLrk] at h1
      rw [abs_of_nonneg (Minors.minorUpperCoeff_nonneg _ _ _)]; exact h1
    have hd1 : |minorLowerCoeff r L p| ≤ 1 := by
      have h1 := minorLowerCoeff_le_one r k p
      rw [hLrk] at h1
      rw [abs_of_nonneg (Minors.minorLowerCoeff_nonneg _ _ _)]; exact h1
    have hc_err : |minorUpperCoeff r L q - Real.exp (-(σ * (q * h)))| ≤ ε := by
      have h1 := abs_minorUpperCoeff_sub_exp_le (k := k) hq1 hqr
      rw [hLrk, hrk] at h1
      exact coef_total hk0 hq0 hℓ1 hw1 hμ hD hσ0 hhℓ hLℓ hk_le' hk_le hk_ge hqQ
        (by linarith) h1 hcoef
    have hd_err : |minorLowerCoeff r L p - Real.exp (-(σ * (p * h)))| ≤ ε := by
      have h1 := abs_minorLowerCoeff_sub_exp_le r k p
      rw [hLrk, hrk] at h1
      exact coef_total hk0 hp0 hℓ1 hw1 hμ hD hσ0 hhℓ hLℓ hk_le' hk_le hk_ge hpQ
        (by linarith) h1 hcoef
    -- matrix elements
    have hqD : (q : ℝ) ≤ (D + 1) * (L : ℝ) ^ (1 / 3 : ℝ) * (2 + Real.logb 2 L) := by
      rw [← hℓ, ← hu, ← hw]; exact hqQ
    have hpD : (p : ℝ) ≤ (D + 1) * (L : ℝ) ^ (1 / 3 : ℝ) * (2 + Real.logb 2 L) := by
      rw [← hℓ, ← hu, ← hw]; exact hpQ
    have hA := hME₂ L hL2 r (Nat.sub_le _ _) (by omega) q p hq1 hqD hpD
    have hB := hME₁ L hL1 L le_rfl (by simp) q p hq1 hqD hpD
    have hLr : L - r = k := by omega
    rw [hLr, ← hu, ← hw, ← hh] at hA
    rw [Nat.sub_self, ← hu, ← hw, ← hh] at hB
    have hA' : |modeElt r (EdgeBounds.paperTau β₂ r) (r - q) (r + p) -
        h * airyElt t₂ (q * h) (-(p * h))| ≤ h * ε := by
      refine hA.trans ?_
      rw [mul_comm h ε]
      exact mul_le_mul_of_nonneg_right (hAerr) hh0
    have hB' : |modeElt L (EdgeBounds.paperTau β₁ L) (L - q) (L + p) -
        h * airyElt t₁ (q * h) (-(p * h))| ≤ h * ε := by
      refine hB.trans ?_
      rw [mul_comm h ε]
      simp only [Nat.cast_zero, zero_div, add_zero]
      exact mul_le_mul_of_nonneg_right (hBerr) hh0
    exact term_le hc1 hd1 hσ0 hq0 hp0 hh0 hε0 hK0 ht₁0 ht₂0 hKt₁ hKt₂ hc_err hd_err hA' hB'
  -- summing (forget the definitions of the abbreviations)
  clear_value ε K t₁ t₂ σ h H r k s ℓ w u P cK ε₀ cc
  rw [modeSum_sub_airySum_eq]
  have hbound := abs_sum_sum_le hterm
  refine hbound.trans ?_
  -- bookkeeping
  have hHh : (H : ℝ) * h ≤ (D + 1) * w := by
    rw [hhℓ]
    have a : (H : ℝ) * ℓ⁻¹ ≤ (D * ℓ * u + 1) * ℓ⁻¹ := by gcongr
    have e : (D * ℓ * u + 1) * ℓ⁻¹ = D * u + ℓ⁻¹ := by field_simp
    have hinv : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ1
    have hDu : D * u ≤ D * w := mul_le_mul_of_nonneg_left huw hD.le
    have e2 : (D + 1) * w = D * w + w := by ring
    linarith
  have hH1h : ((H : ℝ) + 1) * h ≤ (D + 2) * w := by
    have : h ≤ 1 := by rw [hhℓ]; exact inv_le_one_of_one_le₀ hℓ1
    have e : ((H : ℝ) + 1) * h = (H : ℝ) * h + h := by ring
    have e2 : (D + 2) * w = (D + 1) * w + w := by ring
    linarith
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hεw : ε ≤ ε₀ * w ^ P := by
    rw [hε]; exact div_le_self (by positivity) hℓ1
  have hKε : K + ε + 1 ≤ (cK + ε₀ + 1) * w ^ P := by
    have h1 : K ≤ cK * w ^ P := by
      rw [hK]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ hw1 (by omega)) hcK0
    have e : (cK + ε₀ + 1) * w ^ P = cK * w ^ P + ε₀ * w ^ P + w ^ P := by ring
    linarith
  have hfinal : (H : ℝ) * ((H : ℝ) + 1) * (h ^ 2 * (ε * (4 * (K + ε + 1) ^ 2))) ≤
      ((D + 1) * w) * ((D + 2) * w) * (ε * (4 * ((cK + ε₀ + 1) * w ^ P) ^ 2)) := by
    have e : (H : ℝ) * ((H : ℝ) + 1) * (h ^ 2 * (ε * (4 * (K + ε + 1) ^ 2))) =
        ((H : ℝ) * h) * (((H : ℝ) + 1) * h) * (ε * (4 * (K + ε + 1) ^ 2)) := by ring
    rw [e]
    apply mul_le_mul (mul_le_mul hHh hH1h (by positivity) (by positivity)) _ (by positivity)
      (by positivity)
    apply mul_le_mul_of_nonneg_left _ hε0
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (by positivity) hKε 2
  refine hfinal.trans (le_of_eq ?_)
  have e1 : ε = ε₀ * w ^ P * h := by rw [hε, hhℓ, div_eq_mul_inv]
  have e2 : w ^ (3 * P + 2) = w ^ 2 * (w ^ P) ^ 3 := by
    rw [pow_add, pow_mul, mul_comm, ← pow_mul, ← pow_mul, mul_comm P 3]
  rw [e1, e2]
  ring

end MellinAveraging.Defect.Mean

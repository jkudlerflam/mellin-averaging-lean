import Mathlib
import MellinAveraging.TridiagDE.Inputs
import MellinAveraging.WhiteNoiseLimit.CornerWick

/-!
# Uniform phases versus the Gaussian model for the site + bond depth vectors

The reference depth vector of the corner with site and bond noise at independent uniform phases,
`refValDE k Lr D θ` (`TridiagDE.Model`), against its Gaussian model `refValDEG k Lr D g` (same
covariance). Every slot `i` of the depth vector is a cosine sum
`c_i Σ_p α^{(i)}_p cos(ω_p y_i + θ_p)` with a slot-dependent amplitude vector
`α^{(i)} ∈ {ampV, ampW}` (`slotAmp`), prefactor `c_i ∈ {prefS, prefB}` (`slotPref`) and position
`y_i ∈ {posS, posB}` (`slotPos`).

* `crossCov`, `crossWick`, **`V0_moment_sub_crossWick_le`**: the comparison of
  `PhaseWick.Process` (`V0_moment_sub_gaussWick_le`) for factor-dependent amplitude vectors
  `α_r`, all dominated by one vector `|α_r(p)| ≤ |β_p|`:
  `|⟨Π_r Σ_p α_r(p) cos(ω_p y_r + θ_p)⟩_θ - Σ_π Π_{pairs} C_{α_r α_s}(y_r, y_s)|
    ≤ C(n/2, 2) · #matchings(n) · (A/2) · (Σ_p β_p²/2)^{n/2-1}`, `A ≥ max_p β_p²`
  (`norm_phaseSum_sub_wick_le_of_le`: the collision bound with a factor-independent majorant);
* `cov_refMDE`, `matchSum_cov_refMDE`: the model covariance is `c_a c_b C_{α^{(a)} α^{(b)}}`;
* **`abs_phase_sub_gauss_monomial_DE`**, **`abs_phase_sub_gauss_sitePoly_DE`**,
  **`abs_phase_sub_gauss_sitePoly_sq_DE`**: one monomial, a site polynomial and its square,
  with the collision error `wickErrDE` (majorant `β = ampDE`);
* **`ampDE_sq_le`**, **`wickErrDE_le`**: the paper's setting (`Ω = 2^k`, `Q = 2^{(8k)²}`,
  `2D + 2 < Lr`): `wickErrDE ≤ 3^j j² j! (2^k(2+45k²)) 2^{-(8k)²} (6·2^k(2+45k²))^j`.
-/

open Finset MeasureTheory

noncomputable section

namespace MellinAveraging.TridiagDE

open MellinAveraging.QuasiRandom MellinAveraging.PhaseWick

/-! ### Cosine sums with factor-dependent amplitudes -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cross covariance `C_{αβ}(y, y') = Σ_p α_p β_p cos(ω_p (y - y'))/2` of two cosine sums with
the same frequencies and phases. -/
def crossCov (α β ω : ι → ℝ) (y y' : ℝ) : ℝ := ∑ p, α p * β p * Real.cos (ω p * (y - y')) / 2

/-- The Gaussian (Wick) value of `E[Π_r V_r(y_r)]`, `V_r` the cosine sum with amplitudes `α_r`. -/
def crossWick {n : ℕ} (α : Fin n → ι → ℝ) (ω : ι → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ π ∈ matchings n, ∏ r ∈ firsts π, crossCov (α r) (α (π r)) ω (y r) (y (π r))

omit [DecidableEq ι] in
lemma pairCov_vW_cross (α β ω : ι → ℝ) (y y' : ℝ) :
    pairCov (vW α ω y) (vW β ω y') = (crossCov α β ω y y' : ℂ) := by
  simp only [pairCov, vW, crossCov, flipAtom_fst, flipAtom_snd]
  rw [Fintype.sum_prod_type, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  dsimp only
  have e : ∀ b : Bool,
      ((α p / 2 : ℝ) : ℂ) * Complex.exp ((sgn b : ℂ) * Complex.I * ((ω p * y : ℝ) : ℂ)) *
        (((β p / 2 : ℝ) : ℂ) * Complex.exp ((sgn (!b) : ℂ) * Complex.I * ((ω p * y' : ℝ) : ℂ))) =
      ((α p * β p / 4 : ℝ) : ℂ) *
        Complex.exp ((sgn b : ℂ) * Complex.I * ((ω p * y - ω p * y' : ℝ) : ℂ)) := by
    intro b
    rw [mul_mul_mul_comm, exp_sgn_mul_exp_sgn_not]
    push_cast
    ring
  rw [e true, e false, ← mul_add, exp_sgn_true_add_false,
    show ω p * (y - y') = ω p * y - ω p * y' by ring]
  push_cast
  ring

/-- **Phase sum vs. Wick sum with a factor-independent majorant**: if `‖w_r(a)‖ ≤ g(a)` for all
factors `r` and each label carries at most the fraction `ρ` of `pairCov g g`, then
`‖phaseSum w - wick w‖ ≤ C(n/2, 2) ρ wick g`. -/
theorem norm_phaseSum_sub_wick_le_of_le {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (w : Fin n → Λ × Bool → ℂ) (g : Λ × Bool → ℝ) (hg : ∀ r a, ‖w r a‖ ≤ g a) (ρ : ℝ)
    (hH : ∀ l, ∑ b, g (l, b) * g (l, !b) ≤ ρ * pairCov g g) :
    ‖phaseSum w - wick w‖ ≤ ((n / 2).choose 2 : ℝ) * ρ * wick (fun _ : Fin n => g) := by
  rw [norm_sub_rev, wick_sub_phaseSum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_collision_numMatch_le (fun _ : Fin n => g)
    (fun r a => (norm_nonneg _).trans (hg r a)) ρ (fun _ _ l => hH l))
  refine sum_le_sum fun c _ => ?_
  rw [norm_mul]
  have hwt : ‖wt w c‖ ≤ wt (fun _ : Fin n => g) c := by
    rw [wt, norm_prod]
    exact prod_le_prod₀ (fun r _ => norm_nonneg _) fun r _ => hg r (c r)
  have hnm : ‖((numMatch c : ℂ) - if Balanced c then 1 else 0)‖ ≤ (numMatch c : ℝ) := by
    split_ifs with hb
    · have h1' : (1 : ℝ) ≤ numMatch c := by exact_mod_cast one_le_numMatch hb
      rw [show ((numMatch c : ℂ) - 1) = (((numMatch c : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    · rw [numMatch_eq_zero hb]; simp
  exact mul_le_mul hnm hwt (norm_nonneg _) (Nat.cast_nonneg _)

/-- **Uniform phases vs. the Gaussian model for cosine sums with factor-dependent amplitudes.**
If `|α_r(p)| ≤ |β_p|` for all `r, p` and `β_p² ≤ A`, then for all `y_1, …, y_n`,
`|⟨Π_r V0_{α_r}(y_r)⟩_θ - Σ_π Π_{pairs} C_{α_r α_{π r}}(y_r, y_{π r})|
  ≤ C(n/2, 2) · #matchings(n) · (A/2) · (Σ_p β_p²/2)^{n/2 - 1}`. -/
theorem V0_moment_sub_crossWick_le {n : ℕ} (α : Fin n → ι → ℝ) (ω β : ι → ℝ)
    (hαβ : ∀ r p, |α r p| ≤ |β p|) (A : ℝ) (hA : ∀ p, β p ^ 2 ≤ A) (y : Fin n → ℝ) :
    |(∫ θ, ∏ r, V0 (α r) ω θ (y r) ∂phaseAvg ι) - crossWick α ω y| ≤
      ((n / 2).choose 2 : ℝ) * #(matchings n) * (A / 2) * (∑ p, β p ^ 2 / 2) ^ (n / 2 - 1) := by
  set V := ∑ p, β p ^ 2 / 2 with hV
  have hVnn : 0 ≤ V := sum_nonneg fun p _ => by positivity
  set w : Fin n → ι × Bool → ℂ := fun r => vW (α r) ω (y r) with hw
  set g : ι × Bool → ℝ := fun a => ‖vW β ω 0 a‖ with hgdef
  have hM : ((∫ θ, ∏ r, V0 (α r) ω θ (y r) ∂phaseAvg ι : ℝ) : ℂ) =
      ∫ θ, ∏ r, factor (w r) θ ∂phaseAvg ι := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [hw, Complex.ofReal_prod, factor_vW]
  have hG : wick w = ((crossWick α ω y : ℝ) : ℂ) := by
    simp only [wick, hw, pairCov_vW_cross, crossWick, Complex.ofReal_sum, Complex.ofReal_prod]
  have hgV : pairCov g g = V := by
    simp only [hgdef]
    rw [pairCov_norm_vW]
  have hGabs : wick (fun _ : Fin n => g) = #(matchings n) * V ^ (n / 2) := by
    simp only [wick, hgV]
    have : ∀ π ∈ matchings n, ∏ r ∈ firsts π, V = V ^ (n / 2) := by
      intro π hπ
      rw [prod_const, (mem_matchings.mp hπ).card_firsts]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have hwg : ∀ r a, ‖w r a‖ ≤ g a := by
    intro r a
    simp only [hw, hgdef, norm_vW]
    have := hαβ r a.1
    linarith
  set ρ := A / 2 / V with hρ
  have hH : ∀ l, ∑ b, g (l, b) * g (l, !b) ≤ ρ * pairCov g g := by
    intro l
    rw [hgV, Fintype.sum_bool]
    simp only [hgdef, norm_vW]
    have hl : |β l| / 2 * (|β l| / 2) + |β l| / 2 * (|β l| / 2) = β l ^ 2 / 2 := by
      rw [← sq_abs (β l)]; ring
    rw [hl]
    rcases hVnn.lt_or_eq with hVpos | hV0
    · rw [hρ, div_mul_cancel₀ _ hVpos.ne']
      linarith [hA l]
    · have : β l ^ 2 / 2 ≤ V := single_le_sum (f := fun p => β p ^ 2 / 2)
        (fun p _ => by positivity) (mem_univ l)
      rw [← hV0] at this ⊢
      have h0 : β l ^ 2 / 2 = 0 := le_antisymm this (by positivity)
      rw [h0, mul_zero]
  have key := norm_phaseSum_sub_wick_le_of_le w g hwg ρ hH
  rw [← integral_prod_factor, ← hM, hG, hGabs, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at key
  refine key.trans (le_of_eq ?_)
  -- `C(m,2) ρ #M V^m = C(m,2) #M (A/2) V^{m-1}`
  rcases Nat.lt_or_ge (n / 2) 2 with hm | hm
  · rw [Nat.choose_eq_zero_of_lt hm]; simp
  · rcases hVnn.lt_or_eq with hVpos | hV0
    · have hpow : V ^ (n / 2) = V ^ (n / 2 - 1) * V := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n / 2)]
      rw [hpow, hρ]
      calc ((n / 2).choose 2 : ℝ) * (A / 2 / V) * (#(matchings n) * (V ^ (n / 2 - 1) * V))
          = ((n / 2).choose 2 : ℝ) * #(matchings n) * (A / 2) * V ^ (n / 2 - 1) * (V / V) := by
            ring
        _ = _ := by rw [div_self hVpos.ne', mul_one]
    · rw [hρ, ← hV0, div_zero, zero_pow (by omega : n / 2 ≠ 0),
        zero_pow (by omega : n / 2 - 1 ≠ 0)]
      simp

omit [DecidableEq ι] in
lemma abs_V0_le (α ω θ : ι → ℝ) (y : ℝ) : |V0 α ω θ y| ≤ ∑ p, |α p| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

end General

/-! ### The depth slots -/

/-- The prefactor of the depth slot `i`: `prefS` on the sites, `prefB` on the bonds. -/
def slotPref (Lr D : ℕ) : Fin (D + D) → ℝ :=
  Fin.append (fun dd : Fin D => prefS Lr dd) (fun dd : Fin D => prefB Lr dd)

/-- The edge-relative position of the depth slot `i`: `posS` on the sites, `posB` on the bonds. -/
def slotPos (Lr D : ℕ) : Fin (D + D) → ℝ :=
  Fin.append (fun dd : Fin D => posS Lr dd) (fun dd : Fin D => posB Lr dd)

/-- The amplitude vector of the depth slot `i`: `ampV` on the sites, `ampW` on the bonds. -/
def slotAmp (k D : ℕ) : Fin (D + D) → primeWindowDE k → ℝ :=
  Fin.append (fun _ : Fin D => fun p : primeWindowDE k => ampV k p)
    (fun _ : Fin D => fun p : primeWindowDE k => ampW k p)

/-- The frequencies `ω_p` on the window. -/
def slotOmega (k : ℕ) : primeWindowDE k → ℝ := fun p => omegaDE k p

/-- `a_i(θ) = c_i V0_{α^{(i)}}(y_i)`. -/
lemma refValDE_eq (k Lr D : ℕ) (θ : primeWindowDE k → ℝ) (i : Fin (D + D)) :
    refValDE k Lr D θ i = slotPref Lr D i * V0 (slotAmp k D i) (slotOmega k) θ (slotPos Lr D i) := by
  induction i using Fin.addCases with
  | left dd =>
    simp only [refValDE, slotPref, slotPos, slotAmp, Fin.append_left]
    rfl
  | right dd =>
    simp only [refValDE, slotPref, slotPos, slotAmp, Fin.append_right]
    rfl

lemma refMDE_eq (k Lr D : ℕ) (i : Fin (D + D)) (l : primeWindowDE k × Bool) :
    refMDE k Lr D i l = slotPref Lr D i * (slotAmp k D i l.1 / √2) *
      (if l.2 then Real.sin (slotOmega k l.1 * slotPos Lr D i)
        else Real.cos (slotOmega k l.1 * slotPos Lr D i)) := by
  induction i using Fin.addCases with
  | left dd =>
    simp only [refMDE, slotPref, slotPos, slotAmp, Fin.append_left]
    rfl
  | right dd =>
    simp only [refMDE, slotPref, slotPos, slotAmp, Fin.append_right]
    rfl

lemma abs_slotAmp_le (k D : ℕ) (i : Fin (D + D)) (p : primeWindowDE k) :
    |slotAmp k D i p| ≤ |ampDE k p| := by
  induction i using Fin.addCases with
  | left dd =>
    simp only [slotAmp, Fin.append_left, ampV]
    split_ifs <;> simp
  | right dd =>
    simp only [slotAmp, Fin.append_right, ampW]
    split_ifs <;> simp

/-- **The covariance of the Gaussian model**: `C(a, b) = c_a c_b C_{α^{(a)} α^{(b)}}(y_a, y_b)`. -/
theorem cov_refMDE (k Lr D : ℕ) (a b : Fin (D + D)) :
    CorrelatedDiag.cov (refMDE k Lr D) a b = slotPref Lr D a * slotPref Lr D b *
      crossCov (slotAmp k D a) (slotAmp k D b) (slotOmega k) (slotPos Lr D a) (slotPos Lr D b) := by
  unfold CorrelatedDiag.cov crossCov
  simp only [refMDE_eq]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have h2 : (slotAmp k D a p / √2) * (slotAmp k D b p / √2) =
      slotAmp k D a p * slotAmp k D b p / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  set ω := slotOmega k p
  rw [mul_sub, Real.cos_sub]
  linear_combination (slotPref Lr D a * slotPref Lr D b *
    (Real.sin (ω * slotPos Lr D a) * Real.sin (ω * slotPos Lr D b) +
      Real.cos (ω * slotPos Lr D a) * Real.cos (ω * slotPos Lr D b))) * h2

/-- The Gaussian moment of the model depth vector is `(Π_r c_{z_r}) · crossWick`. -/
theorem matchSum_cov_refMDE (k Lr D : ℕ) {j : ℕ} (z : Fin j → Fin (D + D)) :
    CorrelatedDiag.matchSum (CorrelatedDiag.cov (refMDE k Lr D)) z =
      (∏ r, slotPref Lr D (z r)) *
        crossWick (fun r => slotAmp k D (z r)) (slotOmega k) (fun r => slotPos Lr D (z r)) := by
  unfold CorrelatedDiag.matchSum crossWick
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hπ' := mem_matchings.mp hπ
  rw [hπ'.prod_eq_prod_firsts (fun r => slotPref Lr D (z r)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [cov_refMDE]

/-! ### Integrability -/

variable {k Lr D : ℕ}

lemma continuous_refValDE (i : Fin (D + D)) :
    Continuous fun θ : primeWindowDE k → ℝ => refValDE k Lr D θ i := by
  have h : (fun θ : primeWindowDE k → ℝ => refValDE k Lr D θ i) =
      fun θ => slotPref Lr D i * V0 (slotAmp k D i) (slotOmega k) θ (slotPos Lr D i) :=
    funext fun θ => refValDE_eq k Lr D θ i
  rw [h]
  unfold V0
  fun_prop

lemma integrable_prod_refValDE {j : ℕ} (z : Fin j → Fin (D + D)) :
    Integrable (fun θ => ∏ r, refValDE k Lr D θ (z r))
      (Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure) := by
  refine Integrable.of_bound
    (continuous_finsetProd _ fun r _ => continuous_refValDE (z r)).aestronglyMeasurable
    (∏ r, |slotPref Lr D (z r)| * ∑ p, |slotAmp k D (z r) p|)
    (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) fun r _ => ?_
  rw [refValDE_eq, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_V0_le _ _ _ _) (abs_nonneg _)

lemma integrable_prod_refValDEG {j : ℕ} (z : Fin j → Fin (D + D)) :
    Integrable (fun g => ∏ r, refValDEG k Lr D g (z r))
      (CorrelatedDiag.stdGauss (primeWindowDE k × Bool)) :=
  CorrelatedDiag.integrable_prod_lin (refMDE k Lr D) z

/-! ### Uniform phases vs. the Gaussian model -/

/-- The collision error of one monomial of the depth vector (majorant `β = ampDE`). -/
def wickErrDE (k Lr D : ℕ) (A : ℝ) {j : ℕ} (z : Fin j → Fin (D + D)) : ℝ :=
  (∏ r, |slotPref Lr D (z r)|) * (((j / 2).choose 2 : ℝ) * #(PhaseWick.matchings j) *
    (A / 2) * (∑ p : primeWindowDE k, ampDE k p ^ 2 / 2) ^ (j / 2 - 1))

/-- **Uniform phases vs. the Gaussian model, one monomial of the depth vector.** -/
theorem abs_phase_sub_gauss_monomial_DE {A : ℝ}
    (hA : ∀ p : primeWindowDE k, ampDE k p ^ 2 ≤ A) {j : ℕ} (z : Fin j → Fin (D + D)) :
    |(∫ θ, ∏ r, refValDE k Lr D θ (z r)
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)) -
      ∫ g, ∏ r, refValDEG k Lr D g (z r)
        ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool))| ≤
      wickErrDE k Lr D A z := by
  rw [← WhiteNoiseLimit.phaseAvg_eq]
  have hg : ∫ g, ∏ r, refValDEG k Lr D g (z r)
      ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool)) =
        CorrelatedDiag.matchSum (CorrelatedDiag.cov (refMDE k Lr D)) z :=
    CorrelatedDiag.isserlis_matching (refMDE k Lr D) z
  rw [hg, matchSum_cov_refMDE]
  have hph : ∫ θ, ∏ r, refValDE k Lr D θ (z r) ∂(QuasiRandom.phaseAvg (primeWindowDE k)) =
      (∏ r, slotPref Lr D (z r)) *
        ∫ θ, ∏ r, V0 (slotAmp k D (z r)) (slotOmega k) θ (slotPos Lr D (z r))
          ∂(QuasiRandom.phaseAvg (primeWindowDE k)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [refValDE_eq]
    rw [Finset.prod_mul_distrib]
  rw [hph, ← mul_sub, abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    (V0_moment_sub_crossWick_le (fun r => slotAmp k D (z r)) (slotOmega k)
      (fun p : primeWindowDE k => ampDE k p) (fun r p => abs_slotAmp_le k D (z r) p) A hA
      (fun r => slotPos Lr D (z r)))
    (Finset.prod_nonneg fun r _ => abs_nonneg _)

/-- One monomial with a coefficient. -/
lemma abs_phase_sub_gauss_const_mul_DE {A : ℝ}
    (hA : ∀ p : primeWindowDE k, ampDE k p ^ 2 ≤ A) (c : ℝ) {j : ℕ}
    (z : Fin j → Fin (D + D)) :
    |(∫ θ, c * ∏ r, refValDE k Lr D θ (z r)
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)) -
      ∫ g, c * ∏ r, refValDEG k Lr D g (z r)
        ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool))| ≤
      |c| * wickErrDE k Lr D A z := by
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_phase_sub_gauss_monomial_DE hA z) (abs_nonneg _)

/-- **Uniform phases vs. the Gaussian model for a site polynomial of the depth vector.** -/
theorem abs_phase_sub_gauss_sitePoly_DE {A : ℝ}
    (hA : ∀ p : primeWindowDE k, ampDE k p ^ 2 ≤ A)
    (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) (d : ℕ) :
    |(∫ θ, WhiteNoiseLimit.sitePoly w d (refValDE k Lr D θ)
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)) -
      ∫ g, WhiteNoiseLimit.sitePoly w d (refValDEG k Lr D g)
        ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool))| ≤
      ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin (D + D), |w j z| * wickErrDE k Lr D A z := by
  unfold WhiteNoiseLimit.sitePoly
  refine WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun j _ => integrable_finsetSum _ fun z _ => (integrable_prod_refValDE z).const_mul _)
    (fun j _ => integrable_finsetSum _ fun z _ => (integrable_prod_refValDEG z).const_mul _)
    fun j _ => ?_
  exact WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun z _ => (integrable_prod_refValDE z).const_mul _)
    (fun z _ => (integrable_prod_refValDEG z).const_mul _)
    fun z _ => abs_phase_sub_gauss_const_mul_DE hA _ z

/-- **Uniform phases vs. the Gaussian model for the square of a site polynomial of the depth
vector** (second moments). -/
theorem abs_phase_sub_gauss_sitePoly_sq_DE {A : ℝ}
    (hA : ∀ p : primeWindowDE k, ampDE k p ^ 2 ≤ A)
    (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ) (d : ℕ) :
    |(∫ θ, WhiteNoiseLimit.sitePoly w d (refValDE k Lr D θ) ^ 2
          ∂(Measure.pi fun _ : primeWindowDE k => PrimeNoise.phaseMeasure)) -
      ∫ g, WhiteNoiseLimit.sitePoly w d (refValDEG k Lr D g) ^ 2
        ∂(CorrelatedDiag.stdGauss (primeWindowDE k × Bool))| ≤
      ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1), ∑ z₁ : Fin j₁ → Fin (D + D),
        ∑ z₂ : Fin j₂ → Fin (D + D),
          |w j₁ z₁| * |w j₂ z₂| * wickErrDE k Lr D A (Fin.append z₁ z₂) := by
  simp only [WhiteNoiseLimit.CornerModel.sitePoly_sq_eq]
  refine WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun j₁ _ => integrable_finsetSum _ fun j₂ _ => integrable_finsetSum _ fun z₁ _ =>
      integrable_finsetSum _ fun z₂ _ =>
        (integrable_prod_refValDE (Fin.append z₁ z₂)).const_mul _)
    (fun j₁ _ => integrable_finsetSum _ fun j₂ _ => integrable_finsetSum _ fun z₁ _ =>
      integrable_finsetSum _ fun z₂ _ =>
        (integrable_prod_refValDEG (Fin.append z₁ z₂)).const_mul _)
    fun j₁ _ => ?_
  refine WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun j₂ _ => integrable_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refValDE (Fin.append z₁ z₂)).const_mul _)
    (fun j₂ _ => integrable_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refValDEG (Fin.append z₁ z₂)).const_mul _)
    fun j₂ _ => ?_
  refine WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refValDE (Fin.append z₁ z₂)).const_mul _)
    (fun z₁ _ => integrable_finsetSum _ fun z₂ _ =>
      (integrable_prod_refValDEG (Fin.append z₁ z₂)).const_mul _)
    fun z₁ _ => ?_
  refine WhiteNoiseLimit.CornerModel.abs_integral_sum_sub_le _
    (fun z₂ _ => (integrable_prod_refValDE (Fin.append z₁ z₂)).const_mul _)
    (fun z₂ _ => (integrable_prod_refValDEG (Fin.append z₁ z₂)).const_mul _)
    fun z₂ _ => ?_
  rw [← abs_mul]
  exact abs_phase_sub_gauss_const_mul_DE hA _ (Fin.append z₁ z₂)

/-! ### The paper's setting -/

lemma wick_mem_primeWindowW_bounds {m p : ℕ} (hp : p ∈ primeWindowW m) :
    (4 : ℝ) * 2 ^ ((8 * m) ^ 2) < p ∧ (p : ℝ) ≤ 4 * Real.exp 1 * 2 ^ ((8 * m) ^ 2) := by
  unfold primeWindowW at hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, -⟩ := hp
  exact ⟨by exact_mod_cast h1, (Nat.le_floor_iff (by positivity)).mp h2⟩

/-- `|primeWindowDE k| ≤ 15 · 2^{(8k)²}` (site window `≤ 3Q`, bond window `≤ 4eQ ≤ 12Q`). -/
lemma wick_card_primeWindowDE_le (k : ℕ) :
    ((primeWindowDE k).card : ℝ) ≤ 15 * 2 ^ ((8 * k) ^ 2) := by
  have h1 : (primeWindowW k).card ≤ ⌊4 * Real.exp 1 * (2 : ℝ) ^ ((8 * k) ^ 2)⌋₊ := by
    unfold primeWindowW
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Nat.card_Ioc]
    exact Nat.sub_le _ _
  have h2 : (⌊4 * Real.exp 1 * (2 : ℝ) ^ ((8 * k) ^ 2)⌋₊ : ℝ) ≤
      4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) := Nat.floor_le (by positivity)
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have h4 : (0 : ℝ) ≤ 2 ^ ((8 * k) ^ 2) := by positivity
  have hW : ((primeWindowW k).card : ℝ) ≤ 12 * 2 ^ ((8 * k) ^ 2) := by
    have h1' : ((primeWindowW k).card : ℝ) ≤ (⌊4 * Real.exp 1 * (2 : ℝ) ^ ((8 * k) ^ 2)⌋₊ : ℝ) := by
      exact_mod_cast h1
    nlinarith
  have hU : (primeWindowDE k).card ≤ (PrimeNoise.primeWindow k).card + (primeWindowW k).card :=
    Finset.card_union_le _ _
  have hU' : ((primeWindowDE k).card : ℝ) ≤
      ((PrimeNoise.primeWindow k).card : ℝ) + (primeWindowW k).card := by exact_mod_cast hU
  have hS := WhiteNoiseLimit.CornerInputs.card_primeWindow_le k
  linarith

/-- `α_p² ≤ 2Ω(2 + 45k²)/(πQ)` for `Ω = 2^k`, `Q = 2^{(8k)²}` and `p` a site or bond prime:
`α_p² ≤ 2Ω log p/(πp)` (`0 ≤ ω_p`), `Q < p ≤ 4eQ`, `log(4eQ) ≤ 2 + 45k²`. -/
theorem ampDE_sq_le {k : ℕ} (hk : 1 ≤ k) (p : primeWindowDE k) :
    ampDE k p ^ 2 ≤ 2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) := by
  have hp := p.2
  have hbd : (2 : ℝ) ^ ((8 * k) ^ 2) < ((p : ℕ) : ℝ) ∧
      ((p : ℕ) : ℝ) ≤ 4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2) ∧ 0 ≤ omegaDE k p := by
    by_cases hW : (p : ℕ) ∈ primeWindowW k
    · obtain ⟨h1, h2⟩ := wick_mem_primeWindowW_bounds hW
      have hQ : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
      refine ⟨by linarith, h2, ?_⟩
      simp only [omegaDE, hW, ↓reduceIte, PrimeNoise.omega]
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      rw [le_div_iff₀ (by positivity), one_mul]
      linarith
    · have hS : (p : ℕ) ∈ PrimeNoise.primeWindow k := by
        rcases Finset.mem_union.mp hp with h | h
        · exact h
        · exact absurd h hW
      obtain ⟨h1, h2⟩ := WhiteNoiseLimit.CornerInputs.mem_primeWindow_bounds hS
      have hQ : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
      have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      refine ⟨h1, by nlinarith, ?_⟩
      simp only [omegaDE, hW, ↓reduceIte, PrimeNoise.omega]
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      rw [le_div_iff₀ (by positivity), one_mul]
      linarith
  obtain ⟨hpQ, hp4, hω⟩ := hbd
  have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := le_trans (one_le_pow₀ (by norm_num)) hpQ.le
  have hlog0 : 0 ≤ Real.log ((p : ℕ) : ℝ) := Real.log_nonneg hp1
  have hlog : Real.log ((p : ℕ) : ℝ) ≤ 2 + 45 * (k : ℝ) ^ 2 := by
    have h1 : Real.log ((p : ℕ) : ℝ) ≤ Real.log (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) :=
      Real.log_le_log (by linarith) hp4
    have h2 : Real.log (4 * Real.exp 1 * 2 ^ ((8 * k) ^ 2)) =
        2 * Real.log 2 + 1 + (((8 * k) ^ 2 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_exp, Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h3 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3.le (sq_nonneg (k : ℝ))
    rw [h2] at h1
    push_cast at h1
    nlinarith
  have hX : 2 * 2 ^ k * Real.log ((p : ℕ) : ℝ) / (Real.pi * ((p : ℕ) : ℝ)) *
      (1 - omegaDE k p / 2 ^ k) ≤
      2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) := by
    have h1 : 1 - omegaDE k p / 2 ^ k ≤ 1 := by
      have : 0 ≤ omegaDE k p / 2 ^ k := div_nonneg hω (by positivity)
      linarith
    have h0 : 0 ≤ 2 * 2 ^ k * Real.log ((p : ℕ) : ℝ) / (Real.pi * ((p : ℕ) : ℝ)) :=
      div_nonneg (mul_nonneg (by positivity) hlog0) (by positivity)
    have hpQ' : (2 : ℝ) ^ ((8 * k) ^ 2) ≤ ((p : ℕ) : ℝ) := hpQ.le
    calc 2 * 2 ^ k * Real.log ((p : ℕ) : ℝ) / (Real.pi * ((p : ℕ) : ℝ)) *
          (1 - omegaDE k p / 2 ^ k)
        ≤ 2 * 2 ^ k * Real.log ((p : ℕ) : ℝ) / (Real.pi * ((p : ℕ) : ℝ)) :=
          mul_le_of_le_one_right h0 h1
      _ ≤ _ := by gcongr
  have hR0 : 0 ≤ 2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) := by
    positivity
  have hs : ampDE k p ≤
      Real.sqrt (2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) :=
    Real.sqrt_le_sqrt hX
  calc ampDE k p ^ 2
      ≤ Real.sqrt (2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    _ = _ := Real.sq_sqrt hR0

/-- The slot prefactors are at most `3` (in fact `≤ 2^{1/6}`) for `2D + 2 < Lr`. -/
lemma abs_slotPref_le {Lr D : ℕ} (hLr : 2 * D + 2 < Lr) (i : Fin (D + D)) :
    |slotPref Lr D i| ≤ 3 := by
  have hrpow : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → x ^ ((1 : ℝ) / 6) ≤ 2 := by
    intro x hx0 hx2
    calc x ^ ((1 : ℝ) / 6) ≤ (2 : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow hx0 hx2 (by norm_num)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  induction i using Fin.addCases with
  | left dd =>
    simp only [slotPref, Fin.append_left, prefS]
    have hdd : (dd : ℕ) < D := dd.2
    have hc1 : ((dd : ℕ) : ℝ) + 1 ≤ Lr := by exact_mod_cast (by omega : (dd : ℕ) + 1 ≤ Lr)
    have hc2 : 2 * ((dd : ℕ) : ℝ) ≤ Lr := by exact_mod_cast (by omega : 2 * (dd : ℕ) ≤ Lr)
    have hpos : (0 : ℝ) < (Lr : ℝ) - ((dd : ℕ) : ℝ) := by linarith
    have hx0 : 0 ≤ (Lr : ℝ) / ((Lr : ℝ) - ((dd : ℕ) : ℝ)) := div_nonneg (Nat.cast_nonneg _) hpos.le
    have hx2 : (Lr : ℝ) / ((Lr : ℝ) - ((dd : ℕ) : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ hpos]
      linarith
    rw [abs_of_nonneg (Real.rpow_nonneg hx0 _)]
    linarith [hrpow _ hx0 hx2]
  | right dd =>
    simp only [slotPref, Fin.append_right, prefB]
    have hdd : (dd : ℕ) < D := dd.2
    have hc1 : ((dd : ℕ) : ℝ) + 2 ≤ Lr := by exact_mod_cast (by omega : (dd : ℕ) + 2 ≤ Lr)
    have hc2 : 2 * ((dd : ℕ) : ℝ) + 2 ≤ Lr := by
      exact_mod_cast (by omega : 2 * (dd : ℕ) + 2 ≤ Lr)
    have hpos : (0 : ℝ) < (Lr : ℝ) - ((dd : ℕ) : ℝ) - 1 := by linarith
    have hx0 : 0 ≤ (Lr : ℝ) / ((Lr : ℝ) - ((dd : ℕ) : ℝ) - 1) :=
      div_nonneg (Nat.cast_nonneg _) hpos.le
    have hx2 : (Lr : ℝ) / ((Lr : ℝ) - ((dd : ℕ) : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hpos]
      linarith
    have h0 := Real.rpow_nonneg hx0 ((1 : ℝ) / 6)
    rw [abs_of_nonneg (by positivity)]
    linarith [hrpow _ hx0 hx2]

/-- **The collision error in the paper's setting**: for `2D + 2 < Lr` and
`A = 2·2^k(2+45k²)/(π 2^{(8k)²})`,
`wickErrDE ≤ 3^j j² j! (2^k(2+45k²)) 2^{-(8k)²} (6·2^k(2+45k²))^j`. -/
theorem wickErrDE_le {k Lr D j : ℕ} (hk : 1 ≤ k) (z : Fin j → Fin (D + D))
    (hLr : 2 * D + 2 < Lr) :
    wickErrDE k Lr D (2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) z ≤
      3 ^ j * j ^ 2 * j.factorial * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) *
        (2 : ℝ) ^ (-((8 * k) ^ 2 : ℝ)) * (6 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) ^ j := by
  have hQ0 : (0 : ℝ) < 2 ^ ((8 * k) ^ 2) := by positivity
  have hB0 : (0 : ℝ) ≤ 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) := by positivity
  have hB1 : (1 : ℝ) ≤ 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 + 45 * (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
    nlinarith
  have hQr : (2 : ℝ) ^ (-((8 * k) ^ 2 : ℝ)) = ((2 : ℝ) ^ ((8 * k) ^ 2))⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
    norm_cast
  -- the prefactors
  have hpref : ∏ r, |slotPref Lr D (z r)| ≤ (3 : ℝ) ^ j := by
    calc ∏ r, |slotPref Lr D (z r)| ≤ ∏ _r : Fin j, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) fun r _ => abs_slotPref_le hLr (z r)
      _ = 3 ^ j := by simp
  -- the combinatorial factors
  have hch : (((j / 2).choose 2 : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 := by
    have h1 : (j / 2).choose 2 ≤ j ^ 2 :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.div_le_self _ _) _)
    exact_mod_cast h1
  have hmat : (#(PhaseWick.matchings j) : ℝ) ≤ j.factorial := by
    have : #(PhaseWick.matchings j) ≤ j.factorial := by
      calc #(PhaseWick.matchings j) ≤ #(univ : Finset (Equiv.Perm (Fin j))) :=
            card_filter_le _ _
        _ = j.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast this
  -- the collision probability
  have hA2 : 2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) / 2 ≤
      2 ^ k * (2 + 45 * (k : ℝ) ^ 2) * ((2 : ℝ) ^ ((8 * k) ^ 2))⁻¹ := by
    rw [div_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hQ0]
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have := mul_le_mul_of_nonneg_left hpi (mul_nonneg hB0 hQ0.le)
    nlinarith
  -- the variance `Σ_p α_p²/2`
  have hS0 : 0 ≤ ∑ p : primeWindowDE k, ampDE k p ^ 2 / 2 :=
    Finset.sum_nonneg fun p _ => by positivity
  have hS : ∑ p : primeWindowDE k, ampDE k p ^ 2 / 2 ≤
      6 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) := by
    calc ∑ p : primeWindowDE k, ampDE k p ^ 2 / 2
        ≤ ∑ _p : primeWindowDE k,
            2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2)) / 2 :=
          Finset.sum_le_sum fun p _ => by
            have := ampDE_sq_le hk p
            linarith
      _ = ((primeWindowDE k).card : ℝ) *
            (2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          ring
      _ ≤ (15 * 2 ^ ((8 * k) ^ 2)) *
            (2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) :=
          mul_le_mul_of_nonneg_right (wick_card_primeWindowDE_le k) (by positivity)
      _ = 15 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) / Real.pi := by
          field_simp
      _ ≤ 6 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2)) := by
          rw [div_le_iff₀ Real.pi_pos]
          nlinarith [Real.pi_gt_three]
  have hSpow : (∑ p : primeWindowDE k, ampDE k p ^ 2 / 2) ^ (j / 2 - 1) ≤
      (6 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ j :=
    (pow_le_pow_left₀ hS0 hS _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have key : wickErrDE k Lr D
      (2 * 2 ^ k * (2 + 45 * (k : ℝ) ^ 2) / (Real.pi * 2 ^ ((8 * k) ^ 2))) z ≤
      3 ^ j * ((j : ℝ) ^ 2 * j.factorial *
        (2 ^ k * (2 + 45 * (k : ℝ) ^ 2) * ((2 : ℝ) ^ ((8 * k) ^ 2))⁻¹) *
        (6 * (2 ^ k * (2 + 45 * (k : ℝ) ^ 2))) ^ j) := by
    unfold wickErrDE
    gcongr
  rw [hQr]
  refine key.trans (le_of_eq ?_)
  ring

end MellinAveraging.TridiagDE

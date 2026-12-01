import MellinAveraging.I5Compare.CompareDefs
import MellinAveraging.I5Compare.GammaGauss
import MellinAveraging.I5Compare.ChiFacts

/-!
# Moments of the edge deviation `edgeDev` (PROOF_I5prime.md §7, step 3)

On the coupling space `couplingLaw L` (i.i.d. `N(0,1)` coordinates) the edge deviation is
`D = a + R`, `R = Σ_{j ≥ x₀} (|Δ_j| - a)⁺` (`edgeDev_eq`, `edgeExcess`), with independent summands
(`Δ_j = bondDefect (j+1) (x (inr j))` depends only on the bond noise). We prove:

* `bond_exp_bound`: one bond, `E e^{s (|Δ_J| - a)⁺} ≤ 1 + 2 e^{1/8 - ρ/8} + 3 e^{16 s² - c² J/16}`
  under the Cornish–Fisher window, `s C/√J ≤ 1/8` and `C(1+ρ)/√J ≤ a`;
* `integral_exp_edgeExcess`: `E e^{t R} = Π_j E e^{t (|Δ_j| - a)⁺}` (product measure);
* `edgeDev_moments_core`: the two moment bounds given per-bond bounds `≤ 1 + ε`;
* `edgeDev_moments_explicit`: there is `Ka₀` such that for every `Ka ≥ Ka₀`, with
  `a = Ka (1 + log L)/√L` and `T = Σ_b τ_b` (`τ_b = paperTauL β L b`), eventually in `L`
  `E e^{4TD} ≤ 8` and `E (e^{2TD} - 1)² ≤ 5 ((1 + log L) L^{-1/3})²`;
* `edgeDev_moments`: the same with one constant `K` (`a = K (1 + log L)/√L`, bounds `K`).

Sizes: `T = (Σβ) w L^{1/6}` with `w = (2/log₂ L)^{2/3} → 0`; per edge bond (`J ≥ L/4`) the excess
moment is `≤ 1 + L^{-2}` (window part `≲ L^{-3}` with `ρ = 24 log L`, tail part
`≲ e^{O(T²) - c² J/16} ≤ L^{-3}`), so `E e^{4TR} ≤ e^{1/L}`.
-/

open MeasureTheory ProbabilityTheory Real

noncomputable section

namespace MellinAveraging.I5Compare

/-! ### Gaussian integrals -/

lemma integrable_exp_sq_div_four :
    Integrable (fun r : ℝ => rexp (r ^ 2 / 4)) (gaussianReal 0 1) := by
  refine (integrable_exp_mul_sq_half_gaussianReal (θ := 1 / 2) (by norm_num)).congr
    (ae_of_all _ fun r => ?_)
  simp only
  congr 1
  ring

lemma integral_exp_sq_div_four_le :
    ∫ r, rexp (r ^ 2 / 4) ∂(gaussianReal 0 1) ≤ 2 := by
  have h := integral_exp_mul_sq_half_gaussianReal_sq (θ := 1 / 2) (by norm_num)
  have heq : (fun r : ℝ => rexp (r ^ 2 / 4)) = fun r => rexp (1 / 2 * (r ^ 2 / 2)) := by
    funext r
    congr 1
    ring
  rw [heq]
  have hI : 0 ≤ ∫ r, rexp (1 / 2 * (r ^ 2 / 2)) ∂(gaussianReal 0 1) :=
    integral_nonneg fun _ => (exp_pos _).le
  norm_num at h
  nlinarith

/-- `e^{U+V} ≤ (e^{2U} + e^{2V})/2`. -/
lemma exp_add_le_half_add (U V : ℝ) : rexp (U + V) ≤ (rexp (2 * U) + rexp (2 * V)) / 2 := by
  have h := two_mul_le_add_sq (rexp U) (rexp V)
  rw [exp_add, show 2 * U = U + U by ring, show 2 * V = V + V by ring, exp_add, exp_add]
  nlinarith [h]

/-! ### One bond -/

/-- The bond defect `Δ_J(r) = √J + r/2 - T_J(r)` (lattice-white minus Dumitriu–Edelman). -/
def bondDefect (J : ℕ) (r : ℝ) : ℝ := √(J : ℝ) + r / 2 - chiQuant J r

lemma measurable_bondDefect (J : ℕ) : Measurable (bondDefect J) :=
  (measurable_const.add (measurable_id.div_const 2)).sub (measurable_chiQuant J)

/-- `∫ e^{σ|T_J(r) - √J|} dN(0,1)(r) ≤ 3 e^{4σ²}` (transport to `chiLaw J`). -/
lemma integrable_exp_abs_chiQuant_sub (J : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    Integrable (fun r => rexp (σ * |chiQuant J r - √(J : ℝ)|)) (gaussianReal 0 1) := by
  have h := integrable_exp_mul_abs_sub_sqrt_chiLaw J hσ
  rw [← map_chiQuant_all J] at h
  exact (integrable_map_measure (by fun_prop) (measurable_chiQuant J).aemeasurable).1 h

lemma integral_exp_abs_chiQuant_sub_le {J : ℕ} (hJ : 1 ≤ J) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ r, rexp (σ * |chiQuant J r - √(J : ℝ)|) ∂(gaussianReal 0 1) ≤ 3 * rexp (4 * σ ^ 2) := by
  have h := integral_exp_mul_abs_sub_sqrt_chiLaw_le hJ hσ
  rw [← map_chiQuant_all J, integral_map (measurable_chiQuant J).aemeasurable (by fun_prop)] at h
  exact h

/-- **One bond.** Under the window `|T_J(r) - √J - r/2| ≤ C(1+r²)/√J` (`|r| ≤ c√J`), with
`s C/√J ≤ 1/8` and `C(1+ρ)/√J ≤ a`:
`E e^{s (|Δ_J| - a)⁺} ≤ 1 + 2 e^{1/8 - ρ/8} + 3 e^{16 s² - c² J/16}`. -/
theorem bond_exp_bound {J : ℕ} (hJ : 1 ≤ J) {C c s a ρ : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hwin : ∀ r : ℝ, |r| ≤ c * √(J : ℝ) →
      |chiQuant J r - √(J : ℝ) - r / 2| ≤ C * (1 + r ^ 2) / √(J : ℝ))
    (hsC : s * C / √(J : ℝ) ≤ 1 / 8) (hρ : C * (1 + ρ) / √(J : ℝ) ≤ a) :
    Integrable (fun r => rexp (s * max (|bondDefect J r| - a) 0)) (gaussianReal 0 1) ∧
    ∫ r, rexp (s * max (|bondDefect J r| - a) 0) ∂(gaussianReal 0 1) ≤
      1 + 2 * rexp (1 / 8 - ρ / 8) + 3 * rexp (16 * s ^ 2 - c ^ 2 * J / 16) := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsq : 0 < √(J : ℝ) := Real.sqrt_pos.2 hJpos
  have hsq2 : √(J : ℝ) ^ 2 = J := Real.sq_sqrt hJpos.le
  set A : ℝ → ℝ := fun r => rexp (1 / 8 - ρ / 8) * rexp (r ^ 2 / 4) with hA
  set E : ℝ → ℝ := fun r => rexp ((2 * s) * |chiQuant J r - √(J : ℝ)|) with hE
  set B : ℝ → ℝ := fun r => (rexp (2 * s ^ 2 - c ^ 2 * J / 16) * rexp (r ^ 2 / 4) +
      rexp (-(c ^ 2 * J / 16)) * E r) / 2 with hB
  have hA0 : ∀ r, 0 ≤ A r := fun r => by positivity
  have hB0 : ∀ r, 0 ≤ B r := fun r => by positivity
  have hpt : ∀ r, rexp (s * max (|bondDefect J r| - a) 0) ≤ 1 + A r + B r := by
    intro r
    rcases le_or_gt (|bondDefect J r|) a with hΔ | hΔ
    · rw [max_eq_right (by linarith), mul_zero, exp_zero]
      linarith [hA0 r, hB0 r]
    have hmax : s * max (|bondDefect J r| - a) 0 ≤ s * |bondDefect J r| :=
      mul_le_mul_of_nonneg_left (max_le (by linarith) (abs_nonneg _)) hs
    have h1 : rexp (s * max (|bondDefect J r| - a) 0) ≤ rexp (s * |bondDefect J r|) :=
      exp_le_exp.2 hmax
    rcases le_or_gt (|r|) (c * √(J : ℝ)) with hr | hr
    · -- inside the window: `|Δ| > a` forces `r² ≥ ρ`
      have hw := hwin r hr
      have hΔeq : |bondDefect J r| = |chiQuant J r - √(J : ℝ) - r / 2| := by
        rw [bondDefect, ← abs_neg]
        congr 1
        ring
      rw [hΔeq] at hΔ
      have hlt : C * (1 + ρ) < C * (1 + r ^ 2) := by
        have := lt_of_le_of_lt hρ (lt_of_lt_of_le hΔ hw)
        rwa [div_lt_div_iff_of_pos_right hsq] at this
      have hρr : ρ ≤ r ^ 2 := by
        by_contra h
        push Not at h
        have : C * (1 + r ^ 2) ≤ C * (1 + ρ) := mul_le_mul_of_nonneg_left (by linarith) hC
        linarith
      have h2 : s * |chiQuant J r - √(J : ℝ) - r / 2| ≤ 1 / 8 - ρ / 8 + r ^ 2 / 4 := by
        have e1 : s * |chiQuant J r - √(J : ℝ) - r / 2| ≤ s * (C * (1 + r ^ 2) / √(J : ℝ)) :=
          mul_le_mul_of_nonneg_left hw hs
        have e2 : s * (C * (1 + r ^ 2) / √(J : ℝ)) = (s * C / √(J : ℝ)) * (1 + r ^ 2) := by
          ring
        have e3 : (s * C / √(J : ℝ)) * (1 + r ^ 2) ≤ 1 / 8 * (1 + r ^ 2) :=
          mul_le_mul_of_nonneg_right hsC (by positivity)
        linarith
      have : rexp (s * |bondDefect J r|) ≤ A r := by
        simp only [hA, ← exp_add, hΔeq]
        exact exp_le_exp.2 (by linarith)
      linarith [hB0 r]
    · -- outside the window: Gaussian tail `e^{(r² - c²J)/16} ≥ 1`
      have hcr : c ^ 2 * J ≤ r ^ 2 := by
        have h0 : 0 ≤ c * √(J : ℝ) := by positivity
        have := mul_self_le_mul_self h0 hr.le
        nlinarith [sq_abs r, hsq2]
      have htri : |bondDefect J r| ≤ |r| / 2 + |chiQuant J r - √(J : ℝ)| := by
        have : bondDefect J r = r / 2 - (chiQuant J r - √(J : ℝ)) := by
          rw [bondDefect]
          ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_div, abs_two]
      have hamgm : s * |r| ≤ r ^ 2 / 8 + 2 * s ^ 2 := by
        nlinarith [sq_nonneg (|r| / 4 - s), sq_abs r]
      set U := s * |r| / 2 + r ^ 2 / 16 - c ^ 2 * J / 32 with hU
      set V := s * |chiQuant J r - √(J : ℝ)| - c ^ 2 * J / 32 with hV
      have hUV : s * |bondDefect J r| ≤ U + V := by
        have := mul_le_mul_of_nonneg_left htri hs
        rw [hU, hV]
        nlinarith
      have e1 : rexp (2 * U) ≤ rexp (2 * s ^ 2 - c ^ 2 * J / 16) * rexp (r ^ 2 / 4) := by
        rw [← exp_add]
        exact exp_le_exp.2 (by rw [hU]; nlinarith)
      have e2 : rexp (2 * V) = rexp (-(c ^ 2 * J / 16)) * E r := by
        rw [hE, hV, ← exp_add]
        congr 1
        ring
      have h2 : rexp (s * |bondDefect J r|) ≤ B r := by
        refine (exp_le_exp.2 hUV).trans ((exp_add_le_half_add U V).trans ?_)
        rw [hB]
        linarith
      linarith [hA0 r]
  -- integrability
  have hAi : Integrable A (gaussianReal 0 1) := integrable_exp_sq_div_four.const_mul _
  have hEi : Integrable E (gaussianReal 0 1) :=
    integrable_exp_abs_chiQuant_sub J (by positivity)
  have hBi : Integrable B (gaussianReal 0 1) :=
    ((integrable_exp_sq_div_four.const_mul _).add (hEi.const_mul _)).div_const 2
  have hgi : Integrable (fun r => 1 + A r + B r) (gaussianReal 0 1) :=
    ((integrable_const 1).add hAi).add hBi
  have hfm : Measurable fun r => rexp (s * max (|bondDefect J r| - a) 0) :=
    (((measurable_bondDefect J).abs.sub_const a).max measurable_const).const_mul s |>.exp
  have hfi : Integrable (fun r => rexp (s * max (|bondDefect J r| - a) 0)) (gaussianReal 0 1) :=
    hgi.mono' hfm.aestronglyMeasurable (ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact hpt r)
  refine ⟨hfi, (integral_mono hfi hgi hpt).trans ?_⟩
  -- the integrals
  have hIA : ∫ r, A r ∂(gaussianReal 0 1) ≤ 2 * rexp (1 / 8 - ρ / 8) := by
    rw [hA, integral_const_mul]
    have := integral_exp_sq_div_four_le
    have h0 : 0 ≤ rexp (1 / 8 - ρ / 8) := (exp_pos _).le
    nlinarith
  have hIE : ∫ r, E r ∂(gaussianReal 0 1) ≤ 3 * rexp (16 * s ^ 2) := by
    rw [hE]
    have := integral_exp_abs_chiQuant_sub_le hJ (σ := 2 * s) (by positivity)
    convert this using 3
    ring
  have hIB : ∫ r, B r ∂(gaussianReal 0 1) ≤ 3 * rexp (16 * s ^ 2 - c ^ 2 * J / 16) := by
    rw [hB, integral_div, integral_add (integrable_exp_sq_div_four.const_mul _)
      (hEi.const_mul _), integral_const_mul, integral_const_mul]
    have h4 := integral_exp_sq_div_four_le
    have hx1 : rexp (2 * s ^ 2 - c ^ 2 * J / 16) ≤ rexp (16 * s ^ 2 - c ^ 2 * J / 16) :=
      exp_le_exp.2 (by nlinarith [sq_nonneg s])
    have hx2 : rexp (-(c ^ 2 * J / 16)) * rexp (16 * s ^ 2) =
        rexp (16 * s ^ 2 - c ^ 2 * J / 16) := by
      rw [← exp_add]
      congr 1
      ring
    have p1 : 0 ≤ rexp (2 * s ^ 2 - c ^ 2 * J / 16) := (exp_pos _).le
    have p2 : 0 ≤ rexp (-(c ^ 2 * J / 16)) := (exp_pos _).le
    have q1 : rexp (2 * s ^ 2 - c ^ 2 * J / 16) * ∫ r, rexp (r ^ 2 / 4) ∂(gaussianReal 0 1) ≤
        rexp (2 * s ^ 2 - c ^ 2 * J / 16) * 2 := mul_le_mul_of_nonneg_left h4 p1
    have q2 : rexp (-(c ^ 2 * J / 16)) * ∫ r, E r ∂(gaussianReal 0 1) ≤
        rexp (-(c ^ 2 * J / 16)) * (3 * rexp (16 * s ^ 2)) := mul_le_mul_of_nonneg_left hIE p2
    have hE' : (∫ r, E r ∂(gaussianReal 0 1)) =
        ∫ r, rexp ((2 * s) * |chiQuant J r - √(J : ℝ)|) ∂(gaussianReal 0 1) := by rw [hE]
    rw [← hE']
    nlinarith
  have e1 : ∫ r, 1 + A r + B r ∂(gaussianReal 0 1) =
      ∫ r, 1 + A r ∂(gaussianReal 0 1) + ∫ r, B r ∂(gaussianReal 0 1) :=
    integral_add ((integrable_const 1).add hAi) hBi
  have e2 : ∫ r, 1 + A r ∂(gaussianReal 0 1) =
      ∫ _r, (1 : ℝ) ∂(gaussianReal 0 1) + ∫ r, A r ∂(gaussianReal 0 1) :=
    integral_add (integrable_const 1) hAi
  have e3 : ∫ _r, (1 : ℝ) ∂(gaussianReal 0 1) = 1 := by simp
  rw [e1, e2, e3]
  linarith

/-! ### The edge excess as a product over bonds -/

instance isProbabilityMeasure_couplingLaw_moments (L : ℕ) :
    IsProbabilityMeasure (couplingLaw L) := by
  unfold couplingLaw
  infer_instance

/-- The edge excess of bond `j`: `[x₀ ≤ j] (|Δ_{j+1}(r)| - a)⁺`. -/
def edgeTerm (L : ℕ) (a : ℝ) (j : Fin L) (r : ℝ) : ℝ :=
  if edgeCut L ≤ (j : ℕ) then max (|bondDefect ((j : ℕ) + 1) r| - a) 0 else 0

lemma edgeTerm_nonneg (L : ℕ) (a : ℝ) (j : Fin L) (r : ℝ) : 0 ≤ edgeTerm L a j r := by
  unfold edgeTerm
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma measurable_edgeTerm (L : ℕ) (a : ℝ) (j : Fin L) : Measurable (edgeTerm L a j) := by
  unfold edgeTerm
  split_ifs
  · exact ((measurable_bondDefect _).abs.sub_const a).max measurable_const
  · exact measurable_const

lemma couplingDelta_eq {L : ℕ} (x : Fin L ⊕ Fin L → ℝ) (j : Fin L) :
    couplingDelta x j = bondDefect ((j : ℕ) + 1) (x (Sum.inr j)) := by
  simp only [couplingDelta, bondW, bondD, bondDefect, bondOf]
  push_cast
  ring

/-- The edge excess `R = Σ_{j ≥ x₀} (|Δ_j| - a)⁺`, so that `edgeDev a = a + R`. -/
def edgeExcess {L : ℕ} (a : ℝ) (x : Fin L ⊕ Fin L → ℝ) : ℝ :=
  ∑ j : Fin L, edgeTerm L a j (x (Sum.inr j))

lemma edgeDev_eq {L : ℕ} (a : ℝ) (x : Fin L ⊕ Fin L → ℝ) :
    edgeDev a x = a + edgeExcess a x := by
  simp only [edgeDev, edgeExcess, edgeTerm, couplingDelta_eq]

lemma edgeExcess_nonneg {L : ℕ} (a : ℝ) (x : Fin L ⊕ Fin L → ℝ) : 0 ≤ edgeExcess a x :=
  Finset.sum_nonneg fun j _ => edgeTerm_nonneg L a j _

lemma measurable_edgeExcess (L : ℕ) (a : ℝ) : Measurable (edgeExcess (L := L) a) :=
  Finset.measurable_sum _ fun j _ => (measurable_edgeTerm L a j).comp (measurable_pi_apply _)

theorem measurable_edgeDev (L : ℕ) (a : ℝ) : Measurable (edgeDev (L := L) a) := by
  have : edgeDev (L := L) a = fun x => a + edgeExcess a x := funext (edgeDev_eq a)
  rw [this]
  exact measurable_const.add (measurable_edgeExcess L a)

/-- **Independence.** `E e^{t R} = Π_j E e^{t (|Δ_j| - a)⁺}` on the coupling space. -/
theorem integral_exp_edgeExcess {L : ℕ} (t a : ℝ)
    (hint : ∀ j : Fin L, Integrable (fun r => rexp (t * edgeTerm L a j r)) (gaussianReal 0 1)) :
    Integrable (fun x => rexp (t * edgeExcess a x)) (couplingLaw L) ∧
    ∫ x, rexp (t * edgeExcess a x) ∂(couplingLaw L) =
      ∏ j, ∫ r, rexp (t * edgeTerm L a j r) ∂(gaussianReal 0 1) := by
  let F : Fin L ⊕ Fin L → ℝ → ℝ :=
    Sum.elim (fun _ _ => 1) fun j r => rexp (t * edgeTerm L a j r)
  have hF : (fun x : Fin L ⊕ Fin L → ℝ => rexp (t * edgeExcess a x)) =
      fun x => ∏ s, F s (x s) := by
    funext x
    rw [Fintype.prod_sum_type, edgeExcess, Finset.mul_sum, Real.exp_sum]
    simp [F]
  have hlaw : couplingLaw L =
      Measure.pi (Sum.elim (diagLaw (L := L)) fun _ => gaussianReal 0 1) := rfl
  rw [hF, hlaw]
  refine ⟨Integrable.fintype_prod fun s => ?_, ?_⟩
  · rcases s with i | j
    · exact integrable_const _
    · exact hint j
  · rw [integral_fintype_prod_eq_prod, Fintype.prod_sum_type]
    simp [F]

/-- **Moment bounds from per-bond bounds.** If `E e^{4T (|Δ_j| - a)⁺} ≤ 1 + ε` for every bond,
then `E e^{4TD} ≤ e^{4Ta} e^{Lε}` and
`E (e^{2TD} - 1)² ≤ 2 (e^{2Ta} - 1)² e^{Lε} + 2 (e^{Lε} - 1)`. -/
theorem edgeDev_moments_core {L : ℕ} {T a ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hint : ∀ j : Fin L,
      Integrable (fun r => rexp (4 * T * edgeTerm L a j r)) (gaussianReal 0 1))
    (hbd : ∀ j : Fin L, ∫ r, rexp (4 * T * edgeTerm L a j r) ∂(gaussianReal 0 1) ≤ 1 + ε) :
    Integrable (fun x => rexp (4 * T * edgeDev a x)) (couplingLaw L) ∧
    ∫ x, rexp (4 * T * edgeDev a x) ∂(couplingLaw L) ≤ rexp (4 * T * a) * rexp (L * ε) ∧
    Integrable (fun x => (rexp (2 * T * edgeDev a x) - 1) ^ 2) (couplingLaw L) ∧
    ∫ x, (rexp (2 * T * edgeDev a x) - 1) ^ 2 ∂(couplingLaw L) ≤
      2 * (rexp (2 * T * a) - 1) ^ 2 * rexp (L * ε) + 2 * (rexp (L * ε) - 1) := by
  obtain ⟨hPi, hPeq⟩ := integral_exp_edgeExcess (L := L) (4 * T) a hint
  set P := ∫ x, rexp (4 * T * edgeExcess a x) ∂(couplingLaw L) with hP
  have hPle : P ≤ rexp (L * ε) := by
    rw [hPeq]
    calc ∏ j, ∫ r, rexp (4 * T * edgeTerm L a j r) ∂(gaussianReal 0 1)
        ≤ ∏ _j : Fin L, (1 + ε) :=
          Finset.prod_le_prod₀ (fun j _ => integral_nonneg fun _ => (exp_pos _).le)
            (fun j _ => hbd j)
      _ = (1 + ε) ^ L := by simp
      _ ≤ rexp ε ^ L := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp ε]) L
      _ = rexp (L * ε) := (exp_nat_mul ε L).symm
  have hD : ∀ x : Fin L ⊕ Fin L → ℝ, edgeDev a x = a + edgeExcess a x := edgeDev_eq a
  -- first moment
  have hf1 : (fun x : Fin L ⊕ Fin L → ℝ => rexp (4 * T * edgeDev a x)) =
      fun x : Fin L ⊕ Fin L → ℝ => rexp (4 * T * a) * rexp (4 * T * edgeExcess a x) := by
    funext x
    rw [hD, ← exp_add]
    congr 1
    ring
  have hI1 : Integrable (fun x : Fin L ⊕ Fin L → ℝ => rexp (4 * T * edgeDev a x))
      (couplingLaw L) := by
    rw [hf1]
    exact hPi.const_mul _
  have hE1 : ∫ x, rexp (4 * T * edgeDev a x) ∂(couplingLaw L) = rexp (4 * T * a) * P := by
    rw [hf1, integral_const_mul]
  -- the pointwise bound for the second moment
  set p := rexp (2 * T * a) with hp
  have hpt : ∀ x : Fin L ⊕ Fin L → ℝ, (rexp (2 * T * edgeDev a x) - 1) ^ 2 ≤
      (2 * (p - 1) ^ 2 + 2) * rexp (4 * T * edgeExcess a x) - 2 := by
    intro x
    set q := rexp (2 * T * edgeExcess a x) with hq
    have hq1 : 1 ≤ q := one_le_exp (mul_nonneg (by positivity) (edgeExcess_nonneg a x))
    have hpq : rexp (2 * T * edgeDev a x) = p * q := by
      rw [hp, hq, ← exp_add, hD]
      congr 1
      ring
    have hq2 : rexp (4 * T * edgeExcess a x) = q ^ 2 := by
      rw [hq, sq, ← exp_add]
      congr 1
      ring
    rw [hpq, hq2]
    nlinarith [sq_nonneg ((p - 1) * q - (q - 1))]
  have hgi : Integrable
      (fun x : Fin L ⊕ Fin L → ℝ => (2 * (p - 1) ^ 2 + 2) * rexp (4 * T * edgeExcess a x) - 2)
      (couplingLaw L) := (hPi.const_mul _).sub (integrable_const _)
  have hfm : Measurable fun x : Fin L ⊕ Fin L → ℝ => (rexp (2 * T * edgeDev a x) - 1) ^ 2 :=
    (((measurable_edgeDev L a).const_mul (2 * T)).exp.sub_const 1).pow_const 2
  have hI2 : Integrable (fun x : Fin L ⊕ Fin L → ℝ => (rexp (2 * T * edgeDev a x) - 1) ^ 2)
      (couplingLaw L) :=
    hgi.mono' hfm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt x)
  refine ⟨hI1, ?_, hI2, ?_⟩
  · rw [hE1]
    exact mul_le_mul_of_nonneg_left hPle (exp_pos _).le
  · refine (integral_mono hI2 hgi hpt).trans ?_
    rw [integral_sub (hPi.const_mul _) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hP]
    have : 0 ≤ 2 * (p - 1) ^ 2 := by positivity
    nlinarith

/-! ### Sizes -/

/-- `T = Σ_b τ_b = (Σ_b β_b) · (2/log₂ L)^{2/3} · L^{1/6}`. -/
lemma sum_paperTauL_eq {n : ℕ} (β : Fin n → ℝ) (L : ℕ) :
    ∑ b, paperTauL β L b =
      (∑ b, β b) * ((2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 6 : ℝ)) := by
  simp only [paperTauL, EdgeBounds.paperTau, Finset.sum_mul, mul_assoc]

/-- `0 ≤ (2/log₂ L)^{2/3} ≤ 1` for `L ≥ 4`. -/
lemma paperTau_factor_mem {L : ℕ} (hL : 4 ≤ L) :
    0 ≤ (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) ∧ (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) ≤ 1 := by
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 2 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    norm_num
    linarith
  exact ⟨Real.rpow_nonneg (div_nonneg (by norm_num) (by linarith)) _,
    Real.rpow_le_one (div_nonneg (by norm_num) (by linarith))
      ((div_le_one (by linarith)).2 hlog) (by norm_num)⟩

/-- `(2/log₂ L)^{2/3} ≤ δ` once `L ≥ 2^{2/δ²}` (`0 < δ ≤ 1`). -/
lemma paperTau_factor_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {L : ℕ}
    (hL : (2 : ℝ) ^ (2 / δ ^ 2) ≤ L) : (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) ≤ δ := by
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hL
  have hlog : 2 / δ ^ 2 ≤ Real.logb 2 L :=
    (Real.le_logb_iff_rpow_le (by norm_num) hLpos).2 hL
  have hlogpos : 0 < Real.logb 2 L := lt_of_lt_of_le (by positivity) hlog
  set b := 2 / Real.logb 2 L with hb
  have hb0 : 0 ≤ b := by positivity
  have hbδ : b ≤ δ ^ 2 := by
    rw [hb, div_le_iff₀ hlogpos]
    rw [div_le_iff₀ (by positivity)] at hlog
    linarith
  set w := b ^ (2 / 3 : ℝ) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg hb0 _
  have hw3 : w ^ 3 = b ^ 2 := by
    rw [hw, ← Real.rpow_mul_natCast hb0]
    norm_num
  have h1 : w ^ 3 ≤ δ ^ 3 := by
    rw [hw3]
    have : b ^ 2 ≤ (δ ^ 2) ^ 2 := pow_le_pow_left₀ hb0 hbδ 2
    have h2 : (δ ^ 2) ^ 2 ≤ δ ^ 3 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
    linarith
  exact (pow_le_pow_iff_left₀ hw0 hδ0.le (by norm_num)).1 h1

/-- `e^x - 1 ≤ 2x` on `[0, 1]`. -/
lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : rexp x - 1 ≤ 2 * x := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have := (abs_le.1 h).2
  nlinarith

/-! ### Elementary inequalities for the asymptotics -/

lemma rpow_sixth_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ (1 / 6 : ℝ)) ^ k = x ^ ((1 / 6 : ℝ) * k) :=
  (Real.rpow_mul_natCast hx _ k).symm

/-- The scale `v = L^{1/6}`: `v⁶ = L`, `√L = v³`, `L^{-1/3} = v^{-2}`. -/
lemma scale_facts {x : ℝ} (hx : 0 < x) :
    0 < x ^ (1 / 6 : ℝ) ∧ (x ^ (1 / 6 : ℝ)) ^ 6 = x ∧ √x = (x ^ (1 / 6 : ℝ)) ^ 3 ∧
      x ^ (-(1 / 3 : ℝ)) = ((x ^ (1 / 6 : ℝ)) ^ 2)⁻¹ := by
  refine ⟨Real.rpow_pos_of_pos hx _, ?_, ?_, ?_⟩
  · rw [rpow_sixth_pow hx.le]
    norm_num
  · rw [rpow_sixth_pow hx.le, Real.sqrt_eq_rpow]
    norm_num
  · rw [rpow_sixth_pow hx.le, Real.rpow_neg hx.le]
    norm_num

lemma arith_sC {T B C₁ v s : ℝ} (hTv : T ≤ B * v) (hC₁ : 0 ≤ C₁)
    (hv1 : 1 ≤ v) (hvBC : 64 * B * C₁ ≤ v) (hs : v ^ 3 / 2 ≤ s) (hspos : 0 < s) :
    4 * T * C₁ / s ≤ 1 / 8 := by
  rw [div_le_iff₀ hspos]
  have h64 : 64 * B * C₁ ≤ v ^ 2 := hvBC.trans (le_self_pow₀ hv1 two_ne_zero)
  have hTC : T * C₁ ≤ B * v * C₁ := mul_le_mul_of_nonneg_right hTv hC₁
  have h3 : 64 * B * C₁ * v ≤ v ^ 2 * v := mul_le_mul_of_nonneg_right h64 (by linarith)
  have e1 : v ^ 2 * v = v ^ 3 := by ring
  have e2 : 64 * B * C₁ * v = 64 * (B * v * C₁) := by ring
  linarith

lemma arith_rho {C₁ ℓ v s Ka : ℝ} (hC₁ : 0 ≤ C₁) (hℓ : 0 ≤ ℓ) (hv : 0 < v)
    (hs : v ^ 3 / 2 ≤ s) (hspos : 0 < s) (hKa : 48 * C₁ ≤ Ka) :
    C₁ * (1 + 24 * ℓ) / s ≤ Ka * (1 + ℓ) / v ^ 3 := by
  rw [div_le_div_iff₀ hspos (by positivity)]
  have h1 : C₁ * (1 + 24 * ℓ) * v ^ 3 ≤ C₁ * (1 + 24 * ℓ) * (2 * s) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h' : C₁ * (1 + 24 * ℓ) ≤ 24 * C₁ * (1 + ℓ) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h' (by positivity : (0 : ℝ) ≤ 2 * s)
  have h3 : (48 * C₁) * ((1 + ℓ) * s) ≤ Ka * ((1 + ℓ) * s) :=
    mul_le_mul_of_nonneg_right hKa (by positivity)
  have e1 : 24 * C₁ * (1 + ℓ) * (2 * s) = (48 * C₁) * ((1 + ℓ) * s) := by ring
  have e2 : Ka * ((1 + ℓ) * s) = Ka * (1 + ℓ) * s := by ring
  linarith

lemma arith_tail {T B c v J ℓ : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hTv : T ≤ B * v)
    (hv1 : 1 ≤ v) (hJ : v ^ 6 ≤ 4 * J) (hℓ : ℓ ≤ 6 * v)
    (hM : 64 * (256 * B ^ 2 + 18) / c ^ 2 ≤ v) :
    16 * (4 * T) ^ 2 - c ^ 2 * J / 16 ≤ -(3 * ℓ) := by
  have hT2 : T ^ 2 ≤ (B * v) ^ 2 := pow_le_pow_left₀ hT0 hTv 2
  have hcJ : c ^ 2 * v ^ 6 ≤ c ^ 2 * (4 * J) := mul_le_mul_of_nonneg_left hJ (sq_nonneg c)
  have hMc : 64 * (256 * B ^ 2 + 18) ≤ v * c ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hM
  have hv4 : v ≤ v ^ 4 := le_self_pow₀ hv1 (by norm_num)
  have hv2 : v ≤ v ^ 2 := le_self_pow₀ hv1 (by norm_num)
  have e1 : c ^ 2 * v ≤ c ^ 2 * v ^ 4 := mul_le_mul_of_nonneg_left hv4 (sq_nonneg c)
  have e2 : 64 * (256 * B ^ 2 + 18) * v ^ 2 ≤ c ^ 2 * v ^ 4 * v ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg v)
  have e3 : c ^ 2 * v ^ 4 * v ^ 2 = c ^ 2 * v ^ 6 := by ring
  have e4 : (B * v) ^ 2 = B ^ 2 * v ^ 2 := by ring
  have e5 : (4 * T) ^ 2 = 16 * T ^ 2 := by ring
  have e6 : 0 ≤ B ^ 2 * v ^ 2 := by positivity
  nlinarith

lemma arith_bond_final {L : ℝ} (hL6 : 6 ≤ L) {E : ℝ} (hE : E ≤ -(3 * Real.log L)) :
    1 + 2 * rexp (1 / 8 - 24 * Real.log L / 8) + 3 * rexp E ≤ 1 + 1 / L ^ 2 := by
  have hLpos : 0 < L := by linarith
  have hexpL : rexp (-(3 * Real.log L)) = 1 / L ^ 3 := by
    rw [exp_neg, show 3 * Real.log L = ((3 : ℕ) : ℝ) * Real.log L by norm_num, exp_nat_mul,
      exp_log hLpos, one_div]
  have he18 : rexp (1 / 8) ≤ 3 / 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 8)
      (by rw [abs_of_pos (by norm_num)]; norm_num)
    have := (abs_le.1 h).2
    norm_num at this
    linarith
  have h1 : rexp (1 / 8 - 24 * Real.log L / 8) ≤ 3 / 2 * (1 / L ^ 3) := by
    rw [show 1 / 8 - 24 * Real.log L / 8 = 1 / 8 + -(3 * Real.log L) by ring, exp_add, hexpL]
    exact mul_le_mul_of_nonneg_right he18 (by positivity)
  have h2 : rexp E ≤ 1 / L ^ 3 := by
    rw [← hexpL]
    exact exp_le_exp.2 hE
  have hL3 : 6 * (1 / L ^ 3) ≤ 1 / L ^ 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : L ^ 3 = L * L ^ 2 := by ring
    have h := mul_le_mul_of_nonneg_right hL6 (by positivity : (0 : ℝ) ≤ L ^ 2)
    nlinarith
  linarith

lemma arith_E1 {y z : ℝ} (hy : y ≤ 1) (hz : z ≤ 1) : rexp y * rexp z ≤ 8 := by
  have he1 : rexp 1 ≤ 2.7182818286 := (Real.exp_one_lt_d9).le
  have h5 : rexp y * rexp z ≤ rexp 1 * rexp 1 :=
    mul_le_mul (exp_le_exp.2 hy) (exp_le_exp.2 hz) (exp_pos _).le (exp_pos _).le
  have h6 : rexp 1 * rexp 1 ≤ 2.7182818286 * 2.7182818286 :=
    mul_le_mul he1 he1 (exp_pos _).le (by norm_num)
  norm_num at h6
  linarith

lemma arith_E2 {X z u : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hXu : 24 * X ^ 2 ≤ u ^ 2) (hzu : z ≤ u ^ 2) :
    2 * (rexp X - 1) ^ 2 * rexp z + 2 * (rexp z - 1) ≤ 5 * u ^ 2 := by
  have hXe : rexp X - 1 ≤ 2 * X := exp_sub_one_le_two_mul hX0 hX1
  have hXe0 : 0 ≤ rexp X - 1 := by linarith [add_one_le_exp X]
  have hX2 : (rexp X - 1) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ hXe0 hXe 2
  have hz2 : rexp z - 1 ≤ 2 * z := exp_sub_one_le_two_mul hz0 hz1
  have he1 : rexp 1 ≤ 2.7182818286 := (Real.exp_one_lt_d9).le
  have hz3 : rexp z ≤ 3 := by linarith [exp_le_exp.2 hz1]
  have k1 : (rexp X - 1) ^ 2 * rexp z ≤ (2 * X) ^ 2 * 3 :=
    mul_le_mul hX2 hz3 (exp_pos _).le (by positivity)
  have e1 : (2 * X) ^ 2 * 3 = 12 * X ^ 2 := by ring
  linarith

lemma arith_Xu {B w Ka u : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hwB : 96 * B ^ 2 * Ka ^ 2 * w ≤ 1) :
    24 * (2 * (B * w * Ka * u)) ^ 2 ≤ u ^ 2 := by
  have h1 : 24 * (2 * (B * w * Ka * u)) ^ 2 = (96 * B ^ 2 * Ka ^ 2 * w) * w * u ^ 2 := by ring
  rw [h1]
  have h2 : (96 * B ^ 2 * Ka ^ 2 * w) * w ≤ 1 * 1 := mul_le_mul hwB hw1 hw0 (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg u)
  linarith

lemma arith_Lu {v ℓ : ℝ} (hv1 : 1 ≤ v) (hℓ : 0 ≤ ℓ) : 1 / v ^ 6 ≤ ((1 + ℓ) / v ^ 2) ^ 2 := by
  have hv0 : 0 < v := by linarith
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 1 ≤ (1 + ℓ) ^ 2 := by nlinarith
  have h2 : (v ^ 2) ^ 2 ≤ v ^ 6 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hv1 (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ v ^ 6)
  linarith

lemma arith_uv {v ℓ : ℝ} (hv1 : 1 ≤ v) (hℓv : ℓ ≤ 6 * v) : (1 + ℓ) / v ^ 2 * v ≤ 7 := by
  have hv0 : 0 < v := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hv2 : v ≤ v ^ 2 := le_self_pow₀ hv1 (by norm_num)
  have h1 : (1 + ℓ) * v ≤ (7 * v) * v := mul_le_mul_of_nonneg_right (by linarith) hv0.le
  have e1 : 7 * v * v = 7 * v ^ 2 := by ring
  linarith

/-- **One edge bond** at the scale `v = L^{1/6}`: `E e^{4T (|Δ_J| - a)⁺} ≤ 1 + L^{-2}`. -/
lemma edge_bond_bound {C₁ c B Ka T a v : ℝ} {J₀ J : ℕ} {L : ℝ}
    (hc : 0 < c) (hC₁0 : 0 ≤ C₁)
    (hwin : ∀ J : ℕ, J₀ ≤ J → ∀ r : ℝ, |r| ≤ c * √(J : ℝ) →
      |chiQuant J r - √(J : ℝ) - r / 2| ≤ C₁ * (1 + r ^ 2) / √(J : ℝ))
    (hJJ₀ : J₀ ≤ J) (hJ1 : 1 ≤ J) (hLJ : L ≤ 4 * J) (hL6 : 6 ≤ L)
    (hv1 : 1 ≤ v) (hv6 : v ^ 6 = L) (hℓv : Real.log L ≤ 6 * v)
    (hT0 : 0 ≤ T) (hTv : T ≤ B * v) (ha : a = Ka * (1 + Real.log L) / v ^ 3)
    (hKa : 48 * C₁ ≤ Ka) (hvBC : 64 * B * C₁ ≤ v) (hvM : 64 * (256 * B ^ 2 + 18) / c ^ 2 ≤ v) :
    Integrable (fun r => rexp (4 * T * max (|bondDefect J r| - a) 0)) (gaussianReal 0 1) ∧
    ∫ r, rexp (4 * T * max (|bondDefect J r| - a) 0) ∂(gaussianReal 0 1) ≤ 1 + 1 / L ^ 2 := by
  have hv0 : 0 < v := by linarith
  have hℓ0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hsqJpos : 0 < √(J : ℝ) := Real.sqrt_pos.2 hJpos
  have hsqJ : v ^ 3 / 2 ≤ √(J : ℝ) := by
    rw [Real.le_sqrt (by positivity) hJpos.le]
    have : (v ^ 3 / 2) ^ 2 = v ^ 6 / 4 := by ring
    rw [this, hv6]
    linarith
  have hKa0 : 0 ≤ Ka := by linarith
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact div_nonneg (mul_nonneg hKa0 (by linarith)) (by positivity)
  have hsC := arith_sC hTv hC₁0 hv1 hvBC hsqJ hsqJpos
  have hρ : C₁ * (1 + 24 * Real.log L) / √(J : ℝ) ≤ a := by
    rw [ha]
    exact arith_rho hC₁0 hℓ0 hv0 hsqJ hsqJpos hKa
  obtain ⟨hi, hI⟩ := bond_exp_bound hJ1 hC₁0 hc.le (by positivity : (0 : ℝ) ≤ 4 * T) ha0
    (hwin J hJJ₀) hsC hρ
  refine ⟨hi, hI.trans (arith_bond_final hL6 ?_)⟩
  exact arith_tail hc hT0 hTv hv1 (by rw [hv6]; exact hLJ) hℓv hvM

/-! ### The deliverable -/

/-- **Moments of the edge deviation, explicit constants.** For temperatures `β_b > 0`,
`T = Σ_b τ_b` (`τ_b = paperTauL β L b`) there is `Ka₀ > 0` such that for every `Ka ≥ Ka₀`, with
`a = Ka (1 + log L)/√L`, eventually in `L`:
`E e^{4TD} ≤ 8` and `E (e^{2TD} - 1)² ≤ 5 ((1 + log L) L^{-1/3})²` (`D = edgeDev a`). -/
theorem edgeDev_moments_explicit {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ Ka₀ : ℝ, 0 < Ka₀ ∧ ∀ Ka : ℝ, Ka₀ ≤ Ka → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      Integrable (fun x => rexp (4 * (∑ b, paperTauL β L b) *
        edgeDev (Ka * (1 + Real.log L) / √(L : ℝ)) x)) (couplingLaw L) ∧
      ∫ x, rexp (4 * (∑ b, paperTauL β L b) *
        edgeDev (Ka * (1 + Real.log L) / √(L : ℝ)) x) ∂(couplingLaw L) ≤ 8 ∧
      Integrable (fun x => (rexp (2 * (∑ b, paperTauL β L b) *
        edgeDev (Ka * (1 + Real.log L) / √(L : ℝ)) x) - 1) ^ 2) (couplingLaw L) ∧
      ∫ x, (rexp (2 * (∑ b, paperTauL β L b) *
        edgeDev (Ka * (1 + Real.log L) / √(L : ℝ)) x) - 1) ^ 2 ∂(couplingLaw L) ≤
        5 * ((1 + Real.log L) * (L : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
  obtain ⟨C, c, hc, J₀, hwin0⟩ := abs_chiQuant_sub_le gammaGaussWindow
  have hC₁0 : 0 ≤ |C| := abs_nonneg C
  have hwin : ∀ J : ℕ, J₀ ≤ J → ∀ r : ℝ, |r| ≤ c * √(J : ℝ) →
      |chiQuant J r - √(J : ℝ) - r / 2| ≤ |C| * (1 + r ^ 2) / √(J : ℝ) := by
    intro J hJ r hr
    refine (hwin0 J hJ r hr).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (Real.sqrt_nonneg _)
  generalize |C| = C₁ at hC₁0 hwin
  have hB0 : 0 ≤ ∑ b, β b := Finset.sum_nonneg fun b _ => (hβ b).le
  generalize hBdef : ∑ b, β b = B at hB0
  refine ⟨48 * C₁ + 1, by positivity, fun Ka hKa => ?_⟩
  have hKa0 : 0 < Ka := by linarith
  have hM0 : 0 ≤ 64 * (256 * B ^ 2 + 18) / c ^ 2 := by positivity
  have hBC : 0 ≤ 64 * B * C₁ := by positivity
  have hBK : 0 ≤ 28 * B * Ka := by positivity
  have hδ0 : 0 < 1 / (96 * B ^ 2 * Ka ^ 2 + 1) := by positivity
  have hδ1 : 1 / (96 * B ^ 2 * Ka ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 0 ≤ 96 * B ^ 2 * Ka ^ 2 := by positivity
    linarith
  generalize hδ : 1 / (96 * B ^ 2 * Ka ^ 2 + 1) = δ at hδ0 hδ1
  generalize hv₀ : 1 + 64 * B * C₁ + 28 * B * Ka + 64 * (256 * B ^ 2 + 18) / c ^ 2 = v₀
  have hv₀0 : 0 ≤ v₀ := by rw [← hv₀]; positivity
  refine ⟨4 * J₀ + 6 + ⌈v₀ ^ 6⌉₊ + ⌈(2 : ℝ) ^ (2 / δ ^ 2)⌉₊, fun L hL => ?_⟩
  have hL6 : 6 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL6' : (6 : ℝ) ≤ L := by exact_mod_cast hL6
  -- the temperature factor `w = (2/log₂ L)^{2/3}`
  obtain ⟨hw0, hw1⟩ := paperTau_factor_mem (L := L) (by omega)
  have hwδ : (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) ≤ δ := by
    refine paperTau_factor_le hδ0 hδ1 ?_
    calc (2 : ℝ) ^ (2 / δ ^ 2) ≤ (⌈(2 : ℝ) ^ (2 / δ ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ L := by exact_mod_cast (by omega : ⌈(2 : ℝ) ^ (2 / δ ^ 2)⌉₊ ≤ L)
  have hTeq := sum_paperTauL_eq β L
  rw [hBdef] at hTeq
  generalize (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) = w at hw0 hw1 hwδ hTeq
  -- the scale `v = L^{1/6}`
  obtain ⟨hv0, hv6, hv3, hv2⟩ := scale_facts hLpos
  have hvv₀ : v₀ ≤ (L : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 : v₀ ^ 6 ≤ ((L : ℝ) ^ (1 / 6 : ℝ)) ^ 6 := by
      rw [hv6]
      calc v₀ ^ 6 ≤ (⌈v₀ ^ 6⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ L := by exact_mod_cast (by omega : ⌈v₀ ^ 6⌉₊ ≤ L)
    exact (pow_le_pow_iff_left₀ hv₀0 hv0.le (by norm_num)).1 h1
  have hℓv : Real.log L ≤ 6 * (L : ℝ) ^ (1 / 6 : ℝ) := by
    have := Real.log_le_rpow_div hLpos.le (by norm_num : (0 : ℝ) < 1 / 6)
    linarith
  generalize (L : ℝ) ^ (1 / 6 : ℝ) = v at hv0 hv6 hv3 hv2 hTeq hvv₀ hℓv
  have hv1 : 1 ≤ v := by rw [← hv₀] at hvv₀; linarith
  have hvBC : 64 * B * C₁ ≤ v := by rw [← hv₀] at hvv₀; linarith
  have hvBK : 28 * B * Ka ≤ v := by rw [← hv₀] at hvv₀; linarith
  have hvM : 64 * (256 * B ^ 2 + 18) / c ^ 2 ≤ v := by rw [← hv₀] at hvv₀; linarith
  have hℓ0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  -- temperatures
  have hT0 : 0 ≤ ∑ b, paperTauL β L b := by rw [hTeq]; positivity
  have hTv : ∑ b, paperTauL β L b ≤ B * v := by
    rw [hTeq]
    have h1 : w * v ≤ 1 * v := mul_le_mul_of_nonneg_right hw1 hv0.le
    have h2 := mul_le_mul_of_nonneg_left h1 hB0
    linarith
  generalize ∑ b, paperTauL β L b = T at hT0 hTv hTeq ⊢
  -- the level `a`
  have ha_eq : Ka * (1 + Real.log L) / √(L : ℝ) = Ka * (1 + Real.log L) / v ^ 3 := by rw [hv3]
  have hTa : T * (Ka * (1 + Real.log L) / √(L : ℝ)) =
      B * w * Ka * ((1 + Real.log L) / v ^ 2) := by
    rw [hTeq, hv3]
    field_simp
  generalize Ka * (1 + Real.log L) / √(L : ℝ) = a at ha_eq hTa ⊢
  have ha0 : 0 ≤ a := by rw [ha_eq]; positivity
  -- one bond
  have hbond : ∀ j : Fin L,
      Integrable (fun r => rexp (4 * T * edgeTerm L a j r)) (gaussianReal 0 1) ∧
      ∫ r, rexp (4 * T * edgeTerm L a j r) ∂(gaussianReal 0 1) ≤ 1 + 1 / (L : ℝ) ^ 2 := by
    intro j
    by_cases hj : edgeCut L ≤ (j : ℕ)
    · have hfun : (fun r => rexp (4 * T * edgeTerm L a j r)) =
          fun r => rexp (4 * T * max (|bondDefect ((j : ℕ) + 1) r| - a) 0) := by
        funext r
        simp only [edgeTerm, hj, ↓reduceIte]
      rw [hfun]
      have hjL : L / 4 ≤ (j : ℕ) := hj
      have hLJ : (L : ℝ) ≤ 4 * (((j : ℕ) + 1 : ℕ) : ℝ) := by
        have : L ≤ 4 * ((j : ℕ) + 1) := by omega
        exact_mod_cast this
      exact edge_bond_bound hc hC₁0 hwin (by omega) (by omega) hLJ hL6' hv1 hv6 hℓv hT0 hTv
        ha_eq (by linarith) hvBC hvM
    · have hfun : (fun r => rexp (4 * T * edgeTerm L a j r)) = fun _ => 1 := by
        funext r
        simp only [edgeTerm, hj, ↓reduceIte, mul_zero, exp_zero]
      rw [hfun]
      refine ⟨integrable_const _, ?_⟩
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have : 0 ≤ 1 / (L : ℝ) ^ 2 := by positivity
      linarith
  obtain ⟨hI1, hE1, hI2, hE2⟩ := edgeDev_moments_core (L := L) (T := T) (a := a)
    (ε := 1 / (L : ℝ) ^ 2) hT0 (by positivity) (fun j => (hbond j).1) (fun j => (hbond j).2)
  have hLε : (L : ℝ) * (1 / (L : ℝ) ^ 2) = 1 / L := by field_simp
  rw [hLε] at hE1 hE2
  have hL1 : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one hLpos]; linarith
  have hL0 : 0 ≤ 1 / (L : ℝ) := by positivity
  -- the goal in terms of `u = (1 + log L)/v²`
  rw [hv2, ← div_eq_mul_inv]
  have hLu := arith_Lu hv1 hℓ0
  rw [hv6] at hLu
  have huv := arith_uv hv1 hℓv
  have hu0 : 0 ≤ (1 + Real.log L) / v ^ 2 := by positivity
  generalize (1 + Real.log L) / v ^ 2 = u at hTa hLu huv hu0 ⊢
  -- `T a = B w Ka u ≤ B Ka u ≤ 1/4`
  have hBKu0 : 0 ≤ B * Ka * u := by positivity
  have hTa2 : T * a ≤ B * Ka * u := by
    have h1 := mul_le_mul_of_nonneg_left hw1 hBKu0
    have e : B * w * Ka * u = B * Ka * u * w := by ring
    linarith
  have hTa3 : 4 * (B * Ka * u) ≤ 1 := by
    have h2 : 4 * (B * Ka * u) * v ≤ 1 * v := by
      have := mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ 4 * B * Ka)
      have e : 4 * (B * Ka * u) * v = 4 * B * Ka * (u * v) := by ring
      linarith
    exact le_of_mul_le_mul_right h2 hv0
  have hTa1 : 4 * T * a ≤ 1 := by
    have e : 4 * T * a = 4 * (T * a) := by ring
    linarith
  refine ⟨hI1, hE1.trans (arith_E1 hTa1 hL1), hI2, hE2.trans ?_⟩
  have hwB : 96 * B ^ 2 * Ka ^ 2 * w ≤ 1 := by
    rw [← hδ, le_div_iff₀ (by positivity)] at hwδ
    have e : w * (96 * B ^ 2 * Ka ^ 2 + 1) = 96 * B ^ 2 * Ka ^ 2 * w + w := by ring
    linarith
  have hX : 2 * T * a = 2 * (B * w * Ka * u) := by rw [mul_assoc, hTa]
  have hX0 : 0 ≤ 2 * T * a := by positivity
  have hX1 : 2 * T * a ≤ 1 := by linarith
  rw [hX] at hX0 hX1 ⊢
  exact arith_E2 hX0 hX1 hL0 hL1 (arith_Xu hw0 hw1 hwB) hLu

/-- **Moments of the edge deviation** (PROOF_I5prime.md §7, step 3). For temperatures `β_b > 0`
there are `K > 0` and `L₀` such that for `L ≥ L₀`, with `a = K (1 + log L)/√L` and
`T = Σ_b τ_b`: `E e^{4TD} ≤ K` and `E (e^{2TD} - 1)² ≤ K ((1 + log L) L^{-1/3})²`. -/
theorem edgeDev_moments {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ K : ℝ, 0 < K ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      let a := K * (1 + Real.log L) / Real.sqrt L
      let T := ∑ b, paperTauL β L b
      Integrable (fun x => Real.exp (4 * T * edgeDev a x)) (couplingLaw L) ∧
      ∫ x, Real.exp (4 * T * edgeDev a x) ∂(couplingLaw L) ≤ K ∧
      Integrable (fun x => (Real.exp (2 * T * edgeDev a x) - 1) ^ 2) (couplingLaw L) ∧
      ∫ x, (Real.exp (2 * T * edgeDev a x) - 1) ^ 2 ∂(couplingLaw L) ≤
        K * ((1 + Real.log L) * (L : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
  obtain ⟨Ka₀, hKa₀, h⟩ := edgeDev_moments_explicit β hβ
  obtain ⟨L₀, hL₀⟩ := h (Ka₀ + 8) (by linarith)
  refine ⟨Ka₀ + 8, by linarith, L₀, fun L hL => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hL₀ L hL
  have hu : 0 ≤ ((1 + Real.log L) * (L : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := sq_nonneg _
  refine ⟨h1, h2.trans (by linarith), h3, h4.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) hu

end MellinAveraging.I5Compare

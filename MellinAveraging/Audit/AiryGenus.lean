import MellinAveraging.Audit.AiryGenusDecomp
import MellinAveraging.AiryExpansion.GenusInput
import MellinAveraging.AiryExpansion.Entire

/-!
# The Airy genus expansion for any number of boundaries (proof of `AiryGenusExpansion`)

`MellinAveraging.AiryExpansion.AiryGenusExpansion` (the genus expansion and the slow-variation
bound of `m_B(u) = airyMomentB β u` for every `n` and every `β > 0`) was used as a hypothesis;
the project proved it only for `n ≤ 2`. Here it is proved for all `n`
(`airyGenusExpansion`), via `hasEntireRep_airyMomentB`: `m_B(u) = u^n Φ(1/u)` on `u ≥ 1` with
`Φ` entire. The steps:

1. **Leibniz** (`corrIntegral_eq_sum_permTrace`): `∫ ∏ e^{τ_i x_i} det[K(x_i,x_j)] dx =
   ∑_σ sgn σ · Tr_σ(τ)`, with `Tr_σ` the permutation traces of `AiryExpansion/PermTrace.lean`.
2. **Scaling** (`permTrace_scaled`): at block temperatures `τ_i = c_i ε`, `ε = (2/u)^{2/3}`,
   substituting `t = √ε s` in the orthant formula `permTrace_eq_orthant`,
   `Tr_σ(c ε) = [∏_i e^{c_i³ z²/3}/(2√(π c_i))] · J(z)`, `z = 1/u`, with
   `J(z) = ∫_{(0,∞)^ι} exp(-z ∑_i (c_i + c_{σ i}) s_i - ∑_i (s_{σ⁻¹ i} - s_i)²/(4 c_i)) ds`.
3. **Key lemma** (`exists_entire_gInt`, files `AiryGenusKey.lean`, `AiryGenusDecomp.lean`):
   `z^{|ι|} J(z)` is the restriction to `z > 0` of an entire function.
4. **Assembly** with the closure properties of `HasEntireRep` (`AiryExpansion/Entire.lean`).
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real

namespace MellinAveraging.Audit

open MellinAveraging.AiryExpansion MellinAveraging.Airy

/-! ### Step 1: Leibniz expansion of the correlation integral -/

theorem airyKernel_symm (x y : ℝ) : airyKernel x y = airyKernel y x := by
  unfold airyKernel
  congr 1
  funext t
  ring

/-- `∫ ∏_i e^{τ_i x_i} det[K(x_i, x_j)] dx = ∑_σ sgn σ · Tr_σ(τ)`. -/
theorem corrIntegral_eq_sum_permTrace {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) :
    corrIntegral τ = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * permTrace σ τ := by
  unfold corrIntegral permTrace
  have hpt : ∀ x : ι → ℝ, (∏ i, Real.exp (τ i * x i)) *
      (Matrix.of fun i j => airyKernel (x i) (x j)).det =
        ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * permTraceIntegrand σ τ x := by
    intro x
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold permTraceIntegrand
    rw [Finset.prod_mul_distrib]
    simp only [Matrix.of_apply]
    rw [show ∏ i, airyKernel (x (σ i)) (x i) = ∏ i, airyKernel (x i) (x (σ i)) from
      Finset.prod_congr rfl fun i _ => airyKernel_symm _ _]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun σ _ => (integrable_permTraceIntegrand σ hτ).const_mul _]
  simp_rw [integral_const_mul]

/-! ### Step 2: scaling -/

/-- The coupling `ε = (2/u)^{2/3}`. -/
def epsU (u : ℝ) : ℝ := (2 / u) ^ ((2 : ℝ) / 3)

theorem epsU_pos {u : ℝ} (hu : 0 < u) : 0 < epsU u := Real.rpow_pos_of_pos (by positivity) _

theorem epsU_mul_sqrt {u : ℝ} (hu : 0 < u) : epsU u * √(epsU u) = 2 / u := by
  have h2u : 0 < 2 / u := by positivity
  unfold epsU
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h2u.le, ← Real.rpow_add h2u]
  norm_num

theorem epsU_cube {u : ℝ} (hu : 0 < u) : epsU u ^ 3 = (2 / u) ^ 2 := by
  have h2u : 0 < 2 / u := by positivity
  unfold epsU
  rw [← Real.rpow_natCast, ← Real.rpow_mul h2u.le]
  norm_num

/-- `∫_{orthant} G = R^{|ι|} ∫_{orthant} G(R s) ds` for `R > 0`. -/
theorem setIntegral_orthant_smul {ι : Type*} [Fintype ι] (G : (ι → ℝ) → ℝ) {R : ℝ}
    (hR : 0 < R) :
    ∫ t in orthant ι, G t = R ^ Fintype.card ι * ∫ s in orthant ι, G (R • s) := by
  rw [← integral_indicator measurableSet_orthant, ← integral_indicator measurableSet_orthant]
  have h := Measure.integral_comp_smul (volume : Measure (ι → ℝ)) ((orthant ι).indicator G) R
  have hind : ∀ s : ι → ℝ, (orthant ι).indicator G (R • s) =
      (orthant ι).indicator (fun s => G (R • s)) s := by
    intro s
    have hmem : R • s ∈ orthant ι ↔ s ∈ orthant ι := by
      simp only [orthant, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioi, Pi.smul_apply,
        smul_eq_mul]
      exact forall_congr' fun i => mul_pos_iff_of_pos_left hR
    by_cases hs : s ∈ orthant ι
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hmem.mpr hs)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun h => hs (hmem.mp h))]
  simp_rw [hind] at h
  rw [h, Module.finrank_fintype_fun_eq_card, smul_eq_mul, ← mul_assoc,
    abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), one_mul]

/-- The quadratic part `Q_σ(s) = ∑_i (s_{σ⁻¹ i} - s_i)² / (4 c_i)`. -/
def permQ {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (c : ι → ℝ) (s : ι → ℝ) : ℝ :=
  ∑ i, (s (σ.symm i) - s i) ^ 2 / (4 * c i)

/-- The linear coefficients `c_i + c_{σ i}`. -/
def permL {ι : Type*} (σ : Equiv.Perm ι) (c : ι → ℝ) (i : ι) : ℝ := c i + c (σ i)

/-- The prefactor `∏_i e^{c_i³ z²/3} / (2 √(π c_i))`. -/
def permPre {ι : Type*} [Fintype ι] (c : ι → ℝ) (z : ℝ) : ℝ :=
  ∏ i, Real.exp (c i ^ 3 * z ^ 2 / 3) / (2 * √(π * c i))

/-- **Scaling**: `Tr_σ(c ε) = [∏_i e^{c_i³ z²/3}/(2√(π c_i))] · J(z)`, `z = 1/u`. -/
theorem permTrace_scaled {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) {u : ℝ} (hu : 0 < u) :
    permTrace σ (fun i => c i * epsU u) = permPre c u⁻¹ * gInt (permL σ c) (permQ σ c) u⁻¹ := by
  have hε := epsU_pos hu
  have hεR := epsU_mul_sqrt hu
  have hcube := epsU_cube hu
  set ε := epsU u with hεdef
  set R := √ε with hRdef
  have hR : 0 < R := Real.sqrt_pos.mpr hε
  have hRR : R ^ 2 = ε := Real.sq_sqrt hε.le
  have hτ : ∀ i, 0 < c i * ε := fun i => mul_pos (hc i) hε
  rw [permTrace_eq_orthant σ hτ, setIntegral_orthant_smul _ hR]
  have hre : ∀ s : ι → ℝ, ∑ i, c (σ i) * s i = ∑ i, c i * s (σ.symm i) := by
    intro s
    rw [← Equiv.sum_comp σ (fun i => c i * s (σ.symm i))]
    simp
  have hterm : ∀ (s : ι → ℝ) (i : ι),
      -(c i * ε * ((R • s) (σ.symm i) + (R • s) i) / 2) -
        ((R • s) (σ.symm i) - (R • s) i) ^ 2 / (4 * (c i * ε)) =
      -(u⁻¹ * (c i * s (σ.symm i) + c i * s i)) - (s (σ.symm i) - s i) ^ 2 / (4 * c i) := by
    intro s i
    simp only [Pi.smul_apply, smul_eq_mul]
    have hci := (hc i).ne'
    have e1 : c i * ε * (R * s (σ.symm i) + R * s i) / 2 =
        c i * (ε * R) * (s (σ.symm i) + s i) / 2 := by ring
    have e2 : (R * s (σ.symm i) - R * s i) ^ 2 / (4 * (c i * ε)) =
        R ^ 2 * (s (σ.symm i) - s i) ^ 2 / (4 * (c i * ε)) := by ring
    rw [e1, e2, hεR, hRR]
    field_simp
  have hint : ∀ s : ι → ℝ, orthantIntegrand σ (fun i => c i * ε) (R • s) =
      Real.exp (-(u⁻¹ * ∑ i, permL σ c i * s i) - permQ σ c s) := by
    intro s
    unfold orthantIntegrand lapP permQ permL
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_congr rfl fun i _ => hterm s i, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 3
    rw [Finset.sum_add_distrib, ← hre s]
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hpre : (∏ i, lapE (c i * ε)) * R ^ Fintype.card ι = permPre c u⁻¹ := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    unfold permPre
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold lapE
    have hci := hc i
    rw [show π * (c i * ε) = (π * c i) * ε by ring, Real.sqrt_mul (by positivity) ε, ← hRdef]
    have hc3 : (c i * ε) ^ 3 / 12 = c i ^ 3 * u⁻¹ ^ 2 / 3 := by
      rw [mul_pow, hcube]
      field_simp
      ring
    rw [hc3]
    have : 0 < √(π * c i) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  simp_rw [hint]
  rw [← mul_assoc, hpre]
  rfl

/-! ### Admissibility of `Q_σ` -/

theorem admQ_permQ {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) : AdmQ (permQ σ c) where
  cont := by
    unfold permQ
    exact continuous_finsetSum _ fun i _ => by fun_prop
  nonneg := fun s => Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by linarith [hc i])
  smul := fun a s => by
    unfold permQ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  ker := fun v hv x t => by
    have hz : ∀ i, v (σ.symm i) = v i := by
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        div_nonneg (sq_nonneg (v (σ.symm i) - v i)) (by linarith [hc i]))).mp hv i
        (Finset.mem_univ _)
      have h4 : (4 * c i) ≠ 0 := by linarith [hc i]
      have h2 : (v (σ.symm i) - v i) ^ 2 = 0 := by
        rcases div_eq_zero_iff.mp h with h | h
        · exact h
        · exact absurd h h4
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      linarith
    unfold permQ
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz i]
    ring

/-! ### Step 4: assembly -/

theorem hasEntireRep_of_entire {f : ℝ → ℝ} {Ψ : ℂ → ℂ} (hΨ : Differentiable ℂ Ψ)
    (h : ∀ u : ℝ, 1 ≤ u → (f u : ℂ) = Ψ (u : ℂ)⁻¹) : HasEntireRep f 0 :=
  ⟨Ψ, hΨ, fun u hu => by rw [h u hu]; simp⟩

theorem hasEntireRep_permPre {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    HasEntireRep (fun u => permPre c u⁻¹) 0 := by
  refine hasEntireRep_of_entire (Ψ := fun w => ∏ i, Complex.exp (((c i ^ 3 / 3 : ℝ) : ℂ) * w ^ 2) *
    ((1 / (2 * √(π * c i)) : ℝ) : ℂ)) ?_ ?_
  · exact Differentiable.fun_finsetProd fun i _ => by fun_prop
  · intro u _
    unfold permPre
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : ((c i ^ 3 / 3 : ℝ) : ℂ) * ((u : ℂ)⁻¹) ^ 2 = ((c i ^ 3 * u⁻¹ ^ 2 / 3 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    ring

theorem hasEntireRep_gInt {ι : Type*} [Fintype ι] {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    {Q : (ι → ℝ) → ℝ} (hQ : AdmQ Q) :
    HasEntireRep (fun u => gInt L Q u⁻¹) (Fintype.card ι) := by
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_entire_gInt hL hQ
  refine ⟨Φ, hΦ, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have h := hΦeq u⁻¹ (inv_pos.mpr hu0)
  rw [Complex.ofReal_inv] at h
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  rw [← h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu', one_pow, one_mul]

/-- Each permutation trace at the scaled temperatures is `u^{|ι|} Φ(1/u)`. -/
theorem hasEntireRep_permTrace {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) :
    HasEntireRep (fun u => permTrace σ (fun i => c i * epsU u)) (Fintype.card ι) := by
  have h := (hasEntireRep_permPre c).mul
    (hasEntireRep_gInt (L := permL σ c) (fun i => add_pos (hc i) (hc (σ i))) (admQ_permQ σ hc))
  rw [zero_add] at h
  exact h.congr fun u hu => permTrace_scaled σ hc (by linarith)

/-- The `|ι|`-point correlation integral at temperatures `c_i (2/u)^{2/3}` is `u^{|ι|} Φ(1/u)`. -/
theorem hasEntireRep_corrIntegral {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) :
    HasEntireRep (fun u => corrIntegral (fun i => c i * epsU u)) (Fintype.card ι) := by
  have h := HasEntireRep.finset_sum Finset.univ
    (fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm ι))) =>
      (hasEntireRep_permTrace σ hc).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
  refine h.congr fun u hu => ?_
  exact corrIntegral_eq_sum_permTrace fun i => mul_pos (hc i) (epsU_pos (by linarith))

/-- **Entire representation of the Airy moments**: for every `n` and `β > 0`,
`m_B(u) = u^n Φ(1/u)` on `u ≥ 1` with `Φ` entire. -/
theorem hasEntireRep_airyMomentB {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ a, 0 < β a) :
    HasEntireRep (airyMomentB β) n := by
  have h : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
      HasEntireRep (fun u => corrIntegral (ι := {b // b ∈ P.parts})
        (fun b => (∑ a ∈ b.1, β a) * epsU u)) n := by
    intro P
    have hc : ∀ b : {b // b ∈ P.parts}, 0 < ∑ a ∈ b.1, β a := fun b =>
      Finset.sum_pos (fun a _ => hβ a) (P.nonempty_of_mem_parts b.2)
    refine (hasEntireRep_corrIntegral hc).mono ?_
    rw [Fintype.card_coe]
    simpa using P.card_parts_le_card
  refine (HasEntireRep.finset_sum Finset.univ fun P _ => h P).congr fun u _ => ?_
  unfold airyMomentB airyMoment
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  funext b
  rw [Finset.sum_mul]
  rfl

/-- **The Airy genus expansion `AiryGenusExpansion`, proved** (no hypotheses): for every set of
`n` thermal boundaries at positive temperatures, `m_B(u)` has the large-`u` expansion
`∑_{k ≥ -n} f_{B,k} u^{-k}` with `O(u^{-N-1})` remainders, and
`|m_B(u) - m_B(t)| ≤ K (2+u)^p (u - t)`. -/
theorem airyGenusExpansion : AiryGenusExpansion where
  expansion n β hβ := by
    obtain ⟨f, hf⟩ := (hasEntireRep_airyMomentB hβ).airyInputs
    exact ⟨f, hf.expansion⟩
  slow n β hβ := by
    obtain ⟨f, hf⟩ := (hasEntireRep_airyMomentB hβ).airyInputs
    exact hf.slow

end MellinAveraging.Audit

#print axioms MellinAveraging.Audit.airyGenusExpansion

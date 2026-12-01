import Mathlib

/-!
# Off-diagonal entries of the tridiagonal GUE model at large index

In the Dumitriu–Edelman tridiagonal model of the GUE (paper normalization
`⟨G_ii²⟩ = ⟨|G_ij|²⟩ = 1`) the off-diagonal entries are `b_k = χ_{2k}/√2 = √(½ ∑_{i<2k} g_i²)`
with `g_i` i.i.d. unit Gaussians (`offDiag`).

* `integral_sq_gaussianReal`, `integral_pow_four_gaussianReal`: `E g² = 1`, `E g⁴ = 3`.
* `offDiag_sub_sqrt_tendstoInDistribution`: `b_k - √k → r/2` in distribution with `r ~ N(0,1)`,
  i.e. `b_k ≃ √k + r_k/2` at large `k` (central limit theorem for `∑ g_i²` plus Slutsky).
-/

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology NNReal ENNReal

namespace MellinAveraging.GUE

noncomputable section

/-! ### Second and fourth moments of a unit Gaussian -/

private lemma hasDerivAt_mul_gauss {p : ℝ → ℝ} {p' t : ℝ} (hp : HasDerivAt p p' t) :
    HasDerivAt (fun s => p s * rexp (s ^ 2 / 2)) ((p' + p t * t) * rexp (t ^ 2 / 2)) t := by
  have he : HasDerivAt (fun s => rexp (s ^ 2 / 2)) (rexp (t ^ 2 / 2) * t) t := by
    have := ((hasDerivAt_pow 2 t).div_const 2).exp
    convert this using 1
    push_cast
    ring
  convert hp.mul he using 1
  ring

private lemma deriv_gauss_1 :
    deriv (fun t : ℝ => rexp (t ^ 2 / 2)) = fun t => t * rexp (t ^ 2 / 2) := by
  funext t
  have := hasDerivAt_mul_gauss (hasDerivAt_const t (1 : ℝ))
  simp only [one_mul, zero_add] at this
  exact this.deriv

private lemma deriv_gauss_2 :
    deriv (fun t : ℝ => t * rexp (t ^ 2 / 2)) = fun t => (1 + t ^ 2) * rexp (t ^ 2 / 2) := by
  funext t
  have := hasDerivAt_mul_gauss (hasDerivAt_id' t)
  rw [this.deriv]
  ring

private lemma deriv_gauss_3 :
    deriv (fun t : ℝ => (1 + t ^ 2) * rexp (t ^ 2 / 2))
      = fun t => (3 * t + t ^ 3) * rexp (t ^ 2 / 2) := by
  funext t
  have hp : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    have := (hasDerivAt_pow 2 t).const_add 1
    convert this using 1
    norm_num
  rw [(hasDerivAt_mul_gauss hp).deriv]
  ring

private lemma deriv_gauss_4 :
    deriv (fun t : ℝ => (3 * t + t ^ 3) * rexp (t ^ 2 / 2))
      = fun t => (3 + 6 * t ^ 2 + t ^ 4) * rexp (t ^ 2 / 2) := by
  funext t
  have hp : HasDerivAt (fun s : ℝ => 3 * s + s ^ 3) (3 + 3 * t ^ 2) t := by
    have := ((hasDerivAt_id' t).const_mul 3).add (hasDerivAt_pow 3 t)
    convert this using 1
    norm_num
  rw [(hasDerivAt_mul_gauss hp).deriv]
  ring

/-- `E[g²] = 1` for a unit Gaussian. -/
lemma integral_sq_gaussianReal : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h : ∫ x, x ^ 2 ∂(gaussianReal 0 1)
      = iteratedDeriv 2 (mgf (fun x ↦ x) (gaussianReal 0 1)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [h, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_gauss_1, deriv_gauss_2]
  simp

/-- `E[g⁴] = 3` for a unit Gaussian. -/
lemma integral_pow_four_gaussianReal : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h : ∫ x, x ^ 4 ∂(gaussianReal 0 1)
      = iteratedDeriv 4 (mgf (fun x ↦ x) (gaussianReal 0 1)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [h, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_gauss_1, deriv_gauss_2, deriv_gauss_3, deriv_gauss_4]
  simp

/-! ### Convergence in distribution with a change of limit variable -/

/-- Convergence in distribution only depends on the law of the limit. -/
lemma tendstoInDistribution_of_map_eq {ι Ω' Ω'' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {m'' : MeasurableSpace Ω''} {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']
    {X : (i : ι) → Ω i → ℝ} {l : Filter ι} {Z : Ω' → ℝ} {Z' : Ω'' → ℝ}
    (h : TendstoInDistribution X l Z μ μ') (hZ' : AEMeasurable Z' μ'')
    (heq : μ''.map Z' = μ'.map Z) : TendstoInDistribution X l Z' μ μ'' where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := hZ'
  tendsto := by
    convert h.tendsto using 2
    congr 1
    apply Subtype.ext
    exact heq

/-! ### The off-diagonal entries `χ_{2k}/√2` -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The `k`-th off-diagonal entry `χ_{2k}/√2 = √(½ ∑_{i<2k} g_i²)` of the Dumitriu–Edelman
tridiagonal model of the GUE (normalization `⟨G_ii²⟩ = ⟨|G_ij|²⟩ = 1`), built from unit
Gaussians `g_i`: it is the norm of a vector of `k` standard complex Gaussians whose real and
imaginary parts `g_i/√2` have variance `1/2`. -/
def offDiag (g : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  √((∑ i ∈ range (2 * k), g i ω ^ 2) / 2)

/-- The function `u ↦ 1/(√2 (√u + 1))`, which converts the CLT fluctuation of `∑ g_i²` into the
fluctuation of its square root. -/
private def sqrtFactor (u : ℝ) : ℝ := 1 / (√2 * (√u + 1))

private lemma continuous_sqrtFactor : Continuous sqrtFactor := by
  unfold sqrtFactor
  refine Continuous.div continuous_const (by fun_prop) (fun u => ?_)
  have h2 : 0 < √(2 : ℝ) := by positivity
  have : 0 ≤ √u := Real.sqrt_nonneg u
  positivity

private lemma sqrtFactor_one : sqrtFactor 1 = 1 / (2 * √2) := by
  unfold sqrtFactor
  rw [Real.sqrt_one]
  ring

/-- The algebraic identity `√(S/2) - √k = F(S/(2k)) · (S - 2k)/√(2k)`. -/
private lemma offDiag_identity (S : ℝ) (hS : 0 ≤ S) (k : ℕ) (hk0 : k = 0 → S = 0) :
    √(S / 2) - √(k : ℝ) =
      sqrtFactor (((2 * k : ℕ) : ℝ)⁻¹ * S) *
        ((√((2 * k : ℕ) : ℝ))⁻¹ * (S - ((2 * k : ℕ) : ℝ) * 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hk0 rfl]
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    set u : ℝ := ((2 * k : ℕ) : ℝ)⁻¹ * S with hu
    have hu0 : 0 ≤ u := by positivity
    have hSu : S = 2 * k * u := by
      rw [hu]; push_cast; field_simp
    set r := √u with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg u
    have hr2 : r ^ 2 = u := Real.sq_sqrt hu0
    have h1 : √(S / 2) = √(k : ℝ) * r := by
      rw [hSu, show 2 * (k : ℝ) * u / 2 = k * u by ring, Real.sqrt_mul hkpos.le]
    have h2 : √(((2 * k : ℕ) : ℝ)) = √2 * √(k : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (by norm_num)]
    have hs2 : 0 < √(2 : ℝ) := by positivity
    have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hkpos
    have hs2sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsksq : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hkpos.le
    rw [h1, h2]
    unfold sqrtFactor
    rw [← hr]
    push_cast
    rw [hSu, ← hr2]
    field_simp
    linear_combination (√(k:ℝ) ^ 2 * r ^ 2 - √(k:ℝ) ^ 2) * hs2sq +
      (2 * r ^ 2 - 2) * hsksq

/-- **Off-diagonal entries of the tridiagonal GUE model** (Dumitriu–Edelman, `β = 2`).
If `g_0, g_1, …` are independent unit Gaussians, the off-diagonal entries
`b_k = χ_{2k}/√2 = √(½ ∑_{i<2k} g_i²)` satisfy `b_k - √k → r/2` in distribution, with `r` a unit
Gaussian: at large `k`, `b_k ≃ √k + r_k/2`. -/
theorem offDiag_sub_sqrt_tendstoInDistribution (g : ℕ → Ω → ℝ)
    (hlaw : ∀ i, HasLaw (g i) (gaussianReal 0 1) P) (hind : iIndepFun g P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {r : Ω' → ℝ} (hr : HasLaw r (gaussianReal 0 1) P') :
    TendstoInDistribution (fun k ω => offDiag g k ω - √(k : ℝ)) atTop (fun ω' => r ω' / 2)
      (fun _ => P) P' := by
  set X : ℕ → Ω → ℝ := fun i ω => g i ω ^ 2 with hXdef
  have hmeas : ∀ i, AEMeasurable (g i) P := fun i => (hlaw i).aemeasurable
  have hXmeas : ∀ i, AEMeasurable (X i) P := fun i => (hmeas i).pow_const 2
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    (IdentDistrib.mk (hlaw i).aemeasurable (hlaw 0).aemeasurable
      ((hlaw i).map_eq.trans (hlaw 0).map_eq.symm)).comp (measurable_id.pow_const 2)
  have hindX : iIndepFun X P := hind.comp (fun _ x => x ^ 2) (fun _ => measurable_id.pow_const 2)
  have hE1 : P[X 0] = 1 := by
    have := (hlaw 0).integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [integral_sq_gaussianReal] at this
    exact this
  have hint4 : Integrable (fun x : ℝ => (x ^ 2) ^ 2) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((4 : ℕ) : ℝ≥0∞) (by simp)).integrable_norm_pow
      (by norm_num)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [id, Real.norm_eq_abs]
    rw [← pow_mul, show 2 * 2 = 4 by rfl, Even.pow_abs ⟨2, rfl⟩]
  have hE2 : P[X 0 ^ 2] = 3 := by
    have := (hlaw 0).integral_comp (f := fun x : ℝ => (x ^ 2) ^ 2) (by fun_prop)
    have h4 : ∫ x, (x ^ 2) ^ 2 ∂(gaussianReal 0 1) = 3 := by
      rw [← integral_pow_four_gaussianReal]
      congr 1
      funext x
      ring
    rw [h4] at this
    exact this
  have hMemLp : MemLp (X 0) 2 P := by
    rw [memLp_two_iff_integrable_sq (hXmeas 0).aestronglyMeasurable]
    exact (hlaw 0).integrable_comp hint4
  have hVar : Var[X 0; P] = 2 := by
    rw [variance_eq_sub hMemLp, hE2, hE1]
    norm_num
  -- the central limit theorem for `∑ g_i²`
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := gaussianReal 0 2) (Y := id)
    (by rw [hVar]; convert HasLaw.id; simp) hMemLp hindX hident
  have h2k : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k two_pos) tendsto_id
  have hW : TendstoInDistribution
      (fun k ω => (√((2 * k : ℕ) : ℝ))⁻¹ *
        (∑ i ∈ range (2 * k), X i ω - ((2 * k : ℕ) : ℝ) * P[X 0]))
      atTop id (fun _ => P) (gaussianReal 0 2) :=
    ⟨fun k => hclt.forall_aemeasurable (2 * k), hclt.aemeasurable_limit,
      hclt.tendsto.comp h2k⟩
  -- the law of large numbers for the prefactor
  set C : ℕ → Ω → ℝ :=
    fun k ω => sqrtFactor (((2 * k : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (2 * k), X i ω) with hCdef
  have hCmeas : ∀ k, AEMeasurable (C k) P := fun k =>
    continuous_sqrtFactor.measurable.comp_aemeasurable
      (aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun i _ => hXmeas i))
  have hslln := strong_law_ae X (hMemLp.integrable one_le_two)
    (fun i j hij => hindX.indepFun hij) hident
  have hC : TendstoInMeasure P C atTop (fun _ => 1 / (2 * √2)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun k => (hCmeas k).aestronglyMeasurable) ?_
    filter_upwards [hslln] with ω hω
    have := (continuous_sqrtFactor.tendsto 1).comp ((hE1 ▸ hω).comp h2k)
    rw [← sqrtFactor_one]
    exact this
  -- Slutsky
  have hS := hW.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1) (by fun_prop) hC hCmeas
  -- identify the limit law: both sides are `N(0, 1/4)`
  have hlim : P'.map (fun ω' => r ω' / 2)
      = (gaussianReal 0 2).map (fun x => (1 / (2 * √2)) * id x) := by
    have e1 : P'.map (fun ω' => r ω' / 2) = (gaussianReal 0 1).map (fun x => (1 / 2) * x) := by
      rw [← hr.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hr.aemeasurable]
      congr 1
      funext x
      simp only [Function.comp_apply]
      ring
    rw [e1]
    simp only [id]
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, NNReal.coe_ofNat]
      have : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp
      rw [this]
  refine TendstoInDistribution.congr (fun k => ae_of_all _ fun ω => ?_) (ae_eq_refl _)
    (tendstoInDistribution_of_map_eq hS (by fun_prop) hlim)
  have hSnn : 0 ≤ ∑ i ∈ range (2 * k), g i ω ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have key := offDiag_identity _ hSnn k (fun hk => by simp [hk])
  simp only [hE1]
  simp only [hXdef, hCdef, offDiag]
  rw [key]

end

end MellinAveraging.GUE



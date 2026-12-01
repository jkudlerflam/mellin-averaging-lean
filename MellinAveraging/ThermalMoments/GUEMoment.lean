import MellinAveraging.ThermalMoments.GUEKernel
import MellinAveraging.AiryExpansion.GenusInput

/-!
# Thermal moments of one GUE corner: EFBL / eq:Amean (App. A.1)

* `gueThermalMoment_eq_kernelMoment`: the GUE thermal product moment
  `⟨∏_a Z_r(β_a)⟩ = ∫ p_r(λ) ∏_a ∑_j e^{τ_a r^{1/6}(λ_j - 2√r)} dλ` equals the finite sum over set
  partitions of correlation integrals of the edge kernel `\widehat K_r` (expansion of
  `Expansion.lean` + the change of variables `λ = 2√r + r^{-1/6} x` in each term).
* `gueThermalMoment_sub_airy_le` (**eq:Amean, complex temperatures**): for `Re β_a ∈ [b₀, b₁]`,
  `|⟨∏_a Z_r(β_a)⟩_GUE - m_B(u_r)| ≤ A (2 + u_r)^p r^{-2/3}` for `r ≥ r₀`, with `r₀, A, p`
  independent of `Im β_a`: the estimate sees the temperatures only through `|e^{τx}| = e^{(Re τ)x}`.
* `gueInputs_mean` (**EFBL**, `GUEInputs.mean`): for a random array whose rank-`L` corner has GUE
  eigenvalues, and real `β_a > 0`, `|⟨F_{B,L}⟩ - m_B(log₂ L)| ≤ A (2 + log₂ L)^p L^{-2/3}` for all
  `L ≥ 1`, with `m_B = AiryExpansion.airyMomentB β` (paper eq:mB).
* `gue_moment_bound` (**eq:momentbound**, complex `τ`): from `EdgeBounds/Tail.lean`
  (`⟨Z_σ^q⟩ ≲ σ^{-3q/2}`) and `|Z(τ)| ≤ Z(Re τ)`.

The only literature input is `Literature.OlverUniformEdge` (uniform Airy-type asymptotics of one
Hermite function on windows `|t| ≤ N^δ`); the GUE eigenvalue law enters as the hypothesis
`P.map (ev L) = gueEigLaw L` (as in `EdgeBounds/Growth.lean`).
-/

open MeasureTheory Finset Set

noncomputable section

namespace MellinAveraging.ThermalMoments

open MellinAveraging.Hermite (edgeKernel)

/-- `Z_r(τ) = ∑_j e^{τ x_j}` with the outward edge coordinates `x_j = r^{1/6}(λ_j - 2√r)` of the
eigenvalues `λ_j`; at `τ = β (2/u_r)^{2/3}` this is the paper's `Z_r(β)`. -/
def thermalTrace (r : ℕ) (τ : ℂ) (lam : Fin r → ℝ) : ℂ :=
  ∑ j, Complex.exp (τ * (((r : ℝ) ^ (1 / 6 : ℝ) * (lam j - 2 * √(r : ℝ)) : ℝ) : ℂ))

/-- The GUE thermal product moment `⟨∏_a Z_r(τ_a)⟩_GUE`. -/
def gueThermalMoment (r : ℕ) {n : ℕ} (τ : Fin n → ℂ) : ℂ :=
  ∫ x : Fin r → ℝ, (EdgeBounds.gueEigDensity r x : ℂ) * ∏ a, thermalTrace r (τ a) x
    ∂(Measure.pi fun _ => volume)

/-- The paper's coupling `τ = β (2/u)^{2/3}` for complex `β`. -/
def paperTauC (β : ℂ) (u : ℝ) : ℂ := β * (((2 / u) ^ (2 / 3 : ℝ) : ℝ) : ℂ)

/-! ### Change of variables to edge coordinates -/

/-- `∫ F(Y) dY = s^{|P|} ∫ F(c + s y) dy` on `ℝ^P`. -/
theorem integral_pi_affine {P : Type} [Fintype P] (F : (P → ℝ) → ℂ) (c : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ Y : P → ℝ, F Y ∂(Measure.pi fun _ => volume) =
      (s ^ Fintype.card P : ℝ) * ∫ y : P → ℝ, F (fun i => c + s * y i) ∂(Measure.pi fun _ => volume) := by
  have h1 := Measure.integral_comp_smul (Measure.pi fun _ : P => (volume : Measure ℝ))
    (fun z : P → ℝ => F ((fun _ => c) + z)) s
  have h2 := integral_add_left_eq_self (μ := Measure.pi fun _ : P => (volume : Measure ℝ)) F
    (fun _ => c)
  have e : ∀ y : P → ℝ, (fun i => c + s * y i) = (fun _ : P => c) + s • y := by
    intro y; ext i; simp
  have e' : (fun y : P → ℝ => F (fun i => c + s * y i)) =
      fun y => F ((fun _ : P => c) + s • y) := by
    funext y; rw [e y]
  rw [e', h1, h2, Module.finrank_fintype_fun_eq_card]
  have hsk : (0 : ℝ) < s ^ Fintype.card P := pow_pos hs _
  rw [abs_of_pos (inv_pos.2 hsk), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hsk.ne', Complex.ofReal_one, one_mul]

theorem kernel_gueψ (r : ℕ) (s t : ℝ) :
    GUE.kernel (EdgeBounds.gueψ r) (EdgeBounds.gueψ r) s t = Hermite.gueKernel r s t := by
  unfold GUE.kernel Hermite.gueKernel
  exact Fin.sum_univ_eq_sum_range (fun n => Hermite.gueHermiteFun n s * Hermite.gueHermiteFun n t) r

theorem gueKernel_paperEdgePoint {r : ℕ} (hr : 0 < r) (x y : ℝ) :
    Hermite.gueKernel r (2 * √(r : ℝ) + (r : ℝ) ^ (-(1 / 6 : ℝ)) * x)
      (2 * √(r : ℝ) + (r : ℝ) ^ (-(1 / 6 : ℝ)) * y) =
      ((r : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ * edgeKernel r x y := by
  have hs : 0 < (r : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast hr) _
  rw [← Hermite.paper_edgeKernel_eq r x y, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  rfl

/-- One term of the expansion, in edge coordinates. -/
theorem gue_term_eq_corrIntegralC {r : ℕ} (hr : 0 < r) {P : Type} [Fintype P] [DecidableEq P]
    (g : P → ℂ) :
    ∫ Y : P → ℝ, (∏ b, Complex.exp (g b * (((r : ℝ) ^ (1 / 6 : ℝ) * (Y b - 2 * √(r : ℝ)) : ℝ) : ℂ))) *
        ((kernelMatrix (Hermite.gueKernel r) Y).det : ℂ) ∂(Measure.pi fun _ => volume) =
      corrIntegralC (edgeKernel r) g := by
  set s := (r : ℝ) ^ (-(1 / 6 : ℝ)) with hs_def
  have hs : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast hr) _
  have h6 : (r : ℝ) ^ (1 / 6 : ℝ) * s = 1 := EdgeBounds.rpow_sixth_mul_rpow_neg_sixth hr
  rw [integral_pi_affine _ (2 * √(r : ℝ)) hs, corrIntegralC, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hx : ∀ b, (r : ℝ) ^ (1 / 6 : ℝ) * (2 * √(r : ℝ) + s * y b - 2 * √(r : ℝ)) = y b := by
    intro b
    rw [add_sub_cancel_left, ← mul_assoc, h6, one_mul]
  have hM : kernelMatrix (Hermite.gueKernel r) (fun b => 2 * √(r : ℝ) + s * y b) =
      s⁻¹ • kernelMatrix (edgeKernel r) y := by
    ext b c
    simp only [kernelMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact gueKernel_paperEdgePoint hr (y b) (y c)
  simp only [hx, hM, Matrix.det_smul]
  have hsk : ((s ^ Fintype.card P : ℝ) : ℂ) *
      ((s⁻¹ ^ Fintype.card P * (kernelMatrix (edgeKernel r) y).det : ℝ) : ℂ) =
      ((kernelMatrix (edgeKernel r) y).det : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
  linear_combination (∏ b, Complex.exp (g b * ((y b : ℝ) : ℂ))) * hsk

/-- The single-eigenvalue thermal weight `X ↦ e^{τ r^{1/6}(X - 2√r)}`. -/
def gueF (r : ℕ) (τ : ℂ) (X : ℝ) : ℂ :=
  Complex.exp (τ * (((r : ℝ) ^ (1 / 6 : ℝ) * (X - 2 * √(r : ℝ)) : ℝ) : ℂ))

theorem measurable_gueF (r : ℕ) (τ : ℂ) : Measurable (gueF r τ) := by
  unfold gueF
  exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
    (measurable_const.mul (measurable_id.sub measurable_const))))

/-- Domination of all block products of thermal weights with `Re τ_a ≥ 0`. -/
theorem norm_prod_gueF_le (r : ℕ) {n : ℕ} (τ : Fin n → ℂ) (hτ : ∀ a, 0 ≤ (τ a).re)
    (s : Finset (Fin n)) (X : ℝ) :
    ‖∏ a ∈ s, gueF r (τ a) X‖ ≤ 1 + EdgeBounds.edgeWeight r (∑ a, (τ a).re) X := by
  set C : ℝ := ∑ a, (τ a).re with hC
  have hC0 : ∑ a ∈ s, (τ a).re ≤ C :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s) fun a _ _ => hτ a
  have hCs0 : 0 ≤ ∑ a ∈ s, (τ a).re := sum_nonneg fun a _ => hτ a
  set y := (r : ℝ) ^ (1 / 6 : ℝ) * (X - 2 * √(r : ℝ)) with hy
  have hnorm : ‖∏ a ∈ s, gueF r (τ a) X‖ = Real.exp ((∑ a ∈ s, (τ a).re) * y) := by
    rw [norm_prod, Finset.sum_mul, Real.exp_sum]
    refine prod_congr rfl fun a _ => ?_
    rw [gueF, Complex.norm_exp, ← hy]
    congr 1
    simp
  rw [hnorm, EdgeBounds.edgeWeight, show C * (r : ℝ) ^ (1 / 6 : ℝ) * (X - 2 * √(r : ℝ)) = C * y by
    rw [hy]; ring]
  rcases le_or_gt 0 y with hy0 | hy0
  · have : Real.exp ((∑ a ∈ s, (τ a).re) * y) ≤ Real.exp (C * y) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC0 hy0)
    linarith [Real.exp_pos (C * y)]
  · have : Real.exp ((∑ a ∈ s, (τ a).re) * y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hCs0 hy0.le
    linarith [Real.exp_pos (C * y)]

theorem integrable_gueψ_edgeWeight (r : ℕ) (C : ℝ) (a b : Fin r) :
    Integrable (fun X => EdgeBounds.gueψ r a X * EdgeBounds.gueψ r b X *
      EdgeBounds.edgeWeight r C X) := by
  have := EdgeBounds.integrable_mul_edgeWeight a b r C 1
  refine this.congr (ae_of_all _ fun X => ?_)
  simp only [EdgeBounds.gueψ]
  ring

theorem gueThermalMoment_integrand_eq (r : ℕ) {n : ℕ} (τ : Fin n → ℂ) :
    (fun x : Fin r → ℝ => (EdgeBounds.gueEigDensity r x : ℂ) * ∏ a, thermalTrace r (τ a) x)
      = fun x => (GUE.detDensity (EdgeBounds.gueψ r) x : ℂ) * ∏ a, ∑ j, gueF r (τ a) (x j) := rfl

/-- The GUE thermal moment integrand is integrable (`Re τ_a ≥ 0`). -/
theorem integrable_gueThermalMoment (r : ℕ) {n : ℕ} (τ : Fin n → ℂ) (hτ : ∀ a, 0 ≤ (τ a).re) :
    Integrable (fun x : Fin r → ℝ =>
      (EdgeBounds.gueEigDensity r x : ℂ) * ∏ a, thermalTrace r (τ a) x)
      (Measure.pi fun _ => volume) := by
  rw [gueThermalMoment_integrand_eq]
  have hint := integrable_detDensity_mul_blockProd (EdgeBounds.gueψ r)
    (EdgeBounds.gueψ_measurable r) (EdgeBounds.gueψ_integrable r) (fun a => gueF r (τ a))
    (fun a => measurable_gueF r (τ a)) _ (norm_prod_gueF_le r τ hτ)
    (integrable_gueψ_edgeWeight r _)
  have hsum : Integrable (fun x : Fin r → ℝ => ∑ π : Finpartition (univ : Finset (Fin n)),
      ∑ h : Parts π ↪ Fin r, (GUE.detDensity (EdgeBounds.gueψ r) x : ℂ) *
        blockProd (fun a => gueF r (τ a)) π (fun p => x (h p))) (Measure.pi fun _ => volume) :=
    integrable_finsetSum _ fun π _ => integrable_finsetSum _ fun h _ => hint π h
  exact hsum.congr (ae_of_all _ fun x =>
    (detDensity_mul_prod_sum_eq (EdgeBounds.gueψ r) (fun a => gueF r (τ a)) x).symm)

/-- **The GUE thermal moment is the kernel moment of the edge kernel** (exact, finite `r`). -/
theorem gueThermalMoment_eq_kernelMoment {r : ℕ} (hr : 0 < r) {n : ℕ} (τ : Fin n → ℂ)
    (hτ : ∀ a, 0 ≤ (τ a).re) :
    gueThermalMoment r τ = kernelMoment (edgeKernel r) τ := by
  have hexp := integral_detDensity_mul_prod_sum (EdgeBounds.gueψ r) (EdgeBounds.gueψ_measurable r)
    (EdgeBounds.gueψ_integrable r) (EdgeBounds.gueψ_orth r) (fun a => gueF r (τ a))
    (fun a => measurable_gueF r (τ a)) _ (norm_prod_gueF_le r τ hτ)
    (integrable_gueψ_edgeWeight r _)
  unfold gueThermalMoment kernelMoment
  rw [gueThermalMoment_integrand_eq, hexp]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← gue_term_eq_corrIntegralC hr]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  have hker : kernelMatrix (GUE.kernel (EdgeBounds.gueψ r) (EdgeBounds.gueψ r)) Y =
      kernelMatrix (Hermite.gueKernel r) Y := by
    ext b c
    simp only [kernelMatrix, Matrix.of_apply, kernel_gueψ]
  simp only [hker]
  congr 1
  unfold blockProd
  refine prod_congr rfl fun b _ => ?_
  simp only [gueF]
  rw [Finset.sum_mul, Complex.exp_sum]

/-! ### eq:Amean -/

theorem re_paperTauC (β : ℂ) (u : ℝ) : (paperTauC β u).re = β.re * (2 / u) ^ (2 / 3 : ℝ) := by
  simp [paperTauC]

/-- **eq:Amean for complex temperatures.** For `n` boundaries with `Re β_a ∈ [b₀, b₁]`,
`b₀ > 0`, and `τ_a = β_a (2/u_r)^{2/3}`:
`|⟨∏_a Z_r(β_a)⟩_GUE - ⟨∏_a Z_Ai(β_a; u_r)⟩_Ai| ≤ A (2 + u_r)^p r^{-2/3}` for `r ≥ r₀`,
where `r₀, A, p` depend only on `n, b₀, b₁` (not on `Im β_a`). -/
theorem gueThermalMoment_sub_airy_le (hO : Literature.OlverUniformEdge) (n : ℕ) {b₀ b₁ : ℝ}
    (hb₀ : 0 < b₀) (hb₁ : 0 ≤ b₁) :
    ∃ r₀ : ℕ, ∃ A : ℝ, ∃ p : ℕ, ∀ r : ℕ, r₀ ≤ r → 2 ≤ r → ∀ β : Fin n → ℂ,
      (∀ a, b₀ ≤ (β a).re ∧ (β a).re ≤ b₁) →
      ‖gueThermalMoment r (fun a => paperTauC (β a) (Real.logb 2 r)) -
          kernelMoment Airy.airyKernel (fun a => paperTauC (β a) (Real.logb 2 r))‖ ≤
        A * (2 + Real.logb 2 r) ^ p * (r : ℝ) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨r₀, A₁, p, h⟩ := corr_edge_sub_airy_le hO n (B := n * b₁) hb₀ (by positivity)
  refine ⟨r₀, (Fintype.card (Finpartition (univ : Finset (Fin n))) : ℝ) * A₁, p,
    fun r hr hr2 β hβ => ?_⟩
  have hr0 : 0 < r := by omega
  have hu1 : 0 ≤ Real.logb 2 r :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ r))
  have hc0 : 0 ≤ (2 / Real.logb 2 r) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [gueThermalMoment_eq_kernelMoment hr0 _ (fun a => by
    rw [re_paperTauC]; exact mul_nonneg (hb₀.le.trans (hβ a).1) hc0)]
  unfold kernelMoment
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
    A₁ * (2 + Real.logb 2 r) ^ p * (r : ℝ) ^ (-(2 / 3 : ℝ))) fun π _ => ?_).trans (le_of_eq ?_))
  swap
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  refine h r hr hr2 ?_ _ fun b => ?_
  · simp only [Parts, Fintype.card_coe]
    exact (π.card_parts_le_card).trans (by simp)
  · -- block temperatures
    beta_reduce
    have hre : (∑ a ∈ b.1, paperTauC (β a) (Real.logb 2 r)).re =
        (∑ a ∈ b.1, (β a).re) * (2 / Real.logb 2 r) ^ (2 / 3 : ℝ) := by
      rw [Complex.re_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => re_paperTauC _ _
    rw [hre]
    obtain ⟨a₀, ha₀⟩ := π.nonempty_of_mem_parts b.2
    have hlow : b₀ ≤ ∑ a ∈ b.1, (β a).re :=
      (hβ a₀).1.trans (Finset.single_le_sum (fun a _ => hb₀.le.trans (hβ a).1) ha₀)
    have hup : ∑ a ∈ b.1, (β a).re ≤ n * b₁ := by
      calc ∑ a ∈ b.1, (β a).re ≤ ∑ _a ∈ b.1, b₁ := Finset.sum_le_sum fun a _ => (hβ a).2
        _ = b.1.card * b₁ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ n * b₁ := by
            apply mul_le_mul_of_nonneg_right _ hb₁
            have : b.1.card ≤ n := (Finset.card_le_univ b.1).trans (by simp)
            exact_mod_cast this
    exact ⟨mul_le_mul_of_nonneg_right hlow hc0, mul_le_mul_of_nonneg_right hup hc0⟩

end MellinAveraging.ThermalMoments

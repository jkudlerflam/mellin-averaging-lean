import MellinAveraging.PlateauLindeberg.Defs

/-!
# Plateau-scale Lindeberg replacement: telescoping with a bootstrap

`PROOF.md` §3. Write `a_j(h) = ∫ h d(hybridLaw e j)`. Step `j → j + 1` replaces the law of the
single slot `σ_j = e.symm j` (phase → Gaussian). Integrating that slot out first (Fubini against the
same outer measure `hybridLaw e j`, `integral_pi_update`), the one-swap bounds give
`|a_{j+1}(f) − a_j(f)| ≤ ε_f ∫ g(z[σ_j ↦ 0]) ≤ ε_f c a_j(g)` (the Weyl domination integrated against
the phase law, which lives on the unit circle). The bootstrap at real temperature
`|b_{j+1} − b_j| ≤ ε_g c b_j` (`b_j = a_j(g)`) controls every hybrid by the Gaussian one:
`b_j ≤ e^{2N ε_g c} b_N`. Summing over `j` gives `lindeberg_telescope`.

Main results:
* `map_update_pi`, `integral_pi_update`: replacing one slot law and integrating it out.
* `integrable_phaseLaw`: continuous functions are integrable against the phase law.
* `lindeberg_telescope`: the telescoped replacement bound.
* `integrable_exp_slotNorm`: `exp(c Σ_σ (|x_σ¹| + |x_σ²|))` is integrable against every
  mixed phase/Gaussian slot law.
-/

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

noncomputable section

namespace MellinAveraging.PlateauLindeberg

/-! ## Slot laws -/

instance isProbabilityMeasure_ite_gaussLaw_phaseLaw (P : Prop) [Decidable P] :
    IsProbabilityMeasure (if P then gaussLaw else phaseLaw) := by
  split_ifs <;> infer_instance

/-- Continuous functions are integrable against the phase law. -/
theorem integrable_phaseLaw {E : Type*} [NormedAddCommGroup E] {k : ℝ × ℝ → E}
    (hk : Continuous k) : Integrable k phaseLaw := by
  have hcs : Measurable fun θ : ℝ => (Real.cos θ, Real.sin θ) := by fun_prop
  unfold phaseLaw
  rw [integrable_map_measure hk.aestronglyMeasurable hcs.aemeasurable]
  unfold QuasiRandom.phaseMeasure
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (hk.comp (by fun_prop)).integrableOn_Ioc

/-- A lower bound holding on the unit circle integrates against the phase law. -/
theorem le_mul_integral_phaseLaw {k : ℝ × ℝ → ℝ} (hk : Continuous k) {a c : ℝ}
    (h : ∀ θ : ℝ, a ≤ c * k (Real.cos θ, Real.sin θ)) : a ≤ c * ∫ x, k x ∂phaseLaw := by
  rw [← integral_const_mul]
  have hae : ∀ᵐ x ∂phaseLaw, a ≤ c * k x := by
    unfold phaseLaw
    rw [ae_map_iff (by fun_prop) (measurableSet_le measurable_const (hk.measurable.const_mul c))]
    exact ae_of_all _ h
  calc a = ∫ _x, a ∂phaseLaw := by simp
    _ ≤ ∫ x, c * k x ∂phaseLaw :=
      integral_mono_ae (integrable_const a) ((integrable_phaseLaw hk).const_mul c) hae

/-! ## Integrating out one slot -/

section Decomp

variable {S X : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace X]

/-- Replacing the law of the slot `σ` by `ν`: the map `(z, x) ↦ z[σ ↦ x]` pushes
`(Π μ) ⊗ ν` forward to `Π (μ[σ ↦ ν])`. -/
theorem map_update_pi (μ : S → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (σ : S)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    ((Measure.pi μ).prod ν).map (fun p : (S → X) × X => update p.1 σ p.2) =
      Measure.pi (update μ σ ν) := by
  have : ∀ i, SigmaFinite (update μ σ ν i) := fun i => by
    rcases eq_or_ne i σ with rfl | hi
    · rw [update_self]; infer_instance
    · rw [update_of_ne hi]; infer_instance
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : (fun p : (S → X) × X => update p.1 σ p.2) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (update s σ Set.univ) ×ˢ s σ := by
    ext ⟨z, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h σ⟩
      rcases eq_or_ne i σ with rfl | hi
      · simp
      · simpa [hi] using h i
    · rintro ⟨hz, hx⟩ i
      rcases eq_or_ne i σ with rfl | hi
      · simpa using hx
      · simpa [hi] using hz i
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ)]
  simp only [update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Fubini for one replaced slot: `∫ h dΠ(μ[σ ↦ ν]) = ∫_z ∫_x h(z[σ ↦ x]) dν dΠμ`, and the inner
integral is integrable. -/
theorem integral_pi_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : S → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (σ : S)
    (ν : Measure X) [IsProbabilityMeasure ν] {h : (S → X) → E}
    (hh : Integrable h (Measure.pi (update μ σ ν))) :
    Integrable (fun z => ∫ x, h (update z σ x) ∂ν) (Measure.pi μ) ∧
      ∫ z, h z ∂(Measure.pi (update μ σ ν)) =
        ∫ z, ∫ x, h (update z σ x) ∂ν ∂(Measure.pi μ) := by
  rw [← map_update_pi μ σ ν] at hh ⊢
  have hF : AEMeasurable (fun p : (S → X) × X => update p.1 σ p.2) ((Measure.pi μ).prod ν) :=
    measurable_update'.aemeasurable
  have hh' := (integrable_map_measure hh.aestronglyMeasurable hF).1 hh
  refine ⟨hh'.integral_prod_left, ?_⟩
  rw [integral_map hF hh.aestronglyMeasurable]
  exact integral_prod (fun p => h (update p.1 σ p.2)) hh'

end Decomp

/-! ## One step of the telescope -/

section Step

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem update_phase (e : S ≃ Fin (Fintype.card S)) {j : ℕ} {σ : S}
    (hσ : (e σ : ℕ) = j) :
    update (fun τ => if (e τ : ℕ) < j then gaussLaw else phaseLaw) σ phaseLaw =
      fun τ => if (e τ : ℕ) < j then gaussLaw else phaseLaw := by
  funext τ
  rcases eq_or_ne τ σ with rfl | hτ
  · simp [hσ]
  · rw [update_of_ne hτ]

private theorem update_gauss (e : S ≃ Fin (Fintype.card S)) {j : ℕ} {σ : S}
    (hσ : (e σ : ℕ) = j) :
    update (fun τ => if (e τ : ℕ) < j then gaussLaw else phaseLaw) σ gaussLaw =
      fun τ => if (e τ : ℕ) < j + 1 then gaussLaw else phaseLaw := by
  funext τ
  rcases eq_or_ne τ σ with rfl | hτ
  · simp [hσ]
  · rw [update_of_ne hτ]
    have hne : (e τ : ℕ) ≠ j := by
      intro h
      apply hτ
      apply e.injective
      ext
      rw [h, hσ]
    have hiff : (e τ : ℕ) < j + 1 ↔ (e τ : ℕ) < j := by omega
    simp only [hiff]

/-- One replacement step: `‖a_{j+1}(h) − a_j(h)‖ ≤ ε c a_j(g)`. -/
private theorem step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : S ≃ Fin (Fintype.card S)) (g : (S → ℝ × ℝ) → ℝ) (hg : Continuous g)
    (hg0 : ∀ z, 0 ≤ g z)
    (hgint : ∀ (p : S → Prop) [DecidablePred p],
      Integrable g (Measure.pi fun σ => if p σ then gaussLaw else phaseLaw))
    {c : ℝ} (hweyl : ∀ (σ : S) (z : S → ℝ × ℝ) (θ : ℝ),
      g (update z σ 0) ≤ c * g (update z σ (Real.cos θ, Real.sin θ)))
    (h : (S → ℝ × ℝ) → E)
    (hhint : ∀ (p : S → Prop) [DecidablePred p],
      Integrable h (Measure.pi fun σ => if p σ then gaussLaw else phaseLaw))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hswap : ∀ (σ : S) (z : S → ℝ × ℝ),
      ‖∫ x, h (update z σ x) ∂phaseLaw - ∫ x, h (update z σ x) ∂gaussLaw‖ ≤
        ε * g (update z σ 0))
    (j : ℕ) (hj : j < Fintype.card S) :
    ‖∫ z, h z ∂(hybridLaw e (j + 1)) - ∫ z, h z ∂(hybridLaw e j)‖ ≤
      ε * c * ∫ z, g z ∂(hybridLaw e j) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : S, (e σ : ℕ) = j := ⟨e.symm ⟨j, hj⟩, by simp⟩
  have h0 : hybridLaw e j = Measure.pi
      (update (fun τ => if (e τ : ℕ) < j then gaussLaw else phaseLaw) σ phaseLaw) := by
    rw [update_phase e hσ]; rfl
  have h1 : hybridLaw e (j + 1) = Measure.pi
      (update (fun τ => if (e τ : ℕ) < j then gaussLaw else phaseLaw) σ gaussLaw) := by
    rw [update_gauss e hσ]; rfl
  have ih0 : Integrable h (Measure.pi
      (update (fun τ => if (e τ : ℕ) < j then gaussLaw else phaseLaw) σ phaseLaw)) := by
    rw [← h0]; exact hhint fun τ => (e τ : ℕ) < j
  have ih1 : Integrable h (Measure.pi
      (update (fun τ => if (e τ : ℕ) < j then gaussLaw else phaseLaw) σ gaussLaw)) := by
    rw [← h1]; exact hhint fun τ => (e τ : ℕ) < j + 1
  have ig0 : Integrable g (Measure.pi
      (update (fun τ => if (e τ : ℕ) < j then gaussLaw else phaseLaw) σ phaseLaw)) := by
    rw [← h0]; exact hgint fun τ => (e τ : ℕ) < j
  obtain ⟨Ip, hp⟩ := integral_pi_update _ σ phaseLaw ih0
  obtain ⟨Ig, hgs⟩ := integral_pi_update _ σ gaussLaw ih1
  obtain ⟨Gp, hGp⟩ := integral_pi_update _ σ phaseLaw ig0
  have hW : ∀ z, g (update z σ 0) ≤ c * ∫ x, g (update z σ x) ∂phaseLaw := fun z =>
    le_mul_integral_phaseLaw (hg.comp (continuous_const.update σ continuous_id)) (hweyl σ z)
  have hg0int : Integrable (fun z => g (update z σ 0))
      (Measure.pi fun τ => if (e τ : ℕ) < j then gaussLaw else phaseLaw) :=
    (Gp.const_mul c).mono' (hg.comp (continuous_id.update σ continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hW z)
  rw [h1, h0, hp, hgs, hGp, ← integral_sub Ig Ip]
  calc _ ≤ ∫ z, ε * g (update z σ 0)
          ∂(Measure.pi fun τ => if (e τ : ℕ) < j then gaussLaw else phaseLaw) :=
        norm_integral_le_of_norm_le (hg0int.const_mul ε)
          (ae_of_all _ fun z => by rw [norm_sub_rev]; exact hswap σ z)
    _ ≤ ∫ z, ε * c * ∫ x, g (update z σ x) ∂phaseLaw
          ∂(Measure.pi fun τ => if (e τ : ℕ) < j then gaussLaw else phaseLaw) :=
        integral_mono (hg0int.const_mul ε) (Gp.const_mul (ε * c)) fun z => by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hW z) hε
    _ = _ := integral_const_mul _ _

end Step

/-! ## Bootstrap and telescoping -/

/-- Bootstrap: `|b_{j+1} − b_j| ≤ x b_j` with `0 ≤ x ≤ 1/2` gives `b_j ≤ e^{2Nx} b_N`. -/
private theorem bootstrap {N : ℕ} {b : ℕ → ℝ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (hb0 : ∀ j, 0 ≤ b j) (hstep : ∀ j < N, |b (j + 1) - b j| ≤ x * b j) (j : ℕ) (hj : j ≤ N) :
    b j ≤ Real.exp (2 * N * x) * b N := by
  have hback : ∀ j < N, b j ≤ Real.exp (2 * x) * b (j + 1) := by
    intro j hj
    have h2 := (abs_le.1 (hstep j hj)).1
    have h3 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have hA : b j ≤ (1 + 2 * x) * ((1 - x) * b j) := by
      nlinarith [mul_nonneg (mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)) (hb0 j)]
    have hB : (1 - x) * b j ≤ b (j + 1) := by linarith
    calc b j ≤ (1 + 2 * x) * ((1 - x) * b j) := hA
      _ ≤ (1 + 2 * x) * b (j + 1) := mul_le_mul_of_nonneg_left hB (by linarith)
      _ ≤ Real.exp (2 * x) * b (j + 1) := mul_le_mul_of_nonneg_right h3 (hb0 _)
  have hbN : ∀ k ≤ N, b (N - k) ≤ Real.exp (2 * x) ^ k * b N := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hm : N - (k + 1) + 1 = N - k := by omega
      have := hback (N - (k + 1)) (by omega)
      rw [hm] at this
      calc b (N - (k + 1)) ≤ Real.exp (2 * x) * b (N - k) := this
        _ ≤ Real.exp (2 * x) * (Real.exp (2 * x) ^ k * b N) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le
        _ = Real.exp (2 * x) ^ (k + 1) * b N := by ring
  have := hbN (N - j) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hj] at this
  calc b j ≤ Real.exp (2 * x) ^ (N - j) * b N := this
    _ ≤ Real.exp (2 * x) ^ N * b N :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (Real.one_le_exp (by linarith)) (Nat.sub_le _ _)) (hb0 _)
    _ = Real.exp (2 * N * x) * b N := by
      rw [← Real.exp_nat_mul]; ring_nf

/-- Telescoping: steps bounded by `K b_j ≤ K B` add up to `N K B`. -/
private theorem telescope_bound {E : Type*} [NormedAddCommGroup E] {N : ℕ} {a : ℕ → E}
    {b : ℕ → ℝ} {K B : ℝ} (hK : 0 ≤ K) (hstep : ∀ j < N, ‖a (j + 1) - a j‖ ≤ K * b j)
    (hb : ∀ j < N, b j ≤ B) : ‖a 0 - a N‖ ≤ N * K * B := by
  have htel : a 0 - a N = -∑ j ∈ Finset.range N, (a (j + 1) - a j) := by
    rw [Finset.sum_range_sub a]; abel
  rw [htel, norm_neg]
  calc _ ≤ ∑ j ∈ Finset.range N, ‖a (j + 1) - a j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, K * B := Finset.sum_le_sum fun j hj =>
        (hstep j (Finset.mem_range.1 hj)).trans
          (mul_le_mul_of_nonneg_left (hb j (Finset.mem_range.1 hj)) hK)
    _ = N * K * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ## The telescoped replacement bound -/

theorem lindeberg_telescope {S : Type*} [Fintype S] [DecidableEq S] (e : S ≃ Fin (Fintype.card S))
    (f : (S → ℝ × ℝ) → ℂ) (g : (S → ℝ × ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ z, 0 ≤ g z) (hfg : ∀ z, ‖f z‖ ≤ g z)
    (hgint : ∀ (p : S → Prop) [DecidablePred p],
      Integrable g (Measure.pi fun σ => if p σ then gaussLaw else phaseLaw))
    {εf εg c : ℝ} (hεf : 0 ≤ εf) (hεg : 0 ≤ εg) (hc : 0 ≤ c) (hεc : εg * c ≤ 1 / 2)
    (hweyl : ∀ (σ : S) (z : S → ℝ × ℝ) (θ : ℝ),
      g (Function.update z σ 0) ≤ c * g (Function.update z σ (Real.cos θ, Real.sin θ)))
    (hswapf : ∀ (σ : S) (z : S → ℝ × ℝ),
      ‖∫ x, f (Function.update z σ x) ∂phaseLaw - ∫ x, f (Function.update z σ x) ∂gaussLaw‖ ≤
        εf * g (Function.update z σ 0))
    (hswapg : ∀ (σ : S) (z : S → ℝ × ℝ),
      |∫ x, g (Function.update z σ x) ∂phaseLaw - ∫ x, g (Function.update z σ x) ∂gaussLaw| ≤
        εg * g (Function.update z σ 0)) :
    ‖∫ z, f z ∂(hybridLaw e 0) - ∫ z, f z ∂(hybridLaw e (Fintype.card S))‖ ≤
      Fintype.card S * (εf * c) * Real.exp (2 * Fintype.card S * (εg * c)) *
        ∫ z, g z ∂(hybridLaw e (Fintype.card S)) := by
  have hfint : ∀ (p : S → Prop) [DecidablePred p],
      Integrable f (Measure.pi fun σ => if p σ then gaussLaw else phaseLaw) := fun p _ =>
    (hgint p).mono' hf.aestronglyMeasurable (ae_of_all _ hfg)
  have hb0 : ∀ j, 0 ≤ ∫ z, g z ∂(hybridLaw e j) := fun j => integral_nonneg hg0
  have hstepg : ∀ j < Fintype.card S,
      |∫ z, g z ∂(hybridLaw e (j + 1)) - ∫ z, g z ∂(hybridLaw e j)| ≤
        εg * c * ∫ z, g z ∂(hybridLaw e j) := fun j hj => by
    have := step e g hg hg0 hgint hweyl g hgint hεg
      (fun σ z => by rw [Real.norm_eq_abs]; exact hswapg σ z) j hj
    rwa [Real.norm_eq_abs] at this
  have hboot := bootstrap (N := Fintype.card S) (b := fun j => ∫ z, g z ∂(hybridLaw e j))
    (mul_nonneg hεg hc) hεc hb0 hstepg
  have := telescope_bound (N := Fintype.card S) (a := fun j => ∫ z, f z ∂(hybridLaw e j))
    (b := fun j => ∫ z, g z ∂(hybridLaw e j)) (mul_nonneg hεf hc)
    (fun j hj => step e g hg hg0 hgint hweyl f hfint hεf hswapf j hj)
    (fun j hj => hboot j hj.le)
  refine this.trans (le_of_eq ?_)
  ring

/-! ## Exponential moments of the slot norm -/

private theorem integrable_exp_abs_gaussianReal (c : ℝ) :
    Integrable (fun y : ℝ => Real.exp (c * |y|)) (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop : Continuous fun y : ℝ => Real.exp (c * |y|)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    linarith [Real.exp_pos (-c * y)]
  · rw [abs_of_nonpos hy, show c * -y = -c * y by ring]
    linarith [Real.exp_pos (c * y)]

/-- `exp(c(|x¹| + |x²|))` is integrable against the Gaussian slot law. -/
theorem integrable_exp_abs_gaussLaw (c : ℝ) :
    Integrable (fun x : ℝ × ℝ => Real.exp (c * (|x.1| + |x.2|))) gaussLaw := by
  have : (fun x : ℝ × ℝ => Real.exp (c * (|x.1| + |x.2|))) =
      fun x => Real.exp (c * |x.1|) * Real.exp (c * |x.2|) := by
    funext x; rw [mul_add, Real.exp_add]
  rw [this]
  unfold gaussLaw
  exact (integrable_exp_abs_gaussianReal c).mul_prod (integrable_exp_abs_gaussianReal c)

theorem integrable_exp_slotNorm {S : Type*} [Fintype S] (p : S → Prop) [DecidablePred p] (c : ℝ) :
    Integrable (fun z : S → ℝ × ℝ => Real.exp (c * ∑ σ, (|(z σ).1| + |(z σ).2|)))
      (Measure.pi fun σ => if p σ then gaussLaw else phaseLaw) := by
  have hfun : (fun z : S → ℝ × ℝ => Real.exp (c * ∑ σ, (|(z σ).1| + |(z σ).2|))) =
      fun z => ∏ σ, (fun _ : S => fun x : ℝ × ℝ => Real.exp (c * (|x.1| + |x.2|))) σ (z σ) := by
    funext z; rw [Finset.mul_sum, Real.exp_sum]
  rw [hfun]
  have hσ : ∀ σ, Integrable (fun x : ℝ × ℝ => Real.exp (c * (|x.1| + |x.2|)))
      (if p σ then gaussLaw else phaseLaw) := fun σ => by
    split_ifs
    · exact integrable_exp_abs_gaussLaw c
    · exact integrable_phaseLaw (by fun_prop)
  exact Integrable.fintype_prod (𝕜 := ℝ) (E := ℝ × ℝ)
    (f := fun (_ : S) (x : ℝ × ℝ) => Real.exp (c * (|x.1| + |x.2|)))
    (μ := fun σ => if p σ then gaussLaw else phaseLaw) hσ

end MellinAveraging.PlateauLindeberg

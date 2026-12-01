import MellinAveraging.ThermalMoments.Partition
import MellinAveraging.GUE.Correlation

/-!
# Thermal product moments of a determinantal ensemble (App. A.1, first step)

For a determinantal (projection) ensemble on `ℝ` with `N = |X|` points, joint density
`p(x) = det[ψ_a(x_j)]² / N!` built from an orthonormal family `ψ_a` (`a ∈ X`), and kernel
`K(s,t) = ∑_a ψ_a(s) ψ_a(t)`, the moment of a product of linear statistics is a finite sum over
set partitions `π` of the boundaries of correlation integrals:

  `E ∏_{a ∈ B} ∑_j f_a(x_j) = ∑_{π} ∫_{ℝ^π} ∏_{b ∈ π} f_b(y_b) det[K(y_b, y_c)]_{b,c ∈ π} dy`,
  `f_b = ∏_{a ∈ b} f_a`  (`integral_detDensity_mul_prod_sum`).

With `f_a(x) = e^{τ_a x}` this is the thermal moment `⟨∏_a Z(β_a)⟩`. The proof is the grouping of
summation indices (`Partition.lean`), the definition of the correlation functions as marginals of
the symmetric density together with the Gaudin–Mehta identity `ρ_k = det[K]`
(`MellinAveraging.GUE.correlation_eq_det_kernel`), and Fubini. The `f_a` are complex, and only
an integrable domination `‖∏_{a ∈ s} f_a‖ ≤ 1 + G`, `ψ_a ψ_b G ∈ L¹`, is assumed.
-/

open MeasureTheory Finset
open MellinAveraging.GUE

noncomputable section

namespace MellinAveraging.ThermalMoments

/-- The `ι × ι` matrix `[K(y_i, y_j)]`. -/
def kernelMatrix {ι : Type*} (K : ℝ → ℝ → ℝ) (y : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => K (y i) (y j)

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- More points than functions: the correlation determinant vanishes (rank). -/
theorem det_kernelMatrix_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : X → ℝ → ℝ)
    (y : ι → ℝ) (h : Fintype.card X < Fintype.card ι) :
    (kernelMatrix (kernel ψ ψ) y).det = 0 := by
  set A : Matrix ι X ℝ := Matrix.of fun i a => ψ a (y i)
  have hM : kernelMatrix (kernel ψ ψ) y = A * A.transpose := by
    ext i j
    simp [kernelMatrix, kernel, A, Matrix.mul_apply]
  by_contra hne
  have h1 := Matrix.rank_of_det_ne_zero hne
  have h2 : (A * A.transpose).rank ≤ Fintype.card X :=
    (Matrix.rank_mul_le_left A A.transpose).trans (Matrix.rank_le_card_width A)
  rw [hM] at h1
  omega

/-! ### Integrability (as in `EdgeBounds/Determinantal.lean`) -/

theorem integrable_det_mul_det' (f g : X → ℝ → ℝ)
    (hfg : ∀ a b, Integrable (fun x => f a x * g b x)) :
    Integrable (fun x : X → ℝ => (Matrix.of fun a b => f a (x b)).det *
      (Matrix.of fun a b => g a (x b)).det) (Measure.pi fun _ => volume) := by
  simp_rw [det_mul_det_eq_sum]
  refine integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => ?_
  simp only [Matrix.of_apply]
  exact (Integrable.fintype_prod (f := fun b y => f (σ b) y * g (τ b) y)
    (μ := fun _ => volume) fun b => hfg _ _).const_mul _

theorem measurable_det_of' (f : X → ℝ → ℝ) (hf : ∀ a, Measurable (f a)) :
    Measurable (fun x : X → ℝ => (Matrix.of fun a b => f a (x b)).det) := by
  simp_rw [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.const_mul ?_ _
  simp only [Matrix.of_apply]
  exact Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply _)

theorem measurable_detDensity' (ψ : X → ℝ → ℝ) (hψ : ∀ a, Measurable (ψ a)) :
    Measurable (detDensity ψ) := by
  unfold detDensity
  exact ((measurable_det_of' ψ hψ).pow_const 2).div_const _

theorem integrable_detDensity_mul_prod_one_add (ψ : X → ℝ → ℝ)
    (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x)) (G : ℝ → ℝ)
    (hG : ∀ a b, Integrable (fun x => ψ a x * ψ b x * G x)) :
    Integrable (fun x => detDensity ψ x * ∏ b, (1 + G (x b))) (Measure.pi fun _ => volume) := by
  have hfg : ∀ a b, Integrable (fun x => ψ a x * (fun a y => ψ a y * (1 + G y)) b x) := by
    intro a b
    have e : (fun x => ψ a x * (fun a y => ψ a y * (1 + G y)) b x)
        = fun x => ψ a x * ψ b x + ψ a x * ψ b x * G x := by
      funext x; ring
    rw [e]
    exact (hψ a b).add (hG a b)
  have := (integrable_det_mul_det' ψ _ hfg).div_const ((Fintype.card X).factorial : ℝ)
  refine this.congr (ae_of_all _ fun x => ?_)
  have hrow := Matrix.det_mul_row (fun b => 1 + G (x b)) (Matrix.of fun a b => ψ a (x b))
  simp only [Matrix.of_apply] at hrow
  have e : (Matrix.of fun a b => (fun a y => ψ a y * (1 + G y)) a (x b))
      = Matrix.of fun a b => (1 + G (x b)) * ψ a (x b) := by
    ext a b
    simp [mul_comm]
  simp only
  rw [e, hrow, detDensity]
  ring

/-! ### One injection: the correlation function as a marginal -/

/-- For an injective labelling `h : P → X` of `k = |P|` of the `N` points,
`∫ p(x) Φ(x ∘ h) dx = ((N-k)!/N!) ∫ det[K(y_i,y_j)] Φ(y) dy`. -/
theorem integral_detDensity_mul_comp_injective (ψ : X → ℝ → ℝ)
    (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x))
    (horth : ∀ a b, ∫ x, ψ a x * ψ b x = if a = b then 1 else 0)
    {P : Type} [Fintype P] [DecidableEq P] (h : P → X) (hinj : Function.Injective h)
    (Φ : (P → ℝ) → ℂ)
    (hint : Integrable (fun x : X → ℝ => (detDensity ψ x : ℂ) * Φ (fun p => x (h p)))
      (Measure.pi fun _ => volume)) :
    ∫ x : X → ℝ, (detDensity ψ x : ℂ) * Φ (fun p => x (h p)) ∂(Measure.pi fun _ => volume) =
      ((((Fintype.card X - Fintype.card P).factorial : ℝ) / (Fintype.card X).factorial : ℝ) : ℂ) *
        ∫ y : P → ℝ, ((kernelMatrix (kernel ψ ψ) y).det : ℂ) * Φ y ∂(Measure.pi fun _ => volume) := by
  classical
  let κ := {j : X // ¬ j ∈ Set.range h}
  let e : P ⊕ κ ≃ X := (Equiv.sumCongr (Equiv.ofInjective h hinj) (Equiv.refl κ)).trans
    (Equiv.sumCompl (· ∈ Set.range h))
  have he : ∀ p, e (Sum.inl p) = h p := fun p => rfl
  have hcardκ : Fintype.card κ = Fintype.card X - Fintype.card P := by
    rw [Fintype.card_subtype_compl, Fintype.card_congr (Equiv.ofInjective h hinj).symm]
  have hcardS : Fintype.card (P ⊕ κ) = Fintype.card X := Fintype.card_congr e
  set ψ' : P ⊕ κ → ℝ → ℝ := fun a => ψ (e a) with hψ'_def
  have hψ' : ∀ a b, Integrable (fun x => ψ' a x * ψ' b x) := fun a b => hψ _ _
  have horth' : ∀ a b, ∫ x, ψ' a x * ψ' b x = if a = b then 1 else 0 := by
    intro a b
    simp only [ψ']
    rw [horth]
    simp [e.injective.eq_iff]
  have hker : ∀ s t, kernel ψ' ψ' s t = kernel ψ ψ s t := by
    intro s t
    simp only [kernel, ψ']
    exact Equiv.sum_comp e (fun a => ψ a s * ψ a t)
  -- reindex the coordinates by `e`
  have hmp := measurePreserving_piCongrLeft (fun _ : X => (volume : Measure ℝ)) e
  set T := MeasurableEquiv.piCongrLeft (fun _ : X => ℝ) e with hT
  have hTe : ∀ (w : P ⊕ κ → ℝ) (a : P ⊕ κ), T w (e a) = w a := by
    intro w a
    rw [hT, MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : X => ℝ) e w a
  have hTh : ∀ (w : P ⊕ κ → ℝ) (p : P), T w (h p) = w (Sum.inl p) := by
    intro w p
    rw [← he, hTe]
  have hTdet : ∀ w, detDensity ψ (T w) = detDensity ψ' w := by
    intro w
    have := detDensity_reindex e ψ (T w)
    rw [← this]
    congr 1
    funext a
    exact hTe w a
  -- split `P ⊕ κ` coordinates
  have hmp2 := measurePreserving_sumPiEquivProdPi_symm (fun _ : P ⊕ κ => (volume : Measure ℝ))
  set S := (MeasurableEquiv.sumPiEquivProdPi (fun _ : P ⊕ κ => ℝ)).symm with hS
  have hSe : ∀ q : (P → ℝ) × (κ → ℝ), S q = Sum.elim q.1 q.2 := by
    intro q
    funext i
    cases i <;> rfl
  set F : (X → ℝ) → ℂ := fun x => (detDensity ψ x : ℂ) * Φ (fun p => x (h p)) with hF
  have hFTS : ∀ q : (P → ℝ) × (κ → ℝ),
      F (T (S q)) = (detDensity ψ' (Sum.elim q.1 q.2) : ℂ) * Φ q.1 := by
    intro q
    simp only [hF, hTdet, hSe]
    congr 2
    funext p
    rw [hTh]
    rfl
  -- integrability on the product
  have hint1 : Integrable (fun w => F (T w)) (Measure.pi fun _ : P ⊕ κ => (volume : Measure ℝ)) :=
    (hmp.integrable_comp_emb T.measurableEmbedding).2 hint
  have hint2 : Integrable (fun q => F (T (S q)))
      ((Measure.pi fun _ : P => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : κ => (volume : Measure ℝ))) :=
    (hmp2.integrable_comp_emb S.measurableEmbedding).2 hint1
  have step1 : ∫ x : X → ℝ, F x ∂(Measure.pi fun _ => volume) =
      ∫ w : P ⊕ κ → ℝ, F (T w) ∂(Measure.pi fun _ => volume) :=
    (hmp.integral_comp' F).symm
  have step2 : ∫ w : P ⊕ κ → ℝ, F (T w) ∂(Measure.pi fun _ => volume) =
      ∫ q, F (T (S q)) ∂((Measure.pi fun _ : P => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : κ => (volume : Measure ℝ))) :=
    (hmp2.integral_comp' (fun w => F (T w))).symm
  rw [show (∫ x : X → ℝ, (detDensity ψ x : ℂ) * Φ (fun p => x (h p)) ∂(Measure.pi fun _ => volume))
      = ∫ x : X → ℝ, F x ∂(Measure.pi fun _ => volume) from rfl, step1, step2,
    integral_prod _ hint2]
  simp_rw [hFTS]
  -- the inner integral is the correlation function
  have hinner : ∀ y : P → ℝ, ∫ z : κ → ℝ, (detDensity ψ' (Sum.elim y z) : ℂ) * Φ y
      ∂(Measure.pi fun _ => volume) =
      ((((Fintype.card X - Fintype.card P).factorial : ℝ) / (Fintype.card X).factorial *
        (kernelMatrix (kernel ψ ψ) y).det : ℝ) : ℂ) * Φ y := by
    intro y
    rw [integral_mul_const, integral_complex_ofReal]
    congr 1
    have hc := correlation_eq_det_kernel (μ := volume) ψ' hψ' horth' y
    unfold correlation at hc
    rw [hcardS, hcardκ] at hc
    have hk : kernelMatrix (kernel ψ ψ) y = Matrix.of fun i j => kernel ψ' ψ' (y i) (y j) := by
      ext i j
      simp [kernelMatrix, hker]
    rw [hk, ← hc]
    have h1 : ((Fintype.card X).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((Fintype.card X - Fintype.card P).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  simp_rw [hinner]
  rw [← integral_const_mul]
  congr 1
  funext y
  push_cast
  ring

/-! ### Summing over injective labellings -/

/-- `∑_{h : P ↪ X} ∫ p(x) Φ(x ∘ h) dx = ∫ det[K(y_i, y_j)] Φ(y) dy`. -/
theorem sum_embedding_integral_detDensity (ψ : X → ℝ → ℝ)
    (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x))
    (horth : ∀ a b, ∫ x, ψ a x * ψ b x = if a = b then 1 else 0)
    {P : Type} [Fintype P] [DecidableEq P] (Φ : (P → ℝ) → ℂ)
    (hint : ∀ h : P ↪ X, Integrable (fun x : X → ℝ => (detDensity ψ x : ℂ) * Φ (fun p => x (h p)))
      (Measure.pi fun _ => volume)) :
    ∑ h : P ↪ X, ∫ x : X → ℝ, (detDensity ψ x : ℂ) * Φ (fun p => x (h p))
        ∂(Measure.pi fun _ => volume) =
      ∫ y : P → ℝ, ((kernelMatrix (kernel ψ ψ) y).det : ℂ) * Φ y ∂(Measure.pi fun _ => volume) := by
  rw [Finset.sum_congr rfl fun (h : P ↪ X) _ =>
    integral_detDensity_mul_comp_injective ψ hψ horth h h.injective Φ (hint h)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, nsmul_eq_mul]
  by_cases hk : Fintype.card P ≤ Fintype.card X
  · have hfac := Nat.factorial_mul_descFactorial hk
    have h1 : ((Fintype.card X).factorial : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc]
    convert one_mul _ using 2
    have : (((Fintype.card X).descFactorial (Fintype.card P) : ℕ) : ℂ) *
        ((((Fintype.card X - Fintype.card P).factorial : ℝ) / (Fintype.card X).factorial : ℝ) : ℂ)
        = ((((Fintype.card X).descFactorial (Fintype.card P) : ℝ) *
          ((Fintype.card X - Fintype.card P).factorial : ℝ) / (Fintype.card X).factorial : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
    have h2 : ((Fintype.card X).descFactorial (Fintype.card P) : ℝ) *
        ((Fintype.card X - Fintype.card P).factorial : ℝ) = (Fintype.card X).factorial := by
      rw [mul_comm]; exact_mod_cast hfac
    rw [h2, div_self h1, Complex.ofReal_one]
  · rw [not_le] at hk
    rw [Nat.descFactorial_eq_zero_iff_lt.2 hk, Nat.cast_zero, zero_mul]
    symm
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    simp [det_kernelMatrix_eq_zero ψ y hk]

/-! ### The expansion -/

/-- The block product `∏_{b ∈ π} ∏_{a ∈ b} f_a(y_b)`. -/
def blockProd {B : Type} [Fintype B] [DecidableEq B] (f : B → ℝ → ℂ)
    (π : Finpartition (univ : Finset B)) (y : Parts π → ℝ) : ℂ :=
  ∏ b, ∏ a ∈ b.1, f a (y b)

omit [Fintype X] [DecidableEq X] in
theorem measurable_blockProd_comp {B : Type} [Fintype B] [DecidableEq B] (f : B → ℝ → ℂ)
    (hfm : ∀ a, Measurable (f a)) (π : Finpartition (univ : Finset B)) (h : Parts π → X) :
    Measurable (fun x : X → ℝ => blockProd f π (fun p => x (h p))) := by
  unfold blockProd
  refine Finset.measurable_prod (f := fun (b : Parts π) (x : X → ℝ) => ∏ a ∈ b.1, f a (x (h b)))
    _ fun b _ => ?_
  exact Finset.measurable_prod (f := fun (a : B) (x : X → ℝ) => f a (x (h b))) _
    fun a _ => (hfm a).comp (measurable_pi_apply (h b))

omit [DecidableEq X] in
theorem norm_blockProd_comp_le {B : Type} [Fintype B] [DecidableEq B] (f : B → ℝ → ℂ)
    (G : ℝ → ℝ) (hG : ∀ (s : Finset B) x, ‖∏ a ∈ s, f a x‖ ≤ 1 + G x)
    (π : Finpartition (univ : Finset B)) (h : Parts π ↪ X) (x : X → ℝ) :
    ‖blockProd f π (fun p => x (h p))‖ ≤ ∏ j, (1 + G (x j)) := by
  have hG0 : ∀ x, 0 ≤ G x := by
    intro x
    have := hG ∅ x
    simp only [Finset.prod_empty, norm_one] at this
    linarith
  unfold blockProd
  rw [norm_prod]
  calc ∏ b : Parts π, ‖∏ a ∈ b.1, f a (x (h b))‖
      ≤ ∏ b : Parts π, (1 + G (x (h b))) :=
        Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => hG b.1 _
    _ = ∏ j ∈ univ.map h, (1 + G (x j)) := by rw [Finset.prod_map]
    _ ≤ ∏ j, (1 + G (x j)) :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
          (fun j _ => by linarith [hG0 (x j)]) fun j _ _ => by linarith [hG0 (x j)]

theorem integrable_detDensity_mul_blockProd (ψ : X → ℝ → ℝ) (hψm : ∀ a, Measurable (ψ a))
    (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x))
    {B : Type} [Fintype B] [DecidableEq B] (f : B → ℝ → ℂ) (hfm : ∀ a, Measurable (f a))
    (G : ℝ → ℝ) (hG : ∀ (s : Finset B) x, ‖∏ a ∈ s, f a x‖ ≤ 1 + G x)
    (hψG : ∀ a b, Integrable (fun x => ψ a x * ψ b x * G x))
    (π : Finpartition (univ : Finset B)) (h : Parts π ↪ X) :
    Integrable (fun x : X → ℝ => (detDensity ψ x : ℂ) * blockProd f π (fun p => x (h p)))
      (Measure.pi fun _ => volume) := by
  refine (integrable_detDensity_mul_prod_one_add ψ hψ G hψG).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((Complex.measurable_ofReal.comp (measurable_detDensity' ψ hψm)).mul
      (measurable_blockProd_comp f hfm π h)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (detDensity_nonneg ψ x)]
    exact mul_le_mul_of_nonneg_left (norm_blockProd_comp_le f G hG π h x) (detDensity_nonneg ψ x)

theorem detDensity_mul_prod_sum_eq (ψ : X → ℝ → ℝ) {B : Type} [Fintype B] [DecidableEq B]
    (f : B → ℝ → ℂ) (x : X → ℝ) :
    (detDensity ψ x : ℂ) * ∏ a, ∑ j, f a (x j) =
      ∑ π : Finpartition (univ : Finset B), ∑ h : Parts π ↪ X,
        (detDensity ψ x : ℂ) * blockProd f π (fun p => x (h p)) := by
  rw [prod_sum_eq_sum_finpartition (fun a j => f a (x j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.mul_sum]
  rfl

/-- **Thermal product moments of a determinantal ensemble.** For an orthonormal family
`ψ_a` (`a ∈ X`) on `ℝ`, joint density `p = det[ψ_a(x_j)]²/N!`, kernel `K = ∑_a ψ_a ⊗ ψ_a`, and
complex test functions `f_a` (`a ∈ B`) with `‖∏_{a ∈ s} f_a‖ ≤ 1 + G` for every `s ⊆ B`,
`ψ_a ψ_b G ∈ L¹`:

  `∫ p(x) ∏_{a ∈ B} ∑_j f_a(x_j) dx = ∑_{π} ∫_{ℝ^π} ∏_{b ∈ π} ∏_{a ∈ b} f_a(y_b) · det[K(y_b,y_c)] dy`.
-/
theorem integral_detDensity_mul_prod_sum (ψ : X → ℝ → ℝ) (hψm : ∀ a, Measurable (ψ a))
    (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x))
    (horth : ∀ a b, ∫ x, ψ a x * ψ b x = if a = b then 1 else 0)
    {B : Type} [Fintype B] [DecidableEq B] (f : B → ℝ → ℂ) (hfm : ∀ a, Measurable (f a))
    (G : ℝ → ℝ) (hG : ∀ (s : Finset B) x, ‖∏ a ∈ s, f a x‖ ≤ 1 + G x)
    (hψG : ∀ a b, Integrable (fun x => ψ a x * ψ b x * G x)) :
    ∫ x : X → ℝ, (detDensity ψ x : ℂ) * ∏ a, ∑ j, f a (x j) ∂(Measure.pi fun _ => volume) =
      ∑ π : Finpartition (univ : Finset B), ∫ y : Parts π → ℝ,
        blockProd f π y * ((kernelMatrix (kernel ψ ψ) y).det : ℂ)
          ∂(Measure.pi fun _ => volume) := by
  have hint := integrable_detDensity_mul_blockProd ψ hψm hψ f hfm G hG hψG
  calc ∫ x : X → ℝ, (detDensity ψ x : ℂ) * ∏ a, ∑ j, f a (x j) ∂(Measure.pi fun _ => volume)
      = ∫ x : X → ℝ, ∑ π : Finpartition (univ : Finset B), ∑ h : Parts π ↪ X,
          (detDensity ψ x : ℂ) * blockProd f π (fun p => x (h p))
            ∂(Measure.pi fun _ => volume) :=
        integral_congr_ae (ae_of_all _ fun x => detDensity_mul_prod_sum_eq ψ f x)
    _ = ∑ π : Finpartition (univ : Finset B), ∑ h : Parts π ↪ X,
          ∫ x : X → ℝ, (detDensity ψ x : ℂ) * blockProd f π (fun p => x (h p))
            ∂(Measure.pi fun _ => volume) := by
        rw [integral_finsetSum _ fun π _ => integrable_finsetSum _ fun h _ => hint π h]
        exact Finset.sum_congr rfl fun π _ => integral_finsetSum _ fun h _ => hint π h
    _ = ∑ π : Finpartition (univ : Finset B), ∫ y : Parts π → ℝ,
          blockProd f π y * ((kernelMatrix (kernel ψ ψ) y).det : ℂ)
            ∂(Measure.pi fun _ => volume) := by
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [sum_embedding_integral_detDensity ψ hψ horth (blockProd f π) (hint π)]
        exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

end MellinAveraging.ThermalMoments

import MellinAveraging.GUE.Vandermonde

/-!
# An exponential bound for multiplicative statistics of a determinantal ensemble

For an orthonormal family `ψ_a` (`a ∈ X`, `|X| = N`) the density `det[ψ_a(x_b)]² / N!` on `ℝ^N`
(`MellinAveraging.GUE.detDensity`) is the eigenvalue density of the GUE when `ψ_a` are the
Hermite functions. For `h ≥ 0`,

  `E ∏_b (1 + h(x_b)) = det(1 + A)`,   `A_{ab} = ∫ ψ_a ψ_b h`     (Andréief),

and since `A` is a positive semidefinite Gram matrix, `det(1 + A) ≤ exp(tr A)`, so

  `E ∏_b (1 + h(x_b)) ≤ exp(∫ K(x,x) h(x) dx)`,    `K(x,x) = Σ_a ψ_a(x)²`.

This single inequality (`integral_detDensity_mul_prod_le`) replaces the "joint density of several
levels is at most the product of the one-level densities" step of App. A.1: it controls the
first moment (`integral_detDensity_mul_sum_le`), all polynomial moments, and truncated
exponential moments of linear statistics `Σ_b f(x_b)`.
-/

open MeasureTheory Matrix Finset Filter Topology
open scoped Nat

namespace MellinAveraging.EdgeBounds

open MellinAveraging.GUE

noncomputable section

/-! ### `det M ≤ exp(tr M - n)` for positive semidefinite `M` -/

section Linear

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a real positive semidefinite matrix, `det M ≤ exp(tr M - n)` (AM–GM on the eigenvalues,
in the form `λ ≤ e^{λ-1}`). -/
theorem det_le_exp_trace_sub_card {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    M.det ≤ Real.exp (M.trace - Fintype.card n) := by
  rw [hM.1.det_eq_prod_eigenvalues, hM.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  have e : Real.exp (∑ i, hM.1.eigenvalues i - Fintype.card n)
      = ∏ i, Real.exp (hM.1.eigenvalues i - 1) := by
    rw [← Real.exp_sum, Finset.sum_sub_distrib]
    simp
  rw [e]
  exact Finset.prod_le_prod₀ (fun i _ => hM.eigenvalues_nonneg i) fun i _ => by
    have := Real.add_one_le_exp (hM.1.eigenvalues i - 1)
    linarith

/-- `det(1 + A) ≤ exp(tr A)` for a real positive semidefinite `A`. -/
theorem det_one_add_le_exp_trace {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (1 + A).det ≤ Real.exp A.trace := by
  have h := det_le_exp_trace_sub_card (PosSemidef.one.add hA)
  rwa [trace_add, trace_one, add_sub_cancel_left] at h

end Linear

/-- `1 + Σ f ≤ ∏ (1 + f)` for nonnegative `f`. -/
theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 := hf a (Finset.mem_insert_self a s)
    have h3 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- `e^a - 1 ≤ a e^a`. -/
theorem exp_sub_one_le_mul_exp (a : ℝ) : Real.exp a - 1 ≤ a * Real.exp a := by
  have h := Real.add_one_le_exp (-a)
  have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos a]

/-! ### Integrability and measurability on `ℝ^X` -/

section Determinantal

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A product of two determinants `det[f_a(x_b)] det[g_a(x_b)]` is integrable on `ℝ^X` as soon
as every `f_a g_b` is integrable on `ℝ`. -/
theorem integrable_det_mul_det (f g : X → ℝ → ℝ)
    (hfg : ∀ a b, Integrable (fun x => f a x * g b x)) :
    Integrable (fun x : X → ℝ => (Matrix.of fun a b => f a (x b)).det *
      (Matrix.of fun a b => g a (x b)).det) (Measure.pi fun _ => volume) := by
  simp_rw [det_mul_det_eq_sum]
  refine integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => ?_
  simp only [Matrix.of_apply]
  exact (Integrable.fintype_prod (f := fun b y => f (σ b) y * g (τ b) y)
    (μ := fun _ => volume) fun b => hfg _ _).const_mul _

theorem measurable_det_of (f : X → ℝ → ℝ) (hf : ∀ a, Measurable (f a)) :
    Measurable (fun x : X → ℝ => (Matrix.of fun a b => f a (x b)).det) := by
  simp_rw [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.const_mul ?_ _
  simp only [Matrix.of_apply]
  exact Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply _)

theorem measurable_detDensity (ψ : X → ℝ → ℝ) (hψ : ∀ a, Measurable (ψ a)) :
    Measurable (detDensity ψ) := by
  unfold detDensity
  exact ((measurable_det_of ψ hψ).pow_const 2).div_const _

variable (ψ : X → ℝ → ℝ)

/-- The overlap (Gram) matrix `A_{ab} = ∫ ψ_a ψ_b h`. -/
def overlap (h : ℝ → ℝ) : Matrix X X ℝ := Matrix.of fun a b => ∫ x, ψ a x * ψ b x * h x

theorem detDensity_mul_prod_eq (h : ℝ → ℝ) (x : X → ℝ) :
    detDensity ψ x * ∏ b, (1 + h (x b)) =
      (Matrix.of fun a b => ψ a (x b)).det *
        (Matrix.of fun a b => (fun a y => ψ a y * (1 + h y)) a (x b)).det
        / ((Fintype.card X)! : ℝ) := by
  have hrow := det_mul_row (fun b => 1 + h (x b)) (Matrix.of fun a b => ψ a (x b))
  simp only [Matrix.of_apply] at hrow
  have e : (Matrix.of fun a b => (fun a y => ψ a y * (1 + h y)) a (x b))
      = Matrix.of fun a b => (1 + h (x b)) * ψ a (x b) := by
    ext a b
    simp [mul_comm]
  rw [e, hrow, detDensity]
  ring

theorem integrable_detDensity_mul_prod (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x))
    (h : ℝ → ℝ) (hh : ∀ a b, Integrable (fun x => ψ a x * ψ b x * h x)) :
    Integrable (fun x => detDensity ψ x * ∏ b, (1 + h (x b))) (Measure.pi fun _ => volume) := by
  have hfg : ∀ a b, Integrable (fun x => ψ a x * (fun a y => ψ a y * (1 + h y)) b x) := by
    intro a b
    have e : (fun x => ψ a x * (fun a y => ψ a y * (1 + h y)) b x)
        = fun x => ψ a x * ψ b x + ψ a x * ψ b x * h x := by
      funext x; ring
    rw [e]
    exact (hψ a b).add (hh a b)
  have := (integrable_det_mul_det ψ _ hfg).div_const ((Fintype.card X)! : ℝ)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [detDensity_mul_prod_eq]

/-- **Andréief for multiplicative statistics**: `E ∏_b (1 + h(x_b)) = det(1 + A)`. -/
theorem integral_detDensity_mul_prod (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x))
    (horth : ∀ a b, ∫ x, ψ a x * ψ b x = if a = b then 1 else 0)
    (h : ℝ → ℝ) (hh : ∀ a b, Integrable (fun x => ψ a x * ψ b x * h x)) :
    ∫ x, detDensity ψ x * ∏ b, (1 + h (x b)) ∂(Measure.pi fun _ => volume)
      = (1 + overlap ψ h).det := by
  have hfg : ∀ a b, Integrable (fun x => ψ a x * (fun a y => ψ a y * (1 + h y)) b x) := by
    intro a b
    have e : (fun x => ψ a x * (fun a y => ψ a y * (1 + h y)) b x)
        = fun x => ψ a x * ψ b x + ψ a x * ψ b x * h x := by
      funext x; ring
    rw [e]
    exact (hψ a b).add (hh a b)
  simp_rw [detDensity_mul_prod_eq ψ h]
  rw [integral_div, andreief ψ _ hfg]
  have hM : (Matrix.of fun a b => ∫ x, ψ a x * (fun a y => ψ a y * (1 + h y)) b x)
      = 1 + overlap ψ h := by
    ext a b
    have e : (fun x => ψ a x * (fun a y => ψ a y * (1 + h y)) b x)
        = fun x => ψ a x * ψ b x + ψ a x * ψ b x * h x := by
      funext x; ring
    simp only [Matrix.of_apply, Matrix.add_apply, overlap]
    rw [e, integral_add (hψ a b) (hh a b), horth, Matrix.one_apply]
  rw [hM]
  have : ((Fintype.card X)! : ℝ) ≠ 0 := by positivity
  field_simp

omit [DecidableEq X] in
/-- The overlap matrix of a nonnegative weight is positive semidefinite. -/
theorem posSemidef_overlap (h : ℝ → ℝ) (h0 : ∀ x, 0 ≤ h x)
    (hh : ∀ a b, Integrable (fun x => ψ a x * ψ b x * h x)) :
    (overlap ψ h).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext a b
    simp only [conjTranspose_apply, overlap, Matrix.of_apply, star_trivial]
    congr 1
    funext x
    ring
  · intro v
    have e : star v ⬝ᵥ (overlap ψ h *ᵥ v) = ∫ x, (∑ a, v a * ψ a x) ^ 2 * h x := by
      have hpt : ∀ x, (∑ a, v a * ψ a x) ^ 2 * h x
          = ∑ a, ∑ b, v a * v b * (ψ a x * ψ b x * h x) := by
        intro x
        rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      simp_rw [hpt]
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        (hh a b).const_mul _]
      simp only [dotProduct, mulVec, overlap, Matrix.of_apply, star_trivial, Pi.star_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hh a b).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul]
      ring
    rw [e]
    exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (h0 x)

/-- **Determinantal exponential bound.** For an orthonormal family `ψ` and `h ≥ 0`,
`E ∏_b (1 + h(x_b)) ≤ exp(Σ_a ∫ ψ_a² h) = exp(∫ K(x,x) h(x) dx)`. -/
theorem integral_detDensity_mul_prod_le (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x))
    (horth : ∀ a b, ∫ x, ψ a x * ψ b x = if a = b then 1 else 0)
    (h : ℝ → ℝ) (h0 : ∀ x, 0 ≤ h x) (hh : ∀ a b, Integrable (fun x => ψ a x * ψ b x * h x)) :
    ∫ x, detDensity ψ x * ∏ b, (1 + h (x b)) ∂(Measure.pi fun _ => volume)
      ≤ Real.exp (∑ a, ∫ x, ψ a x ^ 2 * h x) := by
  rw [integral_detDensity_mul_prod ψ hψ horth h hh]
  have := det_one_add_le_exp_trace (posSemidef_overlap ψ h h0 hh)
  convert this using 2
  simp only [Matrix.trace, Matrix.diag, overlap, Matrix.of_apply, sq]

/-- Any measurable `0 ≤ F ≤ ∏_b (1 + H(x_b))` is integrable against the determinantal density. -/
theorem integrable_detDensity_mul_of_le (hψm : ∀ a, Measurable (ψ a))
    (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x))
    (H : ℝ → ℝ) (hH : ∀ a b, Integrable (fun x => ψ a x * ψ b x * H x))
    (F : (X → ℝ) → ℝ) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hFle : ∀ x, F x ≤ ∏ b, (1 + H (x b))) :
    Integrable (fun x => detDensity ψ x * F x) (Measure.pi fun _ => volume) := by
  refine (integrable_detDensity_mul_prod ψ hψ H hH).mono'
    ((measurable_detDensity ψ hψm).mul hFm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hp := detDensity_nonneg ψ x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (hF0 x))]
  exact mul_le_mul_of_nonneg_left (hFle x) hp

/-- **First-moment bound**: `E Σ_b g(x_b) ≤ ∫ K(x,x) g(x) dx` for `g ≥ 0`. -/
theorem integral_detDensity_mul_sum_le (hψm : ∀ a, Measurable (ψ a))
    (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x))
    (horth : ∀ a b, ∫ x, ψ a x * ψ b x = if a = b then 1 else 0)
    (g : ℝ → ℝ) (hgm : Measurable g) (g0 : ∀ x, 0 ≤ g x)
    (hg : ∀ a b, Integrable (fun x => ψ a x * ψ b x * g x)) :
    ∫ x, detDensity ψ x * ∑ b, g (x b) ∂(Measure.pi fun _ => volume)
      ≤ ∑ a, ∫ x, ψ a x ^ 2 * g x := by
  set T := ∑ a, ∫ x, ψ a x ^ 2 * g x with hT
  set E := ∫ x, detDensity ψ x * ∑ b, g (x b) ∂(Measure.pi fun _ => volume) with hE
  have hint : Integrable (fun x => detDensity ψ x * ∑ b, g (x b)) (Measure.pi fun _ => volume) :=
    integrable_detDensity_mul_of_le ψ hψm hψ g hg _
      (Finset.measurable_sum _ fun b _ => hgm.comp (measurable_pi_apply b))
      (fun x => Finset.sum_nonneg fun b _ => g0 _)
      (fun x => by
        have := one_add_sum_le_prod_one_add Finset.univ (f := fun b => g (x b))
          (fun b _ => g0 _)
        linarith)
  have hp1 : ∫ x, detDensity ψ x ∂(Measure.pi fun _ => volume) = 1 :=
    integral_detDensity ψ hψ horth
  have hpint : Integrable (fun x => detDensity ψ x) (Measure.pi fun _ => volume) := by
    have := integrable_detDensity_mul_prod ψ hψ (fun _ => 0) (fun a b => by simp)
    simpa using this
  have key : ∀ ε > 0, E ≤ T * Real.exp (ε * T) := by
    intro ε hε
    have hεg : ∀ a b, Integrable (fun x => ψ a x * ψ b x * (ε * g x)) := fun a b => by
      have := (hg a b).const_mul ε
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only
      ring
    have hle := integral_detDensity_mul_prod_le ψ hψ horth (fun x => ε * g x)
      (fun x => mul_nonneg hε.le (g0 x)) hεg
    have hT' : ∑ a, ∫ x, ψ a x ^ 2 * (ε * g x) = ε * T := by
      rw [hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← integral_const_mul]
      congr 1; funext x; ring
    rw [hT'] at hle
    have hmono : ∫ x, detDensity ψ x * (1 + ε * ∑ b, g (x b)) ∂(Measure.pi fun _ => volume)
        ≤ ∫ x, detDensity ψ x * ∏ b, (1 + ε * g (x b)) ∂(Measure.pi fun _ => volume) := by
      refine integral_mono ((hpint.add (hint.const_mul ε)).congr (ae_of_all _ fun x => by
        simp only [Pi.add_apply]; ring))
        (integrable_detDensity_mul_prod ψ hψ _ hεg) fun x => ?_
      refine mul_le_mul_of_nonneg_left ?_ (detDensity_nonneg ψ x)
      have := one_add_sum_le_prod_one_add Finset.univ (f := fun b => ε * g (x b))
        (fun b _ => mul_nonneg hε.le (g0 _))
      rwa [← Finset.mul_sum] at this
    have hlhs : ∫ x, detDensity ψ x * (1 + ε * ∑ b, g (x b)) ∂(Measure.pi fun _ => volume)
        = 1 + ε * E := by
      have e : (fun x => detDensity ψ x * (1 + ε * ∑ b, g (x b)))
          = fun x => detDensity ψ x + ε * (detDensity ψ x * ∑ b, g (x b)) := by
        funext x; ring
      rw [e, integral_add hpint (hint.const_mul ε), integral_const_mul, hp1]
    rw [hlhs] at hmono
    have h3 := exp_sub_one_le_mul_exp (ε * T)
    have h4 : ε * E ≤ ε * (T * Real.exp (ε * T)) := by nlinarith
    exact le_of_mul_le_mul_left h4 hε
  have hlim : Tendsto (fun ε : ℝ => T * Real.exp (ε * T)) (𝓝[>] 0) (𝓝 T) := by
    have hc : Continuous fun ε : ℝ => T * Real.exp (ε * T) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

end Determinantal

end

end MellinAveraging.EdgeBounds

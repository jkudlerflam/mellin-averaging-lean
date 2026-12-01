import Mathlib

/-!
# Andréief's identity and determinantal correlation functions

For a σ-finite measure `μ` on `α` and families of real functions `f_a, g_a` indexed by a finite
type of size `N`:

* `andreief`: **Andréief / Heine identity**,
  `∫ det[f_a(x_b)] det[g_a(x_b)] dμ^N(x) = N! det[∫ f_a g_b dμ]`.
* `integral_det_mul_det_sumElim`: **Gaudin's integration lemma** in integrated form: if
  `f_a, g_a` (`a ∈ ι ⊕ κ`) are biorthonormal in `L²(μ)`, integrating
  `det[f_a(x_b)] det[g_a(x_b)]` over the variables `x_l`, `l ∈ κ`, gives
  `|κ|! · det[K(y_i, y_j)]_{i,j ∈ ι}` with `K(s,t) = ∑_a f_a(s) g_a(t)`.
* `integral_detDensity`, `correlation_eq_det_kernel`: for an orthonormal family `ψ_a`, the density
  `det[ψ_a(x_b)]² / N!` is a probability density on `α^N`, and every correlation function
  `ρ_k(y) = N!/(N-k)! ∫ p(y, z) dμ^{N-k}(z)` equals `det[K(y_i, y_j)]_{k×k}` with
  `K(s,t) = ∑_a ψ_a(s) ψ_a(t)`.
-/

open MeasureTheory Matrix Finset
open scoped Nat

namespace MellinAveraging.GUE

noncomputable section

/-- The sign of a permutation, as a real number. -/
abbrev sgn {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ)

section Algebra

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma sgn_mul (σ τ : Equiv.Perm X) : sgn (σ * τ) = sgn σ * sgn τ := by
  simp [sgn, Equiv.Perm.sign_mul]

lemma sgn_mul_self (σ : Equiv.Perm X) : sgn σ * sgn σ = 1 := by
  rw [sgn, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

/-- Leibniz expansion of a product of two determinants. -/
lemma det_mul_det_eq_sum (F G : Matrix X X ℝ) :
    F.det * G.det = ∑ σ : Equiv.Perm X, ∑ τ : Equiv.Perm X,
      sgn σ * sgn τ * ∏ b, (F (σ b) b * G (τ b) b) := by
  rw [det_apply', det_apply', Finset.sum_mul_sum]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- The double Leibniz sum behind the Andréief identity. -/
lemma sum_sum_sgn_mul_prod (M : Matrix X X ℝ) :
    ∑ σ : Equiv.Perm X, ∑ τ : Equiv.Perm X, sgn σ * sgn τ * ∏ b, M (σ b) (τ b)
      = (Fintype.card X)! * M.det := by
  have h : ∀ σ : Equiv.Perm X,
      ∑ τ : Equiv.Perm X, sgn σ * sgn τ * ∏ b, M (σ b) (τ b) = M.det := by
    intro σ
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rw [← Equiv.sum_comp (Equiv.mulRight σ)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hp : ∏ b, M (σ b) ((ρ * σ) b) = ∏ a, M a (ρ a) := by
      simpa [Equiv.Perm.coe_mul, Function.comp] using
        (Equiv.prod_comp σ (fun a => M a (ρ a)))
    simp only [Equiv.coe_mulRight, transpose_apply]
    rw [hp, sgn_mul]
    have := sgn_mul_self σ
    simp only [sgn] at this ⊢
    linear_combination (↑↑(Equiv.Perm.sign ρ) * ∏ a, M a (ρ a)) * this
  simp [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm]

end Algebra


section Andreief

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Andréief's identity** (Heine's identity): for families `f, g` of functions with all
products `f a * g b` integrable,
`∫ det[f_a(x_b)] det[g_a(x_b)] dμ^N(x) = N! det[∫ f_a g_b dμ]`. -/
theorem andreief (f g : X → α → ℝ) (hfg : ∀ a b, Integrable (fun x => f a x * g b x) μ) :
    ∫ x : X → α, (Matrix.of fun a b => f a (x b)).det * (Matrix.of fun a b => g a (x b)).det
        ∂(Measure.pi fun _ => μ)
      = (Fintype.card X)! * (Matrix.of fun a b => ∫ x, f a x * g b x ∂μ).det := by
  have hpt : ∀ x : X → α,
      (Matrix.of fun a b => f a (x b)).det * (Matrix.of fun a b => g a (x b)).det
        = ∑ σ : Equiv.Perm X, ∑ τ : Equiv.Perm X,
            sgn σ * sgn τ * ∏ b, (fun y => f (σ b) y * g (τ b) y) (x b) := by
    intro x
    rw [det_mul_det_eq_sum]
    rfl
  have hint : ∀ σ τ : Equiv.Perm X, Integrable
      (fun x : X → α => sgn σ * sgn τ * ∏ b, (fun y => f (σ b) y * g (τ b) y) (x b))
      (Measure.pi fun _ => μ) := fun σ τ =>
    (Integrable.fintype_prod (fun b => hfg (σ b) (τ b))).const_mul _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hint σ τ)),
    ← sum_sum_sgn_mul_prod]
  refine sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun τ _ => hint σ τ)]
  refine sum_congr rfl fun τ _ => ?_
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (fun b y => f (σ b) y * g (τ b) y)]
  simp

end Andreief

section Combinatorics

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A permutation of `ι ⊕ κ` fixing every point of `κ` comes from a permutation of `ι`. -/
lemma exists_sumCongr_of_fixes_inr (ρ : Equiv.Perm (ι ⊕ κ))
    (hρ : ∀ l, ρ (Sum.inr l) = Sum.inr l) :
    ∃ π : Equiv.Perm ι, Equiv.Perm.sumCongr π 1 = ρ := by
  have hl : ∀ i, ∃ j, ρ (Sum.inl i) = Sum.inl j := by
    intro i
    rcases h : ρ (Sum.inl i) with j | l
    · exact ⟨j, rfl⟩
    · exfalso
      exact Sum.inl_ne_inr (ρ.injective (h.trans (hρ l).symm))
  choose p hp using hl
  have hinj : Function.Injective p := by
    intro i i' h
    have : ρ (Sum.inl i) = ρ (Sum.inl i') := by rw [hp, hp, h]
    exact Sum.inl_injective (ρ.injective this)
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), ?_⟩
  ext x
  rcases x with i | l
  · simp [hp]
  · simp [hρ]

/-- Summing over the permutations of `ι ⊕ κ` that fix `κ` pointwise is summing over the
permutations of `ι`. -/
lemma sum_fixes_inr (h : Equiv.Perm (ι ⊕ κ) → ℝ) :
    ∑ ρ : Equiv.Perm (ι ⊕ κ),
        (∏ l : κ, if Sum.inr l = ρ (Sum.inr l) then (1 : ℝ) else 0) * h ρ
      = ∑ π : Equiv.Perm ι, h (Equiv.Perm.sumCongr π 1) := by
  simp_rw [Finset.prod_boole, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun π _ => Equiv.Perm.sumCongr π 1) ?_ ?_ ?_ ?_
  · intro π _
    simp
  · intro π₁ _ π₂ _ h
    ext i
    have := congrArg (fun σ : Equiv.Perm (ι ⊕ κ) => σ (Sum.inl i)) h
    simpa using this
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_implies] at hρ
    obtain ⟨π, hπ⟩ := exists_sumCongr_of_fixes_inr ρ (fun l => (hρ l).symm)
    exact ⟨π, Finset.mem_univ _, hπ⟩
  · intro π _
    rfl

/-- The coordinates of a permutation extending `β`, restricted to the complement of `ι`. -/
def restrInr (β : ι → ι ⊕ κ) (σ : Equiv.Perm (ι ⊕ κ)) (hσ : ⇑σ ∘ Sum.inl = β) :
    κ → {x : ι ⊕ κ // x ∉ Set.range β} :=
  fun l => ⟨σ (Sum.inr l), by
    rintro ⟨i, hi⟩
    have h1 : σ (Sum.inl i) = σ (Sum.inr l) := by
      rw [← hi, ← hσ]
      rfl
    exact Sum.inl_ne_inr (σ.injective h1)⟩

/-- An injection `ι → ι ⊕ κ` has exactly `|κ|!` extensions to a permutation of `ι ⊕ κ`. -/
lemma card_filter_comp_inl {β : ι → ι ⊕ κ} (hβ : Function.Injective β) :
    (Finset.univ.filter fun σ : Equiv.Perm (ι ⊕ κ) => ⇑σ ∘ Sum.inl = β).card
      = (Fintype.card κ)! := by
  classical
  have hS : Fintype.card {x : ι ⊕ κ // x ∉ Set.range β} = Fintype.card κ := by
    rw [Fintype.card_subtype_compl, Fintype.card_sum]
    have h1 : Fintype.card {x : ι ⊕ κ // x ∈ Set.range β} = Fintype.card ι := by
      rw [← Set.card_range_of_injective hβ]
    rw [h1]
    omega
  obtain ⟨e⟩ : Nonempty (κ ≃ {x : ι ⊕ κ // x ∉ Set.range β}) :=
    ⟨Fintype.equivOfCardEq hS.symm⟩
  rw [← Fintype.card_equiv e, ← Finset.card_univ]
  have hbij : ∀ (σ : Equiv.Perm (ι ⊕ κ)) (hσ : ⇑σ ∘ Sum.inl = β),
      Function.Bijective (restrInr β σ hσ) := by
    intro σ hσ
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hS.symm⟩
    intro l l' h
    have := congrArg Subtype.val h
    simpa [restrInr] using this
  refine Finset.card_bij
    (fun σ hσ => Equiv.ofBijective _ (hbij σ (Finset.mem_filter.mp hσ).2)) ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_univ _
  · intro σ₁ h₁ σ₂ h₂ h
    have h₁' := (Finset.mem_filter.mp h₁).2
    have h₂' := (Finset.mem_filter.mp h₂).2
    ext x
    rcases x with i | l
    · have a1 := congrFun h₁' i
      have a2 := congrFun h₂' i
      simp only [Function.comp_apply] at a1 a2
      rw [a1, a2]
    · have := congrArg (fun e : κ ≃ {x : ι ⊕ κ // x ∉ Set.range β} => (e l).1) h
      simpa [restrInr] using this
  · intro e' _
    have hinj : Function.Injective (Sum.elim β (fun l => (e' l).1)) := by
      refine Function.Injective.sumElim hβ ?_ ?_
      · intro l l' h
        exact e'.injective (Subtype.ext h)
      · intro i l h
        exact (e' l).2 ⟨i, h⟩
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext i
      simp
    · ext l
      simp [restrInr]

/-- Summing a function of `σ ∘ inl` over all permutations `σ` of `ι ⊕ κ`, when the function
vanishes on non-injective maps. -/
lemma sum_perm_comp_inl (H : (ι → ι ⊕ κ) → ℝ)
    (hH : ∀ β, ¬ Function.Injective β → H β = 0) :
    ∑ σ : Equiv.Perm (ι ⊕ κ), H (⇑σ ∘ Sum.inl) = (Fintype.card κ)! * ∑ β, H β := by
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (ι ⊕ κ) => ⇑σ ∘ Sum.inl)
    (fun σ => H (⇑σ ∘ Sum.inl)), Finset.mul_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, nsmul_eq_mul]
  by_cases hβ : Function.Injective β
  · rw [card_filter_comp_inl hβ]
  · simp [hH β hβ]

end Combinatorics

section Correlation

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The correlation kernel `K(s,t) = ∑_a f_a(s) g_a(t)` of a family of pairs of functions. -/
def kernel {X : Type*} [Fintype X] (f g : X → α → ℝ) (s t : α) : ℝ := ∑ a, f a s * g a t

omit [MeasurableSpace α] [DecidableEq κ] in
/-- Expansion of the `k × k` kernel determinant over maps `β : ι → ι ⊕ κ`. -/
lemma det_kernel_eq_sum (f g : ι ⊕ κ → α → ℝ) (y : ι → α) :
    (Matrix.of fun i j => kernel f g (y i) (y j)).det
      = ∑ β : ι → ι ⊕ κ, (∏ i, f (β i) (y i)) * (Matrix.of fun a b => g (β a) (y b)).det := by
  rw [← det_transpose, det_apply']
  simp_rw [transpose_apply, of_apply, kernel, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← det_transpose, det_apply', Finset.mul_sum]
  refine sum_congr rfl fun π _ => ?_
  simp only [transpose_apply, of_apply, Finset.prod_mul_distrib]
  ring

omit [MeasurableSpace α] in
/-- The combinatorial core of Gaudin's integration lemma: after integrating out the variables
in `κ`, only pairs of permutations that agree on `κ` survive. -/
lemma sum_sum_sgn_restrict (f g : ι ⊕ κ → α → ℝ) (y : ι → α) :
    ∑ σ : Equiv.Perm (ι ⊕ κ), ∑ τ : Equiv.Perm (ι ⊕ κ),
      sgn σ * sgn τ * (∏ i, f (σ (Sum.inl i)) (y i) * g (τ (Sum.inl i)) (y i)) *
        (∏ l, if σ (Sum.inr l) = τ (Sum.inr l) then (1 : ℝ) else 0)
      = (Fintype.card κ)! * (Matrix.of fun i j => kernel f g (y i) (y j)).det := by
  set H : (ι → ι ⊕ κ) → ℝ :=
    fun β => (∏ i, f (β i) (y i)) * (Matrix.of fun a b => g (β a) (y b)).det with hHdef
  have hH : ∀ β, ¬ Function.Injective β → H β = 0 := by
    intro β hβ
    simp only [Function.Injective, not_forall] at hβ
    obtain ⟨i, j, hij, hne⟩ := hβ
    simp only [hHdef]
    rw [det_zero_of_row_eq hne (by ext b; simp [hij]), mul_zero]
  have hσ : ∀ σ : Equiv.Perm (ι ⊕ κ),
      ∑ τ : Equiv.Perm (ι ⊕ κ),
        sgn σ * sgn τ * (∏ i, f (σ (Sum.inl i)) (y i) * g (τ (Sum.inl i)) (y i)) *
          (∏ l, if σ (Sum.inr l) = τ (Sum.inr l) then (1 : ℝ) else 0)
        = H (⇑σ ∘ Sum.inl) := by
    intro σ
    rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
    have step : ∀ ρ : Equiv.Perm (ι ⊕ κ),
        sgn σ * sgn ((Equiv.mulLeft σ) ρ) *
            (∏ i, f (σ (Sum.inl i)) (y i) * g ((Equiv.mulLeft σ) ρ (Sum.inl i)) (y i)) *
            (∏ l, if σ (Sum.inr l) = (Equiv.mulLeft σ) ρ (Sum.inr l) then (1 : ℝ) else 0)
          = (∏ l : κ, if Sum.inr l = ρ (Sum.inr l) then (1 : ℝ) else 0) *
            (sgn ρ * ∏ i, f (σ (Sum.inl i)) (y i) * g (σ (ρ (Sum.inl i))) (y i)) := by
      intro ρ
      simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply,
        EmbeddingLike.apply_eq_iff_eq]
      rw [sgn_mul]
      have := sgn_mul_self σ
      linear_combination
        (sgn ρ * (∏ i, f (σ (Sum.inl i)) (y i) * g (σ (ρ (Sum.inl i))) (y i)) *
          ∏ l : κ, if Sum.inr l = ρ (Sum.inr l) then (1 : ℝ) else 0) * this
    simp_rw [step]
    rw [sum_fixes_inr]
    simp only [hHdef, Equiv.Perm.sumCongr_apply, Sum.map_inl, sgn, Equiv.Perm.sign_sumCongr,
      Equiv.Perm.sign_one, mul_one, Function.comp_apply]
    rw [det_apply', Finset.mul_sum]
    refine sum_congr rfl fun π _ => ?_
    simp only [of_apply, Finset.prod_mul_distrib]
    ring
  simp_rw [hσ]
  rw [sum_perm_comp_inl H hH, det_kernel_eq_sum]

/-- **Gaudin's lemma, integrated form.** Let `f_a, g_a` (`a ∈ ι ⊕ κ`) be biorthonormal in
`L²(μ)`. Integrating `det[f_a(x_b)] det[g_a(x_b)]` over the variables `x_l, l ∈ κ`, gives
`|κ|!` times the `ι × ι` determinant of the kernel `K(s,t) = ∑_a f_a(s) g_a(t)`. -/
theorem integral_det_mul_det_sumElim (f g : ι ⊕ κ → α → ℝ)
    (hfg : ∀ a b, Integrable (fun x => f a x * g b x) μ)
    (horth : ∀ a b, ∫ x, f a x * g b x ∂μ = if a = b then 1 else 0) (y : ι → α) :
    ∫ z : κ → α, (Matrix.of fun a b => f a (Sum.elim y z b)).det *
        (Matrix.of fun a b => g a (Sum.elim y z b)).det ∂(Measure.pi fun _ => μ)
      = (Fintype.card κ)! * (Matrix.of fun i j => kernel f g (y i) (y j)).det := by
  have hpt : ∀ z : κ → α,
      (Matrix.of fun a b => f a (Sum.elim y z b)).det *
          (Matrix.of fun a b => g a (Sum.elim y z b)).det
        = ∑ σ : Equiv.Perm (ι ⊕ κ), ∑ τ : Equiv.Perm (ι ⊕ κ),
            (sgn σ * sgn τ * ∏ i, f (σ (Sum.inl i)) (y i) * g (τ (Sum.inl i)) (y i)) *
              ∏ l, (fun x => f (σ (Sum.inr l)) x * g (τ (Sum.inr l)) x) (z l) := by
    intro z
    rw [det_mul_det_eq_sum]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    rw [Fintype.prod_sum_type]
    simp only [of_apply, Sum.elim_inl, Sum.elim_inr]
    ring
  have hint : ∀ σ τ : Equiv.Perm (ι ⊕ κ), Integrable
      (fun z : κ → α =>
        (sgn σ * sgn τ * ∏ i, f (σ (Sum.inl i)) (y i) * g (τ (Sum.inl i)) (y i)) *
          ∏ l, (fun x => f (σ (Sum.inr l)) x * g (τ (Sum.inr l)) x) (z l))
      (Measure.pi fun _ => μ) := fun σ τ =>
    (Integrable.fintype_prod (fun l => hfg (σ (Sum.inr l)) (τ (Sum.inr l)))).const_mul _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hint σ τ)),
    ← sum_sum_sgn_restrict]
  refine sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun τ _ => hint σ τ)]
  refine sum_congr rfl fun τ _ => ?_
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (fun l x => f (σ (Sum.inr l)) x * g (τ (Sum.inr l)) x)]
  simp only [horth]

end Correlation

section Orthonormal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- The joint density `p(x) = det[ψ_a(x_b)]² / N!` of the determinantal ensemble built from a
family `ψ` of `N` functions (with respect to the product measure `μ^N`). -/
def detDensity {X : Type*} [Fintype X] [DecidableEq X] (ψ : X → α → ℝ) (x : X → α) : ℝ :=
  (Matrix.of fun a b => ψ a (x b)).det ^ 2 / (Fintype.card X)!

omit [MeasurableSpace α] in
theorem detDensity_nonneg {X : Type*} [Fintype X] [DecidableEq X] (ψ : X → α → ℝ)
    (x : X → α) : 0 ≤ detDensity ψ x := by
  unfold detDensity
  positivity

/-- For an orthonormal family `ψ_a` in `L²(μ)`, `det[ψ_a(x_b)]² / N!` is a probability density
on `α^N`: its integral against `μ^N` is `1`. -/
theorem integral_detDensity {X : Type*} [Fintype X] [DecidableEq X] (ψ : X → α → ℝ)
    (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x) μ)
    (horth : ∀ a b, ∫ x, ψ a x * ψ b x ∂μ = if a = b then 1 else 0) :
    ∫ x, detDensity ψ x ∂(Measure.pi fun _ => μ) = 1 := by
  unfold detDensity
  simp_rw [div_eq_mul_inv, sq]
  rw [integral_mul_const, andreief ψ ψ hψ]
  have h1 : (Matrix.of fun a b => ∫ x, ψ a x * ψ b x ∂μ) = 1 := by
    ext a b
    simp [horth, Matrix.one_apply]
  rw [h1, det_one, mul_one]
  have : ((Fintype.card X)! : ℝ) ≠ 0 := by positivity
  field_simp

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The `k`-point correlation function of the ensemble `detDensity ψ` on `N = |ι| + |κ|`
points, in Mehta's normalization:
`ρ_k(y) = N!/(N-k)! · ∫ p(y, z) dμ^{N-k}(z)`, with `y ∈ α^ι` the `k = |ι|` retained points. -/
def correlation (ψ : ι ⊕ κ → α → ℝ) (μ : Measure α) (y : ι → α) : ℝ :=
  ((Fintype.card (ι ⊕ κ))! / (Fintype.card κ)! : ℝ) *
    ∫ z : κ → α, detDensity ψ (Sum.elim y z) ∂(Measure.pi fun _ => μ)

/-- **Determinantal correlation functions (Gaudin–Mehta).** If `ψ_a` (`a ∈ ι ⊕ κ`) are
orthonormal in `L²(μ)`, every correlation function of the ensemble `det[ψ_a(x_b)]²/N!` is a
determinant of the kernel `K(s,t) = ∑_a ψ_a(s) ψ_a(t)`:
`ρ_k(y_1,…,y_k) = det[K(y_i,y_j)]_{i,j ≤ k}`. -/
theorem correlation_eq_det_kernel (ψ : ι ⊕ κ → α → ℝ)
    (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x) μ)
    (horth : ∀ a b, ∫ x, ψ a x * ψ b x ∂μ = if a = b then 1 else 0) (y : ι → α) :
    correlation ψ μ y = (Matrix.of fun i j => kernel ψ ψ (y i) (y j)).det := by
  unfold correlation detDensity
  simp_rw [div_eq_mul_inv _ ((Fintype.card (ι ⊕ κ))! : ℝ), sq]
  rw [integral_mul_const, integral_det_mul_det_sumElim ψ ψ hψ horth y]
  have h1 : ((Fintype.card (ι ⊕ κ))! : ℝ) ≠ 0 := by positivity
  have h2 : ((Fintype.card κ)! : ℝ) ≠ 0 := by positivity
  field_simp

/-- The one-point function (density of eigenvalues) is the diagonal of the kernel. -/
theorem correlation_unit_eq_kernel_diag (ψ : Unit ⊕ κ → α → ℝ)
    (hψ : ∀ a b, Integrable (fun x => ψ a x * ψ b x) μ)
    (horth : ∀ a b, ∫ x, ψ a x * ψ b x ∂μ = if a = b then 1 else 0) (s : α) :
    correlation ψ μ (fun _ => s) = kernel ψ ψ s s := by
  rw [correlation_eq_det_kernel ψ hψ horth, det_unique]
  rfl

end Orthonormal

end

end MellinAveraging.GUE

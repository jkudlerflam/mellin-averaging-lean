import Mathlib
import MellinAveraging.PhaseWick.Matching
import MellinAveraging.PhaseWick.MatchingCount

/-!
# Wick's (Isserlis') theorem for independent standard Gaussians

For independent `c_k ~ N(0,1)`, `k ∈ K`, and linear forms `X_r = ∑_k ℓ_r(k) c_k` with complex
coefficients,
`E[X_1 ⋯ X_n] = ∑_{perfect matchings π} ∏_{pairs {r, π r}} ∑_k ℓ_r(k) ℓ_{π r}(k)`
(`integral_prod_linear`).  Every centred real Gaussian vector is of this form, and so are the
entries of the GUE (`GUEWick.lean`).

* `integral_pow_gaussianReal_eq_card`: `E[c^m] = #matchings(m)` (`= (m-1)!!` or `0`), from
  Mathlib's `iteratedDeriv_mgf_zero` and the recursion of the derivatives of `e^{t²/2}`.
* `card_fixed_matchings`: the matchings of `Fin n` that preserve a colouring `κ` are products of
  matchings of the colour classes (`fiberEquiv`, via `DomMulAct.stabilizerEquiv_invFun_aux`).
* `integral_prod_coord`: `E[∏_r c_{κ_r}] = #{matchings π : κ ∘ π = κ}`.
* `sum_symm_prod`: colourings constant on the pairs of a matching factorize over the pairs.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal Nat ContDiff

noncomputable section

namespace MellinAveraging.PhaseWick

/-! ## Moments of `N(0, 1)` -/

section Moments

/-- The Gaussian moment generating function `t ↦ exp(v t²/2)`. -/
def gwMGF (v : ℝ) (t : ℝ) : ℝ := Real.exp (v * t ^ 2 / 2)

lemma contDiff_gwMGF (v : ℝ) : ContDiff ℝ ∞ (gwMGF v) := by
  unfold gwMGF; fun_prop

lemma differentiable_iteratedDeriv_gwMGF (v : ℝ) (m : ℕ) :
    Differentiable ℝ (iteratedDeriv m (gwMGF v)) :=
  (contDiff_gwMGF v).differentiable_iteratedDeriv m (by exact_mod_cast ENat.natCast_lt_top m)

lemma hasDerivAt_iteratedDeriv_gwMGF (v : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv m (gwMGF v)) (iteratedDeriv (m + 1) (gwMGF v) t) t := by
  rw [iteratedDeriv_succ]
  exact ((differentiable_iteratedDeriv_gwMGF v m) t).hasDerivAt

lemma deriv_gwMGF (v : ℝ) : deriv (gwMGF v) = fun t => v * t * gwMGF v t := by
  funext t
  have h : HasDerivAt (fun t : ℝ => v * t ^ 2 / 2) (v * t) t := by
    have := ((hasDerivAt_pow 2 t).const_mul v).div_const 2
    convert this using 1; push_cast; ring
  show deriv (fun t => Real.exp (v * t ^ 2 / 2)) t = _
  rw [h.exp.deriv]
  unfold gwMGF
  ring

lemma iteratedDeriv_gwMGF_rec (v : ℝ) (n : ℕ) :
    iteratedDeriv (n + 2) (gwMGF v) = fun t =>
      v * t * iteratedDeriv (n + 1) (gwMGF v) t + (n + 1) * v * iteratedDeriv n (gwMGF v) t := by
  induction n with
  | zero =>
    funext t
    conv_lhs => rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_gwMGF]
    have hh : HasDerivAt (gwMGF v) (v * t * gwMGF v t) t := by
      have := hasDerivAt_iteratedDeriv_gwMGF v 0 t
      rwa [iteratedDeriv_zero, iteratedDeriv_one, deriv_gwMGF] at this
    have : HasDerivAt (fun y => v * y * gwMGF v y)
        (v * 1 * gwMGF v t + v * t * (v * t * gwMGF v t)) t :=
      ((hasDerivAt_id' t).const_mul v).mul hh
    rw [this.deriv, iteratedDeriv_one, deriv_gwMGF, iteratedDeriv_zero]
    push_cast; ring
  | succ n ih =>
    funext t
    conv_lhs => rw [iteratedDeriv_succ, ih]
    have h1 := hasDerivAt_iteratedDeriv_gwMGF v (n + 1) t
    have h0 := hasDerivAt_iteratedDeriv_gwMGF v n t
    have : HasDerivAt (fun y => v * y * iteratedDeriv (n + 1) (gwMGF v) y +
        (n + 1) * v * iteratedDeriv n (gwMGF v) y)
        (v * 1 * iteratedDeriv (n + 1) (gwMGF v) t +
          v * t * iteratedDeriv (n + 1 + 1) (gwMGF v) t +
          (n + 1) * v * iteratedDeriv (n + 1) (gwMGF v) t) t :=
      (((hasDerivAt_id' t).const_mul v).mul h1).add (h0.const_mul ((n + 1 : ℝ) * v))
    rw [this.deriv]
    push_cast; ring

lemma gwMGF_coeff_rec (v : ℝ) (n : ℕ) :
    iteratedDeriv (n + 2) (gwMGF v) 0 = (n + 1) * v * iteratedDeriv n (gwMGF v) 0 := by
  rw [iteratedDeriv_gwMGF_rec]
  ring

lemma gwMGF_coeff_even (v : ℝ) (j : ℕ) :
    iteratedDeriv (2 * j) (gwMGF v) 0 = v ^ j * ((2 * j - 1)‼ : ℕ) := by
  induction j with
  | zero => simp [gwMGF]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, gwMGF_coeff_rec, ih]
    rcases j with _ | j
    · simp
    · rw [show 2 * (j + 1) + 2 - 1 = (2 * j + 1) + 2 by omega,
        show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Nat.doubleFactorial_add_two]
      push_cast; ring

lemma gwMGF_coeff_odd (v : ℝ) (j : ℕ) : iteratedDeriv (2 * j + 1) (gwMGF v) 0 = 0 := by
  induction j with
  | zero => simp [deriv_gwMGF]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, gwMGF_coeff_rec, ih, mul_zero]

lemma integral_pow_gaussianReal_eq_deriv (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ n ∂(gaussianReal 0 v) = iteratedDeriv n (gwMGF v) 0 := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    simp [integrableExpSet_id_gaussianReal]
  have := iteratedDeriv_mgf_zero h0 n
  rw [mgf_id_gaussianReal] at this
  have e : (fun t : ℝ => Real.exp (0 * t + (v : ℝ) * t ^ 2 / 2)) = gwMGF v := by
    funext t; simp [gwMGF]
  rw [e] at this
  rw [this]
  rfl

/-- All moments of `N(0, v)` are finite. -/
theorem integrable_pow_gaussianReal' (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    simp [integrableExpSet_id_gaussianReal]
  exact integrable_pow_of_mem_interior_integrableExpSet h0 n

/-- **Moments of `N(0,1)` count perfect matchings**: `E[c^m] = #matchings(m)`
(`= (m-1)!!` for even `m`, `0` for odd `m`). -/
theorem integral_pow_gaussianReal_eq_card (m : ℕ) :
    ∫ x, x ^ m ∂(gaussianReal 0 1) = #(matchings m) := by
  rw [integral_pow_gaussianReal_eq_deriv]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [gwMGF_coeff_even, card_matchings]
    simp
  · rw [gwMGF_coeff_odd, card_matchings_odd]
    simp

end Moments

/-! ## Matchings preserving a colouring -/

section Fibers

/-- A fixed-point-free involution of a type. -/
def IsInvol {X : Type*} (g : Equiv.Perm X) : Prop := ∀ x, g (g x) = x ∧ g x ≠ x

instance {X : Type*} [Fintype X] [DecidableEq X] (g : Equiv.Perm X) : Decidable (IsInvol g) := by
  unfold IsInvol; infer_instance

/-- The fixed-point-free involutions of an `m`-element type are counted by `#matchings(m)`. -/
lemma card_isInvol {X : Type*} [Fintype X] [DecidableEq X] :
    Fintype.card {g : Equiv.Perm X // IsInvol g} = #(matchings (Fintype.card X)) := by
  classical
  set e := Fintype.equivFin X
  rw [matchings, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.permCongr e) fun g => ?_)
  simp only [IsInvol, IsMatching, Equiv.permCongr_apply]
  constructor
  · intro h r
    refine ⟨by simp [(h _).1], fun hr => (h (e.symm r)).2 ?_⟩
    apply e.injective
    rw [hr, Equiv.apply_symm_apply]
  · intro h x
    have := h (e x)
    simpa using this

variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι] (f : α → ι)

/-- Matchings preserving `f` ↔ families of matchings of the fibres of `f`. -/
def fiberEquiv :
    {g : Equiv.Perm α // f ∘ g = f ∧ IsInvol g} ≃ ∀ i, {h : Equiv.Perm {a // f a = i} // IsInvol h}
    where
  toFun g i := ⟨g.1.subtypePerm (fun a => by rw [show f (g.1 a) = f a from congrFun g.2.1 a]),
    fun x => ⟨Subtype.ext (by simpa using (g.2.2 x.1).1),
      fun hx => (g.2.2 x.1).2 (by simpa using congrArg Subtype.val hx)⟩⟩
  invFun h := ⟨DomMulAct.stabilizerEquiv_invFun_aux (fun i => (h i).1),
    funext fun a => DomMulAct.comp_stabilizerEquiv_invFun (fun i => (h i).1) a, fun a => by
      have e1 : DomMulAct.stabilizerEquiv_invFun_aux (fun i => (h i).1) a =
          ((h (f a)).1 ⟨a, rfl⟩).1 := rfl
      have e2 : DomMulAct.stabilizerEquiv_invFun_aux (fun i => (h i).1)
          (DomMulAct.stabilizerEquiv_invFun_aux (fun i => (h i).1) a) =
          ((h (f a)).1 ((h (f a)).1 ⟨a, rfl⟩)).1 := by
        exact DomMulAct.stabilizerEquiv_invFun_eq (fun i => (h i).1) (((h (f a)).1 ⟨a, rfl⟩).2)
      refine ⟨?_, ?_⟩
      · rw [e2, ((h (f a)).2 _).1]
      · intro hG
        rw [e1] at hG
        exact ((h (f a)).2 ⟨a, rfl⟩).2 (Subtype.ext hG)⟩
  left_inv g := Subtype.ext (Equiv.ext fun a => rfl)
  right_inv h := funext fun i => Subtype.ext (Equiv.ext fun x =>
    Subtype.ext (by exact DomMulAct.stabilizerEquiv_invFun_eq (fun i => (h i).1) x.2))

variable [Fintype ι]

/-- **Matchings preserving a colouring** `κ` are products of matchings of the colour classes:
`#{π : κ ∘ π = κ} = ∏_i #matchings(#κ⁻¹(i))`. -/
theorem card_fixed_matchings {n : ℕ} (κ : Fin n → ι) :
    #{π ∈ matchings n | ∀ r, κ (π r) = κ r} = ∏ i, #(matchings #{r | κ r = i}) := by
  classical
  have h1 : #{π ∈ matchings n | ∀ r, κ (π r) = κ r} =
      Fintype.card {g : Equiv.Perm (Fin n) // κ ∘ g = κ ∧ IsInvol g} := by
    rw [Fintype.card_subtype, matchings, filter_filter]
    congr 1
    ext π
    simp only [mem_filter, mem_univ, true_and, funext_iff, Function.comp_apply]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [h1, Fintype.card_congr (fiberEquiv κ), Fintype.card_pi]
  refine prod_congr rfl fun i _ => ?_
  rw [card_isInvol, Fintype.card_subtype]

end Fibers

/-! ## Monomials in independent standard Gaussians -/

section Monomials

variable {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}

lemma prod_coord_eq (κ : Fin n → K) (c : K → ℝ) :
    ∏ r, c (κ r) = ∏ k, c k ^ #{r | κ r = k} := by
  rw [← prod_fiberwise univ κ (fun r => c (κ r))]
  refine prod_congr rfl fun k _ => ?_
  have : ∀ r ∈ ({r | κ r = k} : Finset (Fin n)), c (κ r) = c k := fun r hr => by
    rw [(mem_filter.mp hr).2]
  rw [prod_congr rfl this, prod_const]

lemma integrable_prod_coord (κ : Fin n → K) :
    Integrable (fun c : K → ℝ => ∏ r, c (κ r)) (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have : (fun c : K → ℝ => ∏ r, c (κ r)) = fun c => ∏ k, c k ^ #{r | κ r = k} :=
    funext (prod_coord_eq κ)
  rw [this]
  exact Integrable.fintype_prod (f := fun k (x : ℝ) => x ^ #{r | κ r = k})
    (fun k => integrable_pow_gaussianReal' 1 _)

/-- **Monomials**: `E[∏_r c_{κ_r}] = #{matchings π : κ ∘ π = κ}` for independent `c_k ~ N(0,1)`. -/
theorem integral_prod_coord (κ : Fin n → K) :
    ∫ c, ∏ r, c (κ r) ∂(Measure.pi fun _ : K => gaussianReal 0 1) =
      #{π ∈ matchings n | ∀ r, κ (π r) = κ r} := by
  simp_rw [prod_coord_eq κ]
  rw [integral_fintype_prod_eq_prod (fun k (x : ℝ) => x ^ #{r | κ r = k})]
  simp_rw [integral_pow_gaussianReal_eq_card]
  rw [card_fixed_matchings]
  push_cast
  rfl

end Monomials

/-! ## Colourings constant on the pairs of a matching -/

section Symm

variable {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ} {π : Equiv.Perm (Fin n)}

/-- Extend data on the first elements of the pairs to a colouring constant on the pairs. -/
def extendS (hπ : IsMatching π) (d : {r // r < π r} → K) (r : Fin n) : K :=
  if h : r < π r then d ⟨r, h⟩ else d ⟨π r, hπ.lt_of_not_lt h⟩

omit [Fintype K] [DecidableEq K] in
lemma extendS_of_lt (hπ : IsMatching π) (d : {r // r < π r} → K) {r : Fin n} (h : r < π r) :
    extendS hπ d r = d ⟨r, h⟩ := dif_pos h

omit [Fintype K] [DecidableEq K] in
lemma extendS_of_not_lt (hπ : IsMatching π) (d : {r // r < π r} → K) {r : Fin n}
    (h : ¬ r < π r) : extendS hπ d r = d ⟨π r, hπ.lt_of_not_lt h⟩ := dif_neg h

omit [Fintype K] [DecidableEq K] in
lemma extendS_symm (hπ : IsMatching π) (d : {r // r < π r} → K) (r : Fin n) :
    extendS hπ d (π r) = extendS hπ d r := by
  by_cases h : r < π r
  · rw [extendS_of_not_lt hπ d (hπ.not_lt_of_lt h), extendS_of_lt hπ d h]
    congr 1
    exact Subtype.ext (hπ.apply_apply r)
  · rw [extendS_of_lt hπ d (hπ.lt_of_not_lt h), extendS_of_not_lt hπ d h]

omit [Fintype K] [DecidableEq K] in
/-- Colourings constant on the pairs ↔ one colour per pair. -/
def symEquiv (hπ : IsMatching π) :
    {κ : Fin n → K // ∀ r, κ (π r) = κ r} ≃ ({r // r < π r} → K) where
  toFun κ x := κ.1 x.1
  invFun d := ⟨extendS hπ d, extendS_symm hπ d⟩
  left_inv κ := by
    obtain ⟨κ, hκ⟩ := κ
    apply Subtype.ext
    funext r
    show extendS hπ (fun x => κ x.1) r = κ r
    by_cases h : r < π r
    · exact extendS_of_lt hπ (fun x => κ x.1) h
    · rw [extendS_of_not_lt hπ _ h, hκ r]
  right_inv d := by
    funext x
    exact extendS_of_lt hπ d x.2

/-- **Factorization over the pairs**:
`∑_{κ ∘ π = κ} ∏_r f_r(κ_r) = ∏_{pairs {r, π r}} ∑_k f_r(k) f_{π r}(k)`. -/
theorem sum_symm_prod {R : Type*} [CommSemiring R] (hπ : IsMatching π) (f : Fin n → K → R) :
    ∑ κ ∈ (univ : Finset (Fin n → K)).filter (fun κ => ∀ r, κ (π r) = κ r), ∏ r, f r (κ r) =
      ∏ r ∈ firsts π, ∑ k, f r k * f (π r) k := by
  rw [sum_subtype (p := fun κ : Fin n → K => ∀ r, κ (π r) = κ r) _ (fun κ => by simp),
    prod_subtype (firsts π) (fun r => mem_firsts)]
  rw [← (symEquiv hπ).symm.sum_comp]
  have h : ∀ d : {r // r < π r} → K, ∏ r, f r (((symEquiv hπ).symm d).1 r) =
      ∏ x : {r // r < π r}, (f x (d x) * f (π x) (d x)) := by
    intro d
    show ∏ r, f r (extendS hπ d r) = _
    rw [hπ.prod_eq_prod_firsts, prod_subtype (firsts π) (fun r => mem_firsts)]
    refine prod_congr rfl fun x _ => ?_
    rw [extendS_symm hπ d, extendS_of_lt hπ d x.2]
  simp_rw [h]
  exact (Fintype.prod_sum (fun (x : {r // r < π r}) (k : K) => f x k * f (π x) k)).symm

end Symm

/-! ## Wick's theorem -/

section Wick

variable {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}

lemma prod_linear_eq (ℓ : Fin n → K → ℂ) (c : K → ℝ) :
    ∏ r, ∑ k, ℓ r k * (c k : ℂ) =
      ∑ κ : Fin n → K, (∏ r, ℓ r (κ r)) * ((∏ r, c (κ r) : ℝ) : ℂ) := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [prod_mul_distrib, Complex.ofReal_prod]

/-- Products of linear forms in independent standard Gaussians are integrable. -/
theorem integrable_prod_linear (ℓ : Fin n → K → ℂ) :
    Integrable (fun c : K → ℝ => ∏ r, ∑ k, ℓ r k * (c k : ℂ))
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have : (fun c : K → ℝ => ∏ r, ∑ k, ℓ r k * (c k : ℂ)) =
      fun c => ∑ κ : Fin n → K, (∏ r, ℓ r (κ r)) * ((∏ r, c (κ r) : ℝ) : ℂ) :=
    funext (prod_linear_eq ℓ)
  rw [this]
  exact integrable_finset_sum _ fun κ _ => ((integrable_prod_coord κ).ofReal).const_mul _

/-- **Wick's theorem** for linear forms `X_r = ∑_k ℓ_r(k) c_k` in independent `c_k ~ N(0,1)`:
`E[X_1 ⋯ X_n] = ∑_{perfect matchings π} ∏_{pairs} ∑_k ℓ_r(k) ℓ_{π r}(k)`. -/
theorem integral_prod_linear (ℓ : Fin n → K → ℂ) :
    ∫ c, ∏ r, ∑ k, ℓ r k * (c k : ℂ) ∂(Measure.pi fun _ : K => gaussianReal 0 1) =
      ∑ π ∈ matchings n, ∏ r ∈ firsts π, ∑ k, ℓ r k * ℓ (π r) k := by
  simp_rw [prod_linear_eq ℓ]
  rw [integral_finset_sum _ fun κ _ => ((integrable_prod_coord κ).ofReal).const_mul _]
  have hκ : ∀ κ : Fin n → K,
      ∫ c, (∏ r, ℓ r (κ r)) * ((∏ r, c (κ r) : ℝ) : ℂ)
          ∂(Measure.pi fun _ : K => gaussianReal 0 1) =
        ∑ π ∈ matchings n, if ∀ r, κ (π r) = κ r then ∏ r, ℓ r (κ r) else 0 := by
    intro κ
    rw [integral_const_mul, integral_complex_ofReal, integral_prod_coord, ← sum_filter,
      sum_const, nsmul_eq_mul]
    push_cast
    ring
  rw [sum_congr rfl fun κ _ => hκ κ, sum_comm]
  refine sum_congr rfl fun π hπ => ?_
  rw [← sum_filter]
  exact sum_symm_prod (mem_matchings.mp hπ) ℓ

end Wick

end MellinAveraging.PhaseWick

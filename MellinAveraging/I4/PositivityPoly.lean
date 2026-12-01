import Mathlib
import MellinAveraging.CorrelatedDiag.MatchingRec

/-!
# Polynomials with nonnegative coefficients in the coupling and the noise

Algebraic part of the positivity of the Gaussian Taylor coefficients (I4, field `coeff_nonneg` of
`TridiagDE.DEGaussI4`; see `notes/I4/PROOF.md` §F1, §G).

* `NNPoly p`: `p(s) = Σ_τ c_τ s^{e_τ}` with `c_τ ≥ 0`. Closed under forward differences with step
  `h ≥ 0` (`NNPoly.fwdDiff`), so all forward differences at `s ≥ 0` are `≥ 0`
  (`NNPoly.fwdDiff_iter_nonneg`, `NNPoly.alt_sum_nonneg`).
* `IsPosPoly f`: `f(s, ξ) = Σ_τ c_τ s^{a_τ} Π_{r < k_τ} ξ_{w_τ(r)}` with `c_τ ≥ 0`; closed under
  nonnegative constants, the variables `s` and `ξ_i`, sums and products (also over finsets).
* `linField M g`: the linear Gaussian field `ξ_i = Σ_l M(i,l) g_l`.
* `integral_posRep`: `E_g f(s, M g) = Σ_τ c_τ s^{a_τ} matchSum (cov M) (w_τ)` (Isserlis).
* `matchSum_nonneg`, `abs_matchSum_le`: the Wick sums are `≥ 0` for an entrywise nonnegative
  covariance and are dominated by the Wick sums of an entrywise dominating covariance.
-/

open MeasureTheory Finset Filter Topology
open MellinAveraging.CorrelatedDiag

namespace MellinAveraging.I4

noncomputable section

/-! ### Polynomials in one variable with nonnegative coefficients -/

/-- `p(s) = Σ_τ c_τ s^{e_τ}` with finitely many terms and `c_τ ≥ 0`. -/
def NNPoly (p : ℝ → ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (c : T → ℝ) (e : T → ℕ), (∀ τ, 0 ≤ c τ) ∧
    ∀ s, p s = ∑ τ, c τ * s ^ e τ

lemma NNPoly.nonneg {p : ℝ → ℝ} (hp : NNPoly p) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ p s := by
  obtain ⟨T, _, c, e, hc, hp⟩ := hp
  rw [hp]
  exact Finset.sum_nonneg fun τ _ => mul_nonneg (hc τ) (pow_nonneg hs _)

/-- Forward differences with step `h ≥ 0` preserve nonnegative coefficients:
`(s+h)^e - s^e = Σ_{j<e} C(e,j) h^{e-j} s^j`. -/
lemma NNPoly.fwdDiff {p : ℝ → ℝ} (hp : NNPoly p) {h : ℝ} (hh : 0 ≤ h) :
    NNPoly (fwdDiff h p) := by
  obtain ⟨T, _, c, e, hc, hp⟩ := hp
  refine ⟨Σ τ : T, Fin (e τ), inferInstance,
    fun x => c x.1 * ((e x.1).choose x.2 : ℝ) * h ^ (e x.1 - x.2), fun x => x.2,
    fun x => by have := hc x.1; positivity, fun s => ?_⟩
  simp only [_root_.fwdDiff]
  rw [hp, hp, ← Finset.sum_sub_distrib, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hb : (s + h) ^ e τ = ∑ j ∈ range (e τ), s ^ j * h ^ (e τ - j) * ((e τ).choose j : ℝ) +
      s ^ e τ := by
    rw [add_pow, Finset.sum_range_succ]
    simp
  rw [← mul_sub, hb, add_sub_cancel_right, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun j => c τ * (s ^ j * h ^ (e τ - j) * ((e τ).choose j : ℝ)))]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma NNPoly.fwdDiff_iter_nonneg {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    ∀ {p : ℝ → ℝ}, NNPoly p → ∀ {s : ℝ}, 0 ≤ s → 0 ≤ (_root_.fwdDiff h)^[n] p s := by
  induction n with
  | zero => intro p hp s hs; exact hp.nonneg hs
  | succ n ih =>
    intro p hp s hs
    rw [Function.iterate_succ_apply]
    exact ih (hp.fwdDiff hh) hs

/-- **Forward differences of a polynomial with nonnegative coefficients are nonnegative**:
`Σ_{i≤n} (-1)^{n-i} C(n,i) p(i h) ≥ 0` for `h ≥ 0`. -/
lemma NNPoly.alt_sum_nonneg {p : ℝ → ℝ} (hp : NNPoly p) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    0 ≤ ∑ i ∈ range (n + 1), ((-1 : ℝ) ^ (n - i) * (n.choose i : ℝ)) * p (i * h) := by
  have := NNPoly.fwdDiff_iter_nonneg hh n hp (le_refl (0 : ℝ))
  rw [fwdDiff_iter_eq_sum_shift] at this
  convert this using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, zero_add, nsmul_eq_mul]
  push_cast
  ring

/-! ### Polynomials in the coupling and the noise with nonnegative coefficients -/

variable {ι : Type*}

/-- `f(s, ξ) = Σ_τ c_τ s^{a_τ} Π_{r < k_τ} ξ_{w_τ(r)}` with finitely many terms and `c_τ ≥ 0`. -/
def IsPosPoly (f : ℝ → (ι → ℝ) → ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (c : T → ℝ) (a : T → ℕ) (k : T → ℕ)
    (w : (τ : T) → Fin (k τ) → ι), (∀ τ, 0 ≤ c τ) ∧
      ∀ s ξ, f s ξ = ∑ τ, c τ * s ^ a τ * ∏ r, ξ (w τ r)

namespace IsPosPoly

lemma congr {f g : ℝ → (ι → ℝ) → ℝ} (hf : IsPosPoly f) (h : ∀ s ξ, f s ξ = g s ξ) :
    IsPosPoly g := by
  obtain ⟨T, hT, c, a, k, w, hc, hf⟩ := hf
  exact ⟨T, hT, c, a, k, w, hc, fun s ξ => (h s ξ).symm.trans (hf s ξ)⟩

lemma const {c : ℝ} (hc : 0 ≤ c) : IsPosPoly (fun (_ : ℝ) (_ : ι → ℝ) => c) :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => 0, fun _ => 0, fun _ r => r.elim0,
    fun _ => hc, fun s ξ => by simp⟩

lemma svar : IsPosPoly (fun (s : ℝ) (_ : ι → ℝ) => s) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun _ => 0, fun _ r => r.elim0,
    fun _ => zero_le_one, fun s ξ => by simp⟩

lemma var (i : ι) : IsPosPoly (fun (_ : ℝ) (ξ : ι → ℝ) => ξ i) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => 1, fun _ _ => i,
    fun _ => zero_le_one, fun s ξ => by simp⟩

lemma add {f g : ℝ → (ι → ℝ) → ℝ} (hf : IsPosPoly f) (hg : IsPosPoly g) :
    IsPosPoly (fun s ξ => f s ξ + g s ξ) := by
  obtain ⟨T₁, _, c₁, a₁, k₁, w₁, hc₁, hf⟩ := hf
  obtain ⟨T₂, _, c₂, a₂, k₂, w₂, hc₂, hg⟩ := hg
  refine ⟨T₁ ⊕ T₂, inferInstance, Sum.elim c₁ c₂, Sum.elim a₁ a₂, Sum.elim k₁ k₂,
    fun τ => match τ with
      | .inl τ => w₁ τ
      | .inr τ => w₂ τ, ?_, fun s ξ => ?_⟩
  · intro τ
    cases τ with
    | inl τ => exact hc₁ τ
    | inr τ => exact hc₂ τ
  · show f s ξ + g s ξ = _
    rw [hf, hg, Fintype.sum_sum_type]
    rfl

lemma mul {f g : ℝ → (ι → ℝ) → ℝ} (hf : IsPosPoly f) (hg : IsPosPoly g) :
    IsPosPoly (fun s ξ => f s ξ * g s ξ) := by
  obtain ⟨T₁, _, c₁, a₁, k₁, w₁, hc₁, hf⟩ := hf
  obtain ⟨T₂, _, c₂, a₂, k₂, w₂, hc₂, hg⟩ := hg
  refine ⟨T₁ × T₂, inferInstance, fun τ => c₁ τ.1 * c₂ τ.2, fun τ => a₁ τ.1 + a₂ τ.2,
    fun τ => k₁ τ.1 + k₂ τ.2, fun τ => Fin.append (w₁ τ.1) (w₂ τ.2),
    fun τ => mul_nonneg (hc₁ τ.1) (hc₂ τ.2), fun s ξ => ?_⟩
  show f s ξ * g s ξ = _
  rw [hf, hg, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

lemma sum {α : Type*} (S : Finset α) {f : α → ℝ → (ι → ℝ) → ℝ}
    (hf : ∀ x ∈ S, IsPosPoly (f x)) : IsPosPoly (fun s ξ => ∑ x ∈ S, f x s ξ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (const le_rfl).congr fun s ξ => by simp
  | insert x S hx ih =>
    refine ((hf x (mem_insert_self x S)).add
      (ih fun y hy => hf y (mem_insert_of_mem hy))).congr fun s ξ => ?_
    rw [Finset.sum_insert hx]

lemma prod {α : Type*} (S : Finset α) {f : α → ℝ → (ι → ℝ) → ℝ}
    (hf : ∀ x ∈ S, IsPosPoly (f x)) : IsPosPoly (fun s ξ => ∏ x ∈ S, f x s ξ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (const zero_le_one).congr fun s ξ => by simp
  | insert x S hx ih =>
    refine ((hf x (mem_insert_self x S)).mul
      (ih fun y hy => hf y (mem_insert_of_mem hy))).congr fun s ξ => ?_
    rw [Finset.prod_insert hx]

lemma const_mul {f : ℝ → (ι → ℝ) → ℝ} (hf : IsPosPoly f) {c : ℝ} (hc : 0 ≤ c) :
    IsPosPoly (fun s ξ => c * f s ξ) :=
  (const hc).mul hf

end IsPosPoly

/-! ### Gaussian expectations of monomials -/

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The linear Gaussian field `ξ_i = Σ_l M(i,l) g_l`. -/
def linField (M : ι → Λ → ℝ) (g : Λ → ℝ) : ι → ℝ := fun i => ∑ l, M i l * g l

omit [DecidableEq Λ] in
lemma linField_neg (M : ι → Λ → ℝ) (g : Λ → ℝ) : linField (-M) g = -linField M g := by
  funext i
  simp [linField, Finset.sum_neg_distrib]

omit [DecidableEq Λ] in
lemma continuous_linField (M : ι → Λ → ℝ) : Continuous (linField M) :=
  continuous_pi fun _ => continuous_finsetSum _ fun l _ =>
    continuous_const.mul (continuous_apply l)

lemma integrable_prod_linField (M : ι → Λ → ℝ) {n : ℕ} (x : Fin n → ι) :
    Integrable (fun g => ∏ r, linField M g (x r)) (stdGauss Λ) := by
  have hexp : ∀ g : Λ → ℝ, ∏ r, linField M g (x r) =
      ∑ ℓ : Fin n → Λ, (∏ r, M (x r) (ℓ r)) * ∏ r, g (ℓ r) := by
    intro g
    simp only [linField]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hexp]
  exact integrable_finsetSum _ fun ℓ _ => (integrable_monomial ℓ).const_mul _

lemma integral_prod_linField (M : ι → Λ → ℝ) {n : ℕ} (x : Fin n → ι) :
    ∫ g, ∏ r, linField M g (x r) ∂(stdGauss Λ) = matchSum (cov M) x :=
  isserlis_matching M x

/-- **Gaussian expectation of a representation**:
`E_g Σ_τ c_τ s^{a_τ} Π_r ξ_{w_τ(r)} = Σ_τ c_τ s^{a_τ} matchSum (cov M) w_τ`, `ξ = M g`. -/
lemma integral_posRep {T : Type} [Fintype T] (c : T → ℝ) (a k : T → ℕ)
    (w : (τ : T) → Fin (k τ) → ι) (M : ι → Λ → ℝ) (s : ℝ) :
    ∫ g, ∑ τ, c τ * s ^ a τ * ∏ r, linField M g (w τ r) ∂(stdGauss Λ) =
      ∑ τ, c τ * s ^ a τ * matchSum (cov M) (w τ) := by
  rw [integral_finsetSum _ fun τ _ => (integrable_prod_linField M (w τ)).const_mul _]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_const_mul, integral_prod_linField]

lemma IsPosPoly.continuous {f : ℝ → (ι → ℝ) → ℝ} (hf : IsPosPoly f) (s : ℝ) :
    Continuous (f s) := by
  obtain ⟨T, _, c, a, k, w, -, hf⟩ := hf
  have e : f s = fun ξ => ∑ τ, c τ * s ^ a τ * ∏ r, ξ (w τ r) := funext (hf s)
  rw [e]
  exact continuous_finsetSum _ fun τ _ => continuous_const.mul
    (continuous_finsetProd _ fun r _ => continuous_apply _)

/-! ### Wick sums -/

lemma matchSum_nonneg {C : ι → ι → ℝ} (hC : ∀ i j, 0 ≤ C i j) {n : ℕ} (x : Fin n → ι) :
    0 ≤ matchSum C x :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hC _ _

lemma abs_matchSum_le {C C' : ι → ι → ℝ} (hC : ∀ i j, |C i j| ≤ C' i j) {n : ℕ}
    (x : Fin n → ι) : |matchSum C x| ≤ matchSum C' x := by
  unfold matchSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hC _ _

end

end MellinAveraging.I4

import Mathlib
import MellinAveraging.PhaseWick.GaussWick
import MellinAveraging.PhaseWick.Process

/-!
# The Gaussian process with covariance `C` (§4.2)

A centred real Gaussian process with covariance
`C(y, y') = ∑_p α_p² cos(ω_p (y - y'))/2` (`Process.cov`):
`V(y) = ∑_p (α_p/√2) (g_p cos(ω_p y) + h_p sin(ω_p y))` with independent `g_p, h_p ~ N(0,1)`
(`gaussProc`, coordinates `c : ι ⊕ ι → ℝ`).

* **`integral_gaussProc`**: `E[V(y_1) ⋯ V(y_n)] = gaussWick α ω y = ∑_π ∏_{pairs} C(y_r, y_{π r})`
  (Wick's theorem, `GaussWick.integral_prod_linear`);
* **`integral_gaussProc_mul`**: `E[V(y) V(y')] = C(y, y')`.

Hence the combinatorial Gaussian side of `Process.lean` is the moment of an actual Gaussian
process with covariance `C`.
-/

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace MellinAveraging.PhaseWick

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian process `V(y) = ∑_p (α_p/√2)(g_p cos(ω_p y) + h_p sin(ω_p y))`,
`g_p = c (inl p)`, `h_p = c (inr p)`. -/
def gaussProc (α ω : ι → ℝ) (c : ι ⊕ ι → ℝ) (y : ℝ) : ℝ :=
  ∑ p, α p / √2 * (c (Sum.inl p) * Real.cos (ω p * y) + c (Sum.inr p) * Real.sin (ω p * y))

/-- The coefficients of `V(y)` in the coordinates `c`. -/
def procCoef (α ω : ι → ℝ) (y : ℝ) : ι ⊕ ι → ℝ
  | Sum.inl p => α p / √2 * Real.cos (ω p * y)
  | Sum.inr p => α p / √2 * Real.sin (ω p * y)

omit [DecidableEq ι] in
lemma gaussProc_eq (α ω : ι → ℝ) (c : ι ⊕ ι → ℝ) (y : ℝ) :
    (gaussProc α ω c y : ℂ) = ∑ k, (procCoef α ω y k : ℂ) * (c k : ℂ) := by
  rw [Fintype.sum_sum_type, ← sum_add_distrib, gaussProc, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [procCoef]
  push_cast
  ring

omit [DecidableEq ι] in
lemma sum_procCoef (α ω : ι → ℝ) (y y' : ℝ) :
    ∑ k, procCoef α ω y k * procCoef α ω y' k = cov α ω y y' := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Fintype.sum_sum_type, ← sum_add_distrib, cov]
  refine sum_congr rfl fun p _ => ?_
  simp only [procCoef]
  calc α p / √2 * Real.cos (ω p * y) * (α p / √2 * Real.cos (ω p * y')) +
        α p / √2 * Real.sin (ω p * y) * (α p / √2 * Real.sin (ω p * y'))
      = α p ^ 2 / Real.sqrt 2 ^ 2 * (Real.cos (ω p * y) * Real.cos (ω p * y') +
          Real.sin (ω p * y) * Real.sin (ω p * y')) := by ring
    _ = α p ^ 2 * Real.cos (ω p * (y - y')) / 2 := by
        rw [h2, show ω p * (y - y') = ω p * y - ω p * y' by ring, Real.cos_sub]
        ring

/-- **Wick's theorem for `V`**: `E[V(y_1) ⋯ V(y_n)] = ∑_π ∏_{pairs} C(y_r, y_{π r})`. -/
theorem integral_gaussProc (α ω : ι → ℝ) {n : ℕ} (y : Fin n → ℝ) :
    ∫ c, ∏ r, gaussProc α ω c (y r) ∂(Measure.pi fun _ : ι ⊕ ι => gaussianReal 0 1) =
      gaussWick α ω y := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_prod, gaussProc_eq]
  rw [integral_prod_linear]
  simp only [gaussWick, Complex.ofReal_sum, Complex.ofReal_prod]
  refine sum_congr rfl fun π _ => prod_congr rfl fun r _ => ?_
  rw [← sum_procCoef]
  push_cast
  rfl

lemma matchings_two : matchings 2 = {Equiv.swap 0 1} := by
  have hmem : Equiv.swap (0 : Fin 2) 1 ∈ matchings 2 := mem_matchings.mpr (by decide)
  have hcard : #(matchings 2) = 1 := by
    have := card_matchings 1
    simpa using this
  obtain ⟨π, hπ⟩ := card_eq_one.mp hcard
  rw [hπ] at hmem ⊢
  rw [mem_singleton.mp hmem]

/-- **The covariance of `V`**: `E[V(y) V(y')] = C(y, y')`. -/
theorem integral_gaussProc_mul (α ω : ι → ℝ) (y y' : ℝ) :
    ∫ c, gaussProc α ω c y * gaussProc α ω c y'
        ∂(Measure.pi fun _ : ι ⊕ ι => gaussianReal 0 1) = cov α ω y y' := by
  have h := integral_gaussProc α ω ![y, y']
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, gaussWick, matchings_two, sum_singleton]
  have hf : firsts (Equiv.swap (0 : Fin 2) 1) = {0} := by decide
  rw [hf, prod_singleton]
  simp

end MellinAveraging.PhaseWick

import Mathlib
import MellinAveraging.SAO.DiagonalAverage
import MellinAveraging.SAO.EdgeMoments
import MellinAveraging.CorrelatedDiag.Isserlis

/-!
# Edge moments with a correlated Gaussian diagonal: the path–Wick expansion

Step (1)–(2) of the comparison between the paper's correlated diagonal (§4.2) and the i.i.d.
`N(0,2)` diagonal of the stochastic Airy operator (§4.1).

* `flatSet`, `nFlat`, `flatSites`: the flat steps of a Motzkin path and their sites, in time
  order; `prod_pow_flatCount_eq`: `Π_i a_i^{n_i(p)} = Π_{r} a_{site(r)}`.
* `integral_trace_tridiag_pow_correlated`: for a centred Gaussian diagonal
  `a_i = Σ_l M(i,l) g_l` with covariance `C = cov M`,
  `E Tr G^k = Σ_{closed Motzkin p} hopWt(p) · W_C(p)`, where `W_C(p) = wickRec C` of the sites of
  the flat steps of `p`: every pairing of the flat steps contributes `Π_{pairs} C(i, j)`.
* `edgeMoment_eq_wick`: the i.i.d. case `C = 2δ` reproduces `SAO.edgeMoment 2`.
* `correlated_sub_edgeMoment`: the exact path-level difference between the correlated and the
  i.i.d. edge moments: only the change of the pairing weights `C` vs `2δ` along the flat steps.
* `wickRec_two`, `pair_smearing`: the one-pair sector, and the identity splitting
  `Σ_{ij} N(i,j)(C(i,j) - 2δ_{ij})` into a row-sum defect and a smearing term.
-/

open Finset Matrix MeasureTheory ProbabilityTheory
open MellinAveraging.SAO

namespace MellinAveraging.CorrelatedDiag

noncomputable section

variable {L : ℕ}

/-! ### Flat steps -/

/-- The flat steps (times `t` with `p_t = p_{t+1}`) of a path. -/
def flatSet {k : ℕ} (p : Fin (k + 1) → Fin L) : Finset (Fin k) := {t | p t.castSucc = p t.succ}

/-- The number of flat steps of a path. -/
def nFlat {k : ℕ} (p : Fin (k + 1) → Fin L) : ℕ := #(flatSet p)

/-- The sites of the flat steps of `p`, listed in time order. -/
def flatSites {k : ℕ} (p : Fin (k + 1) → Fin L) : Fin (nFlat p) → Fin L :=
  fun r => p ((flatSet p).orderIsoOfFin rfl r : Fin k).castSucc

/-- `Π_i a_i^{n_i(p)} = Π_r a_{site(r)}`: the monomial of a path is the product of the diagonal
entries met at its flat steps. -/
lemma prod_pow_flatCount_eq {R : Type*} [CommMonoid R] (a : Fin L → R) {k : ℕ}
    (p : Fin (k + 1) → Fin L) :
    ∏ i, a i ^ flatCount p i = ∏ r, a (flatSites p r) := by
  have h1 : ∏ r, a (flatSites p r) = ∏ t ∈ flatSet p, a (p t.castSucc) := by
    rw [← Finset.prod_coe_sort (flatSet p)]
    exact Fintype.prod_equiv ((flatSet p).orderIsoOfFin rfl).toEquiv _ _ (fun r => rfl)
  rw [h1, ← Finset.prod_fiberwise' (flatSet p) (fun t => p t.castSucc) a]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_const]
  congr 1
  unfold flatCount flatSet
  rw [Finset.filter_filter]
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨h1.trans h2.symm, h1⟩
  · exact ⟨h2, h1.symm.trans h2⟩

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

lemma integrable_prod_lin {ι : Type*} (M : ι → Λ → ℝ) {n : ℕ} (x : Fin n → ι) :
    Integrable (fun g : Λ → ℝ => ∏ r, (∑ l, M (x r) l * g l)) (stdGauss Λ) := by
  have hexp : ∀ g : Λ → ℝ, ∏ r, (∑ l, M (x r) l * g l) =
      ∑ ℓ : Fin n → Λ, (∏ r, M (x r) (ℓ r)) * ∏ r, g (ℓ r) := by
    intro g
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hexp]
  exact integrable_finsetSum _ fun ℓ _ => (integrable_monomial ℓ).const_mul _

/-! ### The path–Wick expansion -/

/-- **Edge moments with a correlated Gaussian diagonal.** For `a_i = Σ_l M(i,l) g_l` (centred
Gaussian with covariance `C = cov M`) and any off-diagonal `b`,
`E Tr G^k = Σ_{closed Motzkin p} hopWt(p) · wickRec C (sites of the flat steps of p)`. -/
theorem integral_trace_tridiag_pow_correlated (M : Fin L → Λ → ℝ) (b : ℕ → ℝ) (k : ℕ) :
    ∫ g, trace ((tridiag (fun i => ∑ l, M i l * g l) b) ^ k) ∂(stdGauss Λ) =
      ∑ p ∈ closedMotzkin L k, hopWt b p * wickRec (cov M) (nFlat p) (flatSites p) := by
  simp_rw [trace_tridiag_pow_eq, prod_pow_flatCount_eq]
  rw [integral_finsetSum _ fun p _ => (integrable_prod_lin M (flatSites p)).const_mul _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, isserlis M _ (flatSites p)]

/-! ### The i.i.d. case -/

/-- The diagonal covariance `2 δ_{ij}` of the i.i.d. `N(0,2)` diagonal. -/
def iidCov (i j : Fin L) : ℝ := if i = j then 2 else 0

/-- `a = √2 g`: the i.i.d. `N(0,2)` diagonal as a linear image of a standard Gaussian. -/
def iidM (i l : Fin L) : ℝ := if i = l then √2 else 0

lemma cov_iidM : cov (iidM (L := L)) = iidCov := by
  funext i j
  unfold cov iidM iidCov
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  by_cases h : i = j
  · subst h
    simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · simp [h, Ne.symm h]

lemma iidM_apply (g : Fin L → ℝ) (i : Fin L) : ∑ l, iidM i l * g l = √2 * g i := by
  unfold iidM
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · simp

lemma map_stdGauss_sqrt_two :
    (stdGauss (Fin L)).map (fun g i => √2 * g i) = Measure.pi fun _ : Fin L => gaussianReal 0 2 := by
  rw [stdGauss, Measure.pi_map_pi (fun _ => (measurable_const_mul √2).aemeasurable)]
  congr
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp

/-- **The i.i.d. case**: with `C = 2δ` the path–Wick expansion reproduces the edge moment of the
paper's matrix with i.i.d. `N(0,2)` diagonal. -/
theorem edgeMoment_eq_wick (L k : ℕ) :
    edgeMoment 2 L k = ((2 * √(L : ℝ)) ^ k)⁻¹ *
      ∑ p ∈ closedMotzkin L k, hopWt paperHop p * wickRec iidCov (nFlat p) (flatSites p) := by
  rw [edgeMoment, ← cov_iidM, ← integral_trace_tridiag_pow_correlated]
  congr 1
  rw [← map_stdGauss_sqrt_two, integral_map]
  · simp_rw [iidM_apply]
  · exact (by fun_prop : Measurable fun (g : Fin L → ℝ) (i : Fin L) => √2 * g i).aemeasurable
  · have : Continuous fun a : Fin L → ℝ => trace ((tridiag a paperHop) ^ k) := by
      have h : (fun a : Fin L → ℝ => trace ((tridiag a paperHop) ^ k)) = fun a =>
          ∑ p ∈ closedMotzkin L k, hopWt paperHop p * ∏ i, a i ^ flatCount p i :=
        funext fun a => trace_tridiag_pow_eq a paperHop k
      rw [h]
      fun_prop
    exact this.aestronglyMeasurable

/-- **Correlated vs. i.i.d. edge moments, exactly**: the difference is carried entirely by the
pairing weights of the flat steps, `C(i,j)` instead of `2δ_{ij}`. -/
theorem correlated_sub_edgeMoment (M : Fin L → Λ → ℝ) (k : ℕ) :
    ((2 * √(L : ℝ)) ^ k)⁻¹ *
        ∫ g, trace ((tridiag (fun i => ∑ l, M i l * g l) paperHop) ^ k) ∂(stdGauss Λ)
      - edgeMoment 2 L k =
      ((2 * √(L : ℝ)) ^ k)⁻¹ * ∑ p ∈ closedMotzkin L k, hopWt paperHop p *
        (wickRec (cov M) (nFlat p) (flatSites p) - wickRec iidCov (nFlat p) (flatSites p)) := by
  rw [integral_trace_tridiag_pow_correlated, edgeMoment_eq_wick, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-! ### The one-pair sector -/

/-- A single pair: `W_C(i, j) = C(i, j)`. -/
lemma wickRec_two {ι : Type*} (C : ι → ι → ℝ) (x : Fin 2 → ι) : wickRec C 2 x = C (x 0) (x 1) := by
  simp [wickRec]

/-- **Smearing identity for the one-pair sector**: with `N(i,j)` the total weight of paths whose
two flat steps sit at `i` and `j`,
`Σ_{ij} N(i,j)(C(i,j) - 2δ_{ij}) = Σ_i N(i,i)(Σ_j C(i,j) - 2) + Σ_{ij} C(i,j)(N(i,j) - N(i,i))`:
a row-sum defect plus a smearing term, which is small when `N(i,·)` varies little over the
correlation length of `C`. -/
lemma pair_smearing {ι : Type*} [Fintype ι] [DecidableEq ι] (N C : ι → ι → ℝ) :
    ∑ i, ∑ j, N i j * (C i j - if i = j then 2 else 0) =
      ∑ i, N i i * (∑ j, C i j - 2) + ∑ i, ∑ j, C i j * (N i j - N i i) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ j, N i j * (C i j - if i = j then 2 else 0) = ∑ j, N i j * C i j - 2 * N i i := by
    simp_rw [mul_sub, mul_ite, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  have e : ∑ j, C i j * (N i j - N i i) = ∑ j, N i j * C i j - N i i * ∑ j, C i j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, e]
  ring

end

end MellinAveraging.CorrelatedDiag

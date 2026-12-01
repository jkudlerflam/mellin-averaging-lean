import Mathlib
import MellinAveraging.Literature.Basic
import MellinAveraging.WhiteNoiseLimit.EnergyBound

/-!
# A measurable eigenvalue map for the Dumitriu–Edelman matrix

The literature statement `Literature.DumitriuEdelmanGUE` quantifies over *measurable* eigenvalue
maps of `deTridiag w`. Here:

* `isHermitian_deTridiag`: `deTridiag w` is real symmetric;
* `eigenvalues₀_le_add_real`: Weyl's inequality `λ_k(A) ≤ λ_k(A') + Σ_{ij}|A_ij - A'_ij|` for
  real symmetric matrices (from `SAO.eigenvalues_le_add`);
* `continuous_eigenvalues₀_deTridiag`, `measurable_deEig`, `isEigenvalueVectorR_deEig`: the
  eigenvalues `deEig w` of `deTridiag w` form a measurable eigenvalue map;
* `trace_exp_smul_sub_eq`: `Tr e^{τ(G - c)} = Σ_b e^{τ(λ_b - c)}` for real symmetric `G`.
-/

open Matrix MeasureTheory Finset Filter Topology

noncomputable section

namespace MellinAveraging.I5Compare

variable {N : ℕ}

theorem isHermitian_deTridiag (w : Literature.DECoord N) : (Literature.deTridiag w).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [Literature.deTridiag, Matrix.of_apply, star_trivial]
  by_cases h : j = i
  · subst h; rfl
  · have h' : ¬ i = j := fun e => h e.symm
    simp only [h, h', if_false]
    split_ifs <;> first | rfl | omega

/-- The quadratic forms of two real matrices differ by at most `Σ_{ij} |A_ij - A'_ij| |x|²`. -/
theorem quadForm_le_add_entrySum (A A' : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (A' *ᵥ x) + (∑ i, ∑ j, |A i j - A' i j|) * (x ⬝ᵥ x) := by
  have hsq : ∀ i, x i ^ 2 ≤ x ⬝ᵥ x := by
    intro i
    simp only [dotProduct]
    rw [sq]
    exact Finset.single_le_sum (f := fun k => x k * x k) (fun k _ => mul_self_nonneg _) (mem_univ i)
  have hxx : ∀ i j, |x i * x j| ≤ x ⬝ᵥ x := by
    intro i j
    have hi := hsq i
    have hj := hsq j
    rw [abs_mul]
    nlinarith [abs_nonneg (x i), abs_nonneg (x j), sq_abs (x i), sq_abs (x j),
      sq_nonneg (|x i| - |x j|)]
  have key : x ⬝ᵥ ((A - A') *ᵥ x) ≤ (∑ i, ∑ j, |A i j - A' i j|) * (x ⬝ᵥ x) := by
    calc x ⬝ᵥ ((A - A') *ᵥ x) = ∑ i, ∑ j, (A i j - A' i j) * (x i * x j) := by
          simp only [dotProduct, mulVec, Matrix.sub_apply, Finset.mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i, ∑ j, |A i j - A' i j| * (x ⬝ᵥ x) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hxx i j) (abs_nonneg _)
      _ = _ := by
          rw [Finset.sum_mul]
          exact sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have e : x ⬝ᵥ ((A - A') *ᵥ x) = x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (A' *ᵥ x) := by
    rw [sub_mulVec, dotProduct_sub]
  linarith

/-- **Weyl's inequality** for real symmetric matrices (sorted eigenvalues). -/
theorem eigenvalues₀_le_add_real {A A' : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) (k : Fin (Fintype.card (Fin N))) :
    hA.eigenvalues₀ k ≤ hA'.eigenvalues₀ k + ∑ i, ∑ j, |A i j - A' i j| := by
  refine SAO.eigenvalues_le_add (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA') finrank_euclideanSpace (fun x => ?_) k
  simp only [RCLike.re_to_real]
  rw [WhiteNoiseLimit.inner_toEuclideanLin_eq, WhiteNoiseLimit.inner_toEuclideanLin_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hxx : ∑ i, x i ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by simp [dotProduct, sq]
  rw [hxx]
  exact quadForm_le_add_entrySum A A' x.ofLp

theorem continuous_deTridiag_apply (i j : Fin N) :
    Continuous fun w : Literature.DECoord N => Literature.deTridiag w i j := by
  simp only [Literature.deTridiag, Matrix.of_apply]
  split_ifs
  · exact continuous_apply _
  · unfold Literature.deOffDiag
    refine Real.continuous_sqrt.comp (Continuous.div_const ?_ _)
    refine continuous_finsetSum _ fun l _ => ?_
    split_ifs
    · exact (continuous_apply _).pow 2
    · exact continuous_const
  · unfold Literature.deOffDiag
    refine Real.continuous_sqrt.comp (Continuous.div_const ?_ _)
    refine continuous_finsetSum _ fun l _ => ?_
    split_ifs
    · exact (continuous_apply _).pow 2
    · exact continuous_const
  · exact continuous_const

/-- The sorted eigenvalues of `deTridiag w` are continuous in `w`. -/
theorem continuous_eigenvalues₀_deTridiag (k : Fin (Fintype.card (Fin N))) :
    Continuous fun w : Literature.DECoord N => (isHermitian_deTridiag w).eigenvalues₀ k := by
  rw [continuous_iff_continuousAt]
  intro w0
  set S : Literature.DECoord N → ℝ := fun w =>
    ∑ i, ∑ j, |Literature.deTridiag w i j - Literature.deTridiag w0 i j| with hS
  have hSc : Continuous S := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_deTridiag_apply i j).sub continuous_const).abs
  have hS0 : S w0 = 0 := by simp [hS]
  have hb : ∀ w, |(isHermitian_deTridiag w).eigenvalues₀ k -
      (isHermitian_deTridiag w0).eigenvalues₀ k| ≤ S w := by
    intro w
    have e1 := eigenvalues₀_le_add_real (isHermitian_deTridiag w) (isHermitian_deTridiag w0) k
    have e2 := eigenvalues₀_le_add_real (isHermitian_deTridiag w0) (isHermitian_deTridiag w) k
    have hsym : (∑ i, ∑ j, |Literature.deTridiag w0 i j - Literature.deTridiag w i j|) = S w := by
      simp only [hS]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => abs_sub_comm _ _
    rw [hsym] at e2
    rw [abs_le]
    constructor <;> linarith
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun w => norm_nonneg _) (fun w => (Real.norm_eq_abs _).trans_le (hb w)) ?_
  rw [← hS0]
  exact hSc.continuousAt

/-- The eigenvalues of the Dumitriu–Edelman matrix. -/
def deEig (w : Literature.DECoord N) : Fin N → ℝ := (isHermitian_deTridiag w).eigenvalues

theorem measurable_deEig : Measurable (deEig : Literature.DECoord N → Fin N → ℝ) :=
  measurable_pi_iff.2 fun _ => (continuous_eigenvalues₀_deTridiag _).measurable

theorem isEigenvalueVectorR_deEig (w : Literature.DECoord N) :
    Literature.IsEigenvalueVectorR (Literature.deTridiag w) (deEig w) := by
  unfold Literature.IsEigenvalueVectorR deEig
  rw [(isHermitian_deTridiag w).charpoly_eq]
  rfl

/-- `Tr e^{τ G} = Σ_b e^{τ λ_b}` for real symmetric `G`. -/
theorem trace_exp_smul_eq {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsHermitian) (τ : ℝ) :
    trace (NormedSpace.exp (τ • G)) = ∑ b, Real.exp (τ * hG.eigenvalues b) := by
  have hspec := hG.spectral_theorem
  set u := hG.eigenvectorUnitary
  set U := Unitary.toUnits u
  have h1 : (u : Matrix (Fin N) (Fin N) ℝ) = (U : Matrix (Fin N) (Fin N) ℝ) := rfl
  have h2 : star (U : Matrix (Fin N) (Fin N) ℝ) =
      ((U⁻¹ : (Matrix (Fin N) (Fin N) ℝ)ˣ) : Matrix (Fin N) (Fin N) ℝ) := rfl
  rw [Unitary.conjStarAlgAut_apply, h1, h2] at hspec
  have hconj : τ • G = (U : Matrix (Fin N) (Fin N) ℝ) *
      diagonal (fun b => τ * hG.eigenvalues b) *
        ((U⁻¹ : (Matrix (Fin N) (Fin N) ℝ)ˣ) : Matrix (Fin N) (Fin N) ℝ) := by
    have hd : diagonal (fun b => τ * hG.eigenvalues b) =
        τ • diagonal (RCLike.ofReal ∘ hG.eigenvalues : Fin N → ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    conv_lhs => rw [hspec]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Matrix.exp_units_conj, Matrix.trace_units_conj, Matrix.exp_diagonal, trace_diagonal]
  simp [Real.exp_eq_exp_ℝ]

/-- `Tr e^{τ(G - c)} = Σ_b e^{τ(λ_b - c)}` for real symmetric `G`. -/
theorem trace_exp_smul_sub_eq {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsHermitian) (τ c : ℝ) :
    trace (NormedSpace.exp (τ • (G - c • (1 : Matrix (Fin N) (Fin N) ℝ)))) =
      ∑ b, Real.exp (τ * (hG.eigenvalues b - c)) := by
  have e : τ • (G - c • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      (-(τ * c)) • (1 : Matrix (Fin N) (Fin N) ℝ) + τ • G := by
    rw [smul_sub, smul_smul, sub_eq_add_neg, add_comm, neg_smul]
  rw [e, WhiteNoiseLimit.exp_smul_one_add_real, trace_smul, smul_eq_mul, trace_exp_smul_eq hG,
    Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

end MellinAveraging.I5Compare

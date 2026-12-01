import Mathlib
import MellinAveraging.I5Compare.FeynmanKac
import MellinAveraging.WhiteNoiseLimit.PaperOperator

/-!
# Bond noise as site noise: the structural step of the GUE/Dumitriu–Edelman comparison

(PROOF.md §5.1, 5.2, 5.4.) The Dumitriu–Edelman matrix carries noise on the diagonal **and** on
the bonds, the paper's Gaussian model on the diagonal only. For a tridiagonal matrix with bond
weights `b_j = √(j+1) + β_j` (`paperHop j + β j`, sites `0, …, L-1`, the edge at `L-1`) and
diagonal `d`, the edge operator `L^{1/6}(2√L - tridiag(d; b))` (`deEdgeOp`) is **exactly**

    H₀ - L^{1/6} diag(ξ)  +  L^{1/6} Σ_j β_j (ψ_j - ψ_{j+1})²,      ξ_i = d_i + β_i + β_{i-1}

(`bond_to_site`): the bond noise acts as site noise `β_i + β_{i-1}` plus a kinetic perturbation.
If every bond is either relatively small (`|β_j| ≤ η √(j+1)`) or deep in the confining potential
(`4 L^{1/6}|β_j| ≤ η min(W_j, W_{j+1})`), the kinetic perturbation is at most `η H₀`
(`abs_kinetic_le`), so the operator is sandwiched between `(1 ∓ η) H₀ - L^{1/6} diag ξ`
(`quadForm_deEdgeOp_le`, `le_quadForm_deEdgeOp`) and so are its thermal traces
(`trace_exp_deEdgeOp_le`, `le_trace_exp_deEdgeOp`).

For independent site noise `g_i` (variance 1) and bond noise `β_j` (variance `σ_j² ≤ 1/4`, which
holds for `χ_{2(j+1)}/√2` by Watson's inequality), the covariance of `ξ` is dominated by the
white covariance `2 I`, with the explicit high-pass remainder
`2|ℓ|² - ℓᵀC^ξℓ = Σ_j [(1/4 - σ_j²)(ℓ_j + ℓ_{j+1})² + (1/4)(ℓ_j - ℓ_{j+1})²] + ℓ_0²/2`
(`quadCov_white_eq`), so Theorem A applies (`white_sub_xi_le`).
-/

open Matrix NormedSpace Finset

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit

variable {L : ℕ}

/-- `s = L^{1/6}`. -/
noncomputable abbrev sL (L : ℕ) : ℝ := (L : ℝ) ^ ((1 : ℝ) / 6)

/-- The edge operator `L^{1/6}(2√L - tridiag(d; b))` of a tridiagonal matrix with diagonal `d`
and bond weights `b` (the weight `b (L-1)` is the Dirichlet bond to the outside, as in
`paperEdgeOp`). -/
noncomputable def deEdgeOp (L : ℕ) (d : Fin L → ℝ) (b : ℕ → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  ((sL L * (2 * √(L : ℝ))) • (1 : Matrix (Fin L) (Fin L) ℝ) - tridiag 0 (fun j => sL L * b j)) +
    diagonal (fun i => -(sL L * d i))

/-- The effective site noise `ξ_i = d_i + β_i + β_{i-1}`. -/
def siteNoise (d : Fin L → ℝ) (β : ℕ → ℝ) (i : Fin L) : ℝ :=
  d i + β i + (if (i : ℕ) = 0 then 0 else β ((i : ℕ) - 1))

/-- The site-noise operator `H₀ - L^{1/6} diag ξ` (`= H₀ + diag U`, `U = -L^{1/6} ξ`). -/
noncomputable def siteOp (L : ℕ) (ξ : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  paperEdgeOp L + diagonal (fun i => -(sL L * ξ i))

lemma quadForm_add_diagonal (A : Matrix (Fin L) (Fin L) ℝ) (v x : Fin L → ℝ) :
    x ⬝ᵥ ((A + diagonal v) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + ∑ i, v i * x i ^ 2 := by
  rw [add_mulVec, dotProduct_add]
  congr 1
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dirichletForm_add (b c : ℕ → ℝ) (x : Fin L → ℝ) :
    dirichletForm (fun j => b j + c j) x = dirichletForm b x + dirichletForm c x := by
  unfold dirichletForm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma dirichletForm_smul (s : ℝ) (b : ℕ → ℝ) (x : Fin L → ℝ) :
    dirichletForm (fun j => s * b j) x = s * dirichletForm b x := by
  unfold dirichletForm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Bond-to-site identity** (exact): `ψᵀ deEdgeOp ψ = ψᵀ (H₀ - s diag ξ) ψ + s D_β(ψ)`. -/
theorem bond_to_site (d : Fin L → ℝ) (β : ℕ → ℝ) (x : Fin L → ℝ) :
    x ⬝ᵥ (deEdgeOp L d (fun j => paperHop j + β j) *ᵥ x) =
      x ⬝ᵥ (siteOp L (siteNoise d β) *ᵥ x) + sL L * dirichletForm β x := by
  unfold deEdgeOp siteOp
  rw [quadForm_add_diagonal, quadForm_add_diagonal, quadForm_free, paperEdgeOp_quadForm]
  have hD : dirichletForm (fun j => sL L * (paperHop j + β j)) x =
      dirichletForm (paperBond L) x + sL L * dirichletForm β x := by
    unfold dirichletForm paperBond
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hD]
  have e1 : ∀ i : Fin L, (sL L * (2 * √(L : ℝ)) - sL L * (paperHop i + β i) -
      (if (i : ℕ) = 0 then 0 else sL L * (paperHop ((i : ℕ) - 1) + β ((i : ℕ) - 1)))) * x i ^ 2 +
      -(sL L * d i) * x i ^ 2 =
      paperPot L i * x i ^ 2 + -(sL L * siteNoise d β i) * x i ^ 2 := by
    intro i
    unfold paperPot siteNoise paperBond
    split_ifs <;> ring
  have e2 := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin L))) => e1 i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e2
  linarith [e2]

/-- **Kinetic bound**: if every bond is relatively small or deep, `|s D_β(ψ)| ≤ η ψᵀH₀ψ`. -/
theorem abs_kinetic_le {β : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hβ : ∀ j < L, |β j| ≤ η * paperHop j ∨
      4 * sL L * |β j| ≤ η * min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)))
    (x : Fin L → ℝ) :
    |sL L * dirichletForm β x| ≤ η * (x ⬝ᵥ (paperEdgeOp L *ᵥ x)) := by
  rw [paperEdgeOp_quadForm]
  have hs : 0 ≤ sL L := by positivity
  set W : ℕ → ℝ := extZ (paperPot L)
  have hW : ∀ j, 0 ≤ W j := by
    intro j
    unfold W extZ
    split_ifs
    · exact paperPot_nonneg L _
    · exact le_rfl
  set e : ℕ → ℝ := extZ x
  -- per-bond bound
  have hbond : ∀ j ∈ range L, sL L * |β j| * (e j - e (j + 1)) ^ 2 ≤
      η * (paperBond L j * (e j - e (j + 1)) ^ 2) +
        η / 2 * (W j * e j ^ 2 + W (j + 1) * e (j + 1) ^ 2) := by
    intro j hj
    have hjL := Finset.mem_range.mp hj
    have hsq : 0 ≤ (e j - e (j + 1)) ^ 2 := sq_nonneg _
    have hrest : 0 ≤ η / 2 * (W j * e j ^ 2 + W (j + 1) * e (j + 1) ^ 2) := by
      have := hW j; have := hW (j + 1); positivity
    rcases hβ j hjL with h | h
    · have : sL L * |β j| * (e j - e (j + 1)) ^ 2 ≤ η * (paperBond L j * (e j - e (j + 1)) ^ 2) := by
        unfold paperBond
        have := mul_le_mul_of_nonneg_left h hs
        nlinarith [mul_le_mul_of_nonneg_right this hsq]
      linarith
    · have h2 : (e j - e (j + 1)) ^ 2 ≤ 2 * (e j ^ 2 + e (j + 1) ^ 2) := by
        nlinarith [sq_nonneg (e j + e (j + 1))]
      have hmin1 : min (W j) (W (j + 1)) ≤ W j := min_le_left _ _
      have hmin2 : min (W j) (W (j + 1)) ≤ W (j + 1) := min_le_right _ _
      have hsb : 0 ≤ sL L * |β j| := mul_nonneg hs (abs_nonneg _)
      have h3 : sL L * |β j| ≤ η / 4 * min (W j) (W (j + 1)) := by linarith
      have h4 : sL L * |β j| * (e j - e (j + 1)) ^ 2 ≤
          η / 4 * min (W j) (W (j + 1)) * (2 * (e j ^ 2 + e (j + 1) ^ 2)) :=
        mul_le_mul h3 h2 hsq (by have := le_min (hW j) (hW (j + 1)); positivity)
      have h5 : η / 4 * min (W j) (W (j + 1)) * (2 * (e j ^ 2 + e (j + 1) ^ 2)) ≤
          η / 2 * (W j * e j ^ 2 + W (j + 1) * e (j + 1) ^ 2) := by
        have a1 : min (W j) (W (j + 1)) * e j ^ 2 ≤ W j * e j ^ 2 :=
          mul_le_mul_of_nonneg_right hmin1 (sq_nonneg _)
        have a2 : min (W j) (W (j + 1)) * e (j + 1) ^ 2 ≤ W (j + 1) * e (j + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hmin2 (sq_nonneg _)
        nlinarith
      have : 0 ≤ η * (paperBond L j * (e j - e (j + 1)) ^ 2) := by
        have : 0 ≤ paperBond L j := by unfold paperBond paperHop; positivity
        positivity
      linarith
  -- sum over bonds
  have hsum : |sL L * dirichletForm β x| ≤ ∑ j ∈ range L, sL L * |β j| * (e j - e (j + 1)) ^ 2 := by
    unfold dirichletForm
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (sq_nonneg (e j - e (j + 1)))]
    ring_nf
    exact le_rfl
  refine hsum.trans ((Finset.sum_le_sum hbond).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold dirichletForm; rfl
  · -- the potential terms
    have hpot : ∑ i : Fin L, paperPot L i * x i ^ 2 = ∑ j ∈ range L, W j * e j ^ 2 := by
      rw [← WhiteNoiseLimit.sum_fin_eq_sum_range (fun j => W j * e j ^ 2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [W, e, extZ_coe]
    rw [hpot, Finset.sum_add_distrib]
    have hshift : ∑ j ∈ range L, W (j + 1) * e (j + 1) ^ 2 ≤ ∑ j ∈ range L, W j * e j ^ 2 := by
      rcases L with _ | n
      · simp
      · rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hz : W (n + 1) * e (n + 1) ^ 2 = 0 := by
          simp only [W, e, extZ_of_le _ (le_refl (n + 1)), zero_mul]
        rw [hz, add_zero]
        have : 0 ≤ W 0 * e 0 ^ 2 := mul_nonneg (hW 0) (sq_nonneg _)
        linarith
    nlinarith [hshift, Finset.sum_nonneg fun j (_ : j ∈ range L) => mul_nonneg (hW j) (sq_nonneg (e j))]

lemma quadForm_smul (c : ℝ) (A : Matrix (Fin L) (Fin L) ℝ) (x : Fin L → ℝ) :
    x ⬝ᵥ ((c • A) *ᵥ x) = c * (x ⬝ᵥ (A *ᵥ x)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Upper form bound: `deEdgeOp ≤ (1 + η) H₀ - s diag ξ`. -/
theorem quadForm_deEdgeOp_le (d : Fin L → ℝ) {β : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hβ : ∀ j < L, |β j| ≤ η * paperHop j ∨
      4 * sL L * |β j| ≤ η * min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)))
    (x : Fin L → ℝ) :
    x ⬝ᵥ (deEdgeOp L d (fun j => paperHop j + β j) *ᵥ x) ≤
      x ⬝ᵥ (((1 + η) • paperEdgeOp L + diagonal (fun i => -(sL L * siteNoise d β i))) *ᵥ x) := by
  rw [bond_to_site, quadForm_add_diagonal, quadForm_smul]
  unfold siteOp
  rw [quadForm_add_diagonal]
  have := (abs_le.mp (abs_kinetic_le hη hβ x)).2
  nlinarith

/-- Lower form bound: `(1 - η) H₀ - s diag ξ ≤ deEdgeOp`. -/
theorem le_quadForm_deEdgeOp (d : Fin L → ℝ) {β : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hβ : ∀ j < L, |β j| ≤ η * paperHop j ∨
      4 * sL L * |β j| ≤ η * min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)))
    (x : Fin L → ℝ) :
    x ⬝ᵥ (((1 - η) • paperEdgeOp L + diagonal (fun i => -(sL L * siteNoise d β i))) *ᵥ x) ≤
      x ⬝ᵥ (deEdgeOp L d (fun j => paperHop j + β j) *ᵥ x) := by
  rw [bond_to_site, quadForm_add_diagonal, quadForm_smul]
  unfold siteOp
  rw [quadForm_add_diagonal]
  have := (abs_le.mp (abs_kinetic_le hη hβ x)).1
  nlinarith

lemma isHermitian_tridiag_zero (b : ℕ → ℝ) : (tridiag (0 : Fin L → ℝ) b).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, tridiag_transpose]

lemma isHermitian_diagonal_real (v : Fin L → ℝ) : (diagonal v).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose]

lemma deEdgeOp_isHermitian (d : Fin L → ℝ) (b : ℕ → ℝ) : (deEdgeOp L d b).IsHermitian := by
  unfold deEdgeOp
  exact ((isHermitian_one.smul (IsSelfAdjoint.all _)).sub (isHermitian_tridiag_zero _)).add
    (isHermitian_diagonal_real _)

lemma sandwichOp_isHermitian (c : ℝ) (v : Fin L → ℝ) :
    (c • paperEdgeOp L + diagonal v).IsHermitian :=
  ((paperEdgeOp_isHermitian L).smul (IsSelfAdjoint.all c)).add (isHermitian_diagonal_real v)

/-- **Trace sandwich, upper half**: `Tr e^{-t deEdgeOp} ≤ Tr e^{-t((1-η)H₀ - s diag ξ)}`. -/
theorem trace_exp_deEdgeOp_le (d : Fin L → ℝ) {β : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hβ : ∀ j < L, |β j| ≤ η * paperHop j ∨
      4 * sL L * |β j| ≤ η * min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)))
    {t : ℝ} (ht : 0 ≤ t) :
    trace (exp ((-t) • deEdgeOp L d (fun j => paperHop j + β j))) ≤
      trace (exp ((-t) • ((1 - η) • paperEdgeOp L +
        diagonal (fun i => -(sL L * siteNoise d β i))))) := by
  have h := trace_exp_le_of_quadForm (C := 0)
    (((deEdgeOp_isHermitian d _).smul (IsSelfAdjoint.all (-t))))
    ((sandwichOp_isHermitian (1 - η) _).smul (IsSelfAdjoint.all (-t))) fun x => by
      rw [quadForm_smul, quadForm_smul, zero_mul, add_zero]
      have := le_quadForm_deEdgeOp d hη hβ x
      nlinarith
  simpa using h

/-- **Trace sandwich, lower half**: `Tr e^{-t((1+η)H₀ - s diag ξ)} ≤ Tr e^{-t deEdgeOp}`. -/
theorem le_trace_exp_deEdgeOp (d : Fin L → ℝ) {β : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hβ : ∀ j < L, |β j| ≤ η * paperHop j ∨
      4 * sL L * |β j| ≤ η * min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)))
    {t : ℝ} (ht : 0 ≤ t) :
    trace (exp ((-t) • ((1 + η) • paperEdgeOp L +
        diagonal (fun i => -(sL L * siteNoise d β i))))) ≤
      trace (exp ((-t) • deEdgeOp L d (fun j => paperHop j + β j))) := by
  have h := trace_exp_le_of_quadForm (C := 0)
    ((sandwichOp_isHermitian (1 + η) _).smul (IsSelfAdjoint.all (-t)))
    (((deEdgeOp_isHermitian d _).smul (IsSelfAdjoint.all (-t)))) fun x => by
      rw [quadForm_smul, quadForm_smul, zero_mul, add_zero]
      have := quadForm_deEdgeOp_le d hη hβ x
      nlinarith
  simpa using h

end MellinAveraging.I5Compare

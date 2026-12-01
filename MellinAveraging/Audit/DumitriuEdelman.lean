import MellinAveraging.Audit.Weyl

/-!
# Audit: the Dumitriu–Edelman tridiagonal model at `β = 2`, verbatim

`Literature.DumitriuEdelmanGUE` is a *restatement* of a published theorem: its matrix `deTridiag`
lists the sub-diagonal in the reverse order with respect to the source, and its normalization is
`(∫ gueWeight)⁻¹`. This file states the published theorem verbatim (at `β = 2`) and proves that it
implies the project's hypothesis.

**Source.** I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. **43**
(2002) 5830–5847 (arXiv:math-ph/0206043), §2.3 ("The eigendistribution of the β-Hermite
ensemble"), the definition of `H_β` before **Theorem 2.12**, Theorem 2.12 together with the closing
remark of its proof (dropping the ordering of the eigenvalues gives the unordered density
`c_H^β |Δ(λ)|^β e^{-½∑λ_i²}`), and eq. (2) for `c_H^β`.

* `DumitriuEdelmanTheorem212` — the verbatim statement (`β = 2`).
* `dumitriuEdelmanGUE_of_de` — `DumitriuEdelmanTheorem212 → Literature.DumitriuEdelmanGUE`.
* `deConstH_two` — DE's explicit constant (2) at `β = 2` equals `(∫ gueWeight)⁻¹`; proved from the
  project's Mehta integral, so the explicit value in the verbatim statement is consistent.

**Proof of the reduction.** The reversal `i ↦ N-1-i` of the sites conjugates DE's `H_2` into the
project's `deTridiag`, after relabelling the i.i.d. Gaussian coordinates by a bijection of the
index type (`deRelabel`: diagonal `i ↦ N-1-i`; off-diagonal rows `i ↦ N-2-i` for `i ≤ N-2`, the
unused row `N-1` fixed). The relabelling preserves `deCoordLaw` and the conjugation preserves the
characteristic polynomial.
-/

open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped ENNReal Nat Real

noncomputable section

namespace MellinAveraging.Audit

open MellinAveraging.Literature WeylAudit

/-! ## The verbatim statement -/

/-- **The `χ_k` distribution, realized.** `χ_k` is the law of the Euclidean length
`√(g_1² + ⋯ + g_k²)` of a vector of `k` i.i.d. standard Gaussians (equivalently, the law with
density `2^{1-k/2} x^{k-1} e^{-x²/2}/Γ(k/2)` on `x > 0`). DE use `χ` in this sense: in the proof
of their Theorem 2.1 the length of a Gaussian vector of `n - 1` entries of variance `1/2` is
identified as `χ_{n-1}/√2`. For integer `k` this realization is the definition. Here
`g : Fin m → ℝ` supplies the Gaussians and the first `k ≤ m` of them are used. -/
def chiOfGaussians {m : ℕ} (k : ℕ) (g : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ l : Fin m, if (l : ℕ) < k then g l ^ 2 else 0)

/-- DE's sub-diagonal entry at position `i` (0-indexed from the top, `i = 0, …, n-2`):
`(1/√2) χ_{(n-1-i)β}` with `β = 2`, realized from the Gaussians `w (inr (i, l))`, `l < 2(n-1-i)`.
From the top this reads `(1/√2)χ_{(n-1)β}, (1/√2)χ_{(n-2)β}, …, (1/√2)χ_β`, as in DE. (Position
`n-1` would be `χ_0 = 0`; it does not occur in the matrix.) -/
def deSubdiag {n : ℕ} (w : DECoord n) (i : Fin n) : ℝ :=
  (1 / Real.sqrt 2) * chiOfGaussians ((n - 1 - (i : ℕ)) * 2) (fun l => w (Sum.inr (i, l)))

/-- **DE's `H_β` at `β = 2`**, §2.3:
`H_β ∼ (1/√2) tridiag(N(0,2), …; χ_{(n-1)β}, …, χ_β)`, which DE explain as: the `n` diagonal and
`n − 1` sub-diagonal entries are mutually independent, standard normal on the diagonal and
`(1/√2) χ_{kβ}` on the sub-diagonal. Diagonal entry `r`: the standard Gaussian
`w (inl r)`; sub-diagonal entry `(c+1, c)` and its mirror `(c, c+1)`: `deSubdiag w c`. The entries
use disjoint sets of i.i.d. coordinates, hence are mutually independent. -/
def deHermiteMatrix {n : ℕ} (w : DECoord n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c =>
    if r = c then w (Sum.inl r)
    else if (r : ℕ) = c + 1 then deSubdiag w c
    else if (c : ℕ) = r + 1 then deSubdiag w r
    else 0

/-- DE eq. (2): `c_H^β = (2π)^{-n/2} ∏_{j=1}^n Γ(1 + β/2)/Γ(1 + (β/2) j)`. -/
def deConstH (β : ℝ) (n : ℕ) : ℝ :=
  (2 * π) ^ (-(n : ℝ) / 2) *
    ∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + β / 2) / Real.Gamma (1 + β / 2 * j)

/-- The density of Theorem 2.12 at `β = 2`:
`f_β(λ) = c_H^β ∏_{i<j} |λ_i - λ_j|^β e^{-½∑_i λ_i²} = c_H^β |Δ(λ)|^β e^{-½∑_i λ_i²}`. -/
def deJointDensity (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  deConstH 2 n * |∏ i : Fin n, ∏ j ∈ Ioi i, (x i - x j)| ^ 2 *
    Real.exp (-(1 / 2) * ∑ i, x i ^ 2)

/-- **Dumitriu–Edelman, Theorem 2.12, `β = 2`**, verbatim (unordered form).

*Source.* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002)
5830–5847, §2.3, Theorem 2.12. Content (paraphrased): for `H_β` as above, the joint density of
the eigenvalues is `f_β(λ) = c_H^β ∏_{i<j} |λ_i − λ_j|^β e^{−½∑_{i=1}^n λ_i²}
= c_H^β |Δ(λ)|^β e^{−½∑ λ_i²}`, with `c_H^β` given by eq. (2). The theorem's statement orders the
eigenvalues increasingly, but the density displayed is the *unordered* one: the proof derives
`n! c_H^β Δ(λ)^β e^{-½∑λ_i²} dλ` for the ordered eigenvalues and then remarks that dropping the
ordering leaves the density `c_H^β |Δ(λ)|^β e^{-½∑λ_i²}`. (Read literally with the ordering, the
display would integrate to `1/n!`.) We state the unordered form.

*Conventions, one by one.*
* `n ∈ ℕ`, `n ≥ 1`; the matrix is `deHermiteMatrix w` with `w ∼ deCoordLaw n` (i.i.d. `N(0,1)`
  coordinates), see `deHermiteMatrix`, `deSubdiag`, `chiOfGaussians` for the realization of the
  `N(0,1)` diagonal and of the independent `(1/√2)χ_{(n-1-i)β}` sub-diagonal.
* "The eigenvalues": any measurable `ev w : Fin n → ℝ` listing the eigenvalues of
  `deHermiteMatrix w` with multiplicity (`charpoly = ∏ (X - λ_i)`, `IsEigenvalueVectorR`).
* "Unordered joint density `p`": the eigenvalues listed in a uniformly random order, independent of
  the matrix, have law `volume.withDensity p` on `ℝ^n`; the law of `ev ∘ σ` with `σ` uniform on
  the `n!` permutations is `(n!)⁻¹ ∑_σ (deCoordLaw n).map (ev · ∘ σ)`.
* `p = deJointDensity n`, with `Δ(λ) = ∏_{i<j} (λ_i - λ_j)` as in the theorem (DE's eq. (7) writes
  `∏_{i≠j}`, a typo: with `i ≠ j` the exponent would double), `β = 2`, and `c_H^2` from eq. (2)
  (`deConstH 2 n`; it equals `(∫ |Δ|² e^{-∑λ²/2})⁻¹`, `deConstH_two`). -/
def DumitriuEdelmanTheorem212 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ev : DECoord n → (Fin n → ℝ), Measurable ev →
    (∀ w, IsEigenvalueVectorR (deHermiteMatrix w) (ev w)) →
      (n ! : ℝ≥0∞)⁻¹ • ∑ σ : Equiv.Perm (Fin n), (deCoordLaw n).map (fun w => ev w ∘ σ) =
        (volume : Measure (Fin n → ℝ)).withDensity fun x => ENNReal.ofReal (deJointDensity n x)

/-! ## The constant and the density -/

namespace DEAudit


theorem prod_Icc_factorial (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, (j ! : ℝ) = (n ! : ℝ) * ∏ k ∈ Finset.range n, (k ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    ring

/-- DE's constant (2) at `β = 2` is the inverse of Mehta's integral (proved in the project):
`c_H^2 = (2π)^{-n/2} ∏_{j=1}^n 1/j! = (∫ |Δ|² e^{-∑λ²/2})⁻¹`. -/
theorem _root_.MellinAveraging.Audit.deConstH_two (n : ℕ) : deConstH 2 n = (GUE.gueNorm n)⁻¹ := by
  have h2 : ∀ j : ℕ, Real.Gamma (1 + (2 : ℝ) / 2) / Real.Gamma (1 + (2 : ℝ) / 2 * j) =
      ((j ! : ℝ))⁻¹ := by
    intro j
    have e1 : (1 : ℝ) + 2 / 2 = (1 : ℕ) + 1 := by norm_num
    have e2 : (1 : ℝ) + 2 / 2 * j = (j : ℝ) + 1 := by ring
    rw [e1, e2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Nat.factorial_one,
      Nat.cast_one, one_div]
  rw [deConstH, Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_inv_distrib, prod_Icc_factorial,
    two_pi_rpow_neg_half, GUE.gueNorm, ← mul_inv]
  congr 1
  ring

theorem deJointDensity_eq (n : ℕ) (x : Fin n → ℝ) :
    deJointDensity n x = (GUE.gueNorm n)⁻¹ * gueWeight n x := by
  rw [deJointDensity, deConstH_two, gueWeight, sq_abs, ← Finset.prod_pow, mul_assoc]
  congr 2
  · exact Finset.prod_congr rfl fun i _ => by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ => by ring
  · congr 1
    ring

theorem deJointDensity_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ deJointDensity n x := by
  rw [deJointDensity_eq]
  exact mul_nonneg (inv_nonneg.2 (GUE.gueNorm_pos n).le) (gueWeight_nonneg n x)

theorem measurable_deJointDensity (n : ℕ) : Measurable (deJointDensity n) := by
  have : deJointDensity n = fun x => (GUE.gueNorm n)⁻¹ * gueWeight n x :=
    funext (deJointDensity_eq n)
  rw [this]
  exact measurable_const.mul (measurable_gueWeight n)

/-! ## Reversing the sites -/

/-- The relabelling of the off-diagonal rows: `i ↦ N-2-i` for `i ≤ N-2`; the unused row `N-1`
is fixed. -/
def deOffFun (N : ℕ) (i : Fin N) : Fin N :=
  if h : (i : ℕ) + 1 < N then ⟨N - 2 - i, by omega⟩ else i

theorem deOffFun_involutive (N : ℕ) : Function.Involutive (deOffFun N) := by
  intro i
  by_cases h : (i : ℕ) + 1 < N
  · have h' : N - 2 - (i : ℕ) + 1 < N := by omega
    simp only [deOffFun, h, h', dite_true]
    ext
    simp only
    omega
  · simp only [deOffFun, h, dite_false]

/-- `deOffFun` as a permutation (it is an involution). -/
def deOffPerm (N : ℕ) : Equiv.Perm (Fin N) := (deOffFun_involutive N).toPerm

theorem deOffPerm_val {N : ℕ} (i : Fin N) (h : (i : ℕ) + 1 < N) :
    (deOffPerm N i : ℕ) = N - 2 - i := by
  show (deOffFun N i : ℕ) = _
  simp only [deOffFun, h, dite_true]

/-- The relabelling of the coordinates of `DECoord N`: diagonal `i ↦ N-1-i`, off-diagonal rows by
`deOffPerm`. -/
def deRelabel (N : ℕ) : (Fin N ⊕ (Fin N × Fin (2 * N))) ≃ (Fin N ⊕ (Fin N × Fin (2 * N))) :=
  Equiv.sumCongr Fin.revPerm ((deOffPerm N).prodCongr (Equiv.refl _))

/-- The relabelling `w ↦ w ∘ deRelabel N` of the i.i.d. coordinates, as a measurable equivalence. -/
def deRelabelEquiv (N : ℕ) : DECoord N ≃ᵐ DECoord N :=
  MeasurableEquiv.arrowCongr' (deRelabel N).symm (MeasurableEquiv.refl ℝ)

theorem deRelabelEquiv_apply {N : ℕ} (w : DECoord N) : deRelabelEquiv N w = w ∘ deRelabel N := rfl

/-- Relabelling i.i.d. coordinates preserves their law. -/
theorem measurePreserving_relabel (N : ℕ) :
    MeasurePreserving (deRelabelEquiv N) (deCoordLaw N) (deCoordLaw N) :=
  measurePreserving_arrowCongr'
    (fun _ : Fin N ⊕ (Fin N × Fin (2 * N)) => gaussianReal 0 1)
    (fun _ : Fin N ⊕ (Fin N × Fin (2 * N)) => gaussianReal 0 1) (deRelabel N).symm
    (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)

theorem deOffDiag_relabel {N : ℕ} (w : DECoord N) (i : Fin N) (h : (i : ℕ) + 1 < N) :
    deOffDiag (w ∘ deRelabel N) i = deSubdiag w (deOffPerm N i) := by
  have hb : (N - 1 - (deOffPerm N i : ℕ)) * 2 = 2 * ((i : ℕ) + 1) := by
    rw [deOffPerm_val i h]
    omega
  rw [deOffDiag, deSubdiag, chiOfGaussians, hb]
  simp only [Function.comp_apply, deRelabel, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Reversing the sites: `deTridiag (w ∘ deRelabel N)` is DE's `H_2(w)` with rows and columns
listed in reverse order. -/
theorem deTridiag_relabel {N : ℕ} (w : DECoord N) :
    deTridiag (w ∘ deRelabel N) = (deHermiteMatrix w).submatrix Fin.rev Fin.rev := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [deTridiag, deHermiteMatrix, Matrix.submatrix_apply, Matrix.of_apply, Fin.rev_inj,
    Fin.val_rev]
  by_cases hij : i = j
  · subst hij
    simp [deRelabel]
  · rw [ite_eq_right hij, ite_eq_right hij]
    by_cases h1 : (i : ℕ) + 1 = j
    · rw [ite_eq_left h1, ite_eq_left (show N - ((i : ℕ) + 1) = N - ((j : ℕ) + 1) + 1 by omega),
        deOffDiag_relabel w i (by omega)]
      congr 1
      ext
      rw [deOffPerm_val i (by omega), Fin.val_rev]
      omega
    · rw [ite_eq_right h1, ite_eq_right (show ¬ N - ((i : ℕ) + 1) = N - ((j : ℕ) + 1) + 1 by omega)]
      by_cases h2 : (j : ℕ) + 1 = i
      · rw [ite_eq_left h2, ite_eq_left (show N - ((j : ℕ) + 1) = N - ((i : ℕ) + 1) + 1 by omega),
          deOffDiag_relabel w j (by omega)]
        congr 1
        ext
        rw [deOffPerm_val j (by omega), Fin.val_rev]
        omega
      · rw [ite_eq_right h2,
          ite_eq_right (show ¬ N - ((j : ℕ) + 1) = N - ((i : ℕ) + 1) + 1 by omega)]

theorem charpoly_deTridiag_relabel {N : ℕ} (w : DECoord N) :
    (deTridiag (w ∘ deRelabel N)).charpoly = (deHermiteMatrix w).charpoly := by
  rw [deTridiag_relabel]
  have := Matrix.charpoly_reindex (Fin.revPerm (n := N)).symm (deHermiteMatrix w)
  exact this

end DEAudit

open DEAudit

/-! ## The reduction -/

/-- **The project's `DumitriuEdelmanGUE` follows from the verbatim Dumitriu–Edelman Theorem 2.12
(`β = 2`).** -/
theorem dumitriuEdelmanGUE_of_de (h : DumitriuEdelmanTheorem212) : DumitriuEdelmanGUE := by
  intro N hN f hf hfb hfs ev hev hevR
  have hT := measurePreserving_relabel N
  have hcm : ∀ σ : Equiv.Perm (Fin N), Measurable fun y : Fin N → ℝ => y ∘ σ :=
    fun σ => measurable_pi_iff.2 fun i => measurable_pi_apply _
  set ev' : DECoord N → (Fin N → ℝ) := fun w => ev (w ∘ deRelabel N) with hev'
  have hm' : Measurable ev' := hev.comp hT.measurable
  have hR' : ∀ w, IsEigenvalueVectorR (deHermiteMatrix w) (ev' w) := by
    intro w
    unfold IsEigenvalueVectorR
    rw [← charpoly_deTridiag_relabel]
    exact hevR _
  have hlaw := h N hN ev' hm' hR'
  obtain ⟨C, hC⟩ := hfb
  have hbd : ∀ x, ‖f x‖ ≤ C := fun x => by rw [Real.norm_eq_abs]; exact hC x
  have : IsProbabilityMeasure (deCoordLaw N) := by
    unfold deCoordLaw
    infer_instance
  -- integrate `f` against the left side
  have hL : ∫ x, f x ∂((N ! : ℝ≥0∞)⁻¹ • ∑ σ : Equiv.Perm (Fin N),
      (deCoordLaw N).map (fun w => ev' w ∘ σ)) = ∫ w, f (ev' w) ∂(deCoordLaw N) := by
    have hint : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
        Integrable f ((deCoordLaw N).map (fun w => ev' w ∘ σ)) := by
      intro σ _
      have hmσ : Measurable fun w => ev' w ∘ σ := (hcm σ).comp hm'
      have : IsProbabilityMeasure ((deCoordLaw N).map (fun w => ev' w ∘ σ)) :=
        (Measure.isProbabilityMeasure_map_iff hmσ.aemeasurable).2 inferInstance
      exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hbd)
    rw [integral_smul_measure, integral_finsetSum_measure hint]
    have hσ : ∀ σ : Equiv.Perm (Fin N), ∫ x, f x ∂((deCoordLaw N).map (fun w => ev' w ∘ σ)) =
        ∫ w, f (ev' w) ∂(deCoordLaw N) := by
      intro σ
      have hmσ : Measurable fun w => ev' w ∘ σ := (hcm σ).comp hm'
      rw [integral_map hmσ.aemeasurable hf.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun w => hfs σ (ev' w))
    simp_rw [hσ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast N.factorial_ne_zero), one_mul]
  -- integrate `f` against the right side
  have hR : ∫ x, f x ∂((volume : Measure (Fin N → ℝ)).withDensity
      fun x => ENNReal.ofReal (deJointDensity N x)) = gueExpect N f := by
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_deJointDensity N).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (deJointDensity_nonneg N _), deJointDensity_eq, smul_eq_mul]
    rw [gueExpect, integral_gueWeight]
    have : ∀ x, (GUE.gueNorm N)⁻¹ * gueWeight N x * f x =
        (GUE.gueNorm N)⁻¹ * (f x * gueWeight N x) := fun x => by ring
    simp_rw [this]
    rw [integral_const_mul, div_eq_inv_mul]
  have hT' : ∫ w, f (ev' w) ∂(deCoordLaw N) = ∫ w, f (ev w) ∂(deCoordLaw N) := by
    exact hT.integral_comp' (fun w => f (ev w))
  rw [← hT', ← hL, hlaw, hR]

end MellinAveraging.Audit

#print axioms MellinAveraging.Audit.dumitriuEdelmanGUE_of_de
#print axioms MellinAveraging.Audit.deConstH_two

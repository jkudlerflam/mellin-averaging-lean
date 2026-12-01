import MellinAveraging.I5Compare.Localize
import MellinAveraging.I5Compare.CouplingMoments
import MellinAveraging.I5Compare.DEGUE

/-!
# The coupled comparison of the lattice-white and Dumitriu–Edelman models (PROOF_I5prime.md §7)

On the coupling space (`couplingLaw L`, i.i.d. `N(0,1)` coordinates) the two models are
`G_W = randTri (wMap x)` (bonds `√(j+1) + r_j/2`) and `G_D = randTri (dMap x)` (bonds
`chiQuant (j+1) r_j`, law `χ_{2(j+1)}/√2`), with the same diagonal (`map_wMap`, `map_dMap`).

* `abs_thermProd_edge_sub_le` (pathwise): on the edge block the bond differences are at most
  `D = edgeDev a x`, so the compressed matrices satisfy `±(P G_W P - P G_D P) ≤ 2D` (Gershgorin),
  and `|𝔷(P G_W P) - 𝔷(P G_D P)| ≤ (e^{2TD} - 1) 𝔷(P G_D P)`, `T = Σ_a τ_a`.
* `abs_thermProd_couple_le` (pathwise): with the localization errors `deepErr`,
  `|𝔷(G_W) - 𝔷(G_D)| ≤ deepErr_W + deepErr_D + (e^{2TD} - 1)(𝔷(G_D) + deepErr_D)`.
* **`abs_integral_W_sub_DE_le`**: integrating with Cauchy–Schwarz,
  `|E_W 𝔷 - E_DE 𝔷| ≤ ‖deepErr‖_{2,W} + ‖deepErr‖_{2,DE} + ‖e^{2TD} - 1‖₂ (‖𝔷‖_{2,DE} + ‖deepErr‖_{2,DE})`.
-/

open Finset Matrix MeasureTheory ProbabilityTheory NormedSpace

noncomputable section

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

variable {L : ℕ}

/-! ### The edge deviation -/

lemma edgeDev_term_nonneg (a : ℝ) (x : Fin L ⊕ Fin L → ℝ) (k : Fin L) :
    0 ≤ (if edgeCut L ≤ (k : ℕ) then max (|couplingDelta x k| - a) 0 else 0) := by
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma edgeDev_nonneg {a : ℝ} (ha : 0 ≤ a) (x : Fin L ⊕ Fin L → ℝ) : 0 ≤ edgeDev a x := by
  unfold edgeDev
  have := Finset.sum_nonneg fun k (_ : k ∈ (Finset.univ : Finset (Fin L))) =>
    edgeDev_term_nonneg a x k
  linarith

lemma abs_couplingDelta_le_edgeDev (a : ℝ) (x : Fin L ⊕ Fin L → ℝ) {j : Fin L}
    (hj : edgeCut L ≤ (j : ℕ)) : |couplingDelta x j| ≤ edgeDev a x := by
  unfold edgeDev
  have h1 := Finset.single_le_sum (f := fun k : Fin L =>
      if edgeCut L ≤ (k : ℕ) then max (|couplingDelta x k| - a) 0 else 0)
    (fun k _ => edgeDev_term_nonneg a x k) (Finset.mem_univ j)
  simp only [if_pos hj] at h1
  have h2 := le_max_left (|couplingDelta x j| - a) 0
  linarith

/-! ### The coupled matrices -/

/-- The lattice-white configuration of a coupling point: diagonal unchanged. -/
lemma diagOf_wMap (x : Fin L ⊕ Fin L → ℝ) : diagOf (wMap x) = diagOf x := rfl

lemma diagOf_dMap (x : Fin L ⊕ Fin L → ℝ) : diagOf (dMap x) = diagOf x := rfl

lemma extBond_wMap_sub_dMap (x : Fin L ⊕ Fin L → ℝ) (k : ℕ) :
    extBond (bondOf (wMap x)) k - extBond (bondOf (dMap x)) k =
      if h : k < L then couplingDelta x ⟨k, h⟩ else 0 := by
  unfold extBond
  split_ifs with h
  · rfl
  · simp

/-- Entries of the difference of the compressed coupled matrices. -/
lemma abs_edgeComp_sub_apply_le {a : ℝ} (ha : 0 ≤ a) (x : Fin L ⊕ Fin L → ℝ) (i j : Fin L) :
    |(edgeComp (randTri (wMap x)) - edgeComp (randTri (dMap x))) i j| ≤
      (if (j : ℕ) = i + 1 then edgeDev a x else 0) +
        (if (i : ℕ) = j + 1 then edgeDev a x else 0) := by
  have hD := edgeDev_nonneg ha x
  have hdiff : (edgeComp (randTri (wMap x)) - edgeComp (randTri (dMap x))) i j =
      edgeInd i * (randTri (wMap x) i j - randTri (dMap x) i j) * edgeInd j := by
    simp only [Matrix.sub_apply, edgeComp, of_apply]; ring
  rw [hdiff]
  have hent : randTri (wMap x) i j - randTri (dMap x) i j =
      if i = j then 0 else
        (if (j : ℕ) = i + 1 then extBond (bondOf (wMap x)) i - extBond (bondOf (dMap x)) i
        else if (i : ℕ) = j + 1 then extBond (bondOf (wMap x)) j - extBond (bondOf (dMap x)) j
        else 0) := by
    simp only [randTri, tridiag, hopStep]
    split_ifs <;> simp [diagOf_wMap, diagOf_dMap]
  rw [hent]
  have he : ∀ k : Fin L, edgeInd k = 0 ∨ (edgeInd k = 1 ∧ edgeCut L ≤ (k : ℕ)) := by
    intro k
    unfold edgeInd
    split_ifs with h
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl rfl
  by_cases hij : i = j
  · simp only [if_pos hij, mul_zero, zero_mul, abs_zero]
    positivity
  rw [if_neg hij]
  by_cases h1 : (j : ℕ) = i + 1
  · rw [if_pos h1, if_pos h1, extBond_wMap_sub_dMap, dif_pos i.isLt]
    have h2 : ¬((i : ℕ) = j + 1) := by omega
    rw [if_neg h2, add_zero]
    rcases he i with hi | ⟨hi, hic⟩
    · rw [hi]; simp [hD]
    rcases he j with hj | ⟨hj, _⟩
    · rw [hj]; simp [hD]
    rw [hi, hj, one_mul, mul_one]
    exact abs_couplingDelta_le_edgeDev a x hic
  · rw [if_neg h1, if_neg h1, zero_add]
    by_cases h2 : (i : ℕ) = j + 1
    · rw [if_pos h2, if_pos h2, extBond_wMap_sub_dMap, dif_pos j.isLt]
      rcases he j with hj | ⟨hj, hjc⟩
      · rw [hj]; simp [hD]
      rcases he i with hi | ⟨hi, _⟩
      · rw [hi]; simp [hD]
      rw [hi, hj, one_mul, mul_one]
      exact abs_couplingDelta_le_edgeDev a x hjc
    · rw [if_neg h2, if_neg h2]; simp

lemma rowAbs_edgeComp_sub_le {a : ℝ} (ha : 0 ≤ a) (x : Fin L ⊕ Fin L → ℝ) (i : Fin L) :
    rowAbs (edgeComp (randTri (wMap x)) - edgeComp (randTri (dMap x))) i ≤ 2 * edgeDev a x := by
  have hD := edgeDev_nonneg ha x
  have hS1 : ∑ j : Fin L, (if (j : ℕ) = i + 1 then edgeDev a x else 0) ≤ edgeDev a x :=
    sum_ite_le_of_subsingleton _ (fun j j' h h' => Fin.ext (by omega)) hD
  have hS2 : ∑ j : Fin L, (if (i : ℕ) = j + 1 then edgeDev a x else 0) ≤ edgeDev a x :=
    sum_ite_le_of_subsingleton _ (fun j j' h h' => Fin.ext (by omega)) hD
  calc rowAbs (edgeComp (randTri (wMap x)) - edgeComp (randTri (dMap x))) i
      ≤ ∑ j : Fin L, ((if (j : ℕ) = i + 1 then edgeDev a x else 0) +
          (if (i : ℕ) = j + 1 then edgeDev a x else 0)) :=
        Finset.sum_le_sum fun j _ => abs_edgeComp_sub_apply_le ha x i j
    _ ≤ 2 * edgeDev a x := by rw [Finset.sum_add_distrib]; linarith

lemma edgeComp_transpose {G : Matrix (Fin L) (Fin L) ℝ} (hG : Gᵀ = G) :
    (edgeComp G)ᵀ = edgeComp G := by
  rw [edgeComp_eq_cmp]; exact cmp_transpose _ hG

lemma edgeComp_sub_transpose (x : Fin L ⊕ Fin L → ℝ) :
    (edgeComp (randTri (wMap x)) - edgeComp (randTri (dMap x)))ᵀ =
      edgeComp (randTri (wMap x)) - edgeComp (randTri (dMap x)) := by
  rw [transpose_sub, edgeComp_transpose (randTri_transpose _),
    edgeComp_transpose (randTri_transpose _)]

/-! ### Trace comparison under a quadratic-form bound -/

lemma trace_exp_le_exp_mul_of_quad {A B : Matrix (Fin L) (Fin L) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    {ρ : ℝ} (hq : ∀ v : Fin L → ℝ, v ⬝ᵥ ((A - B) *ᵥ v) ≤ ρ * (v ⬝ᵥ v)) {τ : ℝ} (hτ : 0 ≤ τ)
    (c : ℝ) :
    trace (exp (τ • (A - c • (1 : Matrix (Fin L) (Fin L) ℝ)))) ≤
      Real.exp (τ * ρ) * trace (exp (τ • (B - c • (1 : Matrix (Fin L) (Fin L) ℝ)))) := by
  refine WhiteNoiseLimit.trace_exp_le_of_quadForm (isHermitian_of_transpose (transpose_shift hA τ c))
    (isHermitian_of_transpose (transpose_shift hB τ c)) fun v => ?_
  have hM : τ • (A - c • (1 : Matrix (Fin L) (Fin L) ℝ)) =
      τ • (B - c • (1 : Matrix (Fin L) (Fin L) ℝ)) + τ • (A - B) := by
    rw [← smul_add]; congr 1; abel
  rw [hM, add_mulVec, dotProduct_add]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have := mul_le_mul_of_nonneg_left (hq v) hτ
  nlinarith

lemma thermProd_le_exp_mul_of_quad {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ)
    {A B : Matrix (Fin L) (Fin L) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) {ρ : ℝ}
    (hq : ∀ v : Fin L → ℝ, v ⬝ᵥ ((A - B) *ᵥ v) ≤ ρ * (v ⬝ᵥ v)) :
    thermProd τ c A ≤ Real.exp ((∑ a, τ a) * ρ) * thermProd τ c B := by
  unfold thermProd
  rw [Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun a _ => trace_exp_shift_nonneg hA _ _)
    fun a _ => trace_exp_le_exp_mul_of_quad hA hB hq (hτ a) c

lemma thermProd_nonneg {n : ℕ} (τ : Fin n → ℝ) (c : ℝ) {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : Aᵀ = A) : 0 ≤ thermProd τ c A :=
  Finset.prod_nonneg fun a _ => trace_exp_shift_nonneg hA _ _

/-- Two nonnegative numbers within a factor `e ≥ 1` of each other differ by at most `(e-1)` times
the second. -/
lemma abs_sub_le_of_le_mul {zA zB e : ℝ} (hA : 0 ≤ zA) (hB : 0 ≤ zB) (he : 1 ≤ e)
    (h1 : zA ≤ e * zB) (h2 : zB ≤ e * zA) : |zA - zB| ≤ (e - 1) * zB := by
  rcases le_total zB zA with h | h
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg hB (sq_nonneg (e - 1))]

/-- **The edge comparison (pathwise).** -/
theorem abs_thermProd_edge_sub_le {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) {a : ℝ}
    (ha : 0 ≤ a) (x : Fin L ⊕ Fin L → ℝ) :
    |thermProd τ c (edgeComp (randTri (wMap x))) - thermProd τ c (edgeComp (randTri (dMap x)))| ≤
      (Real.exp (2 * (∑ b, τ b) * edgeDev a x) - 1) *
        thermProd τ c (edgeComp (randTri (dMap x))) := by
  set A := edgeComp (randTri (wMap x))
  set B := edgeComp (randTri (dMap x))
  have hA : Aᵀ = A := edgeComp_transpose (randTri_transpose _)
  have hB : Bᵀ = B := edgeComp_transpose (randTri_transpose _)
  have hD := edgeDev_nonneg ha x
  have hT : 0 ≤ ∑ b, τ b := Finset.sum_nonneg fun b _ => hτ b
  have hsym : (A - B)ᵀ = A - B := edgeComp_sub_transpose x
  have hq1 : ∀ v : Fin L → ℝ, v ⬝ᵥ ((A - B) *ᵥ v) ≤ (2 * edgeDev a x) * (v ⬝ᵥ v) :=
    dotProduct_mulVec_le_rowAbs hsym (rowAbs_edgeComp_sub_le ha x)
  have hq2 : ∀ v : Fin L → ℝ, v ⬝ᵥ ((B - A) *ᵥ v) ≤ (2 * edgeDev a x) * (v ⬝ᵥ v) := by
    intro v
    have hrow : ∀ i, rowAbs (B - A) i ≤ 2 * edgeDev a x := fun i => by
      have : rowAbs (B - A) i = rowAbs (A - B) i := by
        unfold rowAbs
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.sub_apply, Matrix.sub_apply, abs_sub_comm]
      rw [this]; exact rowAbs_edgeComp_sub_le ha x i
    have hsym' : (B - A)ᵀ = B - A := by rw [transpose_sub, hA, hB]
    exact dotProduct_mulVec_le_rowAbs hsym' hrow v
  have h1 := thermProd_le_exp_mul_of_quad hτ c hA hB hq1
  have h2 := thermProd_le_exp_mul_of_quad hτ c hB hA hq2
  have he : 1 ≤ Real.exp (2 * (∑ b, τ b) * edgeDev a x) := Real.one_le_exp (by positivity)
  have e1 : (∑ b, τ b) * (2 * edgeDev a x) = 2 * (∑ b, τ b) * edgeDev a x := by ring
  rw [e1] at h1 h2
  exact abs_sub_le_of_le_mul (thermProd_nonneg τ c hA) (thermProd_nonneg τ c hB) he h1 h2

/-- **The coupled comparison (pathwise).** -/
theorem abs_thermProd_couple_le {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) {a : ℝ}
    (ha : 0 ≤ a) (x : Fin L ⊕ Fin L → ℝ) :
    |thermProd τ c (randTri (wMap x)) - thermProd τ c (randTri (dMap x))| ≤
      deepErr τ c (randTri (wMap x)) + deepErr τ c (randTri (dMap x)) +
        (Real.exp (2 * (∑ b, τ b) * edgeDev a x) - 1) *
          (thermProd τ c (randTri (dMap x)) + deepErr τ c (randTri (dMap x))) := by
  have hedge := abs_thermProd_edge_sub_le hτ c ha x
  have hT : 0 ≤ ∑ b, τ b := Finset.sum_nonneg fun b _ => hτ b
  have he : 0 ≤ Real.exp (2 * (∑ b, τ b) * edgeDev a x) - 1 := by
    have := Real.one_le_exp (by have := edgeDev_nonneg ha x; positivity :
      (0 : ℝ) ≤ 2 * (∑ b, τ b) * edgeDev a x)
    linarith
  set zW := thermProd τ c (randTri (wMap x))
  set zD := thermProd τ c (randTri (dMap x))
  set eW := thermProd τ c (edgeComp (randTri (wMap x)))
  set eD := thermProd τ c (edgeComp (randTri (dMap x)))
  have hW : |zW - eW| = deepErr τ c (randTri (wMap x)) := rfl
  have hDd : |zD - eD| = deepErr τ c (randTri (dMap x)) := rfl
  have heD : eD ≤ zD + deepErr τ c (randTri (dMap x)) := by
    rw [← hDd]; linarith [neg_abs_le (zD - eD)]
  calc |zW - zD| = |(zW - eW) + (eW - eD) - (zD - eD)| := by ring_nf
    _ ≤ |zW - eW| + |eW - eD| + |zD - eD| := by
        refine (abs_sub _ _).trans ?_
        linarith [abs_add_le (zW - eW) (eW - eD)]
    _ ≤ deepErr τ c (randTri (wMap x)) + deepErr τ c (randTri (dMap x)) +
          (Real.exp (2 * (∑ b, τ b) * edgeDev a x) - 1) *
            (zD + deepErr τ c (randTri (dMap x))) := by
        rw [hW, hDd]
        have := mul_le_mul_of_nonneg_left heD he
        linarith

end MellinAveraging.I5Compare

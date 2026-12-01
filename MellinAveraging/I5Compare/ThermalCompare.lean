import Mathlib
import MellinAveraging.I5Compare.ThermalSeries

/-!
# Comparison of two bond laws for the thermal product (input I5′, step 2; PROOF_I5prime.md (2.1)–(2.3))

`G = tridiag(a; b)` with independent diagonal entries `a_i ~ η_i` and bond entries `b_j ~ ν_j`
(joint law `jointLaw η ν`). For the truncated thermal product `thermK`:

* `integral_thermK`: `E 𝔷_K = Σ_k Π_a w_a(k_a) Σ_P Π_j m_{ν_j}(N_j(P)) Π_i m_{η_i}(n_i(P))`;
* **`abs_integral_thermK_sub_le`**: two bond laws `ν, ν'` (same `η`, `m_{η_i} ≥ 0`, `m_{ν'_j} > 0`)
  satisfy `|E_ν 𝔷_K - E_ν' 𝔷_K| ≤ ⟨|Π_j m_ν/m_{ν'} - 1|⟩_{ν',K}` (`loopSum`);
* **`abs_integral_thermProd_sub_le`**: if all laws have exponential moments, the truncation is
  removed: `|E_ν 𝔷 - E_ν' 𝔷| ≤ B` as soon as `⟨|Π_j m_ν/m_{ν'} - 1|⟩_{ν',K} ≤ B` for every `K`.
-/

open Finset Matrix MeasureTheory Filter Topology

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

variable {L : ℕ}

/-- The random tridiagonal matrix of a joint configuration (diagonal `inl`, bonds `inr`). -/
noncomputable def randTri (x : Fin L ⊕ Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  tridiag (diagOf x) (extBond (bondOf x))

lemma thermK_eq_sum {n : ℕ} (τ : Fin n → ℝ) (c : ℝ) (K : ℕ) (G : Matrix (Fin L) (Fin L) ℝ) :
    thermK τ c K G = ∑ k ∈ Fintype.piFinset (fun _ : Fin n => range K),
      (∏ a, serW (τ a) c (k a)) * ∏ a, trace (G ^ k a) := by
  unfold thermK
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]

/-- The truncated loop functional `⟨Φ⟩_{ν,K}` of the bond law `ν`: the path sum of `E 𝔷_K` with
the observable `Φ(k, P)` inserted. -/
noncomputable def loopSum {n : ℕ} (η ν : Fin L → Measure ℝ) (τ : Fin n → ℝ) (c : ℝ) (K : ℕ)
    (Φ : (k : Fin n → ℕ) → ((a : Fin n) → Fin (k a + 1) → Fin L) → ℝ) : ℝ :=
  ∑ k ∈ Fintype.piFinset (fun _ : Fin n => range K), (∏ a, serW (τ a) c (k a)) *
    ∑ P ∈ Fintype.piFinset fun a => closedMotzkin L (k a),
      ((∏ j, mom (ν j) (∑ a, bondCount (P a) j)) * ∏ i, mom (η i) (∑ a, flatCount (P a) i)) *
        Φ k P

section Random

variable (η ν : Fin L → Measure ℝ) [∀ i, IsProbabilityMeasure (η i)]
  [∀ i, IsProbabilityMeasure (ν i)]

lemma integrable_prod_trace_randTri (hη : ∀ i, HasAllMoments (η i))
    (hν : ∀ i, HasAllMoments (ν i)) {n : ℕ} (k : Fin n → ℕ) :
    Integrable (fun x => ∏ a, trace ((randTri x) ^ k a)) (jointLaw η ν) := by
  unfold randTri
  simp_rw [prod_trace_tridiag_pow_bond]
  exact integrable_finsetSum _ fun P _ => integrable_prod_pow_joint η ν hη hν _ _

/-- `E 𝔷_K` as a path sum (`loopSum` with `Φ = 1`). -/
theorem integral_thermK (hη : ∀ i, HasAllMoments (η i)) (hν : ∀ i, HasAllMoments (ν i))
    {n : ℕ} (τ : Fin n → ℝ) (c : ℝ) (K : ℕ) :
    ∫ x, thermK τ c K (randTri x) ∂(jointLaw η ν) = loopSum η ν τ c K (fun _ _ => 1) := by
  simp_rw [thermK_eq_sum]
  rw [integral_finsetSum _ fun k _ =>
    (integrable_prod_trace_randTri η ν hη hν k).const_mul _]
  unfold loopSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  congr 1
  unfold randTri
  rw [integral_prod_trace_tridiag_pow_randomBond η ν hη hν]
  simp

end Random

/-- **Path-by-path comparison of two bond laws** for the truncated thermal product. -/
theorem abs_integral_thermK_sub_le (η ν ν' : Fin L → Measure ℝ)
    [∀ i, IsProbabilityMeasure (η i)] [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] (hη : ∀ i, HasAllMoments (η i))
    (hν : ∀ i, HasAllMoments (ν i)) (hν' : ∀ i, HasAllMoments (ν' i))
    (hη0 : ∀ i r, 0 ≤ mom (η i) r) (hν'0 : ∀ j r, 0 < mom (ν' j) r)
    {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) (K : ℕ) :
    |(∫ x, thermK τ c K (randTri x) ∂(jointLaw η ν)) -
        ∫ x, thermK τ c K (randTri x) ∂(jointLaw η ν')| ≤
      loopSum η ν' τ c K (fun k P =>
        |(∏ j, mom (ν j) (∑ a, bondCount (P a) j)) /
          (∏ j, mom (ν' j) (∑ a, bondCount (P a) j)) - 1|) := by
  rw [integral_thermK η ν hη hν, integral_thermK η ν' hη hν']
  unfold loopSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hw : 0 ≤ ∏ a, serW (τ a) c (k a) :=
    Finset.prod_nonneg fun a _ => by unfold serW; have := hτ a; positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hw]
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ => ?_)
  set A := ∏ j, mom (ν j) (∑ a, bondCount (P a) j)
  set B := ∏ j, mom (ν' j) (∑ a, bondCount (P a) j)
  set E := ∏ i, mom (η i) (∑ a, flatCount (P a) i)
  have hB : 0 < B := Finset.prod_pos fun j _ => hν'0 j _
  have hE : 0 ≤ E := Finset.prod_nonneg fun i _ => hη0 i _
  have e : A * E * 1 - B * E * 1 = B * E * (A / B - 1) := by field_simp
  rw [e, abs_mul, abs_of_nonneg (by positivity)]

/-! ### Removing the truncation -/

/-- Exponential moments of a law on `ℝ`. -/
def HasExpMoments (ν : Measure ℝ) : Prop := ∀ s : ℝ, 0 ≤ s → Integrable (fun y => Real.exp (s * |y|)) ν

lemma abs_randTri_apply_le (x : Fin L ⊕ Fin L → ℝ) (i j : Fin L) :
    |randTri x i j| ≤ |diagOf x i| + |bondOf x i| + |bondOf x j| := by
  have h1 := abs_nonneg (diagOf x i)
  have h2 := abs_nonneg (x (Sum.inr i))
  have h3 := abs_nonneg (x (Sum.inr j))
  unfold randTri tridiag hopStep extBond bondOf
  split_ifs with ha hb hc hd he
  · subst ha; linarith
  · have : (⟨(i : ℕ), hc⟩ : Fin L) = i := rfl
    rw [this]; linarith
  · simp only [abs_zero]; linarith
  · have : (⟨(j : ℕ), he⟩ : Fin L) = j := rfl
    rw [this]; linarith
  · simp only [abs_zero]; linarith
  · simp only [abs_zero]; linarith

lemma entryAbs_randTri_le (x : Fin L ⊕ Fin L → ℝ) :
    entryAbs (randTri x) ≤ L * (∑ i, |diagOf x i| + 2 * ∑ j, |bondOf x j|) := by
  unfold entryAbs
  calc ∑ i, ∑ j, |randTri x i j| ≤ ∑ i : Fin L, ∑ j : Fin L,
        (|diagOf x i| + |bondOf x i| + |bondOf x j|) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_randTri_apply_le x i j
    _ = L * (∑ i, |diagOf x i| + 2 * ∑ j, |bondOf x j|) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring

section Limit

variable (η ν : Fin L → Measure ℝ) [∀ i, IsProbabilityMeasure (η i)]
  [∀ i, IsProbabilityMeasure (ν i)]

/-- The integrable majorant of all truncations. -/
noncomputable def thermDom {n : ℕ} (τ : Fin n → ℝ) (c : ℝ) (x : Fin L ⊕ Fin L → ℝ) : ℝ :=
  (∏ a, ((L : ℝ) * Real.exp (τ a - τ a * c))) *
    ∏ s : Fin L ⊕ Fin L, Real.exp ((∑ a, τ a) * L * (Sum.elim (fun _ => (1 : ℝ)) (fun _ => 2) s) *
      |x s|)

lemma integrable_thermDom (hη : ∀ i, HasExpMoments (η i)) (hν : ∀ i, HasExpMoments (ν i))
    {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) :
    Integrable (thermDom τ c) (jointLaw η ν) := by
  unfold thermDom jointLaw
  refine Integrable.const_mul ?_ _
  have hT : 0 ≤ ∑ a, τ a := Finset.sum_nonneg fun a _ => hτ a
  refine Integrable.fintype_prod (f := fun s (y : ℝ) => Real.exp ((∑ a, τ a) * L *
    (Sum.elim (fun _ => (1 : ℝ)) (fun _ => 2) s) * |y|)) fun s => ?_
  rcases s with i | i
  · simpa using hη i ((∑ a, τ a) * L * 1) (by positivity)
  · simpa using hν i ((∑ a, τ a) * L * 2) (by positivity)

lemma abs_thermK_randTri_le {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) (K : ℕ)
    (x : Fin L ⊕ Fin L → ℝ) : |thermK τ c K (randTri x)| ≤ thermDom τ c x := by
  refine (abs_thermK_le hτ c K _).trans ?_
  unfold thermDom
  set r := ∑ i, |diagOf x i| + 2 * ∑ j, |bondOf x j|
  have hr : max 1 (entryAbs (randTri x)) ≤ 1 + L * r := by
    have h1 := entryAbs_randTri_le x
    have h0 := entryAbs_nonneg (randTri x)
    have : 0 ≤ (L : ℝ) * r := by positivity
    exact max_le (by linarith) (by linarith)
  have hprod : ∏ s : Fin L ⊕ Fin L, Real.exp ((∑ a, τ a) * L *
      (Sum.elim (fun _ => (1 : ℝ)) (fun _ => 2) s) * |x s|) = Real.exp ((∑ a, τ a) * (L * r)) := by
    rw [← Real.exp_sum, Fintype.sum_sum_type]
    congr 1
    simp only [Sum.elim_inl, Sum.elim_inr, diagOf, bondOf, r, ← Finset.mul_sum]
    ring
  rw [hprod, Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have := mul_le_mul_of_nonneg_left hr (hτ a)
  nlinarith

lemma continuous_thermK_randTri {n : ℕ} (τ : Fin n → ℝ) (c : ℝ) (K : ℕ) :
    Continuous fun x : Fin L ⊕ Fin L → ℝ => thermK τ c K (randTri x) := by
  have hG : Continuous fun x : Fin L ⊕ Fin L → ℝ => randTri x := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold randTri tridiag hopStep extBond diagOf bondOf
    split_ifs <;> fun_prop
  unfold thermK
  refine continuous_finsetProd _ fun a _ => continuous_finsetSum _ fun k _ => ?_
  exact continuous_const.mul ((hG.pow k).matrix_trace)

/-- `E 𝔷_K → E 𝔷` (dominated convergence). -/
theorem tendsto_integral_thermK (hη : ∀ i, HasExpMoments (η i)) (hν : ∀ i, HasExpMoments (ν i))
    {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) :
    Tendsto (fun K => ∫ x, thermK τ c K (randTri x) ∂(jointLaw η ν)) atTop
      (𝓝 (∫ x, thermProd τ c (randTri x) ∂(jointLaw η ν))) :=
  tendsto_integral_of_dominated_convergence (thermDom τ c)
    (fun K => (continuous_thermK_randTri τ c K).aestronglyMeasurable)
    (integrable_thermDom η ν hη hν hτ c)
    (fun K => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_thermK_randTri_le hτ c K x)
    (Eventually.of_forall fun x => tendsto_thermK τ c (randTri x))

end Limit

lemma hasExpMoments_hasAllMoments {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : HasExpMoments ν) :
    HasAllMoments ν := by
  intro r
  refine ((h 1 zero_le_one).const_mul (r.factorial : ℝ)).mono' ?_
    (Eventually.of_forall fun y => ?_)
  · exact (continuous_pow r).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_pow, one_mul]
    have := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) r
    rw [div_le_iff₀ (by positivity)] at this
    linarith

/-- **Comparison of two bond laws for the thermal product**: if every truncated loop functional
of `|Π m_ν/m_{ν'} - 1|` is at most `B`, then `|E_ν 𝔷 - E_ν' 𝔷| ≤ B`. -/
theorem abs_integral_thermProd_sub_le (η ν ν' : Fin L → Measure ℝ)
    [∀ i, IsProbabilityMeasure (η i)] [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] (hη : ∀ i, HasExpMoments (η i))
    (hν : ∀ i, HasExpMoments (ν i)) (hν' : ∀ i, HasExpMoments (ν' i))
    (hη0 : ∀ i r, 0 ≤ mom (η i) r) (hν'0 : ∀ j r, 0 < mom (ν' j) r)
    {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) {B : ℝ}
    (hB : ∀ K, loopSum η ν' τ c K (fun k P =>
        |(∏ j, mom (ν j) (∑ a, bondCount (P a) j)) /
          (∏ j, mom (ν' j) (∑ a, bondCount (P a) j)) - 1|) ≤ B) :
    |(∫ x, thermProd τ c (randTri x) ∂(jointLaw η ν)) -
        ∫ x, thermProd τ c (randTri x) ∂(jointLaw η ν')| ≤ B := by
  have h := ((tendsto_integral_thermK η ν hη hν hτ c).sub
    (tendsto_integral_thermK η ν' hη hν' hτ c)).abs
  refine le_of_tendsto' h fun K => (abs_integral_thermK_sub_le η ν ν'
    (fun i => hasExpMoments_hasAllMoments (hη i)) (fun i => hasExpMoments_hasAllMoments (hν i))
    (fun i => hasExpMoments_hasAllMoments (hν' i)) hη0 hν'0 hτ c K).trans (hB K)

end MellinAveraging.I5Compare

import Mathlib
import MellinAveraging.PlateauLindeberg.Spectral
import MellinAveraging.GUE.Householder

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace MellinAveraging.PlateauLindeberg

/-- The `x¹`-direction of slot `σ = ((k ≤ l), α)`. -/
def elemA (L P : ℕ) (σ : QuasiRandom.PhaseIdx L P) : Matrix (Fin L) (Fin L) ℂ :=
  if σ.1.1.1 < σ.1.1.2 then
    (((Real.sqrt P)⁻¹ : ℝ) : ℂ) •
      (Matrix.single σ.1.1.1 σ.1.1.2 1 + Matrix.single σ.1.1.2 σ.1.1.1 1)
  else ((Real.sqrt (2 / P) : ℝ) : ℂ) • Matrix.single σ.1.1.1 σ.1.1.1 1

/-- The `x²`-direction of slot `σ = ((k ≤ l), α)`. -/
def elemB (L P : ℕ) (σ : QuasiRandom.PhaseIdx L P) : Matrix (Fin L) (Fin L) ℂ :=
  if σ.1.1.1 < σ.1.1.2 then
    (((Real.sqrt P)⁻¹ : ℝ) : ℂ) • (Complex.I • Matrix.single σ.1.1.1 σ.1.1.2 1 -
      Complex.I • Matrix.single σ.1.1.2 σ.1.1.1 1)
  else 0

section Entries

variable {L P : ℕ}

theorem elemA_apply_of_lt {k l : Fin L} (hkl : k < l) (σ : QuasiRandom.PhaseIdx L P) :
    elemA L P σ k l = if σ.1.1 = (k, l) then (((Real.sqrt P)⁻¹ : ℝ) : ℂ) else 0 := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, α⟩ := σ
  simp only [elemA, Prod.mk.injEq]
  split_ifs with h1 h2 <;> simp_all [Matrix.single_apply] <;> grind

theorem elemB_apply_of_lt {k l : Fin L} (hkl : k < l) (σ : QuasiRandom.PhaseIdx L P) :
    elemB L P σ k l =
      if σ.1.1 = (k, l) then (((Real.sqrt P)⁻¹ : ℝ) : ℂ) * Complex.I else 0 := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, α⟩ := σ
  simp only [elemB, Prod.mk.injEq]
  split_ifs with h1 h2 <;> simp_all [Matrix.single_apply] <;> grind

theorem elemA_apply_of_gt {k l : Fin L} (hlk : l < k) (σ : QuasiRandom.PhaseIdx L P) :
    elemA L P σ k l = if σ.1.1 = (l, k) then (((Real.sqrt P)⁻¹ : ℝ) : ℂ) else 0 := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, α⟩ := σ
  simp only [elemA, Prod.mk.injEq]
  split_ifs with h1 h2 <;> simp_all [Matrix.single_apply] <;> grind

theorem elemB_apply_of_gt {k l : Fin L} (hlk : l < k) (σ : QuasiRandom.PhaseIdx L P) :
    elemB L P σ k l =
      if σ.1.1 = (l, k) then -((((Real.sqrt P)⁻¹ : ℝ) : ℂ) * Complex.I) else 0 := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, α⟩ := σ
  simp only [elemB, Prod.mk.injEq]
  split_ifs with h1 h2 <;> simp_all [Matrix.single_apply] <;> grind

theorem elemA_apply_diag (k : Fin L) (σ : QuasiRandom.PhaseIdx L P) :
    elemA L P σ k k = if σ.1.1 = (k, k) then ((Real.sqrt (2 / P) : ℝ) : ℂ) else 0 := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, α⟩ := σ
  simp only [elemA, Prod.mk.injEq]
  split_ifs with h1 h2 <;> simp_all [Matrix.single_apply] <;> grind

theorem elemB_apply_diag (k : Fin L) (σ : QuasiRandom.PhaseIdx L P) :
    elemB L P σ k k = 0 := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, α⟩ := σ
  unfold elemB
  split_ifs with h1
  · have h2 : ¬(a = k ∧ b = k) := fun h => absurd (h.1.trans h.2.symm) h1.ne
    have h3 : ¬(b = k ∧ a = k) := fun h => h2 ⟨h.2, h.1⟩
    simp [h2, h3]
  · rfl

end Entries

/-! ### The slot matrix in Hermitian coordinates -/

section Coords

variable {L P : ℕ}

/-- The two real inputs of every slot: `inl σ ↦ x¹_σ`, `inr σ ↦ x²_σ`. -/
private def splitCoords (z : QuasiRandom.PhaseIdx L P → ℝ × ℝ) :
    QuasiRandom.PhaseIdx L P ⊕ QuasiRandom.PhaseIdx L P → ℝ :=
  Sum.elim (fun σ => (z σ).1) (fun σ => (z σ).2)

/-- The slot input feeding the `α`-th summand of a Hermitian coordinate: the diagonal coordinate
`i` uses `x¹` of slot `((i,i),α)`; the real/imaginary coordinate of `i < j` uses `x¹`/`x²` of
slot `((i,j),α)`. -/
private def slotOf : GUE.HIdx L × Fin P → QuasiRandom.PhaseIdx L P ⊕ QuasiRandom.PhaseIdx L P
  | (Sum.inl i, α) => Sum.inl (⟨(i, i), le_rfl⟩, α)
  | (Sum.inr (Sum.inl q), α) => Sum.inl (⟨q.1, q.2.le⟩, α)
  | (Sum.inr (Sum.inr q), α) => Sum.inr (⟨q.1, q.2.le⟩, α)

private theorem slotOf_injective : Function.Injective (slotOf (L := L) (P := P)) := by
  rintro ⟨(i | q | q), α⟩ ⟨(i' | q' | q'), α'⟩ h <;>
    simp only [slotOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
      Subtype.mk.injEq] at h
  · obtain ⟨⟨h1, -⟩, h2⟩ := h
    subst h1 h2; rfl
  · obtain ⟨h1, -⟩ := h
    have := q'.2
    rw [← h1] at this
    exact absurd this (lt_irrefl _)
  · obtain ⟨h1, -⟩ := h
    have := q.2
    rw [h1] at this
    exact absurd this (lt_irrefl _)
  · obtain ⟨h1, h2⟩ := h
    subst h2
    rw [Subtype.ext h1]
  · obtain ⟨h1, h2⟩ := h
    subst h2
    rw [Subtype.ext h1]

/-- A block of `P` inputs, summed and normalized: `√(2/P) Σ_α y_α`. -/
private def blockSum (P : ℕ) (y : Fin P → ℝ) : ℝ :=
  Real.sqrt (2 / P) * ∑ α, y α

/-- The Hermitian coordinates of the slot matrix. -/
private def coordMap (z : QuasiRandom.PhaseIdx L P → ℝ × ℝ) : GUE.HIdx L → ℝ :=
  fun h => blockSum P fun α => splitCoords z (slotOf (h, α))

private theorem sqrt_two_div_div_sqrt_two :
    (((Real.sqrt (2 / P) : ℝ) : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)) = (((Real.sqrt P)⁻¹ : ℝ) : ℂ) := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  field_simp

private theorem slotMat_apply (z : QuasiRandom.PhaseIdx L P → ℝ × ℝ) (k l : Fin L) :
    slotMat (elemA L P) (elemB L P) z k l =
      ∑ σ, (((z σ).1 : ℂ) * elemA L P σ k l + ((z σ).2 : ℂ) * elemB L P σ k l) := by
  simp [slotMat, slotDir, Matrix.sum_apply]

/-- Summing over the slots of a fixed pair. -/
private theorem sum_slots_pair (p₀ : {x : Fin L × Fin L // x.1 ≤ x.2})
    (f : QuasiRandom.PhaseIdx L P → ℂ) :
    ∑ σ : QuasiRandom.PhaseIdx L P, (if σ.1.1 = p₀.1 then f σ else 0) = ∑ α, f (p₀, α) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p₀]
  · simp
  · intro p _ hp
    have : p.1 ≠ p₀.1 := fun h => hp (Subtype.ext h)
    simp [this]
  · simp

/-- **The slot matrix in Hermitian coordinates.** -/
private theorem slotMat_elem_eq (z : QuasiRandom.PhaseIdx L P → ℝ × ℝ) :
    slotMat (elemA L P) (elemB L P) z = GUE.hermOfCoords (coordMap z) := by
  ext k l
  rw [slotMat_apply]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · simp only [elemA_apply_of_lt hkl, elemB_apply_of_lt hkl, mul_ite, mul_zero, ← ite_add_zero]
    rw [show ((k, l) : Fin L × Fin L) = (⟨(k, l), hkl.le⟩ : {x : Fin L × Fin L // x.1 ≤ x.2}).1
      from rfl, sum_slots_pair]
    simp only [GUE.hermOfCoords, of_apply, hkl, ↓reduceDIte, coordMap, blockSum, splitCoords,
      slotOf, Sum.elim_inl, Sum.elim_inr]
    rw [← sqrt_two_div_div_sqrt_two]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, add_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  · simp only [elemA_apply_diag, elemB_apply_diag, mul_ite, mul_zero, add_zero]
    rw [show ((k, k) : Fin L × Fin L) = (⟨(k, k), le_rfl⟩ : {x : Fin L × Fin L // x.1 ≤ x.2}).1
      from rfl, sum_slots_pair]
    simp only [GUE.hermOfCoords, of_apply, lt_irrefl, dite_false, coordMap, blockSum,
      splitCoords, slotOf, Sum.elim_inl]
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  · simp only [elemA_apply_of_gt hlk, elemB_apply_of_gt hlk, mul_ite, mul_zero, ← ite_add_zero]
    rw [show ((l, k) : Fin L × Fin L) = (⟨(l, k), hlk.le⟩ : {x : Fin L × Fin L // x.1 ≤ x.2}).1
      from rfl, sum_slots_pair]
    simp only [GUE.hermOfCoords, of_apply, not_lt.mpr hlk.le, hlk, ↓reduceDIte, coordMap,
      blockSum, splitCoords, slotOf, Sum.elim_inl, Sum.elim_inr]
    rw [← sqrt_two_div_div_sqrt_two]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, sub_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring

end Coords

/-! ### The phase endpoint -/

/-- **Phase endpoint, pointwise**: with unit-circle slot values `(cos θ_σ, sin θ_σ)` the slot
matrix is the phase matrix `D(θ)` of eq:Gij. -/
theorem slotMat_elem_phase {L P : ℕ} (θ : QuasiRandom.PhaseIdx L P → ℝ) :
    slotMat (elemA L P) (elemB L P) (fun σ => (Real.cos (θ σ), Real.sin (θ σ))) =
      QuasiRandom.phaseMatrix L P θ := by
  ext k l
  rw [slotMat_apply]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · simp only [elemA_apply_of_lt hkl, elemB_apply_of_lt hkl, mul_ite, mul_zero, ← ite_add_zero]
    rw [show ((k, l) : Fin L × Fin L) = (⟨(k, l), hkl.le⟩ : {x : Fin L × Fin L // x.1 ≤ x.2}).1
      from rfl, sum_slots_pair]
    simp only [QuasiRandom.phaseMatrix, of_apply, hkl, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · simp only [elemA_apply_diag, elemB_apply_diag, mul_ite, mul_zero, add_zero]
    rw [show ((k, k) : Fin L × Fin L) = (⟨(k, k), le_rfl⟩ : {x : Fin L × Fin L // x.1 ≤ x.2}).1
      from rfl, sum_slots_pair]
    simp only [QuasiRandom.phaseMatrix, of_apply, lt_irrefl, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  · simp only [elemA_apply_of_gt hlk, elemB_apply_of_gt hlk, mul_ite, mul_zero, ← ite_add_zero]
    rw [show ((l, k) : Fin L × Fin L) = (⟨(l, k), hlk.le⟩ : {x : Fin L × Fin L // x.1 ≤ x.2}).1
      from rfl, sum_slots_pair]
    simp only [QuasiRandom.phaseMatrix, of_apply, not_lt.mpr hlk.le, hlk, ↓reduceDIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show -((θ (⟨(l, k), hlk.le⟩, α) : ℂ) * Complex.I) =
        ((-θ (⟨(l, k), hlk.le⟩, α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring

private theorem continuous_slotMat {n : ℕ} {S : Type*} [Fintype S]
    (A B : S → Matrix (Fin n) (Fin n) ℂ) :
    Continuous (slotMat A B) := by
  unfold slotMat slotDir
  fun_prop

/-- **Phase endpoint**: the all-phase slot ensemble is the prime-phase average of eq:Gij. -/
theorem integral_phase_endpoint {L P : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Matrix (Fin L) (Fin L) ℂ → E) (hG : Continuous G) :
    ∫ z, G (slotMat (elemA L P) (elemB L P) z) ∂(Measure.pi fun _ => phaseLaw) =
      ∫ θ, G (QuasiRandom.phaseMatrix L P θ) ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L P) := by
  have hcs : Measurable fun θ : ℝ => (Real.cos θ, Real.sin θ) :=
    (Real.continuous_cos.prodMk Real.continuous_sin).measurable
  have hpi : (Measure.pi fun _ : QuasiRandom.PhaseIdx L P => phaseLaw) =
      (QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L P)).map
        (fun θ σ => (Real.cos (θ σ), Real.sin (θ σ))) := by
    unfold phaseLaw QuasiRandom.phaseAvg
    exact (Measure.pi_map_pi (fun _ => hcs.aemeasurable)).symm
  rw [hpi, integral_map]
  · simp_rw [slotMat_elem_phase]
  · exact (measurable_pi_iff.2 fun σ => hcs.comp (measurable_pi_apply σ)).aemeasurable
  · exact (hG.comp (continuous_slotMat _ _)).aestronglyMeasurable

/-! ### The Gaussian endpoint -/

section Gauss

/-- Restricting independent coordinates along an injection keeps them independent. -/
private theorem pi_map_comp_injective {κ ι : Type*} [Fintype κ] [Fintype ι] {f : κ → ι}
    (hf : Function.Injective f) (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi ν).map (fun w k => w (f k)) = Measure.pi fun k => ν (f k) := by
  have hind : iIndepFun (fun i (w : ι → ℝ) => w i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have h2 := hind.precomp hf
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun k => (measurable_pi_apply (f k)).aemeasurable)] at h2
  rw [h2]
  congr 1
  funext k
  exact (measurePreserving_eval ν (f k)).map_eq

/-- The law of a sum of `n` independent `N(0, 1/2)`. -/
private theorem map_sum_gaussianReal (n : ℕ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 (1 / 2 : ℝ≥0)).map (fun y => ∑ α, y α) =
      gaussianReal 0 ((n : ℝ≥0) * (1 / 2)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul,
      gaussianReal_zero_var]
    rw [Measure.map_const]
    simp
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => gaussianReal 0 (1 / 2 : ℝ≥0)) 0
    have hfun : (fun y : Fin (n + 1) → ℝ => ∑ α, y α) =
        (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map id (fun y : Fin n → ℝ => ∑ α, y α) ∘
          MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 := by
      funext y
      simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
    rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq,
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
    rw [ih]
    change (gaussianReal 0 (1 / 2 : ℝ≥0)) ∗ (gaussianReal 0 ((n : ℝ≥0) * (1 / 2))) = _
    rw [gaussianReal_conv_gaussianReal]
    congr 1
    · simp
    · push_cast
      ring

/-- The law of one normalized block `√(2/P) Σ_α y_α` of `P` independent `N(0, 1/2)` is `N(0,1)`. -/
private theorem map_blockSum_gaussianReal {P : ℕ} (hP : 0 < P) :
    (Measure.pi fun _ : Fin P => gaussianReal 0 (1 / 2 : ℝ≥0)).map (blockSum P) =
      gaussianReal 0 1 := by
  have h : blockSum P = (fun x => Real.sqrt (2 / P) * x) ∘ (fun y : Fin P → ℝ => ∑ α, y α) := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), map_sum_gaussianReal,
    gaussianReal_map_const_mul]
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    field_simp

private theorem measurable_blockSum (P : ℕ) : Measurable (blockSum P) := by
  unfold blockSum
  fun_prop

private theorem map_curry_pi (κ ι : Type*) [Fintype κ] [Fintype ι] (g : Measure ℝ)
    [IsProbabilityMeasure g] :
    (Measure.pi fun _ : κ × ι => g).map (MeasurableEquiv.curry κ ι ℝ) =
      Measure.pi fun _ : κ => Measure.pi fun _ : ι => g := by
  have := Measure.infinitePi_map_curry (fun (_ : κ) (_ : ι) => g)
  simp only [Measure.infinitePi_eq_pi] at this
  exact this

variable {L P : ℕ}

private theorem splitCoords_eq :
    (splitCoords : (QuasiRandom.PhaseIdx L P → ℝ × ℝ) → _) =
      (MeasurableEquiv.sumPiEquivProdPi fun _ : QuasiRandom.PhaseIdx L P ⊕
          QuasiRandom.PhaseIdx L P => ℝ).symm ∘
        MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (QuasiRandom.PhaseIdx L P) := by
  funext z i
  rcases i with σ | σ <;> rfl

private theorem measurable_splitCoords :
    Measurable (splitCoords : (QuasiRandom.PhaseIdx L P → ℝ × ℝ) → _) := by
  rw [splitCoords_eq]
  exact MeasurableEquiv.measurable _ |>.comp (MeasurableEquiv.measurable _)

/-- The two inputs of every slot are independent `N(0, 1/2)`. -/
private theorem map_splitCoords_gauss :
    (Measure.pi fun _ : QuasiRandom.PhaseIdx L P => gaussLaw).map splitCoords =
      Measure.pi fun _ : QuasiRandom.PhaseIdx L P ⊕ QuasiRandom.PhaseIdx L P =>
        gaussianReal 0 (1 / 2 : ℝ≥0) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (QuasiRandom.PhaseIdx L P)
    (fun _ => gaussianReal 0 (1 / 2 : ℝ≥0)) (fun _ => gaussianReal 0 (1 / 2 : ℝ≥0))
  have h2 := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : QuasiRandom.PhaseIdx L P ⊕ QuasiRandom.PhaseIdx L P => gaussianReal 0 (1 / 2 : ℝ≥0))
  rw [splitCoords_eq]
  exact (h2.comp h1).map_eq

private theorem coordMap_eq :
    (coordMap : (QuasiRandom.PhaseIdx L P → ℝ × ℝ) → GUE.HIdx L → ℝ) =
      (fun u h => blockSum P (u h)) ∘ MeasurableEquiv.curry (GUE.HIdx L) (Fin P) ℝ ∘
        (fun w j => w (slotOf j)) ∘ splitCoords :=
  rfl

/-- The Hermitian coordinates of the Gaussian slot matrix are i.i.d. `N(0,1)`. -/
private theorem map_coordMap_gauss (hP : 0 < P) :
    (Measure.pi fun _ : QuasiRandom.PhaseIdx L P => gaussLaw).map coordMap =
      Measure.pi fun _ : GUE.HIdx L => gaussianReal 0 1 := by
  have hS : Measurable fun (u : GUE.HIdx L → Fin P → ℝ) h => blockSum P (u h) :=
    measurable_pi_iff.2 fun h => (measurable_blockSum P).comp (measurable_pi_apply h)
  have hR : Measurable fun (w : QuasiRandom.PhaseIdx L P ⊕ QuasiRandom.PhaseIdx L P → ℝ)
      (j : GUE.HIdx L × Fin P) => w (slotOf j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hC := (MeasurableEquiv.curry (GUE.HIdx L) (Fin P) ℝ).measurable
  rw [coordMap_eq, ← Measure.map_map hS (hC.comp (hR.comp measurable_splitCoords)),
    ← Measure.map_map hC (hR.comp measurable_splitCoords),
    ← Measure.map_map hR measurable_splitCoords, map_splitCoords_gauss,
    pi_map_comp_injective slotOf_injective, map_curry_pi,
    Measure.pi_map_pi (fun _ => (measurable_blockSum P).aemeasurable),
    map_blockSum_gaussianReal hP]

end Gauss

/-- **Gaussian endpoint**: the all-Gaussian slot ensemble is the GUE. -/
theorem map_slotMat_gauss {L P : ℕ} (hP : 0 < P) :
    (Measure.pi fun _ : QuasiRandom.PhaseIdx L P => gaussLaw).map
      (slotMat (elemA L P) (elemB L P)) = GUE.gue L := by
  have h : slotMat (elemA L P) (elemB L P) = GUE.hermOfCoords ∘ coordMap :=
    funext slotMat_elem_eq
  have hc : Measurable (coordMap : (QuasiRandom.PhaseIdx L P → ℝ × ℝ) → GUE.HIdx L → ℝ) := by
    rw [coordMap_eq]
    exact (measurable_pi_iff.2 fun h => (measurable_blockSum P).comp (measurable_pi_apply h)).comp
      ((MeasurableEquiv.measurable _).comp
        ((measurable_pi_iff.2 fun j => measurable_pi_apply _).comp measurable_splitCoords))
  rw [h, ← Measure.map_map GUE.measurable_hermOfCoords hc, map_coordMap_gauss hP]
  rfl

/-! ### The slot directions are Hermitian and sparse -/

section Dirs

variable {n : ℕ}

private theorem entrySum_add_le (M N : Matrix (Fin n) (Fin n) ℂ) :
    ZeroMode.entrySum (M + N) ≤ ZeroMode.entrySum M + ZeroMode.entrySum N := by
  unfold ZeroMode.entrySum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => norm_add_le _ _

private theorem entrySum_smul (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ZeroMode.entrySum (c • M) = ‖c‖ * ZeroMode.entrySum M := by
  simp [ZeroMode.entrySum, Finset.mul_sum]

private theorem entrySum_single (a b : Fin n) (c : ℂ) :
    ZeroMode.entrySum (Matrix.single a b c) = ‖c‖ := by
  unfold ZeroMode.entrySum
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

variable {L P : ℕ}

theorem isHermitian_elemA (σ : QuasiRandom.PhaseIdx L P) : (elemA L P σ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · rw [elemA_apply_of_gt h, elemA_apply_of_lt h]
    split_ifs <;> simp
  · rw [elemA_apply_diag]
    split_ifs <;> simp
  · rw [elemA_apply_of_lt h, elemA_apply_of_gt h]
    split_ifs <;> simp

theorem isHermitian_elemB (σ : QuasiRandom.PhaseIdx L P) : (elemB L P σ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · rw [elemB_apply_of_gt h, elemB_apply_of_lt h]
    split_ifs <;> simp
  · rw [elemB_apply_diag]
    simp
  · rw [elemB_apply_of_lt h, elemB_apply_of_gt h]
    split_ifs <;> simp

private theorem norm_cos_add_sin_mul_I (φ : ℝ) :
    ‖(Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I‖ = 1 := by
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I]

private theorem sqrt_two_div_le (P : ℕ) : Real.sqrt (2 / P) ≤ 2 / Real.sqrt P := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    · exact Real.sqrt_le_sqrt (by norm_num)
  gcongr

theorem entrySum_slotDir_elem_le (σ : QuasiRandom.PhaseIdx L P) (φ : ℝ) :
    ZeroMode.entrySum (slotDir (elemA L P σ) (elemB L P σ) (Real.cos φ, Real.sin φ)) ≤
      2 / Real.sqrt P := by
  unfold slotDir elemA elemB
  split_ifs with h
  · set r : ℂ := (((Real.sqrt P)⁻¹ : ℝ) : ℂ)
    set E := Matrix.single σ.1.1.1 σ.1.1.2 (1 : ℂ)
    set E' := Matrix.single σ.1.1.2 σ.1.1.1 (1 : ℂ)
    have hM : ((Real.cos φ : ℝ) : ℂ) • (r • (E + E')) +
        ((Real.sin φ : ℝ) : ℂ) • (r • (Complex.I • E - Complex.I • E')) =
        r • (((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) • E +
          ((Real.cos (-φ) : ℂ) + (Real.sin (-φ) : ℂ) * Complex.I) • E') := by
      rw [Real.cos_neg, Real.sin_neg]
      push_cast
      module
    rw [hM, entrySum_smul]
    refine (mul_le_mul_of_nonneg_left (entrySum_add_le _ _) (norm_nonneg _)).trans ?_
    rw [entrySum_smul, entrySum_smul, entrySum_single, entrySum_single, norm_cos_add_sin_mul_I,
      norm_cos_add_sin_mul_I]
    simp only [r, Complex.norm_real, Real.norm_eq_abs, norm_one]
    rw [abs_of_nonneg (by positivity)]
    apply le_of_eq
    ring
  · rw [smul_zero, add_zero, entrySum_smul, entrySum_smul, entrySum_single, norm_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |Real.cos φ| * Real.sqrt (2 / P) ≤ 1 * Real.sqrt (2 / P) :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one φ) (Real.sqrt_nonneg _)
      _ ≤ 2 / Real.sqrt P := by rw [one_mul]; exact sqrt_two_div_le P

end Dirs

set_option linter.unusedVariables false in
/-- The slot directions are Hermitian, and every direction `cos φ A_σ + sin φ B_σ` has entry sum
at most `2/√P` (the hypothesis `0 < P` is not needed). -/
theorem slotDirs_elem {L P : ℕ} (hP : 0 < P) (σ : QuasiRandom.PhaseIdx L P) :
    SlotDirs (elemA L P σ) (elemB L P σ) (2 / Real.sqrt P) where
  hermA := isHermitian_elemA σ
  hermB := isHermitian_elemB σ
  bound := entrySum_slotDir_elem_le σ

theorem entrySum_elemA_le {L P : ℕ} (σ : QuasiRandom.PhaseIdx L P) :
    ZeroMode.entrySum (elemA L P σ) ≤ 2 / Real.sqrt P := by
  simpa [slotDir] using entrySum_slotDir_elem_le σ 0

theorem entrySum_elemB_le {L P : ℕ} (σ : QuasiRandom.PhaseIdx L P) :
    ZeroMode.entrySum (elemB L P σ) ≤ 2 / Real.sqrt P := by
  simpa [slotDir, Real.cos_pi_div_two, Real.sin_pi_div_two] using
    entrySum_slotDir_elem_le σ (Real.pi / 2)

end MellinAveraging.PlateauLindeberg

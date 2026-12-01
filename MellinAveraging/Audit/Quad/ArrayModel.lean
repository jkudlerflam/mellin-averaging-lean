import MellinAveraging.Audit.Model
import MellinAveraging.Defect.Cov.Literature

/-!
# Audit: one GUE array satisfies `CornerPairLaw` and `CornerQuadLaw` simultaneously

`Defect.Cov.CornerQuadLaw` (the joint law of the eigenvalues of four corners is that of four
nested corners of one GUE matrix) is a modelling hypothesis of the §6 theorems, like
`Minors.CornerPairLaw`. Here we check that the array model of `Audit/Model.lean` satisfies both,
for all ranks, at the same time.

More generally, for any family `f L : GUECoord L → ℝ^L` of measurable eigenvalue maps of
`gueMatrix`, the array `ω ↦ f L (restrictArray L ω)` (the eigenvalues of the `L × L` corners of
one infinite array of i.i.d. standard Gaussian coordinates, labelled by `f`) satisfies both laws
(`cornerPairLaw_arrayEvOf`, `cornerQuadLaw_arrayEvOf`). The labelling plays no role: each corner
of `gueMatrix w` is `gueMatrix` of the restricted coordinates (`corner_gueMatrix`), and the
coordinates of the `r₄ × r₄` corner of the array have the law `gaussCoordLaw r₄`
(`map_restrictArray`).

## Main results

* `cornerQuadLaw_arrayEv`, `cornerPairLaw_arrayEv` (the latter already in `Audit/Model.lean`):
  the array `Audit.arrayEv` satisfies both laws for all ranks.
* `exists_gueArray_pair_quad`: a probability space with eigenvalue maps satisfying
  `CornerPairLaw` for every pair and `CornerQuadLaw` for every quadruple of ranks.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace MellinAveraging.Audit.Quad

open MellinAveraging.Literature MellinAveraging.Audit

/-- The eigenvalues of the `L × L` corner of the array, labelled by the eigenvalue map `f L`. -/
def arrayEvOf (f : (L : ℕ) → GUECoord L → (Fin L → ℝ)) (L : ℕ) (ω : ArrayCoord) : Fin L → ℝ :=
  f L (restrictArray L ω)

theorem arrayEv_eq_arrayEvOf : arrayEv = arrayEvOf gueEv := rfl

section
variable {f : (L : ℕ) → GUECoord L → (Fin L → ℝ)} (hf : ∀ L, Measurable (f L))
  (hfe : ∀ L (w : GUECoord L), IsEigenvalueVector (gueMatrix w) (f L w))
include hf hfe

omit hfe in
theorem measurable_arrayEvOf (L : ℕ) : Measurable (arrayEvOf f L) :=
  (hf L).comp (measurable_restrictArray L)

omit hf in
/-- The corner of rank `r ≤ N` of `gueMatrix w`, labelled by `f r`. -/
theorem isEigenvalueVector_corner_of {r N : ℕ} (h : r ≤ N) (w : GUECoord N) :
    IsEigenvalueVector (corner r h (gueMatrix w)) (f r (restrictCoord h w)) := by
  rw [corner_gueMatrix]
  exact hfe r _

/-- **Pair law** for the array labelled by `f`. -/
theorem cornerPairLaw_arrayEvOf {L' L : ℕ} (h : L' ≤ L) :
    Minors.CornerPairLaw arrayLaw h (arrayEvOf f L') (arrayEvOf f L) := by
  refine ⟨fun w => f L' (restrictCoord h w), f L,
    (hf L').comp (measurable_restrictCoord h), hf L,
    fun w => isEigenvalueVector_corner_of hfe h w, hfe L, ?_⟩
  have hcomp : (fun ω => (arrayEvOf f L' ω, arrayEvOf f L ω)) =
      (fun w => (f L' (restrictCoord h w), f L w)) ∘ restrictArray L := rfl
  rw [hcomp, ← Measure.map_map _ (measurable_restrictArray L), map_restrictArray]
  exact ((hf L').comp (measurable_restrictCoord h)).prodMk (hf L)

/-- **Four-corner law** for the array labelled by `f`, for all ranks `r₁, r₂, r₃ ≤ r₄`. -/
theorem cornerQuadLaw_arrayEvOf {r₁ r₂ r₃ r₄ : ℕ} (h₁ : r₁ ≤ r₄) (h₂ : r₂ ≤ r₄) (h₃ : r₃ ≤ r₄) :
    Defect.Cov.CornerQuadLaw arrayLaw h₁ h₂ h₃ (arrayEvOf f r₁) (arrayEvOf f r₂)
      (arrayEvOf f r₃) (arrayEvOf f r₄) := by
  have m₁ := (hf r₁).comp (measurable_restrictCoord h₁)
  have m₂ := (hf r₂).comp (measurable_restrictCoord h₂)
  have m₃ := (hf r₃).comp (measurable_restrictCoord h₃)
  refine ⟨fun w => f r₁ (restrictCoord h₁ w), fun w => f r₂ (restrictCoord h₂ w),
    fun w => f r₃ (restrictCoord h₃ w), f r₄, m₁, m₂, m₃, hf r₄,
    fun w => isEigenvalueVector_corner_of hfe h₁ w,
    fun w => isEigenvalueVector_corner_of hfe h₂ w,
    fun w => isEigenvalueVector_corner_of hfe h₃ w, hfe r₄, ?_⟩
  have hcomp : (fun ω => ((arrayEvOf f r₁ ω, arrayEvOf f r₂ ω),
      (arrayEvOf f r₃ ω, arrayEvOf f r₄ ω))) =
      (fun w => ((f r₁ (restrictCoord h₁ w), f r₂ (restrictCoord h₂ w)),
        (f r₃ (restrictCoord h₃ w), f r₄ w))) ∘ restrictArray r₄ := rfl
  rw [hcomp, ← Measure.map_map _ (measurable_restrictArray r₄), map_restrictArray]
  exact (m₁.prodMk m₂).prodMk (m₃.prodMk (hf r₄))

end

/-- **The array of `Audit/Model.lean` satisfies `CornerQuadLaw`** for all ranks. -/
theorem cornerQuadLaw_arrayEv {r₁ r₂ r₃ r₄ : ℕ} (h₁ : r₁ ≤ r₄) (h₂ : r₂ ≤ r₄) (h₃ : r₃ ≤ r₄) :
    Defect.Cov.CornerQuadLaw arrayLaw h₁ h₂ h₃ (arrayEv r₁) (arrayEv r₂) (arrayEv r₃)
      (arrayEv r₄) :=
  cornerQuadLaw_arrayEvOf measurable_gueEv (fun _ => isEigenvalueVector_gueEv) h₁ h₂ h₃

/-- **Non-vacuity of the §6 array hypotheses**: one probability space and one family of
eigenvalue maps satisfy `CornerPairLaw` for every pair of corners and `CornerQuadLaw` for every
four corners. -/
theorem exists_gueArray_pair_quad : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ ev : (L : ℕ) → Ω → (Fin L → ℝ), (∀ L, Measurable (ev L)) ∧
      (∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L)) ∧
      ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
        Defect.Cov.CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄) :=
  ⟨ArrayCoord, inferInstance, arrayLaw, inferInstance, arrayEv, measurable_arrayEv,
    fun _ _ h => cornerPairLaw_arrayEv h, fun _ _ _ _ h₁ h₂ h₃ => cornerQuadLaw_arrayEv h₁ h₂ h₃⟩

end MellinAveraging.Audit.Quad

#print axioms MellinAveraging.Audit.Quad.cornerQuadLaw_arrayEv
#print axioms MellinAveraging.Audit.Quad.exists_gueArray_pair_quad

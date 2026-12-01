import MellinAveraging.Minors.RowColumn
import MellinAveraging.ZeroMode3

/-!
# Audit: the array model `CornerPairLaw` is satisfiable

The §3 and §5 headline theorems quantify over a probability space `(Ω, P)` and measurable maps
`ev L : Ω → ℝ^L` with `Minors.CornerPairLaw P h (ev L') (ev L)` for every `L' ≤ L` (the spectra
are those of the nested corners of one GUE array). This is the definition of the model, not a
literature input. Here we check that it is not vacuous: the infinite array of i.i.d. standard
Gaussian coordinates (`Measure.infinitePi`), with `ev L` the sorted eigenvalues of its `L × L`
corner, satisfies it for all `L' ≤ L` simultaneously (`exists_gueArray`).
-/

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace MellinAveraging.Audit

open MellinAveraging.Literature

/-- Coordinates of the infinite GUE array. -/
abbrev ArrayCoord : Type := ℕ × ℕ × Fin 2 → ℝ

/-- The law of the array: i.i.d. standard Gaussian coordinates. -/
def arrayLaw : Measure ArrayCoord := Measure.infinitePi fun _ : ℕ × ℕ × Fin 2 => gaussianReal 0 1

instance : IsProbabilityMeasure arrayLaw := by unfold arrayLaw; infer_instance

/-- The embedding of the coordinates of the `L × L` corner. -/
def coordEmb (L : ℕ) (k : Fin L × Fin L × Fin 2) : ℕ × ℕ × Fin 2 := ((k.1 : ℕ), (k.2.1 : ℕ), k.2.2)

theorem coordEmb_injective (L : ℕ) : Function.Injective (coordEmb L) := by
  rintro ⟨i, j, c⟩ ⟨i', j', c'⟩ h
  simp only [coordEmb, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [Fin.ext h1, Fin.ext h2, h3]

/-- The coordinates of the `L × L` corner of the array. -/
def restrictArray (L : ℕ) (ω : ArrayCoord) : GUECoord L := fun k => ω (coordEmb L k)

theorem measurable_restrictArray (L : ℕ) : Measurable (restrictArray L) :=
  measurable_pi_iff.2 fun k => measurable_pi_apply (coordEmb L k)

/-- The coordinates of the `L × L` corner have the law `gaussCoordLaw L`. -/
theorem map_restrictArray (L : ℕ) : arrayLaw.map (restrictArray L) = gaussCoordLaw L := by
  classical
  unfold gaussCoordLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  set I : Finset (ℕ × ℕ × Fin 2) := Finset.univ.image (coordEmb L) with hI
  set t : ℕ × ℕ × Fin 2 → Set ℝ := fun p =>
    if h : ∃ k, coordEmb L k = p then s h.choose else univ with ht
  have htk : ∀ k, t (coordEmb L k) = s k := by
    intro k
    have h : ∃ k', coordEmb L k' = coordEmb L k := ⟨k, rfl⟩
    simp only [ht]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    rw [coordEmb_injective L h.choose_spec]
  have hpre : restrictArray L ⁻¹' (univ.pi s) = (I : Set (ℕ × ℕ × Fin 2)).pi t := by
    ext ω
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left, restrictArray, hI,
      Finset.coe_image, Finset.coe_univ, image_univ, mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, htk]
  rw [Measure.map_apply (measurable_restrictArray L) (MeasurableSet.univ_pi hs), hpre, arrayLaw,
    Measure.infinitePi_pi]
  · rw [hI, Finset.prod_image fun a _ b _ h => coordEmb_injective L h]
    exact Finset.prod_congr rfl fun k _ => by rw [htk]
  · intro p _
    simp only [ht]
    split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ

/-- The coordinates of the `L' × L'` corner inside those of the `L × L` corner. -/
def restrictCoord {L' L : ℕ} (h : L' ≤ L) (w : GUECoord L) : GUECoord L' :=
  fun k => w (Fin.castLE h k.1, Fin.castLE h k.2.1, k.2.2)

theorem measurable_restrictCoord {L' L : ℕ} (h : L' ≤ L) : Measurable (restrictCoord h) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem restrictCoord_restrictArray {L' L : ℕ} (h : L' ≤ L) (ω : ArrayCoord) :
    restrictCoord h (restrictArray L ω) = restrictArray L' ω := rfl

/-- The corner of the GUE matrix is the GUE matrix of the restricted coordinates. -/
theorem corner_gueMatrix {L' L : ℕ} (h : L' ≤ L) (w : GUECoord L) :
    corner L' h (gueMatrix w) = gueMatrix (restrictCoord h w) := by
  ext i j
  have hlt : Fin.castLE h i < Fin.castLE h j ↔ i < j := Fin.castLE_lt_castLE_iff h
  have heq : Fin.castLE h i = Fin.castLE h j ↔ i = j := (Fin.castLE_injective h).eq_iff
  simp only [corner, gueMatrix, Matrix.submatrix_apply, Matrix.of_apply, restrictCoord, hlt, heq]

/-- A measurable eigenvalue map of `gueMatrix` (the sorted eigenvalues). -/
def gueEv (N : ℕ) : GUECoord N → (Fin N → ℝ) := (ZeroMode.measurableEigenvalueMap N).choose

theorem measurable_gueEv (N : ℕ) : Measurable (gueEv N) :=
  (ZeroMode.measurableEigenvalueMap N).choose_spec.1

theorem isEigenvalueVector_gueEv {N : ℕ} (w : GUECoord N) :
    IsEigenvalueVector (gueMatrix w) (gueEv N w) :=
  (ZeroMode.measurableEigenvalueMap N).choose_spec.2 w

/-- The eigenvalues of the `L × L` corner of the array. -/
def arrayEv (L : ℕ) (ω : ArrayCoord) : Fin L → ℝ := gueEv L (restrictArray L ω)

theorem measurable_arrayEv (L : ℕ) : Measurable (arrayEv L) :=
  (measurable_gueEv L).comp (measurable_restrictArray L)

/-- **The array model is satisfiable**: the infinite array of i.i.d. Gaussian coordinates, with
`ev L` the eigenvalues of its `L × L` corner, satisfies `CornerPairLaw` for every pair of corners. -/
theorem cornerPairLaw_arrayEv {L' L : ℕ} (h : L' ≤ L) :
    Minors.CornerPairLaw arrayLaw h (arrayEv L') (arrayEv L) := by
  refine ⟨fun w => gueEv L' (restrictCoord h w), gueEv L,
    (measurable_gueEv L').comp (measurable_restrictCoord h), measurable_gueEv L,
    fun w => ?_, isEigenvalueVector_gueEv, ?_⟩
  · rw [corner_gueMatrix]
    exact isEigenvalueVector_gueEv _
  · have hcomp : (fun ω => (arrayEv L' ω, arrayEv L ω)) =
        (fun w => (gueEv L' (restrictCoord h w), gueEv L w)) ∘ restrictArray L := rfl
    rw [hcomp, ← Measure.map_map _ (measurable_restrictArray L), map_restrictArray]
    exact ((measurable_gueEv L').comp (measurable_restrictCoord h)).prodMk (measurable_gueEv L)

/-- **Non-vacuity of the array hypotheses** of the §3/§5 headline theorems. -/
theorem exists_gueArray : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ ev : (L : ℕ) → Ω → (Fin L → ℝ), (∀ L, Measurable (ev L)) ∧
      ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L) :=
  ⟨ArrayCoord, inferInstance, arrayLaw, inferInstance, arrayEv, measurable_arrayEv,
    fun _ _ h => cornerPairLaw_arrayEv h⟩

end MellinAveraging.Audit

#print axioms MellinAveraging.Audit.exists_gueArray

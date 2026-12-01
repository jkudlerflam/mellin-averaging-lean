import Mathlib
import MellinAveraging.I5Compare.I5Prime
import MellinAveraging.Literature.Basic

/-!
# The Dumitriu–Edelman coordinates and the joint law of diagonal and bonds

The literature model `Literature.deTridiag w` is built from i.i.d. Gaussian coordinates
`w ∼ Literature.deCoordLaw L` (diagonal `w (inl i)`, bond `j` from the first `2(j+1)` entries of
the block `w (inr (j, ·))`). Here it is identified with the random tridiagonal matrix `randTri` of
`I5Compare`, with independent `N(0,1)` diagonal and `χ_{2(j+1)}/√2` bonds:

* `deToJoint`: the configuration `(diagonal, bonds)` of a DE coordinate vector;
* `randTri_deToJoint`: `randTri (deToJoint w) = deTridiag w`;
* **`map_deToJoint`**: `(deCoordLaw L).map deToJoint = jointLaw diagLaw bondLawDE`.

The bond-`j` block's law is `chiLaw (j+1)`: the first `2(j+1)` coordinates of a block are
selected by an injection `Fin (j+1) ⊕ Fin (j+1) → Fin (2L)` (`map_comp_injective_pi`), and the
blocks are independent (`sumPiEquivProdPi`, `curry`, `Measure.pi_map_pi`).
-/

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

/-- The joint configuration (diagonal `inl`, bonds `inr`) of a Dumitriu–Edelman coordinate
vector. -/
def deToJoint {L : ℕ} (w : Literature.DECoord L) : Fin L ⊕ Fin L → ℝ :=
  Sum.elim (fun i => w (Sum.inl i)) (fun j => Literature.deOffDiag w j)

theorem randTri_deToJoint {L : ℕ} (w : Literature.DECoord L) :
    randTri (deToJoint w) = Literature.deTridiag w := by
  ext i j
  simp only [randTri, tridiag, hopStep, Literature.deTridiag, Matrix.of_apply, diagOf, bondOf,
    deToJoint, extBond, Sum.elim_inl, Sum.elim_inr]
  by_cases h : i = j
  · simp [h]
  · simp only [h, if_false]
    have hi := i.isLt
    have hj := j.isLt
    split_ifs <;> first | rfl | omega

theorem continuous_deOffDiag {L : ℕ} (j : Fin L) :
    Continuous fun w : Literature.DECoord L => Literature.deOffDiag w j := by
  unfold Literature.deOffDiag
  refine Real.continuous_sqrt.comp (Continuous.div_const ?_ _)
  refine continuous_finsetSum _ fun l _ => ?_
  split_ifs
  · exact (continuous_apply _).pow 2
  · exact continuous_const

theorem continuous_deToJoint {L : ℕ} :
    Continuous (deToJoint : Literature.DECoord L → Fin L ⊕ Fin L → ℝ) := by
  refine continuous_pi fun s => ?_
  rcases s with i | j
  · exact continuous_apply _
  · exact continuous_deOffDiag j

theorem measurable_deToJoint {L : ℕ} :
    Measurable (deToJoint : Literature.DECoord L → Fin L ⊕ Fin L → ℝ) :=
  continuous_deToJoint.measurable

/-! ### Selecting distinct coordinates of an i.i.d. vector -/

/-- Selecting distinct coordinates of an i.i.d. vector gives an i.i.d. vector. -/
theorem map_comp_injective_pi {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {e : ι → κ} (he : Function.Injective e) :
    (Measure.pi fun _ : κ => μ).map (fun w i => w (e i)) = Measure.pi fun _ : ι => μ := by
  classical
  have hmeas : Measurable fun (w : κ → ℝ) (i : ι) => w (e i) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  symm
  refine Measure.pi_eq fun s hs => ?_
  set s' : κ → Set ℝ := fun x => {y | ∀ k, e k = x → y ∈ s k} with hs'
  have hs'm : ∀ x, MeasurableSet (s' x) := by
    intro x
    have : s' x = ⋂ k ∈ (univ.filter fun k => e k = x), s k := by
      ext y
      simp [hs']
    rw [this]
    exact Finset.measurableSet_biInter _ fun k _ => hs k
  have hpre : (fun (w : κ → ℝ) (k : ι) => w (e k)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ s' := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, hs', Set.mem_ofPred_eq]
    constructor
    · intro h x k hk
      rw [← hk]
      exact h k
    · intro h k
      exact h _ k rfl
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  have hval : ∀ k, s' (e k) = s k := by
    intro k
    ext y
    simp only [hs', Set.mem_ofPred_eq]
    constructor
    · intro h
      exact h k rfl
    · intro h k' hk'
      rw [he hk']
      exact h
  have hone : ∀ x ∉ (univ.image e), μ (s' x) = 1 := by
    intro x hx
    have : s' x = Set.univ := by
      ext y
      simp only [hs', Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro k hk
      exact absurd (mem_image.2 ⟨k, mem_univ _, hk⟩) hx
    rw [this, measure_univ]
  rw [← prod_subset (subset_univ (univ.image e)) (fun x _ hx => hone x hx),
    prod_image (fun a _ b _ h => he h)]
  exact prod_congr rfl fun k _ => by rw [hval]

/-! ### One bond block -/

/-- `χ_{2(j+1)}/√2` read off from a block of `2L` Gaussians (only the first `2(j+1)` are used). -/
def chiOfBlock (L : ℕ) (j : Fin L) (v : Fin (2 * L) → ℝ) : ℝ :=
  Real.sqrt ((∑ l : Fin (2 * L), if (l : ℕ) < 2 * ((j : ℕ) + 1) then v l ^ 2 else 0) / 2)

theorem deOffDiag_eq_chiOfBlock {L : ℕ} (w : Literature.DECoord L) (j : Fin L) :
    Literature.deOffDiag w j = chiOfBlock L j (fun l => w (Sum.inr (j, l))) := rfl

/-- The first `2(j+1)` coordinates of a block, indexed by `Fin (j+1) ⊕ Fin (j+1)`. -/
def blockEmb (L : ℕ) (j : Fin L) (s : Fin ((j : ℕ) + 1) ⊕ Fin ((j : ℕ) + 1)) : Fin (2 * L) :=
  ⟨(finSumFinEquiv s : ℕ), by have h1 := (finSumFinEquiv s).isLt; have h2 := j.isLt; omega⟩

theorem blockEmb_injective (L : ℕ) (j : Fin L) : Function.Injective (blockEmb L j) := by
  intro s t h
  apply finSumFinEquiv.injective
  exact Fin.ext (congrArg Fin.val h :)

theorem chiOfBlock_eq (L : ℕ) (j : Fin L) (v : Fin (2 * L) → ℝ) :
    chiOfBlock L j v = Real.sqrt ((∑ s, v (blockEmb L j s) ^ 2) / 2) := by
  unfold chiOfBlock
  congr 2
  symm
  refine Finset.sum_of_injOn (blockEmb L j) (blockEmb_injective L j).injOn (by simp) ?_ ?_
  · intro l _ hl
    rw [if_neg]
    intro hlt
    apply hl
    refine ⟨finSumFinEquiv.symm ⟨l, by omega⟩, by simp, ?_⟩
    ext
    simp [blockEmb]
  · intro s _
    rw [if_pos]
    have := (finSumFinEquiv s).isLt
    simp only [blockEmb]
    omega

theorem continuous_chiOfBlock (L : ℕ) (j : Fin L) : Continuous (chiOfBlock L j) := by
  unfold chiOfBlock
  refine Real.continuous_sqrt.comp (Continuous.div_const ?_ _)
  refine continuous_finsetSum _ fun l _ => ?_
  split_ifs
  · exact (continuous_apply _).pow 2
  · exact continuous_const

theorem map_chiOfBlock (L : ℕ) (j : Fin L) :
    (Measure.pi fun _ : Fin (2 * L) => gaussianReal 0 1).map (chiOfBlock L j) =
      GUE.chiLaw ((j : ℕ) + 1) := by
  have h : chiOfBlock L j =
      (fun x : Fin ((j : ℕ) + 1) ⊕ Fin ((j : ℕ) + 1) → ℝ => Real.sqrt ((∑ i, x i ^ 2) / 2)) ∘
        (fun v s => v (blockEmb L j s)) := funext (chiOfBlock_eq L j)
  have hm1 : Measurable fun (v : Fin (2 * L) → ℝ) (s : Fin ((j : ℕ) + 1) ⊕ Fin ((j : ℕ) + 1)) =>
      v (blockEmb L j s) := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hm2 : Measurable fun x : Fin ((j : ℕ) + 1) ⊕ Fin ((j : ℕ) + 1) → ℝ =>
      Real.sqrt ((∑ i, x i ^ 2) / 2) := by
    refine (Real.continuous_sqrt.comp (Continuous.div_const ?_ _)).measurable
    exact continuous_finsetSum _ fun i _ => (continuous_apply _).pow 2
  rw [h, ← Measure.map_map hm2 hm1, map_comp_injective_pi _ (blockEmb_injective L j)]
  rfl

/-! ### The joint law -/

theorem map_curry_pi_gaussian (L M : ℕ) :
    (Measure.pi fun _ : Fin L × Fin M => gaussianReal 0 1).map
        (MeasurableEquiv.curry (Fin L) (Fin M) ℝ) =
      Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin M => gaussianReal 0 1 := by
  have h := Measure.infinitePi_map_curry (fun (_ : Fin L) (_ : Fin M) => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

/-- **The Dumitriu–Edelman coordinates give independent `N(0,1)` diagonal and `χ_{2(j+1)}/√2`
bonds.** -/
theorem map_deToJoint (L : ℕ) :
    (Literature.deCoordLaw L).map deToJoint = jointLaw diagLaw bondLawDE := by
  set S := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin L ⊕ (Fin L × Fin (2 * L)) => ℝ) with hS
  set S' := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin L ⊕ Fin L => ℝ) with hS'
  set C := MeasurableEquiv.curry (Fin L) (Fin (2 * L)) ℝ with hC
  set H : (Fin L → Fin (2 * L) → ℝ) → (Fin L → ℝ) := fun B j => chiOfBlock L j (B j) with hH
  have hHm : Measurable H :=
    measurable_pi_iff.2 fun j => (continuous_chiOfBlock L j).measurable.comp (measurable_pi_apply j)
  have hfac : (deToJoint : Literature.DECoord L → _) = S'.symm ∘ Prod.map id (H ∘ C) ∘ S := by
    funext w
    ext (i | j) <;> rfl
  have h1 : (Literature.deCoordLaw L).map S =
      (Measure.pi fun _ : Fin L => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin L × Fin (2 * L) => gaussianReal 0 1) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin L ⊕ (Fin L × Fin (2 * L)) =>
      gaussianReal 0 1)).map_eq
  have : ∀ j : Fin L, SigmaFinite ((Measure.pi fun _ : Fin (2 * L) => gaussianReal 0 1).map
      (chiOfBlock L j)) := fun j => by rw [map_chiOfBlock]; infer_instance
  have h3 : (Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin (2 * L) => gaussianReal 0 1).map H =
      Measure.pi (bondLawDE (L := L)) := by
    rw [hH, Measure.pi_map_pi (fun j => (continuous_chiOfBlock L j).measurable.aemeasurable)]
    congr 1
    funext j
    exact map_chiOfBlock L j
  have h23 : (Measure.pi fun _ : Fin L × Fin (2 * L) => gaussianReal 0 1).map (H ∘ C) =
      Measure.pi (bondLawDE (L := L)) := by
    rw [← Measure.map_map hHm C.measurable, hC, map_curry_pi_gaussian, h3]
  have h4 : ((Measure.pi (diagLaw (L := L))).prod (Measure.pi (bondLawDE (L := L)))).map S'.symm =
      jointLaw diagLaw bondLawDE :=
    (measurePreserving_sumPiEquivProdPi_symm (Sum.elim (diagLaw (L := L)) bondLawDE)).map_eq
  rw [hfac, ← Measure.map_map S'.symm.measurable ((measurable_id.prodMap (hHm.comp C.measurable)).comp
    S.measurable), ← Measure.map_map (measurable_id.prodMap (hHm.comp C.measurable)) S.measurable,
    h1, ← Measure.map_prod_map _ _ measurable_id (hHm.comp C.measurable), Measure.map_id, h23]
  exact h4

end MellinAveraging.I5Compare

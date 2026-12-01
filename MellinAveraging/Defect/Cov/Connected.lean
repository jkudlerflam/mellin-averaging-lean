import MellinAveraging.Defect.Cov.Truncation

/-!
# The connected integral of a two-group block determinant (App. A.2, "there and back")

Points are split into two groups `x ∈ X` (rows/columns `ι`) and `y ∈ Y` (rows/columns `κ`); the
correlation function is `det [[A x, B x y], [C y x, D y]]` and the product of the group means is
`det (A x) · det (D y)`. If every entry is bounded by a one-point envelope, `|N_{zw}| ≤ √M_z √M_w`,
with the extra factors `b`, `c ∈ [0,1]` on the cross blocks, then every surviving term of
`det - det A det D` crosses between the groups and back (`Minors.abs_det_fromBlocks_sub_le_env`),
and integrating against product test functions gives

`|∫ F G det - (∫ F det A)(∫ G det D)| ≤ (|ι|+|κ|)! · b · c · (∫ |F| ∏ M₁)(∫ |G| ∏ M₂)`

(`abs_integral_connected_le`). This is used with one point per level: two levels per group for
the four corners of eq. (6.10), one level per group for the two moving corners.
-/

open MeasureTheory Finset Matrix

noncomputable section

namespace MellinAveraging.Defect.Cov

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SigmaFinite μ] [SigmaFinite ν]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The connected integral.** -/
theorem abs_integral_connected_le (A : X → Matrix ι ι ℝ) (B : X → Y → Matrix ι κ ℝ)
    (C : Y → X → Matrix κ ι ℝ) (D : Y → Matrix κ κ ℝ) (F : X → ℝ) (G : Y → ℝ)
    (M₁ : X → ι → ℝ) (M₂ : Y → κ → ℝ) {b c : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hM₁ : ∀ x i, 0 ≤ M₁ x i) (hM₂ : ∀ y j, 0 ≤ M₂ y j)
    (hA : ∀ x i j, |A x i j| ≤ √(M₁ x i) * √(M₁ x j))
    (hB : ∀ x y i j, |B x y i j| ≤ b * (√(M₁ x i) * √(M₂ y j)))
    (hC : ∀ y x i j, |C y x i j| ≤ c * (√(M₂ y i) * √(M₁ x j)))
    (hD : ∀ y i j, |D y i j| ≤ √(M₂ y i) * √(M₂ y j))
    (hF : Measurable F) (hG : Measurable G) (hdA : Measurable fun x => (A x).det)
    (hdD : Measurable fun y => (D y).det)
    (hdM : Measurable fun p : X × Y => (fromBlocks (A p.1) (B p.1 p.2) (C p.2 p.1) (D p.2)).det)
    (hIF : Integrable (fun x => |F x| * ∏ i, M₁ x i) μ)
    (hIG : Integrable (fun y => |G y| * ∏ j, M₂ y j) ν) :
    Integrable (fun p : X × Y => F p.1 * G p.2 *
        (fromBlocks (A p.1) (B p.1 p.2) (C p.2 p.1) (D p.2)).det) (μ.prod ν) ∧
    Integrable (fun x => F x * (A x).det) μ ∧ Integrable (fun y => G y * (D y).det) ν ∧
    |∫ p : X × Y, F p.1 * G p.2 * (fromBlocks (A p.1) (B p.1 p.2) (C p.2 p.1) (D p.2)).det
        ∂(μ.prod ν) - (∫ x, F x * (A x).det ∂μ) * (∫ y, G y * (D y).det ∂ν)|
      ≤ (Fintype.card (ι ⊕ κ)).factorial * b * c *
          ((∫ x, |F x| * ∏ i, M₁ x i ∂μ) * ∫ y, |G y| * ∏ j, M₂ y j ∂ν) := by
  set N := (Fintype.card (ι ⊕ κ)).factorial with hN
  set Mat : X × Y → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
    fun p => fromBlocks (A p.1) (B p.1 p.2) (C p.2 p.1) (D p.2) with hMat
  -- pointwise determinant bounds
  have hdetA : ∀ x, |(A x).det| ≤ (Fintype.card ι).factorial * ∏ i, M₁ x i := fun x =>
    Minors.abs_det_le_env (A x) (M₁ x) (hM₁ x) (hA x)
  have hdetD : ∀ y, |(D y).det| ≤ (Fintype.card κ).factorial * ∏ j, M₂ y j := fun y =>
    Minors.abs_det_le_env (D y) (M₂ y) (hM₂ y) (hD y)
  set M : X × Y → ι ⊕ κ → ℝ := fun p => Sum.elim (M₁ p.1) (M₂ p.2) with hMdef
  have hM0 : ∀ p z, 0 ≤ M p z := fun p z => by
    rcases z with i | j
    · exact hM₁ _ i
    · exact hM₂ _ j
  have hent : ∀ p z w, |Mat p z w| ≤ √(M p z) * √(M p w) := by
    intro p z w
    have hs : ∀ u v : ℝ, 0 ≤ √u * √v := fun u v => by positivity
    rcases z with i | j <;> rcases w with i' | j'
    · exact hA p.1 i i'
    · exact (hB p.1 p.2 i j').trans (by
        have := hs (M₁ p.1 i) (M₂ p.2 j'); simp only [hMdef, Sum.elim_inl, Sum.elim_inr]
        nlinarith)
    · exact (hC p.2 p.1 j i').trans (by
        have := hs (M₂ p.2 j) (M₁ p.1 i'); simp only [hMdef, Sum.elim_inl, Sum.elim_inr]
        nlinarith)
    · exact hD p.2 j j'
  have hPM : ∀ p, ∏ z, M p z = (∏ i, M₁ p.1 i) * ∏ j, M₂ p.2 j := fun p => by
    rw [Fintype.prod_sum_type]; rfl
  have hdetM : ∀ p, |(Mat p).det| ≤ N * ((∏ i, M₁ p.1 i) * ∏ j, M₂ p.2 j) := fun p => by
    rw [← hPM]; exact Minors.abs_det_le_env (Mat p) (M p) (hM0 p) (hent p)
  have hconn : ∀ p, |(Mat p).det - (A p.1).det * (D p.2).det|
      ≤ N * (b * c * ((∏ i, M₁ p.1 i) * ∏ j, M₂ p.2 j)) := fun p =>
    Minors.abs_det_fromBlocks_sub_le_env (A p.1) (B p.1 p.2) (C p.2 p.1) (D p.2) (M₁ p.1) (M₂ p.2)
      (hM₁ p.1) (hM₂ p.2) hb0 hb1 hc0 hc1 (hA p.1) (hB p.1 p.2) (hC p.2 p.1) (hD p.2)
  -- the dominating function on the product
  have hdom : Integrable (fun p : X × Y => (|F p.1| * ∏ i, M₁ p.1 i) * (|G p.2| * ∏ j, M₂ p.2 j))
      (μ.prod ν) := hIF.mul_prod hIG
  have hP0 : ∀ x, 0 ≤ ∏ i, M₁ x i := fun x => prod_nonneg fun i _ => hM₁ x i
  have hQ0 : ∀ y, 0 ≤ ∏ j, M₂ y j := fun y => prod_nonneg fun j _ => hM₂ y j
  -- integrability
  have iA : Integrable (fun x => F x * (A x).det) μ := by
    refine (hIF.const_mul ((Fintype.card ι).factorial : ℝ)).mono'
      (hF.mul hdA).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |F x| * |(A x).det| ≤ |F x| * ((Fintype.card ι).factorial * ∏ i, M₁ x i) :=
          mul_le_mul_of_nonneg_left (hdetA x) (abs_nonneg _)
      _ = ((Fintype.card ι).factorial : ℝ) * (|F x| * ∏ i, M₁ x i) := by ring
  have iD : Integrable (fun y => G y * (D y).det) ν := by
    refine (hIG.const_mul ((Fintype.card κ).factorial : ℝ)).mono'
      (hG.mul hdD).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |G y| * |(D y).det| ≤ |G y| * ((Fintype.card κ).factorial * ∏ j, M₂ y j) :=
          mul_le_mul_of_nonneg_left (hdetD y) (abs_nonneg _)
      _ = ((Fintype.card κ).factorial : ℝ) * (|G y| * ∏ j, M₂ y j) := by ring
  have iM : Integrable (fun p : X × Y => F p.1 * G p.2 * (Mat p).det) (μ.prod ν) := by
    refine (hdom.const_mul (N : ℝ)).mono'
      (((hF.comp measurable_fst).mul (hG.comp measurable_snd)).mul hdM).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |F p.1| * |G p.2| * |(Mat p).det|
        ≤ |F p.1| * |G p.2| * (N * ((∏ i, M₁ p.1 i) * ∏ j, M₂ p.2 j)) :=
          mul_le_mul_of_nonneg_left (hdetM p) (by positivity)
      _ = (N : ℝ) * ((|F p.1| * ∏ i, M₁ p.1 i) * (|G p.2| * ∏ j, M₂ p.2 j)) := by ring
  have iAD : Integrable (fun p : X × Y => (F p.1 * (A p.1).det) * (G p.2 * (D p.2).det))
      (μ.prod ν) := iA.mul_prod iD
  refine ⟨iM, iA, iD, ?_⟩
  -- the connected integral
  rw [← integral_prod_mul (μ := μ) (ν := ν) (fun x => F x * (A x).det)
    (fun y => G y * (D y).det), ← integral_sub iM iAD]
  have hdom' : Integrable (fun p : X × Y => (N : ℝ) * b * c *
      ((|F p.1| * ∏ i, M₁ p.1 i) * (|G p.2| * ∏ j, M₂ p.2 j))) (μ.prod ν) :=
    hdom.const_mul _
  calc |∫ p, (F p.1 * G p.2 * (Mat p).det - F p.1 * (A p.1).det * (G p.2 * (D p.2).det))
          ∂(μ.prod ν)|
      ≤ ∫ p, |F p.1 * G p.2 * (Mat p).det - F p.1 * (A p.1).det * (G p.2 * (D p.2).det)|
          ∂(μ.prod ν) := abs_integral_le_integral_abs
    _ ≤ ∫ p, (N : ℝ) * b * c * ((|F p.1| * ∏ i, M₁ p.1 i) * (|G p.2| * ∏ j, M₂ p.2 j))
          ∂(μ.prod ν) := by
        refine integral_mono (iM.sub iAD).abs hdom' fun p => ?_
        have e : F p.1 * G p.2 * (Mat p).det - F p.1 * (A p.1).det * (G p.2 * (D p.2).det)
            = F p.1 * G p.2 * ((Mat p).det - (A p.1).det * (D p.2).det) := by ring
        rw [e, abs_mul, abs_mul]
        calc |F p.1| * |G p.2| * |(Mat p).det - (A p.1).det * (D p.2).det|
            ≤ |F p.1| * |G p.2| * (N * (b * c * ((∏ i, M₁ p.1 i) * ∏ j, M₂ p.2 j))) :=
              mul_le_mul_of_nonneg_left (hconn p) (by positivity)
          _ = (N : ℝ) * b * c * ((|F p.1| * ∏ i, M₁ p.1 i) * (|G p.2| * ∏ j, M₂ p.2 j)) := by
              ring
    _ = (N : ℝ) * b * c * ((∫ x, |F x| * ∏ i, M₁ x i ∂μ) * ∫ y, |G y| * ∏ j, M₂ y j ∂ν) := by
        rw [integral_const_mul, integral_prod_mul (μ := μ) (ν := ν)
          (fun x => |F x| * ∏ i, M₁ x i) (fun y => |G y| * ∏ j, M₂ y j)]

end MellinAveraging.Defect.Cov

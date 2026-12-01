import MellinAveraging.Audit.Quad.JNMulti
import MellinAveraging.Defect.Cov.Literature

/-!
# Audit: `Defect.Cov.JohanssonNordenstamGUEMinors4` from Johansson–Nordenstam's Theorem 1.3

The published input is `Audit.Quad.JNTheorem13MultiSeries` (`Audit/Quad/JNMulti.lean`):
Johansson–Nordenstam, Electron. J. Probab. 11 (2006) no. 50, Theorem 1.3 (all correlation
functions of the GUE minor process), with the kernel in the form (5.6)/(5.7), which the Erratum
(Electron. J. Probab. 12 (2007) no. 37) states is correct.

## Main results

* `JNTheorem13MultiWith.fintype`: the points may be indexed by any finite type (relabelling
  `Fin m ≃ ι`; `det` is invariant under simultaneous reindexing of rows and columns).
* `gueMinorsMulti_of_JNMulti`: **any number of levels, the paper's normalization and gauge**. For
  levels `n : ι → ℕ` in `{1, …, M}` with distinct levels at least `2` apart, the correlation
  functions of the eigenvalues of the corners of the paper's GUE matrix (`gueMatrix`, density
  `∝ e^{−tr G²/2}`) are `det[levelKernel(n_i, n_j, X_i, X_j)]`. Proof as in the two-level audit
  (`Audit.johanssonNordenstamGUEMinors_of_kernel`): JN's GUE is `gueMatrix/√2`
  (`jnGUEMatrix_eq_smul`); change of variables `X = √2 ξ` on `ℝ^ι` (Jacobian `2^{|ι|/2}`); and
  `levelKernel(r, s, √2 x, √2 y) = 2^{−1/2} √(r!) K_JN(r,x;s,y) / √(s!)` for every pair of levels
  (`levelKernel_scaled`: diagonal and upper blocks are finite sums, the lower block is the
  absolutely convergent series (5.7) for gaps `≥ 2`, `jnKernelSeries_lower`), a gauge that
  cancels in the determinant up to `2^{−|ι|/2}` (`det_gauge`).
* `johanssonNordenstamGUEMinors4_of_JNMulti : JNTheorem13MultiSeries → JohanssonNordenstamGUEMinors4`:
  four groups of points on levels `r₁ < r₂ < r₃ < r₄` (gaps `≥ 2`): the labels of distinct points
  split into four families of injective index maps (`sum_jnLabels_sumElim`,
  `sum_jnLabels_const`), and `ℝ^{(k₁+k₂)+(k₃+k₄)}` is the nested product of the four `ℝ^{k_a}`
  (`measurePreserving_sumPiEquivProdPi`).
* `jnTheorem13With_of_multi`, `jnTheorem13Series_of_multi`: the two-level form
  `Audit.JNTheorem13Series` (used by `Audit/Headline.lean`) is the special case of two groups.

So `JohanssonNordenstamGUEMinors4`, as stated in `Defect/Cov/Literature.lean`, is correct and
follows from the published theorem; nothing is assumed beyond `JNTheorem13MultiSeries`.
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.Audit.Quad

open MellinAveraging.Literature MellinAveraging.Audit MellinAveraging.Hermite

/-! ## Labels of distinct points -/

theorem mem_jnLabels {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {a : ι → ℕ} :
    a ∈ jnLabels n ↔ (∀ i, a i < n i) ∧ Function.Injective fun i => (n i, a i) := by
  simp [jnLabels, Fintype.mem_piFinset]

/-- Relabelling the points along an equivalence. -/
theorem sum_jnLabels_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (n : κ → ℕ) {R : Type*} [AddCommMonoid R] (G : (ι → ℕ) → R) :
    ∑ a ∈ jnLabels n, G (a ∘ e) = ∑ a ∈ jnLabels (n ∘ e), G a := by
  refine Finset.sum_nbij' (fun a => a ∘ e) (fun a => a ∘ e.symm) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h, inj⟩ := mem_jnLabels.1 ha
    exact mem_jnLabels.2 ⟨fun i => h (e i), inj.comp e.injective⟩
  · intro a ha
    obtain ⟨h, inj⟩ := mem_jnLabels.1 ha
    refine mem_jnLabels.2 ⟨fun k => by simpa using h (e.symm k), ?_⟩
    have : (fun k => (n k, (a ∘ e.symm) k)) = (fun i => ((n ∘ e) i, a i)) ∘ e.symm := by
      funext k; simp
    rw [this]
    exact inj.comp e.symm.injective
  · intro a _; funext k; simp
  · intro a _; funext i; simp
  · intro a _; rfl

/-- Points on two disjoint sets of levels: the labels split. -/
theorem sum_jnLabels_sumElim {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (nα : α → ℕ) (nβ : β → ℕ) (hdisj : ∀ a b, nα a ≠ nβ b) {R : Type*}
    [AddCommMonoid R] (G : (α ⊕ β → ℕ) → R) :
    ∑ a ∈ jnLabels (Sum.elim nα nβ), G a =
      ∑ a₁ ∈ jnLabels nα, ∑ a₂ ∈ jnLabels nβ, G (Sum.elim a₁ a₂) := by
  rw [← Finset.sum_product' (jnLabels nα) (jnLabels nβ) (fun a₁ a₂ => G (Sum.elim a₁ a₂))]
  symm
  refine Finset.sum_nbij' (fun p => Sum.elim p.1 p.2) (fun a => (a ∘ Sum.inl, a ∘ Sum.inr))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a₁, a₂⟩ hp
    rw [Finset.mem_product] at hp
    obtain ⟨h1, i1⟩ := mem_jnLabels.1 hp.1
    obtain ⟨h2, i2⟩ := mem_jnLabels.1 hp.2
    refine mem_jnLabels.2 ⟨?_, ?_⟩
    · rintro (i | i)
      exacts [h1 i, h2 i]
    · rintro (i | i) (j | j) hij
      · exact congrArg Sum.inl (i1 hij)
      · exact absurd (congrArg Prod.fst hij) (hdisj i j)
      · exact absurd (congrArg Prod.fst hij).symm (hdisj j i)
      · exact congrArg Sum.inr (i2 hij)
  · intro a ha
    obtain ⟨h, inj⟩ := mem_jnLabels.1 ha
    rw [Finset.mem_product]
    exact ⟨mem_jnLabels.2 ⟨fun i => h (Sum.inl i), fun i j hij => Sum.inl_injective (inj hij)⟩,
      mem_jnLabels.2 ⟨fun i => h (Sum.inr i), fun i j hij => Sum.inr_injective (inj hij)⟩⟩
  · rintro ⟨a₁, a₂⟩ _; rfl
  · intro a _; funext i; rcases i with i | i <;> rfl
  · intro p _; rfl

/-- Points on one level: labels of distinct points are injective index maps. -/
theorem sum_jnLabels_const (k r : ℕ) {R : Type*} [AddCommMonoid R] (G : (Fin k → ℕ) → R) :
    ∑ a ∈ jnLabels (fun _ : Fin k => r), G a = ∑ ι : Fin k ↪ Fin r, G fun x => (ι x : ℕ) := by
  symm
  refine Finset.sum_bij' (fun ι _ => fun x => (ι x : ℕ))
    (fun a ha => ⟨fun x => ⟨a x, (mem_jnLabels.1 ha).1 x⟩,
      fun x y hxy => (mem_jnLabels.1 ha).2 (Prod.ext rfl (Fin.val_eq_of_eq hxy))⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro ι _
    exact mem_jnLabels.2 ⟨fun x => (ι x).isLt,
      fun x y hxy => ι.injective (Fin.ext (congrArg Prod.snd hxy))⟩
  · intro a _; exact Finset.mem_univ _
  · intro ι _; exact Function.Embedding.ext fun x => rfl
  · intro a _; rfl
  · intro ι _; rfl

/-! ## Any finite index set -/

/-- Theorem 1.3 with the points indexed by any finite type. -/
theorem JNTheorem13MultiWith.fintype {K : ℕ → ℝ → ℕ → ℝ → ℝ} (h : JNTheorem13MultiWith K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i ∧ n i ≤ M)
    (F : (ι → ℝ) → ℝ) (hF : Measurable F) (hFb : IsBoundedFun F) (μ : ℕ → GUECoord M → ℕ → ℝ)
    (hμm : ∀ i, Measurable fun w => fun a : Fin (n i) => μ (n i) w a)
    (hμ : ∀ i w, IsEigenvalueVector (corner (n i) (hn i).2 (jnGUEMatrix w))
      fun a : Fin (n i) => μ (n i) w a) :
    ∫ w, (∑ a ∈ jnLabels n, F fun i => μ (n i) w (a i)) ∂(gaussCoordLaw M) =
      ∫ ξ, F ξ * (jnMultiMatrix K n ξ).det := by
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  have hmeas : Measurable fun ξ : Fin (Fintype.card ι) → ℝ => ξ ∘ e :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have key := h M (Fintype.card ι) (n ∘ e.symm) (fun i => hn (e.symm i))
    (fun ξ => F (ξ ∘ e)) (hF.comp hmeas)
    (by obtain ⟨C, hC⟩ := hFb; exact ⟨C, fun ξ => hC _⟩) μ
    (fun i => hμm (e.symm i)) (fun i w => hμ (e.symm i) w)
  have hL : ∀ w, (∑ a ∈ jnLabels (n ∘ e.symm),
      F ((fun i => μ ((n ∘ e.symm) i) w (a i)) ∘ e)) =
        ∑ a ∈ jnLabels n, F fun i => μ (n i) w (a i) := by
    intro w
    rw [← sum_jnLabels_equiv e.symm n]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    funext j
    simp
  simp only [hL] at key
  rw [key]
  have hΦ := volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  rw [← hΦ.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have h1 : (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ) ξ) ∘ e = ξ := by
    funext i; simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
  have h2 : jnMultiMatrix K (n ∘ e.symm) (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ) ξ)
      = (jnMultiMatrix K n ξ).submatrix e.symm e.symm := by
    ext i j; simp [jnMultiMatrix, MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
  simp only [h1, h2, Matrix.det_submatrix_equiv_self]

/-! ## The paper's normalization and gauge, any number of levels -/

/-- Each entry of the paper's multilevel kernel, at `√2`-scaled points, is a gauge transform of
the entry of (5.6)/(5.7), for levels equal or at least `2` apart. -/
theorem levelKernel_scaled {r s : ℕ} (hrs : r < s → r + 2 ≤ s) (hsr : s < r → s + 2 ≤ r)
    (x y : ℝ) :
    Defect.Cov.levelKernel r s (√2 * x) (√2 * y) =
      (√2)⁻¹ * √(r.factorial : ℝ) * jnKernelSeries r x s y * (√(s.factorial : ℝ))⁻¹ := by
  rcases lt_trichotomy r s with h | rfl | h
  · rw [Defect.Cov.levelKernel_of_lt h, jnKernelSeries_of_le h.le]
    exact minorKernelUpper_scaled h.le x y
  · rw [Defect.Cov.levelKernel_self, jnKernelSeries_of_le le_rfl]
    exact gueKernel_scaled r x y
  · rw [Defect.Cov.levelKernel_of_gt h]
    exact minorKernelLower_scaled_of (jnKernelSeries_lower (hsr h) x y)

/-- **Multilevel correlation functions of the corners of the paper's GUE matrix**, any finite set
of points on levels in `{1, …, M}` that are equal or at least `2` apart, from
Johansson–Nordenstam's Theorem 1.3 with the kernel (5.6)/(5.7). -/
theorem gueMinorsMulti_of_JNMulti (h : JNTheorem13MultiSeries) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : ℕ) (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i ∧ n i ≤ M)
    (hgap : ∀ i j, n i < n j → n i + 2 ≤ n j)
    (F : (ι → ℝ) → ℝ) (hF : Measurable F) (hFb : IsBoundedFun F) (μ : ℕ → GUECoord M → ℕ → ℝ)
    (hμm : ∀ i, Measurable fun w => fun a : Fin (n i) => μ (n i) w a)
    (hμ : ∀ i w, IsEigenvalueVector (corner (n i) (hn i).2 (gueMatrix w))
      fun a : Fin (n i) => μ (n i) w a) :
    ∫ w, (∑ a ∈ jnLabels n, F fun i => μ (n i) w (a i)) ∂(gaussCoordLaw M) =
      ∫ X, F X * (Defect.Cov.multiLevelMat n X).det := by
  set c : ℝ := (√2)⁻¹ with hc
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  have hsc : √2 * c = 1 := mul_inv_cancel₀ (by positivity)
  set F' : (ι → ℝ) → ℝ := fun ξ => F (√2 • ξ) with hF'
  have hF'm : Measurable F' := hF.comp (continuous_const_smul (√2 : ℝ)).measurable
  have hF'b : IsBoundedFun F' := by obtain ⟨C, hC⟩ := hFb; exact ⟨C, fun ξ => hC _⟩
  set μ' : ℕ → GUECoord M → ℕ → ℝ := fun r w a => c * μ r w a with hμ'
  have hμ'm : ∀ i, Measurable fun w => fun a : Fin (n i) => μ' (n i) w a := fun i =>
    (hμm i).const_smul c
  have hμ'e : ∀ i w, IsEigenvalueVector (corner (n i) (hn i).2 (jnGUEMatrix w))
      fun a : Fin (n i) => μ' (n i) w a := by
    intro i w
    rw [jnGUEMatrix_eq_smul, corner_smul]
    exact isEigenvalueVector_smul (hμ i w) hc0
  have key := JNTheorem13MultiWith.fintype h M n hn F' hF'm hF'b μ' hμ'm hμ'e
  have hL : ∀ w, (∑ a ∈ jnLabels n, F' fun i => μ' (n i) w (a i)) =
      ∑ a ∈ jnLabels n, F fun i => μ (n i) w (a i) := by
    intro w
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hF', hμ']
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, hsc, one_mul]
  simp only [hL] at key
  rw [key]
  have hdet : ∀ ξ : ι → ℝ, (Defect.Cov.multiLevelMat n (√2 • ξ)).det =
      c ^ Fintype.card ι * (jnMultiMatrix jnKernelSeries n ξ).det := by
    intro ξ
    have e : Defect.Cov.multiLevelMat n (√2 • ξ) = Matrix.of fun i j =>
        c * √((n i).factorial : ℝ) * jnMultiMatrix jnKernelSeries n ξ i j *
          (√((n j).factorial : ℝ))⁻¹ := by
      ext i j
      simp only [Defect.Cov.multiLevelMat, jnMultiMatrix, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul]
      exact levelKernel_scaled (hgap i j) (hgap j i) (ξ i) (ξ j)
    rw [e]
    exact det_gauge _ c (fun i => √((n i).factorial : ℝ))
      (fun i => (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos _)).ne')
  set G : (ι → ℝ) → ℝ := fun X => F X * (Defect.Cov.multiLevelMat n X).det with hG
  have hcomp := Measure.integral_comp_smul (volume : Measure (ι → ℝ)) G √2
  have hGs : (fun ξ => G (√2 • ξ)) = fun ξ =>
      c ^ Fintype.card ι * (F' ξ * (jnMultiMatrix jnKernelSeries n ξ).det) := by
    funext ξ
    simp only [hG, hF', hdet]
    ring
  rw [hGs, integral_const_mul, Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity),
    smul_eq_mul] at hcomp
  have hpow : √2 ^ Fintype.card ι * c ^ Fintype.card ι = 1 := by rw [← mul_pow, hsc, one_pow]
  calc ∫ ξ, F' ξ * (jnMultiMatrix jnKernelSeries n ξ).det
      = √2 ^ Fintype.card ι *
          (c ^ Fintype.card ι * ∫ ξ, F' ξ * (jnMultiMatrix jnKernelSeries n ξ).det) := by
        rw [← mul_assoc, hpow, one_mul]
    _ = √2 ^ Fintype.card ι * ((√2 ^ Fintype.card ι)⁻¹ * ∫ X, G X) := by rw [hcomp]
    _ = ∫ X, G X := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-! ## Four levels -/

/-- The entry `a` of an eigenvalue vector, `0` beyond its length. -/
def evAt {r : ℕ} (x : Fin r → ℝ) (a : ℕ) : ℝ := if h : a < r then x ⟨a, h⟩ else 0

@[simp] theorem evAt_coe {r : ℕ} (x : Fin r → ℝ) (a : Fin r) : evAt x a = x a := by
  simp [evAt]

theorem isBoundedFun_mul {α : Type*} {f g : α → ℝ} (hf : IsBoundedFun f) (hg : IsBoundedFun g) :
    IsBoundedFun fun x => f x * g x := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  refine ⟨Cf * Cg, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hCf x) (hCg x) (abs_nonneg _) ((abs_nonneg _).trans (hCf x))

/-- Labels of distinct points on four distinct levels. -/
theorem sum_jnLabels_lev4 {r₁ r₂ r₃ r₄ : ℕ} (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃) (h₃₄ : r₃ < r₄)
    {k₁ k₂ k₃ k₄ : ℕ} {R : Type*} [AddCommMonoid R]
    (G : ((Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄) → ℕ) → R) :
    ∑ a ∈ jnLabels (Defect.Cov.lev4 r₁ r₂ r₃ r₄), G a =
      ∑ ι₁ : Fin k₁ ↪ Fin r₁, ∑ ι₂ : Fin k₂ ↪ Fin r₂, ∑ ι₃ : Fin k₃ ↪ Fin r₃,
        ∑ ι₄ : Fin k₄ ↪ Fin r₄,
          G (Sum.elim (Sum.elim (fun x => (ι₁ x : ℕ)) (fun x => (ι₂ x : ℕ)))
            (Sum.elim (fun x => (ι₃ x : ℕ)) (fun x => (ι₄ x : ℕ)))) := by
  show ∑ a ∈ jnLabels (Sum.elim (Sum.elim (fun _ : Fin k₁ => r₁) (fun _ : Fin k₂ => r₂))
    (Sum.elim (fun _ : Fin k₃ => r₃) (fun _ : Fin k₄ => r₄))), G a = _
  rw [sum_jnLabels_sumElim _ _ (by rintro (a | a) (b | b) <;> simp <;> omega),
    sum_jnLabels_sumElim _ _ (by intro a b; simp; omega)]
  simp_rw [sum_jnLabels_sumElim (fun _ : Fin k₃ => r₃) (fun _ : Fin k₄ => r₄)
    (by intro a b; simp; omega), sum_jnLabels_const]

/-- **`Defect.Cov.JohanssonNordenstamGUEMinors4` from Johansson–Nordenstam's Theorem 1.3**
(EJP 11 (2006) no. 50) with the kernel (5.6)/(5.7) (Erratum, EJP 12 (2007) no. 37). -/
theorem johanssonNordenstamGUEMinors4_of_JNMulti (h : JNTheorem13MultiSeries) :
    Defect.Cov.JohanssonNordenstamGUEMinors4 := by
  intro r₁ r₂ r₃ r₄ hr h₁₂ h₂₃ h₃₄ k₁ k₂ k₃ k₄ f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄ hb₁ hb₂ hb₃ hb₄
    ev₁ ev₂ ev₃ ev₄ hm₁ hm₂ hm₃ hm₄ he₁ he₂ he₃ he₄
  set n : (Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄) → ℕ := Defect.Cov.lev4 r₁ r₂ r₃ r₄ with hn_def
  have hn : ∀ i, 1 ≤ n i ∧ n i ≤ r₄ := by
    rintro ((i | i) | (i | i)) <;> simp only [hn_def, Defect.Cov.lev4, Sum.elim_inl,
      Sum.elim_inr] <;> omega
  have hgap : ∀ i j, n i < n j → n i + 2 ≤ n j := by
    rintro ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp only [hn_def, Defect.Cov.lev4, Sum.elim_inl, Sum.elim_inr] <;> omega
  set F : ((Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄) → ℝ) → ℝ := fun ξ =>
    f₁ (fun x => ξ (Sum.inl (Sum.inl x))) * f₂ (fun x => ξ (Sum.inl (Sum.inr x))) *
      f₃ (fun x => ξ (Sum.inr (Sum.inl x))) * f₄ (fun x => ξ (Sum.inr (Sum.inr x))) with hF_def
  have hmc : ∀ {β : Type} (g : β → (Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄)),
      Measurable fun ξ : (Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄) → ℝ => fun x => ξ (g x) :=
    fun g => measurable_pi_iff.2 fun x => measurable_pi_apply _
  have hF : Measurable F :=
    (((hf₁.comp (hmc _)).mul (hf₂.comp (hmc _))).mul (hf₃.comp (hmc _))).mul (hf₄.comp (hmc _))
  have hFb : IsBoundedFun F :=
    isBoundedFun_mul (isBoundedFun_mul (isBoundedFun_mul
      (by obtain ⟨C, hC⟩ := hb₁; exact ⟨C, fun ξ => hC _⟩)
      (by obtain ⟨C, hC⟩ := hb₂; exact ⟨C, fun ξ => hC _⟩))
      (by obtain ⟨C, hC⟩ := hb₃; exact ⟨C, fun ξ => hC _⟩))
      (by obtain ⟨C, hC⟩ := hb₄; exact ⟨C, fun ξ => hC _⟩)
  set μ : ℕ → GUECoord r₄ → ℕ → ℝ := fun r w a =>
    if r = r₁ then evAt (ev₁ w) a else if r = r₂ then evAt (ev₂ w) a
      else if r = r₃ then evAt (ev₃ w) a else evAt (ev₄ w) a with hμ_def
  have hμ₁ : (fun w => fun a : Fin r₁ => μ r₁ w a) = ev₁ := by
    funext w a; simp [hμ_def]
  have hμ₂ : (fun w => fun a : Fin r₂ => μ r₂ w a) = ev₂ := by
    funext w a; simp [hμ_def, show r₂ ≠ r₁ by omega]
  have hμ₃ : (fun w => fun a : Fin r₃ => μ r₃ w a) = ev₃ := by
    funext w a; simp [hμ_def, show r₃ ≠ r₁ by omega, show r₃ ≠ r₂ by omega]
  have hμ₄ : (fun w => fun a : Fin r₄ => μ r₄ w a) = ev₄ := by
    funext w a; simp [hμ_def, show r₄ ≠ r₁ by omega, show r₄ ≠ r₂ by omega,
      show r₄ ≠ r₃ by omega]
  have hμm : ∀ i, Measurable fun w => fun a : Fin (n i) => μ (n i) w a := by
    rintro ((i | i) | (i | i))
    · exact hμ₁ ▸ hm₁
    · exact hμ₂ ▸ hm₂
    · exact hμ₃ ▸ hm₃
    · exact hμ₄ ▸ hm₄
  have hμe : ∀ i w, IsEigenvalueVector (corner (n i) (hn i).2 (gueMatrix w))
      fun a : Fin (n i) => μ (n i) w a := by
    rintro ((i | i) | (i | i)) w
    · exact (congrFun hμ₁ w).symm ▸ he₁ w
    · exact (congrFun hμ₂ w).symm ▸ he₂ w
    · exact (congrFun hμ₃ w).symm ▸ he₃ w
    · have := he₄ w
      rw [← corner_self (gueMatrix w)] at this
      exact (congrFun hμ₄ w).symm ▸ this
  have key := gueMinorsMulti_of_JNMulti h r₄ n hn hgap F hF hFb μ hμm hμe
  -- the left side: labels of distinct points are four injective index maps
  have hL : ∀ w, (∑ a ∈ jnLabels n, F fun i => μ (n i) w (a i)) =
      ∑ ι₁ : Fin k₁ ↪ Fin r₁, ∑ ι₂ : Fin k₂ ↪ Fin r₂, ∑ ι₃ : Fin k₃ ↪ Fin r₃,
        ∑ ι₄ : Fin k₄ ↪ Fin r₄,
          f₁ (fun a => ev₁ w (ι₁ a)) * f₂ (fun a => ev₂ w (ι₂ a)) *
            f₃ (fun a => ev₃ w (ι₃ a)) * f₄ (fun a => ev₄ w (ι₄ a)) := by
    intro w
    rw [hn_def, sum_jnLabels_lev4 (by omega) (by omega) (by omega)]
    refine sum_congr rfl fun ι₁ _ => sum_congr rfl fun ι₂ _ => sum_congr rfl fun ι₃ _ =>
      sum_congr rfl fun ι₄ _ => ?_
    simp only [hF_def, Defect.Cov.lev4, Sum.elim_inl, Sum.elim_inr]
    rw [← congrFun hμ₁ w, ← congrFun hμ₂ w, ← congrFun hμ₃ w, ← congrFun hμ₄ w]
  simp only [hL] at key
  rw [key]
  -- the right side: `ℝ^{(k₁ ⊕ k₂) ⊕ (k₃ ⊕ k₄)}` is the nested product
  let E : ((Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄) → ℝ) ≃ᵐ
      ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) × ((Fin k₃ → ℝ) × (Fin k₄ → ℝ)) :=
    (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)
        (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ))
  have hE : MeasurePreserving E volume volume :=
    ((volume_measurePreserving_sumPiEquivProdPi fun _ : Fin k₁ ⊕ Fin k₂ => ℝ).prod
      (volume_measurePreserving_sumPiEquivProdPi fun _ : Fin k₃ ⊕ Fin k₄ => ℝ)).comp
      (volume_measurePreserving_sumPiEquivProdPi
        fun _ : (Fin k₁ ⊕ Fin k₂) ⊕ (Fin k₃ ⊕ Fin k₄) => ℝ)
  rw [← hE.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hpos : Defect.Cov.pos4 (E ξ) = ξ := by
    funext i; rcases i with (i | i) | (i | i) <;> rfl
  simp only [hpos]
  rfl

/-! ## Two levels: `Audit.JNTheorem13Series` is a special case -/

/-- The two-level form of Theorem 1.3 (`Audit.JNTheorem13With`) is the special case of two groups
of points on two levels. -/
theorem jnTheorem13With_of_multi {K : ℕ → ℝ → ℕ → ℝ → ℝ} (h : JNTheorem13MultiWith K) :
    JNTheorem13With K := by
  intro M r s hr hrs hsM k l F hFm hFb μ ν hμm hνm hμ hν
  set n : Fin k ⊕ Fin l → ℕ := Sum.elim (fun _ => r) (fun _ => s) with hn_def
  have hn : ∀ i, 1 ≤ n i ∧ n i ≤ M := by
    rintro (i | i) <;> simp only [hn_def, Sum.elim_inl, Sum.elim_inr] <;> omega
  set F' : (Fin k ⊕ Fin l → ℝ) → ℝ :=
    fun ξ => F (fun a => ξ (Sum.inl a), fun b => ξ (Sum.inr b)) with hF'_def
  have hF'm : Measurable F' :=
    hFm.comp ((measurable_pi_iff.2 fun a => measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun b => measurable_pi_apply _))
  have hF'b : IsBoundedFun F' := by obtain ⟨C, hC⟩ := hFb; exact ⟨C, fun ξ => hC _⟩
  set μ' : ℕ → GUECoord M → ℕ → ℝ :=
    fun t w a => if t = r then evAt (μ w) a else evAt (ν w) a with hμ'_def
  have hμr : (fun w => fun a : Fin r => μ' r w a) = μ := by funext w a; simp [hμ'_def]
  have hνs : (fun w => fun a : Fin s => μ' s w a) = ν := by
    funext w a; simp [hμ'_def, hrs.ne']
  have hμ'm : ∀ i, Measurable fun w => fun a : Fin (n i) => μ' (n i) w a := by
    rintro (i | i)
    · exact hμr ▸ hμm
    · exact hνs ▸ hνm
  have hμ'e : ∀ i w, IsEigenvalueVector (corner (n i) (hn i).2 (jnGUEMatrix w))
      fun a : Fin (n i) => μ' (n i) w a := by
    rintro (i | i) w
    · exact (congrFun hμr w).symm ▸ hμ w
    · exact (congrFun hνs w).symm ▸ hν w
  have key := JNTheorem13MultiWith.fintype h M n hn F' hF'm hF'b μ' hμ'm hμ'e
  have hL : ∀ w, (∑ a ∈ jnLabels n, F' fun i => μ' (n i) w (a i)) =
      ∑ ι : Fin k ↪ Fin r, ∑ κ : Fin l ↪ Fin s,
        F (fun a => μ w (ι a), fun b => ν w (κ b)) := by
    intro w
    rw [hn_def, sum_jnLabels_sumElim _ _ (fun _ _ => hrs.ne), sum_jnLabels_const]
    simp_rw [sum_jnLabels_const]
    refine sum_congr rfl fun ι _ => sum_congr rfl fun κ _ => ?_
    simp only [hF'_def, Sum.elim_inl, Sum.elim_inr]
    rw [← congrFun hμr w, ← congrFun hνs w]
  simp only [hL] at key
  rw [key]
  have hE := volume_measurePreserving_sumPiEquivProdPi fun _ : Fin k ⊕ Fin l => ℝ
  rw [← hE.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hM : jnCorrelationMatrix K r s
      ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin l => ℝ) ξ).1
      ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin l => ℝ) ξ).2 =
        jnMultiMatrix K n ξ := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  dsimp only
  rw [hM]
  rfl

/-- **The two-level cited form is implied by the multilevel one**: `Audit.JNTheorem13Series`
(used by the §3/§5 headline theorems) follows from `JNTheorem13MultiSeries`. -/
theorem jnTheorem13Series_of_multi (h : JNTheorem13MultiSeries) : JNTheorem13Series :=
  jnTheorem13With_of_multi h

/-- The project's two-level `Literature.JohanssonNordenstamGUEMinors` from the multilevel cited
form. -/
theorem johanssonNordenstamGUEMinors_of_JNMulti (h : JNTheorem13MultiSeries) :
    JohanssonNordenstamGUEMinors :=
  johanssonNordenstamGUEMinors_of_JNSeries (jnTheorem13Series_of_multi h)

end MellinAveraging.Audit.Quad

#print axioms MellinAveraging.Audit.Quad.gueMinorsMulti_of_JNMulti
#print axioms MellinAveraging.Audit.Quad.johanssonNordenstamGUEMinors4_of_JNMulti
#print axioms MellinAveraging.Audit.Quad.jnTheorem13Series_of_multi
#print axioms MellinAveraging.Audit.Quad.johanssonNordenstamGUEMinors_of_JNMulti

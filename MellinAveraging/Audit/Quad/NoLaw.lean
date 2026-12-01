import MellinAveraging.Audit.Quad.LawModel
import MellinAveraging.Audit.Weyl
import MellinAveraging.Defect.Cov.Consumer

/-!
# Audit: the §6 covariance theorems without the hypothesis `hlaw`

The §6 theorems `Defect.Cov.hcov₂_of_JN`, `productCov_of_JN` (`μ > 0`), their `μ ≥ 0` versions
`hcov₂_of_JN'`, `productCov_of_JN'`, and `defect_genus_from_GUE_of_JN` take, besides the array
model (`CornerPairLaw` for every pair and `CornerQuadLaw` for every four corners), the exact
one-level law `hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L`. Since `gueEigLaw L` is the
*symmetric* (unordered) eigenvalue law, `hlaw` constrains the labelling of the eigenvalues: the
sorted labelling (e.g. the array of `Audit/Model.lean` with ordered eigenvalues) violates it for
`L ≥ 2`, its law being supported on the ordered cone. Here `hlaw` is replaced by the cited Weyl
formula `Literature.WeylGUEEigenvalueDensity` (a consequence of AGZ Theorem 2.5.2,
`Audit.weylGUEEigenvalueDensity_of_agz`), for an arbitrary labelling of the array.

## Method

* **Covariances.** `exists_gueArray_law` (`Audit/Quad/LawModel.lean`) gives, from Weyl, one array
  `(Ω₀, P₀, ev₀)` with an exchangeable labelling satisfying `hlaw`, all pair laws and all four-corner
  laws, so the original theorems apply to it. Every covariance in their conclusions is
  `cov[X, Y]` with `X, Y` functions of the eigenvalue vectors of at most four corners which are
  symmetric in each vector (products of thermal traces, sums over eigenvalues). By the pair /
  four-corner laws of both arrays, these vectors are, in law, eigenvalue maps of the corners of
  `gueMatrix w` under `gaussCoordLaw`; two eigenvalue vectors of one matrix differ by a
  permutation (`exists_perm_of_isEigenvalueVector`), so the law of `(X, Y)`, hence the covariance,
  is the same for `ev` and `ev₀` (`cov_gueThermalProduct_eq`, `cov_prod_gueThermalProduct_eq`).
* **`L²` and growth.** On the symmetrized space `Symmetrize.Ext Ω` the relabelled array
  `symEv ev` has the law `gueEigLaw` (`Symmetrize.map_symEv_eq_gueEigLaw`, from Weyl and the
  diagonal pair law); the observables are unchanged, so moments and almost-sure growth descend to
  `ev` (`Symmetrize.memLp_of_ext`, `Symmetrize.ae_of_ae_ext`).

## Main results

* `hcov₂_of_JN_noLaw`, `productCov_of_JN_noLaw` (`μ > 0`), `hcov₂_of_JN_noLaw'`,
  `productCov_of_JN_noLaw'` (`μ ≥ 0`): the conclusions of the originals, with `hW` in place of
  `hlaw`.
* `gueInputsRate_product_noLaw`, `defect_genus_from_GUE_of_JN_noLaw`: the same for
  `Defect.Cov.gueInputsRate_product` and `Defect.Cov.defect_genus_from_GUE_of_JN`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MellinAveraging.Literature MellinAveraging.Minors MellinAveraging.PlateauDefect
open MellinAveraging.Defect.Cov

noncomputable section

namespace MellinAveraging.Audit.Quad

/-! ## Symmetric functions of eigenvalue vectors -/

/-- Two eigenvalue vectors of one matrix differ by a permutation. -/
theorem exists_perm_of_isEigenvalueVector {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {x y : Fin N → ℝ} (hx : IsEigenvalueVector A x) (hy : IsEigenvalueVector A y) :
    ∃ σ : Equiv.Perm (Fin N), y = x ∘ σ := by
  have hp : List.Perm (List.ofFn x) (List.ofFn (y ∘ Tuple.sort y)) :=
    (WeylAudit.perm_ofFn_of_isEigenvalueVector hx hy).trans
      ((Tuple.sort y).ofFn_comp_perm y).symm
  have h := WeylAudit.comp_sort_eq_of_perm hp (Tuple.monotone_sort y)
  refine ⟨Tuple.sort x * (Tuple.sort y)⁻¹, funext fun i => ?_⟩
  have := congrFun h ((Tuple.sort y)⁻¹ i)
  have hi : (Tuple.sort y) ((Tuple.sort y)⁻¹ i) = i := Equiv.apply_symm_apply _ _
  simp only [Function.comp_apply, hi] at this
  simp only [Function.comp_apply, Equiv.Perm.coe_mul]
  exact this.symm

/-- The product of thermal traces as a function of one eigenvalue vector:
`gueThermalProduct ev β ω L = thermal β L (ev L ω)` (by definition). -/
def thermal {n : ℕ} (β : Fin n → ℝ) (L : ℕ) (x : Fin L → ℝ) : ℝ :=
  ∏ a, (EdgeBounds.cZ L (β a : ℂ) x).re

theorem cZ_comp_perm (L : ℕ) (b : ℂ) (σ : Equiv.Perm (Fin L)) (y : Fin L → ℝ) :
    EdgeBounds.cZ L b (y ∘ σ) = EdgeBounds.cZ L b y := by
  unfold EdgeBounds.cZ
  exact Equiv.sum_comp σ
    (fun i => Complex.exp (b * ((EdgeBounds.kappa L * EdgeBounds.edgeCoord L (y i) : ℝ) : ℂ)))

theorem thermal_comp_perm {n : ℕ} (β : Fin n → ℝ) (L : ℕ) (σ : Equiv.Perm (Fin L))
    (y : Fin L → ℝ) : thermal β L (y ∘ σ) = thermal β L y := by
  simp only [thermal, cZ_comp_perm]

theorem measurable_thermal {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : Measurable (thermal β L) :=
  Finset.measurable_prod _ fun _ _ =>
    Complex.measurable_re.comp (ThermalMoments.measurable_cZ L _)

/-! ## Equal laws of symmetric functionals in two models -/

/-- **Pair law transfer.** For two arrays with the pair law at `(r, r')`, any measurable function
of the two eigenvalue vectors that is symmetric in each vector has the same law. -/
theorem map_pair_eq_of_symm {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} {r r' : ℕ} (h : r ≤ r')
    {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ} {mu : Ω₀ → Fin r → ℝ} {mu' : Ω₀ → Fin r' → ℝ}
    (hlam : Measurable lam) (hlam' : Measurable lam') (hmu : Measurable mu)
    (hmu' : Measurable mu') (hP : CornerPairLaw P h lam lam') (hP₀ : CornerPairLaw P₀ h mu mu')
    {γ : Type*} [MeasurableSpace γ] (Φ : (Fin r → ℝ) × (Fin r' → ℝ) → γ) (hΦ : Measurable Φ)
    (hsym : ∀ x y (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin r')),
      Φ (x ∘ σ, y ∘ τ) = Φ (x, y)) :
    P.map (fun ω => Φ (lam ω, lam' ω)) = P₀.map (fun ω => Φ (mu ω, mu' ω)) := by
  obtain ⟨evc, evf, hc, hf, hce, hfe, hl⟩ := hP
  obtain ⟨evc₀, evf₀, hc₀, hf₀, hce₀, hfe₀, hl₀⟩ := hP₀
  have e1 : P.map (fun ω => Φ (lam ω, lam' ω)) =
      (gaussCoordLaw r').map (fun w => Φ (evc w, evf w)) := by
    rw [show (fun ω => Φ (lam ω, lam' ω)) = Φ ∘ (fun ω => (lam ω, lam' ω)) from rfl,
      ← Measure.map_map hΦ (hlam.prodMk hlam'), hl, Measure.map_map hΦ (hc.prodMk hf)]
    rfl
  have e2 : P₀.map (fun ω => Φ (mu ω, mu' ω)) =
      (gaussCoordLaw r').map (fun w => Φ (evc₀ w, evf₀ w)) := by
    rw [show (fun ω => Φ (mu ω, mu' ω)) = Φ ∘ (fun ω => (mu ω, mu' ω)) from rfl,
      ← Measure.map_map hΦ (hmu.prodMk hmu'), hl₀, Measure.map_map hΦ (hc₀.prodMk hf₀)]
    rfl
  rw [e1, e2]
  congr 1
  funext w
  obtain ⟨σ, hσ⟩ := exists_perm_of_isEigenvalueVector (hce w) (hce₀ w)
  obtain ⟨τ, hτ⟩ := exists_perm_of_isEigenvalueVector (hfe w) (hfe₀ w)
  rw [hσ, hτ, hsym]

/-- **Four-corner law transfer.** For two arrays with the four-corner law at `(r₁, r₂, r₃, r₄)`,
any measurable function of the four eigenvalue vectors that is symmetric in each vector has the
same law. -/
theorem map_quad_eq_of_symm {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} {r₁ r₂ r₃ r₄ : ℕ} (h₁ : r₁ ≤ r₄) (h₂ : r₂ ≤ r₄)
    (h₃ : r₃ ≤ r₄) {l₁ : Ω → Fin r₁ → ℝ} {l₂ : Ω → Fin r₂ → ℝ} {l₃ : Ω → Fin r₃ → ℝ}
    {l₄ : Ω → Fin r₄ → ℝ} {m₁ : Ω₀ → Fin r₁ → ℝ} {m₂ : Ω₀ → Fin r₂ → ℝ}
    {m₃ : Ω₀ → Fin r₃ → ℝ} {m₄ : Ω₀ → Fin r₄ → ℝ}
    (hl₁ : Measurable l₁) (hl₂ : Measurable l₂) (hl₃ : Measurable l₃) (hl₄ : Measurable l₄)
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) (hm₃ : Measurable m₃) (hm₄ : Measurable m₄)
    (hP : CornerQuadLaw P h₁ h₂ h₃ l₁ l₂ l₃ l₄) (hP₀ : CornerQuadLaw P₀ h₁ h₂ h₃ m₁ m₂ m₃ m₄)
    {γ : Type*} [MeasurableSpace γ]
    (Φ : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ((Fin r₃ → ℝ) × (Fin r₄ → ℝ)) → γ) (hΦ : Measurable Φ)
    (hsym : ∀ x₁ x₂ x₃ x₄ (σ₁ : Equiv.Perm (Fin r₁)) (σ₂ : Equiv.Perm (Fin r₂))
      (σ₃ : Equiv.Perm (Fin r₃)) (σ₄ : Equiv.Perm (Fin r₄)),
      Φ ((x₁ ∘ σ₁, x₂ ∘ σ₂), (x₃ ∘ σ₃, x₄ ∘ σ₄)) = Φ ((x₁, x₂), (x₃, x₄))) :
    P.map (fun ω => Φ ((l₁ ω, l₂ ω), (l₃ ω, l₄ ω))) =
      P₀.map (fun ω => Φ ((m₁ ω, m₂ ω), (m₃ ω, m₄ ω))) := by
  obtain ⟨e₁, e₂, e₃, e₄, he₁, he₂, he₃, he₄, hc₁, hc₂, hc₃, hc₄, hl⟩ := hP
  obtain ⟨f₁, f₂, f₃, f₄, hf₁, hf₂, hf₃, hf₄, hd₁, hd₂, hd₃, hd₄, hl₀⟩ := hP₀
  have e1 : P.map (fun ω => Φ ((l₁ ω, l₂ ω), (l₃ ω, l₄ ω))) =
      (gaussCoordLaw r₄).map (fun w => Φ ((e₁ w, e₂ w), (e₃ w, e₄ w))) := by
    rw [show (fun ω => Φ ((l₁ ω, l₂ ω), (l₃ ω, l₄ ω))) =
        Φ ∘ (fun ω => ((l₁ ω, l₂ ω), (l₃ ω, l₄ ω))) from rfl,
      ← Measure.map_map hΦ ((hl₁.prodMk hl₂).prodMk (hl₃.prodMk hl₄)), hl,
      Measure.map_map hΦ ((he₁.prodMk he₂).prodMk (he₃.prodMk he₄))]
    rfl
  have e2 : P₀.map (fun ω => Φ ((m₁ ω, m₂ ω), (m₃ ω, m₄ ω))) =
      (gaussCoordLaw r₄).map (fun w => Φ ((f₁ w, f₂ w), (f₃ w, f₄ w))) := by
    rw [show (fun ω => Φ ((m₁ ω, m₂ ω), (m₃ ω, m₄ ω))) =
        Φ ∘ (fun ω => ((m₁ ω, m₂ ω), (m₃ ω, m₄ ω))) from rfl,
      ← Measure.map_map hΦ ((hm₁.prodMk hm₂).prodMk (hm₃.prodMk hm₄)), hl₀,
      Measure.map_map hΦ ((hf₁.prodMk hf₂).prodMk (hf₃.prodMk hf₄))]
    rfl
  rw [e1, e2]
  congr 1
  funext w
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_of_isEigenvalueVector (hc₁ w) (hd₁ w)
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_of_isEigenvalueVector (hc₂ w) (hd₂ w)
  obtain ⟨σ₃, hσ₃⟩ := exists_perm_of_isEigenvalueVector (hc₃ w) (hd₃ w)
  obtain ⟨σ₄, hσ₄⟩ := exists_perm_of_isEigenvalueVector (hc₄ w) (hd₄ w)
  rw [hσ₁, hσ₂, hσ₃, hσ₄, hsym]

/-- Covariances depend only on the joint law. -/
theorem cov_eq_of_map_eq {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} {X Y : Ω → ℝ} {X₀ Y₀ : Ω₀ → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (h : P.map (fun ω => (X ω, Y ω)) = P₀.map (fun ω => (X₀ ω, Y₀ ω))) :
    cov[X, Y; P] = cov[X₀, Y₀; P₀] := by
  have h1 := covariance_map_fun (μ := P) (X := Prod.fst) (Y := Prod.snd)
    (Z := fun ω => (X ω, Y ω)) measurable_fst.aestronglyMeasurable
    measurable_snd.aestronglyMeasurable (hX.prodMk hY).aemeasurable
  have h2 := covariance_map_fun (μ := P₀) (X := Prod.fst) (Y := Prod.snd)
    (Z := fun ω => (X₀ ω, Y₀ ω)) measurable_fst.aestronglyMeasurable
    measurable_snd.aestronglyMeasurable (hX₀.prodMk hY₀).aemeasurable
  simp only at h1 h2
  rw [← h1, ← h2, h]

/-! ## Covariances of thermal products agree for any two arrays with the same corner laws -/

section Transfer

variable {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω}
  {P₀ : Measure Ω₀} {ev : (L : ℕ) → Ω → (Fin L → ℝ)} {ev₀ : (L : ℕ) → Ω₀ → (Fin L → ℝ)}

/-- **Two corners.** For two arrays with all pair laws, the covariance of thermal products at any
two ranks is the same. -/
theorem cov_gueThermalProduct_eq (hev : ∀ L, Measurable (ev L)) (hev₀ : ∀ L, Measurable (ev₀ L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hpair₀ : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P₀ h (ev₀ L') (ev₀ L))
    {n m : ℕ} (β : Fin n → ℝ) (β' : Fin m → ℝ) (a b : ℕ) :
    cov[fun ω => gueThermalProduct ev β ω a, fun ω => gueThermalProduct ev β' ω b; P] =
      cov[fun ω => gueThermalProduct ev₀ β ω a, fun ω => gueThermalProduct ev₀ β' ω b; P₀] := by
  refine cov_eq_of_map_eq ((measurable_thermal β a).comp (hev a))
    ((measurable_thermal β' b).comp (hev b)) ((measurable_thermal β a).comp (hev₀ a))
    ((measurable_thermal β' b).comp (hev₀ b)) ?_
  rcases le_total b a with hba | hab
  · exact map_pair_eq_of_symm hba (hev b) (hev a) (hev₀ b) (hev₀ a) (hpair a b hba)
      (hpair₀ a b hba) (fun p : (Fin b → ℝ) × (Fin a → ℝ) => (thermal β a p.2, thermal β' b p.1))
      (((measurable_thermal β a).comp measurable_snd).prodMk
        ((measurable_thermal β' b).comp measurable_fst))
      (fun x y σ τ => by simp only [thermal_comp_perm])
  · exact map_pair_eq_of_symm hab (hev a) (hev b) (hev₀ a) (hev₀ b) (hpair b a hab)
      (hpair₀ b a hab) (fun p : (Fin a → ℝ) × (Fin b → ℝ) => (thermal β a p.1, thermal β' b p.2))
      (((measurable_thermal β a).comp measurable_fst).prodMk
        ((measurable_thermal β' b).comp measurable_snd))
      (fun x y σ τ => by simp only [thermal_comp_perm])

/-- **Four corners.** For two arrays with the four-corner law at `(r₁, r₂, r₃, r₄)`, the
covariance of `Z_{r₄}(β₁) Z_{r₁}(β₂)` with `Z_{r₂}(β₁) Z_{r₃}(β₂)` is the same. -/
theorem cov_prod_gueThermalProduct_eq (hev : ∀ L, Measurable (ev L))
    (hev₀ : ∀ L, Measurable (ev₀ L)) {n₁ n₂ : ℕ} (β₁ : Fin n₁ → ℝ) (β₂ : Fin n₂ → ℝ)
    {r₁ r₂ r₃ r₄ : ℕ} (h₁ : r₁ ≤ r₄) (h₂ : r₂ ≤ r₄) (h₃ : r₃ ≤ r₄)
    (hq : CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    (hq₀ : CornerQuadLaw P₀ h₁ h₂ h₃ (ev₀ r₁) (ev₀ r₂) (ev₀ r₃) (ev₀ r₄)) :
    cov[fun ω => gueThermalProduct ev β₁ ω r₄ * gueThermalProduct ev β₂ ω r₁,
        fun ω => gueThermalProduct ev β₁ ω r₂ * gueThermalProduct ev β₂ ω r₃; P] =
      cov[fun ω => gueThermalProduct ev₀ β₁ ω r₄ * gueThermalProduct ev₀ β₂ ω r₁,
        fun ω => gueThermalProduct ev₀ β₁ ω r₂ * gueThermalProduct ev₀ β₂ ω r₃; P₀] := by
  have mt : ∀ {n : ℕ} (β : Fin n → ℝ) (L : ℕ), Measurable (thermal β L) :=
    fun β L => measurable_thermal β L
  refine cov_eq_of_map_eq (((mt β₁ r₄).comp (hev r₄)).mul ((mt β₂ r₁).comp (hev r₁)))
    (((mt β₁ r₂).comp (hev r₂)).mul ((mt β₂ r₃).comp (hev r₃)))
    (((mt β₁ r₄).comp (hev₀ r₄)).mul ((mt β₂ r₁).comp (hev₀ r₁)))
    (((mt β₁ r₂).comp (hev₀ r₂)).mul ((mt β₂ r₃).comp (hev₀ r₃))) ?_
  exact map_quad_eq_of_symm h₁ h₂ h₃ (hev r₁) (hev r₂) (hev r₃) (hev r₄) (hev₀ r₁) (hev₀ r₂)
    (hev₀ r₃) (hev₀ r₄) hq hq₀
    (fun p : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ((Fin r₃ → ℝ) × (Fin r₄ → ℝ)) =>
      (thermal β₁ r₄ p.2.2 * thermal β₂ r₁ p.1.1, thermal β₁ r₂ p.1.2 * thermal β₂ r₃ p.2.1))
    ((((mt β₁ r₄).comp (measurable_snd.comp measurable_snd)).mul
        ((mt β₂ r₁).comp (measurable_fst.comp measurable_fst))).prodMk
      (((mt β₁ r₂).comp (measurable_snd.comp measurable_fst)).mul
        ((mt β₂ r₃).comp (measurable_fst.comp measurable_snd))))
    (fun x₁ x₂ x₃ x₄ σ₁ σ₂ σ₃ σ₄ => by simp only [thermal_comp_perm])

end Transfer

/-! ## The §6 covariance inputs without `hlaw` -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **`hcov₂_of_JN` without `hlaw`** (`μ > 0`): the hypothesis `hcov₂` of
`defect_genus_from_GUE` from Weyl, JN and the pair laws of the array. -/
theorem hcov₂_of_JN_noLaw (hW : WeylGUEEigenvalueDensity) (hJN : JohanssonNordenstamGUEMinors)
    [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {β₂ μ : ℝ} (hβ₂ : 0 < β₂) (hμ : 0 < μ) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L),
          fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L' - kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
  obtain ⟨Ω₀, _, P₀, hP₀, ev₀, hev₀, hlaw₀, hpair₀, -⟩ := exists_gueArray_law hW
  obtain ⟨A, p, hA, h⟩ := hcov₂_of_JN hJN ev₀ hev₀ hlaw₀ hpair₀ hβ₂ hμ
  refine ⟨A, p, hA, fun L L' h1 h2 h3 => ?_⟩
  rw [cov_gueThermalProduct_eq hev hev₀ hpair hpair₀]
  exact h L L' h1 h2 h3

/-- **`hcov₂_of_JN'` without `hlaw`** (`μ ≥ 0`). -/
theorem hcov₂_of_JN_noLaw' (hW : WeylGUEEigenvalueDensity) (hJN : JohanssonNordenstamGUEMinors)
    [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {β₂ μ : ℝ} (hβ₂ : 0 < β₂) (hμ : 0 ≤ μ) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L),
          fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L' - kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
  obtain ⟨Ω₀, _, P₀, hP₀, ev₀, hev₀, hlaw₀, hpair₀, -⟩ := exists_gueArray_law hW
  obtain ⟨A, p, hA, h⟩ := hcov₂_of_JN' hJN ev₀ hev₀ hlaw₀ hpair₀ hβ₂ hμ
  refine ⟨A, p, hA, fun L L' h1 h2 h3 => ?_⟩
  rw [cov_gueThermalProduct_eq hev hev₀ hpair hpair₀]
  exact h L L' h1 h2 h3

set_option linter.unusedVariables false in
/-- **`productCov_of_JN` without `hlaw`** (`μ > 0`): the field `cov` of `GUEInputsRate` for
`F_{μ,L} = Z_L(β₁) Z_{L-k_μ(L)}(β₂)` (eq. (6.10)) from Weyl, JN (two and four levels) and the
array model. (`hpair` is kept for parity with the original; the transfer uses `hquad` only.) -/
theorem productCov_of_JN_noLaw (hW : WeylGUEEigenvalueDensity)
    (hJN : JohanssonNordenstamGUEMinors) (hJN4 : JohanssonNordenstamGUEMinors4)
    [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 < μ) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L),
          fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L' *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L' - kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
  obtain ⟨Ω₀, _, P₀, hP₀, ev₀, hev₀, hlaw₀, hpair₀, hquad₀⟩ := exists_gueArray_law hW
  obtain ⟨A, p, hA, h⟩ := productCov_of_JN hJN hJN4 ev₀ hev₀ hlaw₀ hpair₀ hquad₀ hβ₁ hβ₂ hμ
  refine ⟨A, p, hA, fun L L' h1 h2 h3 => ?_⟩
  have h₁ : L - kMu μ L ≤ L := Nat.sub_le _ _
  have h₃ : L' - kMu μ L' ≤ L := by omega
  rw [cov_prod_gueThermalProduct_eq hev hev₀ (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂) h₁ h2 h₃
    (hquad _ _ _ _ h₁ h2 h₃) (hquad₀ _ _ _ _ h₁ h2 h₃)]
  exact h L L' h1 h2 h3

set_option linter.unusedVariables false in
/-- **`productCov_of_JN'` without `hlaw`** (`μ ≥ 0`). -/
theorem productCov_of_JN_noLaw' (hW : WeylGUEEigenvalueDensity)
    (hJN : JohanssonNordenstamGUEMinors) (hJN4 : JohanssonNordenstamGUEMinors4)
    [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 ≤ μ) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L),
          fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L' *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L' - kMu μ L'); P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') := by
  obtain ⟨Ω₀, _, P₀, hP₀, ev₀, hev₀, hlaw₀, hpair₀, hquad₀⟩ := exists_gueArray_law hW
  obtain ⟨A, p, hA, h⟩ := productCov_of_JN' hJN hJN4 ev₀ hev₀ hlaw₀ hpair₀ hquad₀ hβ₁ hβ₂ hμ
  refine ⟨A, p, hA, fun L L' h1 h2 h3 => ?_⟩
  have h₁ : L - kMu μ L ≤ L := Nat.sub_le _ _
  have h₃ : L' - kMu μ L' ≤ L := by omega
  rw [cov_prod_gueThermalProduct_eq hev hev₀ (fun _ : Fin 1 => β₁) (fun _ : Fin 1 => β₂) h₁ h2 h₃
    (hquad _ _ _ _ h₁ h2 h₃) (hquad₀ _ _ _ _ h₁ h2 h₃)]
  exact h L L' h1 h2 h3

/-! ## `GUEInputsRate` for the defect pair and the §6 theorem without `hlaw` -/

/-- Growth of the thermal products from Weyl and the array model (on the symmetrized array). -/
theorem gueThermalProduct_growth_noLaw (hW : WeylGUEEigenvalueDensity) [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ p : ℕ, ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L →
      |gueThermalProduct ev β ω L| ≤ K * (1 + Real.logb 2 L) ^ p := by
  obtain ⟨p, hp⟩ := gueThermalProduct_growth (Symmetrize.symEv ev)
    (Symmetrize.measurable_symEv hev) (Symmetrize.map_symEv_eq_gueEigLaw hW hev hpair) β hβ
  refine ⟨p, Symmetrize.ae_of_ae_ext ?_⟩
  simpa only [Symmetrize.gueThermalProduct_symEv] using hp

/-- **`gueInputsRate_product` without `hlaw`**: `GUEInputsRate` for the defect pair, the mean
being the only input left. -/
theorem gueInputsRate_product_noLaw (hW : WeylGUEEigenvalueDensity)
    (hJN : JohanssonNordenstamGUEMinors) (hJN4 : JohanssonNordenstamGUEMinors4)
    [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 ≤ μ) {mμ : ℝ → ℝ} {c : ℝ}
    (hmean : ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
          gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L)] - mμ (Real.logb 2 L)|
        ≤ A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-c)) :
    GUEInputsRate P (fun ω L => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
      gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L)) mμ c where
  memLp L := by
    have hm : Measurable fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
        gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L) :=
      ((measurable_thermal _ L).comp (hev L)).mul ((measurable_thermal _ _).comp (hev _))
    refine Symmetrize.memLp_of_ext hm ?_
    have hev' := Symmetrize.measurable_symEv hev
    have hlaw' := Symmetrize.map_symEv_eq_gueEigLaw hW hev hpair
    have h : MemLp (fun x => gueThermalProduct (Symmetrize.symEv ev) (fun _ : Fin 1 => β₁) x L *
        gueThermalProduct (Symmetrize.symEv ev) (fun _ : Fin 1 => β₂) x (L - kMu μ L)) 2
        (Symmetrize.extMeasure P) := by
      simp only [gueThermalProduct_one]
      exact memLp_two_of_sq_le ((measurable_Zt hev' β₁ L).mul
        (measurable_Zt hev' β₂ (L - kMu μ L))).aestronglyMeasurable
        (((integrable_const 1).add (integrable_Zt_pow hev' hlaw' β₁ L 8)).add
          (integrable_Zt_pow hev' hlaw' β₂ (L - kMu μ L) 8)) fun ω => sq_mul_le_pow8
    simpa only [Symmetrize.gueThermalProduct_symEv] using h
  cov := productCov_of_JN_noLaw' hW hJN hJN4 ev hev hpair hquad hβ₁ hβ₂ hμ
  mean := hmean
  growth := by
    obtain ⟨p₁, h₁⟩ := gueThermalProduct_growth_noLaw hW ev hev hpair (fun _ : Fin 1 => β₁)
      (fun _ => hβ₁)
    obtain ⟨p₂, h₂⟩ := growth_shifted μ
      (gueThermalProduct_growth_noLaw hW ev hev hpair (fun _ : Fin 1 => β₂) (fun _ => hβ₂))
    refine ⟨p₁ + p₂, ?_⟩
    filter_upwards [h₁, h₂] with ω hω₁ hω₂
    obtain ⟨K₁, hK₁⟩ := hω₁
    obtain ⟨K₂, hK₂⟩ := hω₂
    refine ⟨|K₁| * |K₂|, fun L hL => ?_⟩
    have hu : 0 ≤ (1 + Real.logb 2 L) ^ p₁ := by
      have := EdgeBounds.logb_two_nonneg L; positivity
    have hu' : 0 ≤ (1 + Real.logb 2 L) ^ p₂ := by
      have := EdgeBounds.logb_two_nonneg L; positivity
    have a1 : |gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L| ≤ |K₁| * (1 + Real.logb 2 L) ^ p₁ :=
      (hK₁ L hL).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hu)
    have a2 : |gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L)|
        ≤ |K₂| * (1 + Real.logb 2 L) ^ p₂ :=
      (hK₂ L hL).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hu')
    rw [abs_mul, pow_add]
    calc |gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L| *
          |gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μ L)|
        ≤ (|K₁| * (1 + Real.logb 2 L) ^ p₁) * (|K₂| * (1 + Real.logb 2 L) ^ p₂) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ = |K₁| * |K₂| * ((1 + Real.logb 2 L) ^ p₁ * (1 + Real.logb 2 L) ^ p₂) := by ring

/-- **`defect_genus_from_GUE_of_JN` without `hlaw`** (§6 from the cited GUE-minor theorems):
`defect_genus_from_GUE` for the corners of a GUE array with any labelling and any `μ ≥ 0`, with
the covariance inputs discharged from Weyl, JN (two and four levels) and the array model.
Remaining inputs, as in the original: `hG₁`, `hG₂`, `hmean`, `hA₁`, `hA₂`, `hAμ`, `hZ`. -/
theorem defect_genus_from_GUE_of_JN_noLaw (hW : WeylGUEEigenvalueDensity)
    (hJN : JohanssonNordenstamGUEMinors) (hJN4 : JohanssonNordenstamGUEMinors4)
    [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μd c : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμd : 0 ≤ μd) (hc : 0 < c)
    {m₁ m₂ mμ : ℝ → ℝ} {f₁ f₂ fμ Z : ℤ → ℝ}
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (hG₁ : GUEInputs P (fun ω L => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L) m₁)
    (hG₂ : GUEInputs P (fun ω L => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω L) m₂)
    (hmean : ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L →
      |P[fun ω => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
          gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L)] - mμ (Real.logb 2 L)|
        ≤ A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-c))
    (hA₁ : AiryInputs m₁ 1 f₁) (hA₂ : AiryInputs m₂ 1 f₂) (hAμ : AiryInputs mμ 2 fμ)
    (hZ : ∀ N : ℕ, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |mμ u - m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, Z k * u ^ (-k)| ≤
        C * u ^ (-((N : ℝ) + 1))) :
    ∀ᵐ ω ∂P,
      (∀ N : ℕ,
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L : ℂ))) 1 N (fun k => (f₁ k : ℂ)) ∧
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L) : ℂ))) 1 N
          (fun k => (f₂ k : ℂ)) ∧
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L) : ℂ))) 2 N
          (fun k => (fμ k : ℂ))) ∧
      (∀ g : ℕ, Z (2 * g) = fμ (2 * g) - ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1),
          f₁ p * f₂ (2 * g - p)) ∧
      ∀ (g : ℕ) (g₁ g₂ gμ : ℤ → ℂ),
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L : ℂ))) 1 (2 * g + 1) g₁ →
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L) : ℂ))) 1
          (2 * g + 1) g₂ →
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L *
            gueThermalProduct ev (fun _ : Fin 1 => β₂) ω (L - kMu μd L) : ℂ))) 2
          (2 * g) gμ →
        (Z (2 * g) : ℂ) = gμ (2 * g) -
          ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1), g₁ p * g₂ (2 * g - p) :=
  defect_genus_from_GUE (G₁ := fun ω L => gueThermalProduct ev (fun _ : Fin 1 => β₁) ω L)
    (G₂ := fun ω L => gueThermalProduct ev (fun _ : Fin 1 => β₂) ω L) hμd hc hφ hη hη6 hG₁ hG₂
    (hcov₂_of_JN_noLaw' hW hJN ev hev hpair hβ₂ hμd)
    (gueInputsRate_product_noLaw hW hJN hJN4 ev hev hpair hquad hβ₁ hβ₂ hμd hmean)
    hA₁ hA₂ hAμ hZ

end MellinAveraging.Audit.Quad

#print axioms MellinAveraging.Audit.Quad.hcov₂_of_JN_noLaw
#print axioms MellinAveraging.Audit.Quad.productCov_of_JN_noLaw
#print axioms MellinAveraging.Audit.Quad.hcov₂_of_JN_noLaw'
#print axioms MellinAveraging.Audit.Quad.productCov_of_JN_noLaw'
#print axioms MellinAveraging.Audit.Quad.defect_genus_from_GUE_of_JN_noLaw

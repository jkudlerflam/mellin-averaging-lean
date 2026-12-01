import Mathlib
import MellinAveraging.ZeroMode2
import MellinAveraging.Literature.RandomMatrix
import MellinAveraging.EdgeBounds.GUEBridge
import MellinAveraging.SAO.Weyl

/-!
# The zero mode, III: `WeylThermal` from the cited Weyl integration formula

`ZeroMode2.lean` uses the input `WeylThermal L K`: the GUE thermal product, computed with the
matrix model `GUE.gue`, is the integral of `∏_c ∑_b e^{t_c(x_b - s)}` against the eigenvalue
density.  Here it is derived from the literature black box `Literature.WeylGUEEigenvalueDensity`
(Weyl integration formula, stated for bounded symmetric test functions and the coordinate model
`gaussCoordLaw`/`gueMatrix`):

* `gueMatrix_eq`, `map_coordSel`, `map_gueMatrix`: the two GUE models agree in law,
  `gaussCoordLaw.map gueMatrix = GUE.gue`.
* `trace_exp_eq_sum_eigenvalues`: `Tr exp[t(A - s)] = ∑_b e^{t(λ_b - s)}` for Hermitian `A`
  (spectral theorem), and `sum_eq_of_isEigenvalueVector`: any eigenvalue vector in the sense of
  `Literature.IsEigenvalueVector` gives the same symmetric sums.
* `gueExpect_eq_integral`: the normalized expectation `gueExpect` is integration against
  `EdgeBounds.gueEigDensity`.
* `weylThermal_of_literature`: `WeylThermal N K` for `N ≥ 1`, by dominated convergence from the
  bounded truncations `min(f, n)` of the thermal test function.

The literature statement quantifies over *measurable* eigenvalue maps (`MeasurableEigenvalueMap`):
* `re_inner_toEuclideanLin_le`, `eigenvalues₀_le_add`: Weyl's inequality
  `λ_k(A) ≤ λ_k(A') + Σ_{ij}|A_ij - A'_ij|` for Hermitian matrices, from the Courant–Fischer
  comparison `SAO.eigenvalues_le_add`;
* `continuous_eigenvalues₀_gueMatrix`, `measurableEigenvalueMap`: the sorted eigenvalues of
  `gueMatrix w` are Lipschitz in `w`, hence measurable, and satisfy `IsEigenvalueVector`
  (`Matrix.IsHermitian.charpoly_eq`).
* `zeroMode_gaussian_weyl`: `|Π₀F_B - E_GUE F_B| ≤ C' u_L^K L^{-5/3}` assuming only the cited
  `Literature.WeylGUEEigenvalueDensity`.
-/

open Finset MeasureTheory Filter Topology Matrix ProbabilityTheory Polynomial
open scoped Nat

noncomputable section

namespace MellinAveraging.ZeroMode

open MellinAveraging.QuasiRandom MellinAveraging.PhaseWick MellinAveraging.GUE
  MellinAveraging.EdgeBounds MellinAveraging.Literature

/-! ## The two GUE models agree in law -/

/-- The coordinates of `GUECoord N` used by `gueMatrix`. -/
def coordSel (N : ℕ) : HIdx N → Fin N × Fin N × Fin 2
  | Sum.inl i => (i, i, 0)
  | Sum.inr (Sum.inl p) => (p.1.1, p.1.2, 0)
  | Sum.inr (Sum.inr p) => (p.1.1, p.1.2, 1)

theorem coordSel_injective (N : ℕ) : Function.Injective (coordSel N) := by
  rintro (i | p | p) (j | q | q) h <;> simp only [coordSel, Prod.mk.injEq] at h
  · rw [h.1]
  · exact absurd (h.1 ▸ h.2.1 ▸ q.2) (lt_irrefl _)
  · exact absurd h.2.2 (by decide)
  · exact absurd (h.1 ▸ h.2.1 ▸ p.2) (lt_irrefl _)
  · exact congrArg _ (congrArg _ (Subtype.ext (Prod.ext h.1 h.2.1)))
  · exact absurd h.2.2 (by decide)
  · exact absurd h.2.2 (by decide)
  · exact absurd h.2.2 (by decide)
  · exact congrArg _ (congrArg _ (Subtype.ext (Prod.ext h.1 h.2.1)))

/-- `gueMatrix w = hermOfCoords (w ∘ coordSel)`. -/
theorem gueMatrix_eq {N : ℕ} (w : GUECoord N) :
    gueMatrix w = hermOfCoords (fun k => w (coordSel N k)) := by
  ext i j
  simp only [gueMatrix, hermOfCoords, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, coordSel]
  · simp [coordSel]
  · simp [h, h.ne', not_lt.2 h.le, coordSel]

theorem measurable_coordSel (N : ℕ) :
    Measurable fun (w : GUECoord N) (k : HIdx N) => w (coordSel N k) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- Selecting distinct coordinates of an i.i.d. Gaussian vector gives an i.i.d. Gaussian
vector. -/
theorem map_coordSel (N : ℕ) :
    (gaussCoordLaw N).map (fun w k => w (coordSel N k)) =
      Measure.pi fun _ : HIdx N => gaussianReal 0 1 := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  set s' : Fin N × Fin N × Fin 2 → Set ℝ := fun x => {y | ∀ k, coordSel N k = x → y ∈ s k}
    with hs'
  have hs'm : ∀ x, MeasurableSet (s' x) := by
    intro x
    have : s' x = ⋂ k ∈ (univ.filter fun k => coordSel N k = x), s k := by
      ext y
      simp [hs']
    rw [this]
    exact Finset.measurableSet_biInter _ fun k _ => hs k
  have hpre : (fun (w : GUECoord N) (k : HIdx N) => w (coordSel N k)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ s' := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, hs', Set.mem_ofPred_eq]
    constructor
    · intro h x k hk
      rw [← hk]
      exact h k
    · intro h k
      exact h _ k rfl
  rw [Measure.map_apply (measurable_coordSel N) (MeasurableSet.univ_pi hs), hpre, gaussCoordLaw,
    Measure.pi_pi]
  -- reindex the product over the image of `coordSel`
  have hval : ∀ k, s' (coordSel N k) = s k := by
    intro k
    ext y
    simp only [hs', Set.mem_ofPred_eq]
    constructor
    · intro h
      exact h k rfl
    · intro h k' hk'
      rw [coordSel_injective N hk']
      exact h
  have hone : ∀ x ∉ (univ.image (coordSel N)), gaussianReal 0 1 (s' x) = 1 := by
    intro x hx
    have : s' x = Set.univ := by
      ext y
      simp only [hs', Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro k hk
      exact absurd (mem_image.2 ⟨k, mem_univ _, hk⟩) hx
    rw [this, measure_univ]
  rw [← prod_subset (subset_univ (univ.image (coordSel N))) (fun x _ hx => hone x hx),
    prod_image (fun a _ b _ h => coordSel_injective N h)]
  exact prod_congr rfl fun k _ => by rw [hval]

/-- **The two GUE models agree**: `gaussCoordLaw.map gueMatrix = GUE.gue`. -/
theorem map_gueMatrix (N : ℕ) : (gaussCoordLaw N).map gueMatrix = gue N := by
  have : (gueMatrix : GUECoord N → Matrix (Fin N) (Fin N) ℂ) =
      hermOfCoords ∘ fun w k => w (coordSel N k) := by
    funext w
    exact gueMatrix_eq w
  rw [this, ← Measure.map_map measurable_hermOfCoords (measurable_coordSel N), map_coordSel, gue]

/-! ## Traces of exponentials and eigenvalues -/

/-- **Spectral theorem for the thermal trace**: `Tr exp[t(A - s)] = ∑_b e^{t(λ_b - s)}` for a
Hermitian matrix `A` with eigenvalues `λ`. -/
theorem trace_exp_eq_sum_eigenvalues {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (t s : ℝ) :
    trace (NormedSpace.exp ((t : ℂ) • (A - (s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))) =
      ∑ b, ((Real.exp (t * (hA.eigenvalues b - s)) : ℝ) : ℂ) := by
  set U := hA.eigenvectorUnitary with hU
  set u : (Matrix (Fin N) (Fin N) ℂ)ˣ := Unitary.toUnits U with hu
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hinv : ((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
      star (U : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hu]
    rfl
  have hu' : (u : Matrix (Fin N) (Fin N) ℂ) = (U : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hu]
    rfl
  set D : Matrix (Fin N) (Fin N) ℂ := diagonal (fun b => ((t * (hA.eigenvalues b - s) : ℝ) : ℂ))
    with hD
  have hconj : (t : ℂ) • (A - (s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (u : Matrix (Fin N) (Fin N) ℂ) * D *
        ((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
    have h1 : (t : ℂ) • (A - (s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
        (U : Matrix (Fin N) (Fin N) ℂ) * ((t : ℂ) • (diagonal (RCLike.ofReal ∘ hA.eigenvalues) -
          (s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) * star (U : Matrix (Fin N) (Fin N) ℂ) := by
      conv_lhs => rw [hspec]
      have hUU : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
        Unitary.mul_star_self_of_mem U.2
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, mul_one,
        smul_mul_assoc, hUU]
    have hdiag : (t : ℂ) • (diagonal (RCLike.ofReal ∘ hA.eigenvalues) -
        (s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) = D := by
      rw [hD]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [h1, hinv, hu', hdiag]
  rw [hconj, Matrix.exp_units_conj, trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul,
    hD, Matrix.exp_diagonal, trace_diagonal]
  refine sum_congr rfl fun b _ => ?_
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- Eigenvalue vectors in the sense of `Literature.IsEigenvalueVector` have the same symmetric
sums as the eigenvalues. -/
theorem sum_eq_of_isEigenvalueVector {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {x : Fin N → ℝ} (hx : IsEigenvalueVector A x) (g : ℝ → ℝ) :
    ∑ b, g (x b) = ∑ b, g (hA.eigenvalues b) := by
  have h1 : A.charpoly.roots = Multiset.map (fun b => ((x b : ℝ) : ℂ)) univ.val := by
    rw [hx, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h2 := hA.roots_charpoly_eq_eigenvalues
  rw [h1] at h2
  have h3 := congrArg (Multiset.map Complex.re) h2
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h3
  have h4 := congrArg (fun m => (Multiset.map g m).sum) h3
  simp only [Multiset.map_map, Function.comp_def] at h4
  simpa [Finset.sum_eq_multiset_sum] using h4


/-! ## The normalized eigenvalue expectation -/

theorem gueWeight_eq (N : ℕ) (x : Fin N → ℝ) : gueWeight N x = gueNorm N * gueDensity N x := by
  have h := gueNorm_pos N
  have hsq : (∏ i : Fin N, ∏ j ∈ Ioi i, (x j - x i)) ^ 2 =
      ∏ i : Fin N, ∏ j ∈ Ioi i, (x j - x i) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (Finset.prod_pow _ _ _).symm
  rw [gueWeight, gueDensity, vandermondeProd, hsq]
  field_simp

/-- `gueExpect N f = ∫ f · p_N`. -/
theorem gueExpect_eq_integral (N : ℕ) (f : (Fin N → ℝ) → ℝ) :
    gueExpect N f = ∫ x, f x * gueEigDensity N x ∂(Measure.pi fun _ => volume) := by
  have h := gueNorm_pos N
  rw [gueExpect]
  simp_rw [gueWeight_eq]
  have e1 : (fun x => f x * (gueNorm N * gueDensity N x)) =
      fun x => gueNorm N * (f x * gueDensity N x) := by
    funext x
    ring
  rw [e1, integral_const_mul, integral_const_mul, integral_gueDensity, mul_one,
    mul_div_cancel_left₀ _ h.ne', gueDensity_eq_gueEigDensity]
  rfl

/-! ## The thermal test function -/

theorem norm_trace_exp_le {L : ℕ} (G : Matrix (Fin L) (Fin L) ℂ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    ‖trace (NormedSpace.exp ((t : ℂ) • (G - (s : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))))‖ ≤
      Real.exp (-(t * s)) * L * Real.exp (t * ((L : ℝ) * entrySum G)) := by
  have hb := NormedSpace.expSeries_div_hasSum_exp (t * ((L : ℝ) * entrySum G))
  rw [← Real.exp_eq_exp_ℝ] at hb
  have hb2 := hb.mul_left (Real.exp (-(t * s)) * L)
  rw [← (hasSum_trace_exp_shift G (t : ℂ) (s : ℂ)).tsum_eq]
  refine tsum_of_norm_bounded hb2 fun n => ?_
  rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht]
  have hexp : ‖Complex.exp (-((t : ℂ) * (s : ℂ)))‖ = Real.exp (-(t * s)) := by
    rw [show -((t : ℂ) * (s : ℂ)) = ((-(t * s) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  rw [hexp]
  have htr := norm_trace_pow_le G (entrySum_nonneg G) (fun i j => norm_entry_le_entrySum G i j) n
  calc Real.exp (-(t * s)) * (t ^ n / n.factorial) * ‖trace (G ^ n)‖
      ≤ Real.exp (-(t * s)) * (t ^ n / n.factorial) * (L * ((L : ℝ) * entrySum G) ^ n) :=
        mul_le_mul_of_nonneg_left htr (mul_nonneg (Real.exp_pos _).le
          (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)))
    _ = Real.exp (-(t * s)) * L * ((t * ((L : ℝ) * entrySum G)) ^ n / n.factorial) := by
        rw [mul_pow]
        ring

/-- A measurable eigenvalue map for `gueMatrix` exists (needed to apply the literature statement;
not available in Mathlib). -/
def MeasurableEigenvalueMap (N : ℕ) : Prop :=
  ∃ ev : GUECoord N → (Fin N → ℝ), Measurable ev ∧ ∀ w, IsEigenvalueVector (gueMatrix w) (ev w)

theorem isHermitian_gueMatrix {N : ℕ} (w : GUECoord N) : (gueMatrix w).IsHermitian := by
  rw [gueMatrix_eq]
  exact isHermitian_hermOfCoords _

theorem measurable_gueMatrix (N : ℕ) : Measurable (gueMatrix : GUECoord N → _) := by
  have : (gueMatrix : GUECoord N → Matrix (Fin N) (Fin N) ℂ) =
      hermOfCoords ∘ fun w k => w (coordSel N k) := by
    funext w
    exact gueMatrix_eq w
  rw [this]
  exact measurable_hermOfCoords.comp (measurable_coordSel N)

/-- **`WeylThermal` from the cited Weyl integration formula** (and a measurable eigenvalue map):
the GUE thermal product is the integral against the eigenvalue density. -/
theorem weylThermal_of_literature (hW : WeylGUEEigenvalueDensity) {N : ℕ} (hN : 1 ≤ N)
    (hev : MeasurableEigenvalueMap N) (K : ℕ) : WeylThermal N K := by
  intro t ht s
  obtain ⟨ev, hevm, hevv⟩ := hev
  set f : (Fin N → ℝ) → ℝ := fun x => ∏ c, ∑ b, Real.exp (t c * (x b - s)) with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x =>
    prod_nonneg fun c _ => sum_nonneg fun b _ => (Real.exp_pos _).le
  have hfcont : Continuous f := by
    rw [hf]
    fun_prop
  have hfsymm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x := by
    intro σ x
    simp only [hf, Function.comp_apply]
    refine prod_congr rfl fun c _ => ?_
    exact Equiv.sum_comp σ (fun b => Real.exp (t c * (x b - s)))
  -- the matrix side in terms of `f ∘ ev`
  have hpt : ∀ w, ∏ c, trace (NormedSpace.exp ((t c : ℂ) •
      (gueMatrix w - (s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))) = ((f (ev w) : ℝ) : ℂ) := by
    intro w
    rw [hf, Complex.ofReal_prod]
    refine prod_congr rfl fun c _ => ?_
    rw [trace_exp_eq_sum_eigenvalues (isHermitian_gueMatrix w), ← Complex.ofReal_sum]
    congr 1
    exact (sum_eq_of_isEigenvalueVector (isHermitian_gueMatrix w) (hevv w)
      (fun y => Real.exp (t c * (y - s)))).symm
  have hexpc : Continuous (fun X : Matrix (Fin N) (Fin N) ℂ => NormedSpace.exp X) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_continuous
  have hcontG : Continuous fun G : Matrix (Fin N) (Fin N) ℂ => ∏ c, trace (NormedSpace.exp
      ((t c : ℂ) • (G - (s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))) := by
    refine continuous_finsetProd _ fun c _ => ?_
    have hc : Continuous fun G : Matrix (Fin N) (Fin N) ℂ =>
        (t c : ℂ) • (G - (s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by fun_prop
    exact (hexpc.comp hc).matrix_trace
  have hmat : ∫ G, ∏ c, trace (NormedSpace.exp ((t c : ℂ) •
      (G - (s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))) ∂gue N =
      ((∫ w, f (ev w) ∂gaussCoordLaw N : ℝ) : ℂ) := by
    rw [← map_gueMatrix, integral_map (measurable_gueMatrix N).aemeasurable
      hcontG.aestronglyMeasurable]
    simp_rw [hpt]
    exact integral_complex_ofReal
  rw [hmat]
  congr 1
  -- integrability of `f ∘ ev` under the Gaussian coordinates
  have hdomG : ∀ w, f (ev w) ≤ (∏ c, (Real.exp (-(t c * s)) * N)) *
      Real.exp ((∑ c, t c) * N * entrySum (gueMatrix w)) := by
    intro w
    have h1 := congrArg norm (hpt w)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 _), norm_prod] at h1
    rw [← h1]
    calc ∏ c, ‖trace (NormedSpace.exp ((t c : ℂ) •
          (gueMatrix w - (s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))))‖
        ≤ ∏ c, (Real.exp (-(t c * s)) * N * Real.exp (t c * ((N : ℝ) * entrySum (gueMatrix w)))) :=
          prod_le_prod₀ (fun c _ => norm_nonneg _) fun c _ => norm_trace_exp_le _ (ht c) s
      _ = _ := by
          rw [prod_mul_distrib, ← Real.exp_sum, sum_mul, sum_mul]
          congr 2
          refine sum_congr rfl fun c _ => ?_
          ring
  have hintG : Integrable (fun w => f (ev w)) (gaussCoordLaw N) := by
    have h1 := integrable_exp_entrySum (L := N) ((∑ c, t c) * N)
      (mul_nonneg (sum_nonneg fun c _ => ht c) (Nat.cast_nonneg _))
    have hcE : Continuous fun G : Matrix (Fin N) (Fin N) ℂ =>
        Real.exp ((∑ c, t c) * N * entrySum G) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_entrySum)
    rw [← map_gueMatrix, integrable_map_measure hcE.aestronglyMeasurable
      (measurable_gueMatrix N).aemeasurable] at h1
    refine (h1.const_mul (∏ c, (Real.exp (-(t c * s)) * N))).mono'
      (hfcont.measurable.comp hevm).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
    exact hdomG w
  -- integrability of `f · p` on the eigenvalue side
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set σ : Fin K → ℝ := fun c => t c * (N : ℝ) ^ (-(1 / 6 : ℝ)) with hσ
  have hsplit : ∀ x, f x = (∏ c, Real.exp (t c * (2 * Real.sqrt N - s))) *
      ∏ c, edgeTrace N (σ c) x := by
    intro x
    rw [hf, ← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    rw [edgeTrace, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [edgeWeight, ← Real.exp_add]
    congr 1
    have h6 : (N : ℝ) ^ (-(1 / 6 : ℝ)) * (N : ℝ) ^ (1 / 6 : ℝ) = 1 := by
      rw [← Real.rpow_add hN0]
      norm_num
    simp only [hσ]
    linear_combination (t c * (x b - 2 * Real.sqrt N)) * h6.symm
  have hintP : Integrable (fun x => f x * gueEigDensity N x) (Measure.pi fun _ => volume) := by
    have hp := integrable_gueEigDensity N
    have hpow := fun c => integrable_gueEigDensity_mul_edgeTrace_pow N (σ c) K
    have hupper : Integrable (fun x => (∏ c, Real.exp (t c * (2 * Real.sqrt N - s))) *
        (gueEigDensity N x + ∑ c, gueEigDensity N x * edgeTrace N (σ c) x ^ K))
        (Measure.pi fun _ => volume) :=
      (hp.add (integrable_finsetSum _ fun c _ => hpow c)).const_mul _
    refine hupper.mono' (hfcont.measurable.mul
      (measurable_detDensity _ (gueψ_measurable N))).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hp0 := gueEigDensity_nonneg N x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 x) hp0), hsplit]
    have hC0 : 0 ≤ ∏ c, Real.exp (t c * (2 * Real.sqrt N - s)) :=
      prod_nonneg fun c _ => (Real.exp_pos _).le
    have hle := prod_le_one_add_sum_pow (fun c => edgeTrace N (σ c) x)
      (fun c => edgeTrace_nonneg N _ x)
    calc (∏ c, Real.exp (t c * (2 * Real.sqrt N - s))) * (∏ c, edgeTrace N (σ c) x) *
          gueEigDensity N x
        ≤ (∏ c, Real.exp (t c * (2 * Real.sqrt N - s))) * (1 + ∑ c, edgeTrace N (σ c) x ^ K) *
          gueEigDensity N x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC0) hp0
      _ = (∏ c, Real.exp (t c * (2 * Real.sqrt N - s))) *
          (gueEigDensity N x + ∑ c, gueEigDensity N x * edgeTrace N (σ c) x ^ K) := by
          have hms : (∑ c, gueEigDensity N x * edgeTrace N (σ c) x ^ K) =
              gueEigDensity N x * ∑ c, edgeTrace N (σ c) x ^ K := (Finset.mul_sum _ _ _).symm
          rw [hms]
          ring
  -- the truncations
  set fn : ℕ → (Fin N → ℝ) → ℝ := fun n x => min (f x) n with hfn
  have hlit : ∀ n : ℕ, ∫ w, fn n (ev w) ∂gaussCoordLaw N =
      ∫ x, fn n x * gueEigDensity N x ∂(Measure.pi fun _ => volume) := by
    intro n
    rw [← gueExpect_eq_integral]
    refine hW N hN (fn n) (hfcont.measurable.min measurable_const) ⟨n, fun x => ?_⟩
      (fun σ' x => by simp only [hfn, hfsymm]) ev hevm hevv
    rw [abs_of_nonneg (le_min (hf0 x) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  have hlimG : Tendsto (fun n : ℕ => ∫ w, fn n (ev w) ∂gaussCoordLaw N) atTop
      (𝓝 (∫ w, f (ev w) ∂gaussCoordLaw N)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => f (ev w))
      (fun n => ((hfcont.measurable.min measurable_const).comp hevm).aestronglyMeasurable)
      hintG (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf0 _) (Nat.cast_nonneg n))]
      exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈f (ev w)⌉₊] with n hn
      exact (min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))).symm
  have hlimP : Tendsto (fun n : ℕ => ∫ x, fn n x * gueEigDensity N x ∂(Measure.pi fun _ => volume))
      atTop (𝓝 (∫ x, f x * gueEigDensity N x ∂(Measure.pi fun _ => volume))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x * gueEigDensity N x)
      (fun n => ((hfcont.measurable.min measurable_const).mul
        (measurable_detDensity _ (gueψ_measurable N))).aestronglyMeasurable)
      hintP (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · have hp0 := gueEigDensity_nonneg N x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min (hf0 _) (Nat.cast_nonneg n)) hp0)]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hp0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈f x⌉₊] with n hn
      simp only [hfn]
      rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))]
  have hlim := tendsto_nhds_unique (hlimG.congr fun n => hlit n) hlimP
  rw [hlim]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hf]
  ring


/-- **§4.3, the zero mode is the GUE thermal moment up to `L^{-5/3}`, from the cited Weyl
formula**: for `β_c > 0`, assuming `Literature.WeylGUEEigenvalueDensity` and the existence of
measurable eigenvalue maps, there are `L₀`, `C'` with
`|Π₀F_B - E_GUE ∏_c Tr exp[t_c(G - 2√L)]| ≤ C' u_L^K L^{-5/3}` for `L ≥ L₀`. -/
theorem zeroMode_gaussian_literature {K : ℕ} (β : Fin K → ℝ) (hβ : ∀ c, 0 < β c)
    (hW : WeylGUEEigenvalueDensity) (hev : ∀ N : ℕ, 1 ≤ N → MeasurableEigenvalueMap N) :
    ∃ (L0 : ℕ) (C' : ℝ), ∀ L : ℕ, L0 ≤ L →
      ‖phaseThermal L (L ^ 3) (fun c => tcoef (β c) L) (2 * Real.sqrt L) -
        ∫ G, ∏ c, trace (NormedSpace.exp ((tcoef (β c) L : ℂ) •
          (G - ((2 * Real.sqrt L : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂gue L‖ ≤
        C' * Real.logb 2 L ^ (K : ℝ) * (L : ℝ) ^ (-(5 / 3 : ℝ)) :=
  zeroMode_gaussian_gue β hβ fun L hL => weylThermal_of_literature hW hL (hev L hL) K


/-! ## A measurable eigenvalue map (Weyl's inequality) -/

open scoped InnerProductSpace

/-- The quadratic forms of two matrices differ by at most `Σ_{ij} |A_ij - A'_ij| ‖x‖²`. -/
theorem re_inner_toEuclideanLin_le {N : ℕ} (A A' : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    RCLike.re ⟪x, Matrix.toEuclideanLin A x⟫_ℂ ≤
      RCLike.re ⟪x, Matrix.toEuclideanLin A' x⟫_ℂ + entrySum (A - A') * ‖x‖ ^ 2 := by
  have hsplit : Matrix.toEuclideanLin A x =
      Matrix.toEuclideanLin A' x + Matrix.toEuclideanLin (A - A') x := by
    rw [map_sub, LinearMap.sub_apply]
    abel
  rw [hsplit, inner_add_right, map_add]
  have hb : RCLike.re ⟪x, Matrix.toEuclideanLin (A - A') x⟫_ℂ ≤ entrySum (A - A') * ‖x‖ ^ 2 := by
    refine (RCLike.re_le_norm _).trans ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    simp only [dotProduct, mulVec, Pi.star_apply]
    have hx : ∀ i, ‖(WithLp.ofLp x) i‖ ≤ ‖x‖ := fun i => PiLp.norm_apply_le x i
    calc ‖∑ i, (∑ j, (A - A') i j * (WithLp.ofLp x) j) * star ((WithLp.ofLp x) i)‖
        ≤ ∑ i, ‖(∑ j, (A - A') i j * (WithLp.ofLp x) j) * star ((WithLp.ofLp x) i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖(A - A') i j‖ * ‖x‖ ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_star]
          refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
          rw [sum_mul]
          refine sum_le_sum fun j _ => ?_
          rw [norm_mul, sq, ← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)) (hx i)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = entrySum (A - A') * ‖x‖ ^ 2 := by
          rw [entrySum, sum_mul]
          exact sum_congr rfl fun i _ => (sum_mul _ _ _).symm
  linarith

/-- **Weyl's inequality**: `λ_k(A) ≤ λ_k(A') + Σ_{ij} |A_ij - A'_ij|` for Hermitian `A`, `A'`
(sorted eigenvalues; from `SAO.eigenvalues_le_add`, Courant–Fischer). -/
theorem eigenvalues₀_le_add {N : ℕ} {A A' : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) (k : Fin (Fintype.card (Fin N))) :
    hA.eigenvalues₀ k ≤ hA'.eigenvalues₀ k + entrySum (A - A') :=
  MellinAveraging.SAO.eigenvalues_le_add (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA') finrank_euclideanSpace
    (fun x => re_inner_toEuclideanLin_le A A' x) k

theorem entrySum_sub_comm {N : ℕ} (A A' : Matrix (Fin N) (Fin N) ℂ) :
    entrySum (A - A') = entrySum (A' - A) := by
  unfold entrySum
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]

theorem gueMatrix_sub {N : ℕ} (w w' : GUECoord N) :
    gueMatrix w - gueMatrix w' = gueMatrix (w - w') := by
  ext i j
  simp only [gueMatrix, Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply]
  split_ifs <;> push_cast <;> ring

theorem entrySum_gueMatrix_le {N : ℕ} (v : GUECoord N) :
    entrySum (gueMatrix v) ≤ ((N ^ 2 * Fintype.card (HIdx N) : ℕ) : ℝ) * ‖v‖ := by
  rw [gueMatrix_eq]
  refine (entrySum_hermOfCoords_le _).trans ?_
  have h1 : ∑ k : HIdx N, |v (coordSel N k)| ≤ ∑ _k : HIdx N, ‖v‖ :=
    sum_le_sum fun k _ => by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm v _
  rw [sum_const, card_univ, nsmul_eq_mul] at h1
  push_cast
  calc (N : ℝ) ^ 2 * ∑ k : HIdx N, |v (coordSel N k)|
      ≤ (N : ℝ) ^ 2 * ((Fintype.card (HIdx N) : ℝ) * ‖v‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- The sorted eigenvalues of `gueMatrix w` are Lipschitz, hence continuous, in `w`. -/
theorem continuous_eigenvalues₀_gueMatrix {N : ℕ} (k : Fin (Fintype.card (Fin N))) :
    Continuous fun w : GUECoord N => (isHermitian_gueMatrix w).eigenvalues₀ k := by
  refine (LipschitzWith.of_dist_le_mul
    (K := ((N ^ 2 * Fintype.card (HIdx N) : ℕ) : NNReal)) fun w w' => ?_).continuous
  rw [Real.dist_eq, NNReal.coe_natCast, dist_eq_norm]
  have e1 := eigenvalues₀_le_add (isHermitian_gueMatrix w) (isHermitian_gueMatrix w') k
  have e2 := eigenvalues₀_le_add (isHermitian_gueMatrix w') (isHermitian_gueMatrix w) k
  have hb := entrySum_gueMatrix_le (w - w')
  rw [← gueMatrix_sub] at hb
  rw [entrySum_sub_comm] at e2
  rw [abs_le]
  constructor <;> linarith

/-- **A measurable eigenvalue map exists**: the (sorted) eigenvalues of `gueMatrix w`. -/
theorem measurableEigenvalueMap (N : ℕ) : MeasurableEigenvalueMap N := by
  refine ⟨fun w => (isHermitian_gueMatrix w).eigenvalues, ?_, fun w => ?_⟩
  · refine measurable_pi_iff.2 fun b => ?_
    exact (continuous_eigenvalues₀_gueMatrix _).measurable
  · unfold IsEigenvalueVector
    rw [(isHermitian_gueMatrix w).charpoly_eq]
    rfl

/-- **§4.3, the zero mode is the GUE thermal moment up to `L^{-5/3}`**, assuming only the cited
Weyl integration formula `Literature.WeylGUEEigenvalueDensity`: for `β_c > 0` there are `L₀`,
`C'` with `|Π₀F_B - E_GUE ∏_c Tr exp[t_c(G - 2√L)]| ≤ C' u_L^K L^{-5/3}` for `L ≥ L₀`. -/
theorem zeroMode_gaussian_weyl {K : ℕ} (β : Fin K → ℝ) (hβ : ∀ c, 0 < β c)
    (hW : WeylGUEEigenvalueDensity) :
    ∃ (L0 : ℕ) (C' : ℝ), ∀ L : ℕ, L0 ≤ L →
      ‖phaseThermal L (L ^ 3) (fun c => tcoef (β c) L) (2 * Real.sqrt L) -
        ∫ G, ∏ c, trace (NormedSpace.exp ((tcoef (β c) L : ℂ) •
          (G - ((2 * Real.sqrt L : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂gue L‖ ≤
        C' * Real.logb 2 L ^ (K : ℝ) * (L : ℝ) ^ (-(5 / 3 : ℝ)) :=
  zeroMode_gaussian_literature β hβ hW fun N _ => measurableEigenvalueMap N

end MellinAveraging.ZeroMode

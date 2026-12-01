import Mathlib
import MellinAveraging.PlateauLindeberg.Spectral
import MellinAveraging.MatrixAnalysis.ThermalTrace
import MellinAveraging.ThermalMoments.Plateau

/-!
# Plateau-scale Lindeberg replacement: the GUE side

`PROOF.md` §4–5. At the plateau thermal coefficient `t_L = (β + iτu_L)(2/u_L)^{2/3} L^{1/6}`
(`plateauT`, eq:tL), shift `s = 2√L`:

* `integral_gue_sff`: the Weyl integration formula for the complex symmetric observable
  `F_t(G) = |Tr e^{t(G - s)}|² = |Σ_b e^{t(λ_b - s)}|²` (complex-temperature analogue of
  `ZeroMode.weylThermal_of_literature`): bounded truncations of the nonnegative symmetric test
  function, dominated by the real-temperature product `(Σ_b e^{Re t (λ_b - s)})²`.
* `gue_plateau_mean`: `E_GUE |Z_L(β + iτu_L)|² = airySFF β (τu_L) u_L + O(u_L^p L^{-2/3})`
  (from `ThermalMoments.gueThermalMoment_sub_airy_le` and `kernelMoment_airy_pair`).
* `gue_ttr_sq_le`: `E_GUE T_{Re t_L}² ≤ C u_L²` (eq:momentbound with two boundaries, from
  `ZeroMode.hGUE_of_weyl`).
-/

open Matrix MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace MellinAveraging.PlateauLindeberg

/-- the plateau thermal coefficient t_L = (β + iτu_L)(2/u_L)^{2/3} L^{1/6}, u_L = log₂ L (eq:tL) -/
def plateauT (β τ : ℝ) (L : ℕ) : ℂ :=
  ((β : ℂ) + ((τ * Real.logb 2 L : ℝ) : ℂ) * Complex.I) *
    (((2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 6 : ℝ) : ℝ) : ℂ)

/-- `Re t_L = β (2/u_L)^{2/3} L^{1/6}`, independent of `τ`. -/
theorem plateauT_re (β τ : ℝ) (L : ℕ) :
    (plateauT β τ L).re = β * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 6 : ℝ) := by
  simp only [plateauT, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.I_re, Complex.I_im, Complex.mul_im, mul_zero, sub_zero, add_zero,
    mul_one]
  ring

theorem plateauT_re_eq_tcoef (β τ : ℝ) (L : ℕ) : (plateauT β τ L).re = ZeroMode.tcoef β L := by
  rw [plateauT_re]
  rfl

theorem plateauT_re_nonneg {β : ℝ} (hβ : 0 ≤ β) (τ : ℝ) (L : ℕ) : 0 ≤ (plateauT β τ L).re := by
  rw [plateauT_re]
  have h1 : 0 ≤ (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (by norm_num) (EdgeBounds.logb_two_nonneg L)) _
  have h2 : 0 ≤ (L : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact mul_nonneg (mul_nonneg hβ h1) h2

/-- `t_L = b_L · (2/u_L)^{2/3} L^{1/6}` with `b_L = β + iτu_L` (`ThermalMoments.plateauTemp`). -/
theorem plateauT_eq (β τ : ℝ) (L : ℕ) :
    plateauT β τ L = ThermalMoments.plateauTemp β τ L *
      (((2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 6 : ℝ) : ℝ) : ℂ) := rfl

/-! ## Continuity and elementary bounds -/

variable {n : ℕ}

/-- `|Tr e^{t(H - s)}| ≤ T_{Re t}(H)` for Hermitian `H`. -/
theorem norm_ztr_le_ttr_of_isHermitian {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (t : ℂ)
    (s : ℝ) :
    ‖ztr t s H‖ ≤ ttr t.re s H := by
  rw [ztr_eq_sum_eigenvalues hH, ttr_eq_sum hH]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun b _ => ?_))
  rw [Complex.norm_exp]
  congr 1
  simp

/-- `T_b(G) ≤ e^{-bs} n e^{b n E(G)}` for every matrix `G` (no Hermiticity needed). -/
theorem ttr_le_exp_entrySum (G : Matrix (Fin n) (Fin n) ℂ) {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    ttr b s G ≤ Real.exp (-(b * s)) * n * Real.exp (b * ((n : ℝ) * ZeroMode.entrySum G)) :=
  (Complex.re_le_norm _).trans (ZeroMode.norm_trace_exp_le G hb s)

theorem abs_ttr_le_exp_entrySum (G : Matrix (Fin n) (Fin n) ℂ) {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    |ttr b s G| ≤ Real.exp (-(b * s)) * n * Real.exp (b * ((n : ℝ) * ZeroMode.entrySum G)) :=
  (Complex.abs_re_le_norm _).trans (ZeroMode.norm_trace_exp_le G hb s)

/-- `T_b(G)²` is GUE-integrable for `b ≥ 0`. -/
theorem integrable_ttr_sq (L : ℕ) {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    Integrable (fun G => ttr b s G ^ 2) (GUE.gue L) := by
  have hcont : Continuous fun G : Matrix (Fin L) (Fin L) ℂ => ttr b s G ^ 2 :=
    (continuous_ttr b s).pow 2
  refine ((ZeroMode.integrable_exp_entrySum (L := L) (2 * (b * L)) (by positivity)).const_mul
    ((Real.exp (-(b * s)) * L) ^ 2)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun G => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  calc |ttr b s G| ^ 2
      ≤ (Real.exp (-(b * s)) * L * Real.exp (b * ((L : ℝ) * ZeroMode.entrySum G))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_ttr_le_exp_entrySum G hb s) 2
    _ = (Real.exp (-(b * s)) * L) ^ 2 *
          Real.exp (2 * (b * L) * ZeroMode.entrySum G) := by
        rw [mul_pow, sq (Real.exp (b * _)), ← Real.exp_add]
        congr 2
        ring

/-- The GUE is supported on Hermitian matrices. -/
theorem ae_isHermitian_gue (L : ℕ) : ∀ᵐ G ∂GUE.gue L, G.IsHermitian := by
  rw [← ZeroMode.map_gueMatrix]
  have hcl : IsClosed {G : Matrix (Fin L) (Fin L) ℂ | G.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  exact (ae_map_iff (ZeroMode.measurable_gueMatrix L).aemeasurable hcl.measurableSet).2
    (ae_of_all _ fun w => ZeroMode.isHermitian_gueMatrix w)

/-! ## Weyl's formula for an integrable symmetric test function -/

/-- **Weyl's integration formula for unbounded test functions**: for a nonnegative, measurable,
symmetric `f` that is integrable on both sides, `E_GUE f(λ(G)) = ∫ f · p_N`. From the cited
`Literature.WeylGUEEigenvalueDensity` (bounded test functions) by dominated convergence of the
truncations `min(f, n)` (as in `ZeroMode.weylThermal_of_literature`). -/
theorem weyl_integral_eq_of_integrable (hW : Literature.WeylGUEEigenvalueDensity) {N : ℕ}
    (hN : 1 ≤ N) {ev : Literature.GUECoord N → (Fin N → ℝ)} (hevm : Measurable ev)
    (hevv : ∀ w, Literature.IsEigenvalueVector (Literature.gueMatrix w) (ev w))
    {f : (Fin N → ℝ) → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfsymm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    (hintG : Integrable (fun w => f (ev w)) (Literature.gaussCoordLaw N))
    (hintP : Integrable (fun x => f x * EdgeBounds.gueEigDensity N x)
      (Measure.pi fun _ => volume)) :
    ∫ w, f (ev w) ∂Literature.gaussCoordLaw N =
      ∫ x, f x * EdgeBounds.gueEigDensity N x ∂(Measure.pi fun _ => volume) := by
  set fn : ℕ → (Fin N → ℝ) → ℝ := fun n x => min (f x) n with hfn
  have hlit : ∀ n : ℕ, ∫ w, fn n (ev w) ∂Literature.gaussCoordLaw N =
      ∫ x, fn n x * EdgeBounds.gueEigDensity N x ∂(Measure.pi fun _ => volume) := by
    intro n
    rw [← ZeroMode.gueExpect_eq_integral]
    refine hW N hN (fn n) (hfm.min measurable_const) ⟨n, fun x => ?_⟩
      (fun σ' x => by simp only [hfn, hfsymm]) ev hevm hevv
    rw [abs_of_nonneg (le_min (hf0 x) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  have hlimG : Tendsto (fun n : ℕ => ∫ w, fn n (ev w) ∂Literature.gaussCoordLaw N) atTop
      (𝓝 (∫ w, f (ev w) ∂Literature.gaussCoordLaw N)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => f (ev w))
      (fun n => ((hfm.min measurable_const).comp hevm).aestronglyMeasurable)
      hintG (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf0 _) (Nat.cast_nonneg n))]
      exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈f (ev w)⌉₊] with n hn
      exact (min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))).symm
  have hlimP : Tendsto (fun n : ℕ => ∫ x, fn n x * EdgeBounds.gueEigDensity N x
      ∂(Measure.pi fun _ => volume)) atTop
      (𝓝 (∫ x, f x * EdgeBounds.gueEigDensity N x ∂(Measure.pi fun _ => volume))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x * EdgeBounds.gueEigDensity N x)
      (fun n => ((hfm.min measurable_const).mul
        (ThermalMoments.measurable_gueEigDensity N)).aestronglyMeasurable)
      hintP (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · have hp0 := EdgeBounds.gueEigDensity_nonneg N x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min (hf0 _) (Nat.cast_nonneg n)) hp0)]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hp0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈f x⌉₊] with n hn
      simp only [hfn]
      rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))]
  exact tendsto_nhds_unique (hlimG.congr fun n => hlit n) hlimP

/-! ## The complex-temperature thermal sum -/

/-- `g_t(x) = Σ_b e^{t(x_b - s)}`. -/
def eigSum {N : ℕ} (t : ℂ) (s : ℝ) (x : Fin N → ℝ) : ℂ :=
  ∑ b, Complex.exp (t * ((x b - s : ℝ) : ℂ))

theorem eigSum_conj {N : ℕ} (t : ℂ) (s : ℝ) (x : Fin N → ℝ) :
    ∑ b, Complex.exp (conj t * ((x b - s : ℝ) : ℂ)) = conj (eigSum t s x) := by
  unfold eigSum
  rw [map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem norm_eigSum_le {N : ℕ} (t : ℂ) (s : ℝ) (x : Fin N → ℝ) :
    ‖eigSum t s x‖ ≤ ∑ b, Real.exp (t.re * (x b - s)) := by
  unfold eigSum
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun b _ => ?_))
  rw [Complex.norm_exp]
  congr 1
  simp

theorem continuous_eigSum {N : ℕ} (t : ℂ) (s : ℝ) : Continuous (eigSum (N := N) t s) := by
  unfold eigSum
  fun_prop

theorem eigSum_comp_perm {N : ℕ} (t : ℂ) (s : ℝ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    eigSum t s (x ∘ σ) = eigSum t s x := by
  unfold eigSum
  exact Equiv.sum_comp σ (fun b => Complex.exp (t * ((x b - s : ℝ) : ℂ)))

/-- `F_t(H) = |Σ_b e^{t(λ_b - s)}|²` for Hermitian `H`. -/
theorem sff_eq_normSq {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (t : ℂ) (s : ℝ) :
    sff t s H = ((‖eigSum t s hH.eigenvalues‖ ^ 2 : ℝ) : ℂ) := by
  unfold sff
  rw [ztr_eq_sum_eigenvalues hH, ztr_eq_sum_eigenvalues hH, eigSum_conj]
  change eigSum t s hH.eigenvalues * conj (eigSum t s hH.eigenvalues) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The real-temperature domination `(Σ_b e^{Re t(x_b - s)})² = e^{2Re t(2√N - s)} T_σ(x)²`, with
`σ = Re t N^{-1/6}` in the edge normalization of `EdgeBounds.edgeTrace`. -/
theorem sum_exp_eq_edgeTrace {N : ℕ} (hN : 1 ≤ N) (a s : ℝ) (x : Fin N → ℝ) :
    ∑ b, Real.exp (a * (x b - s)) = Real.exp (a * (2 * Real.sqrt N - s)) *
      EdgeBounds.edgeTrace N (a * (N : ℝ) ^ (-(1 / 6 : ℝ))) x := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [EdgeBounds.edgeTrace, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [EdgeBounds.edgeWeight, ← Real.exp_add]
  congr 1
  have h6 : (N : ℝ) ^ (-(1 / 6 : ℝ)) * (N : ℝ) ^ (1 / 6 : ℝ) = 1 := by
    rw [← Real.rpow_add hN0]
    norm_num
  linear_combination (a * (x b - 2 * Real.sqrt N)) * h6.symm

/-- **Weyl's formula for the spectral form factor at complex temperature**, real form:
`E_GUE F_t(G) = ∫ |Σ_b e^{t(x_b - s)}|² p_L(x) dx`. -/
theorem integral_gue_sff_eq_ofReal (hW : Literature.WeylGUEEigenvalueDensity) {L : ℕ}
    (hL : 1 ≤ L) (t : ℂ) (ht : 0 ≤ t.re) (s : ℝ) :
    ∫ G, sff t s G ∂GUE.gue L = ((∫ x, ‖eigSum t s x‖ ^ 2 * EdgeBounds.gueEigDensity L x
      ∂(Measure.pi fun _ => volume) : ℝ) : ℂ) := by
  -- the measurable eigenvalue map
  set ev : Literature.GUECoord L → (Fin L → ℝ) :=
    fun w => (ZeroMode.isHermitian_gueMatrix w).eigenvalues with hev
  have hevm : Measurable ev := by
    refine measurable_pi_iff.2 fun b => ?_
    exact (ZeroMode.continuous_eigenvalues₀_gueMatrix _).measurable
  have hevv : ∀ w, Literature.IsEigenvalueVector (Literature.gueMatrix w) (ev w) := by
    intro w
    unfold Literature.IsEigenvalueVector
    rw [(ZeroMode.isHermitian_gueMatrix w).charpoly_eq]
    rfl
  set f : (Fin L → ℝ) → ℝ := fun x => ‖eigSum t s x‖ ^ 2 with hf
  have hfc : Continuous f := (continuous_eigSum t s).norm.pow 2
  have hf0 : ∀ x, 0 ≤ f x := fun x => sq_nonneg _
  -- the matrix side
  have hmat : ∫ G, sff t s G ∂GUE.gue L = ((∫ w, f (ev w) ∂Literature.gaussCoordLaw L : ℝ) : ℂ) := by
    rw [← ZeroMode.map_gueMatrix, integral_map (ZeroMode.measurable_gueMatrix L).aemeasurable
      (continuous_sff t s).aestronglyMeasurable, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    exact sff_eq_normSq (ZeroMode.isHermitian_gueMatrix w) t s
  rw [hmat]
  congr 1
  refine weyl_integral_eq_of_integrable hW hL hevm hevv hfc.measurable hf0
    (fun σ x => by simp only [hf, eigSum_comp_perm]) ?_ ?_
  · -- Gaussian side: `|g_t|² ≤ T_{Re t}²`
    have h1 := integrable_ttr_sq L ht s
    rw [← ZeroMode.map_gueMatrix] at h1
    have h2 := h1.comp_measurable (ZeroMode.measurable_gueMatrix L)
    refine h2.mono' (hfc.measurable.comp hevm).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    have hH := ZeroMode.isHermitian_gueMatrix w
    have hz : ztr t s (Literature.gueMatrix w) = eigSum t s (ev w) :=
      ztr_eq_sum_eigenvalues hH t s
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
    simp only [hf, Function.comp_apply]
    rw [← hz]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_ztr_le_ttr_of_isHermitian hH t s) 2
  · -- eigenvalue side: `|g_t|² p ≤ e^{2 Re t(2√L - s)} T_σ² p`
    set σ : ℝ := t.re * (L : ℝ) ^ (-(1 / 6 : ℝ)) with hσ
    have hup := (ZeroMode.integrable_gueEigDensity_mul_edgeTrace_pow L σ 2).const_mul
      (Real.exp (t.re * (2 * Real.sqrt L - s)) ^ 2)
    refine hup.mono' (hfc.measurable.mul
      (ThermalMoments.measurable_gueEigDensity L)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hp0 := EdgeBounds.gueEigDensity_nonneg L x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 x) hp0)]
    have hle : f x ≤ (Real.exp (t.re * (2 * Real.sqrt L - s)) *
        EdgeBounds.edgeTrace L σ x) ^ 2 := by
      rw [← sum_exp_eq_edgeTrace hL]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_eigSum_le t s x) 2
    calc f x * EdgeBounds.gueEigDensity L x
        ≤ (Real.exp (t.re * (2 * Real.sqrt L - s)) * EdgeBounds.edgeTrace L σ x) ^ 2 *
          EdgeBounds.gueEigDensity L x := mul_le_mul_of_nonneg_right hle hp0
      _ = _ := by ring

/-- **Weyl's formula for `F_t = |Tr e^{t(G - s)}|²`, `Re t ≥ 0`**:
`E_GUE F_t(G) = ∫ p_L(x) (Σ_b e^{t(x_b - s)})(Σ_b e^{t̄(x_b - s)}) dx`. -/
theorem integral_gue_sff (hW : Literature.WeylGUEEigenvalueDensity) {L : ℕ} (hL : 1 ≤ L)
    (t : ℂ) (ht : 0 ≤ t.re) (s : ℝ) :
    ∫ G, sff t s G ∂GUE.gue L = ∫ x : Fin L → ℝ, (EdgeBounds.gueEigDensity L x : ℂ) *
      ((∑ b, Complex.exp (t * ((x b - s : ℝ) : ℂ))) * ∑ b, Complex.exp (conj t * ((x b - s : ℝ) : ℂ)))
        ∂(Measure.pi fun _ => volume) := by
  rw [integral_gue_sff_eq_ofReal hW hL t ht s, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [eigSum_conj]
  change _ = _ * (eigSum t s x * conj (eigSum t s x))
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-! ## GUE → Airy at the plateau coefficient -/

/-- `E_GUE F_{t_L}(G)` is the two-point thermal moment `⟨Z_L(b_L) Z_L(b̄_L)⟩` at
`b_L = β + iτu_L` in the edge normalization of `ThermalMoments`. -/
theorem integral_gue_sff_plateauT (hW : Literature.WeylGUEEigenvalueDensity) {L : ℕ} (hL : 1 ≤ L)
    {β : ℝ} (hβ : 0 ≤ β) (τ : ℝ) :
    ∫ G, sff (plateauT β τ L) (2 * Real.sqrt L) G ∂GUE.gue L =
      ThermalMoments.gueThermalMoment L (fun a => ThermalMoments.paperTauC
        (![ThermalMoments.plateauTemp β τ L, conj (ThermalMoments.plateauTemp β τ L)] a)
        (Real.logb 2 L)) := by
  rw [integral_gue_sff hW hL _ (plateauT_re_nonneg hβ τ L)]
  unfold ThermalMoments.gueThermalMoment
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hconj : conj (plateauT β τ L) = conj (ThermalMoments.plateauTemp β τ L) *
      (((2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 6 : ℝ) : ℝ) : ℂ) := by
    rw [plateauT_eq, map_mul, Complex.conj_ofReal]
  congr 2
  · unfold ThermalMoments.thermalTrace ThermalMoments.paperTauC
    refine sum_congr rfl fun j _ => ?_
    rw [plateauT_eq]
    congr 1
    push_cast
    ring
  · unfold ThermalMoments.thermalTrace ThermalMoments.paperTauC
    refine sum_congr rfl fun j _ => ?_
    rw [hconj]
    congr 1
    push_cast
    ring

/-- **GUE → Airy at the plateau coefficient** (§5): `E_GUE |Z_L(β + iτu_L)|² =
airySFF β (τu_L) u_L + O(u_L^p L^{-2/3})` for all `L ≥ 2`. -/
theorem gue_plateau_mean (hO : Literature.OlverUniformEdge) (hW : Literature.WeylGUEEigenvalueDensity)
    {β τ : ℝ} (hβ : 0 < β) :
    ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 2 ≤ L →
      ‖∫ G, sff (plateauT β τ L) (2 * Real.sqrt L) G ∂GUE.gue L -
          (Airy.airySFF β (τ * Real.logb 2 L) (Real.logb 2 L) : ℂ)‖ ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨r₀, A, p, h⟩ := ThermalMoments.gueThermalMoment_sub_airy_le hO 2 hβ hβ.le
  set X : ℕ → ℝ := fun L => ‖∫ G, sff (plateauT β τ L) (2 * Real.sqrt L) G ∂GUE.gue L -
      (Airy.airySFF β (τ * Real.logb 2 L) (Real.logb 2 L) : ℂ)‖ with hX
  set Y : ℕ → ℝ := fun L => (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ)) with hY
  have hbig : ∀ L : ℕ, max r₀ 2 ≤ L → |X L| ≤ A * Y L := by
    intro L hL
    have hr₀ : r₀ ≤ L := le_trans (le_max_left _ _) hL
    have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hL
    have hL1 : 1 ≤ L := by omega
    have hu : 0 < Real.logb 2 L := by
      have := EdgeBounds.one_le_logb_two hL2; linarith
    set b := ThermalMoments.plateauTemp β τ L with hb
    have hmain := h L hr₀ hL2 ![b, conj b] fun a => by
      fin_cases a
      · simp [hb, ThermalMoments.plateauTemp_re]
      · simp [hb, ThermalMoments.plateauTemp_re]
    have hpair := ThermalMoments.kernelMoment_airy_pair hu (b₁ := b) (b₂ := conj b)
      (by rw [hb, ThermalMoments.plateauTemp_re]; exact hβ)
      (by rw [hb, ThermalMoments.conj_plateauTemp_re]; exact hβ)
    rw [hpair, ← integral_gue_sff_plateauT hW hL1 hβ.le τ,
      integral_gue_sff_eq_ofReal hW hL1 _ (plateauT_re_nonneg hβ.le τ L)] at hmain
    have hsff : Airy.airySFF β (τ * Real.logb 2 L) (Real.logb 2 L) =
        (Airy.airyPairMoment b (conj b) (Real.logb 2 L)).re := by
      rw [Airy.airySFF, hb, ThermalMoments.conj_plateauTemp]
      rfl
    simp only [hX, hY]
    rw [abs_of_nonneg (norm_nonneg _), hsff,
      integral_gue_sff_eq_ofReal hW hL1 _ (plateauT_re_nonneg hβ.le τ L)]
    set r : ℝ := ∫ x, ‖eigSum (plateauT β τ L) (2 * Real.sqrt L) x‖ ^ 2 *
      EdgeBounds.gueEigDensity L x ∂(Measure.pi fun _ => volume)
    set M := Airy.airyPairMoment b (conj b) (Real.logb 2 L)
    calc ‖(r : ℂ) - ((M.re : ℝ) : ℂ)‖ = |((r : ℂ) - M).re| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.sub_re,
            Complex.ofReal_re]
      _ ≤ ‖(r : ℂ) - M‖ := Complex.abs_re_le_norm _
      _ ≤ A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ)) := hmain
      _ = _ := by ring
  have hYpos : ∀ L : ℕ, 1 ≤ L → 0 < Y L := by
    intro L hL
    have : 0 ≤ Real.logb 2 L := EdgeBounds.logb_two_nonneg L
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    simp only [hY]
    positivity
  obtain ⟨A', hA'⟩ := ThermalMoments.absorb_finite hYpos hbig
  refine ⟨A', p, fun L hL => ?_⟩
  have := hA' L (by omega)
  simp only [hX, hY, abs_of_nonneg (norm_nonneg _)] at this
  calc _ ≤ A' * ((2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 / 3 : ℝ))) := this
    _ = _ := by ring

/-! ## The real-temperature second moment -/

/-- **eq:momentbound with two boundaries** (§4): `E_GUE T_{Re t_L}(G)² ≤ C u_L²` for `L ≥ L₀`,
with `T_{Re t_L}²` GUE-integrable. -/
theorem gue_ttr_sq_le (hW : Literature.WeylGUEEigenvalueDensity) {β : ℝ} (hβ : 0 < β) :
    ∃ L0 : ℕ, ∃ C : ℝ, ∀ L : ℕ, L0 ≤ L →
      Integrable (fun G => ttr (plateauT β 0 L).re (2 * Real.sqrt L) G ^ 2) (GUE.gue L) ∧
      ∫ G, ttr (plateauT β 0 L).re (2 * Real.sqrt L) G ^ 2 ∂GUE.gue L ≤ C * Real.logb 2 L ^ 2 := by
  obtain ⟨L0, C, hL04, hbd⟩ := ZeroMode.hGUE_of_weyl (K := 2) (fun _ => β) (fun _ => hβ)
    (fun L hL => ZeroMode.weylThermal_of_literature hW hL (ZeroMode.measurableEigenvalueMap L) 2)
  refine ⟨L0, C, fun L hL => ?_⟩
  rw [plateauT_re_eq_tcoef]
  have hb0 : 0 ≤ ZeroMode.tcoef β L := by
    rw [← plateauT_re_eq_tcoef β 0]
    exact plateauT_re_nonneg hβ.le 0 L
  refine ⟨integrable_ttr_sq L hb0 _, ?_⟩
  obtain ⟨-, hle⟩ := hbd L hL (fun _ => β) (fun _ => ⟨le_rfl, by linarith⟩)
  obtain ⟨-, heq⟩ := ZeroMode.gueThermal_eq_integral (L := L) (fun _ : Fin 2 => ZeroMode.tcoef β L)
    (fun _ => hb0) (2 * Real.sqrt L)
  have hint : ∫ G, ∏ c : Fin 2, trace (NormedSpace.exp (((fun _ : Fin 2 => ZeroMode.tcoef β L) c : ℂ) •
      (G - ((2 * Real.sqrt L : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂GUE.gue L =
      ((∫ G, ttr (ZeroMode.tcoef β L) (2 * Real.sqrt L) G ^ 2 ∂GUE.gue L : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ae_isHermitian_gue L] with G hG
    rw [Fin.prod_univ_two]
    change ztr (ZeroMode.tcoef β L : ℂ) (2 * Real.sqrt L) G *
      ztr (ZeroMode.tcoef β L : ℂ) (2 * Real.sqrt L) G = _
    rw [ztr_ofReal hG]
    push_cast
    ring
  have hreal : ZeroMode.gueThermal L (fun _ : Fin 2 => ZeroMode.tcoef β L) (2 * Real.sqrt L) =
      ∫ G, ttr (ZeroMode.tcoef β L) (2 * Real.sqrt L) G ^ 2 ∂GUE.gue L := by
    exact_mod_cast heq.trans hint
  rw [← hreal]
  calc _ ≤ C * Real.logb 2 L ^ ((2 : ℕ) : ℝ) := hle
    _ = _ := by rw [Real.rpow_natCast]

end MellinAveraging.PlateauLindeberg

import Mathlib
import MellinAveraging.ZeroMode
import MellinAveraging.PhaseWick.GUEWick
import MellinAveraging.EdgeBounds.Tail

/-!
# The zero mode, II: the GUE side and complex temperatures (§4.3, §5)

Continuation of `ZeroMode.lean`.

## The GUE side is the GUE expectation, and is `O(u_L^K)`
* `integral_gue_prod_trace_pow'`: `E_GUE ∏_c Tr G^{q_c} = gueMoment L q` for the matrix model
  `GUE.gue` (from `PhaseWick.integral_gue_traceWord`).
* `integrable_exp_entrySum`: Gaussian exponential moments of the entries.
* `hasSum_gueExp`, `gueThermal_eq_integral`: the Wick series `gueThermal` converges and equals
  `E_GUE ∏_c Tr exp[t_c(G - s)]` (dominated convergence; terms need not be pointwise positive).
* `WeylThermal` (**literature input**, Weyl integration formula): this expectation is the integral
  of `∏_c ∑_b e^{t_c(x_b - s)}` against the eigenvalue density `EdgeBounds.gueEigDensity`.
* `integral_prod_edgeTrace_le`: from `EdgeBounds.integral_gueEigDensity_mul_edgeTrace_pow_le`
  (eq:momentbound) and `∏_c Z_c ≤ 1 + ∑_c Z_c^K`.
* `hGUE_of_weyl`: the hypothesis `hGUE` of `zeroMode_gaussian`, with explicit `L₀`, `C`, `A = K`.
* `zeroMode_gaussian_gue`: `|Π₀F_B - E_GUE F_B| ≤ C' u_L^K L^{-5/3}` for `L ≥ L₀`, assuming only
  the Weyl integration formula.

## Complex temperatures
* `phaseThermalC`, `gueThermalC`, `hasSum_phaseThermalC`, `norm_phaseThermalC_sub_le`:
  termwise absolute values give
  `|Π₀F(t) - ⟨F⟩_GUE(t)| ≤ e^{s Σ_c (|t_c| - Re t_c)} (⟨F⟩_GUE(|t|) - Π₀F(|t|))`.
  At the plateau scale `t_L = (β + iτu_L)(2/u_L)^{2/3}L^{1/6}`, `s = 2√L`, the prefactor is
  `exp(Θ(τ u_L^{1/3} L^{2/3}))`, so this does **not** reach the plateau regime; the paper's
  Lindeberg replacement argument (text after eq:tL) is needed there and is not formalized.
-/

open Finset MeasureTheory Filter Topology Matrix ProbabilityTheory
open scoped Nat

noncomputable section

namespace MellinAveraging.ZeroMode

open MellinAveraging.QuasiRandom MellinAveraging.PhaseWick MellinAveraging.GUE
  MellinAveraging.EdgeBounds

variable {L : ℕ}

/-! ## The Wick moments are GUE expectations -/

/-- `E_GUE ∏_c Tr G^{q_c} = gueMoment L q` (empty blocks allowed). -/
theorem integral_gue_prod_trace_pow' {K : ℕ} (q : Fin K → ℕ) :
    ∫ G, ∏ c, trace (G ^ q c) ∂gue L = (gueMoment L q : ℂ) := by
  simp_rw [prod_trace_pow_eq_traceWord']
  rw [integral_const_mul, integral_gue_traceWord, gueMoment, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_natCast]

/-! ## Exponential moments of the GUE entries -/

/-- `∑_{i,j} |G_ij|`. -/
def entrySum (G : Matrix (Fin L) (Fin L) ℂ) : ℝ := ∑ i, ∑ j, ‖G i j‖

theorem entrySum_nonneg (G : Matrix (Fin L) (Fin L) ℂ) : 0 ≤ entrySum G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem norm_entry_le_entrySum (G : Matrix (Fin L) (Fin L) ℂ) (i j : Fin L) :
    ‖G i j‖ ≤ entrySum G := by
  unfold entrySum
  calc ‖G i j‖ ≤ ∑ j', ‖G i j'‖ :=
        single_le_sum (f := fun j' => ‖G i j'‖) (fun _ _ => norm_nonneg _) (mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖G i' j'‖ :=
        single_le_sum (f := fun i' => ∑ j', ‖G i' j'‖)
          (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i)

theorem continuous_entrySum : Continuous (entrySum (L := L)) := by
  unfold entrySum
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_apply i)).norm

theorem norm_gueCoef_le (a b : Fin L) (k : HIdx L) : ‖gueCoef a b k‖ ≤ 1 := by
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hs : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hinv : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
  rcases k with i | p | p
  · simp only [gueCoef]
    split_ifs <;> simp
  · simp only [gueCoef]
    split_ifs
    · rw [norm_inv, hs]
      exact hinv
    · simp
  · simp only [gueCoef]
    split_ifs
    · rw [norm_div, Complex.norm_I, hs, one_div]
      exact hinv
    · rw [norm_div, norm_neg, Complex.norm_I, hs, one_div]
      exact hinv
    · simp

theorem norm_hermOfCoords_le (x : HIdx L → ℝ) (a b : Fin L) :
    ‖hermOfCoords x a b‖ ≤ ∑ k, |x k| := by
  rw [hermOfCoords_eq_hermC, ← sum_gueCoef_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (norm_gueCoef_le a b k)

theorem entrySum_hermOfCoords_le (x : HIdx L → ℝ) :
    entrySum (hermOfCoords x) ≤ (L : ℝ) ^ 2 * ∑ k, |x k| := by
  unfold entrySum
  calc ∑ i, ∑ j, ‖hermOfCoords x i j‖ ≤ ∑ _i : Fin L, ∑ _j : Fin L, ∑ k, |x k| :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => norm_hermOfCoords_le x i j
    _ = (L : ℝ) ^ 2 * ∑ k, |x k| := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem integrable_exp_mul_abs_gaussian (b : ℝ) :
    Integrable (fun x : ℝ => Real.exp (b * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) b).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-b))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-b * x)]
  · rw [abs_of_nonpos hx, show b * -x = -b * x by ring]
    linarith [Real.exp_pos (b * x)]

/-- Gaussian exponential moments: `E_GUE e^{c Σ|G_ij|} < ∞`. -/
theorem integrable_exp_entrySum (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun G => Real.exp (c * entrySum G)) (gue L) := by
  have hcont : Continuous fun G : Matrix (Fin L) (Fin L) ℂ => Real.exp (c * entrySum G) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_entrySum)
  rw [gue, integrable_map_measure hcont.aestronglyMeasurable measurable_hermOfCoords.aemeasurable]
  have hprod : Integrable (fun x : HIdx L → ℝ => ∏ k, Real.exp (c * (L : ℝ) ^ 2 * |x k|))
      (Measure.pi fun _ => gaussianReal 0 1) :=
    Integrable.fintype_prod (f := fun _ (y : ℝ) => Real.exp (c * (L : ℝ) ^ 2 * |y|))
      (fun _ => integrable_exp_mul_abs_gaussian _)
  refine hprod.mono' (hcont.measurable.comp measurable_hermOfCoords).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, Real.exp_le_exp, ← mul_sum]
  have := entrySum_hermOfCoords_le x
  have h2 : c * entrySum (hermOfCoords x) ≤ c * ((L : ℝ) ^ 2 * ∑ k, |x k|) :=
    mul_le_mul_of_nonneg_left this hc
  linarith

/-! ## The Wick series is the GUE expectation -/

/-- **The GUE thermal product as a series**: for `t ≥ 0`,
`E_GUE ∏_c Tr exp[t_c(G - s)] = ∑_q wgt(q) gueMoment(q)`. -/
theorem hasSum_gueExp {K : ℕ} (t : Fin K → ℝ) (ht : ∀ c, 0 ≤ t c) (s : ℝ) :
    HasSum (fun q => ((wgt t s q * gueMoment L q : ℝ) : ℂ))
      (∫ G, ∏ c, trace (NormedSpace.exp ((t c : ℂ) •
        (G - (s : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂gue L) := by
  have hcoef0 : ∀ c (n : ℕ), 0 ≤ Real.exp (-(t c * s)) * (t c ^ n / n.factorial) := fun c n =>
    mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (ht c) n) (Nat.cast_nonneg _))
  -- the `G`-dependent dominating series
  set bnd : Matrix (Fin L) (Fin L) ℂ → Fin K → ℕ → ℝ := fun G c n =>
    Real.exp (-(t c * s)) * (t c ^ n / n.factorial) * (L * ((L : ℝ) * entrySum G) ^ n)
    with hbnd
  have hbnd0 : ∀ G c n, 0 ≤ bnd G c n := fun G c n =>
    mul_nonneg (hcoef0 c n) (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (entrySum_nonneg G)) n))
  have hbnd_sum : ∀ G c, HasSum (bnd G c)
      (Real.exp (-(t c * s)) * L * Real.exp (t c * ((L : ℝ) * entrySum G))) := by
    intro G c
    have h1 := NormedSpace.expSeries_div_hasSum_exp (t c * ((L : ℝ) * entrySum G))
    rw [← Real.exp_eq_exp_ℝ] at h1
    have h2 := h1.mul_left (Real.exp (-(t c * s)) * L)
    have heq : (fun n : ℕ => Real.exp (-(t c * s)) * L *
        ((t c * ((L : ℝ) * entrySum G)) ^ n / n.factorial)) = bnd G c := by
      funext n
      simp only [hbnd]
      rw [mul_pow]
      ring
    rw [heq] at h2
    exact h2
  -- products over the boundaries
  have hprodB : ∀ G, HasSum (fun q : Fin K → ℕ => ∏ c, bnd G c (q c))
      (∏ c, (Real.exp (-(t c * s)) * L * Real.exp (t c * ((L : ℝ) * entrySum G)))) := by
    intro G
    have h := (hasSum_prod_fin K (fun c n => ((bnd G c n : ℝ) : ℂ)) _
      (fun c => (Complex.hasSum_ofReal).2 (hbnd_sum G c))
      (fun c => (hbnd_sum G c).summable.congr fun n => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbnd0 G c n)])).1
    simp_rw [← Complex.ofReal_prod] at h
    exact (Complex.hasSum_ofReal).1 h
  have hnorm_a : ∀ (G : Matrix (Fin L) (Fin L) ℂ) c (n : ℕ),
      ‖Complex.exp (-((t c : ℂ) * s)) * ((t c : ℂ) ^ n / n.factorial) * trace (G ^ n)‖ ≤
        bnd G c n := by
    intro G c n
    simp only [hbnd]
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (ht c)]
    have hexp : ‖Complex.exp (-((t c : ℂ) * s))‖ = Real.exp (-(t c * s)) := by
      rw [show -((t c : ℂ) * s) = ((-(t c * s) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
    rw [hexp]
    exact mul_le_mul_of_nonneg_left (norm_trace_pow_le _ (entrySum_nonneg G)
      (fun i j => norm_entry_le_entrySum G i j) n) (hcoef0 c n)
  have hpt : ∀ G : Matrix (Fin L) (Fin L) ℂ, HasSum (fun q : Fin K → ℕ => ∏ c,
      (Complex.exp (-((t c : ℂ) * s)) * ((t c : ℂ) ^ (q c) / (q c).factorial) *
        trace (G ^ (q c))))
      (∏ c, trace (NormedSpace.exp ((t c : ℂ) •
        (G - (s : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))))) := by
    intro G
    refine (hasSum_prod_fin K (fun c n => Complex.exp (-((t c : ℂ) * s)) *
      ((t c : ℂ) ^ n / n.factorial) * trace (G ^ n)) _ (fun c => ?_) (fun c => ?_)).1
    · exact hasSum_trace_exp_shift G (t c) s
    · exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (hnorm_a G c)
        (hbnd_sum G c).summable
  have hcont : ∀ (c : Fin K) (n : ℕ), Continuous fun G : Matrix (Fin L) (Fin L) ℂ =>
      Complex.exp (-((t c : ℂ) * s)) * ((t c : ℂ) ^ n / n.factorial) * trace (G ^ n) :=
    fun c n => continuous_const.mul ((continuous_id.pow n).matrix_trace)
  -- integrability of the dominating function
  have htsum : ∀ G, ∑' q : Fin K → ℕ, ∏ c, bnd G c (q c) =
      (∏ c, (Real.exp (-(t c * s)) * L)) * Real.exp ((∑ c, t c) * L * entrySum G) := by
    intro G
    rw [(hprodB G).tsum_eq, prod_mul_distrib, ← Real.exp_sum, sum_mul, sum_mul]
    congr 2
    refine sum_congr rfl fun c _ => ?_
    ring
  have hint_b : Integrable (fun G => ∑' q : Fin K → ℕ, ∏ c, bnd G c (q c)) (gue L) := by
    simp_rw [htsum]
    exact (integrable_exp_entrySum _ (mul_nonneg (sum_nonneg fun c _ => ht c)
      (Nat.cast_nonneg _))).const_mul _
  have hint := hasSum_integral_of_dominated_convergence (μ := gue L)
    (F := fun (q : Fin K → ℕ) (G : Matrix (Fin L) (Fin L) ℂ) => ∏ c,
      (Complex.exp (-((t c : ℂ) * s)) * ((t c : ℂ) ^ (q c) / (q c).factorial) *
        trace (G ^ (q c))))
    (fun q G => ∏ c, bnd G c (q c))
    (fun q => (continuous_finsetProd _ fun c _ => hcont c (q c)).aestronglyMeasurable)
    (fun q => Eventually.of_forall fun G => by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun c _ => norm_nonneg _) (fun c _ => hnorm_a G c (q c)))
    (Eventually.of_forall fun G => (hprodB G).summable)
    hint_b
    (Eventually.of_forall hpt)
  have heq : ∀ q : Fin K → ℕ, ∫ G, ∏ c, (Complex.exp (-((t c : ℂ) * s)) *
      ((t c : ℂ) ^ (q c) / (q c).factorial) * trace (G ^ (q c))) ∂gue L =
      ((wgt t s q * gueMoment L q : ℝ) : ℂ) := by
    intro q
    have hsplit : ∀ G : Matrix (Fin L) (Fin L) ℂ, ∏ c, (Complex.exp (-((t c : ℂ) * s)) *
        ((t c : ℂ) ^ (q c) / (q c).factorial) * trace (G ^ (q c))) =
        ((wgt t s q : ℝ) : ℂ) * ∏ c, trace (G ^ q c) := by
      intro G
      rw [prod_mul_distrib, wgt, Complex.ofReal_prod]
      congr 1
      refine prod_congr rfl fun c _ => ?_
      push_cast
      try ring
    simp_rw [hsplit]
    rw [integral_const_mul, integral_gue_prod_trace_pow', Complex.ofReal_mul]
  simp_rw [heq] at hint
  exact hint

/-- **The Wick series `gueThermal` is the GUE expectation** (and converges). -/
theorem gueThermal_eq_integral {K : ℕ} (t : Fin K → ℝ) (ht : ∀ c, 0 ≤ t c) (s : ℝ) :
    Summable (fun q => wgt t s q * gueMoment L q) ∧
      ((gueThermal L t s : ℝ) : ℂ) = ∫ G, ∏ c, trace (NormedSpace.exp ((t c : ℂ) •
        (G - (s : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂gue L := by
  have h := hasSum_gueExp (L := L) t ht s
  have hre := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at hre
  refine ⟨hre.summable, ?_⟩
  have hR : HasSum (fun q => ((wgt t s q * gueMoment L q : ℝ) : ℂ))
      ((gueThermal L t s : ℝ) : ℂ) := (Complex.hasSum_ofReal).2 hre.summable.hasSum
  exact hR.unique h

/-! ## The eigenvalue side: Weyl's formula (input) and the edge moment bound -/

/-- **Weyl integration formula for the GUE thermal product** (literature input; Weyl / Mehta
Thm 3.3.1, see `Literature.WeylGUEEigenvalueDensity`): the expectation under the matrix model
`GUE.gue` of `∏_c Tr exp[t_c(G - s)] = ∏_c ∑_b e^{t_c(λ_b - s)}` is the integral against the
eigenvalue density `EdgeBounds.gueEigDensity`. -/
def WeylThermal (L K : ℕ) : Prop :=
  ∀ t : Fin K → ℝ, (∀ c, 0 ≤ t c) → ∀ s : ℝ,
    ∫ G, ∏ c, trace (NormedSpace.exp ((t c : ℂ) •
        (G - (s : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂gue L =
      ((∫ x, gueEigDensity L x * ∏ c, ∑ b, Real.exp (t c * (x b - s))
        ∂(Measure.pi fun _ => volume) : ℝ) : ℂ)

/-- `∏_c Z_c ≤ 1 + ∑_c Z_c^K` for `Z ≥ 0`. -/
theorem prod_le_one_add_sum_pow {K : ℕ} (Z : Fin K → ℝ) (hZ : ∀ c, 0 ≤ Z c) :
    ∏ c, Z c ≤ 1 + ∑ c, Z c ^ K := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  · obtain ⟨c0, -, hc0⟩ := Finset.exists_max_image univ Z (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩)
    have h1 : ∏ c, Z c ≤ ∏ _c : Fin K, Z c0 :=
      Finset.prod_le_prod₀ (fun c _ => hZ c) (fun c hc => hc0 c hc)
    rw [prod_const, card_univ, Fintype.card_fin] at h1
    have h2 : Z c0 ^ K ≤ ∑ c, Z c ^ K :=
      single_le_sum (f := fun c => Z c ^ K) (fun c _ => pow_nonneg (hZ c) K) (mem_univ c0)
    linarith

theorem integrable_gueEigDensity_mul_edgeTrace_pow (N : ℕ) (σ : ℝ) (q : ℕ) :
    Integrable (fun x => gueEigDensity N x * edgeTrace N σ x ^ q)
      (Measure.pi fun _ => volume) := by
  have hH : ∀ a b : Fin N, Integrable
      (fun X => gueψ N a X * gueψ N b X * momentWeight N σ 1 q X) :=
    fun a b => integrable_mul_momentWeight N σ 1 q a b
  have h := integrable_detDensity_mul_of_le (gueψ N) (gueψ_measurable N) (gueψ_integrable N)
    (momentWeight N σ 1 q) hH (fun x => edgeTrace N σ x ^ q / (q ! : ℝ))
    (((measurable_edgeTrace N σ).pow_const q).div_const _)
    (fun x => div_nonneg (pow_nonneg (edgeTrace_nonneg N σ x) q) (by positivity))
    (fun x => by
      have := pow_edgeTrace_le_prod N σ zero_le_one q x
      rw [one_pow, one_mul] at this
      rw [div_le_iff₀ (by positivity)]
      linarith)
  have h2 := h.const_mul (q ! : ℝ)
  refine h2.congr (ae_of_all _ fun x => ?_)
  simp only [gueEigDensity_eq]
  field_simp

/-- **Products of edge traces**: for `σ_0 ≤ σ_c ≤ 1`,
`E ∏_c Z_{σ_c} ≤ 1 + K · K! e^e e^{K(K³+3K)/4} (σ_0^{-3/2})^K`. -/
theorem integral_prod_edgeTrace_le {K : ℕ} (σ : Fin K → ℝ) (hσ1 : ∀ c, σ c ≤ 1) {σ0 : ℝ}
    (hσ0 : 0 < σ0) (hσ0c : ∀ c, σ0 ≤ σ c) :
    ∫ x, gueEigDensity L x * ∏ c, edgeTrace L (σ c) x ∂(Measure.pi fun _ => volume) ≤
      1 + K * ((K ! : ℝ) * Real.exp (Real.exp 1) * Real.exp (K * ((K : ℝ) ^ 3 / 4 + 3 * K / 4)) *
        (σ0 ^ (-(3 / 2 : ℝ))) ^ K) := by
  have hp := integrable_gueEigDensity L
  have hpow := fun c => integrable_gueEigDensity_mul_edgeTrace_pow L (σ c) K
  have hupper : Integrable (fun x => gueEigDensity L x * (1 + ∑ c, edgeTrace L (σ c) x ^ K))
      (Measure.pi fun _ => volume) := by
    have : (fun x => gueEigDensity L x * (1 + ∑ c, edgeTrace L (σ c) x ^ K)) =
        fun x => gueEigDensity L x + ∑ c, gueEigDensity L x * edgeTrace L (σ c) x ^ K := by
      funext x
      rw [mul_add, mul_one, mul_sum]
    rw [this]
    exact hp.add (integrable_finsetSum _ fun c _ => hpow c)
  have hle : ∫ x, gueEigDensity L x * ∏ c, edgeTrace L (σ c) x ∂(Measure.pi fun _ => volume) ≤
      ∫ x, gueEigDensity L x * (1 + ∑ c, edgeTrace L (σ c) x ^ K)
        ∂(Measure.pi fun _ => volume) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (gueEigDensity_nonneg L x)
      (prod_nonneg fun c _ => edgeTrace_nonneg L _ x)) hupper (ae_of_all _ fun x => ?_)
    exact mul_le_mul_of_nonneg_left (prod_le_one_add_sum_pow _ fun c => edgeTrace_nonneg L _ x)
      (gueEigDensity_nonneg L x)
  refine hle.trans ?_
  have hsplit : ∫ x, gueEigDensity L x * (1 + ∑ c, edgeTrace L (σ c) x ^ K)
      ∂(Measure.pi fun _ => volume) = 1 + ∑ c, ∫ x, gueEigDensity L x * edgeTrace L (σ c) x ^ K
        ∂(Measure.pi fun _ => volume) := by
    have : (fun x => gueEigDensity L x * (1 + ∑ c, edgeTrace L (σ c) x ^ K)) =
        fun x => gueEigDensity L x + ∑ c, gueEigDensity L x * edgeTrace L (σ c) x ^ K := by
      funext x
      rw [mul_add, mul_one, mul_sum]
    rw [this, integral_add hp (integrable_finsetSum _ fun c _ => hpow c),
      integral_finsetSum _ fun c _ => hpow c]
    congr 1
    have := integral_detDensity (μ := volume) (gueψ L) (gueψ_integrable L) (gueψ_orth L)
    simpa [gueEigDensity_eq] using this
  rw [hsplit]
  have hterm : ∀ c, ∫ x, gueEigDensity L x * edgeTrace L (σ c) x ^ K
      ∂(Measure.pi fun _ => volume) ≤ (K ! : ℝ) * Real.exp (Real.exp 1) *
        Real.exp (K * ((K : ℝ) ^ 3 / 4 + 3 * K / 4)) * (σ0 ^ (-(3 / 2 : ℝ))) ^ K := by
    intro c
    have hσc : 0 < σ c := hσ0.trans_le (hσ0c c)
    refine (integral_gueEigDensity_mul_edgeTrace_pow_le L hσc (hσ1 c) K).trans ?_
    have hr : σ c ^ (-(3 / 2 : ℝ)) ≤ σ0 ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hσ0 (hσ0c c) (by norm_num)
    have hr0 : 0 ≤ σ c ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hσc.le _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr K) (by positivity)
  have := sum_le_sum fun c (_ : c ∈ (univ : Finset (Fin K))) => hterm c
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith


theorem exists_pos_le_of_pos {K : ℕ} (β : Fin K → ℝ) (hβ : ∀ c, 0 < β c) :
    ∃ β0 : ℝ, 0 < β0 ∧ ∀ c, β0 ≤ β c := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    exact ⟨1, one_pos, fun c => c.elim0⟩
  · obtain ⟨c0, -, hc0⟩ := Finset.exists_min_image univ β (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩)
    exact ⟨β c0, hβ c0, fun c => hc0 c (mem_univ c)⟩

/-- **The GUE input `hGUE` of `zeroMode_gaussian`, discharged** from the Weyl integration formula
and the edge moment bound eq:momentbound (`EdgeBounds/Tail.lean`): for all temperatures
`β' ∈ [β, 3β]` (`β_c > 0`) and `L ≥ L₀`, the Wick series converges and
`⟨F_B⟩_GUE ≤ C u_L^K`. -/
theorem hGUE_of_weyl {K : ℕ} (β : Fin K → ℝ) (hβ : ∀ c, 0 < β c)
    (hW : ∀ L : ℕ, 1 ≤ L → WeylThermal L K) :
    ∃ (L0 : ℕ) (C : ℝ), 4 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → ∀ β' : Fin K → ℝ,
      (∀ c, β c ≤ β' c ∧ β' c ≤ 3 * β c) →
      Summable (fun q => wgt (fun c => tcoef (β' c) L) (2 * Real.sqrt L) q * gueMoment L q) ∧
        gueThermal L (fun c => tcoef (β' c) L) (2 * Real.sqrt L) ≤
          C * Real.logb 2 L ^ (K : ℝ) := by
  obtain ⟨β0, hβ0, hβ0c⟩ := exists_pos_le_of_pos β hβ
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ c, β c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact sum_nonneg fun c _ => (hβ c).le
  have hβB : ∀ c, β c ≤ B := fun c => by
    rw [hB]
    exact single_le_sum (f := β) (fun c _ => (hβ c).le) (mem_univ c)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (3 * B + 1) ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨Acst, hAcst⟩ : ∃ A : ℝ, A = (K ! : ℝ) * Real.exp (Real.exp 1) *
      Real.exp (K * ((K : ℝ) ^ 3 / 4 + 3 * K / 4)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ Acst := by rw [hAcst]; positivity
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = β0 ^ (-(3 / 2 : ℝ)) / 2 := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  refine ⟨max 4 (2 ^ ⌈2 * M⌉₊), 1 + K * (Acst * b ^ K), le_max_left _ _, ?_⟩
  intro L hL β' hβ'
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hL
  have hLn : 2 ^ ⌈2 * M⌉₊ ≤ L := (le_max_right _ _).trans hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.logb 2 L := ⟨_, rfl⟩
  have hu_ge : 2 * M ≤ u := by
    have h1 : ((⌈2 * M⌉₊ : ℕ) : ℝ) ≤ u := by
      rw [hu, Real.le_logb_iff_rpow_le (by norm_num) hL0, Real.rpow_natCast]
      exact_mod_cast hLn
    exact (Nat.le_ceil _).trans h1
  have hu2 : 2 ≤ u := by
    rw [hu, Real.le_logb_iff_rpow_le (by norm_num) hL0]
    norm_num
    exact_mod_cast hL4
  have hu0 : 0 < u := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (2 / u) ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyle : y ≤ (3 * B + 1)⁻¹ := by
    have h1 : 2 / u ≤ M⁻¹ := by
      rw [div_le_iff₀ hu0, inv_mul_eq_div, le_div_iff₀ hM0]
      linarith
    have h2 : (M⁻¹) ^ (2 / 3 : ℝ) = (3 * B + 1)⁻¹ := by
      rw [hM, ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
      exact Real.rpow_neg_one _
    rw [hy, ← h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hσ1 : ∀ c, β' c * y ≤ 1 := fun c => by
    have h1 : β' c ≤ 3 * B := (hβ' c).2.trans (by linarith [hβB c])
    have h2 : β' c * y ≤ 3 * B * (3 * B + 1)⁻¹ :=
      mul_le_mul h1 hyle hy0.le (by positivity)
    have h3 : 3 * B * (3 * B + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    linarith
  have hσ0c : ∀ c, β0 * y ≤ β' c * y := fun c =>
    mul_le_mul_of_nonneg_right ((hβ0c c).trans (hβ' c).1) hy0.le
  have hlogb : 2 ≤ Real.logb 2 (L : ℝ) := hu ▸ hu2
  have ht : ∀ c, 0 ≤ tcoef (β' c) L := fun c => by
    unfold tcoef
    exact mul_nonneg (mul_nonneg ((hβ c).le.trans (hβ' c).1) (by positivity)) (by positivity)
  obtain ⟨hsum, heq⟩ := gueThermal_eq_integral (L := L) (fun c => tcoef (β' c) L) ht
    (2 * Real.sqrt L)
  refine ⟨hsum, ?_⟩
  have hW' := hW L (by omega) (fun c => tcoef (β' c) L) ht (2 * Real.sqrt L)
  rw [← heq] at hW'
  have hval := Complex.ofReal_injective hW'
  have hedge : ∀ x : Fin L → ℝ, ∏ c, ∑ b, Real.exp (tcoef (β' c) L * (x b - 2 * Real.sqrt L)) =
      ∏ c, edgeTrace L (β' c * y) x := by
    intro x
    refine prod_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
    simp only [edgeWeight, tcoef, hy, hu]
  rw [hval]
  simp_rw [hedge]
  refine (integral_prod_edgeTrace_le (L := L) (fun c => β' c * y) hσ1 (mul_pos hβ0 hy0)
    hσ0c).trans ?_
  have hpow : (β0 * y) ^ (-(3 / 2 : ℝ)) = b * u := by
    rw [Real.mul_rpow hβ0.le hy0.le, hy, ← Real.rpow_mul (by positivity), hb]
    norm_num
    rw [Real.rpow_neg_one, inv_div]
    ring
  rw [hpow, ← hAcst, ← hu, Real.rpow_natCast, mul_pow]
  have hu1 : 1 ≤ u ^ K := one_le_pow₀ (by linarith)
  have hX : 0 ≤ (K : ℝ) * (Acst * b ^ K) := by positivity
  nlinarith

/-- **§4.3, the zero mode is the GUE thermal moment up to `L^{-5/3}`**, assuming only the Weyl
integration formula: for `β_c > 0` there are `L₀`, `C'` with
`|Π₀F_B - E_GUE ∏_c Tr exp[t_c(G - 2√L)]| ≤ C' u_L^K L^{-5/3}` for `L ≥ L₀`. -/
theorem zeroMode_gaussian_gue {K : ℕ} (β : Fin K → ℝ) (hβ : ∀ c, 0 < β c)
    (hW : ∀ L : ℕ, 1 ≤ L → WeylThermal L K) :
    ∃ (L0 : ℕ) (C' : ℝ), ∀ L : ℕ, L0 ≤ L →
      ‖phaseThermal L (L ^ 3) (fun c => tcoef (β c) L) (2 * Real.sqrt L) -
        ∫ G, ∏ c, trace (NormedSpace.exp ((tcoef (β c) L : ℂ) •
          (G - ((2 * Real.sqrt L : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂gue L‖ ≤
        C' * Real.logb 2 L ^ (K : ℝ) * (L : ℝ) ^ (-(5 / 3 : ℝ)) := by
  obtain ⟨L0, C, hL0, hG⟩ := hGUE_of_weyl β hβ hW
  refine ⟨L0, Real.exp (Real.exp 1) / 8 * (1 + 2 * ∑ c, β c) ^ 2 * C, fun L hL => ?_⟩
  have hlogb : 0 < Real.logb 2 (L : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < L))
  have ht : ∀ c, 0 ≤ tcoef (β c) L := fun c => by
    unfold tcoef
    exact mul_nonneg (mul_nonneg (hβ c).le (by positivity)) (by positivity)
  have h := (gueThermal_eq_integral (L := L) (fun c => tcoef (β c) L) ht (2 * Real.sqrt L)).2
  rw [← h]
  exact zeroMode_gaussian β (fun c => (hβ c).le) hL0 hG L hL

/-! ## Complex temperatures: the termwise bound -/

/-- The weight `∏_c e^{-t_c s} t_c^{q_c}/q_c!` for complex `t`. -/
def wgtC {K : ℕ} (t : Fin K → ℂ) (s : ℝ) (q : Fin K → ℕ) : ℂ :=
  ∏ c, (Complex.exp (-(t c * s)) * (t c ^ q c / (q c).factorial))

/-- The zero mode at complex temperatures. -/
def phaseThermalC (L P : ℕ) {K : ℕ} (t : Fin K → ℂ) (s : ℝ) : ℂ :=
  ∫ θ, ∏ c, trace (NormedSpace.exp (t c •
    (phaseMatrix P θ - (s : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂phaseAvg (MLab L P)

/-- The GUE thermal moment at complex temperatures (Wick series). -/
def gueThermalC (L : ℕ) {K : ℕ} (t : Fin K → ℂ) (s : ℝ) : ℂ :=
  ∑' q : Fin K → ℕ, wgtC t s q * gueMoment L q

theorem norm_wgtC {K : ℕ} (t : Fin K → ℂ) (s : ℝ) (q : Fin K → ℕ) :
    ‖wgtC t s q‖ = Real.exp (s * ∑ c, (‖t c‖ - (t c).re)) * wgt (fun c => ‖t c‖) s q := by
  unfold wgtC wgt
  rw [norm_prod, mul_sum, Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  rw [norm_mul, Complex.norm_exp, norm_div, norm_pow, Complex.norm_natCast]
  have hre : (-(t c * (s : ℂ))).re = -((t c).re * s) := by simp
  rw [hre]
  have : Real.exp (-((t c).re * s)) =
      Real.exp (s * (‖t c‖ - (t c).re)) * Real.exp (-(‖t c‖ * s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [this]
  ring

/-- `Π₀F(t)` as a sum of phase moments, for complex `t`. -/
theorem hasSum_phaseThermalC {P : ℕ} (hP : 0 < P) {K : ℕ} (t : Fin K → ℂ) (s : ℝ) :
    HasSum (fun q => wgtC t s q * (phaseMoment L P q : ℂ)) (phaseThermalC L P t s) := by
  have hm0 : 0 ≤ entryBound L P := entryBound_nonneg
  have hcoef0 : ∀ c (n : ℕ), 0 ≤ Real.exp (-((t c).re * s)) * (‖t c‖ ^ n / n.factorial) :=
    fun c n => mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (norm_nonneg _) n)
      (Nat.cast_nonneg _))
  have hbnd0 : ∀ c (n : ℕ), 0 ≤ Real.exp (-((t c).re * s)) * (‖t c‖ ^ n / n.factorial) *
      (L * ((L : ℝ) * entryBound L P) ^ n) := fun c n =>
    mul_nonneg (hcoef0 c n) (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hm0) n))
  have hbnd_sum : ∀ c, HasSum (fun n : ℕ => Real.exp (-((t c).re * s)) *
      (‖t c‖ ^ n / n.factorial) * (L * ((L : ℝ) * entryBound L P) ^ n))
      (Real.exp (-((t c).re * s)) * L * Real.exp (‖t c‖ * ((L : ℝ) * entryBound L P))) := by
    intro c
    have h1 := NormedSpace.expSeries_div_hasSum_exp (‖t c‖ * ((L : ℝ) * entryBound L P))
    rw [← Real.exp_eq_exp_ℝ] at h1
    have h2 := h1.mul_left (Real.exp (-((t c).re * s)) * L)
    have heq : (fun n : ℕ => Real.exp (-((t c).re * s)) * L *
        ((‖t c‖ * ((L : ℝ) * entryBound L P)) ^ n / n.factorial)) =
        fun n : ℕ => Real.exp (-((t c).re * s)) * (‖t c‖ ^ n / n.factorial) *
          (L * ((L : ℝ) * entryBound L P) ^ n) := by
      funext n
      rw [mul_pow]
      ring
    rw [heq] at h2
    exact h2
  have hbnd_norm : ∀ c, Summable fun n : ℕ => ‖Real.exp (-((t c).re * s)) *
      (‖t c‖ ^ n / n.factorial) * (L * ((L : ℝ) * entryBound L P) ^ n)‖ := fun c =>
    (hbnd_sum c).summable.congr fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbnd0 c n)]
  obtain ⟨-, hBn'⟩ := hasSum_prod_fin K
    (fun c n => ((Real.exp (-((t c).re * s)) * (‖t c‖ ^ n / n.factorial) *
      (L * ((L : ℝ) * entryBound L P) ^ n) : ℝ) : ℂ)) _
    (fun c => (Complex.hasSum_ofReal).2 (hbnd_sum c))
    (fun c => (hbnd_norm c).congr fun n => by rw [Complex.norm_real])
  have hBn : Summable fun q : Fin K → ℕ => ‖∏ c, (Real.exp (-((t c).re * s)) *
      (‖t c‖ ^ (q c) / (q c).factorial) * (L * ((L : ℝ) * entryBound L P) ^ (q c)))‖ :=
    hBn'.congr fun q => by
      rw [norm_prod, norm_prod]
      refine prod_congr rfl fun c _ => ?_
      rw [Complex.norm_real]
  have hnorm_a : ∀ (θ : MLab L P → ℝ) c (n : ℕ),
      ‖Complex.exp (-(t c * s)) * (t c ^ n / n.factorial) * trace (phaseMatrix P θ ^ n)‖ ≤
      Real.exp (-((t c).re * s)) * (‖t c‖ ^ n / n.factorial) *
        (L * ((L : ℝ) * entryBound L P) ^ n) := by
    intro θ c n
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_exp]
    have hre : (-(t c * (s : ℂ))).re = -((t c).re * s) := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left (norm_trace_pow_le _ hm0
      (fun i j => norm_phaseMatrix_le hP θ i j) n) (hcoef0 c n)
  have hpt : ∀ θ : MLab L P → ℝ, HasSum (fun q : Fin K → ℕ => ∏ c,
      (Complex.exp (-(t c * s)) * (t c ^ (q c) / (q c).factorial) *
        trace (phaseMatrix P θ ^ (q c))))
      (∏ c, trace (NormedSpace.exp (t c •
        (phaseMatrix P θ - (s : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))))) := by
    intro θ
    refine (hasSum_prod_fin K (fun c n => Complex.exp (-(t c * s)) *
      (t c ^ n / n.factorial) * trace (phaseMatrix P θ ^ n)) _ (fun c => ?_)
      (fun c => ?_)).1
    · exact hasSum_trace_exp_shift (phaseMatrix P θ) (t c) s
    · exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (hnorm_a θ c)
        (hbnd_sum c).summable
  have hcont : ∀ (c : Fin K) (n : ℕ), Continuous fun θ : MLab L P → ℝ =>
      Complex.exp (-(t c * s)) * (t c ^ n / n.factorial) *
        trace (phaseMatrix P θ ^ n) := fun c n =>
    continuous_const.mul ((continuous_phaseMatrix hP).pow n).matrix_trace
  have hint := hasSum_integral_of_dominated_convergence (μ := phaseAvg (MLab L P))
    (F := fun (q : Fin K → ℕ) (θ : MLab L P → ℝ) => ∏ c,
      (Complex.exp (-(t c * s)) * (t c ^ (q c) / (q c).factorial) *
        trace (phaseMatrix P θ ^ (q c))))
    (fun q _ => ∏ c, (Real.exp (-((t c).re * s)) * (‖t c‖ ^ (q c) / (q c).factorial) *
      (L * ((L : ℝ) * entryBound L P) ^ (q c))))
    (fun q => (continuous_finsetProd _ fun c _ => hcont c (q c)).aestronglyMeasurable)
    (fun q => Eventually.of_forall fun θ => by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun c _ => norm_nonneg _) (fun c _ => hnorm_a θ c (q c)))
    (Eventually.of_forall fun _ => hBn.of_norm)
    (integrable_const _)
    (Eventually.of_forall hpt)
  have heq : ∀ q : Fin K → ℕ, ∫ θ, ∏ c, (Complex.exp (-(t c * s)) *
      (t c ^ (q c) / (q c).factorial) * trace (phaseMatrix P θ ^ (q c)))
      ∂phaseAvg (MLab L P) = wgtC t s q * (phaseMoment L P q : ℂ) := by
    intro q
    have hsplit : ∀ θ : MLab L P → ℝ, ∏ c, (Complex.exp (-(t c * s)) *
        (t c ^ (q c) / (q c).factorial) * trace (phaseMatrix P θ ^ (q c))) =
        wgtC t s q * ∏ c, trace (phaseMatrix P θ ^ q c) := by
      intro θ
      rw [prod_mul_distrib, wgtC]
    simp_rw [hsplit]
    rw [integral_const_mul, integral_prod_trace_pow hP]
  simp_rw [heq] at hint
  exact hint

/-- **Complex temperatures, termwise bound**: with `E = e^{s Σ_c (|t_c| - Re t_c)}`,
`|Π₀F(t) - ⟨F⟩_GUE(t)| ≤ E · (⟨F⟩_GUE(|t|) - Π₀F(|t|))`, the right side being the
positive-temperature comparison at temperatures `|t_c|`. -/
theorem norm_phaseThermalC_sub_le {P : ℕ} (hP : 0 < P) {K : ℕ} (t : Fin K → ℂ) (s : ℝ)
    (hG : Summable fun q => wgt (fun c => ‖t c‖) s q * gueMoment L q) :
    Summable (fun q => wgtC t s q * (gueMoment L q : ℂ)) ∧
    ‖phaseThermalC L P t s - gueThermalC L t s‖ ≤
      Real.exp (s * ∑ c, (‖t c‖ - (t c).re)) *
        (gueThermal L (fun c => ‖t c‖) s - (phaseThermal L P (fun c => ‖t c‖) s).re) := by
  have hn : ∀ c, 0 ≤ ‖t c‖ := fun c => norm_nonneg _
  set E := Real.exp (s * ∑ c, (‖t c‖ - (t c).re)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hbnds := fun q : Fin K → ℕ => phaseMoment_bounds (L := L) hP q
  have hPt : Summable fun q => wgt (fun c => ‖t c‖) s q * phaseMoment L P q :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (wgt_nonneg hn s q) (hbnds q).1)
      (fun q => mul_le_mul_of_nonneg_left (hbnds q).2.1 (wgt_nonneg hn s q)) hG
  have hGC : Summable fun q => wgtC t s q * (gueMoment L q : ℂ) := by
    refine Summable.of_norm_bounded (hG.mul_left E) fun q => ?_
    rw [norm_mul, norm_wgtC, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (gueMoment_nonneg q)]
    exact le_of_eq (by ring)
  refine ⟨hGC, ?_⟩
  -- the zero mode at `|t|` is the real phase series
  have hZ := hasSum_phaseThermal (L := L) hP (fun c => ‖t c‖) hn s
  have hZ' : HasSum (fun q => ((wgt (fun c => ‖t c‖) s q * phaseMoment L P q : ℝ) : ℂ))
      ((∑' q, wgt (fun c => ‖t c‖) s q * phaseMoment L P q : ℝ) : ℂ) :=
    (Complex.hasSum_ofReal).2 hPt.hasSum
  have hre : (phaseThermal L P (fun c => ‖t c‖) s).re =
      ∑' q, wgt (fun c => ‖t c‖) s q * phaseMoment L P q := by
    rw [hZ.unique hZ', Complex.ofReal_re]
  have hdiff := (hasSum_phaseThermalC (L := L) hP t s).sub hGC.hasSum
  rw [gueThermalC, ← hdiff.tsum_eq, hre, gueThermal, ← hG.tsum_sub hPt]
  refine tsum_of_norm_bounded ((hG.sub hPt).hasSum.mul_left E) fun q => ?_
  rw [← mul_sub, norm_mul, norm_wgtC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith [(hbnds q).2.1])]
  have hw := wgt_nonneg hn s q
  calc E * wgt (fun c => ‖t c‖) s q * -(phaseMoment L P q - gueMoment L q)
      = E * (wgt (fun c => ‖t c‖) s q * gueMoment L q -
          wgt (fun c => ‖t c‖) s q * phaseMoment L P q) := by ring
    _ ≤ _ := le_rfl

end MellinAveraging.ZeroMode

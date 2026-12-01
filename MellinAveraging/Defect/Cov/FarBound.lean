import MellinAveraging.Defect.Cov.Identities

/-!
# The far-separation covariance of truncated statistics (two and four corners)

With one point per level, the covariance of products of truncated thermal traces is the
connected integral of `Cov.abs_integral_connected_le`. The envelope of a point at level `r` is
`envM r X = K_r(X,X) + r^{1/6} C_blk`: the diagonal entry is bounded by `K_r(X,X)` and every
off-diagonal block between levels `r < s` with `4 ≤ s - r ≤ 2r`, `s^{2/3} ≤ s - r` by
`(rs)^{1/12} C_blk s^{2/3}/(s-r) ≤ √(r^{1/6}C_blk) √(s^{1/6}C_blk) · s^{2/3}/(s-r)` (eq. (A.8),
`Cov.abs_minorKernelUpper_le_sup`). Hence:

* `abs_cov_two_trunc_le`: two corners `r < s`,
  `|Cov(∑f(λ), ∑g(λ'))| ≤ 2 β² (∫ f envM_r)(∫ g envM_s)` for any `β ≥ s^{2/3}/(s-r)`, `β ≤ 1`;
* `abs_cov_four_trunc_le`: four corners `r₁ < r₂ < r₃ < r₄`, groups `{r₃, r₄}` and `{r₁, r₂}`,
  within-group ratios `≤ 1`, cross-group ratios `≤ β ≤ 1`:
  `|Cov(S₄S₃, S₂S₁)| ≤ 24 β² ∏_a ∫ f_a envM_{r_a}`.
  Every surviving permutation crosses between the groups through at least two cross blocks.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open MellinAveraging.Literature MellinAveraging.Minors

noncomputable section

namespace MellinAveraging.Defect.Cov

/-! ## The one-point envelope -/

/-- The one-point envelope at level `r`. -/
def envM (r : ℕ) (X : ℝ) : ℝ := Hermite.gueKernel r X X + (r : ℝ) ^ (1 / 6 : ℝ) * blkC

lemma envM_nonneg (r : ℕ) (X : ℝ) : 0 ≤ envM r X := by
  unfold envM
  have := diagEnv_nonneg r X
  have := blkC_pos
  unfold diagEnv at *
  positivity

lemma measurable_envM (r : ℕ) : Measurable (envM r) :=
  (measurable_diagEnv r).add_const _

lemma gueKernel_diag_le_envM (r : ℕ) (X : ℝ) : |Hermite.gueKernel r X X| ≤ envM r X := by
  have h0 : 0 ≤ Hermite.gueKernel r X X := diagEnv_nonneg r X
  rw [abs_of_nonneg h0]
  unfold envM
  have := blkC_pos
  have : 0 ≤ (r : ℝ) ^ (1 / 6 : ℝ) * blkC := by positivity
  linarith

lemma sqrt_const_le_sqrt_envM (r : ℕ) (X : ℝ) :
    √((r : ℝ) ^ (1 / 6 : ℝ) * blkC) ≤ √(envM r X) := by
  apply Real.sqrt_le_sqrt
  unfold envM
  have := diagEnv_nonneg r X
  unfold diagEnv at this
  linarith

lemma sqrt_mul_sqrt_const (r s : ℕ) :
    √((r : ℝ) ^ (1 / 6 : ℝ) * blkC) * √((s : ℝ) ^ (1 / 6 : ℝ) * blkC)
      = ((r : ℝ) * s) ^ (1 / 12 : ℝ) * blkC := by
  have hC := blkC_pos
  rw [← Real.sqrt_mul (by positivity)]
  have e : (r : ℝ) ^ (1 / 6 : ℝ) * blkC * ((s : ℝ) ^ (1 / 6 : ℝ) * blkC)
      = (((r : ℝ) * s) ^ (1 / 12 : ℝ) * blkC) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (((r : ℝ) * s) ^ (1 / 12 : ℝ)), ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    norm_num
    ring
  rw [e, Real.sqrt_sq (by positivity)]

/-- **Pair bound.** For levels `r < s` with `1 ≤ r`, `4 ≤ s - r ≤ 2r`, `s^{2/3} ≤ s - r` and
`s^{2/3}/(s-r) ≤ β`, both off-diagonal blocks are bounded by `β √envM √envM`. -/
lemma pair_bound {r s : ℕ} (hr : 1 ≤ r) (h4 : r + 4 ≤ s) (h3 : s ≤ 3 * r)
    (hs : (s : ℝ) ^ ((2 : ℝ) / 3) ≤ ((s - r : ℕ) : ℝ)) {β : ℝ}
    (hβ : (s : ℝ) ^ ((2 : ℝ) / 3) / ((s - r : ℕ) : ℝ) ≤ β) (X Y : ℝ) :
    |levelKernel r s X Y| ≤ β * (√(envM r X) * √(envM s Y)) ∧
      |levelKernel s r Y X| ≤ β * (√(envM s Y) * √(envM r X)) := by
  obtain ⟨g, rfl⟩ : ∃ g, s = r + g := ⟨s - r, by omega⟩
  have hg : r + g - r = g := by omega
  rw [hg] at hs hβ
  have hg4 : 4 ≤ g := by omega
  have hg2 : g ≤ 2 * r := by omega
  have hC := blkC_pos
  have hcast : ((r : ℝ) * ((r : ℝ) + g)) = ((r : ℝ) * ((r + g : ℕ) : ℝ)) := by push_cast; ring
  have hbase : ((r : ℝ) * ((r : ℝ) + g)) ^ (1 / 12 : ℝ) *
      (blkC * (((r + g : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / g))
      ≤ β * (√(envM r X) * √(envM (r + g) Y)) := by
    rw [hcast]
    have h1 : blkC * (((r + g : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / g) ≤ blkC * β :=
      mul_le_mul_of_nonneg_left hβ hC.le
    have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
    calc ((r : ℝ) * ((r + g : ℕ) : ℝ)) ^ (1 / 12 : ℝ) *
          (blkC * (((r + g : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / g))
        ≤ ((r : ℝ) * ((r + g : ℕ) : ℝ)) ^ (1 / 12 : ℝ) * (blkC * β) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = β * (((r : ℝ) * ((r + g : ℕ) : ℝ)) ^ (1 / 12 : ℝ) * blkC) := by ring
      _ = β * (√((r : ℝ) ^ (1 / 6 : ℝ) * blkC) * √(((r + g : ℕ) : ℝ) ^ (1 / 6 : ℝ) * blkC)) := by
          rw [sqrt_mul_sqrt_const]
      _ ≤ β * (√(envM r X) * √(envM (r + g) Y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (sqrt_const_le_sqrt_envM r X)
            (sqrt_const_le_sqrt_envM (r + g) Y) (by positivity) (by positivity)) hβ0
  refine ⟨?_, ?_⟩
  · rw [levelKernel_of_lt (by omega)]
    exact (abs_minorKernelUpper_le_sup hr (by omega) hg2 hs X Y).trans hbase
  · rw [levelKernel_of_gt (by omega)]
    refine (abs_minorKernelLower_le_sup hr hg4 hg2 X Y).trans ?_
    rw [mul_comm (√(envM (r + g) Y))]
    exact hbase

/-! ## Two corners -/

section Array

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma memLp_sum_of_bddNonneg [IsFiniteMeasure P] {r : ℕ} {lam : Ω → Fin r → ℝ}
    (hlam : Measurable lam) {f : ℝ → ℝ} (hf : BddNonneg f) :
    MemLp (fun ω => ∑ i, f (lam ω i)) 2 P := by
  obtain ⟨hm, h0, C, hC⟩ := hf
  refine MemLp.of_bound (Finset.measurable_sum _ fun i _ =>
    hm.comp ((measurable_pi_apply i).comp hlam)).aestronglyMeasurable (r * C)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun i _ => h0 _)]
  calc ∑ i, f (lam ω i) ≤ ∑ _i : Fin r, C := sum_le_sum fun i _ => hC _
    _ = r * C := by simp

lemma integral_fin_one_mul_envM (f : ℝ → ℝ) (r : ℕ) :
    ∫ x : Fin 1 → ℝ, |f (x 0)| * ∏ _i : Fin 1, envM r (x 0) = ∫ t, |f t| * envM r t := by
  simp only [Fin.prod_univ_one]
  exact integral_fin_one (fun t => |f t| * envM r t)

/-- **Far covariance of two truncated statistics.** -/
theorem abs_cov_two_trunc_le [IsProbabilityMeasure P] (hJN : JohanssonNordenstamGUEMinors)
    {r s : ℕ} (hr : 1 ≤ r) (h4 : r + 4 ≤ s) (h3 : s ≤ 3 * r)
    (hs : (s : ℝ) ^ ((2 : ℝ) / 3) ≤ ((s - r : ℕ) : ℝ)) {β : ℝ}
    (hβ : (s : ℝ) ^ ((2 : ℝ) / 3) / ((s - r : ℕ) : ℝ) ≤ β) (hβ1 : β ≤ 1)
    {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin s → ℝ} (hlam : Measurable lam)
    (hlam' : Measurable lam') (hpair : CornerPairLaw P (by omega) lam lam') {f g : ℝ → ℝ}
    (hf : BddNonneg f) (hg : BddNonneg g) (hfI : Integrable (fun t => f t * envM r t))
    (hgI : Integrable (fun t => g t * envM s t)) :
    |cov[fun ω => ∑ i, f (lam ω i), fun ω => ∑ j, g (lam' ω j); P]|
      ≤ 2 * β ^ 2 * ((∫ t, f t * envM r t) * ∫ t, g t * envM s t) := by
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have hrs : r + 2 ≤ s := by omega
  rw [covariance_eq_sub (memLp_sum_of_bddNonneg hlam hf) (memLp_sum_of_bddNonneg hlam' hg)]
  have e2 := expect_two_eq hJN hr hrs hlam hlam' hpair hf hg
  have e1 := expect_one_eq_fst hJN hr hrs hlam hlam' hpair hf
  have e1' := expect_one_eq_snd hJN hr hrs hlam hlam' hpair hg
  simp only [Pi.mul_apply]
  rw [e2, e1, e1']
  -- the connected integral
  have habs : ∀ (h : ℝ → ℝ), BddNonneg h → ∀ t, |h t| = h t := fun h hh t => abs_of_nonneg (hh.2.1 t)
  have hP := pair_bound hr h4 h3 hs hβ
  have hP1 := pair_bound hr h4 h3 hs (β := 1)
    (le_trans hβ hβ1)
  obtain ⟨hI, -, -, hbd⟩ := abs_integral_connected_le (μ := (volume : Measure (Fin 1 → ℝ)))
    (ν := (volume : Measure (Fin 1 → ℝ)))
    (fun x => Matrix.of fun a b : Fin 1 => Hermite.gueKernel r (x a) (x b))
    (fun x y => Matrix.of fun a b : Fin 1 => minorKernelUpper r s (x a) (y b))
    (fun y x => Matrix.of fun a b : Fin 1 => minorKernelLower r s (y a) (x b))
    (fun y => Matrix.of fun a b : Fin 1 => Hermite.gueKernel s (y a) (y b))
    (fun x => f (x 0)) (fun y => g (y 0)) (fun x _ => envM r (x 0)) (fun y _ => envM s (y 0))
    hβ0 hβ1 hβ0 hβ1 (fun x _ => envM_nonneg _ _) (fun y _ => envM_nonneg _ _)
    (fun x a b => by
      simp only [of_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
      rw [Real.mul_self_sqrt (envM_nonneg _ _)]; exact gueKernel_diag_le_envM _ _)
    (fun x y a b => by
      simp only [of_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
      have := (hP (x 0) (y 0)).1
      rwa [levelKernel_of_lt (by omega)] at this)
    (fun y x a b => by
      simp only [of_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
      have := (hP (x 0) (y 0)).2
      rwa [levelKernel_of_gt (by omega)] at this)
    (fun y a b => by
      simp only [of_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
      rw [Real.mul_self_sqrt (envM_nonneg _ _)]; exact gueKernel_diag_le_envM _ _)
    (hf.1.comp (measurable_pi_apply 0)) (hg.1.comp (measurable_pi_apply 0))
    (by
      simp only [Matrix.det_unique, of_apply]
      exact measurable_kernel_comp (measurable_gueKernel r) (measurable_pi_apply _)
        (measurable_pi_apply _))
    (by
      simp only [Matrix.det_unique, of_apply]
      exact measurable_kernel_comp (measurable_gueKernel s) (measurable_pi_apply _)
        (measurable_pi_apply _))
    (by
      have := measurable_multiLevelMat_det (P := (Fin 1 → ℝ) × (Fin 1 → ℝ))
        (Sum.elim (fun _ : Fin 1 => r) (fun _ : Fin 1 => s))
        (fun i j => by rcases i with i | i <;> rcases j with j | j <;> simp <;> omega)
        (fun q => Sum.elim q.1 q.2) (fun i => by
          rcases i with i | i
          · exact (measurable_pi_apply i).comp measurable_fst
          · exact (measurable_pi_apply i).comp measurable_snd)
      convert this using 2 with q
      rw [multiLevelMat_two (by omega)]
      rfl)
    (by
      simp only [Fin.prod_univ_one]
      exact integrable_fin_one (g := fun t => |f t| * envM r t)
        (hfI.congr (ae_of_all _ fun t => by show f t * envM r t = |f t| * envM r t; rw [habs f hf])))
    (by
      simp only [Fin.prod_univ_one]
      exact integrable_fin_one (g := fun t => |g t| * envM s t)
        (hgI.congr (ae_of_all _ fun t => by show g t * envM s t = |g t| * envM s t; rw [habs g hg])))
  have hcard : (Fintype.card (Fin 1 ⊕ Fin 1)).factorial = 2 := by simp
  rw [hcard] at hbd
  beta_reduce at hbd
  have eI1 : ∫ x : Fin 1 → ℝ, |f (x 0)| * ∏ _i : Fin 1, envM r (x 0) = ∫ t, f t * envM r t :=
    (integral_fin_one_mul_envM f r).trans (by simp_rw [habs f hf])
  have eI2 : ∫ y : Fin 1 → ℝ, |g (y 0)| * ∏ _i : Fin 1, envM s (y 0) = ∫ t, g t * envM s t :=
    (integral_fin_one_mul_envM g s).trans (by simp_rw [habs g hg])
  rw [eI1, eI2] at hbd
  have eq1 : (∫ x : Fin 1 → ℝ, f (x 0) * Hermite.gueKernel r (x 0) (x 0))
      = ∫ x : Fin 1 → ℝ, f (x 0) * (Matrix.of fun a b : Fin 1 => Hermite.gueKernel r (x a) (x b)).det := by
    congr 1; funext x; rw [Matrix.det_unique]; rfl
  have eq2 : (∫ x : Fin 1 → ℝ, g (x 0) * Hermite.gueKernel s (x 0) (x 0))
      = ∫ x : Fin 1 → ℝ, g (x 0) * (Matrix.of fun a b : Fin 1 => Hermite.gueKernel s (x a) (x b)).det := by
    congr 1; funext x; rw [Matrix.det_unique]; rfl
  rw [eq1, eq2, Measure.volume_eq_prod]
  refine hbd.trans (le_of_eq ?_)
  push_cast; ring


/-! ## Four corners -/

/-- The conditions of `pair_bound` for levels `r < s` with ratio bound `β`. -/
def PairOK (r s : ℕ) (β : ℝ) : Prop :=
  1 ≤ r ∧ r + 4 ≤ s ∧ s ≤ 3 * r ∧ (s : ℝ) ^ ((2 : ℝ) / 3) ≤ ((s - r : ℕ) : ℝ) ∧
    (s : ℝ) ^ ((2 : ℝ) / 3) / ((s - r : ℕ) : ℝ) ≤ β

lemma PairOK.bound {r s : ℕ} {β : ℝ} (h : PairOK r s β) (X Y : ℝ) :
    |levelKernel r s X Y| ≤ β * (√(envM r X) * √(envM s Y)) ∧
      |levelKernel s r Y X| ≤ β * (√(envM s Y) * √(envM r X)) :=
  pair_bound h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 X Y

lemma memLp_mul_sum_of_bddNonneg [IsFiniteMeasure P] {r s : ℕ} {lam : Ω → Fin r → ℝ}
    {lam' : Ω → Fin s → ℝ} (hlam : Measurable lam) (hlam' : Measurable lam') {f g : ℝ → ℝ}
    (hf : BddNonneg f) (hg : BddNonneg g) :
    MemLp (fun ω => (∑ i, f (lam ω i)) * (∑ j, g (lam' ω j))) 2 P := by
  obtain ⟨hm, h0, C, hC⟩ := hf
  obtain ⟨hm', h0', C', hC'⟩ := hg
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  refine MemLp.of_bound ((Finset.measurable_sum _ fun i _ =>
    hm.comp ((measurable_pi_apply i).comp hlam)).mul (Finset.measurable_sum _ fun i _ =>
    hm'.comp ((measurable_pi_apply i).comp hlam'))).aestronglyMeasurable (r * C * (s * C'))
    (ae_of_all _ fun ω => ?_)
  have s1 : ∑ i, f (lam ω i) ≤ r * C := by
    calc ∑ i, f (lam ω i) ≤ ∑ _i : Fin r, C := sum_le_sum fun i _ => hC _
      _ = r * C := by simp
  have s2 : ∑ j, g (lam' ω j) ≤ s * C' := by
    calc ∑ j, g (lam' ω j) ≤ ∑ _j : Fin s, C' := sum_le_sum fun j _ => hC' _
      _ = s * C' := by simp
  have p1 : 0 ≤ ∑ i, f (lam ω i) := sum_nonneg fun i _ => h0 _
  have p2 : 0 ≤ ∑ j, g (lam' ω j) := sum_nonneg fun j _ => h0' _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg p1 p2)]
  exact mul_le_mul s1 s2 p2 (by positivity)

/-- `∫ |F| ∏ M₁` for one point at each of two levels. -/
lemma integral_two_envM (f₁ f₂ : ℝ → ℝ) (r₁ r₂ : ℕ) :
    ∫ x : (Fin 1 → ℝ) × (Fin 1 → ℝ), |f₁ (x.1 0) * f₂ (x.2 0)| *
        ∏ i, Sum.elim (fun _ : Fin 1 => envM r₁ (x.1 0)) (fun _ : Fin 1 => envM r₂ (x.2 0)) i
      = (∫ t, |f₁ t| * envM r₁ t) * ∫ t, |f₂ t| * envM r₂ t := by
  have e : ∀ x : (Fin 1 → ℝ) × (Fin 1 → ℝ), |f₁ (x.1 0) * f₂ (x.2 0)| *
      ∏ i, Sum.elim (fun _ : Fin 1 => envM r₁ (x.1 0)) (fun _ : Fin 1 => envM r₂ (x.2 0)) i
      = (|f₁ (x.1 0)| * envM r₁ (x.1 0)) * (|f₂ (x.2 0)| * envM r₂ (x.2 0)) := fun x => by
    rw [Fintype.prod_sum_type, abs_mul]; simp; ring
  simp_rw [e]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : Fin 1 → ℝ => |f₁ (x 0)| * envM r₁ (x 0))
    (fun y : Fin 1 → ℝ => |f₂ (y 0)| * envM r₂ (y 0)),
    integral_fin_one (fun t => |f₁ t| * envM r₁ t), integral_fin_one (fun t => |f₂ t| * envM r₂ t)]

lemma integrable_two_envM {f₁ f₂ : ℝ → ℝ} {r₁ r₂ : ℕ}
    (h₁ : Integrable (fun t => |f₁ t| * envM r₁ t)) (h₂ : Integrable (fun t => |f₂ t| * envM r₂ t)) :
    Integrable (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) => |f₁ (x.1 0) * f₂ (x.2 0)| *
        ∏ i, Sum.elim (fun _ : Fin 1 => envM r₁ (x.1 0)) (fun _ : Fin 1 => envM r₂ (x.2 0)) i) := by
  have e : (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) => |f₁ (x.1 0) * f₂ (x.2 0)| *
      ∏ i, Sum.elim (fun _ : Fin 1 => envM r₁ (x.1 0)) (fun _ : Fin 1 => envM r₂ (x.2 0)) i)
      = fun x => (|f₁ (x.1 0)| * envM r₁ (x.1 0)) * (|f₂ (x.2 0)| * envM r₂ (x.2 0)) := by
    funext x; rw [Fintype.prod_sum_type, abs_mul]; simp; ring
  rw [e, Measure.volume_eq_prod]
  exact (integrable_fin_one (g := fun t => |f₁ t| * envM r₁ t) h₁).mul_prod
    (integrable_fin_one (g := fun t => |f₂ t| * envM r₂ t) h₂)

/-- The group block: two levels `r, s`, one point each. -/
def grpMat (r s : ℕ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  multiLevelMat (Sum.elim (fun _ : Fin 1 => r) (fun _ : Fin 1 => s)) (Sum.elim x.1 x.2)

/-- The cross block from the group `(r₁, r₂)` (rows) to the group `(r₃, r₄)` (columns). -/
def crossBlk (r₁ r₂ r₃ r₄ : ℕ) (x y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.of fun i j => levelKernel (Sum.elim (fun _ : Fin 1 => r₁) (fun _ : Fin 1 => r₂) i)
    (Sum.elim (fun _ : Fin 1 => r₃) (fun _ : Fin 1 => r₄) j) (Sum.elim x.1 x.2 i)
    (Sum.elim y.1 y.2 j)

/-- The group envelope. -/
def grpEnv (r s : ℕ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Fin 1 ⊕ Fin 1 → ℝ :=
  Sum.elim (fun _ : Fin 1 => envM r (x.1 0)) (fun _ : Fin 1 => envM s (x.2 0))

lemma grpEnv_nonneg (r s : ℕ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1 ⊕ Fin 1) :
    0 ≤ grpEnv r s x i := by
  rcases i with i | i <;> exact envM_nonneg _ _

lemma multiLevelMat_four_eq_blocks (r₁ r₂ r₃ r₄ : ℕ)
    (p : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ((Fin 1 → ℝ) × (Fin 1 → ℝ))) :
    multiLevelMat (lev4 r₁ r₂ r₃ r₄) (pos4 p)
      = fromBlocks (grpMat r₁ r₂ p.1) (crossBlk r₁ r₂ r₃ r₄ p.1 p.2) (crossBlk r₃ r₄ r₁ r₂ p.2 p.1)
          (grpMat r₃ r₄ p.2) := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;> rfl

lemma grpMat_eq_minorBlockKernel {r s : ℕ} (h : r < s) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    grpMat r s x = minorBlockKernel r s x.1 x.2 := multiLevelMat_two h _ _

lemma measurable_grpMat_det {r s : ℕ} (h : r + 4 ≤ s) :
    Measurable fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (grpMat r s x).det := by
  have hlev : ∀ i j : Fin 1 ⊕ Fin 1, Sum.elim (fun _ : Fin 1 => r) (fun _ : Fin 1 => s) i =
      Sum.elim (fun _ : Fin 1 => r) (fun _ : Fin 1 => s) j ∨
      Sum.elim (fun _ : Fin 1 => r) (fun _ : Fin 1 => s) i + 4 ≤
        Sum.elim (fun _ : Fin 1 => r) (fun _ : Fin 1 => s) j ∨
      Sum.elim (fun _ : Fin 1 => r) (fun _ : Fin 1 => s) j + 4 ≤
        Sum.elim (fun _ : Fin 1 => r) (fun _ : Fin 1 => s) i := by
    intro i j
    rcases i with i | i <;> rcases j with j | j <;>
        simp only [Sum.elim_inl, Sum.elim_inr, true_or] <;> omega
  have hpos : ∀ i : Fin 1 ⊕ Fin 1,
      Measurable fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) => Sum.elim x.1 x.2 i := by
    intro i
    rcases i with i | i
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd
  have := measurable_multiLevelMat_det (P := (Fin 1 → ℝ) × (Fin 1 → ℝ))
    (Sum.elim (fun _ : Fin 1 => r) (fun _ : Fin 1 => s)) hlev (fun x => Sum.elim x.1 x.2) hpos
  exact this

@[simp] lemma lev4_ll (r₁ r₂ r₃ r₄ : ℕ) {k₁ k₂ k₃ k₄ : ℕ} (i : Fin k₁) :
    lev4 r₁ r₂ r₃ r₄ (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) (Sum.inl (Sum.inl i)) = r₁ := rfl
@[simp] lemma lev4_lr (r₁ r₂ r₃ r₄ : ℕ) {k₁ k₂ k₃ k₄ : ℕ} (i : Fin k₂) :
    lev4 r₁ r₂ r₃ r₄ (k₁ := k₁) (k₃ := k₃) (k₄ := k₄) (Sum.inl (Sum.inr i)) = r₂ := rfl
@[simp] lemma lev4_rl (r₁ r₂ r₃ r₄ : ℕ) {k₁ k₂ k₃ k₄ : ℕ} (i : Fin k₃) :
    lev4 r₁ r₂ r₃ r₄ (k₁ := k₁) (k₂ := k₂) (k₄ := k₄) (Sum.inr (Sum.inl i)) = r₃ := rfl
@[simp] lemma lev4_rr (r₁ r₂ r₃ r₄ : ℕ) {k₁ k₂ k₃ k₄ : ℕ} (i : Fin k₄) :
    lev4 r₁ r₂ r₃ r₄ (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (Sum.inr (Sum.inr i)) = r₄ := rfl

lemma lev4_gap {r₁ r₂ r₃ r₄ : ℕ} (h₁₂ : r₁ + 4 ≤ r₂) (h₂₃ : r₂ + 4 ≤ r₃) (h₃₄ : r₃ + 4 ≤ r₄)
    (i j : (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) :
    lev4 r₁ r₂ r₃ r₄ i = lev4 r₁ r₂ r₃ r₄ j ∨ lev4 r₁ r₂ r₃ r₄ i + 4 ≤ lev4 r₁ r₂ r₃ r₄ j ∨
      lev4 r₁ r₂ r₃ r₄ j + 4 ≤ lev4 r₁ r₂ r₃ r₄ i := by
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp only [lev4_ll, lev4_lr, lev4_rl, lev4_rr, true_or] <;> omega

lemma measurable_four_det {r₁ r₂ r₃ r₄ : ℕ} (h₁₂ : r₁ + 4 ≤ r₂) (h₂₃ : r₂ + 4 ≤ r₃)
    (h₃₄ : r₃ + 4 ≤ r₄) :
    Measurable fun p : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) =>
      (fromBlocks (grpMat r₁ r₂ p.1) (crossBlk r₁ r₂ r₃ r₄ p.1 p.2)
        (crossBlk r₃ r₄ r₁ r₂ p.2 p.1) (grpMat r₃ r₄ p.2)).det := by
  have h := measurable_multiLevelMat_det (lev4 r₁ r₂ r₃ r₄) (lev4_gap h₁₂ h₂₃ h₃₄)
    (fun p : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) => pos4 p)
    (fun i => by
      rcases i with (i | i) | (i | i)
      · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
      · exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
      · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      · exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have e : (fun p : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) =>
      (multiLevelMat (lev4 r₁ r₂ r₃ r₄) (pos4 p)).det)
      = fun p => (fromBlocks (grpMat r₁ r₂ p.1) (crossBlk r₁ r₂ r₃ r₄ p.1 p.2)
        (crossBlk r₃ r₄ r₁ r₂ p.2 p.1) (grpMat r₃ r₄ p.2)).det := by
    funext p; rw [multiLevelMat_four_eq_blocks]
  rw [e] at h
  exact h

/-- Entry bound inside one group (two levels `r < s`, one point each). -/
lemma group_entry_bound {r s : ℕ} (h : PairOK r s 1) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ))
    (i j : Fin 1 ⊕ Fin 1) :
    |grpMat r s x i j| ≤ √(grpEnv r s x i) * √(grpEnv r s x j) := by
  have hrs : r < s := by have := h.2.1; omega
  rcases i with a | a <;> rcases j with b | b <;>
    simp only [grpMat, grpEnv, multiLevelMat, of_apply, Sum.elim_inl, Sum.elim_inr,
      Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  · rw [levelKernel_self, Real.mul_self_sqrt (envM_nonneg _ _)]; exact gueKernel_diag_le_envM _ _
  · simpa using (h.bound (x.1 0) (x.2 0)).1
  · simpa using (h.bound (x.1 0) (x.2 0)).2
  · rw [levelKernel_self, Real.mul_self_sqrt (envM_nonneg _ _)]; exact gueKernel_diag_le_envM _ _

/-- Cross-block entry bounds. -/
lemma cross_entry_bound {r₁ r₂ r₃ r₄ : ℕ} {β : ℝ} (h₁₃ : PairOK r₁ r₃ β) (h₁₄ : PairOK r₁ r₄ β)
    (h₂₃ : PairOK r₂ r₃ β) (h₂₄ : PairOK r₂ r₄ β) (x y : (Fin 1 → ℝ) × (Fin 1 → ℝ))
    (i j : Fin 1 ⊕ Fin 1) :
    |crossBlk r₁ r₂ r₃ r₄ x y i j| ≤ β * (√(grpEnv r₁ r₂ x i) * √(grpEnv r₃ r₄ y j)) ∧
      |crossBlk r₃ r₄ r₁ r₂ y x j i| ≤ β * (√(grpEnv r₃ r₄ y j) * √(grpEnv r₁ r₂ x i)) := by
  rcases i with a | a <;> rcases j with b | b <;>
    simp only [crossBlk, grpEnv, of_apply, Sum.elim_inl, Sum.elim_inr, Fin.fin_one_eq_zero a,
      Fin.fin_one_eq_zero b]
  · exact h₁₃.bound _ _
  · exact h₁₄.bound _ _
  · exact h₂₃.bound _ _
  · exact h₂₄.bound _ _

/-- `∫ |F| ∏ grpEnv` for one point at each of two levels. -/
lemma integral_grpEnv (f₁ f₂ : ℝ → ℝ) (r₁ r₂ : ℕ) :
    ∫ x : (Fin 1 → ℝ) × (Fin 1 → ℝ), |f₁ (x.1 0) * f₂ (x.2 0)| * ∏ i, grpEnv r₁ r₂ x i
      = (∫ t, |f₁ t| * envM r₁ t) * ∫ t, |f₂ t| * envM r₂ t := by
  have h := integral_two_envM f₁ f₂ r₁ r₂
  exact h

lemma integrable_grpEnv {f₁ f₂ : ℝ → ℝ} {r₁ r₂ : ℕ}
    (h₁ : Integrable (fun t => |f₁ t| * envM r₁ t)) (h₂ : Integrable (fun t => |f₂ t| * envM r₂ t)) :
    Integrable (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) => |f₁ (x.1 0) * f₂ (x.2 0)| *
        ∏ i, grpEnv r₁ r₂ x i) :=
  integrable_two_envM h₁ h₂

/-- **The four-point connected integral.** -/
theorem abs_four_connected_le {r₁ r₂ r₃ r₄ : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (h₁₂ : PairOK r₁ r₂ 1) (h₃₄ : PairOK r₃ r₄ 1) (h₁₃ : PairOK r₁ r₃ β)
    (h₁₄ : PairOK r₁ r₄ β) (h₂₃ : PairOK r₂ r₃ β) (h₂₄ : PairOK r₂ r₄ β)
    {f₁ f₂ f₃ f₄ : ℝ → ℝ} (hf₁ : BddNonneg f₁) (hf₂ : BddNonneg f₂) (hf₃ : BddNonneg f₃)
    (hf₄ : BddNonneg f₄) (hI₁ : Integrable (fun t => f₁ t * envM r₁ t))
    (hI₂ : Integrable (fun t => f₂ t * envM r₂ t)) (hI₃ : Integrable (fun t => f₃ t * envM r₃ t))
    (hI₄ : Integrable (fun t => f₄ t * envM r₄ t)) :
    |∫ p : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ((Fin 1 → ℝ) × (Fin 1 → ℝ)),
        f₁ (p.1.1 0) * f₂ (p.1.2 0) * (f₃ (p.2.1 0) * f₄ (p.2.2 0)) *
          (fromBlocks (grpMat r₁ r₂ p.1) (crossBlk r₁ r₂ r₃ r₄ p.1 p.2)
            (crossBlk r₃ r₄ r₁ r₂ p.2 p.1) (grpMat r₃ r₄ p.2)).det
        ∂(volume.prod volume)
      - (∫ x : (Fin 1 → ℝ) × (Fin 1 → ℝ), f₁ (x.1 0) * f₂ (x.2 0) * (grpMat r₁ r₂ x).det) *
        (∫ y : (Fin 1 → ℝ) × (Fin 1 → ℝ), f₃ (y.1 0) * f₄ (y.2 0) * (grpMat r₃ r₄ y).det)|
      ≤ 24 * β ^ 2 * (((∫ t, f₁ t * envM r₁ t) * ∫ t, f₂ t * envM r₂ t) *
          ((∫ t, f₃ t * envM r₃ t) * ∫ t, f₄ t * envM r₄ t)) := by
  have habs : ∀ (h : ℝ → ℝ), BddNonneg h → ∀ t, |h t| = h t := fun h hh t =>
    abs_of_nonneg (hh.2.1 t)
  have habsI : ∀ (h : ℝ → ℝ) (r : ℕ), BddNonneg h →
      ∫ t, |h t| * envM r t = ∫ t, h t * envM r t := fun h r hh => by simp_rw [habs h hh]
  have hIabs : ∀ (h : ℝ → ℝ) (r : ℕ), BddNonneg h → Integrable (fun t => h t * envM r t) →
      Integrable (fun t => |h t| * envM r t) := fun h r hh hI => by simp_rw [habs h hh]; exact hI
  have g₁₂ := h₁₂.2.1
  have g₂₃ := h₂₃.2.1
  have g₃₄ := h₃₄.2.1
  obtain ⟨-, -, -, hbd⟩ := abs_integral_connected_le
    (μ := (volume : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ))))
    (ν := (volume : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ))))
    (grpMat r₁ r₂) (crossBlk r₁ r₂ r₃ r₄) (crossBlk r₃ r₄ r₁ r₂) (grpMat r₃ r₄)
    (fun x => f₁ (x.1 0) * f₂ (x.2 0)) (fun y => f₃ (y.1 0) * f₄ (y.2 0))
    (grpEnv r₁ r₂) (grpEnv r₃ r₄) hβ0 hβ1 hβ0 hβ1 (grpEnv_nonneg r₁ r₂) (grpEnv_nonneg r₃ r₄)
    (group_entry_bound h₁₂) (fun x y i j => (cross_entry_bound h₁₃ h₁₄ h₂₃ h₂₄ x y i j).1)
    (fun y x i j => (cross_entry_bound h₁₃ h₁₄ h₂₃ h₂₄ x y j i).2) (group_entry_bound h₃₄)
    ((hf₁.1.comp ((measurable_pi_apply 0).comp measurable_fst)).mul
      (hf₂.1.comp ((measurable_pi_apply 0).comp measurable_snd)))
    ((hf₃.1.comp ((measurable_pi_apply 0).comp measurable_fst)).mul
      (hf₄.1.comp ((measurable_pi_apply 0).comp measurable_snd)))
    (measurable_grpMat_det (by omega)) (measurable_grpMat_det (by omega))
    (measurable_four_det (by omega) (by omega) (by omega))
    (integrable_grpEnv (hIabs f₁ r₁ hf₁ hI₁) (hIabs f₂ r₂ hf₂ hI₂))
    (integrable_grpEnv (hIabs f₃ r₃ hf₃ hI₃) (hIabs f₄ r₄ hf₄ hI₄))
  have hcard : (Fintype.card ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))).factorial = 24 := by
    simp [Nat.factorial]
  rw [hcard, integral_grpEnv, integral_grpEnv, habsI f₁ r₁ hf₁, habsI f₂ r₂ hf₂,
    habsI f₃ r₃ hf₃, habsI f₄ r₄ hf₄] at hbd
  refine hbd.trans (le_of_eq ?_)
  push_cast; ring

/-- **Far covariance of four truncated statistics** (eq. (6.10), far regime). Groups
`{r₃, r₄}` (the pair of `F_{μ,L}`) and `{r₁, r₂}` (the pair of `F_{μ,L'}`). -/
theorem abs_cov_four_trunc_le [IsProbabilityMeasure P] (hJN : JohanssonNordenstamGUEMinors)
    (hJN4 : JohanssonNordenstamGUEMinors4) {r₁ r₂ r₃ r₄ : ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (h₁₂ : PairOK r₁ r₂ 1) (h₃₄ : PairOK r₃ r₄ 1) (h₁₃ : PairOK r₁ r₃ β)
    (h₁₄ : PairOK r₁ r₄ β) (h₂₃ : PairOK r₂ r₃ β) (h₂₄ : PairOK r₂ r₄ β)
    {lam₁ : Ω → Fin r₁ → ℝ} {lam₂ : Ω → Fin r₂ → ℝ} {lam₃ : Ω → Fin r₃ → ℝ}
    {lam₄ : Ω → Fin r₄ → ℝ} (hl₁ : Measurable lam₁) (hl₂ : Measurable lam₂)
    (hl₃ : Measurable lam₃) (hl₄ : Measurable lam₄)
    (hp₁₂ : CornerPairLaw P (by have := h₁₂.2.1; omega) lam₁ lam₂)
    (hp₃₄ : CornerPairLaw P (by have := h₃₄.2.1; omega) lam₃ lam₄)
    (hquad : CornerQuadLaw P (by have := h₁₄.2.1; omega) (by have := h₂₄.2.1; omega)
      (by have := h₃₄.2.1; omega) lam₁ lam₂ lam₃ lam₄)
    {f₁ f₂ f₃ f₄ : ℝ → ℝ} (hf₁ : BddNonneg f₁) (hf₂ : BddNonneg f₂) (hf₃ : BddNonneg f₃)
    (hf₄ : BddNonneg f₄) (hI₁ : Integrable (fun t => f₁ t * envM r₁ t))
    (hI₂ : Integrable (fun t => f₂ t * envM r₂ t)) (hI₃ : Integrable (fun t => f₃ t * envM r₃ t))
    (hI₄ : Integrable (fun t => f₄ t * envM r₄ t)) :
    |cov[fun ω => (∑ i, f₄ (lam₄ ω i)) * (∑ i, f₃ (lam₃ ω i)),
        fun ω => (∑ i, f₂ (lam₂ ω i)) * (∑ i, f₁ (lam₁ ω i)); P]|
      ≤ 24 * β ^ 2 * (((∫ t, f₁ t * envM r₁ t) * ∫ t, f₂ t * envM r₂ t) *
          ((∫ t, f₃ t * envM r₃ t) * ∫ t, f₄ t * envM r₄ t)) := by
  have g₁₂ := h₁₂.2.1
  have g₂₃ := h₂₃.2.1
  have g₃₄ := h₃₄.2.1
  have hr₁ := h₁₂.1
  have hr₃ := h₃₄.1
  have habs : ∀ (h : ℝ → ℝ), BddNonneg h → ∀ t, |h t| = h t := fun h hh t =>
    abs_of_nonneg (hh.2.1 t)
  have hbdd : ∀ (h : ℝ → ℝ), BddNonneg h → IsBoundedFun h := fun h hh =>
    ⟨hh.2.2.choose, fun t => by rw [habs h hh]; exact hh.2.2.choose_spec t⟩
  rw [covariance_eq_sub (memLp_mul_sum_of_bddNonneg hl₄ hl₃ hf₄ hf₃)
    (memLp_mul_sum_of_bddNonneg hl₂ hl₁ hf₂ hf₁)]
  have eXY : P[(fun ω => (∑ i, f₄ (lam₄ ω i)) * (∑ i, f₃ (lam₃ ω i))) *
      (fun ω => (∑ i, f₂ (lam₂ ω i)) * (∑ i, f₁ (lam₁ ω i)))]
      = ∫ ω, (∑ i, f₁ (lam₁ ω i)) * (∑ i, f₂ (lam₂ ω i)) * (∑ i, f₃ (lam₃ ω i)) *
          (∑ i, f₄ (lam₄ ω i)) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]; ring
  have eX : P[fun ω => (∑ i, f₄ (lam₄ ω i)) * (∑ i, f₃ (lam₃ ω i))]
      = ∫ ω, (∑ i, f₃ (lam₃ ω i)) * (∑ i, f₄ (lam₄ ω i)) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_); simp only; ring
  have eY : P[fun ω => (∑ i, f₂ (lam₂ ω i)) * (∑ i, f₁ (lam₁ ω i))]
      = ∫ ω, (∑ i, f₁ (lam₁ ω i)) * (∑ i, f₂ (lam₂ ω i)) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_); simp only; ring
  have e4 := expect_four_eq hJN4 hr₁ (by omega) (by omega) (by omega) hl₁ hl₂ hl₃ hl₄ hquad
    hf₁.1 hf₂.1 hf₃.1 hf₄.1 (hbdd f₁ hf₁) (hbdd f₂ hf₂) (hbdd f₃ hf₃) (hbdd f₄ hf₄)
  have e34 := expect_two_eq hJN hr₃ (by omega) hl₃ hl₄ hp₃₄ hf₃ hf₄
  have e12 := expect_two_eq hJN hr₁ (by omega) hl₁ hl₂ hp₁₂ hf₁ hf₂
  have eM : ∀ p : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ((Fin 1 → ℝ) × (Fin 1 → ℝ)),
      f₁ (p.1.1 0) * f₂ (p.1.2 0) * f₃ (p.2.1 0) * f₄ (p.2.2 0) *
        (multiLevelMat (lev4 r₁ r₂ r₃ r₄) (pos4 p)).det
      = f₁ (p.1.1 0) * f₂ (p.1.2 0) * (f₃ (p.2.1 0) * f₄ (p.2.2 0)) *
        (fromBlocks (grpMat r₁ r₂ p.1) (crossBlk r₁ r₂ r₃ r₄ p.1 p.2)
          (crossBlk r₃ r₄ r₁ r₂ p.2 p.1) (grpMat r₃ r₄ p.2)).det := fun p => by
    rw [multiLevelMat_four_eq_blocks]; ring
  have eA : ∀ q : (Fin 1 → ℝ) × (Fin 1 → ℝ), f₁ (q.1 0) * f₂ (q.2 0) *
      (minorBlockKernel r₁ r₂ q.1 q.2).det = f₁ (q.1 0) * f₂ (q.2 0) * (grpMat r₁ r₂ q).det :=
    fun q => by rw [grpMat_eq_minorBlockKernel (by omega)]
  have eD : ∀ q : (Fin 1 → ℝ) × (Fin 1 → ℝ), f₃ (q.1 0) * f₄ (q.2 0) *
      (minorBlockKernel r₃ r₄ q.1 q.2).det = f₃ (q.1 0) * f₄ (q.2 0) * (grpMat r₃ r₄ q).det :=
    fun q => by rw [grpMat_eq_minorBlockKernel (by omega)]
  simp_rw [eM] at e4
  simp_rw [eA] at e12
  simp_rw [eD] at e34
  rw [eXY, eX, eY, e4, e34, e12, Measure.volume_eq_prod, mul_comm (∫ x : (Fin 1 → ℝ) × (Fin 1 → ℝ),
    f₃ (x.1 0) * f₄ (x.2 0) * (grpMat r₃ r₄ x).det)]
  exact abs_four_connected_le hβ0 hβ1 h₁₂ h₃₄ h₁₃ h₁₄ h₂₃ h₂₄ hf₁ hf₂ hf₃ hf₄ hI₁ hI₂ hI₃ hI₄

end Array

end MellinAveraging.Defect.Cov

import MellinAveraging.Mellin

/-!
# The Riemann-sum Mellin transform of a rank sequence (eq:MFB(s))

The paper's eq:MFB(s) defines the Mellin transform of a rank sequence `F_L` as the Riemann sum
`M_F(s) = ∑_{L > 1} (u_{L+1} - u_L) u_L^{s-1} F_L` (`riemannMellin`). The formalization of §3
(`Mellin.lean`, `Final.lean`) works with the staircase `F(u) = F_L` on `[u_L, u_{L+1})` and its
Mellin integral, i.e. with the cell sum `∑_{L ≥ 2} F_L ∫_{u_L}^{u_{L+1}} u^{s-1} du`
(`stairMellin`). Here we show that the two differ by an entire function of `s`, so they have the
same poles and residues.

Everything is generic in the knots `u_L` (`Knots t κ C`): `u_L` nondecreasing, `u_2 > 0`,
`u_L → ∞` and `u_{L+1} - u_L ≤ C e^{-κ u_L}` for `L ≥ 2` with `κ > 0`. This holds for
`u_L = ln L` (`κ = 1`) and for `u_L = log₂ L` (`κ = log 2`, `knots_log2`). The sequence may be
complex valued and of polynomial growth, `‖F_L‖ ≤ K (1 + u_L)^A`.

## Main results

* `differentiable_mellinCorrection`: the termwise difference
  `mellinCorrection t F s = ∑_{L ≥ 2} F_L ∫_{u_L}^{u_{L+1}} (u_L^{s-1} - u^{s-1}) du`
  is entire (the series converges locally uniformly in `s`, because
  `|u_L^{s-1} - u^{s-1}| ≲ |s - 1| (u_{L+1} - u_L) u^{|Re s| + 2}` on a cell and the cell widths
  decay exponentially in `u_L`).
* `riemannMellin_eq_add`: for `Re s < -A` both series converge absolutely and
  `riemannMellin t F s = stairMellin t F s + mellinCorrection t F s`.
* `knots_log`: the paper's knots `u_L = ln L` satisfy `Knots` (`κ = C = 1`).
* `knots_log2`, `mellinOne_staircase_eq_stairMellin`: for `u_L = log₂ L` the cell sum is the
  Mellin integral `mellinOne (staircase F)` used in `Mellin.lean` / `Final.lean`.
* `riemannMellin_sub_mellinOne_staircase`: hence `M_F^{Riemann}(s) - mellinOne (staircase F) s`
  extends to the entire function `mellinCorrection log2Knots F`.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace MellinAveraging.DiscreteMellin

/-! ### Knots -/

/-- Hypotheses on the rank coordinate `u_L` (`t L`): nondecreasing, positive from `L = 2` on,
unbounded, with cell widths `u_{L+1} - u_L ≤ C e^{-κ u_L}` (`L ≥ 2`, `κ > 0`). Both `ln L`
(`κ = 1`, `C = 1`) and `log₂ L` (`κ = log 2`, `C = 1/log 2`) qualify. -/
structure Knots (t : ℕ → ℝ) (κ C : ℝ) : Prop where
  /-- `u_L` is nondecreasing. -/
  mono : Monotone t
  /-- `u_2 > 0` (the sums start at `L = 2`, as in eq:MFB(s)). -/
  pos : 0 < t 2
  /-- The decay rate of the cell widths is positive. -/
  kappa_pos : 0 < κ
  /-- Cell widths: `u_{L+1} - u_L ≤ C e^{-κ u_L}`. -/
  gap_le : ∀ L, 2 ≤ L → t (L + 1) - t L ≤ C * Real.exp (-κ * t L)
  /-- `u_L → ∞`. -/
  tendsto : Tendsto t atTop atTop

namespace Knots

variable {t : ℕ → ℝ} {κ C : ℝ}

theorem pos_of_two_le (h : Knots t κ C) {L : ℕ} (hL : 2 ≤ L) : 0 < t L :=
  h.pos.trans_le (h.mono hL)

theorem gap_nonneg (h : Knots t κ C) (L : ℕ) : 0 ≤ t (L + 1) - t L :=
  sub_nonneg.2 (h.mono (Nat.le_succ L))

theorem C_nonneg (h : Knots t κ C) : 0 ≤ C := by
  have h1 := h.gap_le 2 le_rfl
  have h2 := h.gap_nonneg 2
  have h3 := Real.exp_pos (-κ * t 2)
  by_contra hC
  have : C * Real.exp (-κ * t 2) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hC) h3
  linarith

theorem gap_le_C (h : Knots t κ C) {L : ℕ} (hL : 2 ≤ L) : t (L + 1) - t L ≤ C := by
  refine (h.gap_le L hL).trans (mul_le_of_le_one_right h.C_nonneg ?_)
  rw [Real.exp_le_one_iff]
  have := h.pos_of_two_le hL
  have := h.kappa_pos
  nlinarith

end Knots

/-! ### Elementary estimates -/

/-- `1 ≤ a⁻¹ + T` for `0 < a ≤ T`. -/
theorem one_le_inv_add {a T : ℝ} (ha : 0 < a) (haT : a ≤ T) : 1 ≤ a⁻¹ + T := by
  rcases le_or_gt a 1 with h | h
  · have : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 h
    linarith
  · have : 0 < a⁻¹ := inv_pos.2 ha
    linarith

/-- For `0 < a ≤ x ≤ T`, `x^σ ≤ (a⁻¹ + T)^{|σ|}`. -/
theorem rpow_le_inv_add_rpow {a x T σ : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxT : x ≤ T) :
    x ^ σ ≤ (a⁻¹ + T) ^ |σ| := by
  have hx : 0 < x := ha.trans_le hax
  have hai : 0 < a⁻¹ := inv_pos.2 ha
  rcases le_or_gt 0 σ with hσ | hσ
  · rw [abs_of_nonneg hσ]
    exact Real.rpow_le_rpow hx.le (by linarith) hσ
  · rw [abs_of_neg hσ]
    calc x ^ σ ≤ a ^ σ := Real.rpow_le_rpow_of_nonpos ha hax hσ.le
      _ = (a⁻¹) ^ (-σ) := by rw [Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
      _ ≤ (a⁻¹ + T) ^ (-σ) := Real.rpow_le_rpow hai.le (by linarith) (by linarith)

/-- `|σ - 2| ≤ |σ| + 2`. -/
theorem abs_sub_two_le (σ : ℝ) : |σ - 1 - 1| ≤ |σ| + 2 :=
  abs_le.2 ⟨by linarith [neg_abs_le σ], by linarith [le_abs_self σ]⟩

/-- Mean value bound for `x ↦ x^{s-1}` on `[a, T]`, `a > 0`:
`|u^{s-1} - v^{s-1}| ≤ |s - 1| (a⁻¹ + T)^{|Re s| + 2} |u - v|`. -/
theorem norm_cpow_sub_cpow_le_of_pos {s : ℂ} {a u v T : ℝ} (ha : 0 < a) (hu : a ≤ u) (hv : a ≤ v)
    (huT : u ≤ T) (hvT : v ≤ T) :
    ‖(u : ℂ) ^ (s - 1) - (v : ℂ) ^ (s - 1)‖ ≤ ‖s - 1‖ * (a⁻¹ + T) ^ (|s.re| + 2) * |u - v| := by
  have hderiv : ∀ x ∈ Icc a T, HasDerivWithinAt (fun x : ℝ => (x : ℂ) ^ (s - 1))
      ((s - 1) * (x : ℂ) ^ (s - 1 - 1)) (Icc a T) x := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    exact ((Complex.hasStrictDerivAt_cpow_const (c := s - 1)
      (Complex.ofReal_mem_slitPlane.2 hx0)).hasDerivAt.comp_ofReal).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc a T, ‖(s - 1) * (x : ℂ) ^ (s - 1 - 1)‖ ≤
      ‖s - 1‖ * (a⁻¹ + T) ^ (|s.re| + 2) := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    gcongr
    refine (rpow_le_inv_add_rpow ha hx.1 hx.2).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le (one_le_inv_add ha (hx.1.trans hx.2)) ?_
    simp only [Complex.sub_re, Complex.one_re]
    exact abs_sub_two_le _
  have := (convex_Icc a T).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (⟨hv, hvT⟩ : v ∈ Icc a T) (⟨hu, huT⟩ : u ∈ Icc a T)
  simpa [Real.norm_eq_abs] using this

/-- `s ↦ ∫_a^b u^{s-1} du` is entire for `0 < a ≤ b`. -/
theorem differentiable_integral_cpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Differentiable ℂ (fun s : ℂ => ∫ u in a..b, (u : ℂ) ^ (s - 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [← differentiableOn_univ]
  refine differentiableOn_integral_of_dominated isOpen_univ
    (fun s _ => (measurable_ofReal_cpow _).aestronglyMeasurable) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hv.1])
    exact ((differentiable_id.sub_const 1).const_cpow (Or.inl hv0)).differentiableOn
  · intro s₀ _
    refine ⟨1, one_pos, fun _ => (a⁻¹ + b) ^ (|s₀.re| + 3), integrable_const _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv s hs
    have hv0 : 0 < v := ha.trans hv.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv0]
    refine (rpow_le_inv_add_rpow ha hv.1.le hv.2).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le (one_le_inv_add ha hab) ?_
    have h1 := abs_re_le_of_mem_closedBall hs
    simp only [Complex.sub_re, Complex.one_re]
    have h2 : |s.re - 1| ≤ |s.re| + 1 :=
      abs_le.2 ⟨by linarith [neg_abs_le s.re], by linarith [le_abs_self s.re]⟩
    linarith

/-- Polynomial growth is absorbed by any exponential: `(1 + x)^m ≤ c e^{ε x}` for `x ≥ 0`. -/
theorem exists_one_add_rpow_le_exp {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ m ≤ c * Real.exp (ε * x) := by
  set δ := ε / (m + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε (by linarith)
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ0 one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdδ : d ≤ δ := min_le_left _ _
  refine ⟨(d⁻¹) ^ m, by positivity, fun x hx => ?_⟩
  have h1 : 1 + x ≤ d⁻¹ * (1 + δ * x) := by
    rw [mul_add, mul_one]
    have hi : 1 ≤ d⁻¹ := (one_le_inv₀ hd0).2 hd1
    have hdi : 1 ≤ d⁻¹ * δ := by rw [inv_mul_eq_div, one_le_div hd0]; exact hdδ
    have : x ≤ d⁻¹ * (δ * x) := by rw [← mul_assoc]; nlinarith
    linarith
  have h2 : 1 + δ * x ≤ Real.exp (δ * x) := by linarith [Real.add_one_le_exp (δ * x)]
  have h3 : δ * m ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  calc (1 + x) ^ m ≤ (d⁻¹ * (1 + δ * x)) ^ m := Real.rpow_le_rpow (by linarith) h1 hm
    _ = d⁻¹ ^ m * (1 + δ * x) ^ m := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ d⁻¹ ^ m * Real.exp (δ * x) ^ m := by gcongr
    _ = d⁻¹ ^ m * Real.exp (δ * m * x) := by rw [← Real.exp_mul]; ring_nf
    _ ≤ d⁻¹ ^ m * Real.exp (ε * x) := by gcongr

/-- **Sum–integral comparison.** If `0 ≤ f n ≤ ∫_{a_n}^{a_{n+1}} G` for a nondecreasing `a` and
`G ≥ 0` integrable on `(a_0, ∞)`, then `∑ f n` converges. -/
theorem summable_of_le_intervalIntegral {a : ℕ → ℝ} (ha : Monotone a) {G : ℝ → ℝ}
    (hG : IntegrableOn G (Ioi (a 0))) (hG0 : ∀ u, a 0 < u → 0 ≤ G u) {f : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hf : ∀ n, f n ≤ ∫ u in a n..a (n + 1), G u) : Summable f := by
  refine summable_of_sum_range_le hf0 (c := ∫ u in Ioi (a 0), G u) fun N => ?_
  have hii : ∀ k < N, IntervalIntegrable G volume (a k) (a (k + 1)) := by
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha (Nat.le_succ k))]
    exact hG.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (ha (Nat.zero_le k))))
  calc ∑ i ∈ Finset.range N, f i ≤ ∑ i ∈ Finset.range N, ∫ u in a i..a (i + 1), G u :=
        Finset.sum_le_sum fun i _ => hf i
    _ = ∫ u in a 0..a N, G u := intervalIntegral.sum_integral_adjacent_intervals hii
    _ = ∫ u in Ioc (a 0) (a N), G u := intervalIntegral.integral_of_le (ha (Nat.zero_le N))
    _ ≤ ∫ u in Ioi (a 0), G u := by
        refine setIntegral_mono_set hG ?_ Ioc_subset_Ioi_self.eventuallyLE
        exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => hG0 u hu)

/-- A constant on a cell below an integrand: `(y - x) c ≤ ∫_x^y G` if `c ≤ G` on `[x, y]`. -/
theorem gap_mul_le_intervalIntegral {x y c : ℝ} (hxy : x ≤ y) {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume x y) (h : ∀ u ∈ Icc x y, c ≤ G u) :
    (y - x) * c ≤ ∫ u in x..y, G u := by
  have := intervalIntegral.integral_mono_on hxy intervalIntegrable_const hG h
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

namespace Knots

variable {t : ℕ → ℝ} {κ C : ℝ}

/-- `∑_{L ≥ 2} (u_{L+1} - u_L) e^{-c u_L}` converges for `c > 0`. -/
theorem summable_gap_mul_exp (h : Knots t κ C) {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => (t (n + 2 + 1) - t (n + 2)) * Real.exp (-c * t (n + 2)) := by
  have hmono : Monotone fun n : ℕ => t (n + 2) := fun m n hmn => h.mono (by omega)
  refine summable_of_le_intervalIntegral (a := fun n => t (n + 2)) hmono
    (G := fun u => Real.exp (c * C) * Real.exp (-c * u)) ?_ (fun u _ => by positivity)
    (fun n => mul_nonneg (h.gap_nonneg (n + 2)) (Real.exp_pos _).le) (fun n => ?_)
  · exact (exp_neg_integrableOn_Ioi _ hc).const_mul _
  · have hgap := h.gap_le_C (L := n + 2) (by omega)
    refine gap_mul_le_intervalIntegral (h.mono (by omega))
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have : u ≤ t (n + 2) + C := hu.2.trans (by linarith)
    nlinarith [hu.1]

end Knots

/-! ### The two Mellin transforms of a rank sequence -/

/-- The terms of eq:MFB(s): `(u_{L+1} - u_L) u_L^{s-1} F_L`. -/
def riemannTerm (t : ℕ → ℝ) (F : ℕ → ℂ) (s : ℂ) (L : ℕ) : ℂ :=
  ((t (L + 1) - t L : ℝ) : ℂ) * (t L : ℂ) ^ (s - 1) * F L

/-- **eq:MFB(s)**, the Mellin transform of the rank sequence as a Riemann sum,
`M_F(s) = ∑_{L > 1} (u_{L+1} - u_L) u_L^{s-1} F_L` (with knots `u_L = t L`). -/
def riemannMellin (t : ℕ → ℝ) (F : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, riemannTerm t F s (n + 2)

/-- The cells of the staircase transform: `F_L ∫_{u_L}^{u_{L+1}} u^{s-1} du`. -/
def cellTerm (t : ℕ → ℝ) (F : ℕ → ℂ) (s : ℂ) (L : ℕ) : ℂ :=
  F L * ∫ u in t L..t (L + 1), (u : ℂ) ^ (s - 1)

/-- The staircase transform `∑_{L ≥ 2} F_L ∫_{u_L}^{u_{L+1}} u^{s-1} du`, i.e. the Mellin integral
`∫_{u_2}^∞ u^{s-1} F(u) du` of the staircase `F(u) = F_L` on `[u_L, u_{L+1})` (the old
eq:MFB(s); `mellinOne_staircase_eq_stairMellin`). -/
def stairMellin (t : ℕ → ℝ) (F : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, cellTerm t F s (n + 2)

/-- The difference of the two transforms, term by term:
`∑_{L ≥ 2} F_L ∫_{u_L}^{u_{L+1}} (u_L^{s-1} - u^{s-1}) du` (`riemannTerm_sub_cellTerm`). -/
def mellinCorrection (t : ℕ → ℝ) (F : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (riemannTerm t F s (n + 2) - cellTerm t F s (n + 2))

variable {t : ℕ → ℝ} {κ C : ℝ}

theorem riemannTerm_sub_cellTerm (h : Knots t κ C) {L : ℕ} (hL : 2 ≤ L) (F : ℕ → ℂ) (s : ℂ) :
    riemannTerm t F s L - cellTerm t F s L =
      F L * ∫ u in t L..t (L + 1), ((t L : ℂ) ^ (s - 1) - (u : ℂ) ^ (s - 1)) := by
  have hL0 := h.pos_of_two_le hL
  have hle : t L ≤ t (L + 1) := h.mono (Nat.le_succ L)
  have hint : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s - 1)) volume (t L) (t (L + 1)) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr (by
      rw [uIcc_of_le hle]; intro h0; linarith [h0.1]))
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const]
  simp only [riemannTerm, cellTerm, Complex.real_smul]
  ring

/-- Cell estimate: `|F_L ∫_{u_L}^{u_{L+1}} (u_L^{s-1} - u^{s-1}) du|
≤ |F_L| |s - 1| (u_2⁻¹ + u_{L+1})^{|Re s| + 2} (u_{L+1} - u_L)²`. -/
theorem norm_corrTerm_le (h : Knots t κ C) {L : ℕ} (hL : 2 ≤ L) (F : ℕ → ℂ) (s : ℂ) :
    ‖riemannTerm t F s L - cellTerm t F s L‖ ≤
      ‖F L‖ * (‖s - 1‖ * ((t 2)⁻¹ + t (L + 1)) ^ (|s.re| + 2) * (t (L + 1) - t L)) *
        (t (L + 1) - t L) := by
  rw [riemannTerm_sub_cellTerm h hL, norm_mul, mul_assoc]
  gcongr
  have hle : t L ≤ t (L + 1) := h.mono (Nat.le_succ L)
  have h2L : t 2 ≤ t L := h.mono hL
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖s - 1‖ * ((t 2)⁻¹ + t (L + 1)) ^ (|s.re| + 2) * (t (L + 1) - t L))
    fun u hu => ?_).trans_eq ?_
  · rw [uIoc_of_le hle] at hu
    refine (norm_cpow_sub_cpow_le_of_pos (s := s) h.pos h2L (h2L.trans hu.1.le) hle hu.2).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg
        (add_nonneg (inv_nonneg.2 h.pos.le) (h.pos.le.trans (h.mono (by omega)))) _)))
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.1])]
    linarith [hu.2]
  · rw [abs_of_nonneg (sub_nonneg.2 hle)]

/-- Uniform bound on the correction terms for `|s| ≤ R`:
`|corr_L(s)| ≤ M (u_{L+1} - u_L) e^{-(κ/2) u_L}`. -/
theorem exists_corrTerm_bound (h : Knots t κ C) {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + t L) ^ A) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ L, 2 ≤ L → ∀ s : ℂ, ‖s‖ ≤ R →
      ‖riemannTerm t F s L - cellTerm t F s L‖ ≤
        M * ((t (L + 1) - t L) * Real.exp (-(κ / 2) * t L)) := by
  have hκ := h.kappa_pos
  have hC := h.C_nonneg
  have ha := h.pos
  set a := t 2 with ha_def
  set b := 1 + a⁻¹ + C with hb
  have hb1 : 1 ≤ b := by have := inv_pos.2 ha; rw [hb]; linarith
  set m := A + (R + 2) with hm
  obtain ⟨c, hc0, hc⟩ := exists_one_add_rpow_le_exp (m := m) (ε := κ / 2) (by positivity)
    (by positivity)
  have hK : 0 ≤ K := by
    have h1 := hF 2 le_rfl
    have h2 : 0 < (1 + t 2) ^ A := Real.rpow_pos_of_pos (by linarith) _
    by_contra hK
    have : K * (1 + t 2) ^ A < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hK) h2
    linarith [norm_nonneg (F 2)]
  refine ⟨K * (R + 1) * C * (b ^ m * c), fun L hL s hs => ?_⟩
  have htL : 0 < t L := h.pos_of_two_le hL
  have h2L : a ≤ t L := h.mono hL
  set Δ := t (L + 1) - t L with hΔ
  have hΔ0 : 0 ≤ Δ := h.gap_nonneg L
  have hΔC : Δ ≤ C := h.gap_le_C hL
  have hΔe : Δ ≤ C * Real.exp (-κ * t L) := h.gap_le L hL
  set X := 1 + t L with hX
  have hX1 : 1 ≤ X := by linarith
  set B := b * X with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hb1 hX1
  have hXB : X ≤ B := le_mul_of_one_le_left (by linarith) hb1
  have hF' : ‖F L‖ ≤ K * B ^ A :=
    (hF L hL).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hXB hA) hK)
  have hs1 : ‖s - 1‖ ≤ R + 1 := (norm_sub_le _ _).trans (by simp; linarith)
  have hbase1 : 1 ≤ a⁻¹ + t (L + 1) := one_le_inv_add ha (h2L.trans (h.mono (Nat.le_succ L)))
  have hbaseB : a⁻¹ + t (L + 1) ≤ B := by
    have : t (L + 1) ≤ t L + C := by linarith
    have hai := inv_pos.2 ha
    rw [hB, hX, hb]; nlinarith
  have hpow : (a⁻¹ + t (L + 1)) ^ (|s.re| + 2) ≤ B ^ (R + 2) := by
    calc (a⁻¹ + t (L + 1)) ^ (|s.re| + 2) ≤ (a⁻¹ + t (L + 1)) ^ (R + 2) := by
          refine Real.rpow_le_rpow_of_exponent_le hbase1 ?_
          linarith [(Complex.abs_re_le_norm s).trans hs]
      _ ≤ B ^ (R + 2) := Real.rpow_le_rpow (by linarith) hbaseB (by linarith)
  have hBm : B ^ m ≤ b ^ m * (c * Real.exp (κ / 2 * t L)) := by
    rw [hB, Real.mul_rpow (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left (hc (t L) htL.le) (by positivity)
  have hP0 : 0 ≤ (a⁻¹ + t (L + 1)) ^ (|s.re| + 2) := by positivity
  calc ‖riemannTerm t F s L - cellTerm t F s L‖
      ≤ ‖F L‖ * (‖s - 1‖ * (a⁻¹ + t (L + 1)) ^ (|s.re| + 2) * Δ) * Δ := norm_corrTerm_le h hL F s
    _ ≤ (K * B ^ A) * ((R + 1) * B ^ (R + 2) * Δ) * (C * Real.exp (-κ * t L)) := by
        refine mul_le_mul (mul_le_mul hF' ?_ (by positivity) (by positivity)) hΔe hΔ0
          (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hs1 hpow hP0 (by linarith)) hΔ0
    _ = K * (R + 1) * C * B ^ m * Real.exp (-κ * t L) * Δ := by
        rw [hm, Real.rpow_add (by linarith) A (R + 2)]; ring
    _ ≤ K * (R + 1) * C * (b ^ m * (c * Real.exp (κ / 2 * t L))) * Real.exp (-κ * t L) * Δ := by
        gcongr
    _ = K * (R + 1) * C * (b ^ m * c) * (Δ * Real.exp (-(κ / 2) * t L)) := by
        have : Real.exp (κ / 2 * t L) * Real.exp (-κ * t L) = Real.exp (-(κ / 2) * t L) := by
          rw [← Real.exp_add]; ring_nf
        calc K * (R + 1) * C * (b ^ m * (c * Real.exp (κ / 2 * t L))) * Real.exp (-κ * t L) * Δ
            = K * (R + 1) * C * (b ^ m * c) *
                (Real.exp (κ / 2 * t L) * Real.exp (-κ * t L)) * Δ := by ring
          _ = _ := by rw [this]; ring

theorem differentiable_riemannTerm (h : Knots t κ C) {L : ℕ} (hL : 2 ≤ L) (F : ℕ → ℂ) :
    Differentiable ℂ fun s => riemannTerm t F s L := by
  have hne : ((t L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos_of_two_le hL).ne'
  unfold riemannTerm
  exact (((differentiable_id.sub_const 1).const_cpow (Or.inl hne)).const_mul _).mul_const _

theorem differentiable_cellTerm (h : Knots t κ C) {L : ℕ} (hL : 2 ≤ L) (F : ℕ → ℂ) :
    Differentiable ℂ fun s => cellTerm t F s L := by
  unfold cellTerm
  exact (differentiable_integral_cpow (h.pos_of_two_le hL) (h.mono (Nat.le_succ L))).const_mul _

/-- The correction series converges absolutely for every `s`. -/
theorem summable_norm_corrTerm (h : Knots t κ C) {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + t L) ^ A) (s : ℂ) :
    Summable fun n : ℕ => ‖riemannTerm t F s (n + 2) - cellTerm t F s (n + 2)‖ := by
  obtain ⟨M, hM⟩ := exists_corrTerm_bound h hA hF (norm_nonneg s)
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hM (n + 2) (by omega) s le_rfl)
    ((h.summable_gap_mul_exp (half_pos h.kappa_pos)).mul_left M)

/-- **The two transforms differ by an entire function.** For knots as in `Knots` and a sequence
of polynomial growth, `mellinCorrection t F` (the termwise difference between eq:MFB(s) and the
staircase transform) is entire. -/
theorem differentiable_mellinCorrection (h : Knots t κ C) {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + t L) ^ A) :
    Differentiable ℂ (mellinCorrection t F) := by
  intro s₀
  set R := ‖s₀‖ + 1 with hR
  obtain ⟨M, hM⟩ := exists_corrTerm_bound h hA hF (R := R) (by positivity)
  have hd : DifferentiableOn ℂ (mellinCorrection t F) (ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((h.summable_gap_mul_exp (half_pos h.kappa_pos)).mul_left M) (fun n => ?_) isOpen_ball
      (fun n s hs => ?_)
    · exact ((differentiable_riemannTerm h (L := n + 2) (by omega) F).sub
        (differentiable_cellTerm h (L := n + 2) (by omega) F)).differentiableOn
    · exact hM (n + 2) (by omega) s (mem_ball_zero_iff.1 hs).le
  exact hd.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, hR]; linarith))

/-- The staircase transform converges absolutely for `Re s < -A`. -/
theorem summable_norm_cellTerm (h : Knots t κ C) {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + t L) ^ A) {s : ℂ} (hs : s.re < -A) :
    Summable fun n : ℕ => ‖cellTerm t F s (n + 2)‖ := by
  have ha := h.pos
  set a := t 2 with ha_def
  set G : ℝ → ℝ := fun u => K * (1 + u) ^ A * u ^ (s.re - 1) with hG
  have hmono : Monotone fun n : ℕ => t (n + 2) := fun m n hmn => h.mono (by omega)
  have hK : 0 ≤ K := by
    have h1 := hF 2 le_rfl
    have h2 : 0 < (1 + t 2) ^ A := Real.rpow_pos_of_pos (by linarith) _
    by_contra hK
    have : K * (1 + t 2) ^ A < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hK) h2
    linarith [norm_nonneg (F 2)]
  have hGint : IntegrableOn G (Ioi a) := by
    have hpow : IntegrableOn (fun u : ℝ => K * (1 + a⁻¹) ^ A * u ^ (A + s.re - 1)) (Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) ha).const_mul _
    refine hpow.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hu0 : 0 < u := ha.trans hu
      refine ContinuousAt.continuousWithinAt ?_
      refine (continuousAt_const.mul ?_).mul ?_
      · exact (continuousAt_const.add continuousAt_id).rpow_const (Or.inr hA)
      · exact continuousAt_id.rpow_const (Or.inl hu0.ne')
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      have hu0 : 0 < u := ha.trans hu
      have h1u : 1 + u ≤ (1 + a⁻¹) * u := by
        have : 1 ≤ a⁻¹ * u := by rw [inv_mul_eq_div, one_le_div ha]; exact (mem_Ioi.1 hu).le
        nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc K * (1 + u) ^ A * u ^ (s.re - 1) ≤ K * ((1 + a⁻¹) * u) ^ A * u ^ (s.re - 1) := by
            gcongr
        _ = K * (1 + a⁻¹) ^ A * u ^ (A + s.re - 1) := by
            rw [Real.mul_rpow (by positivity) hu0.le, show A + s.re - 1 = A + (s.re - 1) by ring,
              Real.rpow_add hu0]
            ring
  refine summable_of_le_intervalIntegral (a := fun n => t (n + 2)) hmono (G := G) hGint
    (fun u hu => by have : 0 < u := ha.trans hu; positivity) (fun n => norm_nonneg _)
    (fun n => ?_)
  have hL : 2 ≤ n + 2 := by omega
  have hle : t (n + 2) ≤ t (n + 2 + 1) := h.mono (Nat.le_succ _)
  have h2L : a ≤ t (n + 2) := h.mono hL
  have hGii : IntervalIntegrable G volume (t (n + 2)) (t (n + 2 + 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hGint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h2L))
  unfold cellTerm
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hle
    (Eventually.of_forall fun u hu => ?_) hGii
  have hu0 : 0 < u := (ha.trans_le h2L).trans hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.one_re]
  have hF' : ‖F (n + 2)‖ ≤ K * (1 + u) ^ A := (hF _ hL).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith [hu.1]) hA) hK)
  exact mul_le_mul_of_nonneg_right hF' (by positivity)

/-- eq:MFB(s) converges absolutely for `Re s < -A`. -/
theorem summable_norm_riemannTerm (h : Knots t κ C) {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + t L) ^ A) {s : ℂ} (hs : s.re < -A) :
    Summable fun n : ℕ => ‖riemannTerm t F s (n + 2)‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_norm_cellTerm h hA hF hs).add (summable_norm_corrTerm h hA hF s))
  calc ‖riemannTerm t F s (n + 2)‖
      = ‖cellTerm t F s (n + 2) + (riemannTerm t F s (n + 2) - cellTerm t F s (n + 2))‖ := by
        ring_nf
    _ ≤ _ := norm_add_le _ _

/-- **eq:MFB(s) = staircase transform + entire correction**, where both converge (`Re s < -A`). -/
theorem riemannMellin_eq_add (h : Knots t κ C) {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + t L) ^ A) {s : ℂ} (hs : s.re < -A) :
    riemannMellin t F s = stairMellin t F s + mellinCorrection t F s := by
  unfold riemannMellin stairMellin mellinCorrection
  rw [← (summable_norm_cellTerm h hA hF hs).of_norm.tsum_add
    (summable_norm_corrTerm h hA hF s).of_norm]
  congr 1; funext n; ring

/-! ### The knots `u_L = log₂ L` of `Mellin.lean` -/

/-- The knots `u_L = log₂ L` used by `staircase` (`Mellin.lean`) and `RankAverage.rankExtension`. -/
def log2Knots (L : ℕ) : ℝ := Real.logb 2 L

/-- `u_L = log₂ L` satisfies `Knots` with `κ = log 2`, `C = 1/log 2`:
`log₂(L+1) - log₂ L ≤ 1/(L log 2) = (1/log 2) e^{-log 2 · log₂ L}`. -/
theorem knots_log2 : Knots log2Knots (Real.log 2) (Real.log 2)⁻¹ where
  mono := by
    intro L L' hLL'
    unfold log2Knots
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0
      rcases Nat.eq_zero_or_pos L' with h1 | h1
      · subst h1; simp
      · simp only [CharP.cast_eq_zero, Real.logb_zero]
        exact Real.logb_nonneg one_lt_two (by exact_mod_cast h1)
    · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) (by exact_mod_cast hLL')
  pos := by unfold log2Knots; norm_num
  kappa_pos := Real.log_pos one_lt_two
  gap_le := by
    intro L hL
    unfold log2Knots
    have hlog := Real.log_pos one_lt_two
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hexp : Real.exp (-Real.log 2 * Real.logb 2 L) = (L : ℝ)⁻¹ := by
      rw [Real.logb, show -Real.log 2 * (Real.log L / Real.log 2) = -Real.log L by
        field_simp, Real.exp_neg, Real.exp_log hL0]
    rw [hexp]
    have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    rw [hcast, Real.logb, Real.logb, ← sub_div, ← Real.log_div (by linarith) hL0.ne',
      div_le_iff₀ hlog]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((L : ℝ) + 1) / L by positivity)
    have h2 : ((L : ℝ) + 1) / L - 1 = (L : ℝ)⁻¹ := by field_simp; ring
    rw [h2] at h1
    have : (Real.log 2)⁻¹ * (L : ℝ)⁻¹ * Real.log 2 = (L : ℝ)⁻¹ := by field_simp
    linarith
  tendsto := (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

/-- The paper's knots `u_L = ln L` satisfy `Knots` with `κ = 1`, `C = 1`:
`ln(L+1) - ln L ≤ 1/L = e^{-ln L}`. -/
theorem knots_log : Knots (fun L : ℕ => Real.log L) 1 1 where
  mono := by
    intro L L' hLL'
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0
      simpa using Real.log_natCast_nonneg L'
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hLL')
  pos := by simp only [Nat.cast_ofNat]; exact Real.log_pos one_lt_two
  kappa_pos := one_pos
  gap_le := by
    intro L hL
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    show Real.log ((L + 1 : ℕ) : ℝ) - Real.log L ≤ 1 * Real.exp (-1 * Real.log L)
    rw [one_mul, neg_one_mul, Real.exp_neg, Real.exp_log hL0]
    have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    rw [hcast, ← Real.log_div (by linarith) hL0.ne']
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((L : ℝ) + 1) / L by positivity)
    have h2 : ((L : ℝ) + 1) / L - 1 = (L : ℝ)⁻¹ := by field_simp; ring
    linarith
  tendsto := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- **The staircase transform with `u_L = log₂ L` is `mellinOne (staircase F)`** (`Mellin.lean`),
for `Re s < -A`. -/
theorem mellinOne_staircase_eq_stairMellin {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + log2Knots L) ^ A) {s : ℂ} (hs : s.re < -A) :
    mellinOne (staircase F) s = stairMellin log2Knots F s := by
  have hK : 0 ≤ K := by
    have h1 := hF 2 le_rfl
    have h2 : 0 < (1 + log2Knots 2) ^ A := Real.rpow_pos_of_pos (by unfold log2Knots; norm_num) _
    by_contra hK
    have : K * (1 + log2Knots 2) ^ A < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hK) h2
    linarith [norm_nonneg (F 2)]
  -- the staircase integral converges
  have hb : ∀ u : ℝ, 1 < u → ‖staircase F u‖ ≤ K * 2 ^ A * u ^ A := by
    intro u hu
    unfold staircase
    set L := ⌊(2 : ℝ) ^ u⌋₊ with hLdef
    have h2u : (2 : ℝ) < 2 ^ u := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hu
    have hL2 : 2 ≤ L := Nat.le_floor (by exact_mod_cast h2u.le)
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hlogu : log2Knots L ≤ u := by
      unfold log2Knots
      rw [Real.logb_le_iff_le_rpow one_lt_two hL0]
      exact Nat.floor_le (by positivity)
    have hlog0 : 0 ≤ log2Knots L := Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ L))
    calc ‖F L‖ ≤ K * (1 + log2Knots L) ^ A := hF L hL2
      _ ≤ K * (2 * u) ^ A := by
          gcongr
          linarith
      _ = K * 2 ^ A * u ^ A := by rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
  have hint := staircase_mellin_convergent hb hs
  have hlim := mellinOne_staircase_tendsto F hint
  have hsum := (summable_norm_cellTerm knots_log2 hA hF hs).of_norm
  have hlim2 := hsum.hasSum.tendsto_sum_nat
  have heq : ∀ N : ℕ, ∑ n ∈ Finset.range N, cellTerm log2Knots F s (n + 2) =
      ∑ L ∈ Finset.Ico 2 (N + 2),
        F L * cellWeight s (Real.logb 2 L) (Real.logb 2 (L + 1 : ℕ)) := by
    intro N
    rw [Finset.sum_Ico_eq_sum_range, show N + 2 - 2 = N by omega]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show 2 + n = n + 2 by ring]
    unfold cellTerm
    have h0 : 0 < log2Knots (n + 2) := knots_log2.pos_of_two_le (by omega)
    have h1 : 0 < log2Knots (n + 2 + 1) := knots_log2.pos_of_two_le (by omega)
    rw [integral_cpow_sub_one h0 h1]
    rfl
  have hlim3 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, cellTerm log2Knots F s (n + 2)) atTop
      (𝓝 (mellinOne (staircase F) s)) := by
    simp_rw [heq]
    exact hlim.comp (tendsto_add_atTop_nat 2)
  exact tendsto_nhds_unique hlim3 hlim2

/-- **Main comparison (u_L = log₂ L).** For a sequence with `‖F_L‖ ≤ K (1 + log₂ L)^A`, the
Riemann-sum transform eq:MFB(s) and the staircase transform `mellinOne (staircase F)` of
`Mellin.lean` differ, on the half plane `Re s < -A` where both converge, by the entire function
`mellinCorrection log2Knots F`. In particular they have the same poles and residues. -/
theorem riemannMellin_sub_mellinOne_staircase {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + Real.logb 2 L) ^ A) :
    Differentiable ℂ (mellinCorrection log2Knots F) ∧
      ∀ s : ℂ, s.re < -A →
        riemannMellin log2Knots F s - mellinOne (staircase F) s = mellinCorrection log2Knots F s := by
  refine ⟨differentiable_mellinCorrection knots_log2 hA hF, fun s hs => ?_⟩
  rw [riemannMellin_eq_add knots_log2 hA hF hs, mellinOne_staircase_eq_stairMellin hA hF hs]
  ring

end MellinAveraging.DiscreteMellin

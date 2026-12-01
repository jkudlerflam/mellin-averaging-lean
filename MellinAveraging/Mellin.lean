import Mathlib

/-!
# Mellin transforms on `[1, ∞)` and shrinking-window averages

Formalizes the Mellin prescription of §2 and §3.2 and the window comparison at the end of
App. A.3 (`app:window`). Equation labels refer to the paper.

## Main results

* `integral_Ioi_one_cpow`, `mellinOne_cpow_neg`: `∫_1^∞ u^{s-k-1} du = -1/(s-k)` for
  `Re s < Re k` (the sign remark after `eq:f_B,k`).
* `mellinOne_expansion`, `mellinOne_remainder_differentiableOn`: if
  `F(u) = ∑_{k∈S} f_k u^{-k} + R(u)` with `|R(u)| ≤ C u^{-N-1}` for `u > 1`, then on the half plane
  where the integral converges, `M_F(s) = -∑ f_k/(s-k) + M_R(s)`, and `M_R` is holomorphic on
  `Re s < N+1`.
* `tendsto_residue`, `mellin_residue_extraction`: `(s-k) M_F(s) → -f_k` as `s → k` for this
  continuation, i.e. `f_k = -Res_{s=k} M_F` (`eq:f_B,k`).
* `mellin_coeff_unique`: the coefficients are determined by `M_F`: two decompositions
  `-∑ f_k/(s-k) + G` that agree on a left half plane have the same `f_k`.
* `integral_cpow_sub_one`, `tendsto_cellWeight_zero`, `integral_staircase`,
  `integral_staircase_log2`, `mellinOne_staircase_tendsto`: the staircase formula `eq:MFB(s)` for
  `F(u) = F_L` on `[u_L, u_{L+1})`, `u_L = log₂ L` (`eq:FB`), at every finite cutoff and as the limit
  of partial sums; the `s = 0` cell weight `log(u_{L+1}/u_L)` is the continuous extension.
* `norm_windowKernel_le`: the kernel estimate
  `|u^{s-1} - g_x'(u) g_x(u)^{s-1}| ≤ (|s-1| + η) (2u)^{|Re s|+2} e^{-ηu}` for
  `g_x(u) = u + x e^{-ηu}`, `|x| ≤ 1`, `u ≥ 2`.
* `integral_windowShift`: the change of variables `v = u + x w_η(u)` on `(2, ∞)`.
* `WindowHyp.exists_entire_mellin_windowAvg_sub`: for the window average `eq:Fbar` with the
  window `eq:window`, both `M_F` and `M_{F̄}` converge for `Re s < -A`, and there
  `M_{F̄}(s) - M_F(s)` equals the entire function `windowMellinDiff φ η F`.
* `WindowHyp.mellin_expansion_of_windowAvg`: if `F̄` has the large-`u` expansion to order `N`
  (the paper obtains this from `eq:selfavg` and the Airy expansion of `m_B`, which enter here as a
  hypothesis), then `M_F` itself equals `-∑ f_k/(s-k)` plus a function holomorphic on
  `Re s < N+1`.

## Conventions

`mellinOne F s` is the Bochner integral `∫_{(1,∞)} u^{s-1} F(u) du`; it agrees with Mathlib's
`mellin` of `F` restricted to `(1, ∞)` (`mellinOne_eq_mellin`). Analytic continuation is stated by
exhibiting an explicit holomorphic function that agrees with the convergent integral on a half
plane.

The window hypotheses (`WindowHyp`) are weaker than the paper's: the profile `φ` need only be
measurable, integrable, vanishing outside `[-1, 1]`, with `∫ φ = 1`; smoothness and positivity are
not used. `F` is measurable with `|F(v)| ≤ C (1+v)^A` for `v ≥ 0`, and `η > 0` is arbitrary. No large
cutoff `U` has to be chosen: `u ↦ u + x e^{-ηu}` is strictly increasing on `[1, ∞)` for every
`η > 0` and `|x| ≤ 1`, since `η e^{-ηu} < 1` there.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace MellinAveraging

/-! ### A holomorphy criterion for parameter integrals -/

/-- A parameter integral of functions holomorphic in `s` is holomorphic, provided the integrand
is dominated, locally uniformly in `s`, by an integrable function. Cauchy's estimate turns the
bound on the integrand into the bound on its `s`-derivative needed to differentiate under the
integral sign. -/
theorem differentiableOn_integral_of_dominated
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℂ → α → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hmeas : ∀ s ∈ V, AEStronglyMeasurable (f s) μ)
    (hdiff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun s => f s a) V)
    (hbound : ∀ s₀ ∈ V, ∃ r > 0, ∃ B : α → ℝ, Integrable B μ ∧
        ∀ᵐ a ∂μ, ∀ s ∈ closedBall s₀ r, ‖f s a‖ ≤ B a) :
    DifferentiableOn ℂ (fun s => ∫ a, f s a ∂μ) V := by
  intro s₀ hs₀
  obtain ⟨r, hr, B, hB, hfB⟩ := hbound s₀ hs₀
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV s₀ hs₀
  set ρ := min r (ε / 2) with hρ
  have hρpos : 0 < ρ := lt_min hr (half_pos hε)
  have hρV : closedBall s₀ ρ ⊆ V := fun z hz => hεV (mem_ball.2 (lt_of_le_of_lt
    (mem_closedBall.1 hz) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))))
  have hρr : closedBall s₀ ρ ⊆ closedBall s₀ r := closedBall_subset_closedBall (min_le_left _ _)
  set δ := ρ / 2 with hδdef
  have hδ : 0 < δ := half_pos hρpos
  have hsub : ∀ s ∈ ball s₀ δ, closedBall s δ ⊆ closedBall s₀ ρ := by
    intro s hs z hz
    rw [mem_closedBall] at hz ⊢
    rw [mem_ball] at hs
    calc dist z s₀ ≤ dist z s + dist s s₀ := dist_triangle _ _ _
      _ ≤ δ + δ := add_le_add hz hs.le
      _ = ρ := by rw [hδdef]; ring
  have hballV : ball s₀ δ ⊆ V := fun z hz =>
    hρV (ball_subset_closedBall (ball_subset_ball (half_le_self hρpos.le) hz))
  have hderiv_bound : ∀ᵐ a ∂μ, ∀ s ∈ ball s₀ δ, ‖deriv (fun z => f z a) s‖ ≤ B a / δ := by
    filter_upwards [hdiff, hfB] with a hda hBa
    intro s hs
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    · exact hda.diffContOnCl_ball ((hsub s hs).trans hρV)
    · intro z hz
      exact hBa z (hρr (hsub s hs (sphere_subset_closedBall hz)))
  have hhas : ∀ᵐ a ∂μ, ∀ s ∈ ball s₀ δ,
      HasDerivAt (fun z => f z a) (deriv (fun z => f z a) s) s := by
    filter_upwards [hdiff] with a hda
    intro s hs
    exact ((hda s (hballV hs)).differentiableAt (hV.mem_nhds (hballV hs))).hasDerivAt
  have hint : Integrable (f s₀) μ := by
    refine hB.mono' (hmeas s₀ hs₀) ?_
    filter_upwards [hfB] with a ha using ha s₀ (mem_closedBall_self hr.le)
  have hmeas' : AEStronglyMeasurable (fun a => deriv (fun z => f z a) s₀) μ := by
    let h : ℕ → ℝ := fun n => (δ / 2) * (1 / ((n : ℝ) + 1))
    have hpos : ∀ n, 0 < h n := fun n => by positivity
    have hlt : ∀ n, h n < δ := fun n => by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      calc h n = δ / 2 * (1 / ((n : ℝ) + 1)) := rfl
        _ ≤ δ / 2 * 1 := by gcongr
        _ < δ := by linarith
    let seq : ℕ → ℂ := fun n => s₀ + (h n : ℂ)
    have hseq_mem : ∀ n, seq n ∈ ball s₀ δ := fun n => by
      rw [mem_ball, dist_eq_norm]
      simp only [seq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hpos n)]
      exact hlt n
    have hseq_tend : Tendsto seq atTop (𝓝[≠] s₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto h atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (δ / 2)
          rw [mul_zero] at this
          exact this
        have := (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa [seq] using (tendsto_const_nhds (x := s₀)).add this
      · simp only [mem_compl_iff, mem_singleton_iff, seq, add_eq_left, Complex.ofReal_eq_zero]
        exact (hpos n).ne'
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a => slope (fun z => f z a) s₀ (seq n)) (fun n => ?_) ?_
    · simp only [slope_def_module]
      have := ((hmeas _ (hballV (hseq_mem n))).sub (hmeas s₀ hs₀)).const_smul ((seq n - s₀)⁻¹)
      exact this
    · filter_upwards [hhas] with a ha
      exact (hasDerivAt_iff_tendsto_slope.1 (ha s₀ (mem_ball_self hδ))).comp hseq_tend
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ hδ)
    (Filter.eventually_of_mem (hV.mem_nhds hs₀) hmeas) hint hmeas' hderiv_bound
    (hB.div_const δ) hhas
  exact key.2.differentiableAt.differentiableWithinAt

/-! ### Mellin transform of a power on `[1, ∞)` -/

/-- The Mellin transform on `[1, ∞)`, `M_F(s) = ∫_1^∞ u^{s-1} F(u) du` (§2, `eq:MFB(s)`). -/
def mellinOne (F : ℝ → ℂ) (s : ℂ) : ℂ := ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (s - 1) * F u

/-- `u ↦ u^{s-k-1}` is integrable on `(1, ∞)` when `Re s < Re k`. -/
theorem integrableOn_Ioi_one_cpow {s k : ℂ} (h : s.re < k.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - k - 1)) (Ioi 1) :=
  integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos

/-- `∫_1^∞ u^{s-k-1} du = -1/(s-k)` for `Re s < Re k` (the sign remark after
`eq:f_B,k`). -/
theorem integral_Ioi_one_cpow {s k : ℂ} (h : s.re < k.re) :
    ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (s - k - 1) = -1 / (s - k) := by
  have ha : (s - k - 1).re < -1 := by simp; linarith
  rw [integral_Ioi_cpow_of_lt ha one_pos]
  simp

/-- The Mellin transform on `[1, ∞)` of `u^{-k}` is `-1/(s-k)` for `Re s < Re k`. -/
theorem mellinOne_cpow_neg {s k : ℂ} (h : s.re < k.re) :
    mellinOne (fun u => (u : ℂ) ^ (-k)) s = -1 / (s - k) := by
  rw [mellinOne, ← integral_Ioi_one_cpow h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have : (u : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hu).ne'
  rw [← Complex.cpow_add _ _ this]
  ring_nf

/-- Measurability of `u ↦ u^z` on `ℝ`. -/
theorem measurable_ofReal_cpow (z : ℂ) : Measurable fun u : ℝ => (u : ℂ) ^ z :=
  Complex.measurable_ofReal.pow_const z

/-- Convergence of the Mellin integral on `(a, ∞)`, `a > 0`, for a function bounded by
`C u^c`: it converges absolutely when `Re s + c < 0`. -/
theorem integrableOn_cpow_mul_of_bound {G : ℝ → ℂ} {a c C : ℝ} (ha : 0 < a)
    (hG : AEStronglyMeasurable G (volume.restrict (Ioi a)))
    (hb : ∀ u, a < u → ‖G u‖ ≤ C * u ^ c) {s : ℂ} (hs : s.re + c < 0) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * G u) (Ioi a) := by
  have hint : IntegrableOn (fun u : ℝ => C * u ^ (s.re + c - 1)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ha).const_mul C
  refine hint.mono' ((measurable_ofReal_cpow _).aestronglyMeasurable.mul hG) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := ha.trans hu
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
  calc u ^ ((s - 1).re) * ‖G u‖ ≤ u ^ ((s - 1).re) * (C * u ^ c) := by
        gcongr; exact hb u hu
    _ = C * u ^ (s.re + c - 1) := by
        rw [Complex.sub_re, Complex.one_re, mul_left_comm, ← Real.rpow_add hu0]; ring_nf

/-! ### Residue extraction from a large-`u` expansion -/

/-- If `|R(u)| ≤ C u^{-a}` for `u > 1`, then `M_R` is holomorphic on the half plane `Re s < a`. -/
theorem mellinOne_differentiableOn_of_bound {R : ℝ → ℂ} {a C : ℝ}
    (hR : AEStronglyMeasurable R (volume.restrict (Ioi 1)))
    (hb : ∀ u, 1 < u → ‖R u‖ ≤ C * u ^ (-a)) :
    DifferentiableOn ℂ (mellinOne R) {s | s.re < a} := by
  have hV : IsOpen {s : ℂ | s.re < a} := isOpen_lt Complex.continuous_re continuous_const
  refine differentiableOn_integral_of_dominated hV (fun s _ => ?_) ?_ ?_
  · exact (measurable_ofReal_cpow _).aestronglyMeasurable.mul hR
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hu).ne'
    exact (((differentiable_id.sub_const 1).const_cpow (Or.inl hu0)).mul_const _).differentiableOn
  · intro s₀ hs₀
    simp only [mem_ofPred_eq] at hs₀
    set r := (a - s₀.re) / 2 with hr
    refine ⟨r, by rw [hr]; linarith, fun u => C * u ^ (s₀.re + r - 1 - a), ?_, ?_⟩
    · exact (integrableOn_Ioi_rpow_of_lt (by rw [hr]; linarith) one_pos).const_mul C
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro s hs
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hre : s.re ≤ s₀.re + r := by
        have h1 := Complex.abs_re_le_norm (s - s₀)
        rw [mem_closedBall, dist_eq_norm] at hs
        have h2 : s.re - s₀.re ≤ |(s - s₀).re| := by
          rw [Complex.sub_re]; exact le_abs_self _
        linarith
      have hRu := hb u hu
      have hC : 0 ≤ C * u ^ (-a) := (norm_nonneg _).trans hRu
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.one_re]
      calc u ^ (s.re - 1) * ‖R u‖ ≤ u ^ (s₀.re + r - 1) * (C * u ^ (-a)) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)) hRu (norm_nonneg _)
              (by positivity)
        _ = C * u ^ (s₀.re + r - 1 - a) := by
            rw [mul_left_comm, ← Real.rpow_add hu0]; ring_nf


/-- The remainder `R(u) = F(u) - ∑_{k∈S} f_k u^{-k}` after a finite large-`u` expansion. -/
def expansionRemainder (F : ℝ → ℂ) (S : Finset ℤ) (f : ℤ → ℂ) (u : ℝ) : ℂ :=
  F u - ∑ k ∈ S, f k * (u : ℂ) ^ (-(k : ℂ))

/-- **Pole decomposition.** If `F(u) = ∑_{k∈S} f_k u^{-k} + R(u)` with
`|R(u)| ≤ C u^{-N-1}` for `u > 1`, then wherever all terms converge (`Re s < k` for `k ∈ S` and
`Re s < N+1`) the Mellin integral of `F` converges and
`M_F(s) = -∑_{k∈S} f_k/(s-k) + M_R(s)`. -/
theorem mellinOne_expansion {F : ℝ → ℂ} {S : Finset ℤ} {f : ℤ → ℂ} {N : ℤ} {C : ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict (Ioi 1)))
    (hR : ∀ u : ℝ, 1 < u → ‖expansionRemainder F S f u‖ ≤ C * u ^ (-((N : ℝ) + 1)))
    {s : ℂ} (hsS : ∀ k ∈ S, s.re < k) (hsN : s.re < N + 1) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * F u) (Ioi 1) ∧
      mellinOne F s = -∑ k ∈ S, f k / (s - k) + mellinOne (expansionRemainder F S f) s := by
  set R := expansionRemainder F S f with hRdef
  have hRm : AEStronglyMeasurable R (volume.restrict (Ioi 1)) := by
    refine hF.sub ?_
    refine Finset.aestronglyMeasurable_fun_sum _ (fun k _ => ?_)
    exact ((measurable_ofReal_cpow _).aestronglyMeasurable).const_mul _
  have hRint : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * R u) (Ioi 1) :=
    integrableOn_cpow_mul_of_bound one_pos hRm hR (by linarith)
  have hk : ∀ k ∈ S, IntegrableOn (fun u : ℝ => f k * (u : ℂ) ^ (s - k - 1)) (Ioi 1) :=
    fun k hk => (integrableOn_Ioi_one_cpow (by simpa using hsS k hk)).const_mul _
  have heq : EqOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * F u)
      (fun u => ∑ k ∈ S, f k * (u : ℂ) ^ (s - k - 1) + (u : ℂ) ^ (s - 1) * R u) (Ioi 1) := by
    intro u hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hu).ne'
    simp only [hRdef, expansionRemainder, mul_sub, Finset.mul_sum]
    have : ∀ k ∈ S, (u : ℂ) ^ (s - 1) * (f k * (u : ℂ) ^ (-(k : ℂ))) =
        f k * (u : ℂ) ^ (s - k - 1) := by
      intro k _
      rw [mul_left_comm, ← Complex.cpow_add _ _ hu0]; ring_nf
    rw [Finset.sum_congr rfl this]; ring
  have hsum : IntegrableOn (fun u : ℝ => ∑ k ∈ S, f k * (u : ℂ) ^ (s - k - 1)) (Ioi 1) :=
    integrable_finsetSum _ hk
  refine ⟨(hsum.add hRint).congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [mellinOne, setIntegral_congr_fun measurableSet_Ioi heq, integral_add hsum hRint,
    integral_finsetSum _ hk]
  have : ∀ k ∈ S, ∫ u in Ioi (1:ℝ), f k * (u : ℂ) ^ (s - k - 1) = -(f k / (s - k)) := by
    intro k hk'
    rw [integral_const_mul, integral_Ioi_one_cpow (by simpa using hsS k hk')]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
  rfl

/-- `mellinOne F` is Mathlib's `mellin` of `F` restricted to `(1, ∞)`. -/
theorem mellinOne_eq_mellin (F : ℝ → ℂ) (s : ℂ) :
    mellinOne F s = mellin ((Ioi (1 : ℝ)).indicator F) s := by
  unfold mellinOne mellin
  have : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • (Ioi (1 : ℝ)).indicator F t =
      (Ioi (1 : ℝ)).indicator (fun t => (t : ℂ) ^ (s - 1) * F t) t := by
    intro t; by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi]
  norm_num

/-- **Holomorphic part.** The transform of the remainder `R = F - ∑ f_k u^{-k}` is
holomorphic on `Re s < N+1`. -/
theorem mellinOne_remainder_differentiableOn {F : ℝ → ℂ} {S : Finset ℤ} {f : ℤ → ℂ} {N : ℤ}
    {C : ℝ} (hF : AEStronglyMeasurable F (volume.restrict (Ioi 1)))
    (hR : ∀ u : ℝ, 1 < u → ‖expansionRemainder F S f u‖ ≤ C * u ^ (-((N : ℝ) + 1))) :
    DifferentiableOn ℂ (mellinOne (expansionRemainder F S f)) {s | s.re < N + 1} := by
  refine mellinOne_differentiableOn_of_bound ?_ hR
  refine hF.sub (Finset.aestronglyMeasurable_fun_sum _ (fun k _ => ?_))
  exact ((measurable_ofReal_cpow _).aestronglyMeasurable).const_mul _

/-- Residue of `-∑_{k∈S} f_k/(s-k) + G(s)` at `s = k₀ ∈ S`, for `G` continuous at `k₀`:
`(s - k₀)(…) → -f_{k₀}` as `s → k₀`, `s ≠ k₀`. -/
theorem tendsto_residue {S : Finset ℤ} {f : ℤ → ℂ} {G : ℂ → ℂ} {k₀ : ℤ} (hk₀ : k₀ ∈ S)
    (hG : ContinuousAt G k₀) :
    Tendsto (fun s : ℂ => (s - k₀) * (-∑ k ∈ S, f k / (s - k) + G s)) (𝓝[≠] (k₀ : ℂ))
      (𝓝 (-f k₀)) := by
  set H : ℂ → ℂ := fun s => -f k₀ + (-(∑ k ∈ S.erase k₀, f k * ((s - k₀) / (s - k)))
    + (s - k₀) * G s) with hH
  have hcont : Tendsto H (𝓝 (k₀ : ℂ)) (𝓝 (-f k₀)) := by
    have h1 : Tendsto (fun s : ℂ => ∑ k ∈ S.erase k₀, f k * ((s - k₀) / (s - k))) (𝓝 (k₀ : ℂ))
        (𝓝 (∑ k ∈ S.erase k₀, f k * (((k₀ : ℂ) - k₀) / ((k₀ : ℂ) - k)))) := by
      refine tendsto_finsetSum _ (fun k hk => ?_)
      have hne : (k₀ : ℂ) - k ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast (Finset.ne_of_mem_erase hk).symm
      exact tendsto_const_nhds.mul (((continuous_id.sub continuous_const).tendsto _).div
        ((continuous_id.sub continuous_const).tendsto _) hne)
    have h2 : Tendsto (fun s : ℂ => (s - k₀) * G s) (𝓝 (k₀ : ℂ)) (𝓝 (((k₀ : ℂ) - k₀) * G k₀)) :=
      ((continuous_id.sub continuous_const).tendsto _).mul hG
    have := tendsto_const_nhds (x := -f k₀) |>.add (h1.neg.add h2)
    simpa using this
  refine (tendsto_nhdsWithin_of_tendsto_nhds hcont).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - k₀ ≠ 0 := sub_ne_zero.2 hs
  simp only [hH]
  rw [← Finset.add_sum_erase S _ hk₀, mul_add, mul_neg, mul_add, mul_div_cancel₀ _ hs',
    Finset.mul_sum]
  have : ∀ k ∈ S.erase k₀, (s - k₀) * (f k / (s - k)) = f k * ((s - k₀) / (s - k)) := by
    intro k _; ring
  rw [Finset.sum_congr rfl this]
  ring

/-- **Residue extraction** (`eq:f_B,k`). The function `-∑_{j∈S} f_j/(s-j) + M_R(s)` equals `M_F(s)`
where the integral converges (`mellinOne_expansion`) and is meromorphic on `Re s < N+1`
(`mellinOne_remainder_differentiableOn`); times `(s - k)` it tends to `-f_k` as `s → k`. That is,
`f_k = -Res_{s=k} M_F`. -/
theorem mellin_residue_extraction {F : ℝ → ℂ} {S : Finset ℤ} {f : ℤ → ℂ} {N : ℤ} {C : ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict (Ioi 1)))
    (hR : ∀ u : ℝ, 1 < u → ‖expansionRemainder F S f u‖ ≤ C * u ^ (-((N : ℝ) + 1)))
    {k : ℤ} (hk : k ∈ S) (hkN : k ≤ N) :
    Tendsto (fun s : ℂ => (s - k) *
        (-∑ j ∈ S, f j / (s - j) + mellinOne (expansionRemainder F S f) s))
      (𝓝[≠] (k : ℂ)) (𝓝 (-f k)) := by
  refine tendsto_residue hk ?_
  refine ((mellinOne_remainder_differentiableOn hF hR).differentiableAt ?_).continuousAt
  refine (isOpen_lt Complex.continuous_re continuous_const).mem_nhds ?_
  simp only [mem_ofPred_eq, Complex.intCast_re]
  exact_mod_cast Int.lt_add_one_iff.2 hkN

/-- **Mellin coefficients are well defined.** If two decompositions
`-∑ f_k/(s-k) + G(s)` and `-∑ g_k/(s-k) + G'(s)`, with `G, G'` holomorphic on `Re s < N+1` and all
`k ∈ S` at most `N`, agree on some left half plane `Re s < σ₀`, then `f_k = g_k` for every
`k ∈ S`. (Identity theorem on the upper half of the strip, which avoids the real poles.) -/
theorem mellin_coeff_unique {S : Finset ℤ} {f g : ℤ → ℂ} {G G' : ℂ → ℂ} {N : ℤ} {σ₀ : ℝ}
    (hS : ∀ k ∈ S, k ≤ N)
    (hG : DifferentiableOn ℂ G {s | s.re < N + 1})
    (hG' : DifferentiableOn ℂ G' {s | s.re < N + 1})
    (hσ : σ₀ ≤ N + 1)
    (heq : ∀ s : ℂ, s.re < σ₀ →
      -∑ k ∈ S, f k / (s - k) + G s = -∑ k ∈ S, g k / (s - k) + G' s) :
    ∀ k ∈ S, f k = g k := by
  set D : ℂ → ℂ := fun s => (-∑ k ∈ S, f k / (s - k) + G s) - (-∑ k ∈ S, g k / (s - k) + G' s)
    with hD
  set P : Set ℂ := {s | s.re < N + 1 ∧ 0 < s.im} with hP
  have hPopen : IsOpen P :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hPconv : Convex ℝ P := by
    refine (convex_halfSpace_re_lt _).inter ?_
    exact convex_halfSpace_im_gt 0
  have hne : ∀ s ∈ P, ∀ k : ℤ, s - k ≠ 0 := by
    intro s hs k h
    have := congrArg Complex.im h
    simp at this
    linarith [hs.2]
  have hDdiff : DifferentiableOn ℂ D P := by
    have hsum : ∀ c : ℤ → ℂ, DifferentiableOn ℂ (fun s : ℂ => ∑ k ∈ S, c k / (s - k)) P := by
      intro c
      refine DifferentiableOn.fun_sum (fun k _ => ?_)
      exact (differentiableOn_const _).div (differentiableOn_id.sub_const _) (fun s hs => hne s hs k)
    have hPsub : P ⊆ {s : ℂ | s.re < N + 1} := fun s hs => hs.1
    exact (((hsum f).neg.add (hG.mono hPsub))).sub ((hsum g).neg.add (hG'.mono hPsub))
  set z₀ : ℂ := ((σ₀ - 1 : ℝ) : ℂ) + Complex.I with hz₀
  have hz₀P : z₀ ∈ P := by
    refine ⟨?_, ?_⟩ <;> simp [hz₀]; linarith
  have hDz₀ : D =ᶠ[𝓝 z₀] 0 := by
    have hopen : IsOpen {s : ℂ | s.re < σ₀} := isOpen_lt Complex.continuous_re continuous_const
    have hz : z₀ ∈ {s : ℂ | s.re < σ₀} := by simp [hz₀]
    filter_upwards [hopen.mem_nhds hz] with s hs
    simp only [hD, Pi.zero_apply]
    rw [heq s hs, sub_self]
  have hDzero : EqOn D 0 P :=
    (hDdiff.analyticOnNhd hPopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hPconv.isPreconnected hz₀P hDz₀
  intro k₀ hk₀
  have hlim1 := tendsto_residue (f := f) hk₀ (hG.continuousOn.continuousAt
    ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (by simp; exact_mod_cast Int.lt_add_one_iff.2 (hS k₀ hk₀))))
  have hlim2 := tendsto_residue (f := g) hk₀ (hG'.continuousOn.continuousAt
    ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (by simp; exact_mod_cast Int.lt_add_one_iff.2 (hS k₀ hk₀))))
  have hlim : Tendsto (fun s : ℂ => (s - k₀) * D s) (𝓝[≠] (k₀ : ℂ)) (𝓝 (-f k₀ - -g k₀)) := by
    refine (hlim1.sub hlim2).congr' (Eventually.of_forall fun s => ?_)
    simp only [hD]; ring
  have hcl : (k₀ : ℂ) ∈ closure P := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(k₀ : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · simp; exact_mod_cast Int.lt_add_one_iff.2 (hS k₀ hk₀)
    · simp; linarith
    · rw [dist_eq_norm]
      simp [abs_of_pos hε]
      linarith
  have : (𝓝[P] (k₀ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hPne : P ⊆ {(k₀ : ℂ)}ᶜ := fun s hs h => by
    rw [mem_singleton_iff] at h
    exact hne s hs k₀ (by rw [h]; ring)
  have hlimP := (hlim.mono_left (nhdsWithin_mono _ hPne))
  have hzero : Tendsto (fun s : ℂ => (s - k₀) * D s) (𝓝[P] (k₀ : ℂ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hDzero hs]; simp
  have := tendsto_nhds_unique hlimP hzero
  linear_combination -this

/-! ### The staircase formula `eq:MFB(s)` -/

/-- The Mellin weight of the cell `[a, b]`: `(b^s - a^s)/s`, and `log(b/a)` at `s = 0`. -/
def cellWeight (s : ℂ) (a b : ℝ) : ℂ :=
  if s = 0 then (Real.log (b / a) : ℂ) else ((b : ℂ) ^ s - (a : ℂ) ^ s) / s

/-- **One cell.** `∫_a^b u^{s-1} du = (b^s - a^s)/s` for `s ≠ 0`, and `log(b/a)` at
`s = 0` (`0 < a, b`). -/
theorem integral_cpow_sub_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ∫ u in a..b, (u : ℂ) ^ (s - 1) = cellWeight s a b := by
  by_cases hs : s = 0
  · subst hs
    simp only [cellWeight, ite_true, zero_sub]
    have : ∀ u : ℝ, (u : ℂ) ^ (-1 : ℂ) = ((u⁻¹ : ℝ) : ℂ) := by
      intro u; rw [Complex.cpow_neg_one, Complex.ofReal_inv]
    simp_rw [this]
    rw [intervalIntegral.integral_ofReal, integral_inv_of_pos ha hb]
  · have h0 : (0 : ℝ) ∉ uIcc a b := by
      rw [mem_uIcc]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
    have hr : s - 1 ≠ -1 := by intro h; apply hs; linear_combination h
    rw [integral_cpow (Or.inr ⟨hr, h0⟩), sub_add_cancel, cellWeight]; simp [hs]

/-- The `s = 0` cell weight `log(b/a)` is the continuous extension of `(b^s - a^s)/s`
(the remark after `eq:MFB(s)` at the end of App. A.3). -/
theorem tendsto_cellWeight_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun s : ℂ => ((b : ℂ) ^ s - (a : ℂ) ^ s) / s) (𝓝[≠] 0)
      (𝓝 (Real.log (b / a) : ℂ)) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd : HasDerivAt (fun s : ℂ => (b : ℂ) ^ s - (a : ℂ) ^ s)
      ((b : ℂ) ^ (0 : ℂ) * Complex.log b - (a : ℂ) ^ (0 : ℂ) * Complex.log a) 0 :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hb')).hasDerivAt.sub
      (Complex.hasStrictDerivAt_const_cpow (Or.inl ha')).hasDerivAt
  have := hasDerivAt_iff_tendsto_slope.1 hd
  have hval : (b : ℂ) ^ (0 : ℂ) * Complex.log b - (a : ℂ) ^ (0 : ℂ) * Complex.log a =
      (Real.log (b / a) : ℂ) := by
    rw [Complex.cpow_zero, Complex.cpow_zero, one_mul, one_mul, Real.log_div hb.ne' ha.ne',
      Complex.ofReal_sub, Complex.ofReal_log hb.le, Complex.ofReal_log ha.le]
  rw [hval] at this
  refine this.congr' (Eventually.of_forall fun s => ?_)
  simp [slope_def_module, div_eq_inv_mul]


/-- **Staircase formula, general knots.** For `F` constant equal to `c_L` on each cell `[t_L, t_{L+1})`,
`∫_{t_{L₀}}^{t_{L₁}} u^{s-1} F(u) du = ∑_{L₀ ≤ L < L₁} c_L · cellWeight s t_L t_{L+1}`. -/
theorem integral_staircase {t : ℕ → ℝ} {c : ℕ → ℂ} {F : ℝ → ℂ} {L₀ L₁ : ℕ} (hL : L₀ ≤ L₁)
    (ht0 : ∀ L, L₀ ≤ L → 0 < t L) (hmono : ∀ L, L₀ ≤ L → t L ≤ t (L + 1))
    (hF : ∀ L, L₀ ≤ L → L < L₁ → ∀ u ∈ Ico (t L) (t (L + 1)), F u = c L) (s : ℂ) :
    ∫ u in t L₀..t L₁, (u : ℂ) ^ (s - 1) * F u =
      ∑ L ∈ Finset.Ico L₀ L₁, c L * cellWeight s (t L) (t (L + 1)) := by
  have hcell : ∀ L ∈ Ico L₀ L₁, EqOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * F u)
      (fun u : ℝ => c L * (u : ℂ) ^ (s - 1)) (Ioo (t L) (t (L + 1))) := by
    intro L hL u hu
    simp only
    rw [hF L hL.1 hL.2 u (Ioo_subset_Ico_self hu), mul_comm]
  have hpos : ∀ L ∈ Ico L₀ L₁, 0 < t L ∧ 0 < t (L + 1) := fun L hL =>
    ⟨ht0 L hL.1, ht0 (L + 1) (hL.1.trans (Nat.le_succ L))⟩
  have hcontint : ∀ L ∈ Ico L₀ L₁,
      IntervalIntegrable (fun u : ℝ => c L * (u : ℂ) ^ (s - 1)) volume (t L) (t (L + 1)) := by
    intro L hL
    refine (ContinuousOn.intervalIntegrable ?_)
    refine continuousOn_const.mul (fun u hu => ?_)
    have hu0 : 0 < u := by
      rcases mem_uIcc.1 hu with h | h
      · exact (hpos L hL).1.trans_le h.1
      · exact (hpos L hL).2.trans_le h.1
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu0.ne')).continuousWithinAt
  have hcellint : ∀ L ∈ Ico L₀ L₁, ∫ u in t L..t (L + 1), (u : ℂ) ^ (s - 1) * F u =
      c L * cellWeight s (t L) (t (L + 1)) := by
    intro L hL
    rw [intervalIntegral.integral_of_le (hmono L hL.1), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (hcell L hL), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hmono L hL.1), intervalIntegral.integral_const_mul,
      integral_cpow_sub_one (hpos L hL).1 (hpos L hL).2]
  have hint : ∀ L ∈ Ico L₀ L₁,
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s - 1) * F u) volume (t L) (t (L + 1)) := by
    intro L hL
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hmono L hL.1),
      integrableOn_Ioc_iff_integrableOn_Ioo]
    have := (hcontint L hL)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hmono L hL.1),
      integrableOn_Ioc_iff_integrableOn_Ioo] at this
    exact this.congr_fun (hcell L hL).symm measurableSet_Ioo
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hL hint]
  exact Finset.sum_congr rfl (fun L hL => hcellint L (Finset.mem_Ico.1 hL))

/-- The rank staircase `eq:FB`: `F(u) = F_L` for `u_L ≤ u < u_{L+1}`, `u_L = log₂ L`,
written as `F_{⌊2^u⌋}`. -/
def staircase (Fseq : ℕ → ℂ) (u : ℝ) : ℂ := Fseq ⌊(2 : ℝ) ^ u⌋₊

/-- The staircase is measurable. -/
theorem measurable_staircase (Fseq : ℕ → ℂ) : Measurable (staircase Fseq) :=
  measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.pow measurable_id))

/-- On the cell `[log₂ L, log₂ (L+1))` the staircase takes the value `F_L` (`eq:FB`). -/
theorem staircase_eq {Fseq : ℕ → ℂ} {L : ℕ} (hL : 1 ≤ L) {u : ℝ}
    (hu : u ∈ Ico (Real.logb 2 L) (Real.logb 2 (L + 1 : ℕ))) : staircase Fseq u = Fseq L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  unfold staircase
  congr 1
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · calc (L : ℝ) = (2 : ℝ) ^ Real.logb 2 L := (Real.rpow_logb (by norm_num) (by norm_num) hL0).symm
      _ ≤ (2 : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu.1
  · calc (2 : ℝ) ^ u < (2 : ℝ) ^ Real.logb 2 ((L + 1 : ℕ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hu.2
      _ = ((L + 1 : ℕ) : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hL1
      _ = (L : ℝ) + 1 := by push_cast; ring

/-- **`eq:MFB(s)` up to a cutoff.** With `u_L = log₂ L`,
`∫_1^{u_{L₁}} u^{s-1} F(u) du = ∑_{2 ≤ L < L₁} F_L · cellWeight s u_L u_{L+1}`. -/
theorem integral_staircase_log2 (Fseq : ℕ → ℂ) {L₁ : ℕ} (hL₁ : 2 ≤ L₁) (s : ℂ) :
    ∫ u in (1 : ℝ)..Real.logb 2 L₁, (u : ℂ) ^ (s - 1) * staircase Fseq u =
      ∑ L ∈ Finset.Ico 2 L₁, Fseq L * cellWeight s (Real.logb 2 L) (Real.logb 2 (L + 1 : ℕ)) := by
  have h1 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by simp
  have := integral_staircase (t := fun L : ℕ => Real.logb 2 L) (c := Fseq)
    (F := staircase Fseq) hL₁ (fun L hL => Real.logb_pos (by norm_num) (by exact_mod_cast hL))
    (fun L hL => Real.logb_le_logb_of_le (by norm_num) (by
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL
      linarith) (by push_cast; linarith))
    (fun L hL _ u hu => staircase_eq (by omega) hu) s
  simpa [h1] using this


/-- **`eq:MFB(s)`.** Where the Mellin integral of the staircase converges, the partial
sums `∑_{2 ≤ L < L₁} F_L (u_{L+1}^s - u_L^s)/s` converge to `M_F(s)` as `L₁ → ∞`. -/
theorem mellinOne_staircase_tendsto (Fseq : ℕ → ℂ) {s : ℂ}
    (hint : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * staircase Fseq u) (Ioi 1)) :
    Tendsto (fun L₁ : ℕ => ∑ L ∈ Finset.Ico 2 L₁,
        Fseq L * cellWeight s (Real.logb 2 L) (Real.logb 2 (L + 1 : ℕ)))
      atTop (𝓝 (mellinOne (staircase Fseq) s)) := by
  have hlog : Tendsto (fun L₁ : ℕ => Real.logb 2 (L₁ : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine (intervalIntegral_tendsto_integral_Ioi 1 hint hlog).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L₁ hL₁
  exact integral_staircase_log2 Fseq hL₁ s

/-- A staircase growing at most like `u^A` has a convergent Mellin integral for `Re s < -A`. -/
theorem staircase_mellin_convergent {Fseq : ℕ → ℂ} {A C : ℝ}
    (hb : ∀ u : ℝ, 1 < u → ‖staircase Fseq u‖ ≤ C * u ^ A) {s : ℂ} (hs : s.re < -A) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * staircase Fseq u) (Ioi 1) :=
  integrableOn_cpow_mul_of_bound one_pos (measurable_staircase Fseq).aestronglyMeasurable hb
    (by linarith)


/-! ### Shrinking-window averages leave the Mellin poles unchanged -/

/-- The shrinking window `w_η(u) = e^{-η u}` (eq:window). -/
def window (η u : ℝ) : ℝ := Real.exp (-η * u)

/-- The window is positive. -/
theorem window_pos (η u : ℝ) : 0 < window η u := Real.exp_pos _

/-- The window is at most `1` for `u ≥ 0`. -/
theorem window_le_one {η u : ℝ} (hη : 0 < η) (hu : 0 ≤ u) : window η u ≤ 1 := by
  unfold window; rw [Real.exp_le_one_iff]; nlinarith

/-- The window is continuous. -/
theorem continuous_window (η : ℝ) : Continuous (window η) := by
  unfold window; fun_prop

/-- `|w_η'(u)| = η e^{-ηu} < 1` for `u ≥ 1` and every `η > 0`, so `u ↦ u + x w_η(u)` is
increasing on `[1, ∞)` for `|x| ≤ 1`. -/
theorem eta_mul_window_lt_one {η u : ℝ} (hη : 0 < η) (hu : 1 ≤ u) : η * window η u < 1 := by
  unfold window
  have h1 : η * u + 1 < Real.exp (η * u) := Real.add_one_lt_exp (by positivity)
  have h2 : Real.exp (-η * u) * Real.exp (η * u) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : η ≤ η * u := le_mul_of_one_le_right hη.le hu
  have h4 : 0 < Real.exp (-η * u) := Real.exp_pos _
  nlinarith

/-- Monotonicity of `t^e` in both `t ≥ 1` and the exponent. -/
theorem rpow_le_of_one_le {t T e E : ℝ} (ht : 1 ≤ t) (htT : t ≤ T) (he : e ≤ E) (hE : 0 ≤ E) :
    t ^ e ≤ T ^ E :=
  (Real.rpow_le_rpow_of_exponent_le ht he).trans (Real.rpow_le_rpow (by linarith) htT hE)

/-- The kernel difference `k_{x,s}(u) = u^{s-1} - g_x'(u) g_x(u)^{s-1}`, with
`g_x(u) = u + x w_η(u)` and `g_x'(u) = 1 - x η w_η(u)`. -/
def windowKernel (η x : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ (s - 1) - ((1 - x * η * window η u : ℝ) : ℂ) * ((u + x * window η u : ℝ) : ℂ) ^ (s - 1)

/-- Mean value bound for `t ↦ t^{s-1}` on `[1, T]`. -/
theorem norm_cpow_sub_cpow_le {s : ℂ} {u v T : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (huT : u ≤ T)
    (hvT : v ≤ T) :
    ‖(u : ℂ) ^ (s - 1) - (v : ℂ) ^ (s - 1)‖ ≤ ‖s - 1‖ * T ^ (|s.re| + 2) * |u - v| := by
  have hderiv : ∀ t ∈ Icc (1 : ℝ) T, HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (s - 1))
      ((s - 1) * (t : ℂ) ^ (s - 1 - 1)) (Icc 1 T) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    exact ((Complex.hasStrictDerivAt_cpow_const (c := s - 1)
      (Complex.ofReal_mem_slitPlane.2 ht0)).hasDerivAt.comp_ofReal).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc (1 : ℝ) T, ‖(s - 1) * (t : ℂ) ^ (s - 1 - 1)‖ ≤
      ‖s - 1‖ * T ^ (|s.re| + 2) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    gcongr
    apply rpow_le_of_one_le ht.1 ht.2 _ (by positivity)
    simp only [Complex.sub_re, Complex.one_re]
    linarith [le_abs_self s.re]
  have := (convex_Icc (1 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (⟨hv, hvT⟩ : v ∈ Icc 1 T) (⟨hu, huT⟩ : u ∈ Icc 1 T)
  simpa [Real.norm_eq_abs] using this

/-- **Kernel estimate.** For `u ≥ 2`, `|x| ≤ 1` and every `s`,
`|u^{s-1} - g_x'(u) g_x(u)^{s-1}| ≤ (|s-1| + η) (2u)^{|Re s|+2} e^{-η u}`. -/
theorem norm_windowKernel_le {η x u : ℝ} (hη : 0 < η) (hx : |x| ≤ 1) (hu : 2 ≤ u) (s : ℂ) :
    ‖windowKernel η x s u‖ ≤ (‖s - 1‖ + η) * (2 * u) ^ (|s.re| + 2) * window η u := by
  set w := window η u with hw
  have hw0 : 0 < w := window_pos η u
  have hw1 : w ≤ 1 := window_le_one hη (by linarith)
  set v := u + x * w with hv
  have hxw : |x * w| ≤ w := by
    rw [abs_mul, abs_of_pos hw0]; nlinarith [abs_nonneg x]
  have hv1 : 1 ≤ v := by
    have := neg_abs_le (x * w); linarith
  have hv2 : v ≤ 2 * u := by
    have := le_abs_self (x * w); linarith
  have hsplit : windowKernel η x s u = ((u : ℂ) ^ (s - 1) - (v : ℂ) ^ (s - 1)) +
      ((x * η * w : ℝ) : ℂ) * (v : ℂ) ^ (s - 1) := by
    simp only [windowKernel, ← hw, ← hv]; push_cast; ring
  rw [hsplit]
  have hP : 0 ≤ (2 * u) ^ (|s.re| + 2) := by positivity
  have h1 : ‖(u : ℂ) ^ (s - 1) - (v : ℂ) ^ (s - 1)‖ ≤ ‖s - 1‖ * (2 * u) ^ (|s.re| + 2) * w := by
    refine (norm_cpow_sub_cpow_le (by linarith) hv1 (by linarith) hv2).trans ?_
    have : |u - v| ≤ w := by rw [hv]; simpa [abs_neg] using hxw
    gcongr
  have h2 : ‖((x * η * w : ℝ) : ℂ) * (v : ℂ) ^ (s - 1)‖ ≤ η * (2 * u) ^ (|s.re| + 2) * w := by
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      Real.norm_eq_abs]
    have hvp : v ^ (s - 1).re ≤ (2 * u) ^ (|s.re| + 2) := by
      apply rpow_le_of_one_le hv1 hv2 _ (by positivity)
      simp only [Complex.sub_re, Complex.one_re]
      linarith [le_abs_self s.re]
    have hxηw : |x * η * w| ≤ η * w := by
      rw [abs_mul, abs_mul, abs_of_pos hη, abs_of_pos hw0]
      calc |x| * η * w = |x| * (η * w) := by ring
        _ ≤ 1 * (η * w) := by gcongr
        _ = η * w := one_mul _
    calc |x * η * w| * v ^ (s - 1).re ≤ (η * w) * (2 * u) ^ (|s.re| + 2) :=
          mul_le_mul hxηw hvp (by positivity) (by positivity)
      _ = η * (2 * u) ^ (|s.re| + 2) * w := by ring
  calc _ ≤ ‖(u : ℂ) ^ (s - 1) - (v : ℂ) ^ (s - 1)‖ + ‖((x * η * w : ℝ) : ℂ) * (v : ℂ) ^ (s - 1)‖ :=
        norm_add_le _ _
    _ ≤ ‖s - 1‖ * (2 * u) ^ (|s.re| + 2) * w + η * (2 * u) ^ (|s.re| + 2) * w := add_le_add h1 h2
    _ = (‖s - 1‖ + η) * (2 * u) ^ (|s.re| + 2) * w := by ring


/-- Derivative of the shift `g_x(u) = u + x w_η(u)`: `g_x'(u) = 1 - x η w_η(u)`. -/
theorem hasDerivAt_windowShift (η x u : ℝ) :
    HasDerivAt (fun u => u + x * window η u) (1 - x * η * window η u) u := by
  have h1 : HasDerivAt (fun u : ℝ => -η * u) (-η) u := by
    simpa using (hasDerivAt_id' u).const_mul (-η)
  have h3 := (hasDerivAt_id' u).add ((h1.exp).const_mul x)
  unfold window
  convert h3 using 1
  ring

/-- `g_x' > 0` on `[1, ∞)` for `|x| ≤ 1`. -/
theorem windowShift_deriv_pos {η x u : ℝ} (hη : 0 < η) (hx : |x| ≤ 1) (hu : 1 ≤ u) :
    0 < 1 - x * η * window η u := by
  have h1 := eta_mul_window_lt_one hη hu
  have hw := window_pos η u
  have : x * η * window η u ≤ η * window η u := by
    calc x * η * window η u ≤ |x| * (η * window η u) := by
          rw [← mul_assoc]; gcongr; exact le_abs_self x
      _ ≤ 1 * (η * window η u) := by gcongr
      _ = η * window η u := one_mul _
  linarith

/-- `g_x` is strictly increasing on `[1, ∞)` for `|x| ≤ 1`. -/
theorem windowShift_strictMonoOn {η x : ℝ} (hη : 0 < η) (hx : |x| ≤ 1) :
    StrictMonoOn (fun u => u + x * window η u) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ (fun u hu => ?_)
  · exact (continuous_id.add (continuous_const.mul (continuous_window η))).continuousOn
  · rw [interior_Ici] at hu
    rw [(hasDerivAt_windowShift η x u).deriv]
    exact windowShift_deriv_pos hη hx (le_of_lt hu)

/-- `g_x` maps `(2, ∞)` onto `(g_x(2), ∞)`. -/
theorem windowShift_image {η x : ℝ} (hη : 0 < η) (hx : |x| ≤ 1) :
    (fun u => u + x * window η u) '' Ioi 2 = Ioi (2 + x * window η 2) := by
  have hmono := windowShift_strictMonoOn hη hx
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hmono (show (1 : ℝ) ≤ 2 by norm_num) (show (1 : ℝ) ≤ u by linarith [mem_Ioi.1 hu]) hu
  · intro hy
    rw [mem_Ioi] at hy
    have hw2 : |x * window η 2| ≤ 1 := by
      rw [abs_mul, abs_of_pos (window_pos η 2)]
      calc |x| * window η 2 ≤ 1 * 1 :=
            mul_le_mul hx (window_le_one hη (by norm_num)) (window_pos η 2).le zero_le_one
        _ = 1 := one_mul 1
    have hy1 : 1 < y := by have := neg_abs_le (x * window η 2); linarith
    set b := y + 2 with hb
    have hfb : y ≤ b + x * window η b := by
      have h1 : |x * window η b| ≤ 1 := by
        rw [abs_mul, abs_of_pos (window_pos η b)]
        calc |x| * window η b ≤ 1 * 1 :=
              mul_le_mul hx (window_le_one hη (by linarith)) (window_pos η b).le zero_le_one
          _ = 1 := one_mul 1
      have := neg_abs_le (x * window η b); linarith
    have hcont : ContinuousOn (fun u => u + x * window η u) (Icc 2 b) :=
      (continuous_id.add (continuous_const.mul (continuous_window η))).continuousOn
    obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc (by linarith) hcont ⟨hy.le, hfb⟩
    refine ⟨c, ?_, hcy⟩
    rcases eq_or_lt_of_le hc.1 with h | h
    · subst h; simp only at hcy; linarith
    · exact h

/-- **Change of variables** `v = g_x(u) = u + x w_η(u)` on `(2, ∞)`:
`∫_2^∞ g_x'(u) G(g_x u) du = ∫_{g_x(2)}^∞ G(v) dv` for any `G` (no integrability needed). -/
theorem integral_windowShift {η x : ℝ} (hη : 0 < η) (hx : |x| ≤ 1) (G : ℝ → ℂ) :
    ∫ u in Ioi (2 : ℝ), ((1 - x * η * window η u : ℝ) : ℂ) * G (u + x * window η u) =
      ∫ v in Ioi (2 + x * window η 2), G v := by
  rw [← windowShift_image hη hx, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (hasDerivAt_windowShift η x u).hasDerivWithinAt)
    ((windowShift_strictMonoOn hη hx).injOn.mono (Ioi_subset_Ici (by norm_num)))]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  rw [abs_of_pos (windowShift_deriv_pos hη hx (by linarith [mem_Ioi.1 hu])), Complex.real_smul]

/-- `(2u)^m e^{-ηu}` is integrable on `(2, ∞)`. -/
theorem integrableOn_two_mul_rpow_exp {η m : ℝ} (hη : 0 < η) (hm : 0 ≤ m) :
    IntegrableOn (fun u : ℝ => (2 * u) ^ m * Real.exp (-η * u)) (Ioi 2) := by
  have : IntegrableOn (fun u : ℝ => (2 : ℝ) ^ m * (u ^ m * Real.exp (-η * u ^ (1 : ℝ))))
      (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < m) one_pos hη).const_mul _
  refine (this.mono_set (Ioi_subset_Ioi (by norm_num))).congr_fun (fun u hu => ?_)
    measurableSet_Ioi
  have hu0 : 0 ≤ u := by linarith [mem_Ioi.1 hu]
  show (2 : ℝ) ^ m * (u ^ m * Real.exp (-η * u ^ (1 : ℝ))) = (2 * u) ^ m * Real.exp (-η * u)
  rw [Real.rpow_one, Real.mul_rpow (by norm_num) hu0, mul_assoc]


/-- `|Re s| ≤ |Re s₀| + r` on the closed disc of radius `r` about `s₀`. -/
theorem abs_re_le_of_mem_closedBall {s s₀ : ℂ} {r : ℝ} (hs : s ∈ closedBall s₀ r) :
    |s.re| ≤ |s₀.re| + r := by
  rw [mem_closedBall, dist_eq_norm] at hs
  have h1 := Complex.abs_re_le_norm (s - s₀)
  have h2 := abs_sub_abs_le_abs_sub s.re s₀.re
  rw [Complex.sub_re] at h1
  linarith

/-- `|s - 1| ≤ |s₀ - 1| + r` on the closed disc of radius `r` about `s₀`. -/
theorem norm_sub_one_le_of_mem_closedBall {s s₀ : ℂ} {r : ℝ} (hs : s ∈ closedBall s₀ r) :
    ‖s - 1‖ ≤ ‖s₀ - 1‖ + r := by
  rw [mem_closedBall, dist_eq_norm] at hs
  calc ‖s - 1‖ = ‖(s - s₀) + (s₀ - 1)‖ := by ring_nf
    _ ≤ ‖s - s₀‖ + ‖s₀ - 1‖ := norm_add_le _ _
    _ ≤ ‖s₀ - 1‖ + r := by linarith

/-- Holomorphy of `s ↦ ∫_{(a,b]} v^{s-1} G(v) dv` for `[a,b] ⊆ [1,3]` and bounded `G`. -/
theorem differentiable_setIntegral_Ioc {a b K : ℝ} (ha : 1 ≤ a) (hb : b ≤ 3) {G : ℝ → ℂ}
    (hG : AEStronglyMeasurable G (volume.restrict (Ioc a b)))
    (hGb : ∀ v ∈ Ioc a b, ‖G v‖ ≤ K) :
    Differentiable ℂ (fun s : ℂ => ∫ v in Ioc a b, (v : ℂ) ^ (s - 1) * G v) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  rw [← differentiableOn_univ]
  refine differentiableOn_integral_of_dominated isOpen_univ
    (fun s _ => (measurable_ofReal_cpow _).aestronglyMeasurable.mul hG) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hv.1])
    exact (((differentiable_id.sub_const 1).const_cpow (Or.inl hv0)).mul_const _).differentiableOn
  · intro s₀ _
    refine ⟨1, one_pos, fun _ => 3 ^ (|s₀.re| + 2) * K, integrable_const _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv s hs
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hv.1])]
    have hre : (s - 1).re ≤ |s₀.re| + 2 := by
      have := abs_re_le_of_mem_closedBall hs
      simp only [Complex.sub_re, Complex.one_re]
      linarith [le_abs_self s.re]
    have hK : 0 ≤ K := (norm_nonneg _).trans (hGb v hv)
    exact mul_le_mul (rpow_le_of_one_le (by linarith [hv.1]) (by linarith [hv.2]) hre
      (by positivity)) (hGb v hv) (norm_nonneg _) (by positivity)

/-- Holomorphy of `s ↦ ∫_a^b v^{s-1} G(v) dv` for `a, b ∈ [1,3]` and bounded measurable `G`. -/
theorem differentiable_intervalIntegral_cpow {a b K : ℝ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3)
    (hb1 : 1 ≤ b) (hb3 : b ≤ 3) {G : ℝ → ℂ} (hG : Measurable G)
    (hGb : ∀ v ∈ Icc (1 : ℝ) 3, ‖G v‖ ≤ K) :
    Differentiable ℂ (fun s : ℂ => ∫ v in a..b, (v : ℂ) ^ (s - 1) * G v) := by
  have h1 := differentiable_setIntegral_Ioc ha1 hb3 hG.aestronglyMeasurable
    (fun v hv => hGb v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have h2 := differentiable_setIntegral_Ioc hb1 ha3 hG.aestronglyMeasurable
    (fun v hv => hGb v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  exact h1.sub h2

/-- The window average `F̄_η(u) = ∫ φ(x) F(u + x w_η(u)) dx` (eq:Fbar). -/
def windowAvg (φ : ℝ → ℝ) (η : ℝ) (F : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ x, (φ x : ℂ) * F (u + x * window η u)

/-- Hypotheses of the window comparison (App. A.3). These are weaker than the paper's:
no smoothness or positivity of `φ` is used, and `η > 0` is arbitrary. -/
structure WindowHyp (φ : ℝ → ℝ) (η : ℝ) (F : ℝ → ℂ) (A C : ℝ) : Prop where
  /-- The window `w_η(u) = e^{-ηu}` shrinks (`eq:window` takes `η = 1/10`). -/
  eta_pos : 0 < η
  /-- The profile `φ` is measurable. -/
  phi_meas : Measurable φ
  /-- The profile `φ` is integrable. -/
  phi_int : Integrable φ
  /-- The profile `φ` vanishes outside `[-1, 1]`. -/
  phi_supp : ∀ x, φ x ≠ 0 → |x| ≤ 1
  /-- The profile is normalized, `∫ φ = 1`. -/
  phi_one : ∫ x, φ x = 1
  /-- The observable `F` is measurable (e.g. the staircase `eq:FB`). -/
  F_meas : Measurable F
  /-- The growth exponent is nonnegative (no loss of generality). -/
  A_nonneg : 0 ≤ A
  /-- `F` grows at most like a power: `|F(v)| ≤ C (1 + v)^A` for `v ≥ 0` (cf. `eq:ZdZbound`). -/
  F_bound : ∀ v, 0 ≤ v → ‖F v‖ ≤ C * (1 + v) ^ A

namespace WindowHyp

variable {φ : ℝ → ℝ} {η : ℝ} {F : ℝ → ℂ} {A C : ℝ}

/-- The growth constant is nonnegative. -/
theorem C_nonneg (h : WindowHyp φ η F A C) : 0 ≤ C := by
  have h0 := (norm_nonneg _).trans (h.F_bound 0 le_rfl)
  simpa using h0

/-- Power bound for `F` near `u`: `|F(v)| ≤ C 3^A u^A` for `0 ≤ v ≤ u + 1`, `u ≥ 1`. -/
theorem F_bound_near (h : WindowHyp φ η F A C) {u v : ℝ} (hu : 1 ≤ u) (hv0 : 0 ≤ v)
    (hv : v ≤ u + 1) : ‖F v‖ ≤ C * 3 ^ A * u ^ A := by
  have hC := h.C_nonneg
  calc ‖F v‖ ≤ C * (1 + v) ^ A := h.F_bound v hv0
    _ ≤ C * (3 * u) ^ A :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) h.A_nonneg) hC
    _ = C * 3 ^ A * u ^ A := by rw [Real.mul_rpow (by norm_num) (by linarith)]; ring

/-- For `|x| ≤ 1` and `u ≥ 1`, the shifted point `u + x w_η(u)` lies in `[u - 1, u + 1]`. -/
theorem shift_mem (h : WindowHyp φ η F A C) {x u : ℝ} (hx : |x| ≤ 1) (hu : 1 ≤ u) :
    u - 1 ≤ u + x * window η u ∧ u + x * window η u ≤ u + 1 := by
  have hw1 := window_le_one h.eta_pos (by linarith : (0 : ℝ) ≤ u)
  have hw0 := window_pos η u
  have : |x * window η u| ≤ 1 := by
    rw [abs_mul, abs_of_pos hw0]
    calc |x| * window η u ≤ 1 * 1 := mul_le_mul hx hw1 hw0.le zero_le_one
      _ = 1 := one_mul 1
  constructor
  · have := neg_abs_le (x * window η u); linarith
  · have := le_abs_self (x * window η u); linarith

/-- Power bound for `F` at the shifted point. -/
theorem F_shift_bound (h : WindowHyp φ η F A C) {x u : ℝ} (hx : |x| ≤ 1) (hu : 1 ≤ u) :
    ‖F (u + x * window η u)‖ ≤ C * 3 ^ A * u ^ A :=
  h.F_bound_near hu (by linarith [(h.shift_mem hx hu).1]) (h.shift_mem hx hu).2

/-- The window average is measurable. -/
theorem measurable_windowAvg (h : WindowHyp φ η F A C) : Measurable (windowAvg φ η F) := by
  have hm : StronglyMeasurable
      (Function.uncurry fun u x => (φ x : ℂ) * F (u + x * window η u)) := by
    apply Measurable.stronglyMeasurable
    show Measurable fun p : ℝ × ℝ => (φ p.2 : ℂ) * F (p.1 + p.2 * window η p.1)
    exact (Complex.measurable_ofReal.comp (h.phi_meas.comp measurable_snd)).mul
      (h.F_meas.comp (measurable_fst.add (measurable_snd.mul
        ((continuous_window η).measurable.comp measurable_fst))))
  exact (hm.integral_prod_right (ν := volume)).measurable

/-- The window average grows at most like `u^A`. -/
theorem windowAvg_bound (h : WindowHyp φ η F A C) {u : ℝ} (hu : 1 ≤ u) :
    ‖windowAvg φ η F u‖ ≤ (∫ x, |φ x|) * (C * 3 ^ A * u ^ A) := by
  unfold windowAvg
  calc ‖∫ x, (φ x : ℂ) * F (u + x * window η u)‖ ≤ ∫ x, |φ x| * (C * 3 ^ A * u ^ A) := by
        refine norm_integral_le_of_norm_le (h.phi_int.abs.mul_const _)
          (Eventually.of_forall fun x => ?_)
        by_cases hx : φ x = 0
        · simp [hx]
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (h.F_shift_bound (h.phi_supp x hx) hu) (abs_nonneg _)
    _ = (∫ x, |φ x|) * (C * 3 ^ A * u ^ A) := integral_mul_const _ _

/-- `M_F(s)` converges for `Re s < -A`. -/
theorem integrableOn_mellin_F (h : WindowHyp φ η F A C) {s : ℂ} (hs : s.re < -A) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * F u) (Ioi 1) :=
  integrableOn_cpow_mul_of_bound one_pos h.F_meas.aestronglyMeasurable
    (fun u hu => h.F_bound_near hu.le (by linarith) (by linarith)) (by linarith)

/-- `M_{F̄}(s)` converges for `Re s < -A`. -/
theorem integrableOn_mellin_windowAvg (h : WindowHyp φ η F A C) {s : ℂ} (hs : s.re < -A) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * windowAvg φ η F u) (Ioi 1) :=
  integrableOn_cpow_mul_of_bound (C := (∫ x, |φ x|) * (C * 3 ^ A)) one_pos
    h.measurable_windowAvg.aestronglyMeasurable
    (fun u hu => (h.windowAvg_bound hu.le).trans (le_of_eq (by ring))) (by linarith)


end WindowHyp

/-- Integrand of the exponentially small part, on `(x, u) ∈ ℝ × (2, ∞)`. -/
def tailIntegrand (φ : ℝ → ℝ) (η : ℝ) (F : ℝ → ℂ) (s : ℂ) (p : ℝ × ℝ) : ℂ :=
  (φ p.1 : ℂ) * F (p.2 + p.1 * window η p.2) * windowKernel η p.1 s p.2

/-- The product measure `dx ⊗ du|_{(2,∞)}`. -/
abbrev tailMeasure : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume.restrict (Ioi (2 : ℝ)))

/-- Almost every point of the tail measure has `u > 2`. -/
theorem ae_tailMeasure_mem : ∀ᵐ p ∂tailMeasure, p.2 ∈ Ioi (2 : ℝ) :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)

namespace WindowHyp

variable {φ : ℝ → ℝ} {η : ℝ} {F : ℝ → ℂ} {A C : ℝ}

/-- Measurability of the tail integrand. -/
theorem measurable_tailIntegrand (h : WindowHyp φ η F A C) (s : ℂ) :
    Measurable (tailIntegrand φ η F s) := by
  have hw : Measurable fun p : ℝ × ℝ => window η p.2 :=
    (continuous_window η).measurable.comp measurable_snd
  have hg : Measurable fun p : ℝ × ℝ => p.2 + p.1 * window η p.2 :=
    measurable_snd.add (measurable_fst.mul hw)
  unfold tailIntegrand windowKernel
  refine ((Complex.measurable_ofReal.comp (h.phi_meas.comp measurable_fst)).mul
    (h.F_meas.comp hg)).mul ?_
  refine ((Complex.measurable_ofReal.comp measurable_snd).pow_const _).sub ?_
  refine (Complex.measurable_ofReal.comp (measurable_const.sub
    ((measurable_fst.mul measurable_const).mul hw))).mul
    ((Complex.measurable_ofReal.comp hg).pow_const _)

/-- Dominating function for the exponentially small part, uniform for `s` in a unit disc. -/
theorem tailIntegrand_bound (h : WindowHyp φ η F A C) (s₀ : ℂ) :
    ∀ᵐ p ∂tailMeasure, ∀ s ∈ closedBall s₀ 1, ‖tailIntegrand φ η F s p‖ ≤
      |φ p.1| * ((C * 3 ^ A * (‖s₀ - 1‖ + 1 + η)) *
        ((2 * p.2) ^ (A + |s₀.re| + 3) * Real.exp (-η * p.2))) := by
  filter_upwards [ae_tailMeasure_mem] with p hp s hs
  have hC := h.C_nonneg
  by_cases hx : φ p.1 = 0
  · simp [tailIntegrand, hx]
  have hx1 := h.phi_supp _ hx
  have hu : 2 ≤ p.2 := le_of_lt hp
  have hs1 := norm_sub_one_le_of_mem_closedBall hs
  have hre := abs_re_le_of_mem_closedBall hs
  have hK := norm_windowKernel_le h.eta_pos hx1 hu s
  have hF := h.F_shift_bound hx1 (by linarith : (1 : ℝ) ≤ p.2)
  have h2u : 1 ≤ 2 * p.2 := by linarith
  have hpow1 : (2 * p.2) ^ (|s.re| + 2) ≤ (2 * p.2) ^ (|s₀.re| + 3) :=
    Real.rpow_le_rpow_of_exponent_le h2u (by linarith)
  have hpow2 : p.2 ^ A ≤ (2 * p.2) ^ A :=
    Real.rpow_le_rpow (by linarith) (by linarith) h.A_nonneg
  have hsplit : (2 * p.2) ^ (A + |s₀.re| + 3) = (2 * p.2) ^ A * (2 * p.2) ^ (|s₀.re| + 3) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have hw0 := window_pos η p.2
  have hη := h.eta_pos
  unfold tailIntegrand
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hA : ‖F (p.2 + p.1 * window η p.2)‖ ≤ C * 3 ^ A * (2 * p.2) ^ A :=
    hF.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))
  have hB : ‖windowKernel η p.1 s p.2‖ ≤
      (‖s₀ - 1‖ + 1 + η) * (2 * p.2) ^ (|s₀.re| + 3) * window η p.2 := by
    refine hK.trans ?_
    gcongr
  calc |φ p.1| * ‖F (p.2 + p.1 * window η p.2)‖ * ‖windowKernel η p.1 s p.2‖
      ≤ |φ p.1| * (C * 3 ^ A * (2 * p.2) ^ A) *
          ((‖s₀ - 1‖ + 1 + η) * (2 * p.2) ^ (|s₀.re| + 3) * window η p.2) := by
        gcongr
    _ = _ := by rw [hsplit, window]; ring

/-- The dominating function of `tailIntegrand_bound` is integrable. -/
theorem integrable_tailBound (h : WindowHyp φ η F A C) (s₀ : ℂ) :
    Integrable (fun p : ℝ × ℝ => |φ p.1| * ((C * 3 ^ A * (‖s₀ - 1‖ + 1 + η)) *
        ((2 * p.2) ^ (A + |s₀.re| + 3) * Real.exp (-η * p.2)))) tailMeasure :=
  h.phi_int.abs.mul_prod ((integrableOn_two_mul_rpow_exp h.eta_pos
    (by linarith [h.A_nonneg, abs_nonneg s₀.re])).const_mul _)

/-- The tail integrand is integrable for every `s`: the kernel decays like `e^{-ηu}`. -/
theorem integrable_tailIntegrand (h : WindowHyp φ η F A C) (s : ℂ) :
    Integrable (tailIntegrand φ η F s) tailMeasure := by
  refine (h.integrable_tailBound s).mono' (h.measurable_tailIntegrand s).aestronglyMeasurable ?_
  filter_upwards [h.tailIntegrand_bound s] with p hp
  exact hp s (mem_closedBall_self zero_le_one)

/-- The exponentially small part is an entire function of `s`. -/
theorem differentiable_tail (h : WindowHyp φ η F A C) :
    Differentiable ℂ (fun s : ℂ => ∫ p, tailIntegrand φ η F s p ∂tailMeasure) := by
  rw [← differentiableOn_univ]
  refine differentiableOn_integral_of_dominated isOpen_univ
    (fun s _ => (h.measurable_tailIntegrand s).aestronglyMeasurable) ?_
    (fun s₀ _ => ⟨1, one_pos, _, h.integrable_tailBound s₀, h.tailIntegrand_bound s₀⟩)
  filter_upwards [ae_tailMeasure_mem] with p hp
  by_cases hx : φ p.1 = 0
  · simp only [tailIntegrand, hx, Complex.ofReal_zero, zero_mul]
    exact differentiableOn_const 0
  have hx1 := h.phi_supp _ hx
  have hu : (2 : ℝ) < p.2 := hp
  have hu0 : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hg0 : ((p.2 + p.1 * window η p.2 : ℝ) : ℂ) ≠ 0 := by
    have := (h.shift_mem hx1 (by linarith : (1 : ℝ) ≤ p.2)).1
    exact Complex.ofReal_ne_zero.2 (by linarith)
  unfold tailIntegrand windowKernel
  refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
  · exact ((differentiable_id.sub_const 1).const_cpow (Or.inl hu0)).differentiableOn
  · exact (differentiableOn_const _).mul
      ((differentiable_id.sub_const 1).const_cpow (Or.inl hg0)).differentiableOn


end WindowHyp

/-- Clamp to `[-1, 1]`. -/
def clampOne (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- The clamp lies in `[-1, 1]`. -/
theorem abs_clampOne_le (x : ℝ) : |clampOne x| ≤ 1 := by
  unfold clampOne
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The clamp is the identity on `[-1, 1]`. -/
theorem clampOne_eq {x : ℝ} (hx : |x| ≤ 1) : clampOne x = x := by
  unfold clampOne
  rw [abs_le] at hx
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- The clamp is continuous. -/
theorem continuous_clampOne : Continuous clampOne :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The finite boundary piece `∫_2^{2 + x w_η(2)} v^{s-1} F(v) dv` (with `x` clamped to `[-1,1]`,
which changes nothing on the support of `φ`). -/
def endIntegral (η : ℝ) (F : ℝ → ℂ) (s : ℂ) (x : ℝ) : ℂ :=
  ∫ v in (2 : ℝ)..(2 + clampOne x * window η 2), (v : ℂ) ^ (s - 1) * F v

/-- The moving endpoint `2 + x w_η(2)` lies in `[1, 3]`. -/
theorem endpoint_mem {η : ℝ} (hη : 0 < η) (x : ℝ) :
    2 + clampOne x * window η 2 ∈ Icc (1 : ℝ) 3 := by
  have h1 : |clampOne x * window η 2| ≤ 1 := by
    rw [abs_mul, abs_of_pos (window_pos η 2)]
    calc |clampOne x| * window η 2 ≤ 1 * 1 :=
          mul_le_mul (abs_clampOne_le x) (window_le_one hη (by norm_num)) (window_pos η 2).le
            zero_le_one
      _ = 1 := one_mul 1
  rw [abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

namespace WindowHyp

variable {φ : ℝ → ℝ} {η : ℝ} {F : ℝ → ℂ} {A C : ℝ}

/-- Uniform bound for `v^{s-1} F(v)` on `v ∈ [1, 3]`, `s` in a unit disc. -/
theorem cpowF_bound13 (h : WindowHyp φ η F A C) {s₀ s : ℂ} (hs : s ∈ closedBall s₀ 1) {v : ℝ}
    (hv : v ∈ Icc (1 : ℝ) 3) :
    ‖(v : ℂ) ^ (s - 1) * F v‖ ≤ 3 ^ (|s₀.re| + 2) * (C * 3 ^ A * 2 ^ A) := by
  have hF : ‖F v‖ ≤ C * 3 ^ A * 2 ^ A :=
    h.F_bound_near (u := 2) (by norm_num) (by linarith [hv.1]) (by linarith [hv.2])
  have hC := h.C_nonneg
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hv.1])]
  have hre : (s - 1).re ≤ |s₀.re| + 2 := by
    have := abs_re_le_of_mem_closedBall hs
    simp only [Complex.sub_re, Complex.one_re]
    linarith [le_abs_self s.re]
  exact mul_le_mul (rpow_le_of_one_le hv.1 hv.2 hre (by positivity)) hF (norm_nonneg _)
    (by positivity)

/-- For each `x`, the boundary piece is entire in `s`. -/
theorem differentiable_endIntegral (h : WindowHyp φ η F A C) (x : ℝ) :
    Differentiable ℂ (fun s : ℂ => endIntegral η F s x) :=
  differentiable_intervalIntegral_cpow (K := C * 3 ^ A * 2 ^ A) (by norm_num) (by norm_num)
    (endpoint_mem h.eta_pos x).1 (endpoint_mem h.eta_pos x).2 h.F_meas
    (fun v hv => h.F_bound_near (u := 2) (by norm_num) (by linarith [hv.1]) (by linarith [hv.2]))

/-- For each `s`, the boundary piece is continuous in `x`. -/
theorem continuous_endIntegral (h : WindowHyp φ η F A C) (s : ℂ) :
    Continuous (endIntegral η F s) := by
  have hint : IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ (s - 1) * F v) volume 1 3 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      ((measurable_ofReal_cpow _).mul h.F_meas).aestronglyMeasurable
      (M := 3 ^ (|s.re| + 2) * (C * 3 ^ A * 2 ^ A)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact h.cpowF_bound13 (mem_closedBall_self zero_le_one) ⟨hv.1.le, hv.2⟩
  have hP := intervalIntegral.continuousOn_primitive_interval' hint
    (show (2 : ℝ) ∈ uIcc 1 3 by rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num)
  rw [uIcc_of_le (by norm_num)] at hP
  exact hP.comp_continuous (continuous_const.add (continuous_clampOne.mul continuous_const))
    (fun x => endpoint_mem h.eta_pos x)

/-- Uniform bound on the boundary piece. -/
theorem endIntegral_bound (h : WindowHyp φ η F A C) {s₀ s : ℂ} (hs : s ∈ closedBall s₀ 1)
    (x : ℝ) : ‖endIntegral η F s x‖ ≤ 3 ^ (|s₀.re| + 2) * (C * 3 ^ A * 2 ^ A) := by
  have he := endpoint_mem h.eta_pos x
  have hC := h.C_nonneg
  unfold endIntegral
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv => h.cpowF_bound13 hs ?_)).trans ?_
  · rw [mem_uIoc] at hv
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith [he.2]⟩
    · exact ⟨by linarith [he.1], by linarith⟩
  · have h1 : |2 + clampOne x * window η 2 - 2| ≤ 1 := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (window_pos η 2)]
      calc |clampOne x| * window η 2 ≤ 1 * 1 :=
            mul_le_mul (abs_clampOne_le x) (window_le_one h.eta_pos (by norm_num))
              (window_pos η 2).le zero_le_one
        _ = 1 := one_mul 1
    calc 3 ^ (|s₀.re| + 2) * (C * 3 ^ A * 2 ^ A) * |2 + clampOne x * window η 2 - 2|
        ≤ 3 ^ (|s₀.re| + 2) * (C * 3 ^ A * 2 ^ A) * 1 := by gcongr
      _ = _ := mul_one _

/-- The boundary contribution is an entire function of `s`. -/
theorem differentiable_end (h : WindowHyp φ η F A C) :
    Differentiable ℂ (fun s : ℂ => ∫ x, (φ x : ℂ) * endIntegral η F s x) := by
  rw [← differentiableOn_univ]
  refine differentiableOn_integral_of_dominated isOpen_univ (fun s _ => ?_)
    (Eventually.of_forall fun x => ?_) (fun s₀ _ => ?_)
  · exact (Complex.measurable_ofReal.comp h.phi_meas).aestronglyMeasurable.mul
      (h.continuous_endIntegral s).aestronglyMeasurable
  · exact ((differentiable_const _).mul (h.differentiable_endIntegral x)).differentiableOn
  · refine ⟨1, one_pos, fun x => |φ x| * (3 ^ (|s₀.re| + 2) * (C * 3 ^ A * 2 ^ A)),
      h.phi_int.abs.mul_const _, Eventually.of_forall fun x s hs => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.endIntegral_bound hs x) (abs_nonneg _)

/-- The finite-range piece over `(1,2]` is an entire function of `s`. -/
theorem differentiable_int (h : WindowHyp φ η F A C) :
    Differentiable ℂ (fun s : ℂ =>
      ∫ u in Ioc (1 : ℝ) 2, (u : ℂ) ^ (s - 1) * (windowAvg φ η F u - F u)) := by
  refine differentiable_setIntegral_Ioc (K := ((∫ x, |φ x|) + 1) * (C * 3 ^ A * 2 ^ A)) le_rfl
    (by norm_num) (h.measurable_windowAvg.sub h.F_meas).aestronglyMeasurable (fun u hu => ?_)
  have hu1 : 1 ≤ u := hu.1.le
  have hC := h.C_nonneg
  have hφ : 0 ≤ ∫ x, |φ x| := integral_nonneg fun x => abs_nonneg _
  have hpow : u ^ A ≤ 2 ^ A := Real.rpow_le_rpow (by linarith) hu.2 h.A_nonneg
  have h1 := h.windowAvg_bound hu1
  have h2 : ‖F u‖ ≤ C * 3 ^ A * u ^ A := h.F_bound_near hu1 (by linarith) (by linarith)
  calc ‖windowAvg φ η F u - F u‖ ≤ ‖windowAvg φ η F u‖ + ‖F u‖ := norm_sub_le _ _
    _ ≤ (∫ x, |φ x|) * (C * 3 ^ A * u ^ A) + C * 3 ^ A * u ^ A := add_le_add h1 h2
    _ ≤ (∫ x, |φ x|) * (C * 3 ^ A * 2 ^ A) + C * 3 ^ A * 2 ^ A := by gcongr
    _ = _ := by ring


/-- **Change of variables at fixed `x`** (App. A.3). For `|x| ≤ 1` and `Re s < -A`,
`∫_2^∞ u^{s-1} F(u + x w(u)) du = ∫_2^∞ F(g_x u) k_{x,s}(u) du + ∫_2^∞ v^{s-1} F(v) dv
  - ∫_2^{g_x(2)} v^{s-1} F(v) dv`, with `k_{x,s}` the exponentially small `windowKernel`. -/
theorem fixed_x_identity (h : WindowHyp φ η F A C) {x : ℝ} (hx : |x| ≤ 1) {s : ℂ}
    (hs : s.re < -A) :
    ∫ u in Ioi (2 : ℝ), (u : ℂ) ^ (s - 1) * F (u + x * window η u) =
      (∫ u in Ioi (2 : ℝ), F (u + x * window η u) * windowKernel η x s u) +
        (∫ v in Ioi (2 : ℝ), (v : ℂ) ^ (s - 1) * F v) - endIntegral η F s x := by
  have hη := h.eta_pos
  have hC := h.C_nonneg
  have hw : Measurable fun u : ℝ => window η u := (continuous_window η).measurable
  have hmg : Measurable fun u : ℝ => F (u + x * window η u) :=
    h.F_meas.comp (measurable_id.add (measurable_const.mul hw))
  have hI1 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * F (u + x * window η u)) (Ioi 2) :=
    integrableOn_cpow_mul_of_bound two_pos hmg.aestronglyMeasurable
      (fun u hu => h.F_shift_bound hx (by linarith)) (by linarith)
  have hk : Measurable fun u : ℝ => windowKernel η x s u := by
    unfold windowKernel
    exact (measurable_ofReal_cpow _).sub ((Complex.measurable_ofReal.comp
      (measurable_const.sub (measurable_const.mul hw))).mul
      ((Complex.measurable_ofReal.comp (measurable_id.add (measurable_const.mul hw))).pow_const _))
  have hI2 : IntegrableOn (fun u : ℝ => F (u + x * window η u) * windowKernel η x s u)
      (Ioi 2) := by
    have hbd := (integrableOn_two_mul_rpow_exp hη (m := A + |s.re| + 2)
      (by linarith [h.A_nonneg, abs_nonneg s.re])).const_mul (C * 3 ^ A * (‖s - 1‖ + η))
    refine hbd.mono' (hmg.mul hk).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu2 : 2 ≤ u := le_of_lt hu
    have hF := h.F_shift_bound hx (by linarith : (1 : ℝ) ≤ u)
    have hK := norm_windowKernel_le hη hx hu2 s
    have hpow2 : u ^ A ≤ (2 * u) ^ A := Real.rpow_le_rpow (by linarith) (by linarith) h.A_nonneg
    have hsplit : (2 * u) ^ (A + |s.re| + 2) = (2 * u) ^ A * (2 * u) ^ (|s.re| + 2) := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    rw [norm_mul]
    calc ‖F (u + x * window η u)‖ * ‖windowKernel η x s u‖
        ≤ (C * 3 ^ A * (2 * u) ^ A) * ((‖s - 1‖ + η) * (2 * u) ^ (|s.re| + 2) * window η u) := by
          gcongr
          exact hF.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      _ = _ := by rw [hsplit, window]; ring
  have hpt : ∀ u : ℝ, (u : ℂ) ^ (s - 1) * F (u + x * window η u) =
      F (u + x * window η u) * windowKernel η x s u +
        ((1 - x * η * window η u : ℝ) : ℂ) *
          (((u + x * window η u : ℝ) : ℂ) ^ (s - 1) * F (u + x * window η u)) := by
    intro u; unfold windowKernel; ring
  have hI3 : IntegrableOn (fun u : ℝ => ((1 - x * η * window η u : ℝ) : ℂ) *
      (((u + x * window η u : ℝ) : ℂ) ^ (s - 1) * F (u + x * window η u))) (Ioi 2) :=
    (hI1.sub hI2).congr_fun (fun u _ => by simp only [Pi.sub_apply]; rw [hpt u]; ring)
      measurableSet_Ioi
  have hMF := h.integrableOn_mellin_F hs
  have hg2 : 1 ≤ 2 + x * window η 2 := by
    have := (h.shift_mem hx (by norm_num : (1 : ℝ) ≤ 2)).1; linarith
  have hcov : ∫ u in Ioi (2 : ℝ), ((1 - x * η * window η u : ℝ) : ℂ) *
      (((u + x * window η u : ℝ) : ℂ) ^ (s - 1) * F (u + x * window η u)) =
      ∫ v in Ioi (2 + x * window η 2), (v : ℂ) ^ (s - 1) * F v :=
    integral_windowShift hη hx (fun v : ℝ => (v : ℂ) ^ (s - 1) * F v)
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi'
    (hMF.mono_set (Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2))) (hMF.mono_set (Ioi_subset_Ioi hg2))
  have hend : endIntegral η F s x =
      ∫ v in (2 : ℝ)..(2 + x * window η 2), (v : ℂ) ^ (s - 1) * F v := by
    unfold endIntegral; rw [clampOne_eq hx]
  simp_rw [hpt]
  rw [integral_add hI2 hI3, hcov, hend, ← hsplit]
  ring


/-- Averaging `fixed_x_identity` against `φ` (Fubini, `∫ φ = 1`): the transform of `F̄` on
`(2, ∞)` equals the transform of `F` there, plus the tail integral, minus the boundary piece. -/
theorem tail_identity (h : WindowHyp φ η F A C) {s : ℂ} (hs : s.re < -A) :
    ∫ u in Ioi (2 : ℝ), (u : ℂ) ^ (s - 1) * windowAvg φ η F u =
      (∫ p, tailIntegrand φ η F s p ∂tailMeasure) + (∫ v in Ioi (2 : ℝ), (v : ℂ) ^ (s - 1) * F v)
        - ∫ x, (φ x : ℂ) * endIntegral η F s x := by
  have hC := h.C_nonneg
  set Φ : ℝ → ℝ → ℂ := fun x u => (φ x : ℂ) * ((u : ℂ) ^ (s - 1) * F (u + x * window η u))
    with hΦ
  have hΦint : Integrable (Function.uncurry Φ) tailMeasure := by
    have hbd : Integrable (fun p : ℝ × ℝ => |φ p.1| * (C * 3 ^ A * p.2 ^ (s.re - 1 + A)))
        tailMeasure :=
      h.phi_int.abs.mul_prod ((integrableOn_Ioi_rpow_of_lt (by linarith) two_pos).const_mul _)
    have hmeas : Measurable (Function.uncurry Φ) := by
      show Measurable fun p : ℝ × ℝ =>
        (φ p.1 : ℂ) * ((p.2 : ℂ) ^ (s - 1) * F (p.2 + p.1 * window η p.2))
      exact (Complex.measurable_ofReal.comp (h.phi_meas.comp measurable_fst)).mul
        (((Complex.measurable_ofReal.comp measurable_snd).pow_const _).mul
          (h.F_meas.comp (measurable_snd.add (measurable_fst.mul
            ((continuous_window η).measurable.comp measurable_snd)))))
    refine hbd.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_tailMeasure_mem] with p hp
    show ‖(φ p.1 : ℂ) * ((p.2 : ℂ) ^ (s - 1) * F (p.2 + p.1 * window η p.2))‖ ≤ _
    by_cases hx : φ p.1 = 0
    · simp [hx]
    have hu : (2 : ℝ) < p.2 := hp
    have hF := h.F_shift_bound (h.phi_supp _ hx) (by linarith : (1 : ℝ) ≤ p.2)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc p.2 ^ (s - 1).re * ‖F (p.2 + p.1 * window η p.2)‖ ≤ p.2 ^ (s - 1).re * (C * 3 ^ A * p.2 ^ A) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = C * 3 ^ A * p.2 ^ (s.re - 1 + A) := by
          rw [Real.rpow_add (by linarith), Complex.sub_re, Complex.one_re]; ring
  have step1 : ∫ u in Ioi (2 : ℝ), (u : ℂ) ^ (s - 1) * windowAvg φ η F u =
      ∫ u in Ioi (2 : ℝ), ∫ x, Φ x u := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    simp only [windowAvg, hΦ]
    rw [← integral_const_mul]
    congr 1; funext x; ring
  have step2 : ∫ u in Ioi (2 : ℝ), ∫ x, Φ x u = ∫ x, ∫ u in Ioi (2 : ℝ), Φ x u :=
    (integral_integral_swap hΦint).symm
  set M₂ := ∫ v in Ioi (2 : ℝ), (v : ℂ) ^ (s - 1) * F v with hM₂
  set K1 : ℝ → ℂ := fun x => ∫ u in Ioi (2 : ℝ), F (u + x * window η u) * windowKernel η x s u
    with hK1def
  have step3 : ∀ x, ∫ u in Ioi (2 : ℝ), Φ x u =
      (φ x : ℂ) * K1 x + (φ x : ℂ) * M₂ - (φ x : ℂ) * endIntegral η F s x := by
    intro x
    simp only [hΦ]
    rw [integral_const_mul]
    by_cases hx : φ x = 0
    · simp [hx]
    · rw [h.fixed_x_identity (h.phi_supp x hx) hs]; ring
  have hK1eq : ∀ x, (φ x : ℂ) * K1 x =
      ∫ u in Ioi (2 : ℝ), tailIntegrand φ η F s (x, u) := by
    intro x
    simp only [hK1def, tailIntegrand]
    rw [← integral_const_mul]
    congr 1; funext u; ring
  have hK1 : Integrable (fun x => (φ x : ℂ) * K1 x) := by
    refine (h.integrable_tailIntegrand s).integral_prod_left.congr
      (Eventually.of_forall fun x => ?_)
    exact (hK1eq x).symm
  have hM : Integrable (fun x => (φ x : ℂ) * M₂) := h.phi_int.ofReal.mul_const _
  have hEnd : Integrable (fun x => (φ x : ℂ) * endIntegral η F s x) := by
    refine (h.phi_int.abs.mul_const (3 ^ (|s.re| + 2) * (C * 3 ^ A * 2 ^ A))).mono'
      ((Complex.measurable_ofReal.comp h.phi_meas).aestronglyMeasurable.mul
        (h.continuous_endIntegral s).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.endIntegral_bound (mem_closedBall_self zero_le_one) x)
      (abs_nonneg _)
  have hsum : Integrable (fun x => (φ x : ℂ) * K1 x + (φ x : ℂ) * M₂) := hK1.add hM
  rw [step1, step2, integral_congr_ae (Eventually.of_forall step3),
    integral_sub hsum hEnd, integral_add hK1 hM, integral_mul_const,
    integral_complex_ofReal, h.phi_one, Complex.ofReal_one, one_mul,
    integral_prod _ (h.integrable_tailIntegrand s)]
  congr 2
  exact integral_congr_ae (Eventually.of_forall hK1eq)

end WindowHyp

/-- The explicit entire function equal to `M_{F̄}(s) - M_F(s)` on `Re s < -A`: the finite-range
piece over `(1, 2]`, plus the tail integral of `φ(x) F(g_x u) k_{x,s}(u)`, minus the boundary
piece from the moving lower endpoint `g_x(2)`. -/
def windowMellinDiff (φ : ℝ → ℝ) (η : ℝ) (F : ℝ → ℂ) (s : ℂ) : ℂ :=
  (∫ u in Ioc (1 : ℝ) 2, (u : ℂ) ^ (s - 1) * (windowAvg φ η F u - F u)) +
    (∫ p, tailIntegrand φ η F s p ∂tailMeasure) - ∫ x, (φ x : ℂ) * endIntegral η F s x

namespace WindowHyp

variable {φ : ℝ → ℝ} {η : ℝ} {F : ℝ → ℂ} {A C : ℝ}

/-- `windowMellinDiff` is entire. -/
theorem differentiable_windowMellinDiff (h : WindowHyp φ η F A C) :
    Differentiable ℂ (windowMellinDiff φ η F) :=
  (h.differentiable_int.add h.differentiable_tail).sub h.differentiable_end

/-- On the convergent half plane `Re s < -A`, `M_{F̄}(s) - M_F(s) = windowMellinDiff φ η F s`. -/
theorem mellinOne_windowAvg_sub (h : WindowHyp φ η F A C) {s : ℂ} (hs : s.re < -A) :
    mellinOne (windowAvg φ η F) s - mellinOne F s = windowMellinDiff φ η F s := by
  have hMF := h.integrableOn_mellin_F hs
  have hMG := h.integrableOn_mellin_windowAvg hs
  have split : ∀ G : ℝ → ℂ, IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * G u) (Ioi 1) →
      mellinOne G s = (∫ u in Ioc (1 : ℝ) 2, (u : ℂ) ^ (s - 1) * G u) +
        ∫ u in Ioi (2 : ℝ), (u : ℂ) ^ (s - 1) * G u := by
    intro G hG
    have := intervalIntegral.integral_Ioi_sub_Ioi hG (by norm_num : (1 : ℝ) ≤ 2)
    rw [intervalIntegral.integral_of_le (by norm_num)] at this
    unfold mellinOne; rw [← this]; ring
  have hint : ∫ u in Ioc (1 : ℝ) 2, (u : ℂ) ^ (s - 1) * (windowAvg φ η F u - F u) =
      (∫ u in Ioc (1 : ℝ) 2, (u : ℂ) ^ (s - 1) * windowAvg φ η F u) -
        ∫ u in Ioc (1 : ℝ) 2, (u : ℂ) ^ (s - 1) * F u := by
    rw [← integral_sub (hMG.mono_set Ioc_subset_Ioi_self) (hMF.mono_set Ioc_subset_Ioi_self)]
    congr 1; funext u; ring
  rw [split _ hMG, split _ hMF, h.tail_identity hs, windowMellinDiff, hint]
  ring

/-- **Window averaging does not change Mellin poles** (§3.2, App. A.3). Both Mellin
integrals converge for `Re s < -A`, and there `M_{F̄}(s) - M_F(s)` equals an entire function. -/
theorem exists_entire_mellin_windowAvg_sub (h : WindowHyp φ η F A C) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s : ℂ, s.re < -A →
      IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * F u) (Ioi 1) ∧
      IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * windowAvg φ η F u) (Ioi 1) ∧
      mellinOne (windowAvg φ η F) s - mellinOne F s = E s :=
  ⟨windowMellinDiff φ η F, h.differentiable_windowMellinDiff, fun _ hs =>
    ⟨h.integrableOn_mellin_F hs, h.integrableOn_mellin_windowAvg hs, h.mellinOne_windowAvg_sub hs⟩⟩


/-- **Residue extraction through the window** (`eq:f_B,k`). If the window average has the expansion
`F̄(u) = ∑_{k∈S} f_k u^{-k} + O(u^{-N-1})`, then `M_F` itself continues to
`-∑ f_k/(s-k) + G(s)` with `G` holomorphic on `Re s < N+1`. -/
theorem mellin_expansion_of_windowAvg (h : WindowHyp φ η F A C) {S : Finset ℤ} {f : ℤ → ℂ}
    {N : ℤ} {C' : ℝ}
    (hR : ∀ u : ℝ, 1 < u →
      ‖expansionRemainder (windowAvg φ η F) S f u‖ ≤ C' * u ^ (-((N : ℝ) + 1))) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      ∀ s : ℂ, s.re < -A → (∀ k ∈ S, s.re < k) → s.re < N + 1 →
        mellinOne F s = -∑ k ∈ S, f k / (s - k) + G s := by
  refine ⟨fun s => mellinOne (expansionRemainder (windowAvg φ η F) S f) s -
    windowMellinDiff φ η F s, ?_, ?_⟩
  · exact (mellinOne_remainder_differentiableOn h.measurable_windowAvg.aestronglyMeasurable
      hR).sub h.differentiable_windowMellinDiff.differentiableOn
  · intro s hsA hsS hsN
    have h1 := (mellinOne_expansion h.measurable_windowAvg.aestronglyMeasurable hR hsS hsN).2
    have h2 := h.mellinOne_windowAvg_sub hsA
    linear_combination h1 - h2

end WindowHyp

end MellinAveraging

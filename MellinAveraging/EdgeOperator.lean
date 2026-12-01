import Mathlib

/-!
# The edge operator: pruned potential and tridiagonal continuum limit

Paper: §4.1 (`sec:Tridiag`, "A deterministic tridiagonal matrix") and §4.2
("The pseudorandom walk"), pruning and energy part. Only `eq:Jinfty` carries a label in this
range; the other displays are referred to by their content.

## Part A: pruning and the energy bound (§4.2)

* `PrunedBound V B` — all partial integrals of `V` on each unit cell `[n, n+1]` are `≤ B`
  (the paper takes `B = C√m`).
* `short_interval_bound` — pruning ⇒ `|∫_{y'}^{y''} V| ≤ 2B` whenever `|y' - y''| ≤ 1`.
* `GoodCell`, `prune` — the paper's pruning rule on `I_n = [n, n+1)`;
  `prunedBound_prune` — the pruned potential satisfies `PrunedBound (prune V₀ B) B` (closed
  cells, by continuity of the primitive); `locallyIntegrable_prune`; `continuousAt_prune` —
  continuous off the integers when `V₀` is continuous.
* `avgPot` (`V̄(y) = ∫_y^{y+1} V`), `corrPot` (`g(y) = -∫_0^1 ds ∫_y^{y+s} V`);
  `abs_avgPot_le`, `abs_corrPot_le` — both bounded by `2B`;
  `hasDerivAt_corrPot` — `g'(y) = V(y) - V̄(y)` at every continuity point of `V`;
  `ae_hasDerivAt_corrPot` — the same a.e. for any locally integrable `V`.
  So `V = V̄ + g'` with the paper's sign.
* `integral_pot_mul_eq` — `∫ V φ = ∫ V̄ φ - ∫ g φ'` for `φ` vanishing at the ends of `[a, b]`
  (`V` continuous off a countable set, as the pruned potential is).
* `abs_integral_pot_mul_le` — `|∫ V φ| ≤ 2B ∫|φ| + 2B ∫|φ'|`.
* `integral_mul_le_sqrt_mul_sqrt` — Cauchy–Schwarz on an interval.
* `energy_bound` — `|∫ V |ψ|²| ≤ 2B ‖ψ‖₂² + 4B ‖ψ‖₂ ‖ψ'‖₂` for `ψ : ℝ → F` (any real inner
  product space, e.g. `ℂ`) vanishing at both ends.
* `energy_bound_kinetic` — `√2 |∫ V |ψ|²| ≤ ½ ∫ |ψ'|² + (16B² + 3B) ∫ |ψ|²`;
  `energy_bound_normalized` — the paper's form for `‖ψ‖₂ = 1`, constant `16B² + 3B = O(m)`.
* `energy_bound_pruned` — the kinetic form for the paper's `V = prune V₀ B` with `V₀`
  continuous (e.g. the finite prime-cosine sum `V₀`).

## Part B: continuum limit of the tridiagonal recursion (§4.1–4.2)

With `l = L^{1/6}` all fractional powers of `L` become integer powers (`sixth_root_facts`).
* `ycoord` (`y(i) = (3/2) i^{2/3}`), `hasDerivAt_ycoord` — `dy/di = i^{-1/3}`;
  `ycoord_edge_shift`, `ycoord_edge_approx` — for `i = L + 1 - x L^{1/3}`, `0 ≤ x ≤ L^{2/3}/2`:
  `|(y_{L+1} - y_i) - x| ≤ x² L^{-2/3} + x/L`.
* `second_difference_taylor` — `|f(x+ε) + f(x-ε) - 2f(x) - ε² f''(x)| ≤ M ε³/3`.
* `edgeSample` (`ψ_j = f((L+1-j) L^{-1/3})`); `kinetic_term` —
  `|√i (2ψ_i - ψ_{i+1} - ψ_{i-1}) + L^{-1/6} f''(x)| ≤ √i M/(3L) + (x L^{-5/6} + L^{-7/6})|f''(x)|`.
* `sqrt_edge_diff`, `potential_term` —
  `|2(√L - √i) - x L^{-1/6}| ≤ x² L^{-5/6} + x L^{-7/6} + 2 L^{-1/2}`.
* `jacobiRow` (row of `G_∞`, `eq:Jinfty`), `jacobiRow_decomp` — exact version of the
  paper's `[(2√L - G_L)ψ]_i ≃ …` (the dropped term is `(√i - √(i-1)) ψ_{i-1}`, bounded by
  `sqrt_sub_sqrt_pred`); `airy_row` — `L^{1/6}[(2√L - G)ψ]_i = -f''(x) + x f(x) + O(L^{-1/3})`
  with an explicit error, i.e. `L^{1/6}(2√L - G_L) → -∂² + x` on smooth profiles.
* `diag_term_rescaled`, `edge_ratio_bound` — with `a_i = -√2 i^{-1/6} V(y_i)`,
  `L^{1/6}(-a_i) = √2 (L/i)^{1/6} V(y_i)` and `|(L/i)^{1/6} - 1| ≤ 2x L^{-2/3} + 2/L`.

## Not formalized (literature input)

The scaling `L^{-1/6} Σ_{L+1-xL^{1/3} ≤ j ≤ L} a_j ≃ √2 B(x)` of the Gaussian diagonal and the
convergence `L^{1/6}(2√L - G_L) → -∂² + x + √2 B'(x)` to the stochastic Airy operator with GUE
edge statistics are probabilistic results of Ramírez–Rider–Virág (and Gorin–Shkolnikov); they
are not proved here. Likewise the comparison of `V(y_i)` with `V(y_{L+1} - x)` is a change of
variables controlled by `ycoord_edge_approx`, not a pointwise statement about the rough `V`.
-/

open MeasureTheory Set Filter intervalIntegral
open scoped Topology Interval

noncomputable section

namespace MellinAveraging.EdgeOperator

/-! ## Part A. Pruning, the decomposition `V = V̄ + g'`, and the energy bound -/

/-- The pruning condition: on every unit cell `[n, n+1]` all partial integrals of `V` are bounded
by `B`. -/
def PrunedBound (V : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ n : ℤ, ∀ y' ∈ Icc (n : ℝ) (n + 1), ∀ y'' ∈ Icc (n : ℝ) (n + 1), |∫ t in y'..y'', V t| ≤ B

lemma intervalIntegrable_of_locallyIntegrable {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (a b : ℝ) : IntervalIntegrable V volume a b :=
  intervalIntegrable_iff.mpr <|
    (hV.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc

lemma PrunedBound.nonneg {V : ℝ → ℝ} {B : ℝ} (h : PrunedBound V B) : 0 ≤ B := by
  have := h 0 0 (by simp) 0 (by simp)
  simpa using this

lemma short_interval_bound_of_le {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {B : ℝ}
    (hB : PrunedBound V B) {y' y'' : ℝ} (hle : y' ≤ y'') (h1 : y'' - y' ≤ 1) :
    |∫ t in y'..y'', V t| ≤ 2 * B := by
  have hB0 := hB.nonneg
  set n := ⌊y'⌋ with hn
  have h1n : (n : ℝ) ≤ y' := Int.floor_le y'
  have h2n : y' < n + 1 := Int.lt_floor_add_one y'
  by_cases hc : y'' ≤ n + 1
  · have := hB n y' ⟨h1n, h2n.le⟩ y'' ⟨h1n.trans hle, hc⟩
    linarith
  · replace hc := not_le.mp hc
    have hii := intervalIntegrable_of_locallyIntegrable hV
    rw [← integral_add_adjacent_intervals (hii y' (n + 1)) (hii (n + 1) y'')]
    have e1 := hB n y' ⟨h1n, h2n.le⟩ (n + 1) ⟨by linarith, le_rfl⟩
    have e2 := hB (n + 1) (n + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩ y''
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    calc _ ≤ |∫ t in y'..(n + 1 : ℝ), V t| + |∫ t in (n + 1 : ℝ)..y'', V t| := abs_add_le _ _
      _ ≤ B + B := add_le_add e1 e2
      _ = 2 * B := by ring

/-- **Pruning ⇒ short-interval bound** (§4.2): if all partial integrals of `V` on each unit cell
are bounded by `B`, then `|∫_{y'}^{y''} V| ≤ 2B` whenever `|y' - y''| ≤ 1`. -/
theorem short_interval_bound {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {B : ℝ}
    (hB : PrunedBound V B) {y' y'' : ℝ} (h : |y' - y''| ≤ 1) :
    |∫ t in y'..y'', V t| ≤ 2 * B := by
  rcases le_total y' y'' with hle | hle
  · exact short_interval_bound_of_le hV hB hle
      (by rw [abs_sub_comm] at h; exact (le_abs_self _).trans h)
  · rw [integral_symm, abs_neg]
    exact short_interval_bound_of_le hV hB hle ((le_abs_self _).trans h)

/-- The unit-window average `V̄(y) = ∫_y^{y+1} V`. -/
def avgPot (V : ℝ → ℝ) (y : ℝ) : ℝ := ∫ t in y..y + 1, V t

/-- The corrector `g(y) = -∫_0^1 ds ∫_y^{y+s} V`. -/
def corrPot (V : ℝ → ℝ) (y : ℝ) : ℝ := -∫ s in (0 : ℝ)..1, ∫ t in y..y + s, V t

theorem abs_avgPot_le {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {B : ℝ}
    (hB : PrunedBound V B) (y : ℝ) : |avgPot V y| ≤ 2 * B :=
  short_interval_bound hV hB (by simp)

theorem abs_corrPot_le {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {B : ℝ}
    (hB : PrunedBound V B) (y : ℝ) : |corrPot V y| ≤ 2 * B := by
  unfold corrPot
  rw [abs_neg]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 2 * B)
    (f := fun s => ∫ t in y..y + s, V t) ?_
  · simpa using this
  · intro s hs
    rw [Real.norm_eq_abs]
    apply short_interval_bound hV hB
    rw [uIoc_of_le zero_le_one] at hs
    rw [show y - (y + s) = -s by ring, abs_neg, abs_of_pos hs.1]
    exact hs.2

/-- `V̄` in terms of the primitive `F(u) = ∫_0^u V`. -/
lemma avgPot_eq {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) (y : ℝ) :
    avgPot V y = (∫ t in (0 : ℝ)..y + 1, V t) - ∫ t in (0 : ℝ)..y, V t :=
  (integral_interval_sub_left (intervalIntegrable_of_locallyIntegrable hV 0 (y + 1))
    (intervalIntegrable_of_locallyIntegrable hV 0 y)).symm

lemma continuous_primitive' {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) :
    Continuous fun u => ∫ t in (0 : ℝ)..u, V t :=
  continuous_primitive (intervalIntegrable_of_locallyIntegrable hV) 0

/-- `g = F - (G(· + 1) - G)` with `F(u) = ∫_0^u V` and `G(u) = ∫_0^u F`. -/
lemma corrPot_eq {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) (y : ℝ) :
    corrPot V y = (∫ t in (0 : ℝ)..y, V t) -
      ((∫ u in (0 : ℝ)..y + 1, ∫ t in (0 : ℝ)..u, V t) -
        ∫ u in (0 : ℝ)..y, ∫ t in (0 : ℝ)..u, V t) := by
  set F : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, V t with hFdef
  have hFc : Continuous F := continuous_primitive' hV
  have h1 : ∀ s, ∫ t in y..y + s, V t = F (y + s) - F y := fun s =>
    (integral_interval_sub_left (intervalIntegrable_of_locallyIntegrable hV 0 (y + s))
      (intervalIntegrable_of_locallyIntegrable hV 0 y)).symm
  unfold corrPot
  simp_rw [h1]
  have hc : Continuous fun s => F (y + s) := hFc.comp (continuous_const.add continuous_id)
  rw [integral_sub (hc.intervalIntegrable 0 1) intervalIntegrable_const,
    integral_comp_add_left (f := F) y, intervalIntegral.integral_const,
    integral_interval_sub_left (hFc.intervalIntegrable 0 (y + 1)) (hFc.intervalIntegrable 0 y),
    add_zero]
  simp only [sub_zero, one_smul, neg_sub]
  rfl

theorem continuous_avgPot {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) :
    Continuous (avgPot V) := by
  have h := continuous_primitive' hV
  have : avgPot V = fun y => (∫ t in (0 : ℝ)..y + 1, V t) - ∫ t in (0 : ℝ)..y, V t :=
    funext (avgPot_eq hV)
  rw [this]
  exact (h.comp (continuous_id.add continuous_const)).sub h

theorem continuous_corrPot {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) :
    Continuous (corrPot V) := by
  have hF := continuous_primitive' hV
  have hG : Continuous fun u => ∫ v in (0 : ℝ)..u, ∫ t in (0 : ℝ)..v, V t :=
    continuous_primitive (fun a b => hF.intervalIntegrable a b) 0
  rw [funext (corrPot_eq hV)]
  exact hF.sub ((hG.comp (continuous_id.add continuous_const)).sub hG)

/-- **`V = V̄ + g'` at every continuity point of `V`** (§4.2): `g'(y) = V(y) - V̄(y)`.
This confirms the sign in the paper's decomposition `V = V̄ + g'`. -/
theorem hasDerivAt_corrPot {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {y : ℝ}
    (hy : ContinuousAt V y) : HasDerivAt (corrPot V) (V y - avgPot V y) y := by
  set F : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, V t with hFdef
  have hFc : Continuous F := continuous_primitive' hV
  have hF : HasDerivAt F (V y) y :=
    integral_hasDerivAt_right (intervalIntegrable_of_locallyIntegrable hV 0 y)
      hV.aestronglyMeasurable.stronglyMeasurableAtFilter hy
  have hG : ∀ u, HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, F v) (F u) u := fun u =>
    (hFc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hG1 := (hG (y + 1)).comp_add_const y 1
  have := hF.sub (hG1.sub (hG y))
  rw [funext (corrPot_eq hV), avgPot_eq hV]
  exact this

/-- **`V = V̄ + g'` almost everywhere** for an arbitrary locally integrable `V` (Lebesgue
differentiation). -/
theorem ae_hasDerivAt_corrPot {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) :
    ∀ᵐ y, HasDerivAt (corrPot V) (V y - avgPot V y) y := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hV] with y hy
  set F : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, V t with hFdef
  have hFc : Continuous F := continuous_primitive' hV
  have hF : HasDerivAt F (V y) y := hy 0
  have hG : ∀ u, HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, F v) (F u) u := fun u =>
    (hFc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hG1 := (hG (y + 1)).comp_add_const y 1
  have := hF.sub (hG1.sub (hG y))
  rw [funext (corrPot_eq hV), avgPot_eq hV]
  exact this

/-- **Integration by parts** `∫ V φ = ∫ V̄ φ - ∫ g φ'` on `[a, b]` for `φ` vanishing at both
ends (§4.2). `V` is locally integrable and continuous off a countable set `s` (this covers the
pruned potential, which is continuous away from the integers). -/
theorem integral_pot_mul_eq {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {s : Set ℝ}
    (hs : s.Countable) (hVc : ∀ y ∉ s, ContinuousAt V y) {a b : ℝ} (hab : a ≤ b)
    {φ φ' : ℝ → ℝ} (hφc : ContinuousOn φ (Icc a b))
    (hφd : ∀ y ∈ Ioo a b, HasDerivAt φ (φ' y) y) (hφ'c : ContinuousOn φ' (Icc a b))
    (ha : φ a = 0) (hb : φ b = 0) :
    ∫ y in a..b, V y * φ y =
      (∫ y in a..b, avgPot V y * φ y) - ∫ y in a..b, corrPot V y * φ' y := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hI1 : IntervalIntegrable (fun y => V y * φ y) volume a b :=
    (intervalIntegrable_of_locallyIntegrable hV a b).mul_continuousOn (hu ▸ hφc)
  have hI2 : IntervalIntegrable (fun y => avgPot V y * φ y) volume a b :=
    ((continuous_avgPot hV).continuousOn.mul hφc).intervalIntegrable_of_Icc hab
  have hI3 : IntervalIntegrable (fun y => corrPot V y * φ' y) volume a b :=
    ((continuous_corrPot hV).continuousOn.mul hφ'c).intervalIntegrable_of_Icc hab
  have key := integral_eq_of_hasDerivAt_off_countable_of_le (fun y => corrPot V y * φ y)
    (fun y => (V y * φ y - avgPot V y * φ y) + corrPot V y * φ' y) hab hs
    ((continuous_corrPot hV).continuousOn.mul hφc)
    (fun y hy => by
      have := (hasDerivAt_corrPot hV (hVc y hy.2)).mul (hφd y hy.1)
      convert this using 1
      ring)
    ((hI1.sub hI2).add hI3)
  simp only [ha, hb, mul_zero, sub_zero] at key
  rw [integral_add (hI1.sub hI2) hI3, integral_sub hI1 hI2] at key
  linarith

/-- **Basic potential bound** (§4.2): under the pruning hypothesis,
`|∫ V φ| ≤ 2B ∫ |φ| + 2B ∫ |φ'|` for `φ` vanishing at both ends of `[a, b]`. -/
theorem abs_integral_pot_mul_le {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {s : Set ℝ}
    (hs : s.Countable) (hVc : ∀ y ∉ s, ContinuousAt V y) {B : ℝ} (hB : PrunedBound V B)
    {a b : ℝ} (hab : a ≤ b) {φ φ' : ℝ → ℝ} (hφc : ContinuousOn φ (Icc a b))
    (hφd : ∀ y ∈ Ioo a b, HasDerivAt φ (φ' y) y) (hφ'c : ContinuousOn φ' (Icc a b))
    (ha : φ a = 0) (hb : φ b = 0) :
    |∫ y in a..b, V y * φ y| ≤
      2 * B * (∫ y in a..b, |φ y|) + 2 * B * ∫ y in a..b, |φ' y| := by
  rw [integral_pot_mul_eq hV hs hVc hab hφc hφd hφ'c ha hb]
  have e1 : |∫ y in a..b, avgPot V y * φ y| ≤ 2 * B * ∫ y in a..b, |φ y| := by
    refine (abs_integral_le_integral_abs hab).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on hab
      ((((continuous_avgPot hV).continuousOn.mul hφc).abs).intervalIntegrable_of_Icc hab)
      ((hφc.abs.const_smul (2 * B)).intervalIntegrable_of_Icc hab) ?_
    intro y _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_avgPot_le hV hB y) (abs_nonneg _)
  have e2 : |∫ y in a..b, corrPot V y * φ' y| ≤ 2 * B * ∫ y in a..b, |φ' y| := by
    refine (abs_integral_le_integral_abs hab).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on hab
      ((((continuous_corrPot hV).continuousOn.mul hφ'c).abs).intervalIntegrable_of_Icc hab)
      ((hφ'c.abs.const_smul (2 * B)).intervalIntegrable_of_Icc hab) ?_
    intro y _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_corrPot_le hV hB y) (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add e1 e2)

/-- Cauchy–Schwarz on a compact interval, for functions continuous on it. -/
theorem integral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hw : ContinuousOn w (Icc a b)) :
    ∫ y in a..b, u y * w y ≤ √(∫ y in a..b, u y ^ 2) * √(∫ y in a..b, w y ^ 2) := by
  set A := ∫ y in a..b, u y ^ 2 with hAdef
  set X := ∫ y in a..b, u y * w y with hXdef
  set C := ∫ y in a..b, w y ^ 2 with hCdef
  have hA : 0 ≤ A := integral_nonneg hab (fun y _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * X) * t + C := by
    intro t
    have h0 : 0 ≤ ∫ y in a..b, (t * u y - w y) ^ 2 :=
      integral_nonneg hab (fun y _ => sq_nonneg _)
    have e : ∀ y, (t * u y - w y) ^ 2 = t ^ 2 * u y ^ 2 - 2 * t * (u y * w y) + w y ^ 2 :=
      fun y => by ring
    simp_rw [e] at h0
    have i1 : IntervalIntegrable (fun y => t ^ 2 * u y ^ 2) volume a b :=
      ((hu.pow 2).const_smul (t ^ 2)).intervalIntegrable_of_Icc hab
    have i2 : IntervalIntegrable (fun y => 2 * t * (u y * w y)) volume a b :=
      ((hu.mul hw).const_smul (2 * t)).intervalIntegrable_of_Icc hab
    have i3 : IntervalIntegrable (fun y => w y ^ 2) volume a b :=
      (hw.pow 2).intervalIntegrable_of_Icc hab
    rw [integral_add (i1.sub i2) i3, integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h0
    nlinarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hX2 : X ^ 2 ≤ A * C := by nlinarith
  calc X ≤ |X| := le_abs_self X
    _ ≤ √(A * C) := Real.abs_le_sqrt hX2
    _ = √A * √C := Real.sqrt_mul hA C

/-- **Energy bound** (§4.2): for `ψ : ℝ → F` (e.g. `F = ℂ`) continuously differentiable on
`[a, b]` and vanishing at both ends,
`|∫ V |ψ|²| ≤ 2B ‖ψ‖₂² + 4B ‖ψ‖₂ ‖ψ'‖₂`.
The paper states the one-sided bound; the two-sided one holds since the hypothesis is symmetric. -/
theorem energy_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {s : Set ℝ} (hs : s.Countable)
    (hVc : ∀ y ∉ s, ContinuousAt V y) {B : ℝ} (hB : PrunedBound V B)
    {a b : ℝ} (hab : a ≤ b) {ψ ψ' : ℝ → F} (hψc : ContinuousOn ψ (Icc a b))
    (hψd : ∀ y ∈ Ioo a b, HasDerivAt ψ (ψ' y) y) (hψ'c : ContinuousOn ψ' (Icc a b))
    (ha : ψ a = 0) (hb : ψ b = 0) :
    |∫ y in a..b, V y * ‖ψ y‖ ^ 2| ≤
      2 * B * (∫ y in a..b, ‖ψ y‖ ^ 2) +
        4 * B * (√(∫ y in a..b, ‖ψ y‖ ^ 2) * √(∫ y in a..b, ‖ψ' y‖ ^ 2)) := by
  have hB0 := hB.nonneg
  have hnψ : ContinuousOn (fun y => ‖ψ y‖) (Icc a b) := hψc.norm
  have hnψ' : ContinuousOn (fun y => ‖ψ' y‖) (Icc a b) := hψ'c.norm
  have hφ'c : ContinuousOn (fun y => 2 * inner ℝ (ψ y) (ψ' y)) (Icc a b) :=
    continuousOn_const.mul (hψc.inner hψ'c)
  have main := abs_integral_pot_mul_le hV hs hVc hB hab (φ := fun y => ‖ψ y‖ ^ 2)
    (φ' := fun y => 2 * inner ℝ (ψ y) (ψ' y)) (hnψ.pow 2)
    (fun y hy => (hψd y hy).norm_sq) hφ'c (by simp [ha]) (by simp [hb])
  have e1 : ∫ y in a..b, |‖ψ y‖ ^ 2| = ∫ y in a..b, ‖ψ y‖ ^ 2 := by
    congr 1; ext y; exact abs_of_nonneg (sq_nonneg _)
  have e2 : ∫ y in a..b, |2 * inner ℝ (ψ y) (ψ' y)| ≤ 2 * ∫ y in a..b, ‖ψ y‖ * ‖ψ' y‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on hab (hφ'c.abs.intervalIntegrable_of_Icc hab)
      (((hnψ.mul hnψ').const_smul (2 : ℝ)).intervalIntegrable_of_Icc hab) ?_
    intro y _
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
  have e3 := integral_mul_le_sqrt_mul_sqrt hab hnψ hnψ'
  rw [e1] at main
  calc _ ≤ _ := main
    _ ≤ 2 * B * (∫ y in a..b, ‖ψ y‖ ^ 2) + 2 * B * (2 * ∫ y in a..b, ‖ψ y‖ * ‖ψ' y‖) := by
        gcongr
    _ ≤ _ := by nlinarith

/-- **Energy bound, kinetic form** (§4.2): with the same hypotheses,
`√2 |∫ V |ψ|²| ≤ ½ ∫ |ψ'|² + (16 B² + 3 B) ∫ |ψ|²`.
For `B = C√m` (the pruning threshold) the constant is `16 C² m + 3 C √m = O(m)`. -/
theorem energy_bound_kinetic {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {s : Set ℝ} (hs : s.Countable)
    (hVc : ∀ y ∉ s, ContinuousAt V y) {B : ℝ} (hB : PrunedBound V B)
    {a b : ℝ} (hab : a ≤ b) {ψ ψ' : ℝ → F} (hψc : ContinuousOn ψ (Icc a b))
    (hψd : ∀ y ∈ Ioo a b, HasDerivAt ψ (ψ' y) y) (hψ'c : ContinuousOn ψ' (Icc a b))
    (ha : ψ a = 0) (hb : ψ b = 0) :
    √2 * |∫ y in a..b, V y * ‖ψ y‖ ^ 2| ≤
      1 / 2 * (∫ y in a..b, ‖ψ' y‖ ^ 2) + (16 * B ^ 2 + 3 * B) * ∫ y in a..b, ‖ψ y‖ ^ 2 := by
  have hB0 := hB.nonneg
  have h := energy_bound hV hs hVc hB hab hψc hψd hψ'c ha hb
  set A := ∫ y in a..b, ‖ψ y‖ ^ 2
  set C := ∫ y in a..b, ‖ψ' y‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg hab (fun y _ => sq_nonneg _)
  have hC : 0 ≤ C := integral_nonneg hab (fun y _ => sq_nonneg _)
  have hsA := Real.sq_sqrt hA
  have hsC := Real.sq_sqrt hC
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hr0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hr : √2 ≤ 3 / 2 := by nlinarith
  have hsA0 := Real.sqrt_nonneg A
  have hsC0 := Real.sqrt_nonneg C
  have key : √2 * (2 * B * A + 4 * B * (√A * √C)) ≤ 1 / 2 * C + (16 * B ^ 2 + 3 * B) * A := by
    have hsq : 0 ≤ (√C - 4 * √2 * B * √A) ^ 2 := sq_nonneg _
    have expand : (√C - 4 * √2 * B * √A) ^ 2 =
        C - 8 * √2 * B * (√A * √C) + 32 * B ^ 2 * A := by
      have : (√C - 4 * √2 * B * √A) ^ 2 =
          √C ^ 2 - 8 * √2 * B * (√A * √C) + 16 * √2 ^ 2 * B ^ 2 * √A ^ 2 := by ring
      rw [this, hsC, h2, hsA]; ring
    have p1 : √2 * (2 * B * A) ≤ 3 / 2 * (2 * B * A) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    linarith
  calc √2 * |∫ y in a..b, V y * ‖ψ y‖ ^ 2|
      ≤ √2 * (2 * B * A + 4 * B * (√A * √C)) := mul_le_mul_of_nonneg_left h hr0
    _ ≤ _ := key

/-- **Energy bound for normalized states** (§4.2): if `∫ |ψ|² = 1` then
`√2 ∫ V |ψ|² ≤ ½ ∫ |ψ'|² + 16 B² + 3 B`. -/
theorem energy_bound_normalized {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {s : Set ℝ} (hs : s.Countable)
    (hVc : ∀ y ∉ s, ContinuousAt V y) {B : ℝ} (hB : PrunedBound V B)
    {a b : ℝ} (hab : a ≤ b) {ψ ψ' : ℝ → F} (hψc : ContinuousOn ψ (Icc a b))
    (hψd : ∀ y ∈ Ioo a b, HasDerivAt ψ (ψ' y) y) (hψ'c : ContinuousOn ψ' (Icc a b))
    (ha : ψ a = 0) (hb : ψ b = 0) (hnorm : ∫ y in a..b, ‖ψ y‖ ^ 2 = 1) :
    √2 * ∫ y in a..b, V y * ‖ψ y‖ ^ 2 ≤
      1 / 2 * (∫ y in a..b, ‖ψ' y‖ ^ 2) + (16 * B ^ 2 + 3 * B) := by
  have h := energy_bound_kinetic hV hs hVc hB hab hψc hψd hψ'c ha hb
  rw [hnorm, mul_one] at h
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg 2)).trans h

/-! ### The pruning construction itself -/

/-- The unit cell `I_n = [n, n+1)` is *good* for `V₀` at threshold `B` if all partial integrals
of `V₀` inside it are bounded by `B` (§4.2, pruning rule with `B = C√m`). -/
def GoodCell (V₀ : ℝ → ℝ) (B : ℝ) (n : ℤ) : Prop :=
  ∀ y' ∈ Ico (n : ℝ) (n + 1), ∀ y'' ∈ Ico (n : ℝ) (n + 1), |∫ t in y'..y'', V₀ t| ≤ B

/-- The pruned potential (§4.2): `V = V₀` on good cells, `V = 0` on the other cells. -/
def prune (V₀ : ℝ → ℝ) (B : ℝ) : ℝ → ℝ :=
  {y : ℝ | GoodCell V₀ B ⌊y⌋}.indicator V₀

lemma measurableSet_goodSet (V₀ : ℝ → ℝ) (B : ℝ) :
    MeasurableSet {y : ℝ | GoodCell V₀ B ⌊y⌋} :=
  Int.measurable_floor (Set.to_countable {n : ℤ | GoodCell V₀ B n}).measurableSet

theorem locallyIntegrable_prune {V₀ : ℝ → ℝ} (hV₀ : LocallyIntegrable V₀ volume) (B : ℝ) :
    LocallyIntegrable (prune V₀ B) volume :=
  hV₀.indicator (measurableSet_goodSet V₀ B)

lemma prune_of_good {V₀ : ℝ → ℝ} {B : ℝ} {n : ℤ} (hn : GoodCell V₀ B n) {y : ℝ}
    (hy : y ∈ Ico (n : ℝ) (n + 1)) : prune V₀ B y = V₀ y := by
  have h : ⌊y⌋ = n := Int.floor_eq_iff.mpr hy
  exact Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq, h]; exact hn) V₀

lemma prune_of_bad {V₀ : ℝ → ℝ} {B : ℝ} {n : ℤ} (hn : ¬ GoodCell V₀ B n) {y : ℝ}
    (hy : y ∈ Ico (n : ℝ) (n + 1)) : prune V₀ B y = 0 := by
  have h : ⌊y⌋ = n := Int.floor_eq_iff.mpr hy
  exact Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, h]; exact hn) V₀

/-- **The pruned potential satisfies the cell bound** (§4.2): for `V₀` locally integrable and
`B ≥ 0`, `prune V₀ B` has all partial integrals on each closed cell `[n, n+1]` bounded by `B`
(the endpoint `n + 1` is handled by continuity of the primitive). -/
theorem prunedBound_prune {V₀ : ℝ → ℝ} (hV₀ : LocallyIntegrable V₀ volume) {B : ℝ}
    (hB : 0 ≤ B) : PrunedBound (prune V₀ B) B := by
  intro n y' hy' y'' hy''
  have hsub : ∀ x ∈ uIoc y' y'', x ≠ (n : ℝ) + 1 → x ∈ Ico (n : ℝ) (n + 1) := by
    intro x hx hne
    have hx' := uIcc_subset_Icc hy' hy'' (uIoc_subset_uIcc hx)
    exact ⟨hx'.1, lt_of_le_of_ne hx'.2 hne⟩
  have hae : ∀ᵐ x ∂volume, x ∉ ({(n : ℝ) + 1} : Set ℝ) :=
    (Set.countable_singleton _).ae_notMem volume
  by_cases hg : GoodCell V₀ B n
  · rw [intervalIntegral.integral_congr_ae (g := V₀) (hae.mono fun x hx hxI =>
      prune_of_good hg (hsub x hxI fun h => hx (Set.mem_singleton_iff.mpr h)))]
    set F : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, V₀ t with hFdef
    have hF : Continuous F := continuous_primitive' hV₀
    have hint : ∀ a b, ∫ t in a..b, V₀ t = F b - F a := fun a b =>
      (integral_interval_sub_left (intervalIntegrable_of_locallyIntegrable hV₀ 0 b)
        (intervalIntegrable_of_locallyIntegrable hV₀ 0 a)).symm
    have hS : IsClosed {p : ℝ × ℝ | |F p.2 - F p.1| ≤ B} :=
      isClosed_le (by fun_prop) continuous_const
    have hsub2 : Ico (n : ℝ) (n + 1) ×ˢ Ico (n : ℝ) (n + 1) ⊆
        {p : ℝ × ℝ | |F p.2 - F p.1| ≤ B} := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      simp only [Set.mem_ofPred_eq]
      rw [← hint]
      exact hg a ha b hb
    have hcl := hS.closure_subset_iff.mpr hsub2
    rw [closure_prod_eq, closure_Ico (by linarith : (n : ℝ) ≠ n + 1)] at hcl
    have := hcl (Set.mk_mem_prod hy' hy'')
    simp only [Set.mem_ofPred_eq] at this
    rw [hint]
    exact this
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) (hae.mono fun x hx hxI =>
      prune_of_bad hg (hsub x hxI fun h => hx (Set.mem_singleton_iff.mpr h)))]
    simpa using hB

/-- The pruned potential of a continuous `V₀` is continuous away from the integers. -/
theorem continuousAt_prune {V₀ : ℝ → ℝ} (hV₀ : Continuous V₀) (B : ℝ) {y : ℝ}
    (hy : y ∉ Set.range (Int.cast : ℤ → ℝ)) : ContinuousAt (prune V₀ B) y := by
  have h1 : (⌊y⌋ : ℝ) < y := lt_of_le_of_ne (Int.floor_le y) (fun h => hy ⟨⌊y⌋, h⟩)
  have h2 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  have hnhds : Ioo (⌊y⌋ : ℝ) (⌊y⌋ + 1) ∈ 𝓝 y := Ioo_mem_nhds h1 h2
  by_cases hg : GoodCell V₀ B ⌊y⌋
  · refine hV₀.continuousAt.congr ?_
    filter_upwards [hnhds] with z hz
    exact (prune_of_good hg ⟨hz.1.le, hz.2⟩).symm
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) y).congr ?_
    filter_upwards [hnhds] with z hz
    exact (prune_of_bad hg ⟨hz.1.le, hz.2⟩).symm

/-- **Energy bound for the paper's pruned potential** (§4.2, last display before the
quasi-randomness argument): for continuous `V₀` (e.g. the finite prime-cosine sum) and threshold
`B = C√m ≥ 0`, `√2 |∫ V |ψ|²| ≤ ½ ∫ |ψ'|² + (16 B² + 3 B) ∫ |ψ|²` with `V = prune V₀ B`. -/
theorem energy_bound_pruned {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {V₀ : ℝ → ℝ} (hV₀ : Continuous V₀) {B : ℝ} (hB : 0 ≤ B)
    {a b : ℝ} (hab : a ≤ b) {ψ ψ' : ℝ → F} (hψc : ContinuousOn ψ (Icc a b))
    (hψd : ∀ y ∈ Ioo a b, HasDerivAt ψ (ψ' y) y) (hψ'c : ContinuousOn ψ' (Icc a b))
    (ha : ψ a = 0) (hb : ψ b = 0) :
    √2 * |∫ y in a..b, prune V₀ B y * ‖ψ y‖ ^ 2| ≤
      1 / 2 * (∫ y in a..b, ‖ψ' y‖ ^ 2) + (16 * B ^ 2 + 3 * B) * ∫ y in a..b, ‖ψ y‖ ^ 2 :=
  energy_bound_kinetic (locallyIntegrable_prune hV₀.locallyIntegrable B)
    (Set.countable_range _) (fun _ hy => continuousAt_prune hV₀ B hy)
    (prunedBound_prune hV₀.locallyIntegrable hB) hab hψc hψd hψ'c ha hb

/-! ## Part B. Continuum limit of the tridiagonal recursion near the edge -/

/-- Writing powers `L ^ (k/6)` as integer powers of `L ^ (1/6)`. -/
lemma rpow_eq_zpow_sixth {L : ℝ} (hL : 0 < L) (q : ℝ) (k : ℤ) (hq : q = k / 6) :
    L ^ q = (L ^ ((1 : ℝ) / 6)) ^ k := by
  rw [hq, ← Real.rpow_intCast, ← Real.rpow_mul hL.le]
  congr 1
  ring

/-- All the fractional powers `L ^ (k/6)` are integer powers of `l = L^{1/6}`. -/
lemma sixth_root_facts {L : ℝ} (hL : 0 < L) :
    ∃ l : ℝ, 0 < l ∧ L = l ^ 6 ∧ ∀ (q : ℝ) (k : ℤ), q = k / 6 → L ^ q = l ^ k := by
  refine ⟨L ^ ((1 : ℝ) / 6), Real.rpow_pos_of_pos hL _, ?_, rpow_eq_zpow_sixth hL⟩
  have := rpow_eq_zpow_sixth hL 1 6 (by norm_num)
  rw [Real.rpow_one, zpow_ofNat] at this
  exact this

/-- The rescaled site coordinate `y(i) = (3/2) i^{2/3}`. -/
def ycoord (i : ℝ) : ℝ := 3 / 2 * i ^ ((2 : ℝ) / 3)

/-- `dy/di = i^{-1/3}` (§4.2). -/
theorem hasDerivAt_ycoord {i : ℝ} (hi : 0 < i) : HasDerivAt ycoord (i ^ (-(1 : ℝ) / 3)) i := by
  show HasDerivAt (fun y => 3 / 2 * y ^ ((2 : ℝ) / 3)) _ i
  have := (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl hi.ne')).const_mul (3 / 2 : ℝ)
  convert this using 1
  rw [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num]
  ring

/-- Lipschitz bound for `t ↦ t^{-1/3}` on `[m, ∞)`. -/
lemma abs_rpow_neg_third_sub_le {m c d : ℝ} (hm : 0 < m) (hc : m ≤ c) (hd : m ≤ d) :
    |c ^ (-(1 : ℝ) / 3) - d ^ (-(1 : ℝ) / 3)| ≤ 1 / 3 * m ^ (-(4 : ℝ) / 3) * |c - d| := by
  have hderiv : ∀ t ∈ Ici m, HasDerivWithinAt (fun t : ℝ => t ^ (-(1 : ℝ) / 3))
      ((-(1 : ℝ) / 3) * t ^ (-(1 : ℝ) / 3 - 1)) (Ici m) t :=
    fun t ht => (Real.hasDerivAt_rpow_const (Or.inl (hm.trans_le ht).ne')).hasDerivWithinAt
  have hbound : ∀ t ∈ Ici m, ‖(-(1 : ℝ) / 3) * t ^ (-(1 : ℝ) / 3 - 1)‖ ≤
      1 / 3 * m ^ (-(4 : ℝ) / 3) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, show (-(1 : ℝ) / 3 - 1) = -(4 : ℝ) / 3 by norm_num,
      abs_of_pos (Real.rpow_pos_of_pos (hm.trans_le ht) _)]
    have : t ^ (-(4 : ℝ) / 3) ≤ m ^ (-(4 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hm ht (by norm_num)
    have h3 : |(-(1 : ℝ) / 3)| = 1 / 3 := by norm_num [abs_div]
    rw [h3]
    linarith
  have := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hd hc
  simpa [Real.norm_eq_abs] using this

/-- **Edge coordinate, site form**: for `0 ≤ h ≤ L/2`,
`|(y(L+1) - y(L+1-h)) - h L^{-1/3}| ≤ (1/3) (L/2)^{-4/3} (h+1) h`. -/
theorem ycoord_edge_shift {L h : ℝ} (hL : 0 < L) (hh : 0 ≤ h) (hhL : h ≤ L / 2) :
    |(ycoord (L + 1) - ycoord (L + 1 - h)) - h * L ^ (-(1 : ℝ) / 3)| ≤
      1 / 3 * (L / 2) ^ (-(4 : ℝ) / 3) * (h + 1) * h := by
  set K := 1 / 3 * (L / 2) ^ (-(4 : ℝ) / 3) * (h + 1) with hK
  set D : ℝ → ℝ := fun t => ycoord t - L ^ (-(1 : ℝ) / 3) * t with hD
  have hm : 0 < L / 2 := by positivity
  have hderiv : ∀ t ∈ Icc (L + 1 - h) (L + 1), HasDerivWithinAt D
      (t ^ (-(1 : ℝ) / 3) - L ^ (-(1 : ℝ) / 3)) (Icc (L + 1 - h) (L + 1)) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have := (hasDerivAt_ycoord htpos).sub ((hasDerivAt_id' t).const_mul (L ^ (-(1 : ℝ) / 3)))
    convert this.hasDerivWithinAt using 1
    ring
  have hbound : ∀ t ∈ Icc (L + 1 - h) (L + 1),
      ‖t ^ (-(1 : ℝ) / 3) - L ^ (-(1 : ℝ) / 3)‖ ≤ K := by
    intro t ht
    rw [Real.norm_eq_abs]
    have h1 := abs_rpow_neg_third_sub_le hm (c := t) (d := L) (by linarith [ht.1]) (by linarith)
    have h2 : |t - L| ≤ h + 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h3 : 0 ≤ 1 / 3 * (L / 2) ^ (-(4 : ℝ) / 3) := by positivity
    calc _ ≤ _ := h1
      _ ≤ 1 / 3 * (L / 2) ^ (-(4 : ℝ) / 3) * (h + 1) := mul_le_mul_of_nonneg_left h2 h3
  have := (convex_Icc (L + 1 - h) (L + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show L + 1 - (L + 1 - h) = h by ring,
    abs_of_nonneg hh] at this
  convert this using 2
  simp only [hD]
  ring

lemma two_rpow_four_thirds_le : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 3 := by
  have h : ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (4 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) := by positivity
  by_contra hc
  have hc' : 3 < (2 : ℝ) ^ ((4 : ℝ) / 3) := lt_of_not_ge hc
  have : (3 : ℝ) ^ (3 : ℕ) < ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) := by gcongr
  rw [h] at this
  norm_num at this

/-- **Edge coordinate** (§4.2, "`y_{L+1} - y_i ≃ x`"): for `i = L + 1 - x L^{1/3}` with
`0 ≤ x ≤ L^{2/3}/2`, `|(y_{L+1} - y_i) - x| ≤ x² L^{-2/3} + x / L`.
(The error is `O(x² L^{-2/3})`, smaller than the `O(x² L^{-1/3})` one might guess, plus an
`O(x/L)` piece from the shift `L + 1` versus `L`.) -/
theorem ycoord_edge_approx {L x : ℝ} (hL : 0 < L) (hx : 0 ≤ x)
    (hxL : x ≤ L ^ ((2 : ℝ) / 3) / 2) :
    |(ycoord (L + 1) - ycoord (L + 1 - x * L ^ ((1 : ℝ) / 3))) - x| ≤
      x ^ 2 * L ^ (-(2 : ℝ) / 3) + x / L := by
  obtain ⟨l, hl0, e6, key⟩ := sixth_root_facts hL
  have e13 : L ^ ((1 : ℝ) / 3) = l ^ 2 := by
    rw [key _ 2 (by norm_num)]; norm_num
  have e23 : L ^ ((2 : ℝ) / 3) = l ^ 4 := by
    rw [key _ 4 (by norm_num)]; norm_num
  have em13 : L ^ (-(1 : ℝ) / 3) = (l ^ 2)⁻¹ := by
    rw [key _ (-2) (by norm_num)]; norm_num
  have em23 : L ^ (-(2 : ℝ) / 3) = (l ^ 4)⁻¹ := by
    rw [key _ (-4) (by norm_num)]; norm_num
  have em43 : (L / 2) ^ (-(4 : ℝ) / 3) = (l ^ 8)⁻¹ * (2 : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [Real.div_rpow hL.le (by norm_num), key _ (-8) (by norm_num),
      show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, Real.rpow_neg (by norm_num)]
    norm_num
  have hh : 0 ≤ x * L ^ ((1 : ℝ) / 3) := by positivity
  have hhL : x * L ^ ((1 : ℝ) / 3) ≤ L / 2 := by
    rw [e13, e6]
    rw [e23] at hxL
    have := mul_le_mul_of_nonneg_right hxL (sq_nonneg l)
    nlinarith
  have main := ycoord_edge_shift hL hh hhL
  rw [e13, em13, em43] at main
  rw [e13, em23]
  have hxl : x * l ^ 2 * (l ^ 2)⁻¹ = x := by field_simp
  rw [hxl] at main
  refine main.trans ?_
  have h2 := two_rpow_four_thirds_le
  have hpos : 0 ≤ (l ^ 8)⁻¹ * (x * l ^ 2 + 1) * (x * l ^ 2) := by positivity
  calc 1 / 3 * ((l ^ 8)⁻¹ * 2 ^ ((4 : ℝ) / 3)) * (x * l ^ 2 + 1) * (x * l ^ 2)
      = 2 ^ ((4 : ℝ) / 3) / 3 * ((l ^ 8)⁻¹ * (x * l ^ 2 + 1) * (x * l ^ 2)) := by ring
    _ ≤ 1 * ((l ^ 8)⁻¹ * (x * l ^ 2 + 1) * (x * l ^ 2)) := by
        gcongr; linarith
    _ = x ^ 2 * (l ^ 4)⁻¹ + x / L := by rw [e6]; field_simp

/-- **Second difference by Taylor's theorem**: if `f' = f1`, `f1' = f2`, `f2' = f3` and
`|f3| ≤ M` on `[x - ε, x + ε]`, then `|f(x+ε) + f(x-ε) - 2 f(x) - ε² f''(x)| ≤ M ε³ / 3`. -/
theorem second_difference_taylor {f f1 f2 f3 : ℝ → ℝ} {x ε M : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hf2 : ∀ t, HasDerivAt f2 (f3 t) t) (hM : ∀ t ∈ Icc (x - ε) (x + ε), |f3 t| ≤ M) :
    |f (x + ε) + f (x - ε) - 2 * f x - ε ^ 2 * f2 x| ≤ M * ε ^ 3 / 3 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hf1c : Continuous f1 := continuous_iff_continuousAt.2 fun t => (hf1 t).continuousAt
  have hf2c : Continuous f2 := continuous_iff_continuousAt.2 fun t => (hf2 t).continuousAt
  -- Step 1: `|f''(x+t) + f''(x-t) - 2 f''(x)| ≤ 2 M t`.
  have s1 : ∀ t ∈ Icc (0 : ℝ) ε, |f2 (x + t) + f2 (x - t) - 2 * f2 x| ≤ 2 * M * t := by
    have hp := norm_image_sub_le_of_norm_deriv_right_le_segment (a := 0) (b := ε) (C := M)
      (f := fun t => f2 (x + t)) (f' := fun t => f3 (x + t)) (by fun_prop)
      (fun t _ => ((hf2 (x + t)).comp_const_add x t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact hM _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hm := norm_image_sub_le_of_norm_deriv_right_le_segment (a := 0) (b := ε) (C := M)
      (f := fun t => f2 (x - t)) (f' := fun t => -f3 (x - t)) (by fun_prop)
      (fun t _ => ((hf2 (x - t)).comp_const_sub x t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_neg]
        exact hM _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    intro t ht
    have h1 := hp t ht
    have h2 := hm t ht
    simp only [add_zero, sub_zero, Real.norm_eq_abs] at h1 h2
    calc |f2 (x + t) + f2 (x - t) - 2 * f2 x|
        = |(f2 (x + t) - f2 x) + (f2 (x - t) - f2 x)| := by ring_nf
      _ ≤ |f2 (x + t) - f2 x| + |f2 (x - t) - f2 x| := abs_add_le _ _
      _ ≤ M * t + M * t := add_le_add h1 h2
      _ = 2 * M * t := by ring
  -- Step 2: `|f'(x+t) - f'(x-t) - 2 t f''(x)| ≤ M t²`.
  have s2 : ∀ t ∈ Icc (0 : ℝ) ε, |f1 (x + t) - f1 (x - t) - 2 * t * f2 x| ≤ M * t ^ 2 := by
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := ε)
      (f := fun t => f1 (x + t) - f1 (x - t) - 2 * t * f2 x)
      (f' := fun t => f2 (x + t) + f2 (x - t) - 2 * f2 x)
      (B := fun t => M * t ^ 2) (B' := fun t => 2 * M * t) (by fun_prop)
      (fun t _ => by
        have := (((hf1 (x + t)).comp_const_add x t).sub
          ((hf1 (x - t)).comp_const_sub x t)).sub
          ((hasDerivAt_id' t).mul_const (2 * f2 x))
        convert this.hasDerivWithinAt using 1
        · funext u; simp only [Pi.sub_apply]; ring
        · ring)
      (by simp)
      (fun t => by
        have := (hasDerivAt_pow 2 t).const_mul M
        convert this using 1
        push_cast; ring)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact s1 t (Ico_subset_Icc_self ht))
    intro t ht
    simpa [Real.norm_eq_abs] using this ht
  -- Step 3: `|f(x+t) + f(x-t) - 2 f(x) - t² f''(x)| ≤ M t³ / 3`.
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := ε)
    (f := fun t => f (x + t) + f (x - t) - 2 * f x - t ^ 2 * f2 x)
    (f' := fun t => f1 (x + t) - f1 (x - t) - 2 * t * f2 x)
    (B := fun t => M * t ^ 3 / 3) (B' := fun t => M * t ^ 2) (by fun_prop)
    (fun t _ => by
      have := ((((hf (x + t)).comp_const_add x t).add
        ((hf (x - t)).comp_const_sub x t)).sub_const (2 * f x)).sub
        ((hasDerivAt_pow 2 t).mul_const (f2 x))
      convert this.hasDerivWithinAt using 1
      push_cast; ring)
    (by simp [two_mul])
    (fun t => by
      have := ((hasDerivAt_pow 3 t).const_mul M).div_const 3
      convert this using 1
      push_cast; ring)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact s2 t (Ico_subset_Icc_self ht))
  simpa [Real.norm_eq_abs] using this ⟨hε, le_rfl⟩

/-- Algebra behind `√L - √i` for `i = L + 1 - x L^{1/3}`, written with `l = L^{1/6}` and
`s = √i`, so that `√L = l³` and `s² = l⁶ + 1 - x l²`. -/
lemma sqrt_edge_aux {l s x : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hs2 : s ^ 2 = l ^ 6 + 1 - x * l ^ 2) :
    |l ^ 3 - s| ≤ x * l⁻¹ + (l ^ 3)⁻¹ ∧
      |2 * (l ^ 3 - s) - x * l⁻¹| ≤ x ^ 2 * (l ^ 5)⁻¹ + x * (l ^ 7)⁻¹ + 2 * (l ^ 3)⁻¹ := by
  have hl3 : 0 < l ^ 3 := pow_pos hl 3
  have hD : 0 < l ^ 3 + s := by positivity
  have e1 : l ^ 3 - s = (x * l ^ 2 - 1) / (l ^ 3 + s) := by
    rw [eq_div_iff hD.ne']
    linear_combination -hs2
  have hN : |x * l ^ 2 - 1| ≤ x * l ^ 2 + 1 := by
    have := mul_nonneg hx (sq_nonneg l)
    rw [abs_le]; constructor <;> linarith
  have b1 : |l ^ 3 - s| ≤ (x * l ^ 2 + 1) / l ^ 3 := by
    rw [e1, abs_div, abs_of_pos hD]
    have h0 : 0 ≤ x * l ^ 2 + 1 := by positivity
    calc |x * l ^ 2 - 1| / (l ^ 3 + s) ≤ (x * l ^ 2 + 1) / (l ^ 3 + s) := by gcongr
      _ ≤ (x * l ^ 2 + 1) / l ^ 3 := by gcongr; linarith
  have b1' : (x * l ^ 2 + 1) / l ^ 3 = x * l⁻¹ + (l ^ 3)⁻¹ := by field_simp
  refine ⟨b1.trans b1'.le, ?_⟩
  have e2 : 2 * (l ^ 3 - s) - x * l⁻¹ =
      x * (l ^ 3 - s) / (l * (l ^ 3 + s)) - 2 / (l ^ 3 + s) := by
    field_simp
    linear_combination (-2 * l) * hs2
  rw [e2]
  have t1 : |x * (l ^ 3 - s) / (l * (l ^ 3 + s))| ≤
      x * ((x * l ^ 2 + 1) / l ^ 3) / (l * l ^ 3) := by
    rw [abs_div, abs_mul, abs_of_nonneg hx, abs_of_pos (by positivity : 0 < l * (l ^ 3 + s))]
    have : 0 ≤ x * ((x * l ^ 2 + 1) / l ^ 3) := by positivity
    calc x * |l ^ 3 - s| / (l * (l ^ 3 + s))
        ≤ x * ((x * l ^ 2 + 1) / l ^ 3) / (l * (l ^ 3 + s)) := by gcongr
      _ ≤ x * ((x * l ^ 2 + 1) / l ^ 3) / (l * l ^ 3) := by gcongr; linarith
  have t2 : |2 / (l ^ 3 + s)| ≤ 2 / l ^ 3 := by
    rw [abs_div, abs_two, abs_of_pos hD]
    gcongr; linarith
  calc _ ≤ |x * (l ^ 3 - s) / (l * (l ^ 3 + s))| + |2 / (l ^ 3 + s)| := abs_sub _ _
    _ ≤ x * ((x * l ^ 2 + 1) / l ^ 3) / (l * l ^ 3) + 2 / l ^ 3 := add_le_add t1 t2
    _ = _ := by field_simp

/-- `|√L - √i| ≤ x L^{-1/6} + L^{-1/2}` for `i = L + 1 - x L^{1/3} ≥ 0`. -/
theorem sqrt_edge_diff {L x i : ℝ} (hL : 0 < L) (hx : 0 ≤ x)
    (hi : i = L + 1 - x * L ^ ((1 : ℝ) / 3)) (hi0 : 0 ≤ i) :
    |√L - √i| ≤ x * L ^ (-(1 : ℝ) / 6) + L ^ (-(1 : ℝ) / 2) := by
  obtain ⟨l, hl0, e6, key⟩ := sixth_root_facts hL
  have e13 : L ^ ((1 : ℝ) / 3) = l ^ 2 := by rw [key _ 2 (by norm_num)]; norm_num
  have hsqL : √L = l ^ 3 := by rw [Real.sqrt_eq_rpow, key _ 3 (by norm_num)]; norm_num
  have hs2 : √i ^ 2 = l ^ 6 + 1 - x * l ^ 2 := by rw [Real.sq_sqrt hi0, hi, e13, ← e6]
  rw [hsqL, key _ (-1) (by norm_num), key _ (-3) (by norm_num)]
  norm_num
  exact (sqrt_edge_aux hl0 (Real.sqrt_nonneg i) hx hs2).1

/-- **Potential term** (§4.1, `2(√L - √i) ψ_i ≃ L^{-1/6} x f(x)`): for
`i = L + 1 - x L^{1/3} ≥ 0`,
`|2(√L - √i) - x L^{-1/6}| ≤ x² L^{-5/6} + x L^{-7/6} + 2 L^{-1/2}`.
The `2 L^{-1/2}` piece comes from `L + 1` versus `L` in the definition of `x`; it is
`O(L^{-1/3})` relative to the leading `L^{-1/6}` scale. -/
theorem potential_term {L x i : ℝ} (hL : 0 < L) (hx : 0 ≤ x)
    (hi : i = L + 1 - x * L ^ ((1 : ℝ) / 3)) (hi0 : 0 ≤ i) :
    |2 * (√L - √i) - x * L ^ (-(1 : ℝ) / 6)| ≤
      x ^ 2 * L ^ (-(5 : ℝ) / 6) + x * L ^ (-(7 : ℝ) / 6) + 2 * L ^ (-(1 : ℝ) / 2) := by
  obtain ⟨l, hl0, e6, key⟩ := sixth_root_facts hL
  have e13 : L ^ ((1 : ℝ) / 3) = l ^ 2 := by rw [key _ 2 (by norm_num)]; norm_num
  have hsqL : √L = l ^ 3 := by rw [Real.sqrt_eq_rpow, key _ 3 (by norm_num)]; norm_num
  have hs2 : √i ^ 2 = l ^ 6 + 1 - x * l ^ 2 := by rw [Real.sq_sqrt hi0, hi, e13, ← e6]
  rw [hsqL, key _ (-1) (by norm_num), key _ (-5) (by norm_num), key _ (-7) (by norm_num),
    key _ (-3) (by norm_num)]
  norm_num
  exact (sqrt_edge_aux hl0 (Real.sqrt_nonneg i) hx hs2).2

/-- The edge sampling `ψ_j = f((L + 1 - j) L^{-1/3})` of a profile `f` (§4.1). -/
def edgeSample (f : ℝ → ℝ) (L j : ℝ) : ℝ := f ((L + 1 - j) * L ^ (-(1 : ℝ) / 3))

/-- **Kinetic term** (§4.1, `√i (2ψ_i - ψ_{i+1} - ψ_{i-1}) ≃ -L^{-1/6} f''(x)`): for
`i = L + 1 - x L^{1/3} ≥ 0` and `|f'''| ≤ M` on `[x - L^{-1/3}, x + L^{-1/3}]`,
`|√i (2ψ_i - ψ_{i+1} - ψ_{i-1}) + L^{-1/6} f''(x)| ≤ √i M / (3L) + (x L^{-5/6} + L^{-7/6}) |f''(x)|`.
The first error is the Taylor remainder, the second replaces the hopping `√i` by `√L`. -/
theorem kinetic_term {f f1 f2 f3 : ℝ → ℝ} {L x i M : ℝ} (hL : 0 < L) (hx : 0 ≤ x)
    (hi : i = L + 1 - x * L ^ ((1 : ℝ) / 3)) (hi0 : 0 ≤ i)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hf2 : ∀ t, HasDerivAt f2 (f3 t) t)
    (hM : ∀ t ∈ Icc (x - L ^ (-(1 : ℝ) / 3)) (x + L ^ (-(1 : ℝ) / 3)), |f3 t| ≤ M) :
    |√i * (2 * edgeSample f L i - edgeSample f L (i + 1) - edgeSample f L (i - 1)) +
        L ^ (-(1 : ℝ) / 6) * f2 x| ≤
      √i * M / (3 * L) + (x * L ^ (-(5 : ℝ) / 6) + L ^ (-(7 : ℝ) / 6)) * |f2 x| := by
  obtain ⟨l, hl0, e6, key⟩ := sixth_root_facts hL
  have e13 : L ^ ((1 : ℝ) / 3) = l ^ 2 := by rw [key _ 2 (by norm_num)]; norm_num
  have hs2 : √i ^ 2 = l ^ 6 + 1 - x * l ^ 2 := by rw [Real.sq_sqrt hi0, hi, e13, ← e6]
  have aux := (sqrt_edge_aux hl0 (Real.sqrt_nonneg i) hx hs2).1
  set ε := L ^ (-(1 : ℝ) / 3) with hεdef
  have hε : ε = (l ^ 2)⁻¹ := by rw [hεdef, key _ (-2) (by norm_num)]; norm_num
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hxε : (L + 1 - i) * ε = x := by
    rw [hi, e13, hε]; field_simp; ring
  have h0 : edgeSample f L i = f x := by unfold edgeSample; rw [← hεdef, hxε]
  have hp : edgeSample f L (i + 1) = f (x - ε) := by
    unfold edgeSample; rw [← hεdef, ← hxε]; congr 1; ring
  have hm : edgeSample f L (i - 1) = f (x + ε) := by
    unfold edgeSample; rw [← hεdef, ← hxε]; congr 1; ring
  have T := second_difference_taylor hε0 hf hf1 hf2 hM
  rw [h0, hp, hm, key _ (-1) (by norm_num), key _ (-5) (by norm_num),
    key _ (-7) (by norm_num)]
  norm_num
  set A := f (x + ε) + f (x - ε) - 2 * f x - ε ^ 2 * f2 x with hA
  have eq : √i * (2 * f x - f (x - ε) - f (x + ε)) + l⁻¹ * f2 x =
      -(√i * A) + (l ^ 4)⁻¹ * (l ^ 3 - √i) * f2 x := by
    rw [hA, hε]; field_simp; ring
  rw [eq]
  have hsi := Real.sqrt_nonneg i
  have hε3 : ε ^ 3 = L⁻¹ := by rw [hε, e6]; field_simp
  calc _ ≤ |-(√i * A)| + |(l ^ 4)⁻¹ * (l ^ 3 - √i) * f2 x| := abs_add_le _ _
    _ = √i * |A| + (l ^ 4)⁻¹ * |l ^ 3 - √i| * |f2 x| := by
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hsi,
          abs_of_pos (by positivity : (0 : ℝ) < (l ^ 4)⁻¹)]
    _ ≤ √i * (M * ε ^ 3 / 3) + (l ^ 4)⁻¹ * (x * l⁻¹ + (l ^ 3)⁻¹) * |f2 x| := by
        gcongr
    _ = _ := by rw [hε3]; field_simp

/-- Row `i ≥ 1` of the Jacobi matrix `G_∞` of eq:Jinfty with diagonal `a` acting on `ψ`:
`(G ψ)_i = √(i-1) ψ_{i-1} + a_i ψ_i + √i ψ_{i+1}`. For the corner `G_L` one sets `ψ_{L+1} = 0`
(for the edge samples below this holds automatically when `f(0) = 0`). -/
def jacobiRow (a : ℕ → ℝ) (ψ : ℕ → ℝ) (i : ℕ) : ℝ :=
  √((i : ℝ) - 1) * ψ (i - 1) + a i * ψ i + √(i : ℝ) * ψ (i + 1)

/-- With `f(0) = 0` the edge sample vanishes at the corner site `L + 1`, so the rows of `G_L`
and of `G_∞` agree on the samples (the paper's boundary condition `ψ_{L+1} = 0`). -/
lemma edgeSample_corner {f : ℝ → ℝ} (hf0 : f 0 = 0) (L : ℝ) : edgeSample f L (L + 1) = 0 := by
  simp [edgeSample, hf0]

/-- Exact form of the paper's `[(2√L - G_L)ψ]_i ≃ √i(2ψ_i - ψ_{i+1} - ψ_{i-1}) + 2(√L - √i)ψ_i`:
the dropped piece is `(√i - √(i-1)) ψ_{i-1}` (plus the diagonal `-a_i ψ_i`). -/
theorem jacobiRow_decomp (a ψ : ℕ → ℝ) (i : ℕ) (L : ℝ) :
    2 * √L * ψ i - jacobiRow a ψ i =
      √(i : ℝ) * (2 * ψ i - ψ (i + 1) - ψ (i - 1)) + 2 * (√L - √(i : ℝ)) * ψ i +
        (√(i : ℝ) - √((i : ℝ) - 1)) * ψ (i - 1) - a i * ψ i := by
  unfold jacobiRow; ring

/-- The dropped hopping difference is small: `0 ≤ √i - √(i-1) ≤ 1/√i` for `i ≥ 1`. -/
lemma sqrt_sub_sqrt_pred {i : ℝ} (hi : 1 ≤ i) :
    0 ≤ √i - √(i - 1) ∧ √i - √(i - 1) ≤ 1 / √i := by
  have h1 : √(i - 1) ≤ √i := Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < √i := Real.sqrt_pos.mpr (by linarith)
  have h0 : 0 ≤ √(i - 1) := Real.sqrt_nonneg _
  have s1 := Real.sq_sqrt (show 0 ≤ i by linarith)
  have s2 := Real.sq_sqrt (show 0 ≤ i - 1 by linarith)
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ hpos]
  nlinarith

/-- **The Airy operator as the continuum limit of one row** (§4.1, `a_i = 0`): for the edge
samples `ψ_j = f((L+1-j) L^{-1/3})`, a row `1 ≤ i ≤ L + 1` and `x = (L+1-i) L^{-1/3}`,
`|L^{1/6} [(2√L - G)ψ]_i - (-f''(x) + x f(x))|` is bounded by `L^{1/6}` times
`√i M/(3L) + (x L^{-5/6} + L^{-7/6})|f''(x)| + (x² L^{-5/6} + x L^{-7/6} + 2L^{-1/2})|f(x)|
 + |f(x + L^{-1/3})|/√i`.
For fixed `x`, bounded `f, f'', f'''`, and `i ≍ L`, every term is `O(L^{-1/3})`. -/
theorem airy_row {f f1 f2 f3 : ℝ → ℝ} {L x M : ℝ} {i : ℕ} (hL : 0 < L) (hi1 : 1 ≤ i)
    (hiL : (i : ℝ) ≤ L + 1) (hx : x = (L + 1 - i) * L ^ (-(1 : ℝ) / 3))
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hf2 : ∀ t, HasDerivAt f2 (f3 t) t)
    (hM : ∀ t ∈ Icc (x - L ^ (-(1 : ℝ) / 3)) (x + L ^ (-(1 : ℝ) / 3)), |f3 t| ≤ M) :
    |L ^ ((1 : ℝ) / 6) *
        (2 * √L * edgeSample f L i - jacobiRow 0 (fun j => edgeSample f L j) i) -
        (-f2 x + x * f x)| ≤
      L ^ ((1 : ℝ) / 6) *
        (√(i : ℝ) * M / (3 * L) + (x * L ^ (-(5 : ℝ) / 6) + L ^ (-(7 : ℝ) / 6)) * |f2 x| +
          (x ^ 2 * L ^ (-(5 : ℝ) / 6) + x * L ^ (-(7 : ℝ) / 6) + 2 * L ^ (-(1 : ℝ) / 2)) *
            |f x| + |f (x + L ^ (-(1 : ℝ) / 3))| / √(i : ℝ)) := by
  obtain ⟨l, hl0, e6, key⟩ := sixth_root_facts hL
  have e13 : L ^ ((1 : ℝ) / 3) = l ^ 2 := by rw [key _ 2 (by norm_num)]; norm_num
  have em13 : L ^ (-(1 : ℝ) / 3) = (l ^ 2)⁻¹ := by rw [key _ (-2) (by norm_num)]; norm_num
  have hx0 : 0 ≤ x := by
    rw [hx]; exact mul_nonneg (by linarith) (Real.rpow_nonneg hL.le _)
  have hi : (i : ℝ) = L + 1 - x * L ^ ((1 : ℝ) / 3) := by
    rw [hx, e13, em13]; field_simp; ring
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have K := kinetic_term hL hx0 hi hi0 hf hf1 hf2 hM
  have P := potential_term hL hx0 hi hi0
  have Bd := sqrt_sub_sqrt_pred hi1'
  have hcast1 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi1]; simp
  have hψi : edgeSample f L i = f x := by
    unfold edgeSample; rw [← hx]
  have hψm : edgeSample f L ((i : ℝ) - 1) = f (x + L ^ (-(1 : ℝ) / 3)) := by
    unfold edgeSample; rw [hx]; congr 1; ring
  rw [show 2 * √L * edgeSample f L i - jacobiRow 0 (fun j => edgeSample f L j) i = _ from
    jacobiRow_decomp 0 (fun j : ℕ => edgeSample f L j) i L]
  simp only [Pi.zero_apply, zero_mul, sub_zero, hcast1, hcast2]
  rw [hψm] at K ⊢
  rw [hψi] at K ⊢
  have hl16 : L ^ ((1 : ℝ) / 6) * L ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hL]; norm_num
  have hl16pos : 0 < L ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hL _
  set c := L ^ ((1 : ℝ) / 6)
  set d := L ^ (-(1 : ℝ) / 6)
  set Kin := √(i : ℝ) * (2 * f x - edgeSample f L ((i : ℝ) + 1) - f (x + L ^ (-(1 : ℝ) / 3)))
  have eq : c * (Kin + 2 * (√L - √(i : ℝ)) * f x +
        (√(i : ℝ) - √((i : ℝ) - 1)) * f (x + L ^ (-(1 : ℝ) / 3))) - (-f2 x + x * f x) =
      c * ((Kin + d * f2 x) + (2 * (√L - √(i : ℝ)) - x * d) * f x +
        (√(i : ℝ) - √((i : ℝ) - 1)) * f (x + L ^ (-(1 : ℝ) / 3))) := by
    linear_combination (x * f x - f2 x) * hl16
  rw [eq, abs_mul, abs_of_pos hl16pos]
  gcongr
  calc _ ≤ |Kin + d * f2 x| + |(2 * (√L - √(i : ℝ)) - x * d) * f x| +
        |(√(i : ℝ) - √((i : ℝ) - 1)) * f (x + L ^ (-(1 : ℝ) / 3))| := abs_add_three _ _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg Bd.1]
      have h1 : |2 * (√L - √(i : ℝ)) - x * d| * |f x| ≤
          (x ^ 2 * L ^ (-(5 : ℝ) / 6) + x * L ^ (-(7 : ℝ) / 6) + 2 * L ^ (-(1 : ℝ) / 2)) *
            |f x| := mul_le_mul_of_nonneg_right P (abs_nonneg _)
      have h2 : (√(i : ℝ) - √((i : ℝ) - 1)) * |f (x + L ^ (-(1 : ℝ) / 3))| ≤
          1 / √(i : ℝ) * |f (x + L ^ (-(1 : ℝ) / 3))| :=
        mul_le_mul_of_nonneg_right Bd.2 (abs_nonneg _)
      rw [one_div_mul_eq_div] at h2
      linarith

/-- The rescaled diagonal: with `a_i = -√2 i^{-1/6} v`, `L^{1/6}(-a_i) = √2 (L/i)^{1/6} v`
(§4.2, eq. for `a_i`). -/
theorem diag_term_rescaled {L i : ℝ} (hL : 0 < L) (hi : 0 < i) (v : ℝ) :
    L ^ ((1 : ℝ) / 6) * (-(-√2 * i ^ (-(1 : ℝ) / 6) * v)) = √2 * (L / i) ^ ((1 : ℝ) / 6) * v := by
  rw [Real.div_rpow hL.le hi.le, show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring,
    Real.rpow_neg hi.le]
  have : 0 < i ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hi _
  field_simp

lemma abs_rpow_sixth_sub_one_le {t : ℝ} (ht : 0 < t) : |t ^ ((1 : ℝ) / 6) - 1| ≤ |t - 1| := by
  rcases le_total 1 t with h1 | h1
  · have a1 : 1 ≤ t ^ ((1 : ℝ) / 6) := Real.one_le_rpow h1 (by norm_num)
    have a2 : t ^ ((1 : ℝ) / 6) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [Real.rpow_one] at a2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have a1 : t ^ ((1 : ℝ) / 6) ≤ 1 := Real.rpow_le_one ht.le h1 (by norm_num)
    have a2 : t ^ (1 : ℝ) ≤ t ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_ge ht h1 (by norm_num)
    rw [Real.rpow_one] at a2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- **`(L/i)^{1/6} ≃ 1`** (§4.2): for `i = L + 1 - x L^{1/3}` with `i ≥ L/2`,
`|(L/i)^{1/6} - 1| ≤ 2x L^{-2/3} + 2/L`. -/
theorem edge_ratio_bound {L x i : ℝ} (hL : 0 < L) (hx : 0 ≤ x)
    (hi : i = L + 1 - x * L ^ ((1 : ℝ) / 3)) (hiL : L / 2 ≤ i) :
    |(L / i) ^ ((1 : ℝ) / 6) - 1| ≤ 2 * x * L ^ (-(2 : ℝ) / 3) + 2 / L := by
  obtain ⟨l, hl0, e6, key⟩ := sixth_root_facts hL
  have e13 : L ^ ((1 : ℝ) / 3) = l ^ 2 := by rw [key _ 2 (by norm_num)]; norm_num
  have em23 : L ^ (-(2 : ℝ) / 3) = (l ^ 4)⁻¹ := by rw [key _ (-4) (by norm_num)]; norm_num
  have hipos : 0 < i := by linarith
  refine (abs_rpow_sixth_sub_one_le (div_pos hL hipos)).trans ?_
  have e : L / i - 1 = (x * l ^ 2 - 1) / i := by
    rw [div_sub_one hipos.ne']; congr 1; rw [hi, e13]; ring
  rw [e, abs_div, abs_of_pos hipos, em23]
  have hN : |x * l ^ 2 - 1| ≤ x * l ^ 2 + 1 := by
    have := mul_nonneg hx (sq_nonneg l)
    rw [abs_le]; constructor <;> linarith
  calc |x * l ^ 2 - 1| / i ≤ (x * l ^ 2 + 1) / (L / 2) := by
        gcongr
    _ = 2 * x * (l ^ 4)⁻¹ + 2 / L := by rw [e6]; field_simp

end MellinAveraging.EdgeOperator

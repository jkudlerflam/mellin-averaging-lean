import MellinAveraging.Main
import MellinAveraging.PlateauDefect2

/-!
# Rescaling `u = c u′`: Mellin transforms, poles, window averages, expansions

The formalization uses the rank parameter `u′_L = log₂ L`; the current paper uses `u_L = ln L`.
They are related by `u = c u′` with `c = ln 2`. This file collects the generic statements needed
to move every result between the two conventions. Throughout, `c > 0` is arbitrary unless stated.

* `mellinFrom a F s = ∫_a^∞ u^{s-1} F(u) du`, and the exact scaling
  `mellinFrom (c a) (F ∘ (·/c)) s = c^s · mellinFrom a F s` (`mellinFrom_comp_div`), with the
  partial-integral version `intervalMellin_comp_div`.
* Pole bookkeeping (`scale_poles_eq`, `pole_transfer`, `HasMellinPoles.scale`): multiplying a
  transform by `c^s` keeps the poles at the same `s = k` and multiplies the residue at `k` by
  `c^k`; the regular part changes by the entire function `scaleCorr`.
* Large-`u` expansions (`AiryInputs.comp_div`): if `m′(u′) ∼ ∑ f′_k u′^{-k}` then
  `m′(u/c) ∼ ∑ c^k f′_k u^{-k}`, for `0 < c ≤ 1`.
* Window averages (`smoothAvg_comp_div`, `Profile.rescale`): the window `w_η(u) = e^{-ηu}` is a
  length in `u`, so in `u′` units it is `c^{-1} e^{-(ηc)u′}`. The exact identity is
  `F̄^{ψ}_{η}(u) [in u] = F̄^{φ}_{ηc}(u/c) [in u′]` with `ψ(y) = φ(y/c)/c`; `ψ` is supported in
  `[-c, c]` when `φ` is supported in `[-1, 1]`.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace MellinAveraging.NaturalLog

/-! ## `c = ln 2` -/

/-- `c = ln 2`, the ratio `ln L / log₂ L`. -/
abbrev lnTwo : ℝ := Real.log 2

theorem lnTwo_pos : 0 < lnTwo := Real.log_pos (by norm_num)

theorem lnTwo_lt_one : lnTwo < 1 := by
  have := Real.log_two_lt_d9
  unfold lnTwo
  linarith

theorem lnTwo_le_one : lnTwo ≤ 1 := lnTwo_lt_one.le

/-- `log₂ x = ln x / ln 2`. -/
theorem logb_two_eq (x : ℝ) : Real.logb 2 x = Real.log x / lnTwo := rfl

/-- `ln x = ln 2 · log₂ x`. -/
theorem log_eq_mul_logb (x : ℝ) : Real.log x = lnTwo * Real.logb 2 x := by
  rw [logb_two_eq, mul_div_cancel₀ _ lnTwo_pos.ne']

/-- `e^u = 2^{u/ln 2}`. -/
theorem exp_eq_two_rpow (u : ℝ) : Real.exp u = (2 : ℝ) ^ (u / lnTwo) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ lnTwo_pos.ne']

/-! ## Complex powers of a positive real -/

theorem differentiable_cpow_base {c : ℝ} (hc : 0 < c) :
    Differentiable ℂ (fun s : ℂ => (c : ℂ) ^ s) := fun _ =>
  differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hc.ne'))

/-- `c^{s-1} · c = c^s`. -/
theorem cpow_sub_one_mul {c : ℝ} (hc : 0 < c) (s : ℂ) :
    (c : ℂ) ^ (s - 1) * c = (c : ℂ) ^ s := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [Complex.cpow_sub _ _ hc0, Complex.cpow_one, div_mul_cancel₀ _ hc0]

/-- `c^{(k : ℂ)} = c^k` (as a real number) for `k : ℤ`. -/
theorem ofReal_zpow_eq_cpow (c : ℝ) (k : ℤ) : ((c ^ k : ℝ) : ℂ) = (c : ℂ) ^ (k : ℂ) := by
  rw [Complex.cpow_intCast, Complex.ofReal_zpow]

/-- `(c⁻¹)^s · c^s = 1`. -/
theorem inv_cpow_mul_cpow {c : ℝ} (hc : 0 < c) (s : ℂ) :
    ((c⁻¹ : ℝ) : ℂ) ^ s * (c : ℂ) ^ s = 1 := by
  rw [← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.2 hc.le) hc.le, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hc.ne', Complex.ofReal_one, Complex.one_cpow]

/-- A product of integer powers is the power of the sum. -/
theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (x : ι → ℤ) {r : ℂ} (hr : r ≠ 0) :
    ∏ i ∈ s, r ^ x i = r ^ ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hr, ih]

/-! ## The Mellin transform from a point, and its exact scaling -/

/-- The Mellin transform from `a`: `∫_a^∞ u^{s-1} F(u) du`. `mellinFrom 1 = mellinOne`. -/
def mellinFrom (a : ℝ) (F : ℝ → ℂ) (s : ℂ) : ℂ := ∫ u in Ioi a, (u : ℂ) ^ (s - 1) * F u

theorem mellinFrom_one : mellinFrom 1 = mellinOne := rfl

/-- **Exact scaling of the Mellin transform.** For `c > 0`, `a ≥ 0`,
`∫_{ca}^∞ u^{s-1} F(u/c) du = c^s ∫_a^∞ v^{s-1} F(v) dv`, for every `s` (both sides are `0`
together when the integrals diverge). -/
theorem mellinFrom_comp_div {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 ≤ a) (F : ℝ → ℂ) (s : ℂ) :
    mellinFrom (c * a) (fun u => F (u / c)) s = (c : ℂ) ^ s * mellinFrom a F s := by
  unfold mellinFrom
  have h := integral_comp_mul_left_Ioi' (fun u : ℝ => (u : ℂ) ^ (s - 1) * F (u / c)) a hc
  rw [← h]
  have h2 : ∫ x in Ioi a, ((c * x : ℝ) : ℂ) ^ (s - 1) * F (c * x / c) =
      ∫ x in Ioi a, (c : ℂ) ^ (s - 1) * ((x : ℂ) ^ (s - 1) * F x) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 ≤ x := ha.trans (le_of_lt hx)
    rw [mul_div_cancel_left₀ _ hc.ne', Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hc.le hx0]
    ring
  rw [h2, integral_const_mul, Complex.real_smul, ← mul_assoc, mul_comm (c : ℂ),
    cpow_sub_one_mul hc]

/-- **Exact scaling of the partial Mellin integrals.** For `c > 0`, `a, b ≥ 0`,
`∫_{ca}^{cb} u^{s-1} F(u/c) du = c^s ∫_a^b v^{s-1} F(v) dv`. -/
theorem intervalMellin_comp_div {c : ℝ} (hc : 0 < c) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (F : ℝ → ℂ) (s : ℂ) :
    ∫ u in (c * a)..(c * b), (u : ℂ) ^ (s - 1) * F (u / c) =
      (c : ℂ) ^ s * ∫ v in a..b, (v : ℂ) ^ (s - 1) * F v := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun u : ℝ => (u : ℂ) ^ (s - 1) * F (u / c)) c (a := a) (b := b)
  rw [← h]
  have h2 : ∫ x in a..b, ((c * x : ℝ) : ℂ) ^ (s - 1) * F (c * x / c) =
      ∫ x in a..b, (c : ℂ) ^ (s - 1) * ((x : ℂ) ^ (s - 1) * F x) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    have hx0 : 0 ≤ x := by
      rcases Set.mem_uIcc.1 hx with h | h
      · exact ha.trans h.1
      · exact hb.trans h.1
    rw [mul_div_cancel_left₀ _ hc.ne', Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hc.le hx0]
    ring
  rw [h2, intervalIntegral.integral_const_mul, Complex.real_smul, ← mul_assoc, mul_comm (c : ℂ),
    cpow_sub_one_mul hc]

/-! ## Poles and residues under multiplication by `c^s` -/

/-- The regular part after multiplying `-∑_k f_k/(s-k) + G(s)` by `c^s`:
`c^s G(s) - ∑_k f_k (c^s - c^k)/(s - k)` (the difference quotient is entire). -/
def scaleCorr (c : ℝ) (S : Finset ℤ) (f : ℤ → ℂ) (G : ℂ → ℂ) (s : ℂ) : ℂ :=
  (c : ℂ) ^ s * G s - ∑ k ∈ S, f k * dslope (fun z : ℂ => (c : ℂ) ^ z) (k : ℂ) s

theorem differentiableOn_scaleCorr {c : ℝ} (hc : 0 < c) (S : Finset ℤ) (f : ℤ → ℂ)
    {G : ℂ → ℂ} {U : Set ℂ} (hG : DifferentiableOn ℂ G U) :
    DifferentiableOn ℂ (scaleCorr c S f G) U := by
  have hds : ∀ k : ℤ, Differentiable ℂ (dslope (fun z : ℂ => (c : ℂ) ^ z) (k : ℂ)) := by
    intro k
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2
      (differentiable_cpow_base hc).differentiableOn
  refine ((differentiable_cpow_base hc).differentiableOn.mul hG).sub ?_
  exact DifferentiableOn.fun_sum fun k _ => ((hds k).differentiableOn.const_mul (f k))

/-- **Poles under `c^s`.** Away from the poles,
`c^s (-∑_k f_k/(s-k) + G(s)) = -∑_k c^k f_k/(s-k) + scaleCorr c S f G s`. -/
theorem scale_poles_eq (c : ℝ) (S : Finset ℤ) (f : ℤ → ℂ) (G : ℂ → ℂ) {s : ℂ}
    (hs : ∀ k ∈ S, s ≠ k) :
    (c : ℂ) ^ s * (-∑ k ∈ S, f k / (s - k) + G s) =
      -∑ k ∈ S, (c : ℂ) ^ (k : ℂ) * f k / (s - k) + scaleCorr c S f G s := by
  have hterm : ∀ k ∈ S, (c : ℂ) ^ s * (f k / (s - k)) =
      (c : ℂ) ^ (k : ℂ) * f k / (s - k) + f k * dslope (fun z : ℂ => (c : ℂ) ^ z) (k : ℂ) s := by
    intro k hk
    have hne : s - k ≠ 0 := sub_ne_zero.2 (hs k hk)
    rw [dslope_of_ne _ (hs k hk), slope_def_module, smul_eq_mul]
    field_simp
    ring
  rw [scaleCorr, mul_add, mul_neg, Finset.mul_sum, Finset.sum_congr rfl hterm,
    Finset.sum_add_distrib]
  ring

/-- The residues of `-∑_{k∈S} f_k/(s-k) + G(s)` with `G` holomorphic on `Re s < N + 1`. -/
theorem tendsto_residue_of_differentiableOn {S : Finset ℤ} {N : ℕ} (hSN : ∀ k ∈ S, k ≤ (N : ℤ))
    {f : ℤ → ℂ} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | s.re < N + 1}) {k : ℤ}
    (hk : k ∈ S) :
    Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ S, f j / (s - j) + G s)) (𝓝[≠] (k : ℂ))
      (𝓝 (-f k)) := by
  refine tendsto_residue hk ?_
  have hopen : IsOpen {s : ℂ | s.re < N + 1} := isOpen_lt Complex.continuous_re continuous_const
  have hmem : (k : ℂ) ∈ {s : ℂ | s.re < N + 1} := by
    simp only [mem_ofPred_eq, Complex.intCast_re]
    have : (k : ℝ) ≤ N := by exact_mod_cast hSN k hk
    linarith
  exact (hG.differentiableAt (hopen.mem_nhds hmem)).continuousAt

/-- **Pole transfer.** If `M(s) = -∑_{k∈S} f′_k/(s-k) + G(s)` on `{Re s < σ, Re s < b}` with all
poles `k ≥ b` and `G` holomorphic on `Re s < N + 1`, and `M′(s) = c^s M(s)`, then `M′` has the
same poles with residue coefficients `f_k = c^k f′_k`. -/
theorem pole_transfer {c : ℝ} (hc : 0 < c) {M M' : ℂ → ℂ} {S : Finset ℤ} {N : ℕ} {b σ : ℝ}
    (hSN : ∀ k ∈ S, k ≤ (N : ℤ)) (hSb : ∀ k ∈ S, b ≤ k) {f' f : ℤ → ℂ}
    (hf : ∀ k ∈ S, f k = (c : ℂ) ^ (k : ℂ) * f' k) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {s | s.re < N + 1})
    (hM : ∀ s : ℂ, s.re < σ → s.re < b → M s = -∑ k ∈ S, f' k / (s - k) + G s)
    (hM' : ∀ s : ℂ, s.re < σ → s.re < b → M' s = (c : ℂ) ^ s * M s) :
    ∃ G' : ℂ → ℂ, DifferentiableOn ℂ G' {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < σ → s.re < b → M' s = -∑ k ∈ S, f k / (s - k) + G' s) ∧
      ∀ k ∈ S, Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ S, f j / (s - j) + G' s))
        (𝓝[≠] (k : ℂ)) (𝓝 (-f k)) := by
  refine ⟨scaleCorr c S f' G, differentiableOn_scaleCorr hc S f' hG, fun s h1 h2 => ?_,
    fun k hk => tendsto_residue_of_differentiableOn hSN (differentiableOn_scaleCorr hc S f' hG) hk⟩
  have hs : ∀ k ∈ S, s ≠ k := by
    intro k hk hsk
    have := hSb k hk
    rw [hsk, Complex.intCast_re] at h2
    linarith
  rw [hM' s h1 h2, hM s h1 h2, scale_poles_eq c S f' G hs]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [hf k hk]

/-- `HasMellinPoles` is transported by `M′(s) = c^s M(s)`, with residue coefficients `c^k g_k`. -/
theorem HasMellinPoles.scale {c : ℝ} (hc : 0 < c) {M M' : ℂ → ℂ} {n N : ℕ} {g : ℤ → ℂ}
    (h : HasMellinPoles M n N g) (hM' : ∀ s : ℂ, M' s = (c : ℂ) ^ s * M s) :
    HasMellinPoles M' n N (fun k => (c : ℂ) ^ (k : ℂ) * g k) := by
  obtain ⟨G, σ, hG, hM⟩ := h
  obtain ⟨G', hG', hM'', -⟩ := pole_transfer hc (M := M) (M' := M') (S := Finset.Icc (-(n : ℤ)) N)
    (b := -(n : ℝ)) (σ := σ) (fun k hk => (Finset.mem_Icc.1 hk).2)
    (fun k hk => by exact_mod_cast (Finset.mem_Icc.1 hk).1) (fun k _ => rfl) hG
    (fun s h1 _ => hM s h1) (fun s _ _ => hM' s)
  exact ⟨G', min σ (-(n : ℝ)), hG', fun s hs =>
    hM'' s (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le hs (min_le_right _ _))⟩

/-! ## Large-`u` expansions under `u = c u′` -/

/-- **Rescaling an expansion.** If `m′(u′) ∼ ∑_{k ≥ -n} f′_k u′^{-k}` (in the format of
`AiryInputs`), then for `0 < c ≤ 1`, `m′(u/c) ∼ ∑_{k ≥ -n} c^k f′_k u^{-k}`. -/
theorem AiryInputs.comp_div {m' : ℝ → ℝ} {n : ℕ} {f' : ℤ → ℝ} (h : AiryInputs m' n f')
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    AiryInputs (fun u => m' (u / c)) n (fun k => c ^ k * f' k) where
  expansion N := by
    obtain ⟨C, hC⟩ := h.expansion N
    refine ⟨C * c ^ ((N : ℝ) + 1), fun u hu => ?_⟩
    have hu0 : 0 < u := by linarith
    have huc : 1 ≤ u / c := by rw [le_div_iff₀ hc]; linarith
    have hsum : ∑ k ∈ Finset.Icc (-(n : ℤ)) N, f' k * (u / c) ^ (-k) =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) N, c ^ k * f' k * u ^ (-k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_zpow, zpow_neg c, div_inv_eq_mul]
      ring
    have hpow : (u / c) ^ (-((N : ℝ) + 1)) = c ^ ((N : ℝ) + 1) * u ^ (-((N : ℝ) + 1)) := by
      rw [Real.div_rpow hu0.le hc.le, Real.rpow_neg hc.le, div_inv_eq_mul]
      ring
    have := hC (u / c) huc
    rw [hsum, hpow] at this
    simpa only [mul_assoc] using this
  slow := by
    obtain ⟨K, p, hK⟩ := h.slow
    refine ⟨|K| * (c⁻¹) ^ (p + 1), p, fun t u ht htu => ?_⟩
    have htc : 1 ≤ t / c := by rw [le_div_iff₀ hc]; linarith
    have hutc : t / c ≤ u / c := div_le_div_of_nonneg_right htu hc.le
    have h1 := hK (t / c) (u / c) htc hutc
    have hu0 : 0 ≤ u := by linarith
    have hci : 1 ≤ c⁻¹ := one_le_inv_iff₀.2 ⟨hc, hc1⟩
    have hbase : 2 + u / c ≤ c⁻¹ * (2 + u) := by
      rw [div_eq_inv_mul, mul_add]
      nlinarith
    have hpw : (2 + u / c) ^ p ≤ (c⁻¹) ^ p * (2 + u) ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase p
    have hd : 0 ≤ u / c - t / c := by linarith
    have hP : 0 ≤ (2 + u / c) ^ p := by positivity
    calc |m' (u / c) - m' (t / c)| ≤ K * (2 + u / c) ^ p * (u / c - t / c) := h1
      _ ≤ |K| * (2 + u / c) ^ p * (u / c - t / c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) hP) hd
      _ ≤ |K| * ((c⁻¹) ^ p * (2 + u) ^ p) * (u / c - t / c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw (abs_nonneg K)) hd
      _ = |K| * (c⁻¹) ^ (p + 1) * (2 + u) ^ p * (u - t) := by
          rw [pow_succ]; field_simp

/-- Two `AiryInputs` expansions of the same function have the same coefficients. -/
theorem AiryInputs.coeff_eq {m : ℝ → ℝ} {n : ℕ} {f g : ℤ → ℝ} (hf : AiryInputs m n f)
    (hg : AiryInputs m n g) {k : ℤ} (hk : -(n : ℤ) ≤ k) : f k = g k :=
  PlateauDefect.expansion_unique (PlateauDefect.AiryInputs_aestronglyMeasurable hf)
    (N := k.toNat) (hf.expansion k.toNat) (hg.expansion k.toNat) k
    (Finset.mem_Icc.2 ⟨hk, Int.self_le_toNat k⟩)

/-! ## Window averages under `u = c u′` -/

/-- **Window averages under `u = c u′`.** With `ψ(y) = φ(y/c)/c`, the average of `F(·/c)` over the
window `e^{-ηu}` in `u` is the average of `F` over the window `e^{-(ηc)u′}` in `u′ = u/c`. -/
theorem smoothAvg_comp_div {c : ℝ} (hc : 0 < c) (φ : ℝ → ℝ) (η : ℝ) (F : ℝ → ℝ) (u : ℝ) :
    RankAverage.smoothAvg (fun y => φ (y / c) / c) η (fun v => F (v / c)) u =
      RankAverage.smoothAvg φ (η * c) F (u / c) := by
  rw [RankAverage.smoothAvg_eq_Fbar, RankAverage.smoothAvg_eq_Fbar]
  have hw : Real.exp (-(η * c) * (u / c)) = Real.exp (-η * u) := by
    congr 1; field_simp
  rw [hw]
  have h := Measure.integral_comp_div
    (fun x : ℝ => φ x / c * F (u / c + x * Real.exp (-η * u))) c
  have h2 : (fun y : ℝ => φ (y / c) / c * F ((u + y * Real.exp (-η * u)) / c)) =
      fun y : ℝ => (fun x : ℝ => φ x / c * F (u / c + x * Real.exp (-η * u))) (y / c) := by
    funext y
    congr 2
    ring
  rw [h2, h, abs_of_pos hc, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext x
  field_simp

/-- **Profiles under `u = c u′`.** If `ψ` is a window profile supported in `[-c, c]`, then
`φ(x) = c ψ(cx)` is a window profile (supported in `[-1, 1]`), and `ψ(y) = φ(y/c)/c`. -/
theorem Profile.rescale {ψ ψ' : ℝ → ℝ} {Ψ Ψ' : ℝ} (hψ : Profile ψ ψ' Ψ Ψ') {c : ℝ} (hc : 0 < c)
    (hsupp : ∀ y, c < |y| → ψ y = 0) :
    Profile (fun x => c * ψ (c * x)) (fun x => c * (ψ' (c * x) * c)) (c * Ψ) (c * (Ψ' * c)) where
  deriv x := ((hψ.deriv (c * x)).comp x ((hasDerivAt_id x).const_mul c |>.congr_deriv
    (by simp))).const_mul c
  bound x := by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hψ.bound _) hc.le
  deriv_bound x := by
    rw [abs_mul, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hψ.deriv_bound _) hc.le) hc.le
  nonneg x := mul_nonneg hc.le (hψ.nonneg _)
  supp x hx := by
    rw [hsupp (c * x) (by rw [abs_mul, abs_of_pos hc]; nlinarith), mul_zero]
  one := by
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun y => ψ y) c, hψ.one,
      abs_of_pos (inv_pos.2 hc), smul_eq_mul, mul_one, mul_inv_cancel₀ hc.ne']

theorem rescale_profile_inv {ψ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) :
    (fun y => (fun x => c * ψ (c * x)) (y / c) / c) = ψ := by
  funext y
  simp only
  rw [mul_div_cancel₀ _ hc.ne', mul_div_cancel_left₀ _ hc.ne']

/-! ## The `ln 2` specializations -/

/-- `0 < η < 1/6` gives `0 < η ln 2 < ln 2 / 6` (the window `e^{-ηu}` is `e^{-(η ln 2) u′}`). -/
theorem eta_ln {η : ℝ} (hη6 : η < 1 / 6) : η * lnTwo < Real.log 2 / 6 := by
  have := mul_lt_mul_of_pos_right hη6 lnTwo_pos
  unfold lnTwo at this ⊢
  linarith

/-- The pole statements of `Final.lean`, transported by `M′(s) = c^s M(s)` with `c = ln 2` and
coefficients `f_k = c^k f′_k`. -/
theorem shape_ln {M M' : ℂ → ℂ} (hM' : ∀ s, M' s = (lnTwo : ℂ) ^ s * M s) {a : ℤ} {N : ℕ}
    {b σ : ℝ} (hab : b ≤ a) {f' f : ℤ → ℝ} (hf : ∀ k ∈ Finset.Icc a N, f k = lnTwo ^ k * f' k)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | s.re < N + 1})
    (hM : ∀ s : ℂ, s.re < σ → s.re < b →
      M s = -∑ k ∈ Finset.Icc a N, (f' k : ℂ) / (s - k) + G s) :
    ∃ G' : ℂ → ℂ, DifferentiableOn ℂ G' {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < σ → s.re < b →
        M' s = -∑ k ∈ Finset.Icc a N, (f k : ℂ) / (s - k) + G' s) ∧
      ∀ k ∈ Finset.Icc a N,
        Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc a N, (f j : ℂ) / (s - j) + G' s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) :=
  pole_transfer lnTwo_pos (S := Finset.Icc a N) (f' := fun k => (f' k : ℂ))
    (f := fun k => (f k : ℂ)) (fun k hk => (Finset.mem_Icc.1 hk).2)
    (fun k hk => hab.trans (by exact_mod_cast (Finset.mem_Icc.1 hk).1))
    (fun k hk => by rw [hf k hk, Complex.ofReal_mul, ofReal_zpow_eq_cpow]) hG hM
    (fun s _ _ => hM' s)

end MellinAveraging.NaturalLog

import Mathlib
import MellinAveraging.PlateauDefect
import MellinAveraging.Main

/-!
# Plateau and defect, part 2: all-genus expansion and microscopic residues (§5, §6)

Continues `PlateauDefect.lean`; uses `Main.lean` (`typical_array_mellin_poles`, `HasMellinPoles`,
`mellin_poles_of_windowAvg_close`) and `Mellin.lean` (`mellin_coeff_unique`).

## All-genus plateau expansion (§5)
With `m^{(2)}_τ(u) = u H(u^{-2})` (`m2Formula_eq_plateauH`), `H` is smooth on a neighbourhood of
`[0, 1]` (`contDiffAt_plateauH`), so Taylor's theorem gives, for every `N`,
`m^{(2)}_τ(u) = ∑_{g ≤ N} h_g u^{1-2g} + O(u^{-2N-1})`, `h_g = H^{(g)}(0)/g!`
(`plateauH_taylor`, `m2Formula_expansion`).  `h_0, h_1, h_2` are the paper's explicit
`-Res_{s=-1}`, `-Res_{s=1}`, `-Res_{s=3}` (`plateauTaylor_zero/one/two`).  In the format of
`Inputs.lean`: `plateau_airyInputs : AiryInputs m^{(2)}_τ 1 (plateauLaurent β τ)`, with
`plateauLaurent (2g-1) = h_g` and `0` at even powers (this field of `AiryInputs` is proved, not
assumed).

## Residues of the microscopic sequence (§3 `eq:F2tau=m2tau+O`, §5)
`typical_array_plateau_poles`, `typical_array_plateau_residues`: for the frozen GUE array, with
`F2 ω L = |Z_L(β + iτu_L)|²`, the literature inputs `eq:AiryDisk`, `eq:sffairy` (`hdisk`, `hsff`)
and the GUE inputs of `Inputs.lean` along the temperature curve (`hG : GUEInputs μ F2 m^{(2)}_τ`,
the paper's statement that `eq:Amean`, `eq:cov2` and the growth bound hold at `T = τu_L` up to
powers of `u_L`), for almost every array and every order, `-Res_{s=k} M_{F^{(2)}_τ} =
plateauLaurent β τ k`; in particular `plateauCoeff`, `plateauCoeff1`, `plateauCoeff3` at
`s = -1, 1, 3` and `0` at `s = 0, 2`.

## The defect amplitudes from residues (§6)
`defect_genus_from_residues`: for one frozen array with the paper's rank-window estimates
`F̄ = m + O(e^{-cu})` for `Z_L(β₁)`, `Z_{r_μ(L)}(β₂)` and their product (the statements before
`eq:defectconn`), Airy expansions of the three moments (`AiryInputs`), and the genus expansion
`Z` of the connected correlator `m_μ - m₁ m₂` (`eq:Airy2correlator`, `Z (2g) = e^{2gS₀}
Z^{(μ)}_{g,2}`): the three staircase transforms have the Mellin poles of the moments, and for
every `g` and any poles read off from them,
`e^{2gS₀}Z^{(μ)}_{g,2} = -Res_{s=2g} M_{F_μ} - ∑_{p=-1}^{2g+1} (-Res_{s=p} M_{F_1})(-Res_{s=2g-p} M_{F_2})`,
and `Z (2g) = f_μ(2g) - ∑_p f_{1,p} f_{2,2g-p}`.  Tools: `expansion_mul` (product of large-`u`
expansions), `expansion_unique` (uniqueness, via `mellin_coeff_unique`).
-/

open Real MeasureTheory Set Filter Topology Asymptotics

noncomputable section

namespace MellinAveraging.PlateauDefect

/-! ## Smoothness of `H` -/

lemma contDiff_erf (n : ℕ) : ContDiff ℝ n erf := by
  cases n with
  | zero => exact contDiff_zero.2 continuous_erf
  | succ m =>
    have hd : deriv erf = fun x => 2 / √π * exp (-x ^ 2) :=
      funext fun x => (hasDerivAt_erf x).deriv
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨differentiable_erf, fun h => by simp at h, ?_⟩
    rw [hd]
    fun_prop

lemma contDiffAt_plateauH {β τ : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < τ ^ 2 + β ^ 2 * δ) (n : ℕ) :
    ContDiffAt ℝ n (plateauH β τ) δ := by
  have hq : ContDiffAt ℝ n (fun δ : ℝ => 2 * β * (τ ^ 2 + β ^ 2 * δ)) δ := by fun_prop
  have hsq : ContDiffAt ℝ n (fun δ : ℝ => √(2 * β * (τ ^ 2 + β ^ 2 * δ))) δ :=
    (Real.contDiffAt_sqrt (by positivity)).comp δ hq
  have herf : ContDiffAt ℝ n (fun δ => erf (√(2 * β * (τ ^ 2 + β ^ 2 * δ)))) δ :=
    (contDiff_erf n).contDiffAt.comp δ hsq
  have hr : ContDiffAt ℝ n (fun δ : ℝ => τ ^ 2 + β ^ 2 * δ) δ := by fun_prop
  have hpow : ContDiffAt ℝ n (fun δ : ℝ => (τ ^ 2 + β ^ 2 * δ) ^ (3 / 2 : ℝ)) δ := by
    have h := (Real.contDiffAt_rpow_const_of_ne (x := τ ^ 2 + β ^ 2 * δ) (p := (3 / 2 : ℝ))
      (n := n) hδ.ne').comp δ hr
    exact h
  have hden : ContDiffAt ℝ n (fun δ : ℝ => 16 * π * (τ ^ 2 + β ^ 2 * δ) ^ (3 / 2 : ℝ)) δ :=
    contDiffAt_const.mul hpow
  have hden0 : 16 * π * (τ ^ 2 + β ^ 2 * δ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have hnum : ContDiffAt ℝ n (fun δ : ℝ => exp (-2 * β * τ ^ 2 + 2 * β ^ 3 / 3 * δ)) δ := by
    fun_prop
  have hE : ContDiffAt ℝ n
      (fun δ : ℝ => exp (8 * β ^ 3 / 3 * δ) / (4 * √π * (2 * β) ^ (3 / 2 : ℝ))) δ := by
    fun_prop
  exact (hE.mul herf).add (contDiffAt_id.mul (hnum.div hden hden0))

lemma pos_of_mem_Icc {β τ δ : ℝ} (hτ : 0 < τ) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    0 < τ ^ 2 + β ^ 2 * δ := by
  have := hδ.1; positivity

lemma contDiffOn_plateauH {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (n : ℕ) :
    ContDiffOn ℝ n (plateauH β τ) (Icc 0 1) :=
  fun _ hδ => (contDiffAt_plateauH hβ (pos_of_mem_Icc hτ hδ) n).contDiffWithinAt

/-! ## Taylor coefficients and the all-genus expansion -/

/-- The Taylor coefficients `h_g = H^{(g)}(0)/g!` of `H` (`m^{(2)}_τ(u) = u H(u^{-2})`); `h_g` is
the coefficient of `u^{1-2g}`, i.e. `-Res_{s=2g-1}`. -/
def plateauTaylor (β τ : ℝ) (g : ℕ) : ℝ :=
  iteratedDerivWithin g (plateauH β τ) (Icc 0 1) 0 / g.factorial

/-- Taylor's theorem for `H` on `[0, 1]`, to every order. -/
theorem plateauH_taylor {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (N : ℕ) :
    ∃ C, ∀ δ ∈ Icc (0 : ℝ) 1,
      |plateauH β τ δ - ∑ g ∈ Finset.range (N + 1), plateauTaylor β τ g * δ ^ g| ≤
        C * δ ^ (N + 1) := by
  have hcd : ContDiffOn ℝ ((N : WithTop ℕ∞) + 1) (plateauH β τ) (Icc 0 1) := by
    have := contDiffOn_plateauH hβ hτ (N + 1)
    exact_mod_cast this
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (f := plateauH β τ) (a := 0) (b := 1)
    (n := N) zero_le_one hcd
  refine ⟨C, fun δ hδ => ?_⟩
  have h := hC δ hδ
  rw [taylor_within_apply] at h
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs] at h
  convert h using 3
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold plateauTaylor
  field_simp

lemma mul_one_div_sq_pow {u : ℝ} (hu : u ≠ 0) (g : ℕ) :
    u * (1 / u ^ 2) ^ g = u ^ (1 - 2 * (g : ℤ)) := by
  rw [zpow_sub₀ hu, zpow_one, one_div, inv_pow, ← pow_mul,
    show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by push_cast; ring, zpow_natCast, div_eq_mul_inv]

/-- **All-genus plateau expansion** (§5): for every `N`,
`m^{(2)}_τ(u) = ∑_{g ≤ N} h_g u^{1-2g} + O(u^{-2N-1})` on `u ≥ 1`. -/
theorem m2Formula_expansion {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (N : ℕ) :
    ∃ C, ∀ u : ℝ, 1 ≤ u →
      |m2Formula β τ u - ∑ g ∈ Finset.range (N + 1), plateauTaylor β τ g * u ^ (1 - 2 * (g : ℤ))|
        ≤ C * u ^ (-(2 * (N : ℤ) + 1)) := by
  obtain ⟨C, hC⟩ := plateauH_taylor hβ hτ N
  refine ⟨C, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hδ : 1 / u ^ 2 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; nlinarith
  have h := hC _ hδ
  have e : m2Formula β τ u - ∑ g ∈ Finset.range (N + 1),
      plateauTaylor β τ g * u ^ (1 - 2 * (g : ℤ)) =
      u * (plateauH β τ (1 / u ^ 2) - ∑ g ∈ Finset.range (N + 1),
        plateauTaylor β τ g * (1 / u ^ 2) ^ g) := by
    rw [m2Formula_eq_plateauH β τ hu0, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← mul_one_div_sq_pow hu0.ne' g]; ring
  rw [e, abs_mul, abs_of_pos hu0]
  calc u * |plateauH β τ (1 / u ^ 2) - ∑ g ∈ Finset.range (N + 1),
        plateauTaylor β τ g * (1 / u ^ 2) ^ g|
      ≤ u * (C * (1 / u ^ 2) ^ (N + 1)) := by gcongr
    _ = C * (u * (1 / u ^ 2) ^ (N + 1)) := by ring
    _ = C * u ^ (-(2 * (N : ℤ) + 1)) := by
        rw [mul_one_div_sq_pow hu0.ne']; congr 2

/-! ## The first three coefficients are the paper's formulas -/

lemma iteratedDerivWithin_plateauH {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (g : ℕ) :
    iteratedDerivWithin g (plateauH β τ) (Icc 0 1) 0 = iteratedDeriv g (plateauH β τ) 0 :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (contDiffAt_plateauH hβ (by rw [mul_zero, add_zero]; positivity) g) (left_mem_Icc.2 zero_le_one)

/-- `h_0 = erf(√(2β)τ)/(4√π(2β)^{3/2})`, the leading plateau coefficient (`-Res_{s=-1}`). -/
theorem plateauTaylor_zero {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    plateauTaylor β τ 0 = plateauCoeff β τ := by
  simp [plateauTaylor, plateauH_zero hβ hτ]

/-- `h_1` is the paper's `-Res_{s=1}` formula. -/
theorem plateauTaylor_one {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    plateauTaylor β τ 1 = plateauCoeff1 β τ := by
  rw [plateauTaylor, iteratedDerivWithin_plateauH hβ hτ, iteratedDeriv_one,
    (hasDerivAt_plateauH hβ hτ).deriv]
  simp

/-- `h_2` is the paper's `-Res_{s=3}` formula. -/
theorem plateauTaylor_two {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    plateauTaylor β τ 2 = plateauCoeff3 β τ := by
  rw [plateauTaylor, iteratedDerivWithin_plateauH hβ hτ, iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (plateauH β τ) =ᶠ[𝓝 0] plateauH' β τ := by
    have hopen : IsOpen {δ : ℝ | 0 < τ ^ 2 + β ^ 2 * δ} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopen.mem_nhds (by simp only [Set.mem_ofPred_eq, mul_zero, add_zero]; positivity)]
      with δ hδ
    exact (hasDerivAt_plateauH' hβ hδ).deriv
  rw [hev.deriv_eq, (hasDerivAt_plateauH'_zero hβ hτ).deriv]
  simp [Nat.factorial]

/-! ## The coefficients as a function of the power `k` of `u^{-k}` -/

/-- `f k`, the coefficient of `u^{-k}` in `m^{(2)}_τ(u)`: `f (2g-1) = h_g`, `f (2g) = 0`. -/
def plateauLaurent (β τ : ℝ) (k : ℤ) : ℝ :=
  if k % 2 = 1 then plateauTaylor β τ ((k + 1) / 2).toNat else 0

lemma plateauLaurent_odd (β τ : ℝ) (g : ℕ) :
    plateauLaurent β τ (2 * (g : ℤ) - 1) = plateauTaylor β τ g := by
  have h1 : (2 * (g : ℤ) - 1) % 2 = 1 := by omega
  simp [plateauLaurent, h1]

lemma plateauLaurent_even (β τ : ℝ) {k : ℤ} (hk : k % 2 = 0) : plateauLaurent β τ k = 0 := by
  simp [plateauLaurent, hk]

lemma sum_plateauLaurent (β τ u : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-((1 : ℕ) : ℤ)) (N : ℤ), plateauLaurent β τ k * u ^ (-k) =
      ∑ g ∈ Finset.range ((N + 1) / 2 + 1), plateauTaylor β τ g * u ^ (1 - 2 * (g : ℤ)) := by
  set M := (N + 1) / 2 with hM
  have himg : (Finset.range (M + 1)).image (fun g : ℕ => 2 * (g : ℤ) - 1) ⊆
      Finset.Icc (-((1 : ℕ) : ℤ)) (N : ℤ) := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk
    obtain ⟨g, hg, rfl⟩ := hk
    simp only [Finset.mem_Icc, Nat.cast_one]
    constructor <;> omega
  rw [← Finset.sum_subset himg ?_, Finset.sum_image ?_]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [plateauLaurent_odd]; congr 1; ring_nf
  · intro x _ y _ h; simp only at h; omega
  · intro k hk hnot
    rw [plateauLaurent]
    split_ifs with hodd
    · exfalso
      apply hnot
      simp only [Finset.mem_image, Finset.mem_range]
      simp only [Finset.mem_Icc, Nat.cast_one] at hk
      refine ⟨((k + 1) / 2).toNat, ?_, ?_⟩
      · have h0 : 0 ≤ (k + 1) / 2 := by omega
        have : ((k + 1) / 2).toNat ≤ M := by
          rw [← Int.ofNat_le, Int.toNat_of_nonneg h0]; omega
        omega
      · have h0 : 0 ≤ (k + 1) / 2 := by omega
        rw [Int.toNat_of_nonneg h0]; omega
    · simp

lemma abs_le_of_contOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ M, 0 ≤ M ∧ ∀ δ ∈ Icc (0 : ℝ) 1, |f δ| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right _ _, fun δ hδ => (hM δ hδ).trans (le_max_left _ _)⟩

/-- `m^{(2)}_τ` is Lipschitz on `[1, ∞)` (the `slow` growth field of `AiryInputs`). -/
theorem m2Formula_lipschitz {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ t u : ℝ, 1 ≤ t → t ≤ u → |m2Formula β τ u - m2Formula β τ t| ≤ K * (u - t) := by
  set U : Set ℝ := {δ : ℝ | 0 < τ ^ 2 + β ^ 2 * δ} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hIU : Icc (0 : ℝ) 1 ⊆ U := fun δ hδ => pos_of_mem_Icc hτ hδ
  have hcd : ContDiffOn ℝ 1 (plateauH β τ) U := fun δ hδ =>
    (contDiffAt_plateauH hβ hδ 1).contDiffWithinAt
  have hderivc : ContinuousOn (deriv (plateauH β τ)) U :=
    hcd.continuousOn_deriv_of_isOpen hUo le_rfl
  obtain ⟨M₀, hM₀, hH⟩ := abs_le_of_contOn (hcd.continuousOn.mono hIU)
  obtain ⟨M₁, hM₁, hH'⟩ := abs_le_of_contOn (hderivc.mono hIU)
  have hlip : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |plateauH β τ a - plateauH β τ b| ≤ M₁ * |a - b| := by
    intro a ha b hb
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := plateauH β τ)
      (f' := deriv (plateauH β τ)) (s := Icc 0 1) (C := M₁)
      (fun x hx => ((contDiffAt_plateauH hβ (hIU hx) 1).differentiableAt (by norm_num)).hasDerivAt
        |>.hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hH' x hx) (convex_Icc 0 1) hb ha
    simpa [Real.norm_eq_abs] using this
  refine ⟨M₀ + 2 * M₁, fun t u ht htu => ?_⟩
  have ht0 : 0 < t := by linarith
  have hu0 : 0 < u := by linarith
  have hmem : ∀ v : ℝ, 1 ≤ v → 1 / v ^ 2 ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; nlinarith⟩
  rw [m2Formula_eq_plateauH β τ hu0, m2Formula_eq_plateauH β τ ht0]
  have hδ : |1 / u ^ 2 - 1 / t ^ 2| ≤ 2 * (u - t) / t := by
    rw [abs_sub_comm, abs_of_nonneg (by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith))]
    have key : 1 / t ^ 2 - 1 / u ^ 2 = (u - t) * ((u + t) / (t ^ 2 * u ^ 2)) := by
      field_simp; ring
    have hut : 1 ≤ u * t := by nlinarith
    have h2 : (u + t) / (t ^ 2 * u ^ 2) ≤ 2 / t := by
      rw [div_le_div_iff₀ (by positivity) ht0]
      have h3 : (u + t) * t ≤ 2 * u * t := by nlinarith
      have h4 : 2 * u * t ≤ 2 * (t ^ 2 * u ^ 2) := by nlinarith
      linarith
    rw [key]
    calc (u - t) * ((u + t) / (t ^ 2 * u ^ 2)) ≤ (u - t) * (2 / t) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 2 * (u - t) / t := by ring
  calc |u * plateauH β τ (1 / u ^ 2) - t * plateauH β τ (1 / t ^ 2)|
      = |(u - t) * plateauH β τ (1 / u ^ 2) +
          t * (plateauH β τ (1 / u ^ 2) - plateauH β τ (1 / t ^ 2))| := by ring_nf
    _ ≤ (u - t) * M₀ + t * (M₁ * (2 * (u - t) / t)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left (hH _ (hmem u (by linarith))) (by linarith)
        · rw [abs_mul, abs_of_pos ht0]
          refine mul_le_mul_of_nonneg_left ((hlip _ (hmem u (by linarith)) _ (hmem t ht)).trans ?_)
            ht0.le
          exact mul_le_mul_of_nonneg_left hδ hM₁
    _ = (M₀ + 2 * M₁) * (u - t) := by field_simp

/-- The all-genus plateau expansion in the format of `Inputs.lean`:
`m^{(2)}_τ ∼ ∑_{k ≥ -1} f_k u^{-k}` with `f = plateauLaurent`. -/
theorem plateau_airyInputs {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    AiryInputs (m2Formula β τ) 1 (plateauLaurent β τ) where
  expansion N := by
    obtain ⟨C, hC⟩ := m2Formula_expansion hβ hτ ((N + 1) / 2)
    refine ⟨|C|, fun u hu => ?_⟩
    have hu0 : 0 < u := by linarith
    rw [sum_plateauLaurent]
    refine (hC u hu).trans ?_
    generalize hM : (N + 1) / 2 = M
    have hNM : N ≤ 2 * M := by omega
    have hexp : u ^ (-(2 * (M : ℤ) + 1)) ≤ u ^ (-((N : ℝ) + 1)) := by
      rw [← Real.rpow_intCast]
      apply Real.rpow_le_rpow_of_exponent_le hu
      have : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hNM
      push_cast
      linarith
    calc C * u ^ (-(2 * (M : ℤ) + 1)) ≤ |C| * u ^ (-(2 * (M : ℤ) + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * u ^ (-((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hexp (abs_nonneg C)
  slow := by
    obtain ⟨K, hK⟩ := m2Formula_lipschitz hβ hτ
    exact ⟨K, 0, fun t u ht htu => by simpa using hK t u ht htu⟩

/-- `AiryInputs` only sees `u ≥ 1`. -/
theorem airyInputs_congr {m m' : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ} (h : AiryInputs m n f)
    (he : ∀ u, 1 ≤ u → m' u = m u) : AiryInputs m' n f where
  expansion N := by
    obtain ⟨C, hC⟩ := h.expansion N
    exact ⟨C, fun u hu => by rw [he u hu]; exact hC u hu⟩
  slow := by
    obtain ⟨K, p, hK⟩ := h.slow
    exact ⟨K, p, fun t u ht htu => by rw [he u (ht.trans htu), he t ht]; exact hK t u ht htu⟩


lemma plateauLaurent_neg_one {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    plateauLaurent β τ (-1) = plateauCoeff β τ := by
  have h := plateauLaurent_odd β τ 0
  norm_num at h
  rw [h, plateauTaylor_zero hβ hτ]

lemma plateauLaurent_one {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    plateauLaurent β τ 1 = plateauCoeff1 β τ := by
  have h := plateauLaurent_odd β τ 1
  norm_num at h
  rw [h, plateauTaylor_one hβ hτ]

lemma plateauLaurent_three {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    plateauLaurent β τ 3 = plateauCoeff3 β τ := by
  have h := plateauLaurent_odd β τ 2
  norm_num at h
  rw [h, plateauTaylor_two hβ hτ]

/-! ## Residues of the microscopic sequence (§3 `eq:F2tau=m2tau+O`, §5) -/

/-- The Airy plateau moment `m^{(2)}_τ` from the literature inputs `eq:AiryDisk`, `eq:sffairy`
has the all-genus expansion. -/
theorem sff_airyInputs {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    (Zmean : ℂ → ℝ → ℂ)
    (hdisk : ∀ (b : ℂ) (u : ℝ), 0 < b.re → 0 < u → Zmean b u = airyDiskMean b u)
    (sff : ℝ → ℝ → ℝ)
    (hsff : ∀ T u : ℝ, 0 < u → sff T u =
      ‖Zmean ((β : ℂ) + (T : ℂ) * Complex.I) u‖ ^ 2 +
        (Zmean ((2 * β : ℝ) : ℂ) u).re * erf (u⁻¹ * √(2 * β * (β ^ 2 + T ^ 2)))) :
    AiryInputs (fun u => sff (τ * u) u) 1 (plateauLaurent β τ) :=
  airyInputs_congr (plateau_airyInputs hβ hτ)
    (fun u hu => sff_eq_m2Formula hβ Zmean hdisk sff hsff (by linarith))

/-- **Late-time Mellin residues of one frozen GUE array** (§3 after `eq:F2tau`, §5).
`F2 ω L = |Z_L(β + iτu_L)|²` for the rank-`L` corner of the array `ω`.  Inputs: the Airy
one-boundary mean and form factor (`hdisk`, `hsff`, literature), and the GUE inputs of
`Inputs.lean` for this observable along the temperature curve `T = τu_L`, with the Airy moment
`m^{(2)}_τ(u_L)` (`hG`: covariance envelope `eq:cov`, one-corner mean `eq:Amean`, growth; the
paper's statement that these "still hold at `T = τu_L`, up to extra powers of `u_L`").
Then for almost every array, to every order `N`, the Mellin transform of the unaveraged staircase
`F^{(2)}_τ` is `-∑_{-1 ≤ k ≤ N} f_k/(s-k) + G(s)` with `G` holomorphic on `Re s < N+1`, and
`-Res_{s=k} = f_k = plateauLaurent β τ k`: the coefficient of `u^{1-2g}` of the all-genus
expansion at `k = 2g-1`, and `0` at even `k`. -/
theorem typical_array_plateau_poles {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F2 : Ω → ℕ → ℝ} {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (Zmean : ℂ → ℝ → ℂ)
    (hdisk : ∀ (b : ℂ) (u : ℝ), 0 < b.re → 0 < u → Zmean b u = airyDiskMean b u)
    (sff : ℝ → ℝ → ℝ)
    (hsff : ∀ T u : ℝ, 0 < u → sff T u =
      ‖Zmean ((β : ℂ) + (T : ℂ) * Complex.I) u‖ ^ 2 +
        (Zmean ((2 * β : ℝ) : ℂ) u).re * erf (u⁻¹ * √(2 * β * (β ^ 2 + T ^ 2))))
    (hG : GUEInputs μ F2 (fun u => sff (τ * u) u)) :
    ∃ P : ℕ, ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -1 →
        mellinOne (staircase fun L => (F2 ω L : ℂ)) s =
          -∑ k ∈ Finset.Icc (-1 : ℤ) N, (plateauLaurent β τ k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) *
            (-∑ j ∈ Finset.Icc (-1 : ℤ) N, (plateauLaurent β τ j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(plateauLaurent β τ k : ℂ))) := by
  obtain ⟨P, hP⟩ := typical_array_mellin_poles hφ hη hη6 hG
    (sff_airyInputs hβ hτ Zmean hdisk sff hsff)
  refine ⟨P, ?_⟩
  filter_upwards [hP] with ω hω N
  obtain ⟨G, hG1, hG2, hG3⟩ := hω N
  refine ⟨G, hG1, fun s h1 h2 => ?_, ?_⟩
  · have := hG2 s h1 (by simpa using h2)
    simpa using this
  · simpa using hG3

/-- Coefficient form: for a typical array, whatever Mellin poles are read off from the observed
staircase transform of `|Z_L(β+iτu_L)|²` to order `N ≥ 3`, they are `-Res_{s=-1} =
plateauCoeff`, `-Res_{s=1} = plateauCoeff1`, `-Res_{s=3} = plateauCoeff3`, `0` at `s = 0, 2`,
and in general `plateauLaurent β τ k`. -/
theorem typical_array_plateau_residues {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F2 : Ω → ℕ → ℝ} {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (Zmean : ℂ → ℝ → ℂ)
    (hdisk : ∀ (b : ℂ) (u : ℝ), 0 < b.re → 0 < u → Zmean b u = airyDiskMean b u)
    (sff : ℝ → ℝ → ℝ)
    (hsff : ∀ T u : ℝ, 0 < u → sff T u =
      ‖Zmean ((β : ℂ) + (T : ℂ) * Complex.I) u‖ ^ 2 +
        (Zmean ((2 * β : ℝ) : ℂ) u).re * erf (u⁻¹ * √(2 * β * (β ^ 2 + T ^ 2))))
    (hG : GUEInputs μ F2 (fun u => sff (τ * u) u)) :
    ∀ᵐ ω ∂μ, (∀ N : ℕ, HasMellinPoles (mellinOne (staircase fun L => (F2 ω L : ℂ))) 1 N
        (fun k => (plateauLaurent β τ k : ℂ))) ∧
      ∀ (N : ℕ) (g : ℤ → ℂ),
        HasMellinPoles (mellinOne (staircase fun L => (F2 ω L : ℂ))) 1 N g →
        (∀ k ∈ Finset.Icc (-1 : ℤ) N, g k = plateauLaurent β τ k) ∧
        (3 ≤ N → g (-1) = plateauCoeff β τ ∧ g 0 = 0 ∧ g 1 = plateauCoeff1 β τ ∧ g 2 = 0 ∧
          g 3 = plateauCoeff3 β τ) := by
  filter_upwards [typical_array_hasMellinPoles hφ hη hη6 hG
    (sff_airyInputs hβ hτ Zmean hdisk sff hsff)] with ω hω
  refine ⟨hω, fun N g hg => ?_⟩
  have hu := hg.unique (hω N)
  have hall : ∀ k ∈ Finset.Icc (-1 : ℤ) N, g k = plateauLaurent β τ k := by
    intro k hk
    exact hu k (by simpa using hk)
  refine ⟨hall, fun hN => ?_⟩
  have hN' : (3 : ℤ) ≤ N := by exact_mod_cast hN
  have mem : ∀ k : ℤ, -1 ≤ k → k ≤ 3 → k ∈ Finset.Icc (-1 : ℤ) N := fun k h1 h2 =>
    Finset.mem_Icc.2 ⟨h1, h2.trans hN'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hall _ (mem _ (by norm_num) (by norm_num)), plateauLaurent_neg_one hβ hτ]
  · rw [hall _ (mem _ (by norm_num) (by norm_num)), plateauLaurent_even _ _ (by norm_num)]
    simp
  · rw [hall _ (mem _ (by norm_num) (by norm_num)), plateauLaurent_one hβ hτ]
  · rw [hall _ (mem _ (by norm_num) (by norm_num)), plateauLaurent_even _ _ (by norm_num)]
    simp
  · rw [hall _ (mem _ (by norm_num) (by norm_num)), plateauLaurent_three hβ hτ]


/-! ## Products and uniqueness of large-`u` expansions -/

/-- The Cauchy-product coefficient of two expansions truncated to `-1 ≤ p ≤ M`. -/
def cauchyCoeff (a b : ℤ → ℝ) (M : ℕ) (k : ℤ) : ℝ :=
  ∑ p ∈ Finset.Icc (-1 : ℤ) M, a p * (if k - p ∈ Finset.Icc (-1 : ℤ) M then b (k - p) else 0)

lemma prod_expansion_eq (a b : ℤ → ℝ) (M : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (∑ p ∈ Finset.Icc (-1 : ℤ) M, a p * x ^ (-p)) * (∑ q ∈ Finset.Icc (-1 : ℤ) M, b q * x ^ (-q)) =
      ∑ k ∈ Finset.Icc (-2 : ℤ) (2 * M), cauchyCoeff a b M k * x ^ (-k) := by
  rw [Finset.sum_mul_sum]
  simp_rw [cauchyCoeff, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsub : (Finset.Icc (-1 : ℤ) M).map (addLeftEmbedding p) ⊆ Finset.Icc (-2 : ℤ) (2 * M) := by
    intro k hk
    simp only [Finset.mem_map, Finset.mem_Icc, addLeftEmbedding_apply] at hk
    obtain ⟨q, hq, rfl⟩ := hk
    simp only [Finset.mem_Icc] at hp ⊢
    constructor <;> omega
  rw [← Finset.sum_subset hsub ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun q hq => ?_
    simp only [addLeftEmbedding_apply, add_sub_cancel_left, hq, ite_true]
    rw [neg_add, zpow_add₀ hx]
    ring
  · intro k _ hk
    have : k - p ∉ Finset.Icc (-1 : ℤ) M := by
      intro h
      apply hk
      simp only [Finset.mem_map, addLeftEmbedding_apply]
      exact ⟨k - p, h, by ring⟩
    simp [this]

lemma cauchyCoeff_eq (a b : ℤ → ℝ) {M : ℕ} {k : ℤ} (hk : k + 1 ≤ M) :
    cauchyCoeff a b M k = ∑ p ∈ Finset.Icc (-1 : ℤ) (k + 1), a p * b (k - p) := by
  unfold cauchyCoeff
  have hsub : Finset.Icc (-1 : ℤ) (k + 1) ⊆ Finset.Icc (-1 : ℤ) M := by
    intro p hp; simp only [Finset.mem_Icc] at hp ⊢; constructor <;> omega
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_Icc] at hp
    have hmem : k - p ∈ Finset.Icc (-1 : ℤ) M := by
      simp only [Finset.mem_Icc]; constructor <;> omega
    simp [hmem]
  · intro p hp hp'
    simp only [Finset.mem_Icc, not_and, not_le] at hp hp'
    have hmem : k - p ∉ Finset.Icc (-1 : ℤ) M := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro; omega
    simp [hmem]

/-- Bound of a truncated expansion with powers `u^{-k}`, `k ≥ -1`: `|∑ a_k u^{-k}| ≤ (∑|a_k|) u`. -/
lemma abs_sum_le_mul (a : ℤ → ℝ) (M : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    |∑ k ∈ Finset.Icc (-1 : ℤ) M, a k * u ^ (-k)| ≤ (∑ k ∈ Finset.Icc (-1 : ℤ) M, |a k|) * u := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk := (Finset.mem_Icc.1 hk).1
  rw [abs_mul, abs_of_pos (zpow_pos (by linarith : (0 : ℝ) < u) _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc u ^ (-k) ≤ u ^ (1 : ℤ) := zpow_le_zpow_right₀ hu (by omega)
    _ = u := zpow_one u

lemma rpow_neg_succ_eq (u : ℝ) (N : ℕ) : u ^ (-((N : ℝ) + 1)) = u ^ (-((N : ℤ) + 1)) := by
  rw [← Real.rpow_intCast]; push_cast; ring_nf

/-- **Product of expansions.** If `m_i = ∑_{k ≥ -1} f_{i,k} u^{-k} + O(u^{-N-1})` for every `N`,
then `m₁ m₂ = ∑_{-2 ≤ k ≤ N} c_k u^{-k} + O(u^{-N-1})` with `c_k = ∑_{p+q=k} f_{1,p} f_{2,q}`. -/
theorem expansion_mul {m₁ m₂ : ℝ → ℝ} {f₁ f₂ : ℤ → ℝ}
    (h₁ : ∀ N : ℕ, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |m₁ u - ∑ k ∈ Finset.Icc (-((1 : ℕ) : ℤ)) N, f₁ k * u ^ (-k)| ≤ C * u ^ (-((N : ℝ) + 1)))
    (h₂ : ∀ N : ℕ, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |m₂ u - ∑ k ∈ Finset.Icc (-((1 : ℕ) : ℤ)) N, f₂ k * u ^ (-k)| ≤ C * u ^ (-((N : ℝ) + 1)))
    (N : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, cauchyCoeff f₁ f₂ (N + 1) k * u ^ (-k)|
        ≤ C * u ^ (-((N : ℝ) + 1)) := by
  obtain ⟨C₁, hC₁⟩ := h₁ (N + 1)
  obtain ⟨C₂, hC₂⟩ := h₂ (N + 1)
  set I := Finset.Icc (-1 : ℤ) ((N + 1 : ℕ) : ℤ) with hI
  set B₁ := ∑ k ∈ I, |f₁ k| with hB₁
  set B₂ := ∑ k ∈ I, |f₂ k| with hB₂
  set Bc := ∑ k ∈ Finset.Icc ((N : ℤ) + 1) (2 * ((N + 1 : ℕ) : ℤ)), |cauchyCoeff f₁ f₂ (N + 1) k|
    with hBc
  refine ⟨|C₁| * (B₂ + |C₂|) + B₁ * |C₂| + Bc, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  set P₁ := ∑ k ∈ I, f₁ k * u ^ (-k) with hP₁
  set P₂ := ∑ k ∈ I, f₂ k * u ^ (-k) with hP₂
  set e := u ^ (-((N : ℤ) + 1)) with he
  have he0 : 0 < e := zpow_pos hu0 _
  have hcast : ∀ C : ℝ, C * u ^ (-(((N + 1 : ℕ) : ℝ) + 1)) = C * e * u⁻¹ := by
    intro C
    rw [rpow_neg_succ_eq, he, ← zpow_neg_one, mul_assoc, ← zpow_add₀ hu0.ne']
    congr 2
  have hd₁ : |m₁ u - P₁| ≤ |C₁| * e * u⁻¹ := by
    have := hC₁ u hu; rw [Nat.cast_one, hcast] at this
    refine this.trans ?_; gcongr; exact le_abs_self _
  have hd₂ : |m₂ u - P₂| ≤ |C₂| * e * u⁻¹ := by
    have := hC₂ u hu; rw [Nat.cast_one, hcast] at this
    refine this.trans ?_; gcongr; exact le_abs_self _
  have hP₁b : |P₁| ≤ B₁ * u := abs_sum_le_mul f₁ (N + 1) hu
  have hP₂b : |P₂| ≤ B₂ * u := abs_sum_le_mul f₂ (N + 1) hu
  have heu : e * u⁻¹ ≤ 1 := by
    rw [he, ← zpow_neg_one, ← zpow_add₀ hu0.ne']
    exact zpow_le_one_of_nonpos₀ hu (by omega)
  have hm₂ : |m₂ u| ≤ (B₂ + |C₂|) * u := by
    have : |m₂ u| ≤ |m₂ u - P₂| + |P₂| := by
      have := abs_add_le (m₂ u - P₂) P₂; simpa using this
    have h3 : |C₂| * e * u⁻¹ ≤ |C₂| * u := by
      rw [mul_assoc]
      calc |C₂| * (e * u⁻¹) ≤ |C₂| * 1 := by gcongr
        _ ≤ |C₂| * u := by gcongr
    nlinarith
  -- the product of the truncations
  have hprod : P₁ * P₂ = ∑ k ∈ Finset.Icc (-2 : ℤ) (2 * ((N + 1 : ℕ) : ℤ)),
      cauchyCoeff f₁ f₂ (N + 1) k * u ^ (-k) := prod_expansion_eq f₁ f₂ (N + 1) hu0.ne'
  have hsplit : Finset.Icc (-2 : ℤ) (2 * ((N + 1 : ℕ) : ℤ)) =
      Finset.Icc (-((2 : ℕ) : ℤ)) N ∪ Finset.Icc ((N : ℤ) + 1) (2 * ((N + 1 : ℕ) : ℤ)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; push_cast; omega
  have hdisj : Disjoint (Finset.Icc (-((2 : ℕ) : ℤ)) N)
      (Finset.Icc ((N : ℤ) + 1) (2 * ((N + 1 : ℕ) : ℤ))) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj] at hprod
  have htail : |∑ k ∈ Finset.Icc ((N : ℤ) + 1) (2 * ((N + 1 : ℕ) : ℤ)),
      cauchyCoeff f₁ f₂ (N + 1) k * u ^ (-k)| ≤ Bc * e := by
    rw [hBc, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk := (Finset.mem_Icc.1 hk).1
    rw [abs_mul, abs_of_pos (zpow_pos hu0 _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hu (by omega)) (abs_nonneg _)
  have key : m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N,
      cauchyCoeff f₁ f₂ (N + 1) k * u ^ (-k) =
      (m₁ u - P₁) * m₂ u + P₁ * (m₂ u - P₂) +
        ∑ k ∈ Finset.Icc ((N : ℤ) + 1) (2 * ((N + 1 : ℕ) : ℤ)),
          cauchyCoeff f₁ f₂ (N + 1) k * u ^ (-k) := by
    have : P₁ * P₂ - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, cauchyCoeff f₁ f₂ (N + 1) k * u ^ (-k)
        = ∑ k ∈ Finset.Icc ((N : ℤ) + 1) (2 * ((N + 1 : ℕ) : ℤ)),
          cauchyCoeff f₁ f₂ (N + 1) k * u ^ (-k) := by rw [hprod]; ring
    linear_combination this
  rw [key, rpow_neg_succ_eq, ← he]
  have hu1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  calc |(m₁ u - P₁) * m₂ u + P₁ * (m₂ u - P₂) + ∑ k ∈ Finset.Icc ((N : ℤ) + 1)
        (2 * ((N + 1 : ℕ) : ℤ)), cauchyCoeff f₁ f₂ (N + 1) k * u ^ (-k)|
      ≤ |m₁ u - P₁| * |m₂ u| + |P₁| * |m₂ u - P₂| + Bc * e := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) htail)
        rw [abs_mul, abs_mul]
    _ ≤ (|C₁| * e * u⁻¹) * ((B₂ + |C₂|) * u) + (B₁ * u) * (|C₂| * e * u⁻¹) + Bc * e := by
        gcongr
    _ = (|C₁| * (B₂ + |C₂|) + B₁ * |C₂| + Bc) * e := by
        have : (|C₁| * e * u⁻¹) * ((B₂ + |C₂|) * u) = |C₁| * (B₂ + |C₂|) * e * (u * u⁻¹) := by ring
        have h2 : (B₁ * u) * (|C₂| * e * u⁻¹) = B₁ * |C₂| * e * (u * u⁻¹) := by ring
        rw [this, h2, hu1]; ring

/-- **Large-`u` expansions are unique** (through the Mellin transform: two expansions give two
pole decompositions of the same transform, `mellin_coeff_unique`). -/
theorem expansion_unique {F : ℝ → ℝ} (hF : AEStronglyMeasurable F (volume.restrict (Ioi 1)))
    {n N : ℕ} {a b : ℤ → ℝ}
    (ha : ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |F u - ∑ k ∈ Finset.Icc (-(n : ℤ)) N, a k * u ^ (-k)| ≤ C * u ^ (-((N : ℝ) + 1)))
    (hb : ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |F u - ∑ k ∈ Finset.Icc (-(n : ℤ)) N, b k * u ^ (-k)| ≤ C * u ^ (-((N : ℝ) + 1))) :
    ∀ k ∈ Finset.Icc (-(n : ℤ)) N, a k = b k := by
  set S := Finset.Icc (-(n : ℤ)) N with hS
  have hFc : AEStronglyMeasurable (fun u => (F u : ℂ)) (volume.restrict (Ioi 1)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hF
  have hrem : ∀ c : ℤ → ℝ, (∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |F u - ∑ k ∈ S, c k * u ^ (-k)| ≤ C * u ^ (-((N : ℝ) + 1))) →
      ∃ C : ℝ, ∀ u : ℝ, 1 < u → ‖expansionRemainder (fun u => (F u : ℂ)) S (fun k => (c k : ℂ)) u‖
        ≤ C * u ^ (-(((N : ℤ) : ℝ) + 1)) := by
    intro c ⟨C, hC⟩
    refine ⟨C, fun u hu => ?_⟩
    have heq : expansionRemainder (fun u => (F u : ℂ)) S (fun k => (c k : ℂ)) u =
        ((F u - ∑ k ∈ S, c k * u ^ (-k) : ℝ) : ℂ) := by
      unfold expansionRemainder
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cpow_neg_intCast]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have := hC u hu.le
    simpa using this
  obtain ⟨Ca, hCa⟩ := hrem a ha
  obtain ⟨Cb, hCb⟩ := hrem b hb
  have hSN : ∀ k ∈ S, k ≤ (N : ℤ) := fun k hk => (Finset.mem_Icc.1 hk).2
  have key := mellin_coeff_unique (S := S) (f := fun k => (a k : ℂ)) (g := fun k => (b k : ℂ))
    (N := (N : ℤ)) (σ₀ := -(n : ℝ)) hSN (mellinOne_remainder_differentiableOn hFc hCa)
    (mellinOne_remainder_differentiableOn hFc hCb) (by push_cast; linarith [(Nat.cast_nonneg n :
      (0 : ℝ) ≤ n), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    (fun s hs => by
      have hsS : ∀ k ∈ S, s.re < k := by
        intro k hk
        have := (Finset.mem_Icc.1 hk).1
        have : (-(n : ℝ)) ≤ k := by exact_mod_cast this
        linarith
      have hsN : s.re < ((N : ℤ) : ℝ) + 1 := by
        push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      rw [← (mellinOne_expansion hFc hCa hsS hsN).2, ← (mellinOne_expansion hFc hCb hsS hsN).2])
  intro k hk
  exact_mod_cast key k hk

/-! ## §6: the defect amplitudes from residues -/

/-- An `AiryInputs` moment is continuous on `[1, ∞)` (from the `slow` field). -/
lemma AiryInputs_continuousOn {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ} (h : AiryInputs m n f) :
    ContinuousOn m (Ici 1) := by
  obtain ⟨K, p, hK⟩ := h.slow
  intro u₀ hu₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hu₀1 : (1 : ℝ) ≤ u₀ := hu₀
  set B := |K| * (3 + u₀) ^ p + 1 with hB
  have hBpos : 0 < B := by
    have : 0 ≤ (3 + u₀) ^ p := pow_nonneg (by linarith) p
    positivity
  refine ⟨min 1 (ε / B), lt_min one_pos (div_pos hε hBpos), fun {v} hv hvd => ?_⟩
  rw [Real.dist_eq] at hvd ⊢
  have hv1 : |v - u₀| < 1 := lt_of_lt_of_le hvd (min_le_left _ _)
  have hvε : |v - u₀| < ε / B := lt_of_lt_of_le hvd (min_le_right _ _)
  have hv1' : (1 : ℝ) ≤ v := hv
  have hmono : ∀ w : ℝ, w ≤ u₀ + 1 → 1 ≤ w → |K| * (2 + w) ^ p ≤ |K| * (3 + u₀) ^ p := by
    intro w hw hw1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) p) (abs_nonneg _)
  have hbound : |m v - m u₀| ≤ |K| * (3 + u₀) ^ p * |v - u₀| := by
    rcases le_total u₀ v with h | h
    · have := hK u₀ v hu₀1 h
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      refine this.trans ?_
      have := hmono v (by rw [abs_lt] at hv1; linarith) hv1'
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self K)
        (by positivity)).trans this) (by linarith)
    · have := hK v u₀ hv1' h
      rw [abs_sub_comm (m v), abs_sub_comm v, abs_of_nonneg (sub_nonneg.2 h)]
      refine this.trans ?_
      have := hmono u₀ (by linarith) hu₀1
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self K)
        (by positivity)).trans this) (by linarith)
  calc |m v - m u₀| ≤ |K| * (3 + u₀) ^ p * |v - u₀| := hbound
    _ ≤ B * |v - u₀| := by gcongr; linarith
    _ < B * (ε / B) := by gcongr
    _ = ε := by field_simp

lemma AiryInputs_aestronglyMeasurable {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ} (h : AiryInputs m n f) :
    AEStronglyMeasurable m (volume.restrict (Ioi 1)) :=
  ((AiryInputs_continuousOn h).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

/-- The staircase of a sequence that is window-close to an Airy moment has the Mellin poles of
that moment (the argument of `typical_array_mellin_poles`, for one given array). -/
theorem hasMellinPoles_of_close {FL : ℕ → ℝ} {m : ℝ → ℝ} {n : ℕ} {f : ℤ → ℝ}
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hgrowth : ∃ K : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L → |FL L| ≤ K * (1 + Real.logb 2 L) ^ p)
    (hclose : ∃ c > 0, ∃ C U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η (RankAverage.rankExtension FL) u - m u| ≤ C * Real.exp (-c * u))
    (hA : AiryInputs m n f) (N : ℕ) :
    HasMellinPoles (mellinOne (staircase fun L => (FL L : ℂ))) n N (fun k => (f k : ℂ)) := by
  obtain ⟨K, p, hK⟩ := hgrowth
  have hW := hφ.windowHyp hη (RankAverage.measurable_rankExtension FL) (rankExtension_growth hK)
  obtain ⟨c, hc, C, U, hCU⟩ := hclose
  have hclose' : ∀ N : ℕ, ∃ C U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η (RankAverage.rankExtension FL) u - m u| ≤ C * u ^ (-(N : ℝ)) := by
    intro N
    refine ⟨|C| / 2 * (2 * N.factorial / c ^ N), max U 1, fun u hu => ?_⟩
    have hu0 : 0 < u := lt_of_lt_of_le one_pos (le_of_max_le_right hu)
    refine (hCU u (le_of_max_le_left hu)).trans ?_
    calc C * Real.exp (-c * u) ≤ |C| / 2 * (2 * Real.exp (-c * u)) := by
          have := Real.exp_pos (-c * u)
          nlinarith [le_abs_self C]
      _ ≤ |C| / 2 * ((2 * N.factorial / c ^ N) * u ^ (-(N : ℝ))) :=
          mul_le_mul_of_nonneg_left (two_mul_exp_neg_le_rpow hc N hu0) (by positivity)
      _ = _ := by ring
  obtain ⟨G, hG, hM⟩ := mellin_poles_of_windowAvg_close hW hA.expansion hclose' N
  exact ⟨G, min (-(p : ℝ)) (-(n : ℝ)), hG, fun s hs =>
    hM s (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le hs (min_le_right _ _))⟩

/-- **§6, the defect amplitudes from residues** (`e^{2gS₀}Z^{(μ)}_{g,2} = -Res_{s=2g} M_{F_μ} -
∑_{p+q=2g} f_{\{1\},p} f_{\{2\},q}`).  One frozen array; `F₁ L = Z_L(β₁)`,
`F₂ L = Z_{r_μ(L)}(β₂)`, `Fμ L = F₁ L · F₂ L` (`eq:kmu(L)`).  Inputs:
* growth of the three sequences (eq:ZdZbound) and the paper's rank-window estimates for this
  array (`F̄ = m + O(e^{-cu})` for the three staircases, the statements before `eq:defectconn`);
* the Airy one-boundary expansions `m₁`, `m₂` and the extended-Airy two-boundary expansion `mμ`
  (`AiryInputs`), and the genus expansion `Z` of the connected correlator `mμ - m₁ m₂`
  (`eq:Airy2correlator`; `Z (2g) = e^{2gS₀} Z^{(μ)}_{g,2}`).
Then the Mellin poles read off from the three observed staircase transforms satisfy the formula,
for every genus `g`; and the coefficients are `Z (2g) = fμ (2g) - ∑_{p=-1}^{2g+1} f₁ p f₂ (2g-p)`. -/
theorem defect_genus_from_residues {F₁ F₂ Fμ : ℕ → ℝ} {m₁ m₂ mμ : ℝ → ℝ} {f₁ f₂ fμ Z : ℤ → ℝ}
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hg₁ : ∃ K : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L → |F₁ L| ≤ K * (1 + Real.logb 2 L) ^ p)
    (hg₂ : ∃ K : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L → |F₂ L| ≤ K * (1 + Real.logb 2 L) ^ p)
    (hgμ : ∃ K : ℝ, ∃ p : ℕ, ∀ L : ℕ, 1 ≤ L → |Fμ L| ≤ K * (1 + Real.logb 2 L) ^ p)
    (hc₁ : ∃ c > 0, ∃ C U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η (RankAverage.rankExtension F₁) u - m₁ u| ≤ C * Real.exp (-c * u))
    (hc₂ : ∃ c > 0, ∃ C U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η (RankAverage.rankExtension F₂) u - m₂ u| ≤ C * Real.exp (-c * u))
    (hcμ : ∃ c > 0, ∃ C U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η (RankAverage.rankExtension Fμ) u - mμ u| ≤ C * Real.exp (-c * u))
    (hA₁ : AiryInputs m₁ 1 f₁) (hA₂ : AiryInputs m₂ 1 f₂) (hAμ : AiryInputs mμ 2 fμ)
    (hZ : ∀ N : ℕ, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |mμ u - m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, Z k * u ^ (-k)| ≤
        C * u ^ (-((N : ℝ) + 1))) :
    (∀ N : ℕ, HasMellinPoles (mellinOne (staircase fun L => (F₁ L : ℂ))) 1 N (fun k => (f₁ k : ℂ)) ∧
      HasMellinPoles (mellinOne (staircase fun L => (F₂ L : ℂ))) 1 N (fun k => (f₂ k : ℂ)) ∧
      HasMellinPoles (mellinOne (staircase fun L => (Fμ L : ℂ))) 2 N (fun k => (fμ k : ℂ))) ∧
    (∀ g : ℕ, Z (2 * g) = fμ (2 * g) - ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1),
        f₁ p * f₂ (2 * g - p)) ∧
    ∀ (g : ℕ) (g₁ g₂ gμ : ℤ → ℂ),
      HasMellinPoles (mellinOne (staircase fun L => (F₁ L : ℂ))) 1 (2 * g + 1) g₁ →
      HasMellinPoles (mellinOne (staircase fun L => (F₂ L : ℂ))) 1 (2 * g + 1) g₂ →
      HasMellinPoles (mellinOne (staircase fun L => (Fμ L : ℂ))) 2 (2 * g) gμ →
      (Z (2 * g) : ℂ) = gμ (2 * g) - ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1), g₁ p * g₂ (2 * g - p) := by
  have hpoles : ∀ N : ℕ,
      HasMellinPoles (mellinOne (staircase fun L => (F₁ L : ℂ))) 1 N (fun k => (f₁ k : ℂ)) ∧
      HasMellinPoles (mellinOne (staircase fun L => (F₂ L : ℂ))) 1 N (fun k => (f₂ k : ℂ)) ∧
      HasMellinPoles (mellinOne (staircase fun L => (Fμ L : ℂ))) 2 N (fun k => (fμ k : ℂ)) :=
    fun N => ⟨hasMellinPoles_of_close hφ hη hg₁ hc₁ hA₁ N,
      hasMellinPoles_of_close hφ hη hg₂ hc₂ hA₂ N, hasMellinPoles_of_close hφ hη hgμ hcμ hAμ N⟩
  -- the connected correlator has the expansion with coefficients `fμ - f₁ * f₂`
  have hconn : ∀ g : ℕ, Z (2 * g) = fμ (2 * g) - ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1),
      f₁ p * f₂ (2 * g - p) := by
    intro g
    set N := 2 * g with hN
    have hmeas : AEStronglyMeasurable (fun u => mμ u - m₁ u * m₂ u) (volume.restrict (Ioi 1)) :=
      (AiryInputs_aestronglyMeasurable hAμ).sub
        ((AiryInputs_aestronglyMeasurable hA₁).mul (AiryInputs_aestronglyMeasurable hA₂))
    have hder : ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
        |mμ u - m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N,
          (fμ k - cauchyCoeff f₁ f₂ (N + 1) k) * u ^ (-k)| ≤ C * u ^ (-((N : ℝ) + 1)) := by
      obtain ⟨C₁, hC₁⟩ := hAμ.expansion N
      obtain ⟨C₂, hC₂⟩ := expansion_mul hA₁.expansion hA₂.expansion N
      refine ⟨C₁ + C₂, fun u hu => ?_⟩
      have e : mμ u - m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N,
          (fμ k - cauchyCoeff f₁ f₂ (N + 1) k) * u ^ (-k) =
          (mμ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, fμ k * u ^ (-k)) -
          (m₁ u * m₂ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N,
            cauchyCoeff f₁ f₂ (N + 1) k * u ^ (-k)) := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [e, add_mul]
      exact (abs_sub _ _).trans (add_le_add (hC₁ u hu) (hC₂ u hu))
    have huniq := expansion_unique hmeas (hZ N) hder
    have hmem : (N : ℤ) ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N := by
      simp only [Finset.mem_Icc]; constructor <;> omega
    have := huniq _ hmem
    rw [hN] at this
    push_cast at this
    rw [this, cauchyCoeff_eq f₁ f₂ (by push_cast; omega)]
  refine ⟨hpoles, hconn, fun g g₁ g₂ gμ h₁ h₂ hμ => ?_⟩
  have e₁ := h₁.unique (hpoles (2 * g + 1)).1
  have e₂ := h₂.unique (hpoles (2 * g + 1)).2.1
  have eμ := hμ.unique (hpoles (2 * g)).2.2
  rw [hconn g, eμ (2 * g) (by simp only [Finset.mem_Icc]; push_cast; constructor <;> omega)]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_Icc] at hp
  rw [e₁ p (by simp only [Finset.mem_Icc]; push_cast; constructor <;> omega),
    e₂ (2 * g - p) (by simp only [Finset.mem_Icc]; push_cast; constructor <;> omega)]

end MellinAveraging.PlateauDefect

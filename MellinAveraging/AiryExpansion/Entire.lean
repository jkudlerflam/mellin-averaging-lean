import Mathlib
import MellinAveraging.Inputs

/-!
# Large-`u` expansions of functions `u^n Φ(1/u)` with `Φ` entire

All Airy thermal moments considered in `MellinAveraging/AiryExpansion/` have the form
`m(u) = u^n Φ(1/u)` for `u ≥ 1`, with `Φ : ℂ → ℂ` an entire function (`EntireRep m n Φ`).
For such `m` the genus expansion of `Inputs.AiryInputs` follows from the Taylor series of `Φ`:

* `EntireRep.airyInputs`: `m(u) = ∑_{-n ≤ k ≤ N} f_k u^{-k} + O(u^{-N-1})` on `u ≥ 1` for every `N`,
  with `f_k = Re Φ^{(k+n)}(0)/(k+n)!` (`expCoeff`), and `|m(u) - m(t)| ≤ K (2+u)^n (u-t)`.
* The class is closed under sums, products (`n` adds), constant multiples, and raising `n`.
* `tcoeff_mul`: Taylor coefficients of a product are the Cauchy product of the coefficients.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set Metric
open scoped Real Nat

namespace MellinAveraging.AiryExpansion

/-! ### Taylor coefficients of entire functions -/

/-- The Taylor coefficient `Φ^{(j)}(0) / j!` of `Φ` at the origin. -/
def tcoeff (Φ : ℂ → ℂ) (j : ℕ) : ℂ := (j ! : ℂ)⁻¹ * iteratedDeriv j Φ 0

theorem hasSum_tcoeff {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) (z : ℂ) :
    HasSum (fun j => tcoeff Φ j * z ^ j) (Φ z) := by
  have h := Complex.hasSum_taylorSeries_of_entire hΦ 0 z
  simp only [sub_zero, smul_eq_mul] at h
  convert h using 2 with j
  unfold tcoeff; ring

theorem exists_tcoeff_bound {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ‖tcoeff Φ j‖ ≤ M * (1 / 2) ^ j := by
  have h := (hasSum_tcoeff hΦ 2).summable.tendsto_atTop_zero
  obtain ⟨M, hM⟩ := h.norm.bddAbove_range
  refine ⟨max M 0, le_max_right _ _, fun j => ?_⟩
  have hj : ‖tcoeff Φ j * 2 ^ j‖ ≤ max M 0 := (hM ⟨j, rfl⟩).trans (le_max_left _ _)
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at hj
  rw [div_pow, one_pow, ← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
  exact hj

/-- **Taylor remainder** of an entire function on the closed unit disk:
`‖Φ z - ∑_{j<N} Φ_j z^j‖ ≤ 2 M ‖z‖^N`, uniformly in `N`. -/
theorem norm_sub_taylor_le {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (z : ℂ), ‖z‖ ≤ 1 →
      ‖Φ z - ∑ j ∈ Finset.range N, tcoeff Φ j * z ^ j‖ ≤ 2 * M * ‖z‖ ^ N := by
  obtain ⟨M, hM0, hM⟩ := exists_tcoeff_bound hΦ
  refine ⟨M, hM0, fun N z hz => ?_⟩
  have h := (hasSum_nat_add_iff' N).mpr (hasSum_tcoeff hΦ z)
  have hg : HasSum (fun i : ℕ => M * ‖z‖ ^ N * ((1 : ℝ) / 2) ^ i) (M * ‖z‖ ^ N * 2) :=
    hasSum_geometric_two.mul_left _
  refine (h.norm_le_of_bounded hg fun i => ?_).trans (le_of_eq (by ring))
  rw [norm_mul, norm_pow, pow_add]
  have h1 : ‖z‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  have h2 : ((1 : ℝ) / 2) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 := hM (i + N)
  rw [pow_add] at h3
  have hz0 : 0 ≤ ‖z‖ ^ N := by positivity
  have hi0 : 0 ≤ ((1 : ℝ) / 2) ^ i := by positivity
  have hN0 : 0 ≤ ((1 : ℝ) / 2) ^ N := by positivity
  calc ‖tcoeff Φ (i + N)‖ * (‖z‖ ^ i * ‖z‖ ^ N)
      ≤ (M * (((1 : ℝ) / 2) ^ i * ((1 : ℝ) / 2) ^ N)) * (1 * ‖z‖ ^ N) := by
        gcongr
    _ ≤ M * ‖z‖ ^ N * ((1 : ℝ) / 2) ^ i := by
        have : M * (((1 : ℝ) / 2) ^ i * ((1 : ℝ) / 2) ^ N) ≤ M * ((1 : ℝ) / 2) ^ i := by
          apply mul_le_mul_of_nonneg_left _ hM0
          exact mul_le_of_le_one_right hi0 h2
        nlinarith

theorem tcoeff_zero (Φ : ℂ → ℂ) : tcoeff Φ 0 = Φ 0 := by
  simp [tcoeff]

theorem tcoeff_one (Φ : ℂ → ℂ) : tcoeff Φ 1 = deriv Φ 0 := by
  simp [tcoeff]

/-- Taylor coefficients of a product: the Cauchy product (Leibniz rule). -/
theorem tcoeff_mul {Φ Ψ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) (j : ℕ) :
    tcoeff (fun z => Φ z * Ψ z) j =
      ∑ i ∈ Finset.range (j + 1), tcoeff Φ i * tcoeff Ψ (j - i) := by
  unfold tcoeff
  have h := iteratedDeriv_mul (x := (0 : ℂ)) (n := j)
    (hΦ.contDiff (n := j)).contDiffAt (hΨ.contDiff (n := j)).contDiffAt
  have hfg : (Φ * Ψ) = fun z => Φ z * Ψ z := rfl
  rw [hfg] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc := Nat.choose_mul_factorial_mul_factorial hij
  have hi0 : (i ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have hj0 : ((j - i) ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (j - i)).ne'
  have hc' : ((j.choose i : ℕ) : ℂ) * (i ! : ℂ) * ((j - i) ! : ℂ) = (j ! : ℂ) := by
    exact_mod_cast hc
  have hch : ((j.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hij).ne'
  rw [← hc']
  field_simp

theorem tcoeff_pow (d j : ℕ) : tcoeff (fun z => z ^ d) j = if j = d then 1 else 0 := by
  unfold tcoeff
  rw [iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h
    have : (j ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    field_simp
  · simp

theorem tcoeff_const_mul (c : ℂ) (Φ : ℂ → ℂ) (j : ℕ) :
    tcoeff (fun z => c * Φ z) j = c * tcoeff Φ j := by
  unfold tcoeff
  rw [iteratedDeriv_const_mul_field c Φ]
  ring

theorem tcoeff_add {Φ Ψ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) (j : ℕ) :
    tcoeff (fun z => Φ z + Ψ z) j = tcoeff Φ j + tcoeff Ψ j := by
  unfold tcoeff
  rw [iteratedDeriv_fun_add (hΦ.contDiff.contDiffAt) (hΨ.contDiff.contDiffAt)]
  ring

/-- Multiplying by `z^d` shifts the Taylor coefficients by `d`. -/
theorem tcoeff_pow_mul (d : ℕ) {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) (j : ℕ) :
    tcoeff (fun z => z ^ d * Φ z) j = if d ≤ j then tcoeff Φ (j - d) else 0 := by
  have hd : Differentiable ℂ (fun z : ℂ => z ^ d) := differentiable_pow d
  rw [tcoeff_mul (Φ := fun z : ℂ => z ^ d) hd hΦ]
  simp_rw [tcoeff_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb; simp [hb]
    · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hd
  · refine Finset.sum_eq_zero fun i hi => ?_
    have : i ≠ d := by
      intro e; subst e; exact h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    simp [this]

/-- An even entire function has vanishing odd Taylor coefficients. -/
theorem tcoeff_odd_eq_zero {Φ : ℂ → ℂ} (heven : ∀ z, Φ (-z) = Φ z) (j : ℕ) :
    tcoeff Φ (2 * j + 1) = 0 := by
  have h := iteratedDeriv_comp_neg (2 * j + 1) Φ (0 : ℂ)
  have hf : (fun x => Φ (-x)) = Φ := funext heven
  rw [hf, neg_zero, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul] at h
  have h0 : iteratedDeriv (2 * j + 1) Φ 0 = 0 := by
    have := congrArg (· + iteratedDeriv (2 * j + 1) Φ 0) h
    simp only [neg_add_cancel] at this
    have h2 : (2 : ℂ) * iteratedDeriv (2 * j + 1) Φ 0 = 0 := by rw [two_mul]; exact this
    simpa using h2
  simp [tcoeff, h0]

/-! ### The representation `m(u) = u^n Φ(1/u)` -/

/-- `m(u) = u^n Φ(1/u)` for every `u ≥ 1`, with `Φ` entire. -/
structure EntireRep (m : ℝ → ℝ) (n : ℕ) (Φ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ Φ
  eq : ∀ u : ℝ, 1 ≤ u → (m u : ℂ) = (u : ℂ) ^ n * Φ (u : ℂ)⁻¹

/-- The coefficient `f_k` of `u^{-k}` in `u^n Φ(1/u)`: `Re Φ_{k+n}` for `k ≥ -n`, else `0`. -/
def expCoeff (Φ : ℂ → ℂ) (n : ℕ) (k : ℤ) : ℝ :=
  if -(n : ℤ) ≤ k then (tcoeff Φ (k + n).toNat).re else 0

theorem expCoeff_of_le {Φ : ℂ → ℂ} {n : ℕ} {k : ℤ} (hk : -(n : ℤ) ≤ k) :
    expCoeff Φ n k = (tcoeff Φ (k + n).toNat).re := ite_eq_left_iff.mpr (fun h => absurd hk h)

/-- The truncated expansion, rewritten as a sum over Taylor coefficients. -/
theorem sum_expCoeff_eq (Φ : ℂ → ℂ) (n N : ℕ) {u : ℝ} (hu : 0 < u) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) N, expCoeff Φ n k * u ^ (-k) =
      ((u : ℂ) ^ n * ∑ j ∈ Finset.range (N + n + 1), tcoeff Φ j * ((u : ℂ)⁻¹) ^ j).re := by
  rw [Finset.mul_sum, Complex.re_sum]
  symm
  refine Finset.sum_nbij' (fun j : ℕ => (j : ℤ) - n) (fun k : ℤ => (k + n).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
    omega
  · intro j _
    simp
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro j _
    rw [expCoeff_of_le (by omega), show ((j : ℤ) - n + n).toNat = j by omega]
    have e : (u : ℂ) ^ n * (tcoeff Φ j * ((u : ℂ)⁻¹) ^ j) =
        tcoeff Φ j * ((u ^ (-((j : ℤ) - n)) : ℝ) : ℂ) := by
      rw [neg_sub, zpow_sub₀ hu.ne', zpow_natCast, zpow_natCast]
      push_cast
      rw [inv_pow, div_eq_mul_inv]
      ring
    rw [e, Complex.re_mul_ofReal]

/-- **Genus expansion** from an entire representation: for every `N`,
`|m(u) - ∑_{-n ≤ k ≤ N} f_k u^{-k}| ≤ C u^{-(N+1)}` on `u ≥ 1`. -/
theorem EntireRep.expansion {m : ℝ → ℝ} {n : ℕ} {Φ : ℂ → ℂ} (h : EntireRep m n Φ) (N : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |m u - ∑ k ∈ Finset.Icc (-(n : ℤ)) N, expCoeff Φ n k * u ^ (-k)| ≤
        C * u ^ (-((N : ℝ) + 1)) := by
  obtain ⟨M, hM0, hM⟩ := norm_sub_taylor_le h.differentiable
  refine ⟨2 * M, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  set z : ℂ := (u : ℂ)⁻¹ with hz
  have hzn : ‖z‖ = u⁻¹ := by rw [hz, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu0.le]
  have hz1 : ‖z‖ ≤ 1 := by rw [hzn]; exact inv_le_one_of_one_le₀ hu
  rw [sum_expCoeff_eq Φ n N hu0]
  have hm : m u = ((u : ℂ) ^ n * Φ z).re := by rw [← h.eq u hu]; simp
  rw [hm, ← Complex.sub_re, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
  have hb := hM (N + n + 1) z hz1
  rw [hzn] at hb
  have hrpow : u ^ (-((N : ℝ) + 1)) = (u ^ (N + 1))⁻¹ := by
    rw [Real.rpow_neg hu0.le, show ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hrpow]
  calc u ^ n * ‖Φ z - ∑ j ∈ Finset.range (N + n + 1), tcoeff Φ j * z ^ j‖
      ≤ u ^ n * (2 * M * u⁻¹ ^ (N + n + 1)) := by gcongr
    _ = 2 * M * (u ^ (N + 1))⁻¹ := by
        rw [inv_pow, show N + n + 1 = n + (N + 1) by ring, pow_add]
        field_simp

/-- **Polynomial growth of `m'`** from an entire representation. -/
theorem EntireRep.slow {m : ℝ → ℝ} {n : ℕ} {Φ : ℂ → ℂ} (h : EntireRep m n Φ) :
    ∃ K : ℝ, ∃ p : ℕ, ∀ t u : ℝ, 1 ≤ t → t ≤ u → |m u - m t| ≤ K * (2 + u) ^ p * (u - t) := by
  have hΦ := h.differentiable
  have hcont : Continuous Φ := hΦ.continuous
  have hcont' : Continuous (deriv Φ) := (hΦ.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hcont.continuousOn
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hcont'.continuousOn
  set G : ℝ → ℂ := fun x => (x : ℂ) ^ n * Φ (x : ℂ)⁻¹ with hG
  set G' : ℝ → ℂ := fun x => (n : ℂ) * (x : ℂ) ^ (n - 1) * Φ (x : ℂ)⁻¹ +
    (x : ℂ) ^ n * (deriv Φ (x : ℂ)⁻¹ * (-((x : ℂ) ^ 2)⁻¹)) with hG'
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt G (G' x) x := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have h1 := hasDerivAt_pow n (x : ℂ)
    have h2 := (hΦ ((x : ℂ)⁻¹)).hasDerivAt.comp (x : ℂ) (hasDerivAt_inv hx0)
    exact (h1.mul h2).comp_ofReal
  refine ⟨(n * |B₀| + |B₁|), n, fun t u ht htu => ?_⟩
  have ht0 : 0 < t := by linarith
  have hmG : ∀ x, 1 ≤ x → m x = (G x).re := by
    intro x hx; simp only [hG]; rw [← h.eq x hx]; simp
  rw [hmG u (ht.trans htu), hmG t ht, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := G) (a := t) (b := u)
    (C := (n * |B₀| + |B₁|) * (2 + u) ^ n)
    (fun x hx => (hderiv x (ht0.trans_le hx.1)).hasDerivWithinAt) ?_ u ⟨htu, le_rfl⟩
  · exact key
  intro x hx
  have hx1 : 1 ≤ x := ht.trans hx.1
  have hx0 : 0 < x := by linarith
  have hxu : x ≤ 2 + u := by linarith [hx.2]
  have hinv : (x : ℂ)⁻¹ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hx0.le]
    exact inv_le_one_of_one_le₀ hx1
  have hb0 := hB₀ _ hinv
  have hb1 := hB₁ _ hinv
  have hxn : ‖(x : ℂ) ^ n‖ = x ^ n := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hxn1 : ‖(x : ℂ) ^ (n - 1)‖ = x ^ (n - 1) := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hx2 : ‖-((x : ℂ) ^ 2)⁻¹‖ ≤ 1 := by
    rw [norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hx1)
  have hpow1 : x ^ (n - 1) ≤ x ^ n := pow_le_pow_right₀ hx1 (Nat.sub_le n 1)
  have hpow2 : x ^ n ≤ (2 + u) ^ n := pow_le_pow_left₀ hx0.le hxu n
  simp only [hG']
  calc ‖(n : ℂ) * (x : ℂ) ^ (n - 1) * Φ (x : ℂ)⁻¹ +
        (x : ℂ) ^ n * (deriv Φ (x : ℂ)⁻¹ * (-((x : ℂ) ^ 2)⁻¹))‖
      ≤ ‖(n : ℂ) * (x : ℂ) ^ (n - 1) * Φ (x : ℂ)⁻¹‖ +
        ‖(x : ℂ) ^ n * (deriv Φ (x : ℂ)⁻¹ * (-((x : ℂ) ^ 2)⁻¹))‖ := norm_add_le _ _
    _ = n * x ^ (n - 1) * ‖Φ (x : ℂ)⁻¹‖ +
        x ^ n * (‖deriv Φ (x : ℂ)⁻¹‖ * ‖-((x : ℂ) ^ 2)⁻¹‖) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, hxn, hxn1, Complex.norm_natCast]
    _ ≤ n * x ^ n * |B₀| + x ^ n * (|B₁| * 1) := by
        gcongr
        · exact hb0.trans (le_abs_self _)
        · exact hb1.trans (le_abs_self _)
    _ = (n * |B₀| + |B₁|) * x ^ n := by ring
    _ ≤ (n * |B₀| + |B₁|) * (2 + u) ^ n := by gcongr

/-- An entire representation discharges the literature input `AiryInputs`. -/
theorem EntireRep.airyInputs {m : ℝ → ℝ} {n : ℕ} {Φ : ℂ → ℂ} (h : EntireRep m n Φ) :
    AiryInputs m n (expCoeff Φ n) where
  expansion := h.expansion
  slow := h.slow

/-! ### Closure properties -/

theorem EntireRep.congr {m m' : ℝ → ℝ} {n : ℕ} {Φ : ℂ → ℂ} (h : EntireRep m n Φ)
    (hmm : ∀ u, 1 ≤ u → m' u = m u) : EntireRep m' n Φ :=
  ⟨h.differentiable, fun u hu => by rw [hmm u hu]; exact h.eq u hu⟩

theorem EntireRep.mul {m₁ m₂ : ℝ → ℝ} {n₁ n₂ : ℕ} {Φ₁ Φ₂ : ℂ → ℂ} (h₁ : EntireRep m₁ n₁ Φ₁)
    (h₂ : EntireRep m₂ n₂ Φ₂) :
    EntireRep (fun u => m₁ u * m₂ u) (n₁ + n₂) (fun z => Φ₁ z * Φ₂ z) :=
  ⟨h₁.differentiable.mul h₂.differentiable, fun u hu => by
    push_cast
    rw [h₁.eq u hu, h₂.eq u hu, pow_add]; ring⟩

theorem EntireRep.add {m₁ m₂ : ℝ → ℝ} {n : ℕ} {Φ₁ Φ₂ : ℂ → ℂ} (h₁ : EntireRep m₁ n Φ₁)
    (h₂ : EntireRep m₂ n Φ₂) :
    EntireRep (fun u => m₁ u + m₂ u) n (fun z => Φ₁ z + Φ₂ z) :=
  ⟨h₁.differentiable.add h₂.differentiable, fun u hu => by
    push_cast
    rw [h₁.eq u hu, h₂.eq u hu]; ring⟩

theorem EntireRep.const_mul {m : ℝ → ℝ} {n : ℕ} {Φ : ℂ → ℂ} (h : EntireRep m n Φ) (c : ℝ) :
    EntireRep (fun u => c * m u) n (fun z => c * Φ z) :=
  ⟨(differentiable_const _).mul h.differentiable, fun u hu => by
    push_cast
    rw [h.eq u hu]; ring⟩

theorem EntireRep.const (c : ℝ) : EntireRep (fun _ => c) 0 (fun _ => c) :=
  ⟨differentiable_const _, fun u _ => by simp⟩

/-- Raising the order: `u^n Φ(1/u) = u^{n+d} (z^d Φ)(1/u)`. -/
theorem EntireRep.raise {m : ℝ → ℝ} {n : ℕ} {Φ : ℂ → ℂ} (h : EntireRep m n Φ) (d : ℕ) :
    EntireRep m (n + d) (fun z => z ^ d * Φ z) :=
  ⟨(differentiable_id.pow d).mul h.differentiable, fun u hu => by
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < u by linarith).ne'
    rw [h.eq u hu, pow_add, inv_pow]
    field_simp⟩

theorem EntireRep.finset_sum {ι : Type*} (s : Finset ι) {m : ι → ℝ → ℝ} {n : ℕ}
    {Φ : ι → ℂ → ℂ} (h : ∀ i ∈ s, EntireRep (m i) n (Φ i)) :
    EntireRep (fun u => ∑ i ∈ s, m i u) n (fun z => ∑ i ∈ s, Φ i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨differentiable_const _, fun u _ => by simp⟩
  | insert a s ha ih =>
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨?_, fun u hu => ?_⟩
    · convert h'.differentiable using 1
      funext z; rw [Finset.sum_insert ha]
    · rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact h'.eq u hu

/-- Existence form: `m(u) = u^n Φ(1/u)` for some entire `Φ`. -/
def HasEntireRep (m : ℝ → ℝ) (n : ℕ) : Prop := ∃ Φ : ℂ → ℂ, EntireRep m n Φ

theorem HasEntireRep.airyInputs {m : ℝ → ℝ} {n : ℕ} (h : HasEntireRep m n) :
    ∃ f : ℤ → ℝ, AiryInputs m n f := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨_, hΦ.airyInputs⟩

theorem HasEntireRep.mono {m : ℝ → ℝ} {n n' : ℕ} (h : HasEntireRep m n) (hn : n ≤ n') :
    HasEntireRep m n' := by
  obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨_, hΦ.raise d⟩

theorem HasEntireRep.mul {m₁ m₂ : ℝ → ℝ} {n₁ n₂ : ℕ} (h₁ : HasEntireRep m₁ n₁)
    (h₂ : HasEntireRep m₂ n₂) : HasEntireRep (fun u => m₁ u * m₂ u) (n₁ + n₂) := by
  obtain ⟨Φ₁, h₁⟩ := h₁
  obtain ⟨Φ₂, h₂⟩ := h₂
  exact ⟨_, h₁.mul h₂⟩

theorem HasEntireRep.add {m₁ m₂ : ℝ → ℝ} {n : ℕ} (h₁ : HasEntireRep m₁ n)
    (h₂ : HasEntireRep m₂ n) : HasEntireRep (fun u => m₁ u + m₂ u) n := by
  obtain ⟨Φ₁, h₁⟩ := h₁
  obtain ⟨Φ₂, h₂⟩ := h₂
  exact ⟨_, h₁.add h₂⟩

theorem HasEntireRep.const_mul {m : ℝ → ℝ} {n : ℕ} (h : HasEntireRep m n) (c : ℝ) :
    HasEntireRep (fun u => c * m u) n := by
  obtain ⟨Φ, h⟩ := h
  exact ⟨_, h.const_mul c⟩

theorem HasEntireRep.congr {m m' : ℝ → ℝ} {n : ℕ} (h : HasEntireRep m n)
    (hmm : ∀ u, 1 ≤ u → m' u = m u) : HasEntireRep m' n := by
  obtain ⟨Φ, h⟩ := h
  exact ⟨_, h.congr hmm⟩

theorem HasEntireRep.finset_sum {ι : Type*} (s : Finset ι) {m : ι → ℝ → ℝ} {n : ℕ}
    (h : ∀ i ∈ s, HasEntireRep (m i) n) : HasEntireRep (fun u => ∑ i ∈ s, m i u) n := by
  classical
  choose Φ hΦ using h
  refine ⟨fun z => ∑ i ∈ s.attach, Φ i.1 i.2 z, ?_⟩
  have := EntireRep.finset_sum s.attach (m := fun i => m i.1) (Φ := fun i => Φ i.1 i.2)
    (fun i _ => hΦ i.1 i.2)
  refine this.congr fun u _ => ?_
  exact (Finset.sum_attach s (fun i => m i u)).symm

theorem HasEntireRep.finset_prod {ι : Type*} (s : Finset ι) {m : ι → ℝ → ℝ} {n : ι → ℕ}
    (h : ∀ i ∈ s, HasEntireRep (m i) (n i)) :
    HasEntireRep (fun u => ∏ i ∈ s, m i u) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, (EntireRep.const 1).congr fun u _ => by simp⟩
  | insert a s ha ih =>
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    exact h'.congr fun u _ => by rw [Finset.prod_insert ha]

end MellinAveraging.AiryExpansion

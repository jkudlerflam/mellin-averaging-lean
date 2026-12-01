import Mathlib

/-!
# Fourth derivative and even Taylor expansion (M7), (M8)

See `notes/plateau_lindeberg/PROOF.md`, (M7) and (M8).

* `norm_iteratedDeriv_four_le` (M7): an entire `φ` with `‖φ w - φ 0‖ ≤ 3 e^{4a‖w‖} M` has
  `‖φ⁗(r)‖ ≤ 144 e⁴ a⁴ e^{4a|r|} M` at real points `r` (Cauchy estimate on the circle
  `|w - r| = 1/a`).
* `even_taylor_bound` (M8): the even part `σ(ρ) = ½(φ(ρ) + φ(-ρ))` satisfies
  `|σ(ρ) - φ(0) - φ″(0)ρ²/2| ≤ 24 e⁴ a⁴ ρ⁴ e^{4a|ρ|} M` (mean value inequality for the Taylor
  polynomial of `σ` with moving base point).
-/

open Complex Metric

noncomputable section

namespace MellinAveraging.MatrixAnalysis

/-- **(M7) Cauchy estimate for the fourth derivative** at a real point. -/
theorem norm_iteratedDeriv_four_le {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {a M : ℝ} (ha : 0 < a)
    (hM : 0 ≤ M) (hb : ∀ w : ℂ, ‖φ w - φ 0‖ ≤ 3 * Real.exp (4 * (a * ‖w‖)) * M) (r : ℝ) :
    ‖iteratedDeriv 4 φ r‖ ≤ 144 * Real.exp 4 * a ^ 4 * Real.exp (4 * (a * |r|)) * M := by
  set ψ : ℂ → ℂ := fun w => -φ r + φ w with hψ
  have hψd : iteratedDeriv 4 ψ r = iteratedDeriv 4 φ r :=
    iteratedDeriv_const_add (by norm_num) _
  have hR : 0 < 1 / a := by positivity
  have hψdiff : Differentiable ℂ ψ := (differentiable_const _).add hφ
  have hdiff : DiffContOnCl ℂ ψ (ball (r : ℂ) (1 / a)) := hψdiff.diffContOnCl
  have hC : ∀ z ∈ sphere (r : ℂ) (1 / a),
      ‖ψ z‖ ≤ 6 * Real.exp 4 * Real.exp (4 * (a * |r|)) * M := by
    intro z hz
    have hz' : ‖z‖ ≤ |r| + 1 / a := by
      calc ‖z‖ = ‖(z - r) + r‖ := by ring_nf
        _ ≤ ‖z - r‖ + ‖(r : ℂ)‖ := norm_add_le _ _
        _ = 1 / a + |r| := by rw [mem_sphere_iff_norm.1 hz, Complex.norm_real, Real.norm_eq_abs]
        _ = |r| + 1 / a := add_comm _ _
    have he1 : Real.exp (4 * (a * ‖z‖)) ≤ Real.exp 4 * Real.exp (4 * (a * |r|)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have : a * ‖z‖ ≤ a * (|r| + 1 / a) := mul_le_mul_of_nonneg_left hz' ha.le
      have h2 : a * (|r| + 1 / a) = a * |r| + 1 := by field_simp
      nlinarith
    have he2 : Real.exp (4 * (a * ‖(r : ℂ)‖)) ≤ Real.exp 4 * Real.exp (4 * (a * |r|)) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by norm_num))
    have h1 := hb z
    have h2 := hb r
    have hEq : ψ z = (φ z - φ 0) - (φ r - φ 0) := by simp only [hψ]; ring
    calc ‖ψ z‖ = ‖(φ z - φ 0) - (φ r - φ 0)‖ := by rw [hEq]
      _ ≤ ‖φ z - φ 0‖ + ‖φ r - φ 0‖ := norm_sub_le _ _
      _ ≤ 3 * Real.exp (4 * (a * ‖z‖)) * M + 3 * Real.exp (4 * (a * ‖(r : ℂ)‖)) * M :=
        add_le_add h1 h2
      _ ≤ 3 * (Real.exp 4 * Real.exp (4 * (a * |r|))) * M +
          3 * (Real.exp 4 * Real.exp (4 * (a * |r|))) * M := by
        gcongr
      _ = 6 * Real.exp 4 * Real.exp (4 * (a * |r|)) * M := by ring
  have := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 4 hR hdiff hC
  rw [hψd] at this
  calc ‖iteratedDeriv 4 φ r‖ ≤ (Nat.factorial 4 : ℝ) *
        (6 * Real.exp 4 * Real.exp (4 * (a * |r|)) * M) / (1 / a) ^ 4 := this
    _ = 144 * Real.exp 4 * a ^ 4 * Real.exp (4 * (a * |r|)) * M := by
      rw [Nat.factorial]
      field_simp
      norm_num [Nat.factorial]
      ring

/-- Real derivatives of the iterated complex derivatives along the real axis. -/
theorem hasDerivAt_iteratedDeriv_ofReal {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (k : ℕ)
    (r : ℝ) :
    HasDerivAt (fun y : ℝ => iteratedDeriv k φ (y : ℂ)) (iteratedDeriv (k + 1) φ (r : ℂ)) r := by
  have hd : Differentiable ℂ (iteratedDeriv k φ) := hφ.contDiff.differentiable_iteratedDeriv' k
  rw [iteratedDeriv_succ]
  exact (hd (r : ℂ)).hasDerivAt.comp_ofReal

/-- The reflected version: `y ↦ φ⁽ᵏ⁾(-y)` has derivative `-φ⁽ᵏ⁺¹⁾(-r)`. -/
theorem hasDerivAt_iteratedDeriv_ofReal_neg {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (k : ℕ)
    (r : ℝ) :
    HasDerivAt (fun y : ℝ => iteratedDeriv k φ ((-y : ℝ) : ℂ))
      (-iteratedDeriv (k + 1) φ ((-r : ℝ) : ℂ)) r := by
  have h := (hasDerivAt_iteratedDeriv_ofReal hφ k (-r)).scomp r (hasDerivAt_neg r)
  simpa [Function.comp_def] using h

/-- **(M8) Even Taylor expansion** with the Cauchy bound (M7) on the fourth derivative. -/
theorem even_taylor_bound {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) {a M : ℝ} (ha : 0 < a)
    (hM : 0 ≤ M) (hb : ∀ w : ℂ, ‖φ w - φ 0‖ ≤ 3 * Real.exp (4 * (a * ‖w‖)) * M) (ρ : ℝ) :
    ‖(φ ρ + φ (-ρ)) / 2 - φ 0 - iteratedDeriv 2 φ 0 * (ρ : ℂ) ^ 2 / 2‖ ≤
      24 * Real.exp 4 * a ^ 4 * ρ ^ 4 * Real.exp (4 * (a * |ρ|)) * M := by
  -- `f k y = φ⁽ᵏ⁾(y)`, `s k` the even/odd parts (derivatives of `σ`)
  set f : ℕ → ℝ → ℂ := fun k y => iteratedDeriv k φ (y : ℂ) with hf
  set s : ℕ → ℝ → ℂ := fun k y => (f k y + (-1) ^ k * f k (-y)) / 2 with hs
  have hsd : ∀ k r, HasDerivAt (s k) (s (k + 1) r) r := by
    intro k r
    have h1 := hasDerivAt_iteratedDeriv_ofReal hφ k r
    have h2 := hasDerivAt_iteratedDeriv_ofReal_neg hφ k r
    have h := (h1.add (h2.const_mul ((-1 : ℂ) ^ k))).div_const 2
    convert h using 1
    simp only [hs, hf, pow_succ]
    ring
  -- the Taylor polynomial with moving base point
  set g : ℝ → ℂ := fun r => s 0 r + ((ρ - r : ℝ) : ℂ) * s 1 r +
    ((ρ - r : ℝ) : ℂ) ^ 2 / 2 * s 2 r + ((ρ - r : ℝ) : ℂ) ^ 3 / 6 * s 3 r with hg
  have hlin : ∀ r : ℝ, HasDerivAt (fun y : ℝ => ((ρ - y : ℝ) : ℂ)) (-1) r := by
    intro r
    have := ((hasDerivAt_id r).const_sub ρ).ofReal_comp
    simpa [Function.comp_def] using this
  have hgd : ∀ r, HasDerivAt g (((ρ - r : ℝ) : ℂ) ^ 3 / 6 * s 4 r) r := by
    intro r
    have h0 := hsd 0 r
    have h1 := (hlin r).mul (hsd 1 r)
    have h2 := (((hlin r).pow 2).div_const 2).mul (hsd 2 r)
    have h3 := (((hlin r).pow 3).div_const 6).mul (hsd 3 r)
    have h := ((h0.add h1).add h2).add h3
    convert h using 1
    simp only [Pi.pow_apply]
    push_cast
    ring
  -- the bound on the derivative on the segment
  have hbd : ∀ r ∈ Set.uIcc 0 ρ, ‖((ρ - r : ℝ) : ℂ) ^ 3 / 6 * s 4 r‖ ≤
      |ρ| ^ 3 / 6 * (144 * Real.exp 4 * a ^ 4 * Real.exp (4 * (a * |ρ|)) * M) := by
    intro r hr
    have hr1 : |r| ≤ |ρ| := by
      rcases Set.mem_uIcc.1 hr with h | h
      · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
      · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]
    have hr2 : |ρ - r| ≤ |ρ| := by
      rcases Set.mem_uIcc.1 hr with h | h
      · rw [abs_of_nonneg (by linarith [h.2]), abs_of_nonneg (h.1.trans h.2)]; linarith [h.1]
      · rw [abs_of_nonpos (by linarith [h.1]), abs_of_nonpos (h.1.trans h.2)]; linarith [h.2]
    set C := 144 * Real.exp 4 * a ^ 4 * Real.exp (4 * (a * |ρ|)) * M with hC
    have hCe : ∀ y : ℝ, |y| ≤ |ρ| → ‖f 4 y‖ ≤ C := by
      intro y hy
      refine (norm_iteratedDeriv_four_le hφ ha hM hb y).trans ?_
      rw [hC]
      gcongr
    have hs4 : ‖s 4 r‖ ≤ C := by
      have e1 := hCe r hr1
      have e2 := hCe (-r) (by rw [abs_neg]; exact hr1)
      simp only [hs]
      rw [norm_div, Complex.norm_ofNat]
      calc ‖f 4 r + (-1) ^ 4 * f 4 (-r)‖ / 2 ≤ (‖f 4 r‖ + ‖f 4 (-r)‖) / 2 := by
            gcongr
            refine (norm_add_le _ _).trans ?_
            simp
        _ ≤ (C + C) / 2 := by gcongr
        _ = C := by ring
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    gcongr
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hgd r).hasDerivWithinAt) hbd (convex_uIcc 0 ρ) Set.left_mem_uIcc
    Set.right_mem_uIcc
  -- identify `g ρ` and `g 0`
  have hgρ : g ρ = (φ ρ + φ (-ρ)) / 2 := by
    simp only [hg, hs, hf, sub_self, Complex.ofReal_zero, iteratedDeriv_zero, pow_zero, one_mul,
      Complex.ofReal_neg]
    ring
  have hg0 : g 0 = φ 0 + iteratedDeriv 2 φ 0 * (ρ : ℂ) ^ 2 / 2 := by
    simp only [hg, hs, hf, neg_zero, Complex.ofReal_zero, iteratedDeriv_zero, sub_zero]
    ring
  rw [hgρ, hg0, sub_zero, Real.norm_eq_abs] at hmv
  calc ‖(φ ρ + φ (-ρ)) / 2 - φ 0 - iteratedDeriv 2 φ 0 * (ρ : ℂ) ^ 2 / 2‖
      = ‖(φ ρ + φ (-ρ)) / 2 - (φ 0 + iteratedDeriv 2 φ 0 * (ρ : ℂ) ^ 2 / 2)‖ := by ring_nf
    _ ≤ |ρ| ^ 3 / 6 * (144 * Real.exp 4 * a ^ 4 * Real.exp (4 * (a * |ρ|)) * M) * |ρ| := hmv
    _ = 24 * Real.exp 4 * a ^ 4 * ρ ^ 4 * Real.exp (4 * (a * |ρ|)) * M := by
      have : |ρ| ^ 3 * |ρ| = ρ ^ 4 := by
        have h2 := sq_abs ρ
        calc |ρ| ^ 3 * |ρ| = (|ρ| ^ 2) ^ 2 := by ring
          _ = ρ ^ 4 := by rw [h2]; ring
      linear_combination (24 * Real.exp 4 * a ^ 4 * Real.exp (4 * (a * |ρ|)) * M) * this

end MellinAveraging.MatrixAnalysis

import MellinAveraging.HermiteBounds.Basic

/-!
# Decay of Hermite functions beyond the turning point

Let `a = √(2n+1)` be the turning point of the oscillator equation `ψ'' = (x² - a²) ψ`.
For `x ≥ a` the potential `Q = x² - a²` is nonnegative, and the decaying solution is controlled
by any phase `g` with `g' ≥ 0` nondecreasing and `g'² ≤ Q`:

* `h = y y' + g' y²` satisfies `h' = (y' + g' y)² + (Q - g'²) y² + g'' y² ≥ 0`, and `h → 0` at
  `+∞`, so `h ≤ 0` on `(a, ∞)`;
* hence `(y² e^{2g})' = 2 h e^{2g} ≤ 0`, i.e. `y² e^{2g}` is nonincreasing on `[a, ∞)`
  (`antitoneOn_sq_mul_exp`).

Instances (`a = √(2n+1)`, `x ≥ a`):
* `g = 0`: `ψ_n(x)² ≤ ψ_n(a)²` (`hermiteFun_sq_le_turning`);
* `g = (2/3) √(2a) (x-a)^{3/2}` (from `g'² = 2a(x-a) ≤ (x-a)(x+a)`):
  `|ψ_n(x)| ≤ |ψ_n(a)| exp(-(2/3) √(2a) (x-a)^{3/2})`, where `√(2a) = √2 (2n+1)^{1/4}`
  (`abs_hermiteFun_le_airy_decay`, `abs_hermiteFun_le_airy_decay_rpow`);
* `g = (x-a)²/2`: `|ψ_n(x)| ≤ |ψ_n(a)| exp(-(x-a)²/2)` (`abs_hermiteFun_le_gauss_decay`).
By parity the same holds for `x ≤ -a` with `x` replaced by `|x|`.
-/

open Real Set Filter Topology

noncomputable section

namespace MellinAveraging.HermiteBounds

open MellinAveraging.Hermite

/-- **Monotone decay beyond the turning point.** Let `y'' = (x² - a²) y`, and let `g` be a
phase on `[a, ∞)` with `g'' ≥ 0` and `g'² ≤ x² - a²` on `(a, ∞)`. If `y y' + g' y² → 0` at
`+∞`, then `y² e^{2g}` is nonincreasing on `[a, ∞)`. -/
theorem antitoneOn_sq_mul_exp {a : ℝ} {y y' g g' g'' : ℝ → ℝ}
    (hy : ∀ x, HasDerivAt y (y' x) x)
    (hy' : ∀ x, HasDerivAt y' ((x ^ 2 - a ^ 2) * y x) x)
    (hgc : ContinuousOn g (Ici a))
    (hg : ∀ x, a < x → HasDerivAt g (g' x) x)
    (hg' : ∀ x, a < x → HasDerivAt g' (g'' x) x)
    (hg''_nonneg : ∀ x, a < x → 0 ≤ g'' x)
    (hg'_sq : ∀ x, a < x → g' x ^ 2 ≤ x ^ 2 - a ^ 2)
    (hlim : Tendsto (fun x => y x * y' x + g' x * y x ^ 2) atTop (𝓝 0)) :
    AntitoneOn (fun x => y x ^ 2 * Real.exp (2 * g x)) (Ici a) := by
  set h : ℝ → ℝ := fun x => y x * y' x + g' x * y x ^ 2 with hh
  have hd : ∀ x, a < x → HasDerivAt h
      (y' x ^ 2 + (x ^ 2 - a ^ 2) * y x ^ 2 + g'' x * y x ^ 2 + 2 * g' x * y x * y' x) x := by
    intro x hx
    have := ((hy x).mul (hy' x)).add ((hg' x hx).mul ((hy x).pow 2))
    convert this using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat]; ring
  have hmono : MonotoneOn h (Ioi a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x =>
      y' x ^ 2 + (x ^ 2 - a ^ 2) * y x ^ 2 + g'' x * y x ^ 2 + 2 * g' x * y x * y' x)
      (convex_Ioi a) ?_ ?_ ?_
    · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioi] at hx; exact (hd x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have h1 := hg'_sq x hx
      have h2 := hg''_nonneg x hx
      nlinarith [sq_nonneg (y' x + g' x * y x), mul_nonneg h2 (sq_nonneg (y x)),
        mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (y x))]
  have hneg : ∀ x, a < x → h x ≤ 0 := by
    intro x hx
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop x] with z hz
    exact hmono hx (lt_of_lt_of_le hx hz) hz
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun x => (hy x).continuousAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => 2 * h x * Real.exp (2 * g x))
    (convex_Ici a) ?_ ?_ ?_
  · exact (hyc.pow 2).continuousOn.mul ((hgc.const_smul (2 : ℝ)).rexp)
  · intro x hx
    rw [interior_Ici] at hx
    have := ((hy x).pow 2).mul (((hg x hx).const_mul 2).exp)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [hh, Pi.pow_apply, Nat.cast_ofNat]; ring
  · intro x hx
    rw [interior_Ici] at hx
    have := hneg x hx
    have := Real.exp_pos (2 * g x)
    nlinarith

/-! ## Application to the Hermite functions -/

/-- The turning point `a_n = √(2n+1)`. -/
def turningPoint (n : ℕ) : ℝ := √(2 * (n : ℝ) + 1)

theorem turningPoint_nonneg (n : ℕ) : 0 ≤ turningPoint n := Real.sqrt_nonneg _

theorem turningPoint_sq (n : ℕ) : turningPoint n ^ 2 = 2 * (n : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

theorem hasDerivAt_hermiteFunDeriv' (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFunDeriv n) ((x ^ 2 - turningPoint n ^ 2) * hermiteFun n x) x := by
  rw [turningPoint_sq]
  convert hasDerivAt_hermiteFunDeriv n x using 2
  ring

/-- `x ψ_n(x)² → 0` at `+∞`. -/
theorem tendsto_mul_hermiteFun_sq (n : ℕ) :
    Tendsto (fun x => x * hermiteFun n x ^ 2) atTop (𝓝 0) := by
  refine (tendsto_pow_mul_hermiteFun_mul 1 n n).congr fun x => ?_
  ring

/-- `ψ_n²` is nonincreasing on `[√(2n+1), ∞)`. -/
theorem antitoneOn_hermiteFun_sq (n : ℕ) :
    AntitoneOn (fun x => hermiteFun n x ^ 2) (Ici (turningPoint n)) := by
  have := antitoneOn_sq_mul_exp (a := turningPoint n) (y := hermiteFun n)
    (y' := hermiteFunDeriv n) (g := fun _ => 0) (g' := fun _ => 0) (g'' := fun _ => 0)
    (hasDerivAt_hermiteFun n) (hasDerivAt_hermiteFunDeriv' n) continuousOn_const
    (fun x _ => hasDerivAt_const x 0) (fun x _ => hasDerivAt_const x 0) (fun _ _ => le_rfl)
    (fun x hx => by
      have h0 := turningPoint_nonneg n
      nlinarith)
    (by simpa using tendsto_hermiteFun_mul_deriv n)
  simpa using this

/-- **Beyond the turning point `|ψ_n|` decreases**: `ψ_n(x)² ≤ ψ_n(√(2n+1))²` for
`x ≥ √(2n+1)`. -/
theorem hermiteFun_sq_le_turning (n : ℕ) {x : ℝ} (hx : turningPoint n ≤ x) :
    hermiteFun n x ^ 2 ≤ hermiteFun n (turningPoint n) ^ 2 :=
  antitoneOn_hermiteFun_sq n (Set.mem_Ici.2 le_rfl) hx hx

/-- The same for `|x| ≥ √(2n+1)`, by parity. -/
theorem hermiteFun_sq_le_turning_abs (n : ℕ) {x : ℝ} (hx : turningPoint n ≤ |x|) :
    hermiteFun n x ^ 2 ≤ hermiteFun n (turningPoint n) ^ 2 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx; exact hermiteFun_sq_le_turning n hx
  · rw [abs_of_nonpos h] at hx
    rw [← hermiteFun_neg_sq]; exact hermiteFun_sq_le_turning n hx

/-! ### The Airy-type phase `g(x) = (2/3) √(2a) (x-a)^{3/2}` -/

/-- `airyPhase a x = (2/3) √(2a) (x - a) √(x - a)`, i.e. `(2/3) √(2a) (x-a)^{3/2}` for `x ≥ a`. -/
def airyPhase (a x : ℝ) : ℝ := 2 / 3 * √(2 * a) * ((x - a) * √(x - a))

theorem hasDerivAt_airyPhase {a x : ℝ} (hx : a < x) :
    HasDerivAt (airyPhase a) (√(2 * a) * √(x - a)) x := by
  have hpos : 0 < x - a := sub_pos.2 hx
  have hs : 0 < √(x - a) := Real.sqrt_pos.2 hpos
  have hsub : HasDerivAt (fun t => t - a) 1 x := (hasDerivAt_id x).sub_const a
  have hsq := hsub.sqrt hpos.ne'
  have := (hsub.mul hsq).const_mul (2 / 3 * √(2 * a))
  refine this.congr_deriv ?_
  field_simp
  rw [Real.sq_sqrt hpos.le]
  ring

theorem hasDerivAt_airyPhaseDeriv {a x : ℝ} (hx : a < x) :
    HasDerivAt (fun t => √(2 * a) * √(t - a)) (√(2 * a) * (1 / (2 * √(x - a)))) x := by
  have hpos : 0 < x - a := sub_pos.2 hx
  have := ((hasDerivAt_id x).sub_const a).sqrt hpos.ne'
  simpa using this.const_mul √(2 * a)

theorem continuous_airyPhase (a : ℝ) : Continuous (airyPhase a) := by
  unfold airyPhase; fun_prop

/-- `√(x - a) ψ_n(x)² → 0` at `+∞`. -/
theorem tendsto_sqrt_sub_mul_hermiteFun_sq (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun x => √(x - a) * hermiteFun n x ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_mul_hermiteFun_sq n)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (sq_nonneg _)]
  have h1 : √(x - a) ≤ x := by
    have hs := Real.sqrt_nonneg (x - a)
    by_cases hxa : x - a ≤ 0
    · rw [Real.sqrt_eq_zero'.2 hxa]; linarith
    · push Not at hxa
      have h2 := Real.sq_sqrt hxa.le
      nlinarith
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- **Airy-type decay**: for `x ≥ a = √(2n+1)`,
`ψ_n(x)² exp((4/3) √(2a) (x-a)^{3/2}) ≤ ψ_n(a)²`. -/
theorem hermiteFun_sq_mul_exp_airyPhase_le (n : ℕ) {x : ℝ} (hx : turningPoint n ≤ x) :
    hermiteFun n x ^ 2 * Real.exp (2 * airyPhase (turningPoint n) x) ≤
      hermiteFun n (turningPoint n) ^ 2 := by
  set a := turningPoint n with ha_def
  have ha : 0 ≤ a := turningPoint_nonneg n
  have hmono := antitoneOn_sq_mul_exp (a := a) (y := hermiteFun n) (y' := hermiteFunDeriv n)
    (g := airyPhase a) (g' := fun t => √(2 * a) * √(t - a))
    (g'' := fun t => √(2 * a) * (1 / (2 * √(t - a))))
    (hasDerivAt_hermiteFun n) (hasDerivAt_hermiteFunDeriv' n)
    (continuous_airyPhase a).continuousOn (fun x hx => hasDerivAt_airyPhase hx)
    (fun x hx => hasDerivAt_airyPhaseDeriv hx)
    (fun x hx => by positivity)
    (fun x hx => by
      have hxa : 0 ≤ x - a := by linarith
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hxa]
      nlinarith)
    (by
      have h1 := tendsto_hermiteFun_mul_deriv n
      have h2 := (tendsto_sqrt_sub_mul_hermiteFun_sq n a ha).const_mul √(2 * a)
      rw [mul_zero] at h2
      have := h1.add h2
      rw [add_zero] at this
      refine this.congr fun t => ?_
      ring)
  have h := hmono (Set.mem_Ici.2 le_rfl) hx hx
  simpa [airyPhase] using h

/-- **Airy-type decay beyond the turning point**: for `x ≥ a = √(2n+1)`,
`|ψ_n(x)| ≤ |ψ_n(a)| exp(-(2/3) √(2a) (x-a)^{3/2})`. -/
theorem abs_hermiteFun_le_airy_decay (n : ℕ) {x : ℝ} (hx : turningPoint n ≤ x) :
    |hermiteFun n x| ≤
      |hermiteFun n (turningPoint n)| * Real.exp (-airyPhase (turningPoint n) x) := by
  have h := hermiteFun_sq_mul_exp_airyPhase_le n hx
  set g := airyPhase (turningPoint n) x
  have he : Real.exp (2 * g) = Real.exp g ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he, ← mul_pow, ← sq_abs (hermiteFun n (turningPoint n))] at h
  have h' : |hermiteFun n x * Real.exp g| ≤ |hermiteFun n (turningPoint n)| :=
    abs_le_of_sq_le_sq h (abs_nonneg _)
  rw [abs_mul, abs_of_pos (Real.exp_pos g)] at h'
  rw [Real.exp_neg]
  rw [le_mul_inv_iff₀ (Real.exp_pos g)]
  exact h'

/-- The Airy phase in power form: `airyPhase a x = (2√2/3) a^{1/2} (x-a)^{3/2}` for `x ≥ a`. -/
theorem airyPhase_eq_rpow {a x : ℝ} (hx : a ≤ x) :
    airyPhase a x = 2 * √2 / 3 * a ^ (1 / 2 : ℝ) * (x - a) ^ (3 / 2 : ℝ) := by
  have hxa : 0 ≤ x - a := sub_nonneg.2 hx
  unfold airyPhase
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow a,
    Real.sqrt_eq_rpow (x - a), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add' hxa (by norm_num), Real.rpow_one]
  ring

/-- **Airy-type decay, power form**: for `x ≥ a = √(2n+1)`,
`|ψ_n(x)| ≤ |ψ_n(a)| exp(-(2√2/3) (2n+1)^{1/4} (x - a)^{3/2})`. -/
theorem abs_hermiteFun_le_airy_decay_rpow (n : ℕ) {x : ℝ} (hx : turningPoint n ≤ x) :
    |hermiteFun n x| ≤ |hermiteFun n (turningPoint n)| *
      Real.exp (-(2 * √2 / 3 * (2 * (n : ℝ) + 1) ^ (1 / 4 : ℝ) *
        (x - turningPoint n) ^ (3 / 2 : ℝ))) := by
  have h := abs_hermiteFun_le_airy_decay n hx
  rw [airyPhase_eq_rpow hx] at h
  have e : turningPoint n ^ (1 / 2 : ℝ) = (2 * (n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    rw [turningPoint, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [e] at h
  exact h

/-! ### Gaussian decay -/

/-- **Gaussian decay beyond the turning point**: for `x ≥ a = √(2n+1)`,
`|ψ_n(x)| ≤ |ψ_n(a)| exp(-(x-a)²/2)`. -/
theorem abs_hermiteFun_le_gauss_decay (n : ℕ) {x : ℝ} (hx : turningPoint n ≤ x) :
    |hermiteFun n x| ≤
      |hermiteFun n (turningPoint n)| * Real.exp (-((x - turningPoint n) ^ 2 / 2)) := by
  set a := turningPoint n with ha_def
  have ha : 0 ≤ a := turningPoint_nonneg n
  have hmono := antitoneOn_sq_mul_exp (a := a) (y := hermiteFun n) (y' := hermiteFunDeriv n)
    (g := fun t => (t - a) ^ 2 / 2) (g' := fun t => t - a) (g'' := fun _ => 1)
    (hasDerivAt_hermiteFun n) (hasDerivAt_hermiteFunDeriv' n)
    (by fun_prop)
    (fun x _ => by
      have h : HasDerivAt (fun t => (t - a) ^ 2) (2 * (x - a)) x := by
        refine (((hasDerivAt_id x).sub_const a).pow 2).congr_deriv ?_
        simp
      exact (h.div_const 2).congr_deriv (by ring))
    (fun x _ => (hasDerivAt_id x).sub_const a)
    (fun _ _ => zero_le_one)
    (fun x hx => by nlinarith)
    (by
      have h1 := tendsto_hermiteFun_mul_deriv n
      have h2 := tendsto_mul_hermiteFun_sq n
      have h3 := (tendsto_pow_mul_hermiteFun_mul 0 n n).const_mul a
      rw [mul_zero] at h3
      have := h1.add (h2.sub h3)
      rw [sub_zero, add_zero] at this
      refine this.congr fun t => ?_
      ring)
  have h := hmono (Set.mem_Ici.2 le_rfl) hx hx
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    mul_zero, Real.exp_zero, mul_one] at h
  set g := (x - a) ^ 2 / 2
  have he : Real.exp (2 * g) = Real.exp g ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he, ← mul_pow, ← sq_abs (hermiteFun n a)] at h
  have h' : |hermiteFun n x * Real.exp g| ≤ |hermiteFun n a| :=
    abs_le_of_sq_le_sq h (abs_nonneg _)
  rw [abs_mul, abs_of_pos (Real.exp_pos g)] at h'
  rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos g)]
  exact h'

end MellinAveraging.HermiteBounds

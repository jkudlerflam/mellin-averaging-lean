import MellinAveraging.AiryBounds.RightTail

/-!
# The Airy function on the negative axis

For `x = −r²`, `r ≥ 1`, set `A = Ai(−r²)`, `B = Ai'(−r²)`, so `dA/dr = −2r B`,
`dB/dr = 2r³ A`. The WKB amplitude `W = r A² + B²/r` (i.e. `√|x| Ai² + Ai'²/√|x|`) is an
adiabatic invariant: the corrected energy

  `leftEnergy r = r A² + B²/r − A B / (2 r³)`

has `d/dr leftEnergy = (3/2) A B / r⁴` (`hasDerivAt_leftEnergy`), and for `r ≥ 1`
`(3/4) W ≤ leftEnergy` and `(3/2) A B ≤ leftEnergy`. Hence `leftEnergy r · e^{1/(3r³)}` is
non-increasing on `[1, ∞)` (Gronwall), so `W ≤ (4/3) e^{1/3} leftEnergy 1 =: leftConst`.

Main results (for `x ≤ 0`):
* `sqrt_mul_Ai_sq_le_left`:  `√(1+|x|) Ai(x)² ≤ C`;
* `Ai'_sq_le_left`:           `Ai'(x)² ≤ C √(1+|x|)`;
* `abs_Ai_le_left`:           `|Ai x| ≤ C (1+|x|)^{−1/4}`;
* `abs_Ai'_le_left`:          `|Ai' x| ≤ C (1+|x|)^{1/4}`;
* `airyDensity_le_left`:      `Ai'(x)² − x Ai(x)² ≤ C √(1+|x|)`;
and on `x ≤ −1` the sharper `wkb_amplitude_le`: `√(−x) Ai² + Ai'²/√(−x) ≤ leftConst`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real

namespace MellinAveraging.AiryBounds

open MellinAveraging.Airy

/-! ### The corrected energy along `x = −r²` -/

/-- Corrected WKB energy `r A² + B²/r − A B/(2 r³)` with `A = Ai(−r²)`, `B = Ai'(−r²)`. -/
def leftEnergy (r : ℝ) : ℝ :=
  r * Ai (-r ^ 2) ^ 2 + Ai' (-r ^ 2) ^ 2 / r - Ai (-r ^ 2) * Ai' (-r ^ 2) / (2 * r ^ 3)

/-- Gronwall-weighted energy. -/
def leftEnergyAux (r : ℝ) : ℝ := leftEnergy r * Real.exp (1 / (3 * r ^ 3))

lemma hasDerivAt_Ai_neg_sq (r : ℝ) :
    HasDerivAt (fun r => Ai (-r ^ 2)) (-(2 * r) * Ai' (-r ^ 2)) r := by
  have h := (hasDerivAt_Ai (-r ^ 2)).comp r ((hasDerivAt_pow 2 r).fun_neg)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
  ring

lemma hasDerivAt_Ai'_neg_sq (r : ℝ) :
    HasDerivAt (fun r => Ai' (-r ^ 2)) (2 * r ^ 3 * Ai (-r ^ 2)) r := by
  have h := (hasDerivAt_Ai' (-r ^ 2)).comp r ((hasDerivAt_pow 2 r).fun_neg)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
  ring

lemma hasDerivAt_leftEnergy {r : ℝ} (hr : 0 < r) :
    HasDerivAt leftEnergy (3 / 2 * Ai (-r ^ 2) * Ai' (-r ^ 2) / r ^ 4) r := by
  have hA := hasDerivAt_Ai_neg_sq r
  have hB := hasDerivAt_Ai'_neg_sq r
  have hid := hasDerivAt_id' r
  have h3 := (hasDerivAt_pow 3 r).const_mul (2:ℝ)
  have h := ((hid.fun_mul (hA.fun_pow 2)).fun_add ((hB.fun_pow 2).fun_div hid hr.ne')).fun_sub
    ((hA.fun_mul hB).fun_div h3 (show (2:ℝ) * r ^ 3 ≠ 0 by positivity))
  unfold leftEnergy
  convert h using 1
  simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, pow_one]
  set A := Ai (-r ^ 2)
  set B := Ai' (-r ^ 2)
  field_simp
  ring

lemma hasDerivAt_exp_inv_cube {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => Real.exp (1 / (3 * r ^ 3)))
      (Real.exp (1 / (3 * r ^ 3)) * (-1 / r ^ 4)) r := by
  have h := ((hasDerivAt_const r (1:ℝ)).fun_div ((hasDerivAt_pow 3 r).const_mul (3:ℝ))
    (show (3:ℝ) * r ^ 3 ≠ 0 by positivity)).exp
  convert h using 1
  simp only [Nat.cast_ofNat, show (3:ℕ) - 1 = 2 from rfl]
  set E := Real.exp (1 / (3 * r ^ 3))
  field_simp
  ring

/-- For `r ≥ 1`: `(3/2) a b ≤ r a² + b²/r − a b/(2 r³)`. -/
lemma deriv_le_leftEnergy_form {r a b : ℝ} (hr : 1 ≤ r) :
    3 / 2 * a * b ≤ r * a ^ 2 + b ^ 2 / r - a * b / (2 * r ^ 3) := by
  have hr0 : 0 < r := by linarith
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr
  set k := 3 / 2 + 1 / (2 * r ^ 3) with hk
  have hk1 : 1 / (2 * r ^ 3) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hk2 : k ≤ 2 := by rw [hk]; linarith
  have hk0 : 0 ≤ k := by positivity
  have hid : r * a ^ 2 + b ^ 2 / r - a * b / (2 * r ^ 3) - 3 / 2 * a * b =
      ((r * a - k / 2 * b) ^ 2 + (1 - k ^ 2 / 4) * b ^ 2) / r := by
    rw [hk]; field_simp; ring
  have h0 : 0 ≤ ((r * a - k / 2 * b) ^ 2 + (1 - k ^ 2 / 4) * b ^ 2) / r := by
    apply div_nonneg _ hr0.le
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith) (sq_nonneg _))
  linarith

/-- For `r ≥ 1`: `(3/4)(r a² + b²/r) ≤ r a² + b²/r − a b/(2 r³)`. -/
lemma amplitude_le_leftEnergy_form {r a b : ℝ} (hr : 1 ≤ r) :
    3 / 4 * (r * a ^ 2 + b ^ 2 / r) ≤ r * a ^ 2 + b ^ 2 / r - a * b / (2 * r ^ 3) := by
  have hr0 : 0 < r := by linarith
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr
  set k := 2 / r ^ 3 with hk
  have hk2 : k ≤ 2 := by
    rw [hk, div_le_iff₀ (by positivity)]; linarith
  have hk0 : 0 ≤ k := by positivity
  have hid : r * a ^ 2 + b ^ 2 / r - a * b / (2 * r ^ 3) - 3 / 4 * (r * a ^ 2 + b ^ 2 / r) =
      ((r * a - k / 2 * b) ^ 2 + (1 - k ^ 2 / 4) * b ^ 2) / (4 * r) := by
    rw [hk]; field_simp; ring
  have h0 : 0 ≤ ((r * a - k / 2 * b) ^ 2 + (1 - k ^ 2 / 4) * b ^ 2) / (4 * r) := by
    apply div_nonneg _ (by positivity)
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith) (sq_nonneg _))
  linarith

lemma amplitude_le_leftEnergy {r : ℝ} (hr : 1 ≤ r) :
    3 / 4 * (r * Ai (-r ^ 2) ^ 2 + Ai' (-r ^ 2) ^ 2 / r) ≤ leftEnergy r :=
  amplitude_le_leftEnergy_form hr

lemma leftEnergy_nonneg {r : ℝ} (hr : 1 ≤ r) : 0 ≤ leftEnergy r := by
  have h := amplitude_le_leftEnergy hr
  have hr0 : 0 < r := by linarith
  have : 0 ≤ r * Ai (-r ^ 2) ^ 2 + Ai' (-r ^ 2) ^ 2 / r := by positivity
  linarith

lemma hasDerivAt_leftEnergyAux {r : ℝ} (hr : 0 < r) :
    HasDerivAt leftEnergyAux (Real.exp (1 / (3 * r ^ 3)) / r ^ 4 *
      (3 / 2 * Ai (-r ^ 2) * Ai' (-r ^ 2) - leftEnergy r)) r := by
  have h := (hasDerivAt_leftEnergy hr).mul (hasDerivAt_exp_inv_cube hr)
  show HasDerivAt (fun r => leftEnergy r * Real.exp (1 / (3 * r ^ 3))) _ r
  convert h using 1
  set E := Real.exp (1 / (3 * r ^ 3))
  field_simp
  ring

lemma antitoneOn_leftEnergyAux : AntitoneOn leftEnergyAux (Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun r hr => (hasDerivAt_leftEnergyAux
      (by linarith [mem_Ici.mp hr])).continuousAt.continuousWithinAt)
    (fun r hr => ?_) (fun r hr => ?_)
  · rw [interior_Ici] at hr
    exact (hasDerivAt_leftEnergyAux
      (by linarith [mem_Ioi.mp hr])).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hr
    have hr1 : 1 < r := mem_Ioi.mp hr
    rw [(hasDerivAt_leftEnergyAux (by linarith)).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    have := deriv_le_leftEnergy_form (a := Ai (-r ^ 2)) (b := Ai' (-r ^ 2)) hr1.le
    unfold leftEnergy
    linarith

/-- Gronwall: `leftEnergy r ≤ e^{1/3} leftEnergy 1` for `r ≥ 1`. -/
theorem leftEnergy_le {r : ℝ} (hr : 1 ≤ r) : leftEnergy r ≤ leftEnergy 1 * Real.exp (1 / 3) := by
  have h := antitoneOn_leftEnergyAux (Set.mem_Ici.mpr (le_refl (1:ℝ))) (Set.mem_Ici.mpr hr) hr
  unfold leftEnergyAux at h
  rw [show (1:ℝ) / (3 * 1 ^ 3) = 1 / 3 by norm_num] at h
  have he : 1 ≤ Real.exp (1 / (3 * r ^ 3)) := Real.one_le_exp (by positivity)
  have h0 := leftEnergy_nonneg hr
  nlinarith

/-! ### Bounds on `(−∞, −1]` -/

/-- The left-tail constant `(4/3) e^{1/3} leftEnergy 1`. -/
def leftConst : ℝ := 4 / 3 * Real.exp (1 / 3) * leftEnergy 1

lemma leftConst_nonneg : 0 ≤ leftConst := by
  unfold leftConst
  have := leftEnergy_nonneg (le_refl (1:ℝ))
  positivity

/-- **WKB amplitude bound**: `√(−x) Ai(x)² + Ai'(x)²/√(−x) ≤ leftConst` for `x ≤ −1`. -/
theorem wkb_amplitude_le {x : ℝ} (hx : x ≤ -1) :
    √(-x) * Ai x ^ 2 + Ai' x ^ 2 / √(-x) ≤ leftConst := by
  have hr : 1 ≤ √(-x) := Real.one_le_sqrt.mpr (by linarith)
  have hxr : -(√(-x)) ^ 2 = x := by rw [Real.sq_sqrt (by linarith)]; ring
  have h1 := amplitude_le_leftEnergy hr
  have h2 := leftEnergy_le hr
  rw [hxr] at h1
  unfold leftConst
  nlinarith [Real.exp_pos (1 / 3)]

theorem sqrt_mul_Ai_sq_le_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    √(-x) * Ai x ^ 2 ≤ leftConst := by
  have h := wkb_amplitude_le hx
  have : 0 ≤ Ai' x ^ 2 / √(-x) := by positivity
  linarith

theorem Ai'_sq_le_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    Ai' x ^ 2 ≤ leftConst * √(-x) := by
  have h := wkb_amplitude_le hx
  have hr : 0 < √(-x) := Real.sqrt_pos.mpr (by linarith)
  have h1 : Ai' x ^ 2 / √(-x) ≤ leftConst := by
    have : 0 ≤ √(-x) * Ai x ^ 2 := by positivity
    linarith
  rwa [div_le_iff₀ hr] at h1

/-- `Ai'(x)² − x Ai(x)² ≤ leftConst · √(−x)` for `x ≤ −1`. -/
theorem airyDensity_le_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    Ai' x ^ 2 - x * Ai x ^ 2 ≤ leftConst * √(-x) := by
  have h := wkb_amplitude_le hx
  have hr : 0 < √(-x) := Real.sqrt_pos.mpr (by linarith)
  have e : √(-x) * (√(-x) * Ai x ^ 2 + Ai' x ^ 2 / √(-x)) = Ai' x ^ 2 - x * Ai x ^ 2 := by
    have hs : √(-x) * √(-x) = -x := Real.mul_self_sqrt (by linarith)
    have : √(-x) * (√(-x) * Ai x ^ 2 + Ai' x ^ 2 / √(-x)) =
        (√(-x) * √(-x)) * Ai x ^ 2 + Ai' x ^ 2 * (√(-x) / √(-x)) := by ring
    rw [this, hs, div_self hr.ne']; ring
  rw [← e, mul_comm leftConst]
  exact mul_le_mul_of_nonneg_left h hr.le

/-! ### Bounds on `(−∞, 0]` -/

/-- `|Ai x| ≤ e^{4/3}/(2√π)` on `[−1, ∞)`. -/
lemma abs_Ai_le_of_neg_one_le {x : ℝ} (hx : -1 ≤ x) :
    |Ai x| ≤ Real.exp (4 / 3) / (2 * √π) := by
  refine (abs_Ai_le one_pos x).trans ?_
  rw [one_pow, one_mul, mul_one]
  gcongr
  linarith

/-- `|Ai' x| ≤ e^{4/3}(√π + 1)/(2π)` on `[−1, ∞)`. -/
lemma abs_Ai'_le_of_neg_one_le {x : ℝ} (hx : -1 ≤ x) :
    |Ai' x| ≤ Real.exp (4 / 3) * (√π + 1) / (2 * π) := by
  refine (abs_Ai'_le_exp one_pos x).trans ?_
  rw [one_pow, one_mul, mul_one, div_one]
  gcongr
  linarith

lemma sqrt_one_add_abs_le_sqrt_two {x : ℝ} (hx : -1 ≤ x) (hx0 : x ≤ 0) :
    √(1 + |x|) ≤ √2 := by
  apply Real.sqrt_le_sqrt
  rw [abs_of_nonpos hx0]; linarith

/-- **Left tail of `Ai`, squared form**: `√(1+|x|) Ai(x)² ≤ C` for `x ≤ 0`. -/
theorem sqrt_mul_Ai_sq_le_left :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≤ 0 → √(1 + |x|) * Ai x ^ 2 ≤ C := by
  set a₀ := Real.exp (4 / 3) / (2 * √π) with ha₀
  refine ⟨√2 * (leftConst + a₀ ^ 2), by have := leftConst_nonneg; positivity, fun x hx0 => ?_⟩
  have hL := leftConst_nonneg
  have h2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  rcases le_total x (-1) with hx | hx
  · have h := sqrt_mul_Ai_sq_le_of_le_neg_one hx
    have hs : √(1 + |x|) ≤ √2 * √(-x) := by
      rw [← Real.sqrt_mul (by norm_num), abs_of_nonpos hx0]
      apply Real.sqrt_le_sqrt; linarith
    calc √(1 + |x|) * Ai x ^ 2 ≤ (√2 * √(-x)) * Ai x ^ 2 := by gcongr
      _ = √2 * (√(-x) * Ai x ^ 2) := by ring
      _ ≤ √2 * (leftConst + a₀ ^ 2) := by gcongr; nlinarith [sq_nonneg a₀]
  · have h := abs_Ai_le_of_neg_one_le hx
    have hA : Ai x ^ 2 ≤ a₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc √(1 + |x|) * Ai x ^ 2 ≤ √2 * a₀ ^ 2 :=
          mul_le_mul (sqrt_one_add_abs_le_sqrt_two hx hx0) hA (sq_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ √2 * (leftConst + a₀ ^ 2) := by gcongr; linarith

/-- **Left tail of `Ai'`, squared form**: `Ai'(x)² ≤ C √(1+|x|)` for `x ≤ 0`. -/
theorem Ai'_sq_le_left :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≤ 0 → Ai' x ^ 2 ≤ C * √(1 + |x|) := by
  set b₀ := Real.exp (4 / 3) * (√π + 1) / (2 * π) with hb₀
  refine ⟨leftConst + b₀ ^ 2, by have := leftConst_nonneg; positivity, fun x hx0 => ?_⟩
  have hL := leftConst_nonneg
  have h1 : 1 ≤ √(1 + |x|) := Real.one_le_sqrt.mpr (by linarith [abs_nonneg x])
  rcases le_total x (-1) with hx | hx
  · have h := Ai'_sq_le_of_le_neg_one hx
    have hs : √(-x) ≤ √(1 + |x|) := by
      apply Real.sqrt_le_sqrt; rw [abs_of_nonpos hx0]; linarith
    calc Ai' x ^ 2 ≤ leftConst * √(-x) := h
      _ ≤ (leftConst + b₀ ^ 2) * √(1 + |x|) := by
          gcongr; nlinarith [sq_nonneg b₀]
  · have h := abs_Ai'_le_of_neg_one_le hx
    have hA : Ai' x ^ 2 ≤ b₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc Ai' x ^ 2 ≤ b₀ ^ 2 * 1 := by rw [mul_one]; exact hA
      _ ≤ (leftConst + b₀ ^ 2) * √(1 + |x|) := by
          gcongr; linarith

/-- **Airy density on the left**: `Ai'(x)² − x Ai(x)² ≤ C √(1+|x|)` for `x ≤ 0`. -/
theorem airyDensity_le_left :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≤ 0 → Ai' x ^ 2 - x * Ai x ^ 2 ≤ C * √(1 + |x|) := by
  obtain ⟨C₁, hC₁, h₁⟩ := sqrt_mul_Ai_sq_le_left
  obtain ⟨C₂, hC₂, h₂⟩ := Ai'_sq_le_left
  refine ⟨C₁ + C₂, by positivity, fun x hx0 => ?_⟩
  have hs : 0 < √(1 + |x|) := Real.sqrt_pos.mpr (by positivity)
  have hss : √(1 + |x|) * √(1 + |x|) = 1 + |x| := Real.mul_self_sqrt (by positivity)
  have ha := h₁ x hx0
  have hb := h₂ x hx0
  -- `|x| Ai² ≤ C₁ |x| / √(1+|x|) ≤ C₁ √(1+|x|)`
  have hc : -x * Ai x ^ 2 ≤ C₁ * √(1 + |x|) := by
    rw [← abs_of_nonpos hx0]
    have h3 : |x| * Ai x ^ 2 * √(1 + |x|) ≤ C₁ * √(1 + |x|) * √(1 + |x|) := by
      rw [mul_assoc C₁, hss]
      have : |x| * Ai x ^ 2 * √(1 + |x|) = |x| * (√(1 + |x|) * Ai x ^ 2) := by ring
      rw [this]
      calc |x| * (√(1 + |x|) * Ai x ^ 2) ≤ |x| * C₁ := by gcongr
        _ ≤ C₁ * (1 + |x|) := by nlinarith [abs_nonneg x]
    exact le_of_mul_le_mul_right h3 hs
  nlinarith

/-! ### `rpow` forms -/

/-- From `√y a² ≤ C` (`y ≥ 1`): `|a| ≤ √C · y^{−1/4}`. -/
lemma abs_le_of_sqrt_mul_sq_le {a y C : ℝ} (hy : 1 ≤ y) (h : √y * a ^ 2 ≤ C) :
    |a| ≤ √C * y ^ (-(1 / 4 : ℝ)) := by
  have hy0 : 0 < y := by linarith
  set t := y ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hy0 _
  have ht2 : t ^ 2 = √y := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]; norm_num
  rw [Real.rpow_neg hy0.le, ← ht]
  have key : |a| * t ≤ √C := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq ht0.le, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [ht2]; linarith
  rw [← div_eq_mul_inv, le_div_iff₀ ht0]
  exact key

/-- From `a² ≤ C √y` (`y ≥ 1`, `C ≥ 0`): `|a| ≤ √C · y^{1/4}`. -/
lemma abs_le_of_sq_le_mul_sqrt {a y C : ℝ} (hy : 1 ≤ y) (hC : 0 ≤ C) (h : a ^ 2 ≤ C * √y) :
    |a| ≤ √C * y ^ (1 / 4 : ℝ) := by
  have hy0 : 0 < y := by linarith
  set t := y ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hy0 _
  have ht2 : t ^ 2 = √y := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]; norm_num
  calc |a| = √(a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
    _ ≤ √(C * t ^ 2) := Real.sqrt_le_sqrt (by rw [ht2]; exact h)
    _ = √C * t := by rw [Real.sqrt_mul hC, Real.sqrt_sq ht0.le]

/-- **Left tail of `Ai`**: `|Ai x| ≤ C (1+|x|)^{−1/4}` for `x ≤ 0`. -/
theorem abs_Ai_le_left :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≤ 0 → |Ai x| ≤ C * (1 + |x|) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, _, h⟩ := sqrt_mul_Ai_sq_le_left
  exact ⟨√C, Real.sqrt_nonneg _, fun x hx =>
    abs_le_of_sqrt_mul_sq_le (by linarith [abs_nonneg x]) (h x hx)⟩

/-- **Left tail of `Ai'`**: `|Ai' x| ≤ C (1+|x|)^{1/4}` for `x ≤ 0`. -/
theorem abs_Ai'_le_left :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≤ 0 → |Ai' x| ≤ C * (1 + |x|) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := Ai'_sq_le_left
  exact ⟨√C, Real.sqrt_nonneg _, fun x hx =>
    abs_le_of_sq_le_mul_sqrt (by linarith [abs_nonneg x]) hC (h x hx)⟩

end MellinAveraging.AiryBounds

import MellinAveraging.Airy.Function

/-!
# The Airy kernel

The paper defines `K_Ai(x, y) = ∫_0^∞ Ai(x+t) Ai(y+t) dt`. We prove the closed forms

* `airyKernel_eq`:   `K(x, y) = (Ai x · Ai' y − Ai' x · Ai y) / (x − y)` for `x ≠ y`;
* `airyKernel_diag`: `K(x, x) = Ai'(x)² − x · Ai(x)²`.

Both follow from the Airy equation: `t ↦ Ai(x+t)Ai'(y+t) − Ai'(x+t)Ai(y+t)` has derivative
`(y − x) Ai(x+t) Ai(y+t)`, and `t ↦ Ai'(x+t)² − (x+t) Ai(x+t)²` has derivative `−Ai(x+t)²`;
both functions vanish at `t = +∞` by the exponential decay of `Ai`, `Ai'`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real

namespace MellinAveraging.Airy

/-- The Airy kernel `K(x, y) = ∫_0^∞ Ai(x+t) Ai(y+t) dt`. -/
def airyKernel (x y : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), Ai (x + t) * Ai (y + t)

lemma abs_Ai_add_le (a t : ℝ) :
    |Ai (a + t)| ≤ Real.exp (1 / 3 - a) / (2 * √π) * Real.exp (-t) := by
  have h := abs_Ai_le one_pos (a + t)
  simp only [one_pow, one_mul, mul_one] at h
  calc |Ai (a + t)| ≤ Real.exp (1 / 3 - (a + t)) / (2 * √π) := h
    _ = _ := by rw [show 1 / 3 - (a + t) = (1 / 3 - a) + (-t) by ring, Real.exp_add]; ring

lemma abs_Ai'_add_le : ∃ D : ℝ, ∀ a t : ℝ, |Ai' (a + t)| ≤ D * Real.exp (-a) * Real.exp (-t) := by
  obtain ⟨D, hD⟩ := abs_Ai'_le one_pos
  refine ⟨D, fun a t => ?_⟩
  have := hD (a + t)
  rw [mul_assoc, ← Real.exp_add]
  convert this using 3; ring

lemma integrableOn_Ioi_of_abs_le {f : ℝ → ℝ} (hf : Continuous f) {C b : ℝ} (hb : 0 < b)
    (h : ∀ t, 0 ≤ t → |f t| ≤ C * Real.exp (-b * t)) : IntegrableOn f (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hb).const_mul C)
    hf.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs]; exact h t (le_of_lt ht)

lemma integrableOn_Ai_mul_Ai (x y : ℝ) :
    IntegrableOn (fun t => Ai (x + t) * Ai (y + t)) (Ioi 0) := by
  refine integrableOn_Ioi_of_abs_le (by fun_prop) two_pos
    (C := Real.exp (1 / 3 - x) / (2 * √π) * (Real.exp (1 / 3 - y) / (2 * √π))) fun t _ => ?_
  rw [abs_mul]
  calc |Ai (x + t)| * |Ai (y + t)|
      ≤ (Real.exp (1 / 3 - x) / (2 * √π) * Real.exp (-t)) *
          (Real.exp (1 / 3 - y) / (2 * √π) * Real.exp (-t)) :=
        mul_le_mul (abs_Ai_add_le x t) (abs_Ai_add_le y t) (abs_nonneg _) (by positivity)
    _ = _ := by
        rw [show -2 * t = -t + -t by ring, Real.exp_add]; ring

lemma hasDerivAt_comp_add {f f' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u) (a t : ℝ) :
    HasDerivAt (fun t => f (a + t)) (f' (a + t)) t := by
  exact HasDerivAt.comp_const_add a t (hf (a + t))

/-- **Off-diagonal Airy kernel**: `K(x,y) = (Ai x Ai' y − Ai' x Ai y)/(x − y)`. -/
theorem airyKernel_eq {x y : ℝ} (hxy : x ≠ y) :
    airyKernel x y = (Ai x * Ai' y - Ai' x * Ai y) / (x - y) := by
  set W : ℝ → ℝ := fun t => Ai (x + t) * Ai' (y + t) - Ai' (x + t) * Ai (y + t) with hW_def
  set W' : ℝ → ℝ := fun t => (y - x) * (Ai (x + t) * Ai (y + t)) with hW'_def
  have hW : ∀ t, HasDerivAt W (W' t) t := by
    intro t
    have hx := hasDerivAt_comp_add hasDerivAt_Ai x t
    have hx' := hasDerivAt_comp_add hasDerivAt_Ai' x t
    have hy := hasDerivAt_comp_add hasDerivAt_Ai y t
    have hy' := hasDerivAt_comp_add hasDerivAt_Ai' y t
    convert (hx.mul hy').sub (hx'.mul hy) using 1
    simp only [W']; ring
  obtain ⟨D, hD⟩ := abs_Ai'_add_le
  have hWint : IntegrableOn W (Ioi 0) := by
    refine integrableOn_Ioi_of_abs_le (by fun_prop) two_pos
      (C := Real.exp (1 / 3 - x) / (2 * √π) * (|D| * Real.exp (-y)) +
        |D| * Real.exp (-x) * (Real.exp (1 / 3 - y) / (2 * √π))) fun t _ => ?_
    have e2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    have hDx : |Ai' (x + t)| ≤ |D| * Real.exp (-x) * Real.exp (-t) :=
      (hD x t).trans (by gcongr; exact le_abs_self D)
    have hDy : |Ai' (y + t)| ≤ |D| * Real.exp (-y) * Real.exp (-t) :=
      (hD y t).trans (by gcongr; exact le_abs_self D)
    calc |W t| ≤ |Ai (x + t)| * |Ai' (y + t)| + |Ai' (x + t)| * |Ai (y + t)| := by
          simp only [W]; rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ (Real.exp (1 / 3 - x) / (2 * √π) * Real.exp (-t)) *
            (|D| * Real.exp (-y) * Real.exp (-t)) +
          (|D| * Real.exp (-x) * Real.exp (-t)) *
            (Real.exp (1 / 3 - y) / (2 * √π) * Real.exp (-t)) := by
          gcongr
          · exact abs_Ai_add_le x t
          · exact abs_Ai_add_le y t
      _ = _ := by rw [e2]; ring
  have hW'int : IntegrableOn W' (Ioi 0) := (integrableOn_Ai_mul_Ai x y).const_mul (y - x)
  have hlim : Tendsto W atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t _ => hW t) hW'int hWint
  have hcont : Continuous W := by fun_prop
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
    (fun t _ => hW t) hW'int hlim
  simp only [W', integral_const_mul, W, add_zero] at key
  unfold airyKernel
  rw [eq_div_iff (sub_ne_zero.mpr hxy)]
  linarith

/-- **Diagonal Airy kernel** (the Airy density): `K(x,x) = Ai'(x)² − x Ai(x)²`. -/
theorem airyKernel_diag (x : ℝ) : airyKernel x x = Ai' x ^ 2 - x * Ai x ^ 2 := by
  set V : ℝ → ℝ := fun t => Ai' (x + t) ^ 2 - (x + t) * Ai (x + t) ^ 2 with hV_def
  set V' : ℝ → ℝ := fun t => -(Ai (x + t) * Ai (x + t)) with hV'_def
  have hV : ∀ t, HasDerivAt V (V' t) t := by
    intro t
    have hx := hasDerivAt_comp_add hasDerivAt_Ai x t
    have hx' := hasDerivAt_comp_add hasDerivAt_Ai' x t
    have hlin : HasDerivAt (fun t => x + t) 1 t := (hasDerivAt_id t).const_add x
    convert (hx'.pow 2).sub (hlin.mul (hx.pow 2)) using 1
    simp only [V', Pi.pow_apply]; ring
  obtain ⟨D, hD⟩ := abs_Ai'_add_le
  have hVint : IntegrableOn V (Ioi 0) := by
    set K := Real.exp (1 / 3 - x) / (2 * √π) with hK
    refine integrableOn_Ioi_of_abs_le (by fun_prop) one_pos
      (C := (D * Real.exp (-x)) ^ 2 + (|x| + 1) * K ^ 2) fun t ht => ?_
    have h1 : |Ai' (x + t)| ^ 2 ≤ (D * Real.exp (-x)) ^ 2 * Real.exp (-1 * t) := by
      have hD0 : 0 ≤ D * Real.exp (-x) := by
        have := (abs_nonneg _).trans (hD x t)
        exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
      calc |Ai' (x + t)| ^ 2 ≤ (D * Real.exp (-x) * Real.exp (-t)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hD x t) 2
        _ = (D * Real.exp (-x)) ^ 2 * (Real.exp (-t) * Real.exp (-t)) := by ring
        _ ≤ (D * Real.exp (-x)) ^ 2 * (Real.exp (-t) * 1) := by
            gcongr
            exact Real.exp_le_one_iff.mpr (by linarith)
        _ = _ := by ring_nf
    have h2 : |(x + t) * Ai (x + t) ^ 2| ≤ (|x| + 1) * K ^ 2 * Real.exp (-1 * t) := by
      have hxt : |x + t| ≤ (|x| + 1) * Real.exp t := by
        have e1 : 1 ≤ Real.exp t := Real.one_le_exp ht
        have e2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
        calc |x + t| ≤ |x| + |t| := abs_add_le _ _
          _ = |x| + t := by rw [abs_of_nonneg ht]
          _ ≤ |x| * Real.exp t + Real.exp t := by nlinarith [abs_nonneg x]
          _ = _ := by ring
      have hA : |Ai (x + t)| ^ 2 ≤ (K * Real.exp (-t)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_Ai_add_le x t) 2
      rw [abs_mul, abs_pow]
      calc |x + t| * |Ai (x + t)| ^ 2 ≤ ((|x| + 1) * Real.exp t) * (K * Real.exp (-t)) ^ 2 :=
            mul_le_mul hxt hA (by positivity) (by positivity)
        _ = (|x| + 1) * K ^ 2 * (Real.exp t * Real.exp (-t) * Real.exp (-t)) := by ring
        _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; ring_nf
    calc |V t| ≤ |Ai' (x + t) ^ 2| + |(x + t) * Ai (x + t) ^ 2| := abs_sub _ _
      _ = |Ai' (x + t)| ^ 2 + |(x + t) * Ai (x + t) ^ 2| := by rw [abs_pow]
      _ ≤ _ := by linarith
  have hV'int : IntegrableOn V' (Ioi 0) := (integrableOn_Ai_mul_Ai x x).neg
  have hlim : Tendsto V atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t _ => hV t) hV'int hVint
  have hcont : Continuous V := by fun_prop
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
    (fun t _ => hV t) hV'int hlim
  simp only [V', integral_neg, V, add_zero] at key
  unfold airyKernel
  linarith

end MellinAveraging.Airy

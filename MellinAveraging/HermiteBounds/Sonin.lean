import MellinAveraging.HermiteBounds.Basic

/-!
# The Sonin–Pólya energy of a Hermite function

`E_n(x) = ψ_n'(x)² + (2n+1-x²) ψ_n(x)²` satisfies `E_n' = -2x ψ_n²`, so it is nondecreasing on
`(-∞, 0]` and nonincreasing on `[0, ∞)`; in particular `E_n(x) ≤ E_n(0)` for all `x`
(`hermiteEnergy_le_zero`). Hence in the oscillatory region

  `(2n+1-x²) ψ_n(x)² ≤ E_n(0)`                             (`hermiteFun_sq_mul_le_energy`)

and `E_n(0)² ≤ 4(n+1)/π` (`hermiteEnergy_zero_sq_le`), i.e. `E_n(0) ≤ 2√((n+1)/π)`.
-/

open Real Set Filter Topology

noncomputable section

namespace MellinAveraging.HermiteBounds

open MellinAveraging.Hermite

/-- The Sonin–Pólya energy `E_n(x) = ψ_n'(x)² + (2n+1-x²) ψ_n(x)²`. -/
def hermiteEnergy (n : ℕ) (x : ℝ) : ℝ :=
  hermiteFunDeriv n x ^ 2 + (2 * (n : ℝ) + 1 - x ^ 2) * hermiteFun n x ^ 2

theorem hasDerivAt_hermiteEnergy (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteEnergy n) (-2 * x * hermiteFun n x ^ 2) x := by
  have h1 := (hasDerivAt_hermiteFunDeriv n x).pow 2
  have h2 := (((hasDerivAt_id x).pow 2).const_sub (2 * (n : ℝ) + 1)).mul
    ((hasDerivAt_hermiteFun n x).pow 2)
  have := h1.add h2
  convert this using 1
  · funext t; simp [hermiteEnergy]
  · simp only [id, Pi.pow_apply, Nat.cast_ofNat, hermiteFunDeriv]
    ring

theorem hermiteEnergy_le_zero (n : ℕ) (x : ℝ) : hermiteEnergy n x ≤ hermiteEnergy n 0 := by
  rcases le_total 0 x with hx | hx
  · have : AntitoneOn (hermiteEnergy n) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t _ => (hasDerivAt_hermiteEnergy n t).continuousAt.continuousWithinAt)
        (fun t _ => (hasDerivAt_hermiteEnergy n t).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Ici] at ht
      have : 0 ≤ t * hermiteFun n t ^ 2 := mul_nonneg (le_of_lt ht) (sq_nonneg _)
      linarith
    exact this (Set.mem_Ici.2 le_rfl) hx hx
  · have : MonotoneOn (hermiteEnergy n) (Iic 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
        (fun t _ => (hasDerivAt_hermiteEnergy n t).continuousAt.continuousWithinAt)
        (fun t _ => (hasDerivAt_hermiteEnergy n t).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Iic] at ht
      have : t * hermiteFun n t ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) (sq_nonneg _)
      linarith
    exact this hx (Set.mem_Iic.2 le_rfl) hx

/-- **Sonin bound**: `(2n+1-x²) ψ_n(x)² ≤ E_n(0)` for all `x`. -/
theorem hermiteFun_sq_mul_le_energy (n : ℕ) (x : ℝ) :
    (2 * (n : ℝ) + 1 - x ^ 2) * hermiteFun n x ^ 2 ≤ hermiteEnergy n 0 := by
  have := hermiteEnergy_le_zero n x
  unfold hermiteEnergy at this
  have := sq_nonneg (hermiteFunDeriv n x)
  unfold hermiteEnergy
  linarith

/-- `E_n(0)² ≤ 4(n+1)/π`. -/
theorem hermiteEnergy_zero_sq_le (n : ℕ) : π * hermiteEnergy n 0 ^ 2 ≤ 4 * ((n : ℝ) + 1) := by
  unfold hermiteEnergy
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  have huv := hermiteFun_zero_mul_deriv n
  have hpi := Real.pi_pos
  rcases mul_eq_zero.1 huv with hu | hv
  · rw [hu]
    have := hermiteFunDeriv_zero_pow_four_le n
    have e : (hermiteFunDeriv n 0 ^ 2 + (2 * (n : ℝ) + 1) * 0 ^ 2) ^ 2 =
        hermiteFunDeriv n 0 ^ 4 := by ring
    rw [e]; linarith
  · rw [hv]
    have h := hermiteFun_zero_pow_four_le n
    have e : ((0 : ℝ) ^ 2 + (2 * (n : ℝ) + 1) * hermiteFun n 0 ^ 2) ^ 2 =
        (2 * (n : ℝ) + 1) ^ 2 * hermiteFun n 0 ^ 4 := by ring
    rw [e]
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    -- `π (2n+1)² ψ⁴ ≤ (2n+1)²/(n+1) ≤ 4(n+1)`
    have h1 : π * ((2 * (n : ℝ) + 1) ^ 2 * hermiteFun n 0 ^ 4) * ((n : ℝ) + 1) ≤
        (2 * (n : ℝ) + 1) ^ 2 := by
      have : π * ((2 * (n : ℝ) + 1) ^ 2 * hermiteFun n 0 ^ 4) * ((n : ℝ) + 1) =
          (2 * (n : ℝ) + 1) ^ 2 * (π * ((n : ℝ) + 1) * hermiteFun n 0 ^ 4) := by ring
      rw [this]
      calc (2 * (n : ℝ) + 1) ^ 2 * (π * ((n : ℝ) + 1) * hermiteFun n 0 ^ 4)
          ≤ (2 * (n : ℝ) + 1) ^ 2 * 1 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = (2 * (n : ℝ) + 1) ^ 2 := mul_one _
    have h2 : (2 * (n : ℝ) + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) * ((n : ℝ) + 1) := by nlinarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact le_of_mul_le_mul_right (h1.trans h2) hpos

end MellinAveraging.HermiteBounds

import Mathlib

/-!
# Duhamel's formula for the exponential in a Banach algebra

(M1) of `notes/plateau_lindeberg/PROOF.md`: in a complete normed `ℝ`-algebra,
`e^Y - e^X = ∫₀¹ e^{(1-r)X} (Y - X) e^{rY} dr`
(fundamental theorem of calculus for `r ↦ e^{(1-r)X} e^{rY}`).

* `hasDerivAt_exp_duhamel`: `d/dr [e^{(1-r)X} e^{rY}] = e^{(1-r)X} (Y - X) e^{rY}`.
* `exp_sub_exp_eq_integral`: the integral identity.
* `norm_map_exp_sub_le`: for a continuous linear functional (e.g. the trace) `L`,
  `‖L(e^Y) - L(e^X)‖ ≤ C` as soon as `‖L(e^{(1-r)X} (Y - X) e^{rY})‖ ≤ C` on `[0, 1]`.
-/

open intervalIntegral

noncomputable section

namespace MellinAveraging.MatrixAnalysis

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The Duhamel integrand `r ↦ e^{(1-r)X} (Y - X) e^{rY}` is the derivative of
`r ↦ e^{(1-r)X} e^{rY}`. -/
theorem hasDerivAt_exp_duhamel (X Y : 𝔸) (r : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp ((1 - r) • X) * NormedSpace.exp (r • Y))
      (NormedSpace.exp ((1 - r) • X) * (Y - X) * NormedSpace.exp (r • Y)) r := by
  have h1 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((1 - r) • X))
      ((-1 : ℝ) • (NormedSpace.exp ((1 - r) • X) * X)) r := by
    have hX := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (1 - r)
    have hlin : HasDerivAt (fun r : ℝ => 1 - r) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
    exact hX.scomp r hlin
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y r
  convert h1.fun_mul h2 using 1
  rw [neg_one_smul, neg_mul, mul_sub, sub_mul, mul_assoc, mul_assoc]
  abel

theorem continuous_exp_duhamel (X Y : 𝔸) :
    Continuous fun r : ℝ =>
      NormedSpace.exp ((1 - r) • X) * (Y - X) * NormedSpace.exp (r • Y) := by
  have h1 : Continuous fun r : ℝ => NormedSpace.exp ((1 - r) • X) :=
    continuous_iff_continuousAt.2 fun r =>
      ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X (1 - r)).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt)
  have h2 : Continuous fun r : ℝ => NormedSpace.exp (r • Y) :=
    continuous_iff_continuousAt.2 fun r =>
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y r).continuousAt
  exact (h1.mul continuous_const).mul h2

/-- **Duhamel's formula**: `e^Y - e^X = ∫₀¹ e^{(1-r)X} (Y - X) e^{rY} dr`. -/
theorem exp_sub_exp_eq_integral (X Y : 𝔸) :
    NormedSpace.exp Y - NormedSpace.exp X =
      ∫ r in (0 : ℝ)..1,
        NormedSpace.exp ((1 - r) • X) * (Y - X) * NormedSpace.exp (r • Y) := by
  rw [integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_exp_duhamel X Y r)
    ((continuous_exp_duhamel X Y).intervalIntegrable 0 1)]
  simp only [sub_self, sub_zero, zero_smul, one_smul, NormedSpace.exp_zero, mul_one, one_mul]

/-- Duhamel bound through a continuous linear map: if `‖L(e^{(1-r)X} (Y - X) e^{rY})‖ ≤ C` for
`r ∈ [0, 1]`, then `‖L(e^Y) - L(e^X)‖ ≤ C`. -/
theorem norm_map_exp_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : 𝔸 →L[ℝ] F) (X Y : 𝔸) {C : ℝ}
    (hC : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖L (NormedSpace.exp ((1 - r) • X) * (Y - X) * NormedSpace.exp (r • Y))‖ ≤ C) :
    ‖L (NormedSpace.exp Y) - L (NormedSpace.exp X)‖ ≤ C := by
  rw [← map_sub, exp_sub_exp_eq_integral,
    ← L.intervalIntegral_comp_comm ((continuous_exp_duhamel X Y).intervalIntegrable 0 1)]
  have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C)
    (f := fun r => L (NormedSpace.exp ((1 - r) • X) * (Y - X) * NormedSpace.exp (r • Y)))
    (fun r hr => hC r (Set.Ioc_subset_Icc_self (by simpa using hr)))
  simpa using h

end MellinAveraging.MatrixAnalysis

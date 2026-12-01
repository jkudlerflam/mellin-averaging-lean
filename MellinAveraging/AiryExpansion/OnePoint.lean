import MellinAveraging.AiryExpansion.Entire
import MellinAveraging.Airy.Moments

/-!
# Genus expansion of the one-boundary Airy moment

Paper, eq:AiryDisk: `m_{\{1\}}(u) = ⟨Z_Ai(β; u)⟩ = u / (4 √π β^{3/2}) · exp(β³ / (3 u²))`
(`MellinAveraging.Airy.airyDisk_eq`). With `z = 1/u` this is `u · Φ(z)`, `Φ(z) = c e^{β³ z²/3}`,
`c = 1/(4 √π β^{3/2})`, an even entire function. Hence:

* `airyInputs_airyDisk`: the one-boundary moment satisfies `AiryInputs` with `n = 1`;
* `airyDisk_coeff_neg_one`: `f_{1,-1} = 1/(4 √π β^{3/2})` (the disk);
* `airyDisk_coeff_even`: `f_{1,2j} = 0` for all `j ≥ 0` (only powers `u^{1-2g}` occur); in
  particular `airyDisk_coeff_zero`: **no `u⁰` term** (the hypothesis `h₀` of
  `RankAverage.coeff_zero_connected_two`);
* `airyDisk_coeff_one`: `f_{1,1} = β^3/3 · 1/(4 √π β^{3/2})` (the disk with one handle).
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real Nat

namespace MellinAveraging.AiryExpansion

open MellinAveraging.Airy

/-- The disk constant `1 / (4 √π β^{3/2})`. -/
def diskConst (β : ℝ) : ℝ := 1 / (4 * √π * β ^ ((3 : ℝ) / 2))

/-- `Φ(z) = c e^{β³ z² / 3}`, so that `⟨Z_Ai(β; u)⟩ = u Φ(1/u)`. -/
def diskPhi (β : ℝ) (z : ℂ) : ℂ := (diskConst β : ℂ) * cexp ((β ^ 3 / 3 : ℝ) * z ^ 2)

theorem differentiable_diskPhi (β : ℝ) : Differentiable ℂ (diskPhi β) := by
  unfold diskPhi; fun_prop

theorem diskPhi_neg (β : ℝ) (z : ℂ) : diskPhi β (-z) = diskPhi β z := by
  simp [diskPhi]

/-- `⟨Z_Ai(β; u)⟩ = u · Φ(1/u)` for `u ≥ 1`. -/
theorem entireRep_airyDisk {β : ℝ} (hβ : 0 < β) : EntireRep (airyDisk β) 1 (diskPhi β) := by
  refine ⟨differentiable_diskPhi β, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  rw [airyDisk_eq hβ hu0]
  unfold diskPhi diskConst
  have e : ((β ^ 3 / 3 : ℝ) : ℂ) * ((u : ℂ)⁻¹) ^ 2 = ((β ^ 3 / (3 * u ^ 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [e, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- **The one-boundary genus expansion** (`AiryInputs` with `n = 1`). -/
theorem airyInputs_airyDisk {β : ℝ} (hβ : 0 < β) :
    AiryInputs (airyDisk β) 1 (expCoeff (diskPhi β) 1) :=
  (entireRep_airyDisk hβ).airyInputs

/-- `f_{1,-1}` is the disk amplitude `1 / (4 √π β^{3/2})`. -/
theorem airyDisk_coeff_neg_one (β : ℝ) : expCoeff (diskPhi β) 1 (-1) = diskConst β := by
  rw [expCoeff_of_le (by norm_num)]
  norm_num [tcoeff_zero, diskPhi]

/-- Only the powers `u^{1-2g}` occur: `f_{1,2j} = 0` for every `j ≥ 0`. -/
theorem airyDisk_coeff_even (β : ℝ) (j : ℕ) : expCoeff (diskPhi β) 1 (2 * j) = 0 := by
  rw [expCoeff_of_le (by omega), show ((2 * (j : ℤ)) + ((1 : ℕ) : ℤ)).toNat = 2 * j + 1 by omega,
    tcoeff_odd_eq_zero (diskPhi_neg β)]
  simp

/-- **No `u⁰` term** in the one-boundary expansion (the hypothesis `h₀`). -/
theorem airyDisk_coeff_zero (β : ℝ) : expCoeff (diskPhi β) 1 0 = 0 := by
  simpa using airyDisk_coeff_even β 0

theorem diskPhi_tcoeff_zero (β : ℝ) : tcoeff (diskPhi β) 0 = (diskConst β : ℂ) := by
  simp [tcoeff_zero, diskPhi]

theorem diskPhi_tcoeff_one (β : ℝ) : tcoeff (diskPhi β) 1 = 0 :=
  tcoeff_odd_eq_zero (diskPhi_neg β) 0

theorem diskPhi_tcoeff_two (β : ℝ) :
    tcoeff (diskPhi β) 2 = ((β ^ 3 / 3 * diskConst β : ℝ) : ℂ) := by
  set b : ℂ := ((β ^ 3 / 3 : ℝ) : ℂ) with hb
  set c : ℂ := (diskConst β : ℂ) with hc
  have hΦ : diskPhi β = fun y => c * cexp (b * y ^ 2) := rfl
  have hd : ∀ z, HasDerivAt (diskPhi β) (c * (cexp (b * z ^ 2) * (b * (2 * z)))) z := by
    intro z
    have h := (((hasDerivAt_pow 2 z).const_mul b).cexp).const_mul c
    rw [hΦ]
    convert h using 2
    norm_num
  have hd' : deriv (diskPhi β) = fun z => c * (cexp (b * z ^ 2) * (b * (2 * z))) :=
    funext fun z => (hd z).deriv
  have hdd : HasDerivAt (fun z => c * (cexp (b * z ^ 2) * (b * (2 * z)))) (c * (2 * b)) 0 := by
    have h1 := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul b).cexp
    have h2 := ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).const_mul b
    have h3 := (h1.mul h2).const_mul c
    convert h3 using 1
    · funext z; simp [id]
    · simp only [id, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Complex.exp_zero, one_mul, zero_add, mul_one]
      ring
  have h2 : iteratedDeriv 2 (diskPhi β) 0 = c * (2 * b) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd', hdd.deriv]
  rw [tcoeff, h2, Nat.factorial_two, hb, hc]
  push_cast
  ring

/-- `f_{1,1} = (β³/3) / (4 √π β^{3/2})`: the disk with one handle. -/
theorem airyDisk_coeff_one (β : ℝ) :
    expCoeff (diskPhi β) 1 1 = β ^ 3 / 3 * diskConst β := by
  rw [expCoeff_of_le (by norm_num), show ((1 : ℤ) + ((1 : ℕ) : ℤ)).toNat = 2 by norm_num,
    diskPhi_tcoeff_two, Complex.ofReal_re]

end MellinAveraging.AiryExpansion

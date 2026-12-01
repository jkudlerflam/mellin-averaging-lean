import MellinAveraging.Airy.Complex
import MellinAveraging.Airy.Cylinder

/-!
# The Airy one-boundary mean and form factor at complex temperature (eq:AiryDisk, eq:sffairy)

Levels `ξ_j = −x_j` measured inward from the edge, `w = (2/u)^{2/3}`, `Z_Ai(b; u) = Σ_j e^{−b w ξ_j}`.

* `airyZmean b u = ⟨Z_Ai(b; u)⟩ = ∫ dξ K(−ξ,−ξ) e^{−b w ξ}`;
  `airyZmean_eq_airyDiskMean` (eq:AiryDisk at `Re b > 0`):
  `⟨Z_Ai(b; u)⟩ = u / (4 √π b^{3/2}) · exp(b³/(3u²))` (principal branch).
* `airyPairMoment b₁ b₂ u = ⟨Z_Ai(b₁; u) Z_Ai(b₂; u)⟩` for the determinantal Airy process
  (one-point term + product of means − kernel-squared term), and
  `airySFF β T u = ⟨|Z_Ai(β + iT; u)|²⟩` (its value at `b₂ = conj b₁`).
* `airySFF_eq` (eq:sffairy): `⟨|Z_Ai(β+iT)|²⟩ = |⟨Z_Ai(β+iT)⟩|² + ⟨Z_Ai(2β)⟩ erf(u⁻¹ √(2β(β²+T²)))`.

These are exactly the hypotheses `hdisk`, `hsff` of `PlateauDefect.sff_eq_m2Formula`
(see `Airy/PlateauBridge.lean`).
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped Real ComplexConjugate

namespace MellinAveraging.Airy

/-- `⟨Z_Ai(b; u)⟩ = ∫ dξ K(−ξ,−ξ) e^{−b (2/u)^{2/3} ξ}`. -/
def airyZmean (b : ℂ) (u : ℝ) : ℂ :=
  ∫ ξ : ℝ, cexp (-(b * ((2 / u) ^ ((2 : ℝ) / 3) : ℝ)) * ξ) * (airyKernel (-ξ) (-ξ) : ℂ)

/-- The closed form of eq:AiryDisk (same expression as `PlateauDefect.airyDiskMean`). -/
def airyDiskMeanC (b : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) / (4 * (√π : ℂ) * b ^ ((3 / 2 : ℝ) : ℂ)) * Complex.exp (b ^ 3 / (3 * (u : ℂ) ^ 2))

lemma airyZmean_eq_integral (b : ℂ) (u : ℝ) :
    airyZmean b u = ∫ x : ℝ, cexp (b * ((2 / u) ^ ((2 : ℝ) / 3) : ℝ) * x) *
      (airyKernel x x : ℂ) := by
  unfold airyZmean
  rw [← integral_neg_eq_self]
  congr 1; funext x
  simp only [neg_neg, Complex.ofReal_neg, mul_neg, neg_mul]

lemma mul_ofReal_cpow {b : ℂ} (hb : b ≠ 0) {w : ℝ} (hw : 0 < w) (s : ℂ) :
    (b * (w : ℂ)) ^ s = b ^ s * (w : ℂ) ^ s := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hb hw'), log_mul_ofReal w hw b hb,
    cpow_def_of_ne_zero hb, cpow_def_of_ne_zero hw', ← Complex.exp_add,
    Complex.ofReal_log hw.le]
  congr 1; ring

lemma w_facts {u : ℝ} (hu : 0 < u) :
    0 < (2 / u) ^ ((2 : ℝ) / 3) ∧
      (2 / u) ^ ((2 : ℝ) / 3) * √((2 / u) ^ ((2 : ℝ) / 3)) = 2 / u ∧
      ((2 / u) ^ ((2 : ℝ) / 3)) ^ 3 = (2 / u) ^ 2 := by
  have h2u : 0 < 2 / u := by positivity
  have hw : 0 < (2 / u) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos h2u _
  refine ⟨hw, ?_, ?_⟩
  · have h1 : ((2 / u) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = 2 / u := by
      rw [← Real.rpow_mul h2u.le]; norm_num
    calc (2 / u) ^ ((2 : ℝ) / 3) * √((2 / u) ^ ((2 : ℝ) / 3))
        = ((2 / u) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hw, Real.rpow_one,
            Real.sqrt_eq_rpow]
      _ = 2 / u := h1
  · rw [← Real.rpow_mul_natCast h2u.le]; norm_num

/-- **eq:AiryDisk at complex temperature**: `⟨Z_Ai(b; u)⟩ = u/(4√π b^{3/2}) e^{b³/(3u²)}`. -/
theorem airyZmean_eq_airyDiskMean (b : ℂ) (u : ℝ) (hb : 0 < b.re) (hu : 0 < u) :
    airyZmean b u = airyDiskMeanC b u := by
  obtain ⟨hw, hww, hw3⟩ := w_facts hu
  set w : ℝ := (2 / u) ^ ((2 : ℝ) / 3) with hw_def
  have hτ : 0 < (b * (w : ℂ)).re := by
    rw [Complex.re_mul_ofReal]; positivity
  have hb0 := ne_zero_of_re_pos hb
  rw [airyZmean_eq_integral, ← hw_def, integral_cexp_mul_airyKernel_diag hτ,
    cpow_half_pi_div hτ, mul_ofReal_cpow hb0 hw]
  unfold airyDiskMeanC
  have hexp : (b * (w : ℂ)) ^ 3 / 12 = b ^ 3 / (3 * (u : ℂ) ^ 2) := by
    rw [mul_pow, ← Complex.ofReal_pow, hw3]
    have : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    push_cast
    field_simp
    ring
  rw [hexp]
  have hw12 : (w : ℂ) ^ (1 / 2 : ℂ) = ((√w : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hw.le]; push_cast; ring_nf
  have hb32 : b ^ ((3 / 2 : ℝ) : ℂ) = b ^ (1 / 2 : ℂ) * b := by
    rw [show ((3 / 2 : ℝ) : ℂ) = 1 / 2 + 1 by push_cast; norm_num, cpow_add _ _ hb0, cpow_one]
  rw [hw12, hb32]
  have hb12 : b ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; tauto
  have hu' : (u : ℂ) = 2 / ((w : ℂ) * ((√w : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, hww]; push_cast
    have : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    field_simp
  rw [hu']
  have hπ : (π : ℂ) = ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [hπ]
  have h1 : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : ((√w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hw).ne'
  have h3 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp
  ring

/-! ### The form factor -/

/-- `⟨Z_Ai(b₁; u) Z_Ai(b₂; u)⟩` for the determinantal Airy process (edge coordinate `x = −ξ`):
one-point term `∫ e^{(b₁+b₂) w x} K(x,x)`, plus the product of the means, minus
`∫∫ e^{w(b₁ x + b₂ y)} K(x,y)²`. -/
def airyPairMoment (b₁ b₂ : ℂ) (u : ℝ) : ℂ :=
  (∫ x : ℝ, cexp ((b₁ + b₂) * ((2 / u) ^ ((2 : ℝ) / 3) : ℝ) * x) * (airyKernel x x : ℂ)) +
    airyZmean b₁ u * airyZmean b₂ u -
    ∫ p : ℝ × ℝ, cexp (b₁ * ((2 / u) ^ ((2 : ℝ) / 3) : ℝ) * p.1 +
      b₂ * ((2 / u) ^ ((2 : ℝ) / 3) : ℝ) * p.2) * ((airyKernel p.1 p.2 ^ 2 : ℝ) : ℂ)

/-- The spectral form factor `⟨|Z_Ai(β + iT; u)|²⟩ = ⟨Z_Ai(β+iT) Z_Ai(β−iT)⟩`. -/
def airySFF (β T u : ℝ) : ℝ := (airyPairMoment ((β : ℂ) + T * I) ((β : ℂ) - T * I) u).re

lemma cpow_half_conj_pair {a b : ℝ} (ha : 0 < a) :
    ((π : ℂ) / ((a : ℂ) + b * I)) ^ (1 / 2 : ℂ) * ((π : ℂ) / ((a : ℂ) - b * I)) ^ (1 / 2 : ℂ) =
      ((π / √(a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  set z : ℂ := (π : ℂ) / ((a : ℂ) + b * I) with hz
  have hconj : (π : ℂ) / ((a : ℂ) - b * I) = conj z := by
    rw [hz, map_div₀, Complex.conj_ofReal, map_add, Complex.conj_ofReal, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have hτ : 0 < ((a : ℂ) + b * I).re := by simp [ha]
  have hzre : 0 < z.re := by
    rw [hz, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
    have hn : 0 < Complex.normSq ((a : ℂ) + b * I) :=
      Complex.normSq_pos.mpr (ne_zero_of_re_pos hτ)
    have hre : ((a : ℂ) + b * I).re = a := by simp
    rw [hre]
    positivity
  have hc : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [hconj, Complex.conj_cpow z _ (arg_ne_pi_of_re_pos hzre), hc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  congr 1
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _), hz, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_add_mul_I]

/-- **eq:sffairy**: `⟨|Z_Ai(β+iT)|²⟩ = |⟨Z_Ai(β+iT)⟩|² + ⟨Z_Ai(2β)⟩ erf(u⁻¹√(2β(β²+T²)))`. -/
theorem airySFF_eq {β : ℝ} (hβ : 0 < β) : ∀ T u : ℝ, 0 < u →
    airySFF β T u = ‖airyZmean ((β : ℂ) + (T : ℂ) * Complex.I) u‖ ^ 2 +
      (airyZmean ((2 * β : ℝ) : ℂ) u).re * erf (u⁻¹ * √(2 * β * (β ^ 2 + T ^ 2))) := by
  intro T u hu
  obtain ⟨hw, hww, hw3⟩ := w_facts hu
  set w : ℝ := (2 / u) ^ ((2 : ℝ) / 3) with hw_def
  set a : ℝ := β * w with ha_def
  set c : ℝ := T * w with hc_def
  have ha : 0 < a := mul_pos hβ hw
  set S : ℝ := 2 * a with hS_def
  set P : ℝ := a ^ 2 + c ^ 2 with hP_def
  have hS : 0 < S := by positivity
  have hP : 0 < P := by positivity
  -- the two means are complex conjugate
  have hconjZ : airyZmean ((β : ℂ) - T * I) u = conj (airyZmean ((β : ℂ) + T * I) u) := by
    unfold airyZmean
    rw [← integral_conj]
    congr 1; funext ξ
    rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    congr 2
    simp only [map_neg, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hprod : airyZmean ((β : ℂ) + T * I) u * airyZmean ((β : ℂ) - T * I) u =
      ((‖airyZmean ((β : ℂ) + T * I) u‖ ^ 2 : ℝ) : ℂ) := by
    rw [hconjZ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- the one-point term at `2β`
  have hDint : airyDisk (2 * β) u = ∫ x : ℝ, Real.exp (S * x) * airyKernel x x := by
    rw [airyDisk_eq_integral, ← hw_def]
    congr 1; funext x; congr 2; rw [hS_def, ha_def]; ring
  have hD : ∫ x : ℝ, cexp ((((β : ℂ) + T * I) + ((β : ℂ) - T * I)) * (w : ℂ) * x) *
      (airyKernel x x : ℂ) = ((airyDisk (2 * β) u : ℝ) : ℂ) := by
    rw [hDint, ← integral_complex_ofReal]
    congr 1; funext x
    push_cast
    congr 2
    rw [hS_def, ha_def]; push_cast; ring
  have hZ2 : airyZmean ((2 * β : ℝ) : ℂ) u = ((airyDisk (2 * β) u : ℝ) : ℂ) := by
    unfold airyZmean airyDisk
    rw [← hw_def, ← integral_complex_ofReal]
    congr 1; funext ξ
    push_cast
    ring_nf
  have hDclosed : airyDisk (2 * β) u =
      Real.exp (S ^ 3 / 12) / (2 * √π * S ^ ((3 : ℝ) / 2)) := by
    rw [hDint, integral_exp_mul_airyKernel_diag hS]
  -- the kernel-squared term
  have e1 : ((β : ℂ) + T * I) * (w : ℂ) = (a : ℂ) + (c : ℂ) * I := by
    rw [ha_def, hc_def]; push_cast; ring
  have e2 : ((β : ℂ) - T * I) * (w : ℂ) = (a : ℂ) - (c : ℂ) * I := by
    rw [ha_def, hc_def]; push_cast; ring
  have hre1 : 0 < ((a : ℂ) + (c : ℂ) * I).re := by simp [ha]
  have hre2 : 0 < ((a : ℂ) - (c : ℂ) * I).re := by simp [ha]
  have hK2 := integral_cexp_mul_airyKernel_sq hre1 hre2
  have hsum : (a : ℂ) + (c : ℂ) * I + ((a : ℂ) - (c : ℂ) * I) = (S : ℂ) := by
    rw [hS_def]; push_cast; ring
  have hmul : ((a : ℂ) + (c : ℂ) * I) * ((a : ℂ) - (c : ℂ) * I) = (P : ℂ) := by
    rw [hP_def]; push_cast; linear_combination (-(c : ℂ) ^ 2) * I_sq
  have hne1 : (a : ℂ) + (c : ℂ) * I ≠ 0 := ne_zero_of_re_pos hre1
  have hne2 : (a : ℂ) - (c : ℂ) * I ≠ 0 := ne_zero_of_re_pos hre2
  have hκ : 1 / (4 * ((a : ℂ) + (c : ℂ) * I)) + 1 / (4 * ((a : ℂ) - (c : ℂ) * I)) =
      ((S / (4 * P) : ℝ) : ℂ) := by
    have : 1 / (4 * ((a : ℂ) + (c : ℂ) * I)) + 1 / (4 * ((a : ℂ) - (c : ℂ) * I)) =
        ((a : ℂ) + (c : ℂ) * I + ((a : ℂ) - (c : ℂ) * I)) /
          (4 * (((a : ℂ) + (c : ℂ) * I) * ((a : ℂ) - (c : ℂ) * I))) := by
      field_simp; ring
    rw [this, hsum, hmul]; push_cast; ring
  have hcube : cexp (((a : ℂ) + (c : ℂ) * I) ^ 3 / 12) * cexp (((a : ℂ) - (c : ℂ) * I) ^ 3 / 12) =
      ((Real.exp ((S ^ 3 - 3 * S * P) / 12) : ℝ) : ℂ) := by
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    rw [hS_def, hP_def]; push_cast
    linear_combination ((a : ℂ) * (c : ℂ) ^ 2 / 2) * I_sq
  have hcpow := cpow_half_conj_pair (a := a) (b := c) ha
  have hJ : ∫ t in Ioi (0:ℝ), cexp (-(((a : ℂ) + (c : ℂ) * I + ((a : ℂ) - (c : ℂ) * I)) * t / 2) -
      (1 / (4 * ((a : ℂ) + (c : ℂ) * I)) + 1 / (4 * ((a : ℂ) - (c : ℂ) * I))) * t ^ 2) =
      ((∫ t in Ioi (0:ℝ), Real.exp (-(S * t / 2) - S / (4 * P) * t ^ 2) : ℝ) : ℂ) := by
    rw [hsum, hκ, ← integral_complex_ofReal]
    congr 1; funext t
    push_cast; ring_nf
  have hK2' : ∫ p : ℝ × ℝ, cexp (((a : ℂ) + (c : ℂ) * I) * p.1 + ((a : ℂ) - (c : ℂ) * I) * p.2) *
      ((airyKernel p.1 p.2 ^ 2 : ℝ) : ℂ) =
      ((2 / S * (Real.exp ((S ^ 3 - 3 * S * P) / 12) / (4 * π * √P)) *
        ∫ t in Ioi (0:ℝ), Real.exp (-(S * t / 2) - S / (4 * P) * t ^ 2) : ℝ) : ℂ) := by
    rw [hK2, hJ, hsum]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    calc 2 / (S : ℂ) *
          (((π : ℂ) / ((a : ℂ) + (c : ℂ) * I)) ^ (1 / 2 : ℂ) *
            cexp (((a : ℂ) + (c : ℂ) * I) ^ 3 / 12) / (2 * π)) *
          (((π : ℂ) / ((a : ℂ) - (c : ℂ) * I)) ^ (1 / 2 : ℂ) *
            cexp (((a : ℂ) - (c : ℂ) * I) ^ 3 / 12) / (2 * π)) *
          ((∫ t in Ioi (0:ℝ), Real.exp (-(S * t / 2) - S / (4 * P) * t ^ 2) : ℝ) : ℂ)
        = 2 / (S : ℂ) * ((((π : ℂ) / ((a : ℂ) + (c : ℂ) * I)) ^ (1 / 2 : ℂ) *
            ((π : ℂ) / ((a : ℂ) - (c : ℂ) * I)) ^ (1 / 2 : ℂ)) *
            (cexp (((a : ℂ) + (c : ℂ) * I) ^ 3 / 12) *
              cexp (((a : ℂ) - (c : ℂ) * I) ^ 3 / 12)) / (2 * π * (2 * π))) *
          ((∫ t in Ioi (0:ℝ), Real.exp (-(S * t / 2) - S / (4 * P) * t ^ 2) : ℝ) : ℂ) := by
          ring
      _ = _ := by
          rw [hcpow, hcube]
          have hsP : 0 < √P := Real.sqrt_pos.mpr hP
          have hP2 : a ^ 2 + c ^ 2 = P := rfl
          rw [hP2]
          generalize (∫ t in Ioi (0:ℝ), Real.exp (-(S * t / 2) - S / (4 * P) * t ^ 2)) = J
          push_cast
          have h1 : ((√P : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsP.ne'
          have h2 : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
          field_simp
          ring
  -- assemble
  have hpair : airyPairMoment ((β : ℂ) + T * I) ((β : ℂ) - T * I) u =
      ((airyDisk (2 * β) u + ‖airyZmean ((β : ℂ) + T * I) u‖ ^ 2 -
        2 / S * (Real.exp ((S ^ 3 - 3 * S * P) / 12) / (4 * π * √P)) *
          ∫ t in Ioi (0:ℝ), Real.exp (-(S * t / 2) - S / (4 * P) * t ^ 2) : ℝ) : ℂ) := by
    unfold airyPairMoment
    rw [← hw_def, hD, hprod, e1, e2, hK2']
    push_cast; ring
  unfold airySFF
  rw [hpair, Complex.ofReal_re, hZ2, Complex.ofReal_re]
  have hcyl := cyl_erf_identity hS hP
  rw [← hDclosed] at hcyl
  have harg : √(S * P) / 2 = u⁻¹ * √(2 * β * (β ^ 2 + T ^ 2)) := by
    have hsw : √w ^ 2 = w := Real.sq_sqrt hw.le
    have e : S * P = (2 * β * (β ^ 2 + T ^ 2)) * (w * √w) ^ 2 := by
      rw [hS_def, hP_def, ha_def, hc_def, show (w * √w) ^ 2 = w ^ 2 * √w ^ 2 by ring, hsw]
      ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hww]
    field_simp
  rw [harg] at hcyl
  linarith

end MellinAveraging.Airy

import MellinAveraging.Airy.SFF
import MellinAveraging.PlateauDefect

/-!
# Discharging `hdisk` and `hsff` of `PlateauDefect.sff_eq_m2Formula`

With `Zmean := airyZmean` (the Airy one-boundary mean `⟨Z_Ai(b; u)⟩`, from the Airy kernel) and
`sff := airySFF β` (the Airy form factor `⟨|Z_Ai(β + iT; u)|²⟩`, from the determinantal pair
moment), the two hypotheses of `PlateauDefect.sff_eq_m2Formula` hold:

* `plateau_hdisk` (eq:AiryDisk, `Re b > 0`);
* `plateau_hsff` (eq:sffairy, `β > 0`).

`airySFF_eq_m2Formula` then gives eq:E|Z|2 for the Airy ensemble with no hypotheses left.
-/

noncomputable section

namespace MellinAveraging.Airy

lemma erf_eq_plateauDefect_erf : erf = PlateauDefect.erf := rfl

lemma airyDiskMeanC_eq_plateauDefect : airyDiskMeanC = PlateauDefect.airyDiskMean := rfl

/-- **`hdisk`** of `PlateauDefect.sff_eq_m2Formula`, for `Zmean := airyZmean`. -/
theorem plateau_hdisk :
    ∀ (b : ℂ) (u : ℝ), 0 < b.re → 0 < u → airyZmean b u = PlateauDefect.airyDiskMean b u :=
  fun b u hb hu => airyZmean_eq_airyDiskMean b u hb hu

/-- **`hsff`** of `PlateauDefect.sff_eq_m2Formula`, for `Zmean := airyZmean`,
`sff := airySFF β`. -/
theorem plateau_hsff {β : ℝ} (hβ : 0 < β) :
    ∀ T u : ℝ, 0 < u → airySFF β T u =
      ‖airyZmean ((β : ℂ) + (T : ℂ) * Complex.I) u‖ ^ 2 +
        (airyZmean ((2 * β : ℝ) : ℂ) u).re *
          PlateauDefect.erf (u⁻¹ * √(2 * β * (β ^ 2 + T ^ 2))) :=
  airySFF_eq hβ

/-- eq:E|Z|2 for the Airy ensemble: `m_τ^{(2)}(u) = ⟨|Z_Ai(β + iτu; u)|²⟩ = m2Formula β τ u`. -/
theorem airySFF_eq_m2Formula {β τ u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    airySFF β (τ * u) u = PlateauDefect.m2Formula β τ u :=
  PlateauDefect.sff_eq_m2Formula hβ airyZmean plateau_hdisk (airySFF β) (plateau_hsff hβ) hu

end MellinAveraging.Airy

import MellinAveraging.Airy.Function
import MellinAveraging.Airy.Cosine
import MellinAveraging.Airy.SinRep
import MellinAveraging.Airy.Values
import MellinAveraging.Airy.Kernel
import MellinAveraging.Airy.Laplace
import MellinAveraging.Airy.Moments
import MellinAveraging.Airy.TwoPoint
import MellinAveraging.Airy.Cylinder
import MellinAveraging.Airy.Complex
import MellinAveraging.Airy.SFF

/-!
# Airy function and Airy-ensemble thermal moments (entry point)

* `Function`: definition of `Ai` (contour integral), ODE, smoothness, decay bounds.
* `Cosine`: agreement with the paper's definition `Ai(x) = (1/π) ∫_0^∞ cos(t³/3 + x t) dt`.
* `SinRep`: `Ai'(x) = −(1/π) ∫_0^∞ t sin(t³/3 + x t) dt` (improper).
* `Values`: `Ai(0) = 1/(3^{2/3} Γ(2/3))`, `Ai'(0) = −1/(3^{1/3} Γ(1/3))`.
* `Laplace`: `∫ e^{px} Ai = e^{p³/3}`, `∫ e^{βx} Ai² = e^{β³/12}/(2√(πβ))`.
* `Kernel`: the Airy kernel and its closed forms.
* `Moments`: `∫ e^{τx} K(x,x) dx = e^{τ³/12}/(2√π τ^{3/2})`; paper's eq:AiryDisk.
* `TwoPoint`: exact connected two-point moment and its `u → ∞` limit (double trumpet).
* `Cylinder`: Okounkov's erf form `⟨Z(β₁)Z(β₂)⟩_c = ⟨Z(β₁+β₂)⟩ erf(√((β₁+β₂)β₁β₂)/u)`.
* `Complex`: the Laplace/kernel identities at complex temperature `Re τ > 0`.
* `SFF`: eq:AiryDisk at complex `b` and eq:sffairy for `⟨|Z_Ai(β+iT)|²⟩`.
* (`PlateauBridge`, not imported here because it imports `PlateauDefect`: discharges `hdisk`,
  `hsff` of `PlateauDefect.sff_eq_m2Formula`.)
-/

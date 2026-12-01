import MellinAveraging.ThermalMoments.Partition
import MellinAveraging.ThermalMoments.Expansion
import MellinAveraging.ThermalMoments.Comparison
import MellinAveraging.ThermalMoments.UniformEdge
import MellinAveraging.ThermalMoments.GUEKernel
import MellinAveraging.ThermalMoments.GUEMoment
import MellinAveraging.ThermalMoments.EFBL
import MellinAveraging.ThermalMoments.TwoPoint
import MellinAveraging.ThermalMoments.Plateau

/-!
# App. A.1: from the edge-kernel limit to the thermal moments

* `Partition.lean`, `Expansion.lean`: `⟨∏_a Z(τ_a)⟩` of a determinantal (projection) ensemble is
  a finite sum over set partitions of correlation integrals `∫ ∏ e^{τ_b y_b} det[K(y_b,y_c)] dy`.
* `Comparison.lean`: replacing one kernel by another with a common envelope costs
  `k!·k·(ε + 4T)·Λ^k` (`ε` = kernel difference on a window, `T` = tails outside it).
* `UniformEdge.lean`: `\widehat K_r - K_Ai = O((4+S)^k r^{-2/3})` on `[-S,S]²`, `S + 3 ≤ r^δ`,
  from `Literature.OlverUniformEdge`.
* `GUEKernel.lean`: positivity/Cauchy–Schwarz, one-point Laplace bounds, tails, and the
  per-term estimate `corr_edge_sub_airy_le`.
* `GUEMoment.lean`: the GUE moment equals the kernel moment of `\widehat K_r`; eq:Amean for
  complex `β`.
* `EFBL.lean`: `GUEInputs.mean` for real `β_a > 0`; eq:momentbound at complex `β`.
* `TwoPoint.lean`: the kernel moment for two boundaries; the Airy one is `Airy.airyPairMoment`.
* `Plateau.lean`: `GUEInputs` for `|Z_L(β + iτu_L)|²` (§5), `cov` reduced to the far bound.
-/

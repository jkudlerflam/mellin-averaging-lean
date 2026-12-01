import MellinAveraging.TopGrav.Amplitudes
import MellinAveraging.AiryExpansion.GenusInput

/-!
# Literature black box: Airy moments = topological-gravity amplitudes (§2)

`WittenKontsevichAiry` — the Witten–Kontsevich theorem in the form the paper uses ("the connected
Airy moments reproduce the intersection-number amplitudes of topological gravity, at every fixed
genus and number of boundaries"), combined with Okounkov's identification of the Airy point
process correlators with the intersection-number generating functions.

Objects (all from the project, none redefined here):
* `AiryExpansion.airyMomentB β u = m_B(u)` (eq:mB) — the moment `⟨∏_a Z_Ai(β_a; u)⟩` of the Airy
  point process (determinantal with kernel `K_Ai`), written as a sum over set partitions of
  correlation integrals; `Z_Ai(β; u) = ∑_j e^{-β (2/u)^{2/3} ξ_j}`.
* `TopGrav.amplitude g u β = u^{2-2g-n} ∑_{|d|=3g-3+n} ⟨τ_d⟩_g ∏_i 2^{d_i} β_i^{d_i+1/2}/√π`
  (`TopGrav.amplitude_eq`), with `⟨τ_d⟩_g = TopGrav.intersectionNumber g d` **defined** by the DVV
  recursion; `TopGrav.disk`, `TopGrav.cylinder` for `(g,n) = (0,1), (0,2)`.

Since the moment `m_B` is the sum over set partitions of products of connected correlators, the
statement "every connected correlator has the asymptotic genus expansion `∑_g Z_{g,|b|}`" is
equivalent to the statement below for the full moment, which avoids defining cumulants.
-/

open MeasureTheory

noncomputable section

namespace MellinAveraging.Literature

/-- The amplitude `Z_{g,k}(β; u)` of genus `g` with `k` boundaries, including the unstable disk
`Z_{0,1} = u/(4√π β^{3/2})` and cylinder `Z_{0,2} = √(β₁β₂)/(2π(β₁+β₂))`. -/
def topGravAmp (g : ℕ) {k : ℕ} (u : ℝ) (β : Fin k → ℝ) : ℝ :=
  if g = 0 then
    if h1 : k = 1 then TopGrav.disk u (β ⟨0, by omega⟩)
    else if h2 : k = 2 then TopGrav.cylinder (β ⟨0, by omega⟩) (β ⟨1, by omega⟩)
    else TopGrav.amplitude 0 u β
  else TopGrav.amplitude g u β

/-- The inverse temperatures of the boundaries in a block `b`, relabelled by `Fin |b|`. -/
def restrictTemps {n : ℕ} (β : Fin n → ℝ) (b : Finset (Fin n)) : Fin b.card → ℝ :=
  fun i => β (b.equivFin.symm i).1

/-- **Witten–Kontsevich / Okounkov: Airy moments are topological-gravity amplitudes.**

Sources: E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys
Diff. Geom. 1 (1991) 243–310 (conjecture; DVV form: Dijkgraaf–Verlinde–Verlinde, Nucl. Phys. B348
(1991) 435–456); M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix
Airy function*, Comm. Math. Phys. 147 (1992) 1–23 (proof: the `ψ`-class numbers satisfy KdV,
hence DVV, hence equal `TopGrav.intersectionNumber`, cf. `WittenKontsevich.dvv_unique`);
A. Okounkov, *Generating functions for intersection numbers on moduli spaces of curves*, IMRN
2002, no. 18, 933–957 (the `n`-point functions of the Airy point process are the generating
functions of these numbers). The gluing dictionary `Z_{g,n} = ∫ ∏ b_i db_i Z_tr(β_i,b_i)
Ṽ_{g,n}(b)` is Saad–Shenker–Stanford's (arXiv:1903.11115) Airy limit.

**Statement.** For `n ≥ 1` boundaries at inverse temperatures `β_a > 0`, as `u = e^{S₀} → ∞`,
`m_B(u) = ∑_{π partition of B} ∏_{b ∈ π} ∑_{g ≤ G} Z_{g,|b|}(β_b; u) + O(u^{-N})`, `G = N + n`
(any `G ≥ N + n` is equivalent, the omitted genera being `O(u^{-N})`). Equivalently, every
connected Airy correlator has the genus expansion `∑_g Z_{g,|b|}`.

**Conservative choices.** Asymptotic (not convergent) form, for large `u` only, positive real
temperatures only. The translation of Okounkov's variables to the paper's (`τ = β(2/u)^{2/3}`,
weights `2^d β^{d+1/2}/√π`) is ours; it is confirmed in the project for one boundary, genera
`0–4` (`WittenKontsevich.airyDisk_term_eq_amplitude`), and two boundaries, genera `0–3`
(`WittenKontsevich.airyCylinder_term_eq_amplitude`, `cylCoeff_zero_eq_cylinder`).

Not used as a hypothesis by any proof in the project: the Mellin theorems need only the
existence of the expansion (`AiryExpansion.AiryGenusExpansion` / `AiryInputs`); this black box is
what identifies its coefficients with the gravitational amplitudes. -/
def WittenKontsevichAiry : Prop :=
  ∀ (n : ℕ) (β : Fin n → ℝ), 1 ≤ n → (∀ a, 0 < β a) → ∀ N : ℕ, ∃ C U : ℝ, ∀ u : ℝ, U ≤ u →
    |AiryExpansion.airyMomentB β u -
        ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
          ∏ b ∈ π.parts, ∑ g ∈ Finset.range (N + n + 1), topGravAmp g u (restrictTemps β b)|
      ≤ C * u ^ (-(N : ℝ))

/-- Sanity check of the unstable conventions: one boundary at genus `0` is the disk. -/
theorem topGravAmp_disk (u β : ℝ) : topGravAmp 0 u (fun _ : Fin 1 => β) = TopGrav.disk u β := by
  simp [topGravAmp]

end MellinAveraging.Literature

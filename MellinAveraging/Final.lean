import MellinAveraging.Main
import MellinAveraging.Cumulants
import MellinAveraging.Minors.GUEFarFinal
import MellinAveraging.ThermalMoments.All
import MellinAveraging.PlateauDefect3
import MellinAveraging.ZeroMode3
import MellinAveraging.Literature.Basic
import MellinAveraging.Literature.NumberTheory
import MellinAveraging.Literature.RandomMatrix
import MellinAveraging.Literature.SpecialFunctions
import MellinAveraging.Literature.TopologicalGravity
import MellinAveraging.Symmetrize
import MellinAveraging.PlateauLindeberg.ZeroModePlateau
import MellinAveraging.TridiagDE.Final
import MellinAveraging.I4.GrowthDESecond
import MellinAveraging.BandWhite.DECov
import MellinAveraging.BandWhite.Compose

/-!
# End-to-end statements

The main results with every proved input discharged. The remaining hypotheses are:
* **published** theorems, stated as `Prop`s in `Literature`/`AiryExpansion` and cited, not proved
  here;
* the **modelling** hypothesis that the observed spectra are the nested corners of one GUE array
  (`Minors.CornerPairLaw` for every pair of corners).

They also take the parameters of the statement (temperatures, the smoothing profile, `η`, `K`, …)
and the measurable eigenvalue maps `ev L` of the corners.

* §3: `typical_array_mellin_poles_final`, `cgn_topGrav_final`.
* §5: `typical_array_airy_plateau_poles_final`.
* §4.3: `prime_phase_and_zero_mode_final`.

The main versions take the cited Weyl integration formula `Literature.WeylGUEEigenvalueDensity`.
The `*_of_law` versions take instead the exact eigenvalue law of each corner
(`hlaw : P.map (ev L) = gueEigLaw L`). The reduction (`Symmetrize`) uses the fact that all the
observables are symmetric in the eigenvalues: relabel the eigenvalues of each corner by an
independent uniform permutation on an enlarged space. There the law is exactly `gueEigLaw`, by
Weyl and the diagonal case of `CornerPairLaw`, and the almost-sure conclusions descend to the
original array.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace MellinAveraging.Final

/-- **§3, Mellin poles of the thermal products of a typical GUE array.** For almost every array,
the Mellin transform of the staircase of `F_{B,L} = ∏_{a∈B} Z_L(β_a)` has poles at `s = k ≥ -n`
with `-Res = f_{B,k}`, the coefficients of the Airy genus expansion, to every order.

Hypotheses:
* `hGen : AiryExpansion.AiryGenusExpansion` — **published** (genus expansion of the Airy-kernel
  thermal moments);
* `hO : Literature.OlverUniformEdge` — **published** (Olver's uniform edge asymptotics of the
  Hermite functions; gives the mean, eq:Amean);
* `hJN : Literature.JohanssonNordenstamGUEMinors` — **published** (Johansson–Nordenstam: the
  GUE-minor process is determinantal with the minor kernel; gives the far-separation covariance,
  eq:cov);
* `hlaw` — **published** (Weyl integration formula: each corner has the GUE eigenvalue law),
  stated for the corners of the array;
* `hpair : CornerPairLaw` for every pair of corners — **modelling** (the spectra are the nested
  corners of one GUE array);
* `ev`, `hev` — the measurable eigenvalue maps of the corners (data);
* `β`, `hβ`, `hφ`, `hη`, `hη6` — parameters (temperatures `β_a > 0`, smoothing profile, mesh
  exponent `0 < η < log 2 / 6`). -/
theorem typical_array_mellin_poles_final_of_law (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge) (hJN : Literature.JohanssonNordenstamGUEMinors)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) :
    ∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f ∧
      ∃ p : ℕ, ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -p → s.re < -n →
          mellinOne (staircase fun L => (gueThermalProduct ev β ω L : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) :=
  typical_array_mellin_poles_paper ev hev hlaw β hβ hGen hO hφ hη hη6
    (Minors.hfar_gueThermalProduct_of_JN hJN ev hev hlaw hpair β hβ)

/-- **§3, eq:Cgn with the topological-gravity amplitudes.** For almost every GUE array, any
Mellin poles `g_B` of the observed staircase transforms of `F_B` (`B ⊆ [n]` nonempty) give, for
every genus `γ` with `2γ + n - 2 ≤ K` and every `S₀`,
`residueCombination g (2γ+n-2) = e^{(2γ+n-2)S₀} Z_{γ,n}(β; e^{S₀})`, and
`residueCombination g k = 0` at the other `-n ≤ k ≤ K`.

Hypotheses:
* `hGen : AiryExpansion.AiryGenusExpansion` — **published**;
* `hO : Literature.OlverUniformEdge` — **published**;
* `hWK : Literature.WittenKontsevichAiry` — **published** (Witten–Kontsevich/Okounkov: the Airy
  moments are topological-gravity amplitudes);
* `hJN : Literature.JohanssonNordenstamGUEMinors` — **published**;
* `hlaw` — **published** (Weyl integration formula), stated for the corners of the array;
* `hpair : CornerPairLaw` — **modelling** (nested corners of one GUE array);
* `ev`, `hev` — data; `n`, `hn`, `β`, `hβ`, `hφ`, `hη`, `hη6`, `K` — parameters. -/
theorem cgn_topGrav_final_of_law (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge) (hWK : Literature.WittenKontsevichAiry)
    (hJN : Literature.JohanssonNordenstamGUEMinors)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (hn : 0 < n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) (K : ℕ) :
    ∀ᵐ ω ∂P, ∀ g : Finset (Fin n) → ℤ → ℂ,
      (∀ B : Finset (Fin n), B.Nonempty →
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (Literature.restrictTemps β B) ω L : ℂ))) B.card (K + n) (g B)) →
      (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≤ K → ∀ S₀ : ℝ,
        residueCombination g (K + n) (2 * γ + n - 2) =
          ((Real.exp ((2 * (γ : ℝ) + n - 2) * S₀) *
            Literature.topGravAmp γ (Real.exp S₀) β : ℝ) : ℂ)) ∧
      (∀ k ∈ Icc (-(n : ℤ)) K, (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≠ k) →
        residueCombination g (K + n) k = 0) :=
  cgn_topGrav_paper ev hev hlaw hn β hβ hGen hO hWK hφ hη hη6
    (fun B _ => Minors.hfar_gueThermalProduct_of_JN hJN ev hev hlaw hpair
      (Literature.restrictTemps β B) (fun _ => hβ _)) K

/-- **§5, late-time Mellin residues of one frozen GUE array.** For almost every array, the
Mellin transform of the staircase of the form factor `|Z_L(β + iτu_L)|²` (`plateauF2`) has poles
at `s = k ≥ -1` with `-Res = plateauLaurent β τ k`, to every order.

Hypotheses:
* `hO : Literature.OlverUniformEdge` — **published**;
* `hJN : Literature.JohanssonNordenstamGUEMinors` — **published**;
* `hlaw` — **published** (Weyl integration formula), stated for the corners of the array;
* `hpair : CornerPairLaw` — **modelling** (nested corners of one GUE array);
* `ev`, `hev` — data; `β`, `hβ`, `τ`, `hτ`, `hφ`, `hη`, `hη6` — parameters. -/
theorem typical_array_airy_plateau_poles_final_of_law (hO : Literature.OlverUniformEdge)
    (hJN : Literature.JohanssonNordenstamGUEMinors)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, μ.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw μ h (ev L') (ev L))
    {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) :
    ∃ P : ℕ, ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -1 →
        mellinOne (staircase fun L => (ThermalMoments.plateauF2 β τ ev ω L : ℂ)) s =
          -∑ k ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) *
            (-∑ j ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ j : ℂ) / (s - j)
              + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(PlateauDefect.plateauLaurent β τ k : ℂ))) :=
  PlateauDefect.typical_array_airy_plateau_poles_of_far hO ev hev hlaw hβ hτ hφ hη hη6
    (Minors.hfar_normSq_cZ_of_JN_law hJN ev hev hlaw hpair hβ (ThermalMoments.plateauTemp β τ)
      (ThermalMoments.plateauTemp_re β τ))

/-- **§3 (final), Mellin poles of the thermal products of a typical GUE array.**

Hypotheses:
* `hGen : AiryExpansion.AiryGenusExpansion` — **published** (genus expansion of the Airy-kernel
  thermal moments);
* `hO : Literature.OlverUniformEdge` — **published** (Olver's uniform edge asymptotics);
* `hJN : Literature.JohanssonNordenstamGUEMinors` — **published** (Johansson–Nordenstam);
* `hW : Literature.WeylGUEEigenvalueDensity` — **published** (Weyl integration formula);
* `hpair : CornerPairLaw` for every pair of corners — **modelling** (the spectra are the nested
  corners of one GUE array);
* `ev`, `hev` — the measurable eigenvalue maps of the corners (data);
* `β`, `hβ`, `hφ`, `hη`, `hη6` — parameters. -/
theorem typical_array_mellin_poles_final (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge) (hJN : Literature.JohanssonNordenstamGUEMinors)
    (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) :
    ∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f ∧
      ∃ p : ℕ, ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -p → s.re < -n →
          mellinOne (staircase fun L => (gueThermalProduct ev β ω L : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  obtain ⟨f, hf, p, hae⟩ := typical_array_mellin_poles_paper (Symmetrize.symEv ev)
    (Symmetrize.measurable_symEv hev) (Symmetrize.map_symEv_eq_gueEigLaw hW hev hpair) β hβ hGen
    hO hφ hη hη6 (Symmetrize.hfar_symEv_gueThermalProduct hJN hW ev hev hpair β hβ)
  refine ⟨f, hf, p, Symmetrize.ae_of_ae_ext ?_⟩
  simpa only [Symmetrize.gueThermalProduct_symEv] using hae

/-- **§3 (final), eq:Cgn with the topological-gravity amplitudes.**

Hypotheses:
* `hGen : AiryExpansion.AiryGenusExpansion` — **published**;
* `hO : Literature.OlverUniformEdge` — **published**;
* `hWK : Literature.WittenKontsevichAiry` — **published** (Witten–Kontsevich/Okounkov);
* `hJN : Literature.JohanssonNordenstamGUEMinors` — **published**;
* `hW : Literature.WeylGUEEigenvalueDensity` — **published** (Weyl integration formula);
* `hpair : CornerPairLaw` — **modelling** (nested corners of one GUE array);
* `ev`, `hev` — data; `n`, `hn`, `β`, `hβ`, `hφ`, `hη`, `hη6`, `K` — parameters. -/
theorem cgn_topGrav_final (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge) (hWK : Literature.WittenKontsevichAiry)
    (hJN : Literature.JohanssonNordenstamGUEMinors) (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (hn : 0 < n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) (K : ℕ) :
    ∀ᵐ ω ∂P, ∀ g : Finset (Fin n) → ℤ → ℂ,
      (∀ B : Finset (Fin n), B.Nonempty →
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (Literature.restrictTemps β B) ω L : ℂ))) B.card (K + n) (g B)) →
      (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≤ K → ∀ S₀ : ℝ,
        residueCombination g (K + n) (2 * γ + n - 2) =
          ((Real.exp ((2 * (γ : ℝ) + n - 2) * S₀) *
            Literature.topGravAmp γ (Real.exp S₀) β : ℝ) : ℂ)) ∧
      (∀ k ∈ Icc (-(n : ℤ)) K, (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≠ k) →
        residueCombination g (K + n) k = 0) := by
  have hae := cgn_topGrav_paper (Symmetrize.symEv ev) (Symmetrize.measurable_symEv hev)
    (Symmetrize.map_symEv_eq_gueEigLaw hW hev hpair) hn β hβ hGen hO hWK hφ hη hη6
    (fun B _ => Symmetrize.hfar_symEv_gueThermalProduct hJN hW ev hev hpair
      (Literature.restrictTemps β B) (fun _ => hβ _)) K
  refine Symmetrize.ae_of_ae_ext ?_
  simpa only [Symmetrize.gueThermalProduct_symEv] using hae

/-- **§5 (final), late-time Mellin residues of one frozen GUE array.**

Hypotheses:
* `hO : Literature.OlverUniformEdge` — **published**;
* `hJN : Literature.JohanssonNordenstamGUEMinors` — **published**;
* `hW : Literature.WeylGUEEigenvalueDensity` — **published** (Weyl integration formula);
* `hpair : CornerPairLaw` — **modelling** (nested corners of one GUE array);
* `ev`, `hev` — data; `β`, `hβ`, `τ`, `hτ`, `hφ`, `hη`, `hη6` — parameters. -/
theorem typical_array_airy_plateau_poles_final (hO : Literature.OlverUniformEdge)
    (hJN : Literature.JohanssonNordenstamGUEMinors) (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw μ h (ev L') (ev L))
    {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) :
    ∃ P : ℕ, ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -1 →
        mellinOne (staircase fun L => (ThermalMoments.plateauF2 β τ ev ω L : ℂ)) s =
          -∑ k ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) *
            (-∑ j ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ j : ℂ) / (s - j)
              + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(PlateauDefect.plateauLaurent β τ k : ℂ))) := by
  obtain ⟨P₀, hae⟩ := PlateauDefect.typical_array_airy_plateau_poles_of_far hO
    (Symmetrize.symEv ev) (Symmetrize.measurable_symEv hev)
    (Symmetrize.map_symEv_eq_gueEigLaw hW hev hpair) hβ hτ hφ hη hη6
    (Symmetrize.hfar_symEv_plateauF2 hJN hW ev hev hpair hβ τ)
  refine ⟨P₀, Symmetrize.ae_of_ae_ext ?_⟩
  simpa only [Symmetrize.plateauF2_symEv] using hae

open MellinAveraging.QuasiRandom MellinAveraging.PhaseWick MellinAveraging.GUE
  MellinAveraging.ZeroMode Matrix in
/-- **§4.3, the prime-phase construction and its zero mode**, side by side.
1. (eq:MFph-MPiFph) The Mellin transform of `F^ph_B - Π₀F^ph_B` on `[1, ∞)` exists for every `s`
   and is entire (temperatures `β_c`, viewed as complex). No hypothesis: the `n`-th prime bound is
   proved (`QuasiRandom.nth_prime_le`).
2. The zero mode is the GUE thermal moment up to `O(u_L^K L^{-5/3})`.

Hypotheses:
* `hW : Literature.WeylGUEEigenvalueDensity` — **published** (Weyl integration formula), used by
  part 2 only;
* `β`, `hβ` — parameters (`β_c > 0`; part 1 holds for arbitrary complex temperatures). -/
theorem prime_phase_and_zero_mode_final {K : ℕ} (β : Fin K → ℝ) (hβ : ∀ c, 0 < β c)
    (hW : Literature.WeylGUEEigenvalueDensity) :
    (Differentiable ℂ (QuasiRandom.oscMellin (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
        (phaseObsSeq fun c => (β c : ℂ)) phasePrime) ∧
      ∀ s : ℂ, Tendsto (fun N : ℕ => ∫ u in (1 : ℝ)..Real.logb 2 ((N : ℝ) + 2),
          (u : ℂ) ^ (s - 1) * QuasiRandom.oscFun (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
            (phaseObsSeq fun c => (β c : ℂ)) phasePrime u) atTop
        (𝓝 (QuasiRandom.oscMellin (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
          (phaseObsSeq fun c => (β c : ℂ)) phasePrime s))) ∧
    ∃ (L0 : ℕ) (C' : ℝ), ∀ L : ℕ, L0 ≤ L →
      ‖phaseThermal L (L ^ 3) (fun c => tcoef (β c) L) (2 * Real.sqrt L) -
        ∫ G, ∏ c, trace (NormedSpace.exp ((tcoef (β c) L : ℂ) •
          (G - ((2 * Real.sqrt L : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂gue L‖ ≤
        C' * Real.logb 2 L ^ (K : ℝ) * (L : ℝ) ^ (-(5 / 3 : ℝ)) :=
  ⟨prime_phase_mellin_entire fun c => (β c : ℂ), ZeroMode.zeroMode_gaussian_weyl β hβ hW⟩

end MellinAveraging.Final

#print axioms MellinAveraging.Final.typical_array_mellin_poles_final_of_law
#print axioms MellinAveraging.Final.cgn_topGrav_final_of_law
#print axioms MellinAveraging.Final.typical_array_airy_plateau_poles_final_of_law
#print axioms MellinAveraging.Final.prime_phase_and_zero_mode_final
#print axioms MellinAveraging.Final.typical_array_mellin_poles_final
#print axioms MellinAveraging.Final.cgn_topGrav_final
#print axioms MellinAveraging.Final.typical_array_airy_plateau_poles_final

namespace MellinAveraging.Final

open MellinAveraging.PlateauLindeberg in
/-- **§5 for the prime-phase construction: plateau temperature `β ± iτu_L`** (paragraph after
eq:tL), extending `prime_phase_and_zero_mode_final` from real temperature to the plateau scale.
`plateauObs β τ L θ = |Tr e^{t_L(D(θ) - 2√L)}|²` with `t_L = (β + iτu_L)(2/u_L)^{2/3} L^{1/6}`
(`plateauT`), `P_L = L³` phases per entry (eq:Gij), and `plateauTraj` its value along the prime
clock (eq:thetaijalpha).
1. **Lindeberg replacement** (zero mode vs GUE): `|Π₀F^ph_τ(L) - E_GUE|Z_L(β + iτu_L)|²| ≤
   C (2 + u_L)⁶ L^{-1/3}` for `L ≥ L₀` (the paper's `L²|t_L|⁴/P_L ~ L^{-1/3}`; proof in
   `PlateauLindeberg/`: one-slot swaps with a sparse fourth-derivative bound, hybrid ensembles
   controlled by Weyl's inequality and a real-temperature bootstrap).
2. The zero mode is the Airy form factor: `|Π₀F^ph_τ(L) - airySFF β (τu_L) u_L| ≤
   A (2 + u_L)^p L^{-1/3}` for all `L ≥ 1`.
3. **Plateau residues**: the Mellin transform of the prime-phase form factor along the clock
   trajectory (limit of the partial integrals; the oscillating modes are entire by eq:MFph-MPiFph)
   has poles at `s = k ≥ -1` with `-Res = plateauLaurent β τ k` to every order.

Hypotheses:
* `hO : Literature.OlverUniformEdge` — **published** (Olver's uniform edge asymptotics; GUE to
  Airy along `T = τu_L`, parts 2–3);
* `hW : Literature.WeylGUEEigenvalueDensity` — **published** (Weyl integration formula; GUE
  real-temperature moment eq:momentbound and the eigenvalue form of the GUE side);
* `β`, `hβ`, `τ`, `hτ` — parameters (`β > 0`; part 1 holds for every real `τ`, part 3 is stated
  for `τ > 0` as in the paper). -/
theorem prime_phase_plateau_final (hO : Literature.OlverUniformEdge)
    (hW : Literature.WeylGUEEigenvalueDensity) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    (∃ (L0 : ℕ) (C : ℝ), ∀ L : ℕ, L0 ≤ L →
      ‖∫ θ, plateauObs β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
          ∫ G, sff (plateauT β τ L) (2 * Real.sqrt L) G ∂GUE.gue L‖ ≤
        C * (2 + Real.logb 2 L) ^ 6 * (L : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    (∃ (A : ℝ) (p : ℕ), ∀ L : ℕ, 1 ≤ L →
      ‖∫ θ, plateauObs β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
          (Airy.airySFF β (τ * Real.logb 2 L) (Real.logb 2 L) : ℂ)‖ ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    ∀ N : ℕ, ∃ G : ℂ → ℂ, ∃ σ : ℝ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < σ → Tendsto (fun m : ℕ => ∫ u in (1 : ℝ)..Real.logb 2 ((m : ℝ) + 2),
          (u : ℂ) ^ (s - 1) * plateauTraj β τ u) atTop
        (𝓝 (-∑ k ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ k : ℂ) / (s - k) +
          G s))) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc (-1 : ℤ) N,
            (PlateauDefect.plateauLaurent β τ j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(PlateauDefect.plateauLaurent β τ k : ℂ))) :=
  ⟨zeroMode_plateau_sub_gue hW hβ τ, zeroMode_plateau_airy hO hW hβ τ,
    fun N => prime_phase_plateau_poles hO hW hβ hτ N⟩

end MellinAveraging.Final

#print axioms MellinAveraging.Final.prime_phase_plateau_final

namespace MellinAveraging.Final

open MellinAveraging.TridiagDE in
/-- **§4.1–4.2 (final), the deterministic tridiagonal matrix** (eq:cl-abprime: diagonal
`a_i = -i^{-1/6} V(y_i)`, bonds `b_i = √i - ½ i^{-1/6} W(y_i)`, `V`, `W` the separately pruned
Fejér-weighted prime sums over `(Q, eQ]` and `(4Q, 4eQ]`; `cornerStairDE C β` the staircase of the
thermal products `F_{B,L}` of its nested corners). Its Mellin transform has poles at `s = k ≥ -n`
with `-Res = f_{B,k}`, the Airy genus coefficients (the same residues as the typical GUE array,
`typical_array_mellin_poles_final`), to every order, and
`F̄_{B,η}(u) = m_B(u) + O(u^A e^{-min(c,1/2) (log 2/8)(2/3)^{1/3} u^{1/3}})`, `c` the rate of the
identification step.

Hypotheses:
* `hGen : AiryExpansion.AiryGenusExpansion` — **published** (genus expansion of the Airy moments);
* `hPNT : Literature.PNTExplicitExponent` — **published** (prime number theorem with error term,
  exponent `1/5`; proved from PNT+ in `bridge/PNT.lean`);
* `hcov : I4.DECovWhite β lam`, `hcovS : I4.DECovWhiteS β lamS` — **open** (white covariance bounds
  of the band-limited depth field and of its shifted model; band-limited → white comparison); with them
  `I4.deGaussI4_of_cov` gives (I4′) `DEGaussI4 β`;
* `hI5 : TridiagDE.DEWhiteI5 β c` — **open** (I5′ chain: band-limited Gaussian model → lattice-white
  → Dumitriu–Edelman χ-bonds → GUE_L → Airy, rate `2^{-c m}`);
* `β`, `hβ`, `hn`, `C`, `hC`, `hC32`, `hφ`, `hη`, `hη6`, `c`, `hc` — parameters (temperatures
  `β_a > 0`, `n ≥ 1` boundaries, pruning constant `C² ≥ 32`, smoothing profile, `0 < η < log 2/6`).
The corner inputs I1′–I3′ (`BondNoise.deCornerInputs`) and cross-rank stability
(`CrossRank.deCrossRank`) are proved. -/
theorem tridiagonal_mellin_poles_final (hGen : AiryExpansion.AiryGenusExpansion)
    (hPNT : Literature.PNTExplicitExponent)
    {n : ℕ} (hn : 1 ≤ n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : 0 < C)
    (hC32 : 32 ≤ C ^ 2)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η) (hη6 : η < Real.log 2 / 6)
    {lam lamS : ℝ} (hcov : I4.DECovWhite β lam) (hcovS : I4.DECovWhiteS β lamS)
    {c : ℝ} (hc : 0 < c) (hI5 : DEWhiteI5 β c) :
    (∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f) ∧
    ∀ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f →
      (∃ K A U : ℝ, ∀ u, U ≤ u →
        |RankAverage.smoothAvg φ η (cornerStairDE C β) u - AiryExpansion.airyMomentB β u| ≤
          K * (1 + u) ^ A *
            Real.exp (-(min c (1 / 2) * (Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3))) *
              u ^ ((1 : ℝ) / 3))) ∧
      ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -P → s.re < -n →
          mellinOne (fun v => (cornerStairDE C β v : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) :=
  ⟨hGen.airyInputs hβ, fun _ hA => tridiagDE_mellin_poles hPNT hn β hβ hC hC32 hφ hη hη6
    (I4.deGaussI4_of_cov β hβ hcov hcovS) hc hI5 hA⟩

end MellinAveraging.Final

#print axioms MellinAveraging.Final.tridiagonal_mellin_poles_final

/-! ### §4 headline with the band-limited → white inputs discharged

The open hypotheses `hcov`, `hcovS`, `hI5` of `tridiagonal_mellin_poles_final` are proved in
`MellinAveraging/BandWhite/` (`notes/band_white/PROOF.md`): `BandWhite.deCovWhite`,
`BandWhite.deCovWhiteS` (from the Johnston–Yang explicit PNT) and `BandWhite.deWhiteI5_of_JY`
(band-limited Fejér Gaussian model → lattice-white → Airy, every rate `c < 1`; here `c = 1/2`,
the cap of the headline). Inputs, all published: the genus expansion `hGen`, the explicit PNT of
Johnston–Yang (`BandWhite.PNTJohnstonYang`, arXiv:2204.01980, Cor. 1.2), Olver's uniform edge
asymptotics `hO`, and the Dumitriu–Edelman tridiagonal model `hDE`. -/

namespace MellinAveraging.Final

open MellinAveraging.TridiagDE in
theorem tridiagonal_mellin_poles_final_JY (hGen : AiryExpansion.AiryGenusExpansion)
    (hJY : BandWhite.PNTJohnstonYang) (hO : Literature.OlverUniformEdge)
    (hDE : Literature.DumitriuEdelmanGUE)
    {n : ℕ} (hn : 1 ≤ n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : 0 < C)
    (hC32 : 32 ≤ C ^ 2)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η) (hη6 : η < Real.log 2 / 6) :
    (∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f) ∧
    ∀ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f →
      (∃ K A U : ℝ, ∀ u, U ≤ u →
        |RankAverage.smoothAvg φ η (cornerStairDE C β) u - AiryExpansion.airyMomentB β u| ≤
          K * (1 + u) ^ A *
            Real.exp (-(min (1 / 2 : ℝ) (1 / 2) * (Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3))) *
              u ^ ((1 : ℝ) / 3))) ∧
      ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -P → s.re < -n →
          mellinOne (fun v => (cornerStairDE C β v : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) :=
  tridiagonal_mellin_poles_final hGen (BandWhite.pntExplicitExponent_of_johnstonYang hJY) hn β hβ
    hC hC32 hφ hη hη6 (BandWhite.deCovWhite hJY β) (BandWhite.deCovWhiteS hJY β)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (BandWhite.deWhiteI5_of_JY hJY hO hDE β hβ (by norm_num) (by norm_num))

end MellinAveraging.Final

#print axioms MellinAveraging.Final.tridiagonal_mellin_poles_final_JY

import MellinAveraging.Current
import MellinAveraging.BandWhite.PNTJY
import MellinAveraging.Audit.AiryGenus
import MellinAveraging.Audit.Olver
import MellinAveraging.Audit.Weyl
import MellinAveraging.Audit.DumitriuEdelman
import MellinAveraging.Audit.JohanssonNordenstam
import MellinAveraging.Audit.Okounkov
import MellinAveraging.Audit.Model

/-!
# The headline theorems with verbatim published hypotheses only

The eight headline theorems of `MellinAveraging/Current.lean`, restated with suffix `_cited`. Their
hypotheses are, besides the data and parameters of the statement (temperatures, smoothing profile,
`η`, …) and, for the GUE array, the model itself (`Minors.CornerPairLaw`, shown satisfiable in
`Audit/Model.lean`), only the following published theorems, each stated verbatim in its own file:

* `AGZTheorem252GUE` — Anderson–Guionnet–Zeitouni, *An Introduction to Random Matrices* (CUP
  2010), Theorem 2.5.2 at `β = 2` (`Audit/Weyl.lean`); replaces `Literature.WeylGUEEigenvalueDensity`
  (`weylGUEEigenvalueDensity_of_agz`).
* `JNTheorem13Series` — Johansson–Nordenstam, Electron. J. Probab. 11 (2006) no. 50, Theorem 1.3,
  with the kernel in the form (5.6)/(5.7) that the Erratum (Electron. J. Probab. 12 (2007) no. 37)
  states is correct (`Audit/JohanssonNordenstam.lean`); replaces
  `Literature.JohanssonNordenstamGUEMinors`.
* `OkounkovTheorem1` — Okounkov, IMRN 2002 no. 18, Theorem 1 (eq. (1.4)), with the
  intersection numbers given by Kontsevich's theorem in DVV form (`Audit/Okounkov.lean`); replaces
  `Literature.WittenKontsevichAiry` (`okounkov_implies_wittenKontsevichAiry`).
* `BandWhite.PNTJohnstonYang` — Johnston–Yang, arXiv:2204.01980v2, Corollary 1.2 with Table 1,
  row `X = log 2` (`A₁ = 9.40`, `B = 1.515`, `C = 0.8274`); already verbatim.
* `DumitriuEdelmanTheorem212` — Dumitriu–Edelman, J. Math. Phys. 43 (2002), Theorem 2.12 at
  `β = 2` (`Audit/DumitriuEdelman.lean`); replaces `Literature.DumitriuEdelmanGUE`.

The two remaining inputs of the original theorems are now proved:
* `AiryExpansion.AiryGenusExpansion` (both fields, all `n`): `airyGenusExpansion`
  (`Audit/AiryGenus.lean`), from the determinantal definition of `m_B`;
* `Literature.OlverUniformEdge`: `olverUniformEdge` (`Audit/Olver.lean`), from the contour
  representation of the Hermite functions.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset

noncomputable section

namespace MellinAveraging.Audit

open MellinAveraging.NaturalLog

/-! ## §3: Mellin poles of a typical GUE array -/

/-- **§3, `u_L = ln L`**: `NaturalLog.typical_array_mellin_poles_final_ln` with verbatim published
hypotheses only. -/
theorem typical_array_mellin_poles_final_ln_cited (hAGZ : AGZTheorem252GUE)
    (hJN : JNTheorem13Series)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < 1 / 6) :
    ∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f ∧
      ∃ p : ℕ, ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -p → s.re < -n →
          mellinLn (staircaseLn fun L => (gueThermalProductLn ev β ω L : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) :=
  typical_array_mellin_poles_final_ln airyGenusExpansion olverUniformEdge
    (johanssonNordenstamGUEMinors_of_JNSeries hJN) (weylGUEEigenvalueDensity_of_agz hAGZ)
    ev hev hpair β hβ hφ hη hη6

/-- **§3, `u_L = ln L`, eq:Cgn**: `NaturalLog.cgn_topGrav_final_ln` with verbatim published
hypotheses only. -/
theorem cgn_topGrav_final_ln_cited (hAGZ : AGZTheorem252GUE) (hJN : JNTheorem13Series)
    (hOk : OkounkovTheorem1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (hn : 0 < n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < 1 / 6) (K : ℕ) :
    ∀ᵐ ω ∂P, ∀ g : Finset (Fin n) → ℤ → ℂ,
      (∀ B : Finset (Fin n), B.Nonempty →
        HasMellinPoles (mellinLn (staircaseLn fun L =>
          (gueThermalProductLn ev (Literature.restrictTemps β B) ω L : ℂ))) B.card (K + n) (g B)) →
      (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≤ K → ∀ S₀ : ℝ,
        residueCombination g (K + n) (2 * γ + n - 2) =
          ((Real.exp ((2 * (γ : ℝ) + n - 2) * S₀) *
            Literature.topGravAmp γ (Real.exp S₀) β : ℝ) : ℂ)) ∧
      (∀ k ∈ Icc (-(n : ℤ)) K, (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≠ k) →
        residueCombination g (K + n) k = 0) :=
  cgn_topGrav_final_ln airyGenusExpansion olverUniformEdge
    (okounkov_implies_wittenKontsevichAiry hOk) (johanssonNordenstamGUEMinors_of_JNSeries hJN)
    (weylGUEEigenvalueDensity_of_agz hAGZ) ev hev hpair hn β hβ hφ hη hη6 K

/-! ## §5: the plateau of a typical GUE array -/

/-- **§5, `u_L = ln L`**: `NaturalLog.typical_array_airy_plateau_poles_final_ln` with verbatim
published hypotheses only. -/
theorem typical_array_airy_plateau_poles_final_ln_cited (hAGZ : AGZTheorem252GUE)
    (hJN : JNTheorem13Series)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw μ h (ev L') (ev L))
    {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < 1 / 6) :
    ∃ P : ℕ, ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -1 →
        mellinLn (staircaseLn fun L => (plateauF2Ln β τ ev ω L : ℂ)) s =
          -∑ k ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) *
            (-∑ j ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ j : ℂ) / (s - j)
              + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(PlateauDefect.plateauLaurent β τ k : ℂ))) :=
  typical_array_airy_plateau_poles_final_ln olverUniformEdge
    (johanssonNordenstamGUEMinors_of_JNSeries hJN) (weylGUEEigenvalueDensity_of_agz hAGZ)
    ev hev hpair hβ hτ hφ hη hη6

/-! ## §4.3 and §5: the prime-phase construction -/

open MellinAveraging.QuasiRandom MellinAveraging.PhaseWick MellinAveraging.GUE
  MellinAveraging.ZeroMode Matrix in
/-- **§4.3, `u_L = ln L`**: `NaturalLog.prime_phase_and_zero_mode_final_ln` with verbatim
published hypotheses only. -/
theorem prime_phase_and_zero_mode_final_ln_cited {K : ℕ} (β : Fin K → ℝ) (hβ : ∀ c, 0 < β c)
    (hAGZ : AGZTheorem252GUE) :
    (∃ M : ℂ → ℂ, Differentiable ℂ M ∧
      ∀ s : ℂ, Tendsto (fun N : ℕ => ∫ u in (Real.log 2)..Real.log ((N : ℝ) + 2),
          (u : ℂ) ^ (s - 1) * oscFunLn (ι := fun L => QuasiRandom.PhaseIdx L (L ^ 3))
            (phaseObsSeqLn fun c => (β c : ℂ)) phasePrime u) atTop (𝓝 (M s))) ∧
    ∃ (L0 : ℕ) (C' : ℝ), ∀ L : ℕ, L0 ≤ L →
      ‖phaseThermal L (L ^ 3) (fun c => tcoefLn (β c) L) (2 * Real.sqrt L) -
        ∫ G, ∏ c, trace (NormedSpace.exp ((tcoefLn (β c) L : ℂ) •
          (G - ((2 * Real.sqrt L : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂gue L‖ ≤
        C' * Real.log L ^ (K : ℝ) * (L : ℝ) ^ (-(5 / 3 : ℝ)) :=
  prime_phase_and_zero_mode_final_ln β hβ (weylGUEEigenvalueDensity_of_agz hAGZ)

open MellinAveraging.PlateauLindeberg in
/-- **§5 for the prime-phase construction, `u_L = ln L`**:
`NaturalLog.prime_phase_plateau_final_ln` with verbatim published hypotheses only. -/
theorem prime_phase_plateau_final_ln_cited (hAGZ : AGZTheorem252GUE) {β τ : ℝ} (hβ : 0 < β)
    (hτ : 0 < τ) :
    (∃ (L0 : ℕ) (C : ℝ), ∀ L : ℕ, L0 ≤ L →
      ‖∫ θ, plateauObsLn β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
          ∫ G, sff (plateauTLn β τ L) (2 * Real.sqrt L) G ∂GUE.gue L‖ ≤
        C * (2 + Real.log L) ^ 6 * (L : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    (∃ (A : ℝ) (p : ℕ), ∀ L : ℕ, 1 ≤ L →
      ‖∫ θ, plateauObsLn β τ L θ ∂QuasiRandom.phaseAvg (QuasiRandom.PhaseIdx L (L ^ 3)) -
          (Airy.airySFF β (τ * Real.log L) (Real.log L) : ℂ)‖ ≤
        A * (2 + Real.log L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    ∀ N : ℕ, ∃ G : ℂ → ℂ, ∃ σ : ℝ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < σ → Tendsto (fun m : ℕ => ∫ u in (Real.log 2)..Real.log ((m : ℝ) + 2),
          (u : ℂ) ^ (s - 1) * plateauTrajLn β τ u) atTop
        (𝓝 (-∑ k ∈ Finset.Icc (-1 : ℤ) N, (PlateauDefect.plateauLaurent β τ k : ℂ) / (s - k) +
          G s))) ∧
      ∀ k ∈ Finset.Icc (-1 : ℤ) N,
        Tendsto (fun s : ℂ => (s - k) * (-∑ j ∈ Finset.Icc (-1 : ℤ) N,
            (PlateauDefect.plateauLaurent β τ j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(PlateauDefect.plateauLaurent β τ k : ℂ))) :=
  prime_phase_plateau_final_ln olverUniformEdge (weylGUEEigenvalueDensity_of_agz hAGZ) hβ hτ

/-! ## §4.1–4.2: the deterministic tridiagonal matrix (`Ω = e^m`) -/

/-- **§4.1–4.2, current conventions**: `NaturalLog.tridiagonal_mellin_poles_final_JY_e_ln` with
verbatim published hypotheses only. -/
theorem tridiagonal_mellin_poles_final_JY_e_ln_cited (hJY : BandWhite.PNTJohnstonYang)
    (hDE : DumitriuEdelmanTheorem212)
    {n : ℕ} (hn : 1 ≤ n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : 0 < C)
    (hC32 : 32 ≤ C ^ 2)
    {ψ ψ' : ℝ → ℝ} {Ψ Ψ' η : ℝ} (hψ : Profile ψ ψ' Ψ Ψ')
    (hψsupp : ∀ y, Real.log 2 < |y| → ψ y = 0) (hη : 0 < η) (hη6 : η < 1 / 6) :
    (∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f) ∧
    ∀ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f →
      (∃ K A U : ℝ, ∀ u, U ≤ u →
        |RankAverage.smoothAvg ψ η (rankExtensionLn (cornerFDELnE C β)) u -
            AiryExpansion.airyMomentB β u| ≤
          K * (1 + u) ^ A *
            Real.exp (-((1 / 2 : ℝ) * (Real.log 2 / 8 * (2 / 3 * Real.log 2) ^ ((1 : ℝ) / 3)) *
              (Real.log 2)⁻¹ ^ ((1 : ℝ) / 3)) * u ^ ((1 : ℝ) / 3))) ∧
      ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -P → s.re < -n →
          mellinLn (fun u => (rankExtensionLn (cornerFDELnE C β) u : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) :=
  tridiagonal_mellin_poles_final_JY_e_ln airyGenusExpansion hJY olverUniformEdge
    (dumitriuEdelmanGUE_of_de hDE) hn β hβ hC hC32 hψ hψsupp hη hη6

/-! ## §3 with the paper's discrete objects (eq:MFB(s) as a Riemann sum, eq:Fbar) -/

open MellinAveraging.DiscreteMellin in
/-- **§3, headline with the paper's objects**: `DiscreteMellin.typical_array_mellin_poles_final_discrete`
with verbatim published hypotheses only. -/
theorem typical_array_mellin_poles_final_discrete_cited (hAGZ : AGZTheorem252GUE)
    (hJN : JNTheorem13Series)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) :
    ∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f ∧
      ∃ p : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P,
        (∃ C U : ℝ, ∀ u, U ≤ u →
          |discreteAvg φ η log2Knots (gueThermalProduct ev β ω) u -
              AiryExpansion.airyMomentB β u| ≤ C * Real.exp (-c * u)) ∧
        ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
          (∀ s : ℂ, s.re < -p → s.re < -n →
            riemannMellin log2Knots (fun L => (gueThermalProduct ev β ω L : ℂ)) s =
              -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
          ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
            Tendsto (fun s : ℂ =>
                (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
              (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) :=
  typical_array_mellin_poles_final_discrete airyGenusExpansion olverUniformEdge
    (johanssonNordenstamGUEMinors_of_JNSeries hJN) (weylGUEEigenvalueDensity_of_agz hAGZ)
    ev hev hpair β hβ hφ hη hη6

open MellinAveraging.DiscreteMellin in
/-- **§3, eq:Cgn read off from eq:MFB(s)**: `DiscreteMellin.cgn_topGrav_final_riemann` with
verbatim published hypotheses only. -/
theorem cgn_topGrav_final_riemann_cited (hAGZ : AGZTheorem252GUE) (hJN : JNTheorem13Series)
    (hOk : OkounkovTheorem1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (hn : 0 < n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6) (K : ℕ) :
    ∀ᵐ ω ∂P, ∀ g : Finset (Fin n) → ℤ → ℂ,
      (∀ B : Finset (Fin n), B.Nonempty →
        HasMellinPoles (riemannMellin log2Knots (fun L =>
          (gueThermalProduct ev (Literature.restrictTemps β B) ω L : ℂ))) B.card (K + n) (g B)) →
      (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≤ K → ∀ S₀ : ℝ,
        residueCombination g (K + n) (2 * γ + n - 2) =
          ((Real.exp ((2 * (γ : ℝ) + n - 2) * S₀) *
            Literature.topGravAmp γ (Real.exp S₀) β : ℝ) : ℂ)) ∧
      (∀ k ∈ Icc (-(n : ℤ)) K, (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≠ k) →
        residueCombination g (K + n) k = 0) :=
  cgn_topGrav_final_riemann airyGenusExpansion olverUniformEdge
    (okounkov_implies_wittenKontsevichAiry hOk) (johanssonNordenstamGUEMinors_of_JNSeries hJN)
    (weylGUEEigenvalueDensity_of_agz hAGZ) ev hev hpair hn β hβ hφ hη hη6 K

end MellinAveraging.Audit

#print axioms MellinAveraging.Audit.typical_array_mellin_poles_final_ln_cited
#print axioms MellinAveraging.Audit.cgn_topGrav_final_ln_cited
#print axioms MellinAveraging.Audit.typical_array_airy_plateau_poles_final_ln_cited
#print axioms MellinAveraging.Audit.prime_phase_and_zero_mode_final_ln_cited
#print axioms MellinAveraging.Audit.prime_phase_plateau_final_ln_cited
#print axioms MellinAveraging.Audit.tridiagonal_mellin_poles_final_JY_e_ln_cited
#print axioms MellinAveraging.Audit.typical_array_mellin_poles_final_discrete_cited
#print axioms MellinAveraging.Audit.cgn_topGrav_final_riemann_cited

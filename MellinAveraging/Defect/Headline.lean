import MellinAveraging.Defect.Assembly.Discrete

/-!
# §6 headline: the rank-changing defect from one GUE array, `u_L = ln L`, cited inputs only

`defect_headline_ln_cited` is the §6 result of the paper (`draft.tex`, Section "A rank-changing
defect", eqs. `eq:kmu(L)`, `eq:Airy2correlator`, `eq:cylinder`, `eq:defectconn` and the displayed
formula after it) for the corners of one GUE array, in the paper's conventions:

* `u_L = ln L = e^{S₀}`; the corner Hamiltonians `H_L = (2/u_L)^{2/3} L^{1/6}(2√L - G_L)` and
  `Z_L(β) = Tr e^{-βH_L}` (`NaturalLog.gueThermalProductLn ev ![β] ω L`, eq:HL, eq:ZL);
* `k_μ(L) = ⌊2μ (u_L/2)^{1/3} L^{2/3}⌋`, `r_μ(L) = L - k_μ(L)` (`kMuLn`, eq:kmu(L)), and
  `F_{μ,L} = Z_L(β₁) Z_{r_μ(L)}(β₂)`;
* the Mellin transform of a rank sequence, `∫_{u_2}^∞ u^{s-1} F(u) du` of the staircase
  `F(u) = F_{⌊e^u⌋}` (`NaturalLog.mellinLn`, `NaturalLog.staircaseLn`, as in the other `_ln`
  headlines; eq:MFB(s) sums over `L > 1`, i.e. from `u_2 = ln 2`), with residues in the sense of
  `HasMellinResidues` (meromorphic continuation with simple poles at the integers);
* `Z_tr(β, ℓ) = (4πβ)^{-1/2} e^{-ℓ²/(4β)}` and the genus-`g` defect amplitude
  `e^{2gS₀} Z^{(μ)}_{g,2}(β₁, β₂) = defectGenus μ β₁ β₂ g`, the coefficient of `e^{-2gS₀}` in
  eq:Airy2correlator (`defectGenus_airy2correlator` below), with
  `defectGenus μ β₁ β₂ 0 = defectCylinder μ β₁ β₂` (eq:cylinder, `Defect.defectGenus_zero`).

**Statement.** For almost every array, the transforms `M_{Z(β₁)}`, `M_{Z_μ(β₂)}` and `M_{F_μ}` of
`Z_L(β₁)`, `Z_{r_μ(L)}(β₂)` and `F_{μ,L}` have, to every order, simple poles at the integers `k ≥ -1`
(resp. `k ≥ -2`) with `-Res_{s=k}` equal to the coefficient of `u^{-k}` in the Airy moments
`⟨Z_Ai(β_i; u)⟩` and `m_μ(u)` (the full extended-Airy two-boundary moment of §6), and for every
genus `g`

  `e^{2gS₀} Z^{(μ)}_{g,2}(β₁, β₂) = -Res_{s=2g} M_{F_μ}
      - ∑_{s₁,s₂ ≥ -1, s₁+s₂ = 2g} Res_{s=s₁} M_{Z(β₁)} · Res_{s=s₂} M_{Z_μ(β₂)}`.

**Hypotheses.** Besides the data (`β₁, β₂ > 0`, `μ > 0`, the window profile `φ` and
`0 < η < 1/6` of eq:window, which only enter the proof): the two published theorems
`Audit.AGZTheorem252GUE` (Anderson–Guionnet–Zeitouni, Thm 2.5.2 at `β = 2`) and
`Audit.Quad.JNTheorem13MultiSeries` (Johansson–Nordenstam, Thm 1.3, kernel (5.6)/(5.7)), each
stated verbatim in its file, and the array model: measurable eigenvalue maps `ev L` of the corners
(any labelling) with `Minors.CornerPairLaw` for every pair and `Cov.CornerQuadLaw` for every four
corners (jointly satisfiable: `Audit.Quad.exists_gueArray_pair_quad`). Olver's uniform edge
asymptotics, the Airy genus expansions and the extended-Airy computations are proved
(`Audit.olverUniformEdge`, `Defect/Moment`), and the exact one-level law `hlaw` of earlier versions
is not assumed (`Defect/Assembly/NoLaw.lean`).

`defect_headline_discrete_cited` is the same statement for the Riemann-sum transform eq:MFB(s)
itself, `M_F(s) = ∑_{L>1} (u_{L+1} - u_L) u_L^{s-1} F_L` with `u_L = ln L`
(`DiscreteMellin.riemannMellin (fun L => Real.log L)`), which has the same residues as the staircase
transform (`Defect/Assembly/Discrete.lean`). `defect_cylinder_ln_cited` is the case `g = 0`
(eq:cylinder), and `defectGenus_airy2correlator` identifies `defectGenus μ β₁ β₂ g` as the
coefficient of `e^{-2gS₀}` in the closed form eq:Airy2correlator.

**Proof.** `Assembly.defect_genus_log2_cited` (the `log₂` theorem with cited inputs only) at the
rescaled parameters `(λβ₁, λβ₂, c^{1/3}μ)`, `c = ln 2`, `λ = c^{-2/3}`, transported by
`Defect/Assembly/Ln.lean`; the coefficient identity is `Defect.defectGenus_eq_connected`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MellinAveraging.PlateauDefect MellinAveraging.NaturalLog

noncomputable section

namespace MellinAveraging.Defect

/-- **`e^{2gS₀} Z^{(μ)}_{g,2}` is the coefficient of `e^{-2gS₀}` in eq:Airy2correlator.** For
`u = e^{S₀} ≥ 1` and every `G`, the closed form
`∫₀^∞ ℓ dℓ Z_tr(β₁,ℓ) Z_tr(β₂,ℓ) e^{-μℓ} e^{e^{-2S₀}(β₁³+β₂³)/3} sinh(e^{-S₀}(β₁+β₂)ℓ)/(e^{-S₀}(β₁+β₂)ℓ)`
minus `∑_{g<G} defectGenus μ β₁ β₂ g e^{-2gS₀}` lies in `[0, C e^{-2GS₀}]`; and it is the
connected extended-Airy moment `pairConn β₁ β₂ μ u` (`Defect.pairConn_eq`). -/
theorem defectGenus_airy2correlator {β₁ β₂ μ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ)
    (G : ℕ) : ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      (∫ ℓ in Set.Ioi 0, ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
          Real.exp (u⁻¹ ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3) *
            (Real.sinh (u⁻¹ * (β₁ + β₂) * ℓ) / (u⁻¹ * (β₁ + β₂) * ℓ))) = pairConn β₁ β₂ μ u ∧
      0 ≤ pairConn β₁ β₂ μ u - ∑ g ∈ Finset.range G, defectGenus μ β₁ β₂ g * u⁻¹ ^ (2 * g) ∧
      pairConn β₁ β₂ μ u - ∑ g ∈ Finset.range G, defectGenus μ β₁ β₂ g * u⁻¹ ^ (2 * g) ≤
        C * u⁻¹ ^ (2 * G) :=
  ⟨pairConn β₁ β₂ μ 1, fun u hu => ⟨(pairConn_eq h₁ h₂ hμ (by linarith)).symm,
    pairConn_taylor h₁ h₂ hμ G hu⟩⟩

/-- **§6 headline (paper conventions, `u_L = ln L`; cited inputs: AGZ Thm 2.5.2 and JN Thm 1.3
only).** See the module docstring. Part 1: `f_{1,k}`, `f_{2,k}` (`expCoeff (diskPhi β_i) 1`) and
`f_{μ,k}` (`pairLaurent μ β₁ β₂`) are the coefficients of `u^{-k}` in the Airy moments
`⟨Z_Ai(β_i; u)⟩ = airyMomentB ![β_i] u` and `m_μ(u) = pairMoment β₁ β₂ μ u`. Part 2, for almost
every array: (a) the three Mellin transforms have the residues `-f_{1,k}`, `-f_{2,k}`, `-f_{μ,k}`
at `s = k`, to every order; (b) for every genus `g` and any residues `r₁, r₂, r_μ` of the three
transforms (up to `s = 2g+1`, `2g+1`, `2g`),
`e^{2gS₀} Z^{(μ)}_{g,2}(β₁,β₂) = -r_μ(2g) - ∑_{s₁=-1}^{2g+1} r₁(s₁) r₂(2g - s₁)`. -/
theorem defect_headline_ln_cited (hAGZ : Audit.AGZTheorem252GUE)
    (hJN : Audit.Quad.JNTheorem13MultiSeries)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      Cov.CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 < μ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η) (hη6 : η < 1 / 6) :
    (AiryInputs (AiryExpansion.airyMomentB ![β₁]) 1
        (AiryExpansion.expCoeff (AiryExpansion.diskPhi β₁) 1) ∧
      AiryInputs (AiryExpansion.airyMomentB ![β₂]) 1
        (AiryExpansion.expCoeff (AiryExpansion.diskPhi β₂) 1) ∧
      AiryInputs (pairMoment β₁ β₂ μ) 2 (pairLaurent μ β₁ β₂)) ∧
    ∀ᵐ ω ∂P,
      (∀ N : ℕ,
        HasMellinResidues (mellinLn (staircaseLn fun L =>
            (gueThermalProductLn ev ![β₁] ω L : ℂ))) 1 N
          (fun k => -(AiryExpansion.expCoeff (AiryExpansion.diskPhi β₁) 1 k : ℂ)) ∧
        HasMellinResidues (mellinLn (staircaseLn fun L =>
            (gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ))) 1 N
          (fun k => -(AiryExpansion.expCoeff (AiryExpansion.diskPhi β₂) 1 k : ℂ)) ∧
        HasMellinResidues (mellinLn (staircaseLn fun L =>
            (gueThermalProductLn ev ![β₁] ω L *
              gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ))) 2 N
          (fun k => -(pairLaurent μ β₁ β₂ k : ℂ))) ∧
      ∀ (g : ℕ) (r₁ r₂ rμ : ℤ → ℂ),
        HasMellinResidues (mellinLn (staircaseLn fun L =>
            (gueThermalProductLn ev ![β₁] ω L : ℂ))) 1 (2 * g + 1) r₁ →
        HasMellinResidues (mellinLn (staircaseLn fun L =>
            (gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ))) 1 (2 * g + 1) r₂ →
        HasMellinResidues (mellinLn (staircaseLn fun L =>
            (gueThermalProductLn ev ![β₁] ω L *
              gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ))) 2 (2 * g) rμ →
        (defectGenus μ β₁ β₂ g : ℂ) = -rμ (2 * g) -
          ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1), r₁ p * r₂ (2 * g - p) := by
  have h₁' := mul_pos lnTempScale_pos hβ₁
  have h₂' := mul_pos lnTempScale_pos hβ₂
  have hμ' := mul_pos lnTensionScale_pos hμ
  refine ⟨⟨airyInputs_airyMomentB_one hβ₁, airyInputs_airyMomentB_one hβ₂,
    pairMoment_airyInputs hβ₁ hβ₂ hμ⟩, ?_⟩
  have hae := Assembly.defect_genus_log2_cited hAGZ hJN ev hev hpair hquad h₁' h₂' hμ' hφ
    (mul_pos hη lnTwo_pos) (eta_ln hη6)
  filter_upwards [hae] with ω hω
  -- the three transforms in the `ln` convention, with the paper's coefficients
  have hpoles : ∀ N : ℕ,
      HasMellinPoles (mellinLn (staircaseLn fun L =>
          (gueThermalProductLn ev ![β₁] ω L : ℂ))) 1 N
        (fun k => (AiryExpansion.expCoeff (AiryExpansion.diskPhi β₁) 1 k : ℂ)) ∧
      HasMellinPoles (mellinLn (staircaseLn fun L =>
          (gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ))) 1 N
        (fun k => (AiryExpansion.expCoeff (AiryExpansion.diskPhi β₂) 1 k : ℂ)) ∧
      HasMellinPoles (mellinLn (staircaseLn fun L =>
          (gueThermalProductLn ev ![β₁] ω L *
            gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ))) 2 N
        (fun k => (pairLaurent μ β₁ β₂ k : ℂ)) := by
    intro N
    obtain ⟨a, b, d⟩ := hω.1 N
    simp only [gueThermalProductLn_one, kMuLn_eq]
    refine ⟨hasMellinPoles_ln a fun k hk => ?_, hasMellinPoles_ln b fun k hk => ?_,
      hasMellinPoles_ln d fun k hk => ?_⟩
    · have hk1 := (Finset.mem_Icc.1 hk).1
      push_cast at hk1
      rw [diskCoeff_ln hβ₁ hk1, Complex.ofReal_mul]
    · have hk1 := (Finset.mem_Icc.1 hk).1
      push_cast at hk1
      rw [diskCoeff_ln hβ₂ hk1, Complex.ofReal_mul]
    · have hk1 := (Finset.mem_Icc.1 hk).1
      push_cast at hk1
      rw [pairLaurent_ln hβ₁ hβ₂ hμ hk1, Complex.ofReal_mul]
  refine ⟨fun N => ⟨hasMellinResidues_iff.2 (by simpa only [neg_neg] using (hpoles N).1),
    hasMellinResidues_iff.2 (by simpa only [neg_neg] using (hpoles N).2.1),
    hasMellinResidues_iff.2 (by simpa only [neg_neg] using (hpoles N).2.2)⟩, ?_⟩
  intro g r₁ r₂ rμ hr₁ hr₂ hrμ
  have e₁ := HasMellinPoles.unique (hasMellinResidues_iff.1 hr₁) (hpoles (2 * g + 1)).1
  have e₂ := HasMellinPoles.unique (hasMellinResidues_iff.1 hr₂) (hpoles (2 * g + 1)).2.1
  have e₃ := HasMellinPoles.unique (hasMellinResidues_iff.1 hrμ) (hpoles (2 * g)).2.2
  have hmem : ∀ p : ℤ, -1 ≤ p → p ≤ 2 * g + 1 →
      p ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((2 * g + 1 : ℕ) : ℤ) := fun p h1 h2 => by
    rw [Finset.mem_Icc]; push_cast; exact ⟨h1, h2⟩
  have h3 : (2 * (g : ℤ)) ∈ Finset.Icc (-((2 : ℕ) : ℤ)) ((2 * g : ℕ) : ℤ) := by
    rw [Finset.mem_Icc]; push_cast; constructor <;> omega
  rw [defectGenus_eq_connected hβ₁ hβ₂ hμ g]
  push_cast
  have e₃' := e₃ _ h3
  rw [← e₃']
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.1 hp
  rw [← e₁ p (hmem p hp1 hp2), ← e₂ (2 * g - p) (hmem _ (by omega) (by omega))]
  ring

/-- **eq:cylinder from the residues (the case `g = 0` of the headline).** For almost every array,
any residues `r₁` (up to `s = 1`), `r₂` (up to `s = 1`), `r_μ` (up to `s = 0`) of the transforms of
`Z_L(β₁)`, `Z_{r_μ(L)}(β₂)`, `F_{μ,L}` give the defect-weighted double trumpet
`Z^{(μ)}_{0,2}(β₁,β₂) = ∫₀^∞ ℓ dℓ Z_tr(β₁,ℓ) Z_tr(β₂,ℓ) e^{-μℓ}`:
`defectCylinder μ β₁ β₂ = -r_μ(0) - ∑_{s₁ = -1}^{1} r₁(s₁) r₂(-s₁)`. -/
theorem defect_cylinder_ln_cited (hAGZ : Audit.AGZTheorem252GUE)
    (hJN : Audit.Quad.JNTheorem13MultiSeries)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      Cov.CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 < μ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η) (hη6 : η < 1 / 6) :
    ∀ᵐ ω ∂P, ∀ r₁ r₂ rμ : ℤ → ℂ,
      HasMellinResidues (mellinLn (staircaseLn fun L =>
          (gueThermalProductLn ev ![β₁] ω L : ℂ))) 1 1 r₁ →
      HasMellinResidues (mellinLn (staircaseLn fun L =>
          (gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ))) 1 1 r₂ →
      HasMellinResidues (mellinLn (staircaseLn fun L =>
          (gueThermalProductLn ev ![β₁] ω L *
            gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ))) 2 0 rμ →
      (defectCylinder μ β₁ β₂ : ℂ) = -rμ 0 - ∑ p ∈ Finset.Icc (-1 : ℤ) 1, r₁ p * r₂ (-p) := by
  filter_upwards [(defect_headline_ln_cited hAGZ hJN ev hev hpair hquad hβ₁ hβ₂ hμ hφ hη
    hη6).2] with ω hω r₁ r₂ rμ hr₁ hr₂ hrμ
  have h := hω.2 0 r₁ r₂ rμ hr₁ hr₂ hrμ
  rw [defectGenus_zero] at h
  simpa using h

/-- **§6 headline with the paper's eq:MFB(s)** (the Riemann sum
`M_F(s) = ∑_{L>1} (u_{L+1} - u_L) u_L^{s-1} F_L`, `u_L = ln L`): `defect_headline_ln_cited` (part 2)
for `DiscreteMellin.riemannMellin (fun L => Real.log L)` in place of the staircase transform. -/
theorem defect_headline_discrete_cited (hAGZ : Audit.AGZTheorem252GUE)
    (hJN : Audit.Quad.JNTheorem13MultiSeries)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    (hquad : ∀ r₁ r₂ r₃ r₄ : ℕ, (h₁ : r₁ ≤ r₄) → (h₂ : r₂ ≤ r₄) → (h₃ : r₃ ≤ r₄) →
      Cov.CornerQuadLaw P h₁ h₂ h₃ (ev r₁) (ev r₂) (ev r₃) (ev r₄))
    {β₁ β₂ μ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 < μ)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η) (hη6 : η < 1 / 6) :
    ∀ᵐ ω ∂P,
      (∀ N : ℕ,
        HasMellinResidues (DiscreteMellin.riemannMellin (fun L : ℕ => Real.log L) fun L =>
            (gueThermalProductLn ev ![β₁] ω L : ℂ)) 1 N
          (fun k => -(AiryExpansion.expCoeff (AiryExpansion.diskPhi β₁) 1 k : ℂ)) ∧
        HasMellinResidues (DiscreteMellin.riemannMellin (fun L : ℕ => Real.log L) fun L =>
            (gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ)) 1 N
          (fun k => -(AiryExpansion.expCoeff (AiryExpansion.diskPhi β₂) 1 k : ℂ)) ∧
        HasMellinResidues (DiscreteMellin.riemannMellin (fun L : ℕ => Real.log L) fun L =>
            (gueThermalProductLn ev ![β₁] ω L *
              gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ)) 2 N
          (fun k => -(pairLaurent μ β₁ β₂ k : ℂ))) ∧
      ∀ (g : ℕ) (r₁ r₂ rμ : ℤ → ℂ),
        HasMellinResidues (DiscreteMellin.riemannMellin (fun L : ℕ => Real.log L) fun L =>
            (gueThermalProductLn ev ![β₁] ω L : ℂ)) 1 (2 * g + 1) r₁ →
        HasMellinResidues (DiscreteMellin.riemannMellin (fun L : ℕ => Real.log L) fun L =>
            (gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ)) 1 (2 * g + 1) r₂ →
        HasMellinResidues (DiscreteMellin.riemannMellin (fun L : ℕ => Real.log L) fun L =>
            (gueThermalProductLn ev ![β₁] ω L *
              gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ)) 2 (2 * g) rμ →
        (defectGenus μ β₁ β₂ g : ℂ) = -rμ (2 * g) -
          ∑ p ∈ Finset.Icc (-1 : ℤ) (2 * g + 1), r₁ p * r₂ (2 * g - p) := by
  filter_upwards [(defect_headline_ln_cited hAGZ hJN ev hev hpair hquad hβ₁ hβ₂ hμ hφ hη
    hη6).2, growth_ln (Audit.weylGUEEigenvalueDensity_of_agz hAGZ) ev hev hpair hβ₁ hβ₂ μ]
    with ω hω hgr
  obtain ⟨⟨K₁, A₁, hA₁, hF₁⟩, ⟨K₂, A₂, hA₂, hF₂⟩, ⟨K₃, A₃, hA₃, hF₃⟩⟩ := hgr
  refine ⟨fun N => ⟨(hasMellinResidues_riemannMellin_log_iff hA₁ hF₁).2 (hω.1 N).1,
    (hasMellinResidues_riemannMellin_log_iff hA₂ hF₂).2 (hω.1 N).2.1,
    (hasMellinResidues_riemannMellin_log_iff hA₃ hF₃).2 (hω.1 N).2.2⟩,
    fun g r₁ r₂ rμ h₁ h₂ h₃ => hω.2 g r₁ r₂ rμ
      ((hasMellinResidues_riemannMellin_log_iff hA₁ hF₁).1 h₁)
      ((hasMellinResidues_riemannMellin_log_iff hA₂ hF₂).1 h₂)
      ((hasMellinResidues_riemannMellin_log_iff hA₃ hF₃).1 h₃)⟩

end MellinAveraging.Defect

#print axioms MellinAveraging.Defect.defect_headline_discrete_cited
#print axioms MellinAveraging.Defect.defect_headline_ln_cited
#print axioms MellinAveraging.Defect.defect_cylinder_ln_cited
#print axioms MellinAveraging.Defect.defectGenus_airy2correlator

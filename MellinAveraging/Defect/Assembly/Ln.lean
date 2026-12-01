import MellinAveraging.Defect.Assembly.NoLaw
import MellinAveraging.NaturalLog.Objects

/-!
# §6 assembly, step 2: the paper's convention `u_L = ln L`

The formalization of §6 uses `u′_L = log₂ L`; the paper uses `u_L = ln L = e^{S₀}`. With
`c = ln 2` (`NaturalLog.lnTwo`), `u_L = c u′_L`, and

* temperatures: `(2/u_L)^{2/3} = λ (2/u′_L)^{2/3}`, `λ = c^{-2/3}` (`NaturalLog.lnTempScale`), so
  `Z_L(β)` of the paper is the `log₂` partition function at `λβ` (`gueThermalProductLn_eq`);
* the tension: eq:kmu(L) `k_μ(L) = ⌊2μ (u_L/2)^{1/3} L^{2/3}⌋` with `u_L = ln L` (`kMuLn`) is the
  `log₂` prescription `PlateauDefect.kMu` at `c^{1/3} μ` (`lnTensionScale`, `kMuLn_eq`); in both,
  the extended-Airy separation is `σ = k/(2L^{2/3}) = μ (u/2)^{1/3}` with the respective `u`.
* the Airy side: `edgeTime β u = β (2/u)^{2/3}` and `sigmaOf μ u = μ (u/2)^{1/3}` are invariant
  under `(β, μ, u) ↦ (λβ, c^{1/3}μ, u/c)` (`edgeTime_ln`, `sigmaOf_ln`), hence so are the one-point
  Airy moments and the extended-Airy pair moment `m_μ(u)` of §6 (`pairMoment_ln`, `pairConn_ln`);
  by uniqueness of large-`u` expansions the coefficient of `u^{-k}` scales by `c^k`
  (`diskCoeff_ln`, `pairLaurent_ln`, `defectGenus_ln`);
* the Mellin transform: `M^{ln}(s) = c^s M^{log₂}(s)` (`NaturalLog.mellinLn_staircaseLn`) keeps the
  poles and multiplies the coefficient at `s = k` by `c^k` (`hasMellinPoles_ln`).

So the `ln` statement at `(β₁, β₂, μ)` is the `log₂` statement at `(λβ₁, λβ₂, c^{1/3}μ)` with all
coefficients rescaled by `c^k`, and the coefficients become exactly the Airy coefficients at
`(β₁, β₂, μ)` in the paper's normalization.

Also here: `HasMellinResidues`, the residue form of `HasMellinPoles` used in the headline.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MellinAveraging.PlateauDefect MellinAveraging.NaturalLog

noncomputable section

namespace MellinAveraging.Defect

/-! ## Residues -/

/-- **Mellin residues.** `M` continues meromorphically to `Re s < N + 1` with at most simple poles
at the integers `-n ≤ k ≤ N` and residue `r k` at `s = k`: on a left half plane (where the Mellin
integral converges) `M(s) = ∑_{k=-n}^{N} r_k/(s - k) + G(s)` with `G` holomorphic on
`Re s < N + 1`. Then `r k = Res_{s=k}` of the continuation (`HasMellinResidues.tendsto_residue`),
and the `r k` are determined by `M` (`HasMellinResidues.unique`). It is `HasMellinPoles` with
`g = -r` (`hasMellinResidues_iff`). -/
def HasMellinResidues (M : ℂ → ℂ) (n N : ℕ) (r : ℤ → ℂ) : Prop :=
  ∃ G : ℂ → ℂ, ∃ σ : ℝ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
    ∀ s : ℂ, s.re < σ → M s = ∑ k ∈ Finset.Icc (-(n : ℤ)) N, r k / (s - k) + G s

theorem hasMellinResidues_iff {M : ℂ → ℂ} {n N : ℕ} {r : ℤ → ℂ} :
    HasMellinResidues M n N r ↔ HasMellinPoles M n N (fun k => -r k) := by
  have e : ∀ s : ℂ, -∑ k ∈ Finset.Icc (-(n : ℤ)) N, -r k / (s - k) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) N, r k / (s - k) := fun s => by
    simp only [neg_div, Finset.sum_neg_distrib, neg_neg]
  unfold HasMellinResidues HasMellinPoles
  simp only [e]

/-- `r k` is the residue at `s = k` of the continuation `∑_j r_j/(s-j) + G(s)`. -/
theorem HasMellinResidues.tendsto_residue {M : ℂ → ℂ} {n N : ℕ} {r : ℤ → ℂ}
    (h : HasMellinResidues M n N r) :
    ∃ G : ℂ → ℂ, ∃ σ : ℝ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < σ → M s = ∑ k ∈ Finset.Icc (-(n : ℤ)) N, r k / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
        Tendsto (fun s : ℂ => (s - k) * (∑ j ∈ Finset.Icc (-(n : ℤ)) N, r j / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (r k)) := by
  obtain ⟨G, σ, hG, hM⟩ := h
  refine ⟨G, σ, hG, hM, fun k hk => ?_⟩
  have t := tendsto_residue_of_differentiableOn (f := fun j => -r j)
    (fun j hj => (Finset.mem_Icc.1 hj).2) hG hk
  simp only [neg_div, Finset.sum_neg_distrib, neg_neg] at t
  exact t

/-- The residues are determined by the transform. -/
theorem HasMellinResidues.unique {M : ℂ → ℂ} {n N : ℕ} {r r' : ℤ → ℂ}
    (h : HasMellinResidues M n N r) (h' : HasMellinResidues M n N r') :
    ∀ k ∈ Finset.Icc (-(n : ℤ)) N, r k = r' k := fun k hk =>
  neg_inj.1 (HasMellinPoles.unique (hasMellinResidues_iff.1 h) (hasMellinResidues_iff.1 h') k hk)

/-- `HasMellinPoles` only sees the coefficients on `[-n, N]`. -/
theorem hasMellinPoles_congr_coeff {M : ℂ → ℂ} {n N : ℕ} {g g' : ℤ → ℂ}
    (h : HasMellinPoles M n N g) (hg : ∀ k ∈ Finset.Icc (-(n : ℤ)) N, g k = g' k) :
    HasMellinPoles M n N g' := by
  obtain ⟨G, σ, hG, hM⟩ := h
  refine ⟨G, σ, hG, fun s hs => ?_⟩
  rw [hM s hs, Finset.sum_congr rfl fun k hk => by rw [hg k hk]]

/-- **Transport `log₂ → ln` of Mellin poles**: if the staircase transform `mellinOne (staircase F)`
(`u′ = log₂ L`) has coefficients `g′`, then `mellinLn (staircaseLn F)` (`u = ln L`) has the
coefficients `g k = c^k g′ k`. -/
theorem hasMellinPoles_ln {F : ℕ → ℂ} {n N : ℕ} {g' g : ℤ → ℂ}
    (h : HasMellinPoles (mellinOne (staircase F)) n N g')
    (hg : ∀ k ∈ Finset.Icc (-(n : ℤ)) N, g k = ((lnTwo ^ k : ℝ) : ℂ) * g' k) :
    HasMellinPoles (mellinLn (staircaseLn F)) n N g :=
  hasMellinPoles_congr_coeff (HasMellinPoles.scale lnTwo_pos h (fun s => mellinLn_staircaseLn F s))
    (fun k hk => by rw [hg k hk, ofReal_zpow_eq_cpow])

/-! ## The tension and the rank prescription in the `ln` convention -/

/-- `c^{1/3}`, `c = ln 2`: the tension `μ` of the paper (`u = ln L`) is the tension `c^{1/3} μ`
of the `log₂` formalization. -/
def lnTensionScale : ℝ := lnTwo ^ (1 / 3 : ℝ)

theorem lnTensionScale_pos : 0 < lnTensionScale := Real.rpow_pos_of_pos lnTwo_pos _

/-- **eq:kmu(L) in the paper's convention**: `k_μ(L) = ⌊2μ (u_L/2)^{1/3} L^{2/3}⌋` with
`u_L = ln L`; `r_μ(L) = L - k_μ(L)`. -/
def kMuLn (μ : ℝ) (L : ℕ) : ℕ :=
  ⌊2 * μ * (Real.log L / 2) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ)⌋₊

/-- `k_μ(L)` with `u_L = ln L` is `PlateauDefect.kMu` (`u′_L = log₂ L`) at the tension `c^{1/3} μ`. -/
theorem kMuLn_eq (μ : ℝ) (L : ℕ) : kMuLn μ L = kMu (lnTensionScale * μ) L := by
  unfold kMuLn kMu uRank lnTensionScale
  congr 1
  rw [log_eq_mul_logb, mul_div_assoc,
    Real.mul_rpow lnTwo_pos.le (div_nonneg (EdgeBounds.logb_two_nonneg L) zero_le_two)]
  ring

/-! ## The paper's partition functions -/

/-- `Z_L(β)` of the paper (`u_L = ln L`) is the `log₂` partition function at `λβ`. -/
theorem gueThermalProductLn_one {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (β : ℝ) (ω : Ω) (L : ℕ) :
    gueThermalProductLn ev ![β] ω L =
      gueThermalProduct ev (fun _ : Fin 1 => lnTempScale * β) ω L := by
  rw [gueThermalProductLn_eq]
  congr 1
  funext a
  fin_cases a
  rfl

/-! ## The Airy side under `(β, μ, u) ↦ (λβ, c^{1/3} μ, u/c)` -/

theorem edgeTime_ln (β : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    edgeTime (lnTempScale * β) (u / lnTwo) = edgeTime β u := by
  unfold edgeTime
  rw [two_div_div_rpow hu]
  linear_combination β * (2 / u) ^ ((2 : ℝ) / 3) * lnTempScale_mul

theorem sigmaOf_ln (μ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    sigmaOf (lnTensionScale * μ) (u / lnTwo) = sigmaOf μ u := by
  unfold sigmaOf lnTensionScale
  have hc : 0 < lnTwo ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos lnTwo_pos _
  rw [show u / lnTwo / 2 = (u / 2) / lnTwo by ring,
    Real.div_rpow (by positivity) lnTwo_pos.le]
  field_simp

/-- The connected extended-Airy pair moment of §6 is invariant under the change of convention. -/
theorem pairConn_ln (β₁ β₂ μ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    pairConn (lnTempScale * β₁) (lnTempScale * β₂) (lnTensionScale * μ) (u / lnTwo) =
      pairConn β₁ β₂ μ u := by
  unfold pairConn
  rw [edgeTime_ln β₁ hu, edgeTime_ln β₂ hu, sigmaOf_ln μ hu]

theorem lnTempScale_vec_one (β : ℝ) : (fun a => lnTempScale * ![β] a) = ![lnTempScale * β] := by
  funext a; fin_cases a; rfl

theorem airyMomentB_one_ln (β : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    AiryExpansion.airyMomentB ![lnTempScale * β] (u / lnTwo) = AiryExpansion.airyMomentB ![β] u := by
  rw [← lnTempScale_vec_one]
  exact airyMomentB_ln ![β] hu

/-- `m_μ(u)` of §6 is invariant under the change of convention. -/
theorem pairMoment_ln (β₁ β₂ μ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    pairMoment (lnTempScale * β₁) (lnTempScale * β₂) (lnTensionScale * μ) (u / lnTwo) =
      pairMoment β₁ β₂ μ u := by
  unfold pairMoment
  rw [airyMomentB_one_ln β₁ hu, airyMomentB_one_ln β₂ hu, pairConn_ln β₁ β₂ μ hu]

/-! ## The coefficients -/

/-- The one-point coefficients: `f_k(β) = c^k f_k(λβ)`. -/
theorem diskCoeff_ln {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : -1 ≤ k) :
    AiryExpansion.expCoeff (AiryExpansion.diskPhi β) 1 k =
      lnTwo ^ k * AiryExpansion.expCoeff (AiryExpansion.diskPhi (lnTempScale * β)) 1 k := by
  have hA := airyInputs_airyMomentB_one hβ
  have hB : AiryInputs (AiryExpansion.airyMomentB ![β]) 1 (fun k => lnTwo ^ k *
      AiryExpansion.expCoeff (AiryExpansion.diskPhi (lnTempScale * β)) 1 k) := by
    apply airyInputs_airyMomentB_ln
    rw [lnTempScale_vec_one]
    exact airyInputs_airyMomentB_one (mul_pos lnTempScale_pos hβ)
  exact AiryInputs.coeff_eq hA hB (by exact_mod_cast hk)

/-- The two-boundary coefficients of `m_μ`: `f_{μ,k}(β₁, β₂) = c^k f_{c^{1/3}μ, k}(λβ₁, λβ₂)`. -/
theorem pairLaurent_ln {β₁ β₂ μ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ) {k : ℤ}
    (hk : -2 ≤ k) :
    pairLaurent μ β₁ β₂ k = lnTwo ^ k *
      pairLaurent (lnTensionScale * μ) (lnTempScale * β₁) (lnTempScale * β₂) k := by
  have hA := pairMoment_airyInputs h₁ h₂ hμ
  have hB := airyInputs_congr (AiryInputs.comp_div (pairMoment_airyInputs
    (mul_pos lnTempScale_pos h₁) (mul_pos lnTempScale_pos h₂) (mul_pos lnTensionScale_pos hμ))
    lnTwo_pos lnTwo_le_one) (m' := pairMoment β₁ β₂ μ)
    (fun u hu => (pairMoment_ln β₁ β₂ μ (by linarith)).symm)
  exact AiryInputs.coeff_eq hA hB (by exact_mod_cast hk)

/-- **The defect amplitudes in the two conventions**:
`defectGenus μ β₁ β₂ g = c^{2g} defectGenus (c^{1/3}μ) (λβ₁) (λβ₂) g` — the genus-`g` amplitude
`e^{2gS₀} Z^{(μ)}_{g,2}` of the paper (`e^{S₀} = u = ln L`) is the `log₂` one at the rescaled
parameters, times `c^{2g}`. -/
theorem defectGenus_ln {β₁ β₂ μ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ) (g : ℕ) :
    defectGenus μ β₁ β₂ g = lnTwo ^ (2 * (g : ℤ)) *
      defectGenus (lnTensionScale * μ) (lnTempScale * β₁) (lnTempScale * β₂) g := by
  have hA := pairConn_airyInputs h₁ h₂ hμ
  have hB := airyInputs_congr (AiryInputs.comp_div (pairConn_airyInputs
    (mul_pos lnTempScale_pos h₁) (mul_pos lnTempScale_pos h₂) (mul_pos lnTensionScale_pos hμ))
    lnTwo_pos lnTwo_le_one) (m' := pairConn β₁ β₂ μ)
    (fun u hu => (pairConn_ln β₁ β₂ μ (by linarith)).symm)
  have h := AiryInputs.coeff_eq hA hB (k := 2 * (g : ℤ)) (by omega)
  simp only [defectLaurent_two_mul] at h
  exact h

end MellinAveraging.Defect

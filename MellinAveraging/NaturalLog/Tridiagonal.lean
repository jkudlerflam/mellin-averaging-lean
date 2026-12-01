import MellinAveraging.NaturalLog.Objects

/-!
# §4.1–4.2-type statements in the convention `u_L = ln L`

A generic transfer (`tridiagonal_ln_of_log2`) of any statement of the form of
`Final.tridiagonal_mellin_poles_final_JY` — about a staircase `S` (in `u′ = log₂ L`) and an Airy
target `m′` — to the staircase `S(u/c)` and the target `m′(u/c)` in `u = ln L`, `c = ln 2`:

* the expansion `m′(u′) ∼ ∑ f′_k u′^{-k}` becomes `m′(u/c) ∼ ∑ c^k f′_k u^{-k}`;
* the Mellin poles stay at `s = k` and the residues become `c^k f′_k` (`mellinLn`, from `ln 2`);
* the window average: the window `e^{-ηu}` (a length in `u`) is `c^{-1} e^{-(ηc)u′}` in `u′`, so the
  `ln` window average with profile `ψ` is the `log₂` window average with exponent `ηc` and profile
  `φ(x) = c ψ(cx)` (`smoothAvg_comp_div`). This `φ` is supported in `[-1,1]` (a `Profile`) when
  `ψ` is supported in `[-ln 2, ln 2]`; the `log₂` statements are stated for profiles supported in
  `[-1, 1]`, so the `ln` window statement is obtained for profiles supported in `[-ln 2, ln 2]`
  (any `η < 1/6`). The Mellin statement is unaffected (it holds for every profile);
* a rate `K (1+u′)^A e^{-κ u′^{1/3}}` becomes `K′ (1+u)^{|A|} e^{-κ c^{-1/3} u^{1/3}}`.

The window part is also available separately for an arbitrary rate (`smoothAvg_ln_bound`), and the
Mellin part for an arbitrary staircase (`mellin_poles_ln`), for later statements of a different
shape (e.g. a construction with band limit `Ω = e^m`).

`tridiagonal_ln_of_log2_airy` specializes to the targets `m′ = m_B(·; c^{-2/3}β)`, for which
`m′(u/c) = m_B(u; β)`; `tridiagonal_mellin_poles_final_JY_ln` applies it to the existing
deterministic construction with the `ln`-normalized Hamiltonians `(2/ln L)^{2/3} L^{1/6}(2√L - G_L)`.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace MellinAveraging.NaturalLog

/-! ## The window part -/

/-- **Window averages in the `ln` convention**: with `φ(x) = c ψ(cx)`,
`F̄^{ψ}_η[S(·/c)](u) = F̄^{φ}_{ηc}[S](u/c)`, `c = ln 2`. -/
theorem smoothAvg_ln (ψ : ℝ → ℝ) (η : ℝ) (S : ℝ → ℝ) (u : ℝ) :
    RankAverage.smoothAvg ψ η (fun v => S (v / lnTwo)) u =
      RankAverage.smoothAvg (fun x => lnTwo * ψ (lnTwo * x)) (η * lnTwo) S (u / lnTwo) := by
  rw [← smoothAvg_comp_div lnTwo_pos, rescale_profile_inv lnTwo_pos]

/-- Any window bound transfers: if `|F̄^{φ}_{ηc}[S](u′) - m′(u′)| ≤ R(u′)` for `u′ ≥ U`, then
`|F̄^{ψ}_η[S(·/c)](u) - m′(u/c)| ≤ R(u/c)` for `u ≥ cU`. -/
theorem smoothAvg_ln_bound {ψ : ℝ → ℝ} {η : ℝ} {S m' R : ℝ → ℝ} {U : ℝ}
    (h : ∀ u, U ≤ u →
      |RankAverage.smoothAvg (fun x => lnTwo * ψ (lnTwo * x)) (η * lnTwo) S u - m' u| ≤ R u)
    {u : ℝ} (hu : lnTwo * U ≤ u) :
    |RankAverage.smoothAvg ψ η (fun v => S (v / lnTwo)) u - m' (u / lnTwo)| ≤ R (u / lnTwo) := by
  rw [smoothAvg_ln]
  exact h _ (by rw [le_div_iff₀ lnTwo_pos]; linarith)

/-- The rate `K (1 + u/c)^A e^{-κ (u/c)^{1/3}}` is at most
`|K| c^{-|A|} (1 + u)^{|A|} e^{-κ c^{-1/3} u^{1/3}}` for `u ≥ 0`, `0 < c ≤ 1`. -/
theorem rate_rescale {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (K A κ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    K * (1 + u / c) ^ A * Real.exp (-κ * (u / c) ^ ((1 : ℝ) / 3)) ≤
      |K| * c⁻¹ ^ |A| * (1 + u) ^ |A| *
        Real.exp (-(κ * c⁻¹ ^ ((1 : ℝ) / 3)) * u ^ ((1 : ℝ) / 3)) := by
  have hexp : Real.exp (-κ * (u / c) ^ ((1 : ℝ) / 3)) =
      Real.exp (-(κ * c⁻¹ ^ ((1 : ℝ) / 3)) * u ^ ((1 : ℝ) / 3)) := by
    rw [Real.div_rpow hu hc.le, Real.inv_rpow hc.le, div_eq_mul_inv]
    ring_nf
  rw [hexp]
  have hci : 1 ≤ c⁻¹ := one_le_inv_iff₀.2 ⟨hc, hc1⟩
  have hB1 : 1 ≤ 1 + u / c := by have := div_nonneg hu hc.le; linarith
  have hB : 1 + u / c ≤ c⁻¹ * (1 + u) := by
    rw [div_eq_inv_mul, mul_add, mul_one]
    linarith
  have hpow : (1 + u / c) ^ A ≤ c⁻¹ ^ |A| * (1 + u) ^ |A| := by
    calc (1 + u / c) ^ A ≤ (1 + u / c) ^ |A| := Real.rpow_le_rpow_of_exponent_le hB1 (le_abs_self A)
      _ ≤ (c⁻¹ * (1 + u)) ^ |A| := Real.rpow_le_rpow (by linarith) hB (abs_nonneg A)
      _ = c⁻¹ ^ |A| * (1 + u) ^ |A| := Real.mul_rpow (by linarith) (by linarith)
  have hE : 0 < Real.exp (-(κ * c⁻¹ ^ ((1 : ℝ) / 3)) * u ^ ((1 : ℝ) / 3)) := Real.exp_pos _
  have hP : 0 ≤ (1 + u / c) ^ A := Real.rpow_nonneg (by linarith) A
  refine mul_le_mul_of_nonneg_right ?_ hE.le
  rw [mul_assoc |K|]
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) hP).trans
    (mul_le_mul_of_nonneg_left hpow (abs_nonneg K))

/-! ## The Mellin part -/

/-- **The Mellin part.** If `m′` has an expansion and, for every expansion `f′` of `m′`, the
staircase `S` has Mellin poles `f′_k` (in the format of `Final.lean`), then for every expansion
`f` of `m′(·/c)` the staircase `S(·/c)` has `ln`-Mellin poles `f_k` (`f_k = c^k f′_k`). -/
theorem mellin_poles_ln {S m' : ℝ → ℝ} {n : ℕ} {f₀ : ℤ → ℝ} (hf₀ : AiryInputs m' n f₀)
    (hP : ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -P → s.re < -n →
          mellinOne (fun v => (S v : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f₀ k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f₀ j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f₀ k : ℂ))))
    {f : ℤ → ℝ} (hf : AiryInputs (fun u => m' (u / lnTwo)) n f) :
    ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
      (∀ s : ℂ, s.re < -P → s.re < -n →
        mellinLn (fun u => (S (u / lnTwo) : ℂ)) s =
          -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
      ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
        Tendsto (fun s : ℂ =>
            (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
          (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  obtain ⟨P, hP⟩ := hP
  have hc := AiryInputs.comp_div hf₀ lnTwo_pos lnTwo_le_one
  refine ⟨P, fun N => ?_⟩
  obtain ⟨G, hG, hM, -⟩ := hP N
  exact shape_ln (fun s => mellinLn_comp_div (fun v => (S v : ℂ)) s)
    (by push_cast; exact le_rfl)
    (fun k hk => AiryInputs.coeff_eq hf hc (Finset.mem_Icc.1 hk).1) hG hM

/-! ## The combined statement -/

/-- **Generic transfer of a §4.1–4.2-type theorem to `u_L = ln L`.** Hypothesis `h`: the statement
in the form of `Final.tridiagonal_mellin_poles_final_JY` (for a staircase `S`, a target `m′`, a
rate exponent `κ`, every profile `φ` and every `0 < η′ < ln 2/6`). Conclusion: the same statement
for `S(u/c)`, `m′(u/c)`, the window `e^{-ηu}` with `0 < η < 1/6` and any profile `ψ` supported in
`[-ln 2, ln 2]`, the Mellin transform `mellinLn` from `u_2 = ln 2`, and the rate
`e^{-κ c^{-1/3} u^{1/3}}`. -/
theorem tridiagonal_ln_of_log2 {S m' : ℝ → ℝ} {n : ℕ} {κ : ℝ}
    (h : ∀ {φ φ' : ℝ → ℝ} {Φ Φ' η' : ℝ}, Profile φ φ' Φ Φ' → 0 < η' → η' < Real.log 2 / 6 →
      (∃ f : ℤ → ℝ, AiryInputs m' n f) ∧
      ∀ f : ℤ → ℝ, AiryInputs m' n f →
        (∃ K A U : ℝ, ∀ u, U ≤ u →
          |RankAverage.smoothAvg φ η' S u - m' u| ≤
            K * (1 + u) ^ A * Real.exp (-κ * u ^ ((1 : ℝ) / 3))) ∧
        ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
          (∀ s : ℂ, s.re < -P → s.re < -n →
            mellinOne (fun v => (S v : ℂ)) s =
              -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
          ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
            Tendsto (fun s : ℂ =>
                (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
              (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))))
    {ψ ψ' : ℝ → ℝ} {Ψ Ψ' η : ℝ} (hψ : Profile ψ ψ' Ψ Ψ')
    (hψsupp : ∀ y, Real.log 2 < |y| → ψ y = 0) (hη : 0 < η) (hη6 : η < 1 / 6) :
    (∃ f : ℤ → ℝ, AiryInputs (fun u => m' (u / lnTwo)) n f) ∧
    ∀ f : ℤ → ℝ, AiryInputs (fun u => m' (u / lnTwo)) n f →
      (∃ K A U : ℝ, ∀ u, U ≤ u →
        |RankAverage.smoothAvg ψ η (fun v => S (v / lnTwo)) u - m' (u / lnTwo)| ≤
          K * (1 + u) ^ A *
            Real.exp (-(κ * (Real.log 2)⁻¹ ^ ((1 : ℝ) / 3)) * u ^ ((1 : ℝ) / 3))) ∧
      ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -P → s.re < -n →
          mellinLn (fun u => (S (u / lnTwo) : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  have hφ := Profile.rescale hψ lnTwo_pos hψsupp
  obtain ⟨⟨f₀, hf₀⟩, hall⟩ := h hφ (mul_pos hη lnTwo_pos) (eta_ln hη6)
  obtain ⟨⟨K, A, U, hKAU⟩, hP⟩ := hall f₀ hf₀
  refine ⟨⟨_, AiryInputs.comp_div hf₀ lnTwo_pos lnTwo_le_one⟩, fun f hf => ⟨?_,
    mellin_poles_ln hf₀ hP hf⟩⟩
  refine ⟨|K| * lnTwo⁻¹ ^ |A|, |A|, max (lnTwo * U) 0, fun u hu => ?_⟩
  have hu0 : 0 ≤ u := le_of_max_le_right hu
  exact (smoothAvg_ln_bound hKAU (le_of_max_le_left hu)).trans
    (rate_rescale lnTwo_pos lnTwo_le_one K A κ hu0)

/-- **The same, with the Airy targets.** If the `log₂` statement holds for the staircase `S` with
target `m_B(·; c^{-2/3}β)` (the `log₂` theorem at temperatures `c^{-2/3}β`, i.e. for the
`ln`-normalized Hamiltonians at temperatures `β`), then the `ln` statement holds for `S(·/c)` with
target `m_B(u; β)`. -/
theorem tridiagonal_ln_of_log2_airy {S : ℝ → ℝ} {n : ℕ} {β : Fin n → ℝ} {κ : ℝ}
    (h : ∀ {φ φ' : ℝ → ℝ} {Φ Φ' η' : ℝ}, Profile φ φ' Φ Φ' → 0 < η' → η' < Real.log 2 / 6 →
      (∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB (fun a => lnTempScale * β a)) n f) ∧
      ∀ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB (fun a => lnTempScale * β a)) n f →
        (∃ K A U : ℝ, ∀ u, U ≤ u →
          |RankAverage.smoothAvg φ η' S u -
              AiryExpansion.airyMomentB (fun a => lnTempScale * β a) u| ≤
            K * (1 + u) ^ A * Real.exp (-κ * u ^ ((1 : ℝ) / 3))) ∧
        ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
          (∀ s : ℂ, s.re < -P → s.re < -n →
            mellinOne (fun v => (S v : ℂ)) s =
              -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
          ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
            Tendsto (fun s : ℂ =>
                (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
              (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))))
    {ψ ψ' : ℝ → ℝ} {Ψ Ψ' η : ℝ} (hψ : Profile ψ ψ' Ψ Ψ')
    (hψsupp : ∀ y, Real.log 2 < |y| → ψ y = 0) (hη : 0 < η) (hη6 : η < 1 / 6) :
    (∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f) ∧
    ∀ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f →
      (∃ K A U : ℝ, ∀ u, U ≤ u →
        |RankAverage.smoothAvg ψ η (fun v => S (v / lnTwo)) u - AiryExpansion.airyMomentB β u| ≤
          K * (1 + u) ^ A *
            Real.exp (-(κ * (Real.log 2)⁻¹ ^ ((1 : ℝ) / 3)) * u ^ ((1 : ℝ) / 3))) ∧
      ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -P → s.re < -n →
          mellinLn (fun u => (S (u / lnTwo) : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  have hm : ∀ u, 1 ≤ u → AiryExpansion.airyMomentB β u =
      AiryExpansion.airyMomentB (fun a => lnTempScale * β a) (u / lnTwo) :=
    fun u hu => (airyMomentB_ln β (by linarith)).symm
  obtain ⟨⟨f₀, hf₀⟩, hall⟩ := tridiagonal_ln_of_log2 h hψ hψsupp hη hη6
  refine ⟨⟨f₀, PlateauDefect.airyInputs_congr hf₀ hm⟩, fun f hf => ?_⟩
  obtain ⟨⟨K, A, U, hKAU⟩, hP⟩ :=
    hall f (PlateauDefect.airyInputs_congr hf fun u hu => (hm u hu).symm)
  refine ⟨⟨K, A, max U 0, fun u hu => ?_⟩, hP⟩
  rw [← airyMomentB_ln β (le_of_max_le_right hu)]
  exact hKAU u (le_of_max_le_left hu)

/-! ## Application: the existing deterministic construction with `ln`-normalized Hamiltonians -/

/-- `τ_L(β) = β (2/u_L)^{2/3}` with `u_L = ln L`. -/
def paperTauLn (β : ℝ) (L : ℕ) : ℝ := β * (2 / Real.log L) ^ ((2 : ℝ) / 3)

theorem paperTauLn_eq (β : ℝ) (L : ℕ) :
    paperTauLn β L = EdgeBounds.paperTau (lnTempScale * β) L := by
  rw [paperTauLn, EdgeBounds.paperTau, two_div_log_rpow]
  ring

open MellinAveraging.WhiteNoiseLimit in
/-- The thermal product `F_L = ∏_a Tr e^{-β_a H_L}` of the rank-`L` corner of the deterministic
tridiagonal matrix of `TridiagDE` (eq:cl-abprime), with the `ln`-normalized Hamiltonian
`H_L = (2/ln L)^{2/3} L^{1/6}(2√L - G_L)`. -/
def cornerFDELn (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : ℝ :=
  (TridiagDE.thermalZM (paperEdgeOp L) (TridiagDE.noiseMatDE C L)
    (fun a => paperTauLn (β a) L) 1).re

theorem cornerFDELn_eq (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) :
    cornerFDELn C β L = TridiagDE.cornerFDE C (fun a => lnTempScale * β a) L := by
  simp only [cornerFDELn, TridiagDE.cornerFDE, TridiagDE.cornerZDE, paperTauLn_eq]

/-- Its staircase in `u = ln L` is the `log₂` staircase at temperatures `c^{-2/3}β`, read at
`u/c`. -/
theorem rankExtensionLn_cornerFDELn (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (u : ℝ) :
    rankExtensionLn (cornerFDELn C β) u =
      TridiagDE.cornerStairDE C (fun a => lnTempScale * β a) (u / lnTwo) := by
  rw [rankExtensionLn_eq, TridiagDE.cornerStairDE]
  congr 1
  funext L
  exact cornerFDELn_eq C β L

/-- **§4.1–4.2 (final, `u_L = ln L`) for the existing deterministic construction**
(`Final.tridiagonal_mellin_poles_final_JY` through `tridiagonal_ln_of_log2_airy`): with the
`ln`-normalized Hamiltonians, the staircase `F(u) = F_{⌊e^u⌋}` of the thermal products has
`F̄_{B,η}(u) = m_B(u) + O(u^A e^{-κ′ u^{1/3}})`, `κ′ = (1/2)(ln 2/8)(2/3)^{1/3}(ln 2)^{-1/3}`, for the
window `e^{-ηu}`, `0 < η < 1/6`, and every profile supported in `[-ln 2, ln 2]`, and its Mellin
transform (from `u_2 = ln 2`) has poles at `s = k ≥ -n` with `-Res = f_{B,k}`, the coefficients of
`m_B(u)` in `1/u`, to every order.

Hypotheses: as `Final.tridiagonal_mellin_poles_final_JY` (all published), with the profile
supported in `[-ln 2, ln 2]` and `0 < η < 1/6`. -/
theorem tridiagonal_mellin_poles_final_JY_ln (hGen : AiryExpansion.AiryGenusExpansion)
    (hJY : BandWhite.PNTJohnstonYang) (hO : Literature.OlverUniformEdge)
    (hDE : Literature.DumitriuEdelmanGUE)
    {n : ℕ} (hn : 1 ≤ n) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {C : ℝ} (hC : 0 < C)
    (hC32 : 32 ≤ C ^ 2)
    {ψ ψ' : ℝ → ℝ} {Ψ Ψ' η : ℝ} (hψ : Profile ψ ψ' Ψ Ψ')
    (hψsupp : ∀ y, Real.log 2 < |y| → ψ y = 0) (hη : 0 < η) (hη6 : η < 1 / 6) :
    (∃ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f) ∧
    ∀ f : ℤ → ℝ, AiryInputs (AiryExpansion.airyMomentB β) n f →
      (∃ K A U : ℝ, ∀ u, U ≤ u →
        |RankAverage.smoothAvg ψ η (rankExtensionLn (cornerFDELn C β)) u -
            AiryExpansion.airyMomentB β u| ≤
          K * (1 + u) ^ A *
            Real.exp (-(min (1 / 2 : ℝ) (1 / 2) * (Real.log 2 / 8 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3)) *
              (Real.log 2)⁻¹ ^ ((1 : ℝ) / 3)) * u ^ ((1 : ℝ) / 3))) ∧
      ∃ P : ℕ, ∀ N : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | s.re < N + 1} ∧
        (∀ s : ℂ, s.re < -P → s.re < -n →
          mellinLn (fun u => (rankExtensionLn (cornerFDELn C β) u : ℂ)) s =
            -∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f k : ℂ) / (s - k) + G s) ∧
        ∀ k ∈ Finset.Icc (-(n : ℤ)) N,
          Tendsto (fun s : ℂ =>
              (s - k) * (-∑ j ∈ Finset.Icc (-(n : ℤ)) N, (f j : ℂ) / (s - j) + G s))
            (𝓝[≠] (k : ℂ)) (𝓝 (-(f k : ℂ))) := by
  have hβ' : ∀ a, 0 < lnTempScale * β a := fun a => mul_pos lnTempScale_pos (hβ a)
  have hS : rankExtensionLn (cornerFDELn C β) =
      fun u => TridiagDE.cornerStairDE C (fun a => lnTempScale * β a) (u / lnTwo) :=
    funext (rankExtensionLn_cornerFDELn C β)
  rw [hS]
  exact tridiagonal_ln_of_log2_airy
    (fun hφ hη' hη6' => Final.tridiagonal_mellin_poles_final_JY hGen hJY hO hDE hn _ hβ' hC hC32
      hφ hη' hη6') hψ hψsupp hη hη6

end MellinAveraging.NaturalLog

import MellinAveraging.Defect.Assembly.Ln
import MellinAveraging.DiscreteMellin

/-!
# §6 assembly, step 3: eq:MFB(s) with `u_L = ln L`

The paper's Mellin transform of a rank sequence is the Riemann sum eq:MFB(s),
`M_F(s) = ∑_{L > 1} (u_{L+1} - u_L) u_L^{s-1} F_L` with `u_L = ln L`, i.e.
`DiscreteMellin.riemannMellin (fun L => Real.log L) F`. For a sequence of polynomial growth in
`u_L` it differs from the staircase transform `NaturalLog.mellinLn (staircaseLn F)` by an entire
function on the half plane where both converge (`riemannMellin_log_sub_mellinLn`), so the two have
the same residues (`hasMellinResidues_riemannMellin_log_iff`).

* `riemannTerm_log`, `riemannMellin_log_eq`: `M^{ln}_F(s) = c^s M^{log₂}_F(s)` exactly (`c = ln 2`).
* `riemannMellin_log_sub_mellinLn`: the difference with the staircase transform is entire.
* `growth_ln`: for almost every array the three sequences of §6 grow polynomially in `u_L`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MellinAveraging.PlateauDefect MellinAveraging.NaturalLog MellinAveraging.DiscreteMellin

noncomputable section

namespace MellinAveraging.Defect

/-- The terms of eq:MFB(s) with `u_L = ln L` are `c^s` times those with `u′_L = log₂ L`. -/
theorem riemannTerm_log (F : ℕ → ℂ) (s : ℂ) (L : ℕ) :
    riemannTerm (fun L : ℕ => Real.log L) F s L = (lnTwo : ℂ) ^ s * riemannTerm log2Knots F s L := by
  simp only [riemannTerm, log2Knots]
  have hx := EdgeBounds.logb_two_nonneg L
  rw [log_eq_mul_logb ((L + 1 : ℕ) : ℝ), log_eq_mul_logb (L : ℝ), ← mul_sub, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg lnTwo_pos.le hx,
    ← cpow_sub_one_mul lnTwo_pos s]
  ring

/-- **eq:MFB(s) in the two conventions**: `M^{ln}_F(s) = c^s M^{log₂}_F(s)` for every `s`. -/
theorem riemannMellin_log_eq (F : ℕ → ℂ) (s : ℂ) :
    riemannMellin (fun L : ℕ => Real.log L) F s = (lnTwo : ℂ) ^ s * riemannMellin log2Knots F s := by
  unfold riemannMellin
  simp_rw [riemannTerm_log]
  exact tsum_mul_left

/-- **eq:MFB(s) and the staircase transform differ by an entire function** (`u_L = ln L`), for a
sequence with `‖F_L‖ ≤ K (1 + log₂ L)^A`, on `Re s < -A`. -/
theorem riemannMellin_log_sub_mellinLn {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + Real.logb 2 L) ^ A) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s : ℂ, s.re < -A →
      riemannMellin (fun L : ℕ => Real.log L) F s = mellinLn (staircaseLn F) s + E s := by
  obtain ⟨hE, hdiff⟩ := riemannMellin_sub_mellinOne_staircase hA hF
  refine ⟨fun s => (lnTwo : ℂ) ^ s * mellinCorrection log2Knots F s,
    fun s => ((differentiable_cpow_base lnTwo_pos) s).mul (hE s), fun s hs => ?_⟩
  rw [riemannMellin_log_eq, mellinLn_staircaseLn]
  simp only
  rw [← hdiff s hs]
  ring

/-- Residues are unchanged by adding an entire function on a left half plane. -/
theorem HasMellinResidues.add_entire {M M' E : ℂ → ℂ} {n N : ℕ} {r : ℤ → ℂ}
    (h : HasMellinResidues M n N r) (hE : Differentiable ℂ E) {A : ℝ}
    (hM : ∀ s : ℂ, s.re < A → M' s = M s + E s) : HasMellinResidues M' n N r := by
  obtain ⟨G, σ, hG, hMG⟩ := h
  refine ⟨G + E, min σ A, hG.add hE.differentiableOn, fun s hs => ?_⟩
  rw [hM s (lt_of_lt_of_le hs (min_le_right _ _)),
    hMG s (lt_of_lt_of_le hs (min_le_left _ _)), Pi.add_apply]
  ring

/-- **eq:MFB(s) (`u_L = ln L`) and `mellinLn (staircaseLn F)` have the same residues**, for a
sequence of polynomial growth in `u_L`. -/
theorem hasMellinResidues_riemannMellin_log_iff {F : ℕ → ℂ} {K A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ L, 2 ≤ L → ‖F L‖ ≤ K * (1 + Real.logb 2 L) ^ A) {n N : ℕ} {r : ℤ → ℂ} :
    HasMellinResidues (riemannMellin (fun L : ℕ => Real.log L) F) n N r ↔
      HasMellinResidues (mellinLn (staircaseLn F)) n N r := by
  obtain ⟨E, hE, hME⟩ := riemannMellin_log_sub_mellinLn hA hF
  constructor
  · intro h
    exact h.add_entire hE.neg (A := -A) fun s hs => by rw [hME s hs]; simp
  · intro h
    exact h.add_entire hE (A := -A) hME

/-! ## Growth of the §6 sequences -/

/-- A growth bound `|F_L| ≤ K (1 + log₂ L)^p` for `L ≥ 1` in the form of
`hasMellinResidues_riemannMellin_log_iff`. -/
theorem growth_form {F : ℕ → ℝ}
    (h : ∃ p : ℕ, ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → |F L| ≤ K * (1 + Real.logb 2 L) ^ p) :
    ∃ K A : ℝ, 0 ≤ A ∧ ∀ L, 2 ≤ L → ‖((F L : ℝ) : ℂ)‖ ≤ K * (1 + Real.logb 2 L) ^ A := by
  obtain ⟨p, K, hK⟩ := h
  exact ⟨K, p, Nat.cast_nonneg p, norm_ofReal_le_of_growth hK⟩

/-- **Polynomial growth of the three §6 sequences** (`u_L = ln L`): for almost every array,
`Z_L(β₁)`, `Z_{r_μ(L)}(β₂)` and their product are bounded by `K (1 + log₂ L)^A`. -/
theorem growth_ln (hW : Literature.WeylGUEEigenvalueDensity)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → Minors.CornerPairLaw P h (ev L') (ev L))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (μ : ℝ) :
    ∀ᵐ ω ∂P,
      (∃ K A : ℝ, 0 ≤ A ∧ ∀ L, 2 ≤ L →
        ‖(gueThermalProductLn ev ![β₁] ω L : ℂ)‖ ≤ K * (1 + Real.logb 2 L) ^ A) ∧
      (∃ K A : ℝ, 0 ≤ A ∧ ∀ L, 2 ≤ L →
        ‖(gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ)‖ ≤ K * (1 + Real.logb 2 L) ^ A) ∧
      (∃ K A : ℝ, 0 ≤ A ∧ ∀ L, 2 ≤ L →
        ‖(gueThermalProductLn ev ![β₁] ω L : ℂ) *
          (gueThermalProductLn ev ![β₂] ω (L - kMuLn μ L) : ℂ)‖ ≤
          K * (1 + Real.logb 2 L) ^ A) := by
  obtain ⟨p₁, h₁⟩ := Audit.Quad.gueThermalProduct_growth_noLaw hW ev hev hpair
    (fun _ : Fin 1 => lnTempScale * β₁) (fun _ => mul_pos lnTempScale_pos hβ₁)
  obtain ⟨p₂, h₂⟩ := growth_shifted (lnTensionScale * μ)
    (Audit.Quad.gueThermalProduct_growth_noLaw hW ev hev hpair
      (fun _ : Fin 1 => lnTempScale * β₂) (fun _ => mul_pos lnTempScale_pos hβ₂))
  filter_upwards [h₁, h₂] with ω hω₁ hω₂
  obtain ⟨K₁, hK₁⟩ := hω₁
  obtain ⟨K₂, hK₂⟩ := hω₂
  simp only [gueThermalProductLn_one, kMuLn_eq]
  have hu : ∀ L : ℕ, 0 ≤ 1 + Real.logb 2 L := fun L => by
    have := EdgeBounds.logb_two_nonneg L; linarith
  have a₁ : ∀ L : ℕ, 1 ≤ L → |gueThermalProduct ev (fun _ : Fin 1 => lnTempScale * β₁) ω L| ≤
      |K₁| * (1 + Real.logb 2 L) ^ p₁ := fun L hL =>
    (hK₁ L hL).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hu L) _))
  have a₂ : ∀ L : ℕ, 1 ≤ L → |gueThermalProduct ev (fun _ : Fin 1 => lnTempScale * β₂) ω
      (L - kMu (lnTensionScale * μ) L)| ≤ |K₂| * (1 + Real.logb 2 L) ^ p₂ := fun L hL =>
    (hK₂ L hL).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hu L) _))
  refine ⟨growth_form ⟨p₁, |K₁|, a₁⟩, growth_form ⟨p₂, |K₂|, a₂⟩, ?_⟩
  obtain ⟨K, A, hA, h⟩ := growth_form (F := fun L =>
      gueThermalProduct ev (fun _ : Fin 1 => lnTempScale * β₁) ω L *
        gueThermalProduct ev (fun _ : Fin 1 => lnTempScale * β₂) ω (L - kMu (lnTensionScale * μ) L))
    ⟨p₁ + p₂, |K₁| * |K₂|, fun L hL => by
      rw [abs_mul, pow_add]
      calc _ ≤ (|K₁| * (1 + Real.logb 2 L) ^ p₁) * (|K₂| * (1 + Real.logb 2 L) ^ p₂) :=
            mul_le_mul (a₁ L hL) (a₂ L hL) (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) (pow_nonneg (hu L) _))
        _ = _ := by ring⟩
  exact ⟨K, A, hA, fun L hL => by simpa only [Complex.ofReal_mul] using h L hL⟩

end MellinAveraging.Defect

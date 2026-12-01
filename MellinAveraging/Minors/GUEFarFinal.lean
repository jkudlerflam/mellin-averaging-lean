import MellinAveraging.Minors.EnvelopeThermal
import MellinAveraging.Minors.GUEFarComplex
import MellinAveraging.Main

/-!
# The far-separation covariance bound and `GUEInputs.cov`, from JN and the array model only

* `minorEnvelope_far`: `MinorEnvelope` for the paper's thermal weights in the far regime
  `k = L - L' ≥ L^{2/3}`, `2k ≤ L`, with `b = c = L'^{2/3}/k`, `θ = 1`,
  `Λ_L = K (2 + log₂ L)²` (`EnvelopeThermal`).
* `hfar_gueThermalProduct_of_JN`: the hypothesis `hfar` of `Main.cov_gueThermalProduct` for
  `F_{B,L} = ∏_a Z_L(β_a)` (`β_a > 0`).
* `gueThermalProduct_cov_of_JN`: **the field `GUEInputs.cov` for `F_{B,L}`**.
* `hfar_normSq_cZ_of_JN_law`: `hfar` for `F2 ω L = |Z_L(b_L)|²` with `Re b_L = β > 0`
  (for `plateauF2 β τ ev` take `bT = plateauTemp β τ`, `hre = plateauTemp_re β τ`).

Inputs throughout: `Literature.JohanssonNordenstamGUEMinors` (cited), the GUE law of each corner
(`hlaw`), and `CornerPairLaw` for every pair of corners (the array model).
-/

open MeasureTheory ProbabilityTheory Finset
open MellinAveraging.Literature

namespace MellinAveraging.Minors

lemma logb_le_two_add_logb {N L : ℕ} (hN : 1 ≤ N) (hNL : N ≤ L) :
    (Real.logb 2 N / 2) ^ 2 ≤ (2 + Real.logb 2 L) ^ 2 := by
  have h0 : 0 ≤ Real.logb 2 N := Real.logb_nonneg one_lt_two (by exact_mod_cast hN)
  have h1 : Real.logb 2 N ≤ Real.logb 2 L :=
    Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast (by omega : 0 < N))
      (by exact_mod_cast hNL)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma thermalK_nonneg {βlo : ℝ} (hβlo : 0 < βlo) (B : ℝ) : 0 ≤ thermalK βlo B := by
  unfold thermalK Ebig; positivity

lemma exists_pos_lower {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ βlo : ℝ, 0 < βlo ∧ ∀ a, βlo ≤ β a := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨1, one_pos, fun a => h.elim a⟩
  · obtain ⟨a₀, -, ha₀⟩ := Finset.exists_min_image univ β univ_nonempty
    exact ⟨β a₀, hβ a₀, fun a => ha₀ a (mem_univ a)⟩

/-- **`MinorEnvelope` in the far regime** for the paper's thermal weights. -/
theorem minorEnvelope_far {L L' : ℕ} (h1 : 1 ≤ L') (h2 : L' ≤ L) (h3 : 2 * (L - L') ≤ L)
    (h4 : (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ)) {n : ℕ} (β : Fin n → ℝ) {βlo : ℝ}
    (hβlo : 0 < βlo) (hβ : ∀ a, βlo ≤ β a) :
    MinorEnvelope L' L (fun a => thermalWeight L' (β a)) (fun a => thermalWeight L (β a))
      (cB L' (L - L')) (cB L' (L - L')) 1 (thermalK βlo (∑ a, β a) * (2 + Real.logb 2 L) ^ 2) := by
  set k := L - L' with hk
  have hk4 : 4 ≤ k := four_le_of_edge (r := L') (k := k) h1 (by omega)
    (by rw [show L' + k = L by omega]; exact h4)
  have hkr : k ≤ L' := by omega
  have hk23 : (L' : ℝ) ^ (2 / 3 : ℝ) ≤ k := by
    refine le_trans ?_ h4
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2) (by norm_num)
  have hL : L' + k = L := by omega
  have hmain := minorEnvelope_thermal (r := L') (k := k) h1 hk4 hkr hk23 β β
    (fun s hs => (levelBound_le_log h1 (by omega) hkr le_rfl (by omega) β hβlo hβ s hs).1)
    (fun s hs => (levelBound_le_log h1 (by omega) hkr (by omega) (by omega) β hβlo hβ s hs).1)
    (Λ := thermalK βlo (∑ a, β a) * (2 + Real.logb 2 L) ^ 2)
    (fun s hs => (levelBound_le_log h1 (by omega) hkr le_rfl (by omega) β hβlo hβ s hs).2.trans
      (mul_le_mul_of_nonneg_left (logb_le_two_add_logb h1 h2) (thermalK_nonneg hβlo _)))
    (fun s hs => (levelBound_le_log h1 (by omega) hkr (by omega) (by omega) β hβlo hβ s hs).2.trans
      (mul_le_mul_of_nonneg_left (logb_le_two_add_logb (by omega) hL.le)
        (thermalK_nonneg hβlo _)))
  rw [hL] at hmain
  exact hmain

/-- The off-diagonal factors `b = c = L'^{2/3}/k ≤ L^{2/3}/k`. -/
lemma hbc_far : ∃ B : ℝ, ∃ q : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
    (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
    0 ≤ cB L' (L - L') ∧ 0 ≤ cB L' (L - L') ∧
    cB L' (L - L') ≤ B * (2 + Real.logb 2 L) ^ q * ((L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ)) ∧
    cB L' (L - L') ≤ B * (2 + Real.logb 2 L) ^ q * ((L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ)) := by
  refine ⟨1, 0, fun L L' h1 h2 h3 h4 => ?_⟩
  have hk : 1 ≤ L - L' := by
    have := four_le_of_edge (r := L') (k := L - L') h1 (by omega)
      (by rw [show L' + (L - L') = L by omega]; exact h4)
    omega
  have hpos := (cB_pos h1 hk).le
  have hle : cB L' (L - L') ≤ 1 * (2 + Real.logb 2 L) ^ 0
      * ((L : ℝ) ^ ((2 : ℝ) / 3) / ((L - L' : ℕ) : ℝ)) := by
    rw [pow_zero, one_mul, one_mul]
    unfold cB
    gcongr
  exact ⟨hpos, hpos, hle, hle⟩

lemma one_le_thermalK_mul {βlo B : ℝ} (hβlo : 0 < βlo) {L : ℕ} (hL : 1 ≤ L) :
    1 ≤ thermalK βlo B * (2 + Real.logb 2 L) ^ 2 := by
  have h0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by exact_mod_cast hL)
  have hK : 2 ≤ thermalK βlo B := by
    unfold thermalK
    have : 0 ≤ 9 * (βlo / 2) ^ (-(3 / 2 : ℝ)) * Ebig B * (1 + 357 / βlo) := by
      unfold Ebig; positivity
    linarith
  have hu : 1 ≤ (2 + Real.logb 2 L) ^ 2 := one_le_pow₀ (by linarith)
  nlinarith

/-- **`hfar` of `Main.cov_gueThermalProduct`, from JN and the array model only.** -/
theorem hfar_gueThermalProduct_of_JN (hJN : JohanssonNordenstamGUEMinors) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => gueThermalProduct ev β ω L, fun ω => gueThermalProduct ev β ω L'; P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) := by
  obtain ⟨βlo, hβlo, hβle⟩ := exists_pos_lower β hβ
  have hrepr : ∀ L, (fun ω => gueThermalProduct ev β ω L)
      = fun ω => ∏ a, EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) (ev L ω) :=
    fun L => funext fun ω => gueThermalProduct_eq ev β ω L
  have hL2 : ∀ L, MemLp (fun ω => ∏ a, EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L)
      (ev L ω)) 2 P := fun L => by
    rw [← hrepr L]; exact memLp_gueThermalProduct ev hev hlaw β L
  obtain ⟨A₂, p₂, h⟩ := hfar_of_JN hJN ev hev β hL2 hpair le_rfl
    (fun L L' => cB L' (L - L')) (fun L L' => cB L' (L - L'))
    (fun L => thermalK βlo (∑ a, β a) * (2 + Real.logb 2 L) ^ 2) (A := thermalK βlo (∑ a, β a))
    (p := 2) (fun L hL => ⟨one_le_thermalK_mul hβlo hL, le_rfl⟩)
    (fun L L' h1 h2 h3 h4 => minorEnvelope_far h1 h2 h3 h4 β hβlo hβle) hbc_far
  refine ⟨A₂, p₂, fun L L' h1 h2 h3 h4 => ?_⟩
  rw [hrepr L, hrepr L']
  exact h L L' h1 h2 h3 h4

/-- **The field `GUEInputs.cov` for `F_{B,L} = ∏_a Z_L(β_a)`**, with only the cited
Johansson–Nordenstam theorem, the GUE law of each corner and the array model (`CornerPairLaw`)
as inputs. -/
theorem gueThermalProduct_cov_of_JN (hJN : JohanssonNordenstamGUEMinors) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ A : ℝ, ∃ p : ℕ, 0 ≤ A ∧ ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      |cov[fun ω => gueThermalProduct ev β ω L, fun ω => gueThermalProduct ev β ω L'; P]|
        ≤ A * (2 + Real.logb 2 L) ^ p *
          RankAverage.covEnvelope ((L : ℝ) ^ ((2 : ℝ) / 3)) (L - L') :=
  cov_gueThermalProduct ev hev hlaw β hβ (hfar_gueThermalProduct_of_JN hJN ev hev hlaw hpair β hβ)

/-- **`hfar` for `|Z_L(b_L)|²`, `Re b_L = β > 0`, from JN and the array model only.** For the
plateau form factor `plateauF2 β τ ev` take `bT = plateauTemp β τ`. -/
theorem hfar_normSq_cZ_of_JN_law (hJN : JohanssonNordenstamGUEMinors) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L)
    (hpair : ∀ L L' : ℕ, (h : L' ≤ L) → CornerPairLaw P h (ev L') (ev L))
    {β : ℝ} (hβ : 0 < β) (bT : ℕ → ℂ) (hre : ∀ L, (bT L).re = β) :
    ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L → 2 * (L - L') ≤ L →
      (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => ‖EdgeBounds.cZ L (bT L) (ev L ω)‖ ^ 2,
          fun ω => ‖EdgeBounds.cZ L' (bT L') (ev L' ω)‖ ^ 2; P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2) := by
  have hL2 : ∀ L, MemLp (fun ω => EdgeBounds.edgeTrace L (EdgeBounds.paperTau β L) (ev L ω) ^ 2)
      2 P := fun L => by
    have hm : Measurable fun ω => EdgeBounds.edgeTrace L (EdgeBounds.paperTau β L) (ev L ω) ^ 2 :=
      ((EdgeBounds.measurable_edgeTrace L _).comp (hev L)).pow_const 2
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    refine (integrable_comp_ev ev hev hlaw L (EdgeBounds.paperTau β L) 4).congr
      (ae_of_all _ fun ω => ?_)
    simp only
    ring
  have hβb : ∀ a : Fin 2, β ≤ (fun _ : Fin 2 => β) a := fun a => le_rfl
  exact hfar_normSq_cZ_of_JN hJN ev hev β bT hre hL2 hpair le_rfl
    (fun L L' => cB L' (L - L')) (fun L L' => cB L' (L - L'))
    (fun L => thermalK β (∑ _a : Fin 2, β) * (2 + Real.logb 2 L) ^ 2)
    (A := thermalK β (∑ _a : Fin 2, β)) (p := 2) (fun L hL => ⟨one_le_thermalK_mul hβ hL, le_rfl⟩)
    (fun L L' h1 h2 h3 h4 => minorEnvelope_far h1 h2 h3 h4 (fun _ : Fin 2 => β) hβ hβb)
    hbc_far

end MellinAveraging.Minors

import Mathlib
import MellinAveraging.I5Compare.DEGUELaw
import MellinAveraging.I5Compare.DEGUEEig
import MellinAveraging.Literature.RandomMatrix
import MellinAveraging.ZeroMode3
import MellinAveraging.ThermalMoments.EFBL
import MellinAveraging.EdgeBounds.Growth

/-!
# Thermal moments of the Dumitriu–Edelman model from the cited Dumitriu–Edelman theorem

For the random tridiagonal matrix `G = randTri x` with independent `N(0,1)` diagonal and
`χ_{2(j+1)}/√2` bonds (`x ∼ jointLaw diagLaw bondLawDE`) and the thermal product
`𝔷 = Π_a Tr e^{τ_a(G - 2√L)}`, `τ_a = σ_a L^{1/6}` (`thermProd`):

* **`integral_thermProd_pow_DE`** (with `integrable_thermProd_pow_DE`): `E 𝔷^k` is the GUE
  integral `∫ p_L (Π_a Z_L(σ_a))^k` (`EdgeBounds.gueEigDensity`, `EdgeBounds.edgeTrace`), for
  every real `σ` and every `k`, assuming `Literature.DumitriuEdelmanGUE`;
* **`integral_thermProd_pow_DE_le`**, **`integral_thermProd_sq_DE_le`**,
  **`integral_thermProd_DE_le`**: for `0 < σ_a ≤ 1`, `E 𝔷^k ≤ C_{kn} Σ_a (σ_a^{-3/2})^{kn}`,
  `C_q = q! e^e e^{q(q³/4 + 3q/4)}` (eq:momentbound);
* **`DE_thermProd_sub_airyMomentB`**: EFBL for the DE model,
  `|E 𝔷 - m_B(log₂ L)| ≤ A (2 + log₂ L)^p L^{-2/3}` at `τ_a = β_a (2/log₂ L)^{2/3} L^{1/6}`.

The transfer (`DE_integral_eq`) uses the literature statement on the bounded truncations
`min(F, n)` and monotone convergence on both sides, so integrability of the DE side is a
consequence, not an input.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Nat

noncomputable section

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

/-! ### Transfer of nonnegative symmetric test functions -/

lemma iSup_ofReal_min_mul {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) :
    ⨆ n : ℕ, ENNReal.ofReal (min a n * b) = ENNReal.ofReal (a * b) := by
  apply le_antisymm
  · exact iSup_le fun n =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hb)
  · refine le_iSup_of_le ⌈a⌉₊ ?_
    rw [min_eq_left (Nat.le_ceil a)]

lemma iSup_ofReal_min {a : ℝ} (ha : 0 ≤ a) :
    ⨆ n : ℕ, ENNReal.ofReal (min a n) = ENNReal.ofReal a := by
  simpa only [mul_one] using iSup_ofReal_min_mul ha zero_le_one

/-- **Transfer through Dumitriu–Edelman** for a nonnegative symmetric measurable test function
`F` with `F p_N` integrable: `F ∘ deEig` is integrable under `deCoordLaw N` and
`∫ F(λ(w)) dw = ∫ F p_N`. -/
theorem DE_integral_eq (hDE : Literature.DumitriuEdelmanGUE) {N : ℕ} (hN : 1 ≤ N)
    (F : (Fin N → ℝ) → ℝ) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hFs : Literature.IsSymmetricFun F)
    (hFint : Integrable (fun x => F x * EdgeBounds.gueEigDensity N x)
      (Measure.pi fun _ => volume)) :
    Integrable (fun w => F (deEig w)) (Literature.deCoordLaw N) ∧
      ∫ w, F (deEig w) ∂(Literature.deCoordLaw N) =
        ∫ x, F x * EdgeBounds.gueEigDensity N x ∂(Measure.pi fun _ => volume) := by
  set P := Literature.deCoordLaw N with hP
  set V : Measure (Fin N → ℝ) := Measure.pi fun _ => volume with hV
  set p := EdgeBounds.gueEigDensity N with hpdef
  have hp0 : ∀ x, 0 ≤ p x := EdgeBounds.gueEigDensity_nonneg N
  have hpm : Measurable p := ThermalMoments.measurable_gueEigDensity N
  have hpi : Integrable p V := EdgeBounds.integrable_gueEigDensity N
  have hev : Measurable (deEig : Literature.DECoord N → Fin N → ℝ) := measurable_deEig
  have hFe : Measurable fun w => F (deEig w) := hFm.comp hev
  have : IsProbabilityMeasure P := by
    rw [hP]
    unfold Literature.deCoordLaw
    infer_instance
  -- the literature statement on the truncations
  have hlit : ∀ n : ℕ, ∫ w, min (F (deEig w)) n ∂P = ∫ x, min (F x) n * p x ∂V := by
    intro n
    rw [← ZeroMode.gueExpect_eq_integral]
    refine hDE N hN (fun x => min (F x) n) (hFm.min measurable_const) ⟨n, fun x => ?_⟩
      (fun σ x => ?_) deEig hev isEigenvalueVectorR_deEig
    · rw [abs_of_nonneg (le_min (hF0 x) (Nat.cast_nonneg n))]
      exact min_le_right _ _
    · show min (F (x ∘ σ)) n = min (F x) n
      rw [hFs σ x]
  have hL : ∀ n : ℕ, ∫⁻ w, ENNReal.ofReal (min (F (deEig w)) n) ∂P =
      ∫⁻ x, ENNReal.ofReal (min (F x) n * p x) ∂V := by
    intro n
    have h1 : Integrable (fun w => min (F (deEig w)) n) P :=
      (integrable_const (n : ℝ)).mono' (hFe.min measurable_const).aestronglyMeasurable
        (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hF0 _) (Nat.cast_nonneg n))]
          exact min_le_right _ _)
    have h2 : Integrable (fun x => min (F x) n * p x) V :=
      (hpi.const_mul (n : ℝ)).mono' ((hFm.min measurable_const).mul hpm).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (le_min (hF0 _) (Nat.cast_nonneg n)) (hp0 x))]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hp0 x))
    rw [← ofReal_integral_eq_lintegral_ofReal h1
        (ae_of_all _ fun w => le_min (hF0 _) (Nat.cast_nonneg n)),
      ← ofReal_integral_eq_lintegral_ofReal h2
        (ae_of_all _ fun x => mul_nonneg (le_min (hF0 _) (Nat.cast_nonneg n)) (hp0 x)), hlit n]
  -- monotone convergence on both sides
  have hLeq : ∫⁻ w, ENNReal.ofReal (F (deEig w)) ∂P = ∫⁻ x, ENNReal.ofReal (F x * p x) ∂V := by
    have e1 : (fun w => ENNReal.ofReal (F (deEig w))) =
        fun w => ⨆ n : ℕ, ENNReal.ofReal (min (F (deEig w)) n) :=
      funext fun w => (iSup_ofReal_min (hF0 _)).symm
    have e2 : (fun x => ENNReal.ofReal (F x * p x)) =
        fun x => ⨆ n : ℕ, ENNReal.ofReal (min (F x) n * p x) :=
      funext fun x => (iSup_ofReal_min_mul (hF0 x) (hp0 x)).symm
    rw [e1, e2, lintegral_iSup (f := fun (n : ℕ) w => ENNReal.ofReal (min (F (deEig w)) n))
        (fun n => (hFe.min measurable_const).ennreal_ofReal)
        (fun m n hmn w => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hmn))),
      lintegral_iSup (f := fun (n : ℕ) x => ENNReal.ofReal (min (F x) n * p x))
        (fun n => ((hFm.min measurable_const).mul hpm).ennreal_ofReal)
        (fun m n hmn x => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.2 hmn)) (hp0 x)))]
    exact iSup_congr hL
  have hnn1 : 0 ≤ᵐ[P] fun w => F (deEig w) := ae_of_all _ fun w => hF0 _
  have hnn2 : 0 ≤ᵐ[V] fun x => F x * p x := ae_of_all _ fun x => mul_nonneg (hF0 x) (hp0 x)
  have hfin : ∫⁻ x, ENNReal.ofReal (F x * p x) ∂V < ⊤ :=
    (hasFiniteIntegral_iff_ofReal hnn2).1 hFint.2
  have hint : Integrable (fun w => F (deEig w)) P :=
    ⟨hFe.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn1).2 (hLeq ▸ hfin)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn1 hFe.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn2 (hFm.mul hpm).aestronglyMeasurable, hLeq]

/-! ### The thermal test function -/

theorem measurable_thermProd_randTri {L n : ℕ} (τ : Fin n → ℝ) (c : ℝ) :
    Measurable fun x : Fin L ⊕ Fin L → ℝ => thermProd τ c (randTri (L := L) x) :=
  measurable_of_tendsto_metrizable (fun K => (continuous_thermK_randTri τ c K).measurable)
    (tendsto_pi_nhds.2 fun x => tendsto_thermK τ c (randTri (L := L) x))

/-- `𝔷(deTridiag w) = Π_a Z_L(σ_a)(λ(w))` at `τ_a = σ_a L^{1/6}`, `c = 2√L`. -/
theorem thermProd_deTridiag {L n : ℕ} (σ : Fin n → ℝ) (w : Literature.DECoord L) :
    thermProd (fun a => σ a * (L : ℝ) ^ (1 / 6 : ℝ)) (2 * Real.sqrt L) (Literature.deTridiag w) =
      ∏ a, EdgeBounds.edgeTrace L (σ a) (deEig w) := by
  unfold thermProd
  refine prod_congr rfl fun a _ => ?_
  rw [trace_exp_smul_sub_eq (isHermitian_deTridiag w)]
  unfold EdgeBounds.edgeTrace EdgeBounds.edgeWeight deEig
  refine sum_congr rfl fun b _ => ?_
  congr 1

theorem measurable_prod_edgeTrace_pow (L : ℕ) {n : ℕ} (σ : Fin n → ℝ) (k : ℕ) :
    Measurable fun y : Fin L → ℝ => (∏ a, EdgeBounds.edgeTrace L (σ a) y) ^ k :=
  (Finset.measurable_prod _ fun a _ => EdgeBounds.measurable_edgeTrace L (σ a)).pow_const k

theorem isSymmetricFun_prod_edgeTrace_pow (L : ℕ) {n : ℕ} (σ : Fin n → ℝ) (k : ℕ) :
    Literature.IsSymmetricFun fun y : Fin L → ℝ => (∏ a, EdgeBounds.edgeTrace L (σ a) y) ^ k := by
  intro π x
  show (∏ a, EdgeBounds.edgeTrace L (σ a) (x ∘ π)) ^ k = (∏ a, EdgeBounds.edgeTrace L (σ a) x) ^ k
  congr 1
  refine prod_congr rfl fun a _ => ?_
  unfold EdgeBounds.edgeTrace
  exact Equiv.sum_comp π (fun b => EdgeBounds.edgeWeight L (σ a) (x b))

/-- `(Π_a Z_a)^k ≤ 1 + Σ_a Z_a^{kn}`, so `(Π_a Z_a)^k p` is integrable. -/
theorem integrable_prod_edgeTrace_pow_mul (L : ℕ) {n : ℕ} (σ : Fin n → ℝ) (k : ℕ) :
    Integrable (fun y => (∏ a, EdgeBounds.edgeTrace L (σ a) y) ^ k * EdgeBounds.gueEigDensity L y)
      (Measure.pi fun _ => volume) := by
  have hp := EdgeBounds.integrable_gueEigDensity L
  have hpow := fun a => ZeroMode.integrable_gueEigDensity_mul_edgeTrace_pow L (σ a) (k * n)
  have hupper : Integrable (fun y => EdgeBounds.gueEigDensity L y +
      ∑ a, EdgeBounds.gueEigDensity L y * EdgeBounds.edgeTrace L (σ a) y ^ (k * n))
      (Measure.pi fun _ => volume) :=
    hp.add (integrable_finsetSum _ fun a _ => hpow a)
  refine hupper.mono' ((measurable_prod_edgeTrace_pow L σ k).mul
    (ThermalMoments.measurable_gueEigDensity L)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hp0 := EdgeBounds.gueEigDensity_nonneg L y
  have hZ0 := fun a => EdgeBounds.edgeTrace_nonneg L (σ a) y
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg (prod_nonneg fun a _ => hZ0 a) k) hp0)]
  have hle := ZeroMode.prod_le_one_add_sum_pow (fun a => EdgeBounds.edgeTrace L (σ a) y ^ k)
    (fun a => pow_nonneg (hZ0 a) k)
  rw [Finset.prod_pow] at hle
  simp_rw [← pow_mul] at hle
  calc (∏ a, EdgeBounds.edgeTrace L (σ a) y) ^ k * EdgeBounds.gueEigDensity L y
      ≤ (1 + ∑ a, EdgeBounds.edgeTrace L (σ a) y ^ (k * n)) * EdgeBounds.gueEigDensity L y :=
        mul_le_mul_of_nonneg_right hle hp0
    _ = _ := by
        rw [add_mul, one_mul, sum_mul]
        congr 1
        exact sum_congr rfl fun a _ => mul_comm _ _

/-! ### Item 2: thermal moments of the DE model are GUE integrals -/

/-- Integrability and value of `E 𝔷^k` for the DE model. -/
theorem integrable_and_integral_thermProd_pow_DE (hDE : Literature.DumitriuEdelmanGUE) {L : ℕ}
    (hL : 1 ≤ L) {n : ℕ} (σ : Fin n → ℝ) (k : ℕ) :
    Integrable (fun x => thermProd (fun a => σ a * (L : ℝ) ^ (1 / 6 : ℝ)) (2 * Real.sqrt L)
        (randTri (L := L) x) ^ k) (jointLaw diagLaw bondLawDE) ∧
      ∫ x, thermProd (fun a => σ a * (L : ℝ) ^ (1 / 6 : ℝ)) (2 * Real.sqrt L)
        (randTri (L := L) x) ^ k
          ∂(jointLaw diagLaw bondLawDE) =
        ∫ y, EdgeBounds.gueEigDensity L y * (∏ a, EdgeBounds.edgeTrace L (σ a) y) ^ k
          ∂(Measure.pi fun _ => volume) := by
  set F : (Fin L → ℝ) → ℝ := fun y => (∏ a, EdgeBounds.edgeTrace L (σ a) y) ^ k with hF
  obtain ⟨hint, heq⟩ := DE_integral_eq hDE hL F (measurable_prod_edgeTrace_pow L σ k)
    (fun y => pow_nonneg (prod_nonneg fun a _ => EdgeBounds.edgeTrace_nonneg L (σ a) y) k)
    (isSymmetricFun_prod_edgeTrace_pow L σ k) (integrable_prod_edgeTrace_pow_mul L σ k)
  set g : (Fin L ⊕ Fin L → ℝ) → ℝ := fun x =>
    thermProd (fun a => σ a * (L : ℝ) ^ (1 / 6 : ℝ)) (2 * Real.sqrt L)
      (randTri (L := L) x) ^ k with hg
  have hgm : Measurable g := (measurable_thermProd_randTri _ _).pow_const k
  have hcomp : ∀ w, g (deToJoint w) = F (deEig w) := by
    intro w
    simp only [hg, hF, randTri_deToJoint, thermProd_deTridiag]
  rw [← map_deToJoint L]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hgm.aestronglyMeasurable measurable_deToJoint.aemeasurable]
    exact hint.congr (ae_of_all _ fun w => (hcomp w).symm)
  · rw [integral_map measurable_deToJoint.aemeasurable hgm.aestronglyMeasurable]
    simp_rw [hcomp]
    rw [heq]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

/-- **Item 2.** `E 𝔷^k` for the DE model is integrable. -/
theorem integrable_thermProd_pow_DE (hDE : Literature.DumitriuEdelmanGUE) {L : ℕ} (hL : 1 ≤ L)
    {n : ℕ} (σ : Fin n → ℝ) (k : ℕ) :
    Integrable (fun x => thermProd (fun a => σ a * (L : ℝ) ^ (1 / 6 : ℝ)) (2 * Real.sqrt L)
        (randTri (L := L) x) ^ k) (jointLaw diagLaw bondLawDE) :=
  (integrable_and_integral_thermProd_pow_DE hDE hL σ k).1

/-- **Item 2.** `E 𝔷^k = ∫ p_L (Π_a Z_L(σ_a))^k` for the DE model (any real `σ`, any `k`). -/
theorem integral_thermProd_pow_DE (hDE : Literature.DumitriuEdelmanGUE) {L : ℕ} (hL : 1 ≤ L)
    {n : ℕ} (σ : Fin n → ℝ) (k : ℕ) :
    ∫ x, thermProd (fun a => σ a * (L : ℝ) ^ (1 / 6 : ℝ)) (2 * Real.sqrt L)
        (randTri (L := L) x) ^ k
        ∂(jointLaw diagLaw bondLawDE) =
      ∫ y, EdgeBounds.gueEigDensity L y * (∏ a, EdgeBounds.edgeTrace L (σ a) y) ^ k
        ∂(Measure.pi fun _ => volume) :=
  (integrable_and_integral_thermProd_pow_DE hDE hL σ k).2

/-! ### Item 3: moment bounds -/

/-- `Π_a Z_a ≤ Σ_a Z_a^n` for `n ≥ 1` factors `Z ≥ 0`. -/
theorem prod_le_sum_pow {n : ℕ} (hn : 1 ≤ n) (Z : Fin n → ℝ) (hZ : ∀ a, 0 ≤ Z a) :
    ∏ a, Z a ≤ ∑ a, Z a ^ n := by
  obtain ⟨a0, -, ha0⟩ := Finset.exists_max_image univ Z (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
  have h1 : ∏ a, Z a ≤ ∏ _a : Fin n, Z a0 :=
    Finset.prod_le_prod₀ (fun a _ => hZ a) (fun a ha => ha0 a ha)
  rw [prod_const, card_univ, Fintype.card_fin] at h1
  have h2 : Z a0 ^ n ≤ ∑ a, Z a ^ n :=
    single_le_sum (f := fun a => Z a ^ n) (fun a _ => pow_nonneg (hZ a) n) (mem_univ a0)
  linarith

/-- **eq:momentbound for the DE model**: for `0 < σ_a ≤ 1`,
`E 𝔷^k ≤ C_{kn} Σ_a (σ_a^{-3/2})^{kn}`, `C_q = q! e^e e^{q(q³/4 + 3q/4)}`. -/
theorem integral_thermProd_pow_DE_le (hDE : Literature.DumitriuEdelmanGUE) {L : ℕ} (hL : 1 ≤ L)
    {n : ℕ} (hn : 1 ≤ n) (σ : Fin n → ℝ) (hσ : ∀ a, 0 < σ a ∧ σ a ≤ 1) (k : ℕ) :
    ∫ x, thermProd (fun a => σ a * (L : ℝ) ^ (1 / 6 : ℝ)) (2 * Real.sqrt L)
        (randTri (L := L) x) ^ k
        ∂(jointLaw diagLaw bondLawDE) ≤
      ((k * n) ! : ℝ) * Real.exp (Real.exp 1) *
          Real.exp ((k * n : ℕ) * (((k * n : ℕ) : ℝ) ^ 3 / 4 + 3 * (k * n : ℕ) / 4)) *
        ∑ a, (σ a ^ (-(3 / 2 : ℝ))) ^ (k * n) := by
  rw [integral_thermProd_pow_DE hDE hL σ k]
  have hpow := fun a =>
    ZeroMode.integrable_gueEigDensity_mul_edgeTrace_pow L (σ a) (k * n)
  have hleft : Integrable (fun y => EdgeBounds.gueEigDensity L y *
      (∏ a, EdgeBounds.edgeTrace L (σ a) y) ^ k) (Measure.pi fun _ => volume) :=
    (integrable_prod_edgeTrace_pow_mul L σ k).congr (ae_of_all _ fun y => mul_comm _ _)
  calc ∫ y, EdgeBounds.gueEigDensity L y * (∏ a, EdgeBounds.edgeTrace L (σ a) y) ^ k
        ∂(Measure.pi fun _ => volume)
      ≤ ∫ y, ∑ a, EdgeBounds.gueEigDensity L y * EdgeBounds.edgeTrace L (σ a) y ^ (k * n)
        ∂(Measure.pi fun _ => volume) := by
        refine integral_mono hleft (integrable_finsetSum _ fun a _ => hpow a) fun y => ?_
        have hp0 := EdgeBounds.gueEigDensity_nonneg L y
        have hZ0 := fun a => EdgeBounds.edgeTrace_nonneg L (σ a) y
        have hle := prod_le_sum_pow hn (fun a => EdgeBounds.edgeTrace L (σ a) y ^ k)
          (fun a => pow_nonneg (hZ0 a) k)
        rw [Finset.prod_pow] at hle
        simp_rw [← pow_mul] at hle
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hle hp0
    _ = ∑ a, ∫ y, EdgeBounds.gueEigDensity L y * EdgeBounds.edgeTrace L (σ a) y ^ (k * n)
        ∂(Measure.pi fun _ => volume) := integral_finset_sum _ fun a _ => hpow a
    _ ≤ ∑ a, ((k * n) ! : ℝ) * Real.exp (Real.exp 1) *
          Real.exp ((k * n : ℕ) * (((k * n : ℕ) : ℝ) ^ 3 / 4 + 3 * (k * n : ℕ) / 4)) *
          (σ a ^ (-(3 / 2 : ℝ))) ^ (k * n) :=
        sum_le_sum fun a _ =>
          EdgeBounds.integral_gueEigDensity_mul_edgeTrace_pow_le L (hσ a).1 (hσ a).2 (k * n)
    _ = _ := by rw [Finset.mul_sum]

/-- **Item 3, second moment**: `E 𝔷² ≤ C_{2n} Σ_a (σ_a^{-3/2})^{2n}` for `0 < σ_a ≤ 1`. -/
theorem integral_thermProd_sq_DE_le (hDE : Literature.DumitriuEdelmanGUE) {L : ℕ} (hL : 1 ≤ L)
    {n : ℕ} (hn : 1 ≤ n) (σ : Fin n → ℝ) (hσ : ∀ a, 0 < σ a ∧ σ a ≤ 1) :
    ∫ x, thermProd (fun a => σ a * (L : ℝ) ^ (1 / 6 : ℝ)) (2 * Real.sqrt L)
        (randTri (L := L) x) ^ 2
        ∂(jointLaw diagLaw bondLawDE) ≤
      ((2 * n) ! : ℝ) * Real.exp (Real.exp 1) *
          Real.exp ((2 * n : ℕ) * (((2 * n : ℕ) : ℝ) ^ 3 / 4 + 3 * (2 * n : ℕ) / 4)) *
        ∑ a, (σ a ^ (-(3 / 2 : ℝ))) ^ (2 * n) :=
  integral_thermProd_pow_DE_le hDE hL hn σ hσ 2

/-- **Item 3, first moment**: `E 𝔷 ≤ C_n Σ_a (σ_a^{-3/2})^n` for `0 < σ_a ≤ 1`. -/
theorem integral_thermProd_DE_le (hDE : Literature.DumitriuEdelmanGUE) {L : ℕ} (hL : 1 ≤ L)
    {n : ℕ} (hn : 1 ≤ n) (σ : Fin n → ℝ) (hσ : ∀ a, 0 < σ a ∧ σ a ≤ 1) :
    ∫ x, thermProd (fun a => σ a * (L : ℝ) ^ (1 / 6 : ℝ)) (2 * Real.sqrt L)
        (randTri (L := L) x)
        ∂(jointLaw diagLaw bondLawDE) ≤
      (n ! : ℝ) * Real.exp (Real.exp 1) *
          Real.exp ((n : ℝ) * ((n : ℝ) ^ 3 / 4 + 3 * n / 4)) *
        ∑ a, (σ a ^ (-(3 / 2 : ℝ))) ^ n := by
  have h := integral_thermProd_pow_DE_le hDE hL hn σ hσ 1
  simp only [pow_one, one_mul] at h
  exact h

/-! ### Item 4: EFBL for the DE model -/

/-- **EFBL for the Dumitriu–Edelman model**: at `τ_a = β_a (2/log₂ L)^{2/3} L^{1/6}`,
`|E 𝔷 - m_B(log₂ L)| ≤ A (2 + log₂ L)^p L^{-2/3}` for `L ≥ 2`, assuming
`Literature.OlverUniformEdge` and `Literature.DumitriuEdelmanGUE`. -/
theorem DE_thermProd_sub_airyMomentB (hO : Literature.OlverUniformEdge)
    (hDE : Literature.DumitriuEdelmanGUE) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) :
    ∃ A : ℝ, ∃ p : ℕ, ∀ L : ℕ, 2 ≤ L →
      |∫ x, thermProd (fun a => EdgeBounds.paperTau (β a) L * (L : ℝ) ^ (1 / 6 : ℝ))
            (2 * Real.sqrt L) (randTri (L := L) x) ∂(jointLaw diagLaw bondLawDE) -
          AiryExpansion.airyMomentB β (Real.logb 2 L)| ≤
        A * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(2 : ℝ) / 3) := by
  set P : Measure ((L : ℕ) → Fin L → ℝ) := Measure.infinitePi EdgeBounds.gueEigLaw with hP
  have hev : ∀ L, Measurable fun ω : (L : ℕ) → Fin L → ℝ => ω L := fun L => measurable_pi_apply L
  have hlaw : ∀ L, P.map (fun ω => ω L) = EdgeBounds.gueEigLaw L :=
    fun L => Measure.infinitePi_map_eval _ L
  obtain ⟨A, p, h⟩ := ThermalMoments.gueInputs_mean hO (P := P)
    (fun L (ω : (L : ℕ) → Fin L → ℝ) => ω L) hev hlaw β hβ
  refine ⟨A, p, fun L hL => ?_⟩
  have h1 := h L (by omega)
  have e1 := integral_thermProd_pow_DE hDE (by omega : 1 ≤ L)
    (fun a => EdgeBounds.paperTau (β a) L) 1
  simp only [pow_one] at e1
  rw [e1]
  have e2 := ThermalMoments.integral_comp_ev (P := P)
    (fun L (ω : (L : ℕ) → Fin L → ℝ) => ω L) hev hlaw L
    (fun y => ∏ a, EdgeBounds.edgeTrace L (EdgeBounds.paperTau (β a) L) y)
    (Finset.measurable_prod _ fun a _ => EdgeBounds.measurable_edgeTrace L _)
  rw [← e2]
  exact h1

end MellinAveraging.I5Compare

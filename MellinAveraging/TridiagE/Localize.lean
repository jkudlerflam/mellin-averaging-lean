import Mathlib
import MellinAveraging.TridiagE.Size
import MellinAveraging.TridiagDE.Localize

/-!
# Localization of one rank window, §4.1 matrix with `Ω = e^m` (shadowing `TridiagDE.Localize`)

As `TridiagDE.Localize`, for `TridiagE.Model`: the near cells are good off `cornerBadDE` when
the near sites lie in the band `k` (`e^{(8k)³} ≤ y`, `y + 1 < e^{(8(k+1))³}`); the noise sums are
`e^k MbandDE k`-Lipschitz; `hPre_DE_at` keeps its form.
-/

open MeasureTheory Set

noncomputable section

namespace MellinAveraging.TridiagE

open MellinAveraging.CornerPhase MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerInputs MellinAveraging.WhiteNoiseLimit.CornerModel
  MellinAveraging.TridiagDE

/-- The staircase at the centre `edgeU y` is the corner of the rank `edgeRank y`. -/
theorem cornerStairDE_edgeU (C : ℝ) {n : ℕ} (β : Fin n → ℝ) {y : ℝ} (hy : 0 < y) :
    cornerStairDE C β (EdgeWindow.edgeU y) = cornerFDE C β (EdgeWindow.edgeRank y) := by
  unfold cornerStairDE RankAverage.rankExtension EdgeWindow.edgeRank
  rw [two_rpow_edgeU hy]

/-- `𝔷_L` is entire. -/
lemma differentiable_cornerZDE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) (L : ℕ) :
    Differentiable ℂ (cornerZDE C β L) :=
  BondNoise.differentiable_thermalZM _ _ _

/-- The pruned fraction of the window `√y` is at most twice that of the window `√(2y)`. -/
lemma prunedFractionDE_le_two (k : ℕ) (C : ℝ) {y : ℝ} (hy : 0 < y) (y₀ x₀ : ℝ) :
    prunedFractionDE k C y y₀ x₀ ≤ 2 * prunedFractionDE k C (2 * y) y₀ x₀ := by
  unfold prunedFractionDE
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hle : Real.sqrt y ≤ Real.sqrt (2 * y) := Real.sqrt_le_sqrt (by linarith)
  refine (rankMeasure_real_le_of_le hs hle _).trans ?_
  have hr : Real.sqrt (2 * y) / Real.sqrt y ≤ 2 := by
    rw [Real.sqrt_mul (by norm_num), mul_div_assoc, div_self hs.ne', mul_one]
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact mul_le_mul_of_nonneg_right hr measureReal_nonneg

/-- **Per-window localization** for the site + bond corner (`WhiteNoiseLimit.localize_of_route`
on the rank window `(y₀, y₀ + √y]`): the window average of the staircase is the window average of
`P`, up to the Cauchy truncation error `A/2^d`, the edge-region error `e_loc`, and the bad ranks of
total fraction `ρ = Σ_{x₀} prunedFractionDE`: `A ρ + √(M ρ)`. -/
theorem corner_localize_window_DE (C : ℝ) {n : ℕ} (β : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 3 ≤ y₀) (hy₀k : (2 : ℝ) ^ ((8 * k) ^ 3 - 2) ≤ 2 * y₀ / 3)
    (P : ℝ → ℝ) (hPm : Measurable P) {B : ℝ} (hPb : ∀ x, |P x| ≤ B) (d : ℕ) (xs : Finset ℝ)
    {A e_loc M : ℝ} (he : 0 ≤ e_loc)
    (hbd : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBadDE k C xs → ∀ v : ℂ, ‖v‖ ≤ 2 →
      ‖cornerZDE C β (EdgeWindow.edgeRank x) v‖ ≤ A)
    (hPre : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBadDE k C xs →
      |P x - (∑ j ∈ Finset.range (d + 1),
        PrimeNoise.taylorCoeff (cornerZDE C β (EdgeWindow.edgeRank x)) j).re| ≤ e_loc)
    (hFA : ∀ x ∈ Ioc y₀ (y₀ + Real.sqrt y), |cornerFDE C β (EdgeWindow.edgeRank x)| ≤ A)
    (hM : (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, P x ^ 2 ≤ M) :
    |EdgeWindow.windowAvg (cornerStairDE C β) (Real.sqrt y) y₀ -
        (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, P x| ≤
      A / 2 ^ d + e_loc + A * (∑ x₀ ∈ xs, prunedFractionDE k C y y₀ x₀) +
        Real.sqrt M * Real.sqrt (∑ x₀ ∈ xs, prunedFractionDE k C y y₀ x₀) := by
  have hW : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have : IsProbabilityMeasure (PrimeNoise.rankMeasure y₀ (Real.sqrt y)) :=
    PrimeNoise.rankMeasure_isProbability hW
  have hend : y₀ + Real.sqrt y ∈ Ioc y₀ (y₀ + Real.sqrt y) := ⟨by linarith, le_rfl⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hFA _ hend)
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, F = (Ioc y₀ (y₀ + Real.sqrt y)).indicator
      fun x => cornerFDE C β (EdgeWindow.edgeRank x) := ⟨_, rfl⟩
  have hFb : ∀ x, |F x| ≤ A := by
    intro x
    by_cases hx : x ∈ Ioc y₀ (y₀ + Real.sqrt y)
    · rw [hFdef, Set.indicator_of_mem hx]; exact hFA x hx
    · rw [hFdef, Set.indicator_of_notMem hx, abs_zero]; exact hA0
  have hFm : Measurable F := by
    rw [hFdef]
    exact ((measurable_from_nat (f := cornerFDE C β)).comp
      EdgeWindow.measurable_edgeRank).indicator measurableSet_Ioc
  have hFi : Integrable F (PrimeNoise.rankMeasure y₀ (Real.sqrt y)) :=
    Integrable.of_bound hFm.aestronglyMeasurable A
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFb x)
  have hPi : Integrable P (PrimeNoise.rankMeasure y₀ (Real.sqrt y)) :=
    Integrable.of_bound hPm.aestronglyMeasurable _
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hPb x)
  have hP2i : Integrable (fun x => P x ^ 2) (PrimeNoise.rankMeasure y₀ (Real.sqrt y)) :=
    Integrable.of_bound (hPm.pow_const 2).aestronglyMeasurable _
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hPb x) 2)
  have hBm : MeasurableSet (cornerBadDE k C xs ∪ (Ioc y₀ (y₀ + Real.sqrt y))ᶜ) :=
    (measurableSet_cornerBadDE k C xs).union measurableSet_Ioc.compl
  have hnotB : ∀ x ∉ cornerBadDE k C xs ∪ (Ioc y₀ (y₀ + Real.sqrt y))ᶜ,
      x ∈ Ioc y₀ (y₀ + Real.sqrt y) ∧ x ∉ cornerBadDE k C xs := by
    intro x hx
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hx
    exact ⟨hx.2, hx.1⟩
  have hFint : ∫ x, F x ∂(PrimeNoise.rankMeasure y₀ (Real.sqrt y)) =
      EdgeWindow.windowAvg (cornerStairDE C β) (Real.sqrt y) y₀ := by
    rw [PrimeNoise.integral_rankMeasure hW, EdgeWindow.windowAvg]
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [hFdef, Set.indicator_of_mem hx, cornerStairDE_edgeU C β (by linarith [hx.1])]
  have hPint : ∫ x, P x ∂(PrimeNoise.rankMeasure y₀ (Real.sqrt y)) =
      (Real.sqrt y)⁻¹ * ∫ x in y₀..y₀ + Real.sqrt y, P x :=
    PrimeNoise.integral_rankMeasure hW _
  have hM' : ∫ x, P x ^ 2 ∂(PrimeNoise.rankMeasure y₀ (Real.sqrt y)) ≤ M := by
    rw [PrimeNoise.integral_rankMeasure hW (fun x => P x ^ 2)]
    exact hM
  have hM0 : 0 ≤ M := (integral_nonneg fun x => sq_nonneg (P x)).trans hM'
  have hBS : (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real
      (cornerBadDE k C xs ∪ (Ioc y₀ (y₀ + Real.sqrt y))ᶜ) ≤
      ∑ x₀ ∈ xs, prunedFractionDE k C y y₀ x₀ := by
    calc _ ≤ (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (cornerBadDE k C xs) +
          (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (Ioc y₀ (y₀ + Real.sqrt y))ᶜ :=
          measureReal_union_le _ _
      _ = (PrimeNoise.rankMeasure y₀ (Real.sqrt y)).real (cornerBadDE k C xs) := by
          rw [rankMeasure_compl_window, add_zero]
      _ ≤ _ := measureReal_cornerBadDE_le hk hy hy₀ hy₀k xs
  have hS0 : 0 ≤ ∑ x₀ ∈ xs, prunedFractionDE k C y y₀ x₀ := measureReal_nonneg.trans hBS
  refine le_add_sqrt_mul_sqrt_of_forall hS0 hM0 fun lam hlam => ?_
  have h := WhiteNoiseLimit.localize_of_route (ρ := PrimeNoise.rankMeasure y₀ (Real.sqrt y))
    (fun x => cornerZDE C β (EdgeWindow.edgeRank x)) d hFi hPi hP2i hBm (R' := 3) (by norm_num) he
    (fun x _ => (differentiable_cornerZDE C β _).differentiableOn)
    (fun x hx => hbd x (hnotB x hx).1 (hnotB x hx).2)
    (fun x hx => by rw [hFdef, Set.indicator_of_mem (hnotB x hx).1]; rfl)
    (fun x hx => hPre x (hnotB x hx).1 (hnotB x hx).2)
    hFb hM' hlam
  rw [hFint, hPint] at h
  refine h.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hBS hA0
  have h2 := mul_le_mul_of_nonneg_left hBS hlam.le
  linarith

/-- Moving the position by the edge `e` moves `e` into the phases (site sum). -/
lemma V0DE_shift (k : ℕ) (e y : ℝ) : V0DE k y = noiseV k (edgePhaseDE k e) (y - e) := by
  unfold V0DE noiseV edgePhaseDE
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Pi.zero_apply, add_zero]
  congr 2
  ring

/-- Moving the position by the edge `e` moves `e` into the phases (bond sum). -/
lemma W0DE_shift (k : ℕ) (e y : ℝ) : W0DE k y = noiseW k (edgePhaseDE k e) (y - e) := by
  unfold W0DE noiseW edgePhaseDE
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Pi.zero_apply, add_zero]
  congr 2
  ring

lemma continuous_noiseV (k : ℕ) (θ : primeWindowDE k → ℝ) : Continuous (noiseV k θ) := by
  unfold noiseV
  fun_prop

lemma continuous_noiseW (k : ℕ) (θ : primeWindowDE k → ℝ) : Continuous (noiseW k θ) := by
  unfold noiseW
  fun_prop

/-- **The near cells are good off `cornerBadDE`**: if `x` is not `cornerBadDE` for the grid
`relGrid N` (`N` covering the edge region of depth `D` of the rank `L = edgeRank x`) and the near
sites lie in band `k`, the near cells are good for the site and the bond sums of band `k`. -/
theorem hgoodDE_of_not_cornerBadDE {C : ℝ} {k D N : ℕ} {x : ℝ}
    (hDL : D ≤ EdgeWindow.edgeRank x)
    (hN : EdgeWindow.rankEdge (EdgeWindow.edgeRank x) -
        CorrelatedDiag.ySite (EdgeWindow.edgeRank x - D) + 3 ≤ N)
    (hband : ∀ dd : Fin D, Real.exp 1 ^ ((8 * k) ^ 3) ≤
        CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd) ∧
        CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd) + 1 <
          Real.exp 1 ^ ((8 * (k + 1)) ^ 3))
    (hk : 1 ≤ k) (hx : x ∉ cornerBadDE k C (relGrid N)) :
    ∀ dd : Fin D, bandScale (CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)) = k ∧
      EdgeOperator.GoodCell (V0DE k) (Bband C k)
        ⌊CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)⌋ ∧
      EdgeOperator.GoodCell (W0DE k) (Bband C k)
        ⌊CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)⌋ := by
  intro dd
  refine ⟨bandScale_eq_of_mem hk (hband dd).1 (hband dd).2, ?_⟩
  set L := EdgeWindow.edgeRank x with hL
  set e := EdgeWindow.rankEdge L with he
  have hdd := dd.isLt
  have heL : e = CorrelatedDiag.ySite L := rfl
  have hlt : CorrelatedDiag.ySite (L - 1 - dd) < e := by
    rw [heL]
    exact ySite_lt_ySite (by omega)
  have hge : CorrelatedDiag.ySite (L - D) ≤ CorrelatedDiag.ySite (L - 1 - dd) :=
    ySite_le_ySite (by omega)
  set n := ⌊CorrelatedDiag.ySite (L - 1 - dd)⌋ with hn
  have hn1 : (n : ℝ) ≤ CorrelatedDiag.ySite (L - 1 - dd) := Int.floor_le _
  have hn2 : CorrelatedDiag.ySite (L - 1 - dd) < n + 1 := Int.lt_floor_add_one _
  have hup : ⌊(n : ℝ) - e⌋ < 0 := Int.floor_lt.2 (by push_cast; linarith)
  have hlo : 1 - (N : ℤ) < ⌊(n : ℝ) - e⌋ := by
    rw [Int.lt_floor_iff]
    push_cast
    linarith
  have hmem : ∀ x₀ : ℤ, (x₀ = ⌊(n : ℝ) - e⌋ ∨ x₀ = ⌊(n : ℝ) - e⌋ + 1) →
      (x₀ : ℝ) ∈ relGrid N := by
    rintro x₀ (rfl | rfl)
    · exact mem_relGrid (by omega) (by omega)
    · exact mem_relGrid (by omega) (by omega)
  refine ⟨goodCellDE_of_rel (continuous_noiseV k _) e (V0DE_shift k e) n
      fun x₀ hx₀ s hs t ht => ?_,
    goodCellDE_of_rel (continuous_noiseW k _) e (W0DE_shift k e) n fun x₀ hx₀ s hs t ht => ?_⟩
  · exact not_lt.1 fun hlt' => hx ⟨(x₀ : ℝ), hmem x₀ hx₀, s, hs, t, ht, Or.inl hlt'⟩
  · exact not_lt.1 fun hlt' => hx ⟨(x₀ : ℝ), hmem x₀ hx₀, s, hs, t, ht, Or.inr hlt'⟩

/-- **On good cells of band `k` the depth vector of the corner is the reference depth vector** of
its own rank at the phases of its edge: `U_{L-1-dd} = prefS L dd · V₀^θ(posS L dd)`,
`B_{L-2-dd} = prefB L dd · W₀^θ(posB L dd)`, `θ = edgePhaseDE k (rankEdge L)`. The bond of depth
`dd` sits at the cell of the site of depth `dd + 1`. -/
theorem nearValsDE_eq_refValDE (C : ℝ) {k L D : ℕ} (hDL : D + 1 ≤ L)
    (hgood : ∀ dd : Fin (D + 1), bandScale (CorrelatedDiag.ySite (L - 1 - dd)) = k ∧
      EdgeOperator.GoodCell (V0DE k) (Bband C k) ⌊CorrelatedDiag.ySite (L - 1 - dd)⌋ ∧
      EdgeOperator.GoodCell (W0DE k) (Bband C k) ⌊CorrelatedDiag.ySite (L - 1 - dd)⌋) :
    nearValsDE C L D = refValDE k L D (edgePhaseDE k (EdgeWindow.rankEdge L)) := by
  funext i
  induction i using Fin.addCases with
  | left dd =>
    have hdd := dd.isLt
    obtain ⟨hb, hgV, -⟩ := hgood ⟨dd, by omega⟩
    simp only [nearValsDE, refValDE, Fin.append_left]
    unfold siteCoupDE paperVDE prefS posS
    rw [hb, EdgeOperator.prune_of_good hgV ⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
      V0DE_shift k (EdgeWindow.rankEdge L), CornerLocalize.cast_sub_one_sub (by omega)]
  | right dd =>
    have hdd := dd.isLt
    have hidx : L - 1 - ((dd : ℕ) + 1) = L - 2 - dd := by omega
    obtain ⟨hb, -, hgW⟩ := hgood ⟨dd + 1, by omega⟩
    simp only [hidx] at hb hgW
    simp only [nearValsDE, refValDE, Fin.append_right]
    simp only [show (dd : ℕ) + 2 ≤ L from by omega, ↓reduceIte]
    unfold bondCoupDE paperWDE prefB posB
    have hcast : (((L - 2 - dd : ℕ) : ℝ) + 1) = (L : ℝ) - dd - 1 := by
      have e : L - 2 - dd + dd + 1 + 1 = L := by omega
      have e' : ((L - 2 - dd : ℕ) : ℝ) + dd + 1 + 1 = L := by exact_mod_cast e
      linarith
    rw [hb, EdgeOperator.prune_of_good hgW ⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
      W0DE_shift k (EdgeWindow.rankEdge L), hcast]

/-- `|V₀^θ(y)| ≤ MbandDE k`. -/
lemma abs_noiseV_le (k : ℕ) (θ : primeWindowDE k → ℝ) (y : ℝ) : |noiseV k θ y| ≤ MbandDE k := by
  unfold noiseV MbandDE
  rw [← Finset.sum_coe_sort (primeWindowDE k) (ampDE k)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  calc |ampV k p| * |Real.cos (omegaDE k p * y + θ p)| ≤ |ampV k p| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ ≤ ampDE k p := by rw [mul_one]; exact abs_ampV_le' k p

/-- `|W₀^θ(y)| ≤ MbandDE k`. -/
lemma abs_noiseW_le (k : ℕ) (θ : primeWindowDE k → ℝ) (y : ℝ) : |noiseW k θ y| ≤ MbandDE k := by
  unfold noiseW MbandDE
  rw [← Finset.sum_coe_sort (primeWindowDE k) (ampDE k)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  calc |ampW k p| * |Real.cos (omegaDE k p * y + θ p)| ≤ |ampW k p| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ ≤ ampDE k p := by rw [mul_one]; exact abs_ampW_le' k p


lemma abs_cos_omegaDE_sub_le {k : ℕ} (p : primeWindowDE k) (θ y y' : ℝ) :
    |Real.cos (omegaDE k p * y + θ) - Real.cos (omegaDE k p * y' + θ)| ≤ Real.exp 1 ^ k * |y - y'| := by
  have hω := omegaDE_nonneg_le p.2
  refine (Real.abs_cos_sub_cos_le _ _).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_right hω.2 (abs_nonneg _)))
  rw [show omegaDE k p * y + θ - (omegaDE k p * y' + θ) = omegaDE k p * (y - y') by ring,
    abs_mul, abs_of_nonneg hω.1]

/-- `V₀^θ` is `e^k MbandDE k`-Lipschitz. -/
lemma abs_noiseV_sub_le (k : ℕ) (θ : primeWindowDE k → ℝ) (y y' : ℝ) :
    |noiseV k θ y - noiseV k θ y'| ≤ Real.exp 1 ^ k * MbandDE k * |y - y'| := by
  unfold noiseV MbandDE
  rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort (primeWindowDE k) (ampDE k),
    Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← mul_sub, abs_mul]
  calc |ampV k p| * |Real.cos (omegaDE k p * y + θ p) - Real.cos (omegaDE k p * y' + θ p)|
      ≤ ampDE k p * (Real.exp 1 ^ k * |y - y'|) :=
        mul_le_mul (abs_ampV_le' k p) (abs_cos_omegaDE_sub_le p _ y y') (abs_nonneg _)
          (ampDE_nonneg k p)
    _ = Real.exp 1 ^ k * ampDE k p * |y - y'| := by ring

/-- `W₀^θ` is `e^k MbandDE k`-Lipschitz. -/
lemma abs_noiseW_sub_le (k : ℕ) (θ : primeWindowDE k → ℝ) (y y' : ℝ) :
    |noiseW k θ y - noiseW k θ y'| ≤ Real.exp 1 ^ k * MbandDE k * |y - y'| := by
  unfold noiseW MbandDE
  rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort (primeWindowDE k) (ampDE k),
    Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← mul_sub, abs_mul]
  calc |ampW k p| * |Real.cos (omegaDE k p * y + θ p) - Real.cos (omegaDE k p * y' + θ p)|
      ≤ ampDE k p * (Real.exp 1 ^ k * |y - y'|) :=
        mul_le_mul (abs_ampW_le' k p) (abs_cos_omegaDE_sub_le p _ y y') (abs_nonneg _)
          (ampDE_nonneg k p)
    _ = Real.exp 1 ^ k * ampDE k p * |y - y'| := by ring

/-- **The reference depth vector is bounded**: `|refValDE k Lr D θ i| ≤ 2 MbandDE k` for
`2D + 2 ≤ Lr`. -/
lemma abs_refValDE_le {k Lr D : ℕ} (hD : 2 * D + 2 ≤ Lr) (θ : primeWindowDE k → ℝ)
    (i : Fin (D + D)) : |refValDE k Lr D θ i| ≤ 2 * MbandDE k := by
  have hM0 := MbandDE_nonneg k
  induction i using Fin.addCases with
  | left dd =>
    have hdd := dd.isLt
    simp only [refValDE, Fin.append_left]
    obtain ⟨h0, h2⟩ := prefS_le_two (Lr := Lr) (dd := dd) (by omega) (by omega)
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul h2 (abs_noiseV_le k θ _) (abs_nonneg _) (by norm_num)
  | right dd =>
    have hdd := dd.isLt
    simp only [refValDE, Fin.append_right]
    obtain ⟨h0, h2⟩ := prefS_le_two (Lr := Lr) (dd := dd + 1) (by omega) (by omega)
    rw [prefB_eq, abs_mul, abs_of_nonneg (by positivity)]
    calc prefS Lr (dd + 1) / 2 * |noiseW k θ (posB Lr dd)| ≤ 2 / 2 * MbandDE k :=
          mul_le_mul (by linarith) (abs_noiseW_le k θ _) (abs_nonneg _) (by norm_num)
      _ ≤ 2 * MbandDE k := by linarith

/-- **The reference depth vectors of two ranks at the same phases** differ by at most
`siteErrDE k Lr D L` (`4(D+1) ≤ L`, `2|L - Lr| ≤ L`). -/
lemma abs_refValDE_sub_le {k L Lr D : ℕ} (hD : 4 * ((D : ℝ) + 1) ≤ L)
    (hLr : 2 * |(L : ℝ) - Lr| ≤ L) (θ : primeWindowDE k → ℝ) (i : Fin (D + D)) :
    |refValDE k L D θ i - refValDE k Lr D θ i| ≤ siteErrDE k Lr D L := by
  have hM0 := MbandDE_nonneg k
  have hL0 : (0 : ℝ) < L := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hX : 0 ≤ |(L : ℝ) - Lr| := abs_nonneg _
  have h2k : (0 : ℝ) ≤ Real.exp 1 ^ k := by positivity
  have hrp : 0 ≤ (L : ℝ) ^ (-(4 : ℝ) / 3) := Real.rpow_nonneg hL0.le _
  have hsq : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hD1 : 4 * (D : ℝ) ≤ L := by linarith
  have hD2 : 4 * (((D + 1 : ℕ) : ℝ)) ≤ L := by push_cast; exact hD
  have habsL := abs_le.mp (show |(L : ℝ) - Lr| ≤ L / 2 by linarith)
  have hd0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hT0 : 0 ≤ 24 * MbandDE k / (L : ℝ) ^ 2 := by positivity
  unfold siteErrDE
  induction i using Fin.addCases with
  | left dd =>
    have hdd := dd.isLt
    simp only [refValDE, Fin.append_left]
    have hpref : |prefS L dd - prefS Lr dd| ≤ 24 * D * |(L : ℝ) - Lr| / (L : ℝ) ^ 2 := by
      rw [prefS_eq, prefS_eq, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < √2)]
      refine (div_le_self (abs_nonneg _) hsq).trans ?_
      exact CornerLocalize.abs_refPref_sub_le_pow hdd hD1 hLr
    have hpos : |posS L dd - posS Lr dd| ≤ 6 * D * |(L : ℝ) - Lr| * (L : ℝ) ^ (-(4 : ℝ) / 3) :=
      CornerLocalize.abs_refPos_sub_le_pow hdd hD1 hLr
    obtain ⟨hp0, hp2⟩ := prefS_le_two (Lr := Lr) (dd := dd) (by
      have : (2 * (dd : ℕ) : ℝ) ≤ Lr := by linarith [habsL.1, habsL.2,
        (show ((dd : ℕ) : ℝ) + 1 ≤ D by exact_mod_cast hdd)]
      exact_mod_cast this) (by
      have : ((dd : ℕ) : ℝ) < Lr := by linarith [habsL.1, habsL.2,
        (show ((dd : ℕ) : ℝ) + 1 ≤ D by exact_mod_cast hdd)]
      exact_mod_cast this)
    have hV := abs_noiseV_sub_le k θ (posS L dd) (posS Lr dd)
    have key := abs_mul_sub_mul_le (abs_noiseV_le k θ (posS L dd)) hpref hp0
      (show prefS Lr dd ≤ 3 by linarith)
      (hV.trans (mul_le_mul_of_nonneg_left hpos (by positivity)))
    refine key.trans ?_
    have e1 : 24 * (D : ℝ) * |(L : ℝ) - Lr| / (L : ℝ) ^ 2 * MbandDE k =
        (D : ℝ) * |(L : ℝ) - Lr| * (24 * MbandDE k / (L : ℝ) ^ 2) := by ring
    have e2 : 3 * (Real.exp 1 ^ k * MbandDE k * (6 * D * |(L : ℝ) - Lr| * (L : ℝ) ^ (-(4 : ℝ) / 3))) =
        (D : ℝ) * |(L : ℝ) - Lr| * (18 * Real.exp 1 ^ k * MbandDE k * (L : ℝ) ^ (-(4 : ℝ) / 3)) := by ring
    rw [e1, e2, ← mul_add]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hX) ?_
    positivity
  | right dd =>
    have hdd := dd.isLt
    have hdd1 : (dd : ℕ) + 1 < D + 1 := by omega
    simp only [refValDE, Fin.append_right]
    have hpref : |prefB L dd - prefB Lr dd| ≤
        24 * ((D + 1 : ℕ) : ℝ) * |(L : ℝ) - Lr| / (L : ℝ) ^ 2 := by
      rw [prefB_eq, prefB_eq, ← sub_div, abs_div, abs_two, prefS_eq, prefS_eq, ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < √2)]
      have h1 := CornerLocalize.abs_refPref_sub_le_pow (Lr := Lr) hdd1 hD2 hLr
      have h2 : |CornerPhase.refPref L ((dd : ℕ) + 1) - CornerPhase.refPref Lr ((dd : ℕ) + 1)| /
          √2 ≤ |CornerPhase.refPref L ((dd : ℕ) + 1) - CornerPhase.refPref Lr ((dd : ℕ) + 1)| :=
        div_le_self (abs_nonneg _) hsq
      have h3 : 0 ≤ |CornerPhase.refPref L ((dd : ℕ) + 1) -
          CornerPhase.refPref Lr ((dd : ℕ) + 1)| / √2 := by positivity
      linarith
    have hpos : |posB L dd - posB Lr dd| ≤
        6 * ((D + 1 : ℕ) : ℝ) * |(L : ℝ) - Lr| * (L : ℝ) ^ (-(4 : ℝ) / 3) := by
      rw [posB_eq, posB_eq]
      exact CornerLocalize.abs_refPos_sub_le_pow hdd1 hD2 hLr
    obtain ⟨hp0, hp2⟩ := prefS_le_two (Lr := Lr) (dd := dd + 1) (by
      have : (2 * ((dd : ℕ) + 1) : ℝ) ≤ Lr := by linarith [habsL.1, habsL.2,
        (show ((dd : ℕ) : ℝ) + 1 ≤ D by exact_mod_cast hdd)]
      exact_mod_cast this) (by
      have : ((dd : ℕ) : ℝ) + 1 < Lr := by linarith [habsL.1, habsL.2,
        (show ((dd : ℕ) : ℝ) + 1 ≤ D by exact_mod_cast hdd)]
      exact_mod_cast this)
    have hB0 : 0 ≤ prefB Lr dd := by rw [prefB_eq]; positivity
    have hB3 : prefB Lr dd ≤ 3 := by rw [prefB_eq]; linarith
    have hW := abs_noiseW_sub_le k θ (posB L dd) (posB Lr dd)
    have key := abs_mul_sub_mul_le (abs_noiseW_le k θ (posB L dd)) hpref hB0 hB3
      (hW.trans (mul_le_mul_of_nonneg_left hpos (by positivity)))
    refine key.trans (le_of_eq ?_)
    push_cast
    ring


lemma siteErrDE_nonneg (k Lr D L : ℕ) : 0 ≤ siteErrDE k Lr D L := by
  have hM0 := MbandDE_nonneg k
  have := Real.rpow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) (-(4 : ℝ) / 3)
  unfold siteErrDE
  positivity

/-- The Lipschitz constant of a site polynomial with the I2′ weights is at most `lipDE`. -/
lemma sitePolyLip_le_lipDE {n : ℕ} (β : Fin n → ℝ) (k Lr D : ℕ)
    (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ)
    (hw : ∀ j, ∑ z, |w j z| ≤ (3 * ∑ a, β a) ^ j / j.factorial * traceBound β Lr) :
    CornerLocalize.sitePolyLip w k (2 * MbandDE k) ≤ lipDE β k Lr := by
  have hM0 : 0 ≤ 2 * MbandDE k := by have := MbandDE_nonneg k; linarith
  unfold CornerLocalize.sitePolyLip lipDE
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  calc (∑ z : Fin j → Fin (D + D), |w j z|) * (j * (2 * MbandDE k) ^ (j - 1))
      ≤ ((3 * ∑ a, β a) ^ j / j.factorial * traceBound β Lr) * (j * (2 * MbandDE k) ^ (j - 1)) :=
        mul_le_mul_of_nonneg_right (hw j) (by positivity)
    _ = (3 * ∑ a, β a) ^ j / j.factorial * j * (2 * MbandDE k) ^ (j - 1) * traceBound β Lr := by
        ring

/-- **`hPre` at one rank** `L ≤ L_r` of a window: on good cells of band `k` (`hgood`), the
reference polynomial of `L_r` at the phases of the edge of `L` is the real part of the Taylor
polynomial of `𝔷_L` up to `2^{-k} + crossDE + lipDE · siteErrDE`. Inputs: the I3′ localization
`hloc`, the cross-rank stability `hcross` at `M = 2 MbandDE k`, the I2′ weights `w` at `L_r`. -/
theorem hPre_DE_at {C : ℝ} {n : ℕ} (β : Fin n → ℝ) {k L Lr D : ℕ} {KX AX : ℝ}
    (hloc : ‖∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff (cornerZDE C β L) j -
      ∑ j ∈ Finset.range (k + 1),
        PrimeNoise.taylorCoeff (nearZDE β L D (nearValsDE C L D)) j‖ ≤ 1 / 2 ^ k)
    (hcross : ∀ a : Fin (D + D) → ℝ, (∀ i, |a i| ≤ 2 * MbandDE k) →
      |taylorPolyDE β L D k a - taylorPolyDE β Lr D k a| ≤ crossDE β KX AX k L Lr)
    (w : (j : ℕ) → (Fin j → Fin (D + D)) → ℝ)
    (hw : ∀ j, ∑ z, |w j z| ≤ (3 * ∑ a, β a) ^ j / j.factorial * traceBound β Lr)
    (hwP : ∀ a, taylorPolyDE β Lr D k a = sitePoly w k a)
    (hD : 4 * ((D : ℝ) + 1) ≤ L) (hLr : 2 * |(L : ℝ) - Lr| ≤ L) (hLLr : L ≤ Lr)
    (hgood : ∀ dd : Fin (D + 1), bandScale (CorrelatedDiag.ySite (L - 1 - dd)) = k ∧
      EdgeOperator.GoodCell (V0DE k) (Bband C k) ⌊CorrelatedDiag.ySite (L - 1 - dd)⌋ ∧
      EdgeOperator.GoodCell (W0DE k) (Bband C k) ⌊CorrelatedDiag.ySite (L - 1 - dd)⌋) :
    |refPolyDE β k Lr D (edgePhaseDE k (EdgeWindow.rankEdge L)) -
        (∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff (cornerZDE C β L) j).re| ≤
      1 / 2 ^ k + crossDE β KX AX k L Lr + lipDE β k Lr * siteErrDE k Lr D L := by
  set θ := edgePhaseDE k (EdgeWindow.rankEdge L) with hθ
  have hDn : (D : ℝ) + 1 ≤ L := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hDL1 : D + 1 ≤ L := by exact_mod_cast hDn
  have h2DL : 2 * D + 2 ≤ L := by
    have : (2 * D + 2 : ℝ) ≤ L := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    exact_mod_cast this
  have h2DLr : 2 * D + 2 ≤ Lr := le_trans h2DL hLLr
  -- the depth vector of the corner
  have hnear := nearValsDE_eq_refValDE C hDL1 hgood
  rw [← hθ] at hnear
  have haL : ∀ i, |refValDE k L D θ i| ≤ 2 * MbandDE k := abs_refValDE_le h2DL θ
  have haR : ∀ i, |refValDE k Lr D θ i| ≤ 2 * MbandDE k := abs_refValDE_le h2DLr θ
  have hδ : ∀ i, |refValDE k Lr D θ i - refValDE k L D θ i| ≤ siteErrDE k Lr D L := fun i => by
    rw [abs_sub_comm]; exact abs_refValDE_sub_le hD hLr θ i
  -- Lipschitz at the reference rank
  have hLip := CornerLocalize.abs_sitePoly_sub_le w k haR haL hδ
  have hsite0 : 0 ≤ siteErrDE k Lr D L := siteErrDE_nonneg k Lr D L
  have hLip' : |sitePoly w k (refValDE k Lr D θ) - sitePoly w k (refValDE k L D θ)| ≤
      lipDE β k Lr * siteErrDE k Lr D L :=
    hLip.trans (mul_le_mul_of_nonneg_right (sitePolyLip_le_lipDE β k Lr D w hw) hsite0)
  -- cross-rank
  have hcr := hcross (refValDE k L D θ) haL
  -- localization
  have hloc' : |taylorPolyDE β L D k (refValDE k L D θ) -
      (∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff (cornerZDE C β L) j).re| ≤ 1 / 2 ^ k := by
    rw [← hnear]
    unfold taylorPolyDE
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← norm_neg, neg_sub]
    exact hloc
  have e1 : refPolyDE β k Lr D θ = sitePoly w k (refValDE k Lr D θ) := hwP _
  have e2 : taylorPolyDE β Lr D k (refValDE k L D θ) = sitePoly w k (refValDE k L D θ) := hwP _
  rw [e1]
  rw [e2] at hcr
  have t1 := abs_sub_le (sitePoly w k (refValDE k Lr D θ)) (sitePoly w k (refValDE k L D θ))
    (∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff (cornerZDE C β L) j).re
  have t2 := abs_sub_le (sitePoly w k (refValDE k L D θ)) (taylorPolyDE β L D k (refValDE k L D θ))
    (∑ j ∈ Finset.range (k + 1), PrimeNoise.taylorCoeff (cornerZDE C β L) j).re
  rw [abs_sub_comm] at hcr
  linarith


end MellinAveraging.TridiagE

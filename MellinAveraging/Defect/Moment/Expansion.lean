import MellinAveraging.Defect.Moment.ClosedForm
import MellinAveraging.Defect.Moment.OnePoint

/-!
# §6: genus expansion of the defect pair moment (eq:Airy2correlator, eq:defectconn)

With `w = e^{-S₀} = 1/u` the closed form `pairConn_eq` reads
`pairConn β₁ β₂ μ u = ∫₀^∞ W(ℓ) D(w, ℓ) dℓ`, where `W(ℓ) = ℓ Z_tr(β₁,ℓ) Z_tr(β₂,ℓ) e^{-μℓ}` and
the dressing `D(w,ℓ) = e^{w²γ} sinh(wBℓ)/(wBℓ)`, `γ = (β₁³+β₂³)/3`, `B = β₁+β₂`. All
`u`-dependence sits in `D`, which is an even power series in `w` with **nonnegative** coefficients

  `D(w,ℓ) = ∑_g w^{2g} d_g(ℓ)`, `d_g(ℓ) = ∑_{j+n=g} γ^j/j! (Bℓ)^{2n}/(2n+1)!` (`hasSum_dressing`).

Positivity gives the tail bound `0 ≤ D(w,ℓ) - ∑_{g<G} w^{2g} d_g(ℓ) ≤ w^{2G} D(1,ℓ)` for
`0 < w ≤ 1` (`dressing_tail`) and `|D(w',ℓ) - D(w,ℓ)| ≤ (w'-w) D(2,ℓ)` (`dressing_lipschitz`), and
the Gaussian in `ℓ` makes everything integrable. Hence:

* `pairConn_taylor`: `0 ≤ pairConn(u) - ∑_{g<G} Z_g u^{-2g} ≤ pairConn(1) u^{-2G}` for `u ≥ 1`,
  with `Z_g = defectGenus μ β₁ β₂ g = ∫₀^∞ W(ℓ) d_g(ℓ) dℓ`, the **genus-`g` defect amplitude**
  `e^{2gS₀} Z^{(μ)}_{g,2}` of eq:Airy2correlator / eq:defectconn.
* `defectGenus_zero`: `Z_0 = defectCylinder μ β₁ β₂` (eq:cylinder); `defectGenus_one`:
  `Z_1 = γ Z_0 + (B²/6) ∫₀^∞ ℓ³ Z_tr Z_tr e^{-μℓ}`.
* `defectLaurent`: the coefficient of `u^{-k}`: `Z_{k/2}` for even `k ≥ 0`, and **zero for odd `k`
  and for `k < 0`** (`defectLaurent_odd`, `defectLaurent_neg`).
* `pairConn_airyInputs : AiryInputs (pairConn β₁ β₂ μ) 2 (defectLaurent μ β₁ β₂)`.
* `pairMoment_airyInputs : AiryInputs (pairMoment β₁ β₂ μ) 2 (pairLaurent μ β₁ β₂)` with
  `pairLaurent = expCoeff (diskPhi β₁ · diskPhi β₂) 2 + defectLaurent` (product of the two disks
  plus the connected part).
* `pairMoment_connected_expansion`: the hypothesis `hZ` of
  `PlateauDefect.defect_genus_from_GUE` for `m_μ = pairMoment`, `m_i = airyMomentB ![β_i]`,
  `Z = defectLaurent`.
-/

noncomputable section

open MeasureTheory Set Filter Finset
open scoped Nat
open MellinAveraging.PlateauDefect

namespace MellinAveraging.Defect

/-! ### The dressing as a power series in `w = e^{-S₀}` -/

/-- The dressing `e^{w²(β₁³+β₂³)/3} sinh(w(β₁+β₂)ℓ)/(w(β₁+β₂)ℓ)` of eq:Airy2correlator at
`w = e^{-S₀}`. -/
def dressing (β₁ β₂ w ℓ : ℝ) : ℝ :=
  Real.exp (w ^ 2 * (β₁ ^ 3 + β₂ ^ 3) / 3) *
    (Real.sinh (w * (β₁ + β₂) * ℓ) / (w * (β₁ + β₂) * ℓ))

/-- The coefficient of `w^{2g}` in the dressing:
`d_g(ℓ) = ∑_{j+n=g} γ^j/j! ((β₁+β₂)ℓ)^{2n}/(2n+1)!`, `γ = (β₁³+β₂³)/3`. -/
def dressCoeff (β₁ β₂ : ℝ) (g : ℕ) (ℓ : ℝ) : ℝ :=
  ∑ j ∈ range (g + 1), ((β₁ ^ 3 + β₂ ^ 3) / 3) ^ j / (j ! : ℝ) *
    (((β₁ + β₂) * ℓ) ^ (2 * (g - j)) / ((2 * (g - j) + 1) ! : ℝ))

/-- **The genus-`g` defect amplitude** `e^{2gS₀} Z^{(μ)}_{g,2}(β₁,β₂)`: the coefficient of
`e^{-2gS₀}` in eq:Airy2correlator,
`∫₀^∞ ℓ dℓ Z_tr(β₁,ℓ) Z_tr(β₂,ℓ) e^{-μℓ} d_g(ℓ)`. -/
def defectGenus (μ β₁ β₂ : ℝ) (g : ℕ) : ℝ :=
  ∫ ℓ in Ioi 0, ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) * dressCoeff β₁ β₂ g ℓ

/-- The coefficient `Z k` of `u^{-k}` in the connected moment `pairConn`: `Z (2g) = defectGenus g`,
`Z k = 0` for odd `k` and for `k < 0`. -/
def defectLaurent (μ β₁ β₂ : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k % 2 = 0 then defectGenus μ β₁ β₂ (k / 2).toNat else 0

lemma even_pow_nonneg (x : ℝ) (n : ℕ) : 0 ≤ x ^ (2 * n) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg x) n

lemma dressCoeff_nonneg {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (g : ℕ) (ℓ : ℝ) :
    0 ≤ dressCoeff β₁ β₂ g ℓ := by
  unfold dressCoeff
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (div_nonneg (even_pow_nonneg _ _) (by positivity))

lemma hasSum_exp_real (x : ℝ) : HasSum (fun n => x ^ n / (n ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

lemma hasSum_sinh_div {z : ℝ} (hz : z ≠ 0) :
    HasSum (fun n => z ^ (2 * n) / ((2 * n + 1) ! : ℝ)) (Real.sinh z / z) := by
  have h := (Real.hasSum_sinh z).div_const z
  convert h using 1
  funext n
  rw [pow_succ]
  field_simp

/-- **The dressing is a power series in `w²`** with the coefficients `d_g(ℓ)` (Cauchy product of
the exponential and `sinh z / z` series). -/
theorem hasSum_dressing {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) {w ℓ : ℝ}
    (hz : w * (β₁ + β₂) * ℓ ≠ 0) :
    HasSum (fun g => w ^ (2 * g) * dressCoeff β₁ β₂ g ℓ) (dressing β₁ β₂ w ℓ) := by
  have ha : HasSum (fun j : ℕ => (w ^ 2 * ((β₁ ^ 3 + β₂ ^ 3) / 3)) ^ j / (j ! : ℝ))
      (Real.exp (w ^ 2 * ((β₁ ^ 3 + β₂ ^ 3) / 3))) := hasSum_exp_real _
  have hb := hasSum_sinh_div hz
  have ha0 : ∀ j : ℕ, 0 ≤ (w ^ 2 * ((β₁ ^ 3 + β₂ ^ 3) / 3)) ^ j / (j ! : ℝ) := fun j => by
    positivity
  have hb0 : ∀ n : ℕ, 0 ≤ (w * (β₁ + β₂) * ℓ) ^ (2 * n) / ((2 * n + 1) ! : ℝ) := fun n =>
    div_nonneg (even_pow_nonneg _ _) (by positivity)
  have hsa : Summable fun j : ℕ => ‖(w ^ 2 * ((β₁ ^ 3 + β₂ ^ 3) / 3)) ^ j / (j ! : ℝ)‖ := by
    simp_rw [Real.norm_of_nonneg (ha0 _)]; exact ha.summable
  have hsb : Summable fun n : ℕ => ‖(w * (β₁ + β₂) * ℓ) ^ (2 * n) / ((2 * n + 1) ! : ℝ)‖ := by
    simp_rw [Real.norm_of_nonneg (hb0 _)]; exact hb.summable
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsa hsb
  have hsum := (summable_norm_sum_mul_range_of_summable_norm hsa hsb).of_norm
  have key := hsum.hasSum
  rw [← hprod, ha.tsum_eq, hb.tsum_eq] at key
  have hd : dressing β₁ β₂ w ℓ = Real.exp (w ^ 2 * ((β₁ ^ 3 + β₂ ^ 3) / 3)) *
      (Real.sinh (w * (β₁ + β₂) * ℓ) / (w * (β₁ + β₂) * ℓ)) := by
    unfold dressing; congr 2; ring
  rw [hd]
  convert key using 1
  funext g
  unfold dressCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjg : j ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hw : w ^ (2 * g) = (w ^ 2) ^ j * w ^ (2 * (g - j)) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hw]
  simp only [mul_pow]
  ring

/-- **Tail bound** (positivity of the coefficients): for `0 < w ≤ 1`, `ℓ > 0`,
`0 ≤ D(w,ℓ) - ∑_{g<G} w^{2g} d_g(ℓ) ≤ w^{2G} D(1,ℓ)`. -/
theorem dressing_tail {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) {w ℓ : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) (hℓ : 0 < ℓ) (G : ℕ) :
    0 ≤ dressing β₁ β₂ w ℓ - ∑ g ∈ range G, w ^ (2 * g) * dressCoeff β₁ β₂ g ℓ ∧
      dressing β₁ β₂ w ℓ - ∑ g ∈ range G, w ^ (2 * g) * dressCoeff β₁ β₂ g ℓ ≤
        w ^ (2 * G) * dressing β₁ β₂ 1 ℓ := by
  have hB : 0 < β₁ + β₂ := by positivity
  have sw := hasSum_dressing h₁ h₂ (w := w) (ℓ := ℓ) (by positivity)
  have s1 := hasSum_dressing h₁ h₂ (w := 1) (ℓ := ℓ) (by positivity)
  have tw := (hasSum_nat_add_iff' G).mpr sw
  have t1 := (hasSum_nat_add_iff' G).mpr s1
  have hdc := dressCoeff_nonneg h₁ h₂
  constructor
  · exact tw.nonneg fun g => mul_nonneg (pow_nonneg hw.le _) (hdc _ _)
  · have hle := hasSum_le (fun g => ?_) tw (t1.mul_left (w ^ (2 * G)))
    · refine hle.trans ?_
      have hS : 0 ≤ ∑ g ∈ range G, (1 : ℝ) ^ (2 * g) * dressCoeff β₁ β₂ g ℓ :=
        Finset.sum_nonneg fun g _ => by rw [one_pow, one_mul]; exact hdc _ _
      have := pow_nonneg hw.le (2 * G)
      nlinarith
    · rw [one_pow, one_mul, show 2 * (g + G) = 2 * g + 2 * G by ring, pow_add,
        mul_comm (w ^ (2 * g)) _, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hw.le _)
      exact mul_le_of_le_one_left (hdc _ _) (pow_le_one₀ hw.le hw1)

lemma pow_sub_pow_le_mul {w w' : ℝ} (hw : 0 ≤ w) (hww : w ≤ w') (hw1 : w' ≤ 1) (n : ℕ) :
    w' ^ n - w ^ n ≤ n * (w' - w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hX : 0 ≤ w' ^ n - w ^ n := sub_nonneg.mpr (pow_le_pow_left₀ hw hww n)
    have hwn : w ^ n ≤ 1 := pow_le_one₀ hw (hww.trans hw1)
    have e : w' ^ (n + 1) - w ^ (n + 1) = w' * (w' ^ n - w ^ n) + w ^ n * (w' - w) := by ring
    rw [e]
    push_cast
    have h1 : w' * (w' ^ n - w ^ n) ≤ w' ^ n - w ^ n := mul_le_of_le_one_left hX hw1
    have h2 : w ^ n * (w' - w) ≤ w' - w := mul_le_of_le_one_left (sub_nonneg.mpr hww) hwn
    linarith

/-- **Lipschitz bound in `w`**: `|D(w',ℓ) - D(w,ℓ)| ≤ (w' - w) D(2,ℓ)` for `0 < w ≤ w' ≤ 1`. -/
theorem dressing_lipschitz {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) {w w' ℓ : ℝ} (hw : 0 < w)
    (hww : w ≤ w') (hw1 : w' ≤ 1) (hℓ : 0 < ℓ) :
    |dressing β₁ β₂ w' ℓ - dressing β₁ β₂ w ℓ| ≤ (w' - w) * dressing β₁ β₂ 2 ℓ := by
  have hB : 0 < β₁ + β₂ := by positivity
  have hw' : 0 < w' := hw.trans_le hww
  have s' := hasSum_dressing h₁ h₂ (w := w') (ℓ := ℓ) (by positivity)
  have s := hasSum_dressing h₁ h₂ (w := w) (ℓ := ℓ) (by positivity)
  have s2 := hasSum_dressing h₁ h₂ (w := 2) (ℓ := ℓ) (by positivity)
  have hd := s'.sub s
  have hdc := dressCoeff_nonneg h₁ h₂
  have hterm0 : ∀ g, 0 ≤ w' ^ (2 * g) * dressCoeff β₁ β₂ g ℓ -
      w ^ (2 * g) * dressCoeff β₁ β₂ g ℓ := fun g => by
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hw.le hww _)) (hdc _ _)
  rw [abs_of_nonneg (hd.nonneg hterm0)]
  refine hasSum_le (fun g => ?_) hd (s2.mul_left (w' - w))
  rw [← sub_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hdc _ _)
  calc w' ^ (2 * g) - w ^ (2 * g) ≤ ((2 * g : ℕ) : ℝ) * (w' - w) :=
        pow_sub_pow_le_mul hw.le hww hw1 _
    _ ≤ (w' - w) * 2 ^ (2 * g) := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hww)
      exact_mod_cast (2 * g).lt_two_pow_self.le

/-! ### Integrability -/

theorem integrableOn_gluing_mul_dressCoeff {β₁ β₂ μ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (g : ℕ) :
    IntegrableOn (fun ℓ => ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
      dressCoeff β₁ β₂ g ℓ) (Ioi 0) := by
  have h : IntegrableOn (fun ℓ => ∑ j ∈ range (g + 1),
      (((β₁ ^ 3 + β₂ ^ 3) / 3) ^ j / (j ! : ℝ) *
        ((β₁ + β₂) ^ (2 * (g - j)) / ((2 * (g - j) + 1) ! : ℝ))) *
        (ℓ ^ (2 * (g - j) + 1) * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ))) (Ioi 0) :=
    integrable_finsetSum _ fun j _ => (integrableOn_pow_mul_trumpets h₁ h₂ _ (-μ)).const_mul _
  refine h.congr_fun (fun ℓ _ => ?_) measurableSet_Ioi
  simp only [dressCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_pow]
  ring

theorem integrableOn_gluing_mul_dressing {β₁ β₂ μ w : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂)
    (hw : 0 < w) :
    IntegrableOn (fun ℓ => ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
      dressing β₁ β₂ w ℓ) (Ioi 0) :=
  (integrableOn_dressed (μ := μ) h₁ h₂ hw).congr_fun
    (fun ℓ _ => by unfold dressing; ring) measurableSet_Ioi

lemma gluing_nonneg (μ β₁ β₂ : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    0 ≤ ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) := by
  have htr : ∀ β, 0 ≤ trumpet β ℓ := fun β => by unfold trumpet; positivity
  have := htr β₁; have := htr β₂
  positivity

/-! ### The genus expansion of `pairConn` -/

/-- `pairConn(u) = ∫₀^∞ W(ℓ) D(1/u, ℓ) dℓ`. -/
theorem pairConn_eq_dressing {β₁ β₂ μ u : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ)
    (hu : 0 < u) :
    pairConn β₁ β₂ μ u = ∫ ℓ in Ioi 0, ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
      dressing β₁ β₂ u⁻¹ ℓ := by
  rw [pairConn_eq h₁ h₂ hμ hu]
  refine setIntegral_congr_fun measurableSet_Ioi (fun ℓ _ => ?_)
  unfold dressing; ring

/-- **The all-genus defect expansion, with explicit remainder.** For `u ≥ 1` and every `G`,
`0 ≤ pairConn(u) - ∑_{g<G} Z_g u^{-2g} ≤ pairConn(1) u^{-2G}`. -/
theorem pairConn_taylor {β₁ β₂ μ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ) (G : ℕ)
    {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ pairConn β₁ β₂ μ u - ∑ g ∈ range G, defectGenus μ β₁ β₂ g * u⁻¹ ^ (2 * g) ∧
      pairConn β₁ β₂ μ u - ∑ g ∈ range G, defectGenus μ β₁ β₂ g * u⁻¹ ^ (2 * g) ≤
        pairConn β₁ β₂ μ 1 * u⁻¹ ^ (2 * G) := by
  have hu0 : 0 < u := by linarith
  have hw : 0 < u⁻¹ := inv_pos.mpr hu0
  have hw1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have hI := integrableOn_gluing_mul_dressing (μ := μ) h₁ h₂ hw
  have hI1 := integrableOn_gluing_mul_dressing (μ := μ) h₁ h₂ one_pos
  have hIg := fun g => integrableOn_gluing_mul_dressCoeff (μ := μ) h₁ h₂ g
  have hsum : IntegrableOn (fun ℓ => ∑ g ∈ range G, u⁻¹ ^ (2 * g) *
      (ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) * dressCoeff β₁ β₂ g ℓ)) (Ioi 0) :=
    integrable_finsetSum _ fun g _ => (hIg g).const_mul _
  have hrep : pairConn β₁ β₂ μ u - ∑ g ∈ range G, defectGenus μ β₁ β₂ g * u⁻¹ ^ (2 * g) =
      ∫ ℓ in Ioi 0, (ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
          dressing β₁ β₂ u⁻¹ ℓ - ∑ g ∈ range G, u⁻¹ ^ (2 * g) *
          (ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) * dressCoeff β₁ β₂ g ℓ)) := by
    rw [integral_sub hI hsum, integral_finsetSum _ (fun g _ => (hIg g).const_mul _),
      pairConn_eq_dressing h₁ h₂ hμ hu0]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_const_mul]; unfold defectGenus; ring
  have hrep1 : pairConn β₁ β₂ μ 1 = ∫ ℓ in Ioi 0, ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ *
      Real.exp (-μ * ℓ) * dressing β₁ β₂ 1 ℓ := by
    rw [pairConn_eq_dressing h₁ h₂ hμ one_pos, inv_one]
  have e : ∀ ℓ, ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) * dressing β₁ β₂ u⁻¹ ℓ -
      ∑ g ∈ range G, u⁻¹ ^ (2 * g) *
        (ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) * dressCoeff β₁ β₂ g ℓ) =
      ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) * (dressing β₁ β₂ u⁻¹ ℓ -
        ∑ g ∈ range G, u⁻¹ ^ (2 * g) * dressCoeff β₁ β₂ g ℓ) := by
    intro ℓ
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [hrep, hrep1]
  constructor
  · refine setIntegral_nonneg measurableSet_Ioi fun ℓ hℓ => ?_
    rw [e ℓ]
    exact mul_nonneg (gluing_nonneg μ β₁ β₂ (le_of_lt hℓ))
      (dressing_tail h₁ h₂ hw hw1 hℓ G).1
  · rw [mul_comm, ← integral_const_mul]
    refine setIntegral_mono_on (hI.sub hsum) (hI1.const_mul _) measurableSet_Ioi fun ℓ hℓ => ?_
    rw [e ℓ]
    calc ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) * (dressing β₁ β₂ u⁻¹ ℓ -
          ∑ g ∈ range G, u⁻¹ ^ (2 * g) * dressCoeff β₁ β₂ g ℓ)
        ≤ ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
          (u⁻¹ ^ (2 * G) * dressing β₁ β₂ 1 ℓ) :=
          mul_le_mul_of_nonneg_left (dressing_tail h₁ h₂ hw hw1 hℓ G).2
            (gluing_nonneg μ β₁ β₂ (le_of_lt hℓ))
      _ = u⁻¹ ^ (2 * G) * (ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
          dressing β₁ β₂ 1 ℓ) := by ring

/-! ### The Laurent coefficients -/

lemma defectLaurent_two_mul (μ β₁ β₂ : ℝ) (g : ℕ) :
    defectLaurent μ β₁ β₂ (2 * g) = defectGenus μ β₁ β₂ g := by
  have h1 : 0 ≤ 2 * (g : ℤ) ∧ 2 * (g : ℤ) % 2 = 0 := ⟨by positivity, by omega⟩
  unfold defectLaurent
  split_ifs
  rw [show 2 * (g : ℤ) / 2 = g by omega, Int.toNat_natCast]

/-- **The odd coefficients vanish.** -/
lemma defectLaurent_odd (μ β₁ β₂ : ℝ) (k : ℤ) (hk : k % 2 = 1) : defectLaurent μ β₁ β₂ k = 0 := by
  unfold defectLaurent
  split_ifs with h
  · exfalso; omega
  · rfl

/-- No positive powers of `u` in the connected part. -/
lemma defectLaurent_neg (μ β₁ β₂ : ℝ) {k : ℤ} (hk : k < 0) : defectLaurent μ β₁ β₂ k = 0 := by
  unfold defectLaurent
  split_ifs with h
  · exfalso; omega
  · rfl

/-- **`Z 0` is the defect cylinder eq:cylinder.** -/
theorem defectGenus_zero (μ β₁ β₂ : ℝ) : defectGenus μ β₁ β₂ 0 = defectCylinder μ β₁ β₂ := by
  unfold defectGenus defectCylinder dressCoeff
  simp

lemma defectLaurent_zero (μ β₁ β₂ : ℝ) : defectLaurent μ β₁ β₂ 0 = defectCylinder μ β₁ β₂ := by
  have := defectLaurent_two_mul μ β₁ β₂ 0
  simp only [Nat.cast_zero, mul_zero] at this
  rw [this, defectGenus_zero]

/-- **`Z 2`, the defect handle-disk amplitude**:
`Z_1 = (β₁³+β₂³)/3 · Z_0 + (β₁+β₂)²/6 · ∫₀^∞ ℓ³ Z_tr(β₁,ℓ) Z_tr(β₂,ℓ) e^{-μℓ} dℓ`. -/
theorem defectGenus_one {μ β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) :
    defectGenus μ β₁ β₂ 1 = (β₁ ^ 3 + β₂ ^ 3) / 3 * defectCylinder μ β₁ β₂ +
      (β₁ + β₂) ^ 2 / 6 *
        ∫ ℓ in Ioi 0, ℓ ^ 3 * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) := by
  have hA : IntegrableOn (fun ℓ => ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ))
      (Ioi 0) :=
    (integrableOn_pow_mul_trumpets h₁ h₂ 1 (-μ)).congr_fun (fun ℓ _ => by simp)
      measurableSet_Ioi
  have hB := integrableOn_pow_mul_trumpets h₁ h₂ 3 (-μ)
  unfold defectGenus defectCylinder
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hA.const_mul _)
    (hB.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun ℓ _ => ?_)
  simp only [dressCoeff, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

lemma sum_defectLaurent (μ β₁ β₂ u : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, defectLaurent μ β₁ β₂ k * u ^ (-k) =
      ∑ g ∈ range (N / 2 + 1), defectGenus μ β₁ β₂ g * u⁻¹ ^ (2 * g) := by
  set M := N / 2 with hM
  have himg : (range (M + 1)).image (fun g : ℕ => 2 * (g : ℤ)) ⊆
      Finset.Icc (-((2 : ℕ) : ℤ)) N := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk
    obtain ⟨g, hg, rfl⟩ := hk
    simp only [Finset.mem_Icc]
    constructor <;> omega
  rw [← Finset.sum_subset himg ?_, Finset.sum_image ?_]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [defectLaurent_two_mul, show 2 * (g : ℤ) = ((2 * g : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_pow]
  · intro x _ y _ h; simp only at h; omega
  · intro k hk hnot
    rw [defectLaurent]
    split_ifs with hk2
    · exfalso
      apply hnot
      simp only [Finset.mem_image, Finset.mem_range]
      simp only [Finset.mem_Icc] at hk
      have h0 : 0 ≤ k / 2 := by omega
      refine ⟨(k / 2).toNat, ?_, ?_⟩
      · have : (k / 2).toNat ≤ M := by
          rw [← Int.ofNat_le, Int.toNat_of_nonneg h0]; omega
        omega
      · rw [Int.toNat_of_nonneg h0]; omega
    · simp

/-- The genus expansion of `pairConn` in the format of `AiryInputs.expansion` (`n = 2`), with
remainder constant `pairConn β₁ β₂ μ 1`. -/
theorem pairConn_expansion {β₁ β₂ μ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ) (N : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |pairConn β₁ β₂ μ u - ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, defectLaurent μ β₁ β₂ k * u ^ (-k)|
        ≤ C * u ^ (-((N : ℝ) + 1)) := by
  refine ⟨pairConn β₁ β₂ μ 1, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  rw [sum_defectLaurent μ β₁ β₂ u N]
  obtain ⟨h0, h1⟩ := pairConn_taylor h₁ h₂ hμ (N / 2 + 1) hu
  rw [abs_of_nonneg h0]
  refine h1.trans ?_
  have hpos : 0 < u⁻¹ ^ (2 * (N / 2 + 1)) := by positivity
  have hC : 0 ≤ pairConn β₁ β₂ μ 1 := by
    have := h0.trans h1
    exact nonneg_of_mul_nonneg_left this hpos
  apply mul_le_mul_of_nonneg_left _ hC
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hu0.le]
  apply Real.rpow_le_rpow_of_exponent_le hu
  have hN : N + 1 ≤ 2 * (N / 2 + 1) := by omega
  have hN' : ((N : ℝ) + 1) ≤ ((2 * (N / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hN
  linarith

/-- `pairConn` is Lipschitz on `[1, ∞)` (the `slow` field of `AiryInputs`). -/
theorem pairConn_lipschitz {β₁ β₂ μ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ) :
    ∃ K : ℝ, ∀ t u : ℝ, 1 ≤ t → t ≤ u →
      |pairConn β₁ β₂ μ u - pairConn β₁ β₂ μ t| ≤ K * (u - t) := by
  have hI2 := integrableOn_gluing_mul_dressing (μ := μ) h₁ h₂ two_pos
  refine ⟨∫ ℓ in Ioi 0, ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
    dressing β₁ β₂ 2 ℓ, fun t u ht htu => ?_⟩
  have ht0 : 0 < t := by linarith
  have hu0 : 0 < u := by linarith
  have hwu : 0 < u⁻¹ := inv_pos.mpr hu0
  have hwt : 0 < t⁻¹ := inv_pos.mpr ht0
  have hww : u⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 htu
  have hw1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hdiff : t⁻¹ - u⁻¹ ≤ u - t := by
    rw [inv_sub_inv ht0.ne' hu0.ne']
    exact div_le_self (by linarith) (by nlinarith)
  have hK : 0 ≤ ∫ ℓ in Ioi 0, ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
      dressing β₁ β₂ 2 ℓ := by
    refine setIntegral_nonneg measurableSet_Ioi fun ℓ hℓ => ?_
    have hB : 0 < 2 * (β₁ + β₂) * ℓ := by have : (0 : ℝ) < ℓ := hℓ; positivity
    exact mul_nonneg (gluing_nonneg μ β₁ β₂ (le_of_lt hℓ))
      (mul_nonneg (Real.exp_pos _).le (sinh_div_self_le_exp hB).1)
  rw [pairConn_eq_dressing h₁ h₂ hμ hu0, pairConn_eq_dressing h₁ h₂ hμ ht0,
    ← integral_sub (integrableOn_gluing_mul_dressing h₁ h₂ hwu)
      (integrableOn_gluing_mul_dressing h₁ h₂ hwt)]
  calc |∫ ℓ in Ioi 0, (ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
          dressing β₁ β₂ u⁻¹ ℓ - ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
          dressing β₁ β₂ t⁻¹ ℓ)|
      ≤ ∫ ℓ in Ioi 0, (t⁻¹ - u⁻¹) * (ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
          dressing β₁ β₂ 2 ℓ) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hI2.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ℓ hℓ
        have hW := gluing_nonneg μ β₁ β₂ (le_of_lt hℓ)
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hW]
        have hl := dressing_lipschitz h₁ h₂ hwu hww hw1 hℓ
        rw [abs_sub_comm] at hl
        calc ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
              |dressing β₁ β₂ u⁻¹ ℓ - dressing β₁ β₂ t⁻¹ ℓ|
            ≤ ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
              ((t⁻¹ - u⁻¹) * dressing β₁ β₂ 2 ℓ) := mul_le_mul_of_nonneg_left hl hW
          _ = _ := by ring
    _ = (t⁻¹ - u⁻¹) * ∫ ℓ in Ioi 0, ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
          dressing β₁ β₂ 2 ℓ := integral_const_mul _ _
    _ ≤ (u - t) * ∫ ℓ in Ioi 0, ℓ * trumpet β₁ ℓ * trumpet β₂ ℓ * Real.exp (-μ * ℓ) *
          dressing β₁ β₂ 2 ℓ := mul_le_mul_of_nonneg_right hdiff hK
    _ = _ := by ring

/-- **Genus expansion of the connected defect moment** (`AiryInputs`, `n = 2`; only the even
coefficients `k = 2g ≥ 0` are nonzero). -/
theorem pairConn_airyInputs {β₁ β₂ μ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ) :
    AiryInputs (pairConn β₁ β₂ μ) 2 (defectLaurent μ β₁ β₂) where
  expansion := pairConn_expansion h₁ h₂ hμ
  slow := by
    obtain ⟨K, hK⟩ := pairConn_lipschitz h₁ h₂ hμ
    exact ⟨K, 0, fun t u ht htu => by simpa using hK t u ht htu⟩

/-! ### The full moment `m_μ` -/

/-- Sums of `AiryInputs` with the same `n`. -/
theorem AiryInputs.add' {m₁ m₂ : ℝ → ℝ} {n : ℕ} {f₁ f₂ : ℤ → ℝ} (h₁ : AiryInputs m₁ n f₁)
    (h₂ : AiryInputs m₂ n f₂) : AiryInputs (fun u => m₁ u + m₂ u) n (fun k => f₁ k + f₂ k) where
  expansion N := by
    obtain ⟨C₁, hC₁⟩ := h₁.expansion N
    obtain ⟨C₂, hC₂⟩ := h₂.expansion N
    refine ⟨C₁ + C₂, fun u hu => ?_⟩
    have e : m₁ u + m₂ u - ∑ k ∈ Finset.Icc (-(n : ℤ)) N, (f₁ k + f₂ k) * u ^ (-k) =
        (m₁ u - ∑ k ∈ Finset.Icc (-(n : ℤ)) N, f₁ k * u ^ (-k)) +
          (m₂ u - ∑ k ∈ Finset.Icc (-(n : ℤ)) N, f₂ k * u ^ (-k)) := by
      simp only [add_mul, Finset.sum_add_distrib]; ring
    rw [e]
    calc _ ≤ |m₁ u - ∑ k ∈ Finset.Icc (-(n : ℤ)) N, f₁ k * u ^ (-k)| +
          |m₂ u - ∑ k ∈ Finset.Icc (-(n : ℤ)) N, f₂ k * u ^ (-k)| := abs_add_le _ _
      _ ≤ C₁ * u ^ (-((N : ℝ) + 1)) + C₂ * u ^ (-((N : ℝ) + 1)) :=
          add_le_add (hC₁ u hu) (hC₂ u hu)
      _ = (C₁ + C₂) * u ^ (-((N : ℝ) + 1)) := by ring
  slow := by
    obtain ⟨K₁, p₁, hK₁⟩ := h₁.slow
    obtain ⟨K₂, p₂, hK₂⟩ := h₂.slow
    refine ⟨|K₁| + |K₂|, p₁ + p₂, fun t u ht htu => ?_⟩
    have hu1 : 1 ≤ 2 + u := by linarith
    have hut : 0 ≤ u - t := by linarith
    have hp₁ : (2 + u) ^ p₁ ≤ (2 + u) ^ (p₁ + p₂) := pow_le_pow_right₀ hu1 (by omega)
    have hp₂ : (2 + u) ^ p₂ ≤ (2 + u) ^ (p₁ + p₂) := pow_le_pow_right₀ hu1 (by omega)
    have h1 := hK₁ t u ht htu
    have h2 := hK₂ t u ht htu
    have e1 : K₁ * (2 + u) ^ p₁ * (u - t) ≤ |K₁| * (2 + u) ^ (p₁ + p₂) * (u - t) := by
      apply mul_le_mul_of_nonneg_right _ hut
      exact mul_le_mul (le_abs_self _) hp₁ (by positivity) (abs_nonneg _)
    have e2 : K₂ * (2 + u) ^ p₂ * (u - t) ≤ |K₂| * (2 + u) ^ (p₁ + p₂) * (u - t) := by
      apply mul_le_mul_of_nonneg_right _ hut
      exact mul_le_mul (le_abs_self _) hp₂ (by positivity) (abs_nonneg _)
    calc |m₁ u + m₂ u - (m₁ t + m₂ t)| = |(m₁ u - m₁ t) + (m₂ u - m₂ t)| := by ring_nf
      _ ≤ |m₁ u - m₁ t| + |m₂ u - m₂ t| := abs_add_le _ _
      _ ≤ (|K₁| + |K₂|) * (2 + u) ^ (p₁ + p₂) * (u - t) := by nlinarith

/-- `f_μ`, the Laurent coefficients of `m_μ(u) = pairMoment β₁ β₂ μ u`: the product of the two
disk expansions (`expCoeff (diskPhi β₁ · diskPhi β₂) 2`, the Cauchy product of the one-point
coefficients) plus the connected defect amplitudes `defectLaurent`. -/
def pairLaurent (μ β₁ β₂ : ℝ) (k : ℤ) : ℝ :=
  AiryExpansion.expCoeff (fun z => AiryExpansion.diskPhi β₁ z * AiryExpansion.diskPhi β₂ z) 2 k +
    defectLaurent μ β₁ β₂ k

/-- **`AiryInputs` for the defect pair moment** `m_μ` (hypothesis `hAμ` of
`defect_genus_from_GUE`). -/
theorem pairMoment_airyInputs {β₁ β₂ μ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ) :
    AiryInputs (pairMoment β₁ β₂ μ) 2 (pairLaurent μ β₁ β₂) :=
  AiryInputs.add' (entireRep_disk_product h₁ h₂).airyInputs (pairConn_airyInputs h₁ h₂ hμ)

/-- **The connected expansion** (hypothesis `hZ` of `defect_genus_from_GUE`) with
`Z = defectLaurent`: `m_μ(u) - m_{β₁}(u) m_{β₂}(u) = ∑_{k ≤ N} Z_k u^{-k} + O(u^{-N-1})`. -/
theorem pairMoment_connected_expansion {β₁ β₂ μ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) (hμ : 0 < μ)
    (N : ℕ) : ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |pairMoment β₁ β₂ μ u - AiryExpansion.airyMomentB ![β₁] u *
          AiryExpansion.airyMomentB ![β₂] u -
        ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) N, defectLaurent μ β₁ β₂ k * u ^ (-k)| ≤
        C * u ^ (-((N : ℝ) + 1)) := by
  obtain ⟨C, hC⟩ := pairConn_expansion h₁ h₂ hμ N
  exact ⟨C, fun u hu => by unfold pairMoment; rw [add_sub_cancel_left]; exact hC u hu⟩

end MellinAveraging.Defect

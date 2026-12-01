import MellinAveraging.Final
import MellinAveraging.NaturalLog.Rescale

/-!
# The paper's objects in the `u_L = ln L` convention

The current paper uses `u_L = ln L` (`= e^{S₀}`), windows `e^{-ηu}` with `0 < η < 1/6`, and the
clock `𝒯(u) = exp(e^{8u})`; the formalization was written for `u′_L = log₂ L`, windows
`e^{-ηu′}` with `η < ln 2 / 6`, and the clock `exp(2^{8u′})`. Here the `ln`-convention objects
are **defined from scratch** with `Real.log`, and each is identified with its `log₂` counterpart.
With `c = ln 2` (`lnTwo`) and `λ = c^{-2/3}` (`lnTempScale`):

* ranks: `ln L = c · log₂ L`; `⌊e^u⌋ = ⌊2^{u/c}⌋` (`staircaseLn_eq`);
* temperatures: `(2/ln L)^{2/3} = λ (2/log₂ L)^{2/3}`, so `Z_L^{ln}(β) = Z_L^{log₂}(λβ)`
  (`cZLn_eq`, `gueThermalProductLn_eq`);
* complex temperatures: `β + iτ ln L` in the `ln` convention is `λβ + i(λcτ) log₂ L` in the `log₂`
  one, i.e. `(β, τ) ↦ (c^{-2/3} β, c^{1/3} τ)` (`plateauF2Ln_eq`, `thermalCoeffLn_eq`, …);
* Airy targets: `m_B(u; β) = m_B(u/c; λβ)` (`airyMomentB_ln`), and the same for the Airy form factor
  (`airySFF_ln`); hence the plateau coefficients obey
  `plateauLaurent β τ k = c^k plateauLaurent (λβ) (λcτ) k` (`plateauLaurent_ln`);
* the clock: `exp(e^{8u}) = exp(2^{8u/c})`, literally the same function of `L` (`clockLn_eq`);
* topological gravity: `Z_{g,n}(Λβ) = Λ^{(3/2)(2g+n-2)} Z_{g,n}(β)` (`topGravAmp_smul`).

The Mellin transform in the `ln` convention is taken from the first rank `u_2 = ln 2`
(`mellinLn`), the image of the lower limit `u′_2 = log₂ 2 = 1` of `mellinOne`; the paper's
eq:MFB(s) also starts at `L = 2`. Then `mellinLn (F ∘ (·/c)) = c^s · mellinOne F` exactly.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace MellinAveraging.NaturalLog

/-! ## The temperature factor `λ = (ln 2)^{-2/3}` -/

/-- `λ = (ln 2)^{-2/3}`: `(2/ln L)^{2/3} = λ (2/log₂ L)^{2/3}`. -/
def lnTempScale : ℝ := lnTwo⁻¹ ^ ((2 : ℝ) / 3)

theorem lnTempScale_pos : 0 < lnTempScale := Real.rpow_pos_of_pos (inv_pos.2 lnTwo_pos) _

/-- `λ c^{2/3} = 1`. -/
theorem lnTempScale_mul : lnTempScale * lnTwo ^ ((2 : ℝ) / 3) = 1 := by
  rw [lnTempScale, ← Real.mul_rpow (inv_nonneg.2 lnTwo_pos.le) lnTwo_pos.le,
    inv_mul_cancel₀ lnTwo_pos.ne', Real.one_rpow]

/-- `λ^{(3/2) e} = c^{-e}`. -/
theorem lnTempScale_rpow (e : ℝ) : lnTempScale ^ ((3 / 2 : ℝ) * e) = lnTwo⁻¹ ^ e := by
  rw [lnTempScale, ← Real.rpow_mul (inv_nonneg.2 lnTwo_pos.le)]
  congr 1
  ring

/-- `(2 / ln L)^{2/3} = λ (2 / log₂ L)^{2/3}` for natural `L`. -/
theorem two_div_log_rpow (L : ℕ) :
    (2 / Real.log L) ^ ((2 : ℝ) / 3) = lnTempScale * (2 / Real.logb 2 L) ^ ((2 : ℝ) / 3) := by
  have h : 2 / Real.log L = lnTwo⁻¹ * (2 / Real.logb 2 L) := by
    rw [logb_two_eq, div_div_eq_mul_div, ← mul_div_assoc, ← mul_assoc, mul_comm lnTwo⁻¹ 2,
      mul_assoc, inv_mul_cancel₀ lnTwo_pos.ne', mul_one]
  rw [h, Real.mul_rpow (inv_nonneg.2 lnTwo_pos.le)
    (div_nonneg zero_le_two (EdgeBounds.logb_two_nonneg L)), lnTempScale]

/-- `(2/(u/c))^{2/3} = c^{2/3} (2/u)^{2/3}` for `u ≥ 0`. -/
theorem two_div_div_rpow {u : ℝ} (hu : 0 ≤ u) :
    (2 / (u / lnTwo)) ^ ((2 : ℝ) / 3) = lnTwo ^ ((2 : ℝ) / 3) * (2 / u) ^ ((2 : ℝ) / 3) := by
  rw [div_div_eq_mul_div, mul_comm 2 lnTwo, mul_div_assoc,
    Real.mul_rpow lnTwo_pos.le (div_nonneg zero_le_two hu)]

/-! ## Ranks, staircases and the Mellin transform -/

/-- The rank parameter of the current paper, `u_L = ln L`. -/
def uRankLn (L : ℝ) : ℝ := Real.log L

/-- `u_L = c · u′_L` with `u′_L = log₂ L = RankAverage.uRank L`. -/
theorem uRankLn_eq (L : ℝ) : uRankLn L = lnTwo * RankAverage.uRank L := log_eq_mul_logb L

/-- The rank staircase in the `ln` convention: `F(u) = F_L` for `ln L ≤ u < ln (L+1)`. -/
def staircaseLn (Fseq : ℕ → ℂ) (u : ℝ) : ℂ := Fseq ⌊Real.exp u⌋₊

theorem staircaseLn_eq (Fseq : ℕ → ℂ) (u : ℝ) : staircaseLn Fseq u = staircase Fseq (u / lnTwo) := by
  rw [staircaseLn, staircase, exp_eq_two_rpow]

/-- The real rank extension in the `ln` convention, `F(u) = F_{⌊e^u⌋}`. -/
def rankExtensionLn (FL : ℕ → ℝ) (u : ℝ) : ℝ := FL ⌊Real.exp u⌋₊

theorem rankExtensionLn_eq (FL : ℕ → ℝ) (u : ℝ) :
    rankExtensionLn FL u = RankAverage.rankExtension FL (u / lnTwo) := by
  rw [rankExtensionLn, RankAverage.rankExtension, exp_eq_two_rpow]

/-- **The Mellin transform in the `ln` convention**, `∫_{u_2}^∞ u^{s-1} F(u) du` from the first
rank `u_2 = ln 2` (eq:MFB(s) sums over `L > 1`); it is the image of `mellinOne`, whose lower limit
is `log₂ 2 = 1`. -/
def mellinLn (F : ℝ → ℂ) (s : ℂ) : ℂ := ∫ u in Ioi (Real.log 2), (u : ℂ) ^ (s - 1) * F u

/-- **`M^{ln}_{F(·/c)}(s) = c^s M_F(s)`**, exactly, for every `s`. -/
theorem mellinLn_comp_div (F : ℝ → ℂ) (s : ℂ) :
    mellinLn (fun u => F (u / lnTwo)) s = (lnTwo : ℂ) ^ s * mellinOne F s := by
  have h := mellinFrom_comp_div lnTwo_pos zero_le_one F s
  rw [mul_one, mellinFrom_one] at h
  exact h

theorem mellinLn_staircaseLn (Fseq : ℕ → ℂ) (s : ℂ) :
    mellinLn (staircaseLn Fseq) s = (lnTwo : ℂ) ^ s * mellinOne (staircase Fseq) s := by
  rw [← mellinLn_comp_div]
  exact congrArg (fun F => mellinLn F s) (funext (staircaseLn_eq Fseq))

/-! ## Thermal traces of the GUE corners (eq:HL, eq:ZL, eq:FBL) -/

/-- `(2/u_L)^{2/3}` with `u_L = ln L`. -/
def kappaLn (L : ℕ) : ℝ := (2 / Real.log L) ^ ((2 : ℝ) / 3)

theorem kappaLn_eq (L : ℕ) : kappaLn L = lnTempScale * EdgeBounds.kappa L :=
  two_div_log_rpow L

/-- **eq:ZL in the `ln` convention**, `Z_L(β) = Σ_j e^{-β (2/ln L)^{2/3} ξ_j}`, at complex `β`;
`ξ_j = L^{1/6}(2√L - λ_j)`. -/
def cZLn (L : ℕ) (β : ℂ) (x : Fin L → ℝ) : ℂ :=
  ∑ b, Complex.exp (β * ((kappaLn L * EdgeBounds.edgeCoord L (x b) : ℝ) : ℂ))

/-- `Z_L^{ln}(β) = Z_L^{log₂}(λβ)`. -/
theorem cZLn_eq (L : ℕ) (β : ℂ) (x : Fin L → ℝ) :
    cZLn L β x = EdgeBounds.cZ L ((lnTempScale : ℂ) * β) x := by
  unfold cZLn EdgeBounds.cZ
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [kappaLn_eq]
  push_cast
  ring_nf

/-- **eq:FBL in the `ln` convention**: `F_{B,L} = ∏_{a∈B} Z_L(β_a)` for the corners of one array. -/
def gueThermalProductLn {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) {n : ℕ} (β : Fin n → ℝ)
    (ω : Ω) (L : ℕ) : ℝ :=
  ∏ a, (cZLn L (β a : ℂ) (ev L ω)).re

theorem gueThermalProductLn_eq {Ω : Type*} (ev : (L : ℕ) → Ω → (Fin L → ℝ)) {n : ℕ}
    (β : Fin n → ℝ) (ω : Ω) (L : ℕ) :
    gueThermalProductLn ev β ω L = gueThermalProduct ev (fun a => lnTempScale * β a) ω L := by
  unfold gueThermalProductLn gueThermalProduct
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [cZLn_eq]
  push_cast
  rfl

/-- `b_L = β + iτu_L` with `u_L = ln L`. -/
def plateauTempLn (β τ : ℝ) (L : ℕ) : ℂ := (β : ℂ) + ((τ * Real.log L : ℝ) : ℂ) * Complex.I

theorem lnTempScale_mul_plateauTempLn (β τ : ℝ) (L : ℕ) :
    (lnTempScale : ℂ) * plateauTempLn β τ L =
      ThermalMoments.plateauTemp (lnTempScale * β) (lnTempScale * lnTwo * τ) L := by
  unfold plateauTempLn ThermalMoments.plateauTemp
  rw [log_eq_mul_logb]
  push_cast
  ring

/-- **The form factor** `|Z_L(β + iτu_L)|²` in the `ln` convention. -/
def plateauF2Ln {Ω : Type*} (β τ : ℝ) (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (ω : Ω) (L : ℕ) : ℝ :=
  ‖cZLn L (plateauTempLn β τ L) (ev L ω)‖ ^ 2

/-- `|Z_L^{ln}(β + iτ ln L)|² = |Z_L^{log₂}(c^{-2/3}β + i c^{1/3}τ log₂ L)|²`. -/
theorem plateauF2Ln_eq {Ω : Type*} (β τ : ℝ) (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (ω : Ω) (L : ℕ) :
    plateauF2Ln β τ ev ω L =
      ThermalMoments.plateauF2 (lnTempScale * β) (lnTempScale * lnTwo * τ) ev ω L := by
  rw [plateauF2Ln, ThermalMoments.plateauF2, cZLn_eq, lnTempScale_mul_plateauTempLn]

/-! ## Airy targets -/

/-- **`m_B(u; β) = m_B(u/c; λβ)`** (the Airy moments depend on `(u, β)` only through
`β (2/u)^{2/3}`), for `u ≥ 0`. -/
theorem airyMomentB_ln {n : ℕ} (β : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    AiryExpansion.airyMomentB (fun a => lnTempScale * β a) (u / lnTwo) =
      AiryExpansion.airyMomentB β u := by
  unfold AiryExpansion.airyMomentB
  congr 1
  funext a
  rw [two_div_div_rpow hu]
  linear_combination β a * (2 / u) ^ ((2 : ℝ) / 3) * lnTempScale_mul

/-- The Airy targets in the `ln` convention: if `m_B(·; λβ)` has the expansion coefficients `f′`,
then `m_B(·; β)` has the coefficients `c^k f′_k`. -/
theorem airyInputs_airyMomentB_ln {n : ℕ} {β : Fin n → ℝ} {f' : ℤ → ℝ}
    (h : AiryInputs (AiryExpansion.airyMomentB (fun a => lnTempScale * β a)) n f') :
    AiryInputs (AiryExpansion.airyMomentB β) n (fun k => lnTwo ^ k * f' k) :=
  PlateauDefect.airyInputs_congr (AiryInputs.comp_div h lnTwo_pos lnTwo_le_one)
    (fun u hu => (airyMomentB_ln β (by linarith)).symm)

/-- `⟨Z_Ai(b₁; u) Z_Ai(b₂; u)⟩` depends on `(b_i, u)` only through `b_i (2/u)^{2/3}`. -/
theorem airyPairMoment_congr {b₁ b₂ b₁' b₂' : ℂ} {u u' : ℝ}
    (h₁ : b₁ * (((2 / u) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) = b₁' * (((2 / u') ^ ((2 : ℝ) / 3) : ℝ) : ℂ))
    (h₂ : b₂ * (((2 / u) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) = b₂' * (((2 / u') ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) :
    Airy.airyPairMoment b₁ b₂ u = Airy.airyPairMoment b₁' b₂' u' := by
  simp only [Airy.airyPairMoment, Airy.airyZmean, add_mul, h₁, h₂]

/-- **The Airy form factor in the `ln` convention**: `⟨|Z_Ai(β + iT; u)|²⟩` at
`(c^{-2/3}β, c^{-2/3}T, u/c)` equals its value at `(β, T, u)`, for `u ≥ 0`. -/
theorem airySFF_ln (β T : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Airy.airySFF (lnTempScale * β) (lnTempScale * T) (u / lnTwo) = Airy.airySFF β T u := by
  unfold Airy.airySFF
  have hlam : (lnTempScale : ℂ) * ((lnTwo ^ ((2 : ℝ) / 3) : ℝ) : ℂ) = 1 := by
    exact_mod_cast lnTempScale_mul
  congr 1
  refine airyPairMoment_congr ?_ ?_
  · rw [two_div_div_rpow hu, Complex.ofReal_mul]
    push_cast
    linear_combination ((β : ℂ) + T * Complex.I) * (((2 / u) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * hlam
  · rw [two_div_div_rpow hu, Complex.ofReal_mul]
    push_cast
    linear_combination ((β : ℂ) - T * Complex.I) * (((2 / u) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * hlam

/-- **The plateau coefficients in the `ln` convention**:
`plateauLaurent β τ k = c^k plateauLaurent (c^{-2/3}β) (c^{1/3}τ) k` for `k ≥ -1`
(uniqueness of the large-`u` expansion of the Airy form factor). -/
theorem plateauLaurent_ln {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) {k : ℤ} (hk : -1 ≤ k) :
    PlateauDefect.plateauLaurent β τ k =
      lnTwo ^ k * PlateauDefect.plateauLaurent (lnTempScale * β) (lnTempScale * lnTwo * τ) k := by
  have hβ' : 0 < lnTempScale * β := mul_pos lnTempScale_pos hβ
  have hτ' : 0 < lnTempScale * lnTwo * τ := mul_pos (mul_pos lnTempScale_pos lnTwo_pos) hτ
  have hA := PlateauDefect.airySFF_airyInputs hβ hτ
  have hB := AiryInputs.comp_div (PlateauDefect.airySFF_airyInputs hβ' hτ') lnTwo_pos lnTwo_le_one
  have hB' : AiryInputs (fun u => Airy.airySFF β (τ * u) u) 1
      (fun k => lnTwo ^ k * PlateauDefect.plateauLaurent (lnTempScale * β)
        (lnTempScale * lnTwo * τ) k) := by
    refine PlateauDefect.airyInputs_congr hB (fun u hu => ?_)
    have hT : lnTempScale * lnTwo * τ * (u / lnTwo) = lnTempScale * (τ * u) := by
      field_simp
    rw [hT, airySFF_ln β (τ * u) (by linarith)]
  exact AiryInputs.coeff_eq hA hB' (by simpa using hk)

/-! ## Topological gravity amplitudes under `β ↦ Λβ` -/

/-- **Homogeneity**: `Z_{g,k}(Λβ; u) = Λ^{(3/2)(2g+k-2)} Z_{g,k}(β; u)` for `k ≥ 1` boundaries at
positive temperatures (disk, cylinder, and the stable amplitudes `|d| = 3g-3+k`). -/
theorem topGravAmp_smul (g : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) {β : Fin k → ℝ}
    (hβ : ∀ i, 0 < β i) {Λ : ℝ} (hΛ : 0 < Λ) :
    Literature.topGravAmp g x (fun i => Λ * β i) =
      Λ ^ ((3 / 2 : ℝ) * (2 * g + k - 2)) * Literature.topGravAmp g x β := by
  have hΛβ : ∀ i, 0 < Λ * β i := fun i => mul_pos hΛ (hβ i)
  have hbw : ∀ (d : ℕ) (b : ℝ), 0 ≤ b →
      TopGrav.boundaryWeight d (Λ * b) = Λ ^ d * √Λ * TopGrav.boundaryWeight d b := by
    intro d b hb
    rw [TopGrav.boundaryWeight, TopGrav.boundaryWeight, Real.sqrt_mul hΛ.le, mul_pow]
    ring
  have hamp : ∀ g' : ℕ, 2 < 2 * g' + k → TopGrav.amplitude g' x (fun i => Λ * β i) =
      Λ ^ ((3 / 2 : ℝ) * (2 * g' + k - 2)) * TopGrav.amplitude g' x β := by
    intro g' hst
    rw [TopGrav.amplitude_eq g' x hΛβ, TopGrav.amplitude_eq g' x hβ, ← mul_assoc,
      mul_comm (Λ ^ _) (x ^ _), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdsum : ∑ i, d i = TopGrav.dimM g' k := (Finset.Nat.mem_antidiagonalTuple.1 hd)
    simp_rw [hbw _ _ (hβ _).le]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdsum,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hexp : Λ ^ ((3 / 2 : ℝ) * (2 * g' + k - 2)) = Λ ^ TopGrav.dimM g' k * √Λ ^ k := by
      have h3 : 3 ≤ 3 * g' + k := by omega
      have hdim : ((TopGrav.dimM g' k : ℕ) : ℝ) = 3 * g' + k - 3 := by
        rw [TopGrav.dimM, Nat.cast_sub h3]; push_cast; ring
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast (Λ ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hΛ.le, ← Real.rpow_add hΛ, hdim]
      congr 1
      ring
    rw [hexp]
    ring
  unfold Literature.topGravAmp
  split_ifs with h0 h1 h2
  · subst h0
    subst h1
    rw [TopGrav.disk_rescale x hΛ (hβ _)]
    norm_num
  · subst h0
    subst h2
    rw [TopGrav.cylinder_eq (hΛβ _) (hΛβ _), TopGrav.cylinder_eq (hβ _) (hβ _)]
    have hs : √(Λ * β ⟨0, by omega⟩ * (Λ * β ⟨1, by omega⟩)) =
        Λ * √(β ⟨0, by omega⟩ * β ⟨1, by omega⟩) := by
      rw [show Λ * β ⟨0, by omega⟩ * (Λ * β ⟨1, by omega⟩) =
          Λ ^ 2 * (β ⟨0, by omega⟩ * β ⟨1, by omega⟩) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΛ.le]
    rw [hs]
    norm_num
    have h0 := hβ ⟨0, by omega⟩
    have h1 := hβ ⟨1, by omega⟩
    field_simp
  · subst h0
    exact hamp 0 (by omega)
  · exact hamp g (by omega)

/-- The residue combination is homogeneous: scaling `g_B(j) ↦ r^j g_B(j)` multiplies the order-`k`
combination by `r^k`. -/
theorem residueCombination_scale {n : ℕ} (g : Finset (Fin n) → ℤ → ℂ) (N : ℕ) (k : ℤ) {r : ℂ}
    (hr : r ≠ 0) :
    residueCombination (fun B j => r ^ j * g B j) N k = r ^ k * residueCombination g N k := by
  unfold residueCombination
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_left_comm, Finset.mul_sum _ _ (r ^ k)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum _ _ hr, hx]
  · simp

/-! ## The prime-phase construction (§4.3, §5) -/

/-- **The clock of eq:thetaijalpha in the `ln` convention**, `𝒯(u) = exp(e^{8u})`. -/
def clockLn (u : ℝ) : ℝ := Real.exp (Real.exp (8 * u))

/-- `exp(e^{8u}) = exp(2^{8u/c})`: the two clocks are the same function of the rank. -/
theorem clockLn_eq (u : ℝ) : clockLn u = QuasiRandom.clock (u / lnTwo) := by
  rw [clockLn, QuasiRandom.clock, exp_eq_two_rpow (8 * u), mul_div_assoc]

/-- The oscillating part `F(u) - Π₀F(u)` along the trajectory in the `ln` convention: on the rank
cell `ln L ≤ u < ln (L+1)` (`L = ⌊e^u⌋`) the observable is frozen at rank `L` and the phases are
`θ_j(u) = 𝒯(u) log p_j` with `𝒯(u) = exp(e^{8u})`. -/
def oscFunLn {ι : ℕ → Type*} [∀ L, Fintype (ι L)] (F : ∀ L, (ι L → ℝ) → ℂ)
    (p : ∀ L, ι L → ℕ) (u : ℝ) : ℂ :=
  F ⌊Real.exp u⌋₊ (fun j => clockLn u * Real.log (p ⌊Real.exp u⌋₊ j)) -
    ∫ θ, F ⌊Real.exp u⌋₊ θ ∂QuasiRandom.phaseAvg (ι ⌊Real.exp u⌋₊)

theorem oscFunLn_eq {ι : ℕ → Type*} [∀ L, Fintype (ι L)] (F : ∀ L, (ι L → ℝ) → ℂ)
    (p : ∀ L, ι L → ℕ) (u : ℝ) : oscFunLn F p u = QuasiRandom.oscFun F p (u / lnTwo) := by
  rw [oscFunLn, QuasiRandom.oscFun, QuasiRandom.frozenOsc, clockLn_eq, exp_eq_two_rpow]

/-- The thermal coefficients `t_a(L) = β_a (2/u_L)^{2/3} L^{1/6}` of §4.3 with `u_L = ln L`. -/
def phaseTempLn {B : Type*} (β : B → ℂ) (L : ℕ) (a : B) : ℂ :=
  β a * (((2 / Real.log L) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 6) : ℝ) : ℂ)

theorem phaseTempLn_eq {B : Type*} (β : B → ℂ) (L : ℕ) :
    phaseTempLn β L = phaseTemp (fun a => (lnTempScale : ℂ) * β a) L := by
  funext a
  rw [phaseTempLn, phaseTemp, two_div_log_rpow]
  push_cast
  ring

/-- The prime-phase observables `F_L(θ) = ∏_a Tr exp[t_a(L)(D(θ) - 2√L)]` with `u_L = ln L`. -/
abbrev phaseObsSeqLn {B : Type*} [Fintype B] (β : B → ℂ) :
    ∀ L : ℕ, (QuasiRandom.PhaseIdx L (L ^ 3) → ℝ) → ℂ :=
  fun L => QuasiRandom.phaseObs L (L ^ 3) (phaseTempLn β L) (2 * Real.sqrt L)

theorem phaseObsSeqLn_eq {B : Type*} [Fintype B] (β : B → ℂ) :
    phaseObsSeqLn β = phaseObsSeq (fun a => (lnTempScale : ℂ) * β a) := by
  funext L
  simp only [phaseObsSeqLn, phaseObsSeq, phaseTempLn_eq]

/-- `t(L) = β (2/u_L)^{2/3} L^{1/6}` with `u_L = ln L` (zero-mode comparison). -/
def tcoefLn (β : ℝ) (L : ℕ) : ℝ :=
  β * (2 / Real.log L) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 6)

theorem tcoefLn_eq (β : ℝ) (L : ℕ) : tcoefLn β L = ZeroMode.tcoef (lnTempScale * β) L := by
  rw [tcoefLn, ZeroMode.tcoef, two_div_log_rpow]
  ring

/-- The plateau thermal coefficients `t_a(L) = (β_a + iτ_a u_L)(2/u_L)^{2/3} L^{1/6}`, `u_L = ln L`. -/
def thermalCoeffLn {B : Type*} (β τ : B → ℝ) (L : ℕ) (a : B) : ℂ :=
  ((β a : ℂ) + ((τ a * Real.log L : ℝ) : ℂ) * Complex.I) *
    (((2 / Real.log L) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 6) : ℝ) : ℂ)

theorem thermalCoeffLn_eq {B : Type*} (β τ : B → ℝ) (L : ℕ) :
    thermalCoeffLn β τ L =
      QuasiRandom.thermalCoeff (fun a => lnTempScale * β a) (fun a => lnTempScale * lnTwo * τ a) L := by
  funext a
  rw [thermalCoeffLn, QuasiRandom.thermalCoeff, two_div_log_rpow, log_eq_mul_logb]
  push_cast
  ring

/-- The prime-phase plateau observable `|Tr e^{t_L(D(θ) - 2√L)}|²` with `u_L = ln L`. -/
def plateauObsLn (β τ : ℝ) : ∀ L : ℕ, (QuasiRandom.PhaseIdx L (L ^ 3) → ℝ) → ℂ :=
  fun L => QuasiRandom.phaseObs L (L ^ 3) (thermalCoeffLn ![β, β] ![τ, -τ] L) (2 * Real.sqrt L)

theorem plateauObsLn_eq (β τ : ℝ) :
    plateauObsLn β τ = PlateauLindeberg.plateauObs (lnTempScale * β) (lnTempScale * lnTwo * τ) := by
  funext L
  rw [plateauObsLn, PlateauLindeberg.plateauObs, thermalCoeffLn_eq]
  congr 3
  · funext a; fin_cases a <;> simp
  · funext a; fin_cases a <;> simp

/-- `t_L = (β + iτu_L)(2/u_L)^{2/3} L^{1/6}` with `u_L = ln L` (eq:tL). -/
def plateauTLn (β τ : ℝ) (L : ℕ) : ℂ :=
  ((β : ℂ) + ((τ * Real.log L : ℝ) : ℂ) * Complex.I) *
    (((2 / Real.log L) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 6) : ℝ) : ℂ)

theorem plateauTLn_eq (β τ : ℝ) (L : ℕ) :
    plateauTLn β τ L = PlateauLindeberg.plateauT (lnTempScale * β) (lnTempScale * lnTwo * τ) L := by
  rw [plateauTLn, PlateauLindeberg.plateauT, two_div_log_rpow, log_eq_mul_logb]
  push_cast
  ring

/-- The plateau observable along the prime clock, `L = ⌊e^u⌋`, `θ_j = exp(e^{8u}) log p_j`. -/
def plateauTrajLn (β τ : ℝ) (u : ℝ) : ℂ :=
  plateauObsLn β τ ⌊Real.exp u⌋₊
    (fun j => clockLn u * Real.log (QuasiRandom.primeLabel ⌊Real.exp u⌋₊ j))

theorem plateauTrajLn_eq (β τ u : ℝ) :
    plateauTrajLn β τ u =
      PlateauLindeberg.plateauTraj (lnTempScale * β) (lnTempScale * lnTwo * τ) (u / lnTwo) := by
  rw [plateauTrajLn, PlateauLindeberg.plateauTraj, plateauObsLn_eq, clockLn_eq, exp_eq_two_rpow]

end MellinAveraging.NaturalLog

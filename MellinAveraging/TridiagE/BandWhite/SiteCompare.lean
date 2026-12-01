import Mathlib
import MellinAveraging.BandWhite.SiteCompare
import MellinAveraging.TridiagE.BandWhite.CovSite
import MellinAveraging.TridiagE.BandWhite.HighPassSum

/-!
# Band vs white at the site level, `Ω = e^k`

The analogue of `BandWhite.SiteCompare` for the model of `TridiagE.Model`, band
`k = TridiagE.rankBand L` (threshold `e^{(8m)³}`):

    |E 𝔷(H₀ + diag(whiteSite g)) - E 𝔷(H₀ + diag(bandSite g))| ≤ K (1 + log₂ L)^A 2^{-γk},

`γ = (1-ε)/(1+ε)` (**`site_band_white`**). Every declaration below shadows the one of the same
name in `MellinAveraging.BandWhite`; the Feynman–Kac/Hölder machinery (`sc_fk_holder`,
`sc_sum_fkW_mul_le_loops`, …) and the free-trace bounds are reused.

* `sc_compare_at`: the comparison at one rank; `sc_two_pow_four_le`: `(e^k)⁴ ≤ L^{1/3}`.
* `sc_le_bandScale`: the band is at least every `m` with `e^{(8m)³} ≤ y`;
  `sc_domErr_le_one`: `δ ≤ 1` eventually (`δ ≤ K_c (1 + log₂ L)⁹ e^{-k}`).
-/

open MeasureTheory ProbabilityTheory Finset Matrix NormedSpace Filter Topology
open MellinAveraging.CorrelatedDiag

namespace MellinAveraging.TridiagE.BandWhite

open MellinAveraging.BandWhite MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerModel MellinAveraging.TridiagDE

noncomputable section

/-- **One loop of the high-pass first moment**: summing `highpass_pathwise` against the free
single-loop weights gives `½ Σ_i ρ_i G_i + ¼ Σ_{i,j} κ_{ij} D_{ij}`. -/
lemma sc_single_loop_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * Real.pi) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ∑ P₁ : Fin 1 → Fin (m + 1) → Fin L, I4.fkW (paperEdgeOp L) (fun _ => t) m P₁ *
        ((I4.covQ (fun j l => Real.sqrt (1 + domErr k L D) * whiteSite L j l)
            (I4.fkL (fun _ => t) m P₁)
          - I4.covQ (bandSite k L D) (I4.fkL (fun _ => t) m P₁)) / 2) ≤
      (1 / 2) * ∑ i, rhoEnv k L D i * loopG L t m i
        + (1 / 4) * ∑ i, ∑ j, kapEnv k L D i j * loopD L t m i j := by
  calc _ ≤ ∑ P₁ : Fin 1 → Fin (m + 1) → Fin L, I4.fkW (paperEdgeOp L) (fun _ => t) m P₁ *
        ((1 / 2) * ∑ i, rhoEnv k L D i * I4.fkL (fun _ => t) m P₁ i ^ 2
          + (1 / 4) * ∑ i, ∑ j, kapEnv k L D i j *
            (I4.fkL (fun _ => t) m P₁ i - I4.fkL (fun _ => t) m P₁ j) ^ 2) :=
        Finset.sum_le_sum fun P₁ _ => mul_le_mul_of_nonneg_left
          (highpass_pathwise hPNT hk hDL hθ _) (fkW_paper_nonneg ht m P₁)
    _ = _ := by
        unfold loopG loopD
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun P _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P _ => by ring

/-- **The comparison at one rank `L`**, given the growth bound `G` (at covariance
`(4p + 6) L^{1/3}`, `p = (1+ε)/ε`) and the high-pass single-loop bound `H`:
`|E^W - E^B| ≤ δ G + G^α A^γ (8G)^α` with `A = n² H (Π_c C_c) (1 + log₂ L)^{4n}`,
`α = ε/(1+ε)`, `γ = (1-ε)/(1+ε)`. -/
lemma sc_compare_at (hPNT : PNTJohnstonYang) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {L : ℕ} (hL : 4 ≤ L) (hk : 1 ≤ rankBand L)
    (hDL : 4 * cornerDepth β L ≤ L) (hθ : bandTheta (rankBand L) L ≤ 2 * Real.pi)
    (hδ1 : domErr (rankBand L) L (cornerDepth β L) ≤ 1) {G H : ℝ} (hH0 : 0 ≤ H)
    (hGrow : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (M : Fin L → Λ → ℝ),
      (∀ ℓ : Fin L → ℝ, I4.covQ M ℓ ≤
        (4 * ((1 + ε) / ε) + 6) * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2) →
      ∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
        (I4.gaussPot M g) ∂stdGauss Λ ≤ G)
    (hHP : ∀ a : Fin n, ∀ m : ℕ, L ≤ m →
      (1 / 2) * ∑ i, rhoEnv (rankBand L) L (cornerDepth β L) i *
          loopG L (EdgeBounds.paperTau (β a) L) m i
        + (1 / 4) * ∑ i, ∑ j, kapEnv (rankBand L) L (cornerDepth β L) i j *
          loopD L (EdgeBounds.paperTau (β a) L) m i j ≤ H) :
    |(∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
          (I4.gaussPot (whiteSite L) g) ∂stdGauss (Fin L ⊕ Fin L)) -
        ∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
          (I4.gaussPot (bandSite (rankBand L) L (cornerDepth β L)) g)
          ∂stdGauss (primeWindowDE (rankBand L) × Bool)| ≤
      domErr (rankBand L) L (cornerDepth β L) * G +
        G ^ (ε / (1 + ε)) *
          ((n : ℝ) * n * H * (∏ c, (16 * (2 + 2 / β c) ^ 2 + 3)) *
            (1 + Real.logb 2 L) ^ (4 * n)) ^ ((1 - ε) / (1 + ε)) *
          (8 * G) ^ (ε / (1 + ε)) := by
  set k := rankBand L with hkdef
  set D := cornerDepth β L with hDdef
  set δ := domErr k L D with hδdef
  set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hTdef
  set τ : Fin n → ℝ := fun a => EdgeBounds.paperTau (β a) L with hτdef
  set p := (1 + ε) / ε with hpdef
  set lam := 4 * p + 6 with hlam
  set w := 1 + Real.logb 2 L with hw
  set Aq := (n : ℝ) * n * H * (∏ c, (16 * (2 + 2 / β c) ^ 2 + 3)) * w ^ (4 * n) with hAq
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hw1 : 1 ≤ w := by
    have := Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ L by omega) : (1 : ℝ) ≤ L)
    linarith
  have hT0 : 0 < T := Real.rpow_pos_of_pos hL0 _
  have hp1 : 1 ≤ p := by rw [hpdef, le_div_iff₀ hε0]; linarith
  have hδ0 : 0 ≤ δ := cs_domErr_nonneg k L D
  have hH : ∀ j k : Fin L, j ≠ k → paperEdgeOp L j k ≤ 0 :=
    fun j k hjk => paperEdgeOp_offdiag L (by omega) j k hjk
  have hτ0 : ∀ a, 0 ≤ τ a := by
    intro a
    have hlog : 0 ≤ Real.logb 2 L :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ L by omega))
    exact mul_nonneg (hβ a).le (Real.rpow_nonneg (div_nonneg (by norm_num) hlog) _)
  have hα0 : 0 ≤ ε / (1 + ε) := by positivity
  -- the two models
  obtain ⟨MW, hMW⟩ : ∃ MW : Fin L → Fin L ⊕ Fin L → ℝ,
      MW = fun j l => Real.sqrt (1 + δ) * whiteSite L j l := ⟨_, rfl⟩
  have hcovW : ∀ ℓ, I4.covQ MW ℓ = (1 + δ) * I4.covQ (whiteSite L) ℓ := by
    intro ℓ; rw [hMW, Sens.covQ_smul, Real.sq_sqrt (by linarith)]
  have hdom : ∀ ℓ, I4.covQ (bandSite k L D) ℓ ≤ I4.covQ MW ℓ := by
    intro ℓ; rw [hcovW]; exact covQ_bandSite_le hPNT hk hDL hθ ℓ
  have hcovW2 : ∀ ℓ : Fin L → ℝ, I4.covQ MW ℓ ≤ 4 * T * ∑ i, ℓ i ^ 2 := by
    intro ℓ
    rw [hcovW]
    have h1 := covQ_whiteSite_le ℓ
    have h2 := Sens.covQ_nonneg (whiteSite L) ℓ
    have h3 : (1 + δ) * I4.covQ (whiteSite L) ℓ ≤ 2 * I4.covQ (whiteSite L) ℓ :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  have hb : ∀ ℓ : Fin L → ℝ, (∀ j, 0 ≤ ℓ j) →
      (I4.covQ MW ℓ - I4.covQ (bandSite k L D) ℓ) / 2 ≤ 2 * T * ∑ j, ℓ j ^ 2 := by
    intro ℓ _
    have h1 := hcovW2 ℓ
    have h2 := Sens.covQ_nonneg (bandSite k L D) ℓ
    linarith
  -- the first moment, eventually in the Trotter level
  have hA : ∀ᶠ m in atTop, ∑ P, I4.fkW (paperEdgeOp L) τ m P *
      ((I4.covQ MW (I4.fkL τ m P) - I4.covQ (bandSite k L D) (I4.fkL τ m P)) / 2) ≤ Aq := by
    refine eventually_atTop.mpr ⟨L, fun m hm => ?_⟩
    have h1 := sc_sum_fkW_mul_le_loops hH hτ0 (m := m) (by omega)
      (fun ℓ => (I4.covQ MW ℓ - I4.covQ (bandSite k L D) ℓ) / 2)
      (fun x _ => sc_covQ_sub_sum_le (bandSite k L D) MW hdom x)
    refine h1.trans ?_
    have hTr0 : ∀ c, 0 ≤ trace (exp ((-(τ c)) • paperEdgeOp L)) :=
      fun c => sc_trace_nonneg L _
    have h2 : ∀ a, ∑ P₁ : Fin 1 → Fin (m + 1) → Fin L,
        I4.fkW (paperEdgeOp L) (fun _ => τ a) m P₁ *
          ((I4.covQ MW (I4.fkL (fun _ => τ a) m P₁)
            - I4.covQ (bandSite k L D) (I4.fkL (fun _ => τ a) m P₁)) / 2) ≤ H := by
      intro a
      rw [hMW]
      exact (sc_single_loop_le hPNT hk hDL hθ (hτ0 a) m).trans (hHP a m hm)
    calc (n : ℝ) * ∑ a, (∑ P₁ : Fin 1 → Fin (m + 1) → Fin L,
          I4.fkW (paperEdgeOp L) (fun _ => τ a) m P₁ *
            ((I4.covQ MW (I4.fkL (fun _ => τ a) m P₁)
              - I4.covQ (bandSite k L D) (I4.fkL (fun _ => τ a) m P₁)) / 2)) *
          ∏ c ∈ Finset.univ.erase a, trace (exp ((-(τ c)) • paperEdgeOp L))
        ≤ (n : ℝ) * ∑ a, H * ∏ c ∈ Finset.univ.erase a, trace (exp ((-(τ c)) • paperEdgeOp L)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_right (h2 a) (Finset.prod_nonneg fun c _ => hTr0 c))
            (Nat.cast_nonneg n)
      _ ≤ Aq := sc_sum_prod_erase_le hH0 hw1 _ _ hTr0
          (fun c => sc_trace_le hL (hβ c)) (fun c => by nlinarith [sq_nonneg (2 + 2 / β c)])
  -- Feynman–Kac/Hölder
  have hFK := sc_fk_holder hH hτ0 (bandSite k L D) MW hdom hε0 hε1 (c₁ := 2 * T) hT0 hb hA
  have e8 : 2 * (2 * T) ^ 2 / T ^ 2 = 8 := by field_simp; ring
  rw [e8] at hFK
  -- the exponential moments
  have hX : ∫ g, I4.thermalRe (paperEdgeOp L) τ (fun j => Real.sqrt p * I4.gaussPot MW g j)
      ∂stdGauss (Fin L ⊕ Fin L) ≤ G := by
    have hc : ∀ ℓ : Fin L → ℝ, I4.covQ (fun j l => Real.sqrt p * MW j l) ℓ ≤
        lam * T * ∑ i, ℓ i ^ 2 := by
      intro ℓ
      rw [Sens.covQ_smul, Real.sq_sqrt (by linarith)]
      have h1 := hcovW2 ℓ
      have h2 := Sens.covQ_nonneg MW ℓ
      have hS : 0 ≤ T * ∑ i, ℓ i ^ 2 := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ p)
      nlinarith
    have h := hGrow _ (fun j l => Real.sqrt p * MW j l) hc
    simp_rw [Sens.gaussPot_smul] at h
    exact h
  have hY : ∫ g, I4.thermalRe (paperEdgeOp L) τ (fun j => Real.sqrt (2 * T) * g j)
      ∂stdGauss (Fin L) ≤ G := by
    have hc : ∀ ℓ : Fin L → ℝ, I4.covQ (fun i l => Real.sqrt (2 * T) * sc_idM L i l) ℓ ≤
        lam * T * ∑ i, ℓ i ^ 2 := by
      intro ℓ
      rw [Sens.covQ_smul, Real.sq_sqrt (by positivity), sc_covQ_idM]
      have hS : 0 ≤ T * ∑ i, ℓ i ^ 2 := by positivity
      nlinarith
    have h := hGrow _ (fun i l => Real.sqrt (2 * T) * sc_idM L i l) hc
    simp_rw [Sens.gaussPot_smul, sc_gaussPot_idM] at h
    exact h
  have hZ : ∫ g, I4.thermalRe (paperEdgeOp L) τ (fun j => √3 * I4.gaussPot (whiteSite L) g j)
      ∂stdGauss (Fin L ⊕ Fin L) ≤ G := by
    have hc : ∀ ℓ : Fin L → ℝ, I4.covQ (fun j l => √3 * whiteSite L j l) ℓ ≤
        lam * T * ∑ i, ℓ i ^ 2 := by
      intro ℓ
      rw [Sens.covQ_smul, Real.sq_sqrt (by norm_num)]
      have h1 := covQ_whiteSite_le ℓ
      have hS : 0 ≤ T * ∑ i, ℓ i ^ 2 := by positivity
      nlinarith
    have h := hGrow _ (fun j l => √3 * whiteSite L j l) hc
    simp_rw [Sens.gaussPot_smul] at h
    exact h
  -- the noise scale `√(1+δ) → 1`
  have hS := Sens.abs_integral_thermalRe_scale_le hH hτ0 (whiteSite L) (a := 1)
    (b := Real.sqrt (1 + δ)) (by norm_num) (by rw [Real.sq_sqrt (by linarith)]; linarith)
  have eW : (fun g => I4.thermalRe (paperEdgeOp L) τ (fun j => 1 * I4.gaussPot (whiteSite L) g j))
      = fun g => I4.thermalRe (paperEdgeOp L) τ (I4.gaussPot (whiteSite L) g) := by
    funext g; simp only [one_mul]
  have eM : (fun g => I4.thermalRe (paperEdgeOp L) τ
      (fun j => Real.sqrt (1 + δ) * I4.gaussPot (whiteSite L) g j))
      = fun g => I4.thermalRe (paperEdgeOp L) τ (I4.gaussPot MW g) := by
    funext g; rw [hMW, Sens.gaussPot_smul]
  rw [eW, eM, Real.sq_sqrt (by linarith), one_pow,
    show (1 : ℝ) - (1 + δ) = -δ by ring, abs_neg, abs_of_nonneg hδ0] at hS
  have hS' := hS.trans (mul_le_mul_of_nonneg_left hZ hδ0)
  -- assemble
  have hX0 : 0 ≤ ∫ g, I4.thermalRe (paperEdgeOp L) τ
      (fun j => Real.sqrt p * I4.gaussPot MW g j) ∂stdGauss (Fin L ⊕ Fin L) :=
    integral_nonneg fun g => I4.thermalRe_nonneg hH hτ0 _
  have hY0 : 0 ≤ ∫ g, I4.thermalRe (paperEdgeOp L) τ (fun j => Real.sqrt (2 * T) * g j)
      ∂stdGauss (Fin L) :=
    integral_nonneg fun g => I4.thermalRe_nonneg hH hτ0 _
  have hXα := Real.rpow_le_rpow hX0 hX hα0
  have hYα := Real.rpow_le_rpow (by linarith) (mul_le_mul_of_nonneg_left hY (by norm_num : (0 : ℝ) ≤ 8)) hα0
  have hAγ0 : 0 ≤ Aq ^ ((1 - ε) / (1 + ε)) := by
    have hAq0 : 0 ≤ Aq := by
      rw [hAq]
      have : 0 ≤ ∏ c, (16 * (2 + 2 / β c) ^ 2 + 3) :=
        Finset.prod_nonneg fun c _ => by positivity
      positivity
    exact Real.rpow_nonneg hAq0 _
  have hFK' := hFK.trans (mul_le_mul (mul_le_mul_of_nonneg_right hXα hAγ0) hYα
    (Real.rpow_nonneg (by linarith) _)
    (mul_nonneg (Real.rpow_nonneg (hX0.trans hX) _) hAγ0))
  calc _ ≤ _ := abs_sub_le _ (∫ g, I4.thermalRe (paperEdgeOp L) τ (I4.gaussPot MW g)
        ∂stdGauss (Fin L ⊕ Fin L)) _
    _ ≤ δ * G + G ^ (ε / (1 + ε)) * Aq ^ ((1 - ε) / (1 + ε)) * (8 * G) ^ (ε / (1 + ε)) :=
        add_le_add hS' hFK'

/-- `(e^k)^4 ≤ L^{1/3}` at the rank's band (`L ≥ 2^20`). -/
lemma sc_two_pow_four_le {L : ℕ} (hL : 1048576 ≤ L) :
    (Real.exp 1 ^ rankBand L) ^ 4 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := by
  have h12 := hp_two_pow_rankBand_pow_twelve_le hL
  have hT0 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg L) _
  rw [← pow_le_pow_iff_left₀ (by positivity) hT0 (by norm_num : (3 : ℕ) ≠ 0), ← pow_mul,
    ← natCast_eq_cube L]
  exact h12

/-- **Band vs white at the site level**, given that the domination error is eventually `≤ 1`. -/
theorem sc_site_band_white_of_small (hPNT : PNTJohnstonYang) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ a, 0 < β a) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsmall : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → domErr (rankBand L) L (cornerDepth β L) ≤ 1) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      |(∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
            (I4.gaussPot (whiteSite L) g) ∂CorrelatedDiag.stdGauss (Fin L ⊕ Fin L)) -
        ∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
            (I4.gaussPot (bandSite (rankBand L) L (cornerDepth β L)) g)
            ∂CorrelatedDiag.stdGauss (primeWindowDE (rankBand L) × Bool)|
        ≤ K * (1 + Real.logb 2 L) ^ A * (2 : ℝ) ^ (-((1 - ε) / (1 + ε) * (rankBand L : ℝ))) := by
  obtain ⟨K₁, A₁, L₁, hHP⟩ := highpass_loop_bound β hβ
  obtain ⟨K₂, A₂, L₂, hG⟩ := I4.uniformGaussGrowth β hβ (4 * ((1 + ε) / ε) + 6)
  obtain ⟨L₃, hBC⟩ := band_conditions β
  obtain ⟨L₄, hδ1⟩ := hsmall
  set α := ε / (1 + ε) with hα
  set γ := (1 - ε) / (1 + ε) with hγ
  set Cn : ℝ := ∏ c, (16 * (2 + 2 / β c) ^ 2 + 3) with hCn
  have hCn0 : 0 ≤ Cn := Finset.prod_nonneg fun c _ => by positivity
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by rw [hα, div_le_one (by linarith)]; linarith
  have hγ0 : 0 ≤ γ := div_nonneg (by linarith) (by linarith)
  have hγ1 : γ ≤ 1 := by rw [hγ, div_le_one (by linarith)]; linarith
  refine ⟨hpKc β * |K₂| + 8 ^ α * |K₂| ^ α * |K₂| ^ α * ((n : ℝ) * n * |K₁| * Cn) ^ γ,
    9 + 2 * |A₂| + |A₁ + 4 * (n : ℝ)|, max (max L₁ L₂) (max (max L₃ L₄) 1048576),
    fun L hL => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL3 : L₃ ≤ L :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hL
  have hL4 : L₄ ≤ L :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hL
  have hL5 : 1048576 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  obtain ⟨hk1, hDL, hθπ⟩ := hBC L hL3
  set k := rankBand L with hkdef
  set w := 1 + Real.logb 2 L with hw
  set r := (2 : ℝ) ^ (-(k : ℝ)) with hr
  have hw1 : 1 ≤ w := by
    have := Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ L by omega) : (1 : ℝ) ≤ L)
    linarith
  have hw0 : 0 < w := by linarith
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  have hrk : r = 1 / (2 : ℝ) ^ k := by
    rw [hr, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hτ0 : ∀ a, 0 ≤ EdgeBounds.paperTau (β a) L := by
    intro a
    have hlog : 0 ≤ Real.logb 2 L :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ L by omega))
    exact mul_nonneg (hβ a).le (Real.rpow_nonneg (div_nonneg (by norm_num) hlog) _)
  set G := |K₂| * w ^ A₂ with hGdef
  have hG0 : 0 ≤ G := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hw0.le _)
  set H := |K₁| * w ^ A₁ * r with hHdef
  have hH0 : 0 ≤ H :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hw0.le _)) hr0.le
  have hGrow : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (M : Fin L → Λ → ℝ),
      (∀ ℓ : Fin L → ℝ, I4.covQ M ℓ ≤
        (4 * ((1 + ε) / ε) + 6) * (L : ℝ) ^ ((1 : ℝ) / 3) * ∑ i, ℓ i ^ 2) →
      ∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
        (I4.gaussPot M g) ∂stdGauss Λ ≤ G := by
    intro Λ _ _ M hM
    refine (hG L hL2 Λ M hM (fun a => EdgeBounds.paperTau (β a) L)
      fun a => ⟨by linarith [hτ0 a], by linarith [hτ0 a]⟩).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self K₂) (Real.rpow_nonneg hw0.le _)
  have hHP' : ∀ a : Fin n, ∀ m : ℕ, L ≤ m →
      (1 / 2) * ∑ i, rhoEnv k L (cornerDepth β L) i *
          loopG L (EdgeBounds.paperTau (β a) L) m i
        + (1 / 4) * ∑ i, ∑ j, kapEnv k L (cornerDepth β L) i j *
          loopD L (EdgeBounds.paperTau (β a) L) m i j ≤ H := by
    intro a m hm
    refine (hHP L hL1 a m hm).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K₁)
      (Real.rpow_nonneg hw0.le _)) hr0.le
  have key := sc_compare_at hPNT β hβ hε0 hε1 (L := L) (by omega) hk1 hDL
    (by linarith [Real.pi_pos]) (hδ1 L hL4) hH0 hGrow hHP'
  refine key.trans ?_
  -- the domination error
  have hδ := hp_domErr_le β (by omega) (sc_two_pow_four_le hL5)
  have hδ' : domErr k L (cornerDepth β L) ≤ hpKc β * w ^ (9 : ℕ) * r := by
    rw [hrk, ← mul_div_assoc, mul_one]
    exact hδ.trans (div_le_div_of_nonneg_left (mul_nonneg (hpKc_nonneg β) (pow_nonneg hw0.le 9))
      (by positivity) (two_pow_le_ePow k))
  -- the first moment
  have hAq : (n : ℝ) * n * H * Cn * w ^ (4 * n) ≤
      ((n : ℝ) * n * |K₁| * Cn) * w ^ (A₁ + 4 * (n : ℝ)) * r := by
    rw [Real.rpow_add hw0, show (4 * (n : ℝ)) = ((4 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, hHdef]
    exact le_of_eq (by ring)
  have hAq0 : 0 ≤ (n : ℝ) * n * H * Cn * w ^ (4 * n) := by positivity
  have hcomb := sc_combine (w := w) (r := r) (δ := domErr k L (cornerDepth β L)) (G := G)
    (X := G) (Y := G) (Aq := (n : ℝ) * n * H * Cn * w ^ (4 * n)) hw1 hr0 hr1 hα0 hα1 hγ0 hγ1
    (hpKc_nonneg β) (abs_nonneg K₂) (by positivity) hδ' le_rfl hG0 le_rfl hG0 le_rfl hAq0 hAq
  refine hcomb.trans (le_of_eq ?_)
  rw [hr, ← Real.rpow_mul (by norm_num)]
  congr 2
  ring

/-- The band is at least every `m` with `e^{(8m)³} ≤ y`. -/
lemma sc_le_bandScale {m : ℕ} {y : ℝ} (h : Real.exp 1 ^ ((8 * m) ^ 3) ≤ y) :
    m ≤ bandScale y := by
  have hm1 := succ_le_ePow_cube m
  have hmy : m ≤ ⌊y⌋₊ := Nat.le_floor (by linarith)
  have hP : Real.exp 1 ^ ((8 * m) ^ 3) ≤ (⌊y⌋₊ : ℝ) + 1 := by
    have := Nat.lt_floor_add_one y
    linarith
  have key : ∀ inst : DecidablePred
      (fun m : ℕ => Real.exp 1 ^ ((8 * m) ^ 3) ≤ (⌊y⌋₊ : ℝ) + 1),
      m ≤ max 1 (@Nat.findGreatest _ inst ⌊y⌋₊) := fun inst =>
    le_max_of_le_right (Nat.le_findGreatest hmy hP)
  unfold bandScale
  exact key _

/-- **The domination error at the rank's band is eventually `≤ 1`**
(`δ ≤ K_c (1 + log₂ L)⁹ e^{-k}`, `hp_domErr_le`, and `e^k ≥ 2^k ≥ K_c (1 + log₂ L)⁹` once
`(8m)³ ≤ (2/3) log L` for `m ≈ log₂ K_c + 9 log₂ log₂ L`). -/
lemma sc_domErr_le_one {n : ℕ} (β : Fin n → ℝ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → domErr (rankBand L) L (cornerDepth β L) ≤ 1 := by
  set Kc := hpKc β with hKc
  have hKc0 : 0 ≤ Kc := hpKc_nonneg β
  set c := Real.logb 2 (Kc + 1) + 1 with hc
  have hc1 : 1 ≤ c := by
    have := Real.logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ Kc + 1); linarith
  set S := 3072 * (c + 81) ^ 3 with hS
  have hS1 : 1 ≤ S := by
    have : (1 : ℝ) ≤ (c + 81) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  refine ⟨max 1048576 (2 ^ (⌈S ^ 2⌉₊ + 1)), fun L hL => ?_⟩
  have hL5 : 1048576 ≤ L := le_trans (le_max_left _ _) hL
  have hLS : 2 ^ (⌈S ^ 2⌉₊ + 1) ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set u := Real.logb 2 (L : ℝ) with hu
  set w := 1 + u with hw
  have hu2L : (2 : ℝ) ^ u = L := Real.rpow_logb (by norm_num) (by norm_num) hL0
  have huS : S ^ 2 + 1 ≤ u := by
    rw [hu, Real.le_logb_iff_rpow_le one_lt_two hL0]
    have h1 : (2 : ℝ) ^ (S ^ 2 + 1) ≤ (2 : ℝ) ^ (((⌈S ^ 2⌉₊ + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith [Nat.le_ceil (S ^ 2)])
    rw [Real.rpow_natCast] at h1
    exact h1.trans (by exact_mod_cast hLS)
  have hu0 : 0 ≤ u := by nlinarith
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  -- the comparison band `m`
  set x := Real.logb 2 (Kc + 1) + 9 * Real.logb 2 w with hx
  have hx0 : 0 ≤ x := by
    have := Real.logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ Kc + 1)
    have := Real.logb_nonneg one_lt_two hw1
    linarith
  set m := ⌈x⌉₊ with hm
  have hmx : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hxm : x ≤ m := Nat.le_ceil x
  -- (i) `K_c w⁹ ≤ 2^m`
  have hi : Kc * w ^ 9 ≤ (2 : ℝ) ^ m := by
    have e1 : (2 : ℝ) ^ x = (Kc + 1) * w ^ 9 := by
      rw [hx, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
        (by linarith), mul_comm (9 : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hw0, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have h2 : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hxm
    rw [Real.rpow_natCast, e1] at h2
    have : Kc * w ^ 9 ≤ (Kc + 1) * w ^ 9 := by nlinarith [pow_pos hw0 9]
    linarith
  -- (ii) `2^{(8m)³} ≤ rankEdge L`
  set s := w ^ ((1 : ℝ) / 6) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hw1 (by norm_num)
  have hs6 : s ^ 6 = w := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
  have hlogw : Real.logb 2 w ≤ 9 * s := by
    have h1 := Real.log_le_rpow_div hw0.le (by norm_num : (0 : ℝ) < 1 / 6)
    have h2 : (2 : ℝ) / 3 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    rw [Real.logb, div_le_iff₀ (by linarith)]
    rw [← hs] at h1
    have h3 : 0 ≤ Real.log w := Real.log_nonneg hw1
    nlinarith
  have hms : (m : ℝ) ≤ (c + 81) * s := by
    have : x + 1 ≤ c + 81 * s := by rw [hx, hc]; linarith
    nlinarith
  have hS3 : S ≤ s ^ 3 := by
    have h1 : S ^ 2 ≤ (s ^ 3) ^ 2 := by
      rw [← pow_mul, hs6]; linarith
    exact (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).mp h1
  have hlog2 : Real.log L = u * Real.log 2 := by
    rw [hu, Real.logb, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  have hii : (((8 * m) ^ 3 : ℕ) : ℝ) ≤ Real.log L * (2 / 3) := by
    push_cast
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (8 * (m : ℝ)) ^ 3 ≤ 512 * ((c + 81) * s) ^ 3 := by
      have := pow_le_pow_left₀ hm0 hms 3
      nlinarith
    have h2 : 512 * ((c + 81) * s) ^ 3 = S / 6 * s ^ 3 := by rw [hS]; ring
    have h3 : S / 6 * s ^ 3 ≤ s ^ 3 / 6 * s ^ 3 := by
      have : 0 ≤ s ^ 3 := by positivity
      nlinarith
    have h4 : s ^ 3 / 6 * s ^ 3 = w / 6 := by rw [← hs6]; ring
    have h5 : w / 6 ≤ Real.log L * (2 / 3) := by
      rw [hlog2, hw]
      have := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_gt_d9) hu0
      nlinarith
    linarith
  have hedge : Real.exp 1 ^ ((8 * m) ^ 3) ≤ EdgeWindow.rankEdge L := by
    rw [ePow_eq_exp]
    calc Real.exp (((8 * m) ^ 3 : ℕ) : ℝ) ≤ Real.exp (Real.log L * ((2 : ℝ) / 3)) :=
          Real.exp_le_exp.mpr hii
      _ = (L : ℝ) ^ ((2 : ℝ) / 3) := (Real.rpow_def_of_pos hL0 _).symm
      _ ≤ ((L : ℝ) + 1) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow hL0.le (by linarith) (by norm_num)
      _ ≤ EdgeWindow.rankEdge L := by
          unfold EdgeWindow.rankEdge
          have : 0 ≤ ((L : ℝ) + 1) ^ ((2 : ℝ) / 3) := by positivity
          linarith
  have hkm : m ≤ rankBand L := sc_le_bandScale hedge
  -- (iii) conclude
  have h2k : Kc * w ^ 9 ≤ Real.exp 1 ^ rankBand L :=
    hi.trans ((two_pow_le_ePow m).trans (ePow_mono hkm))
  have hδ := hp_domErr_le β (by omega) (sc_two_pow_four_le hL5)
  rw [← hKc] at hδ
  refine hδ.trans ?_
  rw [div_le_one (by positivity)]
  exact h2k

/-- **Band vs white at the site level** (`notes/band_white/PROOF.md` §4, §6.4, §7): at the
paper's temperatures, band `k = rankBand L` and depth `D = cornerDepth β L`,
`|E 𝔷(H₀ + diag(whiteSite g)) - E 𝔷(H₀ + diag(bandSite g))| ≤ K (1 + log₂ L)^A 2^{-γk}`,
`γ = (1-ε)/(1+ε)`. -/
theorem site_band_white (hPNT : PNTJohnstonYang) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K A : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      |(∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
            (I4.gaussPot (whiteSite L) g) ∂CorrelatedDiag.stdGauss (Fin L ⊕ Fin L)) -
        ∫ g, I4.thermalRe (paperEdgeOp L) (fun a => EdgeBounds.paperTau (β a) L)
            (I4.gaussPot (bandSite (rankBand L) L (cornerDepth β L)) g)
            ∂CorrelatedDiag.stdGauss (primeWindowDE (rankBand L) × Bool)|
        ≤ K * (1 + Real.logb 2 L) ^ A * (2 : ℝ) ^ (-((1 - ε) / (1 + ε) * (rankBand L : ℝ))) :=
  sc_site_band_white_of_small hPNT β hβ hε0 hε1 (sc_domErr_le_one β)

end

end MellinAveraging.TridiagE.BandWhite

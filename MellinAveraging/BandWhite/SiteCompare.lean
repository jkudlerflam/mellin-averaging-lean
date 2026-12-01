import Mathlib
import MellinAveraging.BandWhite.CovSite
import MellinAveraging.BandWhite.HighPassSum
import MellinAveraging.BandWhite.Sensitivity
import MellinAveraging.I4.GrowthUniform

/-!
# Band vs white at the site level (`notes/band_white/PROOF.md` §4, §6.4, §7)

The Feynman–Kac/Hölder comparison of the two site-reduced Gaussian models at the paper's
temperatures `τ_a = paperTau (β a) L`, band `k = rankBand L`, depth `D = cornerDepth β L`:

    |E 𝔷(H₀ + diag(whiteSite g)) - E 𝔷(H₀ + diag(bandSite g))| ≤ K (1 + log₂ L)^A 2^{-γk},

`γ = (1-ε)/(1+ε)` (**`site_band_white`**).

Route: `M_P = bandSite`, `M_W = √(1+δ) whiteSite` (`δ = domErr k L D`), so `C_P ≤ C_W`
(`covQ_bandSite_le`).

* Feynman–Kac/Hölder (`sc_fk_holder`) with `c₁ = 2T`, `c₂ = T` (`T = L^{1/3}`); the first
  moment `Σ_P w_P b(ℓ_P)` factorizes into single loops (`sc_sum_fkW_mul_le_loops`,
  `sc_covQ_sub_sum_le`), each bounded by the high-pass envelope (`highpass_pathwise`) and
  `highpass_loop_bound`; the other loops contribute free traces
  `Tr e^{-τ_c H₀} ≤ C_c (1 + log₂ L)⁴` (`I4.trace_exp_paperEdgeOp_le`, `I4.trace_factor_le`).
  The exponential moments are bounded by `I4.uniformGaussGrowth`.
* Noise scale `√(1+δ) → 1` (`Sens.abs_integral_thermalRe_scale_le`) costs `δ E 𝔷(√3 ξ^W)`, and
  `δ ≤ K_c (1 + log₂ L)⁹ 2^{-k}` (`hp_domErr_le`).
* `sc_compare_at`: the comparison at one rank; `sc_site_band_white_of_small`: the theorem given
  `δ ≤ 1` eventually; `sc_domErr_le_one`: `δ ≤ 1` eventually (`2^k ≥ K_c (1 + log₂ L)⁹`, from the
  lower bound `sc_le_bandScale` on the band).

The `sc_`-prefixed Feynman–Kac/Hölder lemmas are copies of those of `BandWhite/FKHolder.lean`:
that module cannot be imported together with `BandWhite/HighPassSum.lean` (both declare
`MellinAveraging.BandWhite.sum_fin_one`).
-/

open MeasureTheory ProbabilityTheory Finset Matrix NormedSpace Filter Topology
open MellinAveraging.CorrelatedDiag

namespace MellinAveraging.BandWhite

noncomputable section

/-! ## Feynman–Kac/Hölder (copy of `BandWhite/FKHolder.lean`) -/


/-! ### Elementary inequalities for finite sums -/

/-- **Weighted Hölder** for finite sums: `Σ w f g ≤ (Σ w f^p)^{1/p} (Σ w g^q)^{1/q}`. -/
lemma sc_weighted_holder {ι : Type*} (s : Finset ι) {w f g : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∑ i ∈ s, w i * (f i * g i) ≤
      (∑ i ∈ s, w i * f i ^ p) ^ (1 / p) * (∑ i ∈ s, w i * g i ^ q) ^ (1 / q) := by
  have hsum : 1 / p + 1 / q = 1 := by
    rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq
    (f := fun i => w i ^ (1 / p) * f i) (g := fun i => w i ^ (1 / q) * g i)
    (fun i hi => mul_nonneg (Real.rpow_nonneg (hw i hi) _) (hf i hi))
    (fun i hi => mul_nonneg (Real.rpow_nonneg (hw i hi) _) (hg i hi))
  have e1 : ∑ i ∈ s, w i * (f i * g i) =
      ∑ i ∈ s, (w i ^ (1 / p) * f i) * (w i ^ (1 / q) * g i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hw' : w i ^ (1 / p) * w i ^ (1 / q) = w i := by
      rw [← Real.rpow_add' (hw i hi) (by rw [hsum]; norm_num), hsum, Real.rpow_one]
    calc w i * (f i * g i) = (w i ^ (1 / p) * w i ^ (1 / q)) * (f i * g i) := by rw [hw']
      _ = _ := by ring
  have e2 : ∀ (r : ℝ) (h : ι → ℝ), r ≠ 0 → (∀ i ∈ s, 0 ≤ h i) →
      ∑ i ∈ s, (w i ^ (1 / r) * h i) ^ r = ∑ i ∈ s, w i * h i ^ r := by
    intro r h hr hh
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i hi) _) (hh i hi), ← Real.rpow_mul (hw i hi),
      one_div_mul_cancel hr, Real.rpow_one]
  rw [e1, ← e2 p f hpq.ne_zero hf, ← e2 q g hpq.symm.ne_zero hg]
  exact h

/-- `e^a - e^{a'} ≤ e^a (a - a')`. -/
lemma sc_exp_sub_exp_le (a a' : ℝ) : Real.exp a - Real.exp a' ≤ Real.exp a * (a - a') := by
  have e1 : Real.exp a' = Real.exp a * Real.exp (-(a - a')) := by
    rw [← Real.exp_add]; ring_nf
  have h3 := Real.add_one_le_exp (-(a - a'))
  have h4 := Real.exp_pos a
  rw [e1]
  nlinarith

/-- **The abstract comparison inequality** for `Σ_i w_i e^{q_i/2}` with ordered exponents
`qP ≤ qW` (`b = (qW - qP)/2`, `p = (1+ε)/ε`):
`Σ w (e^{qW/2} - e^{qP/2}) ≤ (Σ w e^{p qW/2})^{ε/(1+ε)} (Σ w b)^{(1-ε)/(1+ε)} (Σ w b²)^{ε/(1+ε)}`. -/
theorem sc_sum_exp_sub_le_holder {ι : Type*} [Fintype ι] (w qW qP : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hq : ∀ i, qP i ≤ qW i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∑ i, w i * (Real.exp (qW i / 2) - Real.exp (qP i / 2)) ≤
      (∑ i, w i * Real.exp ((1 + ε) / ε * qW i / 2)) ^ (ε / (1 + ε)) *
      (∑ i, w i * ((qW i - qP i) / 2)) ^ ((1 - ε) / (1 + ε)) *
      (∑ i, w i * ((qW i - qP i) / 2) ^ 2) ^ (ε / (1 + ε)) := by
  set b : ι → ℝ := fun i => (qW i - qP i) / 2 with hbdef
  have hb : ∀ i, 0 ≤ b i := fun i => by simp only [hbdef]; linarith [hq i]
  set p : ℝ := (1 + ε) / ε with hpdef
  have hpq : p.HolderConjugate (1 + ε) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [hpdef, lt_div_iff₀ hε0]; linarith
    · rw [hpdef, inv_div]
      field_simp
      ring
  -- step 1: `e^{a} - e^{a'} ≤ e^{a} (a - a')`
  have h1 : ∑ i, w i * (Real.exp (qW i / 2) - Real.exp (qP i / 2)) ≤
      ∑ i, w i * (Real.exp (qW i / 2) * b i) := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
    have := sc_exp_sub_exp_le (qW i / 2) (qP i / 2)
    simp only [hbdef]
    convert this using 2
    ring
  -- step 2: Hölder with `p, 1 + ε`
  have h2 := sc_weighted_holder Finset.univ (fun i _ => hw i)
    (fun i _ => (Real.exp_pos (qW i / 2)).le) (fun i _ => hb i) hpq
  have e2 : ∀ i, Real.exp (qW i / 2) ^ p = Real.exp ((1 + ε) / ε * qW i / 2) := fun i => by
    rw [← Real.exp_mul, hpdef]; ring_nf
  simp only [e2] at h2
  -- step 3: `b^{1+ε} = b^{1-ε} b^{2ε}` and Hölder with `1/(1-ε), 1/ε`
  have hpq2 : ((1 - ε)⁻¹).HolderConjugate ε⁻¹ := Real.HolderConjugate.one_sub_inv_inv hε0 hε1
  have h3 := sc_weighted_holder Finset.univ (fun i _ => hw i)
    (f := fun i => b i ^ (1 - ε)) (g := fun i => b i ^ (2 * ε))
    (fun i _ => Real.rpow_nonneg (hb i) _) (fun i _ => Real.rpow_nonneg (hb i) _) hpq2
  have e3 : ∀ i, b i ^ (1 - ε) * b i ^ (2 * ε) = b i ^ (1 + ε) := fun i => by
    rw [← Real.rpow_add' (hb i) (by linarith)]; ring_nf
  have e4 : ∀ i, (b i ^ (1 - ε)) ^ (1 - ε)⁻¹ = b i := fun i => by
    rw [← Real.rpow_mul (hb i), mul_inv_cancel₀ (by linarith), Real.rpow_one]
  have e5 : ∀ i, (b i ^ (2 * ε)) ^ ε⁻¹ = b i ^ 2 := fun i => by
    rw [← Real.rpow_mul (hb i), show 2 * ε * ε⁻¹ = ((2 : ℕ) : ℝ) by field_simp; norm_num,
      Real.rpow_natCast]
  simp only [e3, e4, e5, one_div, inv_inv] at h3
  -- assemble
  set S1 := ∑ i, w i * b i with hS1
  set S2 := ∑ i, w i * b i ^ 2 with hS2
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hb i)
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hX : 0 ≤ ∑ i, w i * Real.exp ((1 + ε) / ε * qW i / 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le
  have hB : 0 ≤ ∑ i, w i * b i ^ (1 + ε) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hb i) _)
  have h4 : (∑ i, w i * b i ^ (1 + ε)) ^ (1 / (1 + ε)) ≤
      S1 ^ ((1 - ε) / (1 + ε)) * S2 ^ (ε / (1 + ε)) := by
    refine (Real.rpow_le_rpow hB h3 (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg hS1 _) (Real.rpow_nonneg hS2 _), ← Real.rpow_mul hS1,
      ← Real.rpow_mul hS2]
    congr 2 <;> ring
  have h5 : 1 / p = ε / (1 + ε) := by rw [hpdef, one_div_div]
  rw [h5] at h2
  refine h1.trans (h2.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hX _)

/-! ### The Trotter level -/

section Trotter

variable {N nb : ℕ}

/-- `E_g trot(M g) = Σ_P W(P) e^{ℓ(P)ᵀ C ℓ(P)/2}` (`integral_trot_gauss` at `s = 1`). -/
lemma sc_integral_trot_gaussPot {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (H₀ : Matrix (Fin N) (Fin N) ℝ) (t : Fin nb → ℝ) (m : ℕ) (M : Fin N → Λ → ℝ) :
    ∫ g, I4.trot H₀ t m (I4.gaussPot M g) ∂(stdGauss Λ) =
      ∑ P : Fin nb → Fin (m + 1) → Fin N,
        I4.fkW H₀ t m P * Real.exp (I4.covQ M (I4.fkL t m P) / 2) := by
  have h := I4.integral_trot_gauss H₀ t m M 1
  simp only [one_mul, one_pow] at h
  exact h

/-- **Feynman–Kac comparison with Hölder at `m` Trotter slices.** For ordered covariances
`ℓᵀC_Pℓ ≤ ℓᵀC_Wℓ`, `b = ½ ℓᵀ(C_W - C_P)ℓ ≥ 0`, `ε ∈ (0,1)`:
`0 ≤ E_W trot - E_P trot ≤ (E_{√p M_W} trot)^{ε/(1+ε)} (Σ w b)^{(1-ε)/(1+ε)} (Σ w b²)^{ε/(1+ε)}`,
`p = (1+ε)/ε`. -/
theorem sc_fk_holder_trot {H₀ : Matrix (Fin N) (Fin N) ℝ} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) {Λ₁ Λ₂ : Type} [Fintype Λ₁] [DecidableEq Λ₁]
    [Fintype Λ₂] [DecidableEq Λ₂]
    (MP : Fin N → Λ₁ → ℝ) (MW : Fin N → Λ₂ → ℝ) (hdom : ∀ ℓ, I4.covQ MP ℓ ≤ I4.covQ MW ℓ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ) :
    0 ≤ (∫ g, I4.trot H₀ t m (I4.gaussPot MW g) ∂stdGauss Λ₂) -
        ∫ g, I4.trot H₀ t m (I4.gaussPot MP g) ∂stdGauss Λ₁ ∧
    (∫ g, I4.trot H₀ t m (I4.gaussPot MW g) ∂stdGauss Λ₂) -
        (∫ g, I4.trot H₀ t m (I4.gaussPot MP g) ∂stdGauss Λ₁) ≤
      (∫ g, I4.trot H₀ t m (fun j => Real.sqrt ((1 + ε) / ε) * I4.gaussPot MW g j)
          ∂stdGauss Λ₂) ^ (ε / (1 + ε)) *
      (∑ P, I4.fkW H₀ t m P *
          ((I4.covQ MW (I4.fkL t m P) - I4.covQ MP (I4.fkL t m P)) / 2)) ^ ((1 - ε) / (1 + ε)) *
      (∑ P, I4.fkW H₀ t m P *
          ((I4.covQ MW (I4.fkL t m P) - I4.covQ MP (I4.fkL t m P)) / 2) ^ 2) ^ (ε / (1 + ε)) := by
  have hp := I4.integral_trot_gauss H₀ t m MW (Real.sqrt ((1 + ε) / ε))
  rw [Real.sq_sqrt (by positivity)] at hp
  rw [sc_integral_trot_gaussPot, sc_integral_trot_gaussPot, hp, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hw := fun P => I4.fkW_nonneg hH ht m P
  refine ⟨Finset.sum_nonneg fun P _ =>
    mul_nonneg (hw P) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)), ?_⟩
  · linarith [hdom (I4.fkL t m P)]
  · exact sc_sum_exp_sub_le_holder (fun P => I4.fkW H₀ t m P) (fun P => I4.covQ MW (I4.fkL t m P))
      (fun P => I4.covQ MP (I4.fkL t m P)) hw (fun P => hdom _) hε0 hε1

/-! ### The second moment by white noise -/

/-- The identity coupling `δ_{il}`: `gaussPot (sc_idM N) g = g` is white noise on the sites. -/
def sc_idM (N : ℕ) : Fin N → Fin N → ℝ := fun i l => if i = l then 1 else 0

lemma sc_gaussPot_idM (g : Fin N → ℝ) : I4.gaussPot (sc_idM N) g = g := by
  funext j; simp [I4.gaussPot, sc_idM]

lemma sc_covQ_idM (ℓ : Fin N → ℝ) : I4.covQ (sc_idM N) ℓ = ∑ j, ℓ j ^ 2 := by
  simp [I4.covQ, cov, sc_idM, sq]

/-- **Second moment by a white exponential moment**: if `0 ≤ b(ℓ) ≤ c₁ Σ_j ℓ_j²` for `ℓ ≥ 0`
and `c₂ > 0`, then `Σ_P W b(ℓ_P)² ≤ (2c₁²/c₂²) E_g trot(√(2c₂) g)`, `g` standard Gaussian on
the sites (`x² ≤ 2eˣ`, `E e^{√(2c₂)⟨ℓ,g⟩} = e^{c₂ Σ ℓ²}`). -/
theorem sc_sum_fkW_sq_le_white {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) (m : ℕ)
    (b : (Fin N → ℝ) → ℝ) {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hb0 : ∀ ℓ : Fin N → ℝ, (∀ j, 0 ≤ ℓ j) → 0 ≤ b ℓ)
    (hb : ∀ ℓ : Fin N → ℝ, (∀ j, 0 ≤ ℓ j) → b ℓ ≤ c₁ * ∑ j, ℓ j ^ 2) :
    ∑ P, I4.fkW H₀ t m P * b (I4.fkL t m P) ^ 2 ≤
      2 * c₁ ^ 2 / c₂ ^ 2 *
        ∫ g, I4.trot H₀ t m (fun j => Real.sqrt (2 * c₂) * g j) ∂stdGauss (Fin N) := by
  have hI := I4.integral_trot_gauss H₀ t m (sc_idM N) (Real.sqrt (2 * c₂))
  simp only [sc_gaussPot_idM, sc_covQ_idM] at hI
  rw [Real.sq_sqrt (by positivity)] at hI
  rw [hI, Finset.mul_sum]
  refine Finset.sum_le_sum fun P _ => ?_
  have hL := I4.fkL_nonneg ht m P
  have h0 := hb0 _ hL
  have h1 := hb _ hL
  set S := ∑ j, I4.fkL t m P j ^ 2 with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc₂.le hS)
  have hx : (c₂ * S) ^ 2 ≤ 2 * Real.exp (c₂ * S) := by nlinarith [mul_nonneg hc₂.le hS]
  have hb2 : b (I4.fkL t m P) ^ 2 ≤ 2 * c₁ ^ 2 / c₂ ^ 2 * Real.exp (2 * c₂ * S / 2) := by
    rw [show 2 * c₂ * S / 2 = c₂ * S by ring]
    calc b (I4.fkL t m P) ^ 2 ≤ (c₁ * S) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = c₁ ^ 2 * (c₂ * S) ^ 2 / c₂ ^ 2 := by field_simp
      _ ≤ c₁ ^ 2 * (2 * Real.exp (c₂ * S)) / c₂ ^ 2 := by gcongr
      _ = 2 * c₁ ^ 2 / c₂ ^ 2 * Real.exp (c₂ * S) := by ring
  calc I4.fkW H₀ t m P * b (I4.fkL t m P) ^ 2
      ≤ I4.fkW H₀ t m P * (2 * c₁ ^ 2 / c₂ ^ 2 * Real.exp (2 * c₂ * S / 2)) :=
        mul_le_mul_of_nonneg_left hb2 (I4.fkW_nonneg hH ht m P)
    _ = 2 * c₁ ^ 2 / c₂ ^ 2 * (I4.fkW H₀ t m P * Real.exp (2 * c₂ * S / 2)) := by ring

/-! ### Multi-loop factorization -/

/-- The single-loop path weight `[p closed] Π_r K(p_r, p_{r+1})`, `K = e^{-(τ/m)H₀}`. -/
def sc_loopW (H₀ : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ) (m : ℕ) (p : Fin (m + 1) → Fin N) : ℝ :=
  if p 0 = p (Fin.last m) then SAO.pathProd (I4.sliceK H₀ (τ / m)) p else 0

/-- The single-loop occupation times `(τ/m) #{r : p_{r+1} = j}`. -/
def sc_loopL (τ : ℝ) (m : ℕ) (p : Fin (m + 1) → Fin N) : Fin N → ℝ := fun j => τ / m * I4.occ p j

/-- `Σ_p w_p = Tr K^m = Tr e^{-τH₀}`. -/
lemma sc_sum_loopW (H₀ : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ p, sc_loopW H₀ τ m p = trace (exp ((-τ) • H₀)) := by
  unfold sc_loopW
  rw [← SAO.trace_pow_eq_sum_paths, I4.sliceK, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  congr 2
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  field_simp

lemma sc_fkW_eq_prod_loopW (H₀ : Matrix (Fin N) (Fin N) ℝ) (t : Fin nb → ℝ) (m : ℕ)
    (P : Fin nb → Fin (m + 1) → Fin N) : I4.fkW H₀ t m P = ∏ a, sc_loopW H₀ (t a) m (P a) := rfl

lemma sc_fkL_eq_sum_loopL (t : Fin nb → ℝ) (m : ℕ) (P : Fin nb → Fin (m + 1) → Fin N) :
    I4.fkL t m P = ∑ a, sc_loopL (t a) m (P a) := by
  funext j; simp only [I4.fkL, sc_loopL, Finset.sum_apply]

lemma sc_fkW_one (H₀ : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ) (m : ℕ)
    (P₁ : Fin 1 → Fin (m + 1) → Fin N) :
    I4.fkW H₀ (fun _ => τ) m P₁ = sc_loopW H₀ τ m (P₁ 0) := by
  simp only [I4.fkW, sc_loopW, Fin.prod_univ_one]

lemma sc_fkL_one (τ : ℝ) (m : ℕ) (P₁ : Fin 1 → Fin (m + 1) → Fin N) :
    I4.fkL (fun _ : Fin 1 => τ) m P₁ = sc_loopL τ m (P₁ 0) := by
  funext j; simp only [I4.fkL, sc_loopL, Fin.sum_univ_one]

lemma sc_sum_fin_one {X : Type*} [Fintype X] (F : X → ℝ) :
    ∑ P₁ : Fin 1 → X, F (P₁ 0) = ∑ p, F p :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ (fun _ => rfl)

/-- **Multi-loop factorization**: for a functional with `b(Σ_a x_a) ≤ n Σ_a b(x_a)` on
nonnegative vectors (e.g. a PSD quadratic form, `sc_covQ_sub_sum_le`), the `n`-loop first moment is
bounded by single-loop first moments times free traces of the other loops. -/
theorem sc_sum_fkW_mul_le_loops {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) {m : ℕ} (hm : 1 ≤ m)
    (b : (Fin N → ℝ) → ℝ)
    (hbsum : ∀ x : Fin nb → Fin N → ℝ, (∀ a j, 0 ≤ x a j) → b (∑ a, x a) ≤ nb * ∑ a, b (x a)) :
    ∑ P, I4.fkW H₀ t m P * b (I4.fkL t m P) ≤
      nb * ∑ a, (∑ P₁ : Fin 1 → Fin (m + 1) → Fin N,
          I4.fkW H₀ (fun _ => t a) m P₁ * b (I4.fkL (fun _ => t a) m P₁)) *
        ∏ c ∈ Finset.univ.erase a, Matrix.trace (NormedSpace.exp ((-(t c)) • H₀)) := by
  have hx : ∀ (P : Fin nb → Fin (m + 1) → Fin N) a j, 0 ≤ sc_loopL (t a) m (P a) j :=
    fun P a j => mul_nonneg (div_nonneg (ht a) (Nat.cast_nonneg m)) (I4.occ_nonneg _ _)
  have hfac : ∀ a, ∑ P, I4.fkW H₀ t m P * b (sc_loopL (t a) m (P a)) =
      (∑ P₁ : Fin 1 → Fin (m + 1) → Fin N,
          I4.fkW H₀ (fun _ => t a) m P₁ * b (I4.fkL (fun _ => t a) m P₁)) *
        ∏ c ∈ Finset.univ.erase a, Matrix.trace (NormedSpace.exp ((-(t c)) • H₀)) := by
    intro a
    set F : Fin nb → (Fin (m + 1) → Fin N) → ℝ := fun c p =>
      if c = a then sc_loopW H₀ (t a) m p * b (sc_loopL (t a) m p) else sc_loopW H₀ (t c) m p
      with hFdef
    have h1 : ∀ P : Fin nb → Fin (m + 1) → Fin N,
        I4.fkW H₀ t m P * b (sc_loopL (t a) m (P a)) = ∏ c, F c (P c) := by
      intro P
      rw [← Finset.mul_prod_erase Finset.univ (fun c => F c (P c)) (Finset.mem_univ a)]
      have hW : I4.fkW H₀ t m P = sc_loopW H₀ (t a) m (P a) *
          ∏ c ∈ Finset.univ.erase a, sc_loopW H₀ (t c) m (P c) :=
        (Finset.mul_prod_erase Finset.univ (fun c => sc_loopW H₀ (t c) m (P c))
          (Finset.mem_univ a)).symm
      have hE : ∏ c ∈ Finset.univ.erase a, F c (P c) =
          ∏ c ∈ Finset.univ.erase a, sc_loopW H₀ (t c) m (P c) :=
        Finset.prod_congr rfl fun c hc => by
          simp only [hFdef, ite_eq_right (Finset.ne_of_mem_erase hc)]
      rw [hE, hW]
      simp only [hFdef, ite_eq_left rfl]
      ring
    rw [Finset.sum_congr rfl fun P _ => h1 P, ← Fintype.prod_sum,
      ← Finset.mul_prod_erase Finset.univ (fun c => ∑ p, F c p) (Finset.mem_univ a)]
    congr 1
    · simp only [hFdef, ite_eq_left rfl]
      rw [← sc_sum_fin_one (fun p => sc_loopW H₀ (t a) m p * b (sc_loopL (t a) m p))]
      refine Finset.sum_congr rfl fun P₁ _ => ?_
      rw [sc_fkW_one, sc_fkL_one]
    · refine Finset.prod_congr rfl fun c hc => ?_
      simp only [hFdef, ite_eq_right (Finset.ne_of_mem_erase hc)]
      exact sc_sum_loopW H₀ (t c) hm
  calc ∑ P, I4.fkW H₀ t m P * b (I4.fkL t m P)
      ≤ ∑ P, I4.fkW H₀ t m P * (nb * ∑ a, b (sc_loopL (t a) m (P a))) := by
        refine Finset.sum_le_sum fun P _ => ?_
        rw [sc_fkL_eq_sum_loopL]
        exact mul_le_mul_of_nonneg_left (hbsum _ (hx P)) (I4.fkW_nonneg hH ht m P)
    _ = nb * ∑ a, ∑ P, I4.fkW H₀ t m P * b (sc_loopL (t a) m (P a)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun P _ => by ring
    _ = _ := by rw [Finset.sum_congr rfl fun a _ => hfac a]

end Trotter

/-! ### PSD quadratic functionals: `b(Σ_a x_a) ≤ n Σ_a b(x_a)` -/

section Quadratic

variable {N : ℕ}

lemma sc_covQ_eq_sum_sq {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (M : Fin N → Λ → ℝ)
    (ℓ : Fin N → ℝ) : I4.covQ M ℓ = ∑ l, (∑ i, ℓ i * M i l) ^ 2 := by
  unfold I4.covQ cov
  have h1 : ∀ i j, ℓ i * ℓ j * ∑ l, M i l * M j l = ∑ l, (ℓ i * M i l) * (ℓ j * M j l) := by
    intro i j; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [h1]
  have h2 : ∀ i, ∑ j, ∑ l, (ℓ i * M i l) * (ℓ j * M j l) =
      ∑ l, ∑ j, (ℓ i * M i l) * (ℓ j * M j l) := fun i => Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq, Finset.sum_mul_sum]

/-- `n Σ_a u_a² - (Σ_a u_a)² = ½ Σ_{a,c} (u_a - u_c)²`. -/
lemma sc_card_mul_sum_sq_sub {n : ℕ} (u : Fin n → ℝ) :
    (n : ℝ) * ∑ a, u a ^ 2 - (∑ a, u a) ^ 2 = 1 / 2 * ∑ a, ∑ c, (u a - u c) ^ 2 := by
  have h1 : ∑ a, ∑ c, (u a - u c) ^ 2 =
      ∑ a, ∑ _c : Fin n, u a ^ 2 + ∑ _a : Fin n, ∑ c, u c ^ 2 - 2 * ∑ a, ∑ c, u a * u c := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∑ a : Fin n, ∑ _c : Fin n, u a ^ 2 = n * ∑ a, u a ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
  have h3 : ∑ _a : Fin n, ∑ c : Fin n, u c ^ 2 = n * ∑ a, u a ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : ∑ a, ∑ c, u a * u c = (∑ a, u a) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [h1, h2, h3, h4]
  ring

/-- The same identity summed over a family of linear functionals `φ_l`. -/
lemma sc_card_mul_sum_sum_sq_sub {n : ℕ} {ι : Type*} [Fintype ι] (φ : ι → Fin n → ℝ) :
    (n : ℝ) * ∑ a, ∑ l, φ l a ^ 2 - ∑ l, (∑ a, φ l a) ^ 2 =
      1 / 2 * ∑ a, ∑ c, ∑ l, (φ l a - φ l c) ^ 2 := by
  have e1 : ∑ a, ∑ l, φ l a ^ 2 = ∑ l, ∑ a, φ l a ^ 2 := Finset.sum_comm
  have e2 : ∑ a, ∑ c, ∑ l, (φ l a - φ l c) ^ 2 = ∑ l, ∑ a, ∑ c, (φ l a - φ l c) ^ 2 := by
    have e3 : ∀ a, ∑ c, ∑ l, (φ l a - φ l c) ^ 2 = ∑ l, ∑ c, (φ l a - φ l c) ^ 2 :=
      fun a => Finset.sum_comm
    rw [Finset.sum_congr rfl fun a _ => e3 a]
    exact Finset.sum_comm
  rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => sc_card_mul_sum_sq_sub (φ l)

/-- `n Σ_a q(x_a) - q(Σ_a x_a) = ½ Σ_{a,c} q(x_a - x_c)` for `q = covQ M`. -/
lemma sc_covQ_card_mul_sum_sub {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (M : Fin N → Λ → ℝ) (x : Fin n → Fin N → ℝ) :
    (n : ℝ) * ∑ a, I4.covQ M (x a) - I4.covQ M (∑ a, x a) =
      1 / 2 * ∑ a, ∑ c, I4.covQ M (x a - x c) := by
  simp only [sc_covQ_eq_sum_sq]
  have hsum : ∀ l, ∑ i, (∑ a, x a) i * M i l = ∑ a, ∑ i, x a i * M i l := fun l => by
    simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hsub : ∀ a c l, ∑ i, (x a - x c) i * M i l =
      ∑ i, x a i * M i l - ∑ i, x c i * M i l := fun a c l => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  simp_rw [hsum, hsub]
  exact sc_card_mul_sum_sum_sq_sub (fun l a => ∑ i, x a i * M i l)

/-- **The PSD sum bound** for `b = ½ ℓᵀ(C_W - C_P)ℓ` with `C_P ≤ C_W`:
`b(Σ_a x_a) ≤ n Σ_a b(x_a)` (the hypothesis of `sc_sum_fkW_mul_le_loops`). -/
theorem sc_covQ_sub_sum_le {Λ₁ Λ₂ : Type*} [Fintype Λ₁] [DecidableEq Λ₁] [Fintype Λ₂]
    [DecidableEq Λ₂] (MP : Fin N → Λ₁ → ℝ) (MW : Fin N → Λ₂ → ℝ)
    (hdom : ∀ ℓ, I4.covQ MP ℓ ≤ I4.covQ MW ℓ) {n : ℕ} (x : Fin n → Fin N → ℝ) :
    (I4.covQ MW (∑ a, x a) - I4.covQ MP (∑ a, x a)) / 2 ≤
      n * ∑ a, (I4.covQ MW (x a) - I4.covQ MP (x a)) / 2 := by
  have hW := sc_covQ_card_mul_sum_sub MW x
  have hP := sc_covQ_card_mul_sum_sub MP x
  have h : 0 ≤ ∑ a, ∑ c, (I4.covQ MW (x a - x c) - I4.covQ MP (x a - x c)) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => sub_nonneg.mpr (hdom _)
  simp only [Finset.sum_sub_distrib] at h
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end Quadratic

/-! ### The limit `m → ∞` -/

section Limit

variable {N nb : ℕ}

/-- `E_g trot_m(s M g) → E_g Π_a Tr e^{-t_a(H₀ + s diag(M g))}` (Trotter and dominated
convergence, as in `I4.integral_thermalRe_le`). -/
lemma sc_tendsto_integral_trot {Λ : Type*} [Fintype Λ] {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a)
    (M : Fin N → Λ → ℝ) (s : ℝ) :
    Tendsto (fun m : ℕ => ∫ g, I4.trot H₀ t m (fun j => s * I4.gaussPot M g j) ∂stdGauss Λ)
      atTop (𝓝 (∫ g, I4.thermalRe H₀ t (fun j => s * I4.gaussPot M g j) ∂stdGauss Λ)) := by
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine tendsto_integral_of_dominated_convergence (I4.gaussMajorant H₀ M t |s|)
    (fun m => ((I4.continuous_trot H₀ t (m + 1)).comp
      (I4.continuous_smul_gaussPot M s)).aestronglyMeasurable)
    (I4.integrable_gaussMajorant M t |s|) (fun m => Eventually.of_forall fun g => ?_)
    (Eventually.of_forall fun g => (I4.tendsto_trot H₀ t _).comp (tendsto_add_atTop_nat 1))
  rw [Real.norm_eq_abs, abs_of_nonneg (I4.trot_nonneg hH ht _ _)]
  refine (I4.trot_le hH ht (by omega) _).trans ?_
  unfold I4.gaussMajorant
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (I4.freeProd_nonneg hH t ht)
  have hT0 : 0 ≤ ∑ a, t a := Finset.sum_nonneg fun a _ => ht a
  have h1 : ∑ j, |s * I4.gaussPot M g j| ≤ |s| * ∑ l, I4.colAbs M l * |g l| := by
    simp_rw [abs_mul]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (I4.sum_abs_gaussPot_le M g) (abs_nonneg _)
  calc (∑ a, t a) * ∑ j, |s * I4.gaussPot M g j|
      ≤ (∑ a, t a) * (|s| * ∑ l, I4.colAbs M l * |g l|) := mul_le_mul_of_nonneg_left h1 hT0
    _ = (∑ a, t a) * |s| * ∑ l, I4.colAbs M l * |g l| := by ring

lemma sc_tendsto_integral_trot_one {Λ : Type*} [Fintype Λ] {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a)
    (M : Fin N → Λ → ℝ) :
    Tendsto (fun m : ℕ => ∫ g, I4.trot H₀ t m (I4.gaussPot M g) ∂stdGauss Λ)
      atTop (𝓝 (∫ g, I4.thermalRe H₀ t (I4.gaussPot M g) ∂stdGauss Λ)) := by
  simpa only [one_mul] using sc_tendsto_integral_trot hH ht M 1

lemma sc_tendsto_integral_trot_white {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) (s : ℝ) :
    Tendsto (fun m : ℕ => ∫ g, I4.trot H₀ t m (fun j => s * g j) ∂stdGauss (Fin N))
      atTop (𝓝 (∫ g, I4.thermalRe H₀ t (fun j => s * g j) ∂stdGauss (Fin N))) := by
  simpa only [sc_gaussPot_idM] using sc_tendsto_integral_trot hH ht (sc_idM N) s

/-- **Monotonicity in the covariance** (Feynman–Kac): `E_P 𝔷 ≤ E_W 𝔷` for `C_P ≤ C_W`. -/
theorem sc_fk_holder_nonneg {H₀ : Matrix (Fin N) (Fin N) ℝ} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) {Λ₁ Λ₂ : Type} [Fintype Λ₁] [DecidableEq Λ₁]
    [Fintype Λ₂] [DecidableEq Λ₂]
    (MP : Fin N → Λ₁ → ℝ) (MW : Fin N → Λ₂ → ℝ) (hdom : ∀ ℓ, I4.covQ MP ℓ ≤ I4.covQ MW ℓ) :
    0 ≤ (∫ g, I4.thermalRe H₀ t (I4.gaussPot MW g) ∂stdGauss Λ₂) -
        ∫ g, I4.thermalRe H₀ t (I4.gaussPot MP g) ∂stdGauss Λ₁ :=
  ge_of_tendsto ((sc_tendsto_integral_trot_one hH ht MW).sub (sc_tendsto_integral_trot_one hH ht MP))
    (Eventually.of_forall fun m =>
      (sc_fk_holder_trot hH ht MP MW hdom (ε := 1 / 2) (by norm_num) (by norm_num) m).1)

/-- **Feynman–Kac comparison with Hölder for the thermal products.** With `C_P ≤ C_W`,
`b = ½ℓᵀ(C_W - C_P)ℓ ≤ c₁ Σ_j ℓ_j²` on `ℓ ≥ 0`, `c₂ > 0`, `ε ∈ (0,1)`, and the first moment
`Σ_P W b(ℓ_P) ≤ A` eventually in the number of Trotter slices:
`|E_W 𝔷 - E_P 𝔷| ≤ (E_{√p M_W} 𝔷)^{ε/(1+ε)} A^{(1-ε)/(1+ε)} ((2c₁²/c₂²) E_{√(2c₂) g} 𝔷)^{ε/(1+ε)}`,
`p = (1+ε)/ε`, `g` white noise on the sites. (Also `E_W 𝔷 - E_P 𝔷 ≥ 0`: `sc_fk_holder_nonneg`.) -/
theorem sc_fk_holder {H₀ : Matrix (Fin N) (Fin N) ℝ} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) {Λ₁ Λ₂ : Type} [Fintype Λ₁] [DecidableEq Λ₁]
    [Fintype Λ₂] [DecidableEq Λ₂]
    (MP : Fin N → Λ₁ → ℝ) (MW : Fin N → Λ₂ → ℝ) (hdom : ∀ ℓ, I4.covQ MP ℓ ≤ I4.covQ MW ℓ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {A c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hb : ∀ ℓ : Fin N → ℝ, (∀ j, 0 ≤ ℓ j) →
      (I4.covQ MW ℓ - I4.covQ MP ℓ) / 2 ≤ c₁ * ∑ j, ℓ j ^ 2)
    (hA : ∀ᶠ m in atTop, ∑ P, I4.fkW H₀ t m P *
      ((I4.covQ MW (I4.fkL t m P) - I4.covQ MP (I4.fkL t m P)) / 2) ≤ A) :
    |(∫ g, I4.thermalRe H₀ t (I4.gaussPot MW g) ∂stdGauss Λ₂) -
        ∫ g, I4.thermalRe H₀ t (I4.gaussPot MP g) ∂stdGauss Λ₁| ≤
      (∫ g, I4.thermalRe H₀ t (fun j => Real.sqrt ((1 + ε) / ε) * I4.gaussPot MW g j)
          ∂stdGauss Λ₂) ^ (ε / (1 + ε)) * A ^ ((1 - ε) / (1 + ε)) *
      (2 * c₁ ^ 2 / c₂ ^ 2 *
        ∫ g, I4.thermalRe H₀ t (fun j => Real.sqrt (2 * c₂) * g j) ∂stdGauss (Fin N)) ^
          (ε / (1 + ε)) := by
  have hα : 0 ≤ ε / (1 + ε) := by positivity
  have hβ : 0 ≤ (1 - ε) / (1 + ε) := div_nonneg (by linarith) (by linarith)
  have tW := sc_tendsto_integral_trot_one hH ht MW
  have tP := sc_tendsto_integral_trot_one hH ht MP
  have tX := sc_tendsto_integral_trot hH ht MW (Real.sqrt ((1 + ε) / ε))
  have tY := sc_tendsto_integral_trot_white hH ht (t := t) (H₀ := H₀) (Real.sqrt (2 * c₂))
  have tR := ((tX.rpow_const (Or.inr hα)).mul_const (A ^ ((1 - ε) / (1 + ε)))).mul
    ((tY.const_mul (2 * c₁ ^ 2 / c₂ ^ 2)).rpow_const (Or.inr hα))
  have hlev : ∀ᶠ m : ℕ in atTop,
      (∫ g, I4.trot H₀ t m (I4.gaussPot MW g) ∂stdGauss Λ₂) -
        (∫ g, I4.trot H₀ t m (I4.gaussPot MP g) ∂stdGauss Λ₁) ≤
      (∫ g, I4.trot H₀ t m (fun j => Real.sqrt ((1 + ε) / ε) * I4.gaussPot MW g j)
          ∂stdGauss Λ₂) ^ (ε / (1 + ε)) * A ^ ((1 - ε) / (1 + ε)) *
        (2 * c₁ ^ 2 / c₂ ^ 2 *
          ∫ g, I4.trot H₀ t m (fun j => Real.sqrt (2 * c₂) * g j) ∂stdGauss (Fin N)) ^
            (ε / (1 + ε)) := by
    filter_upwards [hA] with m hm
    refine (sc_fk_holder_trot hH ht MP MW hdom hε0 hε1 m).2.trans ?_
    have hS1 : 0 ≤ ∑ P, I4.fkW H₀ t m P *
        ((I4.covQ MW (I4.fkL t m P) - I4.covQ MP (I4.fkL t m P)) / 2) :=
      Finset.sum_nonneg fun P _ => mul_nonneg (I4.fkW_nonneg hH ht m P)
        (by linarith [hdom (I4.fkL t m P)])
    have hS2 : 0 ≤ ∑ P, I4.fkW H₀ t m P *
        ((I4.covQ MW (I4.fkL t m P) - I4.covQ MP (I4.fkL t m P)) / 2) ^ 2 :=
      Finset.sum_nonneg fun P _ => mul_nonneg (I4.fkW_nonneg hH ht m P) (sq_nonneg _)
    have hS2le := sc_sum_fkW_sq_le_white hH ht m (fun ℓ => (I4.covQ MW ℓ - I4.covQ MP ℓ) / 2) hc₂
      (fun ℓ _ => by linarith [hdom ℓ]) hb
    have hX0 : 0 ≤ ∫ g, I4.trot H₀ t m (fun j => Real.sqrt ((1 + ε) / ε) * I4.gaussPot MW g j)
        ∂stdGauss Λ₂ := integral_nonneg fun g => I4.trot_nonneg hH ht m _
    have e1 := Real.rpow_le_rpow hS1 hm hβ
    have e2 := Real.rpow_le_rpow hS2 hS2le hα
    have hXa := Real.rpow_nonneg hX0 (ε / (1 + ε))
    exact mul_le_mul (mul_le_mul_of_nonneg_left e1 hXa) e2 (Real.rpow_nonneg hS2 _)
      (mul_nonneg hXa (Real.rpow_nonneg (hS1.trans hm) _))
  rw [abs_of_nonneg (sc_fk_holder_nonneg hH ht MP MW hdom)]
  exact le_of_tendsto_of_tendsto (tW.sub tP) tR hlev

end Limit

/-! ## The ingredients at the paper's temperatures -/

section Ingredients

open MellinAveraging.WhiteNoiseLimit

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

/-- The free trace at the paper's temperature: `Tr e^{-τH₀} ≤ (16(2 + 2/b)² + 3)(1 + log₂ L)⁴`. -/
lemma sc_trace_le {L : ℕ} (hL : 4 ≤ L) {b : ℝ} (hb : 0 < b) :
    trace (exp ((-(EdgeBounds.paperTau b L)) • paperEdgeOp L)) ≤
      (16 * (2 + 2 / b) ^ 2 + 3) * (1 + Real.logb 2 L) ^ 4 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set u := Real.logb 2 (L : ℝ) with hu
  have hu2 : 2 ≤ u := by
    refine I4.logb_ge_of_le ?_
    have : ((4 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    norm_num at this ⊢; linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hv0, hvge, -⟩ := I4.tempScale_facts hu2
  set v := (2 / u) ^ ((2 : ℝ) / 3) with hv
  have hτ : EdgeBounds.paperTau b L = b * v := rfl
  have hτ0 : 0 < EdgeBounds.paperTau b L := by rw [hτ]; positivity
  have hτb : b / u ≤ EdgeBounds.paperTau b L := by
    rw [hτ]
    calc b / u ≤ b * (2 / u) := by rw [mul_div_assoc']; gcongr; linarith
      _ ≤ b * v := mul_le_mul_of_nonneg_left hvge hb.le
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  have hlog : Real.log L ≤ u := by
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h2' : 0 < Real.log 2 := Real.log_pos one_lt_two
    have e : Real.log L = u * Real.log 2 := by
      rw [hu, Real.logb, div_mul_cancel₀ _ h2'.ne']
    rw [e]; nlinarith
  have h1 := I4.trace_exp_paperEdgeOp_le L (by omega) hτ0
  have h2 := I4.trace_factor_le hb hu0 hτb hlog0 hlog
  have h3 : 0 ≤ Real.log L / EdgeBounds.paperTau b L := div_nonneg hlog0 hτ0.le
  have h4 : (2 + Real.log L / EdgeBounds.paperTau b L) ^ 2 ≤
      (2 + 2 * (Real.log L / EdgeBounds.paperTau b L)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

lemma sc_trace_nonneg (L : ℕ) (s : ℝ) : 0 ≤ trace (exp (s • paperEdgeOp L)) := by
  rw [Sens.trace_exp_smul_eq_sum (paperEdgeOp_isHermitian L)]
  exact Finset.sum_nonneg fun i _ => (Real.exp_pos _).le

/-- `n Σ_a H Π_{c≠a} Tr_c ≤ n² H (Π_c C_c) w^{4n}` for `0 ≤ Tr_c ≤ C_c w⁴`, `C_c ≥ 1`, `w ≥ 1`. -/
lemma sc_sum_prod_erase_le {n : ℕ} {H w : ℝ} (hH : 0 ≤ H) (hw : 1 ≤ w) (Tr C : Fin n → ℝ)
    (hTr0 : ∀ c, 0 ≤ Tr c) (hTr : ∀ c, Tr c ≤ C c * w ^ 4) (hC : ∀ c, 1 ≤ C c) :
    (n : ℝ) * ∑ a, H * ∏ c ∈ Finset.univ.erase a, Tr c ≤
      n * n * H * (∏ c, C c) * w ^ (4 * n) := by
  have hf1 : ∀ c, 1 ≤ C c * w ^ 4 := fun c =>
    one_le_mul_of_one_le_of_one_le (hC c) (one_le_pow₀ hw)
  have hprod : ∀ a, ∏ c ∈ Finset.univ.erase a, Tr c ≤ (∏ c, C c) * w ^ (4 * n) := by
    intro a
    have e : (∏ c, C c) * w ^ (4 * n) = ∏ c, (C c * w ^ 4) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, mul_comm 4 n]
    rw [e, ← Finset.mul_prod_erase Finset.univ (fun c => C c * w ^ 4) (Finset.mem_univ a)]
    have h1 : ∏ c ∈ Finset.univ.erase a, Tr c ≤ ∏ c ∈ Finset.univ.erase a, (C c * w ^ 4) :=
      Finset.prod_le_prod₀ (fun c _ => hTr0 c) (fun c _ => hTr c)
    have h2 : 0 ≤ ∏ c ∈ Finset.univ.erase a, (C c * w ^ 4) :=
      Finset.prod_nonneg fun c _ => by linarith [hf1 c]
    nlinarith [hf1 a]
  have hsum : ∑ a, H * ∏ c ∈ Finset.univ.erase a, Tr c ≤
      ∑ _a : Fin n, H * ((∏ c, C c) * w ^ (4 * n)) :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hprod a) hH
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The final arithmetic: the scale error `δ G` and the Hölder product
`X^α A^γ (8Y)^α` are both `≤ K w^{A'} r^γ`. -/
lemma sc_combine {w r δ G X Y Aq Kc K₂ K₄ A₂ A₄ α γ : ℝ}
    (hw : 1 ≤ w) (hr0 : 0 < r) (hr1 : r ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hKc : 0 ≤ Kc) (hK₂ : 0 ≤ K₂) (hK₄ : 0 ≤ K₄)
    (hδ : δ ≤ Kc * w ^ (9 : ℕ) * r)
    (hG : G ≤ K₂ * w ^ A₂) (hX0 : 0 ≤ X) (hX : X ≤ G) (hY0 : 0 ≤ Y) (hY : Y ≤ G)
    (hA0 : 0 ≤ Aq) (hA : Aq ≤ K₄ * w ^ A₄ * r) :
    δ * G + X ^ α * Aq ^ γ * (8 * Y) ^ α ≤
      (Kc * K₂ + 8 ^ α * K₂ ^ α * K₂ ^ α * K₄ ^ γ) * w ^ (9 + 2 * |A₂| + |A₄|) * r ^ γ := by
  have hw0 : 0 < w := by linarith
  have hG0 : 0 ≤ G := hX0.trans hX
  set B := 9 + 2 * |A₂| + |A₄| with hB
  have hwB : ∀ e : ℝ, e ≤ B → w ^ e ≤ w ^ B := fun e he =>
    Real.rpow_le_rpow_of_exponent_le hw he
  have hrγ : r ≤ r ^ γ := by
    have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hγ1
    rwa [Real.rpow_one] at this
  have hwA₂ : 0 ≤ w ^ A₂ := (Real.rpow_pos_of_pos hw0 _).le
  have hwA₄ : 0 ≤ w ^ A₄ := (Real.rpow_pos_of_pos hw0 _).le
  have hwB0 : 0 ≤ w ^ B := (Real.rpow_pos_of_pos hw0 _).le
  have hrγ0 : 0 ≤ r ^ γ := Real.rpow_nonneg hr0.le _
  -- the scale term
  have t1 : δ * G ≤ Kc * K₂ * w ^ B * r ^ γ := by
    have e9 : w ^ (9 : ℕ) * w ^ A₂ = w ^ ((9 : ℝ) + A₂) := by
      rw [Real.rpow_add hw0, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h9 : w ^ ((9 : ℝ) + A₂) ≤ w ^ B := hwB _ (by
      rw [hB]; have := le_abs_self A₂; have := abs_nonneg A₂; have := abs_nonneg A₄; linarith)
    calc δ * G ≤ (Kc * w ^ (9 : ℕ) * r) * (K₂ * w ^ A₂) :=
          mul_le_mul hδ hG hG0 (by positivity)
      _ = Kc * K₂ * (w ^ (9 : ℕ) * w ^ A₂) * r := by ring
      _ ≤ Kc * K₂ * w ^ B * r ^ γ := by
          rw [e9]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h9 (by positivity)) hrγ hr0.le
            (by positivity)
  -- the Hölder term
  have hXα : X ^ α ≤ K₂ ^ α * w ^ (A₂ * α) := by
    rw [Real.rpow_mul hw0.le, ← Real.mul_rpow hK₂ hwA₂]
    exact Real.rpow_le_rpow hX0 (hX.trans hG) hα0
  have hYα : (8 * Y) ^ α ≤ 8 ^ α * K₂ ^ α * w ^ (A₂ * α) := by
    rw [Real.rpow_mul hw0.le, ← Real.mul_rpow (by norm_num) hK₂,
      ← Real.mul_rpow (by positivity) hwA₂]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [hY.trans hG]) hα0
  have hAγ : Aq ^ γ ≤ K₄ ^ γ * w ^ (A₄ * γ) * r ^ γ := by
    rw [Real.rpow_mul hw0.le, ← Real.mul_rpow hK₄ hwA₄, ← Real.mul_rpow (by positivity) hr0.le]
    exact Real.rpow_le_rpow hA0 hA hγ0
  have hexp : A₂ * α + A₂ * α + A₄ * γ ≤ B := by
    have h1 : A₂ * α ≤ |A₂| := by
      calc A₂ * α ≤ |A₂| * α := mul_le_mul_of_nonneg_right (le_abs_self A₂) hα0
        _ ≤ |A₂| * 1 := mul_le_mul_of_nonneg_left hα1 (abs_nonneg _)
        _ = |A₂| := mul_one _
    have h2 : A₄ * γ ≤ |A₄| := by
      calc A₄ * γ ≤ |A₄| * γ := mul_le_mul_of_nonneg_right (le_abs_self A₄) hγ0
        _ ≤ |A₄| * 1 := mul_le_mul_of_nonneg_left hγ1 (abs_nonneg _)
        _ = |A₄| := mul_one _
    rw [hB]; linarith
  have t2 : X ^ α * Aq ^ γ * (8 * Y) ^ α ≤
      8 ^ α * K₂ ^ α * K₂ ^ α * K₄ ^ γ * w ^ B * r ^ γ := by
    have hXα0 : 0 ≤ X ^ α := Real.rpow_nonneg hX0 _
    have hAγ0 : 0 ≤ Aq ^ γ := Real.rpow_nonneg hA0 _
    have hc0 : 0 ≤ K₂ ^ α * w ^ (A₂ * α) := by positivity
    calc X ^ α * Aq ^ γ * (8 * Y) ^ α
        ≤ (K₂ ^ α * w ^ (A₂ * α)) * (K₄ ^ γ * w ^ (A₄ * γ) * r ^ γ) *
            (8 ^ α * K₂ ^ α * w ^ (A₂ * α)) :=
          mul_le_mul (mul_le_mul hXα hAγ hAγ0 hc0) hYα (Real.rpow_nonneg (by positivity) _)
            (by positivity)
      _ = 8 ^ α * K₂ ^ α * K₂ ^ α * K₄ ^ γ * (w ^ (A₂ * α) * w ^ (A₂ * α) * w ^ (A₄ * γ)) *
            r ^ γ := by ring
      _ ≤ 8 ^ α * K₂ ^ α * K₂ ^ α * K₄ ^ γ * w ^ B * r ^ γ := by
          rw [← Real.rpow_add hw0, ← Real.rpow_add hw0]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hwB _ hexp) (by positivity)) hrγ0
  calc δ * G + X ^ α * Aq ^ γ * (8 * Y) ^ α
      ≤ Kc * K₂ * w ^ B * r ^ γ + 8 ^ α * K₂ ^ α * K₂ ^ α * K₄ ^ γ * w ^ B * r ^ γ :=
        add_le_add t1 t2
    _ = _ := by ring

end Ingredients

/-! ## The comparison -/

section Compare

open MellinAveraging.WhiteNoiseLimit MellinAveraging.WhiteNoiseLimit.CornerModel
open MellinAveraging.TridiagDE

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


/-- `(2^k)^4 ≤ L^{1/3}` at the rank's band (`L ≥ 4096`). -/
lemma sc_two_pow_four_le {L : ℕ} (hL : 4096 ≤ L) :
    ((2 : ℝ) ^ rankBand L) ^ 4 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := by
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
    9 + 2 * |A₂| + |A₁ + 4 * (n : ℝ)|, max (max L₁ L₂) (max (max L₃ L₄) 4096),
    fun L hL => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL3 : L₃ ≤ L :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hL
  have hL4 : L₄ ≤ L :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hL
  have hL5 : 4096 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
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
    rw [hrk, ← mul_div_assoc, mul_one]; exact hδ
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


/-! ## The domination error at the rank's band -/

/-- The band is at least every `m` with `2^{(8m)³} ≤ y`. -/
lemma sc_le_bandScale {m : ℕ} {y : ℝ} (h : (2 : ℝ) ^ ((8 * m) ^ 3) ≤ y) :
    m ≤ CornerPhase.bandScale y := by
  have hmy : m ≤ ⌊y⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : m ≤ (8 * m) ^ 3 := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · omega
      · have : 1 ≤ (8 * m) ^ 2 := Nat.one_le_pow _ _ (by omega)
        calc m ≤ 8 * m := by omega
          _ = 8 * m * 1 := (mul_one _).symm
          _ ≤ 8 * m * (8 * m) ^ 2 := Nat.mul_le_mul_left _ this
          _ = (8 * m) ^ 3 := by ring
    have h2 : ((8 * m) ^ 3 : ℕ) < (2 : ℝ) ^ ((8 * m) ^ 3) := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (m : ℝ) ≤ ((8 * m) ^ 3 : ℕ) := by exact_mod_cast h1
    linarith
  have key : ∀ inst : DecidablePred (fun m : ℕ => (2 : ℝ) ^ ((8 * m) ^ 3) ≤ y),
      m ≤ max 1 (@Nat.findGreatest _ inst ⌊y⌋₊) := fun inst =>
    le_max_of_le_right (Nat.le_findGreatest hmy h)
  unfold CornerPhase.bandScale
  exact key _

/-- **The domination error at the rank's band is eventually `≤ 1`**
(`δ ≤ K_c (1 + log₂ L)⁹ 2^{-k}`, `hp_domErr_le`, and `2^k ≥ K_c (1 + log₂ L)⁹` once
`(8m)³ ≤ (2/3) log₂ L` for `m ≈ log₂ K_c + 9 log₂ log₂ L`). -/
lemma sc_domErr_le_one {n : ℕ} (β : Fin n → ℝ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → domErr (rankBand L) L (cornerDepth β L) ≤ 1 := by
  set Kc := hpKc β with hKc
  have hKc0 : 0 ≤ Kc := hpKc_nonneg β
  set c := Real.logb 2 (Kc + 1) + 1 with hc
  have hc1 : 1 ≤ c := by
    have := Real.logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ Kc + 1); linarith
  set S := 1536 * (c + 81) ^ 3 with hS
  have hS1 : 1 ≤ S := by
    have : (1 : ℝ) ≤ (c + 81) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  refine ⟨max 4096 (2 ^ (⌈S ^ 2⌉₊ + 1)), fun L hL => ?_⟩
  have hL5 : 4096 ≤ L := le_trans (le_max_left _ _) hL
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
  have hii : (((8 * m) ^ 3 : ℕ) : ℝ) ≤ 2 / 3 * u := by
    push_cast
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (8 * (m : ℝ)) ^ 3 ≤ 512 * ((c + 81) * s) ^ 3 := by
      have := pow_le_pow_left₀ hm0 hms 3
      nlinarith
    have h2 : 512 * ((c + 81) * s) ^ 3 = S / 3 * s ^ 3 := by rw [hS]; ring
    have h3 : S / 3 * s ^ 3 ≤ s ^ 3 / 3 * s ^ 3 := by
      have : 0 ≤ s ^ 3 := by positivity
      nlinarith
    have h4 : s ^ 3 / 3 * s ^ 3 = w / 3 := by rw [← hs6]; ring
    have h5 : w / 3 ≤ 2 / 3 * u := by rw [hw]; nlinarith
    linarith
  have hedge : (2 : ℝ) ^ ((8 * m) ^ 3) ≤ EdgeWindow.rankEdge L := by
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (((8 * m) ^ 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (u * (2 / 3)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (L : ℝ) ^ ((2 : ℝ) / 3) := by rw [Real.rpow_mul (by norm_num), hu2L]
      _ ≤ ((L : ℝ) + 1) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow hL0.le (by linarith) (by norm_num)
      _ ≤ EdgeWindow.rankEdge L := by
          unfold EdgeWindow.rankEdge
          have : 0 ≤ ((L : ℝ) + 1) ^ ((2 : ℝ) / 3) := by positivity
          linarith
  have hkm : m ≤ rankBand L := sc_le_bandScale hedge
  -- (iii) conclude
  have h2k : Kc * w ^ 9 ≤ (2 : ℝ) ^ rankBand L :=
    hi.trans (pow_le_pow_right₀ (by norm_num) hkm)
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

end Compare

end

end MellinAveraging.BandWhite


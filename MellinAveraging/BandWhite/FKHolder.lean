import Mathlib
import MellinAveraging.I4.FKBound

/-!
# Feynman–Kac comparison with Hölder (band vs white, `notes/band_white/PROOF.md` §4, §6)

For a real `H₀` with nonpositive off-diagonal entries, temperatures `t_a ≥ 0` and two centred
Gaussian site potentials `U^P = M_P g`, `U^W = M_W g'` whose covariances are ordered,
`ℓᵀ C_P ℓ ≤ ℓᵀ C_W ℓ`, the Trotter approximants satisfy (`E_C trot = Σ_P w_P e^{½ ℓ_Pᵀ C ℓ_P}`,
`integral_trot_gauss`)

    0 ≤ E_W trot - E_P trot = Σ w (e^{Q_W} - e^{Q_P}) ≤ Σ w e^{Q_W} b
      ≤ (Σ w e^{p Q_W})^{1/p} (Σ w b)^{(1-ε)/(1+ε)} (Σ w b²)^{ε/(1+ε)},

`Q = ½ℓᵀCℓ`, `b = Q_W - Q_P ≥ 0`, `p = (1+ε)/ε` (Hölder twice).

* `fk_holder_trot`: the Trotter-level inequality.
* `sum_fkW_sq_le_white`: the second moment `Σ w b²` by an exponential moment of white noise
  (`x² ≤ 2eˣ`).
* `sum_fkW_mul_le_loops`: the multi-loop factorization of `Σ w b` for a functional with
  `b(Σ_a x_a) ≤ n Σ_a b(x_a)` (e.g. a PSD quadratic form: `covQ_sub_sum_le`).
* `fk_holder`, `fk_holder_nonneg`: the limit `m → ∞` for the thermal products themselves.
-/

open MeasureTheory ProbabilityTheory Finset Matrix NormedSpace Filter Topology
open MellinAveraging.CorrelatedDiag

namespace MellinAveraging.BandWhite

noncomputable section

/-! ### Elementary inequalities for finite sums -/

/-- **Weighted Hölder** for finite sums: `Σ w f g ≤ (Σ w f^p)^{1/p} (Σ w g^q)^{1/q}`. -/
lemma weighted_holder {ι : Type*} (s : Finset ι) {w f g : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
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
lemma exp_sub_exp_le (a a' : ℝ) : Real.exp a - Real.exp a' ≤ Real.exp a * (a - a') := by
  have e1 : Real.exp a' = Real.exp a * Real.exp (-(a - a')) := by
    rw [← Real.exp_add]; ring_nf
  have h3 := Real.add_one_le_exp (-(a - a'))
  have h4 := Real.exp_pos a
  rw [e1]
  nlinarith

/-- **The abstract comparison inequality** for `Σ_i w_i e^{q_i/2}` with ordered exponents
`qP ≤ qW` (`b = (qW - qP)/2`, `p = (1+ε)/ε`):
`Σ w (e^{qW/2} - e^{qP/2}) ≤ (Σ w e^{p qW/2})^{ε/(1+ε)} (Σ w b)^{(1-ε)/(1+ε)} (Σ w b²)^{ε/(1+ε)}`. -/
theorem sum_exp_sub_le_holder {ι : Type*} [Fintype ι] (w qW qP : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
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
    have := exp_sub_exp_le (qW i / 2) (qP i / 2)
    simp only [hbdef]
    convert this using 2
    ring
  -- step 2: Hölder with `p, 1 + ε`
  have h2 := weighted_holder Finset.univ (fun i _ => hw i)
    (fun i _ => (Real.exp_pos (qW i / 2)).le) (fun i _ => hb i) hpq
  have e2 : ∀ i, Real.exp (qW i / 2) ^ p = Real.exp ((1 + ε) / ε * qW i / 2) := fun i => by
    rw [← Real.exp_mul, hpdef]; ring_nf
  simp only [e2] at h2
  -- step 3: `b^{1+ε} = b^{1-ε} b^{2ε}` and Hölder with `1/(1-ε), 1/ε`
  have hpq2 : ((1 - ε)⁻¹).HolderConjugate ε⁻¹ := Real.HolderConjugate.one_sub_inv_inv hε0 hε1
  have h3 := weighted_holder Finset.univ (fun i _ => hw i)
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
lemma integral_trot_gaussPot {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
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
theorem fk_holder_trot {H₀ : Matrix (Fin N) (Fin N) ℝ} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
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
  rw [integral_trot_gaussPot, integral_trot_gaussPot, hp, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hw := fun P => I4.fkW_nonneg hH ht m P
  refine ⟨Finset.sum_nonneg fun P _ =>
    mul_nonneg (hw P) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)), ?_⟩
  · linarith [hdom (I4.fkL t m P)]
  · exact sum_exp_sub_le_holder (fun P => I4.fkW H₀ t m P) (fun P => I4.covQ MW (I4.fkL t m P))
      (fun P => I4.covQ MP (I4.fkL t m P)) hw (fun P => hdom _) hε0 hε1

/-! ### The second moment by white noise -/

/-- The identity coupling `δ_{il}`: `gaussPot (idM N) g = g` is white noise on the sites. -/
def idM (N : ℕ) : Fin N → Fin N → ℝ := fun i l => if i = l then 1 else 0

lemma gaussPot_idM (g : Fin N → ℝ) : I4.gaussPot (idM N) g = g := by
  funext j; simp [I4.gaussPot, idM]

lemma covQ_idM (ℓ : Fin N → ℝ) : I4.covQ (idM N) ℓ = ∑ j, ℓ j ^ 2 := by
  simp [I4.covQ, cov, idM, sq]

/-- **Second moment by a white exponential moment**: if `0 ≤ b(ℓ) ≤ c₁ Σ_j ℓ_j²` for `ℓ ≥ 0`
and `c₂ > 0`, then `Σ_P W b(ℓ_P)² ≤ (2c₁²/c₂²) E_g trot(√(2c₂) g)`, `g` standard Gaussian on
the sites (`x² ≤ 2eˣ`, `E e^{√(2c₂)⟨ℓ,g⟩} = e^{c₂ Σ ℓ²}`). -/
theorem sum_fkW_sq_le_white {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) (m : ℕ)
    (b : (Fin N → ℝ) → ℝ) {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hb0 : ∀ ℓ : Fin N → ℝ, (∀ j, 0 ≤ ℓ j) → 0 ≤ b ℓ)
    (hb : ∀ ℓ : Fin N → ℝ, (∀ j, 0 ≤ ℓ j) → b ℓ ≤ c₁ * ∑ j, ℓ j ^ 2) :
    ∑ P, I4.fkW H₀ t m P * b (I4.fkL t m P) ^ 2 ≤
      2 * c₁ ^ 2 / c₂ ^ 2 *
        ∫ g, I4.trot H₀ t m (fun j => Real.sqrt (2 * c₂) * g j) ∂stdGauss (Fin N) := by
  have hI := I4.integral_trot_gauss H₀ t m (idM N) (Real.sqrt (2 * c₂))
  simp only [gaussPot_idM, covQ_idM] at hI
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
def loopW (H₀ : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ) (m : ℕ) (p : Fin (m + 1) → Fin N) : ℝ :=
  if p 0 = p (Fin.last m) then SAO.pathProd (I4.sliceK H₀ (τ / m)) p else 0

/-- The single-loop occupation times `(τ/m) #{r : p_{r+1} = j}`. -/
def loopL (τ : ℝ) (m : ℕ) (p : Fin (m + 1) → Fin N) : Fin N → ℝ := fun j => τ / m * I4.occ p j

/-- `Σ_p w_p = Tr K^m = Tr e^{-τH₀}`. -/
lemma sum_loopW (H₀ : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ p, loopW H₀ τ m p = trace (exp ((-τ) • H₀)) := by
  unfold loopW
  rw [← SAO.trace_pow_eq_sum_paths, I4.sliceK, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  congr 2
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  field_simp

lemma fkW_eq_prod_loopW (H₀ : Matrix (Fin N) (Fin N) ℝ) (t : Fin nb → ℝ) (m : ℕ)
    (P : Fin nb → Fin (m + 1) → Fin N) : I4.fkW H₀ t m P = ∏ a, loopW H₀ (t a) m (P a) := rfl

lemma fkL_eq_sum_loopL (t : Fin nb → ℝ) (m : ℕ) (P : Fin nb → Fin (m + 1) → Fin N) :
    I4.fkL t m P = ∑ a, loopL (t a) m (P a) := by
  funext j; simp only [I4.fkL, loopL, Finset.sum_apply]

lemma fkW_one (H₀ : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ) (m : ℕ)
    (P₁ : Fin 1 → Fin (m + 1) → Fin N) :
    I4.fkW H₀ (fun _ => τ) m P₁ = loopW H₀ τ m (P₁ 0) := by
  simp only [I4.fkW, loopW, Fin.prod_univ_one]

lemma fkL_one (τ : ℝ) (m : ℕ) (P₁ : Fin 1 → Fin (m + 1) → Fin N) :
    I4.fkL (fun _ : Fin 1 => τ) m P₁ = loopL τ m (P₁ 0) := by
  funext j; simp only [I4.fkL, loopL, Fin.sum_univ_one]

lemma fk_sum_fin_one {X : Type*} [Fintype X] (F : X → ℝ) :
    ∑ P₁ : Fin 1 → X, F (P₁ 0) = ∑ p, F p :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ (fun _ => rfl)

/-- **Multi-loop factorization**: for a functional with `b(Σ_a x_a) ≤ n Σ_a b(x_a)` on
nonnegative vectors (e.g. a PSD quadratic form, `covQ_sub_sum_le`), the `n`-loop first moment is
bounded by single-loop first moments times free traces of the other loops. -/
theorem sum_fkW_mul_le_loops {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) {m : ℕ} (hm : 1 ≤ m)
    (b : (Fin N → ℝ) → ℝ)
    (hbsum : ∀ x : Fin nb → Fin N → ℝ, (∀ a j, 0 ≤ x a j) → b (∑ a, x a) ≤ nb * ∑ a, b (x a)) :
    ∑ P, I4.fkW H₀ t m P * b (I4.fkL t m P) ≤
      nb * ∑ a, (∑ P₁ : Fin 1 → Fin (m + 1) → Fin N,
          I4.fkW H₀ (fun _ => t a) m P₁ * b (I4.fkL (fun _ => t a) m P₁)) *
        ∏ c ∈ Finset.univ.erase a, Matrix.trace (NormedSpace.exp ((-(t c)) • H₀)) := by
  have hx : ∀ (P : Fin nb → Fin (m + 1) → Fin N) a j, 0 ≤ loopL (t a) m (P a) j :=
    fun P a j => mul_nonneg (div_nonneg (ht a) (Nat.cast_nonneg m)) (I4.occ_nonneg _ _)
  have hfac : ∀ a, ∑ P, I4.fkW H₀ t m P * b (loopL (t a) m (P a)) =
      (∑ P₁ : Fin 1 → Fin (m + 1) → Fin N,
          I4.fkW H₀ (fun _ => t a) m P₁ * b (I4.fkL (fun _ => t a) m P₁)) *
        ∏ c ∈ Finset.univ.erase a, Matrix.trace (NormedSpace.exp ((-(t c)) • H₀)) := by
    intro a
    set F : Fin nb → (Fin (m + 1) → Fin N) → ℝ := fun c p =>
      if c = a then loopW H₀ (t a) m p * b (loopL (t a) m p) else loopW H₀ (t c) m p
      with hFdef
    have h1 : ∀ P : Fin nb → Fin (m + 1) → Fin N,
        I4.fkW H₀ t m P * b (loopL (t a) m (P a)) = ∏ c, F c (P c) := by
      intro P
      rw [← Finset.mul_prod_erase Finset.univ (fun c => F c (P c)) (Finset.mem_univ a)]
      have hW : I4.fkW H₀ t m P = loopW H₀ (t a) m (P a) *
          ∏ c ∈ Finset.univ.erase a, loopW H₀ (t c) m (P c) :=
        (Finset.mul_prod_erase Finset.univ (fun c => loopW H₀ (t c) m (P c))
          (Finset.mem_univ a)).symm
      have hE : ∏ c ∈ Finset.univ.erase a, F c (P c) =
          ∏ c ∈ Finset.univ.erase a, loopW H₀ (t c) m (P c) :=
        Finset.prod_congr rfl fun c hc => by
          simp only [hFdef, ite_eq_right (Finset.ne_of_mem_erase hc)]
      rw [hE, hW]
      simp only [hFdef, ite_eq_left rfl]
      ring
    rw [Finset.sum_congr rfl fun P _ => h1 P, ← Fintype.prod_sum,
      ← Finset.mul_prod_erase Finset.univ (fun c => ∑ p, F c p) (Finset.mem_univ a)]
    congr 1
    · simp only [hFdef, ite_eq_left rfl]
      rw [← fk_sum_fin_one (fun p => loopW H₀ (t a) m p * b (loopL (t a) m p))]
      refine Finset.sum_congr rfl fun P₁ _ => ?_
      rw [fkW_one, fkL_one]
    · refine Finset.prod_congr rfl fun c hc => ?_
      simp only [hFdef, ite_eq_right (Finset.ne_of_mem_erase hc)]
      exact sum_loopW H₀ (t c) hm
  calc ∑ P, I4.fkW H₀ t m P * b (I4.fkL t m P)
      ≤ ∑ P, I4.fkW H₀ t m P * (nb * ∑ a, b (loopL (t a) m (P a))) := by
        refine Finset.sum_le_sum fun P _ => ?_
        rw [fkL_eq_sum_loopL]
        exact mul_le_mul_of_nonneg_left (hbsum _ (hx P)) (I4.fkW_nonneg hH ht m P)
    _ = nb * ∑ a, ∑ P, I4.fkW H₀ t m P * b (loopL (t a) m (P a)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun P _ => by ring
    _ = _ := by rw [Finset.sum_congr rfl fun a _ => hfac a]

end Trotter

/-! ### PSD quadratic functionals: `b(Σ_a x_a) ≤ n Σ_a b(x_a)` -/

section Quadratic

variable {N : ℕ}

lemma covQ_eq_sum_sq {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (M : Fin N → Λ → ℝ)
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
lemma card_mul_sum_sq_sub {n : ℕ} (u : Fin n → ℝ) :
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
lemma card_mul_sum_sum_sq_sub {n : ℕ} {ι : Type*} [Fintype ι] (φ : ι → Fin n → ℝ) :
    (n : ℝ) * ∑ a, ∑ l, φ l a ^ 2 - ∑ l, (∑ a, φ l a) ^ 2 =
      1 / 2 * ∑ a, ∑ c, ∑ l, (φ l a - φ l c) ^ 2 := by
  have e1 : ∑ a, ∑ l, φ l a ^ 2 = ∑ l, ∑ a, φ l a ^ 2 := Finset.sum_comm
  have e2 : ∑ a, ∑ c, ∑ l, (φ l a - φ l c) ^ 2 = ∑ l, ∑ a, ∑ c, (φ l a - φ l c) ^ 2 := by
    have e3 : ∀ a, ∑ c, ∑ l, (φ l a - φ l c) ^ 2 = ∑ l, ∑ c, (φ l a - φ l c) ^ 2 :=
      fun a => Finset.sum_comm
    rw [Finset.sum_congr rfl fun a _ => e3 a]
    exact Finset.sum_comm
  rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => card_mul_sum_sq_sub (φ l)

/-- `n Σ_a q(x_a) - q(Σ_a x_a) = ½ Σ_{a,c} q(x_a - x_c)` for `q = covQ M`. -/
lemma covQ_card_mul_sum_sub {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (M : Fin N → Λ → ℝ) (x : Fin n → Fin N → ℝ) :
    (n : ℝ) * ∑ a, I4.covQ M (x a) - I4.covQ M (∑ a, x a) =
      1 / 2 * ∑ a, ∑ c, I4.covQ M (x a - x c) := by
  simp only [covQ_eq_sum_sq]
  have hsum : ∀ l, ∑ i, (∑ a, x a) i * M i l = ∑ a, ∑ i, x a i * M i l := fun l => by
    simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hsub : ∀ a c l, ∑ i, (x a - x c) i * M i l =
      ∑ i, x a i * M i l - ∑ i, x c i * M i l := fun a c l => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  simp_rw [hsum, hsub]
  exact card_mul_sum_sum_sq_sub (fun l a => ∑ i, x a i * M i l)

/-- **The PSD sum bound** for `b = ½ ℓᵀ(C_W - C_P)ℓ` with `C_P ≤ C_W`:
`b(Σ_a x_a) ≤ n Σ_a b(x_a)` (the hypothesis of `sum_fkW_mul_le_loops`). -/
theorem covQ_sub_sum_le {Λ₁ Λ₂ : Type*} [Fintype Λ₁] [DecidableEq Λ₁] [Fintype Λ₂]
    [DecidableEq Λ₂] (MP : Fin N → Λ₁ → ℝ) (MW : Fin N → Λ₂ → ℝ)
    (hdom : ∀ ℓ, I4.covQ MP ℓ ≤ I4.covQ MW ℓ) {n : ℕ} (x : Fin n → Fin N → ℝ) :
    (I4.covQ MW (∑ a, x a) - I4.covQ MP (∑ a, x a)) / 2 ≤
      n * ∑ a, (I4.covQ MW (x a) - I4.covQ MP (x a)) / 2 := by
  have hW := covQ_card_mul_sum_sub MW x
  have hP := covQ_card_mul_sum_sub MP x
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
lemma tendsto_integral_trot {Λ : Type*} [Fintype Λ] {H₀ : Matrix (Fin N) (Fin N) ℝ}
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

lemma tendsto_integral_trot_one {Λ : Type*} [Fintype Λ] {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a)
    (M : Fin N → Λ → ℝ) :
    Tendsto (fun m : ℕ => ∫ g, I4.trot H₀ t m (I4.gaussPot M g) ∂stdGauss Λ)
      atTop (𝓝 (∫ g, I4.thermalRe H₀ t (I4.gaussPot M g) ∂stdGauss Λ)) := by
  simpa only [one_mul] using tendsto_integral_trot hH ht M 1

lemma tendsto_integral_trot_white {H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) (s : ℝ) :
    Tendsto (fun m : ℕ => ∫ g, I4.trot H₀ t m (fun j => s * g j) ∂stdGauss (Fin N))
      atTop (𝓝 (∫ g, I4.thermalRe H₀ t (fun j => s * g j) ∂stdGauss (Fin N))) := by
  simpa only [gaussPot_idM] using tendsto_integral_trot hH ht (idM N) s

/-- **Monotonicity in the covariance** (Feynman–Kac): `E_P 𝔷 ≤ E_W 𝔷` for `C_P ≤ C_W`. -/
theorem fk_holder_nonneg {H₀ : Matrix (Fin N) (Fin N) ℝ} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) {Λ₁ Λ₂ : Type} [Fintype Λ₁] [DecidableEq Λ₁]
    [Fintype Λ₂] [DecidableEq Λ₂]
    (MP : Fin N → Λ₁ → ℝ) (MW : Fin N → Λ₂ → ℝ) (hdom : ∀ ℓ, I4.covQ MP ℓ ≤ I4.covQ MW ℓ) :
    0 ≤ (∫ g, I4.thermalRe H₀ t (I4.gaussPot MW g) ∂stdGauss Λ₂) -
        ∫ g, I4.thermalRe H₀ t (I4.gaussPot MP g) ∂stdGauss Λ₁ :=
  ge_of_tendsto ((tendsto_integral_trot_one hH ht MW).sub (tendsto_integral_trot_one hH ht MP))
    (Eventually.of_forall fun m =>
      (fk_holder_trot hH ht MP MW hdom (ε := 1 / 2) (by norm_num) (by norm_num) m).1)

/-- **Feynman–Kac comparison with Hölder for the thermal products.** With `C_P ≤ C_W`,
`b = ½ℓᵀ(C_W - C_P)ℓ ≤ c₁ Σ_j ℓ_j²` on `ℓ ≥ 0`, `c₂ > 0`, `ε ∈ (0,1)`, and the first moment
`Σ_P W b(ℓ_P) ≤ A` eventually in the number of Trotter slices:
`|E_W 𝔷 - E_P 𝔷| ≤ (E_{√p M_W} 𝔷)^{ε/(1+ε)} A^{(1-ε)/(1+ε)} ((2c₁²/c₂²) E_{√(2c₂) g} 𝔷)^{ε/(1+ε)}`,
`p = (1+ε)/ε`, `g` white noise on the sites. (Also `E_W 𝔷 - E_P 𝔷 ≥ 0`: `fk_holder_nonneg`.) -/
theorem fk_holder {H₀ : Matrix (Fin N) (Fin N) ℝ} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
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
  have tW := tendsto_integral_trot_one hH ht MW
  have tP := tendsto_integral_trot_one hH ht MP
  have tX := tendsto_integral_trot hH ht MW (Real.sqrt ((1 + ε) / ε))
  have tY := tendsto_integral_trot_white hH ht (t := t) (H₀ := H₀) (Real.sqrt (2 * c₂))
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
    refine (fk_holder_trot hH ht MP MW hdom hε0 hε1 m).2.trans ?_
    have hS1 : 0 ≤ ∑ P, I4.fkW H₀ t m P *
        ((I4.covQ MW (I4.fkL t m P) - I4.covQ MP (I4.fkL t m P)) / 2) :=
      Finset.sum_nonneg fun P _ => mul_nonneg (I4.fkW_nonneg hH ht m P)
        (by linarith [hdom (I4.fkL t m P)])
    have hS2 : 0 ≤ ∑ P, I4.fkW H₀ t m P *
        ((I4.covQ MW (I4.fkL t m P) - I4.covQ MP (I4.fkL t m P)) / 2) ^ 2 :=
      Finset.sum_nonneg fun P _ => mul_nonneg (I4.fkW_nonneg hH ht m P) (sq_nonneg _)
    have hS2le := sum_fkW_sq_le_white hH ht m (fun ℓ => (I4.covQ MW ℓ - I4.covQ MP ℓ) / 2) hc₂
      (fun ℓ _ => by linarith [hdom ℓ]) hb
    have hX0 : 0 ≤ ∫ g, I4.trot H₀ t m (fun j => Real.sqrt ((1 + ε) / ε) * I4.gaussPot MW g j)
        ∂stdGauss Λ₂ := integral_nonneg fun g => I4.trot_nonneg hH ht m _
    have e1 := Real.rpow_le_rpow hS1 hm hβ
    have e2 := Real.rpow_le_rpow hS2 hS2le hα
    have hXa := Real.rpow_nonneg hX0 (ε / (1 + ε))
    exact mul_le_mul (mul_le_mul_of_nonneg_left e1 hXa) e2 (Real.rpow_nonneg hS2 _)
      (mul_nonneg hXa (Real.rpow_nonneg (hS1.trans hm) _))
  rw [abs_of_nonneg (fk_holder_nonneg hH ht MP MW hdom)]
  exact le_of_tendsto_of_tendsto (tW.sub tP) tR hlev

end Limit

end

end MellinAveraging.BandWhite

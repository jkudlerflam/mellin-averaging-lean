import MellinAveraging.Audit.OkounkovComb
import MellinAveraging.Literature.TopologicalGravity

/-!
# Audit: `Literature.WittenKontsevichAiry` from Okounkov's Theorem 1

`Literature.WittenKontsevichAiry` (the paper's statement "the Airy moments `m_B(u)` are, up to
`O(u^{-N})`, sums over set partitions of products of topological-gravity amplitudes `Z_{g,|b|}`")
is not a verbatim published statement. Here:

1. `OkounkovTheorem1` states **verbatim** Theorem 1 (eq. (1.4)) of
   A. Okounkov, *Generating functions for intersection numbers on moduli spaces of curves*,
   Int. Math. Res. Not. **2002**, no. 18, 933–957 (arXiv:math/0101201):
   `F(x_1,…,x_n) = (2π)^{n/2} / ∏ x_i^{1/2} · G(x / 2^{1/3})`, with the `n`-point function
   `F = ∑_g F_g` of Definition 1.1 read literally as a convergent series (`HasSum`) at every
   `x ∈ (0,∞)^n`, `n ≥ 1`. The objects `E` (1.3), `E^⟲`, `G` (§1.2.2) and `F_g` (Definition 1.1)
   are transcribed in `Audit/OkounkovDefs.lean`, which records the conventions; the intersection
   numbers `⟨τ_d⟩` are the DVV numbers `TopGrav.intersectionNumber`, so the statement is the
   composition of Okounkov's Theorem 1 with Kontsevich's theorem in the DVV form.

2. `okounkov_implies_wittenKontsevichAiry : OkounkovTheorem1 → Literature.WittenKontsevichAiry`.

## Proof of the reduction

* `airyMoment_eq_sum_okG` (`Audit/OkounkovComb.lean`): Okounkov's `G` is the connected part of
  the paper's Airy moment, `airyMoment τ = ∑_{ρ ∈ Π_n} ∏_{B ∈ ρ} G(τ_B)` (Leibniz expansion of the
  determinantal correlation integrals, splitting off cycles, Okounkov's Lemma 2.6 =
  `integral_exp_mul_Ai_mul_Ai`, and the identification of `E^⟲` with the sum over full cycles).
* `okNorm_mul_okF`: at `x = 2^{1/3} τ`, `τ = β (2/u)^{2/3}`,
  `(2π)^{-k/2} ∏ x_i^{1/2} F_g(x) = Z_{g,k}(β; u)` (`Literature.topGravAmp`), including the disk
  `(0,1)` and the cylinder `(0,2)`.
* Hence `G(τ_B) = ∑_g Z_{g,|B|}(β_B; u)` for every `u > 0` (`hasSum_topGravAmp`); since
  `Z_{g,k}(β; u) = u^{2-2g-k} Z_{g,k}(β; 1)` and the series converges absolutely at `u = 1`,
  the genera `g > G` contribute `O(u^{-2G})` uniformly on `u ≥ 1`, and the products over the
  blocks of a partition lose at most `u^{2n}`; `G = N + n` gives `O(u^{-N})`.
-/

noncomputable section

open MeasureTheory Finset
open scoped Real

namespace MellinAveraging.Audit

open MellinAveraging.AiryExpansion

/-- **Okounkov, Theorem 1 (eq. (1.4))**, verbatim.

Source: A. Okounkov, *Generating functions for intersection numbers on moduli spaces of curves*,
Int. Math. Res. Not. **2002**, no. 18, 933–957 (arXiv:math/0101201), Theorem 1:
`F(x_1,…,x_n) = (2π)^{n/2} / ∏ x_i^{1/2} · G(x / 2^{1/3})`.

Reading: for every `n ≥ 1` and every `x ∈ (0,∞)^n`, the genus series `F(x) = ∑_g F_g(x)` of
Definition 1.1 (`okF`, including the unstable terms `x^{-2}` and `1/(x_1+x_2)` of §2.6) converges
(`HasSum`, i.e. unconditionally, hence absolutely, in `ℝ`) to the right-hand side, with `G` from
§1.2.2 (`okG`, built from `E` of eq. (1.3), `okE`). The intersection numbers in `F_g` are
`TopGrav.intersectionNumber` (DVV), i.e. this is Okounkov's Theorem 1 composed with Kontsevich's
theorem (M. Kontsevich, Comm. Math. Phys. 147 (1992) 1–23) in the
Dijkgraaf–Verlinde–Verlinde form (Nucl. Phys. B348 (1991) 435–456). The literal reading is
correct: the series converges for all `x` (e.g. `n = 1`: `F(x) = e^{x³/24}/x²`, §2.6.1; `n = 2`:
(2.13)). The transcription was checked numerically (mpmath, direct quadrature of (1.3), DVV
numbers) for `n = 1, 2, 3`. -/
def OkounkovTheorem1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
    HasSum (fun g : ℕ => okF g x)
      ((2 * π) ^ ((n : ℝ) / 2) / (∏ i, x i ^ ((1 : ℝ) / 2)) *
        okG (fun i => x i / 2 ^ ((1 : ℝ) / 3)))

/-! ## Normalization: Okounkov's `F_g` is the gravitational amplitude `Z_{g,k}` -/

theorem sqrt_two_mul_div_sq {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    √(2 * b / t ^ 2) = √2 * √b / t := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq ht.le, Real.sqrt_mul (by norm_num)]

theorem topGravAmp_stable {g k : ℕ} (u : ℝ) (β : Fin k → ℝ) (h1 : ¬(g = 0 ∧ k = 1))
    (h2 : ¬(g = 0 ∧ k = 2)) : Literature.topGravAmp g u β = TopGrav.amplitude g u β := by
  unfold Literature.topGravAmp
  by_cases hg : g = 0
  · subst hg
    have hk1 : k ≠ 1 := fun h => h1 ⟨rfl, h⟩
    have hk2 : k ≠ 2 := fun h => h2 ⟨rfl, h⟩
    simp [hk1, hk2]
  · simp [hg]

theorem okF_stable {g k : ℕ} (x : Fin k → ℝ) (h1 : ¬(g = 0 ∧ k = 1)) (h2 : ¬(g = 0 ∧ k = 2)) :
    okF g x = ∑ d ∈ Finset.Nat.antidiagonalTuple k (3 * g + k - 3),
      (TopGrav.intersectionNumber g (TopGrav.taus d) : ℝ) * ∏ i, x i ^ d i := by
  unfold okF
  simp only [h1, h2, ↓reduceDIte]

theorem pow_inv_eq_zpow {t : ℝ} {g k : ℕ} (h : 3 ≤ 3 * g + k) :
    (t ^ (2 * (3 * g + k - 3) + k))⁻¹ = (t ^ 3) ^ (2 - 2 * (g : ℤ) - k) := by
  rw [← zpow_natCast, ← zpow_neg, ← zpow_natCast t 3, ← zpow_mul]
  congr 1
  have e : ((3 * g + k - 3 : ℕ) : ℤ) = 3 * g + k - 3 := by omega
  push_cast [e]
  ring

/-- **Normalization** (in terms of `t = u^{1/3}`): at `x_i = 2 β_i / t²`,
`(∏ √x_i) / √(2π)^k · F_g(x) = Z_{g,k}(β; t³)`. -/
theorem okNorm_mul_okF (g : ℕ) {k : ℕ} (hk : 1 ≤ k) {β : Fin k → ℝ} (hβ : ∀ i, 0 < β i)
    {t : ℝ} (ht : 0 < t) :
    (∏ i, √(2 * β i / t ^ 2)) / √(2 * π) ^ k * okF g (fun i => 2 * β i / t ^ 2) =
      Literature.topGravAmp g (t ^ 3) β := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hspi : (0 : ℝ) < √π := Real.sqrt_pos.mpr hpi
  have h2pi : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) _
  simp_rw [sqrt_two_mul_div_sq (hβ _).le ht]
  by_cases h1 : g = 0 ∧ k = 1
  · -- `(0,1)`: the disk
    obtain ⟨rfl, rfl⟩ := h1
    have e1 : okF 0 (fun i : Fin 1 => 2 * β i / t ^ 2) = 1 / (2 * β 0 / t ^ 2) ^ 2 := by
      simp [okF]
    have e2 : Literature.topGravAmp 0 (t ^ 3) β = TopGrav.disk (t ^ 3) (β 0) := by
      simp [Literature.topGravAmp]
    rw [e1, e2, TopGrav.disk, Fin.prod_univ_one, pow_one, h2pi]
    have hb := hβ 0
    set s := √(β 0) with hs
    have hsp : 0 < s := Real.sqrt_pos.mpr hb
    have hbs : β 0 = s ^ 2 := (Real.sq_sqrt hb.le).symm
    rw [hbs]
    field_simp
    ring
  by_cases h2 : g = 0 ∧ k = 2
  · -- `(0,2)`: the cylinder
    obtain ⟨rfl, rfl⟩ := h2
    have e1 : okF 0 (fun i : Fin 2 => 2 * β i / t ^ 2) =
        1 / (2 * β 0 / t ^ 2 + 2 * β 1 / t ^ 2) := by
      simp [okF]
    have e2 : Literature.topGravAmp 0 (t ^ 3) β = TopGrav.cylinder (β 0) (β 1) := by
      simp [Literature.topGravAmp]
    rw [e1, e2, TopGrav.cylinder_eq (hβ _) (hβ _), Fin.prod_univ_two,
      Real.sq_sqrt (by positivity), Real.sqrt_mul (hβ 0).le]
    have hmul : √2 * √(β 0) / t * (√2 * √(β 1) / t) = 2 * (√(β 0) * √(β 1)) / t ^ 2 := by
      calc √2 * √(β 0) / t * (√2 * √(β 1) / t)
          = (√2 * √2) * (√(β 0) * √(β 1)) / t ^ 2 := by ring
        _ = 2 * (√(β 0) * √(β 1)) / t ^ 2 := by rw [Real.mul_self_sqrt (by norm_num)]
    rw [hmul]
    have hb0 := hβ 0
    have hb1 := hβ 1
    field_simp
  -- stable `(g, k)`
  have hdim : 3 ≤ 3 * g + k := by omega
  rw [okF_stable _ h1 h2, topGravAmp_stable _ _ h1 h2, TopGrav.amplitude_eq g _ hβ,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.Nat.mem_antidiagonalTuple] at hd
  have hterm : ∀ i, √2 * √(β i) / t / √(2 * π) * (2 * β i / t ^ 2) ^ d i =
      TopGrav.boundaryWeight (d i) (β i) * (t ^ (2 * d i + 1))⁻¹ := by
    intro i
    rw [h2pi, TopGrav.boundaryWeight, div_pow, mul_pow]
    field_simp
    ring
  have hsum : ∑ i, (2 * d i + 1) = 2 * (3 * g + k - 3) + k := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd]
    simp [TopGrav.dimM]
  calc (∏ i, √2 * √(β i) / t) / √(2 * π) ^ k *
        ((TopGrav.intersectionNumber g (TopGrav.taus d) : ℝ) * ∏ i, (2 * β i / t ^ 2) ^ d i)
      = (TopGrav.intersectionNumber g (TopGrav.taus d) : ℝ) *
          ∏ i, (√2 * √(β i) / t / √(2 * π) * (2 * β i / t ^ 2) ^ d i) := by
        have hsplit : ∏ i, (√2 * √(β i) / t / √(2 * π) * (2 * β i / t ^ 2) ^ d i) =
            (∏ i, √2 * √(β i) / t) / √(2 * π) ^ k * ∏ i, (2 * β i / t ^ 2) ^ d i := by
          rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
        rw [hsplit]
        ring
    _ = (TopGrav.intersectionNumber g (TopGrav.taus d) : ℝ) *
          ((∏ i, TopGrav.boundaryWeight (d i) (β i)) * (t ^ (2 * (3 * g + k - 3) + k))⁻¹) := by
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    _ = (t ^ 3) ^ (2 - 2 * (g : ℤ) - k) * ((TopGrav.intersectionNumber g (TopGrav.taus d) : ℝ) *
          ∏ i, TopGrav.boundaryWeight (d i) (β i)) := by
        rw [pow_inv_eq_zpow hdim]
        ring

/-! ## Okounkov's theorem in the paper's variables -/

/-- **Each connected correlator is the genus series of the amplitudes**: for `u > 0`,
`G(β (2/u)^{2/3}) = ∑_g Z_{g,k}(β; u)`. -/
theorem hasSum_topGravAmp (hOk : OkounkovTheorem1) {k : ℕ} (hk : 1 ≤ k) {β : Fin k → ℝ}
    (hβ : ∀ i, 0 < β i) {u : ℝ} (hu : 0 < u) :
    HasSum (fun g => Literature.topGravAmp g u β) (okG (fun i => β i * (2 / u) ^ ((2 : ℝ) / 3))) := by
  set t := u ^ ((1 : ℝ) / 3) with ht_def
  have ht : 0 < t := Real.rpow_pos_of_pos hu _
  have ht3 : t ^ 3 = u := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num
  have ht2 : u ^ ((2 : ℝ) / 3) = t ^ 2 := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num
  have h213 : (2 : ℝ) ^ ((1 : ℝ) / 3) * 2 ^ ((2 : ℝ) / 3) = 2 := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have h3pos : (0 : ℝ) < 2 ^ ((1 : ℝ) / 3) := by positivity
  set x : Fin k → ℝ := fun i => 2 * β i / t ^ 2 with hx_def
  have hx : ∀ i, x i = 2 ^ ((1 : ℝ) / 3) * (β i * (2 / u) ^ ((2 : ℝ) / 3)) := by
    intro i
    rw [hx_def, Real.div_rpow (by norm_num) hu.le, ht2]
    calc 2 * β i / t ^ 2 = (2 ^ ((1 : ℝ) / 3) * 2 ^ ((2 : ℝ) / 3)) * β i / t ^ 2 := by rw [h213]
      _ = _ := by ring
  have hxpos : ∀ i, 0 < x i := fun i => by
    rw [hx_def]
    have := hβ i
    positivity
  have hOkx := hOk k hk x hxpos
  have hxdiv : (fun i => x i / 2 ^ ((1 : ℝ) / 3)) = fun i => β i * (2 / u) ^ ((2 : ℝ) / 3) := by
    funext i
    rw [hx i]
    field_simp
  rw [hxdiv] at hOkx
  set c : ℝ := (∏ i, √(x i)) / √(2 * π) ^ k with hc
  have hprod : ∏ i, x i ^ ((1 : ℝ) / 2) = ∏ i, √(x i) :=
    Finset.prod_congr rfl fun i _ => (Real.sqrt_eq_rpow _).symm
  have hpow : (2 * π) ^ ((k : ℝ) / 2) = √(2 * π) ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hsp : 0 < ∏ i, √(x i) := Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hxpos i)
  have hs2p : 0 < √(2 * π) ^ k := pow_pos (Real.sqrt_pos.mpr (by positivity)) _
  have h := hOkx.mul_left c
  rw [hprod, hpow, ← mul_assoc, hc,
    show (∏ i, √(x i)) / √(2 * π) ^ k * (√(2 * π) ^ k / ∏ i, √(x i)) = 1 by field_simp,
    one_mul] at h
  convert h using 1
  funext g
  rw [← ht3]
  exact (okNorm_mul_okF g hk hβ ht).symm

/-! ## Tail bounds -/

/-- The absolute genus sum `∑_g |Z_{g,k}(β; 1)|`. -/
def ampAbsSum {k : ℕ} (β : Fin k → ℝ) : ℝ := ∑' g, |Literature.topGravAmp g 1 β|

theorem ampAbsSum_nonneg {k : ℕ} (β : Fin k → ℝ) : 0 ≤ ampAbsSum β :=
  tsum_nonneg fun _ => abs_nonneg _

theorem abs_tsum_sub_sum_le {f a : ℕ → ℝ} (ha : Summable a) (hf : Summable f) (K : ℕ) {c : ℝ}
    (hc : 0 ≤ c) (ha0 : ∀ g, 0 ≤ a g) (hfa : ∀ g, K ≤ g → |f g| ≤ c * a g) :
    |∑' g, f g - ∑ g ∈ range K, f g| ≤ c * ∑' g, a g := by
  rw [← hf.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have hfs : Summable (fun g => f (g + K)) := (summable_nat_add_iff K).mpr hf
  have has : Summable (fun g => a (g + K)) := (summable_nat_add_iff K).mpr ha
  calc |∑' g, f (g + K)| ≤ ∑' g, |f (g + K)| := by
        have := norm_tsum_le_tsum_norm hfs.norm
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' g, c * a (g + K) :=
        hfs.abs.tsum_le_tsum (fun g => hfa _ (by omega)) (has.mul_left c)
    _ = c * ∑' g, a (g + K) := tsum_mul_left
    _ ≤ c * ∑' g, a g := by
        apply mul_le_mul_of_nonneg_left _ hc
        rw [← ha.sum_add_tsum_nat_add K]
        have : 0 ≤ ∑ g ∈ range K, a g := Finset.sum_nonneg fun g _ => ha0 g
        linarith

/-- **Per-block bounds** for `u ≥ 1`: the full connected correlator and the truncated genus sum
are `O(u²)`, and their difference is `O(u^{-2G})`. -/
theorem block_bounds (hOk : OkounkovTheorem1) {k : ℕ} (hk : 1 ≤ k) {β : Fin k → ℝ}
    (hβ : ∀ i, 0 < β i) (G : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    |okG (fun i => β i * (2 / u) ^ ((2 : ℝ) / 3))| ≤ u ^ 2 * ampAbsSum β ∧
    |∑ g ∈ range (G + 1), Literature.topGravAmp g u β| ≤ u ^ 2 * ampAbsSum β ∧
    |okG (fun i => β i * (2 / u) ^ ((2 : ℝ) / 3)) -
        ∑ g ∈ range (G + 1), Literature.topGravAmp g u β| ≤
      u ^ (-2 * (G : ℤ)) * ampAbsSum β := by
  have hu0 : 0 < u := by linarith
  have hA := hasSum_topGravAmp hOk hk hβ one_pos
  have hAs : Summable (fun g => |Literature.topGravAmp g 1 β|) := hA.summable.abs
  have hV := hasSum_topGravAmp hOk hk hβ hu0
  have hscale : ∀ g, Literature.topGravAmp g u β =
      u ^ (2 - 2 * (g : ℤ) - k) * Literature.topGravAmp g 1 β :=
    fun g => Literature.topGravAmp_scale g u β
  have hb1 : ∀ g, |Literature.topGravAmp g u β| ≤ u ^ 2 * |Literature.topGravAmp g 1 β| := by
    intro g
    rw [hscale, abs_mul, abs_of_pos (zpow_pos hu0 _)]
    gcongr
    calc u ^ (2 - 2 * (g : ℤ) - k) ≤ u ^ (2 : ℤ) :=
          zpow_le_zpow_right₀ hu (show 2 - 2 * (g : ℤ) - k ≤ 2 by omega)
      _ = u ^ 2 := by norm_cast
  have hb2 : ∀ g, G + 1 ≤ g →
      |Literature.topGravAmp g u β| ≤ u ^ (-2 * (G : ℤ)) * |Literature.topGravAmp g 1 β| := by
    intro g hg
    rw [hscale, abs_mul, abs_of_pos (zpow_pos hu0 _)]
    gcongr
    omega
  have hfs : Summable (fun g => Literature.topGravAmp g u β) := hV.summable
  refine ⟨?_, ?_, ?_⟩
  · rw [← hV.tsum_eq]
    calc |∑' g, Literature.topGravAmp g u β| ≤ ∑' g, |Literature.topGravAmp g u β| := by
          have := norm_tsum_le_tsum_norm hfs.norm
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∑' g, u ^ 2 * |Literature.topGravAmp g 1 β| :=
          hfs.abs.tsum_le_tsum hb1 (hAs.mul_left _)
      _ = u ^ 2 * ampAbsSum β := tsum_mul_left
  · calc |∑ g ∈ range (G + 1), Literature.topGravAmp g u β|
        ≤ ∑ g ∈ range (G + 1), |Literature.topGravAmp g u β| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g ∈ range (G + 1), u ^ 2 * |Literature.topGravAmp g 1 β| :=
          Finset.sum_le_sum fun g _ => hb1 g
      _ = u ^ 2 * ∑ g ∈ range (G + 1), |Literature.topGravAmp g 1 β| := by rw [Finset.mul_sum]
      _ ≤ u ^ 2 * ampAbsSum β := by
          gcongr
          exact hAs.sum_le_tsum _ fun g _ => abs_nonneg _
  · rw [← hV.tsum_eq]
    exact abs_tsum_sub_sum_le hAs hfs (G + 1) (zpow_pos hu0 _).le (fun _ => abs_nonneg _) hb2

/-! ## The reduction -/

/-- **Reduction: Okounkov's Theorem 1 implies the paper's `WittenKontsevichAiry`.** -/
theorem okounkov_implies_wittenKontsevichAiry (hOk : OkounkovTheorem1) :
    Literature.WittenKontsevichAiry := by
  intro n β hn hβ N
  set G := N + n with hG
  set S : ℝ := 1 + ∑ b : Finset (Fin n), ampAbsSum (Literature.restrictTemps β b) with hS
  have hS1 : 1 ≤ S := by
    have : 0 ≤ ∑ b : Finset (Fin n), ampAbsSum (Literature.restrictTemps β b) :=
      Finset.sum_nonneg fun b _ => ampAbsSum_nonneg _
    linarith
  have hSb : ∀ b : Finset (Fin n), ampAbsSum (Literature.restrictTemps β b) ≤ S := by
    intro b
    have := Finset.single_le_sum (f := fun b => ampAbsSum (Literature.restrictTemps β b))
      (fun b _ => ampAbsSum_nonneg _) (Finset.mem_univ b)
    linarith
  set NP : ℕ := Fintype.card (Finpartition (univ : Finset (Fin n))) with hNP
  refine ⟨NP * (n * (2 ^ n * S ^ n)), 1, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  set τ : Fin n → ℝ := fun a => β a * (2 / u) ^ ((2 : ℝ) / 3) with hτ
  have hτpos : ∀ a, 0 < τ a := fun a => mul_pos (hβ a) (Real.rpow_pos_of_pos (by positivity) _)
  have hm : AiryExpansion.airyMomentB β u = ∑ ρ : Finpartition (univ : Finset (Fin n)),
      ∏ b ∈ ρ.parts, okG (Literature.restrictTemps τ b) := airyMoment_eq_sum_okG τ hτpos
  rw [hm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hM1 : 1 ≤ 2 * u ^ 2 * S := by
    have : 1 ≤ u ^ 2 := one_le_pow₀ hu
    nlinarith
  have hpow : u ^ (-2 * (G : ℤ) - 2) * (u ^ 2) ^ n ≤ u ^ (-(N : ℝ)) := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hu0.ne']
    have hconv : u ^ (-(N : ℝ)) = u ^ (-(N : ℤ)) := by
      rw [← Real.rpow_intCast]
      push_cast
      rfl
    rw [hconv]
    exact zpow_le_zpow_right₀ hu (by push_cast; omega)
  have hpart : ∀ ρ : Finpartition (univ : Finset (Fin n)),
      |∏ b ∈ ρ.parts, okG (Literature.restrictTemps τ b) -
        ∏ b ∈ ρ.parts, ∑ g ∈ range (G + 1), Literature.topGravAmp g u (Literature.restrictTemps β b)|
        ≤ n * (2 ^ n * S ^ n) * u ^ (-(N : ℝ)) := by
    intro ρ
    have hbb : ∀ b ∈ ρ.parts,
        |okG (Literature.restrictTemps τ b)| ≤ 2 * u ^ 2 * S ∧
        |∑ g ∈ range (G + 1), Literature.topGravAmp g u (Literature.restrictTemps β b)| ≤
          2 * u ^ 2 * S ∧
        |okG (Literature.restrictTemps τ b) -
          ∑ g ∈ range (G + 1), Literature.topGravAmp g u (Literature.restrictTemps β b)| ≤
          u ^ (-2 * (G : ℤ) - 2) * (2 * u ^ 2 * S) := by
      intro b hb
      have hk : 1 ≤ b.card := Finset.card_pos.mpr (ρ.nonempty_of_mem_parts hb)
      obtain ⟨h1, h2, h3⟩ := block_bounds hOk hk (β := Literature.restrictTemps β b)
        (fun i => hβ _) G hu
      have hSb' := hSb b
      have hA0 := ampAbsSum_nonneg (Literature.restrictTemps β b)
      have hu2 : 0 ≤ u ^ 2 := by positivity
      have hzp : 0 < u ^ (-2 * (G : ℤ) - 2) := zpow_pos hu0 _
      have hz : u ^ (-2 * (G : ℤ)) = u ^ (-2 * (G : ℤ) - 2) * u ^ 2 := by
        rw [← zpow_natCast, ← zpow_add₀ hu0.ne']
        congr 1
        push_cast
        ring
      refine ⟨?_, ?_, ?_⟩
      · refine h1.trans ?_
        nlinarith
      · refine h2.trans ?_
        nlinarith
      · refine h3.trans ?_
        rw [hz]
        have : u ^ (-2 * (G : ℤ) - 2) * u ^ 2 * ampAbsSum (Literature.restrictTemps β b) ≤
            u ^ (-2 * (G : ℤ) - 2) * u ^ 2 * S :=
          mul_le_mul_of_nonneg_left hSb' (by positivity)
        nlinarith
    have key := abs_prod_sub_prod_le ρ.parts
      (fun b => okG (Literature.restrictTemps τ b))
      (fun b => ∑ g ∈ range (G + 1), Literature.topGravAmp g u (Literature.restrictTemps β b))
      (fun _ => 2 * u ^ 2 * S) (ε := u ^ (-2 * (G : ℤ) - 2)) (zpow_pos hu0 _).le
      (fun _ _ => by positivity) (fun b hb => (hbb b hb).1) (fun b hb => (hbb b hb).2.1)
      (fun b hb => (hbb b hb).2.2)
    refine key.trans ?_
    rw [Finset.prod_const]
    have hcard : ρ.parts.card ≤ n := by
      have := ρ.card_parts_le_card
      simpa using this
    have hzp : 0 < u ^ (-2 * (G : ℤ) - 2) := zpow_pos hu0 _
    calc (ρ.parts.card : ℝ) * u ^ (-2 * (G : ℤ) - 2) * (2 * u ^ 2 * S) ^ ρ.parts.card
        ≤ (n : ℝ) * u ^ (-2 * (G : ℤ) - 2) * (2 * u ^ 2 * S) ^ n := by
          gcongr
      _ = n * (2 ^ n * S ^ n) * (u ^ (-2 * (G : ℤ) - 2) * (u ^ 2) ^ n) := by
          generalize u ^ (-2 * (G : ℤ) - 2) = E
          rw [mul_pow, mul_pow, ← pow_mul]
          ring
      _ ≤ n * (2 ^ n * S ^ n) * u ^ (-(N : ℝ)) := by
          gcongr
  calc ∑ ρ : Finpartition (univ : Finset (Fin n)),
        |∏ b ∈ ρ.parts, okG (Literature.restrictTemps τ b) -
          ∏ b ∈ ρ.parts, ∑ g ∈ range (G + 1), Literature.topGravAmp g u (Literature.restrictTemps β b)|
      ≤ ∑ _ρ : Finpartition (univ : Finset (Fin n)), n * (2 ^ n * S ^ n) * u ^ (-(N : ℝ)) :=
        Finset.sum_le_sum fun ρ _ => hpart ρ
    _ = NP * (n * (2 ^ n * S ^ n)) * u ^ (-(N : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end MellinAveraging.Audit

#print axioms MellinAveraging.Audit.okounkov_implies_wittenKontsevichAiry
#print axioms MellinAveraging.Audit.airyMoment_eq_sum_okG
#print axioms MellinAveraging.Audit.hasSum_topGravAmp
#print axioms MellinAveraging.Audit.okNorm_mul_okF

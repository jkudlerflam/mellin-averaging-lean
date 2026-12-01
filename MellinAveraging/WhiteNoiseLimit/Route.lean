import Mathlib
import MellinAveraging.CorrelatedDiag.PhaseLink
import MellinAveraging.WhiteNoiseLimit.GaussianTail

/-!
# The white-noise route of §4.2 (the paper's "average over uniform phases ... is the average
over white noise, the Airy moment `m_B(u)`"), assembled from proved steps and named inputs

Notation: `𝔷(v) = Π_a Tr e^{-t_a(H₀ + √2 v V)}` (thermal product with coupling `v`), `𝔷_k` its
Taylor coefficients (`PrimeNoise.taylorCoeff`), each a homogeneous polynomial of degree `k` in the
potential values at the sites; `P = Σ_{k≤m} 𝔷_k` built from the unpruned `V₀`.

## Proved here
* `quasiRandom_phaseMeasure_eq`, `phaseAvg_eq`: the two uniform phase measures of the project
  (`QuasiRandom` on `(0,2π]`, `PrimeNoise` on `[0,2π)`) coincide.
* `sitePoly`, **`phase_sub_gauss_sitePoly_le`**: step (2b) — for any polynomial of degree `≤ m`
  in the site potentials, uniform phases vs. the Gaussian (prime-covariance) model differ by at
  most the collision bound `Σ_{k,x} |w_k(x)| · wickErr_k(x)`.
* **`bad_rank_bound`**: step (4) — on a probability space, if `|F| ≤ A`, `|F - P| ≤ δ` off a bad
  set `B` and `E P² ≤ M`, then `|E F - E P| ≤ δ + A ρ(B) + (λ ρ(B) + M/λ)/2` for every `λ > 0`
  (Cauchy–Schwarz on `B`, so `√(ρ(B) M)` at the optimal `λ`).
* **`localize_of_route`**: steps (1)+(4) — Cauchy truncation (`PrimeNoise.cauchy_truncation`)
  on the good ranks plus `bad_rank_bound`.
* **`airy_of_route`**: steps (2b)+(3)+(5) — low-degree Wick comparison, Gaussian Taylor tail
  (`truncation_of_gaussian_growth'`) and the white-noise input.

## Inputs (hypotheses of the theorems, not proved)
(I1) the pruned analytic bound `|𝔷(v)| ≤ A` on `|v| ≤ 2` for complex `v` on the good ranks;
(I2) the representation of `Σ_{k≤m} 𝔷_k` as a site polynomial (Duhamel expansion);
(I3) edge-region localization (`𝔷` depends only on `V` in the edge region up to `e_loc`);
(I4) Gaussian growth `|E_G 𝔷(v)| ≤ C e^{c|v|²}` and the identification of its Taylor
     coefficients with the Gaussian averages of the `𝔷_k`;
(I5) `|E_G 𝔷(1) - m_B(u)| ≤ e_white`: finite-`L`, sinc-correlated Gaussian thermal product vs.
     the Airy moment (SAO literature + smoothing + a rate).
-/

open Finset MeasureTheory
open MellinAveraging.SAO MellinAveraging.PrimeNoise MellinAveraging.CorrelatedDiag
open MellinAveraging.PhaseWick (matchings)

namespace MellinAveraging.WhiteNoiseLimit

noncomputable section

/-! ### The two uniform phase measures -/

theorem quasiRandom_phaseMeasure_eq : QuasiRandom.phaseMeasure = PrimeNoise.phaseMeasure := by
  unfold QuasiRandom.phaseMeasure PrimeNoise.phaseMeasure
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  exact (Measure.restrict_congr_set Ico_ae_eq_Ioc).symm

theorem phaseAvg_eq (S : Finset ℕ) :
    QuasiRandom.phaseAvg S = Measure.pi fun _ : S => PrimeNoise.phaseMeasure := by
  unfold QuasiRandom.phaseAvg
  rw [quasiRandom_phaseMeasure_eq]

/-! ### Step (2b): low-degree polynomials in the site potentials -/

variable {L : ℕ}

/-- A polynomial of degree `≤ m` in the site potentials:
`Σ_{k≤m} Σ_{x : Fin k → sites} w_k(x) Π_r a_{x_r}`. -/
def sitePoly (w : (k : ℕ) → (Fin k → Fin L) → ℝ) (m : ℕ) (a : Fin L → ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), ∑ x : Fin k → Fin L, w k x * ∏ r, a (x r)

/-- The collision error of one degree-`k` monomial (`CorrelatedDiag.abs_phase_sub_gauss_monomial_le`). -/
def wickErr (Ω : ℝ) (S : Finset ℕ) (A : ℝ) {k : ℕ} (x : Fin k → Fin L) : ℝ :=
  (∏ r, |cSite (x r)|) * (((k / 2).choose 2 : ℝ) * #(matchings k) * (A / 2) *
    (∑ q : S, amp Ω q ^ 2 / 2) ^ (k / 2 - 1))

/-- **Uniform phases vs. the Gaussian model for a polynomial of degree `≤ m` in the site
potentials** (step (2b)). -/
theorem phase_sub_gauss_sitePoly_le (Ω Q : ℝ) (S : Finset ℕ) {A : ℝ}
    (hA : ∀ p : S, amp Ω p ^ 2 ≤ A) (w : (k : ℕ) → (Fin k → Fin L) → ℝ) (m : ℕ) :
    |(∫ θ, sitePoly w m (aQ Ω Q S θ) ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure)) -
        ∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l)
          ∂(stdGauss (S × Bool))| ≤
      ∑ k ∈ range (m + 1), ∑ x : Fin k → Fin L, |w k x| * wickErr Ω S A x := by
  rw [← phaseAvg_eq]
  unfold sitePoly
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun x _ =>
      (integrable_prod_aQ Ω Q S x).const_mul _,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun x _ =>
      (integrable_prod_lin _ x).const_mul _, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
  rw [integral_finsetSum _ fun x _ => (integrable_prod_aQ Ω Q S x).const_mul _,
    integral_finsetSum _ fun x _ => (integrable_prod_lin _ x).const_mul _,
    ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_phase_sub_gauss_monomial_le Ω Q S hA x) (abs_nonneg _)

/-! ### Step (4): the bad (pruned) ranks -/

/-- **Bad-rank bound**: `|E F - E P| ≤ δ + A ρ(B) + (λ ρ(B) + M/λ)/2` if `|F| ≤ A`,
`|F - P| ≤ δ` off `B` and `E P² ≤ M` (any `λ > 0`; at `λ = √(M/ρ(B))` the last term is
`√(ρ(B) M)`). The paper's "at most `(X+1) ε A`" would need `|P| ≤ A` on the bad ranks, which
fails for the unpruned Taylor polynomial `P`; only `√ε` survives. -/
theorem bad_rank_bound {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
    {F P : X → ℝ} (hF : Integrable F ρ) (hP : Integrable P ρ)
    (hP2 : Integrable (fun x => P x ^ 2) ρ) {B : Set X} (hB : MeasurableSet B) {δ A M : ℝ}
    (hδ : 0 ≤ δ) (hgood : ∀ x ∉ B, |F x - P x| ≤ δ) (hFA : ∀ x, |F x| ≤ A)
    (hM : ∫ x, P x ^ 2 ∂ρ ≤ M) {lam : ℝ} (hlam : 0 < lam) :
    |(∫ x, F x ∂ρ) - ∫ x, P x ∂ρ| ≤ δ + A * ρ.real B + (lam * ρ.real B + M / lam) / 2 := by
  set g : X → ℝ := fun x => δ + B.indicator (fun _ => A + lam / 2) x + P x ^ 2 / (2 * lam)
    with hg
  have hpt : ∀ x, |F x - P x| ≤ g x := by
    intro x
    have hP2x : 0 ≤ P x ^ 2 / (2 * lam) := by positivity
    by_cases hx : x ∈ B
    · simp only [hg, Set.indicator_of_mem hx]
      have h1 : |F x - P x| ≤ |F x| + |P x| := abs_sub _ _
      have h2 : |P x| ≤ lam / 2 + P x ^ 2 / (2 * lam) := by
        have : 0 ≤ (lam - |P x|) ^ 2 := sq_nonneg _
        rw [show P x ^ 2 = |P x| ^ 2 from (sq_abs _).symm]
        rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by positivity), le_div_iff₀ (by positivity)]
        nlinarith
      linarith [hFA x]
    · simp only [hg, Set.indicator_of_notMem hx, add_zero]
      linarith [hgood x hx]
  have hi1 : Integrable (fun x => δ + B.indicator (fun _ => A + lam / 2) x) ρ :=
    (integrable_const δ).add ((integrable_const (A + lam / 2)).indicator hB)
  have hi2 : Integrable (fun x => P x ^ 2 / (2 * lam)) ρ := hP2.div_const (2 * lam)
  have hgi : Integrable g ρ := hi1.add hi2
  have hint : ∫ x, g x ∂ρ = δ + (A + lam / 2) * ρ.real B + (∫ x, P x ^ 2 ∂ρ) / (2 * lam) := by
    simp only [hg]
    rw [integral_add hi1 hi2,
      integral_add (integrable_const δ) ((integrable_const (A + lam / 2)).indicator hB),
      integral_indicator_const _ hB, integral_div, integral_const]
    have hu : ρ.real Set.univ = 1 := by simp
    rw [hu]
    simp only [smul_eq_mul]
    ring
  calc |(∫ x, F x ∂ρ) - ∫ x, P x ∂ρ| = |∫ x, (F x - P x) ∂ρ| := by rw [integral_sub hF hP]
    _ ≤ ∫ x, |F x - P x| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ x, g x ∂ρ := integral_mono (hF.sub hP).abs hgi hpt
    _ = δ + (A + lam / 2) * ρ.real B + (∫ x, P x ^ 2 ∂ρ) / (2 * lam) := hint
    _ ≤ δ + (A + lam / 2) * ρ.real B + M / (2 * lam) := by gcongr
    _ = δ + A * ρ.real B + (lam * ρ.real B + M / lam) / 2 := by field_simp; ring

/-- **Steps (1)+(4): truncation on the good ranks and the bad ranks.** At each rank position `x`
let `f x : ℂ → ℂ` be the thermal product as a function of the coupling `v`, `F x = Re f x 1`, and
`P x` the real part of its Taylor polynomial of degree `m` up to the localization error `e_loc`.
If on the good ranks `f x` is analytic on `|v| < R'` (`R' > 2`) with `|f x v| ≤ A` on `|v| ≤ 2`
(input (I1)), then
`|E F - E P| ≤ A 2^{-m} + e_loc + A ρ(B) + (λ ρ(B) + M/λ)/2`. -/
theorem localize_of_route {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
    (f : X → ℂ → ℂ) (m : ℕ) {F P : X → ℝ} (hF : Integrable F ρ) (hP : Integrable P ρ)
    (hP2 : Integrable (fun x => P x ^ 2) ρ) {B : Set X} (hB : MeasurableSet B)
    {A R' e_loc M : ℝ} (hR' : 2 < R') (he : 0 ≤ e_loc)
    (hana : ∀ x ∉ B, DifferentiableOn ℂ (f x) (Metric.ball 0 R'))
    (hbd : ∀ x ∉ B, ∀ v : ℂ, ‖v‖ ≤ 2 → ‖f x v‖ ≤ A)
    (hFre : ∀ x ∉ B, F x = (f x 1).re)
    (hPre : ∀ x ∉ B, |P x - (∑ k ∈ Finset.range (m + 1), taylorCoeff (f x) k).re| ≤ e_loc)
    (hFA : ∀ x, |F x| ≤ A) (hM : ∫ x, P x ^ 2 ∂ρ ≤ M) {lam : ℝ} (hlam : 0 < lam) :
    |(∫ x, F x ∂ρ) - ∫ x, P x ∂ρ| ≤
      (A / 2 ^ m + e_loc) + A * ρ.real B + (lam * ρ.real B + M / lam) / 2 := by
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := ρ)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hFA (Classical.arbitrary X))
  refine bad_rank_bound hF hP hP2 hB (by positivity) (fun x hx => ?_) hFA hM hlam
  have htr := cauchy_truncation hR' (hana x hx) (hbd x hx) m
  have h1 : |F x - (∑ k ∈ Finset.range (m + 1), taylorCoeff (f x) k).re| ≤ A / 2 ^ m := by
    rw [hFre x hx, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans htr
  calc |F x - P x| ≤ |F x - (∑ k ∈ Finset.range (m + 1), taylorCoeff (f x) k).re| +
        |(∑ k ∈ Finset.range (m + 1), taylorCoeff (f x) k).re - P x| := abs_sub_le _ _ _
    _ = |F x - (∑ k ∈ Finset.range (m + 1), taylorCoeff (f x) k).re| +
        |P x - (∑ k ∈ Finset.range (m + 1), taylorCoeff (f x) k).re| := by
          rw [abs_sub_comm ((∑ k ∈ Finset.range (m + 1), taylorCoeff (f x) k).re)]
    _ ≤ A / 2 ^ m + e_loc := add_le_add h1 (hPre x hx)

/-- **Steps (2b)+(3)+(5): the uniform-phase average of the Taylor polynomial is the white-noise
value.** Let `P = sitePoly w m (a(θ))` be the degree-`m` Taylor polynomial of the thermal product
as a polynomial in the site potentials (input (I2)), `Z : ℂ → ℂ` the Gaussian average
`v ↦ E_G 𝔷(v)`, entire with `|Z(v)| ≤ C e^{c|v|²}` and Taylor polynomial equal to the Gaussian
average of `P` (input (I4)), and `|Z(1) - m_B| ≤ e_white` (input (I5)). Then
`|E_θ P - m_B| ≤ Σ_{k,x} |w_k(x)| wickErr_k(x) + 2C(2ce/(m+1))^{(m+1)/2} + e_white`. -/
theorem airy_of_route (Ω Q : ℝ) (S : Finset ℕ) {A : ℝ} (hA : ∀ p : S, amp Ω p ^ 2 ≤ A)
    (w : (k : ℕ) → (Fin k → Fin L) → ℝ) (m : ℕ) (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z)
    {C c : ℝ} (hc : 0 < c) (hZb : ∀ v, ‖Z v‖ ≤ C * Real.exp (c * ‖v‖ ^ 2))
    (hm : 4 ≤ ((m : ℝ) + 1) / (2 * c))
    (hZtaylor : (∑ k ∈ Finset.range (m + 1), taylorCoeff Z k).re =
      ∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l) ∂(stdGauss (S × Bool)))
    {mB e_white : ℝ} (hwhite : |(Z 1).re - mB| ≤ e_white) :
    |(∫ θ, sitePoly w m (aQ Ω Q S θ) ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure)) - mB| ≤
      (∑ k ∈ range (m + 1), ∑ x : Fin k → Fin L, |w k x| * wickErr Ω S A x) +
        2 * C * (2 * c * Real.exp 1 / ((m : ℝ) + 1)) ^ (((m : ℝ) + 1) / 2) + e_white := by
  have h1 := phase_sub_gauss_sitePoly_le Ω Q S hA w m (L := L)
  have h2 := truncation_of_gaussian_growth' hZ hc hZb hm
  have h2' : |(∑ k ∈ Finset.range (m + 1), taylorCoeff Z k).re - (Z 1).re| ≤
      2 * C * (2 * c * Real.exp 1 / ((m : ℝ) + 1)) ^ (((m : ℝ) + 1) / 2) := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← norm_neg, neg_sub]
    exact h2
  rw [hZtaylor] at h2'
  calc _ ≤ |(∫ θ, sitePoly w m (aQ Ω Q S θ) ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure)) -
          ∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l)
            ∂(stdGauss (S × Bool))| +
        |(∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l)
            ∂(stdGauss (S × Bool))) - (Z 1).re| + |(Z 1).re - mB| := by
        have := abs_sub_le ((∫ θ, sitePoly w m (aQ Ω Q S θ)
          ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure)))
          (∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l)
            ∂(stdGauss (S × Bool))) mB
        have h3 := abs_sub_le (∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l)
            ∂(stdGauss (S × Bool))) (Z 1).re mB
        linarith
    _ ≤ _ := add_le_add (add_le_add h1 h2') hwhite

/-- **`airy_of_route` with growth `e^{c|v|^p}`** (the quartic growth `p = 4` is what Gaussian
tails of the maximal local time give for `E_G 𝔷(v)`): for every `R ≥ 2`,
`|E_θ P - m_B| ≤ Σ_{k,x} |w_k(x)| wickErr_k(x) + 2 C e^{c R^p}/R^{m+1} + e_white`. -/
theorem airy_of_route_pow (Ω Q : ℝ) (S : Finset ℕ) {A : ℝ} (hA : ∀ p : S, amp Ω p ^ 2 ≤ A)
    (w : (k : ℕ) → (Fin k → Fin L) → ℝ) (m : ℕ) (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z)
    {C c : ℝ} {p : ℕ} (hZb : ∀ v, ‖Z v‖ ≤ C * Real.exp (c * ‖v‖ ^ p)) {R : ℝ} (hR : 2 ≤ R)
    (hZtaylor : (∑ k ∈ Finset.range (m + 1), taylorCoeff Z k).re =
      ∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l) ∂(stdGauss (S × Bool)))
    {mB e_white : ℝ} (hwhite : |(Z 1).re - mB| ≤ e_white) :
    |(∫ θ, sitePoly w m (aQ Ω Q S θ) ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure)) - mB| ≤
      (∑ k ∈ range (m + 1), ∑ x : Fin k → Fin L, |w k x| * wickErr Ω S A x) +
        2 * C * Real.exp (c * R ^ p) / R ^ (m + 1) + e_white := by
  have h1 := phase_sub_gauss_sitePoly_le Ω Q S hA w m (L := L)
  have h2 := truncation_of_power_growth hZ hZb hR m
  have h2' : |(∑ k ∈ Finset.range (m + 1), taylorCoeff Z k).re - (Z 1).re| ≤
      2 * C * Real.exp (c * R ^ p) / R ^ (m + 1) := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← norm_neg, neg_sub]
    exact h2
  rw [hZtaylor] at h2'
  have := abs_sub_le ((∫ θ, sitePoly w m (aQ Ω Q S θ)
    ∂(Measure.pi fun _ : S => PrimeNoise.phaseMeasure)))
    (∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l)
      ∂(stdGauss (S × Bool))) mB
  have h3 := abs_sub_le (∫ g, sitePoly w m (fun i => ∑ l, primeM Ω Q S (L := L) i l * g l)
      ∂(stdGauss (S × Bool))) (Z 1).re mB
  linarith

end

end MellinAveraging.WhiteNoiseLimit

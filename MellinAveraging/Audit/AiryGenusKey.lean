import MellinAveraging.AiryExpansion.PermTrace
import MellinAveraging.AiryExpansion.ParamIntegral

/-!
# Orthant Gaussian integrals with a degenerate quadratic part

For a finite index set `ι`, coefficients `L_i > 0` and a positive semidefinite "quadratic part"
`Q ≥ 0` (abstracted as `AdmQ`: continuous, `Q(c s) = c² Q(s)`, and `Q(x + t v) = Q(x)` whenever
`Q(v) = 0`), consider

  `J(z) = ∫_{(0,∞)^ι} exp(-z ∑_i L_i s_i - Q(s)) ds`,   `z > 0`.

**Main result** (`exists_entire_gInt`, in `AiryGenusDecomp.lean`): there is an entire `Φ` with
`z^{|ι|} J(z) = Φ(z)` for all real `z > 0`. This file has the class `AdmQ`, the `dichotomy` and
the positive definite case; `AiryGenusDecomp.lean` has the reduction step and the induction.

Proof (induction on `m = |ι|`, for `ι = Fin m`):
* If `Q(s) ≥ λ ‖s‖²` on the closed orthant for some `λ > 0`, then `J` itself extends to an entire
  function (`entire_of_pd`).
* Otherwise (`dichotomy`, by compactness of the unit sphere) there is `v ≥ 0`, `v ≠ 0` with
  `Q(v) = 0`, so `Q` is invariant under translation by `v`. Split the orthant (up to the null set
  of ties) into the pieces `U_a`, `a ∈ supp v`, where `a` is the unique argmin of `s_a / v_a`.
  On `U_a` write `s = (y + r w)` in the coordinates `(s_a, s_{≠a}) = (r, y)`; translation
  invariance in `y` and `∫_0^∞ e^{-z ℓ(v) r / v_a} dr = v_a/(z ℓ(v))` give
  `J(z) = ∑_{a ∈ supp v} v_a/(z ℓ(v)) · J_a(z)` (`gInt_decomp`), with `J_a` the same kind of
  integral on the face `s_a = 0` in `m - 1` variables.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real

namespace MellinAveraging.Audit

open MellinAveraging.AiryExpansion

/-! ### The class of quadratic parts -/

/-- Admissible quadratic parts: continuous, nonnegative, homogeneous of degree two, and
invariant under translation by any of their zeros. -/
structure AdmQ {ι : Type*} (Q : (ι → ℝ) → ℝ) : Prop where
  cont : Continuous Q
  nonneg : ∀ s, 0 ≤ Q s
  smul : ∀ (c : ℝ) (s : ι → ℝ), Q (c • s) = c ^ 2 * Q s
  ker : ∀ v, Q v = 0 → ∀ (x : ι → ℝ) (t : ℝ), Q (x + t • v) = Q x

theorem AdmQ.zero {ι : Type*} {Q : (ι → ℝ) → ℝ} (hQ : AdmQ Q) : Q 0 = 0 := by
  have h := hQ.smul 0 0
  simpa using h

/-- The orthant integral `J(z) = ∫_{(0,∞)^ι} exp(-z ∑ L_i s_i - Q(s)) ds`. -/
def gInt {ι : Type*} [Fintype ι] (L : ι → ℝ) (Q : (ι → ℝ) → ℝ) (z : ℝ) : ℝ :=
  ∫ s in orthant ι, Real.exp (-(z * ∑ i, L i * s i) - Q s)

theorem insertNth_zero_add_smul {m : ℕ} (a : Fin (m + 1)) (x y : Fin m → ℝ) (t : ℝ) :
    (Fin.insertNth a 0 (x + t • y) : Fin (m + 1) → ℝ) =
      Fin.insertNth a 0 x + t • Fin.insertNth a 0 y := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
  · simp
  · simp

theorem continuous_insertNth_zero {m : ℕ} (a : Fin (m + 1)) :
    Continuous fun y : Fin m → ℝ => (Fin.insertNth a 0 y : Fin (m + 1) → ℝ) :=
  Continuous.finInsertNth a continuous_const continuous_id

/-- Restriction to a coordinate face preserves admissibility. -/
theorem AdmQ.face {m : ℕ} {Q : (Fin (m + 1) → ℝ) → ℝ} (hQ : AdmQ Q) (a : Fin (m + 1)) :
    AdmQ (fun y : Fin m → ℝ => Q (Fin.insertNth a 0 y)) where
  cont := hQ.cont.comp (continuous_insertNth_zero a)
  nonneg := fun s => hQ.nonneg _
  smul := fun c s => by
    have h := insertNth_zero_add_smul a 0 s c
    rw [zero_add] at h
    rw [h, Fin.insertNth_zero_right, Pi.single_zero, zero_add, hQ.smul]
  ker := fun v hv x t => by
    rw [insertNth_zero_add_smul, hQ.ker _ hv]

/-! ### Dichotomy: positive definite on the orthant, or a nonnegative zero -/

theorem dichotomy {ι : Type*} [Fintype ι] {Q : (ι → ℝ) → ℝ} (hQ : AdmQ Q) :
    (∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ Q v = 0) ∨
      (∃ lam : ℝ, 0 < lam ∧ ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → lam * ‖s‖ ^ 2 ≤ Q s) := by
  by_cases h : ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ Q v = 0
  · exact Or.inl h
  right
  push Not at h
  set K : Set (ι → ℝ) := Metric.sphere 0 1 ∩ {s | ∀ i, 0 ≤ s i} with hKdef
  have hclosed : IsClosed {s : ι → ℝ | ∀ i, 0 ≤ s i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hK : IsCompact K := (isCompact_sphere 0 1).inter_right hclosed
  -- normalisation of a nonzero nonnegative vector lands in `K`
  have hnorm : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → s ≠ 0 → ‖s‖⁻¹ • s ∈ K := by
    intro s hs hs0
    have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    refine ⟨?_, fun i => ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hn.le) (hs i)
  have hscale : ∀ s : ι → ℝ, s ≠ 0 → Q s = ‖s‖ ^ 2 * Q (‖s‖⁻¹ • s) := by
    intro s hs0
    have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    rw [hQ.smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul]
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun s hs => ?_⟩
    by_cases hs0 : s = 0
    · subst hs0; simp [hQ.zero]
    · have := hnorm s hs hs0
      rw [hKe] at this
      exact absurd this (Set.notMem_empty _)
  · obtain ⟨v, hvK, hmin⟩ := hK.exists_isMinOn hKne hQ.cont.continuousOn
    have hv0 : v ≠ 0 := by
      intro hv
      have := hvK.1
      rw [hv, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this
    have hpos : 0 < Q v := lt_of_le_of_ne (hQ.nonneg v) (Ne.symm (h v hvK.2 hv0))
    refine ⟨Q v, hpos, fun s hs => ?_⟩
    by_cases hs0 : s = 0
    · subst hs0; simp [hQ.zero]
    · rw [hscale s hs0, mul_comm]
      exact mul_le_mul_of_nonneg_left (hmin (hnorm s hs hs0)) (by positivity)

/-! ### Positive definite case: `J` is entire -/

theorem volume_restrict_orthant (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → ℝ)).restrict (orthant ι) =
      Measure.pi fun _ : ι => volume.restrict (Ioi (0 : ℝ)) := by
  rw [orthant, volume_pi, Measure.restrict_pi_pi]

/-- The complex extension `z ↦ ∫_{orthant} e^{-z ℓ(s)} e^{-Q(s)} ds`. -/
def gIntC {ι : Type*} [Fintype ι] (L : ι → ℝ) (Q : (ι → ℝ) → ℝ) (z : ℂ) : ℂ :=
  ∫ s in orthant ι, Complex.exp (z * ((-(∑ i, L i * s i) : ℝ) : ℂ)) *
    ((Real.exp (-Q s) : ℝ) : ℂ)

theorem gIntC_ofReal {ι : Type*} [Fintype ι] (L : ι → ℝ) (Q : (ι → ℝ) → ℝ) (z : ℝ) :
    gIntC L Q z = (gInt L Q z : ℂ) := by
  unfold gIntC gInt
  rw [integral_cexp_mul_ofReal (fun s => -(∑ i, L i * s i)) (fun s => Real.exp (-Q s)) z]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

theorem entire_of_pd {ι : Type*} [Fintype ι] (L : ι → ℝ) {Q : (ι → ℝ) → ℝ} (hQ : AdmQ Q)
    {lam : ℝ} (hlam : 0 < lam) (hpd : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → lam * ‖s‖ ^ 2 ≤ Q s) :
    Differentiable ℂ (gIntC L Q) := by
  have hLc : Continuous fun s : ι → ℝ => -(∑ i, L i * s i) := by fun_prop
  have hgc : Continuous fun s : ι → ℝ => ((Real.exp (-Q s) : ℝ) : ℂ) := by
    have := hQ.cont; fun_prop
  refine differentiable_integral_cexp_mul hLc.measurable hgc.aestronglyMeasurable fun a => ?_
  set κ : ℝ := lam / (Fintype.card ι + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hdom : Integrable (fun s : ι → ℝ => ∏ i, Real.exp (|a| * |L i| * |s i| - κ * s i ^ 2))
      (volume.restrict (orthant ι)) := by
    refine Integrable.integrableOn ?_
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun i y => Real.exp (|a| * |L i| * |y| - κ * y ^ 2))
      fun i => integrable_exp_mul_abs_sub_mul_sq _ hκ0
  have hmeas : AEStronglyMeasurable (fun s : ι → ℝ => Real.exp (a * |-(∑ i, L i * s i)|) *
      ‖((Real.exp (-Q s) : ℝ) : ℂ)‖) (volume.restrict (orthant ι)) := by
    have := hQ.cont
    exact (by fun_prop : Continuous fun s : ι → ℝ => Real.exp (a * |-(∑ i, L i * s i)|) *
      ‖((Real.exp (-Q s) : ℝ) : ℂ)‖).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  refine (ae_restrict_iff' measurableSet_orthant).mpr (Eventually.of_forall fun s hs => ?_)
  have hs0 : ∀ i, 0 ≤ s i := fun i => le_of_lt (hs i (Set.mem_univ i))
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  -- linear part
  have h1 : a * |-(∑ i, L i * s i)| ≤ ∑ i, |a| * |L i| * |s i| := by
    rw [abs_neg]
    calc a * |∑ i, L i * s i| ≤ |a| * |∑ i, L i * s i| :=
          mul_le_mul_of_nonneg_right (le_abs_self a) (abs_nonneg _)
      _ ≤ |a| * ∑ i, |L i * s i| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ i, |a| * |L i| * |s i| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul]; ring
  -- quadratic part
  have h2 : κ * ∑ i, s i ^ 2 ≤ Q s := by
    have hsq : ∀ i, s i ^ 2 ≤ ‖s‖ ^ 2 := by
      intro i
      have h := norm_le_pi_norm s i
      rw [Real.norm_eq_abs] at h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hsum : ∑ i, s i ^ 2 ≤ (Fintype.card ι + 1) * ‖s‖ ^ 2 := by
      calc ∑ i, s i ^ 2 ≤ ∑ _i : ι, ‖s‖ ^ 2 := Finset.sum_le_sum fun i _ => hsq i
        _ = Fintype.card ι * ‖s‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        _ ≤ (Fintype.card ι + 1) * ‖s‖ ^ 2 := by nlinarith [sq_nonneg ‖s‖]
    have hc : (0 : ℝ) < Fintype.card ι + 1 := by positivity
    calc κ * ∑ i, s i ^ 2 ≤ κ * ((Fintype.card ι + 1) * ‖s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hκ0.le
      _ = lam * ‖s‖ ^ 2 := by rw [hκ]; field_simp
      _ ≤ Q s := hpd s hs0
  have h3 : ∑ i, (|a| * |L i| * |s i| - κ * s i ^ 2) =
      ∑ i, |a| * |L i| * |s i| - κ * ∑ i, s i ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h3]
  linarith

end MellinAveraging.Audit

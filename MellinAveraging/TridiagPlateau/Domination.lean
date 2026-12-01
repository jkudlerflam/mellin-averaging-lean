import Mathlib
import MellinAveraging.BondNoise.HermDomination

/-!
# Complex temperature and complex coupling reduce to real temperature and real coupling

§5 of the paper leaves the tridiagonal construction of §4.1–4.2 at `β ± iτu` open ("needs an
additional estimate at complex temperature"). The estimate in question is the bound on the thermal
product at *complex noise coupling* (I1′), which feeds the Cauchy/Taylor truncation in the coupling.
This file proves what replaces the real-temperature step `|Tr e^{-t(A + iσN)}| ≤ Tr e^{-tA}` when
the temperature `t` is complex. See `notes/tridiag_plateau/PROOF.md`, §2.

For real symmetric `H₀`, `M`, complex temperature `t` and complex coupling `z`

    -t(H₀ + zM) = -(Re t · H₀ + Re(tz) · M) - i (Im t · H₀ + Im(tz) · M),

so by Schur domination (`BondNoise.norm_trace_exp_add_I_le`)

    |Tr e^{-t(H₀ + zM)}| ≤ Tr e^{-(Re t · H₀ + Re(tz) · M)}            (`norm_traceExpC_le`).

For `Re t > 0` the right side is the real-temperature trace `Tr e^{-Re t (H₀ + λM)}` at the
**effective real coupling**

    λ = Re(tz)/Re t = Re z - (Im t/Re t) Im z,   |λ| ≤ |z| |t|/Re t     (`effCoupling`).

At real temperature `λ = Re z`: an imaginary coupling costs nothing. At complex temperature the
imaginary part of the coupling is multiplied by `Im t/Re t` (`= τu/β` at the plateau scale).

* `traceExpC`, `thermalZMc`: thermal traces and products at complex temperatures.
* `norm_traceExpC_le`, `norm_traceExpC_le_real`, `norm_thermalZMc_le`.
* `abs_effCoupling_le`, `effCoupling_eq`.
* `traceExpC_conj`: `Tr e^{-t̄(H₀ + xM)} = conj Tr e^{-t(H₀ + xM)}` at real coupling `x`, and
  `plateauZ_one`: the two-boundary product at `t`, `t̄` and coupling `1` is `|Tr e^{-t(H₀+M)}|²`.
* `differentiable_traceExpC`, `differentiable_thermalZMc`: entire in the coupling.
-/

open Matrix NormedSpace

noncomputable section

namespace MellinAveraging.TridiagPlateau

variable {N : ℕ}

/-- One thermal trace at complex temperature `t` and complex coupling `z`:
`Tr e^{-t(H₀ + zM)}`. -/
def traceExpC (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t z : ℂ) : ℂ :=
  trace (exp ((-t) • (H₀.map (fun x : ℝ => (x : ℂ)) + z • M.map (fun x : ℝ => (x : ℂ)))))

/-- The thermal product at complex temperatures, `Π_a Tr e^{-t_a(H₀ + zM)}`. -/
def thermalZMc {n : ℕ} (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∏ a, traceExpC H₀ M (t a) z

/-- The effective real coupling `λ = Re(tz)/Re t` seen by the Hermitian part of the generator. -/
def effCoupling (t z : ℂ) : ℝ := (t * z).re / t.re

lemma effCoupling_eq {t : ℂ} (ht : t.re ≠ 0) (z : ℂ) :
    effCoupling t z = z.re - t.im / t.re * z.im := by
  unfold effCoupling
  rw [Complex.mul_re]
  field_simp

/-- `|λ| ≤ |z| |t| / Re t`. -/
lemma abs_effCoupling_le {t : ℂ} (ht : 0 < t.re) (z : ℂ) :
    |effCoupling t z| ≤ ‖t‖ * ‖z‖ / t.re := by
  unfold effCoupling
  rw [abs_div, abs_of_pos ht]
  have h : |(t * z).re| ≤ ‖t‖ * ‖z‖ := by
    rw [← norm_mul]
    exact Complex.abs_re_le_norm _
  exact div_le_div_of_nonneg_right h ht.le

/-- At real temperature the effective coupling is `Re z`. -/
lemma effCoupling_ofReal {s : ℝ} (hs : s ≠ 0) (z : ℂ) : effCoupling (s : ℂ) z = z.re := by
  rw [effCoupling_eq (by simpa using hs)]
  simp

/-- **Domination at complex temperature and complex coupling**:
`|Tr e^{-t(H₀ + zM)}| ≤ Tr e^{-(Re t · H₀ + Re(tz) · M)}` for real symmetric `H₀`, `M`. -/
theorem norm_traceExpC_le (H₀ M : Matrix (Fin N) (Fin N) ℝ) (hH : H₀.IsHermitian)
    (hM : M.IsHermitian) (t z : ℂ) :
    ‖traceExpC H₀ M t z‖ ≤ trace (exp (-(t.re • H₀ + (t * z).re • M))) := by
  have hA : (t.re • H₀ + (t * z).re • M).IsHermitian :=
    (BondNoise.isHermitian_smul_real hH _).add (BondNoise.isHermitian_smul_real hM _)
  have hB : (t.im • H₀ + (t * z).im • M).IsHermitian :=
    (BondNoise.isHermitian_smul_real hH _).add (BondNoise.isHermitian_smul_real hM _)
  have h := BondNoise.norm_trace_exp_add_I_le _ _ hA hB 1 1
  have key : (-t) • (H₀.map (fun x : ℝ => (x : ℂ)) + z • M.map (fun x : ℝ => (x : ℂ))) =
      (-((1 : ℝ) : ℂ)) • ((t.re • H₀ + (t * z).re • M).map (fun x : ℝ => (x : ℂ)) +
        ((((1 : ℝ) : ℂ)) * Complex.I) •
          (t.im • H₀ + (t * z).im • M).map (fun x : ℝ => (x : ℂ))) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
    push_cast
    have h1 := Complex.re_add_im t
    have h2 := Complex.re_add_im (t * z)
    linear_combination (H₀ i j : ℂ) * h1 + (M i j : ℂ) * h2
  unfold traceExpC
  rw [key]
  refine h.trans (le_of_eq ?_)
  rw [neg_one_smul]

/-- **Reduction to real temperature**: for `Re t > 0`,
`|Tr e^{-t(H₀ + zM)}| ≤ Tr e^{-Re t (H₀ + λM)}`, `λ = effCoupling t z`. -/
theorem norm_traceExpC_le_real (H₀ M : Matrix (Fin N) (Fin N) ℝ) (hH : H₀.IsHermitian)
    (hM : M.IsHermitian) {t : ℂ} (ht : 0 < t.re) (z : ℂ) :
    ‖traceExpC H₀ M t z‖ ≤ trace (exp ((-t.re) • (H₀ + effCoupling t z • M))) := by
  refine (norm_traceExpC_le H₀ M hH hM t z).trans (le_of_eq ?_)
  congr 2
  unfold effCoupling
  rw [neg_smul, smul_add, smul_smul, mul_div_cancel₀ _ ht.ne']

/-- Products over complex temperatures with positive real parts. -/
theorem norm_thermalZMc_le {n : ℕ} (H₀ M : Matrix (Fin N) (Fin N) ℝ) (hH : H₀.IsHermitian)
    (hM : M.IsHermitian) (t : Fin n → ℂ) (ht : ∀ a, 0 < (t a).re) (z : ℂ) :
    ‖thermalZMc H₀ M t z‖ ≤
      ∏ a, trace (exp ((-(t a).re) • (H₀ + effCoupling (t a) z • M))) := by
  unfold thermalZMc
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun a _ => norm_nonneg _)
    fun a _ => norm_traceExpC_le_real H₀ M hH hM (ht a) z

/-! ### Conjugate temperatures: the two-boundary observable -/

/-- At real coupling `x`, `Tr e^{-t̄(H₀ + xM)} = conj Tr e^{-t(H₀ + xM)}`. -/
theorem traceExpC_conj (H₀ M : Matrix (Fin N) (Fin N) ℝ) (hH : H₀.IsHermitian)
    (hM : M.IsHermitian) (t : ℂ) (x : ℝ) :
    traceExpC H₀ M (starRingEnd ℂ t) x = starRingEnd ℂ (traceExpC H₀ M t x) := by
  unfold traceExpC
  set S : Matrix (Fin N) (Fin N) ℂ :=
    H₀.map (fun x : ℝ => (x : ℂ)) + (x : ℂ) • M.map (fun x : ℝ => (x : ℂ)) with hS
  have hSh : Sᴴ = S := by
    ext i j
    have h1 : H₀ j i = H₀ i j := by
      have := congrFun (congrFun hH.eq i) j
      simpa using this
    have h2 : M j i = M i j := by
      have := congrFun (congrFun hM.eq i) j
      simpa using this
    simp [hS, Matrix.conjTranspose_apply, h1, h2]
  have h : ((-t) • S)ᴴ = (-(starRingEnd ℂ t)) • S := by
    rw [Matrix.conjTranspose_smul, hSh]
    simp
  rw [← h, Matrix.exp_conjTranspose, Matrix.trace_conjTranspose]
  rfl

/-- The two-boundary thermal product at the conjugate temperatures `t`, `t̄`. -/
def plateauZ (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t z : ℂ) : ℂ :=
  traceExpC H₀ M t z * traceExpC H₀ M (starRingEnd ℂ t) z

/-- At coupling `1` the two-boundary product is the form factor `|Tr e^{-t(H₀ + M)}|²`. -/
theorem plateauZ_one (H₀ M : Matrix (Fin N) (Fin N) ℝ) (hH : H₀.IsHermitian)
    (hM : M.IsHermitian) (t : ℂ) :
    plateauZ H₀ M t 1 = ((‖traceExpC H₀ M t 1‖ ^ 2 : ℝ) : ℂ) := by
  unfold plateauZ
  have h := traceExpC_conj H₀ M hH hM t 1
  simp only [Complex.ofReal_one] at h
  rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Domination for the two-boundary product**: for `Re t > 0`,
`|𝔷(z)| ≤ Tr e^{-Re t (H₀ + λ₊M)} · Tr e^{-Re t (H₀ + λ₋M)}`, `λ± = Re z ∓ (Im t/Re t) Im z`. -/
theorem norm_plateauZ_le (H₀ M : Matrix (Fin N) (Fin N) ℝ) (hH : H₀.IsHermitian)
    (hM : M.IsHermitian) {t : ℂ} (ht : 0 < t.re) (z : ℂ) :
    ‖plateauZ H₀ M t z‖ ≤
      trace (exp ((-t.re) • (H₀ + effCoupling t z • M))) *
        trace (exp ((-t.re) • (H₀ + effCoupling (starRingEnd ℂ t) z • M))) := by
  unfold plateauZ
  rw [norm_mul]
  have h1 := norm_traceExpC_le_real H₀ M hH hM ht z
  have ht' : 0 < (starRingEnd ℂ t).re := by simpa using ht
  have h2 := norm_traceExpC_le_real H₀ M hH hM ht' z
  have e : (starRingEnd ℂ t).re = t.re := by simp
  rw [e] at h2
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

/-! ### Entire in the coupling -/

section Analytic

open scoped Matrix.Norms.Operator

lemma differentiable_traceExpC (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : ℂ) :
    Differentiable ℂ (traceExpC H₀ M t) := by
  have hexp : ∀ X : Matrix (Fin N) (Fin N) ℂ, DifferentiableAt ℂ exp X := fun X =>
    ((exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := Matrix (Fin N) (Fin N) ℂ)).analyticAt_of_mem
      (by simp)).differentiableAt
  have htr : Differentiable ℂ (fun X : Matrix (Fin N) (Fin N) ℂ => trace X) :=
    (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℂ ℂ)).differentiable
  intro z
  have haff : DifferentiableAt ℂ (fun z : ℂ => (-t) • (H₀.map (fun x : ℝ => (x : ℂ)) +
      z • M.map (fun x : ℝ => (x : ℂ)))) z := by fun_prop
  exact (htr _).comp z ((hexp _).comp z haff)

end Analytic

theorem differentiable_thermalZMc {n : ℕ} (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : Fin n → ℂ) :
    Differentiable ℂ (thermalZMc H₀ M t) := by
  unfold thermalZMc
  exact Differentiable.fun_finsetProd fun a _ => differentiable_traceExpC H₀ M (t a)

theorem differentiable_plateauZ (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : ℂ) :
    Differentiable ℂ (plateauZ H₀ M t) := by
  unfold plateauZ
  exact (differentiable_traceExpC H₀ M t).mul (differentiable_traceExpC H₀ M _)

end MellinAveraging.TridiagPlateau

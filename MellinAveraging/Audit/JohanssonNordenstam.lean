import MellinAveraging.Audit.JNKernel

/-!
# Audit: `Literature.JohanssonNordenstamGUEMinors` from the published Johansson–Nordenstam results

`Literature.JohanssonNordenstamGUEMinors` is stated in the paper's normalization (GUE density
`∝ e^{−tr G²/2}`, Hermite functions `φ_j(X) = 2^{−1/4} ψ_j(X/√2)`), in the paper's gauge, with the
lower off-diagonal block written as the series `minorKernelLower` (JN eq. (5.7)), plus a
summability conjunct. The published inputs are stated verbatim in `Audit/JNDefs.lean`; sources:
K. Johansson, E. Nordenstam, *Eigenvalues of GUE minors*, Electron. J. Probab. 11 (2006), no. 50,
1342–1371 [JN06], and *Erratum*, Electron. J. Probab. 12 (2007), no. 37, 1048–1051 [JN07]
(Erratum Definition 1.1 / Lemma 1.2 = Definition 1.2 / Lemma 5.6 of arXiv:math/0606760v2).

* `JNTheorem13Series` — [JN06] Theorem 1.3 with the kernel in the form (5.6)/(5.7), which [JN07]
  states are the correct expressions of `K^{GUE}` (preferred: needs nothing else);
* `JNTheorem13` — [JN06] Theorem 1.3 with the kernel of v2 Definition 1.2 = [JN07]
  Definition 1.1, its misprint corrected (see `JNDefs.lean`);
* `JNLemma56` — v2 Lemma 5.6 = [JN07] Lemma 1.2 (eq. (5.8)).

## Main results

* `johanssonNordenstamGUEMinors_of_JNSeries : JNTheorem13Series → JohanssonNordenstamGUEMinors`.
* `johanssonNordenstamGUEMinors_of_JN : JNTheorem13 → JNLemma56 → JohanssonNordenstamGUEMinors`.
* `jnTheorem13Series_of_JN : JNTheorem13 → JNLemma56 → JNTheorem13Series` (cross-check of the two
  cited forms, all gaps `≥ 1`, off the null coincidence set).

Both reductions go through `johanssonNordenstamGUEMinors_of_kernel`:
1. JN's GUE is `jnGUEMatrix w = (√2)⁻¹ • gueMatrix w` (`jnGUEMatrix_eq_smul`), so eigenvalue maps
   of the paper's corners, divided by `√2`, are eigenvalue maps of JN's minors
   (`isEigenvalueVector_smul`). Apply Theorem 1.3 (with `M = s = r'`) to the test function
   `F(ξ,η) = f(√2 ξ) g(√2 η)`: its left side is the project's left side.
2. Change of variables `X = √2 ξ` on `ℝ^{k+l}` (`Measure.integral_comp_smul`, Jacobian
   `2^{(k+l)/2}`), and `minorBlockKernel r r' (√2 ξ) (√2 η) = [2^{−1/2} g_i K(x_i;x_j) g_j^{−1}]`
   with the gauge `g = √(r!)` on level `r`, `√(r'!)` on level `r'` (`minorBlockKernel_scaled_eq_of`),
   so the determinants differ by exactly `2^{−(k+l)/2}` (`det_gauge`). Diagonal and upper blocks
   are finite-sum identities (`jnKernel_diag`, `jnKernel_of_le`). For the lower block: in the
   series form, for gaps `≥ 2`, the limit of the partial sums of (5.7) is the absolutely
   convergent `tsum` everywhere (`jnKernelSeries_lower`); in the closed form it follows from
   Lemma 5.6 off the null set `{∃ a b, η_a = ξ_b}` (`jnKernel_lower`, `ae_no_coincidence`).
3. The summability conjunct is proved outright (`summable_minorLower`, Krasikov-type bound).

Numerical cross-checks (scratch scripts, not part of the build): Monte Carlo with `2·10⁶`
samples of the paper's GUE reproduces `E ∑_i ∑_j f(λ^{(r)}_i) g(λ^{(r')}_j)` from
`minorBlockKernel` for `(r, r') = (1,3), (1,4), (2,4), (2,5)` and six `(f, g)` pairs each (all
`|z| ≤ 2`), and the three-point functions (`k = 1, l = 2` and `k = 2, l = 1`) for `(1,3)`, `(2,4)`
(agreement within `1σ`, `σ ≈ 5·10⁻⁴`).
-/

open MeasureTheory Filter Topology Finset

noncomputable section

namespace MellinAveraging.Audit

open MellinAveraging.Literature MellinAveraging.Hermite

/-! ## JN's GUE versus the paper's GUE -/

/-- JN's GUE matrix is the paper's GUE matrix divided by `√2`. -/
theorem jnGUEMatrix_eq_smul {N : ℕ} (w : GUECoord N) :
    jnGUEMatrix w = (((√2)⁻¹ : ℝ) : ℂ) • gueMatrix w := by
  have hs : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  ext i j
  simp only [jnGUEMatrix, gueMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast; field_simp
  · push_cast; rw [← hs]; field_simp
  · push_cast; rw [← hs]; field_simp

/-- Scaling a matrix by a nonzero real scales its eigenvalues. -/
theorem isEigenvalueVector_smul {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    {x : n → ℝ} (h : IsEigenvalueVector A x) {c : ℝ} (hc : c ≠ 0) :
    IsEigenvalueVector (((c : ℝ) : ℂ) • A) (c • x) := by
  unfold IsEigenvalueVector at *
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  apply Polynomial.funext
  intro z
  have e : Matrix.scalar n z - ((c : ℝ) : ℂ) • A =
      ((c : ℝ) : ℂ) • (Matrix.scalar n (z / c) - A) := by
    rw [smul_sub]
    congr 1
    ext i j
    simp only [Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · field_simp
    · simp
  rw [Matrix.eval_charpoly, e, Matrix.det_smul, ← Matrix.eval_charpoly, h, Polynomial.eval_prod,
    Polynomial.eval_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_mul]
  field_simp

theorem corner_smul {N r : ℕ} (h : r ≤ N) (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    corner r h (c • A) = c • corner r h A := by
  ext i j; simp [corner]

theorem corner_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : corner N le_rfl A = A := by
  ext i j; simp [corner]

/-! ## Gauge invariance of determinants -/

/-- `det[c g_i M_ij g_j^{-1}] = c^n det M`. -/
theorem det_gauge {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (c : ℝ)
    (v : ι → ℝ) (hv : ∀ i, v i ≠ 0) :
    (Matrix.of fun i j => c * v i * M i j * (v j)⁻¹).det = c ^ Fintype.card ι * M.det := by
  have e : (Matrix.of fun i j => c * v i * M i j * (v j)⁻¹) =
      c • Matrix.of fun i j => v i * (Matrix.of fun i j => (v j)⁻¹ * M i j) i j := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hp : (∏ i, v i) * ∏ i, (v i)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hv i)
  rw [e, Matrix.det_smul, Matrix.det_mul_column, Matrix.det_mul_row]
  linear_combination (c ^ Fintype.card ι * M.det) * hp

/-- The gauge `g = √(r!)` on level `r` and `√(r'!)` on level `r'`. -/
def gaugeVec (r r' : ℕ) {k l : ℕ} : Fin k ⊕ Fin l → ℝ :=
  Sum.elim (fun _ => √(r.factorial : ℝ)) (fun _ => √(r'.factorial : ℝ))

theorem gaugeVec_ne_zero (r r' : ℕ) {k l : ℕ} (i : Fin k ⊕ Fin l) : gaugeVec r r' i ≠ 0 := by
  cases i <;> exact (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos _)).ne'

/-! ## The four blocks after rescaling -/

theorem gueKernel_scaled (r : ℕ) (x y : ℝ) :
    gueKernel r (√2 * x) (√2 * y) =
      (√2)⁻¹ * √(r.factorial : ℝ) * jnKernel r x r y * (√(r.factorial : ℝ))⁻¹ := by
  have h0 : √(r.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos _)).ne'
  have hs : √2 ≠ 0 := by positivity
  rw [gueKernel_eq, jnKernel_diag, mul_div_cancel_left₀ _ hs, mul_div_cancel_left₀ _ hs]
  field_simp

theorem minorKernelUpper_scaled {r r' : ℕ} (h : r ≤ r') (x y : ℝ) :
    minorKernelUpper r r' (√2 * x) (√2 * y) =
      (√2)⁻¹ * √(r.factorial : ℝ) * jnKernel r x r' y * (√(r'.factorial : ℝ))⁻¹ := by
  have hs : √2 ≠ 0 := by positivity
  rw [minorKernelUpper, jnKernel_of_le h, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [minorUpperCoeff_eq_gauge, gueHermiteFun_eq, gueHermiteFun_eq, mul_div_cancel_left₀ _ hs,
    mul_div_cancel_left₀ _ hs, ← two_rpow_neg_quarter_sq]
  ring

/-- The lower block, given the series (5.7) for the kernel entry. -/
theorem minorKernelLower_scaled_of {r r' : ℕ} {x y v : ℝ}
    (hv : v = -∑' p : ℕ, √(((r + p).factorial : ℝ) / ((r' + p).factorial : ℝ)) *
      hermiteFun (r' + p) x * hermiteFun (r + p) y) :
    minorKernelLower r r' (√2 * x) (√2 * y) =
      (√2)⁻¹ * √(r'.factorial : ℝ) * v * (√(r.factorial : ℝ))⁻¹ := by
  have hs : √2 ≠ 0 := by positivity
  rw [minorKernelLower, hv]
  have e : ∀ p : ℕ, minorLowerCoeff r r' p * gueHermiteFun (r' + p) (√2 * x) *
      gueHermiteFun (r + p) (√2 * y) =
        ((√2)⁻¹ * √(r'.factorial : ℝ) * (√(r.factorial : ℝ))⁻¹) *
          (√(((r + p).factorial : ℝ) / ((r' + p).factorial : ℝ)) * hermiteFun (r' + p) x *
            hermiteFun (r + p) y) := by
    intro p
    rw [minorLowerCoeff_eq_gauge, gueHermiteFun_eq, gueHermiteFun_eq, mul_div_cancel_left₀ _ hs,
      mul_div_cancel_left₀ _ hs, ← two_rpow_neg_quarter_sq]
    ring
  rw [tsum_congr e, tsum_mul_left]
  ring

theorem minorKernelLower_scaled (h56 : JNLemma56) {r r' : ℕ} (hrr : r + 2 ≤ r') {x y : ℝ}
    (hxy : x ≠ y) :
    minorKernelLower r r' (√2 * x) (√2 * y) =
      (√2)⁻¹ * √(r'.factorial : ℝ) * jnKernel r' x r y * (√(r.factorial : ℝ))⁻¹ :=
  minorKernelLower_scaled_of (jnKernel_lower h56 hrr hxy)

/-- For any kernel `K` whose four blocks match the paper's after rescaling and gauge, the paper's
block kernel at `(√2 ξ, √2 η)` is `2^{−1/2}` times the gauge transform of `[K(x_i;x_j)]`. -/
theorem minorBlockKernel_scaled_eq_of (K : ℕ → ℝ → ℕ → ℝ → ℝ) {r r' k l : ℕ}
    (ξ : Fin k → ℝ) (η : Fin l → ℝ)
    (h11 : ∀ a b, gueKernel r (√2 * ξ a) (√2 * ξ b) =
      (√2)⁻¹ * √(r.factorial : ℝ) * K r (ξ a) r (ξ b) * (√(r.factorial : ℝ))⁻¹)
    (h12 : ∀ a b, minorKernelUpper r r' (√2 * ξ a) (√2 * η b) =
      (√2)⁻¹ * √(r.factorial : ℝ) * K r (ξ a) r' (η b) * (√(r'.factorial : ℝ))⁻¹)
    (h21 : ∀ a b, minorKernelLower r r' (√2 * η a) (√2 * ξ b) =
      (√2)⁻¹ * √(r'.factorial : ℝ) * K r' (η a) r (ξ b) * (√(r.factorial : ℝ))⁻¹)
    (h22 : ∀ a b, gueKernel r' (√2 * η a) (√2 * η b) =
      (√2)⁻¹ * √(r'.factorial : ℝ) * K r' (η a) r' (η b) * (√(r'.factorial : ℝ))⁻¹) :
    minorBlockKernel r r' (√2 • ξ) (√2 • η) =
      Matrix.of fun i j => (√2)⁻¹ * gaugeVec r r' i *
        jnCorrelationMatrix K r r' ξ η i j * (gaugeVec r r' j)⁻¹ := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;>
    simp only [minorBlockKernel, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, jnCorrelationMatrix,
      jnPoints, Sum.elim_inl, Sum.elim_inr, gaugeVec, Pi.smul_apply, smul_eq_mul]
  · exact h11 a b
  · exact h12 a b
  · exact h21 a b
  · exact h22 a b

theorem det_minorBlockKernel_scaled_of (K : ℕ → ℝ → ℕ → ℝ → ℝ) {r r' k l : ℕ}
    (ξ : Fin k → ℝ) (η : Fin l → ℝ)
    (h11 : ∀ a b, gueKernel r (√2 * ξ a) (√2 * ξ b) =
      (√2)⁻¹ * √(r.factorial : ℝ) * K r (ξ a) r (ξ b) * (√(r.factorial : ℝ))⁻¹)
    (h12 : ∀ a b, minorKernelUpper r r' (√2 * ξ a) (√2 * η b) =
      (√2)⁻¹ * √(r.factorial : ℝ) * K r (ξ a) r' (η b) * (√(r'.factorial : ℝ))⁻¹)
    (h21 : ∀ a b, minorKernelLower r r' (√2 * η a) (√2 * ξ b) =
      (√2)⁻¹ * √(r'.factorial : ℝ) * K r' (η a) r (ξ b) * (√(r.factorial : ℝ))⁻¹)
    (h22 : ∀ a b, gueKernel r' (√2 * η a) (√2 * η b) =
      (√2)⁻¹ * √(r'.factorial : ℝ) * K r' (η a) r' (η b) * (√(r'.factorial : ℝ))⁻¹) :
    (minorBlockKernel r r' (√2 • ξ) (√2 • η)).det =
      ((√2)⁻¹) ^ (k + l) * (jnCorrelationMatrix K r r' ξ η).det := by
  rw [minorBlockKernel_scaled_eq_of K ξ η h11 h12 h21 h22,
    det_gauge _ _ _ (gaugeVec_ne_zero r r'), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Definition 1.2 (corrected) + Lemma 5.6: the determinant identity off the coincidence set. -/
theorem det_minorBlockKernel_scaled (h56 : JNLemma56) {r r' : ℕ} (hrr : r + 2 ≤ r') {k l : ℕ}
    (ξ : Fin k → ℝ) (η : Fin l → ℝ) (hne : ∀ a b, η a ≠ ξ b) :
    (minorBlockKernel r r' (√2 • ξ) (√2 • η)).det =
      ((√2)⁻¹) ^ (k + l) * (jnCorrelationMatrix jnKernel r r' ξ η).det :=
  det_minorBlockKernel_scaled_of jnKernel ξ η (fun _ _ => gueKernel_scaled r _ _)
    (fun _ _ => minorKernelUpper_scaled (by omega) _ _)
    (fun a b => minorKernelLower_scaled h56 hrr (hne a b)) (fun _ _ => gueKernel_scaled r' _ _)

/-- The series form (5.6)/(5.7): the determinant identity holds everywhere (no Lemma 5.6). -/
theorem det_minorBlockKernel_scaled_series {r r' : ℕ} (hrr : r + 2 ≤ r') {k l : ℕ}
    (ξ : Fin k → ℝ) (η : Fin l → ℝ) :
    (minorBlockKernel r r' (√2 • ξ) (√2 • η)).det =
      ((√2)⁻¹) ^ (k + l) * (jnCorrelationMatrix jnKernelSeries r r' ξ η).det :=
  det_minorBlockKernel_scaled_of jnKernelSeries ξ η
    (fun _ _ => by rw [jnKernelSeries_of_le le_rfl]; exact gueKernel_scaled r _ _)
    (fun _ _ => by rw [jnKernelSeries_of_le (by omega)]; exact minorKernelUpper_scaled (by omega) _ _)
    (fun _ _ => minorKernelLower_scaled_of (jnKernelSeries_lower hrr _ _))
    (fun _ _ => by rw [jnKernelSeries_of_le le_rfl]; exact gueKernel_scaled r' _ _)

/-! ## The coincidence set is null -/

theorem ae_no_coincidence (k l : ℕ) :
    ∀ᵐ q ∂(volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))), ∀ a b, q.2 a ≠ q.1 b := by
  have : (volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h : ∀ (a : Fin l) (b : Fin k),
      ∀ᵐ q ∂(volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))), q.2 a ≠ q.1 b := by
    intro a b
    let L : ((Fin k → ℝ) × (Fin l → ℝ)) →ₗ[ℝ] ℝ :=
      ((LinearMap.proj a : (Fin l → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ (Fin k → ℝ) (Fin l → ℝ)) -
        ((LinearMap.proj b : (Fin k → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ (Fin k → ℝ) (Fin l → ℝ))
    have hL : ∀ q, L q = q.2 a - q.1 b := fun q => rfl
    have hne : LinearMap.ker L ≠ ⊤ := by
      intro htop
      have : L (0, Pi.single a 1) = 0 := by
        rw [← LinearMap.mem_ker, htop]; exact Submodule.mem_top
      rw [hL] at this
      simp at this
    have h0 := Measure.addHaar_submodule volume (LinearMap.ker L) hne
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with q hq
    intro heq
    apply hq
    rw [SetLike.mem_coe, LinearMap.mem_ker, hL, heq, sub_self]
  rw [ae_all_iff]
  intro a
  rw [ae_all_iff]
  exact h a

/-! ## The reductions -/

/-- **Generic reduction.** Theorem 1.3 with any kernel `K` whose rescaled, gauge-transformed
correlation determinants agree a.e. with the paper's block determinants (for gaps `≥ 2`) implies
`Literature.JohanssonNordenstamGUEMinors`. -/
theorem johanssonNordenstamGUEMinors_of_kernel (K : ℕ → ℝ → ℕ → ℝ → ℝ)
    (h13 : JNTheorem13With K)
    (hK : ∀ r r' : ℕ, 1 ≤ r → r + 2 ≤ r' → ∀ k l : ℕ,
      ∀ᵐ q ∂(volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))),
        (minorBlockKernel r r' (√2 • q.1) (√2 • q.2)).det =
          ((√2)⁻¹) ^ (k + l) * (jnCorrelationMatrix K r r' q.1 q.2).det) :
    JohanssonNordenstamGUEMinors := by
  intro r r' hr hrr k l f g hf hg hfb hgb ev ev' hev hev' hevc hevf
  refine ⟨fun X Y => summable_minorLower r r' hrr X Y, ?_⟩
  set c : ℝ := (√2)⁻¹ with hc
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  have hsc : √2 * c = 1 := mul_inv_cancel₀ (by positivity)
  set F : (Fin k → ℝ) × (Fin l → ℝ) → ℝ := fun q => f (√2 • q.1) * g (√2 • q.2) with hF
  have hFm : Measurable F := by
    simp only [hF]
    exact (hf.comp (measurable_fst.const_smul (√2 : ℝ))).mul
      (hg.comp (measurable_snd.const_smul (√2 : ℝ)))
  have hFb : IsBoundedFun F := by
    obtain ⟨Cf, hCf⟩ := hfb
    obtain ⟨Cg, hCg⟩ := hgb
    refine ⟨Cf * Cg, fun q => ?_⟩
    simp only [hF, abs_mul]
    exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) ((abs_nonneg _).trans (hCf 0))
  have hμ : ∀ w, IsEigenvalueVector (corner r (by omega) (jnGUEMatrix w)) (c • ev w) := by
    intro w
    rw [jnGUEMatrix_eq_smul, corner_smul]
    exact isEigenvalueVector_smul (hevc w) hc0
  have hν : ∀ w, IsEigenvalueVector (corner r' le_rfl (jnGUEMatrix w)) (c • ev' w) := by
    intro w
    rw [corner_self, jnGUEMatrix_eq_smul]
    exact isEigenvalueVector_smul (hevf w) hc0
  have key := h13 r' r r' hr (by omega) le_rfl k l F hFm hFb (fun w => c • ev w)
    (fun w => c • ev' w) (hev.const_smul c) (hev'.const_smul c) hμ hν
  beta_reduce at key
  have hL : ∀ w, (∑ ι : Fin k ↪ Fin r, ∑ κ : Fin l ↪ Fin r',
      F (fun a => (c • ev w) (ι a), fun b => (c • ev' w) (κ b))) =
        ∑ ι : Fin k ↪ Fin r, ∑ κ : Fin l ↪ Fin r',
          f (fun a => ev w (ι a)) * g (fun b => ev' w (κ b)) := by
    intro w
    refine sum_congr rfl fun ι _ => sum_congr rfl fun κ _ => ?_
    have e1 : (√2 • fun a => (c • ev w) (ι a)) = fun a => ev w (ι a) := by
      funext a; simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, hsc, one_mul]
    have e2 : (√2 • fun b => (c • ev' w) (κ b)) = fun b => ev' w (κ b) := by
      funext b; simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, hsc, one_mul]
    simp only [hF, e1, e2]
  simp only [hL] at key
  rw [key]
  have : (volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  set G : (Fin k → ℝ) × (Fin l → ℝ) → ℝ :=
    fun p => f p.1 * g p.2 * (minorBlockKernel r r' p.1 p.2).det with hG
  have hae : (fun q => G (√2 • q)) =ᵐ[volume]
      fun q => c ^ (k + l) * (F q * (jnCorrelationMatrix K r r' q.1 q.2).det) := by
    filter_upwards [hK r r' hr hrr k l] with q hq
    simp only [hG, hF, Prod.smul_fst, Prod.smul_snd]
    rw [hq]
    ring
  have hcomp := Measure.integral_comp_smul (volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))) G √2
  rw [integral_congr_ae hae, integral_const_mul, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul] at hcomp
  have hpow : √2 ^ (k + l) * c ^ (k + l) = 1 := by rw [← mul_pow, hsc, one_pow]
  have hG' : ∫ p, G p = √2 ^ (k + l) *
      (c ^ (k + l) * ∫ q, F q * (jnCorrelationMatrix K r r' q.1 q.2).det) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hG', ← mul_assoc, hpow, one_mul]

/-- **Audit of `Literature.JohanssonNordenstamGUEMinors`, preferred form.** The project's
statement follows from Theorem 1.3 of Johansson–Nordenstam (EJP 11 (2006) no. 50) with the kernel
in the form (5.6)/(5.7), which the Erratum (EJP 12 (2007) no. 37) states are the correct
expressions of `K^{GUE}`. No misprint correction and no Lemma 5.6 are needed: for gaps `≥ 2` the
limit of the partial sums of (5.7) is the absolutely convergent `tsum` (`jnKernelSeries_lower`,
via `summable_lowerTerm`). The summability conjunct is proved outright (`summable_minorLower`). -/
theorem johanssonNordenstamGUEMinors_of_JNSeries (h : JNTheorem13Series) :
    JohanssonNordenstamGUEMinors :=
  johanssonNordenstamGUEMinors_of_kernel jnKernelSeries h fun _ _ _ hrr _ _ =>
    Eventually.of_forall fun q => det_minorBlockKernel_scaled_series hrr q.1 q.2

/-- **Audit of `Literature.JohanssonNordenstamGUEMinors`, closed-form version.** The project's
statement follows from Theorem 1.3 with the kernel of v2 Definition 1.2 = Erratum Definition 1.1
(misprint corrected, `JNTheorem13`) and v2 Lemma 5.6 = Erratum Lemma 1.2 (`JNLemma56`). -/
theorem johanssonNordenstamGUEMinors_of_JN (h13 : JNTheorem13) (h56 : JNLemma56) :
    JohanssonNordenstamGUEMinors :=
  johanssonNordenstamGUEMinors_of_kernel jnKernel h13 fun _ _ _ hrr k l => by
    filter_upwards [ae_no_coincidence k l] with q hq
    exact det_minorBlockKernel_scaled h56 hrr q.1 q.2 hq

/-! ## Cross-check: the two cited forms of Theorem 1.3 -/

/-- Theorem 1.3 transfers between kernels whose two-level correlation determinants agree a.e. -/
theorem JNTheorem13With.of_ae_det_eq {K K' : ℕ → ℝ → ℕ → ℝ → ℝ} (h : JNTheorem13With K)
    (hK : ∀ r s : ℕ, r < s → ∀ k l : ℕ, ∀ᵐ q ∂(volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))),
      (jnCorrelationMatrix K r s q.1 q.2).det = (jnCorrelationMatrix K' r s q.1 q.2).det) :
    JNTheorem13With K' := by
  intro M r s hr hrs hsM k l F hFm hFb μ ν hμm hνm hμ hν
  rw [h M r s hr hrs hsM k l F hFm hFb μ ν hμm hνm hμ hν]
  refine integral_congr_ae ?_
  filter_upwards [hK r s hrs k l] with q hq
  rw [hq]

/-- **Cross-check** (all gaps `s − r ≥ 1`, off the null set `{∃ a b, η_a = ξ_b}`): Theorem 1.3 with
the corrected Definition 1.2, together with Lemma 5.6, implies Theorem 1.3 in the series form
(5.6)/(5.7). -/
theorem jnTheorem13Series_of_JN (h13 : JNTheorem13) (h56 : JNLemma56) : JNTheorem13Series :=
  JNTheorem13With.of_ae_det_eq h13 fun r s hrs k l => by
    filter_upwards [ae_no_coincidence k l] with q hq
    congr 1
    ext i j
    rcases i with a | a <;> rcases j with b | b <;>
      simp only [jnCorrelationMatrix, jnPoints, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply]
    · rw [jnKernelSeries_of_le le_rfl]
    · rw [jnKernelSeries_of_le hrs.le]
    · rw [jnKernelSeries_eq_jnKernel h56 hrs (hq a b)]
    · rw [jnKernelSeries_of_le le_rfl]

/-! ## Axiom check -/

#print axioms jnKernel_lower
#print axioms jnKernelSeries_lower
#print axioms jnKernelSeries_eq_jnKernel
#print axioms summable_minorLower
#print axioms johanssonNordenstamGUEMinors_of_JNSeries
#print axioms johanssonNordenstamGUEMinors_of_JN
#print axioms jnTheorem13Series_of_JN

end MellinAveraging.Audit

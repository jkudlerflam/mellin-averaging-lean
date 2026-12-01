import Mathlib
import MellinAveraging.MatrixAnalysis.Duhamel
import MellinAveraging.MatrixAnalysis.EnergyBound
import MellinAveraging.PlateauLindeberg.Spectral

/-!
# Thermal traces at complex temperature: bounds with no factor of the matrix size

(M4)–(M6) of `notes/plateau_lindeberg/PROOF.md`, with `Z_t(H) = ztr t s H`,
`F_t(H) = sff t s H`, `T_b(H) = ttr b s H`, `E(V) = ZeroMode.entrySum V`:

* `norm_trace_mul_mul_le` (M4): `|Tr(P V Q)| ≤ E(V) a b` if `‖P y‖ ≤ a‖y‖`, `‖Q y‖ ≤ b‖y‖`
  (`Tr(PVQ) = Σ_{ab} V_ab (QP)_ba`, `|(QP)_ba| ≤ ‖QP e_a‖ ≤ ab`). No factor `n`.
* `norm_ztr_le_ttr`: `|Z_t(H)| ≤ T_{Re t}(H)`; `norm_sff_le`: `|F_t(H)| ≤ T_{Re t}(H)²`.
* `norm_ztr_add_smul_sub_le` (M5): `|Z_t(H + wV) - Z_t(H)| ≤ x e^x T_{Re t}(H)`,
  `x = |t||w|K`, for Hermitian `H`, arbitrary `V` with `E(V) ≤ K` and `w ∈ ℂ` (so `H + wV` is in
  general not normal). Duhamel (M1) + energy estimate (M2) + numerical range (M3) + (M4).
* `norm_sff_add_smul_sub_le` (M6): `|F_t(H + wV) - F_t(H)| ≤ 3 e^{4x} T_{Re t}(H)²`.
* `differentiable_sff_line`, `continuous_ztr`, `continuous_sff`, `continuous_ttr`.
* `ttr_le_exp_mul_ttr_add`, `ttr_le_card_mul_exp`: Weyl's inequality for thermal traces.
-/

open scoped InnerProductSpace ComplexConjugate
open Matrix Finset

noncomputable section

namespace MellinAveraging.MatrixAnalysis

variable {n : ℕ}

/-- Entries of `M` are bounded by the action of `M` on unit vectors. -/
theorem norm_apply_le_of_bound {M : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}
    (hM : ∀ y : EuclideanSpace ℂ (Fin n), ‖toEuclideanLin M y‖ ≤ c * ‖y‖) (i j : Fin n) :
    ‖M i j‖ ≤ c := by
  have h1 : M i j = (toEuclideanLin M (EuclideanSpace.single j 1)) i := by
    simp [toLpLin_apply]
  rw [h1]
  refine (PiLp.norm_apply_le _ i).trans ((hM _).trans (le_of_eq ?_))
  rw [(EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin n)).1 j, mul_one]

/-- **(M4) Sparse trace bound**: `|Tr(P V Q)| ≤ E(V) a b` when `‖P y‖ ≤ a ‖y‖` and
`‖Q y‖ ≤ b ‖y‖` for all `y`. No factor of the matrix size appears. -/
theorem norm_trace_mul_mul_le {P V Q : Matrix (Fin n) (Fin n) ℂ} {a b : ℝ} (hb : 0 ≤ b)
    (hP : ∀ y : EuclideanSpace ℂ (Fin n), ‖toEuclideanLin P y‖ ≤ a * ‖y‖)
    (hQ : ∀ y : EuclideanSpace ℂ (Fin n), ‖toEuclideanLin Q y‖ ≤ b * ‖y‖) :
    ‖trace (P * V * Q)‖ ≤ ZeroMode.entrySum V * (a * b) := by
  have hQP : ∀ y : EuclideanSpace ℂ (Fin n), ‖toEuclideanLin (Q * P) y‖ ≤ (a * b) * ‖y‖ := by
    intro y
    rw [toLpLin_mul_same, LinearMap.comp_apply]
    calc _ ≤ b * ‖toEuclideanLin P y‖ := hQ _
      _ ≤ b * (a * ‖y‖) := mul_le_mul_of_nonneg_left (hP y) hb
      _ = a * b * ‖y‖ := by ring
  have hentry := norm_apply_le_of_bound hQP
  rw [trace_mul_cycle]
  have hdiag : ∀ i, (Q * P * V) i i = ∑ j, (Q * P) i j * V j i := fun i => Matrix.mul_apply
  simp only [trace, diag_apply, hdiag]
  calc ‖∑ i, ∑ j, (Q * P) i j * V j i‖ ≤ ∑ i, ∑ j, ‖(Q * P) i j * V j i‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, (a * b) * ‖V j i‖ := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hentry i j) (norm_nonneg _)
    _ = ZeroMode.entrySum V * (a * b) := by
        rw [ZeroMode.entrySum, sum_comm, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun i _ => mul_comm _ _

/-- `x e^x (2 + x e^x) ≤ 3 e^{4x}` for `x ≥ 0`. -/
theorem mul_exp_mul_two_add_le {x : ℝ} (hx : 0 ≤ x) :
    x * Real.exp x * (2 + x * Real.exp x) ≤ 3 * Real.exp (4 * x) := by
  have hex : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have he0 : 0 ≤ Real.exp x := (Real.exp_pos x).le
  have hδ : x * Real.exp x ≤ Real.exp (2 * x) := by
    rw [show 2 * x = x + x by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hex he0
  have hδ0 : 0 ≤ x * Real.exp x := mul_nonneg hx he0
  have h2 : Real.exp (2 * x) ≤ Real.exp (4 * x) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (2 * x) * Real.exp (2 * x) = Real.exp (4 * x) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith

/-- Sums over the eigenvalues can be taken over the sorted eigenvalues. -/
theorem sum_eigenvalues_eq_sum_eigenvalues₀ {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℝ) : ∑ i, f (hH.eigenvalues i) = ∑ k, f (hH.eigenvalues₀ k) :=
  Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun k => f (hH.eigenvalues₀ k))

theorem entrySum_neg (V : Matrix (Fin n) (Fin n) ℂ) :
    ZeroMode.entrySum (-V) = ZeroMode.entrySum V := by
  unfold ZeroMode.entrySum
  simp only [Matrix.neg_apply, norm_neg]

end MellinAveraging.MatrixAnalysis

namespace MellinAveraging.PlateauLindeberg

open MellinAveraging.MatrixAnalysis

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- `|Z_t(H)| ≤ T_{Re t}(H)` for Hermitian `H` (`|e^z| = e^{Re z}` termwise). The hypothesis
`0 ≤ Re t` is not needed. -/
theorem norm_ztr_le_ttr {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {t : ℂ}
    (ht : 0 ≤ t.re) (s : ℝ) :
    ‖ztr t s H‖ ≤ ttr t.re s H := by
  rw [ztr_eq_sum_eigenvalues hH, ttr_eq_sum hH]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
  rw [Complex.norm_exp, Complex.re_mul_ofReal]

/-- `|F_t(H)| ≤ T_{Re t}(H)²` for Hermitian `H`. -/
theorem norm_sff_le {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {t : ℂ}
    (ht : 0 ≤ t.re) (s : ℝ) :
    ‖sff t s H‖ ≤ ttr t.re s H ^ 2 := by
  have h1 := norm_ztr_le_ttr hH ht s
  have h2 := norm_ztr_le_ttr hH (t := conj t) (by rwa [Complex.conj_re]) s
  rw [Complex.conj_re] at h2
  rw [sff, norm_mul, sq]
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

/-- Every single Boltzmann weight is at most the thermal trace. -/
theorem exp_le_ttr {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (b s : ℝ) (k : Fin n) :
    Real.exp (b * (hH.eigenvalues k - s)) ≤ ttr b s H := by
  rw [ttr_eq_sum hH]
  exact single_le_sum (f := fun k => Real.exp (b * (hH.eigenvalues k - s)))
    (fun k _ => (Real.exp_pos _).le) (mem_univ k)

/-- **(M5) Difference bound** for one thermal trace: for Hermitian `H`, arbitrary `V` with
`E(V) ≤ K` and complex `w`, `|Z_t(H + wV) - Z_t(H)| ≤ |t||w|K e^{|t||w|K} T_{Re t}(H)`. -/
theorem norm_ztr_add_smul_sub_le {H V : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {K : ℝ}
    (hV : ZeroMode.entrySum V ≤ K) {t : ℂ} (ht : 0 ≤ t.re) (s : ℝ) (w : ℂ) :
    ‖ztr t s (H + w • V) - ztr t s H‖ ≤
      ‖t‖ * ‖w‖ * K * Real.exp (‖t‖ * ‖w‖ * K) * ttr t.re s H := by
  have hK : 0 ≤ K := (ZeroMode.entrySum_nonneg V).trans hV
  have hT := ttr_nonneg hH t.re s
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp only [ztr, trace_fin_zero, sub_self, norm_zero]
    positivity
  set k0 : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; exact hn⟩ with hk0
  set Λ := hH.eigenvalues₀ k0 with hΛdef
  have hΛ := re_inner_toEuclideanLin_le_eigenvalues₀ hH k0 rfl
  have hΛT : Real.exp (t.re * (Λ - s)) ≤ ttr t.re s H := by
    obtain ⟨i, hi⟩ := exists_eigenvalues_eq_eigenvalues₀ hH k0
    rw [hΛdef, ← hi]
    exact exp_le_ttr hH _ _ i
  set X := t • (H - (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) with hX
  set Y := X + (t * w) • V with hY
  have hYeq : t • (H + w • V - (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = Y := by
    rw [hY, hX, smul_sub, smul_add, smul_sub, smul_smul]
    abel
  have hYX : Y - X = (t * w) • V := by rw [hY]; abel
  have hμX : ∀ x : EuclideanSpace ℂ (Fin n),
      RCLike.re ⟪x, toEuclideanLin X x⟫_ℂ ≤ t.re * (Λ - s) * ‖x‖ ^ 2 := by
    intro x
    have := re_inner_smul_sub_add_le hH hΛ ht s 0 (V := V) x
    rwa [zero_smul, add_zero, norm_zero, zero_mul, add_zero] at this
  have hμY : ∀ x : EuclideanSpace ℂ (Fin n), RCLike.re ⟪x, toEuclideanLin Y x⟫_ℂ ≤
      (t.re * (Λ - s) + ‖t * w‖ * ZeroMode.entrySum V) * ‖x‖ ^ 2 :=
    re_inner_smul_sub_add_le hH hΛ ht s (t * w)
  have hE : ZeroMode.entrySum ((t * w) • V) ≤ ‖t‖ * ‖w‖ * K := by
    rw [entrySum_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left hV (by positivity)
  have hD : ‖t * w‖ * ZeroMode.entrySum V ≤ ‖t‖ * ‖w‖ * K := by
    rw [← entrySum_smul]; exact hE
  have hD0 : 0 ≤ ‖t * w‖ * ZeroMode.entrySum V :=
    mul_nonneg (norm_nonneg _) (ZeroMode.entrySum_nonneg V)
  have hC : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖trace (NormedSpace.exp ((1 - r) • X) * (Y - X) * NormedSpace.exp (r • Y))‖ ≤
        ‖t‖ * ‖w‖ * K * Real.exp (‖t‖ * ‖w‖ * K) * ttr t.re s H := by
    intro r hr
    have hP := norm_toEuclideanLin_exp_smul_le hμX (r := 1 - r) (by linarith [hr.2])
    have hQ := norm_toEuclideanLin_exp_smul_le hμY hr.1
    rw [hYX]
    refine (norm_trace_mul_mul_le (Real.exp_pos _).le hP hQ).trans ?_
    have hexp : Real.exp ((1 - r) * (t.re * (Λ - s))) *
        Real.exp (r * (t.re * (Λ - s) + ‖t * w‖ * ZeroMode.entrySum V)) ≤
          Real.exp (‖t‖ * ‖w‖ * K) * ttr t.re s H := by
      rw [← Real.exp_add]
      have h1 : (1 - r) * (t.re * (Λ - s)) +
          r * (t.re * (Λ - s) + ‖t * w‖ * ZeroMode.entrySum V) ≤
            ‖t‖ * ‖w‖ * K + t.re * (Λ - s) := by
        have : r * (‖t * w‖ * ZeroMode.entrySum V) ≤ ‖t * w‖ * ZeroMode.entrySum V := by
          nlinarith [hr.2]
        nlinarith
      calc _ ≤ Real.exp (‖t‖ * ‖w‖ * K + t.re * (Λ - s)) := Real.exp_le_exp.2 h1
        _ = Real.exp (‖t‖ * ‖w‖ * K) * Real.exp (t.re * (Λ - s)) := Real.exp_add _ _
        _ ≤ Real.exp (‖t‖ * ‖w‖ * K) * ttr t.re s H :=
            mul_le_mul_of_nonneg_left hΛT (Real.exp_pos _).le
    calc _ ≤ (‖t‖ * ‖w‖ * K) * (Real.exp (‖t‖ * ‖w‖ * K) * ttr t.re s H) :=
          mul_le_mul hE hexp (by positivity) (by positivity)
      _ = _ := by ring
  have hztr : ztr t s (H + w • V) - ztr t s H =
      trace (NormedSpace.exp Y) - trace (NormedSpace.exp X) := by
    unfold ztr
    rw [hYeq]
  rw [hztr]
  open scoped Matrix.Norms.Operator in (
  let Lt : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  exact norm_map_exp_sub_le Lt X Y hC)

/-- **(M6) Two-point difference bound**: for Hermitian `H`, arbitrary `V` with `E(V) ≤ K`,
complex `w` and `Re t ≥ 0`,
`|F_t(H + wV) - F_t(H)| ≤ 3 e^{4|t||w|K} T_{Re t}(H)²`. No factor of the matrix size. -/
theorem norm_sff_add_smul_sub_le {H V : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {K : ℝ}
    (hV : ZeroMode.entrySum V ≤ K) {t : ℂ} (ht : 0 ≤ t.re) (s : ℝ) (w : ℂ) :
    ‖sff t s (H + w • V) - sff t s H‖ ≤
      3 * Real.exp (4 * (‖t‖ * ‖w‖ * K)) * ttr t.re s H ^ 2 := by
  have hK : 0 ≤ K := (ZeroMode.entrySum_nonneg V).trans hV
  set x := ‖t‖ * ‖w‖ * K with hx
  have hx0 : 0 ≤ x := by positivity
  set δ := x * Real.exp x with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg hx0 (Real.exp_pos x).le
  set T := ttr t.re s H with hTdef
  have hT : 0 ≤ T := ttr_nonneg hH t.re s
  have htc : 0 ≤ (conj t).re := by rwa [Complex.conj_re]
  -- the four ingredients
  have h1 : ‖ztr t s (H + w • V) - ztr t s H‖ ≤ δ * T := by
    have := norm_ztr_add_smul_sub_le hH hV ht s w
    rw [hδ, hx, hTdef]
    linarith
  have h2 : ‖ztr (conj t) s (H + w • V) - ztr (conj t) s H‖ ≤ δ * T := by
    have := norm_ztr_add_smul_sub_le hH hV htc s w
    rw [Complex.norm_conj, Complex.conj_re] at this
    rw [hδ, hx, hTdef]
    linarith
  have h3 : ‖ztr t s H‖ ≤ T := norm_ztr_le_ttr hH ht s
  have h4 : ‖ztr (conj t) s (H + w • V)‖ ≤ T + δ * T := by
    have h5 := norm_ztr_le_ttr hH htc s
    rw [Complex.conj_re] at h5
    have := norm_le_insert' (ztr (conj t) s (H + w • V)) (ztr (conj t) s H)
    linarith
  have hsplit : sff t s (H + w • V) - sff t s H =
      (ztr t s (H + w • V) - ztr t s H) * ztr (conj t) s (H + w • V) +
        ztr t s H * (ztr (conj t) s (H + w • V) - ztr (conj t) s H) := by
    unfold sff
    ring
  rw [hsplit]
  calc _ ≤ ‖ztr t s (H + w • V) - ztr t s H‖ * ‖ztr (conj t) s (H + w • V)‖ +
        ‖ztr t s H‖ * ‖ztr (conj t) s (H + w • V) - ztr (conj t) s H‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ (δ * T) * (T + δ * T) + T * (δ * T) := by
        refine add_le_add (mul_le_mul h1 h4 (norm_nonneg _) (by positivity))
          (mul_le_mul h3 h2 (norm_nonneg _) hT)
    _ = δ * (2 + δ) * T ^ 2 := by ring
    _ ≤ 3 * Real.exp (4 * x) * T ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_exp_mul_two_add_le hx0) (sq_nonneg T)

/-! ## Regularity -/

/-- `w ↦ Z_t(H + wV)` is entire. -/
theorem differentiable_ztr_line (t : ℂ) (s : ℝ) (H V : Matrix (Fin n) (Fin n) ℂ) :
    Differentiable ℂ fun w : ℂ => ztr t s (H + w • V) := by
  open scoped Matrix.Norms.Operator in (
  let Lt : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap
  have hexp : Differentiable ℂ
      (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
    fun M => (NormedSpace.exp_analytic (𝕂 := ℂ) M).differentiableAt
  have haff : Differentiable ℂ fun w : ℂ =>
      t • (H + w • V - (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    (((differentiable_const H).add (differentiable_id.smul_const V)).sub_const _).const_smul t
  exact Lt.differentiable.comp (hexp.comp haff))

/-- `w ↦ F_t(H + wV)` is entire (no Hermiticity needed). -/
theorem differentiable_sff_line (t : ℂ) (s : ℝ) (H V : Matrix (Fin n) (Fin n) ℂ) :
    Differentiable ℂ fun w : ℂ => sff t s (H + w • V) :=
  (differentiable_ztr_line t s H V).mul (differentiable_ztr_line (conj t) s H V)

theorem continuous_ztr (t : ℂ) (s : ℝ) : Continuous (ztr (n := n) t s) := by
  open scoped Matrix.Norms.Operator in (
  let Lt : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap
  have hexp : Differentiable ℂ
      (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
    fun M => (NormedSpace.exp_analytic (𝕂 := ℂ) M).differentiableAt
  have haff : Continuous fun H : Matrix (Fin n) (Fin n) ℂ =>
      t • (H - (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    (continuous_id.sub continuous_const).const_smul t
  exact Lt.continuous.comp (hexp.continuous.comp haff))

theorem continuous_sff (t : ℂ) (s : ℝ) : Continuous (sff (n := n) t s) :=
  (continuous_ztr t s).mul (continuous_ztr (conj t) s)

theorem continuous_ttr (b s : ℝ) : Continuous (ttr (n := n) b s) :=
  Complex.continuous_re.comp (continuous_ztr (b : ℂ) s)

/-! ## Weyl's inequality for thermal traces -/

/-- **Weyl for thermal traces**: `T_b(H) ≤ e^{b E(V)} T_b(H + V)` for Hermitian `H`, `V`,
`b ≥ 0`. -/
theorem ttr_le_exp_mul_ttr_add {H V : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    ttr b s H ≤ Real.exp (b * ZeroMode.entrySum V) * ttr b s (H + V) := by
  have hHV : (H + V).IsHermitian := hH.add hV
  rw [ttr_eq_sum hH, ttr_eq_sum hHV,
    sum_eigenvalues_eq_sum_eigenvalues₀ hH (fun x => Real.exp (b * (x - s))),
    sum_eigenvalues_eq_sum_eigenvalues₀ hHV (fun x => Real.exp (b * (x - s))), mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hw := ZeroMode.eigenvalues₀_le_add hH hHV k
  rw [sub_add_cancel_left, entrySum_neg] at hw
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hw hb
  nlinarith

/-- `T_b(H) ≤ n e^{b(E(H) - s)}` for Hermitian `H`, `b ≥ 0` (Weyl against the zero matrix). -/
theorem ttr_le_card_mul_exp {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {b : ℝ}
    (hb : 0 ≤ b) (s : ℝ) :
    ttr b s H ≤ n * Real.exp (b * (ZeroMode.entrySum H - s)) := by
  have h0 : (0 : Matrix (Fin n) (Fin n) ℂ).IsHermitian := isHermitian_zero
  have hz : ∀ k, h0.eigenvalues₀ k = 0 := by
    intro k
    have h1 : h0.eigenvalues = 0 := (Matrix.IsHermitian.eigenvalues_eq_zero_iff h0).2 rfl
    obtain ⟨i, hi⟩ := exists_eigenvalues_eq_eigenvalues₀ h0 k
    rw [← hi, h1, Pi.zero_apply]
  rw [ttr_eq_sum hH, sum_eigenvalues_eq_sum_eigenvalues₀ hH (fun x => Real.exp (b * (x - s)))]
  calc ∑ k, Real.exp (b * (hH.eigenvalues₀ k - s))
      ≤ ∑ _k : Fin (Fintype.card (Fin n)), Real.exp (b * (ZeroMode.entrySum H - s)) := by
        refine sum_le_sum fun k _ => Real.exp_le_exp.2 ?_
        have hw := ZeroMode.eigenvalues₀_le_add hH h0 k
        rw [hz, sub_zero, zero_add] at hw
        exact mul_le_mul_of_nonneg_left (by linarith) hb
    _ = n * Real.exp (b * (ZeroMode.entrySum H - s)) := by
        rw [sum_const, card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]

end MellinAveraging.PlateauLindeberg

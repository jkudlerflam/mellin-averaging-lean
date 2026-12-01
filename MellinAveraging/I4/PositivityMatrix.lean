import Mathlib
import MellinAveraging.I4.PositivityPoly
import MellinAveraging.I4.DiagPositivity
import MellinAveraging.I4.GaussMatrix

/-!
# Nonnegative Gaussian Taylor coefficients for matrix noise with nonnegative directions

Setting (`notes/I4/PROOF.md` §F1(b), §G): `A` real with nonpositive off-diagonal entries, slot
directions `P_i ≥ 0` entrywise, a linear Gaussian field `a = M g` on the slots, noise matrices
`B_l = Σ_i M(i,l) P_i` (`slotB`), so that `Σ_l g_l B_l = Σ_i a_i P_i`, temperatures `t_a ≥ 0`, and
`Z(v) = gaussMatZ A (slotB P M) t v = E_g Π_a Tr e^{-t_a(A + v Σ_i a_i P_i)}`.

For real `s`, with `ξ = -a = (-M) g` and `c = Σ_j |A_jj|`,
`-t(A + s Σ_i a_i P_i) = -tc + Y(s, ξ)`, `Y(s, ξ) = t(c - A) + t s Σ_i ξ_i P_i`, whose entries are
polynomials in `(s, ξ)` with nonnegative coefficients (`Ymat_posPoly`). Hence the truncated thermal
product `truncZ` (exponential series cut at order `m`) is such a polynomial (`truncZ_posPoly`), its
Gaussian average is `Σ_τ c_τ s^{a_τ} matchSum (cov M) w_τ`, a polynomial in `s` with nonnegative
coefficients when `cov M ≥ 0` entrywise, and so are its forward differences. Dominated convergence
in `m` (`tendsto_integral_truncZ`) and `taylorCoeff_nonneg_of_fdiff` give:

* **`taylorCoeff_gaussMatZ_slot_nonneg`**: if `cov M ≥ 0` entrywise, every Taylor coefficient of
  `Z` is a nonnegative real.
* **`norm_taylorCoeff_gaussMatZ_slot_le`**: if `|cov M₁| ≤ cov M₂` entrywise, then
  `|taylorCoeff Z₁ k| ≤ taylorCoeff Z₂ k` (applied to `Z₂ ± Z₁`, whose Wick sums are
  `matchSum (cov M₂) ± matchSum (cov M₁) ≥ 0`).
-/

open MeasureTheory Finset Matrix NormedSpace Filter Topology
open MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag
open MellinAveraging.PrimeNoise (taylorCoeff)

namespace MellinAveraging.I4

noncomputable section

variable {N : ℕ} {ι : Type*} [Fintype ι]

local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

/-! ### Slot noise -/

/-- The noise matrices of the slot directions `P_i` and the field `a = M g`:
`B_l = Σ_i M(i,l) P_i`. -/
def slotB {Λ : Type*} (P : ι → Mat) (M : ι → Λ → ℝ) (l : Λ) : Mat := ∑ i, M i l • P i

lemma noiseMat_slotB {Λ : Type*} [Fintype Λ] (P : ι → Mat) (M : ι → Λ → ℝ) (g : Λ → ℝ) :
    noiseMat (slotB P M) g = ∑ i, linField M g i • P i := by
  simp only [noiseMat, slotB, linField, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

omit [Fintype ι] in
lemma cov_neg {Λ : Type*} [Fintype Λ] (M : ι → Λ → ℝ) : cov (-M) = cov M := by
  funext i j
  simp [cov]

/-! ### The shifted generator -/

/-- The diagonal shift `c = Σ_j |A_jj|`. -/
def shiftC (A : Mat) : ℝ := ∑ j, |A j j|

lemma shiftC_nonneg (A : Mat) : 0 ≤ shiftC A := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma shift_sub_nonneg {A : Mat} (hA : ∀ j k, j ≠ k → A j k ≤ 0) (j k : Fin N) :
    0 ≤ (shiftC A • (1 : Mat) - A) j k := by
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    have h1 : |A j j| ≤ shiftC A := Finset.single_le_sum (f := fun j => |A j j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := le_abs_self (A j j)
    linarith
  · have := hA j k h
    linarith

/-- `Y(s, ξ) = t(c - A) + t s Σ_i ξ_i P_i`. -/
def Ymat (A : Mat) (P : ι → Mat) (t s : ℝ) (ξ : ι → ℝ) : Mat :=
  t • (shiftC A • (1 : Mat) - A) + (t * s) • ∑ i, ξ i • P i

lemma Ymat_posPoly {A : Mat} (hA : ∀ j k, j ≠ k → A j k ≤ 0) {P : ι → Mat}
    (hP : ∀ i j k, 0 ≤ P i j k) {t : ℝ} (ht : 0 ≤ t) (j k : Fin N) :
    IsPosPoly (fun s ξ => Ymat A P t s ξ j k) := by
  refine ((IsPosPoly.const (mul_nonneg ht (shift_sub_nonneg hA j k))).add
    (IsPosPoly.sum Finset.univ fun i _ =>
      (IsPosPoly.svar.mul (IsPosPoly.var i)).const_mul (mul_nonneg ht (hP i j k)))).congr
    fun s ξ => ?_
  simp only [Ymat, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `-t(A - s Σ_i ξ_i P_i) = -tc + Y(s, ξ)`. -/
lemma neg_smul_eq_shift (A : Mat) (P : ι → Mat) (t s : ℝ) (ξ : ι → ℝ) :
    (-t) • (A - s • ∑ i, ξ i • P i) = (-(t * shiftC A)) • (1 : Mat) + Ymat A P t s ξ := by
  ext j k
  simp only [Ymat, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-! ### Truncated exponential series -/

/-- The truncated trace `Σ_j Σ_{q<m} (Y^q)_{jj}/q!`. -/
def truncTr (Y : Mat) (m : ℕ) : ℝ := ∑ j, ∑ q ∈ range m, ((q.factorial : ℝ))⁻¹ * (Y ^ q) j j

omit [Fintype ι] in
lemma pow_posPoly {Y : ℝ → (ι → ℝ) → Mat} (hY : ∀ j k, IsPosPoly fun s ξ => Y s ξ j k)
    (q : ℕ) : ∀ j k : Fin N, IsPosPoly fun s ξ => (Y s ξ ^ q) j k := by
  induction q with
  | zero =>
    intro j k
    refine (IsPosPoly.const (c := (1 : Mat) j k) ?_).congr fun s ξ => by rw [pow_zero]
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  | succ q ih =>
    intro j k
    refine (IsPosPoly.sum Finset.univ fun l _ => (ih j l).mul (hY l k)).congr fun s ξ => ?_
    rw [pow_succ, Matrix.mul_apply]

omit [Fintype ι] in
lemma truncTr_posPoly {Y : ℝ → (ι → ℝ) → Mat} (hY : ∀ j k, IsPosPoly fun s ξ => Y s ξ j k)
    (m : ℕ) : IsPosPoly fun s ξ => truncTr (Y s ξ) m :=
  IsPosPoly.sum _ fun j _ => IsPosPoly.sum _ fun q _ =>
    (pow_posPoly hY q j j).const_mul (by positivity)

/-- The truncated thermal product `Π_a e^{-t_a c} Σ_j Σ_{q<m} (Y_a^q)_{jj}/q!`. -/
def truncZ {n : ℕ} (A : Mat) (P : ι → Mat) (t : Fin n → ℝ) (m : ℕ) (s : ℝ) (ξ : ι → ℝ) : ℝ :=
  ∏ a, (Real.exp (-(t a * shiftC A)) * truncTr (Ymat A P (t a) s ξ) m)

lemma truncZ_posPoly {n : ℕ} {A : Mat} (hA : ∀ j k, j ≠ k → A j k ≤ 0) {P : ι → Mat}
    (hP : ∀ i j k, 0 ≤ P i j k) {t : Fin n → ℝ} (ht : ∀ a, 0 ≤ t a) (m : ℕ) :
    IsPosPoly (truncZ A P t m) :=
  IsPosPoly.prod _ fun a _ =>
    (truncTr_posPoly (fun j k => Ymat_posPoly hA hP (ht a) j k) m).const_mul (Real.exp_pos _).le

lemma tendsto_truncTr (Y : Mat) : Tendsto (fun m => truncTr Y m) atTop (𝓝 (trace (exp Y))) :=
  tendsto_finsetSum _ fun j _ => (hasSum_exp_apply_real Y j j).tendsto_sum_nat

lemma tendsto_truncZ {n : ℕ} (A : Mat) (P : ι → Mat) (t : Fin n → ℝ) (s : ℝ) (ξ : ι → ℝ) :
    Tendsto (fun m => truncZ A P t m s ξ) atTop
      (𝓝 (∏ a, trace (exp ((-t a) • (A - s • ∑ i, ξ i • P i))))) := by
  have e : ∀ a, trace (exp ((-t a) • (A - s • ∑ i, ξ i • P i))) =
      Real.exp (-(t a * shiftC A)) * trace (exp (Ymat A P (t a) s ξ)) := by
    intro a
    rw [neg_smul_eq_shift, exp_smul_one_add_real, Matrix.trace_smul, smul_eq_mul]
  simp_rw [e]
  exact tendsto_finsetProd _ fun a _ => (tendsto_truncTr _).const_mul _

/-! ### Domination of the truncations -/

/-- The entrywise absolute value. -/
def absMat (Y : Mat) : Mat := Matrix.of fun j k => |Y j k|

lemma abs_pow_apply_le (Y : Mat) : ∀ (q : ℕ) (j k : Fin N),
    |(Y ^ q) j k| ≤ (absMat Y ^ q) j k
  | 0, j, k => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | q + 1, j, k => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    have h1 := abs_pow_apply_le Y q j l
    exact mul_le_mul h1 (le_of_eq (by simp [absMat])) (abs_nonneg _) (le_trans (abs_nonneg _) h1)

lemma abs_truncTr_le (Y : Mat) {r : ℝ} (hr : 0 ≤ r) (hrow : ∀ j, ∑ k, |Y j k| ≤ r) (m : ℕ) :
    |truncTr Y m| ≤ N * Real.exp r := by
  set Y' : Mat := absMat Y with hY'def
  have hY' : ∀ i j, 0 ≤ Y' i j := fun _ _ => by simp [Y', absMat]
  have hdiag : ∀ q j, |(Y ^ q) j j| ≤ r ^ q := fun q j =>
    (abs_pow_apply_le Y q j j).trans ((Finset.single_le_sum (f := fun k => (Y' ^ q) j k)
      (fun k _ => matPow_nonneg hY' q j k) (Finset.mem_univ j)).trans
        (rowSum_pow_le hY' hr (fun j => by simpa [Y', absMat] using hrow j) q j))
  calc |truncTr Y m| ≤ ∑ j, ∑ q ∈ range m, ((q.factorial : ℝ))⁻¹ * |(Y ^ q) j j| := by
        unfold truncTr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_))
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ∑ _j : Fin N, Real.exp r := Finset.sum_le_sum fun j _ => by
        refine (Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (hdiag q j) (by positivity)).trans ?_
        refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg hr m)
        exact Finset.sum_congr rfl fun q _ => by rw [div_eq_inv_mul]
    _ = N * Real.exp r := by simp

lemma rowSum_Ymat_le (A : Mat) (P : ι → Mat) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (ξ : ι → ℝ)
    (j : Fin N) : ∑ k, |Ymat A P t s ξ j k| ≤
      t * (entrySum (shiftC A • (1 : Mat) - A) + |s| * ∑ i, |ξ i| * entrySum (P i)) := by
  set X : Mat := shiftC A • (1 : Mat) - A
  have hent : ∀ k, |Ymat A P t s ξ j k| ≤
      t * |X j k| + t * |s| * ∑ i, |ξ i| * |P i j k| := by
    intro k
    simp only [Ymat, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg ht]) ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ht]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun i _ => abs_mul _ _))) (by positivity)
  calc ∑ k, |Ymat A P t s ξ j k| ≤ ∑ k, (t * |X j k| + t * |s| * ∑ i, |ξ i| * |P i j k|) :=
        Finset.sum_le_sum fun k _ => hent k
    _ = t * ∑ k, |X j k| + t * |s| * ∑ i, |ξ i| * ∑ k, |P i j k| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ t * entrySum X + t * |s| * ∑ i, |ξ i| * entrySum (P i) := by
        gcongr with i
        · exact abs_apply_le_entrySum X j
        · exact abs_apply_le_entrySum (P i) j
    _ = _ := by ring

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The majorant `N^n e^{T(α + |s| Σ_l κ_l |g_l|)}`, `κ_l = Σ_i (entry sum of P_i) |M(i,l)|`. -/
def domZ {n : ℕ} (A : Mat) (P : ι → Mat) (t : Fin n → ℝ) (M : ι → Λ → ℝ) (s : ℝ)
    (g : Λ → ℝ) : ℝ :=
  (N : ℝ) ^ n * Real.exp ((∑ a, t a) * (entrySum (shiftC A • (1 : Mat) - A) +
    |s| * ∑ l, (∑ i, entrySum (P i) * |M i l|) * |g l|))

omit [DecidableEq Λ] in
lemma integrable_domZ {n : ℕ} (A : Mat) (P : ι → Mat) (t : Fin n → ℝ) (M : ι → Λ → ℝ)
    (s : ℝ) : Integrable (domZ A P t M s) (stdGauss Λ) := by
  unfold domZ
  refine Integrable.const_mul ?_ _
  have := (integrable_exp_sum_abs (Λ := Λ)
    fun l => (∑ a, t a) * |s| * ∑ i, entrySum (P i) * |M i l|).const_mul
      (Real.exp ((∑ a, t a) * entrySum (shiftC A • (1 : Mat) - A)))
  refine this.congr (Eventually.of_forall fun g => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq Λ] in
lemma abs_truncZ_le {n : ℕ} (A : Mat) (P : ι → Mat) {t : Fin n → ℝ} (ht : ∀ a, 0 ≤ t a)
    (M : ι → Λ → ℝ) (m : ℕ) (s : ℝ) (g : Λ → ℝ) :
    |truncZ A P t m s (linField M g)| ≤ domZ A P t M s g := by
  set R := entrySum (shiftC A • (1 : Mat) - A) +
    |s| * ∑ l, (∑ i, entrySum (P i) * |M i l|) * |g l| with hR
  have hsum : ∑ i, |linField M g i| * entrySum (P i) ≤
      ∑ l, (∑ i, entrySum (P i) * |M i l|) * |g l| := by
    calc ∑ i, |linField M g i| * entrySum (P i)
        ≤ ∑ i, (∑ l, |M i l| * |g l|) * entrySum (P i) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (entrySum_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun l _ => abs_mul _ _
      _ = ∑ l, (∑ i, entrySum (P i) * |M i l|) * |g l| := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  have hR0 : 0 ≤ R := add_nonneg (entrySum_nonneg _) (mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun l _ => mul_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (entrySum_nonneg _) (abs_nonneg _)) (abs_nonneg _)))
  have hfac : ∀ a, |Real.exp (-(t a * shiftC A)) *
      truncTr (Ymat A P (t a) s (linField M g)) m| ≤ N * Real.exp (t a * R) := by
    intro a
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(t a * shiftC A)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (ht a) (shiftC_nonneg A)))
    have h2 := abs_truncTr_le (Ymat A P (t a) s (linField M g)) (mul_nonneg (ht a) hR0)
      (fun j => (rowSum_Ymat_le A P (ht a) s (linField M g) j).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum
          (abs_nonneg _))) (ht a))) m
    calc Real.exp (-(t a * shiftC A)) * |truncTr (Ymat A P (t a) s (linField M g)) m|
        ≤ 1 * (N * Real.exp (t a * R)) :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = N * Real.exp (t a * R) := one_mul _
  unfold truncZ domZ
  rw [Finset.abs_prod]
  calc ∏ a, |Real.exp (-(t a * shiftC A)) * truncTr (Ymat A P (t a) s (linField M g)) m|
      ≤ ∏ a, ((N : ℝ) * Real.exp (t a * R)) :=
        Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => hfac a
    _ = (N : ℝ) ^ n * Real.exp ((∑ a, t a) * R) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_mul]

omit [DecidableEq Λ] in
/-- **Dominated convergence in the truncation order.** -/
lemma tendsto_integral_truncZ {n : ℕ} {A : Mat} (hA : ∀ j k, j ≠ k → A j k ≤ 0) {P : ι → Mat}
    (hP : ∀ i j k, 0 ≤ P i j k) {t : Fin n → ℝ} (ht : ∀ a, 0 ≤ t a) (M : ι → Λ → ℝ) (s : ℝ) :
    Tendsto (fun m => ∫ g, truncZ A P t m s (linField M g) ∂(stdGauss Λ)) atTop
      (𝓝 (∫ g, ∏ a, trace (exp ((-t a) • (A - s • ∑ i, linField M g i • P i)))
        ∂(stdGauss Λ))) :=
  tendsto_integral_of_dominated_convergence (domZ A P t M s)
    (fun m => (((truncZ_posPoly hA hP ht m).continuous s).comp
      (continuous_linField M)).aestronglyMeasurable)
    (integrable_domZ A P t M s)
    (fun m => Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]
      exact abs_truncZ_le A P ht M m s g)
    (Eventually.of_forall fun g => tendsto_truncZ A P t s (linField M g))

/-! ### Real couplings -/

lemma exp_map_ofReal_apply (X : Mat) (j k : Fin N) :
    exp (X.map (fun x : ℝ => (x : ℂ))) j k = ((exp X j k : ℝ) : ℂ) := by
  have h1 := hasSum_exp_apply_complex (X.map (fun x : ℝ => (x : ℂ))) j k
  have h2 := (Complex.hasSum_ofReal).mpr (hasSum_exp_apply_real X j k)
  refine h1.unique ?_
  convert h2 using 1
  funext q
  have hp : (X.map (fun x : ℝ => (x : ℂ))) ^ q = (X ^ q).map (fun x : ℝ => (x : ℂ)) :=
    (Matrix.map_pow X Complex.ofRealHom q).symm
  rw [hp, Matrix.map_apply]
  push_cast
  rfl

lemma trace_exp_map_ofReal (X : Mat) :
    trace (exp (X.map (fun x : ℝ => (x : ℂ)))) = ((trace (exp X) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, exp_map_ofReal_apply, Complex.ofReal_sum]

omit [DecidableEq Λ] in
/-- For real `s`, `Z(s) = E_g Π_a Tr e^{-t_a(A + s B(g))}` is real. -/
lemma gaussMatZ_ofReal {n : ℕ} (A : Mat) (B : Λ → Mat) (t : Fin n → ℝ) (s : ℝ) :
    gaussMatZ A B t (s : ℂ) =
      ((∫ g, ∏ a, trace (exp ((-t a) • (A + s • noiseMat B g))) ∂(stdGauss Λ) : ℝ) : ℂ) := by
  unfold gaussMatZ
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [matZ]
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  have e : (-(t a : ℂ)) • coupledMat A B g s =
      ((-t a) • (A + s • noiseMat B g)).map (fun x : ℝ => (x : ℂ)) := by
    ext j k
    simp only [coupledMat, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
    push_cast
    ring
  rw [e, trace_exp_map_ofReal]

/-- The real thermal product of the slot model at the real coupling `s`. -/
def slotZre {n : ℕ} (A : Mat) (P : ι → Mat) (t : Fin n → ℝ) (M : ι → Λ → ℝ) (s : ℝ) : ℝ :=
  ∫ g, ∏ a, trace (exp ((-t a) • (A + s • noiseMat (slotB P M) g))) ∂(stdGauss Λ)

lemma gaussMatZ_slot_ofReal {n : ℕ} (A : Mat) (P : ι → Mat) (t : Fin n → ℝ) (M : ι → Λ → ℝ)
    (s : ℝ) : gaussMatZ A (slotB P M) t (s : ℂ) = (slotZre A P t M s : ℂ) :=
  gaussMatZ_ofReal A (slotB P M) t s

/-- `slotZre` is the limit of the Gaussian averages of the truncations at `ξ = (-M) g`. -/
lemma tendsto_slotZre {n : ℕ} {A : Mat} (hA : ∀ j k, j ≠ k → A j k ≤ 0) {P : ι → Mat}
    (hP : ∀ i j k, 0 ≤ P i j k) {t : Fin n → ℝ} (ht : ∀ a, 0 ≤ t a) (M : ι → Λ → ℝ) (s : ℝ) :
    Tendsto (fun m => ∫ g, truncZ A P t m s (linField (-M) g) ∂(stdGauss Λ)) atTop
      (𝓝 (slotZre A P t M s)) := by
  have h := tendsto_integral_truncZ hA hP ht (-M) s
  have e : ∀ g : Λ → ℝ, A - s • ∑ i, linField (-M) g i • P i = A + s • noiseMat (slotB P M) g := by
    intro g
    rw [noiseMat_slotB, linField_neg]
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add]
  simp_rw [e] at h
  exact h

/-- The Gaussian average of the truncation is `Σ_τ c_τ s^{a_τ} matchSum (cov M) w_τ` for one
representation of `truncZ` (independent of `M`). -/
lemma exists_rep_integral_truncZ {n : ℕ} {A : Mat} (hA : ∀ j k, j ≠ k → A j k ≤ 0) {P : ι → Mat}
    (hP : ∀ i j k, 0 ≤ P i j k) {t : Fin n → ℝ} (ht : ∀ a, 0 ≤ t a) (m : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (c : T → ℝ) (e : T → ℕ) (k : T → ℕ)
      (w : (τ : T) → Fin (k τ) → ι), (∀ τ, 0 ≤ c τ) ∧
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (M : ι → Λ → ℝ) (s : ℝ),
        ∫ g, truncZ A P t m s (linField M g) ∂(stdGauss Λ) =
          ∑ τ, c τ * s ^ e τ * matchSum (cov M) (w τ) := by
  obtain ⟨T, hT, c, e, k, w, hc, hrep⟩ := truncZ_posPoly hA hP ht m
  refine ⟨T, hT, c, e, k, w, hc, fun Λ _ _ M s => ?_⟩
  simp_rw [hrep]
  exact integral_posRep c e k w M s

end

end MellinAveraging.I4

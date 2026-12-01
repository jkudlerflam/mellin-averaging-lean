import Mathlib
import MellinAveraging.SAO.EdgeUniversality

/-!
# Uniform integrability of the thermal traces from Gorin–Shkolnikov moment bounds

The paper-owned step closing `tendsto_paper_thermal_GS`: uniform integrability of the thermal
products `∏_a Tr e^{-t_a L^{1/6}(2√L - G_L)}` is derived from the Gorin–Shkolnikov moment
bounds for even powers (`GSEvenMomentBound`, cited), plus two model-specific facts proved here:
the Gershgorin bound for the paper's matrix and Gaussian exponential moments of the diagonal.

## The comparison (per eigenvalue, `x = λ/(2√L)`, `ξ = L^{1/6}(2√L - λ) = 2s(1-x)`, `s = L^{2/3}`)
`exp_le_evenPow`: if `|x| ≤ 2` and `t s ≥ 2`, then
`e^{-tξ} ≤ x^{k₁} + x^{k₂} + e^{-ts}` with even `k₁ = evenFloor(ts)`, `k₂ = evenFloor(4ts)`:
* above the edge (`1 ≤ x ≤ 2`): `x ≥ 2^{x-1}` gives `x^{k₂} ≥ e^{(x-1) k₂ log 2} ≥ e^{2ts(x-1)}`;
* just inside (`1/2 ≤ x ≤ 1`): `x^{k₁} ≥ e^{-k₁(1-x)/x} ≥ e^{-2ts(1-x)}`;
* bulk and lower half (`x < 1/2`): `e^{-tξ} ≤ e^{-ts}`, at most `L e^{-ts}` in total.
Even exponents make every term of `Tr (G/2√L)^k` nonnegative, so eigenvalues near or beyond
`-2√L` never cancel anything (with odd powers or the averaged `½(x^k + x^{k-1})` of GS
Theorem 2.8 they would contribute with either sign; GS Remark 4.21 supplies the even powers).

## Where the comparison with the GS moments alone FAILS, and the fix
For eigenvalues far above the edge (`x ≥ 2`, i.e. `λ ≥ 4√L`) the thermal weight
`e^{2ts(x-1)}` is exponential in `x` while `x^{k}` is only polynomial, so no fixed moment of a
fixed power trace controls it. The fix uses the paper's model: Gershgorin
(`abs_eigenvalues₀_le`) gives `|λ| ≤ max_i |a_i| + 2√L`, so `|x| ≤ 2` on the event
`max_i |a_i| ≤ 2√L`; on its complement the trace is at most `L e^{t L^{1/6} max|a_i|}`, whose
`(q+1)`-th moment on that event is at most `2 L^{q+2} e^{-L/2}` by the Gaussian moment generating
function (`integral_exp_coord`).

## Results
* `thermal_pow_le` — the pointwise moment comparison for one configuration.
* `thermal_moment_bound` — `∃ C, ∀ᶠ L, E Θ_L^{q+1} ≤ C` for every `q`.
* `thermalProd_sq_bound` — `∃ K, ∀ᶠ L, E (∏_a Θ_{t_a,L})² ≤ K`.
* `tendsto_paper_thermal_GS'` — the thermal moments converge, from `GSThermalCoupling` and
  `GSEvenMomentBound` alone (plus measurability of the eigenvalue maps and integrability of
  the limit); no uniform-integrability hypothesis.
-/

open MeasureTheory Filter Finset Real Matrix
open scoped Topology

namespace MellinAveraging.SAO

noncomputable section

/-! ### Even floors and elementary inequalities -/

/-- The largest even integer `≤ ⌊y⌋`, i.e. `2⌊⌊y⌋/2⌋`. -/
def evenFloor (y : ℝ) : ℕ := 2 * (⌊y⌋₊ / 2)

lemma evenFloor_even (y : ℝ) : Even (evenFloor y) := even_two_mul _

lemma evenFloor_le {y : ℝ} (hy : 0 ≤ y) : (evenFloor y : ℝ) ≤ y := by
  have h1 : 2 * (⌊y⌋₊ / 2) ≤ ⌊y⌋₊ := Nat.mul_div_le _ _
  have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have h3 : ((2 * (⌊y⌋₊ / 2) : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h1
  unfold evenFloor
  linarith

lemma le_evenFloor (y : ℝ) : y - 2 ≤ evenFloor y := by
  have h1 : ⌊y⌋₊ ≤ 2 * (⌊y⌋₊ / 2) + 1 := by omega
  have h2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have h3 : (⌊y⌋₊ : ℝ) ≤ ((2 * (⌊y⌋₊ / 2) : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  unfold evenFloor
  linarith

/-- `e^{-k(1-x)/x} ≤ x^k` for `x > 0`. -/
lemma exp_le_pow_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : exp (-(k * (1 - x) / x)) ≤ x ^ k := by
  have h1 : exp (-((1 - x) / x)) ≤ x := by
    have hl := one_sub_inv_le_log_of_pos hx
    have e : -((1 - x) / x) = 1 - x⁻¹ := by field_simp; ring
    rw [e]
    calc exp (1 - x⁻¹) ≤ exp (log x) := exp_le_exp.mpr hl
      _ = x := exp_log hx
  calc exp (-(k * (1 - x) / x)) = exp (-((1 - x) / x)) ^ k := by
        rw [← exp_nat_mul]; ring_nf
    _ ≤ x ^ k := pow_le_pow_left₀ (exp_pos _).le h1 k

/-- `2^y ≤ 1 + y` for `0 ≤ y ≤ 1`. -/
lemma two_rpow_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : (2 : ℝ) ^ y ≤ 1 + y := by
  have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) h0 h1
  norm_num at this
  linarith

/-- **Per-eigenvalue comparison.** For `x = λ/(2√L)` with `|x| ≤ 2` and `t s ≥ 2`
(`s = L^{2/3}`, `ξ = 2s(1-x)`): `e^{-tξ} ≤ x^{k₁} + x^{k₂} + e^{-ts}` with the even exponents
`k₁ = evenFloor(t s)` (inside the edge) and `k₂ = evenFloor(4 t s)` (above the edge). -/
lemma exp_le_evenPow {t s x : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : 2 ≤ t * s) (hx : |x| ≤ 2) :
    exp (-(t * (2 * s * (1 - x)))) ≤
      x ^ evenFloor (t * s) + x ^ evenFloor (4 * t * s) + exp (-(t * s)) := by
  have e1 : 0 ≤ x ^ evenFloor (t * s) := (evenFloor_even _).pow_nonneg x
  have e2 : 0 ≤ x ^ evenFloor (4 * t * s) := (evenFloor_even _).pow_nonneg x
  have e3 := exp_pos (-(t * s))
  have hx2 := abs_le.mp hx
  by_cases h1 : 1 ≤ x
  · -- above the edge
    set y := x - 1 with hy
    have hy0 : 0 ≤ y := by linarith
    have hy1 : y ≤ 1 := by linarith
    have h2y : (2 : ℝ) ^ y ≤ x := by have := two_rpow_le hy0 hy1; linarith
    set k₂ := evenFloor (4 * t * s) with hk₂def
    have hk₂ : 4 * t * s - 2 ≤ (k₂ : ℝ) := le_evenFloor _
    have hlog : (0.69 : ℝ) < log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hkey : 2 * t * s ≤ k₂ * log 2 := by nlinarith
    calc exp (-(t * (2 * s * (1 - x)))) = exp (2 * t * s * y) := by congr 1; rw [hy]; ring
      _ ≤ exp (k₂ * log 2 * y) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkey hy0)
      _ = ((2 : ℝ) ^ y) ^ k₂ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            Real.rpow_def_of_pos (by norm_num)]
          ring_nf
      _ ≤ x ^ k₂ := pow_le_pow_left₀ (by positivity) h2y k₂
      _ ≤ _ := by linarith
  · by_cases h2 : 1 / 2 ≤ x
    · -- just inside the edge
      have hxpos : 0 < x := by linarith
      set k₁ := evenFloor (t * s) with hk₁def
      have hk₁ : (k₁ : ℝ) ≤ t * s := evenFloor_le (by positivity)
      have hlo := exp_le_pow_of_pos hxpos k₁
      have hu : 0 ≤ 1 - x := by linarith
      have hinv : (1 - x) / x ≤ 2 * (1 - x) := by
        rw [div_le_iff₀ hxpos]; nlinarith
      have hk0 : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg _
      have : k₁ * (1 - x) / x ≤ t * (2 * s * (1 - x)) := by
        have : (k₁ : ℝ) * (1 - x) / x = k₁ * ((1 - x) / x) := by ring
        rw [this]
        calc (k₁ : ℝ) * ((1 - x) / x) ≤ k₁ * (2 * (1 - x)) :=
              mul_le_mul_of_nonneg_left hinv hk0
          _ ≤ t * s * (2 * (1 - x)) := mul_le_mul_of_nonneg_right hk₁ (by positivity)
          _ = t * (2 * s * (1 - x)) := by ring
      have := (exp_le_exp.mpr (neg_le_neg this)).trans hlo
      linarith
    · -- bulk and lower half
      have : -(t * (2 * s * (1 - x))) ≤ -(t * s) := by
        have : s ≤ 2 * s * (1 - x) := by nlinarith
        nlinarith
      have := exp_le_exp.mpr this
      linarith

/-- The same comparison in the edge variable `ξ = L^{1/6}(2√L - λ)`, `x = 1 - ξ/(2s)`. -/
lemma exp_le_evenPow_edge {t s ξ : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : 2 ≤ t * s)
    (hx : |1 - ξ / (2 * s)| ≤ 2) :
    exp (-(t * ξ)) ≤ (1 - ξ / (2 * s)) ^ evenFloor (t * s) +
      (1 - ξ / (2 * s)) ^ evenFloor (4 * t * s) + exp (-(t * s)) := by
  have := exp_le_evenPow ht hs hts hx
  have e : 2 * s * (1 - (1 - ξ / (2 * s))) = ξ := by field_simp; ring
  rwa [e] at this

/-! ### Gershgorin bound for the paper's matrix -/

lemma sum_ite_val_le {L : ℕ} (c : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∑ j : Fin L, (if (j : ℕ) = c then r else 0) ≤ r := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter fun j : Fin L => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  have h : ((Finset.univ.filter fun j : Fin L => (j : ℕ) = c).card : ℝ) ≤ 1 := by
    exact_mod_cast this
  nlinarith

lemma sum_ite_val_le' {L : ℕ} (k : Fin L) {r : ℝ} (hr : 0 ≤ r) :
    ∑ j : Fin L, (if (k : ℕ) = j + 1 then r else 0) ≤ r := by
  have : ∀ j : Fin L, (if (k : ℕ) = j + 1 then r else 0) ≤
      (if (j : ℕ) = (k : ℕ) - 1 then r else 0) := by
    intro j
    split_ifs with h1 h2 <;> first | exact le_rfl | omega
  exact (Finset.sum_le_sum fun j _ => this j).trans (sum_ite_val_le _ hr)

lemma abs_hopStep_paper_le {L : ℕ} (k j : Fin L) :
    |hopStep paperHop k j| ≤
      (if (j : ℕ) = k + 1 then √(L : ℝ) else 0) + (if (k : ℕ) = j + 1 then √(L : ℝ) else 0) := by
  have hk := k.isLt
  have hj := j.isLt
  unfold hopStep paperHop
  split_ifs <;> first
    | omega
    | (simp; done)
    | (rw [abs_of_nonneg (Real.sqrt_nonneg _)]
       simp only [add_zero, zero_add]
       exact Real.sqrt_le_sqrt (by norm_cast))

/-- **Gershgorin**: every eigenvalue of the paper's matrix satisfies `|λ| ≤ R + 2√L` when all
diagonal entries satisfy `|a_i| ≤ R`. -/
lemma abs_eigenvalues_le {L : ℕ} (a : Fin L → ℝ) {R : ℝ} (hR : ∀ i, |a i| ≤ R) (i : Fin L) :
    |(isHermitian_tridiag a paperHop).eigenvalues i| ≤ R + 2 * √(L : ℝ) := by
  set hA := isHermitian_tridiag a paperHop
  have hv : (⇑(hA.eigenvectorBasis i) : Fin L → ℝ) ≠ 0 := by
    intro h
    apply hA.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun h j
  have hev : Module.End.HasEigenvalue (Matrix.toLin' (tridiag a paperHop))
      (hA.eigenvalues i) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by
        rw [Matrix.toLin'_apply]; exact hA.mulVec_eigenvectorBasis i), hv⟩
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hev
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  have hdiag : tridiag a paperHop k k = a k := by simp [tridiag]
  have hsum : ∑ j ∈ Finset.univ.erase k, ‖tridiag a paperHop k j‖ ≤ 2 * √(L : ℝ) := by
    have hL0 : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    calc ∑ j ∈ Finset.univ.erase k, ‖tridiag a paperHop k j‖
        ≤ ∑ j : Fin L, |hopStep paperHop k j| := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
          have : ∑ j ∈ Finset.univ.erase k, ‖tridiag a paperHop k j‖ =
              ∑ j ∈ Finset.univ.erase k, |hopStep paperHop k j| := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjk : k ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
            simp [tridiag, hjk, Real.norm_eq_abs]
          rw [this]
          linarith [abs_nonneg (hopStep paperHop k k)]
      _ ≤ ∑ j : Fin L, ((if (j : ℕ) = k + 1 then √(L : ℝ) else 0) +
            (if (k : ℕ) = j + 1 then √(L : ℝ) else 0)) :=
          Finset.sum_le_sum fun j _ => abs_hopStep_paper_le k j
      _ ≤ √(L : ℝ) + √(L : ℝ) := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (sum_ite_val_le _ hL0) (sum_ite_val_le' k hL0)
      _ = 2 * √(L : ℝ) := by ring
  rw [hdiag] at hk
  have := abs_sub_abs_le_abs_sub (hA.eigenvalues i) (a k)
  linarith [hR k]

/-- Gershgorin for the sorted eigenvalues `eigenvalues₀`. -/
lemma abs_eigenvalues₀_le {L : ℕ} (a : Fin L → ℝ) {R : ℝ} (hR : ∀ i, |a i| ≤ R)
    (k : Fin (Fintype.card (Fin L))) :
    |(isHermitian_tridiag a paperHop).eigenvalues₀ k| ≤ R + 2 * √(L : ℝ) := by
  have := abs_eigenvalues_le a hR ((Fintype.equivOfCardEq (Fintype.card_fin _)) k)
  simpa [Matrix.IsHermitian.eigenvalues] using this


/-! ### Edge variables of the paper's matrix -/

/-- The edge scale `s_L = L^{2/3}`. -/
def edgeScaleU (L : ℕ) : ℝ := (L : ℝ) ^ ((2 : ℝ) / 3)

lemma edgeScaleU_eq {L : ℕ} (hL : 0 < L) :
    edgeScaleU L = (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [edgeScaleU, Real.sqrt_eq_rpow, ← Real.rpow_add hL']
  norm_num

lemma edgeScaleU_pos {L : ℕ} (hL : 0 < L) : 0 < edgeScaleU L :=
  Real.rpow_pos_of_pos (by exact_mod_cast hL) _

/-- For `j < L`, `x_j = 1 - ξ_j/(2 s_L) = λ_j / (2√L)` and `ξ_j ≥ -L^{1/6} R` when all
`|a_i| ≤ R`; also `|x_j| ≤ 1 + R/(2√L)`. -/
lemma edgeEigen_bounds {L : ℕ} (hL : 0 < L) (a : Fin L → ℝ) {R : ℝ} (hR : ∀ i, |a i| ≤ R)
    {j : ℕ} (hj : j < L) :
    |1 - edgeEigen L a j / (2 * edgeScaleU L)| ≤ 1 + R / (2 * √(L : ℝ)) ∧
      -((L : ℝ) ^ ((1 : ℝ) / 6) * R) ≤ edgeEigen L a j := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hsq : 0 < √(L : ℝ) := Real.sqrt_pos.mpr hL'
  have h6 : 0 < (L : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hL' _
  set lam := (isHermitian_tridiag a paperHop).eigenvalues₀
    ⟨j, by rw [Fintype.card_fin]; exact hj⟩ with hlam
  have hb : |lam| ≤ R + 2 * √(L : ℝ) := abs_eigenvalues₀_le a hR _
  have he : edgeEigen L a j = (L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ) - lam) := by
    simp [edgeEigen, hj, hlam]
  have hx : 1 - edgeEigen L a j / (2 * edgeScaleU L) = lam / (2 * √(L : ℝ)) := by
    rw [he, edgeScaleU_eq hL]
    field_simp
    ring
  constructor
  · rw [hx, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * √(L : ℝ)), div_le_iff₀ (by positivity)]
    have : (1 + R / (2 * √(L : ℝ))) * (2 * √(L : ℝ)) = R + 2 * √(L : ℝ) := by field_simp; ring
    linarith
  · rw [he]
    have := (abs_le.mp hb).2
    nlinarith

/-- The Gorin–Shkolnikov even-power trace in edge variables:
`∑_{j<L} (1 - ξ_j/(2s_L))^{k}` with `k = evenFloor(T s_L)`, i.e. `Tr (G_L/2√L)^{k}`. -/
def evenPowerSum (T : ℝ) (L : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range L, (1 - ξ j / (2 * edgeScaleU L)) ^ evenFloor (T * edgeScaleU L)

lemma evenPowerSum_nonneg (T : ℝ) (L : ℕ) (ξ : ℕ → ℝ) : 0 ≤ evenPowerSum T L ξ :=
  Finset.sum_nonneg fun _ _ => (evenFloor_even _).pow_nonneg _

/-- `(a + b + c)^{q+1} ≤ 3^q (a^{q+1} + b^{q+1} + c^{q+1})` for nonnegative reals. -/
lemma add3_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (q : ℕ) :
    (a + b + c) ^ (q + 1) ≤ 3 ^ q * (a ^ (q + 1) + b ^ (q + 1) + c ^ (q + 1)) := by
  have h := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (Fin 3)))
    (f := ![a, b, c]) (fun i _ => by fin_cases i <;> simp [ha, hb, hc]) q
  simp only [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  have h3 : (0 : ℝ) < 3 ^ q := by positivity
  push_cast at h
  rw [div_le_iff₀ h3] at h
  linarith

/-- **Pointwise moment comparison** for one configuration `a` of the diagonal (`L ≥ 1`,
`t s_L ≥ 2`, `4 c ≤ √L` with `c = (q+1) t L^{1/6}`):
`Θ^{q+1} ≤ 3^q (Q₁^{q+1} + Q₂^{q+1} + (L e^{-t s})^{q+1})
          + L^{q+1} ∑_i e^{-(√L - c) 2√L} (e^{√L a_i} + e^{-√L a_i})`,
where `Θ = ∑_j e^{-tξ_j}` and `Q₁, Q₂` are the even-power traces at times `t`, `4t`. On the event
`max_i |a_i| ≤ 2√L` all eigenvalues satisfy `|λ| ≤ 4√L` and the per-eigenvalue comparison
applies; on its complement the thermal trace is bounded through Gershgorin by
`L e^{t L^{1/6} max|a_i|}`. -/
lemma thermal_pow_le {L : ℕ} (hL : 0 < L) (a : Fin L → ℝ) {t : ℝ} (ht : 0 < t) (q : ℕ)
    (hts : 2 ≤ t * edgeScaleU L)
    (hc : 4 * ((q + 1) * t * (L : ℝ) ^ ((1 : ℝ) / 6)) ≤ √(L : ℝ)) :
    thermalSum t (edgeEigen L a) L ^ (q + 1) ≤
      3 ^ q * (evenPowerSum t L (edgeEigen L a) ^ (q + 1) +
        evenPowerSum (4 * t) L (edgeEigen L a) ^ (q + 1) +
        ((L : ℝ) * exp (-(t * edgeScaleU L))) ^ (q + 1)) +
      (L : ℝ) ^ (q + 1) * ∑ i, exp (-((√(L : ℝ) - (q + 1) * t * (L : ℝ) ^ ((1 : ℝ) / 6)) *
        (2 * √(L : ℝ)))) * (exp (√(L : ℝ) * a i) + exp (-(√(L : ℝ) * a i))) := by
  set s := edgeScaleU L with hsdef
  have hs : 0 < s := edgeScaleU_pos hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hsq : 0 < √(L : ℝ) := Real.sqrt_pos.mpr hL'
  set c := (q + 1) * t * (L : ℝ) ^ ((1 : ℝ) / 6) with hcdef
  have hc0 : 0 ≤ c := by positivity
  set Θ := thermalSum t (edgeEigen L a) L with hΘ
  set Q₁ := evenPowerSum t L (edgeEigen L a) with hQ₁
  set Q₂ := evenPowerSum (4 * t) L (edgeEigen L a) with hQ₂
  have hΘ0 : 0 ≤ Θ := thermalSum_nonneg _ _ _
  have hQ₁0 : 0 ≤ Q₁ := evenPowerSum_nonneg _ _ _
  have hQ₂0 : 0 ≤ Q₂ := evenPowerSum_nonneg _ _ _
  have hfirst : 0 ≤ 3 ^ q * (Q₁ ^ (q + 1) + Q₂ ^ (q + 1) +
      ((L : ℝ) * exp (-(t * s))) ^ (q + 1)) := by positivity
  have hsecond : 0 ≤ (L : ℝ) ^ (q + 1) * ∑ i, exp (-((√(L : ℝ) - c) * (2 * √(L : ℝ)))) *
      (exp (√(L : ℝ) * a i) + exp (-(√(L : ℝ) * a i))) := by positivity
  by_cases hgood : ∀ i, |a i| ≤ 2 * √(L : ℝ)
  · -- good event
    have hterm : ∀ j ∈ range L, exp (-(t * edgeEigen L a j)) ≤
        (1 - edgeEigen L a j / (2 * s)) ^ evenFloor (t * s) +
        (1 - edgeEigen L a j / (2 * s)) ^ evenFloor (4 * t * s) + exp (-(t * s)) := by
      intro j hj
      have hb := (edgeEigen_bounds hL a hgood (mem_range.mp hj)).1
      have : 1 + 2 * √(L : ℝ) / (2 * √(L : ℝ)) = 2 := by field_simp; ring
      rw [this] at hb
      exact exp_le_evenPow_edge ht hs hts hb
    have hsum : Θ ≤ Q₁ + Q₂ + (L : ℝ) * exp (-(t * s)) := by
      calc Θ = ∑ j ∈ range L, exp (-(t * edgeEigen L a j)) := rfl
        _ ≤ ∑ j ∈ range L, ((1 - edgeEigen L a j / (2 * s)) ^ evenFloor (t * s) +
            (1 - edgeEigen L a j / (2 * s)) ^ evenFloor (4 * t * s) + exp (-(t * s))) :=
          Finset.sum_le_sum hterm
        _ = Q₁ + Q₂ + (L : ℝ) * exp (-(t * s)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, card_range,
            nsmul_eq_mul]
          rfl
    have := pow_le_pow_left₀ hΘ0 hsum (q + 1)
    have h3 := add3_pow_le hQ₁0 hQ₂0 (by positivity : (0:ℝ) ≤ (L : ℝ) * exp (-(t * s))) q
    linarith
  · -- bad event
    push Not at hgood
    obtain ⟨i₀, hi₀⟩ := hgood
    have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    obtain ⟨imax, himax⟩ := Finite.exists_max fun i => |a i|
    set R := |a imax| with hRdef
    have hR : ∀ i, |a i| ≤ R := himax
    have hRr : 2 * √(L : ℝ) < R := hi₀.trans_le (hR i₀)
    have h6 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    have hterm : ∀ j ∈ range L, exp (-(t * edgeEigen L a j)) ≤
        exp (t * ((L : ℝ) ^ ((1 : ℝ) / 6) * R)) := by
      intro j hj
      have := (edgeEigen_bounds hL a hR (mem_range.mp hj)).2
      exact exp_le_exp.mpr (by nlinarith)
    have hsum : Θ ≤ (L : ℝ) * exp (t * ((L : ℝ) ^ ((1 : ℝ) / 6) * R)) := by
      calc Θ = ∑ j ∈ range L, exp (-(t * edgeEigen L a j)) := rfl
        _ ≤ ∑ j ∈ range L, exp (t * ((L : ℝ) ^ ((1 : ℝ) / 6) * R)) := Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
    have hpow : Θ ^ (q + 1) ≤ (L : ℝ) ^ (q + 1) * exp (c * R) := by
      calc Θ ^ (q + 1) ≤ ((L : ℝ) * exp (t * ((L : ℝ) ^ ((1 : ℝ) / 6) * R))) ^ (q + 1) :=
            pow_le_pow_left₀ hΘ0 hsum _
        _ = (L : ℝ) ^ (q + 1) * exp (c * R) := by
            rw [mul_pow, ← exp_nat_mul]; congr 2; rw [hcdef]; push_cast; ring
    -- `e^{cR} ≤ e^{-(√L - c) 2√L} e^{√L R}` since `(√L - c)(R - 2√L) ≥ 0`
    have hcR : exp (c * R) ≤ exp (-((√(L : ℝ) - c) * (2 * √(L : ℝ)))) * exp (√(L : ℝ) * R) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      have h1 : 0 ≤ √(L : ℝ) - c := by linarith
      have h2 : 0 ≤ R - 2 * √(L : ℝ) := by linarith
      nlinarith [mul_nonneg h1 h2]
    have habs : exp (√(L : ℝ) * R) ≤ exp (√(L : ℝ) * a imax) + exp (-(√(L : ℝ) * a imax)) := by
      rcases abs_choice (a imax) with h | h
      · rw [hRdef, h]; linarith [exp_pos (-(√(L : ℝ) * a imax))]
      · rw [hRdef, h]; rw [mul_neg]; linarith [exp_pos (√(L : ℝ) * a imax)]
    have hsingle : exp (-((√(L : ℝ) - c) * (2 * √(L : ℝ)))) *
        (exp (√(L : ℝ) * a imax) + exp (-(√(L : ℝ) * a imax))) ≤
        ∑ i, exp (-((√(L : ℝ) - c) * (2 * √(L : ℝ)))) *
          (exp (√(L : ℝ) * a i) + exp (-(√(L : ℝ) * a i))) :=
      Finset.single_le_sum (f := fun i => exp (-((√(L : ℝ) - c) * (2 * √(L : ℝ)))) *
          (exp (√(L : ℝ) * a i) + exp (-(√(L : ℝ) * a i))))
        (fun i _ => by positivity) (Finset.mem_univ imax)
    have hκ := exp_pos (-((√(L : ℝ) - c) * (2 * √(L : ℝ))))
    have hLq : 0 ≤ (L : ℝ) ^ (q + 1) := by positivity
    calc Θ ^ (q + 1) ≤ (L : ℝ) ^ (q + 1) * exp (c * R) := hpow
      _ ≤ (L : ℝ) ^ (q + 1) * (exp (-((√(L : ℝ) - c) * (2 * √(L : ℝ)))) *
          (exp (√(L : ℝ) * a imax) + exp (-(√(L : ℝ) * a imax)))) := by
          apply mul_le_mul_of_nonneg_left _ hLq
          exact hcR.trans (mul_le_mul_of_nonneg_left habs hκ.le)
      _ ≤ (L : ℝ) ^ (q + 1) * ∑ i, exp (-((√(L : ℝ) - c) * (2 * √(L : ℝ)))) *
          (exp (√(L : ℝ) * a i) + exp (-(√(L : ℝ) * a i))) :=
          mul_le_mul_of_nonneg_left hsingle hLq
      _ ≤ _ := by linarith

/-! ### Gaussian exponential moments and asymptotics -/

lemma integral_exp_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ}
    {A : Ω → (Fin L → ℝ)} (hA : Measurable A)
    (hlaw : P.map A = Measure.pi fun _ : Fin L => ProbabilityTheory.gaussianReal 0 2)
    (i : Fin L) (σ : ℝ) :
    Integrable (fun ω => exp (σ * A ω i)) P ∧ ∫ ω, exp (σ * A ω i) ∂P = exp (σ ^ 2) := by
  have hcont : Continuous fun x : Fin L → ℝ => exp (σ * x i) := by fun_prop
  have hG : Integrable (fun y : ℝ => exp (σ * y)) (ProbabilityTheory.gaussianReal 0 2) :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal σ
  have hpi : Integrable (fun x : Fin L → ℝ => exp (σ * x i))
      (Measure.pi fun _ : Fin L => ProbabilityTheory.gaussianReal 0 2) :=
    ((measurePreserving_eval (μ := fun _ : Fin L => ProbabilityTheory.gaussianReal 0 2) i).integrable_comp
      hG.aestronglyMeasurable).mpr hG
  constructor
  · rw [← hlaw] at hpi
    exact (integrable_map_measure hcont.aestronglyMeasurable hA.aemeasurable).mp hpi
  · rw [← integral_map hA.aemeasurable hcont.aestronglyMeasurable, hlaw,
      integral_comp_eval (μ := fun _ : Fin L => ProbabilityTheory.gaussianReal 0 2)
        (f := fun y : ℝ => exp (σ * y)) hG.aestronglyMeasurable]
    have := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 2)) σ
    rw [ProbabilityTheory.mgf] at this
    simp only [id] at this
    rw [this]
    congr 1
    push_cast
    ring

lemma tendsto_edgeScaleU : Tendsto edgeScaleU atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

lemma tendsto_natCast_mul_exp_edgeScaleU {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L : ℕ => (L : ℝ) * exp (-(b * edgeScaleU L))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3 : ℝ) / 2) b hb).comp
    tendsto_edgeScaleU
  refine h.congr fun L => ?_
  simp only [Function.comp_apply, edgeScaleU, neg_mul]
  congr 1
  rw [← Real.rpow_mul (Nat.cast_nonneg L)]
  norm_num

lemma tendsto_pow_mul_exp_neg_half (n : ℕ) :
    Tendsto (fun L : ℕ => 2 * ((L : ℝ) ^ n * exp (-(L / 2 : ℝ)))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1 / 2) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have h2 := h.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr fun L => ?_
  simp only [Function.comp_apply, Real.rpow_natCast]
  congr 3
  ring

lemma eventually_four_c_le_sqrt {c : ℝ} :
    ∀ᶠ L : ℕ in atTop, 4 * (c * (L : ℝ) ^ ((1 : ℝ) / 6)) ≤ √(L : ℝ) := by
  have h := (tendsto_rpow_neg_atTop (y := (1 : ℝ) / 3) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have hev := h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * (|c| + 1))))
  filter_upwards [hev, eventually_gt_atTop 0] with L hL hL0
  simp only [Function.comp_apply] at hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have e : (L : ℝ) ^ ((1 : ℝ) / 6) = (L : ℝ) ^ (-((1 : ℝ) / 3)) * √(L : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL']
    norm_num
  rw [e]
  have hs := Real.sqrt_nonneg (L : ℝ)
  have hr := Real.rpow_nonneg hL'.le (-((1 : ℝ) / 3))
  have h1 : 4 * (|c| + 1) * (L : ℝ) ^ (-((1 : ℝ) / 3)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hL
    linarith
  have h2 : c ≤ |c| + 1 := by linarith [le_abs_self c]
  nlinarith [mul_nonneg hr hs]

/-! ### Moment bounds for the thermal traces -/

/-- **Cited input: Gorin–Shkolnikov even-power moment bounds.** For every `T > 0` and every `q`,
`E[(Tr (G_L/2√L)^{k_L})^q]` is finite and bounded in `L`, where `k_L = evenFloor(T L^{2/3})` is
even with `|k_L - T L^{2/3}| ≤ 2`. Source: Gorin–Shkolnikov (Ann. Probab. 2018), Remark 4.21
(even powers may be separated in Theorem 2.8): `½ Tr (M_N/2√N)^{k_N}` with `k_N` even and
`sup_N |k_N - T N^{2/3}| < ∞` converges in distribution and in the sense of moments; moment
convergence gives boundedness for large `L`, and each moment is finite for every `L`. The
paper's matrix satisfies their Assumption 2.1 (`ξ ≡ 0`, `a ~ N(0,2)`, `β = 2`). The trace is
written as the eigenvalue sum `evenPowerSum`. -/
def GSEvenMomentBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ∀ L : ℕ, Ω → (Fin L → ℝ)) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ q : ℕ,
    (∀ L, Integrable (fun ω => evenPowerSum T L (edgeEigen L (A L ω)) ^ q) P) ∧
      ∃ C, ∀ L, ∫ ω, evenPowerSum T L (edgeEigen L (A L ω)) ^ q ∂P ≤ C

lemma measurable_thermalSum {Ω : Type*} [MeasurableSpace Ω] {A : ∀ L : ℕ, Ω → (Fin L → ℝ)}
    (hξm : ∀ L k, Measurable fun ω => edgeEigen L (A L ω) k) (t : ℝ) (L : ℕ) :
    Measurable fun ω => thermalSum t (edgeEigen L (A L ω)) L := by
  unfold thermalSum
  exact Finset.measurable_sum _ fun k _ =>
    Real.measurable_exp.comp (((hξm L k).const_mul t).neg)

/-- **Uniform moment bound for the thermal trace** (eventually in `L`), derived from the
Gorin–Shkolnikov even-power moment bounds, the Gershgorin bound and Gaussian tails. -/
theorem thermal_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ∀ L : ℕ, Ω → (Fin L → ℝ)} (hA : ∀ L, Measurable (A L))
    (hlaw : ∀ L, P.map (A L) = Measure.pi fun _ : Fin L => ProbabilityTheory.gaussianReal 0 2)
    (hξm : ∀ L k, Measurable fun ω => edgeEigen L (A L ω) k)
    (hGS : GSEvenMomentBound P A) {t : ℝ} (ht : 0 < t) (q : ℕ) :
    ∃ C, ∀ᶠ L in atTop,
      Integrable (fun ω => thermalSum t (edgeEigen L (A L ω)) L ^ (q + 1)) P ∧
        ∫ ω, thermalSum t (edgeEigen L (A L ω)) L ^ (q + 1) ∂P ≤ C := by
  obtain ⟨hI₁, C₁, hC₁⟩ := hGS t ht (q + 1)
  obtain ⟨hI₂, C₂, hC₂⟩ := hGS (4 * t) (by positivity) (q + 1)
  refine ⟨3 ^ q * (C₁ + C₂ + 1) + 1, ?_⟩
  have ev1 : ∀ᶠ L in atTop, 2 ≤ t * edgeScaleU L :=
    (tendsto_edgeScaleU.const_mul_atTop ht).eventually_ge_atTop 2
  have ev2 := eventually_four_c_le_sqrt (c := (q + 1) * t)
  have ev3 : ∀ᶠ L : ℕ in atTop, (L : ℝ) * exp (-(t * edgeScaleU L)) ≤ 1 :=
    (tendsto_natCast_mul_exp_edgeScaleU ht).eventually (ge_mem_nhds (by norm_num))
  have ev4 : ∀ᶠ L : ℕ in atTop, 2 * ((L : ℝ) ^ (q + 2) * exp (-(L / 2 : ℝ))) ≤ 1 :=
    (tendsto_pow_mul_exp_neg_half (q + 2)).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [eventually_gt_atTop 0, ev1, ev2, ev3, ev4] with L hL0 h1 h2 h3 h4
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hsq : 0 < √(L : ℝ) := Real.sqrt_pos.mpr hL'
  set c := (q + 1) * t * (L : ℝ) ^ ((1 : ℝ) / 6) with hcdef
  have hc : 4 * c ≤ √(L : ℝ) := h2
  set κ := exp (-((√(L : ℝ) - c) * (2 * √(L : ℝ)))) with hκdef
  -- integrability of the dominating function
  have hexp : ∀ i : Fin L, Integrable (fun ω => exp (√(L : ℝ) * A L ω i) +
      exp (-(√(L : ℝ) * A L ω i))) P := by
    intro i
    have h1 := (integral_exp_coord (hA L) (hlaw L) i (√(L : ℝ))).1
    have h2 := (integral_exp_coord (hA L) (hlaw L) i (-√(L : ℝ))).1
    simp only [neg_mul] at h2
    exact h1.add h2
  have hbad : Integrable (fun ω => (L : ℝ) ^ (q + 1) * ∑ i, κ *
      (exp (√(L : ℝ) * A L ω i) + exp (-(√(L : ℝ) * A L ω i)))) P :=
    (integrable_finsetSum _ fun i _ => (hexp i).const_mul κ).const_mul _
  have hgood : Integrable (fun ω => 3 ^ q * (evenPowerSum t L (edgeEigen L (A L ω)) ^ (q + 1) +
      evenPowerSum (4 * t) L (edgeEigen L (A L ω)) ^ (q + 1) +
      ((L : ℝ) * exp (-(t * edgeScaleU L))) ^ (q + 1))) P :=
    (((hI₁ L).add (hI₂ L)).add (integrable_const _)).const_mul _
  have hdom := hgood.add hbad
  have hmeas : Measurable fun ω => thermalSum t (edgeEigen L (A L ω)) L ^ (q + 1) :=
    (measurable_thermalSum hξm t L).pow_const _
  have hpt : ∀ ω, thermalSum t (edgeEigen L (A L ω)) L ^ (q + 1) ≤
      3 ^ q * (evenPowerSum t L (edgeEigen L (A L ω)) ^ (q + 1) +
        evenPowerSum (4 * t) L (edgeEigen L (A L ω)) ^ (q + 1) +
        ((L : ℝ) * exp (-(t * edgeScaleU L))) ^ (q + 1)) +
      (L : ℝ) ^ (q + 1) * ∑ i, κ * (exp (√(L : ℝ) * A L ω i) + exp (-(√(L : ℝ) * A L ω i))) :=
    fun ω => thermal_pow_le hL0 (A L ω) ht q h1 hc
  have hint : Integrable (fun ω => thermalSum t (edgeEigen L (A L ω)) L ^ (q + 1)) P :=
    hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (thermalSum_nonneg _ _ _) _)]
      exact hpt ω)
  refine ⟨hint, ?_⟩
  -- integrate the bound
  have hbadInt : ∫ ω, (L : ℝ) ^ (q + 1) * ∑ i, κ *
      (exp (√(L : ℝ) * A L ω i) + exp (-(√(L : ℝ) * A L ω i))) ∂P =
      (L : ℝ) ^ (q + 1) * ((L : ℝ) * (κ * (2 * exp (L : ℝ)))) := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hexp i).const_mul κ]
    congr 1
    have : ∀ i : Fin L, ∫ ω, κ * (exp (√(L : ℝ) * A L ω i) + exp (-(√(L : ℝ) * A L ω i))) ∂P =
        κ * (2 * exp (L : ℝ)) := by
      intro i
      have h1 := integral_exp_coord (hA L) (hlaw L) i (√(L : ℝ))
      have h2 := integral_exp_coord (hA L) (hlaw L) i (-√(L : ℝ))
      simp only [neg_mul] at h2
      rw [integral_const_mul, integral_add h1.1 h2.1, h1.2, h2.2, neg_sq,
        Real.sq_sqrt hL'.le]
      ring
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hκ : κ * exp (L : ℝ) ≤ exp (-(L / 2 : ℝ)) := by
    rw [hκdef, ← exp_add]
    apply exp_le_exp.mpr
    have e : √(L : ℝ) * √(L : ℝ) = L := Real.mul_self_sqrt hL'.le
    nlinarith
  have hbadle : (L : ℝ) ^ (q + 1) * ((L : ℝ) * (κ * (2 * exp (L : ℝ)))) ≤ 1 := by
    have e : (L : ℝ) ^ (q + 1) * ((L : ℝ) * (κ * (2 * exp (L : ℝ)))) =
        2 * ((L : ℝ) ^ (q + 2) * (κ * exp (L : ℝ))) := by ring
    rw [e]
    have hLq : 0 ≤ (L : ℝ) ^ (q + 2) := by positivity
    calc 2 * ((L : ℝ) ^ (q + 2) * (κ * exp (L : ℝ)))
        ≤ 2 * ((L : ℝ) ^ (q + 2) * exp (-(L / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ hLq) (by norm_num)
      _ ≤ 1 := h4
  have h3' : ((L : ℝ) * exp (-(t * edgeScaleU L))) ^ (q + 1) ≤ 1 :=
    pow_le_one₀ (by positivity) h3
  calc ∫ ω, thermalSum t (edgeEigen L (A L ω)) L ^ (q + 1) ∂P
      ≤ ∫ ω, (3 ^ q * (evenPowerSum t L (edgeEigen L (A L ω)) ^ (q + 1) +
          evenPowerSum (4 * t) L (edgeEigen L (A L ω)) ^ (q + 1) +
          ((L : ℝ) * exp (-(t * edgeScaleU L))) ^ (q + 1)) +
        (L : ℝ) ^ (q + 1) * ∑ i, κ * (exp (√(L : ℝ) * A L ω i) +
          exp (-(√(L : ℝ) * A L ω i)))) ∂P := integral_mono hint hdom hpt
    _ = 3 ^ q * (∫ ω, evenPowerSum t L (edgeEigen L (A L ω)) ^ (q + 1) ∂P +
          ∫ ω, evenPowerSum (4 * t) L (edgeEigen L (A L ω)) ^ (q + 1) ∂P +
          ((L : ℝ) * exp (-(t * edgeScaleU L))) ^ (q + 1)) +
        (L : ℝ) ^ (q + 1) * ((L : ℝ) * (κ * (2 * exp (L : ℝ)))) := by
        have hI12 : Integrable (fun ω => evenPowerSum t L (edgeEigen L (A L ω)) ^ (q + 1) +
            evenPowerSum (4 * t) L (edgeEigen L (A L ω)) ^ (q + 1)) P := (hI₁ L).add (hI₂ L)
        rw [integral_add hgood hbad, hbadInt, integral_const_mul,
          integral_add hI12 (integrable_const _), integral_add (hI₁ L) (hI₂ L),
          integral_const]
        simp
    _ ≤ 3 ^ q * (C₁ + C₂ + 1) + 1 := by
        have h3q : (0 : ℝ) ≤ 3 ^ q := by positivity
        have := hC₁ L
        have := hC₂ L
        gcongr

/-! ### Uniform integrability of the thermal products and the final theorem -/

lemma max_sub_le_sq_div {X M : ℝ} (hM : 0 < M) : max (X - M) 0 ≤ X ^ 2 / (4 * M) := by
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (X - M) 0 with h | h
  · rw [max_eq_right h, zero_mul]; positivity
  · rw [max_eq_left h]; nlinarith [sq_nonneg (X - 2 * M)]

/-- **Second-moment bound for the multi-boundary thermal products** (eventually in `L`). -/
theorem thermalProd_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ∀ L : ℕ, Ω → (Fin L → ℝ)} (hA : ∀ L, Measurable (A L))
    (hlaw : ∀ L, P.map (A L) = Measure.pi fun _ : Fin L => ProbabilityTheory.gaussianReal 0 2)
    (hξm : ∀ L k, Measurable fun ω => edgeEigen L (A L ω) k)
    (hGS : GSEvenMomentBound P A) {m : ℕ} (t : Fin m → ℝ) (ht : ∀ a, 0 < t a) :
    ∃ K, ∀ᶠ L in atTop,
      Integrable (fun ω => thermalProd t (edgeEigen L (A L ω)) L) P ∧
      Integrable (fun ω => thermalProd t (edgeEigen L (A L ω)) L ^ 2) P ∧
      ∫ ω, thermalProd t (edgeEigen L (A L ω)) L ^ 2 ∂P ≤ K := by
  have hmeasX : ∀ L, Measurable fun ω => thermalProd t (edgeEigen L (A L ω)) L := fun L =>
    Finset.measurable_prod _ fun a _ => measurable_thermalSum hξm (t a) L
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨1, Eventually.of_forall fun L => ?_⟩
    simp [thermalProd]
  -- each thermal trace has a bounded `2m`-th moment
  have hb : ∀ a, ∃ C, ∀ᶠ L in atTop,
      Integrable (fun ω => thermalSum (t a) (edgeEigen L (A L ω)) L ^ (2 * m - 1 + 1)) P ∧
        ∫ ω, thermalSum (t a) (edgeEigen L (A L ω)) L ^ (2 * m - 1 + 1) ∂P ≤ C :=
    fun a => thermal_moment_bound hA hlaw hξm hGS (ht a) (2 * m - 1)
  choose C hC using hb
  have hall : ∀ᶠ L in atTop, ∀ a,
      Integrable (fun ω => thermalSum (t a) (edgeEigen L (A L ω)) L ^ (2 * m - 1 + 1)) P ∧
        ∫ ω, thermalSum (t a) (edgeEigen L (A L ω)) L ^ (2 * m - 1 + 1) ∂P ≤ C a :=
    Filter.eventually_all.mpr hC
  have hm2 : 2 * m - 1 + 1 = 2 * m := by omega
  refine ⟨(m : ℝ) ^ (2 * m - 1) * ∑ a, C a, ?_⟩
  filter_upwards [hall] with L hL
  set Θ : Fin m → Ω → ℝ := fun a ω => thermalSum (t a) (edgeEigen L (A L ω)) L with hΘ
  have hΘ0 : ∀ a ω, 0 ≤ Θ a ω := fun a ω => thermalSum_nonneg _ _ _
  have hIa : ∀ a, Integrable (fun ω => Θ a ω ^ (2 * m)) P := fun a => by
    have := (hL a).1; rwa [hm2] at this
  -- pointwise: `X² ≤ (∑ Θ_a)^{2m} ≤ m^{2m-1} ∑ Θ_a^{2m}`
  have hpt : ∀ ω, thermalProd t (edgeEigen L (A L ω)) L ^ 2 ≤
      (m : ℝ) ^ (2 * m - 1) * ∑ a, Θ a ω ^ (2 * m) := by
    intro ω
    have hX : thermalProd t (edgeEigen L (A L ω)) L ≤ (∑ a, Θ a ω) ^ m := by
      have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun a => Θ a ω)
        (g := fun _ => ∑ a, Θ a ω) (fun a _ => hΘ0 a ω) (fun a _ => Finset.single_le_sum
          (fun b _ => hΘ0 b ω) (Finset.mem_univ a))
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, thermalProd] using this
    have hX0 : 0 ≤ thermalProd t (edgeEigen L (A L ω)) L := thermalProd_nonneg _ _ _
    have h1 : thermalProd t (edgeEigen L (A L ω)) L ^ 2 ≤ (∑ a, Θ a ω) ^ (2 * m) := by
      calc thermalProd t (edgeEigen L (A L ω)) L ^ 2 ≤ ((∑ a, Θ a ω) ^ m) ^ 2 :=
            pow_le_pow_left₀ hX0 hX 2
        _ = (∑ a, Θ a ω) ^ (2 * m) := by rw [← pow_mul, mul_comm]
    have h2 := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (Fin m)))
      (f := fun a => Θ a ω) (fun a _ => hΘ0 a ω) (2 * m - 1)
    rw [hm2, Finset.card_univ, Fintype.card_fin] at h2
    have hmpos : (0 : ℝ) < (m : ℝ) ^ (2 * m - 1) := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    rw [div_le_iff₀ hmpos] at h2
    linarith
  have hdom : Integrable (fun ω => (m : ℝ) ^ (2 * m - 1) * ∑ a, Θ a ω ^ (2 * m)) P :=
    (integrable_finsetSum _ fun a _ => hIa a).const_mul _
  have hsq : Integrable (fun ω => thermalProd t (edgeEigen L (A L ω)) L ^ 2) P :=
    hdom.mono' ((hmeasX L).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hsq1 : Integrable (fun ω => thermalProd t (edgeEigen L (A L ω)) L ^ 2 + 1) P :=
    hsq.add (integrable_const 1)
  have hX : Integrable (fun ω => thermalProd t (edgeEigen L (A L ω)) L) P :=
    hsq1.mono' (hmeasX L).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        have h0 := thermalProd_nonneg t (edgeEigen L (A L ω)) L
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        nlinarith [sq_nonneg (thermalProd t (edgeEigen L (A L ω)) L - 1)])
  refine ⟨hX, hsq, ?_⟩
  calc ∫ ω, thermalProd t (edgeEigen L (A L ω)) L ^ 2 ∂P
      ≤ ∫ ω, (m : ℝ) ^ (2 * m - 1) * ∑ a, Θ a ω ^ (2 * m) ∂P := integral_mono hsq hdom hpt
    _ = (m : ℝ) ^ (2 * m - 1) * ∑ a, ∫ ω, Θ a ω ^ (2 * m) ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun a _ => hIa a]
    _ ≤ (m : ℝ) ^ (2 * m - 1) * ∑ a, C a := by
        gcongr with a
        have := (hL a).2
        rwa [hm2] at this

/-- **Thermal moments of the paper's matrix, Gorin–Shkolnikov route, without a separate
uniform-integrability hypothesis.** Inputs (all cited): the joint convergence of the thermal
traces (`GSThermalCoupling`, GS Corollary 2.10 in coupling form), the even-power moment bounds
(`GSEvenMomentBound`, GS Theorem 2.8 / Remark 4.21), measurability of the eigenvalue maps, and
integrability of the limit. Then `E ∏_a Tr e^{-t_a L^{1/6}(2√L - G_L)} → E ∏_a Tr U(2 t_a)`.
Uniform integrability is derived (`thermalProd_sq_bound`). -/
theorem tendsto_paper_thermal_GS' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ∀ L : ℕ, Ω → (Fin L → ℝ)} {m : ℕ} {t : Fin m → ℝ}
    {Tr : Fin m → Ω → ℝ} (hGS : GSThermalCoupling P A t Tr) (hmom : GSEvenMomentBound P A)
    (hξm : ∀ L k, Measurable fun ω => edgeEigen L (A L ω) k) (ht : ∀ a, 0 < t a)
    (hint : Integrable (fun ω => ∏ a, Tr a ω) P) :
    Tendsto (fun L => ∫ ω, thermalProd t (edgeEigen L (A L ω)) L ∂P) atTop
      (𝓝 (∫ ω, ∏ a, Tr a ω ∂P)) := by
  obtain ⟨K, hK⟩ := thermalProd_sq_bound hGS.1 hGS.2.1 hξm hmom t ht
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hK
  have hmeasX : ∀ L, Measurable fun ω => thermalProd t (edgeEigen L (A L ω)) L := fun L =>
    Finset.measurable_prod _ fun a _ => measurable_thermalSum hξm (t a) L
  rw [← Filter.tendsto_add_atTop_iff_nat L₀]
  refine tendsto_integral_of_ae_of_ui (fun n ω => thermalProd t (edgeEigen (n + L₀)
      (A (n + L₀) ω)) (n + L₀)) (fun ω => ∏ a, Tr a ω)
    (fun n => (hmeasX _).aestronglyMeasurable) (fun n ω => thermalProd_nonneg _ _ _) hint
    (fun n => (hL₀ (n + L₀) (by omega)).1) ?_ ?_
  · have hall : ∀ᵐ ω ∂P, ∀ a, Tendsto (fun L => thermalSum (t a) (edgeEigen L (A L ω)) L)
        atTop (𝓝 (Tr a ω)) := ae_all_iff.mpr hGS.2.2
    filter_upwards [hall] with ω hω
    exact (tendsto_finsetProd _ fun a _ => hω a).comp (tendsto_add_atTop_nat L₀)
  · intro ε hε
    refine ⟨(|K| + 1) / (4 * ε), fun n => ?_⟩
    have hM : 0 < (|K| + 1) / (4 * ε) := by positivity
    obtain ⟨_, hsq, hK'⟩ := hL₀ (n + L₀) (by omega)
    calc ∫ ω, max (thermalProd t (edgeEigen (n + L₀) (A (n + L₀) ω)) (n + L₀) -
          (|K| + 1) / (4 * ε)) 0 ∂P
        ≤ ∫ ω, thermalProd t (edgeEigen (n + L₀) (A (n + L₀) ω)) (n + L₀) ^ 2 /
            (4 * ((|K| + 1) / (4 * ε))) ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => le_max_right _ _)
            (hsq.div_const _) (ae_of_all _ fun ω => max_sub_le_sq_div hM)
      _ = (∫ ω, thermalProd t (edgeEigen (n + L₀) (A (n + L₀) ω)) (n + L₀) ^ 2 ∂P) /
            (4 * ((|K| + 1) / (4 * ε))) := integral_div _ _
      _ ≤ (|K| + 1) / (4 * ((|K| + 1) / (4 * ε))) := by
          gcongr
          linarith [le_abs_self K]
      _ = ε := by field_simp

end

end MellinAveraging.SAO

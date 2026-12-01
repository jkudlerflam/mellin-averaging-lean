import Mathlib
import MellinAveraging.I4.GrowthRenewal
import MellinAveraging.I4.GrowthTarget

/-!
# Proof of `UniformGaussGrowth` (PROOF.md §C, §F3)

`I4.integral_thermalRe_le` (Feynman–Kac/Jensen) reduces the Gaussian thermal product to rank-one
Trotter products with `μ' = λ_eff T`, `λ_eff = λ L^{1/3}`. With `θ = 4μ'√t/√σ_L = 4λ T√t ≲ λ/u`
(`√σ_L = L^{1/3}`), for `L ≥ L₀` we have `θ ≤ 1/16`, and the rank-one bounds of
`GrowthRenewal` give, at every number `m ≥ 2μ'T` of slices,

* `Σ_x [X_{a,x}^m]_{xx} ≤ 4 C_a` (`sum_diag_rkX_le`), `C_a = 16(2 + 2 log L/t_a)² + 2`;
* `[X_{b,x}^m]_{xx} ≤ 8/(√t_b √σ_L)` (`diag_rkX_le`), hence
  `Tr X_{b,x}^m ≤ Tr e^{-t_b H₀} + 1 ≤ C_b + 1` (`trace_rkX_le`).

So the Feynman–Kac/Jensen bound is at most `4 Π_b (C_b + 1)` (`growth_trot_le`), and
`log L/t'_b ≤ u²/β_b` makes this `K (1+u)^{4n}`.

* **`uniformGaussGrowth : UniformGaussGrowth`**.
-/

open Matrix NormedSpace Finset MeasureTheory Filter

namespace MellinAveraging.I4

noncomputable section

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag

/-! ### Elementary sums -/

lemma cube_le_eight_pow (q : ℕ) : (q + 1) ^ 3 ≤ 8 ^ q := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    calc (q + 1 + 1) ^ 3 ≤ (2 * (q + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (q + 1) ^ 3 := by ring
      _ ≤ 8 * 8 ^ q := Nat.mul_le_mul_left 8 ih
      _ = 8 ^ (q + 1) := by ring

lemma sum_cube_geom_le {θ : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ 1 / 16) (m : ℕ) :
    ∑ q ∈ range m, ((q : ℝ) + 1) ^ 3 * θ ^ q ≤ 2 := by
  refine le_trans (Finset.sum_le_sum fun q _ => ?_) (sum_geometric_two_le m)
  have h1 : ((q : ℝ) + 1) ^ 3 ≤ 8 ^ q := by exact_mod_cast cube_le_eight_pow q
  calc ((q : ℝ) + 1) ^ 3 * θ ^ q ≤ 8 ^ q * θ ^ q := mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 q)
    _ = (8 * θ) ^ q := (mul_pow _ _ _).symm
    _ ≤ (1 / 2) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q

/-- Free traces at the temperatures `s/(2(q+1))`. -/
lemma trace_exp_div_le {L : ℕ} (hL : 1 ≤ L) {s : ℝ} (hs : 0 < s) (q : ℕ) :
    trace (exp ((-(s / (2 * ((q : ℝ) + 1)))) • paperEdgeOp L)) ≤
      ((q : ℝ) + 1) ^ 2 * (16 * (2 + 2 * (Real.log L / s)) ^ 2 + 2) := by
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  refine (trace_exp_paperEdgeOp_le L hL (by positivity)).trans ?_
  have hℓ : 0 ≤ Real.log L / s := div_nonneg (Real.log_nonneg (by exact_mod_cast hL)) hs.le
  have e : Real.log L / (s / (2 * ((q : ℝ) + 1))) = 2 * ((q : ℝ) + 1) * (Real.log L / s) := by
    field_simp
  rw [e]
  have h1 : 2 + 2 * ((q : ℝ) + 1) * (Real.log L / s) ≤
      ((q : ℝ) + 1) * (2 + 2 * (Real.log L / s)) := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  have h2 : (2 + 2 * ((q : ℝ) + 1) * (Real.log L / s)) ^ 2 ≤
      (((q : ℝ) + 1) * (2 + 2 * (Real.log L / s))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  calc 16 * (2 + 2 * ((q : ℝ) + 1) * (Real.log L / s)) ^ 2 + 2
      ≤ 16 * (((q : ℝ) + 1) * (2 + 2 * (Real.log L / s))) ^ 2 + 2 * ((q : ℝ) + 1) ^ 2 := by
        linarith
    _ = ((q : ℝ) + 1) ^ 2 * (16 * (2 + 2 * (Real.log L / s)) ^ 2 + 2) := by ring

/-! ### Rank-one bounds summed over the sites -/

/-- **The diagonal of the marked boundary, summed over the sites**: `Σ_x [X^m]_{xx} ≤ 4C`. -/
lemma sum_diag_rkX_le {L : ℕ} (hL : 0 < L) {t μ θ : ℝ} (ht : 0 < t) (hμ : 0 ≤ μ) {m : ℕ}
    (hm : 1 ≤ m) (hδ : t / m * μ ≤ 1 / 2) (hθ : 4 * μ * √t / √(edgeScale L) ≤ θ)
    (hθ1 : θ ≤ 1 / 16) :
    ∑ x, ((rkX (paperEdgeOp L) (t / m) μ x) ^ m) x x ≤
      4 * (16 * (2 + 2 * (Real.log L / t)) ^ 2 + 2) := by
  have hθ0 : 0 ≤ θ := le_trans (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hμ)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hθ
  set C := 16 * (2 + 2 * (Real.log L / t)) ^ 2 + 2 with hC
  have hC0 : 0 ≤ C := by positivity
  calc ∑ x, ((rkX (paperEdgeOp L) (t / m) μ x) ^ m) x x
      ≤ ∑ x, 2 * ∑ q ∈ range m, ((q : ℝ) + 1) * θ ^ q *
          exp ((-(t / (2 * ((q : ℝ) + 1)))) • paperEdgeOp L) x x :=
        Finset.sum_le_sum fun x _ => rkX_paperEdgeOp_apply_le hL x ht hμ hm hδ hθ
    _ = 2 * ∑ q ∈ range m, ((q : ℝ) + 1) * θ ^ q *
          trace (exp ((-(t / (2 * ((q : ℝ) + 1)))) • paperEdgeOp L)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum]
        rfl
    _ ≤ 2 * ∑ q ∈ range m, ((q : ℝ) + 1) * θ ^ q * (((q : ℝ) + 1) ^ 2 * C) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (trace_exp_div_le hL ht q)
          (mul_nonneg (by positivity) (pow_nonneg hθ0 q))
    _ = 2 * C * ∑ q ∈ range m, ((q : ℝ) + 1) ^ 3 * θ ^ q := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ ≤ 2 * C * 2 := mul_le_mul_of_nonneg_left (sum_cube_geom_le hθ0 hθ1 m) (by positivity)
    _ = 4 * C := by ring

lemma sqrt_le_self_of_one_le {y : ℝ} (hy : 1 ≤ y) : √y ≤ y := by
  calc √y ≤ √(y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = y := Real.sqrt_sq (by linarith)

/-- **Uniform bound on one rank-one diagonal**: `[X^m]_{xx} ≤ 8/(√t √σ_L)`. -/
lemma diag_rkX_le {L : ℕ} (hL : 0 < L) (x : Fin L) {t μ θ : ℝ} (ht : 0 < t) (hμ : 0 ≤ μ)
    {m : ℕ} (hm : 1 ≤ m) (hδ : t / m * μ ≤ 1 / 2) (hθ : 4 * μ * √t / √(edgeScale L) ≤ θ)
    (hθ1 : θ ≤ 1 / 16) :
    ((rkX (paperEdgeOp L) (t / m) μ x) ^ m) x x ≤ 8 / (√t * √(edgeScale L)) := by
  have hθ0 : 0 ≤ θ := le_trans (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hμ)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hθ
  have hσ := edgeScale_pos hL
  have hst : 0 < √t * √(edgeScale L) := by positivity
  refine (rkX_paperEdgeOp_apply_le hL x ht hμ hm hδ hθ).trans ?_
  have hterm : ∀ q : ℕ, exp ((-(t / (2 * ((q : ℝ) + 1)))) • paperEdgeOp L) x x ≤
      ((q : ℝ) + 1) ^ 2 * (2 / (√t * √(edgeScale L))) := by
    intro q
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    refine (exp_paperEdgeOp_apply_le hL x (by positivity)).trans ?_
    have e : t / (2 * ((q : ℝ) + 1)) * edgeScale L = (t * edgeScale L) / (2 * ((q : ℝ) + 1)) := by
      ring
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_mul ht.le, one_div_div]
    have hs : √(2 * ((q : ℝ) + 1)) ≤ 2 * ((q : ℝ) + 1) := sqrt_le_self_of_one_le (by linarith)
    calc √(2 * ((q : ℝ) + 1)) / (√t * √(edgeScale L))
        ≤ 2 * ((q : ℝ) + 1) / (√t * √(edgeScale L)) := div_le_div_of_nonneg_right hs hst.le
      _ ≤ ((q : ℝ) + 1) ^ 2 * (2 / (√t * √(edgeScale L))) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hst]
          nlinarith
  calc 2 * ∑ q ∈ range m, ((q : ℝ) + 1) * θ ^ q *
        exp ((-(t / (2 * ((q : ℝ) + 1)))) • paperEdgeOp L) x x
      ≤ 2 * ∑ q ∈ range m, ((q : ℝ) + 1) * θ ^ q *
          (((q : ℝ) + 1) ^ 2 * (2 / (√t * √(edgeScale L)))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hterm q) (mul_nonneg (by positivity) (pow_nonneg hθ0 q))
    _ = 4 / (√t * √(edgeScale L)) * ∑ q ∈ range m, ((q : ℝ) + 1) ^ 3 * θ ^ q := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        field_simp
        ring
    _ ≤ 4 / (√t * √(edgeScale L)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_cube_geom_le hθ0 hθ1 m) (by positivity)
    _ = 8 / (√t * √(edgeScale L)) := by ring

/-- **The other boundaries**: `Tr X^m ≤ Tr e^{-tH₀} + 1`. -/
lemma trace_rkX_le {L : ℕ} (hL : 0 < L) (x : Fin L) {t μ θ : ℝ} (ht : 0 < t) (hμ : 0 ≤ μ)
    {m : ℕ} (hm : 1 ≤ m) (hδ : t / m * μ ≤ 1 / 2) (hθ : 4 * μ * √t / √(edgeScale L) ≤ θ)
    (hθ1 : θ ≤ 1 / 16) :
    trace ((rkX (paperEdgeOp L) (t / m) μ x) ^ m) ≤ trace (exp ((-t) • paperEdgeOp L)) + 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ0 : 0 ≤ t / m := (div_pos ht hm0).le
  have hK := sliceK_nonneg (paperEdgeOp_offdiag L hL) hδ0
  set φ' : Fin L → ℝ := fun j => Real.exp (t / m * μ * (Pi.single x 1 : Fin L → ℝ) j) with hφ'
  have hφφ : ∀ j, (fun _ => (1 : ℝ)) j ≤ φ' j := fun j => by
    simp only [hφ']
    refine Real.one_le_exp (mul_nonneg (mul_nonneg hδ0 hμ) ?_)
    simp only [Pi.single_apply]; split_ifs <;> norm_num
  have hx : ∀ j, j ≠ x → φ' j = (fun _ => (1 : ℝ)) j := fun j hj => by simp [hφ', hj]
  have h := trace_rankOne_sub_le hK (φ := fun _ => (1 : ℝ)) (φ' := φ') (fun _ => zero_le_one)
    hφφ x hx (Real.exp_pos _) hm
  have hX : sliceK (paperEdgeOp L) (t / m) * diagonal φ' = rkX (paperEdgeOp L) (t / m) μ x := by
    unfold rkX; rw [sliceD_rank_eq]
  have hK1 : sliceK (paperEdgeOp L) (t / m) * diagonal (fun _ => (1 : ℝ)) =
      sliceK (paperEdgeOp L) (t / m) := by
    rw [diagonal_one, mul_one]
  have hKm : (sliceK (paperEdgeOp L) (t / m)) ^ m = exp ((-t) • paperEdgeOp L) := by
    rw [sliceK_pow]; congr 2; field_simp
  rw [hX, hK1, hKm] at h
  have hφx : φ' x = Real.exp (t / m * μ) := by simp [hφ']
  rw [hφx] at h
  -- `m (1 - e^{-δμ}) ≤ mδμ = tμ`
  have hq : (Real.exp (t / m * μ) - 1) / Real.exp (t / m * μ) ≤ t / m * μ := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (-(t / m * μ))
    have h2 : Real.exp (t / m * μ) * Real.exp (-(t / m * μ)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (t / m * μ)).le
    nlinarith
  have hR := diag_rkX_le hL x ht hμ hm hδ hθ hθ1
  have hR0 : 0 ≤ ((rkX (paperEdgeOp L) (t / m) μ x) ^ m) x x :=
    pow_apply_nonneg (rkX_nonneg (paperEdgeOp_offdiag L hL) hδ0 μ x) m x x
  have hσ := edgeScale_pos hL
  have hst : 0 < √t * √(edgeScale L) := by
    have := Real.sqrt_pos.mpr ht; have := Real.sqrt_pos.mpr hσ; positivity
  have hmain : (m : ℝ) * ((Real.exp (t / m * μ) - 1) / Real.exp (t / m * μ)) *
      ((rkX (paperEdgeOp L) (t / m) μ x) ^ m) x x ≤ 1 := by
    calc (m : ℝ) * ((Real.exp (t / m * μ) - 1) / Real.exp (t / m * μ)) *
          ((rkX (paperEdgeOp L) (t / m) μ x) ^ m) x x
        ≤ (m : ℝ) * (t / m * μ) * (8 / (√t * √(edgeScale L))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hq hm0.le) hR hR0 ?_
          exact mul_nonneg hm0.le (mul_nonneg hδ0 hμ)
      _ = 2 * (4 * μ * √t / √(edgeScale L)) := by
          have hss : √t * √t = t := Real.mul_self_sqrt ht.le
          have hst' : 0 < √t := Real.sqrt_pos.mpr ht
          have hmt : (m : ℝ) * (t / m * μ) = t * μ := by field_simp
          have key : t / (√t * √(edgeScale L)) = √t / √(edgeScale L) := by
            calc t / (√t * √(edgeScale L)) = (√t * √t) / (√t * √(edgeScale L)) := by rw [hss]
              _ = √t / √(edgeScale L) := mul_div_mul_left _ _ hst'.ne'
          calc (m : ℝ) * (t / m * μ) * (8 / (√t * √(edgeScale L)))
              = 8 * μ * (t / (√t * √(edgeScale L))) := by rw [hmt]; ring
            _ = 8 * μ * (√t / √(edgeScale L)) := by rw [key]
            _ = 2 * (4 * μ * √t / √(edgeScale L)) := by ring
      _ ≤ 2 * θ := by linarith
      _ ≤ 1 := by linarith
  linarith

/-! ### The Feynman–Kac/Jensen bound at `m` slices -/

/-- **The rank-one Trotter products** of `integral_thermalRe_le` are at most
`4 Π_b (16(2 + 2 log L/t_b)² + 3)` once `θ ≤ 1/16` and `δ_b μ ≤ 1/2`. -/
theorem growth_trot_le {n L : ℕ} (hL : 0 < L) {t : Fin n → ℝ} (ht : ∀ a, 0 < t a)
    {μ θ : ℝ} (hμ : 0 ≤ μ) (hθ : ∀ a, 4 * μ * √(t a) / √(edgeScale L) ≤ θ) (hθ1 : θ ≤ 1 / 16)
    {m : ℕ} (hm : 1 ≤ m) (hδ : ∀ a, t a / m * μ ≤ 1 / 2) :
    ∑ x, ∑ a, t a / (∑ a, t a) * ((rkX (paperEdgeOp L) (t a / m) μ x) ^ m) x x *
        ∏ b ∈ Finset.univ.erase a, trace ((rkX (paperEdgeOp L) (t b / m) μ x) ^ m) ≤
      4 * ∏ b, (16 * (2 + 2 * (Real.log L / t b)) ^ 2 + 3) := by
  set C : Fin n → ℝ := fun b => 16 * (2 + 2 * (Real.log L / t b)) ^ 2 + 2 with hCdef
  have hC0 : ∀ b, 0 ≤ C b := fun b => by simp only [hCdef]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ0 : ∀ b, 0 ≤ t b / m := fun b => (div_pos (ht b) hm0).le
  have htrace : ∀ b x, trace ((rkX (paperEdgeOp L) (t b / m) μ x) ^ m) ≤ C b + 1 := by
    intro b x
    refine (trace_rkX_le hL x (ht b) hμ hm (hδ b) (hθ b) hθ1).trans ?_
    have h1 := trace_exp_paperEdgeOp_le L hL (ht b)
    have hℓ : 0 ≤ Real.log L / t b :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hL)) (ht b).le
    have h2 : (2 + Real.log L / t b) ^ 2 ≤ (2 + 2 * (Real.log L / t b)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    simp only [hCdef]
    linarith
  have htr0 : ∀ b x, 0 ≤ trace ((rkX (paperEdgeOp L) (t b / m) μ x) ^ m) := fun b x =>
    trace_nonneg_of (pow_apply_nonneg (rkX_nonneg (paperEdgeOp_offdiag L hL) (hδ0 b) μ x) m)
  have hR0 : ∀ a x, 0 ≤ ((rkX (paperEdgeOp L) (t a / m) μ x) ^ m) x x := fun a x =>
    pow_apply_nonneg (rkX_nonneg (paperEdgeOp_offdiag L hL) (hδ0 a) μ x) m x x
  have hT0 : 0 ≤ ∑ a, t a := Finset.sum_nonneg fun a _ => (ht a).le
  have hw0 : ∀ a, 0 ≤ t a / ∑ a, t a := fun a => div_nonneg (ht a).le hT0
  have hP0 : ∀ a, 0 ≤ ∏ b ∈ Finset.univ.erase a, (C b + 1) := fun a =>
    Finset.prod_nonneg fun b _ => by have := hC0 b; linarith
  rw [Finset.sum_comm]
  calc ∑ a, ∑ x, t a / (∑ a, t a) * ((rkX (paperEdgeOp L) (t a / m) μ x) ^ m) x x *
        ∏ b ∈ Finset.univ.erase a, trace ((rkX (paperEdgeOp L) (t b / m) μ x) ^ m)
      ≤ ∑ a, ∑ x, t a / (∑ a, t a) * ((rkX (paperEdgeOp L) (t a / m) μ x) ^ m) x x *
          ∏ b ∈ Finset.univ.erase a, (C b + 1) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw0 a) (hR0 a x))
        exact Finset.prod_le_prod₀ (fun b _ => htr0 b x) (fun b _ => htrace b x)
    _ = ∑ a, t a / (∑ a, t a) * (∑ x, ((rkX (paperEdgeOp L) (t a / m) μ x) ^ m) x x) *
          ∏ b ∈ Finset.univ.erase a, (C b + 1) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ a, t a / (∑ a, t a) * (4 * C a) * ∏ b ∈ Finset.univ.erase a, (C b + 1) := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hw0 a)) (hP0 a)
        exact sum_diag_rkX_le hL (ht a) hμ hm (hδ a) (hθ a) hθ1
    _ ≤ ∑ a, t a / (∑ a, t a) * (4 * ∏ b, (C b + 1)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ (fun b => C b + 1) (Finset.mem_univ a)]
        have h1 : C a ≤ C a + 1 := by linarith
        calc t a / (∑ a, t a) * (4 * C a) * ∏ b ∈ Finset.univ.erase a, (C b + 1)
            ≤ t a / (∑ a, t a) * (4 * (C a + 1)) * ∏ b ∈ Finset.univ.erase a, (C b + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (hw0 a)) (hP0 a)
          _ = t a / (∑ a, t a) * (4 * ((C a + 1) * ∏ b ∈ Finset.univ.erase a, (C b + 1))) := by
              ring
    _ = (∑ a, t a) / (∑ a, t a) * (4 * ∏ b, (C b + 1)) := by
        rw [← Finset.sum_mul, Finset.sum_div]
    _ ≤ 1 * (4 * ∏ b, (C b + 1)) := by
        refine mul_le_mul_of_nonneg_right (div_self_le_one _) ?_
        exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun b _ => by have := hC0 b; linarith)
    _ = 4 * ∏ b, (16 * (2 + 2 * (Real.log L / t b)) ^ 2 + 3) := by
        rw [one_mul]
        congr 2
        funext b
        simp only [hCdef]
        ring

/-! ### Edge-scale arithmetic -/

lemma sqrt_edgeScale (L : ℕ) : √(edgeScale L) = (L : ℝ) ^ ((1 : ℝ) / 3) := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  unfold edgeScale
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_add' hL (by norm_num),
    ← Real.rpow_mul hL]
  norm_num

lemma logb_ge_of_le {L : ℕ} {x : ℝ} (h : (2 : ℝ) ^ x ≤ L) : x ≤ Real.logb 2 L := by
  have hL : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) h
  rw [Real.le_logb_iff_rpow_le (by norm_num) hL]
  exact h

/-- The edge temperature scale `v = (2/u)^{2/3}`: `2/u ≤ v` and `v √v = 2/u` for `u ≥ 2`. -/
lemma tempScale_facts {u : ℝ} (hu : 2 ≤ u) :
    0 < (2 / u) ^ ((2 : ℝ) / 3) ∧ 2 / u ≤ (2 / u) ^ ((2 : ℝ) / 3) ∧
      (2 / u) ^ ((2 : ℝ) / 3) * √((2 / u) ^ ((2 : ℝ) / 3)) = 2 / u := by
  have hu0 : 0 < u := by linarith
  have h2u0 : 0 < 2 / u := by positivity
  have h2u1 : 2 / u ≤ 1 := by rw [div_le_one hu0]; linarith
  set v := (2 / u) ^ ((2 : ℝ) / 3) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos h2u0 _
  have hv3 : v ^ 3 = (2 / u) ^ 2 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul h2u0.le]; norm_num
  refine ⟨hv0, ?_, ?_⟩
  · have := Real.rpow_le_rpow_of_exponent_ge h2u0 h2u1 (show (2 : ℝ) / 3 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  · have h1 : (v * √v) ^ 2 = (2 / u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hv0.le, ← hv3]; ring
    have h2 : 0 ≤ v * √v := by positivity
    exact (sq_eq_sq₀ h2 h2u0.le).mp h1

/-- `θ = 4λ' T √t ≤ 1/16` once `u ≥ 256 λ' βs √(2βs)`. -/
lemma theta_le {lam' βs u v T ta : ℝ} (hlam : 1 ≤ lam') (hβs : 0 ≤ βs) (hu : 0 < u)
    (hv : 0 < v) (hvv : v * √v = 2 / u) (_hT0 : 0 ≤ T) (hT : T ≤ 2 * βs * v) (hta : ta ≤ 2 * βs * v)
    (hU : 256 * lam' * βs * √(2 * βs) ≤ u) :
    4 * lam' * (T * √ta) ≤ 1 / 16 := by
  have hsq : √ta ≤ √(2 * βs) * √v := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hTs : T * √ta ≤ 2 * βs * √(2 * βs) * (2 / u) := by
    calc T * √ta ≤ (2 * βs * v) * (√(2 * βs) * √v) :=
          mul_le_mul hT hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * βs * √(2 * βs) * (v * √v) := by ring
      _ = 2 * βs * √(2 * βs) * (2 / u) := by rw [hvv]
  have hfin : 4 * lam' * (2 * βs * √(2 * βs) * (2 / u)) ≤ 1 / 16 := by
    rw [show 4 * lam' * (2 * βs * √(2 * βs) * (2 / u)) =
      16 * (lam' * βs * √(2 * βs)) / u by ring, div_le_iff₀ hu]
    linarith
  calc 4 * lam' * (T * √ta) ≤ 4 * lam' * (2 * βs * √(2 * βs) * (2 / u)) :=
        mul_le_mul_of_nonneg_left hTs (by linarith)
    _ ≤ 1 / 16 := hfin

/-- The trace factor as a polynomial in `u`: with `log L ≤ u` and `t ≥ β/u`,
`16(2 + 2 log L/t)² + 3 ≤ (16(2 + 2/β)² + 3)(1+u)⁴`. -/
lemma trace_factor_le {ℓ u β t : ℝ} (hβ : 0 < β) (hu : 0 < u) (ht : β / u ≤ t) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ u) :
    16 * (2 + 2 * (ℓ / t)) ^ 2 + 3 ≤ (16 * (2 + 2 / β) ^ 2 + 3) * (1 + u) ^ 4 := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hdiv : ℓ / t ≤ u ^ 2 / β := by
    rw [div_le_div_iff₀ ht0 hβ]
    have h3 : β ≤ u * t := by rw [div_le_iff₀ hu] at ht; linarith
    calc ℓ * β ≤ u * β := mul_le_mul_of_nonneg_right hℓ hβ.le
      _ ≤ u * (u * t) := mul_le_mul_of_nonneg_left h3 hu.le
      _ = u ^ 2 * t := by ring
  have h1 : 2 + 2 * (ℓ / t) ≤ (2 + 2 / β) * (1 + u) ^ 2 := by
    have e : (2 + 2 / β) * (1 + u) ^ 2 = 2 * (1 + u) ^ 2 + 2 * ((1 + u) ^ 2 / β) := by ring
    rw [e]
    have h4 : u ^ 2 / β ≤ (1 + u) ^ 2 / β := div_le_div_of_nonneg_right (by nlinarith) hβ.le
    have h5 : (1 : ℝ) ≤ (1 + u) ^ 2 := by nlinarith
    linarith
  have h0 : 0 ≤ 2 + 2 * (ℓ / t) := by have := div_nonneg hℓ0 ht0.le; linarith
  have h2 : (2 + 2 * (ℓ / t)) ^ 2 ≤ ((2 + 2 / β) * (1 + u) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (1 : ℝ) ≤ (1 + u) ^ 4 := one_le_pow₀ (by linarith)
  calc 16 * (2 + 2 * (ℓ / t)) ^ 2 + 3
      ≤ 16 * ((2 + 2 / β) * (1 + u) ^ 2) ^ 2 + 3 * (1 + u) ^ 4 := by linarith
    _ = (16 * (2 + 2 / β) ^ 2 + 3) * (1 + u) ^ 4 := by ring

/-! ### The uniform growth estimate -/

/-- **`UniformGaussGrowth`**: for Gaussian site noise with covariance at most `λ` times lattice
white noise and temperatures `t'_a ∈ [τ_a/2, 2τ_a]`,
`E_g Π_a Tr e^{-t'_a (H₀ + diag U)} ≤ K (1 + log₂ L)^A` uniformly in `L ≥ L₀`. -/
theorem uniformGaussGrowth : UniformGaussGrowth := by
  intro n β hβ lam
  set lam' : ℝ := max lam 1 with hlam'
  have hlam'1 : 1 ≤ lam' := le_max_right _ _
  set βs : ℝ := ∑ a, β a with hβs
  have hβs0 : 0 ≤ βs := Finset.sum_nonneg fun a _ => (hβ a).le
  set U₁ : ℝ := 256 * lam' * βs * √(2 * βs) + 2 with hU₁
  set K : ℝ := 4 * ∏ b, (16 * (2 + 2 / β b) ^ 2 + 3) with hK
  refine ⟨K, 4 * n, ⌈(2 : ℝ) ^ U₁⌉₊ + 4, fun L hL Λ _ _ M hcov t' ht' => ?_⟩
  -- basic facts about `L`
  have hL4 : 4 ≤ L := le_trans (Nat.le_add_left 4 _) hL
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  set u : ℝ := Real.logb 2 L with hu
  have hu2 : 2 ≤ u := by
    refine logb_ge_of_le ?_
    have : ((4 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL4
    norm_num at this ⊢; linarith
  have huU : U₁ ≤ u := by
    refine logb_ge_of_le ?_
    have h1 : (2 : ℝ) ^ U₁ ≤ ⌈(2 : ℝ) ^ U₁⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(2 : ℝ) ^ U₁⌉₊ : ℕ) : ℝ) ≤ L := by
      have : ⌈(2 : ℝ) ^ U₁⌉₊ ≤ L := le_trans (Nat.le_add_right _ 4) hL
      exact_mod_cast this
    linarith
  have hu0 : 0 < u := by linarith
  -- the case of no boundaries
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [thermalRe, Finset.univ_eq_empty, Finset.prod_empty, integral_const,
      probReal_univ, smul_eq_mul, mul_one]
    have hK4 : K = 4 := by simp [hK]
    rw [hK4]
    push_cast
    rw [mul_zero, Real.rpow_zero]
    norm_num
  -- the temperatures
  obtain ⟨hv0, hvge, hvv⟩ := tempScale_facts hu2
  set v : ℝ := (2 / u) ^ ((2 : ℝ) / 3) with hv
  have hτ : ∀ a, EdgeBounds.paperTau (β a) L = β a * v := fun a => rfl
  have ht'lo : ∀ a, β a * v / 2 ≤ t' a := fun a => by rw [← hτ]; exact (ht' a).1
  have ht'hi : ∀ a, t' a ≤ 2 * (β a * v) := fun a => by rw [← hτ]; exact (ht' a).2
  have ht'0 : ∀ a, 0 < t' a := fun a => lt_of_lt_of_le (by have := hβ a; positivity) (ht'lo a)
  set T : ℝ := ∑ a, t' a with hTdef
  have hT0 : 0 < T := by
    have : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    exact lt_of_lt_of_le (ht'0 ⟨0, hn⟩) (Finset.single_le_sum (fun a _ => (ht'0 a).le) this)
  have hβle : ∀ a, β a ≤ βs := fun a =>
    Finset.single_le_sum (f := β) (fun b _ => (hβ b).le) (Finset.mem_univ a)
  have hTle : T ≤ 2 * βs * v := by
    calc T ≤ ∑ a, 2 * (β a * v) := Finset.sum_le_sum fun a _ => ht'hi a
      _ = 2 * βs * v := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  -- the covariance and the Feynman–Kac parameters
  set lamE : ℝ := lam' * (L : ℝ) ^ ((1 : ℝ) / 3) with hlamE
  have hL3 : 0 < (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hLr _
  have hlamE0 : 0 < lamE := mul_pos (by linarith) hL3
  have hcov' : ∀ ℓ : Fin L → ℝ, covQ M ℓ ≤ lamE * ∑ i, ℓ i ^ 2 := by
    intro ℓ
    refine (hcov ℓ).trans ?_
    have hs : 0 ≤ ∑ i, ℓ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have : lam ≤ lam' := le_max_left _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hL3.le) hs
  set μ' : ℝ := lamE * T with hμ'
  have hμ'0 : 0 ≤ μ' := (mul_pos hlamE0 hT0).le
  have hμ : (1 : ℝ) ^ 2 * lamE * (∑ a, t' a) / 2 < μ' := by
    rw [one_pow, one_mul, ← hTdef, hμ']
    linarith [mul_pos hlamE0 hT0]
  -- `θ ≤ 1/16`
  have hθ : ∀ a, 4 * μ' * √(t' a) / √(edgeScale L) ≤ 1 / 16 := by
    intro a
    have e : 4 * μ' * √(t' a) / √(edgeScale L) = 4 * lam' * (T * √(t' a)) := by
      rw [sqrt_edgeScale, hμ', hlamE]; field_simp
    rw [e]
    refine theta_le hlam'1 hβs0 hu0 hv0 hvv hT0.le hTle ?_ (by linarith)
    have := ht'hi a; have := hβle a; have := hv0
    nlinarith
  -- the Feynman–Kac/Jensen bound
  have hFK := integral_thermalRe_le (paperEdgeOp_offdiag L hLpos) (fun a => (ht'0 a).le)
    (by rw [← hTdef]; exact hT0) M hcov' 1 hμ
    (B := 4 * ∏ b, (16 * (2 + 2 * (Real.log L / t' b)) ^ 2 + 3)) (by
      rw [eventually_atTop]
      refine ⟨⌈2 * μ' * T⌉₊ + 1, fun m hm => ?_⟩
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) hm
      have hmr : 2 * μ' * T ≤ m := by
        have h1 : 2 * μ' * T ≤ ⌈2 * μ' * T⌉₊ := Nat.le_ceil _
        have h2 : ((⌈2 * μ' * T⌉₊ : ℕ) : ℝ) ≤ m := by
          exact_mod_cast le_trans (Nat.le_add_right _ 1) hm
        linarith
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      refine growth_trot_le hLpos ht'0 hμ'0 hθ le_rfl hm1 fun a => ?_
      have hta : t' a ≤ T := Finset.single_le_sum (fun b _ => (ht'0 b).le) (Finset.mem_univ a)
      rw [div_mul_eq_mul_div, div_le_iff₀ hm0]
      have := mul_le_mul_of_nonneg_left hta hμ'0
      linarith)
  simp only [one_mul] at hFK
  refine hFK.trans ?_
  -- polynomial bound in `u`
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlogL : Real.log L = u * Real.log 2 := by
    rw [hu, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  have hℓ0 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hLpos)
  have hℓu : Real.log L ≤ u := by
    rw [hlogL]; have := mul_le_mul_of_nonneg_left hlog2 hu0.le; linarith
  have hfac : ∀ b, 16 * (2 + 2 * (Real.log L / t' b)) ^ 2 + 3 ≤
      (16 * (2 + 2 / β b) ^ 2 + 3) * (1 + u) ^ 4 := by
    intro b
    refine trace_factor_le (hβ b) hu0 ?_ hℓ0 hℓu
    have h1 := ht'lo b
    have h2 : β b * (2 / u) ≤ β b * v := mul_le_mul_of_nonneg_left hvge (hβ b).le
    calc β b / u = β b * (2 / u) / 2 := by ring
      _ ≤ t' b := by linarith
  calc 4 * ∏ b, (16 * (2 + 2 * (Real.log L / t' b)) ^ 2 + 3)
      ≤ 4 * ∏ b, ((16 * (2 + 2 / β b) ^ 2 + 3) * (1 + u) ^ 4) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun b _ => by positivity)
          (fun b _ => hfac b)) (by norm_num)
    _ = K * (1 + u) ^ (4 * (n : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul, show (4 * (n : ℝ)) = ((4 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
          hK]
        ring

end

end MellinAveraging.I4

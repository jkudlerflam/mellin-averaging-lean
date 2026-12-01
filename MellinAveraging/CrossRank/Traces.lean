import Mathlib
import MellinAveraging.CrossRank.Compare
import MellinAveraging.CrossRank.Eventually

/-!
# The thermal traces of the corner: bounds at complex coupling and real values

`notes/crossrank/PROOF.md` §3, §4.3.

* `norm_trace_corner_le`: `|Tr e^{-t(H + z𝒩)}| ≤ e^{3t|z|M} Tr e^{-tH}` (complex `z`).
* `nearZDE_ofReal`: at real coupling, `𝔷_N(a; x)` is the real product of real traces.
* `differentiable_nearZDE`.
* `trace_corner_le`: `Tr e^{-t(H + x𝒩)} ≤ e^{3t} Tr e^{-tH}` for `0 ≤ x`, `xM ≤ 1`.
* `free_trace_quarter_le`: `Tr e^{-τ_N(β) H/4} ≤ 6 (1 + 4/β)^{3/2} (1 + log₂ N)^{5/2}`.
* **`abs_trace_corner_sub_le`**: the real-coupling traces of two ranks differ by
  `C_cmp ρ Tr e^{-τ_L H^L/4} + truncErr_L + truncErr_{L_r}`.
-/

open Matrix NormedSpace Finset

noncomputable section

namespace MellinAveraging.CrossRank

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.TridiagDE
  MellinAveraging.WhiteNoiseLimit.CornerInputs

variable {N D : ℕ} {a : Fin (D + D) → ℝ}

/-! ### Complex coupling -/

lemma nearNoiseAbs_band (i j : Fin N) (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    (nearNoiseDE N D a).map (fun x => |x|) i j = 0 := by
  rw [Matrix.map_apply]
  unfold nearNoiseDE
  rw [tridiag_band _ _ i j h, abs_zero]

lemma nearNoiseAbs_isHermitian (N D : ℕ) (a : Fin (D + D) → ℝ) :
    ((nearNoiseDE N D a).map (fun x => |x|)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [transpose_apply, Matrix.map_apply, Matrix.map_apply]
  have h := (nearNoiseDE_isHermitian N D a).eq
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have h2 := congrFun (congrFun h i) j
  rw [transpose_apply] at h2
  rw [h2]

lemma quadForm_nearNoiseAbs_le {M : ℝ} (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (ψ : Fin N → ℝ) :
    ψ ⬝ᵥ ((nearNoiseDE N D a).map (fun x => |x|) *ᵥ ψ) ≤ 3 * M * (ψ ⬝ᵥ ψ) :=
  (le_abs_self _).trans (abs_quadForm_le_of_band _ (fun i j h => nearNoiseAbs_band i j h)
    (fun i j => by rw [Matrix.map_apply, abs_abs]; exact abs_nearNoiseDE_le hM0 ha i j) ψ)

lemma dot_self_nonneg (ψ : Fin N → ℝ) : 0 ≤ ψ ⬝ᵥ ψ := by
  simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _

/-- `|Tr e^{-t(H + z𝒩)}| ≤ e^{3t|z|M} Tr e^{-tH}`. -/
theorem norm_trace_corner_le (hN : 0 < N) {M : ℝ} (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M)
    (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖trace (exp ((-(t : ℂ)) • ((paperEdgeOp N).map (fun x : ℝ => (x : ℂ)) +
        z • (nearNoiseDE N D a).map (fun x : ℝ => (x : ℂ)))))‖ ≤
      Real.exp (3 * (t * (‖z‖ * M))) * trace (exp ((-t) • paperEdgeOp N)) := by
  refine (norm_trace_exp_complex_le _ _ (paperEdgeOp_offdiag N hN) z ht).trans ?_
  have hH := paperEdgeOp_isHermitian N
  have hA := nearNoiseAbs_isHermitian N D a
  refine trace_exp_le_of_quadForm ((hH.sub (hA.smul (IsSelfAdjoint.all _))).smul
    (IsSelfAdjoint.all _)) (hH.smul (IsSelfAdjoint.all _)) fun ψ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 := quadForm_nearNoiseAbs_le (N := N) hM0 ha ψ
  have h2 := dot_self_nonneg ψ
  have hz := norm_nonneg z
  have : t * (‖z‖ * (ψ ⬝ᵥ ((nearNoiseDE N D a).map (fun x => |x|) *ᵥ ψ))) ≤
      t * (‖z‖ * (3 * M * (ψ ⬝ᵥ ψ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hz) ht
  nlinarith

/-- `𝔷_N(a; z)` is entire. -/
theorem differentiable_nearZDE {n : ℕ} (β : Fin n → ℝ) (N D : ℕ) (a : Fin (D + D) → ℝ) :
    Differentiable ℂ (nearZDE β N D a) := by
  intro z
  unfold nearZDE thermalZM
  exact DifferentiableAt.fun_finsetProd fun b _ =>
    differentiable_thermalTrace (paperEdgeOp N) (nearNoiseDE N D a) _ z

/-- At real coupling `𝔷_N(a; x)` is the product of the real thermal traces. -/
theorem nearZDE_ofReal {n : ℕ} (β : Fin n → ℝ) (N D : ℕ) (a : Fin (D + D) → ℝ) (x : ℝ) :
    nearZDE β N D a (x : ℂ) = ((∏ b, trace (exp ((-EdgeBounds.paperTau (β b) N) •
      (paperEdgeOp N + x • nearNoiseDE N D a))) : ℝ) : ℂ) := by
  unfold nearZDE thermalZM
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun b _ => trace_exp_map_ofReal _ _ _ _

/-- `|𝔷_N(a; z)| ≤ Π_b e^{3τ_b|z|M} Tr e^{-τ_b H}`. -/
theorem norm_nearZDE_le {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ b, 0 < β b) (hN : 2 ≤ N) {M : ℝ}
    (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (z : ℂ) :
    ‖nearZDE β N D a z‖ ≤ ∏ b, (Real.exp (3 * (EdgeBounds.paperTau (β b) N * (‖z‖ * M))) *
      trace (exp ((-EdgeBounds.paperTau (β b) N) • paperEdgeOp N))) := by
  unfold nearZDE thermalZM
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ =>
    norm_trace_corner_le (by omega) hM0 ha z (paperTau_pos (hβ b) hN).le

/-! ### Real coupling -/

lemma paperEdgeOp_quadForm_nonneg (N : ℕ) (ψ : Fin N → ℝ) : 0 ≤ ψ ⬝ᵥ (paperEdgeOp N *ᵥ ψ) := by
  rw [paperEdgeOp_quadForm]
  exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (paperBond_nonneg N j) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (paperPot_nonneg N i) (sq_nonneg _))

/-- `Tr e^{-tH} ≤ Tr e^{-tH/4}`. -/
lemma trace_free_le_quarter (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    trace (exp ((-t) • paperEdgeOp N)) ≤ trace (exp ((-(t / 4)) • paperEdgeOp N)) := by
  have hH := paperEdgeOp_isHermitian N
  have := trace_exp_le_of_quadForm (C := 0) (hH.smul (IsSelfAdjoint.all (-t)))
    (hH.smul (IsSelfAdjoint.all (-(t / 4)))) fun ψ => by
      rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have := paperEdgeOp_quadForm_nonneg N ψ
      nlinarith
  simpa using this

/-- `Tr e^{-t(H + x𝒩)} ≤ e^{3t} Tr e^{-tH}` for `0 ≤ x`, `xM ≤ 1`. -/
lemma trace_corner_le {M x : ℝ} (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (hx : 0 ≤ x)
    (hxM : x * M ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    trace (exp ((-t) • (paperEdgeOp N + x • nearNoiseDE N D a))) ≤
      Real.exp (3 * t) * trace (exp ((-t) • paperEdgeOp N)) := by
  have hH := paperEdgeOp_isHermitian N
  refine trace_exp_le_of_quadForm ((corner_isHermitian x).smul (IsSelfAdjoint.all _))
    (hH.smul (IsSelfAdjoint.all _)) fun ψ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 := abs_quadForm_le_of_band (nearNoiseDE N D a)
    (fun i j h => by unfold nearNoiseDE; exact tridiag_band _ _ i j h)
    (abs_nearNoiseDE_le hM0 ha) ψ
  have h2 := dot_self_nonneg ψ
  have h3 : -(x * (ψ ⬝ᵥ (nearNoiseDE N D a *ᵥ ψ))) ≤ 3 * (ψ ⬝ᵥ ψ) := by
    have := (abs_le.mp h1).1
    have : x * (-(3 * M * (ψ ⬝ᵥ ψ))) ≤ x * (ψ ⬝ᵥ (nearNoiseDE N D a *ᵥ ψ)) :=
      mul_le_mul_of_nonneg_left this hx
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 ht]

/-- The free-trace bound at the quarter temperature. -/
lemma free_trace_quarter_le {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N)
    (hcond : 4 * (freeE (β / 2) N + 1) ≤ (N : ℝ) ^ ((2 : ℝ) / 3)) :
    trace (exp ((-(EdgeBounds.paperTau β N / 4)) • paperEdgeOp N)) ≤
      6 * ((1 + 4 / β) * √(1 + 4 / β)) * (1 + Real.logb 2 N) ^ ((5 : ℝ) / 2) := by
  have hb : 0 < β / 2 := by linarith
  have e : EdgeBounds.paperTau β N / 4 = EdgeBounds.paperTau (β / 2) N / 2 := by
    unfold EdgeBounds.paperTau; ring
  rw [e]
  refine (free_trace_paperTau hb hN hcond).trans ?_
  have h := freeE_poly hb (L := N) (by omega)
  rwa [show 2 / (β / 2) = 4 / β by field_simp; ring] at h

/-! ### Two ranks at real coupling -/

/-- **The real-coupling thermal traces of two ranks**: for `ρ ≤ 1/64`, cut depth `D'` with
`D + 1 ≤ D'`, `2D' ≤ L, L_r`, `4D ≤ L, L_r`, temperatures `≤ 1`:
`|T_{L_r}(x) - T_L(x)| ≤ C_cmp ρ Tr e^{-τ_L H^L/4} + truncErr_L + truncErr_{L_r}`. -/
theorem abs_trace_corner_sub_le {β : ℝ} (hβ : 0 < β) {L Lr D' : ℕ}
    {M x : ℝ} (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (hx : 0 ≤ x) (hxM : x * M ≤ 1)
    (hL4 : 4 ≤ L) (hLr4 : 4 ≤ Lr) (hDD : D + 1 ≤ D') (h1 : 2 * D' ≤ L) (h2 : 2 * D' ≤ Lr)
    (h4L : 4 * D ≤ L) (h4Lr : 4 * D ≤ Lr)
    (hw : 2 * |(L : ℝ) - Lr| ≤ Lr) (hρ : rho L Lr ≤ 1 / 64)
    (hτL : EdgeBounds.paperTau β L ≤ 1) (hτr : EdgeBounds.paperTau β Lr ≤ 1) :
    |trace (exp ((-EdgeBounds.paperTau β Lr) • (paperEdgeOp Lr + x • nearNoiseDE Lr D a))) -
      trace (exp ((-EdgeBounds.paperTau β L) • (paperEdgeOp L + x • nearNoiseDE L D a)))| ≤
      Ccmp * rho L Lr * trace (exp ((-(EdgeBounds.paperTau β L / 4)) • paperEdgeOp L)) +
        truncErr L D' (EdgeBounds.paperTau β L) + truncErr Lr D' (EdgeBounds.paperTau β Lr) := by
  have hτL0 := (paperTau_pos hβ (by omega : 2 ≤ L)).le
  have hτr0 := (paperTau_pos hβ (by omega : 2 ≤ Lr)).le
  have hcmp := abs_trace_top_sub_le hβ a hM0 ha hx hxM (by omega) (by omega) h1 h2 hw hρ hτL hτr
  have hlowL := trace_top_le_trace (a := a) (N := L) (D' := D') (by omega) x
    (EdgeBounds.paperTau β L)
  have hlowr := trace_top_le_trace (a := a) (N := Lr) (D' := D') (by omega) x
    (EdgeBounds.paperTau β Lr)
  have hupL := trace_le_trace_top_add (a := a) hDD h1 h4L hL4 hM0 ha hx hxM hτL0 hτL
  have hupr := trace_le_trace_top_add (a := a) hDD h2 h4Lr hLr4 hM0 ha hx hxM hτr0 hτr
  have hfree := trace_top_le_trace (a := a) (N := L) (D' := D') (by omega) 0
    (EdgeBounds.paperTau β L / 4)
  simp only [zero_smul, add_zero] at hfree
  have hC : 0 ≤ Ccmp * rho L Lr := mul_nonneg (by unfold Ccmp; positivity) (rho_nonneg L Lr)
  have hfree' := mul_le_mul_of_nonneg_left hfree hC
  rw [abs_le] at hcmp ⊢
  constructor <;> nlinarith [hcmp.1, hcmp.2]

end MellinAveraging.CrossRank

import MellinAveraging.Hermite.EdgeLimit

/-!
# Hermite functions in the paper's GUE normalisation

The paper normalises the GUE by `⟨G_ii²⟩ = ⟨|G_ij|²⟩ = 1`, so the eigenvalue density is
`∝ Π_{i<j} |λ_i - λ_j|² e^{-Σ λ_i²/2}`, the spectral edge of `G_L` sits at `2√L`, and the
Hermite functions are (App. A)

  `φ_j(X) = He_j(X) e^{-X²/4} / ((2π)^{1/4} √(j!))`        (`gueHermiteFun`)

with probabilists' `He_j` (Mathlib's `Polynomial.hermite`). The eigenvalue variable `X = λ` is
`√2` times the physicists' variable of `MellinAveraging/Hermite/Functions.lean`:

  `φ_j(X) = 2^{-1/4} ψ_j(X/√2)`                              (`gueHermiteFun_eq`).

Paper edge variables: outward `X_r(x) = 2√r + r^{-1/6} x` (`paperEdgePoint`), and the reflected
coordinate `ξ = L^{1/6}(2√L - λ)` of eq. (xi) equals `-x` (`paper_reflected_coordinate`).
Exact identities:
* `X_r(x)/√2 = √(2r) + 2^{-1/2} r^{-1/6} x` is the physicists' edge point (`paperEdgePoint_div`);
* `r^{1/12} φ_r(X_r(x)) = u_r(x)`, the rescaled function of `EdgeLimit.lean`
  (`paper_edgeFun_eq`);
* `r^{-1/6} K^{GUE}_r(X_r(x), X_r(y)) = σ_r K_r(…)` is `edgeKernel r x y`, the paper's
  `\widehat K_r(x,y)` of eq. (Akernel) (`paper_edgeKernel_eq`).

`paper_edge_limit_of_matching` restates the edge theorem of `EdgeLimit.lean` in these variables.
-/

open Real Set Finset MeasureTheory

noncomputable section

namespace MellinAveraging.Hermite

/-- The paper's GUE Hermite function `φ_j(X) = He_j(X) e^{-X²/4} / ((2π)^{1/4} √(j!))`. -/
def gueHermiteFun (j : ℕ) (X : ℝ) : ℝ :=
  He j X * Real.exp (-(X ^ 2) / 4) / ((2 * π) ^ (1 / 4 : ℝ) * √(j.factorial : ℝ))

/-- The paper's Hermite kernel `K_r(X,Y) = Σ_{j<r} φ_j(X) φ_j(Y)`. -/
def gueKernel (r : ℕ) (X Y : ℝ) : ℝ := ∑ j ∈ range r, gueHermiteFun j X * gueHermiteFun j Y

theorem two_rpow_neg_quarter_sq : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2 ^ (-(1 / 4 : ℝ)) = (√2)⁻¹ := by
  rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]
  norm_num

theorem sqrt_two_inv_eq_rpow : (√2)⁻¹ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num)]

/-- `φ_j(X) = 2^{-1/4} ψ_j(X/√2)`. -/
theorem gueHermiteFun_eq (j : ℕ) (X : ℝ) :
    gueHermiteFun j X = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * hermiteFun j (X / √2) := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hpi : (0 : ℝ) ≤ π := Real.pi_pos.le
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have h1 : √2 * (X / √2) = X := by field_simp
  have h2 : -(X / √2) ^ 2 / 2 = -(X ^ 2) / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  have h3 : (2 * π) ^ (1 / 4 : ℝ) * √(j.factorial : ℝ) =
      (2 : ℝ) ^ (1 / 4 : ℝ) * √(√π * (j.factorial : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hpi, Real.sqrt_mul (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow (√π), Real.sqrt_eq_rpow π, ← Real.rpow_mul hpi]
    norm_num; ring
  rw [gueHermiteFun, hermiteFun, h1, h2, h3, hfConst, Real.rpow_neg (by norm_num)]
  field_simp

/-- **Orthonormality in the paper's normalisation**: `∫ φ_j φ_k dX = δ_{jk}`. -/
theorem integral_gueHermiteFun_mul (j k : ℕ) :
    ∫ X, gueHermiteFun j X * gueHermiteFun k X = if j = k then 1 else 0 := by
  have e : (fun X => gueHermiteFun j X * gueHermiteFun k X) =
      fun X => (√2)⁻¹ * (fun x => hermiteFun j x * hermiteFun k x) (X / √2) := by
    funext X
    rw [gueHermiteFun_eq, gueHermiteFun_eq, ← two_rpow_neg_quarter_sq]
    ring
  rw [e, integral_const_mul, Measure.integral_comp_div (fun x => hermiteFun j x * hermiteFun k x),
    integral_hermiteFun_mul, smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < √2),
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- `K^{GUE}_r(X,Y) = 2^{-1/2} K_r(X/√2, Y/√2)`. -/
theorem gueKernel_eq (r : ℕ) (X Y : ℝ) :
    gueKernel r X Y = (√2)⁻¹ * hermiteKernel r (X / √2) (Y / √2) := by
  rw [gueKernel, hermiteKernel, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [gueHermiteFun_eq, gueHermiteFun_eq, ← two_rpow_neg_quarter_sq]
  ring

/-- **Christoffel–Darboux in the paper's normalisation**:
`(X - Y) K^{GUE}_r(X,Y) = √r (φ_r(X) φ_{r-1}(Y) - φ_{r-1}(X) φ_r(Y))`. -/
theorem sub_mul_gueKernel (r : ℕ) (X Y : ℝ) :
    (X - Y) * gueKernel r X Y =
      √(r : ℝ) * (gueHermiteFun r X * gueHermiteFun (r - 1) Y -
        gueHermiteFun (r - 1) X * gueHermiteFun r Y) := by
  have h := sub_mul_hermiteKernel r (X / √2) (Y / √2)
  have hs2 : (0 : ℝ) < √2 := by positivity
  rw [gueKernel_eq, gueHermiteFun_eq, gueHermiteFun_eq, gueHermiteFun_eq, gueHermiteFun_eq]
  have q := two_rpow_neg_quarter_sq
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)] at h
  have e1 : (X - Y) * ((√2)⁻¹ * hermiteKernel r (X / √2) (Y / √2)) =
      (X / √2 - Y / √2) * hermiteKernel r (X / √2) (Y / √2) := by
    field_simp
  rw [e1, h]
  have e2 : √(r : ℝ) *
      ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * hermiteFun r (X / √2) *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * hermiteFun (r - 1) (Y / √2)) -
        (2 : ℝ) ^ (-(1 / 4 : ℝ)) * hermiteFun (r - 1) (X / √2) *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * hermiteFun r (Y / √2))) =
      √(r : ℝ) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * 2 ^ (-(1 / 4 : ℝ))) *
        (hermiteFun r (X / √2) * hermiteFun (r - 1) (Y / √2) -
          hermiteFun (r - 1) (X / √2) * hermiteFun r (Y / √2)) := by ring
  rw [e2, q]
  field_simp

/-- **Trace in the paper's normalisation**: `∫ K^{GUE}_r(X,X) dX = r`. -/
theorem integral_gueKernel_diag (r : ℕ) : ∫ X, gueKernel r X X = r := by
  have e : (fun X => gueKernel r X X) =
      fun X => (√2)⁻¹ * (fun x => hermiteKernel r x x) (X / √2) := by
    funext X; rw [gueKernel_eq]
  rw [e, integral_const_mul, Measure.integral_comp_div (fun x => hermiteKernel r x x),
    integral_hermiteKernel_diag, smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < √2),
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Reproducing property in the paper's normalisation**. -/
theorem integral_gueKernel_mul (r : ℕ) (X Y : ℝ) :
    ∫ Z, gueKernel r X Z * gueKernel r Z Y = gueKernel r X Y := by
  have e : (fun Z => gueKernel r X Z * gueKernel r Z Y) =
      fun Z => ((√2)⁻¹ * (√2)⁻¹) *
        (fun z => hermiteKernel r (X / √2) z * hermiteKernel r z (Y / √2)) (Z / √2) := by
    funext Z; rw [gueKernel_eq, gueKernel_eq]; ring
  have hs2 : (0 : ℝ) < √2 := by positivity
  rw [e, integral_const_mul, Measure.integral_comp_div
      (fun z => hermiteKernel r (X / √2) z * hermiteKernel r z (Y / √2)),
    integral_hermiteKernel_mul, smul_eq_mul, abs_of_pos hs2, gueKernel_eq]
  field_simp

/-! ## Edge variables -/

/-- The paper's outward edge coordinate `X_r(x) = 2√r + r^{-1/6} x`. -/
def paperEdgePoint (r : ℕ) (x : ℝ) : ℝ := 2 * √(r : ℝ) + (r : ℝ) ^ (-(1 / 6 : ℝ)) * x

/-- `X_r(x)/√2 = √(2r) + 2^{-1/2} r^{-1/6} x`. -/
theorem paperEdgePoint_div (r : ℕ) (x : ℝ) : paperEdgePoint r x / √2 = edgePoint r x := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  rw [paperEdgePoint, edgePoint, edgeScale_eq, ← sqrt_two_inv_eq_rpow,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  linear_combination (-√(r : ℝ)) * sqrt_two_sq

/-- The reflected coordinate of eq. (xi): `L^{1/6}(2√L - X_L(x)) = -x`. -/
theorem paper_reflected_coordinate {L : ℕ} (hL : 0 < L) (x : ℝ) :
    (L : ℝ) ^ (1 / 6 : ℝ) * (2 * √(L : ℝ) - paperEdgePoint L x) = -x := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h : (L : ℝ) ^ (1 / 6 : ℝ) * (L : ℝ) ^ (-(1 / 6 : ℝ)) = 1 := by
    rw [← Real.rpow_add hL']; norm_num
  rw [paperEdgePoint]
  linear_combination (-x) * h

/-- `r^{1/12} φ_r(X_r(x)) = u_r(x)`. -/
theorem paper_edgeFun_eq (r : ℕ) (x : ℝ) :
    (r : ℝ) ^ (1 / 12 : ℝ) * gueHermiteFun r (paperEdgePoint r x) = edgeFun r x := by
  rw [gueHermiteFun_eq, paperEdgePoint_div, edgeFun, edgeNorm_eq]
  ring

/-- `ũ_r(s) = r^{1/12} φ_r(X_r(s + r^{-1/3}/2))`. -/
theorem paper_edgeFunShift_eq (r : ℕ) (s : ℝ) :
    edgeFunShift r s =
      (r : ℝ) ^ (1 / 12 : ℝ) * gueHermiteFun r (paperEdgePoint r (s + (r : ℝ) ^ (-(1 / 3 : ℝ)) / 2)) := by
  rw [paper_edgeFun_eq, edgeFunShift, edgeEps_eq]

/-- `r^{-1/6} K^{GUE}_r(X_r(x), X_r(y)) = σ_r K_r(…)`: the paper's `\widehat K_r(x,y)` is
`edgeKernel r x y`. -/
theorem paper_edgeKernel_eq (r : ℕ) (x y : ℝ) :
    (r : ℝ) ^ (-(1 / 6 : ℝ)) * gueKernel r (paperEdgePoint r x) (paperEdgePoint r y) =
      edgeKernel r x y := by
  rw [gueKernel_eq, paperEdgePoint_div, paperEdgePoint_div, edgeKernel, edgeScale_eq,
    ← sqrt_two_inv_eq_rpow]
  ring

/-- **Edge limit in the paper's variables** (conditional on one-point matching, see
`edge_limit_of_matching_gen`). With `X_r(x) = 2√r + r^{-1/6} x` and any solution `A` of `A'' = x A`:
* `r^{1/12} φ_r(X_r(x)) = A(x - r^{-1/3}/2) + O(r^{-2/3})`;
* `r^{1/12} φ_r(X_r(x)) = A(x) + O(r^{-1/3})`;
* `r^{-1/6} K^{GUE}_r(X_r(x), X_r(y)) = K_A(x,y) + O(r^{-2/3})`,
uniformly for `x, y ∈ [-S, S]`. -/
theorem paper_edge_limit_of_matching {A A' : ℝ → ℝ} (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) {T C : ℝ}
    (hmatch : ∀ N : ℕ, 0 < N → ∃ s₀ ∈ Icc (-T) T,
      |edgeFunShift N s₀ - A s₀| ≤ C * edgeEps N ^ 2 ∧
        |edgeFunShiftDeriv N s₀ - A' s₀| ≤ C * edgeEps N ^ 2) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C' : ℝ, ∀ r : ℕ, 0 < r →
      (∀ x ∈ Icc (-S) S,
        |(r : ℝ) ^ (1 / 12 : ℝ) * gueHermiteFun r (paperEdgePoint r x) -
          A (x - (r : ℝ) ^ (-(1 / 3 : ℝ)) / 2)| ≤ C' * (r : ℝ) ^ (-(2 / 3 : ℝ))) ∧
      (∀ x ∈ Icc (-S) S,
        |(r : ℝ) ^ (1 / 12 : ℝ) * gueHermiteFun r (paperEdgePoint r x) - A x| ≤
          C' * (r : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      (∀ x ∈ Icc (-S) S, ∀ y ∈ Icc (-S) S,
        |(r : ℝ) ^ (-(1 / 6 : ℝ)) * gueKernel r (paperEdgePoint r x) (paperEdgePoint r y) -
          airyTypeKernel A A' x y| ≤ C' * (r : ℝ) ^ (-(2 / 3 : ℝ))) := by
  obtain ⟨C', hC'⟩ := edge_limit_of_matching_gen hA hA' hmatch (S := S + 1) (by linarith)
  refine ⟨C', fun r hr => ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    have hε := edgeEps_pos hr
    have hε1 := edgeEps_le_one hr
    have hmem : x - edgeEps r / 2 ∈ Icc (-(S + 1)) (S + 1) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := ((hC' r hr).1 _ hmem).1
    rw [edgeFunShift, sub_add_cancel, ← paper_edgeFun_eq, edgeEps_sq_eq, edgeEps_eq] at h
    exact h
  · intro x hx
    have h := (hC' r hr).2.1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [← paper_edgeFun_eq, edgeEps_eq] at h
    exact h
  · intro x hx y hy
    have h := (hC' r hr).2.2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [← paper_edgeKernel_eq, edgeEps_sq_eq] at h
    exact h

end MellinAveraging.Hermite

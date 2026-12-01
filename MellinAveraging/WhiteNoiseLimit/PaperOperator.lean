import Mathlib
import MellinAveraging.SAO.EdgeMoments
import MellinAveraging.WhiteNoiseLimit.EnergyBound

/-!
# The energy-bound hypotheses for the paper's free edge operator

For the free edge operator `H₀ = L^{1/6}(2√L - G_L^{(0)})`, with `G_L^{(0)} = tridiag 0 paperHop`
(off-diagonal entries `√(j+1)`, the edge at the last site), the quadratic form splits exactly
into the Dirichlet form with bond weights `b_j = L^{1/6}√(j+1)` (including the bond from the
last site to the Dirichlet end) and the confining potential
`W_j = L^{1/6}(2√L - √(j+1) - √j) ≥ 0` (the lattice version of the linear potential `x`):
`ψᵀH₀ψ = D_b(ψ) + Σ_j W_j ψ_j²`. Hence the hypotheses of `EnergyHyp` reduce to the
decomposition of the site potential, and input I1 holds for the paper's matrix
(`cauchy_truncation_paper`).

* `tridiag_mulVec`, `tridiag_quadForm`: `xᵀ tridiag(0, β) x = 2 Σ_j β_j x_j x_{j+1}`.
* `quadForm_free`: `xᵀ(d - tridiag(0, β))x = D_β(x) + Σ_j (d - β_j - β_{j-1}) x_j²`.
* **`paperEdgeOp_quadForm`**, `paperPot_nonneg`: the paper's operator.
* **`cauchy_truncation_paper`**: input I1 for `𝔷(z) = Π_a Tr e^{-t_a(H₀ + zU)}` with the paper's
  `H₀`, given the decomposition `U = Ū + ∇g` of the site potential.
-/

open Matrix Finset NormedSpace

namespace MellinAveraging.WhiteNoiseLimit

open MellinAveraging.SAO

variable {N : ℕ}

lemma tridiag_zero_apply (β : ℕ → ℝ) (i j : Fin N) :
    tridiag (0 : Fin N → ℝ) β i j = hopStep β i j := by
  unfold tridiag
  split_ifs with h
  · subst h
    simp [hopStep]
  · rfl

lemma tridiag_mulVec (β : ℕ → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    (tridiag 0 β *ᵥ x) i =
      β i * extZ x (i + 1) + (if (i : ℕ) = 0 then 0 else β (i - 1) * extZ x (i - 1)) := by
  simp only [mulVec, dotProduct, tridiag_zero_apply, hopStep]
  have hx : ∀ j : Fin N, x j = extZ x j := fun j => (extZ_coe x j).symm
  simp_rw [hx]
  rw [sum_fin_eq_sum_range (fun j => (if j = (i : ℕ) + 1 then β i else
    if (i : ℕ) = j + 1 then β j else 0) * extZ x j)]
  have hsplit : ∀ j : ℕ, (if j = (i : ℕ) + 1 then β i else if (i : ℕ) = j + 1 then β j else 0) *
      extZ x j = (if j = (i : ℕ) + 1 then β i * extZ x j else 0) +
        (if (i : ℕ) = j + 1 then β j * extZ x j else 0) := by
    intro j
    by_cases h1 : j = (i : ℕ) + 1
    · subst h1
      have h2 : ¬ ((i : ℕ) = (i : ℕ) + 1 + 1) := by omega
      simp [h2]
    · simp [h1]
  simp only [hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [extZ_of_le x (by simpa using h), mul_zero]
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [ite_eq_left h0]
      exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), Finset.sum_eq_single ((i : ℕ) - 1)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hj
        rw [ite_eq_right (by omega)]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h

lemma shift_cross (β : ℕ → ℝ) (x : Fin N → ℝ) :
    ∑ j ∈ range N, extZ x j * (if j = 0 then 0 else β (j - 1) * extZ x (j - 1)) =
      ∑ j ∈ range N, β j * extZ x j * extZ x (j + 1) := by
  rcases N with _ | n
  · simp
  · rw [Finset.sum_range_succ'
        (fun j => extZ x j * (if j = 0 then 0 else β (j - 1) * extZ x (j - 1))) n,
      Finset.sum_range_succ (fun j => β j * extZ x j * extZ x (j + 1)) n,
      extZ_of_le x (le_refl (n + 1))]
    have h0 : extZ x 0 * (if (0 : ℕ) = 0 then 0 else β (0 - 1) * extZ x (0 - 1)) = 0 := by simp
    rw [h0, add_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    ring

lemma shift_sq (β : ℕ → ℝ) (x : Fin N → ℝ) :
    ∑ j ∈ range N, β j * extZ x (j + 1) ^ 2 =
      ∑ j ∈ range N, (if j = 0 then 0 else β (j - 1)) * extZ x j ^ 2 := by
  rcases N with _ | n
  · simp
  · rw [Finset.sum_range_succ (fun j => β j * extZ x (j + 1) ^ 2) n,
      Finset.sum_range_succ' (fun j => (if j = 0 then 0 else β (j - 1)) * extZ x j ^ 2) n,
      extZ_of_le x (le_refl (n + 1))]
    have h0 : (if (0 : ℕ) = 0 then (0 : ℝ) else β (0 - 1)) * extZ x 0 ^ 2 = 0 := by simp
    rw [h0, add_zero]
    norm_num

/-- `xᵀ tridiag(0, β) x = 2 Σ_j β_j x_j x_{j+1}`. -/
lemma tridiag_quadForm (β : ℕ → ℝ) (x : Fin N → ℝ) :
    x ⬝ᵥ (tridiag 0 β *ᵥ x) = 2 * ∑ j ∈ range N, β j * extZ x j * extZ x (j + 1) := by
  have h : x ⬝ᵥ (tridiag 0 β *ᵥ x) = ∑ j ∈ range N, extZ x j * (β j * extZ x (j + 1) +
      (if j = 0 then 0 else β (j - 1) * extZ x (j - 1))) := by
    rw [← sum_fin_eq_sum_range (fun j => extZ x j * (β j * extZ x (j + 1) +
      (if j = 0 then 0 else β (j - 1) * extZ x (j - 1))))]
    simp only [dotProduct, tridiag_mulVec, extZ_coe]
  rw [h]
  simp only [mul_add, Finset.sum_add_distrib, shift_cross]
  rw [two_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The free quadratic form**: `xᵀ(d - tridiag(0, β))x = D_β(x) + Σ_j (d - β_j - β_{j-1}) x_j²`
(with `β_{-1} = 0` and the Dirichlet end `x_N = 0`). -/
theorem quadForm_free (d : ℝ) (β : ℕ → ℝ) (x : Fin N → ℝ) :
    x ⬝ᵥ ((d • (1 : Matrix (Fin N) (Fin N) ℝ) - tridiag 0 β) *ᵥ x) =
      dirichletForm β x + ∑ i : Fin N,
        (d - β i - (if (i : ℕ) = 0 then 0 else β ((i : ℕ) - 1))) * x i ^ 2 := by
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    tridiag_quadForm]
  have hxx : x ⬝ᵥ x = ∑ j ∈ range N, extZ x j ^ 2 := by
    rw [← sum_fin_eq_sum_range (fun j => extZ x j ^ 2)]
    simp [dotProduct, extZ_coe, sq]
  have hpot : ∑ i : Fin N, (d - β i - (if (i : ℕ) = 0 then 0 else β ((i : ℕ) - 1))) * x i ^ 2 =
      ∑ j ∈ range N, (d - β j - (if j = 0 then 0 else β (j - 1))) * extZ x j ^ 2 := by
    rw [← sum_fin_eq_sum_range (fun j => (d - β j - (if j = 0 then 0 else β (j - 1))) *
      extZ x j ^ 2)]
    simp [extZ_coe]
  have hD : dirichletForm β x = ∑ j ∈ range N, β j * extZ x j ^ 2 +
      ∑ j ∈ range N, β j * extZ x (j + 1) ^ 2 -
        2 * ∑ j ∈ range N, β j * extZ x j * extZ x (j + 1) := by
    simp only [dirichletForm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hxx, hpot, hD, shift_sq]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### The paper's free edge operator -/

/-- The bond weights `b_j = L^{1/6} √(j+1)` of `L^{1/6} G_L^{(0)}`. -/
noncomputable def paperBond (L : ℕ) (j : ℕ) : ℝ := (L : ℝ) ^ ((1 : ℝ) / 6) * paperHop j

/-- The free edge operator `H₀ = L^{1/6}(2√L - G_L^{(0)})`. -/
noncomputable def paperEdgeOp (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  ((L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ))) • (1 : Matrix (Fin L) (Fin L) ℝ) -
    tridiag 0 (paperBond L)

/-- The confining potential `W_j = L^{1/6}(2√L - √(j+1) - √j)` (the lattice linear potential). -/
noncomputable def paperPot (L : ℕ) (i : Fin L) : ℝ :=
  (L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ)) - paperBond L i -
    (if (i : ℕ) = 0 then 0 else paperBond L ((i : ℕ) - 1))

lemma paperBond_pos (L : ℕ) (hL : 0 < L) (j : ℕ) : 0 < paperBond L j := by
  unfold paperBond paperHop
  have : (0 : ℝ) < L := by exact_mod_cast hL
  positivity

lemma paperPot_nonneg (L : ℕ) (i : Fin L) : 0 ≤ paperPot L i := by
  have hc : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  have hiL : ((i : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast i.isLt
  have h1 : √(((i : ℕ) : ℝ) + 1) ≤ √(L : ℝ) := Real.sqrt_le_sqrt hiL
  unfold paperPot paperBond paperHop
  split_ifs with h0
  · nlinarith [Real.sqrt_nonneg (L : ℝ)]
  · have h2 : √((((i : ℕ) - 1 : ℕ) : ℝ) + 1) ≤ √(L : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      have : (i : ℕ) - 1 + 1 ≤ L := by omega
      exact_mod_cast this
    nlinarith

/-- **The paper's free operator splits** into the Dirichlet form with `b = paperBond L` and the
nonnegative confining potential `paperPot L`. -/
theorem paperEdgeOp_quadForm (L : ℕ) (x : Fin L → ℝ) :
    x ⬝ᵥ (paperEdgeOp L *ᵥ x) = dirichletForm (paperBond L) x + ∑ i, paperPot L i * x i ^ 2 :=
  quadForm_free _ _ x

lemma paperEdgeOp_isHermitian (L : ℕ) : (paperEdgeOp L).IsHermitian := by
  unfold paperEdgeOp
  refine (isHermitian_one.smul (IsSelfAdjoint.all _)).sub ?_
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, tridiag_transpose]

lemma paperEdgeOp_offdiag (L : ℕ) (hL : 0 < L) (j k : Fin L) (hjk : j ≠ k) :
    paperEdgeOp L j k ≤ 0 := by
  unfold paperEdgeOp
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hjk, smul_zero, zero_sub,
    tridiag_zero_apply, neg_nonpos]
  unfold hopStep
  split_ifs
  · exact (paperBond_pos L hL _).le
  · exact (paperBond_pos L hL _).le
  · exact le_rfl

/-- **Input I1 for the paper's matrix**: if the site potential is `U = Ū + ∇g` with `g_0 = 0`,
`|Ū_i| ≤ B₁ + W_i/16` and `g_{j+1}² ≤ b_j (G + min(W_j, W_{j+1})/32)` (`b = paperBond L`,
`W = paperPot L`),
then `𝔷(z) = Π_a Tr e^{-t_a(H₀ + zU)}` satisfies
`|𝔷(1) - Σ_{k≤m} 𝔷_k| ≤ Π_a e^{t_a(2B₁+8G)} Tr e^{-t_a H₀/2} · 2^{-m}`. -/
theorem cauchy_truncation_paper {n : ℕ} (L : ℕ) (hL : 0 < L) (U Ubar : Fin L → ℝ) (g : ℕ → ℝ)
    (hg0 : g 0 = 0) (hU : ∀ i : Fin L, U i = Ubar i + (g (i + 1) - g i)) {B₁ G : ℝ}
    (hB₁ : ∀ i, |Ubar i| ≤ B₁ + paperPot L i / 16) (hG0 : 0 ≤ G)
    (hG : ∀ j < L, g (j + 1) ^ 2 ≤
      paperBond L j * (G + min (extZ (paperPot L) j) (extZ (paperPot L) (j + 1)) / 32))
    (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) (m : ℕ) :
    ‖thermalZ (paperEdgeOp L) U t 1 - ∑ k ∈ Finset.range (m + 1),
        PrimeNoise.taylorCoeff (thermalZ (paperEdgeOp L) U t) k‖ ≤
      (∏ a, Real.exp (t a * (2 * B₁ + 8 * G)) *
        trace (exp ((-(t a / 2)) • paperEdgeOp L))) / 2 ^ m := by
  have hE : EnergyHyp (paperEdgeOp L) U B₁ G :=
    ⟨⟨paperBond L, paperPot L, Ubar, g, paperBond_pos L hL, paperPot_nonneg L,
      fun ψ => (paperEdgeOp_quadForm L ψ).ge, hg0, hU, hB₁, hG⟩, hG0⟩
  exact cauchy_truncation_of_energy (paperEdgeOp_isHermitian L) (paperEdgeOp_offdiag L hL) hE t
    ht m

end MellinAveraging.WhiteNoiseLimit

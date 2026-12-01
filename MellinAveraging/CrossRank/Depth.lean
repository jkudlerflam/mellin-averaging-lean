import Mathlib
import MellinAveraging.CrossRank.Matrix
import MellinAveraging.TridiagDE.Model

/-!
# The corner in depth coordinates

`notes/crossrank/PROOF.md` §4.1. The edge operator `paperEdgeOp N` and the noise matrix
`nearNoiseDE N D a` of the rank `N`, restricted to the depths `dd < D'` (site `N - 1 - dd`), are
explicit tridiagonal matrices on `Fin D'`:

* `paperEdgeOp_submatrix`: `H^N` on the depths `< D'` is `depthFree N D' = c₀^N - tridiag(b^N)`,
  `b^N_dd = paperBond N (N - 2 - dd) = N^{1/6} √(N - 1 - dd)`;
* `nearNoise_submatrix`: the noise is `noiseDepth D' D a`, **the same matrix for every rank**
  (site values `a_dd`, bond values `a_{D + dd}` at the depths `dd < D`);
* entry facts used by the decoupling: the noise lives on the near block, its entries are bounded by
  `M`, and its bonds sit where the hopping is `≥ N^{1/6}√N/2`.
-/

open Matrix NormedSpace Finset

noncomputable section

namespace MellinAveraging.CrossRank

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.TridiagDE

/-! ### The depth embedding -/

/-- Depth `dd ↦` site `N - 1 - dd`. -/
def depthEmb (N D' : ℕ) (h : D' ≤ N) (dd : Fin D') : Fin N :=
  ⟨N - 1 - dd, by have := dd.isLt; omega⟩

lemma depthEmb_val {N D' : ℕ} (h : D' ≤ N) (dd : Fin D') :
    ((depthEmb N D' h dd : Fin N) : ℕ) = N - 1 - dd := rfl

lemma depthEmb_injective {N D' : ℕ} (h : D' ≤ N) : Function.Injective (depthEmb N D' h) := by
  intro a b hab
  have e := congrArg Fin.val hab
  simp only [depthEmb_val] at e
  have := a.isLt
  have := b.isLt
  ext
  omega

lemma depthEmb_range {N D' : ℕ} (h : D' ≤ N) (k : Fin N) :
    k ∉ cutSet N (N - D') ↔ ∃ d, depthEmb N D' h d = k := by
  simp only [cutSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  constructor
  · intro hk
    refine ⟨⟨N - 1 - k, by have := k.isLt; omega⟩, ?_⟩
    ext
    simp only [depthEmb_val]
    have := k.isLt
    omega
  · rintro ⟨d, rfl⟩
    simp only [depthEmb_val]
    have := d.isLt
    omega

/-- The hopping in site coordinates read in depth coordinates. -/
lemma hopStep_depthEmb {N D' : ℕ} (h : D' + 1 ≤ N) (β γ : ℕ → ℝ)
    (hγ : ∀ dd, dd + 2 ≤ N → γ dd = β (N - 2 - dd)) (dd ee : Fin D') :
    hopStep β (depthEmb N D' (by omega) dd) (depthEmb N D' (by omega) ee) = hopStep γ dd ee := by
  have hd := dd.isLt
  have he := ee.isLt
  unfold hopStep depthEmb
  simp only
  split_ifs <;> first | rfl | omega | (rw [hγ (dd : ℕ) (by omega)]; congr 1; omega) |
    (rw [hγ (ee : ℕ) (by omega)]; congr 1; omega)

lemma tridiag_depthEmb {N D' : ℕ} (h : D' + 1 ≤ N) (d : Fin N → ℝ) (d' : Fin D' → ℝ)
    (hd : ∀ dd, d (depthEmb N D' (by omega) dd) = d' dd) (β γ : ℕ → ℝ)
    (hγ : ∀ dd, dd + 2 ≤ N → γ dd = β (N - 2 - dd)) :
    (tridiag d β).submatrix (depthEmb N D' (by omega)) (depthEmb N D' (by omega)) =
      tridiag d' γ := by
  ext dd ee
  rw [submatrix_apply]
  unfold tridiag
  by_cases hde : dd = ee
  · subst hde
    rw [if_pos rfl, if_pos rfl, hd]
  · have hne : depthEmb N D' (by omega) dd ≠ depthEmb N D' (by omega) ee :=
      fun hh => hde (depthEmb_injective (by omega) hh)
    rw [if_neg hne, if_neg hde, hopStep_depthEmb h β γ hγ]

/-! ### The free operator in depth coordinates -/

/-- `c₀^N = N^{1/6} · 2√N`, the diagonal of `paperEdgeOp N`. -/
def cZero (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(N : ℝ))

/-- The bond between the depths `dd` and `dd + 1`: `b^N_dd = paperBond N (N - 2 - dd)`. -/
def depthBond (N dd : ℕ) : ℝ := paperBond N (N - 2 - dd)

/-- The free edge operator on the depths `< D'`. -/
def depthFree (N D' : ℕ) : Matrix (Fin D') (Fin D') ℝ :=
  cZero N • (1 : Matrix (Fin D') (Fin D') ℝ) - tridiag 0 (depthBond N)

lemma paperEdgeOp_eq_tridiag (N : ℕ) :
    paperEdgeOp N = tridiag (fun _ => cZero N) (fun j => -paperBond N j) := by
  ext i j
  rw [paperEdgeOp, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, tridiag_zero_apply]
  unfold tridiag
  by_cases hij : i = j
  · subst hij
    simp [hopStep, cZero]
  · rw [Matrix.one_apply_ne hij, if_neg hij]
    simp only [mul_zero, zero_sub, hopStep]
    split_ifs <;> simp

lemma depthFree_eq_tridiag (N D' : ℕ) :
    depthFree N D' = tridiag (fun _ => cZero N) (fun dd => -depthBond N dd) := by
  ext i j
  rw [depthFree, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, tridiag_zero_apply]
  unfold tridiag
  by_cases hij : i = j
  · subst hij
    simp [hopStep]
  · rw [Matrix.one_apply_ne hij, if_neg hij]
    simp only [mul_zero, zero_sub, hopStep]
    split_ifs <;> simp

/-- **`H^N` on the depths `< D'`.** -/
theorem paperEdgeOp_submatrix {N D' : ℕ} (h : D' + 1 ≤ N) :
    (paperEdgeOp N).submatrix (depthEmb N D' (by omega)) (depthEmb N D' (by omega)) =
      depthFree N D' := by
  rw [paperEdgeOp_eq_tridiag, depthFree_eq_tridiag]
  exact tridiag_depthEmb h _ _ (fun _ => rfl) _ _ (fun dd _ => rfl)

/-! ### The noise in depth coordinates -/

/-- The site value at depth `dd` of a depth vector. -/
def siteVal {D : ℕ} (a : Fin (D + D) → ℝ) (dd : ℕ) : ℝ :=
  if h : dd < D then a (Fin.castAdd D ⟨dd, h⟩) else 0

/-- The bond value at depth `dd` (bond between the depths `dd`, `dd + 1`). -/
def bondVal {D : ℕ} (a : Fin (D + D) → ℝ) (dd : ℕ) : ℝ :=
  if h : dd < D then a (Fin.natAdd D ⟨dd, h⟩) else 0

/-- The noise matrix on the depths `< D'`. -/
def noiseDepth (D' : ℕ) {D : ℕ} (a : Fin (D + D) → ℝ) : Matrix (Fin D') (Fin D') ℝ :=
  tridiag (fun dd : Fin D' => siteVal a dd) (bondVal a)

lemma depthSiteN_eq {N D : ℕ} (a : Fin (D + D) → ℝ) {dd : ℕ} (hdd : dd < N) :
    depthSiteN N D a (N - 1 - dd) = siteVal a dd := by
  unfold depthSiteN siteVal
  have e1 : N - 1 - (N - 1 - dd) = dd := by omega
  by_cases h : dd < D
  · rw [dif_pos ⟨by omega, by omega⟩, dif_pos h]
    congr 2
    ext
    simp [e1]
  · rw [dif_neg (by omega), dif_neg h]

lemma depthBondN_eq {N D : ℕ} (a : Fin (D + D) → ℝ) {dd : ℕ} (hdd : dd + 2 ≤ N) :
    depthBondN N D a (N - 2 - dd) = bondVal a dd := by
  unfold depthBondN bondVal
  have e1 : N - 2 - (N - 2 - dd) = dd := by omega
  by_cases h : dd < D
  · rw [dif_pos ⟨by omega, by omega⟩, dif_pos h]
    congr 2
    ext
    simp [e1]
  · rw [dif_neg (by omega), dif_neg h]

/-- **The noise on the depths `< D'`** (the same matrix for every rank `N > D'`). -/
theorem nearNoise_submatrix {N D' D : ℕ} (h : D' + 1 ≤ N) (a : Fin (D + D) → ℝ) :
    (nearNoiseDE N D a).submatrix (depthEmb N D' (by omega)) (depthEmb N D' (by omega)) =
      noiseDepth D' a := by
  unfold nearNoiseDE noiseDepth
  refine tridiag_depthEmb h _ _ (fun dd => ?_) _ _ (fun dd hdd => (depthBondN_eq a hdd).symm)
  show depthSiteN N D a (N - 1 - dd) = siteVal a dd
  exact depthSiteN_eq a (by have := dd.isLt; omega)

lemma abs_siteVal_le {D : ℕ} {a : Fin (D + D) → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (ha : ∀ i, |a i| ≤ M) (dd : ℕ) : |siteVal a dd| ≤ M := by
  unfold siteVal; split_ifs
  · exact ha _
  · simpa using hM0

lemma abs_bondVal_le {D : ℕ} {a : Fin (D + D) → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (ha : ∀ i, |a i| ≤ M) (dd : ℕ) : |bondVal a dd| ≤ M := by
  unfold bondVal; split_ifs
  · exact ha _
  · simpa using hM0

lemma tridiag_apply_abs_le {n : ℕ} (d : Fin n → ℝ) (β : ℕ → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hd : ∀ i, |d i| ≤ M) (hβ : ∀ j, |β j| ≤ M) (i j : Fin n) : |tridiag d β i j| ≤ M := by
  unfold tridiag hopStep
  split_ifs
  · exact hd i
  · exact hβ _
  · exact hβ _
  · simpa using hM0

lemma tridiag_band {n : ℕ} (d : Fin n → ℝ) (β : ℕ → ℝ) (i j : Fin n)
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) : tridiag d β i j = 0 := by
  unfold tridiag hopStep
  have hij : i ≠ j := fun e => by subst e; omega
  rw [if_neg hij, if_neg (by omega), if_neg (by omega)]

/-- `|ψᵀ 𝒩 ψ| ≤ 3M |ψ|²` for the depth noise. -/
theorem abs_quadForm_noiseDepth_le (D' : ℕ) {D : ℕ} {a : Fin (D + D) → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (ψ : Fin D' → ℝ) :
    |ψ ⬝ᵥ (noiseDepth D' a *ᵥ ψ)| ≤ 3 * M * (ψ ⬝ᵥ ψ) :=
  abs_quadForm_le_of_band _ (fun i j h => tridiag_band _ _ i j h)
    (tridiag_apply_abs_le _ _ hM0 (fun i => abs_siteVal_le hM0 ha _) (abs_bondVal_le hM0 ha)) ψ

lemma noiseDepth_isHermitian (D' : ℕ) {D : ℕ} (a : Fin (D + D) → ℝ) :
    (noiseDepth D' a).IsHermitian := by
  unfold Matrix.IsHermitian noiseDepth
  rw [conjTranspose_eq_transpose_of_trivial, tridiag_transpose]

lemma depthFree_isHermitian (N D' : ℕ) : (depthFree N D').IsHermitian := by
  rw [depthFree_eq_tridiag]
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, tridiag_transpose]

lemma nearNoiseDE_isHermitian (N D : ℕ) (a : Fin (D + D) → ℝ) :
    (nearNoiseDE N D a).IsHermitian := by
  unfold Matrix.IsHermitian nearNoiseDE
  rw [conjTranspose_eq_transpose_of_trivial, tridiag_transpose]

/-! ### Entry facts on the full chain -/

/-- Entries of the noise matrix are bounded by `M`. -/
lemma abs_nearNoiseDE_le {N D : ℕ} {a : Fin (D + D) → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (ha : ∀ i, |a i| ≤ M) (i j : Fin N) : |nearNoiseDE N D a i j| ≤ M := by
  unfold nearNoiseDE
  refine tridiag_apply_abs_le _ _ hM0 (fun i => ?_) (fun j => ?_) i j
  · unfold depthSiteN; split_ifs
    · exact ha _
    · simpa using hM0
  · unfold depthBondN; split_ifs
    · exact ha _
    · simpa using hM0

/-- A nonzero noise entry has both sites at depth `≤ D` (site index `≥ N - 1 - D`). -/
lemma nearNoiseDE_ne_zero {N D : ℕ} {a : Fin (D + D) → ℝ} {i j : Fin N}
    (h : nearNoiseDE N D a i j ≠ 0) : N - 1 - D ≤ (i : ℕ) ∧ N - 1 - D ≤ (j : ℕ) := by
  unfold nearNoiseDE tridiag at h
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl] at h
    unfold depthSiteN at h
    dsimp only at h
    split_ifs at h with hh
    · exact ⟨by omega, by omega⟩
    · exact absurd rfl h
  · rw [if_neg hij] at h
    unfold hopStep at h
    split_ifs at h with h1 h2
    · unfold depthBondN at h
      split_ifs at h with hh
      · exact ⟨by omega, by omega⟩
      · exact absurd rfl h
    · unfold depthBondN at h
      split_ifs at h with hh
      · exact ⟨by omega, by omega⟩
      · exact absurd rfl h
    · exact absurd rfl h

/-- Off the diagonal, a nonzero noise entry sits on a bond of `H^N` with hopping
`paperBond N (min i j)`, and `-H^N_{ij}` is that hopping. -/
lemma paperEdgeOp_offdiag_of_noise {N D : ℕ} {a : Fin (D + D) → ℝ} {i j : Fin N} (hij : i ≠ j)
    (h : nearNoiseDE N D a i j ≠ 0) :
    ∃ m : ℕ, N - 1 - D ≤ m ∧ paperEdgeOp N i j = -paperBond N m := by
  have hnz := nearNoiseDE_ne_zero h
  unfold nearNoiseDE tridiag at h
  rw [if_neg hij] at h
  rw [paperEdgeOp_eq_tridiag]
  unfold tridiag
  rw [if_neg hij]
  unfold hopStep at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨i, by omega, rfl⟩
  · exact ⟨j, by omega, rfl⟩
  · exact absurd rfl h

end MellinAveraging.CrossRank

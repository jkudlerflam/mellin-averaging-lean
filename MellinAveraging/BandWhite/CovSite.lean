import Mathlib
import MellinAveraging.BandWhite.WhiteModel

/-!
# Site-level band covariances vs white (`notes/band_white/PROOF.md` §2, §3, §6.4)

`C^B = cov (bandSite k L D)` is the covariance of the site-reduced band noise
`ξ^B_i = U^B_i + B^B_i + B^B_{i-1}` and `C^W = cov (whiteSite L)` that of the white one.
Notation: `T = L^{1/3}`, `δ = domErr k L D`, `θ₀ = bandTheta k L`, `φ = fejerGrid θ₀`,
`e = entErr k L D`; the site `i` sits at depth `dd = L - 1 - i`.

* Structure: the site `i` carries the raw site variable at depth `L-1-i` and the raw bond
  variables at the depths `L-2-i` (bond `(i, i+1)`, if `i + 2 ≤ L`) and `L-1-i`
  (bond `(i-1, i)`, if `1 ≤ i`) (`cs_bandSite_eq`), so
  `C^B_{ij} = cs_bil C_site (sW i) (sW j) + cs_bil C_bond (bW i) (bW j)` (`cs_cov_bandSite`).
* Variances: `sum_bandU_sq_le`, `sum_bandB_sq_le`, `fejerGrid_zero_le_half`.
* Deep sites: `bandSite_eq_zero_of_deep`, `cov_bandSite_eq_zero_of_deep`.
* **Domination** `covQ_bandSite_le`: `ℓᵀC^Bℓ ≤ (1 + δ) ℓᵀC^Wℓ`.
* Entries `abs_cov_bandSite_le` (`|C^B_{ij}| ≤ kapEnv k L D i j`) and row sums
  `rowsum_bandSite_le` (`(1+δ) Σ_j C^W_{ij} - Σ_j C^B_{ij} ≤ rhoEnv k L D i`).
* **The high-pass pathwise bound** `highpass_pathwise` (PROOF.md §6.4).
-/

open Real Finset

namespace MellinAveraging.BandWhite

open MellinAveraging.TridiagDE

noncomputable section

/-! ### Bilinear forms on depth vectors -/

/-- The bilinear form `Σ_{dd,dd'} x_dd y_dd' C_{dd,dd'}`. -/
def cs_bil {D : ℕ} (C : Fin D → Fin D → ℝ) (x y : Fin D → ℝ) : ℝ :=
  ∑ dd, ∑ dd', x dd * y dd' * C dd dd'

/-- The unit depth vector at the depth `m` (zero if `D ≤ m`). -/
def cs_del (D m : ℕ) : Fin D → ℝ := fun dd => if (dd : ℕ) = m then 1 else 0

lemma cs_sum_del {D : ℕ} (m : ℕ) (f : Fin D → ℝ) :
    ∑ dd, cs_del D m dd * f dd = if h : m < D then f ⟨m, h⟩ else 0 := by
  unfold cs_del
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun h' => hb (Fin.ext h')), zero_mul]
    · simp
  · exact Finset.sum_eq_zero fun dd _ => by
      rw [ite_eq_right (fun h' => h (by have := dd.isLt; omega)), zero_mul]

lemma cs_bil_add_left {D : ℕ} (C : Fin D → Fin D → ℝ) (a b : ℝ) (x x' y : Fin D → ℝ) :
    cs_bil C (fun dd => a * x dd + b * x' dd) y = a * cs_bil C x y + b * cs_bil C x' y := by
  unfold cs_bil
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun dd _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun dd' _ => ?_
  ring

lemma cs_bil_add_right {D : ℕ} (C : Fin D → Fin D → ℝ) (a b : ℝ) (x y y' : Fin D → ℝ) :
    cs_bil C x (fun dd => a * y dd + b * y' dd) = a * cs_bil C x y + b * cs_bil C x y' := by
  unfold cs_bil
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun dd _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun dd' _ => ?_
  ring

lemma cs_bil_sum_left {ι : Type*} [Fintype ι] {D : ℕ} (C : Fin D → Fin D → ℝ) (f : ι → ℝ)
    (x : ι → Fin D → ℝ) (y : Fin D → ℝ) :
    ∑ i, f i * cs_bil C (x i) y = cs_bil C (fun dd => ∑ i, f i * x i dd) y := by
  unfold cs_bil
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun dd _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun dd' _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma cs_bil_sum_right {ι : Type*} [Fintype ι] {D : ℕ} (C : Fin D → Fin D → ℝ) (f : ι → ℝ)
    (x : Fin D → ℝ) (y : ι → Fin D → ℝ) :
    ∑ i, f i * cs_bil C x (y i) = cs_bil C x (fun dd => ∑ i, f i * y i dd) := by
  unfold cs_bil
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun dd _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun dd' _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma cs_bil_quad {N D : ℕ} (C : Fin D → Fin D → ℝ) (ℓ : Fin N → ℝ) (a : Fin N → Fin D → ℝ) :
    ∑ i, ∑ j, ℓ i * ℓ j * cs_bil C (a i) (a j) =
      cs_bil C (fun dd => ∑ i, ℓ i * a i dd) (fun dd => ∑ i, ℓ i * a i dd) := by
  calc ∑ i, ∑ j, ℓ i * ℓ j * cs_bil C (a i) (a j)
      = ∑ i, ℓ i * ∑ j, ℓ j * cs_bil C (a i) (a j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ℓ i * cs_bil C (a i) (fun dd => ∑ i, ℓ i * a i dd) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [cs_bil_sum_right]
    _ = _ := cs_bil_sum_left C ℓ a _

lemma cs_bil_del_del {D : ℕ} (C : Fin D → Fin D → ℝ) (m m' : ℕ) :
    cs_bil C (cs_del D m) (cs_del D m') =
      if h : m < D ∧ m' < D then C ⟨m, h.1⟩ ⟨m', h.2⟩ else 0 := by
  unfold cs_bil
  have : ∀ dd, ∑ dd', cs_del D m dd * cs_del D m' dd' * C dd dd' =
      cs_del D m dd * ∑ dd', cs_del D m' dd' * C dd dd' := fun dd => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun dd' _ => by ring
  simp_rw [this, cs_sum_del]
  by_cases h : m < D
  · rw [dite_eq_left h]
    by_cases h' : m' < D
    · rw [dite_eq_left h', dite_eq_left ⟨h, h'⟩]
    · rw [dite_eq_right h', dite_eq_right (fun hh => h' hh.2)]
  · rw [dite_eq_right h, dite_eq_right (fun hh => h hh.1)]

lemma cs_bil_const_right {D : ℕ} (C : Fin D → Fin D → ℝ) (x : Fin D → ℝ) (c : ℝ) :
    cs_bil C x (fun _ => c) = c * ∑ dd, x dd * ∑ dd', C dd dd' := by
  unfold cs_bil
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun dd _ => Finset.sum_congr rfl fun dd' _ => by ring

lemma cs_sum_lin_mul {Λ : Type*} [Fintype Λ] {D : ℕ} (x y : Fin D → ℝ) (P Q : Fin D → Λ → ℝ) :
    ∑ l, (∑ a, x a * P a l) * (∑ b, y b * Q b l) =
      cs_bil (fun a b => ∑ l, P a l * Q b l) x y := by
  unfold cs_bil
  simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma cs_sum_single {L : ℕ} (f : Fin L → ℝ) (P : Fin L → Prop) [DecidablePred P] (i0 : Fin L)
    (h0 : P i0) (h1 : ∀ i, P i → i = i0) : ∑ i, f i * (if P i then 1 else 0) = f i0 := by
  rw [Finset.sum_eq_single i0]
  · rw [ite_eq_left h0, mul_one]
  · intro b _ hb
    rw [ite_eq_right (fun h => hb (h1 b h)), mul_zero]
  · simp

lemma cs_sum_comp_le {D L : ℕ} (σ : Fin D → Fin L) (hσ : Function.Injective σ) (f : Fin L → ℝ)
    (hf : ∀ i, 0 ≤ f i) : ∑ dd, f (σ dd) ≤ ∑ i, f i := by
  classical
  rw [← Finset.sum_image hσ.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i

lemma cs_cov_comm {ι Λ : Type*} [Fintype Λ] (M : ι → Λ → ℝ) (a b : ι) :
    CorrelatedDiag.cov M a b = CorrelatedDiag.cov M b a := by
  unfold CorrelatedDiag.cov
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

lemma cs_domErr_nonneg (k L D : ℕ) : 0 ≤ domErr k L D := by
  unfold domErr
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (entErr_nonneg k L D))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma cs_bandTheta_nonneg (k L : ℕ) : 0 ≤ bandTheta k L := by
  unfold bandTheta
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma cs_T_nonneg (L : ℕ) : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

/-! ### The band site coefficients in depth coordinates -/

/-- Site weights of the site `i`: the raw site variable at the depth `L-1-i`. -/
def cs_sW (L D i : ℕ) : Fin D → ℝ := cs_del D (L - 1 - i)

/-- Bond weights of the site `i`: the raw bond variables at the depths `L-2-i` (bond `(i, i+1)`,
present iff `i + 2 ≤ L`) and `L-1-i` (bond `(i-1, i)`, present iff `1 ≤ i`). -/
def cs_bW (L D i : ℕ) : Fin D → ℝ := fun dd =>
  (if i + 2 ≤ L then 1 else 0) * cs_del D (L - 2 - i) dd
    + (if 1 ≤ i then 1 else 0) * cs_del D (L - 1 - i) dd

/-- The raw site covariance block `C_site(dd, dd')`. -/
def cs_Cs (k L D : ℕ) : Fin D → Fin D → ℝ := fun dd dd' =>
  CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd')

/-- The raw bond covariance block `C_bond(dd, dd')`. -/
def cs_Cb (k L D : ℕ) : Fin D → Fin D → ℝ := fun dd dd' =>
  CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd')

/-- Row sums of a block. -/
def cs_rs {D : ℕ} (C : Fin D → Fin D → ℝ) (dd : Fin D) : ℝ := ∑ dd', C dd dd'

lemma cs_sum_bW (L D i : ℕ) (f : Fin D → ℝ) :
    ∑ dd, cs_bW L D i dd * f dd =
      (if i + 2 ≤ L then 1 else 0) * ∑ dd, cs_del D (L - 2 - i) dd * f dd
        + (if 1 ≤ i then 1 else 0) * ∑ dd, cs_del D (L - 1 - i) dd * f dd := by
  simp only [cs_bW, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

lemma cs_bil_bW_left {D : ℕ} (C : Fin D → Fin D → ℝ) (L i : ℕ) (y : Fin D → ℝ) :
    cs_bil C (cs_bW L D i) y =
      (if i + 2 ≤ L then 1 else 0) * cs_bil C (cs_del D (L - 2 - i)) y
        + (if 1 ≤ i then 1 else 0) * cs_bil C (cs_del D (L - 1 - i)) y :=
  cs_bil_add_left C _ _ _ _ y

lemma cs_bil_bW_right {D : ℕ} (C : Fin D → Fin D → ℝ) (L j : ℕ) (x : Fin D → ℝ) :
    cs_bil C x (cs_bW L D j) =
      (if j + 2 ≤ L then 1 else 0) * cs_bil C x (cs_del D (L - 2 - j))
        + (if 1 ≤ j then 1 else 0) * cs_bil C x (cs_del D (L - 1 - j)) :=
  cs_bil_add_right C _ _ x _ _

lemma cs_bandU_eq (k L D : ℕ) (j : Fin L) (l : primeWindowDE k × Bool) :
    bandU k L D j l = ∑ dd, cs_del D (L - 1 - j) dd * refMDE k L D (Fin.castAdd D dd) l := by
  rw [cs_sum_del]
  unfold bandU depthSiteN
  have hj := j.isLt
  by_cases h : L - 1 - (j : ℕ) < D
  · rw [dite_eq_left h, dite_eq_left ⟨h, hj⟩]
  · rw [dite_eq_right h, dite_eq_right (fun hh => h hh.1)]

lemma cs_bandB_eq (k L D : ℕ) (j : ℕ) (l : primeWindowDE k × Bool) :
    bandB k L D j l = (if j + 2 ≤ L then 1 else 0) *
      ∑ dd, cs_del D (L - 2 - j) dd * refMDE k L D (Fin.natAdd D dd) l := by
  rw [cs_sum_del]
  unfold bandB depthBondN
  by_cases h2 : j + 2 ≤ L
  · rw [ite_eq_left h2, one_mul]
    by_cases h : L - 2 - j < D
    · rw [dite_eq_left h, dite_eq_left ⟨h, h2⟩]
    · rw [dite_eq_right h, dite_eq_right (fun hh => h hh.1)]
  · rw [ite_eq_right h2, zero_mul, dite_eq_right (fun hh => h2 hh.2)]

/-- **The band site coefficients in depth coordinates**: the site `i` carries the raw site
variable at the depth `L-1-i` and the raw bond variables of the bonds touching it. -/
lemma cs_bandSite_eq (k L D : ℕ) (i : Fin L) (l : primeWindowDE k × Bool) :
    bandSite k L D i l = ∑ dd, cs_sW L D i dd * refMDE k L D (Fin.castAdd D dd) l
      + ∑ dd, cs_bW L D i dd * refMDE k L D (Fin.natAdd D dd) l := by
  have hi := i.isLt
  rw [cs_sum_bW]
  simp only [bandSite, siteRed, siteReduce, cs_sW]
  rw [cs_bandU_eq]
  by_cases hi0 : (i : ℕ) = 0
  · rw [ite_eq_left hi0, cs_bandB_eq, ite_eq_right (by omega : ¬ 1 ≤ (i : ℕ))]
    ring
  · rw [ite_eq_right hi0, cs_bandB_eq, cs_bandB_eq, ite_eq_left (by omega : 1 ≤ (i : ℕ)),
      ite_eq_left (by omega : (i : ℕ) - 1 + 2 ≤ L),
      show L - 2 - ((i : ℕ) - 1) = L - 1 - i by omega]
    ring

/-- **The band site covariance in depth coordinates**: `C^B_{ij} = sW_iᵀ C_site sW_j +
bW_iᵀ C_bond bW_j` (the site–bond cross terms vanish). -/
theorem cs_cov_bandSite (k L D : ℕ) (i j : Fin L) :
    CorrelatedDiag.cov (bandSite k L D) i j =
      cs_bil (cs_Cs k L D) (cs_sW L D i) (cs_sW L D j)
        + cs_bil (cs_Cb k L D) (cs_bW L D i) (cs_bW L D j) := by
  have h0 : ∀ x y : Fin D → ℝ, cs_bil (fun a b => ∑ l, refMDE k L D (Fin.castAdd D a) l *
      refMDE k L D (Fin.natAdd D b) l) x y = 0 := by
    intro x y
    unfold cs_bil
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    show x a * y b * CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D a) (Fin.natAdd D b) = 0
    rw [cov_site_bond_eq_zero, mul_zero]
  have h0' : ∀ x y : Fin D → ℝ, cs_bil (fun a b => ∑ l, refMDE k L D (Fin.natAdd D a) l *
      refMDE k L D (Fin.castAdd D b) l) x y = 0 := by
    intro x y
    unfold cs_bil
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    show x a * y b * CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D a) (Fin.castAdd D b) = 0
    rw [cs_cov_comm, cov_site_bond_eq_zero, mul_zero]
  unfold CorrelatedDiag.cov
  simp_rw [cs_bandSite_eq, add_mul, mul_add, Finset.sum_add_distrib, cs_sum_lin_mul, h0, h0']
  simp only [add_zero, zero_add]
  rfl

/-- **The band quadratic form in depth coordinates.** -/
theorem cs_covQ_bandSite (k L D : ℕ) (ℓ : Fin L → ℝ) :
    I4.covQ (bandSite k L D) ℓ =
      cs_bil (cs_Cs k L D) (fun dd => ∑ i, ℓ i * cs_sW L D i dd)
          (fun dd => ∑ i, ℓ i * cs_sW L D i dd)
        + cs_bil (cs_Cb k L D) (fun dd => ∑ i, ℓ i * cs_bW L D i dd)
          (fun dd => ∑ i, ℓ i * cs_bW L D i dd) := by
  unfold I4.covQ
  simp_rw [cs_cov_bandSite, mul_add, Finset.sum_add_distrib]
  rw [cs_bil_quad, cs_bil_quad]

/-! ### Variances -/

/-- `φ(0) = θ₀/(2π) ≤ 1/2` for `θ₀ ≤ π`. -/
lemma fejerGrid_zero_le_half {θ₀ : ℝ} (hθ' : θ₀ ≤ π) : fejerGrid θ₀ 0 ≤ 1 / 2 := by
  rw [fejerGrid_zero, div_le_iff₀ (by positivity)]
  linarith

/-- **Site variances**: `Σ_l (U^B_{jl})² ≤ T φ(0) + entErr`. -/
theorem sum_bandU_sq_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (j : Fin L) :
    ∑ l, bandU k L D j l ^ 2 ≤
      (L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) 0 + entErr k L D := by
  by_cases h : L - 1 - (j : ℕ) < D ∧ (j : ℕ) < L
  · have hc := abs_cov_site_le hPNT hk hDL ⟨L - 1 - j, h.1⟩ ⟨L - 1 - j, h.1⟩
    rw [sub_self] at hc
    calc ∑ l, bandU k L D j l ^ 2
        = CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D ⟨L - 1 - j, h.1⟩)
            (Fin.castAdd D ⟨L - 1 - j, h.1⟩) := by
          unfold CorrelatedDiag.cov
          refine Finset.sum_congr rfl fun l _ => ?_
          unfold bandU depthSiteN
          rw [dite_eq_left h, sq]
      _ ≤ _ := (le_abs_self _).trans hc
  · have h0 : ∑ l, bandU k L D j l ^ 2 = 0 := Finset.sum_eq_zero fun l _ => by
      unfold bandU depthSiteN
      rw [dite_eq_right h]
      ring
    rw [h0]
    have := fejerGrid_nonneg (cs_bandTheta_nonneg k L) 0
    have := cs_T_nonneg L
    have := entErr_nonneg k L D
    positivity

/-- **Bond variances**: `Σ_l (B^B_{jl})² ≤ (T/4) φ(0) + entErr`. -/
theorem sum_bandB_sq_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (j : ℕ) :
    ∑ l, bandB k L D j l ^ 2 ≤
      (L : ℝ) ^ ((1 : ℝ) / 3) / 4 * fejerGrid (bandTheta k L) 0 + entErr k L D := by
  by_cases h : L - 2 - j < D ∧ j + 2 ≤ L
  · have hc := abs_cov_bond_le hPNT hk hDL ⟨L - 2 - j, h.1⟩ ⟨L - 2 - j, h.1⟩
    rw [sub_self] at hc
    calc ∑ l, bandB k L D j l ^ 2
        = CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D ⟨L - 2 - j, h.1⟩)
            (Fin.natAdd D ⟨L - 2 - j, h.1⟩) := by
          unfold CorrelatedDiag.cov
          refine Finset.sum_congr rfl fun l _ => ?_
          unfold bandB depthBondN
          rw [dite_eq_left h, sq]
      _ ≤ _ := (le_abs_self _).trans hc
  · have h0 : ∑ l, bandB k L D j l ^ 2 = 0 := Finset.sum_eq_zero fun l _ => by
      unfold bandB depthBondN
      rw [dite_eq_right h]
      ring
    rw [h0]
    have := fejerGrid_nonneg (cs_bandTheta_nonneg k L) 0
    have := cs_T_nonneg L
    have := entErr_nonneg k L D
    positivity

/-! ### Deep sites -/

/-- Beyond the depth `D` the band site noise vanishes. -/
theorem bandSite_eq_zero_of_deep {k L D : ℕ} (i : Fin L) (hi : D < L - 1 - (i : ℕ))
    (l : primeWindowDE k × Bool) : bandSite k L D i l = 0 := by
  rw [cs_bandSite_eq, cs_sum_bW]
  simp only [cs_sW]
  rw [cs_sum_del, cs_sum_del, cs_sum_del,
    dite_eq_right (show ¬ (L - 1 - (i : ℕ) < D) by omega),
    dite_eq_right (show ¬ (L - 2 - (i : ℕ) < D) by omega),
    dite_eq_right (show ¬ (L - 1 - (i : ℕ) < D) by omega)]
  ring

/-- Beyond the depth `D` the band site covariances vanish. -/
theorem cov_bandSite_eq_zero_of_deep {k L D : ℕ} (i j : Fin L)
    (h : D < L - 1 - (i : ℕ) ∨ D < L - 1 - (j : ℕ)) :
    CorrelatedDiag.cov (bandSite k L D) i j = 0 := by
  unfold CorrelatedDiag.cov
  rcases h with h | h
  · simp [bandSite_eq_zero_of_deep i h]
  · simp [bandSite_eq_zero_of_deep j h]

/-! ### Domination -/

lemma cs_vS_eq {L D : ℕ} (hDL : D ≤ L) (ℓ : Fin L → ℝ) (dd : Fin D) :
    ∑ i, ℓ i * cs_sW L D i dd = ℓ ⟨L - 1 - dd, by have := dd.isLt; omega⟩ := by
  have hdd := dd.isLt
  exact cs_sum_single ℓ (fun i : Fin L => (dd : ℕ) = L - 1 - i) _
    (by show (dd : ℕ) = L - 1 - (L - 1 - dd); omega)
    (fun i hi => Fin.ext (by have := i.isLt; show (i : ℕ) = L - 1 - dd; omega))

lemma cs_vB_eq {L D : ℕ} (hDL : D + 1 ≤ L) (ℓ : Fin L → ℝ) (dd : Fin D) :
    ∑ i, ℓ i * cs_bW L D i dd =
      ℓ ⟨L - 2 - dd, by have := dd.isLt; omega⟩ + ℓ ⟨L - 1 - dd, by have := dd.isLt; omega⟩ := by
  have hdd := dd.isLt
  simp only [cs_bW, cs_del, ite_zero_mul_ite_zero, mul_one, mul_add, Finset.sum_add_distrib]
  congr 1
  · exact cs_sum_single ℓ (fun i : Fin L => (i : ℕ) + 2 ≤ L ∧ (dd : ℕ) = L - 2 - i) _
      (by show L - 2 - dd + 2 ≤ L ∧ (dd : ℕ) = L - 2 - (L - 2 - dd); omega)
      (fun i hi => Fin.ext (by have := i.isLt; show (i : ℕ) = L - 2 - dd; omega))
  · exact cs_sum_single ℓ (fun i : Fin L => 1 ≤ (i : ℕ) ∧ (dd : ℕ) = L - 1 - i) _
      (by show 1 ≤ L - 1 - dd ∧ (dd : ℕ) = L - 1 - (L - 1 - dd); omega)
      (fun i hi => Fin.ext (by have := i.isLt; show (i : ℕ) = L - 1 - dd; omega))

/-- **Domination**: `ℓᵀ C^B ℓ ≤ (1 + δ) ℓᵀ C^W ℓ`. -/
theorem covQ_bandSite_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * π) (ℓ : Fin L → ℝ) :
    I4.covQ (bandSite k L D) ℓ ≤ (1 + domErr k L D) * I4.covQ (whiteSite L) ℓ := by
  have hT0 := cs_T_nonneg L
  have hδ := cs_domErr_nonneg k L D
  rw [cs_covQ_bandSite, covQ_whiteSite_eq]
  have h1 : cs_bil (cs_Cs k L D) (fun dd => ∑ i, ℓ i * cs_sW L D i dd)
      (fun dd => ∑ i, ℓ i * cs_sW L D i dd) ≤ (1 + domErr k L D) * (L : ℝ) ^ ((1 : ℝ) / 3) *
        ∑ dd, (∑ i, ℓ i * cs_sW L D i dd) ^ 2 :=
    site_domination hPNT hk hDL hθ _
  have h2 : cs_bil (cs_Cb k L D) (fun dd => ∑ i, ℓ i * cs_bW L D i dd)
      (fun dd => ∑ i, ℓ i * cs_bW L D i dd) ≤ (1 + domErr k L D) * ((L : ℝ) ^ ((1 : ℝ) / 3) / 4) *
        ∑ dd, (∑ i, ℓ i * cs_bW L D i dd) ^ 2 :=
    bond_domination hPNT hk hDL hθ _
  have h3 : ∑ dd : Fin D, (∑ i, ℓ i * cs_sW L D i dd) ^ 2 ≤ ∑ i, ℓ i ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun dd _ => by
      rw [cs_vS_eq (by omega)])) ?_
    refine cs_sum_comp_le (fun dd : Fin D => (⟨L - 1 - dd, by have := dd.isLt; omega⟩ : Fin L))
      (fun a b hab => ?_) (fun i => ℓ i ^ 2) (fun i => sq_nonneg _)
    simp only [Fin.mk.injEq] at hab
    have := a.isLt
    have := b.isLt
    exact Fin.ext (by omega)
  have h4 : ∑ dd : Fin D, (∑ i, ℓ i * cs_bW L D i dd) ^ 2 ≤
      ∑ j : Fin L, (if h : (j : ℕ) + 1 < L then (ℓ j + ℓ ⟨j + 1, h⟩) ^ 2 else 0) := by
    have hσ : ∀ dd : Fin D, L - 2 - (dd : ℕ) < L := fun dd => by have := dd.isLt; omega
    calc ∑ dd : Fin D, (∑ i, ℓ i * cs_bW L D i dd) ^ 2
        = ∑ dd : Fin D, (fun j : Fin L =>
            if h : (j : ℕ) + 1 < L then (ℓ j + ℓ ⟨j + 1, h⟩) ^ 2 else 0) ⟨L - 2 - dd, hσ dd⟩ := by
          refine Finset.sum_congr rfl fun dd _ => ?_
          have hdd := dd.isLt
          rw [cs_vB_eq (by omega)]
          show _ = if h : L - 2 - (dd : ℕ) + 1 < L then
            (ℓ ⟨L - 2 - dd, hσ dd⟩ + ℓ ⟨L - 2 - dd + 1, h⟩) ^ 2 else 0
          rw [dite_eq_left (by omega)]
          have e : (⟨L - 1 - (dd : ℕ), by omega⟩ : Fin L) = ⟨L - 2 - dd + 1, by omega⟩ :=
            Fin.ext (by show L - 1 - (dd : ℕ) = L - 2 - dd + 1; omega)
          rw [e]
      _ ≤ _ := by
          refine cs_sum_comp_le (fun dd : Fin D => (⟨L - 2 - dd, hσ dd⟩ : Fin L))
            (fun a b hab => ?_)
            (fun j : Fin L => if h : (j : ℕ) + 1 < L then (ℓ j + ℓ ⟨j + 1, h⟩) ^ 2 else 0)
            (fun j => by split_ifs <;> positivity)
          simp only [Fin.mk.injEq] at hab
          have := a.isLt
          have := b.isLt
          exact Fin.ext (by omega)
  have h5 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + domErr k L D) hT0)
  have h6 := mul_le_mul_of_nonneg_left h4
    (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + domErr k L D) (by positivity :
      (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) / 4))
  nlinarith

/-! ### Entries -/

lemma cs_abs_bil_site (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (m m' : ℕ) :
    |cs_bil (cs_Cs k L D) (cs_del D m) (cs_del D m')| ≤
      (L : ℝ) ^ ((1 : ℝ) / 3) * fejerGrid (bandTheta k L) ((m : ℤ) - m') + entErr k L D := by
  rw [cs_bil_del_del]
  split_ifs with h
  · exact abs_cov_site_le hPNT hk hDL ⟨m, h.1⟩ ⟨m', h.2⟩
  · rw [abs_zero]
    have := fejerGrid_nonneg (cs_bandTheta_nonneg k L) ((m : ℤ) - m')
    have := cs_T_nonneg L
    have := entErr_nonneg k L D
    positivity

lemma cs_abs_bil_bond (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (m m' : ℕ) :
    |cs_bil (cs_Cb k L D) (cs_del D m) (cs_del D m')| ≤
      (L : ℝ) ^ ((1 : ℝ) / 3) / 4 * fejerGrid (bandTheta k L) ((m : ℤ) - m') + entErr k L D := by
  rw [cs_bil_del_del]
  split_ifs with h
  · exact abs_cov_bond_le hPNT hk hDL ⟨m, h.1⟩ ⟨m', h.2⟩
  · rw [abs_zero]
    have := fejerGrid_nonneg (cs_bandTheta_nonneg k L) ((m : ℤ) - m')
    have := cs_T_nonneg L
    have := entErr_nonneg k L D
    positivity

lemma cs_abs_ite_mul_le {P Q : Prop} [Decidable P] [Decidable Q] {x X : ℝ} (hX : 0 ≤ X)
    (h : P → Q → |x| ≤ X) :
    |(if P then (1 : ℝ) else 0) * ((if Q then (1 : ℝ) else 0) * x)| ≤ X := by
  by_cases hP : P
  · by_cases hQ : Q
    · rw [ite_eq_left hP, ite_eq_left hQ, one_mul, one_mul]
      exact h hP hQ
    · rw [ite_eq_right hQ, zero_mul, mul_zero, abs_zero]
      exact hX
  · rw [ite_eq_right hP, zero_mul, abs_zero]
    exact hX

/-- **Off-diagonal entries**: `|C^B_{ij}| ≤ kapEnv k L D i j`
(`T (φ(n) + (φ(n-1) + 2φ(n) + φ(n+1))/4) + 5 entErr`, `n = i - j`, for both depths `≤ D`;
`C^B_{ij} = 0` otherwise). The bound holds on the diagonal too. -/
theorem abs_cov_bandSite_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k)
    (hDL : 4 * D ≤ L) (i j : Fin L) (_hij : i ≠ j) :
    |CorrelatedDiag.cov (bandSite k L D) i j| ≤ kapEnv k L D i j := by
  have hi := i.isLt
  have hj := j.isLt
  have hT0 := cs_T_nonneg L
  have he0 := entErr_nonneg k L D
  have hθ0 := cs_bandTheta_nonneg k L
  unfold kapEnv
  split_ifs with hdep
  · rw [cs_cov_bandSite, cs_bil_bW_left, cs_bil_bW_right, cs_bil_bW_right]
    set φ := fejerGrid (bandTheta k L) with hφ
    set T := (L : ℝ) ^ ((1 : ℝ) / 3) with hT
    set e := entErr k L D with he
    have hn := fejerGrid_nonneg hθ0 ((i : ℤ) - j)
    have hn1 := fejerGrid_nonneg hθ0 ((i : ℤ) - j + 1)
    have hn2 := fejerGrid_nonneg hθ0 ((i : ℤ) - j - 1)
    -- the site term
    have hS : |cs_bil (cs_Cs k L D) (cs_sW L D i) (cs_sW L D j)| ≤ T * φ ((i : ℤ) - j) + e := by
      have := cs_abs_bil_site hPNT hk hDL (L - 1 - i) (L - 1 - j)
      rwa [show ((L - 1 - (i : ℕ) : ℕ) : ℤ) - ((L - 1 - (j : ℕ) : ℕ) : ℤ) = -((i : ℤ) - j) by
        omega, fejerGrid_neg] at this
    -- the four bond terms
    have hB11 : |(if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 2 - j)))| ≤
        T / 4 * φ ((i : ℤ) - j) + e := by
      refine cs_abs_ite_mul_le (by positivity) fun h1 h2 => ?_
      have := cs_abs_bil_bond hPNT hk hDL (L - 2 - i) (L - 2 - j)
      rwa [show ((L - 2 - (i : ℕ) : ℕ) : ℤ) - ((L - 2 - (j : ℕ) : ℕ) : ℤ) = -((i : ℤ) - j) by
        omega, fejerGrid_neg] at this
    have hB12 : |(if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 1 - j)))| ≤
        T / 4 * φ ((i : ℤ) - j + 1) + e := by
      refine cs_abs_ite_mul_le (by positivity) fun h1 h2 => ?_
      have := cs_abs_bil_bond hPNT hk hDL (L - 2 - i) (L - 1 - j)
      rwa [show ((L - 2 - (i : ℕ) : ℕ) : ℤ) - ((L - 1 - (j : ℕ) : ℕ) : ℤ) = -((i : ℤ) - j + 1) by
        omega, fejerGrid_neg] at this
    have hB21 : |(if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 2 - j)))| ≤
        T / 4 * φ ((i : ℤ) - j - 1) + e := by
      refine cs_abs_ite_mul_le (by positivity) fun h1 h2 => ?_
      have := cs_abs_bil_bond hPNT hk hDL (L - 1 - i) (L - 2 - j)
      rwa [show ((L - 1 - (i : ℕ) : ℕ) : ℤ) - ((L - 2 - (j : ℕ) : ℕ) : ℤ) = -((i : ℤ) - j - 1) by
        omega, fejerGrid_neg] at this
    have hB22 : |(if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 1 - j)))| ≤
        T / 4 * φ ((i : ℤ) - j) + e := by
      refine cs_abs_ite_mul_le (by positivity) fun h1 h2 => ?_
      have := cs_abs_bil_bond hPNT hk hDL (L - 1 - i) (L - 1 - j)
      rwa [show ((L - 1 - (i : ℕ) : ℕ) : ℤ) - ((L - 1 - (j : ℕ) : ℕ) : ℤ) = -((i : ℤ) - j) by
        omega, fejerGrid_neg] at this
    rw [mul_add, mul_add]
    have t1 := abs_add_le (cs_bil (cs_Cs k L D) (cs_sW L D i) (cs_sW L D j))
      ((if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 2 - j))) +
       (if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 1 - j))) +
       ((if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 2 - j))) +
       (if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 1 - j)))))
    have t2 := abs_add_le
      ((if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 2 - j))) +
       (if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 1 - j))))
      ((if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 2 - j))) +
       (if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 1 - j))))
    have t3 := abs_add_le
      ((if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 2 - j))))
      ((if (i : ℕ) + 2 ≤ L then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 2 - i)) (cs_del D (L - 1 - j))))
    have t4 := abs_add_le
      ((if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if (j : ℕ) + 2 ≤ L then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 2 - j))))
      ((if 1 ≤ (i : ℕ) then (1 : ℝ) else 0) * ((if 1 ≤ (j : ℕ) then (1 : ℝ) else 0) *
        cs_bil (cs_Cb k L D) (cs_del D (L - 1 - i)) (cs_del D (L - 1 - j))))
    linarith
  · rw [cov_bandSite_eq_zero_of_deep i j (by omega), abs_zero]

/-! ### Row sums -/

lemma cs_bil_sum_right' {ι : Type*} [Fintype ι] {D : ℕ} (C : Fin D → Fin D → ℝ)
    (x : Fin D → ℝ) (y : ι → Fin D → ℝ) :
    ∑ i, cs_bil C x (y i) = cs_bil C x (fun dd => ∑ i, y i dd) := by
  simpa using cs_bil_sum_right C (fun _ => (1 : ℝ)) x y

lemma cs_sum_sW {L D : ℕ} (hDL : D ≤ L) (dd : Fin D) : ∑ j : Fin L, cs_sW L D j dd = 1 := by
  simpa using cs_vS_eq hDL (fun _ => (1 : ℝ)) dd

lemma cs_sum_bW' {L D : ℕ} (hDL : D + 1 ≤ L) (dd : Fin D) :
    ∑ j : Fin L, cs_bW L D j dd = 2 := by
  have := cs_vB_eq hDL (fun _ => (1 : ℝ)) dd
  simp only [one_mul] at this
  rw [this]
  norm_num

/-- **Row sums of the band covariance in depth coordinates**: `Σ_j C^B_{ij}` is the raw site
row sum at the depth of `i` plus twice the raw bond row sums of the bonds touching `i`. -/
theorem cs_rowsum_bandSite (k : ℕ) {L D : ℕ} (hDL : D + 1 ≤ L) (i : Fin L) :
    ∑ j, CorrelatedDiag.cov (bandSite k L D) i j =
      (if h : L - 1 - (i : ℕ) < D then cs_rs (cs_Cs k L D) ⟨L - 1 - i, h⟩ else 0)
        + 2 * ((if (i : ℕ) + 2 ≤ L then 1 else 0) *
                (if h : L - 2 - (i : ℕ) < D then cs_rs (cs_Cb k L D) ⟨L - 2 - i, h⟩ else 0)
              + (if 1 ≤ (i : ℕ) then 1 else 0) *
                (if h : L - 1 - (i : ℕ) < D then cs_rs (cs_Cb k L D) ⟨L - 1 - i, h⟩ else 0)) := by
  simp_rw [cs_cov_bandSite]
  rw [Finset.sum_add_distrib, cs_bil_sum_right', cs_bil_sum_right']
  have e1 : (fun dd => ∑ j : Fin L, cs_sW L D j dd) = fun _ => (1 : ℝ) :=
    funext fun dd => cs_sum_sW (by omega) dd
  have e2 : (fun dd => ∑ j : Fin L, cs_bW L D j dd) = fun _ => (2 : ℝ) :=
    funext fun dd => cs_sum_bW' hDL dd
  rw [e1, e2, cs_bil_const_right, cs_bil_const_right, one_mul, cs_sum_bW]
  simp only [cs_sW]
  rw [cs_sum_del, cs_sum_del, cs_sum_del]
  rfl

lemma cs_rs_site_ge_crude (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (dd : Fin D) : -(D * entErr k L D) ≤ cs_rs (cs_Cs k L D) dd := by
  have h1 : ∀ dd' : Fin D, -entErr k L D ≤ cs_Cs k L D dd dd' := by
    intro dd'
    have h := abs_cov_site_sub_le hPNT hk hDL dd dd'
    have := mul_nonneg (cs_T_nonneg L)
      (fejerGrid_nonneg (cs_bandTheta_nonneg k L) ((dd : ℤ) - dd'))
    rw [abs_le] at h
    show -entErr k L D ≤ CorrelatedDiag.cov (refMDE k L D) (Fin.castAdd D dd) (Fin.castAdd D dd')
    linarith [h.1]
  calc -(D * entErr k L D) = ∑ dd' : Fin D, -entErr k L D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun dd' _ => h1 dd'

lemma cs_rs_bond_ge_crude (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (dd : Fin D) : -(D * entErr k L D / 4) ≤ cs_rs (cs_Cb k L D) dd := by
  have h1 : ∀ dd' : Fin D, -(entErr k L D / 4) ≤ cs_Cb k L D dd dd' := by
    intro dd'
    have h := abs_cov_bond_sub_le hPNT hk hDL dd dd'
    have := mul_nonneg (div_nonneg (cs_T_nonneg L) (by norm_num : (0 : ℝ) ≤ 4))
      (fejerGrid_nonneg (cs_bandTheta_nonneg k L) ((dd : ℤ) - dd'))
    rw [abs_le] at h
    show -(entErr k L D / 4) ≤
      CorrelatedDiag.cov (refMDE k L D) (Fin.natAdd D dd) (Fin.natAdd D dd')
    linarith [h.1]
  calc -(D * entErr k L D / 4) = ∑ dd' : Fin D, -(entErr k L D / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun dd' _ => h1 dd'

lemma cs_dite_ge {D : ℕ} (m : ℕ) (R : Fin D → ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ dd, -c ≤ R dd) :
    -c ≤ (if h : m < D then R ⟨m, h⟩ else 0) := by
  split_ifs
  · exact h _
  · linarith

lemma cs_ite_mul_ge {P : Prop} [Decidable P] {x c : ℝ} (hc : 0 ≤ c) (h : -c ≤ x) :
    -c ≤ (if P then (1 : ℝ) else 0) * x := by
  split_ifs <;> linarith

lemma cs_fejerTail_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (m : ℕ) : 0 ≤ fejerTail θ m := by
  unfold fejerTail
  exact div_nonneg (by norm_num) (mul_nonneg (mul_nonneg pi_pos.le hθ) (Nat.cast_nonneg _))

lemma cs_fejerTail_succ_le {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m) :
    fejerTail θ (m + 1) ≤ fejerTail θ m := by
  unfold fejerTail
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hπθ : 0 < π * θ := mul_pos pi_pos hθ
  have h1 : 0 < π * θ * (m : ℝ) := mul_pos hπθ (by linarith)
  have h2 : 0 < π * θ * ((m + 1 : ℕ) : ℝ) := mul_pos hπθ (by push_cast; linarith)
  rw [div_le_div_iff₀ h2 h1]
  push_cast
  nlinarith

/-- **Row sums**: `(1+δ) Σ_j C^W_{ij} - Σ_j C^B_{ij} ≤ rhoEnv k L D i`. -/
theorem rowsum_bandSite_le (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * π) (i : Fin L) :
    (1 + domErr k L D) * ∑ j, CorrelatedDiag.cov (whiteSite L) i j
      - ∑ j, CorrelatedDiag.cov (bandSite k L D) i j ≤ rhoEnv k L D i := by
  have hi := i.isLt
  have hT0 := cs_T_nonneg L
  have he0 := entErr_nonneg k L D
  have hδ0 := cs_domErr_nonneg k L D
  have hθ0 := cs_bandTheta_nonneg k L
  have hDe : 0 ≤ (D : ℝ) * entErr k L D := mul_nonneg (Nat.cast_nonneg _) he0
  rw [cs_rowsum_bandSite k (by omega) i]
  have cS : -(D * entErr k L D) ≤
      (if h : L - 1 - (i : ℕ) < D then cs_rs (cs_Cs k L D) ⟨L - 1 - i, h⟩ else 0) :=
    cs_dite_ge _ _ hDe (cs_rs_site_ge_crude hPNT hk hDL)
  have cB1 : -(D * entErr k L D / 4) ≤ (if (i : ℕ) + 2 ≤ L then 1 else 0) *
      (if h : L - 2 - (i : ℕ) < D then cs_rs (cs_Cb k L D) ⟨L - 2 - i, h⟩ else 0) :=
    cs_ite_mul_ge (by positivity) (cs_dite_ge _ _ (by positivity) (cs_rs_bond_ge_crude hPNT hk hDL))
  have cB2 : -(D * entErr k L D / 4) ≤ (if 1 ≤ (i : ℕ) then 1 else 0) *
      (if h : L - 1 - (i : ℕ) < D then cs_rs (cs_Cb k L D) ⟨L - 1 - i, h⟩ else 0) :=
    cs_ite_mul_ge (by positivity) (cs_dite_ge _ _ (by positivity) (cs_rs_bond_ge_crude hPNT hk hDL))
  have hW := sum_cov_whiteSite_le i
  unfold rhoEnv
  by_cases hdd : 2 * (L - 1 - (i : ℕ)) < D
  · -- near the edge: `2 dd < D`
    rw [ite_eq_left hdd]
    have hm : L - 1 - (i : ℕ) < D := by omega
    have hi1 : 1 ≤ (i : ℕ) := by omega
    have hθpos : 0 < bandTheta k L := bandTheta_pos k (by omega)
    obtain ⟨dd, hdd_eq⟩ : ∃ dd : Fin D, (dd : ℕ) = L - 1 - i := ⟨⟨L - 1 - i, hm⟩, rfl⟩
    have e_dd : (⟨L - 1 - (i : ℕ), hm⟩ : Fin D) = dd := Fin.ext hdd_eq.symm
    rw [dite_eq_left hm, dite_eq_left hm, e_dd, ite_eq_left hi1]
    have key_s : (L : ℝ) ^ ((1 : ℝ) / 3) *
          (1 - fejerTail (bandTheta k L) (min (dd : ℕ) (D - 1 - dd) + 1))
        - D * entErr k L D ≤ cs_rs (cs_Cs k L D) dd := rowsum_site_ge hPNT hk hDL hθ dd
    have key_b : (L : ℝ) ^ ((1 : ℝ) / 3) / 4 *
          (1 - fejerTail (bandTheta k L) (min (dd : ℕ) (D - 1 - dd) + 1))
        - D * entErr k L D / 4 ≤ cs_rs (cs_Cb k L D) dd := rowsum_bond_ge hPNT hk hDL hθ dd
    rw [show min (dd : ℕ) (D - 1 - dd) = dd by omega] at key_s key_b
    by_cases h0 : (dd : ℕ) = 0
    · -- the edge site `i = L - 1`
      rw [ite_eq_right (show ¬ ((i : ℕ) + 2 ≤ L) by omega),
        sum_cov_whiteSite_last (by omega) i (by omega),
        show max (L - 1 - (i : ℕ)) 1 = 1 by omega]
      rw [h0, zero_add] at key_s key_b
      have hF := cs_fejerTail_nonneg hθ0 1
      have h1 := mul_nonneg hT0 hF
      have h2 := mul_nonneg hδ0 hT0
      nlinarith
    · -- `1 ≤ dd`: two bonds
      have hdd1 : 1 ≤ (dd : ℕ) := by omega
      have hm1 : L - 2 - (i : ℕ) < D := by omega
      obtain ⟨dd1, hdd1_eq⟩ : ∃ dd1 : Fin D, (dd1 : ℕ) = L - 2 - i := ⟨⟨L - 2 - i, hm1⟩, rfl⟩
      have e_dd1 : (⟨L - 2 - (i : ℕ), hm1⟩ : Fin D) = dd1 := Fin.ext hdd1_eq.symm
      rw [ite_eq_left (show (i : ℕ) + 2 ≤ L by omega), dite_eq_left hm1, e_dd1,
        sum_cov_whiteSite_bulk i hi1 (by omega),
        show max (L - 1 - (i : ℕ)) 1 = dd by omega]
      have key_b1 : (L : ℝ) ^ ((1 : ℝ) / 3) / 4 *
            (1 - fejerTail (bandTheta k L) (min (dd1 : ℕ) (D - 1 - dd1) + 1))
          - D * entErr k L D / 4 ≤ cs_rs (cs_Cb k L D) dd1 := rowsum_bond_ge hPNT hk hDL hθ dd1
      rw [show min (dd1 : ℕ) (D - 1 - dd1) + 1 = dd by omega] at key_b1
      have hF := cs_fejerTail_succ_le hθpos hdd1
      have hF0 := cs_fejerTail_nonneg hθ0 (dd : ℕ)
      have hF1 := cs_fejerTail_nonneg hθ0 ((dd : ℕ) + 1)
      have h1 := mul_le_mul_of_nonneg_left hF hT0
      have h2 := mul_nonneg hδ0 hT0
      nlinarith
  · -- away from the edge: crude bounds
    rw [ite_eq_right hdd]
    have := mul_le_mul_of_nonneg_left hW (by linarith : (0 : ℝ) ≤ 1 + domErr k L D)
    linarith

/-! ### The high-pass pathwise bound (PROOF.md §6.4) -/

lemma cs_cov_smul {N : ℕ} {Λ : Type*} [Fintype Λ] (c : ℝ) (M : Fin N → Λ → ℝ) (i j : Fin N) :
    CorrelatedDiag.cov (fun j l => c * M j l) i j = c ^ 2 * CorrelatedDiag.cov M i j := by
  unfold CorrelatedDiag.cov
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- `ℓᵀZℓ = Σ_i r_i ℓ_i² - ½ Σ_{ij} Z_{ij} (ℓ_i - ℓ_j)²` for symmetric `Z`, `r_i = Σ_j Z_{ij}`. -/
lemma cs_quad_identity {N : ℕ} (Z : Fin N → Fin N → ℝ) (hZ : ∀ i j, Z i j = Z j i)
    (ℓ : Fin N → ℝ) :
    ∑ i, ∑ j, ℓ i * ℓ j * Z i j =
      ∑ i, (∑ j, Z i j) * ℓ i ^ 2 - (1 / 2) * ∑ i, ∑ j, Z i j * (ℓ i - ℓ j) ^ 2 := by
  have h1 : ∑ i, ∑ j, Z i j * (ℓ i - ℓ j) ^ 2 =
      ∑ i, ∑ j, Z i j * ℓ i ^ 2 + ∑ i, ∑ j, Z i j * ℓ j ^ 2
        - 2 * ∑ i, ∑ j, ℓ i * ℓ j * Z i j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, Z i j * ℓ j ^ 2 = ∑ i, ∑ j, Z i j * ℓ i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hZ]
  have h3 : ∑ i, ∑ j, Z i j * ℓ i ^ 2 = ∑ i, (∑ j, Z i j) * ℓ i ^ 2 :=
    Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  rw [h1, h2, h3]
  ring

/-- **The high-pass pathwise bound** (PROOF.md §6.4): with `Z = (1+δ)C^W - C^B`,
`½ ℓᵀZℓ ≤ ½ Σ_i ρ_i ℓ_i² + ¼ Σ_{ij} κ_{ij} (ℓ_i - ℓ_j)²`. -/
theorem highpass_pathwise (hPNT : PNTJohnstonYang) {k L D : ℕ} (hk : 1 ≤ k) (hDL : 4 * D ≤ L)
    (hθ : bandTheta k L ≤ 2 * π) (ℓ : Fin L → ℝ) :
    (I4.covQ (fun j l => Real.sqrt (1 + domErr k L D) * whiteSite L j l) ℓ
        - I4.covQ (bandSite k L D) ℓ) / 2 ≤
      (1 / 2) * ∑ i, rhoEnv k L D i * ℓ i ^ 2
        + (1 / 4) * ∑ i, ∑ j, kapEnv k L D i j * (ℓ i - ℓ j) ^ 2 := by
  have hδ := cs_domErr_nonneg k L D
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin L → Fin L → ℝ, Z = fun i j =>
      (1 + domErr k L D) * CorrelatedDiag.cov (whiteSite L) i j
        - CorrelatedDiag.cov (bandSite k L D) i j := ⟨_, rfl⟩
  have hZij : ∀ i j, Z i j = (1 + domErr k L D) * CorrelatedDiag.cov (whiteSite L) i j
      - CorrelatedDiag.cov (bandSite k L D) i j := fun i j => by rw [hZ]
  have hcovQ : I4.covQ (fun j l => Real.sqrt (1 + domErr k L D) * whiteSite L j l) ℓ
      - I4.covQ (bandSite k L D) ℓ = ∑ i, ∑ j, ℓ i * ℓ j * Z i j := by
    unfold I4.covQ
    simp_rw [cs_cov_smul, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + domErr k L D)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hZij]; ring
  have hsym : ∀ i j, Z i j = Z j i := fun i j => by
    rw [hZij, hZij, cs_cov_comm (whiteSite L) i j, cs_cov_comm (bandSite k L D) i j]
  rw [hcovQ, cs_quad_identity Z hsym ℓ]
  have hr : ∑ i, (∑ j, Z i j) * ℓ i ^ 2 ≤ ∑ i, rhoEnv k L D i * ℓ i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := rowsum_bandSite_le hPNT hk hDL hθ i
    simp_rw [hZij]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact this
  have hk' : ∑ i, ∑ j, -(Z i j * (ℓ i - ℓ j) ^ 2) ≤
      ∑ i, ∑ j, kapEnv k L D i j * (ℓ i - ℓ j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · have h1 := abs_cov_bandSite_le hPNT hk hDL i j hij
      have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + domErr k L D)
        (cov_whiteSite_nonneg i j)
      have h3 := le_abs_self (CorrelatedDiag.cov (bandSite k L D) i j)
      have h4 : -Z i j ≤ kapEnv k L D i j := by
        rw [hZij]
        linarith
      have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (ℓ i - ℓ j))
      linarith
  have hneg : ∑ i, ∑ j, -(Z i j * (ℓ i - ℓ j) ^ 2) = -∑ i, ∑ j, Z i j * (ℓ i - ℓ j) ^ 2 := by
    simp only [Finset.sum_neg_distrib]
  linarith

end

end MellinAveraging.BandWhite

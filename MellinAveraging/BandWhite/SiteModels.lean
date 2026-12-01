import Mathlib
import MellinAveraging.BandWhite.Domination
import MellinAveraging.BandWhite.Sandwich

/-!
# The two site-reduced Gaussian models (band vs white, `notes/band_white/PROOF.md` §2)

Shared definitions for the assembly of step 3.

* `linComb M g = (Σ_l M i l g_l)_i`: the Gaussian field with coefficient matrix `M`.
* Band model (`TridiagDE.gaussZDE`): site coefficients `bandU k L D` (site `j`, depth
  `L-1-j < D`), bond coefficients `bandB k L D` (bond `(j, j+1)`, depth `L-2-j < D`), so that
  `nearNoiseDE L D (refValDEG k L D g) = tridiag (linComb (bandU k L D) g) (linComb (bandB k L D) g)`
  (`nearNoiseDE_refValDEG_eq_tridiag`).
* White model (`I5Compare.diagLaw`, `I5Compare.bondLawW`, in standard Gaussian coordinates
  `g : Fin L ⊕ Fin L → ℝ`): `H^W = H₀ + tridiag(-L^{1/6} g_site, -(L^{1/6}/2) g_bond)`,
  coefficients `whiteU L`, `whiteB L` (the bond `L-1` is absent).
* Site reductions (`siteReduce`, `ξ_j = U_j + B_j + B_{j-1}`): `bandSite k L D`, `whiteSite L`,
  with `siteReduce (linComb U g) (linComb B g) = I4.gaussPot (siteRed U B) g`
  (`siteReduce_linComb`).
* The envelopes of the high-pass first moment (PROOF.md §6.4): `rhoEnv k L D i` (row sums of
  `(1+δ)C^W - C^B`) and `kapEnv k L D i j` (off-diagonal entries `|C^B_{ij}|`), with
  `δ = domErr k L D`, `T = L^{1/3}`, `θ₀ = bandTheta k L`, `φ = fejerGrid θ₀`.
-/

open Real Finset

namespace MellinAveraging.BandWhite

open MellinAveraging.TridiagDE MellinAveraging.SAO

noncomputable section

/-! ### Linear Gaussian fields -/

/-- The field `(Σ_l M i l g_l)_i` with coefficient matrix `M`. -/
def linComb {ι Λ : Type*} [Fintype Λ] (M : ι → Λ → ℝ) (g : Λ → ℝ) : ι → ℝ :=
  fun i => ∑ l, M i l * g l

/-- The site reduction of the coefficient matrices `U` (sites) and `B` (bonds). -/
def siteRed {L : ℕ} {Λ : Type*} (U : Fin L → Λ → ℝ) (B : ℕ → Λ → ℝ) : Fin L → Λ → ℝ :=
  fun j l => siteReduce (fun i => U i l) (fun i => B i l) j

lemma siteReduce_linComb {L : ℕ} {Λ : Type*} [Fintype Λ] (U : Fin L → Λ → ℝ) (B : ℕ → Λ → ℝ)
    (g : Λ → ℝ) :
    siteReduce (linComb U g) (linComb B g) = I4.gaussPot (siteRed U B) g := by
  funext j
  simp only [siteReduce, linComb, I4.gaussPot, siteRed]
  split_ifs <;> simp [Finset.sum_add_distrib, add_mul]

/-! ### The band model -/

/-- Band site coefficients: column `l` of the site field at site `j` (depth `L-1-j < D`). -/
def bandU (k L D : ℕ) (j : Fin L) (l : primeWindowDE k × Bool) : ℝ :=
  depthSiteN L D (fun i => refMDE k L D i l) j

/-- Band bond coefficients: column `l` of the bond field at the bond `(j, j+1)`
(depth `L-2-j < D`). -/
def bandB (k L D : ℕ) (j : ℕ) (l : primeWindowDE k × Bool) : ℝ :=
  depthBondN L D (fun i => refMDE k L D i l) j

/-- The site-reduced band coefficients `ξ^B = U^B + B^B_j + B^B_{j-1}`. -/
def bandSite (k L D : ℕ) : Fin L → primeWindowDE k × Bool → ℝ :=
  siteRed (bandU k L D) (bandB k L D)

lemma depthSiteN_refValDEG (k L D : ℕ) (g : primeWindowDE k × Bool → ℝ) (j : ℕ) :
    depthSiteN L D (refValDEG k L D g) j =
      ∑ l, depthSiteN L D (fun i => refMDE k L D i l) j * g l := by
  unfold depthSiteN refValDEG
  split_ifs <;> simp

lemma depthBondN_refValDEG (k L D : ℕ) (g : primeWindowDE k × Bool → ℝ) (j : ℕ) :
    depthBondN L D (refValDEG k L D g) j =
      ∑ l, depthBondN L D (fun i => refMDE k L D i l) j * g l := by
  unfold depthBondN refValDEG
  split_ifs <;> simp

/-- The band noise matrix is the tridiagonal matrix of the linear fields `U^B g`, `B^B g`. -/
lemma nearNoiseDE_refValDEG_eq_tridiag (k L D : ℕ) (g : primeWindowDE k × Bool → ℝ) :
    nearNoiseDE L D (refValDEG k L D g) =
      tridiag (linComb (bandU k L D) g) (linComb (bandB k L D) g) := by
  unfold nearNoiseDE
  congr 1
  · funext j
    exact depthSiteN_refValDEG k L D g j
  · funext j
    exact depthBondN_refValDEG k L D g j

/-- The band bonds vanish at the missing bond `L - 1`. -/
lemma bandB_last (k L D : ℕ) (l : primeWindowDE k × Bool) : bandB k L D (L - 1) l = 0 := by
  unfold bandB depthBondN
  split_ifs with h
  · omega
  · rfl

/-! ### The white model -/

/-- White site coefficients: `U^W_j = -L^{1/6} g_{inl j}`. -/
def whiteU (L : ℕ) (j : Fin L) (l : Fin L ⊕ Fin L) : ℝ :=
  if l = Sum.inl j then -(L : ℝ) ^ ((1 : ℝ) / 6) else 0

/-- White bond coefficients: `B^W_j = -(L^{1/6}/2) g_{inr j}` for the bonds `j + 1 < L`
(and `0` otherwise). -/
def whiteB (L : ℕ) (j : ℕ) : Fin L ⊕ Fin L → ℝ :=
  Sum.elim (fun _ => 0)
    (fun i => if (i : ℕ) = j ∧ j + 1 < L then -(L : ℝ) ^ ((1 : ℝ) / 6) / 2 else 0)

/-- The site-reduced white coefficients. -/
def whiteSite (L : ℕ) : Fin L → Fin L ⊕ Fin L → ℝ :=
  siteRed (whiteU L) (whiteB L)

lemma whiteB_last (L : ℕ) (l : Fin L ⊕ Fin L) : whiteB L (L - 1) l = 0 := by
  rcases l with i | i
  · rfl
  · simp only [whiteB, Sum.elim_inr]
    split_ifs with h
    · omega
    · rfl

/-! ### The envelopes of the high-pass first moment -/

/-- **Row-sum envelope** `ρ_i ≥ Σ_j ((1+δ)C^W - C^B)_{ij}` (`dd = L-1-i` the depth):
`2δT + 2T·fejerTail θ₀ (max dd 1) + 5D·entErr` if `2dd < D`, and `2(1+δ)T + 5D·entErr`
otherwise. -/
def rhoEnv (k L D : ℕ) (i : Fin L) : ℝ :=
  if 2 * (L - 1 - (i : ℕ)) < D then
    2 * domErr k L D * (L : ℝ) ^ ((1 : ℝ) / 3)
      + 2 * (L : ℝ) ^ ((1 : ℝ) / 3) * fejerTail (bandTheta k L) (max (L - 1 - (i : ℕ)) 1)
      + 5 * D * entErr k L D
  else
    2 * (1 + domErr k L D) * (L : ℝ) ^ ((1 : ℝ) / 3) + 5 * D * entErr k L D

/-- **Pair envelope** `κ_{ij} ≥ |C^B_{ij}|` (`n = i - j`): for both depths `≤ D`,
`T (φ(n) + (φ(n-1) + 2φ(n) + φ(n+1))/4) + 5 entErr`, and `0` otherwise. -/
def kapEnv (k L D : ℕ) (i j : Fin L) : ℝ :=
  if L - 1 - (i : ℕ) ≤ D ∧ L - 1 - (j : ℕ) ≤ D then
    (L : ℝ) ^ ((1 : ℝ) / 3) *
        (fejerGrid (bandTheta k L) ((i : ℤ) - j)
          + (fejerGrid (bandTheta k L) ((i : ℤ) - j - 1)
              + 2 * fejerGrid (bandTheta k L) ((i : ℤ) - j)
              + fejerGrid (bandTheta k L) ((i : ℤ) - j + 1)) / 4)
      + 5 * entErr k L D
  else 0

end

end MellinAveraging.BandWhite

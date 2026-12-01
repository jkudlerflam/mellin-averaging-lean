import Mathlib
import MellinAveraging.BandWhite.SiteModels
import MellinAveraging.TridiagE.BandWhite.Domination

/-!
# The site-reduced band model with `Ω = e^k`

The analogue of `BandWhite.SiteModels` for the model of `TridiagE.Model`: the band coefficients
`bandU`, `bandB`, `bandSite` (of `TridiagE.refMDE`) and the high-pass envelopes `rhoEnv`, `kapEnv`
(of the new `bandTheta`, `entErr`, `domErr`). Every declaration below shadows the one of the same
name in `MellinAveraging.BandWhite`; `linComb`, `siteRed`, the white model (`whiteU`, `whiteB`,
`whiteSite`) are reused.
-/

open Real Finset

namespace MellinAveraging.TridiagE.BandWhite

open MellinAveraging.TridiagDE MellinAveraging.SAO MellinAveraging.BandWhite

noncomputable section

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

end MellinAveraging.TridiagE.BandWhite

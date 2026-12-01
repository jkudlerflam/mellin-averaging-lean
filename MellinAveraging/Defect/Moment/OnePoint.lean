import MellinAveraging.ThermalMoments.EFBL
import MellinAveraging.ThermalMoments.TwoPoint
import MellinAveraging.AiryExpansion.OnePoint

/-!
# The one-boundary Airy moment `m_{β}(u) = airyMomentB ![β] u` is `airyDisk β u`

`Defect.pairMoment` uses `AiryExpansion.airyMomentB ![β]` (the set-partition definition of
eq:mB) for the two one-point factors, while the proved one-boundary genus expansion
(`AiryExpansion.airyInputs_airyDisk`) is stated for `Airy.airyDisk β` (the density integral).
`airyMomentB_one` identifies them (only one set partition of a one-element set), and
`airyInputs_airyMomentB_one` transfers the expansion.
-/

noncomputable section

open MeasureTheory Finset
open MellinAveraging.ThermalMoments

namespace MellinAveraging.Defect

lemma univ_fin1_ne_bot : (univ : Finset (Fin 1)) ≠ ⊥ := by
  rw [Finset.bot_eq_empty]; exact Finset.univ_nonempty.ne_empty

/-- The (only) partition of `Fin 1`. -/
def indiscrete1 : Finpartition (univ : Finset (Fin 1)) := Finpartition.indiscrete univ_fin1_ne_bot

lemma part_fin1 (P : Finpartition (univ : Finset (Fin 1))) (a : Fin 1) : P.part a = univ :=
  Finset.eq_univ_of_forall fun x => by
    rw [Subsingleton.elim x a]; exact P.mem_part (mem_univ a)

instance : Subsingleton (Finpartition (univ : Finset (Fin 1))) :=
  ⟨fun P Q => finpartition_ext_part fun a => by rw [part_fin1, part_fin1]⟩

instance : Unique (Parts indiscrete1) where
  default := ⟨univ, by simp [indiscrete1]⟩
  uniq b := by
    obtain ⟨t, ht⟩ := b
    have : t = univ := by simpa [indiscrete1] using ht
    exact Subtype.ext this

/-- The kernel moment of one boundary is the one-point density integral. -/
theorem kernelMoment_one (K : ℝ → ℝ → ℝ) (τ : Fin 1 → ℂ) :
    kernelMoment K τ = ∫ x : ℝ, Complex.exp (τ 0 * x) * (K x x : ℂ) := by
  unfold kernelMoment
  rw [Fintype.sum_subsingleton _ indiscrete1,
    corrIntegralC_reindex (Equiv.ofUnique (Fin 1) (Parts indiscrete1)),
    ← corrIntegralC_fin1 K (τ 0)]
  congr 1
  funext i
  have hval : ((Equiv.ofUnique (Fin 1) (Parts indiscrete1)) i).1 = univ := by
    rw [Subsingleton.elim ((Equiv.ofUnique (Fin 1) (Parts indiscrete1)) i) default]
    rfl
  rw [hval, Fin.sum_univ_one]

/-- `airyMomentB ![β] = airyDisk β`. -/
theorem airyMomentB_one (β u : ℝ) : AiryExpansion.airyMomentB ![β] u = Airy.airyDisk β u := by
  have h := airyMomentB_eq_kernelMoment ![β] u
  rw [kernelMoment_one] at h
  have hτ : paperTauC (![β] 0) u = ((β * (2 / u) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) := by
    simp [paperTauC]
  rw [hτ] at h
  have hc : ∫ x : ℝ, Complex.exp (((β * (2 / u) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * x) *
      ((Airy.airyKernel x x : ℝ) : ℂ) =
      ((∫ x : ℝ, Real.exp (β * (2 / u) ^ ((2 : ℝ) / 3) * x) * Airy.airyKernel x x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1; funext x
    push_cast; rfl
  rw [hc, Complex.ofReal_inj] at h
  rw [h]
  unfold Airy.airyDisk
  rw [← integral_neg_eq_self]
  congr 1; funext ξ
  congr 2; ring

/-- The one-boundary genus expansion for `airyMomentB ![β]` (`AiryInputs` with `n = 1`). -/
theorem airyInputs_airyMomentB_one {β : ℝ} (hβ : 0 < β) :
    AiryInputs (AiryExpansion.airyMomentB ![β]) 1
      (AiryExpansion.expCoeff (AiryExpansion.diskPhi β) 1) :=
  ((AiryExpansion.entireRep_airyDisk hβ).congr (fun u _ => airyMomentB_one β u)).airyInputs

/-- `airyMomentB ![β₁] · airyMomentB ![β₂] = u² Φ₁(1/u) Φ₂(1/u)`, `Φ_i = diskPhi β_i`. -/
theorem entireRep_disk_product {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) :
    AiryExpansion.EntireRep
      (fun u => AiryExpansion.airyMomentB ![β₁] u * AiryExpansion.airyMomentB ![β₂] u) 2
      (fun z => AiryExpansion.diskPhi β₁ z * AiryExpansion.diskPhi β₂ z) :=
  ((AiryExpansion.entireRep_airyDisk h₁).mul (AiryExpansion.entireRep_airyDisk h₂)).congr
    (fun u _ => by simp only [airyMomentB_one])

end MellinAveraging.Defect

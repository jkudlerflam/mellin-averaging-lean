import Mathlib
import MellinAveraging.QuasiRandom
import MellinAveraging.ZeroMode3

/-!
# Plateau-scale Lindeberg replacement: definitions

Objects for the complex-temperature replacement argument of the paragraph after eq:tL
(prime-phase construction, §5). See `notes/plateau_lindeberg/PROOF.md` for the argument.

* `ztr t s H = Tr e^{t(H - s)}`, `sff t s H = ztr t s H · ztr t̄ s H` (`= |Z_t(H)|²` for Hermitian
  `H`), `ttr b s H = Re Tr e^{b(H - s)}` (real temperature `b`).
* Slots: each phase label carries a value `x ∈ ℝ²`; a slot contributes `x¹ A + x² B` to the matrix
  (`slotDir`, `slotMat`). The phase law of a slot is `phaseLaw` (`(cos θ, sin θ)`, `θ` uniform), the
  Gaussian law is `gaussLaw` (`N(0,1/2) ⊗ N(0,1/2)`).
* `hybridLaw e j`: the slots with index `< j` (in the enumeration `e`) are Gaussian, the others
  carry phases.
* `SlotDirs A B K`: `A`, `B` Hermitian and every `cos φ A + sin φ B` has `Σ_{ab} |·_{ab}| ≤ K`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

noncomputable section

namespace MellinAveraging.PlateauLindeberg

variable {n : ℕ}

/-- `Z_t(H) = Tr e^{t(H - s)}`. -/
def ztr (t : ℂ) (s : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  trace (NormedSpace.exp (t • (H - (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))))

/-- `F_t(H) = Z_t(H) Z_{t̄}(H)`; for Hermitian `H` this is `|Tr e^{t(H - s)}|²`. -/
def sff (t : ℂ) (s : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ztr t s H * ztr (conj t) s H

/-- `T_b(H) = Re Tr e^{b(H - s)}` at a real temperature `b` (`= Σ_k e^{b(λ_k - s)}` for
Hermitian `H`). -/
def ttr (b s : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (ztr (b : ℂ) s H).re

/-- The contribution `x¹ A + x² B` of one slot with value `x ∈ ℝ²`. -/
def slotDir (A B : Matrix (Fin n) (Fin n) ℂ) (x : ℝ × ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (x.1 : ℂ) • A + (x.2 : ℂ) • B

/-- The matrix built from the values of all slots. -/
def slotMat {S : Type*} [Fintype S] (A B : S → Matrix (Fin n) (Fin n) ℂ) (z : S → ℝ × ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ σ, slotDir (A σ) (B σ) (z σ)

/-- The phase law of one slot: `(cos θ, sin θ)` with `θ` uniform on `(0, 2π]`. -/
def phaseLaw : Measure (ℝ × ℝ) :=
  QuasiRandom.phaseMeasure.map fun θ => (Real.cos θ, Real.sin θ)

/-- The Gaussian law of one slot: two independent `N(0, 1/2)`. -/
def gaussLaw : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))

instance : IsProbabilityMeasure phaseLaw := by
  unfold phaseLaw
  infer_instance

instance : IsProbabilityMeasure gaussLaw := by
  unfold gaussLaw
  infer_instance

/-- The hybrid law: slots with index `< j` are Gaussian, the others carry uniform phases.
`hybridLaw e 0` is the phase ensemble and `hybridLaw e (card S)` the Gaussian one. -/
def hybridLaw {S : Type*} [Fintype S] (e : S ≃ Fin (Fintype.card S)) (j : ℕ) :
    Measure (S → ℝ × ℝ) :=
  Measure.pi fun σ => if (e σ : ℕ) < j then gaussLaw else phaseLaw

instance {S : Type*} [Fintype S] (e : S ≃ Fin (Fintype.card S)) (j : ℕ) :
    IsProbabilityMeasure (hybridLaw e j) := by
  unfold hybridLaw
  have : ∀ σ, IsProbabilityMeasure (if (e σ : ℕ) < j then gaussLaw else phaseLaw) := fun σ => by
    split_ifs <;> infer_instance
  infer_instance

/-- The slot directions: `A`, `B` Hermitian, and every direction `cos φ A + sin φ B` has
`Σ_{ab} |·_{ab}| ≤ K`. -/
structure SlotDirs (A B : Matrix (Fin n) (Fin n) ℂ) (K : ℝ) : Prop where
  hermA : A.IsHermitian
  hermB : B.IsHermitian
  bound : ∀ φ : ℝ, ZeroMode.entrySum (slotDir A B (Real.cos φ, Real.sin φ)) ≤ K

end MellinAveraging.PlateauLindeberg

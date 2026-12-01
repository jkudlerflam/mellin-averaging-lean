import Mathlib
import MellinAveraging.PlateauLindeberg.Defs

/-!
# The thermal trace at complex temperature, spectrally

`ztr_eq_sum_eigenvalues`: for Hermitian `H` and complex `t`,
`Tr e^{t(H - s)} = Σ_b e^{t(λ_b - s)}` (spectral theorem; the complex-`t` version of
`ZeroMode.trace_exp_eq_sum_eigenvalues`).
-/

open Matrix Finset
open scoped ComplexConjugate

noncomputable section

namespace MellinAveraging.PlateauLindeberg

variable {n : ℕ}

/-- **Spectral form of the thermal trace at complex temperature**:
`Tr e^{t(H - s)} = Σ_b e^{t(λ_b - s)}` for Hermitian `H`. -/
theorem ztr_eq_sum_eigenvalues {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (t : ℂ)
    (s : ℝ) :
    ztr t s H = ∑ b, Complex.exp (t * ((hH.eigenvalues b - s : ℝ) : ℂ)) := by
  set U := hH.eigenvectorUnitary with hU
  set u : (Matrix (Fin n) (Fin n) ℂ)ˣ := Unitary.toUnits U with hu
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hinv : ((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) =
      star (U : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hu]
    rfl
  have hu' : (u : Matrix (Fin n) (Fin n) ℂ) = (U : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hu]
    rfl
  set D : Matrix (Fin n) (Fin n) ℂ :=
    diagonal (fun b => t * ((hH.eigenvalues b - s : ℝ) : ℂ)) with hD
  have hconj : t • (H - (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (u : Matrix (Fin n) (Fin n) ℂ) * D *
        ((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
    have h1 : t • (H - (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        (U : Matrix (Fin n) (Fin n) ℂ) * (t • (diagonal (RCLike.ofReal ∘ hH.eigenvalues) -
          (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) * star (U : Matrix (Fin n) (Fin n) ℂ) := by
      conv_lhs => rw [hspec]
      have hUU : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
        Unitary.mul_star_self_of_mem U.2
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, mul_one,
        smul_mul_assoc, hUU]
    have hdiag : t • (diagonal (RCLike.ofReal ∘ hH.eigenvalues) -
        (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = D := by
      rw [hD]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [h1, hinv, hu', hdiag]
  unfold ztr
  rw [hconj, Matrix.exp_units_conj, trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul,
    hD, Matrix.exp_diagonal, trace_diagonal]
  refine sum_congr rfl fun b _ => ?_
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

/-- `T_b(H) = Σ_k e^{b(λ_k - s)}` for Hermitian `H`. -/
theorem ttr_eq_sum {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (b s : ℝ) :
    ttr b s H = ∑ k, Real.exp (b * (hH.eigenvalues k - s)) := by
  unfold ttr
  rw [ztr_eq_sum_eigenvalues hH]
  have : ∀ k, Complex.exp ((b : ℂ) * ((hH.eigenvalues k - s : ℝ) : ℂ)) =
      ((Real.exp (b * (hH.eigenvalues k - s)) : ℝ) : ℂ) := fun k => by
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  simp_rw [this]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

theorem ttr_nonneg {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (b s : ℝ) :
    0 ≤ ttr b s H := by
  rw [ttr_eq_sum hH]
  exact sum_nonneg fun k _ => (Real.exp_pos _).le

/-- At a real temperature `Z_b(H)` is the real number `T_b(H)`. -/
theorem ztr_ofReal {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (b s : ℝ) :
    ztr (b : ℂ) s H = ((ttr b s H : ℝ) : ℂ) := by
  rw [ttr_eq_sum hH, ztr_eq_sum_eigenvalues hH, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

/-- At a real temperature `F_b(H) = T_b(H)²`. -/
theorem sff_ofReal {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (b s : ℝ) :
    sff (b : ℂ) s H = ((ttr b s H ^ 2 : ℝ) : ℂ) := by
  unfold sff
  rw [Complex.conj_ofReal, ztr_ofReal hH]
  push_cast
  ring

/-! ## Slot matrices -/

theorem slotDir_zero (A B : Matrix (Fin n) (Fin n) ℂ) : slotDir A B 0 = 0 := by
  simp [slotDir]

theorem isHermitian_slotDir {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (x : ℝ × ℝ) : (slotDir A B x).IsHermitian := by
  unfold slotDir
  refine IsHermitian.add ?_ ?_
  · rw [IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  · rw [IsHermitian, conjTranspose_smul, hB.eq, Complex.star_def, Complex.conj_ofReal]

theorem isHermitian_slotMat {S : Type*} [Fintype S] {A B : S → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ σ, (A σ).IsHermitian) (hB : ∀ σ, (B σ).IsHermitian) (z : S → ℝ × ℝ) :
    (slotMat A B z).IsHermitian := by
  unfold slotMat
  exact isSelfAdjoint_sum _ fun σ _ => isHermitian_slotDir (hA σ) (hB σ) (z σ)

/-- Splitting off one slot: `D(z with x at σ) = D(z with 0 at σ) + x¹ A_σ + x² B_σ`. -/
theorem slotMat_update {S : Type*} [Fintype S] [DecidableEq S]
    (A B : S → Matrix (Fin n) (Fin n) ℂ) (z : S → ℝ × ℝ) (σ : S) (x : ℝ × ℝ) :
    slotMat A B (Function.update z σ x) =
      slotMat A B (Function.update z σ 0) + slotDir (A σ) (B σ) x := by
  unfold slotMat
  rw [← add_sum_erase _ _ (mem_univ σ), ← add_sum_erase _ _ (mem_univ σ)]
  simp only [Function.update_self, slotDir_zero, zero_add]
  have : ∀ σ' ∈ univ.erase σ, slotDir (A σ') (B σ') (Function.update z σ x σ') =
      slotDir (A σ') (B σ') (Function.update z σ 0 σ') := fun σ' hσ' => by
    rw [Function.update_of_ne (ne_of_mem_erase hσ'), Function.update_of_ne (ne_of_mem_erase hσ')]
  rw [sum_congr rfl this]
  abel

/-- `slotDir` is linear in the slot value: `D(ρ x) = ρ D(x)`. -/
theorem slotDir_smul (A B : Matrix (Fin n) (Fin n) ℂ) (ρ : ℝ) (x : ℝ × ℝ) :
    slotDir A B (ρ • x) = (ρ : ℂ) • slotDir A B x := by
  simp only [slotDir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul, smul_add,
    smul_smul]

end MellinAveraging.PlateauLindeberg

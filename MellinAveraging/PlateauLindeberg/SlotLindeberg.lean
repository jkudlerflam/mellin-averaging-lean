import Mathlib
import MellinAveraging.MatrixAnalysis.ThermalTrace
import MellinAveraging.PlateauLindeberg.Swap
import MellinAveraging.PlateauLindeberg.Telescope

/-!
# The Lindeberg comparison for slot matrices at complex temperature

`PROOF.md` §2–3 assembled for general slot directions: for any finite family of slots with
Hermitian directions `A_σ, B_σ` of entry size `≤ K` (`SlotDirs`), the phase ensemble and the
Gaussian ensemble of `sff t s = |Tr e^{t(· - s)}|²` differ by at most
`N · C₀ (|t|K)⁴ e^{2 Re t K} · e^{2N C₀ (Re t K)⁴ e^{2 Re t K}} · E_Gauss T_{Re t}²`
(`slot_lindeberg`). The swap is `swap_bound` (with the bounds of `MatrixAnalysis/ThermalTrace`),
the hybrid ensembles are controlled by Weyl's inequality and the bootstrap of
`lindeberg_telescope`.
-/

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped ComplexConjugate

noncomputable section

namespace MellinAveraging.PlateauLindeberg

open MellinAveraging.MatrixAnalysis

variable {n : ℕ}

theorem continuous_slotMat_gen {S : Type*} [Fintype S] (A B : S → Matrix (Fin n) (Fin n) ℂ) :
    Continuous (slotMat A B) := by
  unfold slotMat slotDir
  fun_prop

theorem entrySum_add_le (M M' : Matrix (Fin n) (Fin n) ℂ) :
    ZeroMode.entrySum (M + M') ≤ ZeroMode.entrySum M + ZeroMode.entrySum M' := by
  unfold ZeroMode.entrySum
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => by rw [Matrix.add_apply]; exact norm_add_le _ _

theorem entrySum_finsetSum_le {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) ℂ) :
    ZeroMode.entrySum (∑ i ∈ s, M i) ≤ ∑ i ∈ s, ZeroMode.entrySum (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ZeroMode.entrySum]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (entrySum_add_le _ _).trans (by linarith)

theorem entrySum_slotMat_le {S : Type*} [Fintype S] {A B : S → Matrix (Fin n) (Fin n) ℂ} {K : ℝ}
    (hA : ∀ σ, ZeroMode.entrySum (A σ) ≤ K) (hB : ∀ σ, ZeroMode.entrySum (B σ) ≤ K)
    (z : S → ℝ × ℝ) :
    ZeroMode.entrySum (slotMat A B z) ≤ K * ∑ σ, (|(z σ).1| + |(z σ).2|) := by
  unfold slotMat
  refine (entrySum_finsetSum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  unfold slotDir
  refine (entrySum_add_le _ _).trans ?_
  rw [entrySum_smul, entrySum_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  nlinarith [abs_nonneg (z σ).1, abs_nonneg (z σ).2, hA σ, hB σ,
    ZeroMode.entrySum_nonneg (A σ), ZeroMode.entrySum_nonneg (B σ)]

theorem hybridLaw_zero {S : Type*} [Fintype S] (e : S ≃ Fin (Fintype.card S)) :
    hybridLaw e 0 = Measure.pi fun _ : S => phaseLaw := by
  unfold hybridLaw
  simp

theorem hybridLaw_card {S : Type*} [Fintype S] (e : S ≃ Fin (Fintype.card S)) :
    hybridLaw e (Fintype.card S) = Measure.pi fun _ : S => gaussLaw := by
  unfold hybridLaw
  simp [(e _).is_lt]

/-- **The Lindeberg comparison for slot matrices** (`PROOF.md` §2–3). -/
theorem slot_lindeberg {S : Type*} [Fintype S] [DecidableEq S]
    {A B : S → Matrix (Fin n) (Fin n) ℂ} {K : ℝ} (hdir : ∀ σ, SlotDirs (A σ) (B σ) K)
    (hAK : ∀ σ, ZeroMode.entrySum (A σ) ≤ K) (hBK : ∀ σ, ZeroMode.entrySum (B σ) ≤ K)
    (hK : 0 < K) {t : ℂ} (ht : 0 < t.re) (s : ℝ) (htK : ‖t‖ * K ≤ 1)
    (hεc : swapConst * (t.re * K) ^ 4 * Real.exp (2 * (t.re * K)) ≤ 1 / 2) :
    ‖∫ z, sff t s (slotMat A B z) ∂(Measure.pi fun _ => phaseLaw) -
        ∫ z, sff t s (slotMat A B z) ∂(Measure.pi fun _ => gaussLaw)‖ ≤
      Fintype.card S * (swapConst * (‖t‖ * K) ^ 4 * Real.exp (2 * (t.re * K))) *
        Real.exp (2 * Fintype.card S *
          (swapConst * (t.re * K) ^ 4 * Real.exp (2 * (t.re * K)))) *
        ∫ z, ttr t.re s (slotMat A B z) ^ 2 ∂(Measure.pi fun _ => gaussLaw) := by
  set b := t.re with hb
  set D := slotMat A B with hDdef
  have hD : Continuous D := continuous_slotMat_gen A B
  have hz : ∀ z, (D z).IsHermitian :=
    isHermitian_slotMat (fun σ => (hdir σ).hermA) (fun σ => (hdir σ).hermB)
  have hdirH : ∀ σ x, (slotDir (A σ) (B σ) x).IsHermitian := fun σ x =>
    isHermitian_slotDir (hdir σ).hermA (hdir σ).hermB x
  have hb0 : 0 ≤ b := ht.le
  have ht0 : 0 < ‖t‖ := lt_of_lt_of_le ht (Complex.re_le_norm t)
  have hbt : b ≤ ‖t‖ := Complex.re_le_norm t
  have hbK : b * K ≤ 1 := (mul_le_mul_of_nonneg_right hbt hK.le).trans htK
  set f : (S → ℝ × ℝ) → ℂ := fun z => sff t s (D z) with hf
  set g : (S → ℝ × ℝ) → ℝ := fun z => ttr b s (D z) ^ 2 with hg
  have hfc : Continuous f := (continuous_sff t s).comp hD
  have hgc : Continuous g := ((continuous_ttr b s).comp hD).pow 2
  have hg0 : ∀ z, 0 ≤ g z := fun z => sq_nonneg _
  have hfg : ∀ z, ‖f z‖ ≤ g z := fun z => norm_sff_le (hz z) hb0 s
  -- integrability of `g` under every product of slot laws
  have hgint : ∀ (p : S → Prop) [DecidablePred p],
      Integrable g (Measure.pi fun σ => if p σ then gaussLaw else phaseLaw) := by
    intro p _
    have hI := (integrable_exp_slotNorm p (2 * b * K)).const_mul
      ((n : ℝ) ^ 2 * Real.exp (-(2 * b * s)))
    refine hI.mono' hgc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 z)]
    have h1 := ttr_le_card_mul_exp (hz z) hb0 s
    have h2 := entrySum_slotMat_le hAK hBK z
    have h3 : ttr b s (D z) ^ 2 ≤ ((n : ℝ) * Real.exp (b * (ZeroMode.entrySum (D z) - s))) ^ 2 :=
      pow_le_pow_left₀ (ttr_nonneg (hz z) b s) h1 2
    have h4 : ((n : ℝ) * Real.exp (b * (ZeroMode.entrySum (D z) - s))) ^ 2 =
        (n : ℝ) ^ 2 * Real.exp (-(2 * b * s)) * Real.exp (2 * b * ZeroMode.entrySum (D z)) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
    have h5 : 2 * b * ZeroMode.entrySum (D z) ≤ 2 * b * K * ∑ σ, (|(z σ).1| + |(z σ).2|) :=
      calc 2 * b * ZeroMode.entrySum (D z) ≤ 2 * b * (K * ∑ σ, (|(z σ).1| + |(z σ).2|)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * b * K * ∑ σ, (|(z σ).1| + |(z σ).2|) := by ring
    calc ttr b s (D z) ^ 2 ≤ _ := h3
      _ = _ := h4
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) (by positivity)
  -- the Weyl bound for removing one slot
  have hweyl : ∀ (σ : S) (z : S → ℝ × ℝ) (θ : ℝ),
      g (Function.update z σ 0) ≤
        Real.exp (2 * (b * K)) * g (Function.update z σ (Real.cos θ, Real.sin θ)) := by
    intro σ z θ
    simp only [hg, hDdef]
    rw [slotMat_update A B z σ (Real.cos θ, Real.sin θ)]
    have h1 := ttr_le_exp_mul_ttr_add (hz (Function.update z σ 0))
      (hdirH σ (Real.cos θ, Real.sin θ)) hb0 s
    have h2 : Real.exp (b * ZeroMode.entrySum (slotDir (A σ) (B σ) (Real.cos θ, Real.sin θ))) ≤
        Real.exp (b * K) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((hdir σ).bound θ) hb0)
    have hT0 := ttr_nonneg (hz (Function.update z σ 0)) b s
    have hT1 := ttr_nonneg ((hz (Function.update z σ 0)).add (hdirH σ (Real.cos θ, Real.sin θ))) b s
    have h3 : ttr b s (slotMat A B (Function.update z σ 0)) ≤
        Real.exp (b * K) * ttr b s (slotMat A B (Function.update z σ 0) +
          slotDir (A σ) (B σ) (Real.cos θ, Real.sin θ)) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 hT1)
    calc ttr b s (slotMat A B (Function.update z σ 0)) ^ 2
        ≤ (Real.exp (b * K) * ttr b s (slotMat A B (Function.update z σ 0) +
            slotDir (A σ) (B σ) (Real.cos θ, Real.sin θ))) ^ 2 := pow_le_pow_left₀ hT0 h3 2
      _ = Real.exp (2 * (b * K)) * ttr b s (slotMat A B (Function.update z σ 0) +
            slotDir (A σ) (B σ) (Real.cos θ, Real.sin θ)) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
  -- the swap for `f`
  have hswapf : ∀ (σ : S) (z : S → ℝ × ℝ),
      ‖∫ x, f (Function.update z σ x) ∂phaseLaw - ∫ x, f (Function.update z σ x) ∂gaussLaw‖ ≤
        swapConst * (‖t‖ * K) ^ 4 * g (Function.update z σ 0) := by
    intro σ z
    set H := D (Function.update z σ 0) with hH
    have hfx : ∀ x, f (Function.update z σ x) = sff t s (H + slotDir (A σ) (B σ) x) := fun x => by
      simp only [hf, hH, hDdef]
      rw [slotMat_update]
    simp_rw [hfx]
    refine swap_bound (G := sff t s) (continuous_sff t s) (mul_pos ht0 hK) htK (sq_nonneg _)
      (fun φ => differentiable_sff_line t s H _) (fun φ w => ?_)
    refine (norm_sff_add_smul_sub_le (hz _) ((hdir σ).bound φ) hb0 s w).trans (le_of_eq ?_)
    ring_nf
    rfl
  -- the swap for `g` (real temperature)
  have hswapg : ∀ (σ : S) (z : S → ℝ × ℝ),
      |∫ x, g (Function.update z σ x) ∂phaseLaw - ∫ x, g (Function.update z σ x) ∂gaussLaw| ≤
        swapConst * (b * K) ^ 4 * g (Function.update z σ 0) := by
    intro σ z
    set H := D (Function.update z σ 0) with hH
    have hHx : ∀ x, (H + slotDir (A σ) (B σ) x).IsHermitian := fun x =>
      (hz _).add (hdirH σ x)
    have hgx : ∀ x, ((g (Function.update z σ x) : ℝ) : ℂ) =
        sff (b : ℂ) s (H + slotDir (A σ) (B σ) x) := fun x => by
      rw [sff_ofReal (hHx x)]
      simp only [hg, hH, hDdef]
      rw [slotMat_update]
    have hI : ∀ (μ : Measure (ℝ × ℝ)), ((∫ x, g (Function.update z σ x) ∂μ : ℝ) : ℂ) =
        ∫ x, sff (b : ℂ) s (H + slotDir (A σ) (B σ) x) ∂μ := fun μ => by
      rw [← integral_complex_ofReal]
      simp_rw [hgx]
    have hbn : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
    have hsw := swap_bound (G := sff (b : ℂ) s) (continuous_sff (b : ℂ) s)
      (H := H) (A := A σ) (B := B σ) (a := b * K) (M := ttr b s H ^ 2) (mul_pos ht hK) hbK
      (sq_nonneg _) (fun φ => differentiable_sff_line (b : ℂ) s H _) (fun φ w => by
        have := norm_sff_add_smul_sub_le (hz (Function.update z σ 0)) ((hdir σ).bound φ)
          (t := (b : ℂ)) (by simpa using hb0) s w
        rw [hbn, Complex.ofReal_re] at this
        refine this.trans (le_of_eq ?_)
        ring_nf
        rfl)
    rw [← hI, ← hI, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hsw
    exact hsw
  have hεf : 0 ≤ swapConst * (‖t‖ * K) ^ 4 := mul_nonneg swapConst_nonneg (by positivity)
  have hεg : 0 ≤ swapConst * (b * K) ^ 4 := mul_nonneg swapConst_nonneg (by positivity)
  have hεc' : swapConst * (b * K) ^ 4 * Real.exp (2 * (b * K)) ≤ 1 / 2 := hεc
  have key := lindeberg_telescope (Fintype.equivFin S) f g hfc hgc hg0 hfg hgint hεf hεg
    (Real.exp_pos _).le hεc' hweyl hswapf hswapg
  rw [hybridLaw_zero, hybridLaw_card] at key
  refine key.trans (le_of_eq ?_)
  ring

end MellinAveraging.PlateauLindeberg

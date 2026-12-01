import MellinAveraging.Audit.OkounkovPerm
import MellinAveraging.Audit.OkounkovDefs

/-!
# Audit (Okounkov): `E` and `E^⟲` as Airy-kernel cycle traces

* `okE_eq_permTrace`: Okounkov's `E(x)` (eq. (1.3)) is the permutation trace of the Airy kernel
  along the cycle `n → n-1 → … → 1 → n` (his eq. (2.9) together with his Lemma 2.6, which is the
  project's `integral_exp_mul_Ai_mul_Ai`, assembled in `permTrace_eq_orthant`).
* `sum_conj_fixZero`: conjugating the cycle by the coset representatives fixing the first index
  enumerates every full cycle exactly once.
* `okECyc_comp_equiv`: `E^⟲(w ∘ e) = ∑_{γ full cycle} Tr_γ(w)`.
* `cycSum_eq_okECyc`: `∑_{γ full cycle} sgn γ Tr_γ(w) = (−1)^{ℓ+1} E^⟲(w ∘ e)`.
-/

noncomputable section

open MeasureTheory Finset
open scoped Real

namespace MellinAveraging.Audit

open MellinAveraging.Airy MellinAveraging.AiryExpansion

/-! ## `E` is a cycle trace -/

theorem prod_lapE_eq {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    ∏ i, lapE (x i) =
      1 / (2 ^ n * π ^ ((n : ℝ) / 2)) * Real.exp (1 / 12 * ∑ i, x i ^ 3) / (∏ i, √(x i)) := by
  unfold lapE
  have hsq : ∀ i, √(π * x i) = √π * √(x i) := fun i => Real.sqrt_mul Real.pi_pos.le _
  simp_rw [hsq]
  rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpi : √π ^ n = π ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  rw [hpi, Finset.mul_sum]
  have h1 : ∑ i, x i ^ 3 / 12 = ∑ i, 1 / 12 * x i ^ 3 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  have hp : 0 < ∏ i, √(x i) := Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hx i)
  have h2 : (0 : ℝ) < 2 ^ n * π ^ ((n : ℝ) / 2) := by positivity
  field_simp

/-- **Okounkov's `E` is a cycle trace of the Airy kernel**: `E(x) = Tr_ρ(x)` with
`ρ = (finRotate n)⁻¹` (`ρ (i+1) = i`). -/
theorem okE_eq_permTrace {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    okE x = permTrace (finRotate n).symm x := by
  rw [permTrace_eq_orthant _ hx, prod_lapE_eq x hx, okE]
  congr 1
  have hset : (orthant (Fin n) : Set (Fin n → ℝ)) =ᵐ[volume]
      Set.univ.pi (fun _ : Fin n => Set.Ici (0 : ℝ)) := by
    rw [orthant, volume_pi]
    exact Measure.pi_Ioi_ae_eq_pi_Ici
  rw [setIntegral_congr_set hset]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ici) fun s _ => ?_
  unfold orthantIntegrand lapP
  rw [← Real.exp_sum]
  congr 1
  simp only [Equiv.symm_symm]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Okounkov's remark "`E` is clearly invariant under a cyclic shift of the `x_i`'s" (§1.2.2):
`E(x_2, …, x_n, x_1) = E(x_1, …, x_n)`. (Hence the sum defining `E^⟲` does not depend on the
choice of coset representatives.) -/
theorem okE_comp_finRotate {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    okE (x ∘ finRotate n) = okE x := by
  rw [okE_eq_permTrace (x ∘ finRotate n) (fun i => hx _), okE_eq_permTrace x hx,
    ← permTrace_relabel]
  congr 1
  ext i
  simp

/-! ## Conjugates of the cycle by coset representatives -/

/-- The cycle `ρ = (finRotate ℓ)⁻¹` is full. -/
theorem isFull_finRotate_symm {ℓ : ℕ} (hℓ : 0 < ℓ) : IsFull (finRotate ℓ).symm := by
  intro x y
  rcases Nat.lt_or_ge ℓ 2 with h2 | h2
  · have h1 : ℓ = 1 := by omega
    subst h1
    rw [Subsingleton.elim x y]
  · rw [← Equiv.Perm.inv_def, Equiv.Perm.sameCycle_inv]
    have hc := isCycle_finRotate_of_le h2
    have hs := support_finRotate_of_le h2
    refine hc.sameCycle ?_ ?_
    · rw [← Equiv.Perm.mem_support, hs]; exact Finset.mem_univ _
    · rw [← Equiv.Perm.mem_support, hs]; exact Finset.mem_univ _

theorem IsFull.cycleType_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {γ : Equiv.Perm κ}
    (h : IsFull γ) (h2 : 2 ≤ Fintype.card κ) : γ.cycleType = {Fintype.card κ} := by
  rw [(h.isCycle h2).cycleType, h.support_eq h2, Finset.card_univ]

/-- The coset representatives fixing the first index. -/
def fixZero (ℓ : ℕ) : Finset (Equiv.Perm (Fin ℓ)) :=
  (univ : Finset (Equiv.Perm (Fin ℓ))).filter (fun σ => ∀ i : Fin ℓ, (i : ℕ) = 0 → σ i = i)

/-- Conjugating `ρ` by the coset representatives fixing the first index enumerates the full
cycles exactly once. -/
theorem sum_conj_fixZero {ℓ : ℕ} (hℓ : 0 < ℓ) (f : Equiv.Perm (Fin ℓ) → ℝ) :
    ∑ σ ∈ fixZero ℓ, f (σ * (finRotate ℓ).symm * σ⁻¹) =
      ∑ γ ∈ (univ : Finset (Equiv.Perm (Fin ℓ))).filter IsFull, f γ := by
  set ρ : Equiv.Perm (Fin ℓ) := (finRotate ℓ).symm with hρ
  have hρf : IsFull ρ := isFull_finRotate_symm hℓ
  set z : Fin ℓ := ⟨0, hℓ⟩ with hz
  have hfix : ∀ σ ∈ fixZero ℓ, σ z = z := by
    intro σ hσ
    simp only [fixZero, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact hσ z rfl
  refine Finset.sum_nbij (fun σ => σ * ρ * σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro x y
    rw [Equiv.Perm.sameCycle_conj]
    exact hρf _ _
  · intro σ hσ τ hτ h
    have hσz := hfix σ hσ
    have hτz := hfix τ hτ
    simp only at h
    set μ := τ⁻¹ * σ with hμ
    have hcomm : Commute μ ρ := by
      show μ * ρ = ρ * μ
      have : τ⁻¹ * (σ * ρ * σ⁻¹) * σ = τ⁻¹ * (τ * ρ * τ⁻¹) * σ := by rw [h]
      simp only [hμ]
      calc τ⁻¹ * σ * ρ = τ⁻¹ * (σ * ρ * σ⁻¹) * σ := by group
        _ = τ⁻¹ * (τ * ρ * τ⁻¹) * σ := this
        _ = ρ * (τ⁻¹ * σ) := by group
    have hμz : μ z = z := by
      simp only [hμ, Equiv.Perm.mul_apply, hσz]
      rw [Equiv.Perm.inv_eq_iff_eq, hτz]
    have hμ1 : μ = 1 := by
      ext j
      obtain ⟨k, hk⟩ := hρf z j
      have hc : Commute μ (ρ ^ k) := hcomm.zpow_right k
      rw [← hk, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, hc.eq, Equiv.Perm.mul_apply, hμz]
    have : σ = τ := by
      have h' : τ * μ = τ * 1 := by rw [hμ1]
      simpa [hμ] using h'
    exact this
  · intro γ hγ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hγ
    rcases Nat.lt_or_ge ℓ 2 with h2 | h2
    · have h1 : ℓ = 1 := by omega
      refine ⟨1, ?_, ?_⟩
      · simp [fixZero]
      · subst h1
        exact Subsingleton.elim _ _
    · have hcard : Fintype.card (Fin ℓ) = ℓ := Fintype.card_fin ℓ
      have hct : ρ.cycleType = γ.cycleType := by
        rw [hγ.cycleType_eq (by rw [hcard]; exact h2), hρf.cycleType_eq (by rw [hcard]; exact h2)]
      obtain ⟨c, hc⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct)
      obtain ⟨k, hk⟩ := hρf z (c⁻¹ z)
      refine ⟨c * ρ ^ k, ?_, ?_⟩
      · simp only [fixZero, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        intro i hi
        have hiz : i = z := Fin.ext (by simpa [hz] using hi)
        rw [hiz, Equiv.Perm.mul_apply, hk]
        simp
      · simp only
        rw [← hc]
        group
  · intro σ _
    rfl

/-- **`E^⟲` as a sum over full cycles**: for any labelling `e : Fin ℓ ≃ κ`,
`E^⟲(w ∘ e) = ∑_{γ full cycle of κ} Tr_γ(w)`. -/
theorem okECyc_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (e : Fin ℓ ≃ κ) (w : κ → ℝ) (hw : ∀ k, 0 < w k) :
    okECyc (w ∘ e) = ∑ γ ∈ (univ : Finset (Equiv.Perm κ)).filter IsFull, permTrace γ w := by
  have step1 : okECyc (w ∘ e) =
      ∑ σ ∈ fixZero ℓ, permTrace (σ * (finRotate ℓ).symm * σ⁻¹) (w ∘ e) := by
    unfold okECyc
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [okE_eq_permTrace (fun i => (w ∘ e) (σ i)) (fun i => hw _), ← Equiv.permCongr_eq_mul,
      permTrace_relabel]
    rfl
  rw [step1, sum_conj_fixZero hℓ (fun γ => permTrace γ (w ∘ e))]
  refine Finset.sum_equiv e.permCongr (fun γ => ?_) (fun γ _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isFull_permCongr_iff e γ).symm
  · rw [permTrace_relabel]

/-- **Signed full-cycle sum**: `∑_{γ full} sgn γ Tr_γ(w) = (−1)^{ℓ+1} E^⟲(w ∘ e)`. -/
theorem cycSum_eq_okECyc {κ : Type*} [Fintype κ] [DecidableEq κ] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (e : Fin ℓ ≃ κ) (w : κ → ℝ) (hw : ∀ k, 0 < w k) :
    cycSum w = (-1) ^ (ℓ + 1) * okECyc (w ∘ e) := by
  have hcard : Fintype.card κ = ℓ := by rw [← Fintype.card_congr e, Fintype.card_fin]
  rw [okECyc_comp_equiv hℓ e w hw, Finset.mul_sum]
  unfold cycSum
  refine Finset.sum_congr rfl fun γ hγ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
  rw [hγ.sign_eq (by omega), hcard]

end MellinAveraging.Audit

import Mathlib
import MellinAveraging.WhiteNoiseLimit.Decoupling

/-!
# Dirichlet decoupling with every bond raised by a constant

`WhiteNoiseLimit/Decoupling.lean` bounds `Tr e^{-tH₀} - dirichletTrace` for the free edge
operator `H₀ = c₀ - tridiag(0, β)`, `β_j = L^{1/6}√(j+1)`. Here the same argument is run for an
arbitrary bond sequence `β` (nonnegative, nondecreasing, bounded by `B_β`, increments and first
bond at most `δ`), whose confining potential `W_k = c₀ - β_k - β_{k-1}` is only assumed to be
`≥ -m` (`bondChain_decoupling_le`). The only change from the paper version is that the plateau
supersolution now grows at rate `c₀ + ρ + m` instead of `c₀ + ρ`.

The application is `shiftEdgeOp L r = c₀ - tridiag(0, β + r)` with `r ∈ [0, 1]`: its potential
is `W_k - r - r[k ≠ 0] ≥ W_k - 2`, and the conjugation cost at `α = L^{-1/3}` is
`ρ ≤ 4 + 4r ≤ 8` (`shiftRho_le`). In Airy units (`shift_decoupling_airy`), with `X = (L-J)α`,
`X₁ = (L-J₁)α ≥ 2`,
`Tr e^{-tH_r} - dirichletTrace ≤ L e^{-t(X-2)} + 2t(L^{2/3}+1)(e^{-t(X₁-12)} e^{-α} +
  X₁ t e^{10t} e^{-α(2(J₁-J)+1)})`.
-/

open Matrix NormedSpace Finset

namespace MellinAveraging.BondNoise

open MellinAveraging.WhiteNoiseLimit MellinAveraging.SAO

/-! ### The general chain operator `c₀ - tridiag(0, β)` -/

section Chain

variable {L : ℕ}

/-- The chain operator `c₀ - tridiag(0, β)`. -/
noncomputable def bondChainOp (L : ℕ) (c₀ : ℝ) (β : ℕ → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  c₀ • (1 : Matrix (Fin L) (Fin L) ℝ) - tridiag 0 β

/-- Its confining potential `W_k = c₀ - β_k - β_{k-1}` (with `β_{-1} = 0`). -/
noncomputable def bondChainPot (c₀ : ℝ) (β : ℕ → ℝ) (k : Fin L) : ℝ :=
  c₀ - β k - (if (k : ℕ) = 0 then 0 else β ((k : ℕ) - 1))

/-- The conjugation cost `ρ = B_β(e^α + e^{-α} - 2) + δ(e^α - 1)` of `chain_hop_le`. -/
noncomputable def bondChainRho (Bβ δ α : ℝ) : ℝ :=
  Bβ * (Real.exp α + Real.exp (-α) - 2) + δ * (Real.exp α - 1)

lemma bondChainOp_isHermitian (L : ℕ) (c₀ : ℝ) (β : ℕ → ℝ) :
    (bondChainOp L c₀ β).IsHermitian := by
  unfold bondChainOp
  refine (isHermitian_one.smul (IsSelfAdjoint.all _)).sub ?_
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial, tridiag_transpose]

lemma bondChainOp_transpose (c₀ : ℝ) (β : ℕ → ℝ) :
    (bondChainOp L c₀ β)ᵀ = bondChainOp L c₀ β := by
  have := (bondChainOp_isHermitian L c₀ β).eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

lemma bondChainOp_smul (c₀ : ℝ) (β : ℕ → ℝ) (t : ℝ) :
    (-t) • bondChainOp L c₀ β =
      (-(t * c₀)) • (1 : Matrix (Fin L) (Fin L) ℝ) + t • tridiag 0 β := by
  unfold bondChainOp
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

lemma exp_bondChain_symm (c₀ : ℝ) (β : ℕ → ℝ) (t : ℝ) (i j : Fin L) :
    exp ((-t) • bondChainOp L c₀ β) i j = exp ((-t) • bondChainOp L c₀ β) j i := by
  have hT : ((-t) • bondChainOp L c₀ β)ᵀ = (-t) • bondChainOp L c₀ β := by
    rw [transpose_smul, bondChainOp_transpose]
  have := Matrix.exp_transpose ((-t) • bondChainOp L c₀ β)
  rw [hT] at this
  have h2 := congrFun (congrFun this i) j
  rw [transpose_apply] at h2
  exact h2

lemma bondChainOp_quadForm (c₀ : ℝ) (β : ℕ → ℝ) (x : Fin L → ℝ) :
    x ⬝ᵥ (bondChainOp L c₀ β *ᵥ x) =
      dirichletForm β x + ∑ i, bondChainPot c₀ β i * x i ^ 2 :=
  quadForm_free c₀ β x

/-- Entries of `PHQ` across the cut: only the bond `(J, J-1)` survives. -/
lemma bondChain_PHQ_apply (c₀ : ℝ) (β : ℕ → ℝ) (J : ℕ) (i j : Fin L) :
    (nearProj (cutSet L J) * bondChainOp L c₀ β * farProj (cutSet L J)) i j =
      if (i : ℕ) = J ∧ (j : ℕ) + 1 = J then -β (J - 1) else 0 := by
  rw [farProj_eq]
  simp only [nearProj, diagonal_mul, mul_diagonal]
  have hmem : ∀ k : Fin L, k ∈ cutSet L J ↔ (k : ℕ) < J := fun k => by simp [cutSet]
  unfold nearInd
  by_cases hi : (i : ℕ) < J
  · have : ¬((i : ℕ) = J ∧ (j : ℕ) + 1 = J) := fun h => by omega
    simp [(hmem i).mpr hi, this]
  · by_cases hj : (j : ℕ) < J
    · have hij : i ≠ j := fun h => by subst h; exact hi hj
      have hval : bondChainOp L c₀ β i j = -hopStep β i j := by
        unfold bondChainOp
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, zero_sub,
          tridiag_zero_apply]
      simp only [(hmem i).not.mpr hi, (hmem j).mpr hj, ↓reduceIte, one_mul, sub_zero,
        mul_one, hval]
      unfold hopStep
      split_ifs with h1 h2 h3 h3
      · omega
      · omega
      · rw [show (j : ℕ) = J - 1 by omega]
      · exact absurd ⟨by omega, by omega⟩ h3
      · omega
      · simp
    · have : ¬((i : ℕ) = J ∧ (j : ℕ) + 1 = J) := fun h => by omega
      simp [(hmem j).not.mpr hj, this]

lemma bondChain_trace_flux_eq (c₀ : ℝ) (β : ℕ → ℝ) (J : ℕ) (hJ : 1 ≤ J) (hJL : J < L)
    (E : Matrix (Fin L) (Fin L) ℝ) :
    trace ((nearProj (cutSet L J) * bondChainOp L c₀ β * farProj (cutSet L J)) * E) =
      -β (J - 1) * E ⟨J - 1, by omega⟩ ⟨J, hJL⟩ := by
  have key : ∀ X : Matrix (Fin L) (Fin L) ℝ, trace (X * E) = ∑ i, ∑ j, X i j * E j i :=
    fun X => by simp [Matrix.trace, Matrix.mul_apply]
  rw [key]
  simp only [bondChain_PHQ_apply]
  rw [Finset.sum_eq_single (⟨J, hJL⟩ : Fin L)]
  · rw [Finset.sum_eq_single (⟨J - 1, by omega⟩ : Fin L)]
    · split_ifs with h
      · rfl
      · exfalso
        apply h
        refine ⟨by simp, ?_⟩
        dsimp only
        omega
    · intro j _ hj
      rw [ite_eq_right]
      · simp
      · rintro ⟨-, h⟩
        exact hj (Fin.ext (by simp; omega))
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    · simp
    · rintro ⟨h, -⟩
      exact hi (Fin.ext h)
  · simp

/-- **Dirichlet decoupling for a general chain.** Bonds `β ≥ 0`, nondecreasing, `≤ B_β` on
`[0, L)`, increments and `β_0` at most `δ`; potential `W = bondChainPot c₀ β ≥ -m`. With the cut
at `J`, threshold `J₁ ≥ J`, `w_Y ≤ W` on `{k < J}`, `0 ≤ w₀ ≤ W` on `{k < J₁}`, `t, α ≥ 0`,
`ρ = bondChainRho B_β δ α`:
`Tr e^{-tH} - dirichletTrace ≤ L e^{-t w_Y} +
  2tβ_{J-1}(e^{-t(w₀-ρ)} e^{-α} + (w₀+m) t e^{t(ρ+m)} e^{-α(2(J₁-J)+1)})`. -/
theorem bondChain_decoupling_le (J J₁ : ℕ) (hJ : 1 ≤ J) (hJL : J < L) (hJJ : J ≤ J₁)
    (c₀ : ℝ) (β : ℕ → ℝ) (hβ0 : ∀ j, 0 ≤ β j) {Bβ δ : ℝ} (hB : ∀ j < L, β j ≤ Bβ)
    (hmono : ∀ j, j + 1 < L → β j ≤ β (j + 1))
    (hδ : ∀ j, j + 1 < L → β (j + 1) - β j ≤ δ) (hδ0 : β 0 ≤ δ)
    {t α w₀ wY m : ℝ} (ht : 0 ≤ t) (hα : 0 ≤ α) (hw₀ : 0 ≤ w₀) (hm : 0 ≤ m)
    (hWm : ∀ k : Fin L, -m ≤ bondChainPot c₀ β k)
    (hw₀W : ∀ k : Fin L, (k : ℕ) < J₁ → w₀ ≤ bondChainPot c₀ β k)
    (hwY : ∀ k : Fin L, (k : ℕ) < J → wY ≤ bondChainPot c₀ β k) :
    trace (exp ((-t) • bondChainOp L c₀ β)) -
        dirichletTrace (bondChainOp L c₀ β) (cutSet L J) t ≤
      L * Real.exp (-(t * wY)) + 2 * t * β (J - 1) *
        (Real.exp (-(t * (w₀ - bondChainRho Bβ δ α))) * Real.exp (-α) +
          (w₀ + m) * t * Real.exp (t * (bondChainRho Bβ δ α + m)) *
            Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1)))) := by
  set H := bondChainOp L c₀ β
  set Y := cutSet L J
  set K := tridiag (0 : Fin L → ℝ) β
  set ρ := bondChainRho Bβ δ α
  set E := exp ((-t) • H)
  have hK : ∀ i j, 0 ≤ K i j := fun i j => by
    simp only [K]
    rw [tridiag_zero_apply]
    unfold hopStep
    split_ifs
    · exact hβ0 _
    · exact hβ0 _
    · exact le_rfl
  -- the far-block bound
  have hwQ : ∀ x : Fin L → ℝ, wY * (x ⬝ᵥ (farProj Y *ᵥ x)) ≤
      x ⬝ᵥ ((farProj Y * H * farProj Y) *ᵥ x) := by
    intro x
    have hQT : (farProj Y)ᵀ = farProj Y := by
      rw [farProj_eq, diagonal_transpose]
    have hquad : x ⬝ᵥ ((farProj Y * H * farProj Y) *ᵥ x) =
        (farProj Y *ᵥ x) ⬝ᵥ (H *ᵥ (farProj Y *ᵥ x)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hQT]
    rw [hquad, bondChainOp_quadForm]
    have hD : 0 ≤ dirichletForm β (farProj Y *ᵥ x) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hβ0 j) (sq_nonneg _)
    have hQx : ∀ j, (farProj Y *ᵥ x) j = (1 - nearInd Y j) * x j := fun j => by
      rw [farProj_eq, mulVec_diagonal]
    have hlhs : x ⬝ᵥ (farProj Y *ᵥ x) = ∑ j, (1 - nearInd Y j) * x j ^ 2 := by
      simp only [dotProduct, hQx]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hlhs, Finset.mul_sum]
    have : ∑ j, wY * ((1 - nearInd Y j) * x j ^ 2) ≤
        ∑ j, bondChainPot c₀ β j * (farProj Y *ᵥ x) j ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hQx]
      unfold nearInd
      by_cases hj : j ∈ Y
      · have hjJ : (j : ℕ) < J := by simpa [Y, cutSet] using hj
        simp only [hj, ↓reduceIte, sub_zero, one_mul]
        exact mul_le_mul_of_nonneg_right (hwY j hjJ) (sq_nonneg _)
      · simp [hj]
    linarith
  have hdec := decoupling_le Y (bondChainOp_isHermitian L c₀ β) ht hwQ
  -- the flux term
  have hflux : trace ((-(nearProj Y * H * farProj Y + farProj Y * H * nearProj Y)) * E) =
      2 * β (J - 1) * E ⟨J, hJL⟩ ⟨J - 1, by omega⟩ := by
    have h1 := bondChain_trace_flux_eq c₀ β J hJ hJL E
    have h2 : trace ((farProj Y * H * nearProj Y) * E) =
        trace ((nearProj Y * H * farProj Y) * E) := by
      rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul]
      have hPT : (nearProj Y)ᵀ = nearProj Y := diagonal_transpose _
      have hQT : (farProj Y)ᵀ = farProj Y := by rw [farProj_eq, diagonal_transpose]
      have hET : Eᵀ = E := by
        ext i j
        exact exp_bondChain_symm c₀ β t j i
      have hHT : Hᵀ = H := bondChainOp_transpose c₀ β
      rw [hPT, hQT, hHT, hET, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hEs : E ⟨J - 1, by omega⟩ ⟨J, hJL⟩ = E ⟨J, hJL⟩ ⟨J - 1, by omega⟩ :=
      exp_bondChain_symm c₀ β t _ _
    rw [Matrix.neg_mul, trace_neg, Matrix.add_mul, trace_add, h2, h1, hEs]
    ring
  -- the boundary entry of the heat kernel by the supersolution bound
  set φ : ℕ → ℝ := fun k => -|(k : ℝ) - ((J - 1 : ℕ) : ℝ)| with hφ
  set φ' : ℕ → ℝ := fun k => -max 0 ((J₁ : ℝ) - k) with hφ'
  set ψ : Fin L → ℝ := fun i => Real.exp (α * φ i) with hψ
  set ψ' : Fin L → ℝ := fun i => Real.exp (α * φ' i) with hψ'
  have hψ0 : ∀ i, 0 ≤ ψ i := fun i => (Real.exp_pos _).le
  have hψ'0 : ∀ i, 0 ≤ ψ' i := fun i => (Real.exp_pos _).le
  have hchain : ∀ (f : ℕ → ℝ), (∀ k : ℕ, ∃ s : ℝ, |s| ≤ 1 ∧ f (k + 1) - f k ≤ s ∧
      (k ≠ 0 → f (k - 1) - f k ≤ -s)) → ∀ k : Fin L,
      (K *ᵥ fun i : Fin L => Real.exp (α * f i)) k ≤
        (c₀ - bondChainPot c₀ β k + ρ) * Real.exp (α * f k) := by
    intro f hf k
    have h := chain_hop_le β hβ0 hα hB hmono hδ hδ0
      (fun i : Fin L => Real.exp (α * f i)) (fun i => (Real.exp_pos _).le)
      (loc_of_phi hα f hf) k
    have hW : β k + (if (k : ℕ) = 0 then 0 else β ((k : ℕ) - 1)) =
        c₀ - bondChainPot c₀ β k := by
      unfold bondChainPot
      ring
    rw [hW] at h
    exact h
  set γ := (w₀ + m) * Real.exp (-(α * ((J₁ : ℝ) - J + 1)))
  have hγ : 0 ≤ γ := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hρ0 : 0 ≤ ρ := by
    have h1 : 0 ≤ Real.exp α + Real.exp (-α) - 2 := by
      have := Real.one_le_cosh α
      rw [Real.cosh_eq] at this
      linarith
    have h2 : 0 ≤ Real.exp α - 1 := by have := Real.one_le_exp hα; linarith
    have hB0 : 0 ≤ Bβ := (hβ0 0).trans (hB 0 (by omega))
    have hδ' : 0 ≤ δ := (hβ0 0).trans hδ0
    simp only [ρ, bondChainRho]
    positivity
  have hw₀c : w₀ ≤ c₀ := by
    have h := hw₀W ⟨0, by omega⟩ (by simp; omega)
    simp only [bondChainPot, ↓reduceIte, sub_zero] at h
    linarith [hβ0 0]
  have h1 : ∀ k, (K *ᵥ ψ) k ≤ (c₀ - w₀ + ρ) * ψ k + γ * ψ' k := by
    intro k
    have hk := hchain φ (fun k => peak_slopes (J - 1) k) k
    by_cases hkJ : (k : ℕ) < J₁
    · have := hw₀W k hkJ
      have : (c₀ - bondChainPot c₀ β k + ρ) * ψ k ≤ (c₀ - w₀ + ρ) * ψ k :=
        mul_le_mul_of_nonneg_right (by linarith) (hψ0 k)
      have := mul_nonneg hγ (hψ'0 k)
      linarith
    · have hψ'k : ψ' k = 1 := by
        have hkJ'' : (J₁ : ℝ) ≤ k := by exact_mod_cast not_lt.mp hkJ
        simp only [hψ', hφ']
        rw [max_eq_left (by linarith)]
        simp
      have hψk : ψ k ≤ Real.exp (-(α * ((J₁ : ℝ) - J + 1))) := by
        simp only [hψ, hφ]
        refine Real.exp_le_exp.mpr ?_
        have hJ1 : ((J - 1 : ℕ) : ℝ) = J - 1 := by rw [Nat.cast_sub hJ]; simp
        have hkJ' : (J₁ : ℝ) ≤ k := by exact_mod_cast not_lt.mp hkJ
        have hJJ' : (J : ℝ) ≤ J₁ := by exact_mod_cast hJJ
        rw [hJ1, abs_of_nonneg (by linarith)]
        nlinarith
      have h3 : (c₀ - bondChainPot c₀ β k + ρ) * ψ k ≤ (c₀ + m + ρ) * ψ k :=
        mul_le_mul_of_nonneg_right (by linarith [hWm k]) (hψ0 k)
      have h4 : (w₀ + m) * ψ k ≤ γ := mul_le_mul_of_nonneg_left hψk (by linarith)
      rw [hψ'k]
      nlinarith
  have h2 : ∀ k, (K *ᵥ ψ') k ≤ (c₀ + ρ + m) * ψ' k := by
    intro k
    have hk := hchain φ' (fun k => plateau_slopes J₁ k) k
    have : (c₀ - bondChainPot c₀ β k + ρ) * ψ' k ≤ (c₀ + ρ + m) * ψ' k :=
      mul_le_mul_of_nonneg_right (by linarith [hWm k]) (hψ'0 k)
    exact hk.trans this
  have hsuper := exp_mulVec_le_of_super hK hψ'0 (by linarith) (by linarith) hγ h1 h2 ht
    (⟨J, hJL⟩ : Fin L)
  have hentry := exp_entry_mul_le hK hψ0 ht (⟨J, hJL⟩ : Fin L) ⟨J - 1, by omega⟩
  have hψJ1 : ψ ⟨J - 1, by omega⟩ = 1 := by simp [hψ, hφ]
  have hψJ : ψ ⟨J, hJL⟩ = Real.exp (-α) := by
    simp only [hψ, hφ]
    congr 1
    have hJ1 : ((J - 1 : ℕ) : ℝ) = J - 1 := by rw [Nat.cast_sub hJ]; simp
    rw [hJ1, show (J : ℝ) - (J - 1) = 1 by ring, abs_one]
    ring
  have hψ'J : ψ' ⟨J, hJL⟩ = Real.exp (-(α * ((J₁ : ℝ) - J))) := by
    simp only [hψ', hφ']
    have hJJ' : (J : ℝ) ≤ J₁ := by exact_mod_cast hJJ
    rw [max_eq_right (by linarith)]
    ring_nf
  rw [hψJ1, mul_one] at hentry
  rw [hψJ, hψ'J] at hsuper
  -- back to `H = c₀ - K`
  have hEK : E ⟨J, hJL⟩ ⟨J - 1, by omega⟩ =
      Real.exp (-(t * c₀)) * exp (t • K) ⟨J, hJL⟩ ⟨J - 1, by omega⟩ := by
    simp only [E, H]
    rw [bondChainOp_smul, exp_smul_one_add_real, Matrix.smul_apply, smul_eq_mul]
  have hEbound : E ⟨J, hJL⟩ ⟨J - 1, by omega⟩ ≤
      Real.exp (-(t * (w₀ - ρ))) * Real.exp (-α) +
        (w₀ + m) * t * Real.exp (t * (ρ + m)) * Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1))) := by
    rw [hEK]
    have hpos : 0 < Real.exp (-(t * c₀)) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_left (hentry.trans hsuper) hpos.le
    refine this.trans (le_of_eq ?_)
    simp only [γ]
    have e1 : Real.exp (-(t * c₀)) * Real.exp (t * (c₀ - w₀ + ρ)) =
        Real.exp (-(t * (w₀ - ρ))) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(t * c₀)) * Real.exp (t * (c₀ + ρ + m)) = Real.exp (t * (ρ + m)) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (-(α * ((J₁ : ℝ) - J + 1))) * Real.exp (-(α * ((J₁ : ℝ) - J))) =
        Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1))) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (-(t * c₀)) * (Real.exp (t * (c₀ - w₀ + ρ)) * Real.exp (-α) +
          (w₀ + m) * Real.exp (-(α * ((J₁ : ℝ) - J + 1))) * t * Real.exp (t * (c₀ + ρ + m)) *
            Real.exp (-(α * ((J₁ : ℝ) - J))))
        = (Real.exp (-(t * c₀)) * Real.exp (t * (c₀ - w₀ + ρ))) * Real.exp (-α) +
          (w₀ + m) * t * (Real.exp (-(t * c₀)) * Real.exp (t * (c₀ + ρ + m))) *
            (Real.exp (-(α * ((J₁ : ℝ) - J + 1))) * Real.exp (-(α * ((J₁ : ℝ) - J)))) := by
          ring
      _ = _ := by rw [e1, e2, e3]
  rw [hflux] at hdec
  have hβJ : 0 ≤ β (J - 1) := hβ0 _
  have := mul_le_mul_of_nonneg_left hEbound
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht) hβJ)
  nlinarith

end Chain

/-! ### The edge operator with every bond raised by `r` -/

section Shift

/-- The free edge operator with every bond raised by `r`: `c₀ - tridiag(0, β + r)`. -/
noncomputable def shiftEdgeOp (L : ℕ) (r : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  ((L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ))) • (1 : Matrix (Fin L) (Fin L) ℝ) -
    tridiag 0 (fun j => paperBond L j + r)

lemma shiftEdgeOp_eq (L : ℕ) (r : ℝ) :
    shiftEdgeOp L r = bondChainOp L ((L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ)))
      (fun j => paperBond L j + r) := rfl

lemma shiftEdgeOp_isHermitian (L : ℕ) (r : ℝ) : (shiftEdgeOp L r).IsHermitian :=
  bondChainOp_isHermitian _ _ _

lemma shiftEdgeOp_offdiag (L : ℕ) {r : ℝ} (hr : 0 ≤ r) (j k : Fin L) (hjk : j ≠ k) :
    shiftEdgeOp L r j k ≤ 0 := by
  unfold shiftEdgeOp
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hjk, smul_zero, zero_sub,
    tridiag_zero_apply, neg_nonpos]
  unfold hopStep
  have h := fun i => add_nonneg (paperBond_nonneg L i) hr
  split_ifs
  · exact h _
  · exact h _
  · exact le_rfl

lemma shiftEdgeOp_zero (L : ℕ) : shiftEdgeOp L 0 = paperEdgeOp L := by
  unfold shiftEdgeOp paperEdgeOp
  simp only [add_zero]

lemma shiftPot_eq (L : ℕ) (r : ℝ) (k : Fin L) :
    bondChainPot ((L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ))) (fun j => paperBond L j + r) k =
      paperPot L k - r - (if (k : ℕ) = 0 then 0 else r) := by
  unfold bondChainPot paperPot
  split_ifs <;> ring

lemma shiftPot_ge (L : ℕ) {r : ℝ} (hr1 : r ≤ 1) (k : Fin L) :
    ((L : ℝ) - 1 - k) * (L : ℝ) ^ (-(1 : ℝ) / 3) - 2 ≤
      bondChainPot ((L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ))) (fun j => paperBond L j + r) k := by
  rw [shiftPot_eq]
  have h := paperPot_ge_depth L k
  split_ifs <;> linarith

/-- With `α = L^{-1/3}` and `r ∈ [0, 1]` the conjugation cost of the shifted bonds is `≤ 8`. -/
lemma shiftRho_le (L : ℕ) (hL : 1 ≤ L) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    bondChainRho ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) + r) ((L : ℝ) ^ ((1 : ℝ) / 6) + r)
      ((L : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 8 := by
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set α := (L : ℝ) ^ (-(1 : ℝ) / 3) with hαdef
  have hα0 : 0 < α := Real.rpow_pos_of_pos hL0 _
  have hα1 : α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hp : Real.exp α - 1 - α ≤ α ^ 2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_pos hα0]; exact hα1))
  have hm : Real.exp (-α) - 1 - (-α) ≤ (-α) ^ 2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
      (by rw [abs_neg, abs_of_pos hα0]; exact hα1))
  have hcosh0 : 0 ≤ Real.exp α + Real.exp (-α) - 2 := by
    have := Real.one_le_cosh α
    rw [Real.cosh_eq] at this
    linarith
  have hexp0 : 0 ≤ Real.exp α - 1 := by have := Real.one_le_exp hα0.le; linarith
  have hcosh : Real.exp α + Real.exp (-α) - 2 ≤ 2 * α ^ 2 := by nlinarith
  have hexp : Real.exp α - 1 ≤ 2 * α := by nlinarith
  have hk1 : (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) * α ^ 2 = 1 := by
    rw [hαdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le,
      ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    norm_num
  have hk2 : (L : ℝ) ^ ((1 : ℝ) / 6) * α ≤ 1 := by
    rw [hαdef, ← Real.rpow_add hL0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hc1 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) + r := by positivity
  have hc2 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) + r := by positivity
  unfold bondChainRho
  calc ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) + r) * (Real.exp α + Real.exp (-α) - 2) +
        ((L : ℝ) ^ ((1 : ℝ) / 6) + r) * (Real.exp α - 1)
      ≤ ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) + r) * (2 * α ^ 2) +
          ((L : ℝ) ^ ((1 : ℝ) / 6) + r) * (2 * α) :=
        add_le_add (mul_le_mul_of_nonneg_left hcosh hc1) (mul_le_mul_of_nonneg_left hexp hc2)
    _ = 2 * ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) * α ^ 2) +
          2 * ((L : ℝ) ^ ((1 : ℝ) / 6) * α) + 2 * r * (α ^ 2 + α) := by ring
    _ ≤ 8 := by
        rw [hk1]
        have : α ^ 2 ≤ 1 := by nlinarith
        nlinarith

/-- **Dirichlet decoupling for the shifted edge operator, in Airy units.** Cut at `J` (depth
`X = (L - J) L^{-1/3}`), threshold `J₁ ∈ [J, L]` with depth `X₁ = (L - J₁) L^{-1/3} ≥ 2`,
bond shift `r ∈ [0, 1]`, `α = L^{-1/3}`:
`Tr e^{-tH_r} - dirichletTrace ≤ L e^{-t(X - 2)} +
  2t(L^{2/3} + 1)(e^{-t(X₁ - 12)} e^{-α} + X₁ t e^{10t} e^{-α(2(J₁ - J) + 1)})`. -/
theorem shift_decoupling_airy (L J J₁ : ℕ) (hJ : 1 ≤ J) (hJL : J < L) (hJJ : J ≤ J₁)
    (hJ₁ : J₁ ≤ L) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hX₁ : 2 ≤ ((L : ℝ) - J₁) * (L : ℝ) ^ (-(1 : ℝ) / 3)) :
    trace (exp ((-t) • shiftEdgeOp L r)) - dirichletTrace (shiftEdgeOp L r) (cutSet L J) t ≤
      L * Real.exp (-(t * (((L : ℝ) - J) * (L : ℝ) ^ (-(1 : ℝ) / 3) - 2))) +
        2 * t * ((L : ℝ) ^ ((2 : ℝ) / 3) + 1) *
          (Real.exp (-(t * (((L : ℝ) - J₁) * (L : ℝ) ^ (-(1 : ℝ) / 3) - 12))) *
              Real.exp (-((L : ℝ) ^ (-(1 : ℝ) / 3))) +
            ((L : ℝ) - J₁) * (L : ℝ) ^ (-(1 : ℝ) / 3) * t * Real.exp (t * 10) *
              Real.exp (-((L : ℝ) ^ (-(1 : ℝ) / 3) * (2 * ((J₁ : ℝ) - J) + 1)))) := by
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  set α := (L : ℝ) ^ (-(1 : ℝ) / 3) with hαdef
  have hα0 : 0 ≤ α := (Real.rpow_pos_of_pos hL0 _).le
  set X₁ := ((L : ℝ) - J₁) * α with hX₁def
  set w₀ := X₁ - 2 with hw₀def
  set wY := ((L : ℝ) - J) * α - 2 with hwYdef
  set c₀ := (L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ)) with hc₀
  set β : ℕ → ℝ := fun j => paperBond L j + r with hβdef
  have hJ₁' : (J₁ : ℝ) ≤ L := by exact_mod_cast hJ₁
  have hw₀ : 0 ≤ w₀ := by simp only [w₀]; linarith
  have hw₀W : ∀ k : Fin L, (k : ℕ) < J₁ → w₀ ≤ bondChainPot c₀ β k := by
    intro k hk
    have h2 := shiftPot_ge L hr1 k
    rw [← hαdef] at h2
    refine le_trans ?_ h2
    have : (k : ℝ) + 1 ≤ J₁ := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right (show (L : ℝ) - J₁ ≤ L - 1 - k by linarith) hα0
    simp only [w₀, X₁]
    linarith
  have hwY : ∀ k : Fin L, (k : ℕ) < J → wY ≤ bondChainPot c₀ β k := by
    intro k hk
    have h2 := shiftPot_ge L hr1 k
    rw [← hαdef] at h2
    refine le_trans ?_ h2
    have : (k : ℝ) + 1 ≤ J := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right (show (L : ℝ) - J ≤ L - 1 - k by linarith) hα0
    simp only [wY]
    linarith
  have hWm : ∀ k : Fin L, -2 ≤ bondChainPot c₀ β k := by
    intro k
    rw [shiftPot_eq]
    have h := paperPot_nonneg L k
    split_ifs <;> linarith
  have hβ0 : ∀ j, 0 ≤ β j := fun j => add_nonneg (paperBond_nonneg L j) hr
  have hB : ∀ j < L, β j ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) + r := fun j hj => by
    simp only [β]
    linarith [paperBond_le L j hj]
  have hmono : ∀ j, j + 1 < L → β j ≤ β (j + 1) := fun j _ => by
    simp only [β]
    linarith [paperBond_mono L j]
  have hδ : ∀ j, j + 1 < L → β (j + 1) - β j ≤ (L : ℝ) ^ ((1 : ℝ) / 6) + r := fun j _ => by
    simp only [β]
    linarith [paperBond_succ_sub_le L j]
  have hδ0 : β 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) + r := by
    simp only [β]
    rw [paperBond_zero]
  have hmain := bondChain_decoupling_le J J₁ hJ hJL hJJ c₀ β hβ0 hB hmono hδ hδ0 ht hα0 hw₀
    (by norm_num : (0 : ℝ) ≤ 2) hWm hw₀W hwY
  rw [← shiftEdgeOp_eq] at hmain
  set ρ := bondChainRho ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) + r)
    ((L : ℝ) ^ ((1 : ℝ) / 6) + r) α with hρdef
  have hρ : ρ ≤ 8 := shiftRho_le L hL1 hr hr1
  have hβJ : β (J - 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3) + 1 := by
    have h := paperBond_le L (J - 1) (by omega)
    have hs : (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) = (L : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]
      norm_num
    simp only [β]
    linarith
  have hβJ0 : 0 ≤ β (J - 1) := hβ0 _
  have e1 : Real.exp (-(t * (w₀ - ρ))) ≤ Real.exp (-(t * (X₁ - 12))) :=
    Real.exp_le_exp.mpr (by simp only [w₀]; nlinarith)
  have e2 : Real.exp (t * (ρ + 2)) ≤ Real.exp (t * 10) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hw2 : w₀ + 2 = X₁ := by simp only [w₀]; ring
  have hX₁0 : 0 ≤ X₁ := by linarith
  have hinner : Real.exp (-(t * (w₀ - ρ))) * Real.exp (-α) +
        (w₀ + 2) * t * Real.exp (t * (ρ + 2)) * Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1))) ≤
      Real.exp (-(t * (X₁ - 12))) * Real.exp (-α) +
        X₁ * t * Real.exp (t * 10) * Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1))) := by
    rw [hw2]
    have := Real.exp_pos (-α)
    have := Real.exp_pos (-(α * (2 * ((J₁ : ℝ) - J) + 1)))
    have hwt : 0 ≤ X₁ * t := mul_nonneg hX₁0 ht
    gcongr
  refine hmain.trans ?_
  have h2t : 0 ≤ 2 * t := by linarith
  have := mul_le_mul (mul_le_mul_of_nonneg_left hβJ h2t) hinner
    (by positivity) (mul_nonneg h2t (by positivity))
  linarith

end Shift

end MellinAveraging.BondNoise

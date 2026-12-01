import Mathlib
import MellinAveraging.CrossRank.Depth

/-!
# Dirichlet decoupling of the corner with noise

`notes/crossrank/PROOF.md` §4.1. For the rank-`N` corner `A = H^N + x 𝒩^N` (real coupling
`x ≥ 0`, noise entries `≤ M`, `xM ≤ 1`, noise at depths `< D`, cut at depth `D' > D`):

  `Tr_{D'} e^{-τ G_x} ≤ Tr e^{-τA} ≤ Tr_{D'} e^{-τ G_x} + truncErr N D' τ`,

`G_x = depthFree N D' + x noiseDepth D' a` the block of the depths `< D'`, and
`truncErr N D' τ = 5 e^{15} N e^{-τ ⌊D'/2⌋ N^{-1/3}/2}`.

* `paper_entry_le`: the boundary entry of the free heat kernel (the Combes–Thomas step of
  `WhiteNoiseLimit.paper_decoupling_le`, isolated).
* `entry_noise_le`: the boundary entry with noise, by Metzler domination
  `-τA ≤ -τ(1+η)H + τ(xM + ηc₀)` with `η = 2xM/(N^{1/6}√N)`.
* **`trace_top_le_trace`**, **`trace_le_trace_top_add`**.
-/

open Matrix NormedSpace Finset

noncomputable section

namespace MellinAveraging.CrossRank

open MellinAveraging.SAO MellinAveraging.WhiteNoiseLimit MellinAveraging.TridiagDE

/-! ### The boundary entry of the free heat kernel -/

/-- **Combes–Thomas bound for the boundary entry** (from the proof of
`WhiteNoiseLimit.paper_decoupling_le`): with the cut at `J`, threshold `J₁ ≥ J`, `0 ≤ w₀ ≤ W` below
`J₁`, `t, α ≥ 0`, `ρ = paperRho L α`:
`(e^{-tH₀})_{J,J-1} ≤ e^{-t(w₀-ρ)} e^{-α} + w₀ t e^{tρ} e^{-α(2(J₁-J)+1)}`. -/
theorem paper_entry_le (L J J₁ : ℕ) (hJ : 1 ≤ J) (hJL : J < L) (hJJ : J ≤ J₁)
    {t α w₀ : ℝ} (ht : 0 ≤ t) (hα : 0 ≤ α) (hw₀ : 0 ≤ w₀)
    (hw₀W : ∀ k : Fin L, (k : ℕ) < J₁ → w₀ ≤ paperPot L k) :
    exp ((-t) • paperEdgeOp L) ⟨J, hJL⟩ ⟨J - 1, by omega⟩ ≤
      Real.exp (-(t * (w₀ - paperRho L α))) * Real.exp (-α) +
        w₀ * t * Real.exp (t * paperRho L α) *
          Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1))) := by
  set H := paperEdgeOp L
  set Y := cutSet L J
  set c₀ := (L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ)) with hc₀
  set β := paperBond L
  set K := tridiag (0 : Fin L → ℝ) β
  set ρ := paperRho L α
  set E := exp ((-t) • H)
  have hK : ∀ i j, 0 ≤ K i j := tridiag_paperBond_nonneg L
  -- the boundary entry of the heat kernel by the supersolution bound
  set φ : ℕ → ℝ := fun k => -|(k : ℝ) - ((J - 1 : ℕ) : ℝ)| with hφ
  set φ' : ℕ → ℝ := fun k => -max 0 ((J₁ : ℝ) - k) with hφ'
  set ψ : Fin L → ℝ := fun i => Real.exp (α * φ i) with hψ
  set ψ' : Fin L → ℝ := fun i => Real.exp (α * φ' i) with hψ'
  have hψ0 : ∀ i, 0 ≤ ψ i := fun i => (Real.exp_pos _).le
  have hψ'0 : ∀ i, 0 ≤ ψ' i := fun i => (Real.exp_pos _).le
  have hδ0 : β 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := (paperBond_zero L).le
  have hchain : ∀ (f : ℕ → ℝ), (∀ k : ℕ, ∃ s : ℝ, |s| ≤ 1 ∧ f (k + 1) - f k ≤ s ∧
      (k ≠ 0 → f (k - 1) - f k ≤ -s)) → ∀ k : Fin L,
      (K *ᵥ fun i : Fin L => Real.exp (α * f i)) k ≤
        (c₀ - paperPot L k + ρ) * Real.exp (α * f k) := by
    intro f hf k
    have := chain_hop_le β (paperBond_nonneg L) hα (paperBond_le L)
      (fun j _ => paperBond_mono L j) (fun j _ => paperBond_succ_sub_le L j) hδ0
      (fun i : Fin L => Real.exp (α * f i)) (fun i => (Real.exp_pos _).le)
      (loc_of_phi hα f hf) k
    have hW : β k + (if (k : ℕ) = 0 then 0 else β ((k : ℕ) - 1)) = c₀ - paperPot L k := by
      simp only [paperPot, β, hc₀]
      ring
    rw [hW] at this
    exact this
  have hW0 : ∀ k : Fin L, 0 ≤ paperPot L k := paperPot_nonneg L
  set γ := w₀ * Real.exp (-(α * ((J₁ : ℝ) - J + 1)))
  have hγ : 0 ≤ γ := mul_nonneg hw₀ (Real.exp_pos _).le
  have hρ0 : 0 ≤ ρ := by
    have h1 : 0 ≤ Real.exp α + Real.exp (-α) - 2 := by
      have := Real.one_le_cosh α
      rw [Real.cosh_eq] at this
      linarith
    have h2 : 0 ≤ Real.exp α - 1 := by have := Real.one_le_exp hα; linarith
    simp only [ρ, paperRho]
    positivity
  have hw₀c : w₀ ≤ c₀ :=
    (hw₀W ⟨0, by omega⟩ (by simp; omega)).trans (paperPot_le_diag L _)
  have h1 : ∀ k, (K *ᵥ ψ) k ≤ (c₀ - w₀ + ρ) * ψ k + γ * ψ' k := by
    intro k
    have hk := hchain φ (fun k => peak_slopes (J - 1) k) k
    by_cases hkJ : (k : ℕ) < J₁
    · have := hw₀W k hkJ
      have : (c₀ - paperPot L k + ρ) * ψ k ≤ (c₀ - w₀ + ρ) * ψ k :=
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
      have : (c₀ - paperPot L k + ρ) * ψ k ≤ (c₀ + ρ) * ψ k :=
        mul_le_mul_of_nonneg_right (by linarith [hW0 k]) (hψ0 k)
      have : w₀ * ψ k ≤ γ := mul_le_mul_of_nonneg_left hψk hw₀
      rw [hψ'k]
      nlinarith
  have h2 : ∀ k, (K *ᵥ ψ') k ≤ (c₀ + ρ) * ψ' k := by
    intro k
    have hk := hchain φ' (fun k => plateau_slopes J₁ k) k
    have : (c₀ - paperPot L k + ρ) * ψ' k ≤ (c₀ + ρ) * ψ' k :=
      mul_le_mul_of_nonneg_right (by linarith [hW0 k]) (hψ'0 k)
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
    rw [paperEdgeOp_smul, exp_smul_one_add_real, Matrix.smul_apply, smul_eq_mul]
  have hEbound : E ⟨J, hJL⟩ ⟨J - 1, by omega⟩ ≤
      Real.exp (-(t * (w₀ - ρ))) * Real.exp (-α) +
        w₀ * t * Real.exp (t * ρ) * Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1))) := by
    rw [hEK]
    have hpos : 0 < Real.exp (-(t * c₀)) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_left (hentry.trans hsuper) hpos.le
    refine this.trans (le_of_eq ?_)
    simp only [γ]
    have e1 : Real.exp (-(t * c₀)) * Real.exp (t * (c₀ - w₀ + ρ)) = Real.exp (-(t * (w₀ - ρ))) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(t * c₀)) * Real.exp (t * (c₀ + ρ)) = Real.exp (t * ρ) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (-(α * ((J₁ : ℝ) - J + 1))) * Real.exp (-(α * ((J₁ : ℝ) - J))) =
        Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1))) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (-(t * c₀)) * (Real.exp (t * (c₀ - w₀ + ρ)) * Real.exp (-α) +
          w₀ * Real.exp (-(α * ((J₁ : ℝ) - J + 1))) * t * Real.exp (t * (c₀ + ρ)) *
            Real.exp (-(α * ((J₁ : ℝ) - J))))
        = (Real.exp (-(t * c₀)) * Real.exp (t * (c₀ - w₀ + ρ))) * Real.exp (-α) +
          w₀ * t * (Real.exp (-(t * c₀)) * Real.exp (t * (c₀ + ρ))) *
            (Real.exp (-(α * ((J₁ : ℝ) - J + 1))) * Real.exp (-(α * ((J₁ : ℝ) - J)))) := by ring
      _ = _ := by rw [e1, e2, e3]
  exact hEbound

/-! ### The noise lives on the near block -/

section Noise

variable {N D D' : ℕ} {a : Fin (D + D) → ℝ}

lemma nearNoiseDE_far (hDD : D + 1 ≤ D') {i j : Fin N}
    (h : i ∈ cutSet N (N - D') ∨ j ∈ cutSet N (N - D')) : nearNoiseDE N D a i j = 0 := by
  by_contra hne
  have := nearNoiseDE_ne_zero hne
  simp only [cutSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
  omega

lemma noise_mul_far (hDD : D + 1 ≤ D') (B : Matrix (Fin N) (Fin N) ℝ) (hB : ∀ i j, i ≠ j → B i j = 0) :
    B * nearNoiseDE N D a * farProj (cutSet N (N - D')) = 0 := by
  ext i j
  rw [farProj_eq, mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single i]
  · by_cases hj : j ∈ cutSet N (N - D')
    · rw [nearNoiseDE_far hDD (Or.inr hj)]; simp
    · simp [nearInd, hj]
  · intro k _ hk; rw [hB i k (Ne.symm hk)]; simp
  · simp

lemma far_mul_noise (hDD : D + 1 ≤ D') (B : Matrix (Fin N) (Fin N) ℝ) :
    farProj (cutSet N (N - D')) * nearNoiseDE N D a * B = 0 := by
  ext i j
  rw [farProj_eq, Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [diagonal_mul]
  by_cases hi : i ∈ cutSet N (N - D')
  · rw [nearNoiseDE_far hDD (Or.inl hi)]; simp
  · simp [nearInd, hi]

lemma diag_offdiag_zero (Y : Finset (Fin N)) :
    ∀ i j, i ≠ j → nearProj Y i j = 0 := fun i j hij => by
  simp [nearProj, diagonal_apply_ne _ hij]

end Noise

/-- `√N/2 ≤ √(N - D)` hopping bound: `paperBond N m ≥ N^{1/6}√N/2` for `m ≥ N - 1 - D`, `4D ≤ N`. -/
lemma paperBond_ge_half {N D m : ℕ} (h4D : 4 * D ≤ N) (hm : N - 1 - D ≤ m) :
    (N : ℝ) ^ ((1 : ℝ) / 6) * √(N : ℝ) / 2 ≤ paperBond N m := by
  unfold paperBond paperHop
  have hs : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  have h1 : √(N : ℝ) / 2 ≤ √((m : ℝ) + 1) := by
    have h2 : (N : ℝ) / 4 ≤ (m : ℝ) + 1 := by
      have : N ≤ 4 * (m + 1) := by omega
      have : (N : ℝ) ≤ 4 * ((m : ℝ) + 1) := by exact_mod_cast this
      linarith
    calc √(N : ℝ) / 2 = √((N : ℝ) / 4) := by
          rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ √((m : ℝ) + 1) := Real.sqrt_le_sqrt h2
  calc (N : ℝ) ^ ((1 : ℝ) / 6) * √(N : ℝ) / 2 = (N : ℝ) ^ ((1 : ℝ) / 6) * (√(N : ℝ) / 2) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hs

lemma paperEdgeOp_diag (N : ℕ) (i : Fin N) : paperEdgeOp N i i = cZero N := by
  rw [paperEdgeOp_eq_tridiag]; simp [tridiag]

lemma paperEdgeOp_offdiag_eq (N : ℕ) {i j : Fin N} (hij : i ≠ j) :
    paperEdgeOp N i j = -hopStep (paperBond N) i j := by
  rw [paperEdgeOp_eq_tridiag]
  unfold tridiag
  rw [if_neg hij]
  unfold hopStep
  split_ifs <;> simp

lemma hopStep_paperBond_nonneg (N : ℕ) (i j : Fin N) : 0 ≤ hopStep (paperBond N) i j := by
  unfold hopStep; split_ifs
  · exact paperBond_nonneg N _
  · exact paperBond_nonneg N _
  · exact le_rfl

/-- `N^{1/6} √N ≥ 2` for `N ≥ 4`. -/
lemma sqrtN_mul_ge_two {N : ℕ} (hN : 4 ≤ N) : 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 6) * √(N : ℝ) := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.one_le_rpow (by linarith) (by norm_num)
  have h2 : (2 : ℝ) ≤ √(N : ℝ) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hN'
  nlinarith

/-- `N^{1/6} √N ≤ N` for `N ≥ 1`. -/
lemma sqrtN_mul_le {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ^ ((1 : ℝ) / 6) * √(N : ℝ) ≤ N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
  calc (N : ℝ) ^ ((1 : ℝ) / 6 + 1 / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)
    _ = N := Real.rpow_one _

/-- **The boundary entry with noise** (Metzler domination):
`(e^{-τA})_{ij} ≤ e^{5τ} (e^{-τ(1+η)H})_{ij}`, `η = 2xM/(N^{1/6}√N)`. -/
theorem entry_noise_le {N D : ℕ} {a : Fin (D + D) → ℝ} (h4D : 4 * D ≤ N) (hN : 4 ≤ N)
    {M x τ : ℝ} (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (hx : 0 ≤ x) (hxM : x * M ≤ 1)
    (hτ : 0 ≤ τ) (i j : Fin N) :
    exp ((-τ) • (paperEdgeOp N + x • nearNoiseDE N D a)) i j ≤
      Real.exp (5 * τ) * exp ((-(τ * (1 + 2 * (x * M) /
        ((N : ℝ) ^ ((1 : ℝ) / 6) * √(N : ℝ))))) • paperEdgeOp N) i j := by
  set s := (N : ℝ) ^ ((1 : ℝ) / 6) * √(N : ℝ) with hsdef
  have hs2 : 2 ≤ s := sqrtN_mul_ge_two hN
  have hs0 : 0 < s := by linarith
  set η := 2 * (x * M) / s with hηdef
  have hxM0 : 0 ≤ x * M := mul_nonneg hx hM0
  have hη0 : 0 ≤ η := by positivity
  have hηc : η * cZero N = 4 * (x * M) := by
    simp only [hηdef, cZero, hsdef]; field_simp; ring
  set X := (-τ) • (paperEdgeOp N + x • nearNoiseDE N D a)
  set Y := (τ * (x * M + η * cZero N)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
    (-(τ * (1 + η))) • paperEdgeOp N
  have hnoise_bond : ∀ i j : Fin N, i ≠ j → nearNoiseDE N D a i j ≠ 0 →
      s / 2 ≤ hopStep (paperBond N) i j := by
    intro i j hij hne
    obtain ⟨m, hm, hH⟩ := paperEdgeOp_offdiag_of_noise hij hne
    rw [paperEdgeOp_offdiag_eq N hij, neg_inj] at hH
    rw [hH]
    exact paperBond_ge_half h4D hm
  have hXo : ∀ i j, i ≠ j → 0 ≤ X i j := by
    intro i j hij
    simp only [X, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, paperEdgeOp_offdiag_eq N hij]
    have hN := abs_nearNoiseDE_le hM0 ha (D := D) (N := N) i j
    by_cases hne : nearNoiseDE N D a i j = 0
    · rw [hne]
      have := hopStep_paperBond_nonneg N i j
      nlinarith
    · have hb := hnoise_bond i j hij hne
      have h1 : x * nearNoiseDE N D a i j ≤ x * M :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hN) hx
      nlinarith
  have hXY : ∀ i j, X i j ≤ Y i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [X, Y, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.one_apply_eq,
        paperEdgeOp_diag]
      have hN := abs_nearNoiseDE_le hM0 ha (D := D) (N := N) i i
      have h1 : -(x * nearNoiseDE N D a i i) ≤ x * M :=
        (neg_le_abs _).trans (by rw [abs_mul, abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_left hN hx)
      linarith [mul_le_mul_of_nonneg_left h1 hτ]
    · simp only [X, Y, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.one_apply_ne hij,
        mul_zero, zero_add, paperEdgeOp_offdiag_eq N hij]
      have hN := abs_nearNoiseDE_le hM0 ha (D := D) (N := N) i j
      have hh := hopStep_paperBond_nonneg N i j
      by_cases hne : nearNoiseDE N D a i j = 0
      · rw [hne]; nlinarith [mul_nonneg (mul_nonneg hτ hη0) hh]
      · have hb := hnoise_bond i j hij hne
        have h1 : -(x * nearNoiseDE N D a i j) ≤ x * M :=
          (neg_le_abs _).trans (by rw [abs_mul, abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_left hN hx)
        have h2 : x * M ≤ η * hopStep (paperBond N) i j := by
          have : η * (s / 2) = x * M := by simp only [hηdef]; field_simp
          rw [← this]
          exact mul_le_mul_of_nonneg_left hb hη0
        nlinarith
  have hle := exp_apply_le_of_le hXo hXY i j
  rw [exp_smul_one_add_real, Matrix.smul_apply, smul_eq_mul, hηc] at hle
  refine hle.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_)
  · nlinarith
  · -- entries of the free heat kernel are nonnegative
    have := exp_apply_le_of_le (X := (0 : Matrix (Fin N) (Fin N) ℝ))
      (Y := (-(τ * (1 + η))) • paperEdgeOp N + (τ * (1 + η) * cZero N) • 1) (fun _ _ _ => le_rfl)
      (fun i j => by
        by_cases hij : i = j
        · subst hij; simp [paperEdgeOp_diag]
        · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij,
            mul_zero, add_zero, paperEdgeOp_offdiag_eq N hij, Matrix.zero_apply]
          have := hopStep_paperBond_nonneg N i j
          have : 0 ≤ τ * (1 + η) := by positivity
          nlinarith) i j
    rw [add_comm, exp_smul_one_add_real, Matrix.smul_apply, smul_eq_mul, NormedSpace.exp_zero] at this
    have hpos := Real.exp_pos (τ * (1 + η) * cZero N)
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq] at this
      exact (le_of_mul_le_mul_left (by linarith) hpos)
    · simp only [Matrix.one_apply_ne hij] at this
      exact (le_of_mul_le_mul_left (by linarith) hpos)

/-! ### Truncation at the depth `D'` -/

/-- The truncation error `5 e^{15} N e^{-τ ⌊D'/2⌋ N^{-1/3}/2}`. -/
def truncErr (N D' : ℕ) (τ : ℝ) : ℝ :=
  5 * Real.exp 15 * N * Real.exp (-(τ * (((D' / 2 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3)) / 2))

lemma truncErr_nonneg (N D' : ℕ) (τ : ℝ) : 0 ≤ truncErr N D' τ := by
  unfold truncErr; positivity

lemma one_add_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) * Real.exp (-y) ≤ 2 * Real.exp (-(y / 2)) := by
  have h1 := Real.add_one_le_exp (y / 2)
  have h2 : Real.exp (y / 2) * Real.exp (-y) = Real.exp (-(y / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 := Real.exp_pos (-y)
  nlinarith

section Trunc

variable {N D D' : ℕ} {a : Fin (D + D) → ℝ}

lemma corner_isHermitian (x : ℝ) : (paperEdgeOp N + x • nearNoiseDE N D a).IsHermitian :=
  (paperEdgeOp_isHermitian N).add ((nearNoiseDE_isHermitian N D a).smul (IsSelfAdjoint.all x))

lemma corner_submatrix (h : D' + 1 ≤ N) (x : ℝ) :
    (paperEdgeOp N + x • nearNoiseDE N D a).submatrix (depthEmb N D' (by omega))
      (depthEmb N D' (by omega)) = depthFree N D' + x • noiseDepth D' a := by
  have h1 := paperEdgeOp_submatrix (N := N) h
  have h2 := nearNoise_submatrix (N := N) h a
  ext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  simp only [submatrix_apply] at e1 e2 ⊢
  simp only [Matrix.add_apply, Matrix.smul_apply, e1, e2]

lemma dirichletTrace_corner (h : D' + 1 ≤ N) (x τ : ℝ) :
    dirichletTrace (paperEdgeOp N + x • nearNoiseDE N D a) (cutSet N (N - D')) τ =
      trace (exp ((-τ) • (depthFree N D' + x • noiseDepth D' a))) := by
  unfold dirichletTrace
  rw [trace_exp_compress_eq (cutSet N (N - D')) (depthEmb N D' (by omega))
    (depthEmb_injective _) (depthEmb_range _) _ (-τ), corner_submatrix h]

/-- **Lower bound**: the trace over the depths `< D'` is at most the full trace. -/
theorem trace_top_le_trace (h : D' + 1 ≤ N) (x τ : ℝ) :
    trace (exp ((-τ) • (depthFree N D' + x • noiseDepth D' a))) ≤
      trace (exp ((-τ) • (paperEdgeOp N + x • nearNoiseDE N D a))) := by
  rw [← dirichletTrace_corner h]
  exact dirichletTrace_le_trace (corner_isHermitian x) _ τ

lemma paper_offdiag_nonneg (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i j : Fin N, i ≠ j → 0 ≤ ((-t) • paperEdgeOp N) i j := by
  intro i j hij
  rw [Matrix.smul_apply, smul_eq_mul, paperEdgeOp_offdiag_eq N hij]
  have := hopStep_paperBond_nonneg N i j
  nlinarith

lemma corner_offdiag_nonneg (h4D : 4 * D ≤ N) (hN : 4 ≤ N) {M x τ : ℝ} (hM0 : 0 ≤ M)
    (ha : ∀ i, |a i| ≤ M) (hx : 0 ≤ x) (hxM : x * M ≤ 1) (hτ : 0 ≤ τ) :
    ∀ i j : Fin N, i ≠ j → 0 ≤ ((-τ) • (paperEdgeOp N + x • nearNoiseDE N D a)) i j := by
  intro i j hij
  have hs2 := sqrtN_mul_ge_two hN
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, paperEdgeOp_offdiag_eq N hij]
  have hN' := abs_nearNoiseDE_le hM0 ha (D := D) (N := N) i j
  have hh := hopStep_paperBond_nonneg N i j
  by_cases hne : nearNoiseDE N D a i j = 0
  · rw [hne]; nlinarith
  · obtain ⟨m, hm, hH⟩ := paperEdgeOp_offdiag_of_noise hij hne
    rw [paperEdgeOp_offdiag_eq N hij, neg_inj] at hH
    have hb := paperBond_ge_half h4D hm
    have h1 : x * nearNoiseDE N D a i j ≤ x * M :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hN') hx
    rw [hH]
    nlinarith

/-- The free boundary entry at a time `t' ∈ [τ, 2τ]`, `τ ≤ 1`: `≤ 2 e^{10} e^{-τW/2}`,
`W = ⌊D'/2⌋ N^{-1/3}`. -/
lemma free_entry_le (hD'2 : 2 * D' ≤ N) (hD'1 : 1 ≤ D') {τ t' : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (ht'1 : τ ≤ t') (ht'2 : t' ≤ 2 * τ) :
    exp ((-t') • paperEdgeOp N) ⟨N - D', by omega⟩ ⟨N - D' - 1, by omega⟩ ≤
      2 * Real.exp 10 * Real.exp (-(τ * (((D' / 2 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3)) / 2)) := by
  have hJ : 1 ≤ N - D' := by omega
  have hJN : N - D' < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set α := (N : ℝ) ^ (-(1 : ℝ) / 3) with hαdef
  have hα0 : 0 < α := Real.rpow_pos_of_pos hN0 _
  set W := ((D' / 2 : ℕ) : ℝ) * α with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hJ₁ : N - D' ≤ N - D' / 2 := by omega
  have hw₀W : ∀ k : Fin N, (k : ℕ) < N - D' / 2 → W ≤ paperPot N k := by
    intro k hk
    refine le_trans ?_ (paperPot_ge_depth N k)
    have : ((D' / 2 : ℕ) : ℝ) ≤ (N : ℝ) - 1 - k := by
      have : D' / 2 + 1 + (k : ℕ) ≤ N := by omega
      have : ((D' / 2 + 1 + (k : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast this
      push_cast at this
      linarith
    exact mul_le_mul_of_nonneg_right this hα0.le
  have hfree := paper_entry_le N (N - D') (N - D' / 2) hJ hJN hJ₁ (t := t') (α := α) (w₀ := W)
    (by linarith) hα0.le hW0 hw₀W
  have hρ := paperRho_le N (by omega : 1 ≤ N)
  rw [← hαdef] at hρ
  have hρ0 : 0 ≤ paperRho N α := by
    have h1 : 0 ≤ Real.exp α + Real.exp (-α) - 2 := by
      have := Real.one_le_cosh α
      rw [Real.cosh_eq] at this
      linarith
    have h2 : 0 ≤ Real.exp α - 1 := by have := Real.one_le_exp hα0.le; linarith
    simp only [paperRho]
    positivity
  have hk : 2 * W ≤ α * (2 * (((N - D' / 2 : ℕ) : ℝ) - ((N - D' : ℕ) : ℝ)) + 1) := by
    rw [Nat.cast_sub (by omega : D' / 2 ≤ N), Nat.cast_sub (by omega : D' ≤ N), hWdef]
    have : ((D' / 2 : ℕ) : ℝ) ≤ (D' : ℝ) - ((D' / 2 : ℕ) : ℝ) := by
      have : D' / 2 + D' / 2 ≤ D' := by omega
      have : ((D' / 2 + D' / 2 : ℕ) : ℝ) ≤ D' := by exact_mod_cast this
      push_cast at this
      linarith
    nlinarith
  refine hfree.trans ?_
  have e1 : Real.exp (-(t' * (W - paperRho N α))) * Real.exp (-α) ≤
      Real.exp 10 * Real.exp (-(t' * W)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have h3 : Real.exp (t' * paperRho N α) *
      Real.exp (-(α * (2 * (((N - D' / 2 : ℕ) : ℝ) - ((N - D' : ℕ) : ℝ)) + 1))) ≤
      Real.exp 10 * Real.exp (-(t' * W)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have h4 : 0 ≤ W * t' := by nlinarith
  have e2 : W * t' * Real.exp (t' * paperRho N α) *
      Real.exp (-(α * (2 * (((N - D' / 2 : ℕ) : ℝ) - ((N - D' : ℕ) : ℝ)) + 1))) ≤
      Real.exp 10 * (W * t' * Real.exp (-(t' * W))) := by
    rw [mul_assoc (W * t')]
    calc W * t' * (Real.exp (t' * paperRho N α) *
          Real.exp (-(α * (2 * (((N - D' / 2 : ℕ) : ℝ) - ((N - D' : ℕ) : ℝ)) + 1))))
        ≤ W * t' * (Real.exp 10 * Real.exp (-(t' * W))) := mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by ring
  have e3 := one_add_mul_exp_neg_le (show 0 ≤ t' * W by nlinarith)
  have e4 : Real.exp (-(t' * W / 2)) ≤ Real.exp (-(τ * W / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h10 := Real.exp_pos 10
  calc Real.exp (-(t' * (W - paperRho N α))) * Real.exp (-α) +
        W * t' * Real.exp (t' * paperRho N α) *
          Real.exp (-(α * (2 * (((N - D' / 2 : ℕ) : ℝ) - ((N - D' : ℕ) : ℝ)) + 1)))
      ≤ Real.exp 10 * Real.exp (-(t' * W)) + Real.exp 10 * (W * t' * Real.exp (-(t' * W))) :=
        add_le_add e1 e2
    _ = Real.exp 10 * ((1 + t' * W) * Real.exp (-(t' * W))) := by ring
    _ ≤ Real.exp 10 * (2 * Real.exp (-(t' * W / 2))) := by gcongr
    _ ≤ Real.exp 10 * (2 * Real.exp (-(τ * W / 2))) := by gcongr
    _ = 2 * Real.exp 10 * Real.exp (-(τ * W / 2)) := by ring

set_option maxHeartbeats 1000000 in
/-- **Upper bound**: the full trace is the trace over the depths `< D'` up to `truncErr`. -/
theorem trace_le_trace_top_add (hDD : D + 1 ≤ D') (hD'2 : 2 * D' ≤ N) (h4D : 4 * D ≤ N)
    (hN : 4 ≤ N) {M x τ : ℝ} (hM0 : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (hx : 0 ≤ x)
    (hxM : x * M ≤ 1) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    trace (exp ((-τ) • (paperEdgeOp N + x • nearNoiseDE N D a))) ≤
      trace (exp ((-τ) • (depthFree N D' + x • noiseDepth D' a))) + truncErr N D' τ := by
  have h1 : D' + 1 ≤ N := by omega
  have hJ : 1 ≤ N - D' := by omega
  have hJN : N - D' < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set α := (N : ℝ) ^ (-(1 : ℝ) / 3) with hαdef
  have hα0 : 0 < α := Real.rpow_pos_of_pos hN0 _
  set A := paperEdgeOp N + x • nearNoiseDE N D a with hAdef
  have hA : A.IsHermitian := corner_isHermitian x
  -- the far block
  have hQAQ : farProj (cutSet N (N - D')) * A * farProj (cutSet N (N - D')) =
      farProj (cutSet N (N - D')) * paperEdgeOp N * farProj (cutSet N (N - D')) := by
    rw [hAdef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      far_mul_noise hDD, smul_zero, add_zero]
  have hwY : ∀ k : Fin N, (k : ℕ) < N - D' → (D' : ℝ) * α ≤ paperPot N k := by
    intro k hk
    refine le_trans ?_ (paperPot_ge_depth N k)
    have : (D' : ℝ) ≤ (N : ℝ) - 1 - k := by
      have : D' + 1 + (k : ℕ) ≤ N := by omega
      have : ((D' + 1 + (k : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast this
      push_cast at this
      linarith
    exact mul_le_mul_of_nonneg_right this hα0.le
  have hw : ∀ v : Fin N → ℝ, (D' : ℝ) * α * (v ⬝ᵥ (farProj (cutSet N (N - D')) *ᵥ v)) ≤
      v ⬝ᵥ ((farProj (cutSet N (N - D')) * A * farProj (cutSet N (N - D'))) *ᵥ v) := by
    intro v
    rw [hQAQ]
    set Y := cutSet N (N - D')
    have hQT : (farProj Y)ᵀ = farProj Y := by
      rw [farProj_eq, diagonal_transpose]
    have hquad : v ⬝ᵥ ((farProj Y * paperEdgeOp N * farProj Y) *ᵥ v) =
        (farProj Y *ᵥ v) ⬝ᵥ (paperEdgeOp N *ᵥ (farProj Y *ᵥ v)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hQT]
    rw [hquad, paperEdgeOp_quadForm]
    have hD : 0 ≤ dirichletForm (paperBond N) (farProj Y *ᵥ v) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (paperBond_nonneg N j) (sq_nonneg _)
    have hQx : ∀ j, (farProj Y *ᵥ v) j = (1 - nearInd Y j) * v j := fun j => by
      rw [farProj_eq, mulVec_diagonal]
    have hlhs : v ⬝ᵥ (farProj Y *ᵥ v) = ∑ j, (1 - nearInd Y j) * v j ^ 2 := by
      simp only [dotProduct, hQx]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hlhs, Finset.mul_sum]
    have : ∑ j, (D' : ℝ) * α * ((1 - nearInd Y j) * v j ^ 2) ≤
        ∑ j, paperPot N j * (farProj Y *ᵥ v) j ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hQx]
      unfold nearInd
      by_cases hj : j ∈ Y
      · have hjJ : (j : ℕ) < N - D' := by simpa [Y, cutSet] using hj
        simp only [hj, ↓reduceIte, sub_zero, one_mul]
        exact mul_le_mul_of_nonneg_right (hwY j hjJ) (sq_nonneg _)
      · simp [hj]
    linarith
  have hdec := decoupling_le (cutSet N (N - D')) hA hτ hw
  rw [dirichletTrace_corner h1] at hdec
  -- the flux term
  have hPAQ : nearProj (cutSet N (N - D')) * A * farProj (cutSet N (N - D')) =
      nearProj (cutSet N (N - D')) * paperEdgeOp N * farProj (cutSet N (N - D')) := by
    rw [hAdef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      noise_mul_far hDD _ (diag_offdiag_zero _), smul_zero, add_zero]
  have hQAP : farProj (cutSet N (N - D')) * A * nearProj (cutSet N (N - D')) =
      farProj (cutSet N (N - D')) * paperEdgeOp N * nearProj (cutSet N (N - D')) := by
    rw [hAdef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      far_mul_noise hDD, smul_zero, add_zero]
  set E := exp ((-τ) • A) with hEdef
  have hET : Eᵀ = E := by
    have hAT : Aᵀ = A := by
      have := hA.eq
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    rw [hEdef, ← Matrix.exp_transpose, transpose_smul, hAT]
  have hflux : trace ((-(nearProj (cutSet N (N - D')) * A * farProj (cutSet N (N - D')) +
      farProj (cutSet N (N - D')) * A * nearProj (cutSet N (N - D')))) * E) =
      2 * paperBond N (N - D' - 1) * E ⟨N - D', hJN⟩ ⟨N - D' - 1, by omega⟩ := by
    rw [hPAQ, hQAP]
    set Y := cutSet N (N - D')
    have h1 := trace_flux_eq N (N - D') hJ hJN E
    have h2 : trace ((farProj Y * paperEdgeOp N * nearProj Y) * E) =
        trace ((nearProj Y * paperEdgeOp N * farProj Y) * E) := by
      rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul]
      have hPT : (nearProj Y)ᵀ = nearProj Y := diagonal_transpose _
      have hQT : (farProj Y)ᵀ = farProj Y := by rw [farProj_eq, diagonal_transpose]
      have hHT : (paperEdgeOp N)ᵀ = paperEdgeOp N := by
        have := (paperEdgeOp_isHermitian N).eq
        rwa [conjTranspose_eq_transpose_of_trivial] at this
      rw [hPT, hQT, hHT, hET, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hEs : E ⟨N - D' - 1, by omega⟩ ⟨N - D', hJN⟩ =
        E ⟨N - D', hJN⟩ ⟨N - D' - 1, by omega⟩ := by
      have := congrFun (congrFun hET ⟨N - D', hJN⟩) ⟨N - D' - 1, by omega⟩
      rw [transpose_apply] at this
      exact this
    rw [Matrix.neg_mul, trace_neg, Matrix.add_mul, trace_add, h2, h1, hEs]
    ring
  rw [hflux] at hdec
  -- the boundary entry
  set s := (N : ℝ) ^ ((1 : ℝ) / 6) * √(N : ℝ) with hsdef
  have hs2 : 2 ≤ s := sqrtN_mul_ge_two hN
  have hsN : s ≤ N := sqrtN_mul_le (by omega)
  set t' := τ * (1 + 2 * (x * M) / s) with ht'def
  have hxM0 : 0 ≤ x * M := mul_nonneg hx hM0
  have hη1 : 2 * (x * M) / s ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hη0 : 0 ≤ 2 * (x * M) / s := by positivity
  have ht'1 : τ ≤ t' := by simp only [ht'def]; nlinarith
  have ht'2 : t' ≤ 2 * τ := by simp only [ht'def]; nlinarith
  have hentry := entry_noise_le h4D hN hM0 ha hx hxM hτ ⟨N - D', hJN⟩ ⟨N - D' - 1, by omega⟩
  rw [← hEdef] at hentry
  have hfree2 := free_entry_le (N := N) hD'2 (by omega) hτ hτ1 ht'1 ht'2
  set W := ((D' / 2 : ℕ) : ℝ) * α with hWdef
  have hE : E ⟨N - D', hJN⟩ ⟨N - D' - 1, by omega⟩ ≤
      2 * Real.exp 15 * Real.exp (-(τ * W / 2)) := by
    refine hentry.trans ?_
    have h5 : Real.exp (5 * τ) ≤ Real.exp 5 := Real.exp_le_exp.mpr (by linarith)
    have h15 : Real.exp 5 * Real.exp 10 = Real.exp 15 := by rw [← Real.exp_add]; norm_num
    have hf0 := I4.exp_apply_nonneg _ (paper_offdiag_nonneg N (by linarith : 0 ≤ t'))
      ⟨N - D', hJN⟩ ⟨N - D' - 1, by omega⟩
    calc Real.exp (5 * τ) * exp ((-t') • paperEdgeOp N) ⟨N - D', hJN⟩ ⟨N - D' - 1, by omega⟩
        ≤ Real.exp 5 * (2 * Real.exp 10 * Real.exp (-(τ * W / 2))) :=
          mul_le_mul h5 hfree2 hf0 (Real.exp_pos _).le
      _ = 2 * Real.exp 15 * Real.exp (-(τ * W / 2)) := by rw [← h15]; ring
  -- assembly
  have hb : paperBond N (N - D' - 1) ≤ N := (paperBond_le N _ (by omega)).trans hsN
  have hb0 : 0 ≤ paperBond N (N - D' - 1) := paperBond_nonneg N _
  have hfar : (N : ℝ) * Real.exp (-(τ * ((D' : ℝ) * α))) ≤ N * Real.exp (-(τ * W / 2)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hN0.le
    have : W ≤ (D' : ℝ) * α := by
      rw [hWdef]
      refine mul_le_mul_of_nonneg_right ?_ hα0.le
      exact_mod_cast Nat.div_le_self D' 2
    have hW0 : 0 ≤ W := by positivity
    nlinarith
  have hE0 : 0 ≤ E ⟨N - D', hJN⟩ ⟨N - D' - 1, by omega⟩ :=
    I4.exp_apply_nonneg _ (corner_offdiag_nonneg h4D hN hM0 ha hx hxM hτ) _ _
  have hflux2 : τ * (2 * paperBond N (N - D' - 1) * E ⟨N - D', hJN⟩ ⟨N - D' - 1, by omega⟩) ≤
      4 * Real.exp 15 * N * Real.exp (-(τ * W / 2)) := by
    have h6 := mul_le_mul hb hE hE0 hN0.le
    have h7 : 0 ≤ paperBond N (N - D' - 1) * E ⟨N - D', hJN⟩ ⟨N - D' - 1, by omega⟩ :=
      mul_nonneg hb0 hE0
    have h8 : τ * (2 * paperBond N (N - D' - 1) * E ⟨N - D', hJN⟩ ⟨N - D' - 1, by omega⟩) ≤
        2 * paperBond N (N - D' - 1) * E ⟨N - D', hJN⟩ ⟨N - D' - 1, by omega⟩ := by
      nlinarith
    nlinarith
  have hfinal : (N : ℝ) * Real.exp (-(τ * W / 2)) + 4 * Real.exp 15 * N * Real.exp (-(τ * W / 2))
      ≤ truncErr N D' τ := by
    unfold truncErr
    rw [← hαdef, ← hWdef]
    have h15 : (1 : ℝ) ≤ Real.exp 15 := Real.one_le_exp (by norm_num)
    have : 0 ≤ (N : ℝ) * Real.exp (-(τ * W / 2)) := by positivity
    nlinarith
  linarith

end Trunc

end MellinAveraging.CrossRank

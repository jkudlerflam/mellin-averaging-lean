import Mathlib
import MellinAveraging.WhiteNoiseLimit.FarWords
import MellinAveraging.WhiteNoiseLimit.PaperOperator

/-!
# Dirichlet decoupling of the free edge operator (input I3, part b)

We bound `Tr e^{-tH₀} - Tr_{Yᶜ} e^{-tH₀|_{Yᶜ}}` (`dirichletTrace`) for the paper's free edge
operator `H₀ = paperEdgeOp L`, with `Y` the sites deeper than a cut `J`.

1. **Gibbs–Peierls inequality** (`trace_exp_sub_le`): for symmetric `M, M'`,
   `Tr e^M - Tr e^{M'} ≤ Tr((M - M') e^M)`. It follows from Jensen's inequality in the
   eigenbasis of `M'` (`peierls`) evaluated on the eigenbasis of `M`.
2. **Decoupling identity** (`decoupling_le`): with `H' = PHP + QHQ` (the coupling across the cut
   removed), Gibbs–Peierls gives
   `Tr e^{-tH} - dirichletTrace ≤ t Tr(-(PHQ + QHP) e^{-tH}) + Tr(e^{-tQHQ} Q)`, and the far
   block is at most `N e^{-t w_Y}` when `QHQ ≥ w_Y Q`.
3. **Combes–Thomas / Agmon bound** for the boundary entry of the heat kernel: a positive
   supersolution `Kψ ≤ λψ + γψ'`, `Kψ' ≤ λ'ψ'` of the shifted operator `K = c - H ≥ 0` gives
   `e^{tK}ψ ≤ e^{tλ}ψ + γ t e^{tλ'} ψ'` (`exp_mulVec_le_of_super`, a series argument with no
   calculus). The weights are `e^{-α|k - (J-1)|}` (peaked at the cut) and
   `e^{-α (J₁ - k)_+}` (flat on the low-potential region `k ≥ J₁`); on the chain the conjugation
   costs `ρ = B_β(e^α + e^{-α} - 2) + δ(e^α - 1)` (`chain_hop_le`), which is `O(α² · hopping)`.

The result (`paper_decoupling_le`):
`Tr e^{-tH₀} - dirichletTrace ≤ L e^{-t w_Y} + 2tβ_{J-1}(e^{-t(w₀-ρ)} e^{-α} +
  w₀ t e^{tρ} e^{-α(2(J₁-J)+1)})`, where `w_Y ≤ W` on `Y`, `w₀ ≤ W` below `J₁`.

In Airy units (`paper_decoupling_airy`, with `α = L^{-1/3}`, `ρ ≤ 5` by `paperRho_le`, and
`W_k ≥ (L-1-k)L^{-1/3}` by `paperPot_ge_depth`): with cut depth `X = (L-J)L^{-1/3}` and
threshold depth `X₁ = (L-J₁)L^{-1/3}`,
`Tr e^{-tH₀} - dirichletTrace ≤ L e^{-tX} + 2tL^{2/3}(e^{-t(X₁-5)} + X₁ t e^{5t} e^{-2(X-X₁)})`.
`isSitePoly_thermalZ_paper_far` turns this into an absolute bound on the far words of `𝔷_k`,
and `paper_localization` into the localization of the truncated product `Σ_{k≤m} 𝔷_k`
(error `2n L^{n-1} Σ_a D_a (1 + M Σ_a t_a)^m` for potentials bounded by `M`).
-/

open Matrix NormedSpace Finset

namespace MellinAveraging.WhiteNoiseLimit

variable {N : ℕ}

/-! ### Spectral facts for real symmetric matrices -/

section Spectral

lemma exp_eq_conj_eigen {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    exp M = (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      diagonal (fun i => Real.exp (hM.eigenvalues i)) *
        star (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
  have hspec := hM.spectral_theorem
  set u := hM.eigenvectorUnitary
  set U := Unitary.toUnits u
  have h1 : (u : Matrix (Fin N) (Fin N) ℝ) = (U : Matrix (Fin N) (Fin N) ℝ) := rfl
  have h2 : star (U : Matrix (Fin N) (Fin N) ℝ) =
      ((U⁻¹ : (Matrix (Fin N) (Fin N) ℝ)ˣ) : Matrix (Fin N) (Fin N) ℝ) := rfl
  rw [Unitary.conjStarAlgAut_apply, h1, h2] at hspec
  conv_lhs => rw [hspec]
  rw [Matrix.exp_units_conj, Matrix.exp_diagonal, h1, h2]
  congr 2
  congr 1
  funext i
  simp [Real.exp_eq_exp_ℝ]

lemma star_eigen_mul_self {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian) :
    star (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * M *
      (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) = diagonal hM.eigenvalues := by
  have := hM.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at this
  simpa using this

lemma diag_mul_diagonal_mul_star (Z : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (i : Fin N) :
    (Z * diagonal μ * star Z) i i = ∑ k, Z i k ^ 2 * μ k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, Matrix.star_apply, star_trivial]
  ring

/-- `Tr(A e^M) = Σ_i e^{λ_i} (U* A U)_{ii}` in the eigenbasis of `M`. -/
lemma trace_mul_exp_eq {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    trace (A * exp M) = ∑ i, Real.exp (hM.eigenvalues i) *
      (star (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * A *
        (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)) i i := by
  set U := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  rw [exp_eq_conj_eigen hM]
  rw [show A * (U * diagonal (fun i => Real.exp (hM.eigenvalues i)) * star U) =
      (A * U * diagonal (fun i => Real.exp (hM.eigenvalues i))) * star U by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Peierls' inequality**: for symmetric `M` and an orthogonal `V`,
`Σ_i e^{(VᵀMV)_{ii}} ≤ Tr e^M`. -/
theorem peierls {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V ∈ unitaryGroup (Fin N) ℝ) :
    ∑ i, Real.exp ((star V * M * V) i i) ≤ trace (exp M) := by
  set W := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) with hWdef
  have hW : W ∈ unitaryGroup (Fin N) ℝ := hM.eigenvectorUnitary.2
  have hspec : M = W * diagonal hM.eigenvalues * star W := by
    have := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  set Z := star V * W with hZ
  have hZu : Z ∈ unitaryGroup (Fin N) ℝ := (unitary _).mul_mem (Unitary.star_mem hV) hW
  have hconj : star V * M * V = Z * diagonal hM.eigenvalues * star Z := by
    conv_lhs => rw [hspec]
    rw [hZ, star_mul, star_star]
    simp only [Matrix.mul_assoc]
  have hrow : ∀ i, ∑ k, Z i k ^ 2 = 1 := by
    intro i
    have h0 := Unitary.mul_star_self_of_mem hZu
    have h : (Z * star Z) i i = (1 : Matrix (Fin N) (Fin N) ℝ) i i := by rw [h0]
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.star_apply, star_trivial, sq]
  have hcol : ∀ k, ∑ i, Z i k ^ 2 = 1 := by
    intro k
    have h0 := Unitary.star_mul_self_of_mem hZu
    have h : (star Z * Z) k k = (1 : Matrix (Fin N) (Fin N) ℝ) k k := by rw [h0]
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.star_apply, star_trivial, sq]
  have hjensen : ∀ i, Real.exp ((star V * M * V) i i) ≤
      ∑ k, Z i k ^ 2 * Real.exp (hM.eigenvalues k) := by
    intro i
    rw [hconj, diag_mul_diagonal_mul_star]
    have := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun k => Z i k ^ 2)
      (p := hM.eigenvalues) (fun k _ => sq_nonneg _) (hrow i) (fun k _ => Set.mem_univ _)
    simpa [smul_eq_mul] using this
  calc ∑ i, Real.exp ((star V * M * V) i i)
      ≤ ∑ i, ∑ k, Z i k ^ 2 * Real.exp (hM.eigenvalues k) :=
        Finset.sum_le_sum fun i _ => hjensen i
    _ = ∑ k, Real.exp (hM.eigenvalues k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, hcol, one_mul]
    _ = trace (exp M) := (trace_exp_eq_sum_eigenvalues hM).symm

/-- **Gibbs–Peierls inequality**: `Tr e^M - Tr e^{M'} ≤ Tr((M - M') e^M)` for symmetric
`M`, `M'`. -/
theorem trace_exp_sub_le {M M' : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (hM' : M'.IsHermitian) :
    trace (exp M) - trace (exp M') ≤ trace ((M - M') * exp M) := by
  set U := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hU : U ∈ unitaryGroup (Fin N) ℝ := hM.eigenvectorUnitary.2
  have hP := peierls hM' hU
  have hdiag : ∀ i, (star U * M' * U) i i =
      hM.eigenvalues i - (star U * (M - M') * U) i i := by
    intro i
    have h1 : star U * (M - M') * U = star U * M * U - star U * M' * U := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [h1, star_eigen_mul_self hM, Matrix.sub_apply, diagonal_apply_eq]
    ring
  rw [trace_mul_exp_eq hM, trace_exp_eq_sum_eigenvalues hM]
  have hterm : ∀ i, Real.exp (hM.eigenvalues i) -
      Real.exp (hM.eigenvalues i) * (star U * (M - M') * U) i i ≤
        Real.exp ((star U * M' * U) i i) := by
    intro i
    rw [hdiag]
    set δ := (star U * (M - M') * U) i i
    have he : Real.exp (hM.eigenvalues i - δ) = Real.exp (hM.eigenvalues i) * Real.exp (-δ) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    have := Real.add_one_le_exp (-δ)
    have hpos := Real.exp_pos (hM.eigenvalues i)
    nlinarith
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_sub_distrib] at this
  linarith

end Spectral

/-! ### Blocks across the cut -/

section Blocks

variable (Y : Finset (Fin N))

/-- The projector onto the far sites `Y`. -/
def farProj : Matrix (Fin N) (Fin N) ℝ := 1 - nearProj Y

lemma farProj_eq : farProj Y = diagonal (fun j => 1 - nearInd Y j) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [farProj, nearProj]
  · simp [farProj, nearProj, Matrix.one_apply_ne h, diagonal_apply_ne _ h]

lemma near_mul_far : nearProj Y * farProj Y = 0 := by
  rw [farProj, Matrix.mul_sub, Matrix.mul_one, nearProj_mul_self, sub_self]

lemma far_mul_near : farProj Y * nearProj Y = 0 := by
  rw [farProj, Matrix.sub_mul, Matrix.one_mul, nearProj_mul_self, sub_self]

lemma near_add_far : nearProj Y + farProj Y = 1 := by
  simp [farProj]

lemma nearProj_herm : (nearProj Y)ᴴ = nearProj Y := isHermitian_diagonal _

lemma farProj_herm : (farProj Y)ᴴ = farProj Y := by
  rw [farProj_eq]; exact isHermitian_diagonal _

lemma isHermitian_compress {H S : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian) (hS : Sᴴ = S) :
    (S * H * S).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, hS, hH.eq, Matrix.mul_assoc]

lemma exp_mul_of_mul_eq_zero {A S : Matrix (Fin N) (Fin N) ℝ} (h : A * S = 0) :
    exp A * S = S := by
  ext i j
  have hpow : ∀ n : ℕ, A ^ (n + 1) * S = 0 := fun n => by
    rw [pow_succ, Matrix.mul_assoc, h, Matrix.mul_zero]
  have hs : HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (A ^ n * S) i j) ((exp A * S) i j) := by
    have := hasSum_sum (s := Finset.univ) fun l _ => (hasSum_exp_apply_real A i l).mul_right (S l j)
    rw [Matrix.mul_apply]
    convert this using 1
    funext n
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hs2 : HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (A ^ n * S) i j) (S i j) := by
    have : (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (A ^ n * S) i j) =
        fun n => if n = 0 then S i j else 0 := by
      funext n
      rcases n with _ | n
      · simp
      · simp [hpow n]
    rw [this]
    exact hasSum_ite_eq 0 _
  exact hs.unique hs2

lemma mul_exp_of_mul_eq_zero {A S : Matrix (Fin N) (Fin N) ℝ} (h : S * A = 0) :
    S * exp A = S := by
  ext i j
  have hpow : ∀ n : ℕ, S * A ^ (n + 1) = 0 := fun n => by
    rw [pow_succ', ← Matrix.mul_assoc, h, Matrix.zero_mul]
  have hs : HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (S * A ^ n) i j) ((S * exp A) i j) := by
    have := hasSum_sum (s := Finset.univ) fun l _ => (hasSum_exp_apply_real A l j).mul_left (S i l)
    rw [Matrix.mul_apply]
    convert this using 1
    funext n
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hs2 : HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (S * A ^ n) i j) (S i j) := by
    have : (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (S * A ^ n) i j) =
        fun n => if n = 0 then S i j else 0 := by
      funext n
      rcases n with _ | n
      · simp
      · simp [hpow n]
    rw [this]
    exact hasSum_ite_eq 0 _
  exact hs.unique hs2

/-- The trace of the exponential of the decoupled operator splits over the two blocks. -/
lemma trace_exp_block (H : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) :
    trace (exp (s • (nearProj Y * H * nearProj Y + farProj Y * H * farProj Y))) =
      trace (exp (s • (nearProj Y * H * nearProj Y)) * nearProj Y) +
        trace (exp (s • (farProj Y * H * farProj Y)) * farProj Y) := by
  set P := nearProj Y
  set Q := farProj Y
  have hPQ : P * Q = 0 := near_mul_far Y
  have hQP : Q * P = 0 := far_mul_near Y
  set A₁ := s • (P * H * P)
  set A₂ := s • (Q * H * Q)
  have h12 : A₁ * A₂ = 0 := by
    simp only [A₁, A₂, smul_mul_smul_comm]
    rw [show P * H * P * (Q * H * Q) = P * H * (P * Q) * H * Q by simp only [Matrix.mul_assoc],
      hPQ]
    simp
  have h21 : A₂ * A₁ = 0 := by
    simp only [A₁, A₂, smul_mul_smul_comm]
    rw [show Q * H * Q * (P * H * P) = Q * H * (Q * P) * H * P by simp only [Matrix.mul_assoc],
      hQP]
    simp
  have hcomm : Commute A₁ A₂ := by
    unfold Commute SemiconjBy
    rw [h12, h21]
  have h1Q : A₁ * Q = 0 := by
    simp only [A₁, smul_mul_assoc]
    rw [Matrix.mul_assoc, hPQ, Matrix.mul_zero, smul_zero]
  have hP2 : P * A₂ = 0 := by
    simp only [A₂, mul_smul_comm]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  rw [smul_add, Matrix.exp_add_of_commute _ _ hcomm]
  have hsplit : exp A₁ * exp A₂ = exp A₁ * P + Q * exp A₂ := by
    calc exp A₁ * exp A₂ = exp A₁ * (P + Q) * exp A₂ := by
          rw [near_add_far Y, Matrix.mul_one]
      _ = exp A₁ * (P * exp A₂) + (exp A₁ * Q) * exp A₂ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = exp A₁ * P + Q * exp A₂ := by
          rw [mul_exp_of_mul_eq_zero hP2, exp_mul_of_mul_eq_zero h1Q]
  rw [hsplit, trace_add, Matrix.trace_mul_comm Q]

/-- **The far block is small**: if `QHQ ≥ w Q` as quadratic forms, then
`Tr(e^{-tQHQ} Q) ≤ N e^{-tw}`. -/
lemma trace_far_block_le {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian) {w t : ℝ}
    (ht : 0 ≤ t)
    (hw : ∀ x : Fin N → ℝ, w * (x ⬝ᵥ (farProj Y *ᵥ x)) ≤
      x ⬝ᵥ ((farProj Y * H * farProj Y) *ᵥ x)) :
    trace (exp ((-t) • (farProj Y * H * farProj Y)) * farProj Y) ≤ N * Real.exp (-(t * w)) := by
  set P := nearProj Y
  set Q := farProj Y
  set M := (-t) • (Q * H * Q)
  have hM : M.IsHermitian := (isHermitian_compress hH (farProj_herm Y)).smul (IsSelfAdjoint.all _)
  have hM' : ((-(t * w)) • Q).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, farProj_herm Y, star_trivial]
  have hle : trace (exp M) ≤ Real.exp 0 * trace (exp ((-(t * w)) • Q)) := by
    refine trace_exp_le_of_quadForm hM hM' fun x => ?_
    rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have := hw x
    nlinarith
  rw [Real.exp_zero, one_mul] at hle
  have hMP : M * P = 0 := by
    simp only [M, smul_mul_assoc]
    rw [Matrix.mul_assoc, far_mul_near Y, Matrix.mul_zero, smul_zero]
  have hsplit : trace (exp M) = trace (exp M * Q) + trace P := by
    rw [← exp_mul_of_mul_eq_zero hMP, ← trace_add, ← Matrix.mul_add, add_comm,
      near_add_far Y, Matrix.mul_one]
  have hQd : (-(t * w)) • Q = diagonal fun j => -(t * w) * (1 - nearInd Y j) := by
    simp only [Q]
    rw [farProj_eq]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h]
  rw [hQd, Matrix.exp_diagonal, trace_diagonal] at hle
  have hPt : trace P = ∑ j, nearInd Y j := by
    simp [P, nearProj, trace_diagonal]
  have key : trace (exp M * Q) ≤ ∑ j : Fin N, (Real.exp (-(t * w) * (1 - nearInd Y j)) -
      nearInd Y j) := by
    rw [Finset.sum_sub_distrib, ← hPt]
    have : ∑ j : Fin N, (exp fun j => -(t * w) * (1 - nearInd Y j)) j =
        ∑ j : Fin N, Real.exp (-(t * w) * (1 - nearInd Y j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Real.exp_eq_exp_ℝ]
    rw [this] at hle
    linarith
  refine key.trans ?_
  calc ∑ j : Fin N, (Real.exp (-(t * w) * (1 - nearInd Y j)) - nearInd Y j)
      ≤ ∑ _j : Fin N, Real.exp (-(t * w)) := Finset.sum_le_sum fun j _ => by
        unfold nearInd
        split_ifs
        · simp
        · simp only [sub_self, mul_zero, Real.exp_zero]
          exact (Real.exp_pos _).le
    _ = N * Real.exp (-(t * w)) := by simp

/-- **The decoupling inequality**: with `P`, `Q` the near and far projectors,
`Tr e^{-tH} - dirichletTrace ≤ t Tr(-(PHQ + QHP) e^{-tH}) + N e^{-tw}` whenever `QHQ ≥ wQ`. -/
theorem decoupling_le {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian) {w t : ℝ}
    (ht : 0 ≤ t)
    (hw : ∀ x : Fin N → ℝ, w * (x ⬝ᵥ (farProj Y *ᵥ x)) ≤
      x ⬝ᵥ ((farProj Y * H * farProj Y) *ᵥ x)) :
    trace (exp ((-t) • H)) - dirichletTrace H Y t ≤
      t * trace ((-(nearProj Y * H * farProj Y + farProj Y * H * nearProj Y)) *
        exp ((-t) • H)) + N * Real.exp (-(t * w)) := by
  set P := nearProj Y
  set Q := farProj Y
  set H' := P * H * P + Q * H * Q
  have hH' : H'.IsHermitian :=
    (isHermitian_compress hH (nearProj_herm Y)).add (isHermitian_compress hH (farProj_herm Y))
  have hG := trace_exp_sub_le (hH.smul (IsSelfAdjoint.all (-t))) (hH'.smul (IsSelfAdjoint.all (-t)))
  have hQ : Q = 1 - P := rfl
  have hdiff : (-t) • H - (-t) • H' = t • (-(P * H * Q + Q * H * P)) := by
    rw [← smul_sub, show H - H' = P * H * Q + Q * H * P by
      simp only [H', hQ]; noncomm_ring]
    rw [smul_neg, neg_smul]
  rw [hdiff, smul_mul_assoc, trace_smul, smul_eq_mul, trace_exp_block Y H (-t)] at hG
  have hfar := trace_far_block_le Y hH ht hw
  unfold dirichletTrace
  linarith

end Blocks

/-! ### Positive supersolutions of the shifted operator (Combes–Thomas) -/

section Super

lemma mulVec_mono_of_nonneg {K : Matrix (Fin N) (Fin N) ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {u v : Fin N → ℝ} (h : ∀ i, u i ≤ v i) (i : Fin N) : (K *ᵥ u) i ≤ (K *ᵥ v) i := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hK i j)

lemma pow_mulVec_le_of_super {K : Matrix (Fin N) (Fin N) ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {ψ ψ' : Fin N → ℝ} (hψ' : ∀ i, 0 ≤ ψ' i) {lam lam' γ : ℝ} (hl : 0 ≤ lam) (hll : lam ≤ lam')
    (hγ : 0 ≤ γ) (h1 : ∀ i, (K *ᵥ ψ) i ≤ lam * ψ i + γ * ψ' i)
    (h2 : ∀ i, (K *ᵥ ψ') i ≤ lam' * ψ' i) :
    ∀ (n : ℕ) (i : Fin N), (K ^ n *ᵥ ψ) i ≤ lam ^ n * ψ i + γ * n * lam' ^ (n - 1) * ψ' i
  | 0, i => by simp
  | n + 1, i => by
    have ih := pow_mulVec_le_of_super hK hψ' hl hll hγ h1 h2 n
    have hl' : 0 ≤ lam' := hl.trans hll
    rw [pow_succ', ← mulVec_mulVec]
    have hlin : (K *ᵥ fun j => lam ^ n * ψ j + γ * n * lam' ^ (n - 1) * ψ' j) i =
        lam ^ n * (K *ᵥ ψ) i + γ * n * lam' ^ (n - 1) * (K *ᵥ ψ') i := by
      simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hpow : lam ^ n ≤ lam' ^ n := pow_le_pow_left₀ hl hll n
    have hn : (n : ℝ) * lam' ^ (n - 1) * lam' = n * lam' ^ n := by
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
    have hc : 0 ≤ γ * n * lam' ^ (n - 1) := by positivity
    calc (K *ᵥ (K ^ n *ᵥ ψ)) i
        ≤ (K *ᵥ fun j => lam ^ n * ψ j + γ * n * lam' ^ (n - 1) * ψ' j) i :=
          mulVec_mono_of_nonneg hK ih i
      _ = lam ^ n * (K *ᵥ ψ) i + γ * n * lam' ^ (n - 1) * (K *ᵥ ψ') i := hlin
      _ ≤ lam ^ n * (lam * ψ i + γ * ψ' i) + γ * n * lam' ^ (n - 1) * (lam' * ψ' i) :=
          add_le_add (mul_le_mul_of_nonneg_left (h1 i) (pow_nonneg hl n))
            (mul_le_mul_of_nonneg_left (h2 i) hc)
      _ ≤ lam ^ (n + 1) * ψ i + γ * ((n + 1 : ℕ) : ℝ) * lam' ^ (n + 1 - 1) * ψ' i := by
          rw [Nat.add_sub_cancel, pow_succ]
          push_cast
          have h3 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hγ (hψ' i))
          have h4 : γ * n * lam' ^ (n - 1) * (lam' * ψ' i) = γ * (n * lam' ^ n) * ψ' i := by
            rw [← hn]; ring
          rw [h4]
          nlinarith

lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * x ^ n) (Real.exp x) := by
  have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at this
  simpa [smul_eq_mul] using this

lemma hasSum_exp_deriv_real (t lam : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (t ^ n * (n * lam ^ (n - 1))))
      (t * Real.exp (t * lam)) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  convert (hasSum_exp_real (t * lam)).mul_left t using 1
  funext m
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **The supersolution bound**: for `K ≥ 0` entrywise and `ψ, ψ' ≥ 0` with
`Kψ ≤ λψ + γψ'`, `Kψ' ≤ λ'ψ'` (`0 ≤ λ ≤ λ'`, `γ ≥ 0`), `e^{tK}ψ ≤ e^{tλ}ψ + γ t e^{tλ'} ψ'`
for `t ≥ 0`. -/
theorem exp_mulVec_le_of_super {K : Matrix (Fin N) (Fin N) ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {ψ ψ' : Fin N → ℝ} (hψ' : ∀ i, 0 ≤ ψ' i) {lam lam' γ : ℝ} (hl : 0 ≤ lam)
    (hll : lam ≤ lam') (hγ : 0 ≤ γ) (h1 : ∀ i, (K *ᵥ ψ) i ≤ lam * ψ i + γ * ψ' i)
    (h2 : ∀ i, (K *ᵥ ψ') i ≤ lam' * ψ' i) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    (exp (t • K) *ᵥ ψ) i ≤ Real.exp (t * lam) * ψ i + γ * t * Real.exp (t * lam') * ψ' i := by
  have hs : HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * ((t • K) ^ n *ᵥ ψ) i)
      ((exp (t • K) *ᵥ ψ) i) := by
    have := hasSum_sum (s := Finset.univ) fun j _ =>
      (hasSum_exp_apply_real (t • K) i j).mul_right (ψ j)
    simp only [mulVec, dotProduct]
    convert this using 1
    funext n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hb : HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ *
      (t ^ n * (lam ^ n * ψ i + γ * n * lam' ^ (n - 1) * ψ' i)))
      (Real.exp (t * lam) * ψ i + γ * t * Real.exp (t * lam') * ψ' i) := by
    have e1 := (hasSum_exp_real (t * lam)).mul_right (ψ i)
    have e2 := ((hasSum_exp_deriv_real t lam').mul_left γ).mul_right (ψ' i)
    convert e1.add e2 using 1
    · funext n
      rw [mul_pow]
      ring
    · ring
  refine hasSum_le (fun n => ?_) hs hb
  rw [smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_mulVec_le_of_super hK hψ' hl hll hγ h1 h2 n i)
    (pow_nonneg ht n)

lemma exp_entry_mul_le {K : Matrix (Fin N) (Fin N) ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {ψ : Fin N → ℝ} (hψ : ∀ i, 0 ≤ ψ i) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    exp (t • K) i j * ψ j ≤ (exp (t • K) *ᵥ ψ) i := by
  have hE : ∀ a b, 0 ≤ exp (t • K) a b := exp_nonneg_entries fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg ht (hK a b)
  simp only [mulVec, dotProduct]
  exact Finset.single_le_sum (f := fun l => exp (t • K) i l * ψ l)
    (fun l _ => mul_nonneg (hE i l) (hψ l)) (Finset.mem_univ j)

end Super

/-! ### The conjugation cost on the chain -/

section Chain

open MellinAveraging.SAO

/-- **Hopping cost of a log-Lipschitz weight on the chain**: if `ψ ≥ 0` has local log-slopes
`s ∈ [-1, 1]` (`ψ_{k+1} ≤ e^{αs} ψ_k`, `ψ_{k-1} ≤ e^{-αs} ψ_k`), the bond weights are
nonnegative, nondecreasing, `≤ B_β`, with increments `≤ δ` and `β_0 ≤ δ`, then
`(tridiag(0, β) ψ)_k ≤ (β_k + β_{k-1} + ρ) ψ_k`, `ρ = B_β(e^α + e^{-α} - 2) + δ(e^α - 1)`. -/
theorem chain_hop_le (β : ℕ → ℝ) (hβ0 : ∀ j, 0 ≤ β j) {Bβ δ α : ℝ} (hα : 0 ≤ α)
    (hB : ∀ j < N, β j ≤ Bβ) (hmono : ∀ j, j + 1 < N → β j ≤ β (j + 1))
    (hδ : ∀ j, j + 1 < N → β (j + 1) - β j ≤ δ) (hδ0 : β 0 ≤ δ)
    (ψ : Fin N → ℝ) (hψ : ∀ i, 0 ≤ ψ i)
    (hloc : ∀ k : Fin N, ∃ s : ℝ, |s| ≤ 1 ∧ extZ ψ (k + 1) ≤ Real.exp (α * s) * ψ k ∧
      ((k : ℕ) ≠ 0 → extZ ψ (k - 1) ≤ Real.exp (-(α * s)) * ψ k)) (k : Fin N) :
    (tridiag 0 β *ᵥ ψ) k ≤ (β k + (if (k : ℕ) = 0 then 0 else β (k - 1)) +
      (Bβ * (Real.exp α + Real.exp (-α) - 2) + δ * (Real.exp α - 1))) * ψ k := by
  rw [tridiag_mulVec]
  obtain ⟨s, hs, hR, hL⟩ := hloc k
  have hαs : α * s ≤ α := by
    have := (le_abs_self s).trans hs
    nlinarith
  have hE1 : Real.exp (α * s) ≤ Real.exp α := Real.exp_le_exp.mpr hαs
  have hea : 0 ≤ Real.exp α - 1 := by
    have := Real.one_le_exp hα; linarith
  have hδnn : 0 ≤ δ := (hβ0 0).trans hδ0
  have hcosh : Real.exp (α * s) + Real.exp (-(α * s)) ≤ Real.exp α + Real.exp (-α) := by
    have h := Real.cosh_le_cosh.mpr (show |α * s| ≤ |α| by
      rw [abs_mul, abs_of_nonneg hα]; nlinarith [abs_nonneg s])
    rw [Real.cosh_eq, Real.cosh_eq] at h
    linarith
  have hcosh2 : 2 ≤ Real.exp (α * s) + Real.exp (-(α * s)) := by
    have h := Real.one_le_cosh (α * s)
    rw [Real.cosh_eq] at h
    linarith
  have hkN : (k : ℕ) < N := k.isLt
  have hBnn : 0 ≤ Bβ := (hβ0 0).trans (hB 0 (by omega))
  have hρ1 : 0 ≤ Bβ * (Real.exp α + Real.exp (-α) - 2) :=
    mul_nonneg hBnn (by linarith)
  have hψk := hψ k
  have hRk : β k * extZ ψ (k + 1) ≤ β k * (Real.exp (α * s) * ψ k) :=
    mul_le_mul_of_nonneg_left hR (hβ0 _)
  by_cases hk0 : (k : ℕ) = 0
  · rw [ite_eq_left hk0, ite_eq_left hk0, add_zero, add_zero]
    have hb0 : β k ≤ δ := by rw [hk0]; exact hδ0
    have : β k * (Real.exp (α * s) - 1) ≤ δ * (Real.exp α - 1) := by
      rcases le_total 0 (Real.exp (α * s) - 1) with h | h
      · exact mul_le_mul hb0 (by linarith) h hδnn
      · nlinarith [hβ0 k]
    nlinarith
  · rw [ite_eq_right hk0, ite_eq_right hk0]
    have hk1 : (k : ℕ) - 1 + 1 = k := by omega
    have hmono' : β ((k : ℕ) - 1) ≤ β k := by
      have := hmono ((k : ℕ) - 1) (by omega); rwa [hk1] at this
    have hδ' : β k - β ((k : ℕ) - 1) ≤ δ := by
      have := hδ ((k : ℕ) - 1) (by omega); rwa [hk1] at this
    have hBk : β ((k : ℕ) - 1) ≤ Bβ := hB _ (by omega)
    have hLk : β ((k : ℕ) - 1) * extZ ψ (k - 1) ≤
        β ((k : ℕ) - 1) * (Real.exp (-(α * s)) * ψ k) :=
      mul_le_mul_of_nonneg_left (hL hk0) (hβ0 _)
    set d := β k - β ((k : ℕ) - 1)
    have hd0 : 0 ≤ d := by simp only [d]; linarith
    have hsum1 : β ((k : ℕ) - 1) * (Real.exp (α * s) + Real.exp (-(α * s)) - 2) ≤
        Bβ * (Real.exp α + Real.exp (-α) - 2) :=
      mul_le_mul hBk (by linarith) (by linarith) hBnn
    have hsum2 : d * (Real.exp (α * s) - 1) ≤ δ * (Real.exp α - 1) := by
      rcases le_total 0 (Real.exp (α * s) - 1) with h | h
      · exact mul_le_mul hδ' (by linarith) h hδnn
      · nlinarith
    have key : β k * Real.exp (α * s) + β ((k : ℕ) - 1) * Real.exp (-(α * s)) ≤
        β k + β ((k : ℕ) - 1) +
          (Bβ * (Real.exp α + Real.exp (-α) - 2) + δ * (Real.exp α - 1)) := by
      have : β k = β ((k : ℕ) - 1) + d := by simp only [d]; ring
      rw [this]
      nlinarith
    have := mul_le_mul_of_nonneg_right key hψk
    nlinarith

/-- A weight `ψ_k = e^{α φ(k)}` with local slopes in `[-1, 1]` satisfies the local condition of
`chain_hop_le`. -/
lemma loc_of_phi {α : ℝ} (hα : 0 ≤ α) (φ : ℕ → ℝ)
    (hφ : ∀ k : ℕ, ∃ s : ℝ, |s| ≤ 1 ∧ φ (k + 1) - φ k ≤ s ∧ (k ≠ 0 → φ (k - 1) - φ k ≤ -s))
    (k : Fin N) :
    ∃ s : ℝ, |s| ≤ 1 ∧ extZ (fun i : Fin N => Real.exp (α * φ i)) (k + 1) ≤
        Real.exp (α * s) * Real.exp (α * φ k) ∧
      ((k : ℕ) ≠ 0 → extZ (fun i : Fin N => Real.exp (α * φ i)) (k - 1) ≤
        Real.exp (-(α * s)) * Real.exp (α * φ k)) := by
  obtain ⟨s, hs, h1, h2⟩ := hφ k
  refine ⟨s, hs, ?_, fun hk => ?_⟩
  · unfold extZ
    split_ifs with h
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    · positivity
  · unfold extZ
    split_ifs with h
    · rw [← Real.exp_add]
      have := h2 hk
      exact Real.exp_le_exp.mpr (by nlinarith)
    · positivity

/-- The weight peaked at `k₀`: `φ(k) = -|k - k₀|`. -/
lemma peak_slopes (k₀ : ℕ) (k : ℕ) :
    ∃ s : ℝ, |s| ≤ 1 ∧ (-|((k + 1 : ℕ) : ℝ) - k₀|) - (-|(k : ℝ) - k₀|) ≤ s ∧
      (k ≠ 0 → (-|((k - 1 : ℕ) : ℝ) - k₀|) - (-|(k : ℝ) - k₀|) ≤ -s) := by
  rcases lt_trichotomy k k₀ with h | h | h
  · refine ⟨1, by norm_num, ?_, fun hk => ?_⟩
    · have : ((k + 1 : ℕ) : ℝ) ≤ k₀ := by exact_mod_cast h
      push_cast at this ⊢
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have : (k : ℝ) < k₀ := by exact_mod_cast h
      rw [hk1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · subst h
    refine ⟨0, by norm_num, ?_, fun hk => ?_⟩
    · push_cast
      simp
    · have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hk1]
      simp
  · refine ⟨-1, by norm_num, ?_, fun hk => ?_⟩
    · have : (k₀ : ℝ) < k := by exact_mod_cast h
      push_cast
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [hk1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- The plateau weight, flat on `k ≥ k₁`: `φ(k) = -max(0, k₁ - k)`. -/
lemma plateau_slopes (k₁ : ℕ) (k : ℕ) :
    ∃ s : ℝ, |s| ≤ 1 ∧ (-max 0 ((k₁ : ℝ) - ((k + 1 : ℕ) : ℝ))) - (-max 0 ((k₁ : ℝ) - k)) ≤ s ∧
      (k ≠ 0 → (-max 0 ((k₁ : ℝ) - ((k - 1 : ℕ) : ℝ))) - (-max 0 ((k₁ : ℝ) - k)) ≤ -s) := by
  rcases lt_or_ge k k₁ with h | h
  · refine ⟨1, by norm_num, ?_, fun hk => ?_⟩
    · have : ((k + 1 : ℕ) : ℝ) ≤ k₁ := by exact_mod_cast h
      push_cast at this ⊢
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
    · have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have : (k : ℝ) < k₁ := by exact_mod_cast h
      rw [hk1, max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
  · refine ⟨0, by norm_num, ?_, fun _ => ?_⟩
    · have : (k₁ : ℝ) ≤ k := by exact_mod_cast h
      push_cast
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      norm_num
    · have : (k₁ : ℝ) ≤ k := by exact_mod_cast h
      have e : max 0 ((k₁ : ℝ) - k) = 0 := max_eq_left (by linarith)
      rw [e]
      have := le_max_left (0 : ℝ) ((k₁ : ℝ) - ((k - 1 : ℕ) : ℝ))
      linarith

end Chain

/-! ### The paper's free edge operator -/

section Paper

open MellinAveraging.SAO

/-- The far set `Y = {j < J}` (sites deeper than the cut `J`). -/
def cutSet (L J : ℕ) : Finset (Fin L) := Finset.univ.filter fun j => (j : ℕ) < J

/-- The conjugation cost `ρ = L^{1/6}√L (e^α + e^{-α} - 2) + L^{1/6}(e^α - 1)`. -/
noncomputable def paperRho (L : ℕ) (α : ℝ) : ℝ :=
  (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) * (Real.exp α + Real.exp (-α) - 2) +
    (L : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp α - 1)

variable (L : ℕ)

lemma paperBond_nonneg (j : ℕ) : 0 ≤ paperBond L j := by
  unfold paperBond paperHop; positivity

lemma paperBond_le (j : ℕ) (hj : j < L) :
    paperBond L j ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) := by
  unfold paperBond paperHop
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
  linarith

lemma paperBond_mono (j : ℕ) : paperBond L j ≤ paperBond L (j + 1) := by
  unfold paperBond paperHop
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  push_cast; linarith

lemma paperBond_succ_sub_le (j : ℕ) :
    paperBond L (j + 1) - paperBond L j ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by
  unfold paperBond paperHop
  have hc : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  have h1 : √((((j + 1 : ℕ) : ℝ)) + 1) ≤ √((j : ℝ) + 1) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)
    have := Real.sqrt_nonneg ((j : ℝ) + 1)
    push_cast
    nlinarith
  nlinarith

lemma paperBond_zero : paperBond L 0 = (L : ℝ) ^ ((1 : ℝ) / 6) := by
  simp [paperBond, paperHop]

lemma paperPot_le_diag (i : Fin L) :
    paperPot L i ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ)) := by
  unfold paperPot
  have h1 := paperBond_nonneg L i
  have h2 : 0 ≤ (if (i : ℕ) = 0 then 0 else paperBond L ((i : ℕ) - 1)) := by
    split_ifs
    · exact le_rfl
    · exact paperBond_nonneg L _
  linarith

lemma tridiag_paperBond_nonneg (i j : Fin L) : 0 ≤ tridiag (0 : Fin L → ℝ) (paperBond L) i j := by
  rw [tridiag_zero_apply]
  unfold hopStep
  split_ifs
  · exact paperBond_nonneg L _
  · exact paperBond_nonneg L _
  · exact le_rfl

lemma paperEdgeOp_smul (t : ℝ) :
    (-t) • paperEdgeOp L = (-(t * ((L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ))))) •
      (1 : Matrix (Fin L) (Fin L) ℝ) + t • tridiag 0 (paperBond L) := by
  unfold paperEdgeOp
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Entries of `PHQ` across the cut: only the bond `(J, J-1)` survives. -/
lemma paper_PHQ_apply (J : ℕ) (i j : Fin L) :
    (nearProj (cutSet L J) * paperEdgeOp L * farProj (cutSet L J)) i j =
      if (i : ℕ) = J ∧ (j : ℕ) + 1 = J then -paperBond L (J - 1) else 0 := by
  rw [farProj_eq]
  simp only [nearProj, diagonal_mul, mul_diagonal]
  have hmem : ∀ k : Fin L, k ∈ cutSet L J ↔ (k : ℕ) < J := fun k => by simp [cutSet]
  unfold nearInd
  by_cases hi : (i : ℕ) < J
  · have : ¬((i : ℕ) = J ∧ (j : ℕ) + 1 = J) := fun h => by omega
    simp [(hmem i).mpr hi, this]
  · by_cases hj : (j : ℕ) < J
    · have hij : i ≠ j := fun h => by subst h; exact hi hj
      have hval : paperEdgeOp L i j = -hopStep (paperBond L) i j := by
        unfold paperEdgeOp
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

end Paper

section PaperMain

open MellinAveraging.SAO

variable (L : ℕ)

lemma trace_flux_eq (J : ℕ) (hJ : 1 ≤ J) (hJL : J < L) (E : Matrix (Fin L) (Fin L) ℝ) :
    trace ((nearProj (cutSet L J) * paperEdgeOp L * farProj (cutSet L J)) * E) =
      -paperBond L (J - 1) * E ⟨J - 1, by omega⟩ ⟨J, hJL⟩ := by
  have key : ∀ X : Matrix (Fin L) (Fin L) ℝ, trace (X * E) = ∑ i, ∑ j, X i j * E j i :=
    fun X => by simp [Matrix.trace, Matrix.mul_apply]
  rw [key]
  simp only [paper_PHQ_apply]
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

lemma exp_paper_symm (t : ℝ) (i j : Fin L) :
    exp ((-t) • paperEdgeOp L) i j = exp ((-t) • paperEdgeOp L) j i := by
  have hT : ((-t) • paperEdgeOp L)ᵀ = (-t) • paperEdgeOp L := by
    rw [transpose_smul]
    have := (paperEdgeOp_isHermitian L).eq
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rw [this]
  have := Matrix.exp_transpose ((-t) • paperEdgeOp L)
  rw [hT] at this
  have h2 := congrFun (congrFun this i) j
  rw [transpose_apply] at h2
  exact h2

/-- **Dirichlet decoupling of the free edge operator.** With the cut at `J` (far sites
`Y = {j < J}`), a low-potential threshold `J₁ ≥ J`, `w_Y ≤ W` on `Y`, `0 ≤ w₀ ≤ W` below `J₁`,
`t, α ≥ 0` and `ρ = paperRho L α`:
`Tr e^{-tH₀} - Tr_{Yᶜ} e^{-tH₀|_{Yᶜ}} ≤ L e^{-t w_Y} +
  2 t β_{J-1} (e^{-t(w₀-ρ)} e^{-α} + w₀ t e^{tρ} e^{-α(2(J₁-J)+1)})`. -/
theorem paper_decoupling_le (J J₁ : ℕ) (hJ : 1 ≤ J) (hJL : J < L) (hJJ : J ≤ J₁)
    {t α w₀ wY : ℝ} (ht : 0 ≤ t) (hα : 0 ≤ α) (hw₀ : 0 ≤ w₀)
    (hw₀W : ∀ k : Fin L, (k : ℕ) < J₁ → w₀ ≤ paperPot L k)
    (hwY : ∀ k : Fin L, (k : ℕ) < J → wY ≤ paperPot L k) :
    trace (exp ((-t) • paperEdgeOp L)) - dirichletTrace (paperEdgeOp L) (cutSet L J) t ≤
      L * Real.exp (-(t * wY)) + 2 * t * paperBond L (J - 1) *
        (Real.exp (-(t * (w₀ - paperRho L α))) * Real.exp (-α) +
          w₀ * t * Real.exp (t * paperRho L α) *
            Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1)))) := by
  set H := paperEdgeOp L
  set Y := cutSet L J
  set c₀ := (L : ℝ) ^ ((1 : ℝ) / 6) * (2 * √(L : ℝ)) with hc₀
  set β := paperBond L
  set K := tridiag (0 : Fin L → ℝ) β
  set ρ := paperRho L α
  set E := exp ((-t) • H)
  have hK : ∀ i j, 0 ≤ K i j := tridiag_paperBond_nonneg L
  -- the far-block bound
  have hwQ : ∀ x : Fin L → ℝ, wY * (x ⬝ᵥ (farProj Y *ᵥ x)) ≤
      x ⬝ᵥ ((farProj Y * H * farProj Y) *ᵥ x) := by
    intro x
    have hQT : (farProj Y)ᵀ = farProj Y := by
      rw [farProj_eq, diagonal_transpose]
    have hquad : x ⬝ᵥ ((farProj Y * H * farProj Y) *ᵥ x) =
        (farProj Y *ᵥ x) ⬝ᵥ (H *ᵥ (farProj Y *ᵥ x)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hQT]
    rw [hquad, paperEdgeOp_quadForm]
    have hD : 0 ≤ dirichletForm (paperBond L) (farProj Y *ᵥ x) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (paperBond_nonneg L j) (sq_nonneg _)
    have hQx : ∀ j, (farProj Y *ᵥ x) j = (1 - nearInd Y j) * x j := fun j => by
      rw [farProj_eq, mulVec_diagonal]
    have hlhs : x ⬝ᵥ (farProj Y *ᵥ x) = ∑ j, (1 - nearInd Y j) * x j ^ 2 := by
      simp only [dotProduct, hQx]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hlhs, Finset.mul_sum]
    have : ∑ j, wY * ((1 - nearInd Y j) * x j ^ 2) ≤
        ∑ j, paperPot L j * (farProj Y *ᵥ x) j ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hQx]
      unfold nearInd
      by_cases hj : j ∈ Y
      · have hjJ : (j : ℕ) < J := by simpa [Y, cutSet] using hj
        simp only [hj, ↓reduceIte, sub_zero, one_mul]
        exact mul_le_mul_of_nonneg_right (hwY j hjJ) (sq_nonneg _)
      · simp [hj]
    linarith
  have hdec := decoupling_le Y (paperEdgeOp_isHermitian L) ht hwQ
  -- the flux term
  have hflux : trace ((-(nearProj Y * H * farProj Y + farProj Y * H * nearProj Y)) * E) =
      2 * β (J - 1) * E ⟨J, hJL⟩ ⟨J - 1, by omega⟩ := by
    have h1 := trace_flux_eq L J hJ hJL E
    have h2 : trace ((farProj Y * H * nearProj Y) * E) =
        trace ((nearProj Y * H * farProj Y) * E) := by
      rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul]
      have hPT : (nearProj Y)ᵀ = nearProj Y := diagonal_transpose _
      have hQT : (farProj Y)ᵀ = farProj Y := by rw [farProj_eq, diagonal_transpose]
      have hHT : Hᵀ = H := by
        have := (paperEdgeOp_isHermitian L).eq
        rwa [conjTranspose_eq_transpose_of_trivial] at this
      have hET : Eᵀ = E := by
        ext i j
        exact exp_paper_symm L t j i
      rw [hPT, hQT, hHT, hET, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hEs : E ⟨J - 1, by omega⟩ ⟨J, hJL⟩ = E ⟨J, hJL⟩ ⟨J - 1, by omega⟩ :=
      exp_paper_symm L t _ _
    rw [Matrix.neg_mul, trace_neg, Matrix.add_mul, trace_add, h2, h1, hEs]
    ring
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
  rw [hflux] at hdec
  have hβ0 : 0 ≤ β (J - 1) := paperBond_nonneg L _
  have := mul_le_mul_of_nonneg_left hEbound (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht) hβ0)
  nlinarith

end PaperMain

/-! ### Airy units and the far-word weight for the paper's operator -/

section Corollaries

open MellinAveraging.SAO

variable (L : ℕ)

/-- The confining potential grows at least like the depth: `W_k ≥ (L - 1 - k) L^{-1/3}`. -/
lemma paperPot_ge_depth (k : Fin L) :
    ((L : ℝ) - 1 - k) * (L : ℝ) ^ (-(1 : ℝ) / 3) ≤ paperPot L k := by
  have hk := k.isLt
  have hL : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  set ℓ := (L : ℝ) ^ ((1 : ℝ) / 6) with hℓdef
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hL _
  have hk1 : ((k : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast hk
  have hW : 2 * ℓ * (√(L : ℝ) - √(((k : ℕ) : ℝ) + 1)) ≤ paperPot L k := by
    unfold paperPot paperBond paperHop
    split_ifs with h0
    · nlinarith [Real.sqrt_nonneg ((((k : ℕ) : ℝ)) + 1)]
    · have : √((((k : ℕ) - 1 : ℕ) : ℝ) + 1) ≤ √(((k : ℕ) : ℝ) + 1) := by
        refine Real.sqrt_le_sqrt ?_
        have : (k : ℕ) - 1 + 1 ≤ (k : ℕ) + 1 := by omega
        exact_mod_cast this
      nlinarith
  have hsqrtL : 0 < √(L : ℝ) := Real.sqrt_pos.mpr hL
  have hdiff : ((L : ℝ) - 1 - k) / (2 * √(L : ℝ)) ≤ √(L : ℝ) - √(((k : ℕ) : ℝ) + 1) := by
    rw [div_le_iff₀ (by positivity)]
    have e1 := Real.sq_sqrt hL.le
    have e2 := Real.sq_sqrt (show (0 : ℝ) ≤ ((k : ℕ) : ℝ) + 1 by positivity)
    nlinarith [sq_nonneg (√(L : ℝ) - √(((k : ℕ) : ℝ) + 1))]
  have hpow : (L : ℝ) ^ (-(1 : ℝ) / 3) = 2 * ℓ / (2 * √(L : ℝ)) := by
    rw [hℓdef, Real.sqrt_eq_rpow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
      ← Real.rpow_sub hL]
    norm_num
  rw [hpow]
  calc ((L : ℝ) - 1 - k) * (2 * ℓ / (2 * √(L : ℝ)))
      = 2 * ℓ * (((L : ℝ) - 1 - k) / (2 * √(L : ℝ))) := by ring
    _ ≤ 2 * ℓ * (√(L : ℝ) - √(((k : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ ≤ paperPot L k := hW

lemma exp_le_one_add_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) : Real.exp y ≤ 1 + 2 * y := by
  have h1 := Real.add_one_le_exp (-y)
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos y
  nlinarith

/-- With `α = L^{-1/3}` the conjugation cost is `ρ ≤ 5` (`O(α² · hopping)` with hopping
`≤ L^{2/3}`). -/
lemma paperRho_le (hL : 1 ≤ L) : paperRho L ((L : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 5 := by
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set α := (L : ℝ) ^ (-(1 : ℝ) / 3) with hαdef
  have hα0 : 0 < α := Real.rpow_pos_of_pos hL0 _
  have hα1 : α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hcosh : Real.exp α + Real.exp (-α) - 2 ≤ 2 * α ^ 2 := by
    have h1 := Real.cosh_le_exp_half_sq α
    have h2 := exp_le_one_add_two_mul (y := α ^ 2 / 2) (by positivity) (by nlinarith)
    rw [Real.cosh_eq] at h1
    linarith
  have hexp : Real.exp α - 1 ≤ 3 * α := by
    have h1 := Real.add_one_le_exp (-α)
    have h2 : Real.exp α * Real.exp (-α) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp α ≤ 3 :=
      (Real.exp_le_exp.mpr hα1).trans (Real.exp_one_lt_three.le)
    nlinarith [Real.exp_pos α]
  have hk1 : (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) * α ^ 2 = 1 := by
    rw [hαdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le,
      ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    norm_num
  have hk2 : (L : ℝ) ^ ((1 : ℝ) / 6) * α ≤ 1 := by
    rw [hαdef, ← Real.rpow_add hL0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hc1 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) := by positivity
  have hc2 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  unfold paperRho
  calc (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) * (Real.exp α + Real.exp (-α) - 2) +
        (L : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp α - 1)
      ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) * (2 * α ^ 2) +
          (L : ℝ) ^ ((1 : ℝ) / 6) * (3 * α) :=
        add_le_add (mul_le_mul_of_nonneg_left hcosh hc1) (mul_le_mul_of_nonneg_left hexp hc2)
    _ = 2 * ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) * α ^ 2) +
          3 * ((L : ℝ) ^ ((1 : ℝ) / 6) * α) := by ring
    _ ≤ 5 := by rw [hk1]; linarith

/-- **Dirichlet decoupling in Airy units.** Cut at `J` (depth `X = (L - J) L^{-1/3}`),
low-potential threshold `J₁ ∈ [J, L]` (depth `X₁ = (L - J₁) L^{-1/3}`), `α = L^{-1/3}`:
`Tr e^{-tH₀} - Tr_{Yᶜ} e^{-tH₀|_{Yᶜ}} ≤ L e^{-tX} +
  2t L^{1/6}√L (e^{-t(X₁ - 5)} e^{-α} + X₁ t e^{5t} e^{-α(2(J₁ - J) + 1)})`,
where `α(J₁ - J) = X - X₁`. -/
theorem paper_decoupling_airy (J J₁ : ℕ) (hJ : 1 ≤ J) (hJL : J < L) (hJJ : J ≤ J₁)
    (hJ₁ : J₁ ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    trace (exp ((-t) • paperEdgeOp L)) - dirichletTrace (paperEdgeOp L) (cutSet L J) t ≤
      L * Real.exp (-(t * (((L : ℝ) - J) * (L : ℝ) ^ (-(1 : ℝ) / 3)))) +
        2 * t * ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ)) *
          (Real.exp (-(t * (((L : ℝ) - J₁) * (L : ℝ) ^ (-(1 : ℝ) / 3) - 5))) *
              Real.exp (-((L : ℝ) ^ (-(1 : ℝ) / 3))) +
            ((L : ℝ) - J₁) * (L : ℝ) ^ (-(1 : ℝ) / 3) * t * Real.exp (t * 5) *
              Real.exp (-((L : ℝ) ^ (-(1 : ℝ) / 3) * (2 * ((J₁ : ℝ) - J) + 1)))) := by
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  set α := (L : ℝ) ^ (-(1 : ℝ) / 3) with hαdef
  have hα0 : 0 ≤ α := (Real.rpow_pos_of_pos hL0 _).le
  set w₀ := ((L : ℝ) - J₁) * α
  set wY := ((L : ℝ) - J) * α
  have hJ₁' : (J₁ : ℝ) ≤ L := by exact_mod_cast hJ₁
  have hw₀ : 0 ≤ w₀ := mul_nonneg (by linarith) hα0
  have hw₀W : ∀ k : Fin L, (k : ℕ) < J₁ → w₀ ≤ paperPot L k := by
    intro k hk
    refine le_trans ?_ (paperPot_ge_depth L k)
    have : (k : ℝ) + 1 ≤ J₁ := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_right (by linarith) hα0
  have hwY : ∀ k : Fin L, (k : ℕ) < J → wY ≤ paperPot L k := by
    intro k hk
    refine le_trans ?_ (paperPot_ge_depth L k)
    have : (k : ℝ) + 1 ≤ J := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_right (by linarith) hα0
  have hmain := paper_decoupling_le L J J₁ hJ hJL hJJ ht hα0 hw₀ hw₀W hwY
  have hρ : paperRho L α ≤ 5 := paperRho_le L hL1
  have hρ0 : 0 ≤ paperRho L α := by
    have h1 : 0 ≤ Real.exp α + Real.exp (-α) - 2 := by
      have := Real.one_le_cosh α
      rw [Real.cosh_eq] at this
      linarith
    have h2 : 0 ≤ Real.exp α - 1 := by have := Real.one_le_exp hα0; linarith
    unfold paperRho
    positivity
  have hβ : paperBond L (J - 1) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) :=
    paperBond_le L _ (by omega)
  have hβ0 := paperBond_nonneg L (J - 1)
  have e1 : Real.exp (-(t * (w₀ - paperRho L α))) ≤ Real.exp (-(t * (w₀ - 5))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : Real.exp (t * paperRho L α) ≤ Real.exp (t * 5) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hinner : Real.exp (-(t * (w₀ - paperRho L α))) * Real.exp (-α) +
        w₀ * t * Real.exp (t * paperRho L α) * Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1))) ≤
      Real.exp (-(t * (w₀ - 5))) * Real.exp (-α) +
        w₀ * t * Real.exp (t * 5) * Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1))) := by
    have := Real.exp_pos (-α)
    have := Real.exp_pos (-(α * (2 * ((J₁ : ℝ) - J) + 1)))
    have hwt : 0 ≤ w₀ * t := mul_nonneg hw₀ ht
    gcongr
  have hinner0 : 0 ≤ Real.exp (-(t * (w₀ - 5))) * Real.exp (-α) +
      w₀ * t * Real.exp (t * 5) * Real.exp (-(α * (2 * ((J₁ : ℝ) - J) + 1))) := by
    have hwt : 0 ≤ w₀ * t := mul_nonneg hw₀ ht
    positivity
  refine hmain.trans ?_
  have h2t : 0 ≤ 2 * t := by linarith
  have := mul_le_mul (mul_le_mul_of_nonneg_left hβ h2t) hinner
    (by positivity) (mul_nonneg h2t (by positivity))
  linarith

lemma trace_exp_paper_pos (hL : 0 < L) (t : ℝ) : 0 < trace (exp ((-t) • paperEdgeOp L)) := by
  rw [trace_exp_eq_sum_eigenvalues ((paperEdgeOp_isHermitian L).smul (IsSelfAdjoint.all _))]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hL⟩, Finset.mem_univ _⟩

lemma trace_exp_paper_le (t : ℝ) (ht : 0 ≤ t) : trace (exp ((-t) • paperEdgeOp L)) ≤ L := by
  have hM := (paperEdgeOp_isHermitian L).smul (IsSelfAdjoint.all (-t))
  have h0 : (0 : Matrix (Fin L) (Fin L) ℝ).IsHermitian := isHermitian_zero
  have := trace_exp_le_of_quadForm (C := 0) hM h0 fun x => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, paperEdgeOp_quadForm]
    have hD : 0 ≤ dirichletForm (paperBond L) x :=
      Finset.sum_nonneg fun j _ => mul_nonneg (paperBond_nonneg L j) (sq_nonneg _)
    have hW : 0 ≤ ∑ i, paperPot L i * x i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (paperPot_nonneg L i) (sq_nonneg _)
    simp only [Matrix.zero_mulVec, dotProduct_zero, zero_mul, add_zero]
    nlinarith
  simpa using this

/-- **Far words of the thermal product for the paper's operator** (input I3 with an absolute
bound): if the Dirichlet decoupling of each boundary is at most `D_a`, the words of `𝔷_k` with a
slot in the far set `{j < J}` carry `ℓ¹` weight at most `n (Σ_a t_a)^k/k! · L^{n-1} Σ_a D_a`. -/
theorem isSitePoly_thermalZ_paper_far {n : ℕ} (hL : 0 < L) (J : ℕ) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) (D : Fin n → ℝ) (hD0 : ∀ a, 0 ≤ D a)
    (hD : ∀ a, trace (exp ((-(t a)) • paperEdgeOp L)) -
      dirichletTrace (paperEdgeOp L) (cutSet L J) (t a) ≤ D a) (k : ℕ) :
    IsSitePoly (cutSet L J) (fun V => PrimeNoise.taylorCoeff (thermalZ (paperEdgeOp L) V t) k) k
      ((∑ a, t a) ^ k / k.factorial * ∏ a, trace (exp ((-(t a)) • paperEdgeOp L)))
      (n * ((∑ a, t a) ^ k / k.factorial) * ((L : ℝ) ^ (n - 1) * ∑ a, D a)) := by
  set T : Fin n → ℝ := fun a => trace (exp ((-(t a)) • paperEdgeOp L))
  have hT : ∀ a, 0 < T a := fun a => trace_exp_paper_pos L hL (t a)
  have hTL : ∀ a, T a ≤ L := fun a => trace_exp_paper_le L (t a) (ht a)
  set ε := ∑ a, D a / T a
  have hloc : ∀ a, T a - dirichletTrace (paperEdgeOp L) (cutSet L J) (t a) ≤ ε * T a := by
    intro a
    have h1 : D a / T a ≤ ε := Finset.single_le_sum (f := fun a => D a / T a)
      (fun b _ => div_nonneg (hD0 b) (hT b).le) (Finset.mem_univ a)
    have h2 : D a = D a / T a * T a := (div_mul_cancel₀ _ (hT a).ne').symm
    have := mul_le_mul_of_nonneg_right h1 (hT a).le
    linarith [hD a]
  have h := isSitePoly_thermalZ_local (Y := cutSet L J) (paperEdgeOp_offdiag L hL) t ht hloc k
  refine h.mono le_rfl ?_
  -- `ε Π T = Σ_a D_a Π_{b ≠ a} T_b ≤ L^{n-1} Σ_a D_a`
  have hprod : ε * ∏ a, T a ≤ (L : ℝ) ^ (n - 1) * ∑ a, D a := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ T (Finset.mem_univ a)]
    have hpe : ∏ b ∈ Finset.univ.erase a, T b ≤ (L : ℝ) ^ (n - 1) := by
      calc ∏ b ∈ Finset.univ.erase a, T b ≤ ∏ _b ∈ Finset.univ.erase a, (L : ℝ) :=
            Finset.prod_le_prod₀ (fun b _ => (hT b).le) fun b _ => hTL b
        _ = (L : ℝ) ^ (n - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
              Finset.card_univ, Fintype.card_fin]
    have hTa := hT a
    calc D a / T a * (T a * ∏ b ∈ Finset.univ.erase a, T b)
        = D a * ∏ b ∈ Finset.univ.erase a, T b := by field_simp
      _ ≤ D a * (L : ℝ) ^ (n - 1) := mul_le_mul_of_nonneg_left hpe (hD0 a)
      _ = (L : ℝ) ^ (n - 1) * D a := by ring
  have hS : 0 ≤ (∑ a, t a) ^ k / k.factorial := by
    have : 0 ≤ ∑ a, t a := Finset.sum_nonneg fun a _ => ht a
    positivity
  calc (n : ℝ) * ε * ((∑ a, t a) ^ k / k.factorial * ∏ a, T a)
      = n * ((∑ a, t a) ^ k / k.factorial) * (ε * ∏ a, T a) := by ring
    _ ≤ n * ((∑ a, t a) ^ k / k.factorial) * ((L : ℝ) ^ (n - 1) * ∑ a, D a) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)

lemma sum_pow_div_factorial_le (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), x ^ k / k.factorial ≤ (1 + x) ^ m := by
  rw [show (1 : ℝ) + x = x + 1 by ring, add_pow]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : (1 : ℝ) ≤ m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [one_pow, mul_one, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx k)
  exact (inv_le_one_of_one_le₀ hf).trans hc

/-- **Edge localization of the truncated thermal product** for the paper's operator: two site
potentials that agree on the near sites `{j ≥ J}` and are bounded by `M` give truncations
`Σ_{k≤m} 𝔷_k` within `2 n L^{n-1} (Σ_a D_a) (1 + M Σ_a t_a)^m`, where `D_a` bounds the
Dirichlet decoupling of boundary `a` (e.g. by `paper_decoupling_airy`). -/
theorem paper_localization {n : ℕ} (hL : 0 < L) (J : ℕ) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a)
    (D : Fin n → ℝ) (hD0 : ∀ a, 0 ≤ D a)
    (hD : ∀ a, trace (exp ((-(t a)) • paperEdgeOp L)) -
      dirichletTrace (paperEdgeOp L) (cutSet L J) (t a) ≤ D a)
    (V V' : Fin L → ℝ) (hVV : ∀ j, j ∉ cutSet L J → V j = V' j) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j, |V j| ≤ M) (hM' : ∀ j, |V' j| ≤ M) (m : ℕ) :
    ‖∑ k ∈ Finset.range (m + 1), PrimeNoise.taylorCoeff (thermalZ (paperEdgeOp L) V t) k -
        ∑ k ∈ Finset.range (m + 1), PrimeNoise.taylorCoeff (thermalZ (paperEdgeOp L) V' t) k‖ ≤
      2 * n * ((L : ℝ) ^ (n - 1) * ∑ a, D a) * (1 + M * ∑ a, t a) ^ m := by
  set S := ∑ a, t a
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ => ht a
  set C := (L : ℝ) ^ (n - 1) * ∑ a, D a
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => hD0 a)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hk : ∀ k ∈ Finset.range (m + 1),
      ‖PrimeNoise.taylorCoeff (thermalZ (paperEdgeOp L) V t) k -
        PrimeNoise.taylorCoeff (thermalZ (paperEdgeOp L) V' t) k‖ ≤
      2 * n * C * ((M * S) ^ k / k.factorial) := by
    intro k _
    have h := (isSitePoly_thermalZ_paper_far L hL J t ht D hD0 hD k).norm_sub_le_of_eqOn V V'
      hVV hM0 hM hM'
    refine h.trans (le_of_eq ?_)
    rw [mul_pow]
    ring
  refine (Finset.sum_le_sum hk).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le _ (mul_nonneg hM0 hS) m)
    (by positivity)

end Corollaries

end MellinAveraging.WhiteNoiseLimit

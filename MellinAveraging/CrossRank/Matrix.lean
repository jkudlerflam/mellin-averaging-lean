import Mathlib
import MellinAveraging.WhiteNoiseLimit.Decoupling
import MellinAveraging.I4.FKBound

/-!
# Matrix lemmas for the cross-rank comparison

`notes/crossrank/PROOF.md` §3, §4. Finite-dimensional facts about thermal traces, used for the
edge operators of two ranks.

* `trace_exp_smul_eq_sum`: `Tr e^{cG} = Σ_i e^{c λ_i}` for symmetric `G` and any real `c`.
* `eigenvalues_ge_of_quadForm`: `G ≥ -c` as a form ⇒ every eigenvalue is `≥ -c`.
* **`abs_trace_exp_smul_sub_le`** (scaling): for `G ≥ -c`, `|σ - 1| ≤ 1/2`,
  `|Tr e^{-σG} - Tr e^{-G}| ≤ |σ-1| (2 + c e^{2c}) Tr e^{-G/4}`.
* `exp_apply_le_of_le`: entrywise monotonicity of `e^X` in a Metzler matrix `X`.
* `trace_exp_compress_eq`: the Dirichlet trace `Tr(e^{s PAP} P)` is the trace over the
  principal submatrix.
* **`dirichletTrace_le_trace`**: `Tr_P e^{-tPAP} ≤ Tr e^{-tA}` for symmetric `A`.
* **`norm_trace_exp_complex_le`**: `|Tr e^{-t(H + zN)}| ≤ Tr e^{-t(H - |z| |N|)}` for real `H` with
  nonpositive off-diagonal entries, any real `N`, complex `z`, `t ≥ 0` (`|N|` entrywise).
* `trace_exp_map_ofReal`: real traces seen in `ℂ`.
* `differentiable_thermalTrace`: `z ↦ Tr e^{-t(H + zN)}` is entire.
* `quadForm_abs_le_of_band`: `|xᵀ N x| ≤ 3M |x|²` for tridiagonal `N` with entries `≤ M`.
-/

open Matrix NormedSpace Finset

noncomputable section

namespace MellinAveraging.CrossRank

open MellinAveraging.WhiteNoiseLimit

variable {N : ℕ}

/-! ### Spectral sums -/

/-- `Tr e^{cG} = Σ_i e^{c λ_i}` for a real symmetric `G`. -/
lemma trace_exp_smul_eq_sum {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsHermitian) (c : ℝ) :
    trace (exp (c • G)) = ∑ i, Real.exp (c * hG.eigenvalues i) := by
  have hspec := hG.spectral_theorem
  set u := hG.eigenvectorUnitary
  set U := Unitary.toUnits u
  have h1 : (u : Matrix (Fin N) (Fin N) ℝ) = (U : Matrix (Fin N) (Fin N) ℝ) := rfl
  have h2 : star (U : Matrix (Fin N) (Fin N) ℝ) =
      ((U⁻¹ : (Matrix (Fin N) (Fin N) ℝ)ˣ) : Matrix (Fin N) (Fin N) ℝ) := rfl
  rw [Unitary.conjStarAlgAut_apply, h1, h2] at hspec
  have hc : c • G = (U : Matrix (Fin N) (Fin N) ℝ) *
      diagonal (fun i => c * hG.eigenvalues i) *
        ((U⁻¹ : (Matrix (Fin N) (Fin N) ℝ)ˣ) : Matrix (Fin N) (Fin N) ℝ) := by
    have hD : diagonal (fun i => c * hG.eigenvalues i) =
        c • diagonal (RCLike.ofReal ∘ hG.eigenvalues) := by
      ext i j
      by_cases h : i = j <;> simp [diagonal_apply, h]
    conv_lhs => rw [hspec]
    rw [hD, Matrix.mul_smul, Matrix.smul_mul]
  rw [hc, Matrix.exp_units_conj, Matrix.trace_units_conj, Matrix.exp_diagonal, trace_diagonal]
  simp [Real.exp_eq_exp_ℝ]

/-- A lower form bound `G ≥ -c` bounds every eigenvalue from below. -/
lemma eigenvalues_ge_of_quadForm {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsHermitian) {c : ℝ}
    (h : ∀ x : Fin N → ℝ, -c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G *ᵥ x)) (i : Fin N) :
    -c ≤ hG.eigenvalues i := by
  rw [hG.eigenvalues_eq i]
  set v := hG.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hG.eigenvectorBasis.orthonormal.1 i
  have hvv : (⇑v : Fin N → ℝ) ⬝ᵥ ⇑v = 1 := by
    have := EuclideanSpace.real_norm_sq_eq v
    rw [hv, one_pow] at this
    simp only [dotProduct]
    rw [this]
    exact Finset.sum_congr rfl fun k _ => by simp [sq]
  have := h ⇑v
  rw [hvv, mul_one] at this
  simpa using this

/-- `|e^y - 1| ≤ |y| e^{|y|}`. -/
lemma abs_exp_sub_one_le_mul (y : ℝ) : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (by linarith [Real.add_one_le_exp y])]
    have h1 := Real.add_one_le_exp (-y)
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos y
    nlinarith
  · rw [abs_of_neg hy, abs_of_nonpos (by have := Real.exp_lt_exp.mpr hy; rw [Real.exp_zero] at this; linarith)]
    have h1 := Real.add_one_le_exp y
    have h2 : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
    nlinarith

/-- `u ≤ 2 e^{u/4}`. -/
lemma le_two_mul_exp_quarter (u : ℝ) : u ≤ 2 * Real.exp (u / 4) := by
  have h := Real.add_one_le_exp (u / 4 - 1)
  have he : Real.exp (u / 4 - 1) = Real.exp (u / 4) / Real.exp 1 := by
    rw [Real.exp_sub]
  rw [he] at h
  have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 := Real.exp_pos 1
  have hq := Real.exp_pos (u / 4)
  rw [le_div_iff₀ he0] at h
  have he2 : 2 ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  rcases le_or_gt u 0 with hu | hu
  · linarith
  · nlinarith

/-- The scalar scaling inequality: for `u ≥ -c`, `|σ - 1| ≤ 1/2`,
`|e^{-σu} - e^{-u}| ≤ |σ-1| (2 + c e^{2c}) e^{-u/4}`. -/
lemma abs_exp_scale_le {u c σ : ℝ} (hc : 0 ≤ c) (hu : -c ≤ u) (hσ : |σ - 1| ≤ 1 / 2) :
    |Real.exp (-(σ * u)) - Real.exp (-u)| ≤
      |σ - 1| * (2 + c * Real.exp (2 * c)) * Real.exp (-(u / 4)) := by
  have hsplit : Real.exp (-(σ * u)) - Real.exp (-u) =
      Real.exp (-u) * (Real.exp (-((σ - 1) * u)) - 1) := by
    rw [mul_sub, ← Real.exp_add, mul_one]; ring_nf
  rw [hsplit, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb := abs_exp_sub_one_le_mul (-((σ - 1) * u))
  rw [abs_neg, abs_mul] at hb
  have hσ0 := abs_nonneg (σ - 1)
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hb
    -- `e^{-u} |σ-1| u e^{|σ-1|u} ≤ |σ-1| u e^{-u/2} ≤ 2 |σ-1| e^{-u/4}`
    have h1 : Real.exp (-u) * Real.exp (|σ - 1| * u) ≤ Real.exp (-(u / 2)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    have h2 : u * Real.exp (-(u / 2)) ≤ 2 * Real.exp (-(u / 4)) := by
      have := le_two_mul_exp_quarter u
      have e : Real.exp (-(u / 2)) * Real.exp (u / 4) = Real.exp (-(u / 4)) := by
        rw [← Real.exp_add]; ring_nf
      have hp := Real.exp_pos (-(u / 2))
      nlinarith
    have hce : 0 ≤ c * Real.exp (2 * c) * Real.exp (-(u / 4)) := by positivity
    calc Real.exp (-u) * |Real.exp (-((σ - 1) * u)) - 1|
        ≤ Real.exp (-u) * (|σ - 1| * u * Real.exp (|σ - 1| * u)) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = |σ - 1| * u * (Real.exp (-u) * Real.exp (|σ - 1| * u)) := by ring
      _ ≤ |σ - 1| * u * Real.exp (-(u / 2)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hσ0 hu0)
      _ = |σ - 1| * (u * Real.exp (-(u / 2))) := by ring
      _ ≤ |σ - 1| * (2 * Real.exp (-(u / 4))) := mul_le_mul_of_nonneg_left h2 hσ0
      _ ≤ |σ - 1| * (2 + c * Real.exp (2 * c)) * Real.exp (-(u / 4)) := by nlinarith
  · rw [abs_of_neg hu0] at hb
    have hcu : -u ≤ c := by linarith
    have h1 : Real.exp (-u) * Real.exp (|σ - 1| * -u) ≤ Real.exp (2 * c) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    have h4 : 1 ≤ Real.exp (-(u / 4)) := Real.one_le_exp (by linarith)
    have hp := Real.exp_pos (2 * c)
    calc Real.exp (-u) * |Real.exp (-((σ - 1) * u)) - 1|
        ≤ Real.exp (-u) * (|σ - 1| * -u * Real.exp (|σ - 1| * -u)) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = |σ - 1| * -u * (Real.exp (-u) * Real.exp (|σ - 1| * -u)) := by ring
      _ ≤ |σ - 1| * c * Real.exp (2 * c) := by
          have := mul_le_mul hcu h1 (by positivity) hc
          nlinarith
      _ ≤ |σ - 1| * (2 + c * Real.exp (2 * c)) * Real.exp (-(u / 4)) := by
          have : 0 ≤ |σ - 1| * (2 + c * Real.exp (2 * c)) := by positivity
          nlinarith

/-- **Scaling of a thermal trace**: for symmetric `G ≥ -c` and `|σ - 1| ≤ 1/2`,
`|Tr e^{-σG} - Tr e^{-G}| ≤ |σ-1| (2 + c e^{2c}) Tr e^{-G/4}`. -/
theorem abs_trace_exp_smul_sub_le {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsHermitian) {c σ : ℝ}
    (hc : 0 ≤ c) (hlow : ∀ x : Fin N → ℝ, -c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G *ᵥ x))
    (hσ : |σ - 1| ≤ 1 / 2) :
    |trace (exp ((-σ) • G)) - trace (exp ((-1 : ℝ) • G))| ≤
      |σ - 1| * (2 + c * Real.exp (2 * c)) * trace (exp ((-(1 / 4) : ℝ) • G)) := by
  rw [trace_exp_smul_eq_sum hG, trace_exp_smul_eq_sum hG, trace_exp_smul_eq_sum hG,
    ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have := abs_exp_scale_le hc (eigenvalues_ge_of_quadForm hG hlow i) hσ
  convert this using 3 <;> ring_nf

/-! ### Metzler monotonicity of the exponential -/

/-- `e^X ≤ e^Y` entrywise if `X ≤ Y` entrywise and `X` has nonnegative off-diagonal entries. -/
theorem exp_apply_le_of_le {X Y : Matrix (Fin N) (Fin N) ℝ} (hX : ∀ i j, i ≠ j → 0 ≤ X i j)
    (hXY : ∀ i j, X i j ≤ Y i j) (i j : Fin N) : exp X i j ≤ exp Y i j := by
  set c : ℝ := ∑ k, |X k k|
  have hck : ∀ k, -X k k ≤ c := fun k =>
    (neg_le_abs _).trans (single_le_sum (f := fun k => |X k k|) (fun _ _ => abs_nonneg _)
      (mem_univ k))
  have hA : ∀ a b, 0 ≤ (c • (1 : Matrix (Fin N) (Fin N) ℝ) + X) a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]; linarith [hck a]
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero,
        zero_add]; exact hX a b hab
  have hAA : ∀ a b, (c • (1 : Matrix (Fin N) (Fin N) ℝ) + X) a b ≤
      (c • (1 : Matrix (Fin N) (Fin N) ℝ) + Y) a b := fun a b => by
    simp only [Matrix.add_apply]; linarith [hXY a b]
  have hle : exp (c • (1 : Matrix (Fin N) (Fin N) ℝ) + X) i j ≤
      exp (c • (1 : Matrix (Fin N) (Fin N) ℝ) + Y) i j :=
    hasSum_le (fun n => mul_le_mul_of_nonneg_left (I4.pow_apply_mono hA hAA n i j)
      (by positivity)) (hasSum_exp_apply_real _ i j) (hasSum_exp_apply_real _ i j)
  rw [exp_smul_one_add_real, exp_smul_one_add_real, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul] at hle
  exact le_of_mul_le_mul_left hle (Real.exp_pos c)

/-! ### Principal submatrices and Dirichlet traces -/

section Compress

variable {D : ℕ} (Y : Finset (Fin N)) (e : Fin D → Fin N)

/-- A sum over `Fin N` of a function vanishing on `Y` is a sum over `Fin D` through `e`, if `e` is
injective with range `Yᶜ`. -/
lemma sum_eq_sum_comp_of_range (he : Function.Injective e) (hrange : ∀ k, k ∉ Y ↔ ∃ d, e d = k)
    (f : Fin N → ℝ) (hf : ∀ k ∈ Y, f k = 0) : ∑ k, f k = ∑ d, f (e d) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := e) (fun a _ b _ h => he h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hf k ?_
  by_contra hkY
  obtain ⟨d, hd⟩ := (hrange k).mp hkY
  exact hk (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, hd⟩)

lemma nearInd_comp (hrange : ∀ k, k ∉ Y ↔ ∃ d, e d = k) (d : Fin D) : nearInd Y (e d) = 1 := by
  have : e d ∉ Y := (hrange (e d)).mpr ⟨d, rfl⟩
  simp [nearInd, this]

lemma nearInd_of_mem {k : Fin N} (hk : k ∈ Y) : nearInd Y k = 0 := by simp [nearInd, hk]

lemma compress_apply (A : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N) :
    (nearProj Y * A * nearProj Y) a b = nearInd Y a * A a b * nearInd Y b := by
  simp [nearProj, diagonal_mul, mul_diagonal]

/-- Powers of the compression, restricted to `Yᶜ`, are the powers of the principal submatrix. -/
lemma compress_pow_submatrix (he : Function.Injective e) (hrange : ∀ k, k ∉ Y ↔ ∃ d, e d = k)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    ∀ m : ℕ, ((nearProj Y * A * nearProj Y) ^ m).submatrix e e = (A.submatrix e e) ^ m
  | 0 => by rw [pow_zero, pow_zero, submatrix_one e he]
  | m + 1 => by
    ext a b
    rw [pow_succ, pow_succ, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [sum_eq_sum_comp_of_range Y e he hrange _ (fun k hk => by
      rw [compress_apply, nearInd_of_mem Y hk]; ring)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hm := congrFun (congrFun (compress_pow_submatrix he hrange A m) a) d
    rw [submatrix_apply] at hm
    rw [hm, compress_apply, nearInd_comp Y e hrange, nearInd_comp Y e hrange, submatrix_apply]
    ring

/-- **The Dirichlet trace is the trace over the principal submatrix.** -/
theorem trace_exp_compress_eq (he : Function.Injective e) (hrange : ∀ k, k ∉ Y ↔ ∃ d, e d = k)
    (A : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) :
    trace (exp (s • (nearProj Y * A * nearProj Y)) * nearProj Y) =
      trace (exp (s • A.submatrix e e)) := by
  have hcomp : s • (nearProj Y * A * nearProj Y) = nearProj Y * (s • A) * nearProj Y := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hsub : s • A.submatrix e e = (s • A).submatrix e e := by
    ext a b; simp
  rw [hcomp, hsub]
  set B := s • A
  have hentry : ∀ a b : Fin D, exp (nearProj Y * B * nearProj Y) (e a) (e b) =
      exp (B.submatrix e e) a b := by
    intro a b
    have h1 := hasSum_exp_apply_real (nearProj Y * B * nearProj Y) (e a) (e b)
    have h2 := hasSum_exp_apply_real (B.submatrix e e) a b
    refine h1.unique ?_
    convert h2 using 2 with m
    have := congrFun (congrFun (compress_pow_submatrix Y e he hrange B m) a) b
    rw [submatrix_apply] at this
    rw [this]
  set X := exp (nearProj Y * B * nearProj Y) with hX
  have hP : nearProj Y = diagonal (nearInd Y) := rfl
  simp only [trace, diag_apply]
  rw [sum_eq_sum_comp_of_range Y e he hrange _ (fun k hk => by
    rw [hP, mul_diagonal, nearInd_of_mem Y hk, mul_zero])]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hP, mul_diagonal, hentry, nearInd_comp Y e hrange, mul_one]

end Compress

/-- `Tr(e^N Q) ≥ 0` for symmetric `N` and a diagonal projector `Q`. -/
lemma trace_exp_mul_proj_nonneg {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (Y : Finset (Fin N)) : 0 ≤ trace (exp M * farProj Y) := by
  set Q := farProj Y
  have hQQ : Q * Q = Q := by
    rw [show Q = farProj Y from rfl, farProj_eq, diagonal_mul_diagonal]
    congr 1
    funext j
    unfold nearInd
    split_ifs <;> ring
  have hQT : Qᵀ = Q := by rw [show Q = farProj Y from rfl, farProj_eq, diagonal_transpose]
  have hMT : Mᵀ = M := by
    have := hM.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set E := exp ((1 / 2 : ℝ) • M)
  have hET : Eᵀ = E := by
    rw [show E = exp ((1 / 2 : ℝ) • M) from rfl, ← Matrix.exp_transpose, transpose_smul, hMT]
  have hEE : exp M = E * E := by
    rw [show E = exp ((1 / 2 : ℝ) • M) from rfl, ← Matrix.exp_add_of_commute _ _
      ((Commute.refl M).smul_left _ |>.smul_right _)]
    congr 1
    rw [← add_smul]; norm_num
  have : trace (exp M * Q) = trace ((E * Q)ᵀ * (E * Q)) := by
    calc trace (exp M * Q) = trace (E * (E * Q)) := by rw [hEE, Matrix.mul_assoc]
      _ = trace (E * (E * (Q * Q))) := by rw [hQQ]
      _ = trace (Q * (E * (E * Q))) := by
          rw [Matrix.trace_mul_comm Q]; simp only [Matrix.mul_assoc]
      _ = trace ((E * Q)ᵀ * (E * Q)) := by
          rw [transpose_mul, hQT, hET]; simp only [Matrix.mul_assoc]
  rw [this]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _

/-- **Dirichlet restriction lowers the thermal trace**: `Tr(e^{-tPAP} P) ≤ Tr e^{-tA}` for a
symmetric `A` (Gibbs–Peierls against the block-diagonal part, whose cross term has zero trace). -/
theorem dirichletTrace_le_trace {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (Y : Finset (Fin N)) (t : ℝ) : dirichletTrace A Y t ≤ trace (exp ((-t) • A)) := by
  set P := nearProj Y
  set Q := farProj Y
  set A' := P * A * P + Q * A * Q
  have hA' : A'.IsHermitian :=
    (isHermitian_compress hA (nearProj_herm Y)).add (isHermitian_compress hA (farProj_herm Y))
  have hG := trace_exp_sub_le (hA'.smul (IsSelfAdjoint.all (-t))) (hA.smul (IsSelfAdjoint.all (-t)))
  have hPQ : P * Q = 0 := near_mul_far Y
  have hQP : Q * P = 0 := far_mul_near Y
  have hPP : P * P = P := by
    show nearProj Y * nearProj Y = nearProj Y
    simp only [nearProj, diagonal_mul_diagonal, nearInd_mul_self]
  have hQQ : Q * Q = Q := by
    show farProj Y * farProj Y = farProj Y
    rw [farProj_eq, diagonal_mul_diagonal]
    congr 1
    funext j
    unfold nearInd
    split_ifs <;> ring
  have hcomm : Commute P ((-t) • A') := by
    refine Commute.smul_right ?_ _
    have h1 : P * A' = P * A * P := by
      show P * (P * A * P + Q * A * Q) = P * A * P
      simp only [Matrix.mul_add, ← Matrix.mul_assoc, hPP, hPQ, Matrix.zero_mul, add_zero]
    have h2 : A' * P = P * A * P := by
      show (P * A * P + Q * A * Q) * P = P * A * P
      simp only [Matrix.add_mul, Matrix.mul_assoc, hPP, hQP, Matrix.mul_zero, add_zero]
    exact h1.trans h2.symm
  set E := exp ((-t) • A')
  have hEP : Commute P E := hcomm.exp_right
  have hdiff : (-t) • A' - (-t) • A = t • (P * A * Q + Q * A * P) := by
    have hPQ1 : P + Q = 1 := near_add_far Y
    have hA1 : A = (P + Q) * A * (P + Q) := by rw [hPQ1, Matrix.one_mul, Matrix.mul_one]
    have h2 : A' - A = -(P * A * Q + Q * A * P) := by
      calc A' - A = P * A * P + Q * A * Q - A := rfl
        _ = P * A * P + Q * A * Q - (P + Q) * A * (P + Q) := by rw [← hA1]
        _ = -(P * A * Q + Q * A * P) := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
    rw [← smul_sub, h2, smul_neg, neg_smul, neg_neg]
  have hzero : trace ((P * A * Q + Q * A * P) * E) = 0 := by
    have h1 : trace (P * A * Q * E) = 0 := by
      rw [show P * A * Q * E = P * (A * Q * E) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm,
        show A * Q * E * P = A * (Q * (E * P)) by simp only [Matrix.mul_assoc], ← hEP.eq,
        show A * (Q * (P * E)) = A * (Q * P) * E by simp only [Matrix.mul_assoc], hQP]
      simp
    have h2 : trace (Q * A * P * E) = 0 := by
      rw [show Q * A * P * E = Q * (A * P * E) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm,
        show A * P * E * Q = A * (P * E * Q) by simp only [Matrix.mul_assoc], hEP.eq,
        show A * (E * P * Q) = A * E * (P * Q) by simp only [Matrix.mul_assoc], hPQ]
      simp
    rw [Matrix.add_mul, trace_add, h1, h2, add_zero]
  rw [hdiff, smul_mul_assoc, trace_smul, hzero, smul_zero, trace_exp_block Y A (-t)] at hG
  have hfar := trace_exp_mul_proj_nonneg
    ((isHermitian_compress hA (farProj_herm Y)).smul (IsSelfAdjoint.all (-t))) Y
  unfold dirichletTrace
  linarith

/-! ### Complex coupling -/

/-- **Domination by moduli for a complex coupling**: for real `H` with nonpositive off-diagonal
entries, real `N`, complex `z` and `t ≥ 0`, `|Tr e^{-t(H + zN)}| ≤ Tr e^{-t(H - |z| |N|)}` with
`|N|` the entrywise modulus. -/
theorem norm_trace_exp_complex_le (H M : Matrix (Fin N) (Fin N) ℝ)
    (hH : ∀ j k, j ≠ k → H j k ≤ 0) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖trace (exp ((-(t : ℂ)) • (H.map (fun x : ℝ => (x : ℂ)) +
        z • M.map (fun x : ℝ => (x : ℂ)))))‖ ≤
      trace (exp ((-t) • (H - ‖z‖ • M.map (fun x => |x|)))) := by
  set c : ℝ := ∑ j, |H j j|
  have hcj : ∀ j, H j j ≤ c := fun j =>
    (le_abs_self _).trans (single_le_sum (f := fun j => |H j j|) (fun _ _ => abs_nonneg _)
      (mem_univ j))
  set A : Matrix (Fin N) (Fin N) ℂ := (t : ℂ) • ((c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
    H.map (fun x : ℝ => (x : ℂ)) - z • M.map (fun x : ℝ => (x : ℂ))) with hAdef
  set A' : Matrix (Fin N) (Fin N) ℝ := t • (c • (1 : Matrix (Fin N) (Fin N) ℝ) - H +
    ‖z‖ • M.map (fun x => |x|)) with hA'def
  have hdom : ∀ j k, ‖A j k‖ ≤ A' j k := by
    intro j k
    simp only [hAdef, hA'def, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht]
    refine mul_le_mul_of_nonneg_left ?_ ht
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.one_apply_eq, mul_one]
      have h0 : 0 ≤ c - H j j := by linarith [hcj j]
      calc ‖(c : ℂ) - (H j j : ℂ) - z * (M j j : ℂ)‖
          ≤ ‖(c : ℂ) - (H j j : ℂ)‖ + ‖z * (M j j : ℂ)‖ := norm_sub_le _ _
        _ = c - H j j + ‖z‖ * |M j j| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0,
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
    · simp only [Matrix.one_apply_ne hjk, mul_zero, zero_sub]
      have h0 : 0 ≤ -H j k := by linarith [hH j k hjk]
      calc ‖-(H j k : ℂ) - z * (M j k : ℂ)‖ ≤ ‖-(H j k : ℂ)‖ + ‖z * (M j k : ℂ)‖ :=
            norm_sub_le _ _
        _ = -H j k + ‖z‖ * |M j k| := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith),
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsplitC : (-(t : ℂ)) • (H.map (fun x : ℝ => (x : ℂ)) + z • M.map (fun x : ℝ => (x : ℂ))) =
      (-(t * c : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + A := by
    simp only [hAdef]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
      smul_eq_mul, Matrix.one_apply]
    push_cast
    split_ifs <;> ring
  have hsplitR : (-t) • (H - ‖z‖ • M.map (fun x => |x|)) =
      (-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ) + A' := by
    simp only [hA'def]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
      Matrix.one_apply]
    split_ifs <;> ring
  rw [hsplitC, hsplitR, exp_smul_one_add_complex, exp_smul_one_add_real, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simp only [trace, diag_apply]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_exp_apply_le A A' hdom j j)

/-- Real traces in `ℂ`: `Tr e^{-t(A + xB)}` with real data computed over `ℂ`. -/
theorem trace_exp_map_ofReal (A B : Matrix (Fin N) (Fin N) ℝ) (t x : ℝ) :
    trace (exp ((-(t : ℂ)) • (A.map (fun y : ℝ => (y : ℂ)) +
        (x : ℂ) • B.map (fun y : ℝ => (y : ℂ))))) =
      ((trace (exp ((-t) • (A + x • B))) : ℝ) : ℂ) := by
  set M := (-t) • (A + x • B)
  have hmap : (-(t : ℂ)) • (A.map (fun y : ℝ => (y : ℂ)) + (x : ℂ) • B.map (fun y : ℝ => (y : ℂ)))
      = M.map Complex.ofRealHom := by
    ext i j
    simp [M, Matrix.map_apply]
    ring
  have hentry : ∀ i j, exp (M.map Complex.ofRealHom) i j = ((exp M i j : ℝ) : ℂ) := by
    intro i j
    have h1 := hasSum_exp_apply_complex (M.map Complex.ofRealHom) i j
    have h2 := (hasSum_exp_apply_real M i j).mapL Complex.ofRealCLM
    refine h1.unique ?_
    convert h2 using 1
    · funext n
      rw [← Matrix.map_pow]
      simp [Matrix.map_apply]
    · simp
  rw [hmap]
  simp only [trace, diag_apply, hentry]
  push_cast
  rfl

open scoped Matrix.Norms.Operator in
/-- `z ↦ Tr e^{-t(H + zN)}` is entire. -/
theorem differentiable_thermalTrace (H M : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Differentiable ℂ (fun z : ℂ => trace (exp ((-(t : ℂ)) • (H.map (fun x : ℝ => (x : ℂ)) +
      z • M.map (fun x : ℝ => (x : ℂ)))))) := by
  have hexp : ∀ X : Matrix (Fin N) (Fin N) ℂ, DifferentiableAt ℂ exp X := fun X => by
    exact ((exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := Matrix (Fin N) (Fin N) ℂ)).analyticAt_of_mem
      (by simp)).differentiableAt
  have htr : Differentiable ℂ (fun X : Matrix (Fin N) (Fin N) ℂ => trace X) := by
    have := (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin N) ℂ ℂ)).differentiable
    exact this
  intro z
  have haff : DifferentiableAt ℂ (fun z : ℂ => (-(t : ℂ)) • (H.map (fun x : ℝ => (x : ℂ)) +
      z • M.map (fun x : ℝ => (x : ℂ)))) z := by fun_prop
  exact (htr _).comp z ((hexp _).comp z haff)

/-! ### Banded matrices -/

/-- **Form bound for a tridiagonal matrix**: if `M_{ij} = 0` for `|i - j| > 1` and `|M_{ij}| ≤ m`,
then `|xᵀ M x| ≤ 3m |x|²`. -/
theorem abs_quadForm_le_of_band (M : Matrix (Fin N) (Fin N) ℝ) {m : ℝ}
    (hband : ∀ i j : Fin N, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → M i j = 0)
    (hm : ∀ i j, |M i j| ≤ m) (x : Fin N → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ 3 * m * (x ⬝ᵥ x) := by
  have hrow : ∀ i, ∑ j, |M i j| ≤ 3 * m := by
    intro i
    have hsub : ∀ j ∉ (Finset.univ.filter fun j : Fin N => (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1),
        |M i j| = 0 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
      rw [hband i j (by omega), abs_zero]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hsub j hj)]
    have hcard : (Finset.univ.filter fun j : Fin N => (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1).card
        ≤ 3 := by
      have : (Finset.univ.filter fun j : Fin N => (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1).map
          Fin.valEmbedding ⊆ Finset.Icc ((i : ℕ) - 1) ((i : ℕ) + 1) := by
        intro a ha
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply] at ha
        obtain ⟨b, ⟨h1, h2⟩, rfl⟩ := ha
        simp only [Finset.mem_Icc]; omega
      have h := Finset.card_le_card this
      rw [Finset.card_map, Nat.card_Icc] at h
      omega
    have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm i i)
    calc ∑ j ∈ (Finset.univ.filter fun j : Fin N => (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1), |M i j|
        ≤ ∑ _j ∈ (Finset.univ.filter fun j : Fin N => (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1), m :=
          Finset.sum_le_sum fun j _ => hm i j
      _ ≤ 3 * m := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : ((Finset.univ.filter fun j : Fin N => (i : ℕ) ≤ j + 1 ∧
            (j : ℕ) ≤ i + 1).card : ℝ) ≤ 3 := by exact_mod_cast hcard
          nlinarith
  have hcol : ∀ j, ∑ i, |M i j| ≤ 3 * m := by
    intro j
    have := hrow j
    have hT : ∀ i, |M i j| = |Mᵀ j i| := fun i => rfl
    have hbandT : ∀ i j : Fin N, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → Mᵀ i j = 0 :=
      fun i j h => hband j i h.symm
    -- the same counting for the transpose
    have hsub : ∀ i ∉ (Finset.univ.filter fun i : Fin N => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1),
        |M i j| = 0 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hi
      rw [hband i j (by omega), abs_zero]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hsub i hi)]
    have hcard : (Finset.univ.filter fun i : Fin N => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1).card
        ≤ 3 := by
      have : (Finset.univ.filter fun i : Fin N => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1).map
          Fin.valEmbedding ⊆ Finset.Icc ((j : ℕ) - 1) ((j : ℕ) + 1) := by
        intro a ha
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply] at ha
        obtain ⟨b, ⟨h1, h2⟩, rfl⟩ := ha
        simp only [Finset.mem_Icc]; omega
      have h := Finset.card_le_card this
      rw [Finset.card_map, Nat.card_Icc] at h
      omega
    have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm j j)
    calc ∑ i ∈ (Finset.univ.filter fun i : Fin N => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1), |M i j|
        ≤ ∑ _i ∈ (Finset.univ.filter fun i : Fin N => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1), m :=
          Finset.sum_le_sum fun i _ => hm i j
      _ ≤ 3 * m := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : ((Finset.univ.filter fun i : Fin N => (j : ℕ) ≤ i + 1 ∧
            (i : ℕ) ≤ j + 1).card : ℝ) ≤ 3 := by exact_mod_cast hcard
          nlinarith
  have hq : x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, M i j * x i * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rw [hq, hxx, abs_le]
  constructor
  · have := quadForm_le_schur (fun i j => -M i j) x (fun i => by simpa using hrow i)
      (fun j => by simpa using hcol j)
    simp only [neg_mul, Finset.sum_neg_distrib] at this
    linarith
  · exact quadForm_le_schur M x hrow hcol

end MellinAveraging.CrossRank

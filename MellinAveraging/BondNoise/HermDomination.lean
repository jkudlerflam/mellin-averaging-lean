import Mathlib
import MellinAveraging.TridiagDE.Model

/-!
# Imaginary couplings do not increase thermal traces

For real symmetric `A`, `M` and real `s`, `t` we show `|Tr e^{-t(A + i s M)}| ≤ Tr e^{-tA}`
(`norm_trace_exp_add_I_le`) and the resulting bound on the thermal product at a complex coupling
`z`, `|𝔷(z)| ≤ Π_a Tr e^{-t_a (H₀ + Re z · M)}` (`norm_thermalZM_le`).

The proof goes through a unitary (Schur) triangularization `T = U* C U` of
`C = -t(A + i s M)`, built here by induction on the dimension (`exists_orthonormalBasis_upper`).
The diagonal of `e^T` is `e^{T_kk}`, and `Re T_kk = (U* (-tA) U)_kk` because `U* M U` is Hermitian.
So `|Tr e^C| ≤ Σ_k e^{(U* (-tA) U)_kk}`, and Jensen's inequality in the eigenbasis of `-tA`
(`peierls_complex`) bounds the latter by `Tr e^{-tA}`.
-/

open Matrix NormedSpace Module

namespace MellinAveraging.BondNoise

universe u

theorem exists_orthonormalBasis_upper (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
    finrank ℂ E = n → ∀ f : E →ₗ[ℂ] E,
    ∃ b : OrthonormalBasis (Fin n) ℂ E, ∀ i j, j < i → inner ℂ (b i) (f (b j)) = 0 := by
  induction n with
  | zero =>
    intro E _ _ _ hn f
    exact ⟨(stdOrthonormalBasis ℂ E).reindex (finCongr hn), fun i => i.elim0⟩
  | succ n ih =>
    intro E _ _ _ hn f
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hn
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (LinearMap.adjoint f)
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hw0 : w ≠ 0 := hw.2
    have hfw : LinearMap.adjoint f w = μ • w := Module.End.mem_eigenspace_iff.mp hw.1
    set K : Submodule ℂ E := (ℂ ∙ w)ᗮ with hKdef
    have hK : ∀ x ∈ K, f x ∈ K := by
      intro x hx
      rw [hKdef, Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
      rw [← LinearMap.adjoint_inner_left, hfw, inner_smul_left, hx, mul_zero]
    have : Fact (finrank ℂ E = n + 1) := ⟨hn⟩
    have hKn : finrank ℂ K = n := Submodule.finrank_orthogonal_span_singleton hw0
    obtain ⟨b', hb'⟩ := ih K hKn (f.restrict hK)
    have hwK : ∀ x ∈ K, inner ℂ w x = 0 := fun x hx =>
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hx
    set e : E := ((‖w‖ : ℂ)⁻¹) • w with he
    have he1 : ‖e‖ = 1 := norm_smul_inv_norm hw0
    have heK : ∀ x ∈ K, inner ℂ e x = 0 := fun x hx => by
      rw [he, inner_smul_left, hwK x hx, mul_zero]
    let v : Fin (n + 1) → E := Fin.snoc (α := fun _ => E) (fun i => (b' i : E)) e
    have hv_cs : ∀ i, v (Fin.castSucc i) = b' i := fun i => by simp [v]
    have hv_last : v (Fin.last n) = e := by simp [v]
    have hon : Orthonormal ℂ v := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · induction i using Fin.lastCases with
        | last => rw [hv_last, he1]
        | cast i => rw [hv_cs]; exact b'.orthonormal.1 i
      · induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => exact absurd rfl hij
          | cast j => rw [hv_last, hv_cs]; exact heK _ (b' j).2
        | cast i =>
          induction j using Fin.lastCases with
          | last => rw [hv_last, hv_cs]; exact inner_eq_zero_symm.mp (heK _ (b' i).2)
          | cast j =>
            rw [hv_cs, hv_cs, ← Submodule.coe_inner]
            exact b'.orthonormal.2 fun h => hij (by rw [h])
    have hcard : Fintype.card (Fin (n + 1)) = finrank ℂ E := by simp [hn]
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
      rw [← coe_basisOfOrthonormalOfCardEqFinrank hon hcard]
      exact (Basis.span_eq _).ge
    refine ⟨OrthonormalBasis.mk hon hsp, fun i j hji => ?_⟩
    rw [OrthonormalBasis.coe_mk]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd hji (lt_irrefl _)
      | cast j => rw [hv_last, hv_cs]; exact heK _ (hK _ (b' j).2)
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd hji (not_lt.mpr (Fin.le_last _))
      | cast j =>
        rw [hv_cs, hv_cs]
        have := hb' i j (Fin.castSucc_lt_castSucc_iff.mp hji)
        rw [Submodule.coe_inner] at this
        exact this


variable {N : ℕ}

theorem exists_unitary_upper (C : Matrix (Fin N) (Fin N) ℂ) :
    ∃ U ∈ unitaryGroup (Fin N) ℂ, ∀ i j, j < i → (star U * C * U) i j = 0 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_upper N (EuclideanSpace ℂ (Fin N))
    (finrank_euclideanSpace_fin) (Matrix.toEuclideanLin C)
  refine ⟨(EuclideanSpace.basisFun (Fin N) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (Fin N) ℂ).toMatrix_orthonormalBasis_mem_unitary b, fun i j hji => ?_⟩
  rw [← hb i j hji]
  simp [Matrix.mul_apply, Module.Basis.toMatrix_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Matrix.ofLp_toLpLin, Matrix.mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


section Upper

open scoped Matrix.Norms.Operator

variable {T S : Matrix (Fin N) (Fin N) ℂ}

lemma upper_mul (hT : ∀ i j, j < i → T i j = 0) (hS : ∀ i j, j < i → S i j = 0) :
    ∀ i j, j < i → (T * S) i j = 0 := by
  intro i j hji
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge l i with h | h
  · rw [hT i l h, zero_mul]
  · rw [hS l j (lt_of_lt_of_le hji h), mul_zero]

lemma upper_mul_diag (hT : ∀ i j, j < i → T i j = 0) (hS : ∀ i j, j < i → S i j = 0) (i : Fin N) :
    (T * S) i i = T i i * S i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hT i l h, zero_mul]
    · rw [hS l i h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma upper_pow (hT : ∀ i j, j < i → T i j = 0) (m : ℕ) :
    (∀ i j, j < i → (T ^ m) i j = 0) ∧ ∀ i, (T ^ m) i i = T i i ^ m := by
  induction m with
  | zero =>
    refine ⟨fun i j hji => ?_, fun i => ?_⟩
    · rw [pow_zero, Matrix.one_apply_ne (ne_of_lt hji).symm]
    · rw [pow_zero, pow_zero, Matrix.one_apply_eq]
  | succ m ih =>
    refine ⟨fun i j hji => ?_, fun i => ?_⟩
    · rw [pow_succ]; exact upper_mul ih.1 hT i j hji
    · rw [pow_succ, upper_mul_diag ih.1 hT, ih.2, pow_succ]

lemma exp_apply_diag_upper (hT : ∀ i j, j < i → T i j = 0) (i : Fin N) :
    exp T i i = Complex.exp (T i i) := by
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ * (T ^ n) i i) (exp T i i) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T
    exact Pi.hasSum.mp (Pi.hasSum.mp h i) i
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ * (T ^ n) i i) (Complex.exp (T i i)) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (T i i)
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [(upper_pow hT _).2, smul_eq_mul] using h
  exact h1.unique h2

end Upper

lemma isHermitian_smul_real {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA.eq, star_trivial]

lemma map_ofReal_mul (X Y : Matrix (Fin N) (Fin N) ℝ) :
    (X * Y).map (fun x : ℝ => (x : ℂ)) = X.map (fun x : ℝ => (x : ℂ)) * Y.map (fun x : ℝ => (x : ℂ)) :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma map_ofReal_star (X : Matrix (Fin N) (Fin N) ℝ) :
    (star X).map (fun x : ℝ => (x : ℂ)) = star (X.map (fun x : ℝ => (x : ℂ))) := by
  ext i j; simp [Matrix.star_apply]

lemma peierls_complex {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsHermitian)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    ∑ k, Real.exp ((star U * B.map (fun x : ℝ => (x : ℂ)) * U) k k).re ≤ trace (exp B) := by
  set W := (hB.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) with hWdef
  have hW : W ∈ unitaryGroup (Fin N) ℝ := hB.eigenvectorUnitary.2
  set ev := hB.eigenvalues
  have hspec : B = W * diagonal ev * star W := by
    have := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  set Wc := W.map (fun x : ℝ => (x : ℂ))
  have hWc : Wc ∈ unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', ← map_ofReal_star, ← map_ofReal_mul,
      Matrix.mem_unitaryGroup_iff'.mp hW]
    simp
  set Z := star Wc * U with hZ
  have hZu : Z ∈ unitaryGroup (Fin N) ℂ := (unitary _).mul_mem (Unitary.star_mem hWc) hU
  have hBc : B.map (fun x : ℝ => (x : ℂ)) =
      Wc * diagonal (fun l => (ev l : ℂ)) * star Wc := by
    conv_lhs => rw [hspec]
    rw [map_ofReal_mul, map_ofReal_mul, map_ofReal_star]
    simp [Wc]
  have hconj : star U * B.map (fun x : ℝ => (x : ℂ)) * U =
      star Z * diagonal (fun l => (ev l : ℂ)) * Z := by
    rw [hBc, hZ, star_mul, star_star]
    simp only [Matrix.mul_assoc]
  have hdiag : ∀ k, ((star U * B.map (fun x : ℝ => (x : ℂ)) * U) k k).re =
      ∑ l, Complex.normSq (Z l k) * ev l := by
    intro k
    rw [hconj, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_diagonal, Matrix.star_apply]
    simp [Complex.normSq_apply, Complex.mul_re]
    ring
  have hcol : ∀ k, ∑ l, Complex.normSq (Z l k) = 1 := by
    intro k
    have h0 := Unitary.star_mul_self_of_mem hZu
    have h : (star Z * Z) k k = (1 : Matrix (Fin N) (Fin N) ℂ) k k := by rw [h0]
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h' := congrArg Complex.re h
    rw [Complex.re_sum, Complex.one_re] at h'
    rw [← h']
    simp [Complex.normSq_apply, Matrix.star_apply, Complex.mul_re]
  have hrow : ∀ l, ∑ k, Complex.normSq (Z l k) = 1 := by
    intro l
    have h0 := Unitary.mul_star_self_of_mem hZu
    have h : (Z * star Z) l l = (1 : Matrix (Fin N) (Fin N) ℂ) l l := by rw [h0]
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h' := congrArg Complex.re h
    rw [Complex.re_sum, Complex.one_re] at h'
    rw [← h']
    simp [Complex.normSq_apply, Matrix.star_apply, Complex.mul_re]
  have hjensen : ∀ k, Real.exp ((star U * B.map (fun x : ℝ => (x : ℂ)) * U) k k).re ≤
      ∑ l, Complex.normSq (Z l k) * Real.exp (ev l) := by
    intro k
    rw [hdiag]
    have := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun l => Complex.normSq (Z l k))
      (p := ev) (fun l _ => Complex.normSq_nonneg _) (hcol k) (fun l _ => Set.mem_univ _)
    simpa [smul_eq_mul] using this
  calc ∑ k, Real.exp ((star U * B.map (fun x : ℝ => (x : ℂ)) * U) k k).re
      ≤ ∑ k, ∑ l, Complex.normSq (Z l k) * Real.exp (ev l) :=
        Finset.sum_le_sum fun k _ => hjensen k
    _ = ∑ l, Real.exp (ev l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_mul, hrow, one_mul]
    _ = trace (exp B) := (WhiteNoiseLimit.trace_exp_eq_sum_eigenvalues hB).symm


lemma diag_conj_im_eq_zero {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHermitian)
    (U : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    ((star U * M.map (fun x : ℝ => (x : ℂ)) * U) k k).im = 0 := by
  have hMc : (M.map (fun x : ℝ => (x : ℂ))).IsHermitian :=
    hM.map _ fun x => by simp
  have hH := isHermitian_conjTranspose_mul_mul U hMc
  rw [← Matrix.star_eq_conjTranspose] at hH
  rw [← hH.coe_re_apply_self k]
  simp

/-- `|Tr e^{-t(A + i s M)}| ≤ Tr e^{-tA}` for real symmetric `A`, `M` and real `s`, `t`. -/
theorem norm_trace_exp_add_I_le {N : ℕ} (A M : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (hM : M.IsHermitian) (s t : ℝ) :
    ‖trace (exp ((-(t : ℂ)) • (A.map (fun x : ℝ => (x : ℂ)) +
        ((s : ℂ) * Complex.I) • M.map (fun x : ℝ => (x : ℂ)))))‖ ≤ trace (exp ((-t) • A)) := by
  set Ac := A.map (fun x : ℝ => (x : ℂ)) with hAc
  set Mc := M.map (fun x : ℝ => (x : ℂ)) with hMc
  set C := (-(t : ℂ)) • (Ac + ((s : ℂ) * Complex.I) • Mc) with hC
  obtain ⟨U, hU, hT⟩ := exists_unitary_upper C
  set T := star U * C * U with hTdef
  have hUs : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have htr : trace (exp C) = trace (exp T) := by
    have hCT : C = U * T * star U := by
      rw [hTdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUs, Matrix.one_mul, Matrix.mul_assoc,
        hUs, Matrix.mul_one]
    set u : unitary (Matrix (Fin N) (Fin N) ℂ) := ⟨U, hU⟩
    set V := Unitary.toUnits u
    have h1 : U = (V : Matrix (Fin N) (Fin N) ℂ) := rfl
    have h2 : star U = ((V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := rfl
    rw [hCT, h2, h1, Matrix.exp_units_conj, Matrix.trace_units_conj]
  have hB : ((-t) • A).IsHermitian := isHermitian_smul_real hA (-t)
  have hBc : ((-t) • A).map (fun x : ℝ => (x : ℂ)) = (-(t : ℂ)) • Ac := by
    ext i j; simp [hAc]
  have hTsplit : T = (-(t : ℂ)) • (star U * Ac * U) +
      (-(t : ℂ) * ((s : ℂ) * Complex.I)) • (star U * Mc * U) := by
    rw [hTdef, hC]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add,
      smul_smul]
  have hre : ∀ k, (T k k).re =
      ((star U * ((-t) • A).map (fun x : ℝ => (x : ℂ)) * U) k k).re := by
    intro k
    have hm := diag_conj_im_eq_zero hM U k
    rw [← hMc] at hm
    rw [hBc, hTsplit, Matrix.mul_smul, Matrix.smul_mul]
    simp [Complex.mul_re, hm]
  rw [htr, Matrix.trace]
  calc ‖∑ k, (exp T).diag k‖ ≤ ∑ k, ‖exp T k k‖ := norm_sum_le _ _
    _ = ∑ k, Real.exp ((star U * ((-t) • A).map (fun x : ℝ => (x : ℂ)) * U) k k).re := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [exp_apply_diag_upper hT, Complex.norm_exp, hre]
    _ ≤ trace (exp ((-t) • A)) := peierls_complex hB hU


/-- Products over temperatures, for the thermal product `TridiagDE.thermalZM`. -/
theorem norm_thermalZM_le {N n : ℕ} (H₀ M : Matrix (Fin N) (Fin N) ℝ) (hH : H₀.IsHermitian)
    (hM : M.IsHermitian) (t : Fin n → ℝ) (z : ℂ) :
    ‖TridiagDE.thermalZM H₀ M t z‖ ≤ ∏ a, trace (exp ((-(t a)) • (H₀ + z.re • M))) := by
  have hA : (H₀ + z.re • M).IsHermitian := hH.add (isHermitian_smul_real hM z.re)
  have hsplit : H₀.map (fun x : ℝ => (x : ℂ)) + z • M.map (fun x : ℝ => (x : ℂ)) =
      (H₀ + z.re • M).map (fun x : ℝ => (x : ℂ)) +
        ((z.im : ℂ) * Complex.I) • M.map (fun x : ℝ => (x : ℂ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    conv_lhs => rw [← Complex.re_add_im z]
    ring
  unfold TridiagDE.thermalZM
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
  rw [hsplit]
  exact norm_trace_exp_add_I_le _ M hA hM z.im (t a)

end MellinAveraging.BondNoise

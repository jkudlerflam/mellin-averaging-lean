import Mathlib

/-!
# The GUE, its unitary invariance, and the first Householder step

* `gue n`: the GUE in the paper's normalization, defined as the law of the Hermitian matrix with
  independent entries `H_ii ~ N(0,1)` and `Re H_ij, Im H_ij ~ N(0, 1/2)` (`i < j`).
* `sum_normSq_hermOfCoords`: `Tr H² = ∑_{i,j} |H_ij|² = ∑_k c_k²` in these coordinates, so `gue n`
  is the standard Gaussian for the inner product `Tr(AB)`, i.e. `dH ∝ e^{-Tr H²/2}`.
* `gue_map_conj`: **unitary invariance**, `U H U†` has the law of `H` for every unitary `U`.
* `map_conj_eq_prod_gue`, `map_conj_gue`, `indepFun_conj`: conjugating a GUE matrix by a unitary
  that depends measurably on independent data gives a GUE matrix independent of that data.
* `householder`, `hhUnitary`, `hhUnitary_mulVec`: Householder reflections, and a unitary `Q(v)`,
  measurable in `v`, with `Q(v) v = ‖v‖ e₀`.
* `householder_step`, `gue_householder_first_step`: the first step of the Dumitriu–Edelman
  tridiagonalization of a GUE matrix: `U H U† = [[a, ‖v‖ e₀†], [‖v‖ e₀, H']]` with `a ~ N(0,1)`,
  `‖v‖ = χ_{2(N-1)}/√2`, and `H'` a GUE matrix of size `N-1` independent of `(a, v)`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex

namespace MellinAveraging.GUE

noncomputable section

/-! ### Real coordinates of a Hermitian matrix -/

/-- Strictly upper-triangular positions `(i, j)`, `i < j`. -/
abbrev UT (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Real coordinates of an `n × n` Hermitian matrix: the diagonal entries and `√2` times the real
and imaginary parts of the entries above the diagonal. -/
abbrev HIdx (n : ℕ) := Fin n ⊕ UT n ⊕ UT n

/-- The Hermitian matrix with coordinates `c`: `H_ii = c_i`, and for `i < j`,
`H_ij = (c^re_ij + i c^im_ij)/√2`, `H_ji = conj H_ij`. -/
def hermOfCoords {n : ℕ} (c : HIdx n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if h : i < j then
      ((c (Sum.inr (Sum.inl ⟨(i, j), h⟩)) : ℂ) + (c (Sum.inr (Sum.inr ⟨(i, j), h⟩)) : ℂ) * I) / √2
    else if h' : j < i then
      ((c (Sum.inr (Sum.inl ⟨(j, i), h'⟩)) : ℂ) - (c (Sum.inr (Sum.inr ⟨(j, i), h'⟩)) : ℂ) * I) / √2
    else (c (Sum.inl i) : ℂ)

/-- The coordinates of a matrix (inverse of `hermOfCoords` on Hermitian matrices). -/
def coordsOfHerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : HIdx n → ℝ
  | Sum.inl i => (M i i).re
  | Sum.inr (Sum.inl p) => √2 * (M p.1.1 p.1.2).re
  | Sum.inr (Sum.inr p) => √2 * (M p.1.1 p.1.2).im

/-- **The Gaussian Unitary Ensemble** in the paper's normalization: the law of the Hermitian
matrix whose diagonal entries are independent `N(0,1)` and whose entries above the diagonal are
independent with real and imaginary parts `N(0, 1/2)` (equivalently, `dH ∝ e^{-Tr H²/2}`). -/
def gue (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℂ) :=
  (Measure.pi fun _ : HIdx n => gaussianReal 0 1).map hermOfCoords

lemma isHermitian_hermOfCoords {n : ℕ} (c : HIdx n → ℝ) : (hermOfCoords c).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, hermOfCoords, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, not_lt.mpr h.le, ↓reduceDIte]
    simp [Complex.conj_ofReal]
  · simp
  · simp only [h, not_lt.mpr h.le, ↓reduceDIte]
    simp [Complex.conj_ofReal]
    ring

lemma coordsOfHerm_hermOfCoords {n : ℕ} (c : HIdx n → ℝ) : coordsOfHerm (hermOfCoords c) = c := by
  have h2 : (0 : ℝ) < √2 := by positivity
  funext k
  rcases k with i | ⟨⟨⟨i, j⟩, h⟩⟩ | ⟨⟨⟨i, j⟩, h⟩⟩
  · simp [coordsOfHerm, hermOfCoords]
  · simp only [coordsOfHerm, hermOfCoords, of_apply, h, ↓reduceDIte]
    rw [Complex.div_ofReal_re]
    simp
    field_simp
  · simp only [coordsOfHerm, hermOfCoords, of_apply, h, ↓reduceDIte]
    rw [Complex.div_ofReal_im]
    simp
    field_simp

lemma hermOfCoords_coordsOfHerm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    hermOfCoords (coordsOfHerm M) = M := by
  have h2 : (0 : ℝ) < √2 := by positivity
  ext i j
  simp only [hermOfCoords, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, ↓reduceDIte, coordsOfHerm]
    apply Complex.ext <;> simp
  · simp only [lt_irrefl, ↓reduceDIte, coordsOfHerm]
    have := hM.apply i i
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      have h' := congrArg Complex.im this
      simp at h'
      linarith
  · simp only [not_lt.mpr h.le, h, ↓reduceDIte, coordsOfHerm]
    have := hM.apply j i
    rw [← this]
    apply Complex.ext <;> simp

/-! ### `Tr H² = ∑ c_k²`: the coordinates are orthonormal -/

private lemma normSq_div_sqrt2 (z : ℂ) : normSq (z / (√2 : ℝ)) = normSq z / 2 := by
  rw [normSq_div, normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

lemma normSq_hermOfCoords_lt {n : ℕ} (c : HIdx n → ℝ) {i j : Fin n} (h : i < j) :
    normSq (hermOfCoords c i j) =
      (c (Sum.inr (Sum.inl ⟨(i, j), h⟩)) ^ 2 + c (Sum.inr (Sum.inr ⟨(i, j), h⟩)) ^ 2) / 2 := by
  simp only [hermOfCoords, of_apply, h, ↓reduceDIte]
  rw [normSq_div_sqrt2, normSq_add_mul_I]

lemma normSq_hermOfCoords_gt {n : ℕ} (c : HIdx n → ℝ) {i j : Fin n} (h : j < i) :
    normSq (hermOfCoords c i j) =
      (c (Sum.inr (Sum.inl ⟨(j, i), h⟩)) ^ 2 + c (Sum.inr (Sum.inr ⟨(j, i), h⟩)) ^ 2) / 2 := by
  simp only [hermOfCoords, of_apply, not_lt.mpr h.le, h, ↓reduceDIte]
  rw [normSq_div_sqrt2, sub_eq_add_neg, ← neg_mul, ← ofReal_neg, normSq_add_mul_I]
  ring

lemma normSq_hermOfCoords_diag {n : ℕ} (c : HIdx n → ℝ) (i : Fin n) :
    normSq (hermOfCoords c i i) = c (Sum.inl i) ^ 2 := by
  simp [hermOfCoords, normSq_ofReal, sq]

/-- The coordinates `c` are orthonormal for the inner product `Tr(AB)`:
`∑_{i,j} |H_ij|² = ∑_k c_k²`. -/
theorem sum_normSq_hermOfCoords {n : ℕ} (c : HIdx n → ℝ) :
    ∑ i, ∑ j, normSq (hermOfCoords c i j) = ∑ k, c k ^ 2 := by
  set f : Fin n × Fin n → ℝ := fun p => normSq (hermOfCoords c p.1 p.2) with hf
  rw [← Fintype.sum_prod_type' (fun i j => normSq (hermOfCoords c i j))]
  change ∑ p, f p = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2),
    ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1 < p.2) (fun p => p.2 < p.1)]
  have hA : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p
      = ∑ q : UT n, (c (Sum.inr (Sum.inl q)) ^ 2 + c (Sum.inr (Sum.inr q)) ^ 2) / 2 := by
    rw [Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2) _ (fun p => by simp)]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact normSq_hermOfCoords_lt c q.2
  have hB : ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1 < p.2).filter
        (fun p => p.2 < p.1), f p
      = ∑ q : UT n, (c (Sum.inr (Sum.inl q)) ^ 2 + c (Sum.inr (Sum.inr q)) ^ 2) / 2 := by
    refine Finset.sum_bij' (fun p hp => ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩)
      (fun q _ => (q.1.2, q.1.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp
    · intro q _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨not_lt.mpr q.2.le, q.2⟩
    · intro p hp; rfl
    · intro q hq; rfl
    · intro p hp
      exact normSq_hermOfCoords_gt c (Finset.mem_filter.mp hp).2
  have hC : ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1 < p.2).filter
        (fun p => ¬ p.2 < p.1), f p = ∑ i, c (Sum.inl i) ^ 2 := by
    refine Finset.sum_bij' (fun p _ => p.1) (fun i _ => (i, i)) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp
    · intro i _; simp
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
      exact Prod.ext rfl (le_antisymm hp.2 hp.1)
    · intro i _; rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
      have : p = (p.1, p.1) := Prod.ext rfl (le_antisymm hp.1 hp.2)
      rw [this]
      exact normSq_hermOfCoords_diag c p.1
  have hS : ∑ q : UT n, (c (Sum.inr (Sum.inl q)) ^ 2 + c (Sum.inr (Sum.inr q)) ^ 2) / 2
      = (∑ q : UT n, c (Sum.inr (Sum.inl q)) ^ 2 + ∑ q : UT n, c (Sum.inr (Sum.inr q)) ^ 2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hA, hB, hC, Fintype.sum_sum_type, Fintype.sum_sum_type, hS]
  ring

/-- `∑_{i,j} |M_ij|² = Tr(M M†)`. -/
lemma sum_normSq_eq_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ((∑ i, ∑ j, normSq (M i j) : ℝ) : ℂ) = trace (M * Mᴴ) := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, RCLike.star_def, mul_conj]
  push_cast
  rfl

/-- The Frobenius norm is invariant under unitary conjugation. -/
lemma sum_normSq_conj {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, normSq ((U * M * star U) i j) = ∑ i, ∑ j, normSq (M i j) := by
  apply Complex.ofReal_injective
  rw [sum_normSq_eq_trace, sum_normSq_eq_trace]
  have h1 : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have h2 : (U * M * star U)ᴴ = U * Mᴴ * star U := by
    simp [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
  rw [h2]
  calc trace (U * M * star U * (U * Mᴴ * star U))
      = trace (U * (M * Mᴴ * star U)) := by
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, h1, Matrix.one_mul]
    _ = trace (M * Mᴴ * star U * U) := by
        rw [trace_mul_comm, Matrix.mul_assoc (M * Mᴴ)]
    _ = trace (M * Mᴴ) := by rw [Matrix.mul_assoc (M * Mᴴ), h1, Matrix.mul_one]

/-! ### Unitary invariance of the GUE -/

section Invariance

variable {n : ℕ}

lemma hermOfCoords_add (c d : HIdx n → ℝ) :
    hermOfCoords (c + d) = hermOfCoords c + hermOfCoords d := by
  ext i j
  simp only [hermOfCoords, of_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> push_cast <;> ring

lemma hermOfCoords_smul (r : ℝ) (c : HIdx n → ℝ) :
    hermOfCoords (r • c) = (r : ℂ) • hermOfCoords c := by
  ext i j
  simp only [hermOfCoords, of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  split_ifs <;> push_cast <;> ring

lemma coordsOfHerm_add (M N : Matrix (Fin n) (Fin n) ℂ) :
    coordsOfHerm (M + N) = coordsOfHerm M + coordsOfHerm N := by
  funext k
  rcases k with i | p | p <;> simp [coordsOfHerm, mul_add]

lemma coordsOfHerm_smul (r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    coordsOfHerm ((r : ℂ) • M) = r • coordsOfHerm M := by
  funext k
  rcases k with i | p | p <;> simp [coordsOfHerm] <;> ring

lemma coordsOfHerm_smul_real (r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    coordsOfHerm (r • M) = r • coordsOfHerm M := by
  funext k
  rcases k with i | p | p <;> simp [coordsOfHerm, Matrix.smul_apply] <;> ring

lemma measurable_hermOfCoords : Measurable (hermOfCoords (n := n)) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [hermOfCoords, of_apply]
  split_ifs <;> fun_prop

lemma isHermitian_conj {U H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    (U * H * star U).IsHermitian := by
  rw [star_eq_conjTranspose]
  exact isHermitian_mul_mul_conjTranspose U hH

/-- Unitary conjugation `H ↦ U H U†`, written in the coordinates of `H`. -/
def conjCoords (U : Matrix (Fin n) (Fin n) ℂ) (c : HIdx n → ℝ) : HIdx n → ℝ :=
  coordsOfHerm (U * hermOfCoords c * star U)

/-- Unitary conjugation is a linear isometry of the coordinate space `ℝ^{n²}`. -/
def conjIsometry (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    EuclideanSpace ℝ (HIdx n) →ₗᵢ[ℝ] EuclideanSpace ℝ (HIdx n) where
  toFun x := WithLp.toLp 2 (conjCoords U x.ofLp)
  map_add' x y := by
    ext k
    simp [conjCoords, hermOfCoords_add, Matrix.mul_add, Matrix.add_mul, coordsOfHerm_add]
  map_smul' r x := by
    ext k
    simp [conjCoords, hermOfCoords_smul, coordsOfHerm_smul_real]
  norm_map' x := by
    have key : ∑ k, (conjCoords U x.ofLp k) ^ 2 = ∑ k, x.ofLp k ^ 2 := by
      rw [← sum_normSq_hermOfCoords, ← sum_normSq_hermOfCoords, conjCoords,
        hermOfCoords_coordsOfHerm (isHermitian_conj (isHermitian_hermOfCoords _)),
        sum_normSq_conj hU]
    have h1 : ‖(WithLp.toLp 2 (conjCoords U x.ofLp) : EuclideanSpace ℝ (HIdx n))‖ ^ 2
        = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact key
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

lemma gue_eq_map_stdGaussian :
    gue n = (stdGaussian (EuclideanSpace ℝ (HIdx n))).map (fun x => hermOfCoords x.ofLp) := by
  have hmeas : Measurable fun x : EuclideanSpace ℝ (HIdx n) => hermOfCoords x.ofLp :=
    measurable_hermOfCoords.comp (WithLp.measurable_ofLp 2 _)
  rw [← map_pi_eq_stdGaussian, Measure.map_map hmeas (WithLp.measurable_toLp 2 _)]
  rfl

/-- **Unitary invariance of the GUE**: for every unitary `U`, `U H U†` has the same law as `H`. -/
theorem gue_map_conj (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    (gue n).map (fun H => U * H * star U) = gue n := by
  set L := (conjIsometry U hU).toLinearIsometryEquiv rfl
  have hstd := stdGaussian_map L
  have hmeas : Measurable fun x : EuclideanSpace ℝ (HIdx n) => hermOfCoords x.ofLp :=
    measurable_hermOfCoords.comp (WithLp.measurable_ofLp 2 _)
  have hconj : Measurable fun H : Matrix (Fin n) (Fin n) ℂ => U * H * star U :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  rw [gue_eq_map_stdGaussian, Measure.map_map hconj hmeas]
  conv_rhs => rw [← hstd, Measure.map_map hmeas L.continuous.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply, L, LinearIsometry.coe_toLinearIsometryEquiv]
  change U * hermOfCoords x.ofLp * star U = hermOfCoords (conjCoords U x.ofLp)
  rw [conjCoords, hermOfCoords_coordsOfHerm (isHermitian_conj (isHermitian_hermOfCoords _))]

end Invariance

/-! ### Conjugating a GUE matrix by a unitary that depends on independent data -/

section SkewProduct

variable {n : ℕ}

instance isProbabilityMeasure_gue : IsProbabilityMeasure (gue n) := by
  unfold gue
  infer_instance

lemma measurable_conj_of_measurable {Y : Type*} [MeasurableSpace Y]
    {A B : Y → Matrix (Fin n) (Fin n) ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun y => A y * B y * star (A y) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  have hA' : ∀ i k, Measurable fun y => A y i k := fun i k => hA.eval_matrix
  have hB' : ∀ i k, Measurable fun y => B y i k := fun i k => hB.eval_matrix
  simp only [mul_apply, star_apply, RCLike.star_def]
  refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ?_
  · exact Finset.measurable_sum _ fun l _ => (hA' i l).mul (hB' l k)
  · exact Complex.continuous_conj.measurable.comp (hA' j k)

/-- **Conjugation by an independent random unitary.** If `H` has the GUE law and is independent
of `v`, and `Q(v)` is a unitary matrix depending measurably on `v`, then the pair
`(v, Q(v) H Q(v)†)` has law `law(v) ⊗ GUE`: the conjugated matrix is again GUE and is
independent of `v`. -/
theorem map_conj_eq_prod_gue {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → X} {H : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hv : Measurable v) (hH : Measurable H) (hind : IndepFun v H P) (hlaw : P.map H = gue n)
    {Q : X → Matrix (Fin n) (Fin n) ℂ} (hQ : Measurable Q)
    (hQU : ∀ x, Q x ∈ unitaryGroup (Fin n) ℂ) :
    P.map (fun ω => (v ω, Q (v ω) * H ω * star (Q (v ω)))) = (P.map v).prod (gue n) := by
  have hjoint : P.map (fun ω => (v ω, H ω)) = (P.map v).prod (gue n) := by
    rw [← hlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hv.aemeasurable hH.aemeasurable).mp hind
  have hg : Measurable (Function.uncurry fun (x : X) (M : Matrix (Fin n) (Fin n) ℂ) =>
      Q x * M * star (Q x)) :=
    measurable_conj_of_measurable (hQ.comp measurable_fst) measurable_snd
  have hskew := MeasurePreserving.skew_product (f := id) (MeasurePreserving.id (P.map v)) hg
    (μc := gue n) (μd := gue n) (Filter.Eventually.of_forall fun x => gue_map_conj (Q x) (hQU x))
  have hΦ : (fun ω => (v ω, Q (v ω) * H ω * star (Q (v ω))))
      = (fun p : X × Matrix (Fin n) (Fin n) ℂ => (id p.1, Q p.1 * p.2 * star (Q p.1))) ∘
        (fun ω => (v ω, H ω)) := rfl
  rw [hΦ, ← Measure.map_map hskew.measurable (hv.prodMk hH), hjoint, hskew.map_eq]

/-- Corollary: the conjugated matrix is GUE-distributed. -/
theorem map_conj_gue {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → X} {H : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hv : Measurable v) (hH : Measurable H) (hind : IndepFun v H P) (hlaw : P.map H = gue n)
    {Q : X → Matrix (Fin n) (Fin n) ℂ} (hQ : Measurable Q)
    (hQU : ∀ x, Q x ∈ unitaryGroup (Fin n) ℂ) :
    P.map (fun ω => Q (v ω) * H ω * star (Q (v ω))) = gue n := by
  have h := map_conj_eq_prod_gue hv hH hind hlaw hQ hQU
  have hm : Measurable fun ω => Q (v ω) * H ω * star (Q (v ω)) :=
    measurable_conj_of_measurable (hQ.comp hv) hH
  have := congrArg (fun μ => μ.map Prod.snd) h
  rw [Measure.map_map measurable_snd (hv.prodMk hm), Measure.map_snd_prod] at this
  simp only [measure_univ, one_smul] at this
  exact this

/-- Corollary: the conjugated matrix is independent of `v`. -/
theorem indepFun_conj {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → X} {H : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hv : Measurable v) (hH : Measurable H) (hind : IndepFun v H P) (hlaw : P.map H = gue n)
    {Q : X → Matrix (Fin n) (Fin n) ℂ} (hQ : Measurable Q)
    (hQU : ∀ x, Q x ∈ unitaryGroup (Fin n) ℂ) :
    IndepFun v (fun ω => Q (v ω) * H ω * star (Q (v ω))) P := by
  have hm : Measurable fun ω => Q (v ω) * H ω * star (Q (v ω)) :=
    measurable_conj_of_measurable (hQ.comp hv) hH
  rw [indepFun_iff_map_prod_eq_prod_map_map hv.aemeasurable hm.aemeasurable,
    map_conj_gue hv hH hind hlaw hQ hQU]
  exact map_conj_eq_prod_gue hv hH hind hlaw hQ hQU

end SkewProduct

/-! ### Householder reflections -/

section Householder

variable {k : ℕ}

/-- `∑ |w_i|²` as a real number. -/
def sqNorm (w : Fin k → ℂ) : ℝ := ∑ i, normSq (w i)

lemma sqNorm_nonneg (w : Fin k → ℂ) : 0 ≤ sqNorm w :=
  Finset.sum_nonneg fun _ _ => normSq_nonneg _

lemma star_dotProduct_self (w : Fin k → ℂ) : star w ⬝ᵥ w = (sqNorm w : ℂ) := by
  simp only [dotProduct, sqNorm, Pi.star_apply, RCLike.star_def, ofReal_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [normSq_eq_conj_mul_self]

/-- The Householder reflection `P_w = 1 - 2 w w† / (w† w)`. -/
def householder (w : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  1 - (((2 / sqNorm w : ℝ)) : ℂ) • vecMulVec w (star w)

lemma householder_mulVec (w v : Fin k → ℂ) :
    householder w *ᵥ v = v - (((2 / sqNorm w : ℝ) : ℂ) * (star w ⬝ᵥ v)) • w := by
  rw [householder, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul]

lemma conjTranspose_householder (w : Fin k → ℂ) : (householder w)ᴴ = householder w := by
  rw [householder, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
    conjTranspose_vecMulVec, star_star]
  simp [Complex.conj_ofReal]

lemma householder_mul_self (w : Fin k → ℂ) :
    householder w * householder w = 1 := by
  set c : ℂ := ((2 / sqNorm w : ℝ) : ℂ) with hc
  set A := vecMulVec w (star w) with hA
  have hAA : A * A = (sqNorm w : ℂ) • A := by
    rw [hA, vecMulVec_mul_vecMulVec, star_dotProduct_self]
    ext i j
    simp [vecMulVec_apply]
    ring
  have hcs : c * c * (sqNorm w : ℂ) = 2 * c := by
    rw [hc]
    push_cast
    field_simp
  rw [householder, ← hc, ← hA, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, hAA, smul_smul, smul_smul, hcs, two_mul,
    add_smul]
  abel

lemma householder_mem_unitaryGroup (w : Fin k → ℂ) :
    householder w ∈ unitaryGroup (Fin k) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_householder]
  exact householder_mul_self w

/-- The phase `z/|z|` of a complex number (`1` if `z = 0`). -/
def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

lemma star_phase_mul_phase (z : ℂ) : star (phase z) * phase z = 1 := by
  unfold phase
  split_ifs with h
  · simp
  · have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
    rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← normSq_eq_conj_mul_self,
      normSq_eq_norm_sq]
    push_cast
    field_simp

lemma star_phase_mul (z : ℂ) : star (phase z) * z = (‖z‖ : ℂ) := by
  unfold phase
  split_ifs with h
  · simp [h]
  · have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
    rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      ← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
    push_cast
    field_simp

/-- The Householder vector `w = v + φ ‖v‖ e₀`, with `φ` the phase of `v₀`. -/
def hhVec {m : ℕ} (v : Fin (m + 1) → ℂ) : Fin (m + 1) → ℂ :=
  v + (phase (v 0) * (√(sqNorm v) : ℂ)) • Pi.single 0 1

/-- The unitary `Q(v) = -φ̄ P_w`, which rotates `v` to `‖v‖ e₀`. -/
def hhUnitary {m : ℕ} (v : Fin (m + 1) → ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  (-(star (phase (v 0)))) • householder (hhVec v)

lemma hhUnitary_mem_unitaryGroup {m : ℕ} (v : Fin (m + 1) → ℂ) :
    hhUnitary v ∈ unitaryGroup (Fin (m + 1)) ℂ := by
  rw [mem_unitaryGroup_iff, hhUnitary, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    star_eq_conjTranspose (householder _), conjTranspose_householder, householder_mul_self]
  rw [star_neg, star_star, neg_mul_neg]
  rw [star_phase_mul_phase, one_smul]

lemma eq_zero_of_sqNorm_eq_zero {v : Fin k → ℂ} (h : sqNorm v = 0) : v = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => normSq_nonneg (v j))).mp h i
    (Finset.mem_univ _)
  simpa using this

/-- **The Householder unitary rotates `v` onto `‖v‖ e₀`**: `Q(v) v = ‖v‖ e₀`. -/
lemma hhUnitary_mulVec {m : ℕ} (v : Fin (m + 1) → ℂ) :
    hhUnitary v *ᵥ v = ((√(sqNorm v) : ℝ) : ℂ) • (Pi.single 0 1 : Fin (m + 1) → ℂ) := by
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = √(sqNorm v) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ, φ = phase (v 0) := ⟨_, rfl⟩
  set e : Fin (m + 1) → ℂ := Pi.single 0 1 with he
  obtain ⟨w, hw⟩ : ∃ w, w = v + (φ * r) • e := ⟨_, rfl⟩
  have hhw : hhVec v = w := by rw [hw, hhVec, hφ, hrdef]
  have hQ : hhUnitary v = (-(star φ)) • householder w := by rw [hhUnitary, hhw, hφ]
  rw [hQ, ← hrdef]
  have hr0 : 0 ≤ r := by rw [hrdef]; exact Real.sqrt_nonneg _
  have hr2 : ((r : ℂ)) ^ 2 = (sqNorm v : ℂ) := by
    rw [← ofReal_pow, hrdef, Real.sq_sqrt (sqNorm_nonneg v)]
  have hvv : star v ⬝ᵥ v = (r : ℂ) ^ 2 := by rw [star_dotProduct_self, hr2]
  have hse : star e = e := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [he]
    · simp [he, hi]
  have hφv : star φ * v 0 = (‖v 0‖ : ℂ) := by rw [hφ]; exact star_phase_mul (v 0)
  have hφφ : star φ * φ = 1 := by rw [hφ]; exact star_phase_mul_phase (v 0)
  have hd : star w ⬝ᵥ v = (r : ℂ) ^ 2 + r * ‖v 0‖ := by
    rw [hw, star_add, star_smul, add_dotProduct, smul_dotProduct, hvv, hse, he,
      single_dotProduct, one_mul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← RCLike.star_def]
    rw [show star φ * (r : ℂ) * v 0 = r * (star φ * v 0) by ring, hφv]
  have hw0 : w 0 = v 0 + φ * r := by
    rw [hw]
    simp [he]
  have hs : (sqNorm w : ℂ) = 2 * ((r : ℂ) ^ 2 + r * ‖v 0‖) := by
    rw [← star_dotProduct_self]
    nth_rewrite 2 [hw]
    rw [dotProduct_add, hd, dotProduct_smul, he, dotProduct_single, mul_one, Pi.star_apply, hw0,
      star_add, star_mul', Complex.star_def, Complex.conj_ofReal, ← RCLike.star_def]
    have : star (v 0) * φ = (‖v 0‖ : ℂ) := by
      have := congrArg star hφv
      rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal] at this
      rw [mul_comm]
      exact this
    rw [smul_eq_mul]
    linear_combination (↑r : ℂ) * this + (↑r : ℂ) ^ 2 * hφφ
  rw [smul_mulVec, householder_mulVec, hd]
  by_cases hr : r = 0
  · have hv : v = 0 := by
      apply eq_zero_of_sqNorm_eq_zero
      have : r ^ 2 = sqNorm v := by rw [hrdef, Real.sq_sqrt (sqNorm_nonneg v)]
      rw [← this, hr]
      ring
    have hw' : w = 0 := by
      rw [hw, hv, hr]
      simp
    rw [hw', hv, hr]
    simp
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    have hr'' : (r : ℂ) + ‖v 0‖ ≠ 0 := by
      have : (0 : ℝ) < r + ‖v 0‖ := by positivity
      exact_mod_cast this.ne'
    have h1 : (((2 / sqNorm w : ℝ)) : ℂ) * ((r : ℂ) ^ 2 + r * ‖v 0‖) = 1 := by
      push_cast
      rw [hs]
      field_simp
    rw [h1, one_smul]
    have hvw : v - w = -((φ * r) • e) := by
      rw [hw]
      abel
    rw [hvw, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, ← mul_assoc, hφφ, one_mul]

end Householder

/-! ### Measurability of the Householder unitary -/

section Measurability

variable {k : ℕ}

lemma measurable_phase : Measurable phase := by
  unfold phase
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

lemma measurable_sqNorm : Measurable (sqNorm (k := k)) := by
  unfold sqNorm
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Complex.continuous_normSq.measurable.comp (measurable_pi_apply i)

lemma measurable_hhVec {m : ℕ} : Measurable (hhVec (m := m)) := by
  unfold hhVec
  refine Measurable.add measurable_id (Measurable.smul_const ?_ _)
  exact (measurable_phase.comp (measurable_pi_apply 0)).mul
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp measurable_sqNorm))

lemma measurable_householder : Measurable (householder (k := k)) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [householder, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    Pi.star_apply]
  refine Measurable.sub measurable_const (Measurable.mul ?_ ?_)
  · exact Complex.continuous_ofReal.measurable.comp (measurable_const.div measurable_sqNorm)
  · exact (measurable_pi_apply i).mul ((continuous_star.measurable).comp (measurable_pi_apply j))

lemma measurable_hhUnitary {m : ℕ} : Measurable (hhUnitary (m := m)) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [hhUnitary, Matrix.smul_apply, smul_eq_mul]
  refine Measurable.mul ?_ ?_
  · exact ((continuous_star.measurable).comp (measurable_phase.comp (measurable_pi_apply 0))).neg
  · exact (measurable_householder.comp measurable_hhVec).eval_matrix

end Measurability

/-! ### The first Householder step -/

section Step

variable {k : ℕ}

/-- The Hermitian matrix with corner `a`, first column `v` (first row `v†`) and lower block `H`. -/
def blockOf (a : ℝ) (v : Fin k → ℂ) (H : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℂ :=
  fromBlocks (Matrix.of fun _ _ => (a : ℂ)) (Matrix.of fun _ j => star (v j))
    (Matrix.of fun i _ => v i) H

/-- `1 ⊕ Q`. -/
def blockDiag1 (Q : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℂ :=
  fromBlocks 1 0 0 Q

lemma blockDiag1_mem_unitaryGroup {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : Q ∈ unitaryGroup (Fin k) ℂ) : blockDiag1 Q ∈ unitaryGroup (Fin 1 ⊕ Fin k) ℂ := by
  rw [mem_unitaryGroup_iff] at hQ ⊢
  rw [blockDiag1, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [← star_eq_conjTranspose, hQ, fromBlocks_one]

/-- Conjugating the block matrix by `1 ⊕ Q` rotates the first column by `Q` and conjugates the
lower block. -/
lemma conj_blockOf (Q : Matrix (Fin k) (Fin k) ℂ) (a : ℝ) (v : Fin k → ℂ)
    (H : Matrix (Fin k) (Fin k) ℂ) :
    blockDiag1 Q * blockOf a v H * star (blockDiag1 Q) = blockOf a (Q *ᵥ v) (Q * H * star Q) := by
  rw [blockDiag1, blockOf, blockOf, star_eq_conjTranspose, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, star_eq_conjTranspose]
  congr 1
  ext i j
  simp [mul_apply, mulVec, dotProduct, conjTranspose_apply, mul_comm]

/-- **The first Householder step for the GUE.** Let `a`, `v`, `H` be random, with `H` a GUE
matrix independent of `(a, v)`, and consider the Hermitian matrix
`M = [[a, v†], [v, H]]`. The unitary `U = 1 ⊕ Q(v)`, with `Q(v)` the Householder unitary
(depending measurably on `v`), brings `M` to the form `[[a, ‖v‖ e₀†], [‖v‖ e₀, H']]` with
`H' = Q(v) H Q(v)†`; and `H'` is again a GUE matrix, independent of `(a, v)`. -/
theorem householder_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (a : Ω → ℝ) (v : Ω → Fin (m + 1) → ℂ) (H : Ω → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (ha : Measurable a) (hv : Measurable v) (hH : Measurable H)
    (hind : IndepFun (fun ω => (a ω, v ω)) H P) (hlaw : P.map H = gue (m + 1)) :
    (∀ ω, blockDiag1 (hhUnitary (v ω)) ∈ unitaryGroup (Fin 1 ⊕ Fin (m + 1)) ℂ) ∧
    (∀ ω, blockDiag1 (hhUnitary (v ω)) * blockOf (a ω) (v ω) (H ω) *
        star (blockDiag1 (hhUnitary (v ω)))
      = blockOf (a ω) (((√(sqNorm (v ω)) : ℝ) : ℂ) • (Pi.single 0 1 : Fin (m + 1) → ℂ))
          (hhUnitary (v ω) * H ω * star (hhUnitary (v ω)))) ∧
    P.map (fun ω => ((a ω, v ω), hhUnitary (v ω) * H ω * star (hhUnitary (v ω))))
      = (P.map fun ω => (a ω, v ω)).prod (gue (m + 1)) := by
  refine ⟨fun ω => blockDiag1_mem_unitaryGroup (hhUnitary_mem_unitaryGroup _), fun ω => ?_, ?_⟩
  · rw [conj_blockOf, hhUnitary_mulVec]
  · exact map_conj_eq_prod_gue (X := ℝ × (Fin (m + 1) → ℂ)) (Q := fun x => hhUnitary x.2)
      (ha.prodMk hv) hH hind hlaw (measurable_hhUnitary.comp measurable_snd)
      (fun x => hhUnitary_mem_unitaryGroup _)

end Step

/-! ### Block decomposition of a GUE matrix -/

section Blocks

variable {k : ℕ}

/-- The coordinates of `GUE_{k+1}` split into those of the first row/column and those of the
lower `k × k` block. -/
def liftIdx : (Unit ⊕ Fin k ⊕ Fin k) ⊕ HIdx k → HIdx (k + 1)
  | Sum.inl (Sum.inl _) => Sum.inl 0
  | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inl ⟨(0, i.succ), Fin.succ_pos i⟩)
  | Sum.inl (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr ⟨(0, i.succ), Fin.succ_pos i⟩)
  | Sum.inr (Sum.inl i) => Sum.inl i.succ
  | Sum.inr (Sum.inr (Sum.inl p)) =>
      Sum.inr (Sum.inl ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.mpr p.2⟩)
  | Sum.inr (Sum.inr (Sum.inr p)) =>
      Sum.inr (Sum.inr ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.mpr p.2⟩)

lemma liftIdx_injective : Function.Injective (liftIdx (k := k)) := by
  intro x y h
  rcases x with ((_ | i | i) | i | ⟨⟨i, i'⟩, hi⟩ | ⟨⟨i, i'⟩, hi⟩) <;>
  rcases y with ((_ | j | j) | j | ⟨⟨j, j'⟩, hj⟩ | ⟨⟨j, j'⟩, hj⟩) <;>
  simp_all [liftIdx, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

lemma liftIdx_surjective : Function.Surjective (liftIdx (k := k)) := by
  rintro (j | ⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩)
  · cases j using Fin.cases with
    | zero => exact ⟨Sum.inl (Sum.inl ()), rfl⟩
    | succ j => exact ⟨Sum.inr (Sum.inl j), rfl⟩
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd h (lt_irrefl _)
      | succ j => exact ⟨Sum.inl (Sum.inr (Sum.inl j)), rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd h (not_lt.mpr (Fin.zero_le _))
      | succ j => exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨(i, j), Fin.succ_lt_succ_iff.mp h⟩)), rfl⟩
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd h (lt_irrefl _)
      | succ j => exact ⟨Sum.inl (Sum.inr (Sum.inr j)), rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd h (not_lt.mpr (Fin.zero_le _))
      | succ j => exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨(i, j), Fin.succ_lt_succ_iff.mp h⟩)), rfl⟩

/-- The coordinate splitting as an equivalence. -/
def liftEquiv : (Unit ⊕ Fin k ⊕ Fin k) ⊕ HIdx k ≃ HIdx (k + 1) :=
  Equiv.ofBijective liftIdx ⟨liftIdx_injective, liftIdx_surjective⟩

/-- Splitting the coordinates is measure preserving: the coordinates of the first row/column and
those of the lower block are independent families of i.i.d. unit Gaussians. -/
lemma measurePreserving_splitCoords :
    MeasurePreserving
      (fun c : HIdx (k + 1) → ℝ =>
        ((fun r => c (liftIdx (Sum.inl r))), (fun h => c (liftIdx (Sum.inr h)))))
      (Measure.pi fun _ : HIdx (k + 1) => gaussianReal 0 1)
      ((Measure.pi fun _ : Unit ⊕ Fin k ⊕ Fin k => gaussianReal 0 1).prod
        (Measure.pi fun _ : HIdx k => gaussianReal 0 1)) := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : HIdx (k + 1) => gaussianReal 0 1)
    (liftEquiv (k := k))).symm
  have h2 := measurePreserving_sumPiEquivProdPi
    (fun _ : (Unit ⊕ Fin k ⊕ Fin k) ⊕ HIdx k => gaussianReal 0 1)
  convert h2.comp h1 using 1
  funext c
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply, liftEquiv,
    MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  exact ⟨rfl, rfl⟩

/-- The corner entry `Re M₀₀`. -/
def cornerOf (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : ℝ := (M 0 0).re

/-- The first column below the corner, `(M_{i+1,0})_i`. -/
def colOf (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Fin k → ℂ := fun i => M i.succ 0

/-- The lower `k × k` block `(M_{i+1,j+1})`. -/
def lowerOf (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  M.submatrix Fin.succ Fin.succ

/-- The index splitting `Fin (k+1) ≃ Fin 1 ⊕ Fin k`, `0 ↦ inl 0`, `i+1 ↦ inr i`. -/
def splitFin : Fin 1 ⊕ Fin k ≃ Fin (k + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv := by
    rintro (i | i)
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv := by
    intro i
    cases i using Fin.cases <;> simp

/-- A Hermitian matrix is the block matrix built from its corner, first column and lower block. -/
lemma submatrix_splitFin {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.IsHermitian) :
    M.submatrix splitFin splitFin = blockOf (cornerOf M) (colOf M) (lowerOf M) := by
  ext (i | i) (j | j)
  · simp only [submatrix_apply, splitFin, Equiv.coe_fn_mk, Sum.elim_inl, blockOf,
      fromBlocks_apply₁₁, of_apply, cornerOf]
    have := hM.apply 0 0
    apply Complex.ext
    · simp
    · have h' := congrArg Complex.im this
      simp at h'
      simp
      linarith
  · simp only [submatrix_apply, splitFin, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, blockOf,
      fromBlocks_apply₁₂, of_apply, colOf]
    rw [← hM.apply 0 j.succ]
  · simp [splitFin, blockOf, colOf]
  · simp [splitFin, blockOf, lowerOf]

lemma lowerOf_hermOfCoords (c : HIdx (k + 1) → ℝ) :
    lowerOf (hermOfCoords c) = hermOfCoords (fun h => c (liftIdx (Sum.inr h))) := by
  ext i j
  simp only [lowerOf, submatrix_apply, hermOfCoords, of_apply, Fin.succ_lt_succ_iff]
  split_ifs <;> rfl

lemma cornerOf_hermOfCoords (c : HIdx (k + 1) → ℝ) :
    cornerOf (hermOfCoords c) = c (liftIdx (Sum.inl (Sum.inl ()))) := by
  simp [cornerOf, hermOfCoords, liftIdx]

lemma colOf_hermOfCoords (c : HIdx (k + 1) → ℝ) (i : Fin k) :
    colOf (hermOfCoords c) i = ((c (liftIdx (Sum.inl (Sum.inr (Sum.inl i)))) : ℂ) -
      (c (liftIdx (Sum.inl (Sum.inr (Sum.inr i)))) : ℂ) * I) / √2 := by
  simp only [colOf, hermOfCoords, of_apply, not_lt.mpr (Fin.zero_le _), Fin.succ_pos,
    ↓reduceDIte, liftIdx]

end Blocks

/-! ### The first Householder step for a GUE matrix -/

section FirstStep

variable {m : ℕ}

/-- The corner and first column as functions of the first-row coordinates. -/
def cornerCol (r : Unit ⊕ Fin (m + 1) ⊕ Fin (m + 1) → ℝ) : ℝ × (Fin (m + 1) → ℂ) :=
  (r (Sum.inl ()), fun i => ((r (Sum.inr (Sum.inl i)) : ℂ) - (r (Sum.inr (Sum.inr i)) : ℂ) * I) / √2)

lemma measurable_cornerCol : Measurable (cornerCol (m := m)) := by
  unfold cornerCol
  refine (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun i => ?_)
  fun_prop

lemma cornerCol_hermOfCoords (c : HIdx (m + 2) → ℝ) :
    (cornerOf (hermOfCoords c), colOf (hermOfCoords c))
      = cornerCol (fun r => c (liftIdx (Sum.inl r))) := by
  refine Prod.ext (cornerOf_hermOfCoords c) ?_
  funext i
  exact colOf_hermOfCoords c i

/-- `‖v‖² = ½ ∑ (x_i² + y_i²)`: the squared norm of the first column is half a sum of `2(m+1)`
squared unit Gaussians, i.e. `‖v‖ = χ_{2(m+1)}/√2`. -/
lemma sqNorm_col (r : Unit ⊕ Fin (m + 1) ⊕ Fin (m + 1) → ℝ) :
    sqNorm (cornerCol r).2 =
      (∑ i, (r (Sum.inr (Sum.inl i)) ^ 2 + r (Sum.inr (Sum.inr i)) ^ 2)) / 2 := by
  rw [sqNorm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cornerCol]
  rw [normSq_div_sqrt2, sub_eq_add_neg, ← neg_mul, ← ofReal_neg, normSq_add_mul_I]
  ring

/-- **First Householder step of the Dumitriu–Edelman tridiagonalization of the GUE.**
Let `H = hermOfCoords c` with `c` i.i.d. unit Gaussians, so that `H` is an `(m+2) × (m+2)` GUE
matrix, and write it in block form with corner `a = H₀₀`, first column `v = (H_{i+1,0})` and lower
block `L`. With `Q(v)` the Householder unitary and `U = 1 ⊕ Q(v)`:
* `U` is unitary and `U H U† = [[a, ‖v‖ e₀†], [‖v‖ e₀, H']]` with `H' = Q(v) L Q(v)†`;
* `a ~ N(0,1)`, and `‖v‖² = ½ ∑_{i<2(m+1)} g_i²` for i.i.d. unit Gaussians `g_i`
  (`‖v‖ ~ χ_{2(m+1)}/√2`), these being coordinates of `c` disjoint from those of `L`;
* `H'` is a GUE matrix of size `m+1`, independent of `(a, v)`. -/
theorem gue_householder_first_step :
    let μ := Measure.pi fun _ : HIdx (m + 2) => gaussianReal 0 1
    let H := fun c : HIdx (m + 2) → ℝ => hermOfCoords c
    let a := fun c => cornerOf (H c)
    let v := fun c => colOf (H c)
    let H' := fun c => hhUnitary (v c) * lowerOf (H c) * star (hhUnitary (v c))
    μ.map H = gue (m + 2) ∧
    (∀ c, blockDiag1 (hhUnitary (v c)) ∈ unitaryGroup (Fin 1 ⊕ Fin (m + 1)) ℂ) ∧
    (∀ c, blockDiag1 (hhUnitary (v c)) * (H c).submatrix splitFin splitFin *
        star (blockDiag1 (hhUnitary (v c)))
      = blockOf (a c) (((√(sqNorm (v c)) : ℝ) : ℂ) • (Pi.single 0 1 : Fin (m + 1) → ℂ)) (H' c)) ∧
    μ.map a = gaussianReal 0 1 ∧
    (∀ c, sqNorm (v c) = (∑ i, (c (liftIdx (Sum.inl (Sum.inr (Sum.inl i)))) ^ 2 +
        c (liftIdx (Sum.inl (Sum.inr (Sum.inr i)))) ^ 2)) / 2) ∧
    μ.map (fun c => ((a c, v c), H' c)) = (μ.map fun c => (a c, v c)).prod (gue (m + 1)) := by
  intro μ H a v H'
  have hΦ := measurePreserving_splitCoords (k := m + 1)
  set μR := Measure.pi fun _ : Unit ⊕ Fin (m + 1) ⊕ Fin (m + 1) => gaussianReal 0 1
  set μH := Measure.pi fun _ : HIdx (m + 1) => gaussianReal 0 1
  have hav : (fun c => (a c, v c)) = fun c => cornerCol (fun r => c (liftIdx (Sum.inl r))) :=
    funext fun c => cornerCol_hermOfCoords c
  have hL : (fun c => lowerOf (H c)) = fun c => hermOfCoords (fun h => c (liftIdx (Sum.inr h))) :=
    funext fun c => lowerOf_hermOfCoords c
  have hjoint : μ.map (fun c => ((a c, v c), lowerOf (H c)))
      = (μR.map cornerCol).prod (gue (m + 1)) := by
    have : (fun c => ((a c, v c), lowerOf (H c)))
        = Prod.map cornerCol hermOfCoords ∘
          (fun c : HIdx (m + 2) → ℝ =>
            ((fun r => c (liftIdx (Sum.inl r))), (fun h => c (liftIdx (Sum.inr h))))) := by
      funext c
      simp only [Function.comp_apply, Prod.map]
      rw [← congrFun hav c, ← congrFun hL c]
    rw [this, ← Measure.map_map (measurable_cornerCol.prodMap measurable_hermOfCoords)
      hΦ.measurable, hΦ.map_eq, ← Measure.map_prod_map _ _ measurable_cornerCol
      measurable_hermOfCoords]
    rfl
  have hmarg : μ.map (fun c => (a c, v c)) = μR.map cornerCol := by
    rw [hav]
    have : (fun c : HIdx (m + 2) → ℝ => cornerCol (fun r => c (liftIdx (Sum.inl r))))
        = cornerCol ∘ Prod.fst ∘ (fun c : HIdx (m + 2) → ℝ =>
            ((fun r => c (liftIdx (Sum.inl r))), (fun h => c (liftIdx (Sum.inr h))))) := rfl
    rw [this, ← Measure.map_map measurable_cornerCol (measurable_fst.comp hΦ.measurable),
      ← Measure.map_map measurable_fst hΦ.measurable, hΦ.map_eq, Measure.map_fst_prod]
    simp
  have hmeasav : Measurable fun c => (a c, v c) := by
    rw [hav]
    exact measurable_cornerCol.comp (measurable_pi_iff.mpr fun r => measurable_pi_apply _)
  have hmeasL : Measurable fun c => lowerOf (H c) := by
    rw [hL]
    exact measurable_hermOfCoords.comp (measurable_pi_iff.mpr fun r => measurable_pi_apply _)
  have hlawL : μ.map (fun c => lowerOf (H c)) = gue (m + 1) := by
    have := congrArg (fun ν => ν.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd (hmeasav.prodMk hmeasL), Measure.map_snd_prod] at this
    simp only [measure_univ, one_smul] at this
    exact this
  have hind : IndepFun (fun c => (a c, v c)) (fun c => lowerOf (H c)) μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hmeasav.aemeasurable hmeasL.aemeasurable, hlawL,
      hmarg]
    exact hjoint
  have hstep := householder_step (P := μ) (fun c => a c) v (fun c => lowerOf (H c))
    (measurable_fst.comp hmeasav) (measurable_snd.comp hmeasav) hmeasL hind hlawL
  refine ⟨rfl, hstep.1, fun c => ?_, ?_, fun c => ?_, hstep.2.2⟩
  · rw [submatrix_splitFin (isHermitian_hermOfCoords c)]
    exact hstep.2.1 c
  · have : a = (fun x : HIdx (m + 2) → ℝ => x (Sum.inl 0)) := by
      funext c
      exact cornerOf_hermOfCoords c
    rw [this]
    have h := Measure.pi_map_eval (μ := fun _ : HIdx (m + 2) => gaussianReal 0 1) (Sum.inl 0)
    simp only [measure_univ, Finset.prod_const_one, one_smul] at h
    exact h
  · have := congrArg Prod.snd (cornerCol_hermOfCoords c)
    simp only at this
    change sqNorm (colOf (hermOfCoords c)) = _
    rw [this, sqNorm_col]

end FirstStep


end

end MellinAveraging.GUE

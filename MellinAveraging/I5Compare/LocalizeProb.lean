import MellinAveraging.I5Compare.LocalizeDet

/-!
# Localization of the thermal product: the random matrix (PROOF_I5prime.md §7, steps 2–3)

For `G = randTri x` the row sums of `|G|` are `≤ M(x) + 2√(i+1)` (`rowAbs_randTri_le`) with the
noise level `M = max_i |g_i| + 2 max_j |b_j - √(j+1)|` (`noiseM`). With `x₀ = ⌊L/4⌋`, `k = ⌊L/8⌋`,
`R = [0, x₀ + 2k)` (`2√|R| ≤ 1.5√L`) the deterministic localization gives

  `deepErr ≤ D · e^{3TM}`, `D = 2nL^{n+1}(2^{-k}e^{8T√L} + e^{-b√L/2})` (`deepErr_randTri_le`),

`T = Σ τ_a`, `b ≤ τ_a`. For sub-Gaussian bonds (`BondDev`: `E e^{s|b_j - √(j+1)|} ≤ 3e^{4s²}`) and
`N(0,1)` diagonal, `E e^{sM} ≤ 6L e^{64s²}`, hence (`integral_deepErr_sq_le`)

  `E deepErr² ≤ D² · 6L e^{2304 T²}`.
-/

open Finset Matrix MeasureTheory ProbabilityTheory NormedSpace

noncomputable section

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

variable {L : ℕ}

/-! ### The random tridiagonal matrix -/

lemma randTri_transpose (x : Fin L ⊕ Fin L → ℝ) : (randTri x)ᵀ = randTri x :=
  tridiag_transpose _ _

lemma isTri_randTri (x : Fin L ⊕ Fin L → ℝ) : IsTri (randTri x) := fun i j h => by
  have h1 : i ≠ j := by rintro rfl; omega
  have h2 : ¬((j : ℕ) = i + 1) := by omega
  have h3 : ¬((i : ℕ) = j + 1) := by omega
  simp [randTri, tridiag, hopStep, h1, h2, h3]

/-- Largest diagonal entry `max_i |g_i|`. -/
def gMax (x : Fin L ⊕ Fin L → ℝ) : ℝ := ⨆ i : Fin L, |x (Sum.inl i)|

/-- Largest bond deviation `max_j |b_j - √(j+1)|`. -/
def bDev (x : Fin L ⊕ Fin L → ℝ) : ℝ := ⨆ j : Fin L, |x (Sum.inr j) - √((j : ℝ) + 1)|

/-- The noise level `M = max|g| + 2 max|b - √(j+1)|`. -/
def noiseM (x : Fin L ⊕ Fin L → ℝ) : ℝ := gMax x + 2 * bDev x

lemma le_gMax (x : Fin L ⊕ Fin L → ℝ) (i : Fin L) : |x (Sum.inl i)| ≤ gMax x :=
  le_ciSup (f := fun i : Fin L => |x (Sum.inl i)|) (Set.finite_range _).bddAbove i

lemma le_bDev (x : Fin L ⊕ Fin L → ℝ) (j : Fin L) :
    |x (Sum.inr j) - √((j : ℝ) + 1)| ≤ bDev x :=
  le_ciSup (f := fun j : Fin L => |x (Sum.inr j) - √((j : ℝ) + 1)|)
    (Set.finite_range _).bddAbove j

lemma gMax_nonneg (x : Fin L ⊕ Fin L → ℝ) : 0 ≤ gMax x :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma bDev_nonneg (x : Fin L ⊕ Fin L → ℝ) : 0 ≤ bDev x :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma noiseM_nonneg (x : Fin L ⊕ Fin L → ℝ) : 0 ≤ noiseM x := by
  unfold noiseM; linarith [gMax_nonneg x, bDev_nonneg x]

lemma abs_extBond_le (x : Fin L ⊕ Fin L → ℝ) (j : ℕ) :
    |extBond (bondOf x) j| ≤ bDev x + √((j : ℝ) + 1) := by
  unfold extBond
  split_ifs with h
  · have h1 := le_bDev x ⟨j, h⟩
    have h2 := abs_sub_abs_le_abs_sub (x (Sum.inr ⟨j, h⟩)) (√((j : ℝ) + 1))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    simp only [bondOf]
    linarith
  · simp only [abs_zero]
    linarith [bDev_nonneg x, Real.sqrt_nonneg ((j : ℝ) + 1)]

lemma sum_ite_le_of_subsingleton (P : Fin L → Prop) [DecidablePred P]
    (hP : ∀ j j', P j → P j' → j = j') {C : ℝ} (hC : 0 ≤ C) :
    ∑ j, (if P j then C else 0) ≤ C := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have h1 : (Finset.univ.filter P).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      hP a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have h2 : ((Finset.univ.filter P).card : ℝ) ≤ 1 := by exact_mod_cast h1
  nlinarith

/-- **Row sums of the random tridiagonal matrix.** -/
lemma rowAbs_randTri_le (x : Fin L ⊕ Fin L → ℝ) (i : Fin L) :
    rowAbs (randTri x) i ≤ noiseM x + 2 * √((i : ℝ) + 1) := by
  have key : ∀ j : Fin L, |randTri x i j| ≤ (if j = i then |diagOf x i| else 0) +
      (if (j : ℕ) = i + 1 then |extBond (bondOf x) i| else 0) +
      (if (i : ℕ) = j + 1 then |extBond (bondOf x) (i - 1)| else 0) := by
    intro j
    simp only [randTri, tridiag, hopStep]
    by_cases h1 : i = j
    · subst h1; simp
    · have h1' : j ≠ i := Ne.symm h1
      rw [ite_eq_right h1, ite_eq_right h1']
      by_cases h2 : (j : ℕ) = i + 1
      · have h3 : ¬((i : ℕ) = j + 1) := by omega
        rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right h3]
        simp
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : (i : ℕ) = j + 1
        · have h4 : (j : ℕ) = i - 1 := by omega
          rw [ite_eq_left h3, ite_eq_left h3, h4]
          simp
        · rw [ite_eq_right h3, ite_eq_right h3]
          simp
  have hb1 := abs_extBond_le x i
  have hb2 := abs_extBond_le x (i - 1)
  have hg := le_gMax x i
  have hs : √(((i - 1 : ℕ) : ℝ) + 1) ≤ √((i : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by have : ((i - 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast Nat.sub_le _ _
                          linarith)
  have hS1 : ∑ j : Fin L, (if (j : ℕ) = i + 1 then |extBond (bondOf x) i| else 0) ≤
      |extBond (bondOf x) i| :=
    sum_ite_le_of_subsingleton _ (fun j j' h h' => Fin.ext (by omega)) (abs_nonneg _)
  have hS2 : ∑ j : Fin L, (if (i : ℕ) = j + 1 then |extBond (bondOf x) (i - 1)| else 0) ≤
      |extBond (bondOf x) (i - 1)| :=
    sum_ite_le_of_subsingleton _ (fun j j' h h' => Fin.ext (by omega)) (abs_nonneg _)
  have hS0 : ∑ j : Fin L, (if j = i then |diagOf x i| else 0) = |diagOf x i| := by simp
  calc rowAbs (randTri x) i ≤ ∑ j : Fin L, ((if j = i then |diagOf x i| else 0) +
      (if (j : ℕ) = i + 1 then |extBond (bondOf x) i| else 0) +
      (if (i : ℕ) = j + 1 then |extBond (bondOf x) (i - 1)| else 0)) :=
        Finset.sum_le_sum fun j _ => key j
    _ ≤ |diagOf x i| + |extBond (bondOf x) i| + |extBond (bondOf x) (i - 1)| := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hS0]
        linarith
    _ ≤ noiseM x + 2 * √((i : ℝ) + 1) := by
        unfold noiseM
        simp only [diagOf] at *
        linarith

/-! ### The pointwise bound -/

/-- **Pointwise localization bound for the random matrix**:
`deepErr ≤ 2nL^{n+1}(2^{-k}e^{8T√L} + e^{-b√L/2}) e^{3TM}`, `k = ⌊L/8⌋`, `T = Σ τ_a`. -/
theorem deepErr_randTri_le {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) {b : ℝ}
    (hb : ∀ a, b ≤ τ a) (hL : 1 ≤ L) (x : Fin L ⊕ Fin L → ℝ) :
    deepErr τ (2 * √(L : ℝ)) (randTri x) ≤
      2 * n * (L : ℝ) ^ (n + 1) * ((1 / 2) ^ (L / 8) * Real.exp (8 * (∑ a, τ a) * √(L : ℝ)) +
        Real.exp (-(b * √(L : ℝ) / 2))) * Real.exp (3 * (∑ a, τ a) * noiseM x) := by
  set m := noiseM x with hmdef
  set T := ∑ a, τ a with hTdef
  set k := L / 8 with hkdef
  set r := edgeCut L + 2 * k with hrdef
  set sL := √(L : ℝ) with hsLdef
  have hm : 0 ≤ m := noiseM_nonneg x
  have hsL : 0 ≤ sL := Real.sqrt_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hτT : ∀ a, τ a ≤ T := fun a =>
    Finset.single_le_sum (fun a _ => hτ a) (Finset.mem_univ a)
  have hT : 0 ≤ T := Finset.sum_nonneg fun a _ => hτ a
  have hr2 : (r : ℝ) ≤ (L : ℝ) / 2 := by
    have : r ≤ L / 2 := by simp only [r, k, edgeCut]; omega
    calc (r : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ (L : ℝ) / 2 := by exact_mod_cast Nat.cast_div_le
  have hsr : √(r : ℝ) ≤ 3 / 4 * sL := by
    rw [show (3 / 4 : ℝ) * sL = √((3 / 4 * sL) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, hsLdef, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have hνi : ∀ i : Fin L, rowAbs (randTri x) i ≤ m + 2 * sL := fun i => by
    refine (rowAbs_randTri_le x i).trans ?_
    have : √((i : ℝ) + 1) ≤ sL := Real.sqrt_le_sqrt (by
      have := i.isLt
      have : ((i : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast this
      linarith)
    linarith
  have hμi : ∀ i : Fin L, (i : ℕ) < r → rowAbs (randTri x) i ≤ m + 2 * √(r : ℝ) :=
    fun i hi => by
      refine (rowAbs_randTri_le x i).trans ?_
      have : √((i : ℝ) + 1) ≤ √(r : ℝ) := Real.sqrt_le_sqrt (by
        have : ((i : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast hi
        linarith)
      linarith
  have h := deepErr_le (randTri_transpose x) (isTri_randTri x) hτ (2 * sL) (by positivity) hνi
    k r le_rfl (by positivity) hμi
  refine h.trans ?_
  have habsc : |2 * sL| = 2 * sL := abs_of_nonneg (by positivity)
  rw [habsc]
  -- the product over the loops
  have hprod : ∏ a, max 1 ((L : ℝ) * Real.exp (τ a * (m + 2 * sL - 2 * sL))) =
      (L : ℝ) ^ n * Real.exp (T * m) := by
    have e : ∀ a, max 1 ((L : ℝ) * Real.exp (τ a * (m + 2 * sL - 2 * sL))) =
        L * Real.exp (τ a * m) := fun a => by
      rw [show m + 2 * sL - 2 * sL = m by ring]
      apply max_eq_right
      have : 1 ≤ Real.exp (τ a * m) := Real.one_le_exp (mul_nonneg (hτ a) hm)
      nlinarith
    rw [Finset.prod_congr rfl fun a _ => e a, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, hTdef, Finset.sum_mul]
  rw [hprod]
  set D := (1 / 2 : ℝ) ^ k * Real.exp (8 * T * sL) + Real.exp (-(b * sL / 2)) with hDdef
  have hterm : ∀ a, 2 * L * ((1 / 2) ^ k * Real.exp (2 * (τ a * (m + 2 * sL + 2 * sL)))) +
      2 * L * Real.exp (τ a * (m + 2 * √(r : ℝ) - 2 * sL)) ≤
        2 * L * D * Real.exp (2 * T * m) := fun a => by
    have e1 : Real.exp (2 * (τ a * (m + 2 * sL + 2 * sL))) ≤
        Real.exp (8 * T * sL) * Real.exp (2 * T * m) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right (hτT a) hm, mul_le_mul_of_nonneg_right (hτT a) hsL]
    have e2 : Real.exp (τ a * (m + 2 * √(r : ℝ) - 2 * sL)) ≤
        Real.exp (-(b * sL / 2)) * Real.exp (2 * T * m) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : τ a * (2 * √(r : ℝ) - 2 * sL) ≤ τ a * (-(sL / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (hτ a)
      nlinarith [mul_le_mul_of_nonneg_right (hτT a) hm, mul_le_mul_of_nonneg_right (hb a) hsL,
        mul_nonneg hT hm]
    have hk0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    have hL0 : (0 : ℝ) ≤ 2 * L := by positivity
    calc 2 * L * ((1 / 2) ^ k * Real.exp (2 * (τ a * (m + 2 * sL + 2 * sL)))) +
          2 * L * Real.exp (τ a * (m + 2 * √(r : ℝ) - 2 * sL))
        ≤ 2 * L * ((1 / 2) ^ k * (Real.exp (8 * T * sL) * Real.exp (2 * T * m))) +
          2 * L * (Real.exp (-(b * sL / 2)) * Real.exp (2 * T * m)) := by gcongr
      _ = 2 * L * D * Real.exp (2 * T * m) := by rw [hDdef]; ring
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hP : 0 ≤ (L : ℝ) ^ n * Real.exp (T * m) := by positivity
  calc (∑ a, (2 * L * ((1 / 2) ^ k * Real.exp (2 * (τ a * (m + 2 * sL + 2 * sL)))) +
        2 * L * Real.exp (τ a * (m + 2 * √(r : ℝ) - 2 * sL)))) * ((L : ℝ) ^ n * Real.exp (T * m))
      ≤ (n * (2 * L * D * Real.exp (2 * T * m))) * ((L : ℝ) ^ n * Real.exp (T * m)) :=
        mul_le_mul_of_nonneg_right hsum hP
    _ = 2 * n * (L : ℝ) ^ (n + 1) * D * Real.exp (3 * T * m) := by
        rw [show 3 * T * m = 2 * T * m + T * m by ring, Real.exp_add, pow_succ]
        ring

/-! ### Exponential moments -/

/-- Sub-Gaussian deviations of the bonds from `√(j+1)`. -/
def BondDev (ν : Fin L → Measure ℝ) : Prop :=
  ∀ (j : Fin L) (s : ℝ), 0 ≤ s →
    Integrable (fun y => Real.exp (s * |y - √((j : ℝ) + 1)|)) (ν j) ∧
      ∫ y, Real.exp (s * |y - √((j : ℝ) + 1)|) ∂(ν j) ≤ 3 * Real.exp (4 * s ^ 2)

/-- `E e^{s|y - m|} ≤ 2 e^{v s²/2}` under `N(m, v)`. -/
lemma gaussianReal_exp_abs (m : ℝ) (v : NNReal) (s : ℝ) :
    Integrable (fun y => Real.exp (s * |y - m|)) (gaussianReal m v) ∧
      ∫ y, Real.exp (s * |y - m|) ∂(gaussianReal m v) ≤ 2 * Real.exp (v * s ^ 2 / 2) := by
  have hmgf : ∀ t, ∫ y, Real.exp (t * y) ∂(gaussianReal m v) = Real.exp (m * t + v * t ^ 2 / 2) :=
    fun t => by
      have := congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) t
      simpa [mgf] using this
  have hi : ∀ t, Integrable (fun y => Real.exp (t * y)) (gaussianReal m v) :=
    fun t => integrable_exp_mul_gaussianReal t
  have hg : Integrable (fun y => Real.exp (-(s * m)) * Real.exp (s * y) +
      Real.exp (s * m) * Real.exp (-s * y)) (gaussianReal m v) :=
    ((hi s).const_mul _).add ((hi (-s)).const_mul _)
  have hle : ∀ y, Real.exp (s * |y - m|) ≤ Real.exp (-(s * m)) * Real.exp (s * y) +
      Real.exp (s * m) * Real.exp (-s * y) := by
    intro y
    rw [← Real.exp_add, ← Real.exp_add]
    rcases le_total m y with h | h
    · have e1 : s * |y - m| = -(s * m) + s * y := by rw [abs_of_nonneg (by linarith)]; ring
      rw [e1]; linarith [Real.exp_pos (s * m + -s * y)]
    · have e1 : s * |y - m| = s * m + -s * y := by rw [abs_of_nonpos (by linarith)]; ring
      rw [e1]; linarith [Real.exp_pos (-(s * m) + s * y)]
  have hint : Integrable (fun y => Real.exp (s * |y - m|)) (gaussianReal m v) :=
    hg.mono' (by fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle y)
  refine ⟨hint, (integral_mono hint hg hle).trans (le_of_eq ?_)⟩
  rw [integral_add ((hi s).const_mul _) ((hi (-s)).const_mul _), integral_const_mul,
    integral_const_mul, hmgf, hmgf, ← Real.exp_add, ← Real.exp_add,
    show -(s * m) + (m * s + v * s ^ 2 / 2) = v * s ^ 2 / 2 by ring,
    show s * m + (m * -s + v * (-s) ^ 2 / 2) = v * s ^ 2 / 2 by ring]
  ring

lemma gaussianReal_exp_abs_le (m : ℝ) {v : NNReal} (hv : (v : ℝ) ≤ 8) (s : ℝ) :
    Integrable (fun y => Real.exp (s * |y - m|)) (gaussianReal m v) ∧
      ∫ y, Real.exp (s * |y - m|) ∂(gaussianReal m v) ≤ 3 * Real.exp (4 * s ^ 2) := by
  obtain ⟨h1, h2⟩ := gaussianReal_exp_abs m v s
  refine ⟨h1, h2.trans ?_⟩
  have : Real.exp (v * s ^ 2 / 2) ≤ Real.exp (4 * s ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])
  linarith [Real.exp_pos (v * s ^ 2 / 2)]

lemma bondDev_W : BondDev (bondLawW (L := L)) := fun j s _ => by
  have := gaussianReal_exp_abs_le (√((j : ℝ) + 1)) (v := 1 / 4) (by norm_num) s
  simpa [bondLawW] using this

lemma bondDev_DE : BondDev (bondLawDE (L := L)) := fun j s hs => by
  have hJ : 1 ≤ (j : ℕ) + 1 := by omega
  have e : √(((j : ℕ) + 1 : ℕ) : ℝ) = √((j : ℝ) + 1) := by push_cast; rfl
  refine ⟨?_, ?_⟩
  · have := integrable_exp_mul_abs_sub_sqrt_chiLaw ((j : ℕ) + 1) hs
    rw [e] at this
    simpa [bondLawDE] using this
  · have := integral_exp_mul_abs_sub_sqrt_chiLaw_le hJ hs
    rw [e] at this
    simpa [bondLawDE] using this

/-- `e^{a+b} ≤ e^{2a} + e^{2b}`. -/
lemma exp_add_le_exp_two_mul_add (a b : ℝ) :
    Real.exp (a + b) ≤ Real.exp (2 * a) + Real.exp (2 * b) := by
  rw [Real.exp_add, two_mul, two_mul, Real.exp_add, Real.exp_add]
  nlinarith [sq_nonneg (Real.exp a - Real.exp b), Real.exp_pos a, Real.exp_pos b]

/-- The integrable majorant of `e^{sM}`. -/
def noiseDom (s : ℝ) (x : Fin L ⊕ Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, Real.exp (2 * s * |x (Sum.inl i)|) +
    ∑ j : Fin L, Real.exp (4 * s * |x (Sum.inr j) - √((j : ℝ) + 1)|)

lemma exp_noiseM_le (hL : 1 ≤ L) {s : ℝ} (_hs : 0 ≤ s) (x : Fin L ⊕ Fin L → ℝ) :
    Real.exp (s * noiseM x) ≤ noiseDom s x := by
  have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin L => |x (Sum.inl i)|)
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite
    (f := fun j : Fin L => |x (Sum.inr j) - √((j : ℝ) + 1)|)
  have e : s * noiseM x = s * gMax x + 2 * s * bDev x := by unfold noiseM; ring
  rw [e]
  refine (exp_add_le_exp_two_mul_add _ _).trans (add_le_add ?_ ?_)
  · rw [gMax, ← hi₀]
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun i : Fin L =>
      Real.exp (2 * s * |x (Sum.inl i)|)) (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀))
    ring_nf
  · rw [bDev, ← hj₀]
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun j : Fin L =>
      Real.exp (4 * s * |x (Sum.inr j) - √((j : ℝ) + 1)|)) (fun j _ => (Real.exp_pos _).le)
      (Finset.mem_univ j₀))
    ring_nf

lemma noiseDom_integrable_le {ν : Fin L → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    (hν : BondDev ν) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (noiseDom s) (jointLaw diagLaw ν) ∧
      ∫ x, noiseDom s x ∂(jointLaw diagLaw ν) ≤ 6 * L * Real.exp (64 * s ^ 2) := by
  have hd : ∀ i : Fin L, Integrable (fun y => Real.exp (2 * s * |y|)) (diagLaw i) ∧
      ∫ y, Real.exp (2 * s * |y|) ∂(diagLaw i) ≤ 3 * Real.exp (4 * (2 * s) ^ 2) := fun i => by
    simpa [diagLaw] using gaussianReal_exp_abs_le 0 (v := 1) (by norm_num) (2 * s)
  have hb : ∀ j : Fin L, Integrable (fun y => Real.exp (4 * s * |y - √((j : ℝ) + 1)|)) (ν j) ∧
      ∫ y, Real.exp (4 * s * |y - √((j : ℝ) + 1)|) ∂(ν j) ≤ 3 * Real.exp (4 * (4 * s) ^ 2) :=
    fun j => hν j (4 * s) (by positivity)
  have hdi : ∀ i : Fin L, Integrable (fun x : Fin L ⊕ Fin L → ℝ =>
      Real.exp (2 * s * |x (Sum.inl i)|)) (jointLaw diagLaw ν) := fun i => by
    unfold jointLaw
    exact integrable_comp_eval (μ := Sum.elim diagLaw ν) (i := Sum.inl i)
      (f := fun y => Real.exp (2 * s * |y|)) (hd i).1
  have hbi : ∀ j : Fin L, Integrable (fun x : Fin L ⊕ Fin L → ℝ =>
      Real.exp (4 * s * |x (Sum.inr j) - √((j : ℝ) + 1)|)) (jointLaw diagLaw ν) := fun j => by
    unfold jointLaw
    exact integrable_comp_eval (μ := Sum.elim diagLaw ν) (i := Sum.inr j)
      (f := fun y => Real.exp (4 * s * |y - √((j : ℝ) + 1)|)) (hb j).1
  have hI1 := integrable_finsetSum (Finset.univ : Finset (Fin L)) fun i _ => hdi i
  have hI2 := integrable_finsetSum (Finset.univ : Finset (Fin L)) fun j _ => hbi j
  refine ⟨?_, ?_⟩
  · unfold noiseDom
    exact hI1.add hI2
  · have hdv : ∀ i : Fin L, ∫ x, Real.exp (2 * s * |x (Sum.inl i)|) ∂(jointLaw diagLaw ν) ≤
        3 * Real.exp (16 * s ^ 2) := fun i => by
      have e : ∫ x, Real.exp (2 * s * |x (Sum.inl i)|) ∂(jointLaw diagLaw ν) =
          ∫ y, Real.exp (2 * s * |y|) ∂(diagLaw i) := by
        unfold jointLaw
        exact integral_comp_eval (μ := Sum.elim diagLaw ν) (i := Sum.inl i)
          (f := fun y => Real.exp (2 * s * |y|)) (by fun_prop)
      rw [e]
      calc _ ≤ 3 * Real.exp (4 * (2 * s) ^ 2) := (hd i).2
        _ = 3 * Real.exp (16 * s ^ 2) := by ring_nf
    have hbv : ∀ j : Fin L, ∫ x, Real.exp (4 * s * |x (Sum.inr j) - √((j : ℝ) + 1)|)
        ∂(jointLaw diagLaw ν) ≤ 3 * Real.exp (64 * s ^ 2) := fun j => by
      have e : ∫ x, Real.exp (4 * s * |x (Sum.inr j) - √((j : ℝ) + 1)|) ∂(jointLaw diagLaw ν) =
          ∫ y, Real.exp (4 * s * |y - √((j : ℝ) + 1)|) ∂(ν j) := by
        unfold jointLaw
        exact integral_comp_eval (μ := Sum.elim diagLaw ν) (i := Sum.inr j)
          (f := fun y => Real.exp (4 * s * |y - √((j : ℝ) + 1)|)) (by fun_prop)
      rw [e]
      calc _ ≤ 3 * Real.exp (4 * (4 * s) ^ 2) := (hb j).2
        _ = 3 * Real.exp (64 * s ^ 2) := by ring_nf
    have h16 : Real.exp (16 * s ^ 2) ≤ Real.exp (64 * s ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])
    unfold noiseDom
    rw [integral_add hI1 hI2, integral_finsetSum _ fun i _ => hdi i,
      integral_finsetSum _ fun j _ => hbi j]
    calc ∑ i : Fin L, ∫ x, Real.exp (2 * s * |x (Sum.inl i)|) ∂(jointLaw diagLaw ν) +
          ∑ j : Fin L, ∫ x, Real.exp (4 * s * |x (Sum.inr j) - √((j : ℝ) + 1)|)
            ∂(jointLaw diagLaw ν)
        ≤ ∑ _i : Fin L, 3 * Real.exp (64 * s ^ 2) + ∑ _j : Fin L, 3 * Real.exp (64 * s ^ 2) :=
          add_le_add (Finset.sum_le_sum fun i _ => (hdv i).trans (by linarith))
            (Finset.sum_le_sum fun j _ => hbv j)
      _ = 6 * L * Real.exp (64 * s ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### Measurability -/

lemma continuous_randTri : Continuous fun x : Fin L ⊕ Fin L → ℝ => randTri x := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold randTri tridiag hopStep extBond diagOf bondOf
  split_ifs <;> fun_prop

lemma continuous_edgeComp_randTri :
    Continuous fun x : Fin L ⊕ Fin L → ℝ => edgeComp (randTri x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [edgeComp, of_apply]
  exact (continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp
    continuous_randTri))).mul continuous_const

lemma measurable_thermProd_comp {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {n : ℕ} (τ : Fin n → ℝ) (c : ℝ)
    {F : X → Matrix (Fin L) (Fin L) ℝ} (hF : Continuous F) :
    Measurable fun x => thermProd τ c (F x) := by
  refine measurable_of_tendsto_metrizable (f := fun K x => thermK τ c K (F x)) (fun K => ?_) ?_
  · refine Continuous.measurable ?_
    unfold thermK
    refine continuous_finsetProd _ fun a _ => continuous_finsetSum _ fun k _ => ?_
    exact continuous_const.mul ((hF.pow k).matrix_trace)
  · exact tendsto_pi_nhds.2 fun x => tendsto_thermK τ c (F x)

lemma measurable_deepErr_randTri {n : ℕ} (τ : Fin n → ℝ) (c : ℝ) :
    Measurable fun x : Fin L ⊕ Fin L → ℝ => deepErr τ c (randTri x) := by
  unfold deepErr
  exact ((measurable_thermProd_comp τ c continuous_randTri).sub
    (measurable_thermProd_comp τ c continuous_edgeComp_randTri)).abs

/-! ### The second moment -/

/-- **Second moment of the localization error**: for `N(0,1)` diagonal and sub-Gaussian bonds,
`E deepErr² ≤ D² · 6L e^{2304T²}`. -/
theorem integral_deepErr_sq_le {ν : Fin L → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    (hν : BondDev ν) {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) {b : ℝ} (hb : ∀ a, b ≤ τ a)
    (hL : 1 ≤ L) :
    Integrable (fun x => deepErr τ (2 * √(L : ℝ)) (randTri x) ^ 2) (jointLaw diagLaw ν) ∧
      ∫ x, deepErr τ (2 * √(L : ℝ)) (randTri x) ^ 2 ∂(jointLaw diagLaw ν) ≤
        (2 * n * (L : ℝ) ^ (n + 1) * ((1 / 2) ^ (L / 8) * Real.exp (8 * (∑ a, τ a) * √(L : ℝ)) +
          Real.exp (-(b * √(L : ℝ) / 2)))) ^ 2 *
          (6 * L * Real.exp (2304 * (∑ a, τ a) ^ 2)) := by
  set T := ∑ a, τ a with hTdef
  have hT : 0 ≤ T := Finset.sum_nonneg fun a _ => hτ a
  set D := 2 * n * (L : ℝ) ^ (n + 1) * ((1 / 2) ^ (L / 8) * Real.exp (8 * T * √(L : ℝ)) +
    Real.exp (-(b * √(L : ℝ) / 2))) with hDdef
  have hD : 0 ≤ D := by positivity
  have hpt : ∀ x : Fin L ⊕ Fin L → ℝ,
      deepErr τ (2 * √(L : ℝ)) (randTri x) ^ 2 ≤ D ^ 2 * noiseDom (6 * T) x := by
    intro x
    have h1 := deepErr_randTri_le hτ hb hL x
    have h0 : 0 ≤ deepErr τ (2 * √(L : ℝ)) (randTri x) := abs_nonneg _
    have h2 := exp_noiseM_le hL (s := 6 * T) (by positivity) x
    calc deepErr τ (2 * √(L : ℝ)) (randTri x) ^ 2
        ≤ (D * Real.exp (3 * T * noiseM x)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = D ^ 2 * Real.exp (6 * T * noiseM x) := by
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ D ^ 2 * noiseDom (6 * T) x := mul_le_mul_of_nonneg_left h2 (by positivity)
  obtain ⟨hI, hV⟩ := noiseDom_integrable_le hν (s := 6 * T) (by positivity)
  have hmeas : AEStronglyMeasurable (fun x => deepErr τ (2 * √(L : ℝ)) (randTri x) ^ 2)
      (jointLaw diagLaw ν) :=
    ((measurable_deepErr_randTri τ _).pow_const 2).aestronglyMeasurable
  have hInt : Integrable (fun x => deepErr τ (2 * √(L : ℝ)) (randTri x) ^ 2)
      (jointLaw diagLaw ν) :=
    (hI.const_mul (D ^ 2)).mono' hmeas (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x)
  refine ⟨hInt, ?_⟩
  calc ∫ x, deepErr τ (2 * √(L : ℝ)) (randTri x) ^ 2 ∂(jointLaw diagLaw ν)
      ≤ ∫ x, D ^ 2 * noiseDom (6 * T) x ∂(jointLaw diagLaw ν) :=
        integral_mono hInt (hI.const_mul _) hpt
    _ = D ^ 2 * ∫ x, noiseDom (6 * T) x ∂(jointLaw diagLaw ν) := integral_const_mul _ _
    _ ≤ D ^ 2 * (6 * L * Real.exp (64 * (6 * T) ^ 2)) :=
        mul_le_mul_of_nonneg_left hV (by positivity)
    _ = D ^ 2 * (6 * L * Real.exp (2304 * T ^ 2)) := by ring_nf

end MellinAveraging.I5Compare

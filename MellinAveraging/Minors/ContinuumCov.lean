import MellinAveraging.Minors.DeterminantalCov
import MellinAveraging.ThermalMoments.Partition

/-!
# The connected expansion for a continuous two-level determinantal process (App. A.2)

The eigenvalues `λ ∈ ℝ^r` of a corner `G_r` and `λ' ∈ ℝ^{r'}` of a larger corner `G_{r'}` of one
GUE array form a two-level determinantal process (Johansson–Nordenstam,
`Literature.JohanssonNordenstamGUEMinors`): the joint correlation functions are block determinants
of a kernel with diagonal blocks `K₁₁ = K_r`, `K₂₂ = K_{r'}` and off-diagonal blocks `K₁₂`, `K₂₁`
(eq:minorkernel). This file proves the covariance mechanism of App. A.2 for such a process on `ℝ`:

* the product of linear statistics at each level is grouped by coincident indices (set
  partitions, `ThermalMoments.prod_sum_eq_sum_finpartition`);
* the correlation identities turn the moments into integrals of block determinants;
* the covariance is the integral of `det[[A,B],[C,D]] - det A · det D`, and every term of its
  Leibniz expansion contains an entry of each off-diagonal block ("there and back");
* with envelopes `|K₁₁| ≤ √m₁ √m₁`, `|K₂₂| ≤ √m₂ √m₂`, `|K₁₂| ≤ b √m₁ √m₂`, `|K₂₁| ≤ c √m₂ √m₁`, every
  crossing term is `≤ b c ∏ m`, and the integrals factorize into one-point thermal integrals
  `∫ |f_β| m`.

## Main statements

* `abs_det_le_env`: `|det N| ≤ N! ∏ M` if `|N_{zw}| ≤ √M_z √M_w`.
* `abs_det_fromBlocks_sub_le_env`: `|det [[A,B],[C,D]] - det A det D| ≤ N! · b · c · ∏ M` for
  envelope-bounded blocks with off-diagonal factors `b, c ∈ [0, 1]`.
* `TwoLevelCorrelation`, `OneLevelCorrelation`: the continuum correlation identities (hypotheses;
  the two-level one is the shape of `Literature.JohanssonNordenstamGUEMinors`, the one-level ones
  are Gaudin–Mehta).
* `abs_cov_prod_linStat_le`: for `X = ∏_{a<n} ∑_i f_a(λ_i)`, `Y = ∏_{b<n'} ∑_j g_b(λ'_j)`,
  `|Cov(X, Y)| ≤ ∑_{π₁, π₂} (|π₁|+|π₂|)! · b · c · ∏_{β ∈ π₁} ∫ |f_β| m₁ · ∏_{γ ∈ π₂} ∫ |g_γ| m₂`,
  `f_β = ∏_{a ∈ β} f_a`.
* `abs_cov_prod_linStat_le_uniform`: with one-point integrals `≤ Λ₁, Λ₂` (`≥ 1`),
  `|Cov(X, Y)| ≤ p(n) p(n') (n+n')! Λ₁^n Λ₂^{n'} · b · c`, `p(n)` the number of set partitions:
  the hypothesis `hconn` of `CovarianceBound.far_of_block_bounds`, with `Λ ≲ u` for thermal
  weights.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open MellinAveraging.ThermalMoments (Parts prod_sum_eq_sum_finpartition)

namespace MellinAveraging.Minors

/-! ## Envelope bounds for determinants -/

/-- Hadamard-type bound: `|det N| ≤ N! ∏_z M_z` if `|N_{zw}| ≤ √M_z √M_w`. -/
theorem abs_det_le_env {α : Type*} [Fintype α] [DecidableEq α] (N : Matrix α α ℝ) (M : α → ℝ)
    (hM : ∀ z, 0 ≤ M z) (hN : ∀ z w, |N z w| ≤ √(M z) * √(M w)) :
    |N.det| ≤ (Fintype.card α).factorial * ∏ z, M z := by
  rw [det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm α,
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, N (σ i) i| ≤ ∏ z, M z := by
    intro σ
    rw [abs_mul, abs_prod]
    have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    calc ∏ i, |N (σ i) i| ≤ ∏ i, (√(M (σ i)) * √(M i)) :=
          prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hN _ _)
      _ = ∏ z, M z := by
        rw [prod_mul_distrib, Equiv.prod_comp σ (fun i => √(M i)), ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => Real.mul_self_sqrt (hM i)
  refine (sum_le_sum fun σ _ => hterm σ).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- The weights `1, b, c, 1` of the four blocks. -/
def blockWeight {ι κ : Type*} (b c : ℝ) (z w : ι ⊕ κ) : ℝ :=
  Sum.elim (fun _ => Sum.elim (fun _ => 1) (fun _ => b) w)
    (fun _ => Sum.elim (fun _ => c) (fun _ => 1) w) z

/-- **There and back with envelopes.** If the diagonal blocks are bounded by the envelopes
`√M √M` and the off-diagonal blocks by `b √M √M`, `c √M √M` with `b, c ∈ [0,1]`, then
`|det [[A,B],[C,D]] - det A · det D| ≤ N! · b · c · ∏_i M₁(i) ∏_j M₂(j)`. -/
theorem abs_det_fromBlocks_sub_le_env {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ)
    (M₁ : ι → ℝ) (M₂ : κ → ℝ) (hM₁ : ∀ i, 0 ≤ M₁ i) (hM₂ : ∀ j, 0 ≤ M₂ j) {b c : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hA : ∀ i j, |A i j| ≤ √(M₁ i) * √(M₁ j)) (hB : ∀ i j, |B i j| ≤ b * (√(M₁ i) * √(M₂ j)))
    (hC : ∀ i j, |C i j| ≤ c * (√(M₂ i) * √(M₁ j))) (hD : ∀ i j, |D i j| ≤ √(M₂ i) * √(M₂ j)) :
    |(fromBlocks A B C D).det - A.det * D.det|
      ≤ (Fintype.card (ι ⊕ κ)).factorial * (b * c * ((∏ i, M₁ i) * ∏ j, M₂ j)) := by
  set M : ι ⊕ κ → ℝ := Sum.elim M₁ M₂ with hMdef
  have hM : ∀ z, 0 ≤ M z := fun z => by
    rcases z with i | j
    · exact hM₁ i
    · exact hM₂ j
  set e : ι ⊕ κ → ι ⊕ κ → ℝ := blockWeight b c with he
  have he0 : ∀ z w, 0 ≤ e z w := fun z w => by
    rcases z with i | j <;> rcases w with i' | j' <;> simp [he, blockWeight, hb0, hc0]
  have he1 : ∀ z w, e z w ≤ 1 := fun z w => by
    rcases z with i | j <;> rcases w with i' | j' <;> simp [he, blockWeight, hb1, hc1]
  set Mat := fromBlocks A B C D with hMat
  set M₀ := fromBlocks A B 0 D with hM₀
  have hent : ∀ z w, |Mat z w| ≤ e z w * (√(M z) * √(M w)) := fun z w => by
    rcases z with i | j <;> rcases w with i' | j'
    · simpa [hMat, he, blockWeight, hMdef] using hA i i'
    · simpa [hMat, he, blockWeight, hMdef] using hB i j'
    · simpa [hMat, he, blockWeight, hMdef] using hC j i'
    · simpa [hMat, he, blockWeight, hMdef] using hD j j'
  rw [← det_fromBlocks_zero₂₁ A B D, det_apply', det_apply', ← sum_sub_distrib]
  have hPM : ∏ z, M z = (∏ i, M₁ i) * ∏ j, M₂ j := by
    rw [Fintype.prod_sum_type]; rfl
  have hterm : ∀ σ : Equiv.Perm (ι ⊕ κ),
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Mat (σ i) i
        - ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M₀ (σ i) i|
        ≤ b * c * ((∏ i, M₁ i) * ∏ j, M₂ j) := by
    intro σ
    rw [← mul_sub, abs_mul]
    have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    by_cases hcross : ∃ a : ι, ∃ y : κ, σ (Sum.inl a) = Sum.inr y
    · obtain ⟨a, y, hay⟩ := hcross
      obtain ⟨z, w, hzw⟩ := exists_inr_eq_inl σ hay
      have h0 : ∏ i, M₀ (σ i) i = 0 :=
        prod_eq_zero (mem_univ (Sum.inl a)) (by rw [hay, hM₀]; simp)
      rw [h0, sub_zero, abs_prod]
      have hne : (Sum.inl a : ι ⊕ κ) ≠ Sum.inr z := Sum.inl_ne_inr
      have hE := abs_prod_le_of_two (fun i => e (σ i) i) hne
        (m := 1) (b := b) (c := c)
        (show |e (σ (Sum.inl a)) (Sum.inl a)| ≤ c by
          rw [hay, abs_of_nonneg (he0 _ _)]; simp [he, blockWeight])
        (show |e (σ (Sum.inr z)) (Sum.inr z)| ≤ b by
          rw [hzw, abs_of_nonneg (he0 _ _)]; simp [he, blockWeight])
        (fun i => by rw [abs_of_nonneg (he0 _ _)]; exact he1 _ _)
      rw [one_pow, mul_one] at hE
      have hE' : ∏ i, e (σ i) i ≤ c * b := (le_abs_self _).trans hE
      calc ∏ i, |Mat (σ i) i| ≤ ∏ i, (e (σ i) i * (√(M (σ i)) * √(M i))) :=
            prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hent _ _)
        _ = (∏ i, e (σ i) i) * ∏ z, M z := by
            rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp σ (fun i => √(M i)),
              ← prod_mul_distrib]
            congr 1
            exact prod_congr rfl fun i _ => Real.mul_self_sqrt (hM i)
        _ ≤ (c * b) * ∏ z, M z := mul_le_mul_of_nonneg_right hE' (prod_nonneg fun z _ => hM z)
        _ = b * c * ((∏ i, M₁ i) * ∏ j, M₂ j) := by rw [hPM]; ring
    · push Not at hcross
      have heq : ∏ i, Mat (σ i) i = ∏ i, M₀ (σ i) i := by
        apply prod_congr rfl
        intro i _
        rcases i with a | z
        · rcases hσ : σ (Sum.inl a) with a' | y
          · simp [hMat, hM₀]
          · exact absurd hσ (hcross a y)
        · rcases σ (Sum.inr z) with a' | y <;> simp [hMat, hM₀]
      rw [heq, sub_self, abs_zero]
      have : 0 ≤ (∏ i, M₁ i) * ∏ j, M₂ j :=
        mul_nonneg (prod_nonneg fun i _ => hM₁ i) (prod_nonneg fun j _ => hM₂ j)
      positivity
  calc |∑ σ : Equiv.Perm (ι ⊕ κ), (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Mat (σ i) i
        - ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M₀ (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (ι ⊕ κ), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Mat (σ i) i
        - ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M₀ (σ i) i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (ι ⊕ κ), b * c * ((∏ i, M₁ i) * ∏ j, M₂ j) :=
        sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card (ι ⊕ κ)).factorial * (b * c * ((∏ i, M₁ i) * ∏ j, M₂ j)) := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

/-! ## Kernel matrices on `ℝ` -/

/-- `[K(x_a, y_b)]_{a, b}`. -/
def crossMat {ι κ : Type*} (K : ℝ → ℝ → ℝ) (x : ι → ℝ) (y : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun a b => K (x a) (y b)

/-- The two-level block kernel at points `x` (level `r`) and `y` (level `r'`); for the GUE minors
this is `Literature.minorBlockKernel`. -/
def blockMat {ι κ : Type*} (K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks (crossMat K₁₁ x x) (crossMat K₁₂ x y) (crossMat K₂₁ y x) (crossMat K₂₂ y y)

/-- The determinant of a matrix whose entries depend measurably on a parameter is measurable. -/
lemma measurable_det_of_entries {P α : Type*} [MeasurableSpace P] [Fintype α] [DecidableEq α]
    (Φ : P → Matrix α α ℝ) (hΦ : ∀ z w, Measurable fun p => Φ p z w) :
    Measurable fun p => (Φ p).det := by
  simp_rw [det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hΦ _ _).const_mul _

lemma measurable_kernel_comp {P : Type*} [MeasurableSpace P] {K : ℝ → ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) {a b : P → ℝ} (ha : Measurable a)
    (hb : Measurable b) : Measurable fun p => K (a p) (b p) :=
  hK.comp (ha.prodMk hb)

lemma measurable_blockMat_det {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ} (h₁₁ : Measurable (Function.uncurry K₁₁))
    (h₁₂ : Measurable (Function.uncurry K₁₂)) (h₂₁ : Measurable (Function.uncurry K₂₁))
    (h₂₂ : Measurable (Function.uncurry K₂₂)) :
    Measurable fun p : (ι → ℝ) × (κ → ℝ) => (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det := by
  apply measurable_det_of_entries
  intro z w
  rcases z with i | j <;> rcases w with i' | j' <;>
    simp only [blockMat, crossMat, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, of_apply]
  · exact measurable_kernel_comp h₁₁ ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i').comp measurable_fst)
  · exact measurable_kernel_comp h₁₂ ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j').comp measurable_snd)
  · exact measurable_kernel_comp h₂₁ ((measurable_pi_apply j).comp measurable_snd)
      ((measurable_pi_apply i').comp measurable_fst)
  · exact measurable_kernel_comp h₂₂ ((measurable_pi_apply j).comp measurable_snd)
      ((measurable_pi_apply j').comp measurable_snd)

lemma measurable_crossMat_det {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℝ → ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) :
    Measurable fun x : ι → ℝ => (crossMat K x x).det := by
  apply measurable_det_of_entries
  intro z w
  simp only [crossMat, of_apply]
  exact measurable_kernel_comp hK (measurable_pi_apply z) (measurable_pi_apply w)

/-! ## Correlation identities (hypotheses) -/

/-- **Two-level correlation identity** for product test functions from the classes `Adm₁`,
`Adm₂`: `E ∑_{h : ι ↪ [r]} ∑_{h' : κ ↪ [r']} ∏ F_i(λ_{h i}) ∏ G_j(λ'_{h' j})
= ∫∫ ∏ F_i(x_i) ∏ G_j(y_j) det(blockMat x y)`, with integrability of the left side. For the GUE
minors this is `Literature.JohanssonNordenstamGUEMinors`, extended from bounded test functions to
the class of thermal weights. -/
def TwoLevelCorrelation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {r r' : ℕ}
    (lam : Ω → Fin r → ℝ) (lam' : Ω → Fin r' → ℝ) (K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ)
    (Adm₁ Adm₂ : (ℝ → ℝ) → Prop) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (F : ι → ℝ → ℝ)
    (G : κ → ℝ → ℝ), (∀ i, Adm₁ (F i)) → (∀ j, Adm₂ (G j)) →
    Integrable (fun ω => ∑ h : ι ↪ Fin r, ∑ h' : κ ↪ Fin r',
      (∏ i, F i (lam ω (h i))) * ∏ j, G j (lam' ω (h' j))) μ ∧
    ∫ ω, (∑ h : ι ↪ Fin r, ∑ h' : κ ↪ Fin r',
      (∏ i, F i (lam ω (h i))) * ∏ j, G j (lam' ω (h' j))) ∂μ
      = ∫ p : (ι → ℝ) × (κ → ℝ),
          (∏ i, F i (p.1 i)) * (∏ j, G j (p.2 j)) * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det

/-- **One-level correlation identity** (Gaudin–Mehta for one corner). -/
def OneLevelCorrelation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {r : ℕ}
    (lam : Ω → Fin r → ℝ) (K : ℝ → ℝ → ℝ) (Adm : (ℝ → ℝ) → Prop) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F : ι → ℝ → ℝ), (∀ i, Adm (F i)) →
    Integrable (fun ω => ∑ h : ι ↪ Fin r, ∏ i, F i (lam ω (h i))) μ ∧
    ∫ ω, (∑ h : ι ↪ Fin r, ∏ i, F i (lam ω (h i))) ∂μ
      = ∫ x : ι → ℝ, (∏ i, F i (x i)) * (crossMat K x x).det

/-! ## The connected integral at fixed coincidence pattern -/

/-- The one-point envelope product `∏_i |F_i(x_i)| m(x_i)`. -/
def envProd {ι : Type*} [Fintype ι] (F : ι → ℝ → ℝ) (m : ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  ∏ i, |F i (x i)| * m (x i)

lemma abs_prod_mul_prod_env {ι : Type*} [Fintype ι] (F : ι → ℝ → ℝ) (m : ℝ → ℝ) (x : ι → ℝ) :
    |∏ i, F i (x i)| * ∏ i, m (x i) = envProd F m x := by
  rw [envProd, abs_prod, ← prod_mul_distrib]

section Connected

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ} {m₁ m₂ : ℝ → ℝ} {b c : ℝ}

/-- Pointwise: the connected integrand is `≤ N! b c` times the envelope products. -/
lemma abs_connected_integrand_le (F : ι → ℝ → ℝ) (G : κ → ℝ → ℝ)
    (hm₁ : ∀ t, 0 ≤ m₁ t) (hm₂ : ∀ t, 0 ≤ m₂ t)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (e11 : ∀ s t, |K₁₁ s t| ≤ √(m₁ s) * √(m₁ t)) (e22 : ∀ s t, |K₂₂ s t| ≤ √(m₂ s) * √(m₂ t))
    (e12 : ∀ s t, |K₁₂ s t| ≤ b * (√(m₁ s) * √(m₂ t)))
    (e21 : ∀ t s, |K₂₁ t s| ≤ c * (√(m₂ t) * √(m₁ s))) (x : ι → ℝ) (y : κ → ℝ) :
    |(∏ i, F i (x i)) * (∏ j, G j (y j)) * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y).det
        - ((∏ i, F i (x i)) * (crossMat K₁₁ x x).det)
          * ((∏ j, G j (y j)) * (crossMat K₂₂ y y).det)|
      ≤ (Fintype.card (ι ⊕ κ)).factorial * (b * c * (envProd F m₁ x * envProd G m₂ y)) := by
  have hblk := abs_det_fromBlocks_sub_le_env (crossMat K₁₁ x x) (crossMat K₁₂ x y)
    (crossMat K₂₁ y x) (crossMat K₂₂ y y) (fun i => m₁ (x i)) (fun j => m₂ (y j))
    (fun _ => hm₁ _) (fun _ => hm₂ _) hb0 hb1 hc0 hc1 (fun i j => e11 _ _)
    (fun i j => e12 _ _) (fun i j => e21 _ _) (fun i j => e22 _ _)
  have e : (∏ i, F i (x i)) * (∏ j, G j (y j)) * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y).det
        - ((∏ i, F i (x i)) * (crossMat K₁₁ x x).det)
          * ((∏ j, G j (y j)) * (crossMat K₂₂ y y).det)
      = ((∏ i, F i (x i)) * (∏ j, G j (y j)))
        * ((blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y).det
          - (crossMat K₁₁ x x).det * (crossMat K₂₂ y y).det) := by ring
  rw [e, abs_mul]
  calc |(∏ i, F i (x i)) * (∏ j, G j (y j))|
        * |(blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y).det - (crossMat K₁₁ x x).det * (crossMat K₂₂ y y).det|
      ≤ |(∏ i, F i (x i)) * (∏ j, G j (y j))| * ((Fintype.card (ι ⊕ κ)).factorial
          * (b * c * ((∏ i, m₁ (x i)) * ∏ j, m₂ (y j)))) :=
        mul_le_mul_of_nonneg_left hblk (abs_nonneg _)
    _ = (Fintype.card (ι ⊕ κ)).factorial * (b * c * (envProd F m₁ x * envProd G m₂ y)) := by
        rw [← abs_prod_mul_prod_env F m₁ x, ← abs_prod_mul_prod_env G m₂ y, abs_mul]; ring

/-- Pointwise: the two-level integrand is `≤ N!` times the envelope products. -/
lemma abs_blockIntegrand_le (F : ι → ℝ → ℝ) (G : κ → ℝ → ℝ)
    (hm₁ : ∀ t, 0 ≤ m₁ t) (hm₂ : ∀ t, 0 ≤ m₂ t) (hb1 : b ≤ 1) (hc1 : c ≤ 1)
    (e11 : ∀ s t, |K₁₁ s t| ≤ √(m₁ s) * √(m₁ t)) (e22 : ∀ s t, |K₂₂ s t| ≤ √(m₂ s) * √(m₂ t))
    (e12 : ∀ s t, |K₁₂ s t| ≤ b * (√(m₁ s) * √(m₂ t)))
    (e21 : ∀ t s, |K₂₁ t s| ≤ c * (√(m₂ t) * √(m₁ s))) (x : ι → ℝ) (y : κ → ℝ) :
    |(∏ i, F i (x i)) * (∏ j, G j (y j)) * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y).det|
      ≤ (Fintype.card (ι ⊕ κ)).factorial * (envProd F m₁ x * envProd G m₂ y) := by
  have hdet := abs_det_le_env (blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y)
    (Sum.elim (fun i => m₁ (x i)) (fun j => m₂ (y j)))
    (fun z => by rcases z with i | j; exact hm₁ _; exact hm₂ _)
    (fun z w => by
      rcases z with i | j <;> rcases w with i' | j'
      · simpa [blockMat, crossMat] using e11 (x i) (x i')
      · have h := e12 (x i) (y j')
        simp only [blockMat, crossMat, fromBlocks_apply₁₂, of_apply, Sum.elim_inl, Sum.elim_inr]
        exact h.trans (mul_le_of_le_one_left (by positivity) hb1)
      · have h := e21 (y j) (x i')
        simp only [blockMat, crossMat, fromBlocks_apply₂₁, of_apply, Sum.elim_inl, Sum.elim_inr]
        exact h.trans (mul_le_of_le_one_left (by positivity) hc1)
      · simpa [blockMat, crossMat] using e22 (y j) (y j'))
  rw [Fintype.prod_sum_type] at hdet
  simp only [Sum.elim_inl, Sum.elim_inr] at hdet
  rw [abs_mul]
  calc |(∏ i, F i (x i)) * (∏ j, G j (y j))| * |(blockMat K₁₁ K₁₂ K₂₁ K₂₂ x y).det|
      ≤ |(∏ i, F i (x i)) * (∏ j, G j (y j))| * ((Fintype.card (ι ⊕ κ)).factorial
          * ((∏ i, m₁ (x i)) * ∏ j, m₂ (y j))) :=
        mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
    _ = (Fintype.card (ι ⊕ κ)).factorial * (envProd F m₁ x * envProd G m₂ y) := by
        rw [← abs_prod_mul_prod_env F m₁ x, ← abs_prod_mul_prod_env G m₂ y, abs_mul]; ring

/-- Pointwise: a one-level integrand is `≤ |ι|!` times the envelope product. -/
lemma abs_oneLevelIntegrand_le (F : ι → ℝ → ℝ) {K : ℝ → ℝ → ℝ} {m : ℝ → ℝ}
    (hm : ∀ t, 0 ≤ m t) (e : ∀ s t, |K s t| ≤ √(m s) * √(m t)) (x : ι → ℝ) :
    |(∏ i, F i (x i)) * (crossMat K x x).det|
      ≤ (Fintype.card ι).factorial * envProd F m x := by
  have hdet := abs_det_le_env (crossMat K x x) (fun i => m (x i)) (fun _ => hm _)
    (fun z w => by simpa [crossMat] using e (x z) (x w))
  rw [abs_mul, ← abs_prod_mul_prod_env F m x]
  calc |∏ i, F i (x i)| * |(crossMat K x x).det|
      ≤ |∏ i, F i (x i)| * ((Fintype.card ι).factorial * ∏ i, m (x i)) :=
        mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
    _ = (Fintype.card ι).factorial * (|∏ i, F i (x i)| * ∏ i, m (x i)) := by ring

/-- **The connected integral at one coincidence pattern.** For envelope-bounded kernels,
`|∫∫ ∏F ∏G det(block) - (∫ ∏F det A)(∫ ∏G det D)| ≤ N! · b · c · ∏_i ∫|F_i| m₁ · ∏_j ∫|G_j| m₂`. -/
theorem abs_connected_integral_le (F : ι → ℝ → ℝ) (G : κ → ℝ → ℝ)
    (hF : ∀ i, Measurable (F i)) (hG : ∀ j, Measurable (G j))
    (hm₁ : ∀ t, 0 ≤ m₁ t) (hm₂ : ∀ t, 0 ≤ m₂ t)
    (hK₁₁ : Measurable (Function.uncurry K₁₁)) (hK₁₂ : Measurable (Function.uncurry K₁₂))
    (hK₂₁ : Measurable (Function.uncurry K₂₁)) (hK₂₂ : Measurable (Function.uncurry K₂₂))
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (e11 : ∀ s t, |K₁₁ s t| ≤ √(m₁ s) * √(m₁ t)) (e22 : ∀ s t, |K₂₂ s t| ≤ √(m₂ s) * √(m₂ t))
    (e12 : ∀ s t, |K₁₂ s t| ≤ b * (√(m₁ s) * √(m₂ t)))
    (e21 : ∀ t s, |K₂₁ t s| ≤ c * (√(m₂ t) * √(m₁ s)))
    (hint₁ : ∀ i, Integrable (fun t => |F i t| * m₁ t))
    (hint₂ : ∀ j, Integrable (fun t => |G j t| * m₂ t)) :
    |(∫ p : (ι → ℝ) × (κ → ℝ),
        (∏ i, F i (p.1 i)) * (∏ j, G j (p.2 j)) * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det)
      - (∫ x : ι → ℝ, (∏ i, F i (x i)) * (crossMat K₁₁ x x).det)
        * (∫ y : κ → ℝ, (∏ j, G j (y j)) * (crossMat K₂₂ y y).det)|
      ≤ (Fintype.card (ι ⊕ κ)).factorial *
          (b * c * ((∏ i, ∫ t, |F i t| * m₁ t) * ∏ j, ∫ t, |G j t| * m₂ t)) := by
  -- the dominating function
  have hΦint : Integrable (fun p : (ι → ℝ) × (κ → ℝ) => envProd F m₁ p.1 * envProd G m₂ p.2) :=
    (Integrable.fintype_prod (μ := fun _ => volume) hint₁).mul_prod
      (Integrable.fintype_prod (μ := fun _ => volume) hint₂)
  have hΦval : ∫ p : (ι → ℝ) × (κ → ℝ), envProd F m₁ p.1 * envProd G m₂ p.2
      = (∏ i, ∫ t, |F i t| * m₁ t) * ∏ j, ∫ t, |G j t| * m₂ t := by
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun x : ι → ℝ => envProd F m₁ x) (fun y : κ → ℝ => envProd G m₂ y)]
    unfold envProd
    rw [integral_fintype_prod_volume_eq_prod (fun i t => |F i t| * m₁ t),
      integral_fintype_prod_volume_eq_prod (fun j t => |G j t| * m₂ t)]
  -- measurability
  have hPF : Measurable fun x : ι → ℝ => ∏ i, F i (x i) :=
    Finset.measurable_prod _ fun i _ => (hF i).comp (measurable_pi_apply i)
  have hPG : Measurable fun y : κ → ℝ => ∏ j, G j (y j) :=
    Finset.measurable_prod _ fun j _ => (hG j).comp (measurable_pi_apply j)
  have hUm : Measurable fun p : (ι → ℝ) × (κ → ℝ) =>
      (∏ i, F i (p.1 i)) * (∏ j, G j (p.2 j)) * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det :=
    ((hPF.comp measurable_fst).mul (hPG.comp measurable_snd)).mul
      (measurable_blockMat_det hK₁₁ hK₁₂ hK₂₁ hK₂₂)
  have hAm : Measurable fun x : ι → ℝ => (∏ i, F i (x i)) * (crossMat K₁₁ x x).det :=
    hPF.mul (measurable_crossMat_det hK₁₁)
  have hDm : Measurable fun y : κ → ℝ => (∏ j, G j (y j)) * (crossMat K₂₂ y y).det :=
    hPG.mul (measurable_crossMat_det hK₂₂)
  have hVm : Measurable fun p : (ι → ℝ) × (κ → ℝ) =>
      ((∏ i, F i (p.1 i)) * (crossMat K₁₁ p.1 p.1).det)
        * ((∏ j, G j (p.2 j)) * (crossMat K₂₂ p.2 p.2).det) :=
    (hAm.comp measurable_fst).mul (hDm.comp measurable_snd)
  -- integrability
  have hUint : Integrable fun p : (ι → ℝ) × (κ → ℝ) =>
      (∏ i, F i (p.1 i)) * (∏ j, G j (p.2 j)) * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det :=
    (hΦint.const_mul (Fintype.card (ι ⊕ κ)).factorial).mono' hUm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        exact abs_blockIntegrand_le F G hm₁ hm₂ hb1 hc1 e11 e22 e12 e21 p.1 p.2)
  have hVint : Integrable fun p : (ι → ℝ) × (κ → ℝ) =>
      ((∏ i, F i (p.1 i)) * (crossMat K₁₁ p.1 p.1).det)
        * ((∏ j, G j (p.2 j)) * (crossMat K₂₂ p.2 p.2).det) := by
    refine (hΦint.const_mul ((Fintype.card ι).factorial * (Fintype.card κ).factorial)).mono'
      hVm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_oneLevelIntegrand_le F hm₁ e11 p.1
    have h2 := abs_oneLevelIntegrand_le G hm₂ e22 p.2
    have h0 : 0 ≤ envProd F m₁ p.1 := prod_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hm₁ _)
    calc |(∏ i, F i (p.1 i)) * (crossMat K₁₁ p.1 p.1).det|
          * |(∏ j, G j (p.2 j)) * (crossMat K₂₂ p.2 p.2).det|
        ≤ ((Fintype.card ι).factorial * envProd F m₁ p.1)
          * ((Fintype.card κ).factorial * envProd G m₂ p.2) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (Fintype.card ι).factorial * (Fintype.card κ).factorial
          * (envProd F m₁ p.1 * envProd G m₂ p.2) := by ring
  -- the product of the one-level integrals is an integral over the product space
  have hprod : (∫ x : ι → ℝ, (∏ i, F i (x i)) * (crossMat K₁₁ x x).det)
        * (∫ y : κ → ℝ, (∏ j, G j (y j)) * (crossMat K₂₂ y y).det)
      = ∫ p : (ι → ℝ) × (κ → ℝ), ((∏ i, F i (p.1 i)) * (crossMat K₁₁ p.1 p.1).det)
        * ((∏ j, G j (p.2 j)) * (crossMat K₂₂ p.2 p.2).det) := by
    rw [Measure.volume_eq_prod]
    exact (integral_prod_mul (fun x : ι → ℝ => (∏ i, F i (x i)) * (crossMat K₁₁ x x).det)
      (fun y : κ → ℝ => (∏ j, G j (y j)) * (crossMat K₂₂ y y).det)).symm
  rw [hprod, ← integral_sub hUint hVint, ← hΦval]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ p : (ι → ℝ) × (κ → ℝ), |(∏ i, F i (p.1 i)) * (∏ j, G j (p.2 j))
          * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det
        - ((∏ i, F i (p.1 i)) * (crossMat K₁₁ p.1 p.1).det)
          * ((∏ j, G j (p.2 j)) * (crossMat K₂₂ p.2 p.2).det)|
      ≤ ∫ p : (ι → ℝ) × (κ → ℝ), (Fintype.card (ι ⊕ κ)).factorial
          * (b * c * (envProd F m₁ p.1 * envProd G m₂ p.2)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => abs_nonneg _)
          ((hΦint.const_mul (b * c)).const_mul _)
          (Filter.Eventually.of_forall fun p =>
            abs_connected_integrand_le F G hm₁ hm₂ hb0 hb1 hc0 hc1 e11 e22 e12 e21 p.1 p.2)
    _ = (Fintype.card (ι ⊕ κ)).factorial *
          (b * c * ∫ p : (ι → ℝ) × (κ → ℝ), envProd F m₁ p.1 * envProd G m₂ p.2) := by
        rw [integral_const_mul, integral_const_mul]

end Connected

/-! ## The covariance of products of linear statistics -/

/-- The product `f_β = ∏_{a ∈ β} f_a` attached to a block `β` of a set partition. -/
def blockProd {n : ℕ} (f : Fin n → ℝ → ℝ) (β : Finset (Fin n)) (t : ℝ) : ℝ := ∏ a ∈ β, f a t

/-- The linear-statistic product grouped at one coincidence pattern `π`:
`∑_{h : π ↪ [r]} ∏_{β ∈ π} f_β(λ_{h β})`. -/
noncomputable def grouped {n r : ℕ} (f : Fin n → ℝ → ℝ) (π : Finpartition (univ : Finset (Fin n)))
    (x : Fin r → ℝ) : ℝ :=
  ∑ h : Parts π ↪ Fin r, ∏ β : Parts π, blockProd f β.1 (x (h β))

lemma prod_linStat_eq_sum_grouped {n r : ℕ} (f : Fin n → ℝ → ℝ) (x : Fin r → ℝ) :
    ∏ a, ∑ i, f a (x i) = ∑ π : Finpartition (univ : Finset (Fin n)), grouped f π x :=
  prod_sum_eq_sum_finpartition (fun a i => f a (x i))

/-- **The connected expansion at two levels.** For a two-level determinantal process on `ℝ`
with envelope-bounded kernel and off-diagonal factors `b, c ∈ [0,1]`,
`|Cov(∏_a ∑_i f_a(λ_i), ∏_b ∑_j g_b(λ'_j))|
  ≤ ∑_{π₁, π₂} (|π₁|+|π₂|)! · b · c · ∏_{β ∈ π₁} ∫|f_β| m₁ · ∏_{γ ∈ π₂} ∫|g_γ| m₂`. -/
theorem abs_cov_prod_linStat_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r r' : ℕ} {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ}
    {K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ} {Adm₁ Adm₂ : (ℝ → ℝ) → Prop}
    (h12 : TwoLevelCorrelation μ lam lam' K₁₁ K₁₂ K₂₁ K₂₂ Adm₁ Adm₂)
    (h1 : OneLevelCorrelation μ lam K₁₁ Adm₁) (h2 : OneLevelCorrelation μ lam' K₂₂ Adm₂)
    {n n' : ℕ} (f : Fin n → ℝ → ℝ) (g : Fin n' → ℝ → ℝ)
    (hfA : ∀ s : Finset (Fin n), s.Nonempty → Adm₁ (blockProd f s))
    (hgA : ∀ s : Finset (Fin n'), s.Nonempty → Adm₂ (blockProd g s))
    (hfm : ∀ a, Measurable (f a)) (hgm : ∀ b, Measurable (g b))
    {m₁ m₂ : ℝ → ℝ} (hm₁ : ∀ t, 0 ≤ m₁ t) (hm₂ : ∀ t, 0 ≤ m₂ t)
    (hK₁₁ : Measurable (Function.uncurry K₁₁)) (hK₁₂ : Measurable (Function.uncurry K₁₂))
    (hK₂₁ : Measurable (Function.uncurry K₂₁)) (hK₂₂ : Measurable (Function.uncurry K₂₂))
    {b c : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (e11 : ∀ s t, |K₁₁ s t| ≤ √(m₁ s) * √(m₁ t)) (e22 : ∀ s t, |K₂₂ s t| ≤ √(m₂ s) * √(m₂ t))
    (e12 : ∀ s t, |K₁₂ s t| ≤ b * (√(m₁ s) * √(m₂ t)))
    (e21 : ∀ t s, |K₂₁ t s| ≤ c * (√(m₂ t) * √(m₁ s)))
    (hint₁ : ∀ s : Finset (Fin n), s.Nonempty → Integrable (fun t => |blockProd f s t| * m₁ t))
    (hint₂ : ∀ s : Finset (Fin n'), s.Nonempty →
      Integrable (fun t => |blockProd g s t| * m₂ t))
    (hX : MemLp (fun ω => ∏ a, ∑ i, f a (lam ω i)) 2 μ)
    (hY : MemLp (fun ω => ∏ b, ∑ j, g b (lam' ω j)) 2 μ) :
    |cov[fun ω => ∏ a, ∑ i, f a (lam ω i), fun ω => ∏ b, ∑ j, g b (lam' ω j); μ]|
      ≤ ∑ π₁ : Finpartition (univ : Finset (Fin n)), ∑ π₂ : Finpartition (univ : Finset (Fin n')),
          (Fintype.card (Parts π₁ ⊕ Parts π₂)).factorial * (b * c *
            ((∏ β : Parts π₁, ∫ t, |blockProd f β.1 t| * m₁ t)
              * ∏ γ : Parts π₂, ∫ t, |blockProd g γ.1 t| * m₂ t)) := by
  -- expansion of the covariance over coincidence patterns
  have hXeq : (fun ω => ∏ a, ∑ i, f a (lam ω i))
      = fun ω => ∑ π₁ : Finpartition (univ : Finset (Fin n)), grouped f π₁ (lam ω) :=
    funext fun ω => prod_linStat_eq_sum_grouped f (lam ω)
  have hYeq : (fun ω => ∏ b, ∑ j, g b (lam' ω j))
      = fun ω => ∑ π₂ : Finpartition (univ : Finset (Fin n')), grouped g π₂ (lam' ω) :=
    funext fun ω => prod_linStat_eq_sum_grouped g (lam' ω)
  have hint12 : ∀ π₁ π₂, Integrable (fun ω => grouped f π₁ (lam ω) * grouped g π₂ (lam' ω)) μ :=
    fun π₁ π₂ => by
      have := (h12 (Parts π₁) (Parts π₂) (fun β => blockProd f β.1) (fun γ => blockProd g γ.1)
        (fun β => hfA β.1 (π₁.nonempty_of_mem_parts β.2)) (fun γ => hgA γ.1 (π₂.nonempty_of_mem_parts γ.2))).1
      simpa only [grouped, sum_mul_sum] using this
  have hint1 : ∀ π₁ : Finpartition (univ : Finset (Fin n)),
      Integrable (fun ω => grouped f π₁ (lam ω)) μ := fun π₁ =>
    (h1 (Parts π₁) (fun β => blockProd f β.1) (fun β => hfA β.1 (π₁.nonempty_of_mem_parts β.2))).1
  have hint2 : ∀ π₂ : Finpartition (univ : Finset (Fin n')),
      Integrable (fun ω => grouped g π₂ (lam' ω)) μ := fun π₂ =>
    (h2 (Parts π₂) (fun γ => blockProd g γ.1) (fun γ => hgA γ.1 (π₂.nonempty_of_mem_parts γ.2))).1
  have hcov : cov[fun ω => ∏ a, ∑ i, f a (lam ω i), fun ω => ∏ b, ∑ j, g b (lam' ω j); μ]
      = ∑ π₁ : Finpartition (univ : Finset (Fin n)), ∑ π₂ : Finpartition (univ : Finset (Fin n')),
          ((∫ ω, grouped f π₁ (lam ω) * grouped g π₂ (lam' ω) ∂μ)
            - (∫ ω, grouped f π₁ (lam ω) ∂μ) * (∫ ω, grouped g π₂ (lam' ω) ∂μ)) := by
    rw [covariance_eq_sub hX hY, hXeq, hYeq]
    have e1 : ((fun ω => ∑ π₁ : Finpartition (univ : Finset (Fin n)), grouped f π₁ (lam ω))
        * fun ω => ∑ π₂ : Finpartition (univ : Finset (Fin n')), grouped g π₂ (lam' ω))
        = fun ω => ∑ π₁ : Finpartition (univ : Finset (Fin n)),
            ∑ π₂ : Finpartition (univ : Finset (Fin n')),
              grouped f π₁ (lam ω) * grouped g π₂ (lam' ω) := by
      funext ω
      simp only [Pi.mul_apply, sum_mul_sum]
    rw [e1, integral_finsetSum _ fun π₁ _ => integrable_finsetSum _ fun π₂ _ => hint12 π₁ π₂,
      integral_finsetSum _ fun π₁ _ => hint1 π₁,
      integral_finsetSum _ fun π₂ _ => hint2 π₂,
      sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun π₁ _ => ?_
    rw [integral_finsetSum _ fun π₂ _ => hint12 π₁ π₂, ← sum_sub_distrib]
  rw [hcov]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π₁ _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π₂ _ => ?_)
  -- the correlation identities at this pattern
  have c12 := (h12 (Parts π₁) (Parts π₂) (fun β => blockProd f β.1) (fun γ => blockProd g γ.1)
    (fun β => hfA β.1 (π₁.nonempty_of_mem_parts β.2)) (fun γ => hgA γ.1 (π₂.nonempty_of_mem_parts γ.2))).2
  have c1 := (h1 (Parts π₁) (fun β => blockProd f β.1) (fun β => hfA β.1 (π₁.nonempty_of_mem_parts β.2))).2
  have c2 := (h2 (Parts π₂) (fun γ => blockProd g γ.1) (fun γ => hgA γ.1 (π₂.nonempty_of_mem_parts γ.2))).2
  have e12' : (∫ ω, grouped f π₁ (lam ω) * grouped g π₂ (lam' ω) ∂μ)
      = ∫ p : (Parts π₁ → ℝ) × (Parts π₂ → ℝ), (∏ β, blockProd f β.1 (p.1 β))
          * (∏ γ, blockProd g γ.1 (p.2 γ)) * (blockMat K₁₁ K₁₂ K₂₁ K₂₂ p.1 p.2).det := by
    rw [← c12]
    simp only [grouped, sum_mul_sum]
  rw [e12', show (∫ ω, grouped f π₁ (lam ω) ∂μ) = _ from c1,
    show (∫ ω, grouped g π₂ (lam' ω) ∂μ) = _ from c2]
  exact abs_connected_integral_le (fun β : Parts π₁ => blockProd f β.1)
    (fun γ : Parts π₂ => blockProd g γ.1)
    (fun β => Finset.measurable_prod _ fun a _ => hfm a)
    (fun γ => Finset.measurable_prod _ fun a _ => hgm a) hm₁ hm₂ hK₁₁ hK₁₂ hK₂₁ hK₂₂
    hb0 hb1 hc0 hc1 e11 e22 e12 e21 (fun β => hint₁ β.1 (π₁.nonempty_of_mem_parts β.2))
    (fun γ => hint₂ γ.1 (π₂.nonempty_of_mem_parts γ.2))

/-- `√(θ x) √(θ y) = θ √x √y` for `θ ≥ 0`. -/
lemma sqrt_mul_sqrt_scale {θ x y : ℝ} (hθ : 0 ≤ θ) :
    √(θ * x) * √(θ * y) = θ * (√x * √y) := by
  rw [Real.sqrt_mul hθ, Real.sqrt_mul hθ]
  have := Real.mul_self_sqrt hθ
  calc √θ * √x * (√θ * √y) = (√θ * √θ) * (√x * √y) := by ring
    _ = θ * (√x * √y) := by rw [this]

/-- **Uniform form of the connected expansion** (the hypothesis `hconn` of
`CovarianceBound.far_of_block_bounds`). If the off-diagonal factors are `b, c ≤ θ` (`θ ≥ 1`) and
every one-point integral `∫ |f_s| m₁`, `∫ |g_s| m₂` is at most `Λ₁`, `Λ₂` (`≥ 1`; for thermal
weights `Λ ≲ u`), then
`|Cov(X, Y)| ≤ p(n) p(n') (n+n')! θ^{n+n'} Λ₁^n Λ₂^{n'} · b · c`, with `p(n)` the number of set
partitions of `n` boundaries. -/
theorem abs_cov_prod_linStat_le_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r r' : ℕ} {lam : Ω → Fin r → ℝ} {lam' : Ω → Fin r' → ℝ}
    {K₁₁ K₁₂ K₂₁ K₂₂ : ℝ → ℝ → ℝ} {Adm₁ Adm₂ : (ℝ → ℝ) → Prop}
    (h12 : TwoLevelCorrelation μ lam lam' K₁₁ K₁₂ K₂₁ K₂₂ Adm₁ Adm₂)
    (h1 : OneLevelCorrelation μ lam K₁₁ Adm₁) (h2 : OneLevelCorrelation μ lam' K₂₂ Adm₂)
    {n n' : ℕ} (f : Fin n → ℝ → ℝ) (g : Fin n' → ℝ → ℝ)
    (hfA : ∀ s : Finset (Fin n), s.Nonempty → Adm₁ (blockProd f s))
    (hgA : ∀ s : Finset (Fin n'), s.Nonempty → Adm₂ (blockProd g s))
    (hfm : ∀ a, Measurable (f a)) (hgm : ∀ b, Measurable (g b))
    {m₁ m₂ : ℝ → ℝ} (hm₁ : ∀ t, 0 ≤ m₁ t) (hm₂ : ∀ t, 0 ≤ m₂ t)
    (hK₁₁ : Measurable (Function.uncurry K₁₁)) (hK₁₂ : Measurable (Function.uncurry K₁₂))
    (hK₂₁ : Measurable (Function.uncurry K₂₁)) (hK₂₂ : Measurable (Function.uncurry K₂₂))
    {b c θ : ℝ} (hθ : 1 ≤ θ) (hb0 : 0 ≤ b) (hbθ : b ≤ θ) (hc0 : 0 ≤ c) (hcθ : c ≤ θ)
    (e11 : ∀ s t, |K₁₁ s t| ≤ √(m₁ s) * √(m₁ t)) (e22 : ∀ s t, |K₂₂ s t| ≤ √(m₂ s) * √(m₂ t))
    (e12 : ∀ s t, |K₁₂ s t| ≤ b * (√(m₁ s) * √(m₂ t)))
    (e21 : ∀ t s, |K₂₁ t s| ≤ c * (√(m₂ t) * √(m₁ s)))
    (hint₁ : ∀ s : Finset (Fin n), s.Nonempty → Integrable (fun t => |blockProd f s t| * m₁ t))
    (hint₂ : ∀ s : Finset (Fin n'), s.Nonempty →
      Integrable (fun t => |blockProd g s t| * m₂ t))
    {Λ₁ Λ₂ : ℝ} (hΛ₁ : 1 ≤ Λ₁) (hΛ₂ : 1 ≤ Λ₂)
    (hΛ₁b : ∀ s : Finset (Fin n), s.Nonempty → ∫ t, |blockProd f s t| * m₁ t ≤ Λ₁)
    (hΛ₂b : ∀ s : Finset (Fin n'), s.Nonempty → ∫ t, |blockProd g s t| * m₂ t ≤ Λ₂)
    (hX : MemLp (fun ω => ∏ a, ∑ i, f a (lam ω i)) 2 μ)
    (hY : MemLp (fun ω => ∏ b, ∑ j, g b (lam' ω j)) 2 μ) :
    |cov[fun ω => ∏ a, ∑ i, f a (lam ω i), fun ω => ∏ b, ∑ j, g b (lam' ω j); μ]|
      ≤ (Fintype.card (Finpartition (univ : Finset (Fin n))))
          * (Fintype.card (Finpartition (univ : Finset (Fin n'))))
          * (n + n').factorial * θ ^ (n + n') * Λ₁ ^ n * Λ₂ ^ n' * (b * c) := by
  have hθ0 : 0 ≤ θ := by linarith
  have hθpos : 0 < θ := by linarith
  -- rescale the envelopes by `θ` and the off-diagonal factors by `1/θ`
  have main := abs_cov_prod_linStat_le h12 h1 h2 f g hfA hgA hfm hgm
    (m₁ := fun t => θ * m₁ t) (m₂ := fun t => θ * m₂ t)
    (fun t => mul_nonneg hθ0 (hm₁ t)) (fun t => mul_nonneg hθ0 (hm₂ t))
    hK₁₁ hK₁₂ hK₂₁ hK₂₂ (b := b / θ) (c := c / θ) (div_nonneg hb0 hθ0)
    ((div_le_one hθpos).2 hbθ) (div_nonneg hc0 hθ0) ((div_le_one hθpos).2 hcθ)
    (fun s t => by
      rw [sqrt_mul_sqrt_scale hθ0]
      exact (e11 s t).trans (le_mul_of_one_le_left (by positivity) hθ))
    (fun s t => by
      rw [sqrt_mul_sqrt_scale hθ0]
      exact (e22 s t).trans (le_mul_of_one_le_left (by positivity) hθ))
    (fun s t => by
      rw [sqrt_mul_sqrt_scale hθ0]
      refine (e12 s t).trans (le_of_eq ?_)
      field_simp)
    (fun t s => by
      rw [sqrt_mul_sqrt_scale hθ0]
      refine (e21 t s).trans (le_of_eq ?_)
      field_simp)
    (fun s hs => by
      have := (hint₁ s hs).const_mul θ
      refine this.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only; ring)
    (fun s hs => by
      have := (hint₂ s hs).const_mul θ
      refine this.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only; ring)
    hX hY
  refine main.trans ?_
  -- bound each pattern uniformly
  have hterm : ∀ (π₁ : Finpartition (univ : Finset (Fin n)))
      (π₂ : Finpartition (univ : Finset (Fin n'))),
      (Fintype.card (Parts π₁ ⊕ Parts π₂)).factorial * (b / θ * (c / θ) *
        ((∏ β : Parts π₁, ∫ t, |blockProd f β.1 t| * (θ * m₁ t))
          * ∏ γ : Parts π₂, ∫ t, |blockProd g γ.1 t| * (θ * m₂ t)))
        ≤ (n + n').factorial * θ ^ (n + n') * Λ₁ ^ n * Λ₂ ^ n' * (b * c) := by
    intro π₁ π₂
    have hc₁ : Fintype.card (Parts π₁) ≤ n := by
      have := π₁.card_parts_le_card
      simpa [Fintype.card_coe] using this
    have hc₂ : Fintype.card (Parts π₂) ≤ n' := by
      have := π₂.card_parts_le_card
      simpa [Fintype.card_coe] using this
    have hcard : Fintype.card (Parts π₁ ⊕ Parts π₂) ≤ n + n' := by
      rw [Fintype.card_sum]; omega
    have hI₁ : ∀ β : Parts π₁, ∫ t, |blockProd f β.1 t| * (θ * m₁ t)
        = θ * ∫ t, |blockProd f β.1 t| * m₁ t := fun β => by
      rw [← integral_const_mul]; congr 1; funext t; ring
    have hI₂ : ∀ γ : Parts π₂, ∫ t, |blockProd g γ.1 t| * (θ * m₂ t)
        = θ * ∫ t, |blockProd g γ.1 t| * m₂ t := fun γ => by
      rw [← integral_const_mul]; congr 1; funext t; ring
    have hP₁ : ∏ β : Parts π₁, ∫ t, |blockProd f β.1 t| * (θ * m₁ t)
        ≤ θ ^ Fintype.card (Parts π₁) * Λ₁ ^ n := by
      simp_rw [hI₁]
      rw [prod_mul_distrib, prod_const, card_univ]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc ∏ β : Parts π₁, ∫ t, |blockProd f β.1 t| * m₁ t
          ≤ ∏ _β : Parts π₁, Λ₁ :=
            prod_le_prod₀ (fun β _ => integral_nonneg fun t =>
              mul_nonneg (abs_nonneg _) (hm₁ t)) (fun β _ => hΛ₁b β.1 (π₁.nonempty_of_mem_parts β.2))
        _ = Λ₁ ^ Fintype.card (Parts π₁) := by rw [prod_const, card_univ]
        _ ≤ Λ₁ ^ n := pow_le_pow_right₀ hΛ₁ hc₁
    have hP₂ : ∏ γ : Parts π₂, ∫ t, |blockProd g γ.1 t| * (θ * m₂ t)
        ≤ θ ^ Fintype.card (Parts π₂) * Λ₂ ^ n' := by
      simp_rw [hI₂]
      rw [prod_mul_distrib, prod_const, card_univ]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc ∏ γ : Parts π₂, ∫ t, |blockProd g γ.1 t| * m₂ t
          ≤ ∏ _γ : Parts π₂, Λ₂ :=
            prod_le_prod₀ (fun γ _ => integral_nonneg fun t =>
              mul_nonneg (abs_nonneg _) (hm₂ t)) (fun γ _ => hΛ₂b γ.1 (π₂.nonempty_of_mem_parts γ.2))
        _ = Λ₂ ^ Fintype.card (Parts π₂) := by rw [prod_const, card_univ]
        _ ≤ Λ₂ ^ n' := pow_le_pow_right₀ hΛ₂ hc₂
    have hP₁0 : 0 ≤ ∏ β : Parts π₁, ∫ t, |blockProd f β.1 t| * (θ * m₁ t) :=
      prod_nonneg fun β _ => integral_nonneg fun t =>
        mul_nonneg (abs_nonneg _) (mul_nonneg hθ0 (hm₁ t))
    have hP₂0 : 0 ≤ ∏ γ : Parts π₂, ∫ t, |blockProd g γ.1 t| * (θ * m₂ t) :=
      prod_nonneg fun γ _ => integral_nonneg fun t =>
        mul_nonneg (abs_nonneg _) (mul_nonneg hθ0 (hm₂ t))
    -- `θ^{|π₁|+|π₂|} / θ² ≤ θ^{n+n'}`
    have hθpow : θ ^ Fintype.card (Parts π₁) * θ ^ Fintype.card (Parts π₂)
        ≤ θ ^ (n + n') * θ ^ 2 := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hθ (by omega)
    have hfac : ((Fintype.card (Parts π₁ ⊕ Parts π₂)).factorial : ℝ) ≤ (n + n').factorial := by
      exact_mod_cast Nat.factorial_le hcard
    have hbc : 0 ≤ b * c := mul_nonneg hb0 hc0
    calc ((Fintype.card (Parts π₁ ⊕ Parts π₂)).factorial : ℝ) * (b / θ * (c / θ) *
          ((∏ β : Parts π₁, ∫ t, |blockProd f β.1 t| * (θ * m₁ t))
            * ∏ γ : Parts π₂, ∫ t, |blockProd g γ.1 t| * (θ * m₂ t)))
        ≤ (n + n').factorial * (b / θ * (c / θ) *
          ((θ ^ Fintype.card (Parts π₁) * Λ₁ ^ n) * (θ ^ Fintype.card (Parts π₂) * Λ₂ ^ n'))) := by
          gcongr
      _ = (n + n').factorial * (b * c) * Λ₁ ^ n * Λ₂ ^ n'
          * ((θ ^ Fintype.card (Parts π₁) * θ ^ Fintype.card (Parts π₂)) / θ ^ 2) := by
          field_simp
      _ ≤ (n + n').factorial * (b * c) * Λ₁ ^ n * Λ₂ ^ n' * ((θ ^ (n + n') * θ ^ 2) / θ ^ 2) := by
          gcongr
      _ = (n + n').factorial * θ ^ (n + n') * Λ₁ ^ n * Λ₂ ^ n' * (b * c) := by
          field_simp
  calc ∑ π₁ : Finpartition (univ : Finset (Fin n)), ∑ π₂ : Finpartition (univ : Finset (Fin n')),
        (Fintype.card (Parts π₁ ⊕ Parts π₂)).factorial * (b / θ * (c / θ) *
          ((∏ β : Parts π₁, ∫ t, |blockProd f β.1 t| * (θ * m₁ t))
            * ∏ γ : Parts π₂, ∫ t, |blockProd g γ.1 t| * (θ * m₂ t)))
      ≤ ∑ _π₁ : Finpartition (univ : Finset (Fin n)), ∑ _π₂ : Finpartition (univ : Finset (Fin n')),
        ((n + n').factorial * θ ^ (n + n') * Λ₁ ^ n * Λ₂ ^ n' * (b * c)) :=
        sum_le_sum fun π₁ _ => sum_le_sum fun π₂ _ => hterm π₁ π₂
    _ = _ := by
        rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul]
        ring

end MellinAveraging.Minors

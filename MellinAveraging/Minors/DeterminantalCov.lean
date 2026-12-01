import Mathlib

/-!
# Two-level determinantal processes: the covariance is quadratic in the off-diagonal kernel

App. A.2 bounds the covariance of thermal observables at two ranks `r < r'`: "Subtracting the
product of the two means removes every term that stays within one rank. Each remaining term
must go from rank `r` to `r'` and back, so it contains at least two off-diagonal blocks." This
file proves that mechanism for a determinantal point process on a finite two-level ground set
`ι ⊕ κ` (level `r` and level `r'`), for products of any numbers of linear statistics at each level.

The determinantal structure is an explicit hypothesis (`IsTwoLevelDeterminantal`): the inclusion
probabilities are block determinants of a kernel with diagonal blocks `K₁₁`, `K₂₂` (the one-level
kernels) and off-diagonal blocks `K₁₂`, `K₂₁` (eq:minorkernel). For the GUE minor process this is
the Johansson–Nordenstam theorem, to be supplied separately.

## Main statements

* `exists_inr_eq_inl`: a permutation of `ι ⊕ κ` that sends a point of level 1 to level 2 also
  sends a point of level 2 to level 1 ("there and back").
* `abs_det_fromBlocks_sub_le`: `|det [[A, B], [C, D]] - det A · det D| ≤ N! · b · c · m^{N-2}`
  where `|B| ≤ b`, `|C| ≤ c` entrywise, all entries are `≤ m`, and `N` is the total size.
* `expect_prod_stat_mul_prod_stat`: moments of products of linear statistics as sums of
  inclusion probabilities.
* `abs_cov_prod_stat_le`: for products `F₁ = ∏_{a<n} Λ_{f_a}` at level 1 and
  `F₂ = ∏_{b<n'} Λ_{g_b}` at level 2,
  `|Cov(F₁, F₂)| ≤ (n+n')! · b · c · m^{n+n'-2} · ∏_a ‖f_a‖₁ · ∏_b ‖g_b‖₁`.
* `abs_cov_prod_stat_le_envelope`: with off-diagonal kernel bounds `b, c ≤ C₀ min(1, M/k)`,
  `|Cov(F₁, F₂)| ≤ (n+n')! C₀² m^{n+n'-2} ∏‖f_a‖₁ ∏‖g_b‖₁ · min(1, M²/k²)`, the shape of eq:cov2
  with `M = L^{2/3}`.
* One statistic per level: `cov_stat_eq`, the exact formula
  `Cov(Λ_f, Λ_g) = -∑_{x,y} f(x) g(y) K₁₂(x,y) K₂₁(y,x)`, and `abs_cov_stat_le_hs`,
  `|Cov(Λ_f, Λ_g)| ≤ ‖K₁₂‖_{f,g} ‖K₂₁‖_{f,g}` with thermally weighted Hilbert–Schmidt norms
  `‖K‖²_{f,g} = ∑_{x,y} |f(x)||g(y)| K(x,y)²`.
-/

open Finset Matrix

namespace MellinAveraging.Minors

/-! ## There and back -/

/-- A permutation of `ι ⊕ κ` that sends some point of the first level to the second level also
sends some point of the second level to the first. -/
lemma exists_inr_eq_inl {ι κ : Type*} [Finite κ] (σ : Equiv.Perm (ι ⊕ κ)) {a : ι} {y : κ}
    (h : σ (Sum.inl a) = Sum.inr y) : ∃ z : κ, ∃ w : ι, σ (Sum.inr z) = Sum.inl w := by
  by_contra hcon
  push Not at hcon
  have hR : ∀ z, ∃ z', σ (Sum.inr z) = Sum.inr z' := fun z => by
    rcases hσ : σ (Sum.inr z) with w | z'
    · exact absurd hσ (hcon z w)
    · exact ⟨z', rfl⟩
  choose g hg using hR
  have ginj : Function.Injective g := fun z₁ z₂ h12 => by
    have h1 := hg z₁
    rw [h12, ← hg z₂] at h1
    exact Sum.inr_injective (σ.injective h1)
  obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.1 ginj) y
  have : σ (Sum.inr z) = σ (Sum.inl a) := by rw [hg, hz, h]
  exact Sum.inr_ne_inl (σ.injective this)

/-- A product over a finite set with two distinguished factors bounded by `c` and `b` and all
factors bounded by `m`: `|∏ f| ≤ c · b · m^{N-2}`. -/
lemma abs_prod_le_of_two {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) {i₀ j₀ : α}
    (hij : i₀ ≠ j₀) {m b c : ℝ} (hc : |f i₀| ≤ c) (hb : |f j₀| ≤ b)
    (hall : ∀ i, |f i| ≤ m) :
    |∏ i, f i| ≤ c * b * m ^ (Fintype.card α - 2) := by
  have hi : i₀ ∈ (univ : Finset α) := mem_univ _
  have hj : j₀ ∈ (univ : Finset α).erase i₀ := mem_erase.2 ⟨hij.symm, mem_univ _⟩
  rw [← mul_prod_erase _ f hi, ← mul_prod_erase _ f hj, abs_mul, abs_mul]
  have hcard : ((univ.erase i₀).erase j₀).card = Fintype.card α - 2 := by
    rw [card_erase_of_mem hj, card_erase_of_mem hi, card_univ]; omega
  have hrest : |∏ i ∈ (univ.erase i₀).erase j₀, f i| ≤ m ^ (Fintype.card α - 2) := by
    rw [abs_prod, ← hcard]
    calc ∏ i ∈ (univ.erase i₀).erase j₀, |f i| ≤ ∏ _i ∈ (univ.erase i₀).erase j₀, m :=
          prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hall i)
      _ = m ^ ((univ.erase i₀).erase j₀).card := prod_const m
  have hc0 : 0 ≤ c := (abs_nonneg _).trans hc
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hb
  calc |f i₀| * (|f j₀| * |∏ i ∈ (univ.erase i₀).erase j₀, f i|)
      ≤ c * (b * m ^ (Fintype.card α - 2)) :=
        mul_le_mul hc (mul_le_mul hb hrest (abs_nonneg _) hb0) (by positivity) hc0
    _ = c * b * m ^ (Fintype.card α - 2) := by ring

/-! ## Block determinants -/

/-- **There and back for block determinants.** If the off-diagonal blocks are entrywise bounded
by `b` and `c` and all entries by `m`, then
`|det [[A, B], [C, D]] - det A · det D| ≤ N! · b · c · m^{N-2}` with `N` the total size: every
term of the Leibniz expansion that is not block diagonal contains an entry of `C` and an entry
of `B`. -/
theorem abs_det_fromBlocks_sub_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ)
    {m b c : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbm : b ≤ m) (hcm : c ≤ m)
    (hA : ∀ i j, |A i j| ≤ m) (hD : ∀ i j, |D i j| ≤ m) (hB : ∀ i j, |B i j| ≤ b)
    (hC : ∀ i j, |C i j| ≤ c) :
    |(fromBlocks A B C D).det - A.det * D.det|
      ≤ (Fintype.card (ι ⊕ κ)).factorial * (b * c * m ^ (Fintype.card (ι ⊕ κ) - 2)) := by
  set M := fromBlocks A B C D with hM
  set M₀ := fromBlocks A B 0 D with hM₀
  have hall : ∀ i j, |M i j| ≤ m := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact hA i j
    · exact (hB i j).trans hbm
    · exact (hC i j).trans hcm
    · exact hD i j
  rw [← det_fromBlocks_zero₂₁ A B D, det_apply', det_apply', ← sum_sub_distrib]
  have hterm : ∀ σ : Equiv.Perm (ι ⊕ κ),
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i
        - ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M₀ (σ i) i|
        ≤ b * c * m ^ (Fintype.card (ι ⊕ κ) - 2) := by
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
      rw [h0, sub_zero]
      have hne : (Sum.inl a : ι ⊕ κ) ≠ Sum.inr z := Sum.inl_ne_inr
      have := abs_prod_le_of_two (fun i => M (σ i) i) hne
        (show |M (σ (Sum.inl a)) (Sum.inl a)| ≤ c by rw [hay, hM]; exact hC y a)
        (show |M (σ (Sum.inr z)) (Sum.inr z)| ≤ b by rw [hzw, hM]; exact hB w z)
        (fun i => hall _ _)
      calc |∏ i, M (σ i) i| ≤ c * b * m ^ (Fintype.card (ι ⊕ κ) - 2) := this
        _ = b * c * m ^ (Fintype.card (ι ⊕ κ) - 2) := by ring
    · push Not at hcross
      have heq : ∏ i, M (σ i) i = ∏ i, M₀ (σ i) i := by
        apply prod_congr rfl
        intro i _
        rcases i with a | z
        · rcases hσ : σ (Sum.inl a) with a' | y
          · simp [hM, hM₀]
          · exact absurd hσ (hcross a y)
        · rcases σ (Sum.inr z) with a' | y <;> simp [hM, hM₀]
      rw [heq, sub_self, abs_zero]
      positivity
  calc |∑ σ : Equiv.Perm (ι ⊕ κ), (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i
        - ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M₀ (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (ι ⊕ κ), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i
        - ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M₀ (σ i) i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (ι ⊕ κ), b * c * m ^ (Fintype.card (ι ⊕ κ) - 2) :=
        sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card (ι ⊕ κ)).factorial * (b * c * m ^ (Fintype.card (ι ⊕ κ) - 2)) := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- A block matrix with an empty second block has the determinant of its first block. -/
lemma det_fromBlocks_of_isEmpty_right {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [IsEmpty κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) : (fromBlocks A B C D).det = A.det := by
  have hC : C = 0 := Matrix.ext fun i _ => isEmptyElim i
  rw [hC, det_fromBlocks_zero₂₁, det_isEmpty (A := D), mul_one]

/-- A block matrix with an empty first block has the determinant of its second block. -/
lemma det_fromBlocks_of_isEmpty_left {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [IsEmpty ι] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) : (fromBlocks A B C D).det = D.det := by
  have hB : B = 0 := Matrix.ext fun i _ => isEmptyElim i
  rw [hB, det_fromBlocks_zero₁₂, det_isEmpty (A := A), one_mul]

/-! ## Two-level point processes on a finite ground set -/

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Expectation under a law `p` of two-level configurations `(S₁, S₂)` (`S₁ ⊆ ι` at level `r`,
`S₂ ⊆ κ` at level `r'`). -/
def expect (p : Finset ι × Finset κ → ℝ) (F : Finset ι × Finset κ → ℝ) : ℝ :=
  ∑ S, p S * F S

/-- The inclusion probability `P(T₁ ⊆ S₁, T₂ ⊆ S₂)`. -/
def incl (p : Finset ι × Finset κ → ℝ) (T₁ : Finset ι) (T₂ : Finset κ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset ι × Finset κ => T₁ ⊆ S.1 ∧ T₂ ⊆ S.2), p S

/-- The kernel block matrix on `T₁ ⊔ T₂`. -/
def blockKernel (K₁₁ : Matrix ι ι ℝ) (K₁₂ : Matrix ι κ ℝ) (K₂₁ : Matrix κ ι ℝ)
    (K₂₂ : Matrix κ κ ℝ) (T₁ : Finset ι) (T₂ : Finset κ) : Matrix (T₁ ⊕ T₂) (T₁ ⊕ T₂) ℝ :=
  fromBlocks (K₁₁.submatrix (Subtype.val : T₁ → ι) Subtype.val)
    (K₁₂.submatrix (Subtype.val : T₁ → ι) (Subtype.val : T₂ → κ))
    (K₂₁.submatrix (Subtype.val : T₂ → κ) (Subtype.val : T₁ → ι))
    (K₂₂.submatrix (Subtype.val : T₂ → κ) Subtype.val)

/-- **Hypothesis: two-level determinantal structure** (for GUE corners, the Johansson–Nordenstam
minor process with kernel eq:minorkernel): every inclusion probability is the determinant of the
block kernel. -/
def IsTwoLevelDeterminantal (p : Finset ι × Finset κ → ℝ) (K₁₁ : Matrix ι ι ℝ)
    (K₁₂ : Matrix ι κ ℝ) (K₂₁ : Matrix κ ι ℝ) (K₂₂ : Matrix κ κ ℝ) : Prop :=
  ∀ (T₁ : Finset ι) (T₂ : Finset κ), incl p T₁ T₂ = (blockKernel K₁₁ K₁₂ K₂₁ K₂₂ T₁ T₂).det

/-- The linear statistic `Λ_f = ∑_{x ∈ S₁} f(x)` at level 1 (e.g. `Z_r(β)` with
`f = e^{-β·}`). -/
def stat₁ (f : ι → ℝ) (S : Finset ι × Finset κ) : ℝ := ∑ x ∈ S.1, f x

/-- The linear statistic `Λ_g = ∑_{y ∈ S₂} g(y)` at level 2. -/
def stat₂ (g : κ → ℝ) (S : Finset ι × Finset κ) : ℝ := ∑ y ∈ S.2, g y

/-- A product of `n` linear statistics on a configuration `S` expands over `n`-tuples of points:
`∏_a ∑_{x ∈ S} f_a(x) = ∑_{x : Fin n → α} ∏_a f_a(x_a) · 1[{x_a} ⊆ S]`. -/
lemma prod_sum_mem_eq {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (f : Fin n → α → ℝ)
    (S : Finset α) :
    ∏ a, ∑ x ∈ S, f a x
      = ∑ x : Fin n → α, (∏ a, f a (x a)) * (if univ.image x ⊆ S then 1 else 0) := by
  have h1 : ∀ a, ∑ x ∈ S, f a x = ∑ x, f a x * (if x ∈ S then 1 else 0) := fun a => by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    congr 1
    ext x; simp
  simp_rw [h1]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  congr 1
  by_cases hx : univ.image x ⊆ S
  · simp only [hx, ↓reduceIte]
    apply prod_eq_one
    intro a _
    simp only [hx (mem_image_of_mem x (mem_univ a)), ↓reduceIte]
  · simp only [hx, ↓reduceIte]
    have : ∃ a, x a ∉ S := by
      by_contra hcon
      push Not at hcon
      apply hx
      intro y hy
      obtain ⟨a, _, rfl⟩ := mem_image.1 hy
      exact hcon a
    obtain ⟨a, ha⟩ := this
    exact prod_eq_zero (mem_univ a) (by simp only [ha, ↓reduceIte])

/-- Mixed moments of products of linear statistics at the two levels are sums of inclusion
probabilities. -/
theorem expect_prod_stat_mul_prod_stat (p : Finset ι × Finset κ → ℝ) {n n' : ℕ}
    (f : Fin n → ι → ℝ) (g : Fin n' → κ → ℝ) :
    expect p (fun S => (∏ a, stat₁ (f a) S) * ∏ b, stat₂ (g b) S)
      = ∑ x : Fin n → ι, ∑ y : Fin n' → κ,
          (∏ a, f a (x a)) * (∏ b, g b (y b)) * incl p (univ.image x) (univ.image y) := by
  unfold expect incl stat₁ stat₂
  simp_rw [prod_sum_mem_eq f, prod_sum_mem_eq g, sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hx : univ.image x ⊆ S.1 <;> by_cases hy : univ.image y ⊆ S.2 <;> simp [hx, hy]
  ring

/-- The level-1 moment. -/
theorem expect_prod_stat₁ (p : Finset ι × Finset κ → ℝ) {n : ℕ} (f : Fin n → ι → ℝ) :
    expect p (fun S => ∏ a, stat₁ (f a) S)
      = ∑ x : Fin n → ι, (∏ a, f a (x a)) * incl p (univ.image x) ∅ := by
  unfold expect incl stat₁
  simp_rw [prod_sum_mem_eq f, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hx : univ.image x ⊆ S.1 <;> simp [hx]
  ring

/-- The level-2 moment. -/
theorem expect_prod_stat₂ (p : Finset ι × Finset κ → ℝ) {n' : ℕ} (g : Fin n' → κ → ℝ) :
    expect p (fun S => ∏ b, stat₂ (g b) S)
      = ∑ y : Fin n' → κ, (∏ b, g b (y b)) * incl p ∅ (univ.image y) := by
  unfold expect incl stat₂
  simp_rw [prod_sum_mem_eq g, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hy : univ.image y ⊆ S.2 <;> simp [hy]
  ring

/-- The covariance of the two products is a sum of connected inclusion probabilities:
`Cov(F₁, F₂) = ∑_{x,y} ∏f ∏g [P(x ⊆ S₁, y ⊆ S₂) - P(x ⊆ S₁) P(y ⊆ S₂)]`. -/
theorem cov_prod_stat_eq (p : Finset ι × Finset κ → ℝ) {n n' : ℕ} (f : Fin n → ι → ℝ)
    (g : Fin n' → κ → ℝ) :
    expect p (fun S => (∏ a, stat₁ (f a) S) * ∏ b, stat₂ (g b) S)
        - expect p (fun S => ∏ a, stat₁ (f a) S) * expect p (fun S => ∏ b, stat₂ (g b) S)
      = ∑ x : Fin n → ι, ∑ y : Fin n' → κ, (∏ a, f a (x a)) * (∏ b, g b (y b))
          * (incl p (univ.image x) (univ.image y)
              - incl p (univ.image x) ∅ * incl p ∅ (univ.image y)) := by
  rw [expect_prod_stat_mul_prod_stat, expect_prod_stat₁, expect_prod_stat₂, sum_mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  ring

/-- **The covariance mechanism of App. A.2.** For a two-level determinantal process whose kernel
has entries bounded by `m ≥ 1` and off-diagonal blocks bounded by `b` and `c`, the covariance of
`F₁ = ∏_{a<n} Λ_{f_a}` (level 1) and `F₂ = ∏_{b<n'} Λ_{g_b}` (level 2) obeys
`|Cov(F₁, F₂)| ≤ (n+n')! · b · c · m^{n+n'-2} · ∏_a ‖f_a‖₁ · ∏_b ‖g_b‖₁`:
quadratic in the off-diagonal kernel. -/
theorem abs_cov_prod_stat_le {p : Finset ι × Finset κ → ℝ} {K₁₁ : Matrix ι ι ℝ}
    {K₁₂ : Matrix ι κ ℝ} {K₂₁ : Matrix κ ι ℝ} {K₂₂ : Matrix κ κ ℝ}
    (hdet : IsTwoLevelDeterminantal p K₁₁ K₁₂ K₂₁ K₂₂) {n n' : ℕ} (f : Fin n → ι → ℝ)
    (g : Fin n' → κ → ℝ) {m b c : ℝ} (hm : 1 ≤ m) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbm : b ≤ m)
    (hcm : c ≤ m) (h₁₁ : ∀ i j, |K₁₁ i j| ≤ m) (h₂₂ : ∀ i j, |K₂₂ i j| ≤ m)
    (h₁₂ : ∀ i j, |K₁₂ i j| ≤ b) (h₂₁ : ∀ i j, |K₂₁ i j| ≤ c) :
    |expect p (fun S => (∏ a, stat₁ (f a) S) * ∏ b, stat₂ (g b) S)
        - expect p (fun S => ∏ a, stat₁ (f a) S) * expect p (fun S => ∏ b, stat₂ (g b) S)|
      ≤ (n + n').factorial * (b * c * m ^ (n + n' - 2))
          * ((∏ a, ∑ x, |f a x|) * ∏ b, ∑ y, |g b y|) := by
  have hm0 : 0 ≤ m := by linarith
  set E : ℝ := (n + n').factorial * (b * c * m ^ (n + n' - 2)) with hE
  have hE0 : 0 ≤ E := by positivity
  -- each connected inclusion probability is bounded by `E`
  have hbr : ∀ (T₁ : Finset ι) (T₂ : Finset κ), T₁.card ≤ n → T₂.card ≤ n' →
      |incl p T₁ T₂ - incl p T₁ ∅ * incl p ∅ T₂| ≤ E := by
    intro T₁ T₂ h1 h2
    have e1 : incl p T₁ ∅ = (K₁₁.submatrix (Subtype.val : T₁ → ι) Subtype.val).det := by
      rw [hdet, blockKernel]
      have : IsEmpty (↥(∅ : Finset κ)) := ⟨fun x => Finset.notMem_empty x.1 x.2⟩
      exact det_fromBlocks_of_isEmpty_right _ _ _ _
    have e2 : incl p ∅ T₂ = (K₂₂.submatrix (Subtype.val : T₂ → κ) Subtype.val).det := by
      rw [hdet, blockKernel]
      have : IsEmpty (↥(∅ : Finset ι)) := ⟨fun x => Finset.notMem_empty x.1 x.2⟩
      exact det_fromBlocks_of_isEmpty_left _ _ _ _
    rw [e1, e2, hdet, blockKernel]
    refine (abs_det_fromBlocks_sub_le _ _ _ _ hm0 hb hc hbm hcm (fun i j => h₁₁ _ _)
      (fun i j => h₂₂ _ _) (fun i j => h₁₂ _ _) (fun i j => h₂₁ _ _)).trans ?_
    have hN : Fintype.card (↥T₁ ⊕ ↥T₂) ≤ n + n' := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]; omega
    rw [hE]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact_mod_cast Nat.factorial_le hN
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ hm (by omega)
  rw [cov_prod_stat_eq]
  calc |∑ x : Fin n → ι, ∑ y : Fin n' → κ, (∏ a, f a (x a)) * (∏ b, g b (y b))
          * (incl p (univ.image x) (univ.image y)
              - incl p (univ.image x) ∅ * incl p ∅ (univ.image y))|
      ≤ ∑ x : Fin n → ι, ∑ y : Fin n' → κ, (∏ a, |f a (x a)|) * (∏ b, |g b (y b)|) * E := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_mul, abs_prod, abs_prod]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply hbr
        · exact (card_image_le).trans (by simp)
        · exact (card_image_le).trans (by simp)
    _ = E * ((∏ a, ∑ x, |f a x|) * ∏ b, ∑ y, |g b y|) := by
        rw [prod_univ_sum, prod_univ_sum, Fintype.piFinset_univ, Fintype.piFinset_univ,
          sum_mul_sum, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        ring
    _ = E * ((∏ a, ∑ x, |f a x|) * ∏ b, ∑ y, |g b y|) := rfl

/-- `min(1, a)² = min(1, a²)` for `a ≥ 0`. -/
lemma min_one_sq {a : ℝ} (ha : 0 ≤ a) : min 1 a ^ 2 = min 1 (a ^ 2) := by
  rcases le_total a 1 with h | h
  · rw [min_eq_right h, min_eq_right (by nlinarith)]
  · rw [min_eq_left h, min_eq_left (by nlinarith), one_pow]

/-- eq:cov2 from off-diagonal kernel bounds: if both off-diagonal blocks are bounded by
`C₀ · min(1, M/k)` (for the GUE minors, `M/k ∼ L^{2/3}/k = 1/(2σ)`), then
`|Cov(F₁, F₂)| ≤ (n+n')! C₀² m^{n+n'-2} ∏‖f_a‖₁ ∏‖g_b‖₁ · min(1, M²/k²)`. -/
theorem abs_cov_prod_stat_le_envelope {p : Finset ι × Finset κ → ℝ} {K₁₁ : Matrix ι ι ℝ}
    {K₁₂ : Matrix ι κ ℝ} {K₂₁ : Matrix κ ι ℝ} {K₂₂ : Matrix κ κ ℝ}
    (hdet : IsTwoLevelDeterminantal p K₁₁ K₁₂ K₂₁ K₂₂) {n n' : ℕ} (f : Fin n → ι → ℝ)
    (g : Fin n' → κ → ℝ) {m C₀ M k : ℝ} (hm : 1 ≤ m) (hC₀ : 0 ≤ C₀) (hC₀m : C₀ ≤ m)
    (hM : 0 ≤ M) (hk : 0 < k)
    (h₁₁ : ∀ i j, |K₁₁ i j| ≤ m) (h₂₂ : ∀ i j, |K₂₂ i j| ≤ m)
    (h₁₂ : ∀ i j, |K₁₂ i j| ≤ C₀ * min 1 (M / k)) (h₂₁ : ∀ i j, |K₂₁ i j| ≤ C₀ * min 1 (M / k)) :
    |expect p (fun S => (∏ a, stat₁ (f a) S) * ∏ b, stat₂ (g b) S)
        - expect p (fun S => ∏ a, stat₁ (f a) S) * expect p (fun S => ∏ b, stat₂ (g b) S)|
      ≤ (n + n').factorial * C₀ ^ 2 * m ^ (n + n' - 2)
          * ((∏ a, ∑ x, |f a x|) * ∏ b, ∑ y, |g b y|) * min 1 (M ^ 2 / k ^ 2) := by
  have hmin0 : 0 ≤ min 1 (M / k) := le_min zero_le_one (div_nonneg hM hk.le)
  have hmin1 : min 1 (M / k) ≤ 1 := min_le_left _ _
  have hb : 0 ≤ C₀ * min 1 (M / k) := mul_nonneg hC₀ hmin0
  have hbm : C₀ * min 1 (M / k) ≤ m :=
    (mul_le_of_le_one_right hC₀ hmin1).trans hC₀m
  have h := abs_cov_prod_stat_le hdet f g hm hb hb hbm hbm h₁₁ h₂₂ h₁₂ h₂₁
  refine h.trans (le_of_eq ?_)
  have hsq : min 1 (M / k) * min 1 (M / k) = min 1 (M ^ 2 / k ^ 2) := by
    rw [← sq, min_one_sq (div_nonneg hM hk.le), div_pow]
  calc (n + n').factorial * (C₀ * min 1 (M / k) * (C₀ * min 1 (M / k)) * m ^ (n + n' - 2))
        * ((∏ a, ∑ x, |f a x|) * ∏ b, ∑ y, |g b y|)
      = (n + n').factorial * C₀ ^ 2 * m ^ (n + n' - 2)
          * ((∏ a, ∑ x, |f a x|) * ∏ b, ∑ y, |g b y|) * (min 1 (M / k) * min 1 (M / k)) := by
        ring
    _ = _ := by rw [hsq]

/-! ## One statistic per level: the exact covariance -/

/-- The determinant of a block matrix with one-point blocks: `ad - bc`. -/
lemma det_fromBlocks_unique {α β : Type*} [Fintype α] [DecidableEq α] [Unique α] [Fintype β]
    [DecidableEq β] [Unique β] (A : Matrix α α ℝ) (B : Matrix α β ℝ) (C : Matrix β α ℝ)
    (D : Matrix β β ℝ) :
    (fromBlocks A B C D).det
      = A default default * D default default - B default default * C default default := by
  have hne : (Sum.inl default : α ⊕ β) ≠ Sum.inr default := Sum.inl_ne_inr
  have h1s : (1 : Equiv.Perm (α ⊕ β)) ≠ Equiv.swap (Sum.inl default) (Sum.inr default) := by
    intro h
    have := congrArg (fun σ : Equiv.Perm (α ⊕ β) => σ (Sum.inl default)) h
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left] at this
    exact hne this
  have huniv : (univ : Finset (Equiv.Perm (α ⊕ β)))
      = {1, Equiv.swap (Sum.inl default) (Sum.inr default)} := by
    symm
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_perm, Fintype.card_sum, Fintype.card_unique,
      Fintype.card_unique, card_pair h1s]
    rfl
  rw [det_apply', huniv, sum_pair h1s, Equiv.Perm.sign_swap hne]
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, Equiv.Perm.coe_one, id_eq,
    Equiv.swap_apply_left, Equiv.swap_apply_right, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
    Units.val_neg, Int.cast_neg, one_mul, neg_one_mul]
  ring

/-- **One thermal trace per level.** For a two-level determinantal process,
`Cov(Λ_f, Λ_g) = -∑_{x,y} f(x) g(y) K₁₂(x,y) K₂₁(y,x)`: the covariance of one statistic at
each level is exactly `-Tr(f K₁₂ g K₂₁)`, a product of the two off-diagonal blocks. -/
theorem cov_stat_eq {p : Finset ι × Finset κ → ℝ} {K₁₁ : Matrix ι ι ℝ}
    {K₁₂ : Matrix ι κ ℝ} {K₂₁ : Matrix κ ι ℝ} {K₂₂ : Matrix κ κ ℝ}
    (hdet : IsTwoLevelDeterminantal p K₁₁ K₁₂ K₂₁ K₂₂) (f : ι → ℝ) (g : κ → ℝ) :
    expect p (fun S => stat₁ f S * stat₂ g S)
        - expect p (fun S => stat₁ f S) * expect p (fun S => stat₂ g S)
      = -∑ x, ∑ y, f x * g y * (K₁₂ x y * K₂₁ y x) := by
  have h := cov_prod_stat_eq p (fun _ : Fin 1 => f) (fun _ : Fin 1 => g)
  simp only [Fin.prod_univ_one] at h
  rw [h]
  have hsum : ∀ (F : (Fin 1 → ι) → (Fin 1 → κ) → ℝ),
      ∑ x : Fin 1 → ι, ∑ y : Fin 1 → κ, F x y = ∑ x : ι, ∑ y : κ, F (fun _ => x) (fun _ => y) := by
    intro F
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rw [← (Equiv.funUnique (Fin 1) κ).symm.sum_comp]
    rfl
  rw [hsum, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  have hx : (univ : Finset (Fin 1)).image (fun _ => x) = {x} := image_const univ_nonempty x
  have hy : (univ : Finset (Fin 1)).image (fun _ => y) = {y} := image_const univ_nonempty y
  simp only [hx, hy]
  have e12 : incl p {x} {y} = K₁₁ x x * K₂₂ y y - K₁₂ x y * K₂₁ y x := by
    rw [hdet, blockKernel, det_fromBlocks_unique]
    simp
  have e1 : incl p {x} ∅ = K₁₁ x x := by
    rw [hdet, blockKernel]
    have : IsEmpty (↥(∅ : Finset κ)) := ⟨fun z => Finset.notMem_empty z.1 z.2⟩
    rw [det_fromBlocks_of_isEmpty_right, det_unique]
    simp
  have e2 : incl p ∅ {y} = K₂₂ y y := by
    rw [hdet, blockKernel]
    have : IsEmpty (↥(∅ : Finset ι)) := ⟨fun z => Finset.notMem_empty z.1 z.2⟩
    rw [det_fromBlocks_of_isEmpty_left, det_unique]
    simp
  rw [e12, e1, e2]
  ring

/-- Weighted Hilbert–Schmidt bound for one statistic per level:
`|Cov(Λ_f, Λ_g)| ≤ ‖K₁₂‖_{f,g} ‖K₂₁‖_{f,g}` with
`‖K‖²_{f,g} = ∑_{x,y} |f(x)| |g(y)| K(x,y)²` (thermal weights on both sides). -/
theorem abs_cov_stat_le_hs {p : Finset ι × Finset κ → ℝ} {K₁₁ : Matrix ι ι ℝ}
    {K₁₂ : Matrix ι κ ℝ} {K₂₁ : Matrix κ ι ℝ} {K₂₂ : Matrix κ κ ℝ}
    (hdet : IsTwoLevelDeterminantal p K₁₁ K₁₂ K₂₁ K₂₂) (f : ι → ℝ) (g : κ → ℝ) :
    |expect p (fun S => stat₁ f S * stat₂ g S)
        - expect p (fun S => stat₁ f S) * expect p (fun S => stat₂ g S)|
      ≤ √(∑ x, ∑ y, |f x| * |g y| * K₁₂ x y ^ 2)
          * √(∑ x, ∑ y, |f x| * |g y| * K₂₁ y x ^ 2) := by
  rw [cov_stat_eq hdet, abs_neg]
  set w : ι × κ → ℝ := fun z => √(|f z.1| * |g z.2|) with hw
  have hw2 : ∀ z, w z ^ 2 = |f z.1| * |g z.2| := fun z => Real.sq_sqrt (by positivity)
  have hdouble : ∀ F : ι → κ → ℝ, ∑ x, ∑ y, F x y = ∑ z : ι × κ, F z.1 z.2 := fun F => by
    rw [← univ_product_univ, sum_product]
  calc |∑ x, ∑ y, f x * g y * (K₁₂ x y * K₂₁ y x)|
      ≤ ∑ z : ι × κ, (w z * |K₁₂ z.1 z.2|) * (w z * |K₂₁ z.2 z.1|) := by
        rw [hdouble]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ => ?_))
        have : (w z * |K₁₂ z.1 z.2|) * (w z * |K₂₁ z.2 z.1|)
            = w z ^ 2 * (|K₁₂ z.1 z.2| * |K₂₁ z.2 z.1|) := by ring
        rw [this, hw2, abs_mul, abs_mul, abs_mul]
    _ ≤ √(∑ z : ι × κ, (w z * |K₁₂ z.1 z.2|) ^ 2) * √(∑ z : ι × κ, (w z * |K₂₁ z.2 z.1|) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ x, ∑ y, |f x| * |g y| * K₁₂ x y ^ 2)
          * √(∑ x, ∑ y, |f x| * |g y| * K₂₁ y x ^ 2) := by
        rw [hdouble (fun x y => |f x| * |g y| * K₁₂ x y ^ 2),
          hdouble (fun x y => |f x| * |g y| * K₂₁ y x ^ 2)]
        congr 2
        · refine sum_congr rfl fun z _ => ?_
          rw [mul_pow, hw2, sq_abs]
        · refine sum_congr rfl fun z _ => ?_
          rw [mul_pow, hw2, sq_abs]

end MellinAveraging.Minors

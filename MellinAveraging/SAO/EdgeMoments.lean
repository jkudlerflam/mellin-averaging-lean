import Mathlib
import MellinAveraging.SAO.PathExpansion
import MellinAveraging.SAO.DiagonalAverage
import MellinAveraging.Airy.Moments

/-!
# Edge moments of the paper's tridiagonal matrix

Step (3) of the moment-method route, as far as it is proved.

* `sum_flatCount`, `sum_step_eq`, `even_length_sub_flat`, `even_length_of_even_flatCount` —
  a closed Motzkin path has an even number of up/down steps, so if all flat counts are even the
  length is even.
* `integral_trace_tridiag_pow_odd` — for a symmetric diagonal `E Tr G^k = 0` for odd `k`.
* `paperHop` (`b_m = √(m+1)`, `eq:Jinfty`), `edgeTime` (`k_L = 2⌊τ L^{2/3}⌋`), `edgeMoment`
  (`(2√L)^{-k} E Tr G_L^k` with `N(0, v)` diagonal); `edgeMoment_eq_pathSum` — exact formula as
  a sum over paired Motzkin paths; `edgeMoment_odd`.
* `airyOnePoint τ = e^{τ³/12}/(2√π τ^{3/2})`, `airyOnePoint_eq_integral` — equals
  `∫ e^{τx} K_Ai(x,x) dx` (from `MellinAveraging.Airy.Moments`).
* `EdgeMomentLimit v` — the precise statement `edgeMoment v L k_L → 2 · airyOnePoint τ` that
  remains to be proved (for `v = 2`). It is the moment form of the convergence of
  `L^{1/6}(2√L - G_L)` to the stochastic Airy operator; it is stated here, not assumed or proved.
-/

open Finset Matrix MeasureTheory ProbabilityTheory Filter
open scoped NNReal Nat Topology Real

namespace MellinAveraging.SAO

noncomputable section

variable {L : ℕ}

/-- The number of flat steps of a path. -/
lemma sum_flatCount {k : ℕ} (p : Fin (k + 1) → Fin L) :
    ∑ i, flatCount p i = #{t : Fin k | p t.castSucc = p t.succ} := by
  unfold flatCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => p t.castSucc) (t := univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm.trans h2⟩

/-- Telescoping along a path. -/
lemma sum_step_eq {k : ℕ} (p : Fin (k + 1) → Fin L) :
    ∑ t : Fin k, ((p t.succ : ℤ) - p t.castSucc) = (p (Fin.last k) : ℤ) - p 0 := by
  set g : ℕ → ℤ := fun t => if h : t < k + 1 then (p ⟨t, h⟩ : ℤ) else 0 with hg
  have h1 : ∀ t : Fin k, ((p t.succ : ℤ) - p t.castSucc) = g (t + 1) - g t := by
    intro t
    have ht : (t : ℕ) < k := t.isLt
    have ht' : (t : ℕ) < k + 1 := by omega
    simp only [hg, ht, ht', add_lt_add_iff_right, dite_true]
    rfl
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun t => g (t + 1) - g t) k, Finset.sum_range_sub]
  simp only [hg, lt_add_iff_pos_right, zero_lt_one, dite_true, add_pos_iff, or_true]
  rfl

/-- **Parity of closed Motzkin paths**: the number of flat steps has the parity of the length
(up and down steps cancel in pairs). -/
theorem even_length_sub_flat {k : ℕ} {p : Fin (k + 1) → Fin L} (hp : p 0 = p (Fin.last k))
    (hm : IsMotzkin p) : Even (#{t : Fin k | p t.castSucc ≠ p t.succ}) := by
  set d : Fin k → ℤ := fun t => (p t.succ : ℤ) - p t.castSucc with hd
  have hsum : ∑ t, d t = 0 := by rw [sum_step_eq, hp]; ring
  have hsq : ∀ t, d t ^ 2 = if p t.castSucc ≠ p t.succ then 1 else 0 := by
    intro t
    have := hm t
    by_cases h : p t.castSucc = p t.succ
    · simp [hd, h]
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, hd]
      have hne : (p t.castSucc : ℕ) ≠ p t.succ := fun e => h (Fin.ext e)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have : (p t.succ : ℤ) - p t.castSucc = 1 := by omega
        rw [this]; norm_num
      · have : (p t.succ : ℤ) - p t.castSucc = -1 := by omega
        rw [this]; norm_num
  have hcard : (#{t : Fin k | p t.castSucc ≠ p t.succ} : ℤ) = ∑ t, d t ^ 2 := by
    simp_rw [hsq]
    rw [Finset.sum_boole]
  have heven : Even (∑ t, (d t ^ 2 - d t)) := by
    refine Finset.even_sum _ fun t _ => ?_
    have := Int.even_mul_succ_self (d t - 1)
    convert this using 1
    ring
  rw [Finset.sum_sub_distrib, hsum, sub_zero, ← hcard] at heven
  exact_mod_cast heven

/-- If every site carries an even number of flat steps, a closed Motzkin path has even
length. -/
theorem even_length_of_even_flatCount {k : ℕ} {p : Fin (k + 1) → Fin L}
    (hp : p 0 = p (Fin.last k)) (hm : IsMotzkin p) (he : ∀ i, Even (flatCount p i)) :
    Even k := by
  have h1 : Even (#{t : Fin k | p t.castSucc = p t.succ}) := by
    rw [← sum_flatCount]
    exact Finset.even_sum _ fun i _ => he i
  have h2 := even_length_sub_flat hp hm
  have h3 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin k))) (fun t => p t.castSucc = p t.succ)
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  rw [← h3]
  exact h1.add h2


/-- **Odd moments vanish for a symmetric diagonal**: if all odd moments of the diagonal laws
vanish (e.g. centred Gaussians), then `E Tr G^k = 0` for odd `k`. So for even `k` both spectral
edges `±2√L` contribute equally to `E Tr G^k`. -/
theorem integral_trace_tridiag_pow_odd (ν : Fin L → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, HasAllMoments (ν i)) (hodd : ∀ i j, mom (ν i) (2 * j + 1) = 0) (b : ℕ → ℝ)
    {k : ℕ} (hk : Odd k) :
    ∫ a, trace ((tridiag a b) ^ k) ∂(Measure.pi ν) = 0 := by
  rw [integral_trace_tridiag_pow_even ν hν hodd]
  refine Finset.sum_eq_zero fun p hp => ?_
  exfalso
  simp only [closedMotzkin, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact (Nat.not_even_iff_odd.mpr hk) (even_length_of_even_flatCount hp.1.1 hp.1.2 hp.2)

/-! ### The paper's matrix and the normalized edge moment -/

/-- The off-diagonal of `eq:Jinfty`: the bond `m` (`0`-based, joining the paper's sites `m+1` and
`m+2`) carries `√(m+1)`. -/
def paperHop (m : ℕ) : ℝ := √((m : ℝ) + 1)

/-- Number of steps `k_L = 2 ⌊τ L^{2/3}⌋` probing the edge at "time" `τ`:
`(λ/2√L)^{k_L} ≈ e^{-τ ξ}` for `λ = 2√L - L^{-1/6} ξ`. -/
def edgeTime (τ : ℝ) (L : ℕ) : ℕ := 2 * ⌊τ * (L : ℝ) ^ ((2 : ℝ) / 3)⌋₊

/-- The normalized averaged moment `(2√L)^{-k} E Tr G_L^k` for the paper's matrix with i.i.d.
`N(0, v)` diagonal (the paper takes `v = 2`). -/
def edgeMoment (v : ℝ≥0) (L k : ℕ) : ℝ :=
  ((2 * √(L : ℝ)) ^ k)⁻¹ *
    ∫ a, trace ((tridiag a paperHop) ^ k) ∂(Measure.pi fun _ : Fin L => gaussianReal 0 v)

/-- **The edge moment as an explicit path sum** (exact, every `L, k`): closed Motzkin paths on
`L` sites whose flat steps pair up at every site, weighted by `∏ √(bond+1)` over up/down steps
and `v^{n/2} (n-1)!!` per site with `n` flat steps, divided by `(2√L)^k`. -/
theorem edgeMoment_eq_pathSum (v : ℝ≥0) (L k : ℕ) :
    edgeMoment v L k = ((2 * √(L : ℝ)) ^ k)⁻¹ *
      ∑ p ∈ (closedMotzkin L k).filter (fun p => ∀ i, Even (flatCount p i)),
        hopWt paperHop p * ∏ i, (v : ℝ) ^ (flatCount p i / 2) * ((flatCount p i - 1)‼ : ℕ) := by
  rw [edgeMoment, integral_trace_tridiag_pow_gaussian]

/-- Odd edge moments vanish. -/
theorem edgeMoment_odd (v : ℝ≥0) (L : ℕ) {k : ℕ} (hk : Odd k) : edgeMoment v L k = 0 := by
  rw [edgeMoment, integral_trace_tridiag_pow_odd _ (fun _ => hasAllMoments_gaussianReal v)
    (fun _ j => mom_gaussianReal_odd v j) _ hk, mul_zero]

/-- The one-point Laplace transform of the Airy density, `e^{τ³/12} / (2√π τ^{3/2})`. -/
def airyOnePoint (τ : ℝ) : ℝ := Real.exp (τ ^ 3 / 12) / (2 * √π * τ ^ ((3 : ℝ) / 2))

/-- `airyOnePoint τ = ∫ e^{τx} K_Ai(x, x) dx` (proved in `MellinAveraging.Airy.Moments`). -/
theorem airyOnePoint_eq_integral {τ : ℝ} (hτ : 0 < τ) :
    airyOnePoint τ = ∫ x : ℝ, Real.exp (τ * x) * Airy.airyKernel x x :=
  (Airy.integral_exp_mul_airyKernel_diag hτ).symm

/-- **The edge-moment limit** (NOT proved here; the remaining literature input of this route).
For every `τ > 0`, `(2√L)^{-k_L} E Tr G_L^{k_L} → 2 ∫ e^{τx} K_Ai(x,x) dx = e^{τ³/12}/(√π τ^{3/2})`
with `k_L = 2⌊τ L^{2/3}⌋`; the factor `2` counts the two spectral edges. For `v = 2` this is
the statement that `L^{1/6}(2√L - G_L)` has the semigroup/moment limit of the stochastic Airy
operator `-∂² + x + √2 B'` (β = 2), whose spectrum is the Airy point process
(Gorin–Shkolnikov; Lamarre–Shkolnikov for general tridiagonal noise; Sodin's moment method). -/
def EdgeMomentLimit (v : ℝ≥0) : Prop :=
  ∀ τ : ℝ, 0 < τ →
    Tendsto (fun L : ℕ => edgeMoment v L (edgeTime τ L)) atTop (𝓝 (2 * airyOnePoint τ))

end

end MellinAveraging.SAO

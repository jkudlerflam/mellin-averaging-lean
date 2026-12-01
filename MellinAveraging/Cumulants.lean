import Mathlib
import MellinAveraging.Main
import MellinAveraging.Literature.TopologicalGravity

/-!
# eq:cumulant and eq:Cgn for any number of boundaries

The connected (cumulant) combination over set partitions of the `n` boundary labels, the Laurent
coefficients of products of truncated expansions, and the general-`n` form of eq:Cgn.

## Main results

* `connected`: `∑_π (-1)^{|π|-1}(|π|-1)! ∏_{B∈π} X_B` over the partitions `π` of `{1, …, n}`
  (`Finpartition univ`), in any commutative `ℝ`-algebra (eq:cumulant).
* `coeff_prod_expansionPoly`: the coefficient of `u^{-k}` in `∏_B ∑_{k_B ≥ -|B|} f_{B,k_B} u^{-k_B}`
  is `∑_{∑ k_B = k} ∏_B f_{B,k_B}`.
* `coeff_connected`: hence the coefficient of `u^{-k}` in the cumulant of the expansions is the
  partition sum on the right of eq:Cgn, with `f_{B,k_B}` in place of `-Res_{s=k_B} M_{F_B}`.
* `connected_airy_expansion`: from `AiryInputs` for every nonempty `B`, the connected Airy
  correlator `∑_π (-1)^{|π|-1}(|π|-1)! ∏_{B∈π} m_B(u)` equals `∑_{-n ≤ k ≤ K} κ_k u^{-k}` up to
  `O(u^{-K-1})`, `κ_k` the coefficients of `coeff_connected`. At `k = 2g + n - 2` the coefficient
  `κ_k` is `e^{(2g+n-2)S_0} Z_{g,n}`.
* `cgn_from_residues` (**eq:Cgn**): for almost every frozen GUE array (`GUEInputs` and
  `AiryInputs` for every nonempty set of boundaries), any Mellin poles `g_B` read off from the
  observed staircase transforms `M_{F_B}` give `residueCombination g = κ_k`, the coefficient of
  `u^{-k}` in the connected Airy correlator. `cgn_main` combines the two statements.
* `Literature.topGravAmp_comp_equiv`, `Literature.wittenKontsevich_subset`: relabelling invariance
  of `Z_{g,n}` and the cited Witten–Kontsevich theorem for the boundaries of a subset `B`, written
  over the partitions of `B`.
* `connected_partitionExp` (moment–cumulant inversion on the set-partition lattice): if
  `m_B = ∑_{σ ∈ Part(B)} ∏_{c∈σ} x_c` for all `B`, then
  `∑_π (-1)^{|π|-1}(|π|-1)! ∏_{b∈π} m_b = x_{[n]}`.
* `laurent_coeff_eq_zero`: uniqueness of asymptotic coefficients.
* `connected_airyMoment_topGrav`, `connected_coeff_eq_topGrav`: the connected Airy correlator is
  `∑_g Z_{g,n}(β; u) + O(u^{-N})`, so `κ_{2g+n-2} = Z_{g,n}(β; 1) = e^{(2g+n-2)S₀} Z_{g,n}(β; e^{S₀})`.
* **`cgn_topGrav_paper`** (eq:Cgn, final form): for almost every GUE array the residue combination
  at `k = 2g + n - 2` is `e^{(2g+n-2)S₀} Z_{g,n}(β)`, and it vanishes at the other `k`.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace MellinAveraging

/-! ## Partitions and the cumulant combination -/

/-- The Möbius weight `(-1)^{r-1} (r-1)!` of a partition into `r` blocks. -/
def mobiusWeight (r : ℕ) : ℝ := (-1) ^ (r - 1) * ((r - 1).factorial : ℝ)

variable {n : ℕ}

/-- **eq:cumulant.** The connected combination
`∑_π (-1)^{|π|-1} (|π|-1)! ∏_{B ∈ π} X_B` over the set partitions `π` of the `n` boundary labels. -/
def connected {R : Type*} [CommRing R] [Algebra ℝ R] (X : Finset (Fin n) → R) : R :=
  ∑ π : Finpartition (univ : Finset (Fin n)), mobiusWeight #π.parts • ∏ B ∈ π.parts, X B

/-- The residue combination on the right of eq:Cgn, with `g_B(k) = -Res_{s=k} M_{F_B}`:
`∑_π (-1)^{|π|-1}(|π|-1)! ∑_{k_B ≥ -|B|, ∑ k_B = k} ∏_{B∈π} g_B(k_B)` (each `k_B ≤ N`). -/
def residueCombination (g : Finset (Fin n) → ℤ → ℂ) (N : ℕ) (k : ℤ) : ℂ :=
  ∑ π : Finpartition (univ : Finset (Fin n)), (mobiusWeight #π.parts : ℂ) *
    ∑ x ∈ Fintype.piFinset (fun B : π.parts => Icc (-((B : Finset (Fin n)).card : ℤ)) N),
      if ∑ B, x B = k then ∏ B : π.parts, g B (x B) else 0

/-- **Laurent coefficients of a product.** The coefficient of `u^{-k}` in a product of truncated
expansions `∏_i ∑_{-d_i ≤ j ≤ N} f_i(j) u^{-j}` is the sum over the tuples `(j_i)` with
`∑ j_i = k` of `∏ f_i(j_i)`. -/
theorem coeff_prod_expansionPoly {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ → ℝ)
    (d : ι → ℕ) (N : ℕ) (k : ℤ) :
    (∏ i ∈ s, expansionPoly (f i) (d i) N).coeff k =
      ∑ x ∈ Fintype.piFinset (fun i : s => Finset.Icc (-(d i : ℤ)) N),
        if ∑ i : s, x i = k then ∏ i : s, f i (x i) else 0 := by
  rw [← Finset.prod_coe_sort s]
  simp only [expansionPoly]
  rw [Finset.prod_univ_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- **eq:Cgn, coefficient form.** The coefficient of `u^{-k}` in the cumulant of truncated
expansions is the partition sum of eq:Cgn. -/
theorem coeff_connected (f : Finset (Fin n) → ℤ → ℝ) (N : ℕ) (k : ℤ) :
    (connected (fun B => expansionPoly (f B) B.card N)).coeff k =
      ∑ π : Finpartition (univ : Finset (Fin n)), mobiusWeight #π.parts *
        ∑ x ∈ Fintype.piFinset (fun B : π.parts => Icc (-((B : Finset (Fin n)).card : ℤ)) N),
          if ∑ B, x B = k then ∏ B : π.parts, f B (x B) else 0 := by
  unfold connected
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_prod_expansionPoly]

/-- Telescoping bound for a difference of products. -/
theorem abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b M : ι → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hM : ∀ i ∈ s, 0 ≤ M i) (ha : ∀ i ∈ s, |a i| ≤ M i)
    (hb : ∀ i ∈ s, |b i| ≤ M i) (hab : ∀ i ∈ s, |a i - b i| ≤ ε * M i) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ s.card * ε * ∏ i ∈ s, M i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hM' : ∀ i ∈ s, 0 ≤ M i := fun i hi => hM i (mem_insert_of_mem hi)
    have ih' := ih hM' (fun i hi => ha i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi)) (fun i hi => hab i (mem_insert_of_mem hi))
    have hbs : |∏ i ∈ s, b i| ≤ ∏ i ∈ s, M i := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => hb i (mem_insert_of_mem hi))
    have hMs : 0 ≤ ∏ i ∈ s, M i := Finset.prod_nonneg hM'
    have hMj := hM j (mem_insert_self j s)
    have haj := ha j (mem_insert_self j s)
    have habj := hab j (mem_insert_self j s)
    rw [prod_insert hj, prod_insert hj, prod_insert hj, card_insert_of_notMem hj]
    push_cast
    calc |a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i|
        = |a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i| := by ring_nf
      _ ≤ |a j| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a j - b j| * |∏ i ∈ s, b i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ M j * (s.card * ε * ∏ i ∈ s, M i) + ε * M j * ∏ i ∈ s, M i := by
          gcongr
      _ = ((s.card : ℝ) + 1) * ε * (M j * ∏ i ∈ s, M i) := by ring

/-- `∏_i u^{-x_i} = u^{-∑ x_i}`. -/
theorem prod_zpow_neg {ι : Type*} (s : Finset ι) (x : ι → ℤ) {u : ℝ} (hu : 0 < u) :
    ∏ i ∈ s, u ^ (-x i) = u ^ (-∑ i ∈ s, x i) := by
  have h1 : ∀ i ∈ s, u ^ (-x i) = u ^ (((-x i : ℤ)) : ℝ) := fun i _ => (Real.rpow_intCast u _).symm
  rw [Finset.prod_congr rfl h1, ← Real.rpow_sum_of_pos hu, ← Real.rpow_intCast]
  push_cast
  rw [Finset.sum_neg_distrib]

/-- The product of truncated expansions evaluated at `u > 0`. -/
theorem prod_expansion_eval {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ → ℝ)
    (d : ι → ℕ) (N : ℕ) {u : ℝ} (hu : 0 < u) :
    ∏ i ∈ s, (∑ j ∈ Icc (-(d i : ℤ)) N, f i j * u ^ (-j)) =
      ∑ x ∈ Fintype.piFinset (fun i : s => Icc (-(d i : ℤ)) N),
        (∏ i : s, f i (x i)) * u ^ (-∑ i : s, x i) := by
  rw [← Finset.prod_coe_sort s, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, prod_zpow_neg _ _ hu]

/-- Every tuple of block orders `k_B ≥ -|B|` has total order `≥ -n`. -/
theorem neg_le_sum_of_mem_piFinset (π : Finpartition (univ : Finset (Fin n))) {N : ℕ}
    {x : π.parts → ℤ}
    (hx : x ∈ Fintype.piFinset (fun B : π.parts => Icc (-((B : Finset (Fin n)).card : ℤ)) N)) :
    -(n : ℤ) ≤ ∑ B, x B := by
  have h1 : ∀ B : π.parts, -((B : Finset (Fin n)).card : ℤ) ≤ x B := fun B =>
    (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx B)).1
  have h2 : ∑ B : π.parts, ((B : Finset (Fin n)).card : ℤ) = n := by
    rw [Finset.sum_coe_sort π.parts (fun B => ((B.card : ℕ) : ℤ))]
    have := π.sum_card_parts
    simp only [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  calc -(n : ℤ) = ∑ B : π.parts, -((B : Finset (Fin n)).card : ℤ) := by
        rw [Finset.sum_neg_distrib, h2]
    _ ≤ ∑ B, x B := Finset.sum_le_sum fun B _ => h1 B

/-- One partition: the product of truncated expansions agrees with its Laurent coefficients up to
order `K`, with a remainder `≤ T u^{-(K+1)}` on `u ≥ 1`. -/
theorem prod_expansion_split (π : Finpartition (univ : Finset (Fin n))) (f : Finset (Fin n) → ℤ → ℝ)
    (K N : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    |∏ B ∈ π.parts, (∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j)) -
        ∑ k ∈ Icc (-(n : ℤ)) K, (∏ B ∈ π.parts, expansionPoly (f B) B.card N).coeff k * u ^ (-k)| ≤
      (∑ x ∈ Fintype.piFinset (fun B : π.parts => Icc (-((B : Finset (Fin n)).card : ℤ)) N),
        |∏ B : π.parts, f B (x B)|) * u ^ (-((K : ℤ) + 1)) := by
  have hu0 : 0 < u := by linarith
  rw [prod_expansion_eval π.parts f (fun B => B.card) N hu0]
  set X := Fintype.piFinset (fun B : π.parts => Icc (-((B : Finset (Fin n)).card : ℤ)) N) with hX
  set G : (π.parts → ℤ) → ℝ := fun x => (∏ B : π.parts, f B (x B)) * u ^ (-∑ B, x B) with hG
  have hsplit := (Finset.sum_filter_add_sum_filter_not X (fun x => ∑ B, x B ≤ (K : ℤ)) G).symm
  have hlow : ∑ x ∈ X with ∑ B, x B ≤ (K : ℤ), G x =
      ∑ k ∈ Icc (-(n : ℤ)) K, (∏ B ∈ π.parts, expansionPoly (f B) B.card N).coeff k * u ^ (-k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => ∑ B, x B) (t := Icc (-(n : ℤ)) K)
      (fun x hx => by
        rw [Finset.mem_filter] at hx
        exact Finset.mem_Icc.2 ⟨neg_le_sum_of_mem_piFinset π hx.1, hx.2⟩)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [coeff_prod_expansionPoly, Finset.sum_mul]
    have hset : (X.filter fun x => ∑ B, x B ≤ (K : ℤ)).filter (fun x => ∑ B, x B = k) =
        X.filter (fun x => ∑ B, x B = k) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact (Finset.mem_Icc.1 hk).2⟩, h3⟩
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · simp only [hG, h]
    · simp
  have hhigh : |∑ x ∈ X with ¬ ∑ B, x B ≤ (K : ℤ), G x| ≤ (∑ x ∈ X, |∏ B : π.parts, f B (x B)|) *
      u ^ (-((K : ℤ) + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun x hx => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => by positivity))
    rw [Finset.mem_filter] at hx
    have hgt : (K : ℤ) + 1 ≤ ∑ B, x B := by omega
    rw [hG, abs_mul, abs_of_pos (zpow_pos hu0 _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hu (by omega)) (abs_nonneg _)
  rw [hsplit, hlow, add_sub_cancel_left]
  exact hhigh

/-- **The connected Airy correlator has the cumulant expansion** (eq:cumulant). If every Airy
moment `m_B`, `B ≠ ∅`, has the expansion `∑_{k ≥ -|B|} f_{B,k} u^{-k}` (`AiryInputs`), then the
connected correlator `∑_π (-1)^{|π|-1}(|π|-1)! ∏_{B∈π} m_B(u)` is
`∑_{-n ≤ k ≤ K} κ_k u^{-k} + O(u^{-K-1})`, where `κ_k` is the coefficient of `u^{-k}` in the
cumulant of the truncated expansions (given by eq:Cgn, `coeff_connected`). -/
theorem connected_airy_expansion {m : Finset (Fin n) → ℝ → ℝ} {f : Finset (Fin n) → ℤ → ℝ}
    (hA : ∀ B : Finset (Fin n), B.Nonempty → AiryInputs (m B) B.card (f B)) (K : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |connected (fun B => m B u) - ∑ k ∈ Icc (-(n : ℤ)) K,
          (connected (fun B => expansionPoly (f B) B.card (K + n))).coeff k * u ^ (-k)| ≤
        C * u ^ (-((K : ℤ) + 1)) := by
  set N := K + n with hN
  have hexp : ∀ B : Finset (Fin n), ∃ CB : ℝ, 0 ≤ CB ∧ (B.Nonempty → ∀ u, 1 ≤ u →
      |m B u - ∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j)| ≤ CB * u ^ (-((N : ℤ) + 1))) := by
    intro B
    by_cases hB : B.Nonempty
    · obtain ⟨C, hC⟩ := (hA B hB).expansion N
      refine ⟨|C|, abs_nonneg _, fun _ u hu => (hC u hu).trans ?_⟩
      have hu0 : 0 < u := by linarith
      have he : u ^ (-((N : ℝ) + 1)) = u ^ (-((N : ℤ) + 1)) := by
        rw [← Real.rpow_intCast]; push_cast; ring_nf
      rw [he]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (zpow_pos hu0 _).le
    · exact ⟨0, le_rfl, fun h => absurd h hB⟩
  choose CB hCB0 hCB using hexp
  set S : Finset (Fin n) → ℝ := fun B => ∑ j ∈ Icc (-(B.card : ℤ)) N, |f B j| with hS
  have hS0 : ∀ B, 0 ≤ S B := fun B => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set A : ℝ := 1 + ∑ B : Finset (Fin n), (S B + CB B) with hA
  set Cc : ℝ := ∑ B : Finset (Fin n), CB B with hCc
  have hSA : ∀ B, S B + CB B ≤ A - 1 := fun B => by
    rw [hA, add_sub_cancel_left]
    exact Finset.single_le_sum (f := fun B => S B + CB B)
      (fun B _ => add_nonneg (hS0 B) (hCB0 B)) (Finset.mem_univ B)
  have hCbCc : ∀ B, CB B ≤ Cc := fun B =>
    Finset.single_le_sum (f := CB) (fun B _ => hCB0 B) (Finset.mem_univ B)
  have hA1 : 1 ≤ A := by linarith [hSA ∅, hS0 ∅, hCB0 ∅]
  have hCc0 : 0 ≤ Cc := Finset.sum_nonneg fun B _ => hCB0 B
  -- block bounds
  have hblock : ∀ B : Finset (Fin n), B.Nonempty → ∀ u : ℝ, 1 ≤ u →
      |∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j)| ≤ A * u ^ B.card ∧
      |m B u| ≤ A * u ^ B.card ∧
      |m B u - ∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j)| ≤
        (Cc * u ^ (-((N : ℤ) + 1))) * (A * u ^ B.card) := by
    intro B hB u hu
    have hu0 : 0 < u := by linarith
    have hpow1 : 1 ≤ u ^ B.card := one_le_pow₀ hu
    have hneg : u ^ (-((N : ℤ) + 1)) ≤ 1 := zpow_le_one_of_nonpos₀ hu (by omega)
    have hneg0 : 0 < u ^ (-((N : ℤ) + 1)) := zpow_pos hu0 _
    have hE : |∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j)| ≤ S B * u ^ B.card := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hS, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [abs_mul, abs_of_pos (zpow_pos hu0 _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ hu (by have := (Finset.mem_Icc.1 hj).1; omega)
    have hr := hCB B hB u hu
    refine ⟨hE.trans (by nlinarith [hSA B, hCB0 B]), ?_, ?_⟩
    · have : |m B u| ≤ |∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j)| +
          |m B u - ∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j)| := by
        have := abs_add_le (∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j))
          (m B u - ∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j))
        rwa [add_sub_cancel] at this
      have h3 : CB B * u ^ (-((N : ℤ) + 1)) ≤ CB B * u ^ B.card := by
        have := hCB0 B
        nlinarith
      nlinarith [hSA B, hCB0 B]
    · refine hr.trans ?_
      have h4 : 1 ≤ A * u ^ B.card := by nlinarith
      calc CB B * u ^ (-((N : ℤ) + 1)) ≤ Cc * u ^ (-((N : ℤ) + 1)) :=
            mul_le_mul_of_nonneg_right (hCbCc B) hneg0.le
        _ ≤ Cc * u ^ (-((N : ℤ) + 1)) * (A * u ^ B.card) := by
            have : 0 ≤ Cc * u ^ (-((N : ℤ) + 1)) := by positivity
            nlinarith
  -- one partition
  set T : Finpartition (univ : Finset (Fin n)) → ℝ := fun π =>
    ∑ x ∈ Fintype.piFinset (fun B : π.parts => Icc (-((B : Finset (Fin n)).card : ℤ)) N),
      |∏ B : π.parts, f B (x B)| with hT
  have hpart : ∀ π : Finpartition (univ : Finset (Fin n)), ∀ u : ℝ, 1 ≤ u →
      |∏ B ∈ π.parts, m B u - ∑ k ∈ Icc (-(n : ℤ)) K,
          (∏ B ∈ π.parts, expansionPoly (f B) B.card N).coeff k * u ^ (-k)| ≤
        (#π.parts * Cc * A ^ #π.parts + T π) * u ^ (-((K : ℤ) + 1)) := by
    intro π u hu
    have hu0 : 0 < u := by linarith
    have hne : ∀ B ∈ π.parts, B.Nonempty := fun B hB =>
      Finset.nonempty_iff_ne_empty.2 (π.ne_bot hB)
    have h1 := abs_prod_sub_prod_le π.parts (fun B => m B u)
      (fun B => ∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j)) (fun B => A * u ^ B.card)
      (ε := Cc * u ^ (-((N : ℤ) + 1))) (by positivity) (fun B _ => by positivity)
      (fun B hB => (hblock B (hne B hB) u hu).2.1) (fun B hB => (hblock B (hne B hB) u hu).1)
      (fun B hB => (hblock B (hne B hB) u hu).2.2)
    have hprodM : ∏ B ∈ π.parts, A * u ^ B.card = A ^ #π.parts * u ^ n := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      have := π.sum_card_parts
      simp only [card_univ, Fintype.card_fin] at this
      rw [this]
    have hexpo : u ^ (-((N : ℤ) + 1)) * u ^ n = u ^ (-((K : ℤ) + 1)) := by
      rw [← zpow_natCast, ← zpow_add₀ hu0.ne']
      congr 1
      rw [hN]; push_cast; ring
    have h2 := prod_expansion_split π f K N hu
    rw [hprodM] at h1
    calc |∏ B ∈ π.parts, m B u - ∑ k ∈ Icc (-(n : ℤ)) K,
          (∏ B ∈ π.parts, expansionPoly (f B) B.card N).coeff k * u ^ (-k)|
        ≤ |∏ B ∈ π.parts, m B u -
            ∏ B ∈ π.parts, (∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j))| +
          |∏ B ∈ π.parts, (∑ j ∈ Icc (-(B.card : ℤ)) N, f B j * u ^ (-j)) -
            ∑ k ∈ Icc (-(n : ℤ)) K,
              (∏ B ∈ π.parts, expansionPoly (f B) B.card N).coeff k * u ^ (-k)| :=
          abs_sub_le _ _ _
      _ ≤ #π.parts * (Cc * u ^ (-((N : ℤ) + 1))) * (A ^ #π.parts * u ^ n) +
          T π * u ^ (-((K : ℤ) + 1)) := add_le_add h1 h2
      _ = (#π.parts * Cc * A ^ #π.parts + T π) * u ^ (-((K : ℤ) + 1)) := by
          rw [← hexpo]; ring
  -- linearity over partitions
  refine ⟨∑ π : Finpartition (univ : Finset (Fin n)),
      |mobiusWeight #π.parts| * (#π.parts * Cc * A ^ #π.parts + T π), fun u hu => ?_⟩
  have hcoef : ∀ k, (connected (fun B => expansionPoly (f B) B.card N)).coeff k =
      ∑ π : Finpartition (univ : Finset (Fin n)),
        mobiusWeight #π.parts * (∏ B ∈ π.parts, expansionPoly (f B) B.card N).coeff k := by
    intro k
    unfold connected
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  have hlin : connected (fun B => m B u) - ∑ k ∈ Icc (-(n : ℤ)) K,
      (connected (fun B => expansionPoly (f B) B.card N)).coeff k * u ^ (-k) =
      ∑ π : Finpartition (univ : Finset (Fin n)), mobiusWeight #π.parts *
        (∏ B ∈ π.parts, m B u - ∑ k ∈ Icc (-(n : ℤ)) K,
          (∏ B ∈ π.parts, expansionPoly (f B) B.card N).coeff k * u ^ (-k)) := by
    simp_rw [hcoef, Finset.sum_mul, mul_sub, Finset.mul_sum]
    rw [Finset.sum_comm (s := Icc (-(n : ℤ)) K), Finset.sum_sub_distrib]
    unfold connected
    simp only [smul_eq_mul, mul_assoc]
  rw [hlin, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hpart π u hu) (abs_nonneg _)

/-- **eq:Cgn from residues** (any `n`). For every nonempty set `B` of the `n` thermal boundaries
let `F_B` be the rank sequence of products of thermal traces of one array, with `GUEInputs` and
`AiryInputs`. For almost every array, whatever Mellin poles `g_B` (to order `N`) are read off from
the observed staircase transforms `M_{F_B}`, the residue combination of eq:Cgn at order `k` equals
the coefficient `κ_k` of `u^{-k}` in the cumulant of the Airy expansions. -/
theorem cgn_from_residues {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Finset (Fin n) → Ω → ℕ → ℝ} {m : Finset (Fin n) → ℝ → ℝ}
    {f : Finset (Fin n) → ℤ → ℝ} {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ')
    (hη : 0 < η) (hη6 : η < Real.log 2 / 6)
    (hG : ∀ B : Finset (Fin n), B.Nonempty → GUEInputs μ (F B) (m B))
    (hA : ∀ B : Finset (Fin n), B.Nonempty → AiryInputs (m B) B.card (f B)) (N : ℕ) :
    ∀ᵐ ω ∂μ, ∀ g : Finset (Fin n) → ℤ → ℂ,
      (∀ B : Finset (Fin n), B.Nonempty →
        HasMellinPoles (mellinOne (staircase fun L => (F B ω L : ℂ))) B.card N (g B)) →
      ∀ k : ℤ, residueCombination g N k =
        ((connected (fun B => expansionPoly (f B) B.card N)).coeff k : ℂ) := by
  have h : ∀ B : Finset (Fin n), ∀ᵐ ω ∂μ, B.Nonempty →
      HasMellinPoles (mellinOne (staircase fun L => (F B ω L : ℂ))) B.card N
        (fun k => (f B k : ℂ)) := by
    intro B
    by_cases hB : B.Nonempty
    · filter_upwards [typical_array_hasMellinPoles hφ hη hη6 (hG B hB) (hA B hB)] with ω hω _
      exact hω N
    · exact Eventually.of_forall fun ω h => absurd h hB
  filter_upwards [ae_all_iff.2 h] with ω hω g hg k
  rw [coeff_connected, residueCombination, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  split_ifs with hk
  · rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun B _ => ?_
    have hne : (B : Finset (Fin n)).Nonempty := Finset.nonempty_iff_ne_empty.2 (π.ne_bot B.2)
    exact (hg B hne).unique (hω B hne) (x B) (Fintype.mem_piFinset.1 hx B)
  · simp

/-- **Main result 2, any `n`** (eq:cumulant, eq:Cgn). For almost every frozen GUE array and every
`K`: with `N = K + n`, (i) the coefficients `κ_k` of the cumulant of the Airy expansions are those
of the connected Airy correlator,
`∑_π (-1)^{|π|-1}(|π|-1)! ∏_{B∈π} m_B(u) = ∑_{-n ≤ k ≤ K} κ_k u^{-k} + O(u^{-K-1})`; and
(ii) whatever Mellin poles `g_B` are read off from the observed staircase transforms, the residue
combination of eq:Cgn equals `κ_k` at every order `k`. -/
theorem cgn_main {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Finset (Fin n) → Ω → ℕ → ℝ} {m : Finset (Fin n) → ℝ → ℝ}
    {f : Finset (Fin n) → ℤ → ℝ} {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ')
    (hη : 0 < η) (hη6 : η < Real.log 2 / 6)
    (hG : ∀ B : Finset (Fin n), B.Nonempty → GUEInputs μ (F B) (m B))
    (hA : ∀ B : Finset (Fin n), B.Nonempty → AiryInputs (m B) B.card (f B)) (K : ℕ) :
    (∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |connected (fun B => m B u) - ∑ k ∈ Icc (-(n : ℤ)) K,
          (connected (fun B => expansionPoly (f B) B.card (K + n))).coeff k * u ^ (-k)| ≤
        C * u ^ (-((K : ℤ) + 1))) ∧
    ∀ᵐ ω ∂μ, ∀ g : Finset (Fin n) → ℤ → ℂ,
      (∀ B : Finset (Fin n), B.Nonempty →
        HasMellinPoles (mellinOne (staircase fun L => (F B ω L : ℂ))) B.card (K + n) (g B)) →
      ∀ k : ℤ, residueCombination g (K + n) k =
        ((connected (fun B => expansionPoly (f B) B.card (K + n))).coeff k : ℂ) :=
  ⟨connected_airy_expansion hA K, cgn_from_residues hφ hη hη6 hG hA (K + n)⟩

/-- **eq:Cgn for the paper's objects** (any `n`). The boundaries of a set `B` carry the inverse
temperatures `β|_B` (`Literature.restrictTemps`); `F_B = gueThermalProduct ev β|_B` are the products
of thermal traces of the nested corners of one GUE array, and `m_B = AiryExpansion.airyMomentB β|_B`
the Airy moments eq:mB, with the cited genus expansion `AiryExpansion.AiryGenusExpansion`. EFBL
is proved for every `B` from the cited `Literature.OlverUniformEdge`. Given the large-separation
covariance bound `hfar` for every `B`, there are Airy coefficients `f_B`
such that (i) the connected Airy correlator is `∑_{-n ≤ k ≤ K} κ_k u^{-k} + O(u^{-K-1})`, and
(ii) for almost every array the residue combination of eq:Cgn read off from the observed staircase
transforms equals `κ_k`. -/
theorem cgn_main_paper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    (hGen : AiryExpansion.AiryGenusExpansion) (hO : Literature.OlverUniformEdge)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (hfar : ∀ B : Finset (Fin n), B.Nonempty → ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L →
      2 * (L - L') ≤ L → (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => gueThermalProduct ev (Literature.restrictTemps β B) ω L,
          fun ω => gueThermalProduct ev (Literature.restrictTemps β B) ω L'; P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2))
    (K : ℕ) :
    ∃ f : Finset (Fin n) → ℤ → ℝ,
      (∀ B : Finset (Fin n), B.Nonempty →
        AiryInputs (AiryExpansion.airyMomentB (Literature.restrictTemps β B)) B.card (f B)) ∧
      (∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
        |connected (fun B => AiryExpansion.airyMomentB (Literature.restrictTemps β B) u) -
          ∑ k ∈ Icc (-(n : ℤ)) K,
            (connected (fun B => expansionPoly (f B) B.card (K + n))).coeff k * u ^ (-k)| ≤
          C * u ^ (-((K : ℤ) + 1))) ∧
      ∀ᵐ ω ∂P, ∀ g : Finset (Fin n) → ℤ → ℂ,
        (∀ B : Finset (Fin n), B.Nonempty →
          HasMellinPoles (mellinOne (staircase fun L =>
            (gueThermalProduct ev (Literature.restrictTemps β B) ω L : ℂ))) B.card (K + n) (g B)) →
        ∀ k : ℤ, residueCombination g (K + n) k =
          ((connected (fun B => expansionPoly (f B) B.card (K + n))).coeff k : ℂ) := by
  have hf : ∀ B : Finset (Fin n), ∃ fB : ℤ → ℝ, B.Nonempty →
      AiryInputs (AiryExpansion.airyMomentB (Literature.restrictTemps β B)) B.card fB := by
    intro B
    by_cases hB : B.Nonempty
    · obtain ⟨fB, h⟩ := hGen.airyInputs (β := Literature.restrictTemps β B) (fun i => hβ _)
      exact ⟨fB, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hB⟩
  choose f hf using hf
  exact ⟨f, hf, cgn_main (F := fun B ω L => gueThermalProduct ev (Literature.restrictTemps β B) ω L)
    (m := fun B => AiryExpansion.airyMomentB (Literature.restrictTemps β B)) hφ hη hη6
    (fun B hB => gueInputs_of_far hO ev hev hlaw (Literature.restrictTemps β B) (fun i => hβ _)
      (hfar B hB)) hf K⟩

end MellinAveraging

/-! ## Relabelling the boundaries of the amplitudes -/

namespace MellinAveraging.Literature

/-! ## Permutation invariance -/

/-- Permuting the boundaries of `TopGrav.amplitude` does not change it. -/
theorem amplitude_comp_perm (g : ℕ) (u : ℝ) {k : ℕ} (β : Fin k → ℝ) (hβ : ∀ i, 0 < β i)
    (σ : Equiv.Perm (Fin k)) :
    TopGrav.amplitude g u (β ∘ σ) = TopGrav.amplitude g u β := by
  rw [TopGrav.amplitude_eq g u hβ, TopGrav.amplitude_eq g u (β := β ∘ σ) (fun i => hβ (σ i))]
  congr 1
  refine Finset.sum_nbij' (fun d => d ∘ σ.symm) (fun d => d ∘ σ) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.Nat.mem_antidiagonalTuple] at hd ⊢
    rw [← hd]
    exact Equiv.sum_comp σ.symm d
  · intro d hd
    simp only [Finset.Nat.mem_antidiagonalTuple] at hd ⊢
    rw [← hd]
    exact Equiv.sum_comp σ d
  · intro d _
    funext i
    simp
  · intro d _
    funext i
    simp
  · intro d _
    rw [TopGrav.taus_comp_perm d σ.symm]
    congr 1
    refine Fintype.prod_equiv σ _ _ (fun i => ?_)
    simp

/-- Permuting the boundaries does not change `topGravAmp`. -/
theorem topGravAmp_comp_perm (g : ℕ) (u : ℝ) {k : ℕ} (β : Fin k → ℝ) (hβ : ∀ i, 0 < β i)
    (σ : Equiv.Perm (Fin k)) : topGravAmp g u (β ∘ σ) = topGravAmp g u β := by
  unfold topGravAmp
  split_ifs with h0 h1 h2
  · subst h1
    simp only [Function.comp_apply]
    rw [Subsingleton.elim (σ _) ⟨0, by omega⟩]
  · subst h2
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have key : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      revert hne
      generalize σ 0 = a
      generalize σ 1 = b
      revert a b
      decide
    rcases key with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · simp [e0, e1]
    · simp only [Function.comp_apply, Fin.zero_eta, Fin.mk_one, e0, e1]
      unfold TopGrav.cylinder
      congr 1
      funext b
      ring
  · exact amplitude_comp_perm 0 u β hβ σ
  · exact amplitude_comp_perm g u β hβ σ

/-- Relabelling the boundaries does not change the amplitude. -/
theorem topGravAmp_comp_equiv (g : ℕ) (u : ℝ) {k k' : ℕ} (β : Fin k' → ℝ) (hβ : ∀ i, 0 < β i)
    (e : Fin k ≃ Fin k') :
    topGravAmp g u (β ∘ e) = topGravAmp g u β := by
  have hk : k = k' := by simpa using Fintype.card_congr e
  subst hk
  exact topGravAmp_comp_perm g u β hβ e

theorem topGravAmp_restrictTemps_univ (g : ℕ) (u : ℝ) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ i, 0 < β i) :
    topGravAmp g u (restrictTemps β (Finset.univ : Finset (Fin n))) = topGravAmp g u β :=
  topGravAmp_comp_equiv g u β hβ
    ((Finset.univ : Finset (Fin n)).equivFin.symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ))

/-- Two injective relabellings with the same image give the same amplitude. -/
theorem topGravAmp_comp_eq_of_range (g : ℕ) (u : ℝ) {n k k' : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ i, 0 < β i) (f₁ : Fin k → Fin n) (f₂ : Fin k' → Fin n)
    (h₁ : Function.Injective f₁) (h₂ : Function.Injective f₂)
    (h : Set.range f₁ = Set.range f₂) :
    topGravAmp g u (β ∘ f₁) = topGravAmp g u (β ∘ f₂) := by
  let E : Fin k ≃ Fin k' :=
    (Equiv.ofInjective f₁ h₁).trans ((Set.equivOfEq h).trans (Equiv.ofInjective f₂ h₂).symm)
  have hE : ∀ i, f₂ (E i) = f₁ i := by
    intro i
    simp only [E, Equiv.trans_apply]
    rw [Equiv.apply_ofInjective_symm h₂]
    rfl
  have : β ∘ f₁ = (β ∘ f₂) ∘ E := by
    funext i
    simp [hE]
  rw [this]
  exact topGravAmp_comp_equiv g u (β ∘ f₂) (fun i => hβ _) E

/-! ## `Z_{g,k}(β; u) = u^{2-2g-k} Z_{g,k}(β; 1)` -/

/-- `Z_{g,k}(β; u) = u^{2-2g-k} Z_{g,k}(β; 1)`. -/
theorem topGravAmp_scale (g : ℕ) {k : ℕ} (u : ℝ) (β : Fin k → ℝ) :
    topGravAmp g u β = u ^ (2 - 2 * (g : ℤ) - k) * topGravAmp g 1 β := by
  unfold topGravAmp
  split_ifs with h0 h1 h2
  · subst h0
    subst h1
    rw [show (2 - 2 * ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = 1 by norm_num, zpow_one,
      TopGrav.disk, TopGrav.disk]
    ring
  · subst h0
    subst h2
    rw [show (2 - 2 * ((0 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = 0 by norm_num, zpow_zero, one_mul]
  · subst h0
    simp only [TopGrav.amplitude, one_zpow, one_mul]
  · simp only [TopGrav.amplitude, one_zpow, one_mul]

/-! ## Transporting set partitions along an embedding -/

section FinpartitionMap

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ]

/-- Push a partition of `s` forward along an embedding `f`, to a partition of `s.map f`. -/
def finpartitionMap (f : α ↪ γ) {s : Finset α} (σ : Finpartition s) :
    Finpartition (s.map f) :=
  Finpartition.ofExistsUnique (σ.parts.map (Finset.mapEmbedding f).toEmbedding)
    (by
      intro p hp
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at hp
      obtain ⟨c, hc, rfl⟩ := hp
      exact Finset.map_subset_map.2 (σ.subset hc))
    (by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨c, hc, hxc⟩ := σ.exists_mem hx
      refine ⟨c.map f, ⟨?_, Finset.mem_map_of_mem f hxc⟩, ?_⟩
      · simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
        exact ⟨c, hc, rfl⟩
      rintro p ⟨hp, hxp⟩
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at hp
      obtain ⟨c', hc', rfl⟩ := hp
      rw [Finset.mem_map'] at hxp
      rw [σ.eq_of_mem_parts hc' hc hxp hxc])
    (by
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
        not_exists, not_and]
      intro c hc h
      exact σ.ne_empty hc (Finset.map_eq_empty.1 h))

/-- Pull a partition of `s.map f` back along an embedding `f`, to a partition of `s`. -/
def finpartitionComap (f : α ↪ γ) {s : Finset α} (τ : Finpartition (s.map f)) :
    Finpartition s :=
  Finpartition.ofExistsUnique (τ.parts.image fun c => s.filter fun x => f x ∈ c)
    (by
      intro p hp
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.filter_subset _ _)
    (by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := τ.exists_mem (Finset.mem_map_of_mem f hx)
      refine ⟨s.filter fun x => f x ∈ c,
        ⟨Finset.mem_image_of_mem _ hc, Finset.mem_filter.2 ⟨hx, hxc⟩⟩, ?_⟩
      rintro p ⟨hp, hxp⟩
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hp
      rw [τ.eq_of_mem_parts hc' hc (Finset.mem_filter.1 hxp).2 hxc])
    (by
      intro h
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 h
      obtain ⟨y, hy⟩ := τ.nonempty_of_mem_parts hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (τ.subset hc hy)
      have : x ∈ s.filter fun x => f x ∈ c := Finset.mem_filter.2 ⟨hx, hy⟩
      rw [hce] at this
      exact Finset.notMem_empty _ this)

theorem finpartitionMap_parts (f : α ↪ γ) {s : Finset α} (σ : Finpartition s) :
    (finpartitionMap f σ).parts = σ.parts.map (Finset.mapEmbedding f).toEmbedding := rfl

theorem finpartitionComap_map (f : α ↪ γ) {s : Finset α} (σ : Finpartition s) :
    finpartitionComap f (finpartitionMap f σ) = σ := by
  ext c
  simp only [finpartitionComap, finpartitionMap, Finpartition.ofExistsUnique_parts,
    Finset.mem_image, Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  have key : ∀ d ∈ σ.parts, (s.filter fun x => f x ∈ d.map f) = d := by
    intro d hd
    ext x
    simp only [Finset.mem_filter, Finset.mem_map']
    exact ⟨fun h => h.2, fun h => ⟨σ.subset hd h, h⟩⟩
  constructor
  · rintro ⟨p, ⟨d, hd, rfl⟩, rfl⟩
    rw [key d hd]
    exact hd
  · intro hc
    exact ⟨c.map f, ⟨c, hc, rfl⟩, key c hc⟩

theorem finpartitionMap_comap (f : α ↪ γ) {s : Finset α} (τ : Finpartition (s.map f)) :
    finpartitionMap f (finpartitionComap f τ) = τ := by
  ext c
  simp only [finpartitionComap, finpartitionMap, Finpartition.ofExistsUnique_parts,
    Finset.mem_image, Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  have key : ∀ d ∈ τ.parts, (s.filter fun x => f x ∈ d).map f = d := by
    intro d hd
    ext y
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (τ.subset hd hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  constructor
  · rintro ⟨p, ⟨d, hd, rfl⟩, rfl⟩
    rw [key d hd]
    exact hd
  · intro hc
    exact ⟨_, ⟨c, hc, rfl⟩, key c hc⟩

/-- Partitions of `s` correspond to partitions of its image `s.map f` under an embedding. -/
def finpartitionMapEquiv (f : α ↪ γ) (s : Finset α) :
    Finpartition s ≃ Finpartition (s.map f) where
  toFun := finpartitionMap f
  invFun := finpartitionComap f
  left_inv := finpartitionComap_map f
  right_inv := finpartitionMap_comap f

/-- Sums over set partitions are invariant under transport along an embedding. -/
theorem sum_finpartition_map {R : Type*} [CommSemiring R] (f : α ↪ γ) (s : Finset α)
    {t : Finset γ} (ht : s.map f = t) (X : Finset γ → R) :
    ∑ σ : Finpartition s, ∏ c ∈ σ.parts, X (c.map f) =
      ∑ τ : Finpartition t, ∏ c ∈ τ.parts, X c := by
  subst ht
  refine Fintype.sum_equiv (finpartitionMapEquiv f s) _ _ (fun σ => ?_)
  simp only [finpartitionMapEquiv, Equiv.coe_fn_mk, finpartitionMap_parts, Finset.prod_map,
    RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]

end FinpartitionMap

/-! ## Witten–Kontsevich for a subset of the boundaries -/

/-- The embedding `Fin |b| ↪ Fin n` underlying `restrictTemps β b`. -/
def restrictEmb {n : ℕ} (b : Finset (Fin n)) : Fin b.card ↪ Fin n :=
  ⟨fun i => (b.equivFin.symm i).1, fun _ _ h => b.equivFin.symm.injective (Subtype.ext h)⟩

theorem range_equivFin_symm_val {α : Type*} (s : Finset α) :
    Set.range (fun i : Fin s.card => (s.equivFin.symm i).1) = ↑s := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i).2
  · intro hx
    exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩

theorem map_univ_restrictEmb {n : ℕ} (b : Finset (Fin n)) :
    (Finset.univ : Finset (Fin b.card)).map (restrictEmb b) = b := by
  rw [← Finset.coe_inj, Finset.coe_map, Finset.coe_univ, Set.image_univ]
  exact range_equivFin_symm_val b

theorem topGravAmp_restrictTemps_restrictTemps (g : ℕ) (u : ℝ) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ i, 0 < β i) (B : Finset (Fin n)) (c : Finset (Fin B.card)) :
    topGravAmp g u (restrictTemps (restrictTemps β B) c) =
      topGravAmp g u (restrictTemps β (c.map (restrictEmb B))) := by
  have h₁ : Function.Injective fun i : Fin c.card => restrictEmb B (c.equivFin.symm i).1 :=
    (restrictEmb B).injective.comp (Subtype.val_injective.comp c.equivFin.symm.injective)
  have h₂ : Function.Injective
      fun i : Fin (c.map (restrictEmb B)).card => ((c.map (restrictEmb B)).equivFin.symm i).1 :=
    Subtype.val_injective.comp (c.map (restrictEmb B)).equivFin.symm.injective
  have hr : Set.range (fun i : Fin c.card => restrictEmb B (c.equivFin.symm i).1) =
      Set.range
        (fun i : Fin (c.map (restrictEmb B)).card => ((c.map (restrictEmb B)).equivFin.symm i).1) := by
    rw [range_equivFin_symm_val, Finset.coe_map,
      show (fun i : Fin c.card => restrictEmb B (c.equivFin.symm i).1) =
        restrictEmb B ∘ fun i : Fin c.card => (c.equivFin.symm i).1 from rfl,
      Set.range_comp, range_equivFin_symm_val]
  exact topGravAmp_comp_eq_of_range g u β hβ _ _ h₁ h₂ hr

/-- Witten–Kontsevich for the boundaries in a subset `B`, with partitions of `B` itself and a
genus cut-off `N + n` independent of `B`. -/
theorem wittenKontsevich_subset (hWK : WittenKontsevichAiry) {n : ℕ} (β : Fin n → ℝ)
    (hβ : ∀ a, 0 < β a) (B : Finset (Fin n)) (hB : B.Nonempty) (N : ℕ) :
    ∃ C U : ℝ, ∀ u : ℝ, U ≤ u →
      |AiryExpansion.airyMomentB (restrictTemps β B) u -
        ∑ σ : Finpartition B, ∏ c ∈ σ.parts,
          ∑ g ∈ Finset.range (N + n + 1), topGravAmp g u (restrictTemps β c)|
        ≤ C * u ^ (-(N : ℝ)) := by
  have hBn : #B ≤ n := by simpa using B.card_le_univ
  obtain ⟨C, U, hCU⟩ := hWK #B (restrictTemps β B) hB.card_pos (fun a => hβ _) (N + n - #B)
  refine ⟨|C|, max U 1, fun u hu => ?_⟩
  have hU : U ≤ u := le_of_max_le_left hu
  have h1 : 1 ≤ u := le_of_max_le_right hu
  have hsum : (∑ π : Finpartition (Finset.univ : Finset (Fin #B)), ∏ b ∈ π.parts,
        ∑ g ∈ Finset.range (N + n + 1), topGravAmp g u (restrictTemps (restrictTemps β B) b)) =
      ∑ σ : Finpartition B, ∏ c ∈ σ.parts,
        ∑ g ∈ Finset.range (N + n + 1), topGravAmp g u (restrictTemps β c) := by
    refine Eq.trans ?_ (sum_finpartition_map (restrictEmb B) Finset.univ (map_univ_restrictEmb B)
      (fun c => ∑ g ∈ Finset.range (N + n + 1), topGravAmp g u (restrictTemps β c)))
    refine Fintype.sum_congr _ _ (fun π => Finset.prod_congr rfl (fun c _ =>
      Finset.sum_congr rfl (fun g _ => ?_)))
    exact topGravAmp_restrictTemps_restrictTemps g u β hβ B c
  have key := hCU u hU
  rw [show N + n - #B + #B + 1 = N + n + 1 by omega, hsum] at key
  refine key.trans ?_
  have hpow : 0 ≤ u ^ (-((N + n - #B : ℕ) : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc C * u ^ (-((N + n - #B : ℕ) : ℝ)) ≤ |C| * u ^ (-((N + n - #B : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hpow
    _ ≤ |C| * u ^ (-(N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
        apply Real.rpow_le_rpow_of_exponent_le h1
        have : (N : ℝ) ≤ ((N + n - #B : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + n - #B)
        linarith

end MellinAveraging.Literature


namespace MellinAveraging

/-- The "exponential" `∑_{σ partition of B} ∏_{c ∈ σ} x_c`. -/
def partitionExp {n : ℕ} (x : Finset (Fin n) → ℝ) (B : Finset (Fin n)) : ℝ :=
  ∑ σ : Finpartition B, ∏ c ∈ σ.parts, x c

namespace MobiusAux

variable {α : Type*} [DecidableEq α]

/-- Weighted sum over partitions: `∑_π c(#π) ∏_{b ∈ π} f b`. -/
def wsum (c : ℕ → ℝ) (f : Finset α → ℝ) (B : Finset α) : ℝ :=
  ∑ π : Finpartition B, c #π.parts * ∏ b ∈ π.parts, f b

/-- The partition exponential over an arbitrary type. -/
def gexp (x : Finset α → ℝ) (B : Finset α) : ℝ :=
  ∑ σ : Finpartition B, ∏ c ∈ σ.parts, x c

/-- `(-1)^j j!`. -/
def sgnFact (j : ℕ) : ℝ := (-1) ^ j * (j.factorial : ℝ)

lemma notMem_parts_of_sdiff {V b : Finset α} (hb : b ≠ ∅) (π : Finpartition (V \ b)) :
    b ∉ π.parts := by
  intro h
  have h1 : b ⊆ V \ b := π.le h
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hb
  have := h1 hy
  rw [Finset.mem_sdiff] at this
  exact this.2 hy

lemma avoid_parts_eq {V b : Finset α} (π : Finpartition V) (hb : b ∈ π.parts) :
    (π.avoid b).parts = π.parts.erase b := by
  ext p
  rw [Finpartition.mem_avoid, Finset.mem_erase]
  constructor
  · rintro ⟨d, hd, hdb, rfl⟩
    have hne : d ≠ b := by rintro rfl; exact hdb le_rfl
    have hdisj : Disjoint d b := π.disjoint hd hb hne
    rw [hdisj.sdiff_eq_left]
    exact ⟨hne, hd⟩
  · rintro ⟨hne, hp⟩
    have hdisj : Disjoint p b := π.disjoint hp hb hne
    refine ⟨p, hp, ?_, hdisj.sdiff_eq_left⟩
    intro hle
    exact π.ne_bot hp (hdisj.eq_bot_of_le hle)

/-- Partitions of `V` having `b` as a block correspond to partitions of `V \ b`. -/
lemma sum_filter_mem_parts {V b : Finset α} (hbV : b ⊆ V) (hb : b ≠ ∅)
    (H : Finset (Finset α) → ℝ) :
    ∑ π ∈ (univ : Finset (Finpartition V)).filter (fun π => b ∈ π.parts), H π.parts =
      ∑ π' : Finpartition (V \ b), H (insert b π'.parts) := by
  have hdisj : Disjoint (V \ b) b := Finset.sdiff_disjoint
  have hsup : V \ b ⊔ b = V := Finset.sdiff_union_of_subset hbV
  apply Finset.sum_nbij' (fun π => π.avoid b) (fun π' => π'.extend hb hdisj hsup)
  · intro π _; exact Finset.mem_univ _
  · intro π' _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finpartition.extend_parts]
    exact Finset.mem_insert_self _ _
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    apply Finpartition.ext
    rw [Finpartition.extend_parts, avoid_parts_eq π hπ, Finset.insert_erase hπ]
  · intro π' _
    apply Finpartition.ext
    rw [avoid_parts_eq _ (by rw [Finpartition.extend_parts]; exact Finset.mem_insert_self _ _),
      Finpartition.extend_parts, Finset.erase_insert (notMem_parts_of_sdiff hb π')]
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    rw [avoid_parts_eq π hπ, Finset.insert_erase hπ]

/-- Summing over (partition, chosen block) pairs. -/
lemma sum_sum_parts {V : Finset α} (G : Finset α → Finset (Finset α) → ℝ) :
    ∑ π : Finpartition V, ∑ b ∈ π.parts, G b π.parts =
      ∑ b ∈ V.powerset.erase ∅, ∑ π' : Finpartition (V \ b), G b (insert b π'.parts) := by
  have hcond : ∀ (π : Finpartition V) (b : Finset α),
      π ∈ (univ : Finset (Finpartition V)) ∧ b ∈ π.parts ↔
        π ∈ (univ : Finset (Finpartition V)).filter (fun π => b ∈ π.parts) ∧
          b ∈ V.powerset.erase ∅ := by
    intro π b
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_powerset]
    constructor
    · intro h; exact ⟨h, π.ne_empty h, π.subset h⟩
    · intro h; exact h.1
  calc ∑ π : Finpartition V, ∑ b ∈ π.parts, G b π.parts
      = ∑ b ∈ V.powerset.erase ∅,
          ∑ π ∈ (univ : Finset (Finpartition V)).filter (fun π => b ∈ π.parts), G b π.parts :=
        Finset.sum_comm' hcond
    _ = _ := by
        refine Finset.sum_congr rfl (fun b hb => ?_)
        simp only [Finset.mem_erase, Finset.mem_powerset] at hb
        exact sum_filter_mem_parts hb.2 hb.1 (G b)

/-- Decomposing a partition according to the block containing `a`. -/
lemma sum_eq_sum_block {V : Finset α} {a : α} (ha : a ∈ V) (F : Finset (Finset α) → ℝ) :
    ∑ π : Finpartition V, F π.parts =
      ∑ b ∈ V.powerset.filter (fun b => a ∈ b),
        ∑ π' : Finpartition (V \ b), F (insert b π'.parts) := by
  have h1 : ∀ π : Finpartition V,
      F π.parts = ∑ b ∈ π.parts.filter (fun b => a ∈ b), F π.parts := by
    intro π
    have : π.parts.filter (fun b => a ∈ b) = {π.part a} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hat⟩; exact ((π.part_eq_iff_mem ht).2 hat).symm
      · rintro rfl; exact ⟨π.part_mem.2 ha, π.mem_part ha⟩
    rw [this, Finset.sum_singleton]
  have hcond : ∀ (π : Finpartition V) (b : Finset α),
      π ∈ (univ : Finset (Finpartition V)) ∧ b ∈ π.parts.filter (fun b => a ∈ b) ↔
        π ∈ (univ : Finset (Finpartition V)).filter (fun π => b ∈ π.parts) ∧
          b ∈ V.powerset.filter (fun b => a ∈ b) := by
    intro π b
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨h, hab⟩; exact ⟨h, π.subset h, hab⟩
    · rintro ⟨h, -, hab⟩; exact ⟨h, hab⟩
  calc ∑ π : Finpartition V, F π.parts
      = ∑ π : Finpartition V, ∑ b ∈ π.parts.filter (fun b => a ∈ b), F π.parts :=
        Finset.sum_congr rfl (fun π _ => h1 π)
    _ = ∑ b ∈ V.powerset.filter (fun b => a ∈ b),
          ∑ π ∈ (univ : Finset (Finpartition V)).filter (fun π => b ∈ π.parts), F π.parts :=
        Finset.sum_comm' hcond
    _ = _ := by
        refine Finset.sum_congr rfl (fun b hb => ?_)
        simp only [Finset.mem_filter, Finset.mem_powerset] at hb
        exact sum_filter_mem_parts hb.1 (Finset.ne_empty_of_mem hb.2) F

/-- Chain rule: removing the block containing `a`. -/
lemma wsum_block {V : Finset α} {a : α} (ha : a ∈ V) (c : ℕ → ℝ) (f : Finset α → ℝ) :
    wsum c f V = ∑ b ∈ V.powerset.filter (fun b => a ∈ b),
      f b * wsum (fun j => c (j + 1)) f (V \ b) := by
  unfold wsum
  refine (sum_eq_sum_block ha (fun P => c #P * ∏ p ∈ P, f p)).trans ?_
  refine Finset.sum_congr rfl (fun b hb => ?_)
  simp only [Finset.mem_filter] at hb
  have hb0 : b ≠ ∅ := Finset.ne_empty_of_mem hb.2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun π' _ => ?_)
  have hnot := notMem_parts_of_sdiff hb0 π'
  dsimp only
  rw [Finset.card_insert_of_notMem hnot, Finset.prod_insert hnot]
  ring

lemma gexp_eq_wsum (x : Finset α → ℝ) (B : Finset α) : gexp x B = wsum (fun _ => 1) x B := by
  simp [gexp, wsum]

lemma gexp_block {V : Finset α} {a : α} (ha : a ∈ V) (x : Finset α → ℝ) :
    gexp x V = ∑ b ∈ V.powerset.filter (fun b => a ∈ b), x b * gexp x (V \ b) := by
  rw [gexp_eq_wsum, wsum_block ha]
  simp only [gexp_eq_wsum]

lemma sum_finpartition_empty (F : Finset (Finset α) → ℝ) :
    ∑ π : Finpartition (∅ : Finset α), F π.parts = F ∅ := by
  have : Unique (Finpartition (∅ : Finset α)) :=
    inferInstanceAs (Unique (Finpartition (⊥ : Finset α)))
  rw [Fintype.sum_unique]
  have h : (default : Finpartition (∅ : Finset α)).parts = ∅ :=
    Finpartition.parts_eq_empty_iff.2 rfl
  rw [h]

lemma wsum_empty (c : ℕ → ℝ) (f : Finset α → ℝ) : wsum c f ∅ = c 0 := by
  unfold wsum
  exact (sum_finpartition_empty (fun P => c #P * ∏ p ∈ P, f p)).trans (by simp)

lemma gexp_empty (x : Finset α → ℝ) : gexp x ∅ = 1 := by
  rw [gexp_eq_wsum, wsum_empty]

/-- First-block recursion for the signed ordered-partition sum. -/
lemma wsum_sgnFact_rec {V : Finset α} (hV : V.Nonempty) (g : Finset α → ℝ) :
    wsum sgnFact g V =
      -∑ b ∈ V.powerset.erase ∅, g b * wsum sgnFact g (V \ b) := by
  have key := sum_sum_parts (V := V)
    (fun _ P => (-1 : ℝ) ^ #P * ((#P - 1).factorial : ℝ) * ∏ p ∈ P, g p)
  have hL : ∀ π : Finpartition V,
      ∑ _b ∈ π.parts, ((-1 : ℝ) ^ #π.parts * ((#π.parts - 1).factorial : ℝ) *
        ∏ p ∈ π.parts, g p) = sgnFact #π.parts * ∏ p ∈ π.parts, g p := by
    intro π
    rw [Finset.sum_const, nsmul_eq_mul]
    have hpos : #π.parts ≠ 0 := by
      have := π.parts_nonempty (Finset.nonempty_iff_ne_empty.1 hV)
      exact (Finset.card_pos.2 this).ne'
    unfold sgnFact
    rw [← Nat.mul_factorial_pred hpos]
    push_cast
    ring
  calc wsum sgnFact g V
      = ∑ π : Finpartition V, ∑ _b ∈ π.parts, ((-1 : ℝ) ^ #π.parts *
          ((#π.parts - 1).factorial : ℝ) * ∏ p ∈ π.parts, g p) := by
        unfold wsum; exact Finset.sum_congr rfl (fun π _ => (hL π).symm)
    _ = ∑ b ∈ V.powerset.erase ∅, ∑ π' : Finpartition (V \ b),
          ((-1 : ℝ) ^ #(insert b π'.parts) * ((#(insert b π'.parts) - 1).factorial : ℝ) *
            ∏ p ∈ insert b π'.parts, g p) := key
    _ = _ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun b hb => ?_)
        simp only [Finset.mem_erase] at hb
        unfold wsum
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun π' _ => ?_)
        have hnot := notMem_parts_of_sdiff hb.1 π'
        rw [Finset.card_insert_of_notMem hnot, Finset.prod_insert hnot]
        unfold sgnFact
        simp only [Nat.add_sub_cancel]
        ring

/-- The signed ordered-partition sum is the convolution inverse of `g`. -/
lemma conv_sgnFact {V : Finset α} (hV : V.Nonempty) (g : Finset α → ℝ) (hg : g ∅ = 1) :
    ∑ d ∈ V.powerset, wsum sgnFact g d * g (V \ d) = 0 := by
  have h1 : ∑ d ∈ V.powerset, wsum sgnFact g d * g (V \ d) =
      ∑ b ∈ V.powerset, wsum sgnFact g (V \ b) * g b := by
    apply Finset.sum_nbij' (fun d => V \ d) (fun b => V \ b)
    · intro d hd; simp only [Finset.mem_powerset] at hd ⊢; exact Finset.sdiff_subset
    · intro d hd; simp only [Finset.mem_powerset] at hd ⊢; exact Finset.sdiff_subset
    · intro d hd; simp only [Finset.mem_powerset] at hd; exact Finset.sdiff_sdiff_eq_self hd
    · intro d hd; simp only [Finset.mem_powerset] at hd; exact Finset.sdiff_sdiff_eq_self hd
    · intro d hd; simp only [Finset.mem_powerset] at hd; rw [Finset.sdiff_sdiff_eq_self hd]
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset V), Finset.sdiff_empty, hg,
    wsum_sgnFact_rec hV g]
  have h3 : ∑ x ∈ V.powerset.erase ∅, wsum sgnFact g (V \ x) * g x =
      ∑ b ∈ V.powerset.erase ∅, g b * wsum sgnFact g (V \ b) :=
    Finset.sum_congr rfl (fun b _ => mul_comm _ _)
  rw [h3]
  ring

lemma mobiusWeight_succ : (fun j => mobiusWeight (j + 1)) = sgnFact := by
  funext j
  simp [mobiusWeight, sgnFact]

/-- The logarithm `wsum mobiusWeight g` satisfies the block recursion of `g`. -/
lemma log_rec {V : Finset α} {a : α} (ha : a ∈ V) (g : Finset α → ℝ) (hg : g ∅ = 1) :
    ∑ c ∈ V.powerset.filter (fun c => a ∈ c), wsum mobiusWeight g c * g (V \ c) = g V := by
  have hexp : ∀ c ∈ V.powerset.filter (fun c => a ∈ c), wsum mobiusWeight g c * g (V \ c) =
      ∑ b ∈ c.powerset.filter (fun b => a ∈ b), g b * wsum sgnFact g (c \ b) * g (V \ c) := by
    intro c hc
    simp only [Finset.mem_filter] at hc
    rw [wsum_block hc.2, mobiusWeight_succ, Finset.sum_mul]
  have hcond : ∀ (c b : Finset α),
      c ∈ V.powerset.filter (fun c => a ∈ c) ∧ b ∈ c.powerset.filter (fun b => a ∈ b) ↔
        c ∈ V.powerset.filter (fun c => b ⊆ c) ∧ b ∈ V.powerset.filter (fun b => a ∈ b) := by
    intro c b
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hcV, _⟩, hbc, hab⟩; exact ⟨⟨hcV, hbc⟩, hbc.trans hcV, hab⟩
    · rintro ⟨⟨hcV, hbc⟩, _, hab⟩; exact ⟨⟨hcV, hbc hab⟩, hbc, hab⟩
  have hinner : ∀ b ∈ V.powerset.filter (fun b => a ∈ b),
      ∑ c ∈ V.powerset.filter (fun c => b ⊆ c), g b * wsum sgnFact g (c \ b) * g (V \ c) =
      g b * ∑ d ∈ (V \ b).powerset, wsum sgnFact g d * g ((V \ b) \ d) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_powerset] at hb
    rw [Finset.mul_sum]
    apply Finset.sum_nbij' (fun c => c \ b) (fun d => d ∪ b)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_powerset] at hc ⊢
      exact Finset.sdiff_subset_sdiff hc.1 (Finset.Subset.refl b)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_powerset] at hd ⊢
      exact ⟨Finset.union_subset (hd.trans Finset.sdiff_subset) hb.1, Finset.subset_union_right⟩
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_powerset] at hc
      exact Finset.sdiff_union_of_subset hc.2
    · intro d hd
      simp only [Finset.mem_powerset] at hd
      exact Finset.union_sdiff_cancel_right
        (Finset.disjoint_of_subset_left hd Finset.sdiff_disjoint)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_powerset] at hc
      have : V \ c = (V \ b) \ (c \ b) := by
        ext y
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hyV, hyc⟩; exact ⟨⟨hyV, fun hyb => hyc (hc.2 hyb)⟩, fun h => hyc h.1⟩
        · rintro ⟨⟨hyV, hyb⟩, h⟩; exact ⟨hyV, fun hyc => h ⟨hyc, hyb⟩⟩
      rw [this, mul_assoc]
  calc ∑ c ∈ V.powerset.filter (fun c => a ∈ c), wsum mobiusWeight g c * g (V \ c)
      = ∑ c ∈ V.powerset.filter (fun c => a ∈ c),
          ∑ b ∈ c.powerset.filter (fun b => a ∈ b), g b * wsum sgnFact g (c \ b) * g (V \ c) :=
        Finset.sum_congr rfl hexp
    _ = ∑ b ∈ V.powerset.filter (fun b => a ∈ b),
          ∑ c ∈ V.powerset.filter (fun c => b ⊆ c), g b * wsum sgnFact g (c \ b) * g (V \ c) :=
        Finset.sum_comm' hcond
    _ = ∑ b ∈ V.powerset.filter (fun b => a ∈ b),
          g b * ∑ d ∈ (V \ b).powerset, wsum sgnFact g d * g ((V \ b) \ d) :=
        Finset.sum_congr rfl hinner
    _ = g V := by
        rw [Finset.sum_eq_single V]
        · rw [Finset.sdiff_self, Finset.powerset_empty, Finset.sum_singleton, wsum_empty,
            Finset.sdiff_self, hg]
          simp [sgnFact]
        · intro b hb hbV
          simp only [Finset.mem_filter, Finset.mem_powerset] at hb
          have hne : (V \ b).Nonempty := by
            rw [Finset.sdiff_nonempty]
            intro hVb
            exact hbV (Finset.Subset.antisymm hb.1 hVb)
          rw [conv_sgnFact hne g hg, mul_zero]
        · intro hV
          exfalso
          apply hV
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.Subset.refl V, ha⟩

/-- Moment–cumulant inversion over an arbitrary type. -/
theorem wsum_mobius_gexp (x : Finset α → ℝ) :
    ∀ V : Finset α, V.Nonempty → wsum mobiusWeight (gexp x) V = x V := by
  intro V
  induction V using Finset.strongInduction with
  | H V ih =>
    intro hV
    obtain ⟨a, ha⟩ := hV
    have hmem : V ∈ V.powerset.filter (fun c => a ∈ c) := by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.refl V, ha⟩
    have h1 := log_rec ha (gexp x) (gexp_empty x)
    have h2 := gexp_block ha x
    rw [← Finset.add_sum_erase _ _ hmem] at h1
    rw [← Finset.add_sum_erase _ _ hmem] at h2
    have hrest : ∑ c ∈ (V.powerset.filter (fun c => a ∈ c)).erase V,
        wsum mobiusWeight (gexp x) c * gexp x (V \ c) =
        ∑ c ∈ (V.powerset.filter (fun c => a ∈ c)).erase V, x c * gexp x (V \ c) := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hc
      rw [ih c (Finset.ssubset_iff_subset_ne.2 ⟨hc.2.1, hc.1⟩) ⟨a, hc.2.2⟩]
    rw [hrest, Finset.sdiff_self, gexp_empty] at h1
    rw [Finset.sdiff_self, gexp_empty] at h2
    linarith

end MobiusAux

/-- Moment–cumulant inversion. -/
theorem connected_partitionExp {n : ℕ} (hn : 0 < n) (x : Finset (Fin n) → ℝ) :
    ∑ π : Finpartition (univ : Finset (Fin n)),
      mobiusWeight #π.parts * ∏ b ∈ π.parts, partitionExp x b = x univ :=
  MobiusAux.wsum_mobius_gexp x univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩


/-- `connected` of a partition exponential is the top block (moment–cumulant inversion). -/
theorem connected_partitionExp' {n : ℕ} (hn : 0 < n) (x : Finset (Fin n) → ℝ) :
    connected (fun B => partitionExp x B) = x univ := by
  unfold connected
  simp only [smul_eq_mul]
  exact connected_partitionExp hn x

/-! ## Uniqueness of asymptotic coefficients -/

/-- **Uniqueness of asymptotic coefficients.** If `∑_{a ≤ k ≤ K} c_k u^{-k} = O(u^{-K-1})` as
`u → ∞`, then every `c_k` vanishes. -/
theorem laurent_coeff_eq_zero {a K : ℤ} (c : ℤ → ℝ) {C U : ℝ}
    (h : ∀ u : ℝ, U ≤ u → |∑ k ∈ Icc a K, c k * u ^ (-k)| ≤ C * u ^ (-(K + 1))) :
    ∀ k ∈ Icc a K, c k = 0 := by
  by_contra hne
  push_neg at hne
  set s := (Icc a K).filter (fun k => c k ≠ 0) with hs_def
  have hs : s.Nonempty := by
    obtain ⟨k, hk, hck⟩ := hne
    exact ⟨k, mem_filter.2 ⟨hk, hck⟩⟩
  set k₀ := s.min' hs with hk₀_def
  have hk₀ : k₀ ∈ s := s.min'_mem hs
  have hk₀I := (mem_filter.1 hk₀).1
  have hk₀c := (mem_filter.1 hk₀).2
  have hlow : ∀ j ∈ Icc a K, j < k₀ → c j = 0 := fun j hj hjk => by
    by_contra hcj
    exact absurd (s.min'_le j (mem_filter.2 ⟨hj, hcj⟩)) (not_le.2 hjk)
  have hlim : Tendsto (fun u : ℝ => ∑ j ∈ Icc a K, c j * u ^ (k₀ - j)) atTop (𝓝 (c k₀)) := by
    have hc : c k₀ = ∑ j ∈ Icc a K, (if j = k₀ then c j else 0) := by
      rw [Finset.sum_ite_eq' (Icc a K) k₀ c, if_pos hk₀I]
    rw [hc]
    refine tendsto_finsetSum _ fun j hj => ?_
    by_cases hjk : j = k₀
    · subst hjk
      simp only [sub_self, zpow_zero, mul_one, if_true]
      exact tendsto_const_nhds
    · rw [if_neg hjk]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [hlow j hj hlt]
        simp only [zero_mul]
        exact tendsto_const_nhds
      · simpa using (tendsto_zpow_atTop_zero (𝕜 := ℝ) (by omega : k₀ - j < 0)).const_mul (c j)
  have hK : k₀ ≤ K := (mem_Icc.1 hk₀I).2
  have hzero : Tendsto (fun u : ℝ => ∑ j ∈ Icc a K, c j * u ^ (k₀ - j)) atTop (𝓝 0) := by
    have hb : Tendsto (fun u : ℝ => |C| * u ^ (k₀ - (K + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_zpow_atTop_zero (𝕜 := ℝ) (by omega : k₀ - (K + 1) < 0)).const_mul |C|
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (max U 1)] with u hu
    have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hu
    have hu0 : 0 < u := by linarith
    have heq : ∑ j ∈ Icc a K, c j * u ^ (k₀ - j) = u ^ k₀ * ∑ j ∈ Icc a K, c j * u ^ (-j) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [sub_eq_add_neg, zpow_add₀ hu0.ne']
      ring
    rw [Real.norm_eq_abs, heq, abs_mul, abs_of_pos (zpow_pos hu0 _)]
    have h1 := h u (le_trans (le_max_left _ _) hu)
    have hp : 0 < u ^ (-(K + 1)) := zpow_pos hu0 _
    calc u ^ k₀ * |∑ j ∈ Icc a K, c j * u ^ (-j)| ≤ u ^ k₀ * (C * u ^ (-(K + 1))) :=
          mul_le_mul_of_nonneg_left h1 (zpow_pos hu0 _).le
      _ ≤ u ^ k₀ * (|C| * u ^ (-(K + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) hp.le)
            (zpow_pos hu0 _).le
      _ = |C| * u ^ (k₀ - (K + 1)) := by
          rw [sub_eq_add_neg (k₀) (K + 1), zpow_add₀ hu0.ne']
          ring
  exact hk₀c (tendsto_nhds_unique hlim hzero)

/-! ## The connected Airy correlator is the topological-gravity amplitude -/

/-- A Lipschitz bound for `connected`: if `X_B, Y_B = O(M u^{|B|})` and `X_B - Y_B = O(ε M u^{|B|})`
for every nonempty `B`, then `connected X - connected Y = O(ε u^n)`. -/
theorem abs_connected_sub_le {n : ℕ} (X Y : Finset (Fin n) → ℝ) {M ε u : ℝ} (hM : 0 ≤ M)
    (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hX : ∀ B : Finset (Fin n), B.Nonempty → |X B| ≤ M * u ^ B.card)
    (hY : ∀ B : Finset (Fin n), B.Nonempty → |Y B| ≤ M * u ^ B.card)
    (hXY : ∀ B : Finset (Fin n), B.Nonempty → |X B - Y B| ≤ ε * (M * u ^ B.card)) :
    |connected X - connected Y| ≤
      (∑ π : Finpartition (univ : Finset (Fin n)),
        |mobiusWeight #π.parts| * #π.parts * M ^ #π.parts) * ε * u ^ n := by
  unfold connected
  simp only [smul_eq_mul]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  have hne : ∀ B ∈ π.parts, B.Nonempty := fun B hB =>
    Finset.nonempty_iff_ne_empty.2 (π.ne_bot hB)
  have h1 := abs_prod_sub_prod_le π.parts X Y (fun B => M * u ^ B.card) hε
    (fun B _ => by positivity) (fun B hB => hX B (hne B hB)) (fun B hB => hY B (hne B hB))
    (fun B hB => hXY B (hne B hB))
  have hprodM : ∏ B ∈ π.parts, M * u ^ B.card = M ^ #π.parts * u ^ n := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    have := π.sum_card_parts
    simp only [card_univ, Fintype.card_fin] at this
    rw [this]
  rw [hprodM] at h1
  rw [← mul_sub, abs_mul]
  calc |mobiusWeight #π.parts| * |∏ B ∈ π.parts, X B - ∏ B ∈ π.parts, Y B|
      ≤ |mobiusWeight #π.parts| * (#π.parts * ε * (M ^ #π.parts * u ^ n)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |mobiusWeight #π.parts| * #π.parts * M ^ #π.parts * ε * u ^ n := by ring

/-- The genus-truncated amplitude sum `∑_{g < G} Z_{g,|c|}(β_c; u)` of one block `c`. -/
def topGravSum {n : ℕ} (β : Fin n → ℝ) (G : ℕ) (u : ℝ) (c : Finset (Fin n)) : ℝ :=
  ∑ γ ∈ range G, Literature.topGravAmp γ u (Literature.restrictTemps β c)

lemma abs_topGravSum_le {n : ℕ} (β : Fin n → ℝ) (G : ℕ) {u : ℝ} (hu : 1 ≤ u)
    {c : Finset (Fin n)} (hc : c.Nonempty) :
    |topGravSum β G u c| ≤
      (∑ γ ∈ range G, |Literature.topGravAmp γ 1 (Literature.restrictTemps β c)|) * u ^ c.card := by
  unfold topGravSum
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  rw [Literature.topGravAmp_scale γ u, abs_mul, abs_of_pos (zpow_pos (by linarith) _), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← zpow_natCast]
  refine zpow_le_zpow_right₀ hu ?_
  have : 1 ≤ c.card := hc.card_pos
  omega

lemma abs_partitionExp_le {n : ℕ} (x S : Finset (Fin n) → ℝ) {u : ℝ}
    (hx : ∀ c : Finset (Fin n), c.Nonempty → |x c| ≤ S c * u ^ c.card) (B : Finset (Fin n)) :
    |partitionExp x B| ≤ (∑ σ : Finpartition B, ∏ c ∈ σ.parts, S c) * u ^ B.card := by
  unfold partitionExp
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [Finset.abs_prod]
  have hne : ∀ c ∈ σ.parts, c.Nonempty := fun c hc =>
    Finset.nonempty_iff_ne_empty.2 (σ.ne_bot hc)
  calc ∏ c ∈ σ.parts, |x c| ≤ ∏ c ∈ σ.parts, (S c * u ^ c.card) :=
        Finset.prod_le_prod₀ (fun c _ => abs_nonneg _) (fun c hc => hx c (hne c hc))
    _ = (∏ c ∈ σ.parts, S c) * u ^ B.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, σ.sum_card_parts]

/-- **The connected Airy correlator is the sum of the topological-gravity amplitudes** (§2;
from the cited `Literature.WittenKontsevichAiry` and the moment–cumulant inversion
`connected_partitionExp`): `∑_π (-1)^{|π|-1}(|π|-1)! ∏_{B∈π} m_B(u) = ∑_{g ≤ G} Z_{g,n}(β; u)
+ O(u^{-N})`. -/
theorem connected_airyMoment_topGrav (hWK : Literature.WittenKontsevichAiry) {n : ℕ} (hn : 0 < n)
    (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) (N : ℕ) :
    ∃ C U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u →
      |connected (fun B => AiryExpansion.airyMomentB (Literature.restrictTemps β B) u) -
        ∑ γ ∈ range (N + n + n + 1), Literature.topGravAmp γ u β| ≤ C * u ^ (-(N : ℤ)) := by
  set G := N + n + n + 1 with hG
  have hWKB : ∀ B : Finset (Fin n), ∃ C U : ℝ, B.Nonempty → ∀ u : ℝ, U ≤ u →
      |AiryExpansion.airyMomentB (Literature.restrictTemps β B) u -
        partitionExp (topGravSum β G u) B| ≤ C * u ^ (-((N + n : ℕ) : ℝ)) := by
    intro B
    by_cases hB : B.Nonempty
    · obtain ⟨C, U, h⟩ := Literature.wittenKontsevich_subset hWK β hβ B hB (N + n)
      exact ⟨C, U, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hB⟩
  choose CB UB hCB using hWKB
  set U : ℝ := 1 + ∑ B : Finset (Fin n), |UB B| with hU
  set Cm : ℝ := ∑ B : Finset (Fin n), |CB B| with hCm
  set S : Finset (Fin n) → ℝ := fun c =>
    ∑ γ ∈ range G, |Literature.topGravAmp γ 1 (Literature.restrictTemps β c)| with hS
  set MY : Finset (Fin n) → ℝ := fun B => ∑ σ : Finpartition B, ∏ c ∈ σ.parts, S c with hMY
  set M : ℝ := 1 + ∑ B : Finset (Fin n), (|MY B| + Cm) with hM
  set D : ℝ := ∑ π : Finpartition (univ : Finset (Fin n)),
    |mobiusWeight #π.parts| * #π.parts * M ^ #π.parts with hD
  have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun B _ => abs_nonneg _
  have hUB : ∀ B, UB B ≤ U - 1 := fun B => by
    rw [hU, add_sub_cancel_left]
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun B => |UB B|)
      (fun B _ => abs_nonneg _) (Finset.mem_univ B))
  have hCBm : ∀ B, CB B ≤ Cm := fun B =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun B => |CB B|)
      (fun B _ => abs_nonneg _) (Finset.mem_univ B))
  have hMYM : ∀ B, |MY B| + Cm ≤ M - 1 := fun B => by
    rw [hM, add_sub_cancel_left]
    exact Finset.single_le_sum (f := fun B => |MY B| + Cm)
      (fun B _ => add_nonneg (abs_nonneg _) hCm0) (Finset.mem_univ B)
  have hM1 : 1 ≤ M := by linarith [hMYM ∅, abs_nonneg (MY ∅)]
  have hU1 : 1 ≤ U := by
    have : 0 ≤ ∑ B : Finset (Fin n), |UB B| := Finset.sum_nonneg fun B _ => abs_nonneg _
    linarith
  refine ⟨D * Cm, U, hU1, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := hU1.trans hu
  have hu0 : 0 < u := by linarith
  set ε : ℝ := Cm * u ^ (-((N + n : ℕ) : ℤ)) with hε
  have hε0 : 0 ≤ ε := mul_nonneg hCm0 (zpow_pos hu0 _).le
  have hneg : u ^ (-((N + n : ℕ) : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hu1 (by omega)
  have herr : ∀ B : Finset (Fin n), B.Nonempty →
      |AiryExpansion.airyMomentB (Literature.restrictTemps β B) u -
        partitionExp (topGravSum β G u) B| ≤ ε := by
    intro B hB
    have h := hCB B hB u (by linarith [hUB B])
    rw [Real.rpow_neg hu0.le, Real.rpow_natCast, ← zpow_natCast, ← zpow_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hCBm B) (zpow_pos hu0 _).le)
  have hYb : ∀ B : Finset (Fin n), |partitionExp (topGravSum β G u) B| ≤ MY B * u ^ B.card :=
    abs_partitionExp_le _ S (fun c hc => abs_topGravSum_le β G hu1 hc)
  have hpow : ∀ B : Finset (Fin n), 1 ≤ u ^ B.card := fun B => one_le_pow₀ hu1
  have hMu : ∀ B : Finset (Fin n), 1 ≤ M * u ^ B.card := fun B => by nlinarith [hpow B]
  have hY : ∀ B : Finset (Fin n), B.Nonempty →
      |partitionExp (topGravSum β G u) B| ≤ M * u ^ B.card := fun B _ => by
    refine (hYb B).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [hMYM B, le_abs_self (MY B)]
  have hX : ∀ B : Finset (Fin n), B.Nonempty →
      |AiryExpansion.airyMomentB (Literature.restrictTemps β B) u| ≤ M * u ^ B.card := by
    intro B hB
    have h1 := abs_sub_abs_le_abs_sub (AiryExpansion.airyMomentB (Literature.restrictTemps β B) u)
      (partitionExp (topGravSum β G u) B)
    have h2 := herr B hB
    have h3 := hYb B
    have h4 : ε ≤ Cm * u ^ B.card := by
      rw [hε]
      exact mul_le_mul_of_nonneg_left (hneg.trans (hpow B)) hCm0
    have h5 : (|MY B| + Cm) * u ^ B.card ≤ M * u ^ B.card :=
      mul_le_mul_of_nonneg_right (by linarith [hMYM B]) (by positivity)
    have h6 : MY B * u ^ B.card ≤ |MY B| * u ^ B.card :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    nlinarith
  have hXY : ∀ B : Finset (Fin n), B.Nonempty →
      |AiryExpansion.airyMomentB (Literature.restrictTemps β B) u -
        partitionExp (topGravSum β G u) B| ≤ ε * (M * u ^ B.card) := fun B hB =>
    (herr B hB).trans (le_mul_of_one_le_right hε0 (hMu B))
  have hmain := abs_connected_sub_le _ _ (by linarith) hε0 hu0.le hX hY hXY
  rw [connected_partitionExp' hn] at hmain
  have htop : topGravSum β G u univ = ∑ γ ∈ range G, Literature.topGravAmp γ u β := by
    unfold topGravSum
    exact Finset.sum_congr rfl fun γ _ => Literature.topGravAmp_restrictTemps_univ γ u β hβ
  rw [htop] at hmain
  refine hmain.trans (le_of_eq ?_)
  rw [hε, ← hD]
  have : u ^ (-((N + n : ℕ) : ℤ)) * u ^ n = u ^ (-(N : ℤ)) := by
    rw [← zpow_natCast u n, ← zpow_add₀ hu0.ne']
    congr 1
    push_cast
    ring
  rw [mul_assoc D, mul_assoc Cm, this, ← mul_assoc]

/-- **The coefficients of the connected Airy correlator are the amplitudes** (eq:Cgn, left side):
for `-n ≤ k ≤ K`, the coefficient `κ_k` of `u^{-k}` in the connected Airy correlator is
`∑_{2g+n-2 = k} Z_{g,n}(β; 1)`, i.e. `Z_{g,n}(β; 1) = e^{(2g+n-2)S₀} Z_{g,n}(β; e^{S₀})` at
`k = 2g + n - 2` and `0` otherwise. From the cited `Literature.WittenKontsevichAiry`, the
moment–cumulant inversion and uniqueness of asymptotic coefficients. -/
theorem connected_coeff_eq_topGrav (hWK : Literature.WittenKontsevichAiry) {n : ℕ} (hn : 0 < n)
    (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a) {f : Finset (Fin n) → ℤ → ℝ}
    (hA : ∀ B : Finset (Fin n), B.Nonempty →
      AiryInputs (AiryExpansion.airyMomentB (Literature.restrictTemps β B)) B.card (f B))
    (K : ℕ) {k : ℤ} (hk : k ∈ Icc (-(n : ℤ)) K) :
    (connected (fun B => expansionPoly (f B) B.card (K + n))).coeff k =
      ∑ γ ∈ (range (K + 2)).filter (fun γ : ℕ => 2 * (γ : ℤ) + n - 2 = k),
        Literature.topGravAmp γ 1 β := by
  obtain ⟨C₁, h₁⟩ := connected_airy_expansion hA K
  obtain ⟨C₂, U₂, hU₂, h₂⟩ := connected_airyMoment_topGrav hWK hn β hβ (K + 1)
  set G := K + 1 + n + n + 1 with hG
  set κ : ℤ → ℝ := fun j => (connected (fun B => expansionPoly (f B) B.card (K + n))).coeff j
    with hκ
  set e : ℕ → ℤ := fun γ => 2 * (γ : ℤ) + n - 2 with he
  set cz : ℤ → ℝ := fun j => ∑ γ ∈ (range G).filter (fun γ => e γ = j),
    Literature.topGravAmp γ 1 β with hcz
  set T : ℝ := ∑ γ ∈ (range G).filter (fun γ => e γ ∉ Icc (-(n : ℤ)) K),
    |Literature.topGravAmp γ 1 β| with hT
  have hsplit : ∀ u : ℝ, 0 < u → ∑ γ ∈ range G, Literature.topGravAmp γ u β =
      ∑ j ∈ Icc (-(n : ℤ)) K, cz j * u ^ (-j) +
        ∑ γ ∈ (range G).filter (fun γ => e γ ∉ Icc (-(n : ℤ)) K),
          u ^ (-e γ) * Literature.topGravAmp γ 1 β := by
    intro u hu
    have hsc : ∀ γ, Literature.topGravAmp γ u β = u ^ (-e γ) * Literature.topGravAmp γ 1 β :=
      fun γ => by
        rw [Literature.topGravAmp_scale γ u β]
        congr 2
        simp only [he]
        ring
    simp_rw [hsc]
    rw [← Finset.sum_filter_add_sum_filter_not (range G) (fun γ => e γ ∈ Icc (-(n : ℤ)) K)]
    congr 1
    rw [← Finset.sum_fiberwise_eq_sum_filter (range G) (Icc (-(n : ℤ)) K) e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcz, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [(Finset.mem_filter.1 hγ).2, mul_comm]
  have key : ∀ u : ℝ, U₂ ≤ u →
      |∑ j ∈ Icc (-(n : ℤ)) K, (κ j - cz j) * u ^ (-j)| ≤
        (C₁ + C₂ + T) * u ^ (-((K : ℤ) + 1)) := by
    intro u hu
    have hu1 : 1 ≤ u := hU₂.trans hu
    have hu0 : 0 < u := by linarith
    have hA1 := h₁ u hu1
    have hA2 := h₂ u hu
    have hp : u ^ (-(((K + 1 : ℕ)) : ℤ)) = u ^ (-((K : ℤ) + 1)) := by push_cast; ring_nf
    rw [hp] at hA2
    have htail : |∑ γ ∈ (range G).filter (fun γ => e γ ∉ Icc (-(n : ℤ)) K),
        u ^ (-e γ) * Literature.topGravAmp γ 1 β| ≤ T * u ^ (-((K : ℤ) + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hT, Finset.sum_mul]
      refine Finset.sum_le_sum fun γ hγ => ?_
      have hγ' := (Finset.mem_filter.1 hγ).2
      have hlow : -(n : ℤ) ≤ e γ := by simp only [he]; omega
      have hKe : (K : ℤ) + 1 ≤ e γ := by
        by_contra hc
        exact hγ' (Finset.mem_Icc.2 ⟨hlow, by omega⟩)
      rw [abs_mul, abs_of_pos (zpow_pos hu0 _), mul_comm]
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hu1 (by omega)) (abs_nonneg _)
    rw [hsplit u hu0] at hA2
    have hsum : ∑ j ∈ Icc (-(n : ℤ)) K, (κ j - cz j) * u ^ (-j) =
        (∑ j ∈ Icc (-(n : ℤ)) K, κ j * u ^ (-j) -
          connected (fun B => AiryExpansion.airyMomentB (Literature.restrictTemps β B) u)) +
        (connected (fun B => AiryExpansion.airyMomentB (Literature.restrictTemps β B) u) -
          (∑ j ∈ Icc (-(n : ℤ)) K, cz j * u ^ (-j) +
            ∑ γ ∈ (range G).filter (fun γ => e γ ∉ Icc (-(n : ℤ)) K),
              u ^ (-e γ) * Literature.topGravAmp γ 1 β)) +
        ∑ γ ∈ (range G).filter (fun γ => e γ ∉ Icc (-(n : ℤ)) K),
          u ^ (-e γ) * Literature.topGravAmp γ 1 β := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsum]
    have hA1' : |∑ j ∈ Icc (-(n : ℤ)) K, κ j * u ^ (-j) -
        connected (fun B => AiryExpansion.airyMomentB (Literature.restrictTemps β B) u)| ≤
        C₁ * u ^ (-((K : ℤ) + 1)) := by
      rw [abs_sub_comm]; exact hA1
    have := abs_add_three
      (∑ j ∈ Icc (-(n : ℤ)) K, κ j * u ^ (-j) -
          connected (fun B => AiryExpansion.airyMomentB (Literature.restrictTemps β B) u))
      (connected (fun B => AiryExpansion.airyMomentB (Literature.restrictTemps β B) u) -
          (∑ j ∈ Icc (-(n : ℤ)) K, cz j * u ^ (-j) +
            ∑ γ ∈ (range G).filter (fun γ => e γ ∉ Icc (-(n : ℤ)) K),
              u ^ (-e γ) * Literature.topGravAmp γ 1 β))
      (∑ γ ∈ (range G).filter (fun γ => e γ ∉ Icc (-(n : ℤ)) K),
          u ^ (-e γ) * Literature.topGravAmp γ 1 β)
    linarith
  have hz := laurent_coeff_eq_zero (fun j => κ j - cz j) key k hk
  have hκz : κ k = cz k := sub_eq_zero.1 hz
  simp only [hκ] at hκz
  rw [hκz, hcz]
  refine Finset.sum_subset (fun γ hγ => ?_) (fun γ hγ hγ' => ?_) |>.symm
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hγ
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h2⟩
    have := Finset.mem_range.1 h1
    omega
  · exfalso
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hγ
    apply hγ'
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h2⟩
    have hk2 := (Finset.mem_Icc.1 hk).2
    simp only [he] at h2
    omega

/-- **eq:Cgn for the paper's objects, with the topological-gravity amplitudes.** For almost
every frozen GUE array, any Mellin poles `g_B` read off from the observed staircase transforms
`M_{F_B}` (`F_B = gueThermalProduct ev β|_B`) give, for every genus `g` with `2g + n - 2 ≤ K`
and every `S₀`,
`residueCombination g (2g+n-2) = e^{(2g+n-2)S₀} Z_{g,n}(β; e^{S₀})`,
and `residueCombination g k = 0` at the other `-n ≤ k ≤ K`. Inputs: the cited genus expansion
`AiryExpansion.AiryGenusExpansion`, the cited uniform edge asymptotics
`Literature.OlverUniformEdge` (for EFBL), the cited Witten–Kontsevich theorem
`Literature.WittenKontsevichAiry`, the GUE law of each corner, and the large-separation
covariance bound `hfar`. -/
theorem cgn_topGrav_paper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ev : (L : ℕ) → Ω → (Fin L → ℝ)) (hev : ∀ L, Measurable (ev L))
    (hlaw : ∀ L, P.map (ev L) = EdgeBounds.gueEigLaw L) {n : ℕ} (hn : 0 < n) (β : Fin n → ℝ)
    (hβ : ∀ a, 0 < β a) (hGen : AiryExpansion.AiryGenusExpansion)
    (hO : Literature.OlverUniformEdge) (hWK : Literature.WittenKontsevichAiry)
    {φ φ' : ℝ → ℝ} {Φ Φ' η : ℝ} (hφ : Profile φ φ' Φ Φ') (hη : 0 < η)
    (hη6 : η < Real.log 2 / 6)
    (hfar : ∀ B : Finset (Fin n), B.Nonempty → ∃ A₂ : ℝ, ∃ p₂ : ℕ, ∀ L L' : ℕ, 1 ≤ L' → L' ≤ L →
      2 * (L - L') ≤ L → (L : ℝ) ^ ((2 : ℝ) / 3) ≤ ((L - L' : ℕ) : ℝ) →
      |cov[fun ω => gueThermalProduct ev (Literature.restrictTemps β B) ω L,
          fun ω => gueThermalProduct ev (Literature.restrictTemps β B) ω L'; P]|
        ≤ A₂ * (2 + Real.logb 2 L) ^ p₂
            * (((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / ((L - L' : ℕ) : ℝ) ^ 2))
    (K : ℕ) :
    ∀ᵐ ω ∂P, ∀ g : Finset (Fin n) → ℤ → ℂ,
      (∀ B : Finset (Fin n), B.Nonempty →
        HasMellinPoles (mellinOne (staircase fun L =>
          (gueThermalProduct ev (Literature.restrictTemps β B) ω L : ℂ))) B.card (K + n) (g B)) →
      (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≤ K → ∀ S₀ : ℝ,
        residueCombination g (K + n) (2 * γ + n - 2) =
          ((Real.exp ((2 * (γ : ℝ) + n - 2) * S₀) *
            Literature.topGravAmp γ (Real.exp S₀) β : ℝ) : ℂ)) ∧
      (∀ k ∈ Icc (-(n : ℤ)) K, (∀ γ : ℕ, 2 * (γ : ℤ) + n - 2 ≠ k) →
        residueCombination g (K + n) k = 0) := by
  obtain ⟨f, hf, -, hae⟩ := cgn_main_paper ev hev hlaw β hβ hGen hO hφ hη hη6 hfar K
  filter_upwards [hae] with ω hω g hg
  have hres := hω g hg
  refine ⟨fun γ hγ S₀ => ?_, fun k hk hnot => ?_⟩
  · have hk : 2 * (γ : ℤ) + n - 2 ∈ Icc (-(n : ℤ)) K := Finset.mem_Icc.2 ⟨by omega, hγ⟩
    rw [hres, connected_coeff_eq_topGrav hWK hn β hβ hf K hk]
    have hγK : γ ∈ (range (K + 2)).filter (fun γ' : ℕ => 2 * (γ' : ℤ) + n - 2 = 2 * γ + n - 2) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), rfl⟩
    rw [Finset.sum_eq_single_of_mem γ hγK (fun b hb hbγ => by
      exfalso
      have := (Finset.mem_filter.1 hb).2
      omega)]
    congr 1
    rw [Literature.topGravAmp_scale γ (Real.exp S₀) β]
    have h : Real.exp S₀ ^ (2 - 2 * (γ : ℤ) - (n : ℤ)) =
        Real.exp (-((2 * (γ : ℝ) + n - 2) * S₀)) := by
      rw [← Real.rpow_intCast, ← Real.exp_mul]
      congr 1
      push_cast
      ring
    rw [h, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  · rw [hres, connected_coeff_eq_topGrav hWK hn β hβ hf K hk]
    have : (range (K + 2)).filter (fun γ : ℕ => 2 * (γ : ℤ) + n - 2 = k) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun γ _ => hnot γ
    rw [this, Finset.sum_empty]
    simp

end MellinAveraging

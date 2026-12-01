import Mathlib
import MellinAveraging.I5Compare.RandomBond
import MellinAveraging.WhiteNoiseLimit.ComplexCoupling

/-!
# From fixed powers to the thermal product (input I5′, step 2; PROOF_I5prime.md §2)

For the random tridiagonal matrix `G = tridiag(a; b)` with independent entries, the thermal
product `𝔷(G) = Π_a Tr e^{τ_a(G - c)}` (`thermProd`; `c = 2√L`, `τ_a = t_a L^{1/6}`, so that
`e^{τ_a(G-c)} = e^{-t_a H}`, `H = L^{1/6}(2√L - G)`) is the limit of the truncations
`𝔷_K(G) = Π_a e^{-τ_a c} Σ_{k<K} τ_a^k Tr G^k / k!` (`thermK`). The expectation of `𝔷_K` is a
finite path sum (`integral_thermK`), so two bond laws are compared path by path
(`abs_integral_thermK_sub_le`), and the truncation is removed by dominated convergence
(`tendsto_integral_thermK`, `abs_integral_thermProd_sub_le`).

* `loopSum`: the (truncated) loop functional `⟨Φ⟩_{ν,K}` of the bond law `ν`.
-/

open Finset Matrix MeasureTheory NormedSpace Filter Topology

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

variable {L : ℕ}

/-- The thermal product `Π_a Tr e^{τ_a(G - c)}`. -/
noncomputable def thermProd {n : ℕ} (τ : Fin n → ℝ) (c : ℝ) (G : Matrix (Fin L) (Fin L) ℝ) : ℝ :=
  ∏ a, trace (exp (τ a • (G - c • (1 : Matrix (Fin L) (Fin L) ℝ))))

/-- The weight of `Tr G^k` in the exponential series of `e^{τ(G-c)}`. -/
noncomputable def serW (τ c : ℝ) (k : ℕ) : ℝ := Real.exp (-(τ * c)) * (τ ^ k / k.factorial)

/-- The truncation `Π_a Σ_{k<K} serW τ_a c k · Tr G^k`. -/
noncomputable def thermK {n : ℕ} (τ : Fin n → ℝ) (c : ℝ) (K : ℕ)
    (G : Matrix (Fin L) (Fin L) ℝ) : ℝ :=
  ∏ a, ∑ k ∈ range K, serW (τ a) c k * trace (G ^ k)

lemma hasSum_trace_exp_smul (τ : ℝ) (G : Matrix (Fin L) (Fin L) ℝ) :
    HasSum (fun k : ℕ => τ ^ k / k.factorial * trace (G ^ k)) (trace (exp (τ • G))) := by
  have h : ∀ i : Fin L, HasSum (fun k : ℕ => ((k.factorial : ℝ))⁻¹ * ((τ • G) ^ k) i i)
      (exp (τ • G) i i) := fun i => WhiteNoiseLimit.hasSum_exp_apply_real _ i i
  have hs := hasSum_sum (s := Finset.univ) fun i _ => h i
  convert hs using 1
  · funext k
    rw [smul_pow, trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diag_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rfl

lemma trace_exp_shift (τ c : ℝ) (G : Matrix (Fin L) (Fin L) ℝ) :
    trace (exp (τ • (G - c • (1 : Matrix (Fin L) (Fin L) ℝ)))) =
      Real.exp (-(τ * c)) * trace (exp (τ • G)) := by
  have e : τ • (G - c • (1 : Matrix (Fin L) (Fin L) ℝ)) =
      (-(τ * c)) • (1 : Matrix (Fin L) (Fin L) ℝ) + τ • G := by
    rw [smul_sub, smul_smul, sub_eq_add_neg, add_comm, neg_smul]
  rw [e, WhiteNoiseLimit.exp_smul_one_add_real, trace_smul, smul_eq_mul]

/-- The truncations converge to the thermal product. -/
lemma tendsto_thermK {n : ℕ} (τ : Fin n → ℝ) (c : ℝ) (G : Matrix (Fin L) (Fin L) ℝ) :
    Tendsto (fun K => thermK τ c K G) atTop (𝓝 (thermProd τ c G)) := by
  unfold thermK thermProd
  refine tendsto_finsetProd _ fun a _ => ?_
  rw [trace_exp_shift]
  have h := ((hasSum_trace_exp_smul (τ a) G).mul_left (Real.exp (-(τ a * c)))).tendsto_sum_nat
  convert h using 2 with K
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold serW; ring

/-! ### Domination -/

/-- The entry sum `r(G) = Σ_{ij} |G_ij|`. -/
noncomputable def entryAbs (G : Matrix (Fin L) (Fin L) ℝ) : ℝ := ∑ i, ∑ j, |G i j|

lemma entryAbs_nonneg (G : Matrix (Fin L) (Fin L) ℝ) : 0 ≤ entryAbs G := by
  unfold entryAbs; positivity

lemma abs_pow_apply_le (G : Matrix (Fin L) (Fin L) ℝ) :
    ∀ (k : ℕ) (i j : Fin L), |(G ^ k) i j| ≤ max 1 (entryAbs G) ^ k
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply, pow_zero]
    split_ifs <;> simp
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    have hcol : ∑ l, |G l j| ≤ max 1 (entryAbs G) := by
      refine le_trans ?_ (le_max_right _ _)
      unfold entryAbs
      rw [Finset.sum_comm]
      exact Finset.single_le_sum (f := fun j' => ∑ l, |G l j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    calc |∑ l, (G ^ k) i l * G l j| ≤ ∑ l, |(G ^ k) i l| * |G l j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp_rw [abs_mul]
      _ ≤ ∑ l, max 1 (entryAbs G) ^ k * |G l j| :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (abs_pow_apply_le G k i l)
            (abs_nonneg _)
      _ = max 1 (entryAbs G) ^ k * ∑ l, |G l j| := by rw [Finset.mul_sum]
      _ ≤ max 1 (entryAbs G) ^ k * max 1 (entryAbs G) :=
          mul_le_mul_of_nonneg_left hcol (by positivity)
      _ = _ := by ring

lemma abs_trace_pow_le (G : Matrix (Fin L) (Fin L) ℝ) (k : ℕ) :
    |trace (G ^ k)| ≤ L * max 1 (entryAbs G) ^ k := by
  unfold trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(G ^ k).diag i| ≤ ∑ _i : Fin L, max 1 (entryAbs G) ^ k :=
        Finset.sum_le_sum fun i _ => abs_pow_apply_le G k i i
    _ = _ := by simp

/-- `|𝔷_K(G)| ≤ Π_a L e^{τ_a(max(1, r(G)) - c)}` for `τ_a ≥ 0`. -/
lemma abs_thermK_le {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) (K : ℕ)
    (G : Matrix (Fin L) (Fin L) ℝ) :
    |thermK τ c K G| ≤ ∏ a, (L * Real.exp (τ a * max 1 (entryAbs G) - τ a * c)) := by
  unfold thermK
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a _ => ?_
  set R := max 1 (entryAbs G)
  calc |∑ k ∈ range K, serW (τ a) c k * trace (G ^ k)|
      ≤ ∑ k ∈ range K, serW (τ a) c k * (L * R ^ k) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_of_nonneg (by unfold serW; have := hτ a; positivity)]
        exact mul_le_mul_of_nonneg_left (abs_trace_pow_le G k) (by unfold serW; have := hτ a; positivity)
    _ = L * Real.exp (-(τ a * c)) * ∑ k ∈ range K, (τ a * R) ^ k / k.factorial := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold serW; rw [mul_pow]; ring
    _ ≤ L * Real.exp (-(τ a * c)) * Real.exp (τ a * R) :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by have := hτ a; positivity) K)
          (by positivity)
    _ = L * Real.exp (τ a * R - τ a * c) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

end MellinAveraging.I5Compare

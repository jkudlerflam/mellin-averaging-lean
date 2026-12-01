import Mathlib
import MellinAveraging.I5Compare.Trotter
import MellinAveraging.SAO.PathExpansion
import MellinAveraging.WhiteNoiseLimit.GaussianTail
import MellinAveraging.WhiteNoiseLimit.ComplexCoupling
import MellinAveraging.I4.Exchange

/-!
# Input (I4), part 2: the Feynman–Kac / Jensen bound on the Gaussian thermal product

For a real `H₀` with nonpositive off-diagonal entries, temperatures `t_a ≥ 0` (`T = Σ_a t_a > 0`)
and a centred Gaussian potential `U = M g` whose covariance satisfies the spectral bound
`ℓᵀ C ℓ ≤ λ Σ_j ℓ_j²`, the Gaussian average of `Π_a Tr e^{-t_a(H₀ + s diag U)}` is bounded by
rank-one perturbations of `H₀`, one site at a time:

    E_g Π_a Tr e^{-t_a(H₀ + s U)} ≤ Σ_x Σ_a (t_a/T) [X_{a,x}^m]_{xx} Π_{b≠a} Tr X_{b,x}^m

(eventually in the number `m` of Trotter slices), `X_{a,x} = e^{-(t_a/m)H₀} diag(e^{(t_a/m) μ' 1_x})`,
for every `μ' > μ = s²λT/2`.

Steps (PROOF.md §C): Trotter slices `trot` (`tendsto_trot`, Lie product formula of
`I5Compare.Trotter`); the path expansion `trot_eq_sum` (a nonnegative combination of
`e^{-⟨ℓ(P), x⟩}` with occupation times `ℓ(P) ≥ 0`, `Σ_j ℓ_j(P) = T`); the Gaussian average
of each exponential (`integral_exp_gaussLin`); the covariance bound; Jensen over the sites;
`ℓ e^{μℓ} ≤ (e^{μ'ℓ} - e^{μℓ})/(μ' - μ)`; and the matrix bound `trot_rankOne_sub_le` for the
resulting difference of rank-one Trotter products.

* **`integral_trot_le`**: the bound at fixed `m`.
* **`integral_thermalRe_le`**: the bound for the thermal product itself (`m → ∞`).
* `norm_gaussZ_le`: `|E_g 𝔷(v)| ≤ E_g Π_a Tr e^{-t_a(H₀ + Re(v) U)}` (complex domination).
-/

open MeasureTheory ProbabilityTheory Finset Matrix NormedSpace Filter Topology
open MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag

namespace MellinAveraging.I4

noncomputable section

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

/-! ### Entrywise facts -/

/-- `e^B ≥ 0` entrywise if `B` has nonnegative off-diagonal entries. -/
lemma exp_apply_nonneg (B : Mat) (hB : ∀ i j, i ≠ j → 0 ≤ B i j) (i j : Fin N) :
    0 ≤ exp B i j := by
  set c : ℝ := ∑ k, |B k k| with hc
  have hB' : ∀ i j, 0 ≤ (c • (1 : Mat) + B) i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have h1 : |B i i| ≤ c :=
        Finset.single_le_sum (f := fun k => |B k k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 := neg_abs_le (B i i)
      linarith
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, zero_add]
      exact hB i j h
  have hpow : ∀ (k : ℕ) (i j : Fin N), 0 ≤ ((c • (1 : Mat) + B) ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hB' l j)
  have hexp : 0 ≤ exp (c • (1 : Mat) + B) i j :=
    (hasSum_exp_apply_real _ i j).nonneg fun k => mul_nonneg (by positivity) (hpow k i j)
  have e : B = (-c) • (1 : Mat) + (c • (1 : Mat) + B) := by
    rw [← add_assoc, ← add_smul, neg_add_cancel, zero_smul, zero_add]
  rw [e, exp_smul_one_add_real, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le hexp

/-- The slice `K_τ = e^{-τ H₀}`. -/
def sliceK (H₀ : Mat) (τ : ℝ) : Mat := exp ((-τ) • H₀)

lemma sliceK_nonneg {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (i j : Fin N) : 0 ≤ sliceK H₀ τ i j := by
  refine exp_apply_nonneg _ (fun i j hij => ?_) i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  nlinarith [hH i j hij]

lemma pow_apply_nonneg {A : Mat} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : Fin N) :
    0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

lemma mul_apply_nonneg {A B : Mat} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (i j : Fin N) : 0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hA i l) (hB l j)

lemma mul_apply_mono {A B A' B' : Mat} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hAA : ∀ i j, A i j ≤ A' i j) (hBB : ∀ i j, B i j ≤ B' i j) (i j : Fin N) :
    (A * B) i j ≤ (A' * B') i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun l _ =>
    mul_le_mul (hAA i l) (hBB l j) (hB l j) ((hA i l).trans (hAA i l))

lemma pow_apply_mono {A A' : Mat} (hA : ∀ i j, 0 ≤ A i j) (hAA : ∀ i j, A i j ≤ A' i j)
    (k : ℕ) (i j : Fin N) : (A ^ k) i j ≤ (A' ^ k) i j := by
  induction k generalizing i j with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_apply_mono (pow_apply_nonneg hA k) hA ih hAA i j

lemma trace_nonneg_of {A : Mat} (hA : ∀ i j, 0 ≤ A i j) : 0 ≤ trace A :=
  Finset.sum_nonneg fun i _ => hA i i

lemma trace_mono {A A' : Mat} (hAA : ∀ i j, A i j ≤ A' i j) : trace A ≤ trace A' :=
  Finset.sum_le_sum fun i _ => hAA i i

/-! ### Trotter slices and their path expansion -/

/-- The real thermal product `Π_a Tr e^{-t_a(H₀ + diag x)}`. -/
def thermalRe {nb : ℕ} (H₀ : Mat) (t : Fin nb → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∏ a, trace (exp ((-(t a)) • (H₀ + diagonal x)))

/-- The slice weight `diag(e^{-τ x})`. -/
def sliceD (τ : ℝ) (x : Fin N → ℝ) : Mat := diagonal fun j => Real.exp (-τ * x j)

/-- The Trotter approximants `Π_a Tr (e^{-(t_a/m) H₀} e^{-(t_a/m) diag x})^m`. -/
def trot {nb : ℕ} (H₀ : Mat) (t : Fin nb → ℝ) (m : ℕ) (x : Fin N → ℝ) : ℝ :=
  ∏ a, trace ((sliceK H₀ (t a / m) * sliceD (t a / m) x) ^ m)

/-- The number of steps of a path `p_0, …, p_m` that end at `j`. -/
def occ {m : ℕ} (p : Fin (m + 1) → Fin N) (j : Fin N) : ℝ :=
  ((Finset.univ.filter fun r : Fin m => p r.succ = j).card : ℝ)

lemma occ_nonneg {m : ℕ} (p : Fin (m + 1) → Fin N) (j : Fin N) : 0 ≤ occ p j := by
  unfold occ; positivity

lemma sum_comp_succ_eq {m : ℕ} (p : Fin (m + 1) → Fin N) (x : Fin N → ℝ) :
    ∑ r : Fin m, x (p r.succ) = ∑ j, occ p j * x j := by
  unfold occ
  rw [← Finset.sum_fiberwise Finset.univ (fun r : Fin m => p r.succ) (fun r => x (p r.succ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => x j) (fun r hr => by
    rw [(Finset.mem_filter.mp hr).2]), Finset.sum_const, nsmul_eq_mul]

lemma sum_occ {m : ℕ} (p : Fin (m + 1) → Fin N) : ∑ j, occ p j = m := by
  have := sum_comp_succ_eq p (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [← this]

/-- Path expansion of `Tr (K diag ψ)^m`. -/
lemma trace_pow_mul_diagonal (K : Mat) (ψ : Fin N → ℝ) (m : ℕ) :
    trace ((K * diagonal ψ) ^ m) =
      ∑ p : Fin (m + 1) → Fin N, if p 0 = p (Fin.last m) then
        SAO.pathProd K p * ∏ r : Fin m, ψ (p r.succ) else 0 := by
  rw [SAO.trace_pow_eq_sum_paths]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · unfold SAO.pathProd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Matrix.mul_diagonal]
  · rfl

/-- The path weight `W(P) = Π_a [P_a closed] Π_r K_a(P_a(r), P_a(r+1))`. -/
def fkW {nb : ℕ} (H₀ : Mat) (t : Fin nb → ℝ) (m : ℕ) (P : Fin nb → Fin (m + 1) → Fin N) : ℝ :=
  ∏ a, if P a 0 = P a (Fin.last m) then SAO.pathProd (sliceK H₀ (t a / m)) (P a) else 0

/-- The occupation times `ℓ_j(P) = Σ_a (t_a/m) #{steps of P_a ending at j}`. -/
def fkL {nb : ℕ} (t : Fin nb → ℝ) (m : ℕ) (P : Fin nb → Fin (m + 1) → Fin N) (j : Fin N) : ℝ :=
  ∑ a, t a / m * occ (P a) j

lemma fkW_nonneg {nb : ℕ} {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ}
    (ht : ∀ a, 0 ≤ t a) (m : ℕ) (P : Fin nb → Fin (m + 1) → Fin N) : 0 ≤ fkW H₀ t m P := by
  refine Finset.prod_nonneg fun a _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun r _ =>
      sliceK_nonneg hH (div_nonneg (ht a) (Nat.cast_nonneg m)) _ _
  · exact le_rfl

lemma fkL_nonneg {nb : ℕ} {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) (m : ℕ)
    (P : Fin nb → Fin (m + 1) → Fin N) (j : Fin N) : 0 ≤ fkL t m P j :=
  Finset.sum_nonneg fun a _ => mul_nonneg (div_nonneg (ht a) (Nat.cast_nonneg m)) (occ_nonneg _ _)

lemma sum_fkL {nb : ℕ} (t : Fin nb → ℝ) {m : ℕ} (hm : 1 ≤ m) (P : Fin nb → Fin (m + 1) → Fin N) :
    ∑ j, fkL t m P j = ∑ a, t a := by
  unfold fkL
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, sum_occ]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  field_simp

/-- **Matrix Feynman–Kac for the Trotter slices**:
`trot(x) = Σ_P W(P) e^{-Σ_j ℓ_j(P) x_j}`. -/
theorem trot_eq_sum {nb : ℕ} (H₀ : Mat) (t : Fin nb → ℝ) (m : ℕ) (x : Fin N → ℝ) :
    trot H₀ t m x = ∑ P : Fin nb → Fin (m + 1) → Fin N,
      fkW H₀ t m P * Real.exp (-∑ j, fkL t m P j * x j) := by
  unfold trot sliceD
  simp_rw [trace_pow_mul_diagonal]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hexp : ∀ a, ∏ r : Fin m, Real.exp (-(t a / m) * x (P a r.succ)) =
      Real.exp (-(t a / m * ∑ j, occ (P a) j * x j)) := by
    intro a
    rw [← Real.exp_sum, ← sum_comp_succ_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have e : ∀ a, (if P a 0 = P a (Fin.last m) then SAO.pathProd (sliceK H₀ (t a / m)) (P a) *
      ∏ r : Fin m, Real.exp (-(t a / m) * x (P a r.succ)) else 0) =
      (if P a 0 = P a (Fin.last m) then SAO.pathProd (sliceK H₀ (t a / m)) (P a) else 0) *
        Real.exp (-(t a / m * ∑ j, occ (P a) j * x j)) := by
    intro a
    split_ifs
    · rw [hexp]
    · rw [zero_mul]
  simp_rw [e]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hs : ∑ a, -(t a / m * ∑ j, occ (P a) j * x j) = -∑ j, fkL t m P j * x j := by
    unfold fkL
    rw [Finset.sum_neg_distrib]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hs]
  rfl

/-! ### The Gaussian average of a Trotter approximant -/

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

omit [DecidableEq Λ] in
lemma integrable_exp_lin_gauss (M : Fin N → Λ → ℝ) (c : Fin N → ℝ) :
    Integrable (fun g : Λ → ℝ => Real.exp (∑ j, c j * gaussPot M g j)) (stdGauss Λ) := by
  refine (integrable_exp_sum_abs (Λ := Λ) fun l => ∑ j, |c j| * |M j l|).mono'
    (Continuous.aestronglyMeasurable (by unfold gaussPot; fun_prop))
    (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  unfold gaussPot
  calc ∑ j, c j * ∑ l, M j l * g l ≤ ∑ j, |c j| * ∑ l, |M j l| * |g l| := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
    _ = ∑ l, (∑ j, |c j| * |M j l|) * |g l| := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

/-- The quadratic form `ℓᵀ C ℓ` of the covariance. -/
def covQ (M : Fin N → Λ → ℝ) (ℓ : Fin N → ℝ) : ℝ := ∑ i, ∑ j, ℓ i * ℓ j * cov M i j

/-- **Gaussian average of the Trotter approximant**:
`E_g trot(s M g) = Σ_P W(P) e^{s² ℓ(P)ᵀ C ℓ(P) / 2}`. -/
theorem integral_trot_gauss {nb : ℕ} (H₀ : Mat) (t : Fin nb → ℝ) (m : ℕ) (M : Fin N → Λ → ℝ)
    (s : ℝ) :
    ∫ g, trot H₀ t m (fun j => s * gaussPot M g j) ∂(stdGauss Λ) =
      ∑ P : Fin nb → Fin (m + 1) → Fin N,
        fkW H₀ t m P * Real.exp (s ^ 2 * covQ M (fkL t m P) / 2) := by
  simp_rw [trot_eq_sum]
  rw [integral_finsetSum _ fun P _ => (integrable_exp_lin_gauss M
    (fun j => -(fkL t m P j * s))).const_mul _ |>.congr (Eventually.of_forall fun g => by
      simp only
      congr 2
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by unfold gaussPot; ring)]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [integral_const_mul]
  congr 1
  have h := integral_exp_gaussLin M (fun j => -s * fkL t m P j)
  have e : ∀ g : Λ → ℝ, -∑ j, fkL t m P j * (s * gaussPot M g j) =
      ∑ i, (-s * fkL t m P i) * ∑ l, M i l * g l := fun g => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold gaussPot; ring
  simp_rw [e]
  rw [h]
  congr 1
  unfold covQ
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Jensen over the sites -/

/-- `x e^{μx} ≤ (e^{μ'x} - e^{μx})/(μ' - μ)` for `x ≥ 0`, `μ < μ'`. -/
lemma mul_exp_le_sub {x μ μ' : ℝ} (_hx : 0 ≤ x) (hμ : μ < μ') :
    x * Real.exp (μ * x) ≤ (Real.exp (μ' * x) - Real.exp (μ * x)) / (μ' - μ) := by
  rw [le_div_iff₀ (by linarith)]
  have h := Real.add_one_le_exp ((μ' - μ) * x)
  have e : Real.exp (μ' * x) = Real.exp (μ * x) * Real.exp ((μ' - μ) * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  nlinarith [Real.exp_pos (μ * x)]

omit [DecidableEq Λ] in
/-- **Pointwise bound**: for occupation times `ℓ ≥ 0` with `Σ ℓ = T > 0` and the covariance
bound `ℓᵀCℓ ≤ λ Σ ℓ²`, `e^{s² ℓᵀCℓ/2} ≤ Σ_x (e^{μ' ℓ_x} - e^{μ ℓ_x})/(T(μ'-μ))`,
`μ = s²λT/2 < μ'`. -/
lemma exp_covQ_le (M : Fin N → Λ → ℝ) {lam : ℝ}
    (hcov : ∀ ℓ : Fin N → ℝ, covQ M ℓ ≤ lam * ∑ i, ℓ i ^ 2) (ℓ : Fin N → ℝ)
    (hℓ : ∀ j, 0 ≤ ℓ j) {T : ℝ} (hT : ∑ j, ℓ j = T) (hT0 : 0 < T) (s : ℝ) {μ' : ℝ}
    (hμ : s ^ 2 * lam * T / 2 < μ') :
    Real.exp (s ^ 2 * covQ M ℓ / 2) ≤
      ∑ x, (Real.exp (μ' * ℓ x) - Real.exp (s ^ 2 * lam * T / 2 * ℓ x)) /
        (T * (μ' - s ^ 2 * lam * T / 2)) := by
  set μ := s ^ 2 * lam * T / 2 with hμdef
  have h1 : Real.exp (s ^ 2 * covQ M ℓ / 2) ≤ Real.exp (∑ x, (ℓ x / T) • (μ * ℓ x)) := by
    refine Real.exp_le_exp.mpr ?_
    have hc := hcov ℓ
    have e : ∑ x, (ℓ x / T) • (μ * ℓ x) = s ^ 2 / 2 * (lam * ∑ i, ℓ i ^ 2) := by
      simp only [smul_eq_mul, hμdef]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [e]
    have hs : 0 ≤ s ^ 2 / 2 := by positivity
    nlinarith
  have h2 : Real.exp (∑ x, (ℓ x / T) • (μ * ℓ x)) ≤ ∑ x, (ℓ x / T) • Real.exp (μ * ℓ x) :=
    convexOn_exp.map_sum_le (fun x _ => div_nonneg (hℓ x) hT0.le)
      (by rw [← Finset.sum_div, hT, div_self hT0.ne']) (fun _ _ => Set.mem_univ _)
  refine h1.trans (h2.trans (Finset.sum_le_sum fun x _ => ?_))
  have h3 := mul_exp_le_sub (hℓ x) hμ
  rw [smul_eq_mul]
  calc ℓ x / T * Real.exp (μ * ℓ x) = (ℓ x * Real.exp (μ * ℓ x)) / T := by ring
    _ ≤ ((Real.exp (μ' * ℓ x) - Real.exp (μ * ℓ x)) / (μ' - μ)) / T :=
        div_le_div_of_nonneg_right h3 hT0.le
    _ = (Real.exp (μ' * ℓ x) - Real.exp (μ * ℓ x)) / (T * (μ' - μ)) := by
        rw [div_div, mul_comm (μ' - μ)]

/-! ### Rank-one Trotter products -/

/-- Telescoping for noncommuting powers: `A^m - B^m = Σ_{i<m} A^i (A - B) B^{m-1-i}`. -/
lemma pow_sub_pow_eq_sum (A B : Mat) (m : ℕ) :
    A ^ m - B ^ m = ∑ i ∈ range m, A ^ i * (A - B) * B ^ (m - 1 - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one]
    have e : ∑ i ∈ range m, A ^ i * (A - B) * B ^ (m + 1 - 1 - i) =
        (∑ i ∈ range m, A ^ i * (A - B) * B ^ (m - 1 - i)) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [show m + 1 - 1 - i = (m - 1 - i) + 1 by omega, pow_succ, mul_assoc, mul_assoc,
        mul_assoc]
    rw [e, ← ih, pow_succ, pow_succ]
    noncomm_ring

/-- `Tr(E_x Y) = Y_{xx}` for the site projector `E_x = diag(e_x)`. -/
lemma trace_single_mul (x : Fin N) (Y : Mat) :
    trace (diagonal (Pi.single x 1) * Y) = Y x x := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma trace_pow_mul_single (A K : Mat) (x : Fin N) (i j : ℕ) :
    trace (A ^ i * (K * diagonal (Pi.single x 1)) * A ^ j) = (A ^ (j + i) * K) x x := by
  have key : ∀ Y : Mat, trace (Y * diagonal (Pi.single x 1)) = Y x x := fun Y => by
    rw [Matrix.trace_mul_comm, trace_single_mul]
  calc trace (A ^ i * (K * diagonal (Pi.single x 1)) * A ^ j)
      = trace (A ^ j * (A ^ i * (K * diagonal (Pi.single x 1)))) := Matrix.trace_mul_comm _ _
    _ = trace (A ^ j * A ^ i * K * diagonal (Pi.single x 1)) := by simp only [Matrix.mul_assoc]
    _ = trace (A ^ (j + i) * K * diagonal (Pi.single x 1)) := by rw [pow_add]
    _ = (A ^ (j + i) * K) x x := key _

lemma trace_mul_mono {P Q Q' : Mat} (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, Q i j ≤ Q' i j) :
    trace (P * Q) ≤ trace (P * Q') := by
  unfold Matrix.trace
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hQ l i) (hP i l)

/-- **One rank-one step**: for `K ≥ 0` entrywise and diagonal weights `0 ≤ φ ≤ φ'` that differ
only at `x` (`φ' x > 0`), `Tr (K diag φ')^m - Tr (K diag φ)^m ≤ m (φ'_x - φ_x)/φ'_x [(K diag φ')^m]_{xx}`. -/
theorem trace_rankOne_sub_le {K : Mat} (hK : ∀ i j, 0 ≤ K i j) {φ φ' : Fin N → ℝ}
    (hφ : ∀ j, 0 ≤ φ j) (hφφ : ∀ j, φ j ≤ φ' j) (x : Fin N) (hx : ∀ j, j ≠ x → φ' j = φ j)
    (hx0 : 0 < φ' x) {m : ℕ} (hm : 1 ≤ m) :
    trace ((K * diagonal φ') ^ m) - trace ((K * diagonal φ) ^ m) ≤
      m * ((φ' x - φ x) / φ' x) * ((K * diagonal φ') ^ m) x x := by
  set A := K * diagonal φ' with hA
  set B := K * diagonal φ with hB
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => by
    rw [hB, Matrix.mul_diagonal]; exact mul_nonneg (hK i j) (hφ j)
  have hBA : ∀ i j, B i j ≤ A i j := fun i j => by
    rw [hB, hA, Matrix.mul_diagonal, Matrix.mul_diagonal]
    exact mul_le_mul_of_nonneg_left (hφφ j) (hK i j)
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j => (hB0 i j).trans (hBA i j)
  set c := φ' x - φ x with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith [hφφ x]
  have hdiff : A - B = c • (K * diagonal (Pi.single x 1)) := by
    rw [hA, hB, ← Matrix.mul_sub, ← Matrix.mul_smul, diagonal_sub, ← diagonal_smul]
    congr 2
    funext j
    by_cases hj : j = x
    · subst hj; simp [hc]
    · simp [hj, hx j hj]
  have hE0 : ∀ i j, 0 ≤ (K * diagonal (Pi.single x 1) : Mat) i j := fun i j => by
    rw [Matrix.mul_diagonal]
    exact mul_nonneg (hK i j) (by simp only [Pi.single_apply]; split_ifs <;> norm_num)
  have hterm : ∀ i ∈ range m, trace (A ^ i * (A - B) * B ^ (m - 1 - i)) ≤
      c * (A ^ (m - 1) * K) x x := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have h1 : trace (A ^ i * (K * diagonal (Pi.single x 1)) * B ^ (m - 1 - i)) ≤
        trace (A ^ i * (K * diagonal (Pi.single x 1)) * A ^ (m - 1 - i)) :=
      trace_mul_mono (mul_apply_nonneg (pow_apply_nonneg hA0 i) hE0)
        (pow_apply_mono hB0 hBA _)
    refine h1.trans (le_of_eq ?_)
    rw [trace_pow_mul_single, show m - 1 - i + i = m - 1 by omega]
  have hAm : (A ^ m) x x = (A ^ (m - 1) * K) x x * φ' x := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, hA, ← Matrix.mul_assoc,
      Matrix.mul_diagonal]
  have hsum := pow_sub_pow_eq_sum A B m
  have htr : trace (A ^ m) - trace (B ^ m) ≤ m * (c * (A ^ (m - 1) * K) x x) := by
    rw [← Matrix.trace_sub, hsum, Matrix.trace_sum]
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine htr.trans (le_of_eq ?_)
  rw [hAm]
  field_simp

/-- Telescoping for products: `Π A' - Π A ≤ Σ_a (A'_a - A_a) Π_{b≠a} A'_b` for `0 ≤ A ≤ A'`. -/
lemma prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) {A A' : ι → ℝ}
    (h0 : ∀ a, 0 ≤ A a) (h1 : ∀ a, A a ≤ A' a) :
    ∏ a ∈ s, A' a - ∏ a ∈ s, A a ≤ ∑ a ∈ s, (A' a - A a) * ∏ b ∈ s.erase a, A' b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a₀ s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hA' : ∀ a, 0 ≤ A' a := fun a => (h0 a).trans (h1 a)
    have hP : ∏ a ∈ s, A a ≤ ∏ a ∈ s, A' a :=
      Finset.prod_le_prod₀ (fun a _ => h0 a) fun a _ => h1 a
    have e : ∑ a ∈ s, (A' a - A a) * ∏ b ∈ (insert a₀ s).erase a, A' b =
        A' a₀ * ∑ a ∈ s, (A' a - A a) * ∏ b ∈ s.erase a, A' b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha' => ?_
      have hne : a ≠ a₀ := fun h => ha (h ▸ ha')
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert
        (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [e]
    have hd : 0 ≤ ∏ a ∈ s, A' a - ∏ a ∈ s, A a := by linarith
    calc A' a₀ * ∏ a ∈ s, A' a - A a₀ * ∏ a ∈ s, A a
        = (A' a₀ - A a₀) * ∏ a ∈ s, A' a + A a₀ * (∏ a ∈ s, A' a - ∏ a ∈ s, A a) := by ring
      _ ≤ (A' a₀ - A a₀) * ∏ a ∈ s, A' a +
          A' a₀ * ∑ a ∈ s, (A' a - A a) * ∏ b ∈ s.erase a, A' b := by
        gcongr
        · exact hA' a₀
        · exact h1 a₀

/-- The rank-one slice matrix `X = e^{-τH₀} diag(e^{τ μ 1_x})`. -/
def rkX (H₀ : Mat) (τ μ : ℝ) (x : Fin N) : Mat :=
  sliceK H₀ τ * sliceD τ (fun j => -μ * (Pi.single x 1 : Fin N → ℝ) j)

lemma sliceD_rank_eq (τ μ : ℝ) (x : Fin N) :
    sliceD τ (fun j => -μ * (Pi.single x 1 : Fin N → ℝ) j) =
      diagonal fun j => Real.exp (τ * μ * (Pi.single x 1 : Fin N → ℝ) j) := by
  unfold sliceD; congr 1; funext j; congr 1; ring

lemma rkX_nonneg {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {τ : ℝ} (hτ : 0 ≤ τ) (μ : ℝ)
    (x : Fin N) (i j : Fin N) : 0 ≤ rkX H₀ τ μ x i j := by
  unfold rkX
  rw [sliceD_rank_eq, Matrix.mul_diagonal]
  exact mul_nonneg (sliceK_nonneg hH hτ i j) (Real.exp_pos _).le

/-- **Difference of rank-one Trotter products**: for `μ ≤ μ'` and `m ≥ 1`,
`trot(-μ' 1_x) - trot(-μ 1_x) ≤ (μ' - μ) Σ_a t_a [X_{a}^m]_{xx} Π_{b≠a} Tr X_b^m`,
`X_a = rkX H₀ (t_a/m) μ' x`. -/
theorem trot_rankOne_sub_le {nb : ℕ} {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) {m : ℕ} (hm : 1 ≤ m) (x : Fin N) {μ μ' : ℝ}
    (hμ : μ ≤ μ') :
    trot H₀ t m (fun j => -μ' * (Pi.single x 1 : Fin N → ℝ) j) -
        trot H₀ t m (fun j => -μ * (Pi.single x 1 : Fin N → ℝ) j) ≤
      (μ' - μ) * ∑ a, t a * ((rkX H₀ (t a / m) μ' x) ^ m) x x *
        ∏ b ∈ Finset.univ.erase a, trace ((rkX H₀ (t b / m) μ' x) ^ m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hτ : ∀ a, 0 ≤ t a / m := fun a => div_nonneg (ht a) hm0.le
  set A : Fin nb → ℝ := fun a => trace ((rkX H₀ (t a / m) μ x) ^ m) with hAdef
  set A' : Fin nb → ℝ := fun a => trace ((rkX H₀ (t a / m) μ' x) ^ m) with hA'def
  have hA0 : ∀ a, 0 ≤ A a := fun a =>
    trace_nonneg_of (pow_apply_nonneg (rkX_nonneg hH (hτ a) μ x) m)
  -- one boundary at a time
  have hstep : ∀ a, A' a - A a ≤ (μ' - μ) * (t a * ((rkX H₀ (t a / m) μ' x) ^ m) x x) := by
    intro a
    set τ := t a / m
    set φ : Fin N → ℝ := fun j => Real.exp (τ * μ * (Pi.single x 1 : Fin N → ℝ) j)
    set φ' : Fin N → ℝ := fun j => Real.exp (τ * μ' * (Pi.single x 1 : Fin N → ℝ) j)
    have hX : rkX H₀ τ μ x = sliceK H₀ τ * diagonal φ := by unfold rkX; rw [sliceD_rank_eq]
    have hX' : rkX H₀ τ μ' x = sliceK H₀ τ * diagonal φ' := by unfold rkX; rw [sliceD_rank_eq]
    have hφφ : ∀ j, φ j ≤ φ' j := fun j => by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 0 ≤ (Pi.single x 1 : Fin N → ℝ) j := by
        simp only [Pi.single_apply]; split_ifs <;> norm_num
      have := mul_le_mul_of_nonneg_left hμ (hτ a)
      nlinarith
    have hx : ∀ j, j ≠ x → φ' j = φ j := fun j hj => by simp [φ, φ', hj]
    have h := trace_rankOne_sub_le (sliceK_nonneg hH (hτ a)) (fun j => (Real.exp_pos _).le) hφφ x
      hx (Real.exp_pos _) hm
    simp only [hAdef, hA'def]
    rw [hX, hX']
    refine h.trans ?_
    rw [← hX']
    have hXxx : 0 ≤ ((rkX H₀ τ μ' x) ^ m) x x := pow_apply_nonneg (rkX_nonneg hH (hτ a) μ' x) m x x
    have hφ'x : φ' x = Real.exp (τ * μ') := by simp [φ']
    rw [show Real.exp (τ * μ * (Pi.single x 1 : Fin N → ℝ) x) = Real.exp (τ * μ) by simp, hφ'x]
    have hq : (Real.exp (τ * μ') - Real.exp (τ * μ)) / Real.exp (τ * μ') ≤ τ * (μ' - μ) := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      have h1 := Real.add_one_le_exp (-(τ * (μ' - μ)))
      have h2 : Real.exp (τ * μ) = Real.exp (τ * μ') * Real.exp (-(τ * (μ' - μ))) := by
        rw [← Real.exp_add]; ring_nf
      rw [h2]
      have hE := Real.exp_pos (τ * μ')
      nlinarith [mul_le_mul_of_nonneg_left h1 hE.le]
    have hmτ : (m : ℝ) * τ = t a := by simp only [τ]; field_simp
    calc (m : ℝ) * ((Real.exp (τ * μ') - Real.exp (τ * μ)) / Real.exp (τ * μ')) *
          ((rkX H₀ τ μ' x) ^ m) x x
        ≤ m * (τ * (μ' - μ)) * ((rkX H₀ τ μ' x) ^ m) x x := by gcongr
      _ = (μ' - μ) * (t a * ((rkX H₀ τ μ' x) ^ m) x x) := by rw [← hmτ]; ring
  have hle : ∀ a, A a ≤ A' a := fun a => by
    have := hstep a
    have h0 : 0 ≤ (μ' - μ) * (t a * ((rkX H₀ (t a / m) μ' x) ^ m) x x) :=
      mul_nonneg (by linarith) (mul_nonneg (ht a)
        (pow_apply_nonneg (rkX_nonneg hH (hτ a) μ' x) m x x))
    -- monotonicity directly
    refine trace_mono (pow_apply_mono (rkX_nonneg hH (hτ a) μ x) (fun i j => ?_) m)
    unfold rkX
    rw [sliceD_rank_eq, sliceD_rank_eq, Matrix.mul_diagonal, Matrix.mul_diagonal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sliceK_nonneg hH (hτ a) i j)
    have h1 : 0 ≤ (Pi.single x 1 : Fin N → ℝ) j := by
      simp only [Pi.single_apply]; split_ifs <;> norm_num
    have := mul_le_mul_of_nonneg_left hμ (hτ a)
    nlinarith
  have htrot : ∀ μ'' : ℝ, trot H₀ t m (fun j => -μ'' * (Pi.single x 1 : Fin N → ℝ) j) =
      ∏ a, trace ((rkX H₀ (t a / m) μ'' x) ^ m) := fun μ'' => rfl
  rw [htrot, htrot]
  refine (prod_sub_prod_le Finset.univ hA0 hle).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hP : 0 ≤ ∏ b ∈ Finset.univ.erase a, A' b :=
    Finset.prod_nonneg fun b _ => (hA0 b).trans (hle b)
  calc (A' a - A a) * ∏ b ∈ Finset.univ.erase a, A' b
      ≤ (μ' - μ) * (t a * ((rkX H₀ (t a / m) μ' x) ^ m) x x) * ∏ b ∈ Finset.univ.erase a, A' b :=
        mul_le_mul_of_nonneg_right (hstep a) hP
    _ = (μ' - μ) * (t a * ((rkX H₀ (t a / m) μ' x) ^ m) x x *
          ∏ b ∈ Finset.univ.erase a, trace ((rkX H₀ (t b / m) μ' x) ^ m)) := by ring

/-! ### The bound at a fixed number of slices -/

lemma sum_fkL_mul_single {nb : ℕ} (t : Fin nb → ℝ) (m : ℕ) (P : Fin nb → Fin (m + 1) → Fin N)
    (x : Fin N) (μ : ℝ) :
    -∑ j, fkL t m P j * (-μ * (Pi.single x 1 : Fin N → ℝ) j) = μ * fkL t m P x := by
  rw [Finset.sum_eq_single x]
  · simp [mul_comm]
  · intro b _ hb; simp [hb]
  · simp

/-- **The Feynman–Kac / Jensen bound at `m` slices.** With the covariance bound
`ℓᵀCℓ ≤ λ Σ ℓ²` and any `μ' > s²λT/2`:
`E_g trot(s M g) ≤ Σ_x Σ_a (t_a/T) [X_{a,x}^m]_{xx} Π_{b≠a} Tr X_{b,x}^m`. -/
theorem integral_trot_le {nb : ℕ} {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) (hT : 0 < ∑ a, t a) (M : Fin N → Λ → ℝ) {lam : ℝ}
    (hcov : ∀ ℓ : Fin N → ℝ, covQ M ℓ ≤ lam * ∑ i, ℓ i ^ 2) (s : ℝ) {μ' : ℝ}
    (hμ : s ^ 2 * lam * (∑ a, t a) / 2 < μ') {m : ℕ} (hm : 1 ≤ m) :
    ∫ g, trot H₀ t m (fun j => s * gaussPot M g j) ∂(stdGauss Λ) ≤
      ∑ x, ∑ a, t a / (∑ a, t a) * ((rkX H₀ (t a / m) μ' x) ^ m) x x *
        ∏ b ∈ Finset.univ.erase a, trace ((rkX H₀ (t b / m) μ' x) ^ m) := by
  set T := ∑ a, t a with hTdef
  set μ := s ^ 2 * lam * T / 2 with hμdef
  have hη : 0 < μ' - μ := by linarith
  rw [integral_trot_gauss]
  have h1 : ∀ P : Fin nb → Fin (m + 1) → Fin N,
      fkW H₀ t m P * Real.exp (s ^ 2 * covQ M (fkL t m P) / 2) ≤
        fkW H₀ t m P * ∑ x, (Real.exp (μ' * fkL t m P x) - Real.exp (μ * fkL t m P x)) /
          (T * (μ' - μ)) := fun P =>
    mul_le_mul_of_nonneg_left
      (exp_covQ_le M hcov _ (fkL_nonneg ht m P) (sum_fkL t hm P) hT s hμ)
      (fkW_nonneg hH ht m P)
  refine (Finset.sum_le_sum fun P _ => h1 P).trans ?_
  have e : ∑ P : Fin nb → Fin (m + 1) → Fin N, fkW H₀ t m P *
      ∑ x, (Real.exp (μ' * fkL t m P x) - Real.exp (μ * fkL t m P x)) / (T * (μ' - μ)) =
      ∑ x, (trot H₀ t m (fun j => -μ' * (Pi.single x 1 : Fin N → ℝ) j) -
        trot H₀ t m (fun j => -μ * (Pi.single x 1 : Fin N → ℝ) j)) / (T * (μ' - μ)) := by
    simp_rw [trot_eq_sum, sum_fkL_mul_single, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  rw [e]
  refine (Finset.sum_le_sum fun x _ =>
    div_le_div_of_nonneg_right (trot_rankOne_sub_le hH ht hm x (le_of_lt (by linarith)))
      (by positivity)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  field_simp

/-! ### Passing to the limit `m → ∞` -/

section Limit

open scoped Matrix.Norms.Operator

lemma abs_apply_le_opNorm (A : Mat) (i j : Fin N) : |A i j| ≤ ‖A‖ := by
  have h := linfty_opNorm_mulVec A (Pi.single j 1)
  have h1 : ‖(Pi.single j 1 : Fin N → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl]
  have h2 : |A i j| ≤ ‖A *ᵥ Pi.single j 1‖ := by
    have := norm_le_pi_norm (A *ᵥ Pi.single j 1) i
    rw [Matrix.mulVec_single_one] at this ⊢
    simpa [Real.norm_eq_abs] using this
  calc |A i j| ≤ ‖A *ᵥ Pi.single j 1‖ := h2
    _ ≤ ‖A‖ * ‖(Pi.single j 1 : Fin N → ℝ)‖ := h
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖A‖ := mul_one _

lemma abs_trace_sub_le_opNorm (A B : Mat) : |trace A - trace B| ≤ N * ‖A - B‖ := by
  rw [← Matrix.trace_sub, Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(A - B).diag i| ≤ ∑ _i : Fin N, ‖A - B‖ :=
        Finset.sum_le_sum fun i _ => abs_apply_le_opNorm (A - B) i i
    _ = N * ‖A - B‖ := by simp

lemma exp_smul_diagonal' (c : ℝ) (x : Fin N → ℝ) :
    exp (c • diagonal x) = diagonal (fun j => Real.exp (c * x j)) := by
  rw [← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext j
  simp only [Pi.exp_def, Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ]

/-- **Trotter**: `trot H₀ t m x → Π_a Tr e^{-t_a(H₀ + diag x)}`. -/
theorem tendsto_trot {nb : ℕ} (H₀ : Mat) (t : Fin nb → ℝ) (x : Fin N → ℝ) :
    Tendsto (fun m => trot H₀ t m x) atTop (𝓝 (thermalRe H₀ t x)) := by
  unfold trot thermalRe
  refine tendsto_finsetProd _ fun a _ => ?_
  have hlie := I5Compare.tendsto_lie_product ((-(t a)) • H₀) ((-(t a)) • diagonal x)
  rw [← smul_add] at hlie
  have h2 := hlie.const_mul (N : ℝ)
  rw [mul_zero] at h2
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) h2
  rw [Real.dist_eq]
  have e : sliceK H₀ (t a / m) * sliceD (t a / m) x =
      exp ((m : ℝ)⁻¹ • ((-(t a)) • H₀)) * exp ((m : ℝ)⁻¹ • ((-(t a)) • diagonal x)) := by
    unfold sliceK sliceD
    rw [smul_smul, smul_smul, exp_smul_diagonal']
    congr 2
    · ring
    · funext j; congr 1; ring
  rw [e]
  exact abs_trace_sub_le_opNorm _ _

end Limit

lemma trot_zero_eq {nb : ℕ} (H₀ : Mat) (t : Fin nb → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    trot H₀ t m 0 = freeProd H₀ t := by
  unfold trot freeProd sliceD sliceK
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [Pi.zero_apply, mul_zero, Real.exp_zero]
  rw [diagonal_one, mul_one, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 3
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  field_simp

lemma trot_nonneg {nb : ℕ} {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ}
    (ht : ∀ a, 0 ≤ t a) (m : ℕ) (x : Fin N → ℝ) : 0 ≤ trot H₀ t m x := by
  rw [trot_eq_sum]
  exact Finset.sum_nonneg fun P _ => mul_nonneg (fkW_nonneg hH ht m P) (Real.exp_pos _).le

/-- Domination of the Trotter approximants: `0 ≤ trot(x) ≤ F₀ e^{T Σ_j |x_j|}`. -/
lemma trot_le {nb : ℕ} {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ}
    (ht : ∀ a, 0 ≤ t a) {m : ℕ} (hm : 1 ≤ m) (x : Fin N → ℝ) :
    trot H₀ t m x ≤ freeProd H₀ t * Real.exp ((∑ a, t a) * ∑ j, |x j|) := by
  rw [← trot_zero_eq H₀ t hm, trot_eq_sum, trot_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (fkW_nonneg hH ht m P)
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, zero_add]
  rw [← sum_fkL t hm P, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := fkL_nonneg ht m P j
  have h2 : |x j| ≤ ∑ i, |x i| :=
    Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  nlinarith [neg_abs_le (x j)]

lemma continuous_trot {nb : ℕ} (H₀ : Mat) (t : Fin nb → ℝ) (m : ℕ) :
    Continuous (trot H₀ t m) := by
  have : trot H₀ t m = fun x => ∑ P : Fin nb → Fin (m + 1) → Fin N,
      fkW H₀ t m P * Real.exp (-∑ j, fkL t m P j * x j) := funext (trot_eq_sum H₀ t m)
  rw [this]
  fun_prop

omit [DecidableEq Λ] in
lemma continuous_smul_gaussPot (M : Fin N → Λ → ℝ) (s : ℝ) :
    Continuous fun g : Λ → ℝ => fun j => s * gaussPot M g j := by
  unfold gaussPot; fun_prop

lemma thermalRe_nonneg {nb : ℕ} {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ}
    (ht : ∀ a, 0 ≤ t a) (x : Fin N → ℝ) : 0 ≤ thermalRe H₀ t x :=
  ge_of_tendsto' (tendsto_trot H₀ t x) fun m => trot_nonneg hH ht m x

lemma thermalRe_le {nb : ℕ} {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) {t : Fin nb → ℝ}
    (ht : ∀ a, 0 ≤ t a) (x : Fin N → ℝ) :
    thermalRe H₀ t x ≤ freeProd H₀ t * Real.exp ((∑ a, t a) * ∑ j, |x j|) := by
  refine le_of_tendsto ((tendsto_trot H₀ t x).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun m => ?_)
  exact trot_le hH ht (Nat.le_add_left 1 m) x

lemma measurable_thermalRe {nb : ℕ} (H₀ : Mat) (t : Fin nb → ℝ) :
    Measurable (thermalRe H₀ t) :=
  measurable_of_tendsto_metrizable (fun m => (continuous_trot H₀ t m).measurable)
    (tendsto_pi_nhds.mpr fun x => tendsto_trot H₀ t x)

omit [DecidableEq Λ] in
lemma integrable_thermalRe_gauss {nb : ℕ} {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) (M : Fin N → Λ → ℝ) (s : ℝ) :
    Integrable (fun g => thermalRe H₀ t (fun j => s * gaussPot M g j)) (stdGauss Λ) := by
  refine (integrable_gaussMajorant (H₀ := H₀) M t |s|).mono'
    ((measurable_thermalRe H₀ t).comp (continuous_smul_gaussPot M s).measurable).aestronglyMeasurable
    (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (thermalRe_nonneg hH ht _)]
  refine (thermalRe_le hH ht _).trans ?_
  unfold gaussMajorant
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (freeProd_nonneg hH t ht)
  have hT0 : 0 ≤ ∑ a, t a := Finset.sum_nonneg fun a _ => ht a
  have h1 : ∑ j, |s * gaussPot M g j| ≤ |s| * ∑ l, colAbs M l * |g l| := by
    simp_rw [abs_mul]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_abs_gaussPot_le M g) (abs_nonneg _)
  calc (∑ a, t a) * ∑ j, |s * gaussPot M g j| ≤ (∑ a, t a) * (|s| * ∑ l, colAbs M l * |g l|) :=
        mul_le_mul_of_nonneg_left h1 hT0
    _ = (∑ a, t a) * |s| * ∑ l, colAbs M l * |g l| := by ring

/-- **The Feynman–Kac / Jensen bound for the Gaussian thermal product**: if the right-hand side
of `integral_trot_le` is eventually (in the number of slices) at most `B`, then
`E_g Π_a Tr e^{-t_a(H₀ + s diag(M g))} ≤ B`. -/
theorem integral_thermalRe_le {nb : ℕ} {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) (hT : 0 < ∑ a, t a) (M : Fin N → Λ → ℝ) {lam : ℝ}
    (hcov : ∀ ℓ : Fin N → ℝ, covQ M ℓ ≤ lam * ∑ i, ℓ i ^ 2) (s : ℝ) {μ' : ℝ}
    (hμ : s ^ 2 * lam * (∑ a, t a) / 2 < μ') {B : ℝ}
    (hB : ∀ᶠ m : ℕ in atTop, ∑ x, ∑ a, t a / (∑ a, t a) * ((rkX H₀ (t a / m) μ' x) ^ m) x x *
        ∏ b ∈ Finset.univ.erase a, trace ((rkX H₀ (t b / m) μ' x) ^ m) ≤ B) :
    ∫ g, thermalRe H₀ t (fun j => s * gaussPot M g j) ∂(stdGauss Λ) ≤ B := by
  have hlim : Tendsto (fun m => ∫ g, trot H₀ t (m + 1) (fun j => s * gaussPot M g j)
      ∂(stdGauss Λ)) atTop (𝓝 (∫ g, thermalRe H₀ t (fun j => s * gaussPot M g j)
        ∂(stdGauss Λ))) := by
    refine tendsto_integral_of_dominated_convergence (gaussMajorant H₀ M t |s|)
      (fun m => ((continuous_trot H₀ t (m + 1)).comp
        (continuous_smul_gaussPot M s)).aestronglyMeasurable)
      (integrable_gaussMajorant M t |s|) (fun m => Eventually.of_forall fun g => ?_)
      (Eventually.of_forall fun g =>
        (tendsto_trot H₀ t _).comp (tendsto_add_atTop_nat 1))
    rw [Real.norm_eq_abs, abs_of_nonneg (trot_nonneg hH ht _ _)]
    refine (trot_le hH ht (by omega) _).trans ?_
    unfold gaussMajorant
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (freeProd_nonneg hH t ht)
    have hT0 : 0 ≤ ∑ a, t a := hT.le
    have h1 : ∑ j, |s * gaussPot M g j| ≤ |s| * ∑ l, colAbs M l * |g l| := by
      simp_rw [abs_mul]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_abs_gaussPot_le M g) (abs_nonneg _)
    calc (∑ a, t a) * ∑ j, |s * gaussPot M g j| ≤ (∑ a, t a) * (|s| * ∑ l, colAbs M l * |g l|) :=
          mul_le_mul_of_nonneg_left h1 hT0
      _ = (∑ a, t a) * |s| * ∑ l, colAbs M l * |g l| := by ring
  refine le_of_tendsto hlim ?_
  rw [eventually_atTop] at hB ⊢
  obtain ⟨m₀, hm₀⟩ := hB
  refine ⟨m₀, fun m hm => ?_⟩
  refine (integral_trot_le hH ht hT M hcov s hμ (by omega)).trans ?_
  have := hm₀ (m + 1) (by omega)
  push_cast at this ⊢
  exact this

omit [DecidableEq Λ] in
/-- **Complex domination**: `|E_g 𝔷(v)| ≤ E_g Π_a Tr e^{-t_a(H₀ + Re(v) diag(M g))}`. -/
theorem norm_gaussZ_le {nb : ℕ} {H₀ : Mat} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    {t : Fin nb → ℝ} (ht : ∀ a, 0 ≤ t a) (M : Fin N → Λ → ℝ) (v : ℂ) :
    ‖gaussZ H₀ M t v‖ ≤ ∫ g, thermalRe H₀ t (fun j => v.re * gaussPot M g j) ∂(stdGauss Λ) := by
  unfold gaussZ
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) (integrable_thermalRe_gauss hH ht M v.re)
    (Eventually.of_forall fun g => ?_))
  · have h := norm_prod_trace_exp_coupling_le H₀ hH (gaussPot M g) v t ht
    refine h.trans (le_of_eq ?_)
    unfold thermalRe
    refine Finset.prod_congr rfl fun a _ => ?_
    congr 3
    rw [← diagonal_smul]
    congr 1

end

end MellinAveraging.I4

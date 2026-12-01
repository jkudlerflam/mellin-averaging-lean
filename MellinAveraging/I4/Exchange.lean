import Mathlib
import MellinAveraging.WhiteNoiseLimit.WordExpansion

/-!
# Input (I4), part 1: the Gaussian average of the thermal product as a power series

For a centred Gaussian potential `U = M g` (`g` standard Gaussian on a finite index set `Λ`)
let `Z(v) = E_g 𝔷(v; M g)`, `𝔷(v; V) = Π_a Tr e^{-t_a(H₀ + v diag V)}` (`thermalZ`).

* `gaussPot`, `gaussZ`: the Gaussian potential and `Z`.
* `norm_taylorCoeff_thermalZ_le`: `|𝔷_k(V)| ≤ (Σ_a t_a)^k/k! · Π_a Tr e^{-t_a H₀} · (Σ_j |V_j|)^k`
  (from the word expansion, input I2).
* `integrable_exp_sum_abs`: `g ↦ e^{Σ_l c_l |g_l|}` is integrable for the standard Gaussian.
* **`hasSum_gaussZ`**: `Z(v) = Σ_k v^k E_g 𝔷_k(M g)` for every complex `v` (exchange of the
  Gaussian expectation with the coupling series, by dominated convergence with the majorant
  `Π_a Tr e^{-t_a H₀} · e^{T|v| Σ_l c_l |g_l|}`), with absolutely summable terms.
* **`differentiable_gaussZ`**: `Z` is entire.
* **`taylorCoeff_gaussZ`**: `taylorCoeff Z k = E_g taylorCoeff (𝔷(·; M g)) k`.
* **`sum_taylorCoeff_gaussZ`**: the Taylor polynomial of `Z` of degree `m` is the Gaussian
  average of the site polynomial `sitePoly w m (M g)` with the word weights `w` of
  `thermalZ_word_expansion` (the `gauss_taylor` clause of input I4).
-/

open MeasureTheory ProbabilityTheory Finset Matrix NormedSpace Filter Topology
open MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag
open MellinAveraging.PrimeNoise (taylorCoeff)

namespace MellinAveraging.I4

noncomputable section

variable {N : ℕ} {Λ : Type*} [Fintype Λ]

/-- The Gaussian potential `U_i = Σ_l M(i,l) g_l`. -/
def gaussPot (M : Fin N → Λ → ℝ) (g : Λ → ℝ) : Fin N → ℝ := fun i => ∑ l, M i l * g l

/-- The Gaussian average of the thermal product, `Z(v) = E_g 𝔷(v; M g)`. -/
def gaussZ {n : ℕ} (H₀ : Matrix (Fin N) (Fin N) ℝ) (M : Fin N → Λ → ℝ) (t : Fin n → ℝ)
    (v : ℂ) : ℂ :=
  ∫ g, thermalZ H₀ (gaussPot M g) t v ∂(stdGauss Λ)

/-- The column sums `c_l = Σ_i |M(i,l)|`. -/
def colAbs (M : Fin N → Λ → ℝ) (l : Λ) : ℝ := ∑ i, |M i l|

omit [Fintype Λ] in
lemma colAbs_nonneg (M : Fin N → Λ → ℝ) (l : Λ) : 0 ≤ colAbs M l :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma sum_abs_gaussPot_le (M : Fin N → Λ → ℝ) (g : Λ → ℝ) :
    ∑ i, |gaussPot M g i| ≤ ∑ l, colAbs M l * |g l| := by
  unfold gaussPot colAbs
  calc ∑ i, |∑ l, M i l * g l| ≤ ∑ i, ∑ l, |M i l| * |g l| :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
    _ = ∑ l, (∑ i, |M i l|) * |g l| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]

lemma continuous_gaussPot (M : Fin N → Λ → ℝ) (i : Fin N) :
    Continuous fun g : Λ → ℝ => gaussPot M g i := by
  unfold gaussPot; fun_prop

/-! ### Gaussian exponential moments of `|g_l|` -/

lemma integrable_exp_abs_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  show Real.exp (c * |x|) ≤ Real.exp (c * x) + Real.exp (-c * x)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-c * x)]
  · rw [abs_of_nonpos hx, show c * -x = -c * x by ring]
    linarith [Real.exp_pos (c * x)]

/-- `g ↦ e^{Σ_l c_l |g_l|}` is integrable for the standard Gaussian vector. -/
theorem integrable_exp_sum_abs (c : Λ → ℝ) :
    Integrable (fun g : Λ → ℝ => Real.exp (∑ l, c l * |g l|)) (stdGauss Λ) := by
  have h := Integrable.fintype_prod (μ := fun _ : Λ => gaussianReal 0 1)
    (f := fun l (x : ℝ) => Real.exp (c l * |x|)) fun l => integrable_exp_abs_gaussianReal (c l)
  refine h.congr (Eventually.of_forall fun g => ?_)
  simp only
  rw [Real.exp_sum]

/-! ### The coefficient bound -/

variable {n : ℕ} {H₀ : Matrix (Fin N) (Fin N) ℝ}

/-- The free product `F₀ = Π_a Tr e^{-t_a H₀}`. -/
def freeProd (H₀ : Matrix (Fin N) (Fin N) ℝ) (t : Fin n → ℝ) : ℝ :=
  ∏ a, trace (exp ((-(t a)) • H₀))

/-- **Coefficient bound**: `|𝔷_k(V)| ≤ T^k/k! · F₀ · (Σ_j |V_j|)^k`. -/
theorem norm_taylorCoeff_thermalZ_le (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) (V : Fin N → ℝ) (k : ℕ) :
    ‖taylorCoeff (thermalZ H₀ V t) k‖ ≤
      (∑ a, t a) ^ k / k.factorial * freeProd H₀ t * (∑ j, |V j|) ^ k := by
  obtain ⟨w, hw1, hw2, -, -⟩ := thermalZ_word_expansion H₀ hH t ht
  rw [hw2 V k]
  have hS : ∀ x : Fin k → Fin N, ∏ r, |V (x r)| ≤ (∑ j, |V j|) ^ k := by
    intro x
    calc ∏ r, |V (x r)| ≤ ∏ _r : Fin k, ∑ j, |V j| :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ =>
            Finset.single_le_sum (f := fun j => |V j|) (fun _ _ => abs_nonneg _) (mem_univ _)
      _ = (∑ j, |V j|) ^ k := by simp
  calc ‖∑ x, (w k x : ℂ) * ∏ r, (V (x r) : ℂ)‖ ≤ ∑ x, |w k x| * ∏ r, |V (x r)| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
        simp [Complex.norm_real]
    _ ≤ ∑ x, |w k x| * (∑ j, |V j|) ^ k :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hS x) (abs_nonneg _)
    _ = (∑ x, |w k x|) * (∑ j, |V j|) ^ k := by rw [Finset.sum_mul]
    _ ≤ (∑ a, t a) ^ k / k.factorial * freeProd H₀ t * (∑ j, |V j|) ^ k :=
        mul_le_mul_of_nonneg_right (hw1 k) (by positivity)

lemma freeProd_nonneg (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) :
    0 ≤ freeProd H₀ t := by
  obtain ⟨w, hw1, -, -, -⟩ := thermalZ_word_expansion H₀ hH t ht
  have := hw1 0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at this
  exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) this

lemma continuous_taylorCoeff_gauss (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) (M : Fin N → Λ → ℝ) (k : ℕ) :
    Continuous fun g : Λ → ℝ => taylorCoeff (thermalZ H₀ (gaussPot M g) t) k := by
  obtain ⟨w, -, hw2, -, -⟩ := thermalZ_word_expansion H₀ hH t ht
  simp_rw [hw2 _ k]
  have hc := fun i => continuous_gaussPot M i
  refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun r _ => Complex.continuous_ofReal.comp (hc (x r))

/-! ### Dominated convergence -/

/-- The majorant `F₀ e^{T|v| Σ_l c_l |g_l|}`. -/
def gaussMajorant (H₀ : Matrix (Fin N) (Fin N) ℝ) (M : Fin N → Λ → ℝ) (t : Fin n → ℝ) (r : ℝ)
    (g : Λ → ℝ) : ℝ :=
  freeProd H₀ t * Real.exp ((∑ a, t a) * r * ∑ l, colAbs M l * |g l|)

lemma integrable_gaussMajorant (M : Fin N → Λ → ℝ) (t : Fin n → ℝ) (r : ℝ) :
    Integrable (gaussMajorant H₀ M t r) (stdGauss Λ) := by
  unfold gaussMajorant
  refine Integrable.const_mul ?_ _
  have := integrable_exp_sum_abs (Λ := Λ) fun l => (∑ a, t a) * r * colAbs M l
  refine this.congr (Eventually.of_forall fun g => ?_)
  simp only [Finset.mul_sum, mul_assoc]

/-- The `k`-th term bound: `‖𝔷_k(Mg) v^k‖ ≤ F₀ (T|v| S(g))^k/k!`. -/
lemma norm_term_le (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a)
    (M : Fin N → Λ → ℝ) (v : ℂ) (k : ℕ) (g : Λ → ℝ) :
    ‖taylorCoeff (thermalZ H₀ (gaussPot M g) t) k * v ^ k‖ ≤
      freeProd H₀ t * (((∑ a, t a) * ‖v‖ * ∑ l, colAbs M l * |g l|) ^ k / k.factorial) := by
  have hT : 0 ≤ ∑ a, t a := Finset.sum_nonneg fun a _ => ht a
  have hF := freeProd_nonneg hH t ht
  rw [norm_mul, norm_pow]
  have h1 := norm_taylorCoeff_thermalZ_le hH t ht (gaussPot M g) k
  have h2 := sum_abs_gaussPot_le M g
  have h3 : (∑ j, |gaussPot M g j|) ^ k ≤ (∑ l, colAbs M l * |g l|) ^ k :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h2 k
  calc ‖taylorCoeff (thermalZ H₀ (gaussPot M g) t) k‖ * ‖v‖ ^ k
      ≤ ((∑ a, t a) ^ k / k.factorial * freeProd H₀ t * (∑ l, colAbs M l * |g l|) ^ k) *
          ‖v‖ ^ k := by
        refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = freeProd H₀ t * (((∑ a, t a) * ‖v‖ * ∑ l, colAbs M l * |g l|) ^ k / k.factorial) := by
        rw [mul_pow, mul_pow]; ring

lemma sum_norm_term_le (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a)
    (M : Fin N → Λ → ℝ) (v : ℂ) (K : ℕ) (g : Λ → ℝ) :
    ∑ k ∈ range K, ‖taylorCoeff (thermalZ H₀ (gaussPot M g) t) k * v ^ k‖ ≤
      gaussMajorant H₀ M t ‖v‖ g := by
  have hT : 0 ≤ ∑ a, t a := Finset.sum_nonneg fun a _ => ht a
  have hF := freeProd_nonneg hH t ht
  have hx : 0 ≤ (∑ a, t a) * ‖v‖ * ∑ l, colAbs M l * |g l| :=
    mul_nonneg (mul_nonneg hT (norm_nonneg _))
      (Finset.sum_nonneg fun l _ => mul_nonneg (colAbs_nonneg M l) (abs_nonneg _))
  calc ∑ k ∈ range K, ‖taylorCoeff (thermalZ H₀ (gaussPot M g) t) k * v ^ k‖
      ≤ ∑ k ∈ range K, freeProd H₀ t *
          (((∑ a, t a) * ‖v‖ * ∑ l, colAbs M l * |g l|) ^ k / k.factorial) :=
        Finset.sum_le_sum fun k _ => norm_term_le hH t ht M v k g
    _ = freeProd H₀ t * ∑ k ∈ range K,
          ((∑ a, t a) * ‖v‖ * ∑ l, colAbs M l * |g l|) ^ k / k.factorial :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ gaussMajorant H₀ M t ‖v‖ g :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx K) hF

/-- **Exchange of the Gaussian expectation and the coupling series**: for every complex `v`,
`Z(v) = Σ_k v^k E_g 𝔷_k(M g)`, and the terms are absolutely summable. -/
theorem hasSum_gaussZ (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a)
    (M : Fin N → Λ → ℝ) (v : ℂ) :
    Summable (fun k => ‖(∫ g, taylorCoeff (thermalZ H₀ (gaussPot M g) t) k ∂(stdGauss Λ)) *
        v ^ k‖) ∧
    HasSum (fun k => (∫ g, taylorCoeff (thermalZ H₀ (gaussPot M g) t) k ∂(stdGauss Λ)) * v ^ k)
      (gaussZ H₀ M t v) := by
  set f : ℕ → (Λ → ℝ) → ℂ := fun k g => taylorCoeff (thermalZ H₀ (gaussPot M g) t) k * v ^ k
    with hf
  set B := gaussMajorant H₀ M t ‖v‖ with hB
  have hBi : Integrable B (stdGauss Λ) := integrable_gaussMajorant M t ‖v‖
  have hcont : ∀ k, Continuous (f k) := fun k =>
    (continuous_taylorCoeff_gauss hH t ht M k).mul continuous_const
  have hfB : ∀ k g, ‖f k g‖ ≤ B g := fun k g => by
    have := sum_norm_term_le hH t ht M v (k + 1) g
    rw [Finset.sum_range_succ] at this
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)) this
  have hfi : ∀ k, Integrable (f k) (stdGauss Λ) := fun k =>
    hBi.mono' (hcont k).aestronglyMeasurable (Eventually.of_forall (hfB k))
  have hint : ∀ k, ∫ g, f k g ∂(stdGauss Λ) =
      (∫ g, taylorCoeff (thermalZ H₀ (gaussPot M g) t) k ∂(stdGauss Λ)) * v ^ k := fun k => by
    simp only [hf]; rw [integral_mul_const]
  -- summability of the norms of the integrals
  have hsum : Summable fun k => ‖∫ g, f k g ∂(stdGauss Λ)‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => norm_integral_le_integral_norm _) ?_
    refine summable_of_sum_range_le (c := ∫ g, B g ∂(stdGauss Λ))
      (fun k => integral_nonneg fun _ => norm_nonneg _) fun K => ?_
    rw [← integral_finsetSum _ fun k _ => (hfi k).norm]
    exact integral_mono (integrable_finsetSum _ fun k _ => (hfi k).norm) hBi
      fun g => sum_norm_term_le hH t ht M v K g
  refine ⟨by simpa [hint] using hsum, ?_⟩
  simp_rw [← hint]
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  have hlim : Tendsto (fun K => ∫ g, ∑ k ∈ range K, f k g ∂(stdGauss Λ)) atTop
      (𝓝 (gaussZ H₀ M t v)) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun K => (continuous_finsetSum _ fun k _ => hcont k).aestronglyMeasurable) hBi
      (fun K => Eventually.of_forall fun g =>
        (norm_sum_le _ _).trans (sum_norm_term_le hH t ht M v K g))
      (Eventually.of_forall fun g => ?_)
    obtain ⟨w, -, hw2, hw3, -⟩ := thermalZ_word_expansion H₀ hH t ht
    have h := (hw3 (gaussPot M g) v).tendsto_sum_nat
    simp only [hf, hw2]
    exact h
  refine hlim.congr fun K => ?_
  exact integral_finsetSum _ fun k _ => hfi k

/-- **`Z` is entire.** -/
theorem differentiable_gaussZ (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) (M : Fin N → Λ → ℝ) : Differentiable ℂ (gaussZ H₀ M t) := by
  set a : ℕ → ℂ := fun k => ∫ g, taylorCoeff (thermalZ H₀ (gaussPot M g) t) k ∂(stdGauss Λ)
  intro z
  set R : ℝ := ‖z‖ + 1
  have hsR := (hasSum_gaussZ hH t ht M (R : ℂ)).1
  have hU : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' k, a k * w ^ k) (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsR (fun k => ?_) hU fun k w hw => ?_
    · exact (differentiable_const _ |>.mul (differentiable_pow k)).differentiableOn
    · rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have hR0 : 0 ≤ R := by positivity
      have : ‖w‖ ≤ ‖(R : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hR0]
        exact (mem_ball_zero_iff.mp hw).le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) this k) (norm_nonneg _)
  have heq : Set.EqOn (gaussZ H₀ M t) (fun w : ℂ => ∑' k, a k * w ^ k) (Metric.ball 0 R) :=
    fun w _ => ((hasSum_gaussZ hH t ht M w).2.tsum_eq).symm
  have hz : z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; linarith
  exact ((hd.congr heq).differentiableAt (hU.mem_nhds hz))

/-- **The Taylor coefficients of `Z` are the Gaussian averages of the `𝔷_k`.** -/
theorem taylorCoeff_gaussZ (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) (M : Fin N → Λ → ℝ) (k : ℕ) :
    taylorCoeff (gaussZ H₀ M t) k =
      ∫ g, taylorCoeff (thermalZ H₀ (gaussPot M g) t) k ∂(stdGauss Λ) :=
  taylorCoeff_eq_of_hasSum (differentiable_gaussZ hH t ht M) _
    (fun z => (hasSum_gaussZ hH t ht M z).2) k

/-- **The `gauss_taylor` clause of I4**: with the word weights `w` of
`thermalZ_word_expansion`, the Taylor polynomial of `Z` of degree `m` is the Gaussian average of
the site polynomial `sitePoly w m (M g)`. -/
theorem sum_taylorCoeff_gaussZ (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) (M : Fin N → Λ → ℝ) :
    ∃ w : (k : ℕ) → (Fin k → Fin N) → ℝ,
      (∀ k, ∑ x, |w k x| ≤ (∑ a, t a) ^ k / k.factorial * freeProd H₀ t) ∧
      (∀ V k, taylorCoeff (thermalZ H₀ V t) k = ∑ x, (w k x : ℂ) * ∏ r, (V (x r) : ℂ)) ∧
      ∀ m, ∑ k ∈ range (m + 1), taylorCoeff (gaussZ H₀ M t) k =
        ((∫ g, sitePoly w m (gaussPot M g) ∂(stdGauss Λ) : ℝ) : ℂ) := by
  obtain ⟨w, hw1, hw2, -, hw4⟩ := thermalZ_word_expansion H₀ hH t ht
  refine ⟨w, hw1, hw2, fun m => ?_⟩
  simp_rw [taylorCoeff_gaussZ hH t ht M]
  have hcont : ∀ k, Continuous fun g : Λ → ℝ => taylorCoeff (thermalZ H₀ (gaussPot M g) t) k :=
    continuous_taylorCoeff_gauss hH t ht M
  have hint : ∀ k, Integrable (fun g : Λ → ℝ => taylorCoeff (thermalZ H₀ (gaussPot M g) t) k)
      (stdGauss Λ) := fun k => by
    have h := (integrable_gaussMajorant (H₀ := H₀) M t 1).mono' (hcont k).aestronglyMeasurable
      (Eventually.of_forall fun g => by
        have := sum_norm_term_le hH t ht M 1 (k + 1) g
        rw [Finset.sum_range_succ] at this
        have h2 := le_trans (le_add_of_nonneg_left
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)) this
        simpa using h2)
    exact h
  rw [← integral_finsetSum _ fun k _ => hint k, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  exact hw4 (gaussPot M g) m

end

end MellinAveraging.I4

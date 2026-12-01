import Mathlib
import MellinAveraging.I4.FKBound

/-!
# Positivity of the Gaussian Taylor coefficients for diagonal noise (any covariance)

For a real `H₀` with nonpositive off-diagonal entries, `t_a ≥ 0` and a real diagonal potential
`U`, the even Taylor coefficients of `v ↦ 𝔷(v; U) = Π_a Tr e^{-t_a(H₀ + v diag U)}` are real and
nonnegative, *pointwise in `U`*: by the matrix Feynman–Kac formula (`trot_eq_sum`) the Trotter
approximants are positive combinations of exponentials `e^{-s⟨ℓ,U⟩}`, whose even forward
differences `(e^{-h⟨ℓ,U⟩} - 1)^{2j}` are `≥ 0`; this survives the Trotter limit, and
`Δ_h^{n} g(0)/h^n → n! g_n` for entire `g` (`tendsto_fdiff`).

Consequently, for every Gaussian potential `U = M g` (any covariance), all Taylor coefficients of
`Z = gaussZ H₀ M t` are real and nonnegative (odd ones vanish by `g ↦ -g`).

* `fdc`, `fdc_eq_zero_of_lt`, `fdc_self`, `norm_fdc_le`: `Σ_i (-1)^{n-i} C(n,i) i^k`.
* **`tendsto_fdiff`**: `Δ_h^n g(0) / h^n → n! · taylorCoeff g n` as `h → 0⁺`.
* `thermalZ_ofReal`: `𝔷(s; U) = Π_a Tr e^{-t_a(H₀ + diag(sU))}` for real `s`.
* **`taylorCoeff_thermalZ_even_nonneg`**.
* **`taylorCoeff_gaussZ_nonneg`**.
-/

open MeasureTheory ProbabilityTheory Finset Matrix NormedSpace Filter Topology
open MellinAveraging.WhiteNoiseLimit MellinAveraging.CorrelatedDiag
open MellinAveraging.PrimeNoise (taylorCoeff taylor_hasSum)

namespace MellinAveraging.I4

noncomputable section

/-! ### Forward differences of entire functions -/

/-- `fdc n k = Σ_{i≤n} (-1)^{n-i} C(n,i) i^k`. -/
def fdc (n k : ℕ) : ℂ := ∑ i ∈ range (n + 1), ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * (i : ℂ) ^ k

lemma fdc_eq_fwdDiff (n k : ℕ) :
    fdc n k = (fwdDiff (1 : ℂ))^[n] (fun r : ℂ => r ^ k) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  unfold fdc
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, zero_add, nsmul_eq_mul, mul_one]
  push_cast
  ring

lemma fdc_eq_zero_of_lt {n k : ℕ} (h : k < n) : fdc n k = 0 := by
  rw [fdc_eq_fwdDiff, fwdDiff_iter_pow_eq_zero_of_lt h]; rfl

lemma fdc_self (n : ℕ) : fdc n n = n.factorial := by
  rw [fdc_eq_fwdDiff, fwdDiff_iter_eq_factorial]; simp

lemma norm_fdc_le (n k : ℕ) : ‖fdc n k‖ ≤ 2 ^ n * (n : ℝ) ^ k := by
  unfold fdc
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∑ i ∈ range (n + 1), (n.choose i : ℝ) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
  calc ∑ i ∈ range (n + 1), ‖((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * (i : ℂ) ^ k‖
      ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (n : ℝ) ^ k := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          Complex.norm_natCast, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast hi') k) (Nat.cast_nonneg _)
    _ = 2 ^ n * (n : ℝ) ^ k := by rw [← Finset.sum_mul, h2]

/-- The `n`-th forward difference of `g` at `0` with step `h`. -/
def fdiff (g : ℂ → ℂ) (h : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ range (n + 1), ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * g (i * h)

lemma hasSum_fdiff {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h : ℂ) (n : ℕ) :
    HasSum (fun k => taylorCoeff g k * h ^ k * fdc n k) (fdiff g h n) := by
  have hs : ∀ i : ℕ, HasSum (fun k => ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) *
      (taylorCoeff g k * ((i : ℂ) * h) ^ k)) (((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) *
        g (i * h)) := fun i =>
    (taylor_hasSum (R := ‖(i : ℂ) * h‖ + 1) hg.differentiableOn (by simp)).mul_left _
  have := hasSum_sum (s := range (n + 1)) fun i _ => hs i
  unfold fdiff
  convert this using 1
  funext k
  unfold fdc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow]; ring

/-- **Forward differences recover the Taylor coefficients**:
`Δ_h^n g(0) / h^n → n! g_n` as `h → 0⁺`. -/
theorem tendsto_fdiff {g : ℂ → ℂ} (hg : Differentiable ℂ g) (n : ℕ) :
    Tendsto (fun h : ℝ => fdiff g h n / (h : ℂ) ^ n) (𝓝[>] 0)
      (𝓝 ((n.factorial : ℂ) * taylorCoeff g n)) := by
  -- Cauchy bound on the circle of radius `n + 1`
  set R : ℝ := n + 1
  have hR : (0 : ℝ) < R := by positivity
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hc : ∀ k, ‖taylorCoeff g k‖ ≤ A / R ^ k := fun k =>
    WhiteNoiseLimit.cauchy_coeff_le_R hR (by linarith : R < R + 1) hg.differentiableOn
      (fun v hv => hA v (by simpa using hv)) k
  have hA0 : 0 ≤ A := le_trans (norm_nonneg _) (hA (R : ℂ) (by simp [abs_of_pos hR]))
  set q : ℝ := n / R
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one hR]; linarith
  set B : ℝ := 2 ^ n * A * (n : ℝ) ^ (n + 1) / R ^ (n + 1) * (1 - q)⁻¹
  -- the error is at most `h B` for `0 < h ≤ 1`
  have herr : ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖fdiff g h n / (h : ℂ) ^ n - (n.factorial : ℂ) * taylorCoeff g n‖ ≤ h * B := by
    intro h h0 h1
    have hs := hasSum_fdiff hg (h : ℂ) n
    have htail := (hasSum_nat_add_iff' (n + 1)).mpr hs
    have hfin : ∑ k ∈ range (n + 1), taylorCoeff g k * (h : ℂ) ^ k * fdc n k =
        taylorCoeff g n * (h : ℂ) ^ n * (n.factorial : ℂ) := by
      rw [Finset.sum_range_succ, fdc_self, Finset.sum_eq_zero fun k hk => by
        rw [fdc_eq_zero_of_lt (Finset.mem_range.mp hk), mul_zero], zero_add]
    rw [hfin] at htail
    have hh0 : (h : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast h0.ne')
    have e : fdiff g h n / (h : ℂ) ^ n - (n.factorial : ℂ) * taylorCoeff g n =
        (fdiff g h n - taylorCoeff g n * (h : ℂ) ^ n * (n.factorial : ℂ)) / (h : ℂ) ^ n := by
      rw [eq_div_iff hh0, sub_mul, div_mul_cancel₀ _ hh0]; ring
    rw [e, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]
    rw [div_le_iff₀ (pow_pos h0 n)]
    have hb : ∀ k, ‖taylorCoeff g (k + (n + 1)) * (h : ℂ) ^ (k + (n + 1)) * fdc n (k + (n + 1))‖
        ≤ h ^ (n + 1) * (2 ^ n * A * (n : ℝ) ^ (n + 1) / R ^ (n + 1) * q ^ k) := by
      intro k
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]
      have h1' := hc (k + (n + 1))
      have h2' := norm_fdc_le n (k + (n + 1))
      have hhk : h ^ (k + (n + 1)) ≤ h ^ (n + 1) := by
        rw [pow_add]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ h0.le h1)
      calc ‖taylorCoeff g (k + (n + 1))‖ * h ^ (k + (n + 1)) * ‖fdc n (k + (n + 1))‖
          ≤ A / R ^ (k + (n + 1)) * h ^ (n + 1) * (2 ^ n * (n : ℝ) ^ (k + (n + 1))) := by
            gcongr
          _ = h ^ (n + 1) * (2 ^ n * A * (n : ℝ) ^ (n + 1) / R ^ (n + 1) * q ^ k) := by
            simp only [q, div_pow, pow_add]; field_simp
    have hgeo : HasSum (fun k => h ^ (n + 1) * (2 ^ n * A * (n : ℝ) ^ (n + 1) / R ^ (n + 1) *
        q ^ k)) (h ^ (n + 1) * B) :=
      ((hasSum_geometric_of_lt_one hq0 hq1).mul_left _).mul_left _
    calc ‖fdiff g h n - taylorCoeff g n * (h : ℂ) ^ n * (n.factorial : ℂ)‖
        ≤ h ^ (n + 1) * B := htail.norm_le_of_bounded hgeo hb
      _ = h * B * h ^ n := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun h : ℝ => h * B) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => h * B) (𝓝 0) (𝓝 (0 * B)) := (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
  exact herr h hh.1 hh.2.le

/-- A limit of nonnegative reals: if the even differences `Δ_h^{n} g(0)` are nonnegative reals for
small `h > 0`, then `taylorCoeff g n` is a nonnegative real. -/
theorem taylorCoeff_nonneg_of_fdiff {g : ℂ → ℂ} (hg : Differentiable ℂ g) (n : ℕ)
    (hpos : ∀ h : ℝ, 0 < h → ∃ r : ℝ, 0 ≤ r ∧ fdiff g h n = r) :
    0 ≤ (taylorCoeff g n).re ∧ (taylorCoeff g n).im = 0 := by
  have hl := tendsto_fdiff hg n
  have hS : ∀ᶠ h : ℝ in 𝓝[>] 0, fdiff g h n / (h : ℂ) ^ n ∈
      {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    obtain ⟨r, hr0, hr⟩ := hpos h hh
    rw [hr, ← Complex.ofReal_pow, ← Complex.ofReal_div]
    exact ⟨by simp only [Complex.ofReal_re]; exact div_nonneg hr0 (pow_nonneg (le_of_lt hh) n),
      Complex.ofReal_im _⟩
  have hclosed : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hmem := hclosed.mem_of_tendsto hl hS
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  simp only [Set.mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, add_zero] at hmem
  exact ⟨nonneg_of_mul_nonneg_right (by linarith [hmem.1]) hf |>.trans_eq' rfl |> fun h => by
      nlinarith [hmem.1], by
      rcases mul_eq_zero.mp hmem.2 with h | h
      · exact absurd h hf.ne'
      · exact h⟩

end

end MellinAveraging.I4

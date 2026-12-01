import Mathlib
import MellinAveraging.WhiteNoiseLimit.ComplexCoupling
import MellinAveraging.WhiteNoiseLimit.Route

/-!
# Word expansion of the thermal coefficients (input I2)

The `v^k` coefficient of `𝔷(v) = Π_a Tr e^{-t_a(H₀ + vV)}` is a homogeneous polynomial of
degree `k` in the site potentials `V_j`, with weights that do not depend on `V`. After the
shift `-t H₀ = -tc + X` with `X = t(c - H₀) ≥ 0` entrywise, the weights are sums over words in
`X` and the site projectors `E_j`; they are nonnegative up to the sign `(-t)^k`, and their
`ℓ¹` norm is computed exactly: `Σ_x |w_k(x)| = t^k/k! · Tr e^{-tH₀}` for one trace, and
`(Σ_a t_a)^k/k! · Π_a Tr e^{-t_a H₀}` for the product.

The coefficients are identified with `PrimeNoise.taylorCoeff` without computing iterated
derivatives: the word expansion is proved as a power-series identity `f(z) = Σ_k w_k z^k`
(a `HasSum` for every complex `z`), and the coefficients of a power series converging on all
of `ℂ` are unique.

Words that put a site slot on a far set `Y` of sites are tracked separately (for the edge
localization I3): `IsSitePoly` carries a second bound for their `ℓ¹` weight, which is closed under
the products over boundaries; `FarWords.lean` bounds it by the Dirichlet decoupling
`Tr e^{-tH₀} - Tr_{Yᶜ} e^{-tH₀|_{Yᶜ}}` of the free operator.

## Main statements

* `pow_add_smul_eq`, `wordSum_diagonal`: the binomial word identity
  `(X + vY)^n = Σ_k v^k W_{n,k}` and its site refinement for `Y = diag(y)`.
* `taylorCoeff_eq_of_hasSum`: uniqueness of power-series coefficients.
* `taylorCoeff_mul`: Leibniz rule for `taylorCoeff`.
* `IsSitePoly` and its closure under sums and products.
* **`isSitePoly_taylorCoeff_thermalZ`**: the `k`-th Taylor coefficient of `thermalZ H₀ V t`
  is a site polynomial of degree `k` in `V` with `ℓ¹` weight `≤ (Σ_a t_a)^k/k! · Π_a Tr e^{-t_a H₀}`.
-/

open Matrix NormedSpace Finset Filter Topology

namespace MellinAveraging.WhiteNoiseLimit

variable {N : ℕ}

/-! ### Words in `X` and the site projectors -/

section Words

variable {R : Type*} [CommRing R]

/-- The site projector `E_j = diag(e_j)`. -/
def siteProj (j : Fin N) : Matrix (Fin N) (Fin N) R := diagonal (Pi.single j 1)

lemma diagonal_eq_sum_siteProj (y : Fin N → R) :
    diagonal y = ∑ j, y j • (siteProj j : Matrix (Fin N) (Fin N) R) := by
  ext a b
  simp only [siteProj, Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp [Pi.single_apply]
  · simp [hab]

/-- The sum of all words with `k` letters `Y` and `n - k` letters `X`. -/
def wordSum (X Y : Matrix (Fin N) (Fin N) R) : ℕ → ℕ → Matrix (Fin N) (Fin N) R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => X * wordSum X Y n 0
  | n + 1, k + 1 => X * wordSum X Y n (k + 1) + Y * wordSum X Y n k

lemma wordSum_eq_zero (X Y : Matrix (Fin N) (Fin N) R) :
    ∀ n k, n < k → wordSum X Y n k = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [wordSum, wordSum_eq_zero X Y n (k + 1) (by omega), wordSum_eq_zero X Y n k (by omega)]
    simp

/-- **The binomial word identity** `(X + vY)^n = Σ_{k<M} v^k W_{n,k}` for any `M > n`. -/
theorem pow_add_smul_eq (X Y : Matrix (Fin N) (Fin N) R) (v : R) :
    ∀ n M, n < M → (X + v • Y) ^ n = ∑ k ∈ range M, v ^ k • wordSum X Y n k
  | 0, M + 1, _ => by
    rw [sum_range_succ']
    simp [wordSum]
  | n + 1, M + 1, h => by
    have ih1 := pow_add_smul_eq X Y v n (M + 1) (by omega)
    have ih2 := pow_add_smul_eq X Y v n M (by omega)
    have e1 : X * (X + v • Y) ^ n = X * ∑ k ∈ range (M + 1), v ^ k • wordSum X Y n k := by
      rw [ih1]
    have e2 : Y * (X + v • Y) ^ n = Y * ∑ k ∈ range M, v ^ k • wordSum X Y n k := by rw [ih2]
    rw [pow_succ', add_mul, smul_mul_assoc, e1, e2]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.smul_sum,
      sum_range_succ' (fun k => X * (v ^ k • wordSum X Y n k)) M,
      sum_range_succ' (fun k => v ^ k • wordSum X Y (n + 1) k) M]
    have hc : ∀ k : ℕ, v * v ^ k = v ^ k * v := fun k => mul_comm _ _
    simp only [wordSum, pow_zero, one_smul, smul_add, Finset.sum_add_distrib, mul_smul_comm,
      smul_smul, pow_succ, hc]
    abel

/-- Words with the site slots resolved: `W_{n,k}(x)`, the sum of words with `n - k` letters `X`
and `k` site projectors `E_{x_0}, …, E_{x_{k-1}}` in this order. -/
def wordMat (X : Matrix (Fin N) (Fin N) R) : (n k : ℕ) → (Fin k → Fin N) → Matrix (Fin N) (Fin N) R
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | n + 1, 0, x => X * wordMat X n 0 x
  | n + 1, k + 1, x => X * wordMat X n (k + 1) x + siteProj (x 0) * wordMat X n k (Fin.tail x)

lemma sum_fin_succ_fun {M : Type*} [AddCommMonoid M] {k : ℕ} (f : (Fin (k + 1) → Fin N) → M) :
    ∑ x, f x = ∑ j, ∑ x' : Fin k → Fin N, f (Fin.cons j x') := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Fin N).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Site refinement**: `W_{n,k}` for `Y = diag(y)` is `Σ_x (Π_r y_{x_r}) W_{n,k}(x)`. -/
theorem wordSum_diagonal (X : Matrix (Fin N) (Fin N) R) (y : Fin N → R) :
    ∀ n k, wordSum X (diagonal y) n k = ∑ x : Fin k → Fin N, (∏ r, y (x r)) • wordMat X n k x
  | 0, 0 => by simp [wordSum, wordMat]
  | 0, _ + 1 => by simp [wordSum, wordMat]
  | n + 1, 0 => by
    rw [wordSum, wordSum_diagonal X y n 0]
    simp [wordMat]
  | n + 1, k + 1 => by
    rw [wordSum, wordSum_diagonal X y n (k + 1), wordSum_diagonal X y n k]
    simp only [wordMat, smul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_smul_comm]
    congr 1
    rw [sum_fin_succ_fun, diagonal_eq_sum_siteProj]
    simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.tail_cons, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [mul_comm]

lemma wordMat_eq_zero (X : Matrix (Fin N) (Fin N) R) :
    ∀ n k (x : Fin k → Fin N), n < k → wordMat X n k x = 0
  | 0, 0, _, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _, _ => rfl
  | n + 1, 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, x, h => by
    rw [wordMat, wordMat_eq_zero X n (k + 1) x (by omega),
      wordMat_eq_zero X n k (Fin.tail x) (by omega)]
    simp

lemma siteProj_map {S : Type*} [CommRing S] (f : R →+* S) (j : Fin N) :
    (siteProj j : Matrix (Fin N) (Fin N) R).map f = siteProj j := by
  ext a b
  simp only [siteProj, Matrix.map_apply, diagonal_apply]
  split_ifs <;> simp [Pi.single_apply, apply_ite f]

lemma wordMat_map {S : Type*} [CommRing S] (f : R →+* S) (X : Matrix (Fin N) (Fin N) R) :
    ∀ n k (x : Fin k → Fin N), wordMat (X.map f) n k x = (wordMat X n k x).map f
  | 0, 0, _ => by simp [wordMat]
  | 0, _ + 1, _ => by simp [wordMat]
  | n + 1, 0, x => by rw [wordMat, wordMat, Matrix.map_mul, wordMat_map f X n 0 x]
  | n + 1, k + 1, x => by
    rw [wordMat, wordMat, Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_mul,
      wordMat_map f X n (k + 1) x, wordMat_map f X n k (Fin.tail x), siteProj_map]

/-- With all site values `1`, the words sum to `C(n,k) X^{n-k}`. -/
lemma wordSum_one (X : Matrix (Fin N) (Fin N) R) :
    ∀ n k, wordSum X 1 n k = (n.choose k : R) • X ^ (n - k)
  | 0, 0 => by simp [wordSum]
  | 0, _ + 1 => by simp [wordSum]
  | n + 1, 0 => by
    rw [wordSum, wordSum_one X n 0]
    simp [pow_succ']
  | n + 1, k + 1 => by
    rw [wordSum, wordSum_one X n (k + 1), wordSum_one X n k, one_mul, Nat.choose_succ_succ',
      Nat.cast_add, add_smul, Nat.add_sub_add_right, mul_smul_comm]
    rcases Nat.lt_or_ge n (k + 1) with h | h
    · rw [Nat.choose_eq_zero_of_lt h]
      simp
    · have : X * X ^ (n - (k + 1)) = X ^ (n - k) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [this]
      abel

lemma sum_wordMat (X : Matrix (Fin N) (Fin N) R) (n k : ℕ) :
    ∑ x : Fin k → Fin N, wordMat X n k x = (n.choose k : R) • X ^ (n - k) := by
  rw [← wordSum_one, ← diagonal_one, wordSum_diagonal]
  simp

end Words

/-! ### Nonnegative words and the real coefficients -/

section Real

variable (X : Matrix (Fin N) (Fin N) ℝ)

lemma mul_nonneg_entries {A B : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (i j : Fin N) : 0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hA i l) (hB l j)

lemma siteProj_nonneg (j a b : Fin N) : 0 ≤ (siteProj j : Matrix (Fin N) (Fin N) ℝ) a b := by
  simp only [siteProj, diagonal_apply]
  split_ifs <;> simp [Pi.single_apply]
  split_ifs <;> norm_num

lemma wordMat_nonneg (hX : ∀ i j, 0 ≤ X i j) :
    ∀ n k (x : Fin k → Fin N) (i j : Fin N), 0 ≤ wordMat X n k x i j
  | 0, 0, _, i, j => by
    simp only [wordMat, Matrix.one_apply]
    split_ifs <;> norm_num
  | 0, _ + 1, _, _, _ => le_refl 0
  | n + 1, 0, x, i, j => mul_nonneg_entries hX (wordMat_nonneg hX n 0 x) i j
  | n + 1, k + 1, x, i, j => by
    rw [wordMat, Matrix.add_apply]
    exact add_nonneg (mul_nonneg_entries hX (wordMat_nonneg hX n (k + 1) x) i j)
      (mul_nonneg_entries (siteProj_nonneg _) (wordMat_nonneg hX n k (Fin.tail x)) i j)

lemma trace_nonneg_of_entries {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ trace A :=
  Finset.sum_nonneg fun i _ => hA i i

lemma hasSum_trace_exp_real (A : Matrix (Fin N) (Fin N) ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * trace (A ^ n)) (trace (exp A)) := by
  have h := hasSum_sum (s := Finset.univ) fun j _ => hasSum_exp_apply_real A j j
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
  exact h

lemma hasSum_trace_exp_complex (A : Matrix (Fin N) (Fin N) ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ * trace (A ^ n)) (trace (exp A)) := by
  have h := hasSum_sum (s := Finset.univ) fun j _ => hasSum_exp_apply_complex A j j
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
  exact h

/-- `Σ_n C(n,k) Tr X^{n-k}/n! = Tr e^X / k!`. -/
lemma hasSum_choose_trace (k : ℕ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * ((n.choose k : ℝ) * trace (X ^ (n - k))))
      (((k.factorial : ℝ))⁻¹ * trace (exp X)) := by
  refine (hasSum_nat_add_iff' k).mp ?_
  have h0 : ∑ i ∈ range k, ((i.factorial : ℝ))⁻¹ * ((i.choose k : ℝ) * trace (X ^ (i - k))) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
      simp
  rw [h0, sub_zero]
  convert (hasSum_trace_exp_real X).mul_left ((k.factorial : ℝ))⁻¹ using 1
  funext m
  rw [Nat.add_sub_cancel]
  have hc := Nat.add_choose_mul_factorial_mul_factorial m k
  have hc' : ((m + k).choose k : ℝ) * (m.factorial : ℝ) * (k.factorial : ℝ) =
      ((m + k).factorial : ℝ) := by exact_mod_cast hc
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hcz : ((m + k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left k m)).ne'
  rw [← hc']
  field_simp

/-- The real word coefficient `c_k(x) = Σ_n Tr W_{n,k}(x) / n!`. -/
noncomputable def wordCoeff (k : ℕ) (x : Fin k → Fin N) : ℝ :=
  ∑' n : ℕ, ((n.factorial : ℝ))⁻¹ * trace (wordMat X n k x)

lemma sum_trace_wordMat (n k : ℕ) :
    ∑ x : Fin k → Fin N, trace (wordMat X n k x) = (n.choose k : ℝ) * trace (X ^ (n - k)) := by
  rw [← trace_sum, sum_wordMat, trace_smul, smul_eq_mul]

variable {X}

lemma summable_wordCoeff (hX : ∀ i j, 0 ≤ X i j) (k : ℕ) (x : Fin k → Fin N) :
    Summable fun n : ℕ => ((n.factorial : ℝ))⁻¹ * trace (wordMat X n k x) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
    (trace_nonneg_of_entries (wordMat_nonneg X hX n k x))) (fun n => ?_)
    (hasSum_choose_trace X k).summable
  rw [← sum_trace_wordMat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.single_le_sum (f := fun x => trace (wordMat X n k x))
    (fun x _ => trace_nonneg_of_entries (wordMat_nonneg X hX n k x)) (Finset.mem_univ x)

lemma wordCoeff_nonneg (hX : ∀ i j, 0 ≤ X i j) (k : ℕ) (x : Fin k → Fin N) :
    0 ≤ wordCoeff X k x :=
  tsum_nonneg fun n => mul_nonneg (by positivity)
    (trace_nonneg_of_entries (wordMat_nonneg X hX n k x))

/-- **The `ℓ¹` norm of the word coefficients**: `Σ_x c_k(x) = Tr e^X / k!`. -/
theorem sum_wordCoeff (hX : ∀ i j, 0 ≤ X i j) (k : ℕ) :
    ∑ x : Fin k → Fin N, wordCoeff X k x = ((k.factorial : ℝ))⁻¹ * trace (exp X) := by
  have h := hasSum_sum (s := Finset.univ) fun x _ => (summable_wordCoeff hX k x).hasSum
  refine h.unique ?_
  convert hasSum_choose_trace X k using 1
  funext n
  rw [← Finset.mul_sum, sum_trace_wordMat]

end Real

/-! ### The power-series identity for one thermal trace -/

section Complex

lemma trace_map_ofReal (A : Matrix (Fin N) (Fin N) ℝ) :
    trace (A.map (fun a : ℝ => (a : ℂ))) = ((trace A : ℝ) : ℂ) := by
  simp [Matrix.trace, Complex.ofReal_sum]

lemma wordMat_map_ofReal (X : Matrix (Fin N) (Fin N) ℝ) (n k : ℕ) (x : Fin k → Fin N) :
    wordMat (X.map (fun a : ℝ => (a : ℂ))) n k x = (wordMat X n k x).map (fun a : ℝ => (a : ℂ)) :=
  wordMat_map Complex.ofRealHom X n k x

/-- **The word expansion of one thermal trace**: for `X ≥ 0` entrywise and real site values `y`,
`Tr e^{X + z diag(y)} = Σ_k (Σ_x c_k(x) Π_r y_{x_r}) z^k` for every complex `z`. -/
theorem hasSum_trace_exp_word {X : Matrix (Fin N) (Fin N) ℝ} (hX : ∀ i j, 0 ≤ X i j)
    (y : Fin N → ℝ) (z : ℂ) :
    HasSum (fun k => (∑ x : Fin k → Fin N, (wordCoeff X k x : ℂ) * ∏ r, (y (x r) : ℂ)) * z ^ k)
      (trace (exp (X.map (fun a : ℝ => (a : ℂ)) + z • diagonal fun j => (y j : ℂ)))) := by
  set Xc := X.map (fun a : ℝ => (a : ℂ)) with hXc
  set Dc : Matrix (Fin N) (Fin N) ℂ := diagonal fun j => (y j : ℂ) with hDc
  set a : ℕ × ℕ → ℂ := fun p => ((p.1.factorial : ℂ))⁻¹ *
    (z ^ p.2 * ∑ x : Fin p.2 → Fin N, (∏ r, (y (x r) : ℂ)) * ((trace (wordMat X p.1 p.2 x) : ℝ) : ℂ))
    with ha
  set M : ℝ := ∑ j, |y j| with hMdef
  set s : ℝ := ‖z‖ * M with hsdef
  set b : ℕ × ℕ → ℝ := fun p => ((p.1.factorial : ℝ))⁻¹ *
    (s ^ p.2 * ∑ x : Fin p.2 → Fin N, trace (wordMat X p.1 p.2 x)) with hb
  have hM : ∀ j, |y j| ≤ M := fun j =>
    Finset.single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hs0 : 0 ≤ s := mul_nonneg (norm_nonneg _) hM0
  have htr : ∀ n k (x : Fin k → Fin N), 0 ≤ trace (wordMat X n k x) := fun n k x =>
    trace_nonneg_of_entries (wordMat_nonneg X hX n k x)
  have hb0 : 0 ≤ b := fun p => mul_nonneg (by positivity)
    (mul_nonneg (pow_nonneg hs0 _) (Finset.sum_nonneg fun x _ => htr _ _ x))
  have hab : ∀ p, ‖a p‖ ≤ b p := by
    intro p
    have h1 : ‖∑ x : Fin p.2 → Fin N, (∏ r, (y (x r) : ℂ)) * ((trace (wordMat X p.1 p.2 x) : ℝ) : ℂ)‖ ≤
        M ^ p.2 * ∑ x : Fin p.2 → Fin N, trace (wordMat X p.1 p.2 x) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (htr _ _ x), norm_prod]
      refine mul_le_mul_of_nonneg_right ?_ (htr _ _ x)
      calc ∏ r, ‖(y (x r) : ℂ)‖ ≤ ∏ _r : Fin p.2, M :=
            Finset.prod_le_prod₀ (fun r _ => norm_nonneg _) fun r _ => by
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact hM _
        _ = M ^ p.2 := by simp
    calc ‖a p‖ = ((p.1.factorial : ℝ))⁻¹ * (‖z‖ ^ p.2 *
          ‖∑ x : Fin p.2 → Fin N, (∏ r, (y (x r) : ℂ)) * ((trace (wordMat X p.1 p.2 x) : ℝ) : ℂ)‖) := by
          rw [ha, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_pow]
      _ ≤ ((p.1.factorial : ℝ))⁻¹ * (‖z‖ ^ p.2 *
          (M ^ p.2 * ∑ x : Fin p.2 → Fin N, trace (wordMat X p.1 p.2 x))) := by gcongr
      _ = b p := by
          rw [hb]
          show _ = _ * ((‖z‖ * M) ^ p.2 * _)
          rw [mul_pow]
          ring
  have hfinb : ∀ n k, n < k → b (n, k) = 0 := by
    intro n k h
    rw [hb]
    simp [wordMat_eq_zero X n k _ h]
  have hrow : ∀ n, HasSum (fun k => b (n, k))
      (((n.factorial : ℝ))⁻¹ * trace ((X + s • (1 : Matrix (Fin N) (Fin N) ℝ)) ^ n)) := by
    intro n
    have : HasSum (fun k => b (n, k)) (∑ k ∈ range (n + 1), b (n, k)) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => hfinb n k (by simpa using hk))
    convert this using 1
    rw [← diagonal_one, pow_add_smul_eq X _ s n (n + 1) (lt_add_one n), trace_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wordSum_diagonal, trace_smul, trace_sum, hb]
    simp
  have hbs : Summable b := (summable_prod_of_nonneg hb0).mpr ⟨fun n => (hrow n).summable,
    (hasSum_trace_exp_real _).summable.congr fun n => ((hrow n).tsum_eq).symm⟩
  have has : Summable a := Summable.of_norm_bounded hbs hab
  have hfib1 : ∀ n, HasSum (fun k => a (n, k))
      (((n.factorial : ℂ))⁻¹ * trace ((Xc + z • Dc) ^ n)) := by
    intro n
    have hz : ∀ k ∉ range (n + 1), a (n, k) = 0 := fun k hk => by
      rw [ha]
      simp [wordMat_eq_zero X n k _ (by simpa using hk)]
    have : HasSum (fun k => a (n, k)) (∑ k ∈ range (n + 1), a (n, k)) :=
      hasSum_sum_of_ne_finset_zero hz
    convert this using 1
    rw [pow_add_smul_eq Xc Dc z n (n + 1) (lt_add_one n), trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hDc, wordSum_diagonal, Finset.smul_sum, trace_sum, ha]
    simp only [trace_smul, smul_eq_mul, hXc, wordMat_map_ofReal, trace_map_ofReal,
      Finset.mul_sum]
  have htot : ∑' p, a p = trace (exp (Xc + z • Dc)) :=
    (has.hasSum.prod_fiberwise hfib1).unique (hasSum_trace_exp_complex _)
  have hswap : HasSum (a ∘ Equiv.prodComm ℕ ℕ) (∑' p, a p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr has.hasSum
  have hfib2 : ∀ k, HasSum (fun n => (a ∘ Equiv.prodComm ℕ ℕ) (k, n))
      ((∑ x : Fin k → Fin N, (wordCoeff X k x : ℂ) * ∏ r, (y (x r) : ℂ)) * z ^ k) := by
    intro k
    have hx : ∀ x : Fin k → Fin N, HasSum (fun n : ℕ =>
        ((((n.factorial : ℝ))⁻¹ * trace (wordMat X n k x) : ℝ) : ℂ)) (wordCoeff X k x : ℂ) :=
      fun x => Complex.hasSum_ofReal.mpr (summable_wordCoeff hX k x).hasSum
    have := (hasSum_sum (s := univ) fun x _ => (hx x).mul_left (∏ r, (y (x r) : ℂ))).mul_left
      (z ^ k)
    convert this using 1
    · funext n
      simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, ha]
      push_cast
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
  have := hswap.prod_fiberwise hfib2
  rwa [htot] at this

end Complex

/-! ### Uniqueness of power-series coefficients and the Leibniz rule -/

section Coefficients

open PrimeNoise

/-- A power series that sums to `0` at every point has zero coefficients. -/
lemma coeff_eq_zero_of_hasSum_zero (d : ℕ → ℂ) (h : ∀ z : ℂ, HasSum (fun k => d k * z ^ k) 0) :
    ∀ k, d k = 0 := by
  set p := FormalMultilinearSeries.ofScalars ℂ d with hp
  have hball : HasFPowerSeriesOnBall (0 : ℂ → ℂ) p 0 1 := by
    refine ⟨?_, by norm_num, fun {y} _ => ?_⟩
    · have ht : Tendsto (fun n => ‖p n‖ * ((1 : NNReal) : ℝ) ^ n) atTop (𝓝 0) := by
        simp only [NNReal.coe_one, one_pow, mul_one, hp, FormalMultilinearSeries.ofScalars_norm]
        have := (h 1).summable.tendsto_atTop_zero
        simp only [one_pow, mul_one] at this
        exact tendsto_zero_iff_norm_tendsto_zero.mp this
      simpa using p.le_radius_of_tendsto ht
    · simp only [Pi.zero_apply, hp, FormalMultilinearSeries.ofScalars_apply_eq,
        smul_eq_mul]
      exact h y
  have h0 := hball.hasFPowerSeriesAt.eq_zero
  intro k
  have hk := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q k (fun _ => 1)) h0
  simpa [hp, FormalMultilinearSeries.ofScalars_apply_eq] using hk

/-- **Uniqueness of power-series coefficients**: if an entire function is `Σ_k d_k z^k` on all of
`ℂ`, then `d_k` is its `k`-th Taylor coefficient. -/
theorem taylorCoeff_eq_of_hasSum {f : ℂ → ℂ} (hf : Differentiable ℂ f) (d : ℕ → ℂ)
    (h : ∀ z, HasSum (fun k => d k * z ^ k) (f z)) (k : ℕ) : taylorCoeff f k = d k := by
  have := coeff_eq_zero_of_hasSum_zero (fun k => taylorCoeff f k - d k) (fun z => by
    have h1 := taylor_hasSum (R := ‖z‖ + 1) hf.differentiableOn (by linarith)
    simpa [sub_mul] using h1.sub (h z)) k
  exact sub_eq_zero.mp this

/-- **Leibniz rule** for Taylor coefficients of entire functions. -/
theorem taylorCoeff_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (k : ℕ) : taylorCoeff (fun z => f z * g z) k =
      ∑ i ∈ range (k + 1), taylorCoeff f i * taylorCoeff g (k - i) := by
  unfold taylorCoeff
  have := iteratedDeriv_mul (n := k) (x := (0 : ℂ)) hf.contDiff.contDiffAt hg.contDiff.contDiffAt
  rw [show (fun z => f z * g z) = f * g from rfl, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
      (k.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have h1 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (k.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
  rw [← hc]
  field_simp

end Coefficients

/-! ### Site polynomials -/

section SitePoly

/-- `F` is a homogeneous polynomial of degree `k` in the site values `V`,
`F(V) = Σ_x w(x) Π_r V_{x_r}` with real weights independent of `V`, of `ℓ¹` norm `≤ B`; the
words with a slot in the far set `Y` carry `ℓ¹` weight `≤ B'`. -/
def IsSitePoly (Y : Finset (Fin N)) (F : (Fin N → ℝ) → ℂ) (k : ℕ) (B B' : ℝ) : Prop :=
  ∃ w : (Fin k → Fin N) → ℝ, ∑ x, |w x| ≤ B ∧ (∑ x with ∃ r, x r ∈ Y, |w x|) ≤ B' ∧
    ∀ V, F V = ∑ x, (w x : ℂ) * ∏ r, (V (x r) : ℂ)

variable {Y : Finset (Fin N)}

lemma IsSitePoly.mono {F : (Fin N → ℝ) → ℂ} {k : ℕ} {B B' C C' : ℝ}
    (h : IsSitePoly Y F k B B') (hB : B ≤ C) (hB' : B' ≤ C') : IsSitePoly Y F k C C' := by
  obtain ⟨w, h1, h2, h3⟩ := h
  exact ⟨w, h1.trans hB, h2.trans hB', h3⟩

lemma IsSitePoly.congr {F G : (Fin N → ℝ) → ℂ} {k : ℕ} {B B' : ℝ}
    (h : IsSitePoly Y F k B B') (hFG : ∀ V, F V = G V) : IsSitePoly Y G k B B' := by
  obtain ⟨w, h1, h2, h3⟩ := h
  exact ⟨w, h1, h2, fun V => (hFG V).symm.trans (h3 V)⟩

lemma IsSitePoly.cast {F : (Fin N → ℝ) → ℂ} {k k' : ℕ} {B B' : ℝ}
    (h : IsSitePoly Y F k B B') (hk : k = k') : IsSitePoly Y F k' B B' := by
  subst hk
  exact h

lemma isSitePoly_zero (k : ℕ) : IsSitePoly Y (fun _ => 0) k 0 0 :=
  ⟨0, by simp, by simp, fun V => by simp⟩

lemma isSitePoly_one : IsSitePoly Y (fun _ => 1) 0 1 0 :=
  ⟨fun _ => 1, by simp, by simp, fun V => by simp⟩

lemma IsSitePoly.add {F G : (Fin N → ℝ) → ℂ} {k : ℕ} {B₁ B₁' B₂ B₂' : ℝ}
    (hF : IsSitePoly Y F k B₁ B₁') (hG : IsSitePoly Y G k B₂ B₂') :
    IsSitePoly Y (fun V => F V + G V) k (B₁ + B₂) (B₁' + B₂') := by
  obtain ⟨w₁, h₁, h₁', hF⟩ := hF
  obtain ⟨w₂, h₂, h₂', hG⟩ := hG
  refine ⟨w₁ + w₂, ?_, ?_, fun V => ?_⟩
  · refine le_trans (Finset.sum_le_sum fun x _ => abs_add_le (w₁ x) (w₂ x)) ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add h₁ h₂
  · refine le_trans (Finset.sum_le_sum fun x _ => abs_add_le (w₁ x) (w₂ x)) ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add h₁' h₂'
  · show F V + G V = _
    rw [hF, hG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.add_apply, Complex.ofReal_add]
    ring

lemma IsSitePoly.sum {ι : Type*} (s : Finset ι) {F : ι → (Fin N → ℝ) → ℂ} {k : ℕ}
    {B B' : ι → ℝ} (h : ∀ i ∈ s, IsSitePoly Y (F i) k (B i) (B' i)) :
    IsSitePoly Y (fun V => ∑ i ∈ s, F i V) k (∑ i ∈ s, B i) (∑ i ∈ s, B' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSitePoly_zero (Y := Y) k
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma sum_fin_add_fun {M : Type*} [AddCommMonoid M] {i j : ℕ} (g : (Fin (i + j) → Fin N) → M) :
    ∑ x, g x = ∑ y : Fin i → Fin N, ∑ z : Fin j → Fin N, g (Fin.append y z) := by
  rw [← (Fin.appendEquiv i j).sum_comp, Fintype.sum_prod_type]
  rfl

lemma exists_append_mem_iff {i j : ℕ} (y : Fin i → Fin N) (z : Fin j → Fin N) :
    (∃ r, Fin.append y z r ∈ Y) ↔ (∃ r, y r ∈ Y) ∨ (∃ r, z r ∈ Y) := by
  constructor
  · rintro ⟨r, hr⟩
    induction r using Fin.addCases with
    | left r => exact Or.inl ⟨r, by simpa using hr⟩
    | right r => exact Or.inr ⟨r, by simpa using hr⟩
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · exact ⟨Fin.castAdd j r, by simpa using hr⟩
    · exact ⟨Fin.natAdd i r, by simpa using hr⟩

/-- **Products of site polynomials**: degrees add, `ℓ¹` weights multiply, and a word of the
product has a far slot iff one of its two halves does. -/
lemma IsSitePoly.mul {F G : (Fin N → ℝ) → ℂ} {i j : ℕ} {B₁ B₁' B₂ B₂' : ℝ}
    (hF : IsSitePoly Y F i B₁ B₁') (hG : IsSitePoly Y G j B₂ B₂') :
    IsSitePoly Y (fun V => F V * G V) (i + j) (B₁ * B₂) (B₁' * B₂ + B₁ * B₂') := by
  classical
  obtain ⟨w₁, h₁, h₁', hF⟩ := hF
  obtain ⟨w₂, h₂, h₂', hG⟩ := hG
  have hs₁ : 0 ≤ ∑ y, |w₁ y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs₂ : 0 ≤ ∑ z, |w₂ z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf₁ : 0 ≤ ∑ y with ∃ r, y r ∈ Y, |w₁ y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf₂ : 0 ≤ ∑ z with ∃ r, z r ∈ Y, |w₂ z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set w : (Fin (i + j) → Fin N) → ℝ :=
    fun x => w₁ (fun r => x (Fin.castAdd j r)) * w₂ (fun r => x (Fin.natAdd i r)) with hw
  have happ : ∀ y z, w (Fin.append y z) = w₁ y * w₂ z := fun y z => by simp [hw]
  refine ⟨w, ?_, ?_, fun V => ?_⟩
  · rw [sum_fin_add_fun]
    simp only [happ, abs_mul]
    rw [← Finset.sum_mul_sum]
    exact mul_le_mul h₁ h₂ hs₂ (hs₁.trans h₁)
  · rw [Finset.sum_filter, sum_fin_add_fun]
    simp only [happ, exists_append_mem_iff]
    calc ∑ y, ∑ z, (if (∃ r, y r ∈ Y) ∨ (∃ r, z r ∈ Y) then |w₁ y * w₂ z| else 0)
        ≤ ∑ y, ∑ z, ((if ∃ r, y r ∈ Y then |w₁ y| else 0) * |w₂ z| +
            |w₁ y| * (if ∃ r, z r ∈ Y then |w₂ z| else 0)) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
          rw [abs_mul]
          have ha := abs_nonneg (w₁ y)
          have hb := abs_nonneg (w₂ z)
          by_cases hy : ∃ r, y r ∈ Y <;> by_cases hz : ∃ r, z r ∈ Y <;> simp [hy, hz]
          exact mul_nonneg ha hb
      _ = (∑ y with ∃ r, y r ∈ Y, |w₁ y|) * (∑ z, |w₂ z|) +
            (∑ y, |w₁ y|) * (∑ z with ∃ r, z r ∈ Y, |w₂ z|) := by
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_add_distrib]
      _ ≤ B₁' * B₂ + B₁ * B₂' :=
          add_le_add (mul_le_mul h₁' h₂ hs₂ (hf₁.trans h₁'))
            (mul_le_mul h₁ h₂' hf₂ (hs₁.trans h₁))
  · show F V * G V = _
    rw [hF, hG, Finset.sum_mul_sum, sum_fin_add_fun]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [happ, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, Complex.ofReal_mul]
    ring

end SitePoly

/-! ### One thermal trace -/

section OneTrace

open PrimeNoise

/-- The shifted matrix `X = t(c - H₀)`, entrywise nonnegative when `H₀` has nonpositive
off-diagonal entries, `H_{jj} ≤ c` and `t ≥ 0`. -/
def shiftMat (H₀ : Matrix (Fin N) (Fin N) ℝ) (c t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  t • (c • (1 : Matrix (Fin N) (Fin N) ℝ) - H₀)

variable {H₀ : Matrix (Fin N) (Fin N) ℝ} {c t : ℝ}

lemma shiftMat_nonneg (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (hc : ∀ j, H₀ j j ≤ c) (ht : 0 ≤ t) :
    ∀ i j, 0 ≤ shiftMat H₀ c t i j := by
  intro i j
  simp only [shiftMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  refine mul_nonneg ht ?_
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    linarith [hc i]
  · rw [ite_eq_right hij, mul_zero, zero_sub]
    linarith [hH i j hij]

lemma neg_smul_eq_shift (H₀ : Matrix (Fin N) (Fin N) ℝ) (c t : ℝ) :
    (-t) • H₀ = (-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ) + shiftMat H₀ c t := by
  ext i j
  simp only [shiftMat, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> ring

lemma trace_exp_neg_smul (H₀ : Matrix (Fin N) (Fin N) ℝ) (c t : ℝ) :
    trace (exp ((-t) • H₀)) = Real.exp (-(t * c)) * trace (exp (shiftMat H₀ c t)) := by
  rw [neg_smul_eq_shift H₀ c t, exp_smul_one_add_real, trace_smul, smul_eq_mul]

/-- One thermal trace with complex coupling, `Tr e^{-t(H₀ + zV)}`. -/
noncomputable def traceExpC (H₀ : Matrix (Fin N) (Fin N) ℝ) (V : Fin N → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  trace (exp ((-(t : ℂ)) • (H₀.map (fun x : ℝ => (x : ℂ)) + z • diagonal fun j => (V j : ℂ))))

lemma thermalZ_eq_prod {n : ℕ} (H₀ : Matrix (Fin N) (Fin N) ℝ) (V : Fin N → ℝ)
    (t : Fin n → ℝ) : thermalZ H₀ V t = fun z => ∏ a, traceExpC H₀ V (t a) z := rfl

lemma differentiable_traceExpC (H₀ : Matrix (Fin N) (Fin N) ℝ) (V : Fin N → ℝ) (t : ℝ) :
    Differentiable ℂ (traceExpC H₀ V t) := by
  have h := differentiable_thermalZ H₀ V (fun _ : Fin 1 => t)
  have he : thermalZ H₀ V (fun _ : Fin 1 => t) = traceExpC H₀ V t := by
    funext z
    simp [thermalZ_eq_prod]
  rwa [he] at h

lemma neg_smul_coupling_eq (H₀ : Matrix (Fin N) (Fin N) ℝ) (V : Fin N → ℝ) (c t : ℝ) (z : ℂ) :
    (-(t : ℂ)) • (H₀.map (fun x : ℝ => (x : ℂ)) + z • diagonal fun j => (V j : ℂ)) =
      (-((t * c : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        ((shiftMat H₀ c t).map (fun x : ℝ => (x : ℂ)) +
          z • diagonal fun j => ((-t * V j : ℝ) : ℂ)) := by
  ext i j
  simp only [shiftMat, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.map_apply, diagonal_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- The weights of one thermal trace: `w_k(x) = e^{-tc} (-t)^k c_k(x)` with `X = t(c - H₀)`. -/
noncomputable def traceWeight (H₀ : Matrix (Fin N) (Fin N) ℝ) (c t : ℝ) (k : ℕ)
    (x : Fin k → Fin N) : ℝ :=
  Real.exp (-(t * c)) * (-t) ^ k * wordCoeff (shiftMat H₀ c t) k x

/-- **Word expansion of one thermal trace** as a power series in the coupling. -/
theorem hasSum_traceExpC (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (hc : ∀ j, H₀ j j ≤ c) (ht : 0 ≤ t)
    (V : Fin N → ℝ) (z : ℂ) :
    HasSum (fun k => (∑ x : Fin k → Fin N, (traceWeight H₀ c t k x : ℂ) *
      ∏ r, (V (x r) : ℂ)) * z ^ k) (traceExpC H₀ V t z) := by
  rw [traceExpC, neg_smul_coupling_eq H₀ V c t z, exp_smul_one_add_complex, trace_smul,
    smul_eq_mul]
  have h := (hasSum_trace_exp_word (shiftMat_nonneg hH hc ht) (fun j => -t * V j) z).mul_left
    (Complex.exp (-((t * c : ℝ) : ℂ)))
  convert h using 1
  funext k
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [traceWeight]
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **Identification with `taylorCoeff`** for one thermal trace. -/
theorem taylorCoeff_traceExpC (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (hc : ∀ j, H₀ j j ≤ c)
    (ht : 0 ≤ t) (V : Fin N → ℝ) (k : ℕ) :
    taylorCoeff (traceExpC H₀ V t) k =
      ∑ x : Fin k → Fin N, (traceWeight H₀ c t k x : ℂ) * ∏ r, (V (x r) : ℂ) :=
  taylorCoeff_eq_of_hasSum (differentiable_traceExpC H₀ V t) _
    (fun z => hasSum_traceExpC hH hc ht V z) k

/-- `Σ_x |w_k(x)| = t^k/k! · Tr e^{-tH₀}`. -/
theorem sum_abs_traceWeight (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (hc : ∀ j, H₀ j j ≤ c)
    (ht : 0 ≤ t) (k : ℕ) :
    ∑ x : Fin k → Fin N, |traceWeight H₀ c t k x| =
      t ^ k / k.factorial * trace (exp ((-t) • H₀)) := by
  have hX := shiftMat_nonneg hH hc ht
  simp only [traceWeight, abs_mul, abs_pow, abs_neg, abs_of_nonneg ht,
    abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (wordCoeff_nonneg hX k _)]
  rw [← Finset.mul_sum, sum_wordCoeff hX, trace_exp_neg_smul H₀ c t]
  ring

/-- **One thermal trace as a site polynomial**, given a far-weight fraction `ε` for the word
coefficients. -/
theorem isSitePoly_traceExpC (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (hc : ∀ j, H₀ j j ≤ c)
    (ht : 0 ≤ t) (Y : Finset (Fin N)) {ε : ℝ}
    (hfar : ∀ k, (∑ x : Fin k → Fin N with ∃ r, x r ∈ Y, wordCoeff (shiftMat H₀ c t) k x) ≤
      ε * (((k.factorial : ℝ))⁻¹ * trace (exp (shiftMat H₀ c t)))) (k : ℕ) :
    IsSitePoly Y (fun V => taylorCoeff (traceExpC H₀ V t) k) k
      (t ^ k / k.factorial * trace (exp ((-t) • H₀)))
      (ε * (t ^ k / k.factorial * trace (exp ((-t) • H₀)))) := by
  have hX := shiftMat_nonneg hH hc ht
  refine ⟨traceWeight H₀ c t k, (sum_abs_traceWeight hH hc ht k).le, ?_,
    fun V => taylorCoeff_traceExpC hH hc ht V k⟩
  simp only [traceWeight, abs_mul, abs_pow, abs_neg, abs_of_nonneg ht,
    abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (wordCoeff_nonneg hX k _)]
  rw [← Finset.mul_sum, trace_exp_neg_smul H₀ c t]
  have h0 : 0 ≤ Real.exp (-(t * c)) * t ^ k := by positivity
  calc Real.exp (-(t * c)) * t ^ k *
        (∑ x : Fin k → Fin N with ∃ r, x r ∈ Y, wordCoeff (shiftMat H₀ c t) k x)
      ≤ Real.exp (-(t * c)) * t ^ k *
        (ε * (((k.factorial : ℝ))⁻¹ * trace (exp (shiftMat H₀ c t)))) :=
        mul_le_mul_of_nonneg_left (hfar k) h0
    _ = _ := by ring

/-- The trivial far bound `ε = 1`. -/
lemma far_le_total (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (hc : ∀ j, H₀ j j ≤ c) (ht : 0 ≤ t)
    (Y : Finset (Fin N)) (k : ℕ) :
    (∑ x : Fin k → Fin N with ∃ r, x r ∈ Y, wordCoeff (shiftMat H₀ c t) k x) ≤
      1 * (((k.factorial : ℝ))⁻¹ * trace (exp (shiftMat H₀ c t))) := by
  have hX := shiftMat_nonneg hH hc ht
  rw [one_mul, ← sum_wordCoeff hX]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun x _ _ => wordCoeff_nonneg hX k x

end OneTrace

/-! ### Products of thermal traces -/

section Product

open PrimeNoise

lemma taylorCoeff_const_one (k : ℕ) :
    taylorCoeff (fun _ : ℂ => (1 : ℂ)) k = if k = 0 then 1 else 0 := by
  refine taylorCoeff_eq_of_hasSum (differentiable_const _) (fun k => if k = 0 then 1 else 0)
    (fun z => ?_) k
  have : (fun k : ℕ => (if k = 0 then (1 : ℂ) else 0) * z ^ k) = fun k => if k = 0 then 1 else 0 := by
    funext k
    split_ifs with h <;> simp [h]
  rw [this]
  exact hasSum_ite_eq 0 1

/-- `Σ_{i ≤ k} u^i/i! · S^{k-i}/(k-i)! = (u + S)^k/k!`. -/
lemma sum_pow_div_factorial (u S : ℝ) (k : ℕ) :
    ∑ i ∈ range (k + 1), u ^ i / i.factorial * (S ^ (k - i) / (k - i).factorial) =
      (u + S) ^ k / k.factorial := by
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : (k.choose i : ℝ) * i.factorial * (k - i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((k - i).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (k.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hik).ne'
  rw [← hc]
  field_simp

variable {H₀ : Matrix (Fin N) (Fin N) ℝ} {c : ℝ}

/-- **Products of thermal traces as site polynomials** (induction over the set of boundaries):
the `k`-th Taylor coefficient of `Π_{a∈s} Tr e^{-t_a(H₀ + zV)}` has `ℓ¹` weight
`≤ (Σ_{a∈s} t_a)^k/k! · Π_{a∈s} Tr e^{-t_a H₀}`, and a far fraction `≤ #s · ε`. -/
theorem isSitePoly_taylorCoeff_prod {n : ℕ} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    (hc : ∀ j, H₀ j j ≤ c) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) (Y : Finset (Fin N)) {ε : ℝ}
    (hfar : ∀ a k, (∑ x : Fin k → Fin N with ∃ r, x r ∈ Y, wordCoeff (shiftMat H₀ c (t a)) k x) ≤
      ε * (((k.factorial : ℝ))⁻¹ * trace (exp (shiftMat H₀ c (t a)))))
    (s : Finset (Fin n)) (k : ℕ) :
    IsSitePoly Y (fun V => taylorCoeff (fun z => ∏ a ∈ s, traceExpC H₀ V (t a) z) k) k
      ((∑ a ∈ s, t a) ^ k / k.factorial * ∏ a ∈ s, trace (exp ((-(t a)) • H₀)))
      (#s * ε * ((∑ a ∈ s, t a) ^ k / k.factorial * ∏ a ∈ s, trace (exp ((-(t a)) • H₀)))) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
      mul_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ((isSitePoly_one (Y := Y)).congr fun V => ?_).mono (by simp) le_rfl
      rw [taylorCoeff_const_one]
      simp
    · refine ((isSitePoly_zero (Y := Y) k).congr fun V => ?_).mono
        (by simp [zero_pow hk.ne']) le_rfl
      rw [taylorCoeff_const_one, ite_eq_right hk.ne']
  | insert a s ha ih =>
    have hprod : ∀ V, (fun z => ∏ b ∈ insert a s, traceExpC H₀ V (t b) z) =
        fun z => traceExpC H₀ V (t a) z * ∏ b ∈ s, traceExpC H₀ V (t b) z :=
      fun V => funext fun z => Finset.prod_insert ha
    have hdiff : ∀ V, Differentiable ℂ (fun z => ∏ b ∈ s, traceExpC H₀ V (t b) z) := fun V =>
      Differentiable.fun_finsetProd fun b _ => differentiable_traceExpC H₀ V (t b)
    have hmul : ∀ V, taylorCoeff (fun z => ∏ b ∈ insert a s, traceExpC H₀ V (t b) z) k =
        ∑ i ∈ range (k + 1), taylorCoeff (traceExpC H₀ V (t a)) i *
          taylorCoeff (fun z => ∏ b ∈ s, traceExpC H₀ V (t b) z) (k - i) := fun V => by
      rw [hprod V, taylorCoeff_mul (differentiable_traceExpC H₀ V (t a)) (hdiff V)]
    set T := trace (exp ((-(t a)) • H₀)) with hT
    set P := ∏ b ∈ s, trace (exp ((-(t b)) • H₀)) with hP
    set S := ∑ b ∈ s, t b with hS
    have hterm : ∀ i ∈ range (k + 1), IsSitePoly Y (fun V => taylorCoeff (traceExpC H₀ V (t a)) i *
        taylorCoeff (fun z => ∏ b ∈ s, traceExpC H₀ V (t b) z) (k - i)) k
        ((t a ^ i / i.factorial * T) * (S ^ (k - i) / (k - i).factorial * P))
        ((1 + #s) * ε * ((t a ^ i / i.factorial * T) * (S ^ (k - i) / (k - i).factorial * P))) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := isSitePoly_traceExpC hH hc (ht a) Y (hfar a) i
      have h2 := ih (k - i)
      refine ((h1.mul h2).cast (by omega)).mono le_rfl (le_of_eq ?_)
      ring
    have hbin : ∑ i ∈ range (k + 1), (t a ^ i / i.factorial * T) *
        (S ^ (k - i) / (k - i).factorial * P) = (t a + S) ^ k / k.factorial * (T * P) := by
      rw [← sum_pow_div_factorial, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    refine ((IsSitePoly.sum (range (k + 1)) hterm).congr fun V => (hmul V).symm).mono
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hbin, Finset.sum_insert ha, Finset.prod_insert ha]
    · rw [← Finset.mul_sum, hbin, Finset.sum_insert ha, Finset.prod_insert ha,
        Finset.card_insert_of_notMem ha]
      push_cast
      ring

/-- A shift constant: `H_{jj} ≤ Σ_i |H_{ii}|`. -/
lemma diag_le_shiftConst (H₀ : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    H₀ j j ≤ ∑ i, |H₀ i i| :=
  (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |H₀ i i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

/-- **Input I2 for the thermal product** (with far set `Y` and far fraction `ε` per factor). -/
theorem isSitePoly_taylorCoeff_thermalZ {n : ℕ} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    (hc : ∀ j, H₀ j j ≤ c) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) (Y : Finset (Fin N)) {ε : ℝ}
    (hfar : ∀ a k, (∑ x : Fin k → Fin N with ∃ r, x r ∈ Y, wordCoeff (shiftMat H₀ c (t a)) k x) ≤
      ε * (((k.factorial : ℝ))⁻¹ * trace (exp (shiftMat H₀ c (t a))))) (k : ℕ) :
    IsSitePoly Y (fun V => taylorCoeff (thermalZ H₀ V t) k) k
      ((∑ a, t a) ^ k / k.factorial * ∏ a, trace (exp ((-(t a)) • H₀)))
      (n * ε * ((∑ a, t a) ^ k / k.factorial * ∏ a, trace (exp ((-(t a)) • H₀)))) := by
  have h := isSitePoly_taylorCoeff_prod hH hc t ht Y hfar Finset.univ k
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.congr fun V => by rw [thermalZ_eq_prod]

/-- **Input I2.** The Taylor coefficients of `𝔷(z) = Π_a Tr e^{-t_a(H₀ + zV)}` (for `H₀` with
nonpositive off-diagonal entries and `t_a ≥ 0`) are site polynomials with `V`-independent real
weights `w_k`: `𝔷_k = Σ_{x : Fin k → sites} w_k(x) Π_r V_{x_r}`, with
`Σ_x |w_k(x)| ≤ (Σ_a t_a)^k/k! · Π_a Tr e^{-t_a H₀}`; the power series converges on all of `ℂ`,
and the truncation `Σ_{k≤m} 𝔷_k` is the site polynomial `sitePoly w m V` of `Route.lean`. -/
theorem thermalZ_word_expansion {n : ℕ} (H₀ : Matrix (Fin N) (Fin N) ℝ)
    (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) :
    ∃ w : (k : ℕ) → (Fin k → Fin N) → ℝ,
      (∀ k, ∑ x, |w k x| ≤ (∑ a, t a) ^ k / k.factorial * ∏ a, trace (exp ((-(t a)) • H₀))) ∧
      (∀ V k, taylorCoeff (thermalZ H₀ V t) k = ∑ x, (w k x : ℂ) * ∏ r, (V (x r) : ℂ)) ∧
      (∀ V z, HasSum (fun k => (∑ x, (w k x : ℂ) * ∏ r, (V (x r) : ℂ)) * z ^ k)
        (thermalZ H₀ V t z)) ∧
      (∀ V m, ∑ k ∈ range (m + 1), taylorCoeff (thermalZ H₀ V t) k =
        ((sitePoly w m V : ℝ) : ℂ)) := by
  have h := fun k => isSitePoly_taylorCoeff_thermalZ hH (diag_le_shiftConst H₀) t ht ∅
    (fun a k => far_le_total hH (diag_le_shiftConst H₀) (ht a) ∅ k) k
  choose w hw1 _ hw3' using h
  have hw3 : ∀ k V, taylorCoeff (thermalZ H₀ V t) k = ∑ x, (w k x : ℂ) * ∏ r, (V (x r) : ℂ) :=
    hw3'
  refine ⟨w, hw1, fun V k => hw3 k V, fun V z => ?_, fun V m => ?_⟩
  · have h1 := taylor_hasSum (R := ‖z‖ + 1)
      (differentiable_thermalZ H₀ V t).differentiableOn (v := z) (by linarith)
    have he : (fun k => taylorCoeff (thermalZ H₀ V t) k * z ^ k) =
        fun k => (∑ x, (w k x : ℂ) * ∏ r, (V (x r) : ℂ)) * z ^ k :=
      funext fun k => by rw [hw3 k V]
    rwa [he] at h1
  · simp only [sitePoly]
    push_cast
    exact Finset.sum_congr rfl fun k _ => hw3 k V

end Product

end MellinAveraging.WhiteNoiseLimit

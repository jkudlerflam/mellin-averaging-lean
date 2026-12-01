import Mathlib
import MellinAveraging.WhiteNoiseLimit.WordExpansion

/-!
# Far words: the word-level reduction of edge localization (input I3)

A word of the expansion of `𝔷_k` has a *far slot* if one of its site projectors sits in a set
`Y` of sites (the sites beyond the edge region). With `X = t(c - H₀) ≥ 0` and `P` the projector
onto the near sites `Yᶜ`, the words without far slots dominate the words of the compressed
matrix `PXP` (entrywise monotonicity of words in `X`), and these sum to `C(n,k) (PXP)^{n-k} P^k`.
Hence the far words carry `ℓ¹` weight at most
`t^k/k! · (Tr e^{-tH₀} - Tr_{Yᶜ} e^{-t H₀|_{Yᶜ}})`: the far part of the expansion is controlled by
the Dirichlet decoupling of the *free* operator alone (`dirichletTrace`), with no reference to
the potential.

* `wordMat_mono`: words are entrywise monotone in `X ≥ 0`.
* `wordSum_comm`: `W_{n,k}(X, Y) = C(n,k) X^{n-k} Y^k` for commuting `X`, `Y`.
* **`far_wordCoeff_le`**: `Σ_{x far} c_k(x) ≤ (Tr e^X - Tr(e^{PXP} P))/k!`.
* `trace_exp_near_eq`: `Tr(e^{P X P} P) = e^{tc} Tr(e^{-t PH₀P} P)` for `X = t(c - H₀)`.
* **`isSitePoly_thermalZ_local`**: if `Tr e^{-t_a H₀} - Tr(e^{-t_a PH₀P}P) ≤ ε Tr e^{-t_a H₀}` for
  every boundary, the far words of `𝔷_k` carry at most the fraction `n ε` of its `ℓ¹` weight.
* **`IsSitePoly.norm_sub_le_of_eqOn`**: two potentials that agree on the near sites give Taylor
  coefficients within `2 B' M^k`, `B'` the far weight and `M` a bound on the potentials.
-/

open Matrix NormedSpace Finset

namespace MellinAveraging.WhiteNoiseLimit

variable {N : ℕ}

/-! ### Monotonicity of words and commuting words -/

lemma mul_le_mul_entries {A A' B B' : Matrix (Fin N) (Fin N) ℝ} (hA' : ∀ i j, 0 ≤ A' i j)
    (hAA : ∀ i j, A' i j ≤ A i j) (hB' : ∀ i j, 0 ≤ B' i j) (hBB : ∀ i j, B' i j ≤ B i j)
    (i j : Fin N) : (A' * B') i j ≤ (A * B) i j := by
  rw [mul_apply, mul_apply]
  exact Finset.sum_le_sum fun l _ =>
    mul_le_mul (hAA i l) (hBB l j) (hB' l j) ((hA' i l).trans (hAA i l))

/-- Words are entrywise monotone in `X ≥ 0`. -/
lemma wordMat_mono {X X' : Matrix (Fin N) (Fin N) ℝ} (hX' : ∀ i j, 0 ≤ X' i j)
    (h : ∀ i j, X' i j ≤ X i j) :
    ∀ n k (x : Fin k → Fin N) (i j : Fin N), wordMat X' n k x i j ≤ wordMat X n k x i j
  | 0, 0, _, _, _ => le_rfl
  | 0, _ + 1, _, _, _ => le_rfl
  | n + 1, 0, x, i, j => mul_le_mul_entries hX' h (wordMat_nonneg X' hX' n 0 x)
      (wordMat_mono hX' h n 0 x) i j
  | n + 1, k + 1, x, i, j => by
    rw [wordMat, wordMat, Matrix.add_apply, Matrix.add_apply]
    exact add_le_add (mul_le_mul_entries hX' h (wordMat_nonneg X' hX' n (k + 1) x)
      (wordMat_mono hX' h n (k + 1) x) i j)
      (mul_le_mul_entries (siteProj_nonneg _) (fun _ _ => le_rfl)
        (wordMat_nonneg X' hX' n k _) (wordMat_mono hX' h n k _) i j)

lemma pow_nonneg_entries {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ m (i j : Fin N), 0 ≤ (A ^ m) i j
  | 0, i, j => by
    simp only [pow_zero, one_apply]
    split_ifs <;> norm_num
  | m + 1, i, j => by
    rw [pow_succ]
    exact mul_nonneg_entries (pow_nonneg_entries hA m) hA i j

lemma exp_nonneg_entries {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, 0 ≤ A i j) (i j : Fin N) :
    0 ≤ exp A i j :=
  (hasSum_exp_apply_real A i j).nonneg fun m =>
    mul_nonneg (by positivity) (pow_nonneg_entries hA m i j)

/-- Words in commuting letters: `W_{n,k}(X, Y) = C(n,k) X^{n-k} Y^k`. -/
lemma wordSum_comm {R : Type*} [CommRing R] (X Y : Matrix (Fin N) (Fin N) R)
    (h : Commute X Y) : ∀ n k, wordSum X Y n k = (n.choose k : R) • (X ^ (n - k) * Y ^ k)
  | 0, 0 => by simp [wordSum]
  | 0, _ + 1 => by simp [wordSum]
  | n + 1, 0 => by
    rw [wordSum, wordSum_comm X Y h n 0]
    simp [pow_succ']
  | n + 1, k + 1 => by
    rw [wordSum, wordSum_comm X Y h n (k + 1), wordSum_comm X Y h n k, Nat.choose_succ_succ',
      Nat.cast_add, add_smul, Nat.add_sub_add_right, mul_smul_comm, mul_smul_comm]
    have hY : Y * (X ^ (n - k) * Y ^ k) = X ^ (n - k) * Y ^ (k + 1) := by
      rw [← mul_assoc, ((h.symm).pow_right (n - k)).eq, mul_assoc, ← pow_succ']
    rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · rw [Nat.choose_eq_zero_of_lt hlt, hY]
      simp
    · have hX : X * (X ^ (n - (k + 1)) * Y ^ (k + 1)) = X ^ (n - k) * Y ^ (k + 1) := by
        rw [← mul_assoc, ← pow_succ']
        congr 2
        omega
      rw [hX, hY]
      abel

/-! ### The near projector -/

/-- The indicator of the near sites `Yᶜ`. -/
def nearInd (Y : Finset (Fin N)) (j : Fin N) : ℝ := if j ∈ Y then 0 else 1

/-- The projector onto the near sites `Yᶜ`. -/
def nearProj (Y : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℝ := diagonal (nearInd Y)

variable (Y : Finset (Fin N))

lemma nearInd_mul_self (j : Fin N) : nearInd Y j * nearInd Y j = nearInd Y j := by
  unfold nearInd
  split_ifs <;> norm_num

lemma nearInd_nonneg (j : Fin N) : 0 ≤ nearInd Y j := by
  unfold nearInd
  split_ifs <;> norm_num

lemma nearInd_le_one (j : Fin N) : nearInd Y j ≤ 1 := by
  unfold nearInd
  split_ifs <;> norm_num

lemma nearProj_mul_self : nearProj Y * nearProj Y = nearProj Y := by
  rw [nearProj, diagonal_mul_diagonal]
  congr 1
  funext j
  exact nearInd_mul_self Y j

lemma nearProj_pow : ∀ k, 1 ≤ k → nearProj Y ^ k = nearProj Y
  | 1, _ => pow_one _
  | k + 2, _ => by
    rw [pow_succ, nearProj_pow (k + 1) (by omega), nearProj_mul_self]

lemma near_compress_apply (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (nearProj Y * A * nearProj Y) i j = nearInd Y i * A i j * nearInd Y j := by
  simp [nearProj, diagonal_mul, mul_diagonal]

lemma commute_near_compress (A : Matrix (Fin N) (Fin N) ℝ) :
    Commute (nearProj Y * A * nearProj Y) (nearProj Y) := by
  unfold Commute SemiconjBy
  rw [mul_assoc, nearProj_mul_self, ← mul_assoc, ← mul_assoc, nearProj_mul_self]

/-- Summing the words over slot sequences that avoid `Y` is the word sum with `Y = P`. -/
lemma sum_avoid_wordMat (A : Matrix (Fin N) (Fin N) ℝ) (n k : ℕ) :
    ∑ x : Fin k → Fin N with ¬∃ r, x r ∈ Y, wordMat A n k x = wordSum A (nearProj Y) n k := by
  rw [nearProj, wordSum_diagonal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ∃ r, x r ∈ Y
  · obtain ⟨r, hr⟩ := hx
    have h0 : ∏ r, nearInd Y (x r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [nearInd, hr])
    rw [h0, zero_smul, ite_eq_right (not_not.mpr ⟨r, hr⟩)]
  · have h1 : ∏ r, nearInd Y (x r) = 1 := Finset.prod_eq_one fun r _ => by
      have : x r ∉ Y := fun h => hx ⟨r, h⟩
      simp [nearInd, this]
    rw [h1, one_smul, ite_eq_left hx]

/-! ### The far bound -/

lemma hasSum_trace_exp_mul (A Q : Matrix (Fin N) (Fin N) ℝ) :
    HasSum (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * trace (A ^ m * Q)) (trace (exp A * Q)) := by
  have h := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun l _ =>
    (hasSum_exp_apply_real A i l).mul_right (Q l i)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
  convert h using 1
  funext m
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma hasSum_choose_trace_mul (A Q : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * ((n.choose k : ℝ) * trace (A ^ (n - k) * Q)))
      (((k.factorial : ℝ))⁻¹ * trace (exp A * Q)) := by
  refine (hasSum_nat_add_iff' k).mp ?_
  have h0 : ∑ i ∈ range k, ((i.factorial : ℝ))⁻¹ *
      ((i.choose k : ℝ) * trace (A ^ (i - k) * Q)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
      simp
  rw [h0, sub_zero]
  convert (hasSum_trace_exp_mul A Q).mul_left ((k.factorial : ℝ))⁻¹ using 1
  funext m
  rw [Nat.add_sub_cancel]
  have hc' : ((m + k).choose k : ℝ) * (m.factorial : ℝ) * (k.factorial : ℝ) =
      ((m + k).factorial : ℝ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m k
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hcz : ((m + k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left k m)).ne'
  rw [← hc']
  field_simp

variable {Y}

/-- For each word length: the far words of `X` are dominated by the words of `X` minus the
words of the compression `PXP`. -/
lemma sum_far_trace_wordMat_le {X : Matrix (Fin N) (Fin N) ℝ} (hX : ∀ i j, 0 ≤ X i j)
    (n k : ℕ) :
    ∑ x : Fin k → Fin N with ∃ r, x r ∈ Y, trace (wordMat X n k x) ≤
      (n.choose k : ℝ) * trace (X ^ (n - k)) -
        (n.choose k : ℝ) * trace ((nearProj Y * X * nearProj Y) ^ (n - k) * nearProj Y ^ k) := by
  set X' := nearProj Y * X * nearProj Y with hX'def
  have hX'0 : ∀ i j, 0 ≤ X' i j := fun i j => by
    rw [hX'def, near_compress_apply]
    exact mul_nonneg (mul_nonneg (nearInd_nonneg Y i) (hX i j)) (nearInd_nonneg Y j)
  have hX'le : ∀ i j, X' i j ≤ X i j := fun i j => by
    rw [hX'def, near_compress_apply]
    have h1 := nearInd_nonneg Y i
    have h2 := nearInd_le_one Y i
    have h3 := nearInd_nonneg Y j
    have h4 := nearInd_le_one Y j
    have h5 := hX i j
    have : nearInd Y i * X i j ≤ X i j := by nlinarith
    calc nearInd Y i * X i j * nearInd Y j ≤ nearInd Y i * X i j * 1 :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg h1 h5)
      _ ≤ X i j := by linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin k → Fin N =>
    ∃ r, x r ∈ Y) (fun x => trace (wordMat X n k x))
  rw [sum_trace_wordMat] at hsplit
  have havoid : (n.choose k : ℝ) * trace (X' ^ (n - k) * nearProj Y ^ k) ≤
      ∑ x : Fin k → Fin N with ¬∃ r, x r ∈ Y, trace (wordMat X n k x) := by
    rw [← smul_eq_mul, ← trace_smul, ← wordSum_comm X' (nearProj Y) (commute_near_compress Y X),
      ← sum_avoid_wordMat, trace_sum]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
      wordMat_mono hX'0 hX'le n k x i i
  linarith

/-- **The far bound for the word coefficients**:
`Σ_{x far} c_k(x) ≤ (Tr e^X - Tr(e^{PXP} P))/k!`. -/
theorem far_wordCoeff_le {X : Matrix (Fin N) (Fin N) ℝ} (hX : ∀ i j, 0 ≤ X i j) (k : ℕ) :
    ∑ x : Fin k → Fin N with ∃ r, x r ∈ Y, wordCoeff X k x ≤
      ((k.factorial : ℝ))⁻¹ *
        (trace (exp X) - trace (exp (nearProj Y * X * nearProj Y) * nearProj Y)) := by
  set X' := nearProj Y * X * nearProj Y with hX'def
  have hX'0 : ∀ i j, 0 ≤ X' i j := fun i j => by
    rw [hX'def, near_compress_apply]
    exact mul_nonneg (mul_nonneg (nearInd_nonneg Y i) (hX i j)) (nearInd_nonneg Y j)
  -- first with `P^k`
  have h1 : ∑ x : Fin k → Fin N with ∃ r, x r ∈ Y, wordCoeff X k x ≤
      ((k.factorial : ℝ))⁻¹ * (trace (exp X) - trace (exp X' * nearProj Y ^ k)) := by
    have hL := hasSum_sum (s := Finset.univ.filter fun x : Fin k → Fin N => ∃ r, x r ∈ Y)
      fun x _ => (summable_wordCoeff hX k x).hasSum
    have hR := (hasSum_choose_trace X k).sub (hasSum_choose_trace_mul X' (nearProj Y ^ k) k)
    rw [← mul_sub] at hR
    refine hasSum_le (fun n => ?_) hL hR
    rw [← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (sum_far_trace_wordMat_le hX n k) (by positivity)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sub_le_sub_left ?_ _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, mul_one, Matrix.trace, Matrix.trace]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.diag, nearProj, mul_diagonal]
    have := exp_nonneg_entries hX'0 i i
    nlinarith [nearInd_le_one Y i]
  · rw [nearProj_pow Y k hk]

/-! ### Translation to `H₀`: the Dirichlet decoupling of the free operator -/

/-- `Tr_{Yᶜ} e^{-t H₀|_{Yᶜ}}`, written as `Tr(e^{-t PH₀P} P)`. -/
noncomputable def dirichletTrace (H₀ : Matrix (Fin N) (Fin N) ℝ) (Y : Finset (Fin N)) (t : ℝ) :
    ℝ :=
  trace (exp ((-t) • (nearProj Y * H₀ * nearProj Y)) * nearProj Y)

lemma near_shift_eq (H₀ : Matrix (Fin N) (Fin N) ℝ) (c t : ℝ) :
    nearProj Y * shiftMat H₀ c t * nearProj Y =
      diagonal (fun j => t * c * nearInd Y j) + (-t) • (nearProj Y * H₀ * nearProj Y) := by
  ext i j
  rw [near_compress_apply, Matrix.add_apply, Matrix.smul_apply, near_compress_apply]
  by_cases hij : i = j
  · subst hij
    simp only [shiftMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      diagonal_apply_eq, smul_eq_mul]
    have := nearInd_mul_self Y i
    linear_combination (t * c) * this
  · simp only [shiftMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
      diagonal_apply_ne _ hij, smul_eq_mul]
    ring

lemma trace_exp_near_eq (H₀ : Matrix (Fin N) (Fin N) ℝ) (c t : ℝ) :
    trace (exp (nearProj Y * shiftMat H₀ c t * nearProj Y) * nearProj Y) =
      Real.exp (t * c) * dirichletTrace H₀ Y t := by
  set B := (-t) • (nearProj Y * H₀ * nearProj Y)
  have hcomm : Commute (diagonal (fun j => t * c * nearInd Y j)) B := by
    have h1 : diagonal (fun j => t * c * nearInd Y j) = (t * c) • nearProj Y := by
      ext i j
      simp [nearProj, diagonal_apply]
    rw [h1]
    exact ((commute_near_compress Y H₀).symm.smul_left (t * c)).smul_right (-t)
  rw [near_shift_eq, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_diagonal, mul_assoc,
    Matrix.trace_mul_comm, mul_assoc]
  have hP : nearProj Y * diagonal (Real.exp ∘ fun j => t * c * nearInd Y j) =
      Real.exp (t * c) • nearProj Y := by
    ext i j
    simp only [nearProj, diagonal_mul_diagonal, Matrix.smul_apply, diagonal_apply,
      Function.comp, smul_eq_mul]
    split_ifs with h
    · subst h
      unfold nearInd
      split_ifs <;> simp
    · simp
  have hexp : (exp fun j => t * c * nearInd Y j) = Real.exp ∘ fun j => t * c * nearInd Y j := by
    funext j
    simp [Real.exp_eq_exp_ℝ]
  rw [hexp, hP, mul_smul_comm, trace_smul, smul_eq_mul, dirichletTrace]

variable {H₀ : Matrix (Fin N) (Fin N) ℝ} {c t : ℝ}

/-- The far bound in terms of the free operator: if the Dirichlet decoupling is a fraction `ε`
of the thermal trace, the far words carry at most the fraction `ε` of the word weight. -/
theorem far_wordCoeff_le_of_dirichlet (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (hc : ∀ j, H₀ j j ≤ c)
    (ht : 0 ≤ t) {ε : ℝ}
    (hloc : trace (exp ((-t) • H₀)) - dirichletTrace H₀ Y t ≤ ε * trace (exp ((-t) • H₀)))
    (k : ℕ) :
    ∑ x : Fin k → Fin N with ∃ r, x r ∈ Y, wordCoeff (shiftMat H₀ c t) k x ≤
      ε * (((k.factorial : ℝ))⁻¹ * trace (exp (shiftMat H₀ c t))) := by
  have hX := shiftMat_nonneg hH hc ht
  have h1 := far_wordCoeff_le (Y := Y) hX k
  rw [trace_exp_near_eq] at h1
  refine h1.trans ?_
  rw [trace_exp_neg_smul H₀ c t] at hloc
  set T := trace (exp (shiftMat H₀ c t))
  set D := dirichletTrace H₀ Y t
  have he : Real.exp (t * c) * Real.exp (-(t * c)) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (t * c) := Real.exp_pos _
  have key : T - Real.exp (t * c) * D ≤ ε * T := by
    have h2 := mul_le_mul_of_nonneg_left hloc hpos.le
    have e2 : Real.exp (t * c) * (Real.exp (-(t * c)) * T - D) = T - Real.exp (t * c) * D := by
      rw [mul_sub, ← mul_assoc, he, one_mul]
    have e3 : Real.exp (t * c) * (ε * (Real.exp (-(t * c)) * T)) = ε * T := by
      calc Real.exp (t * c) * (ε * (Real.exp (-(t * c)) * T))
          = ε * ((Real.exp (t * c) * Real.exp (-(t * c))) * T) := by ring
        _ = ε * T := by rw [he, one_mul]
    linarith
  calc ((k.factorial : ℝ))⁻¹ *
        (trace (exp (shiftMat H₀ c t)) - Real.exp (t * c) * dirichletTrace H₀ Y t)
      ≤ ((k.factorial : ℝ))⁻¹ * (ε * trace (exp (shiftMat H₀ c t))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- **Input I3, word level.** If for every boundary the Dirichlet decoupling of the free
operator outside `Y` is at most the fraction `ε` of its thermal trace,
`Tr e^{-t_a H₀} - Tr_{Yᶜ} e^{-t_a H₀|_{Yᶜ}} ≤ ε Tr e^{-t_a H₀}`, then the `k`-th Taylor
coefficient of `𝔷` is a site polynomial whose words with a slot in `Y` carry `ℓ¹` weight at
most `n ε (Σ_a t_a)^k/k! Π_a Tr e^{-t_a H₀}`. -/
theorem isSitePoly_thermalZ_local {n : ℕ} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (t : Fin n → ℝ)
    (ht : ∀ a, 0 ≤ t a) {ε : ℝ}
    (hloc : ∀ a, trace (exp ((-(t a)) • H₀)) - dirichletTrace H₀ Y (t a) ≤
      ε * trace (exp ((-(t a)) • H₀))) (k : ℕ) :
    IsSitePoly Y (fun V => PrimeNoise.taylorCoeff (thermalZ H₀ V t) k) k
      ((∑ a, t a) ^ k / k.factorial * ∏ a, trace (exp ((-(t a)) • H₀)))
      (n * ε * ((∑ a, t a) ^ k / k.factorial * ∏ a, trace (exp ((-(t a)) • H₀)))) :=
  isSitePoly_taylorCoeff_thermalZ hH (diag_le_shiftConst H₀) t ht Y
    (fun a k => far_wordCoeff_le_of_dirichlet hH (diag_le_shiftConst H₀) (ht a) (hloc a) k) k

/-- **Localization of a site polynomial**: two potentials that agree off `Y` and are bounded by
`M` give values within `2 M^k B'`, where `B'` is the far weight. -/
theorem IsSitePoly.norm_sub_le_of_eqOn {F : (Fin N → ℝ) → ℂ} {k : ℕ} {B B' : ℝ}
    (h : IsSitePoly Y F k B B') (V V' : Fin N → ℝ) (hVV : ∀ j, j ∉ Y → V j = V' j) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ j, |V j| ≤ M) (hM' : ∀ j, |V' j| ≤ M) :
    ‖F V - F V'‖ ≤ 2 * M ^ k * B' := by
  classical
  obtain ⟨w, -, hfar, hF⟩ := h
  rw [hF, hF, ← Finset.sum_sub_distrib]
  have hb : ∀ W : Fin N → ℝ, (∀ j, |W j| ≤ M) → ∀ x : Fin k → Fin N,
      ‖∏ r, (W (x r) : ℂ)‖ ≤ M ^ k := fun W hW x => by
    rw [norm_prod]
    calc ∏ r, ‖(W (x r) : ℂ)‖ ≤ ∏ _r : Fin k, M :=
          Finset.prod_le_prod₀ (fun r _ => norm_nonneg _) fun r _ => by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact hW _
      _ = M ^ k := by simp
  have hterm : ∀ x : Fin k → Fin N, ‖(w x : ℂ) * ∏ r, (V (x r) : ℂ) -
      (w x : ℂ) * ∏ r, (V' (x r) : ℂ)‖ ≤
        if ∃ r, x r ∈ Y then |w x| * (2 * M ^ k) else 0 := by
    intro x
    split_ifs with hx
    · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      linarith [hb V hM x, hb V' hM' x]
    · have : ∀ r, V (x r) = V' (x r) := fun r => hVV _ fun h => hx ⟨r, h⟩
      simp [this]
  calc ‖∑ x : Fin k → Fin N, ((w x : ℂ) * ∏ r, (V (x r) : ℂ) -
        (w x : ℂ) * ∏ r, (V' (x r) : ℂ))‖
      ≤ ∑ x : Fin k → Fin N, (if ∃ r, x r ∈ Y then |w x| * (2 * M ^ k) else 0) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hterm x)
    _ = (∑ x : Fin k → Fin N with ∃ r, x r ∈ Y, |w x|) * (2 * M ^ k) := by
        rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ B' * (2 * M ^ k) := mul_le_mul_of_nonneg_right hfar (by positivity)
    _ = 2 * M ^ k * B' := by ring

end MellinAveraging.WhiteNoiseLimit

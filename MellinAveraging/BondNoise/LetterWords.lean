import Mathlib
import MellinAveraging.WhiteNoiseLimit.WordExpansion
import MellinAveraging.TridiagDE.Model

/-!
# Word expansion with general nonnegative letters (bond noise)

`WordExpansion.lean` expands the thermal product in words built from `X = t(c - H₀) ≥ 0` and the
site projectors. For bond noise the coupling matrix is `Σ_l ξ_l P_l` with letters `P_l` that need
not be diagonal (e.g. `E_{j,j+1} + E_{j+1,j}`). Nothing in the expansion used diagonality: the
words `letterWord X P n k x` (`n - k` letters `X`, then the letters `P_{x_0}, …, P_{x_{k-1}}` in
this order) refine `wordSum X (Σ_l y_l P_l)` exactly as the site words refine `wordSum X diag(y)`,
and they are entrywise nonnegative when `X` and all `P_l` are.

If the coupling enters as `H₀ - z Σ_l ξ_l P_l`, then `-t(H₀ - zΣξP) = -tc + X + z Σ_l (tξ_l) P_l`
carries no sign, so every Taylor coefficient of `Π_a Tr e^{-t_a(H₀ - zΣξP)}` is a polynomial in
`ξ` with **nonnegative** `ξ`-independent weights.

## Main statements

* `letterWord`, `wordSum_letters`, `letterWord_nonneg`.
* `letterCoeff` (`Σ_n Tr W_{n,k}(x)/n! ≥ 0`) and `hasSum_trace_exp_letters`: the power series
  `Tr e^{X + z Σ_l y_l P_l} = Σ_k (Σ_x c_k(x) Π_r y_{x_r}) z^k` on all of `ℂ`.
* `differentiable_thermalZM`.
* **`thermalZM_letter_expansion`**.
-/

open Matrix NormedSpace Finset

namespace MellinAveraging.BondNoise

open MellinAveraging.WhiteNoiseLimit

variable {N : ℕ}

/-! ### Words in `X` and general letters -/

section Words

variable {R : Type*} [CommRing R] {Λ : Type*}

/-- Words with resolved letter slots: the sum of words with `n - k` letters `X` and the `k`
letters `P (x 0), …, P (x (k-1))` in this order. -/
def letterWord (X : Matrix (Fin N) (Fin N) R) (P : Λ → Matrix (Fin N) (Fin N) R) :
    (n k : ℕ) → (Fin k → Λ) → Matrix (Fin N) (Fin N) R
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | n + 1, 0, x => X * letterWord X P n 0 x
  | n + 1, k + 1, x => X * letterWord X P n (k + 1) x + P (x 0) * letterWord X P n k (Fin.tail x)

lemma sum_fin_succ_letter [Fintype Λ] {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : (Fin (k + 1) → Λ) → M) : ∑ x, f x = ∑ j, ∑ x' : Fin k → Λ, f (Fin.cons j x') := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Λ).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Letter refinement** of the binomial words:
`W_{n,k}(X, Σ_l y_l P_l) = Σ_x (Π_r y_{x_r}) W_{n,k}(x)`. -/
theorem wordSum_letters [Fintype Λ] (X : Matrix (Fin N) (Fin N) R)
    (P : Λ → Matrix (Fin N) (Fin N) R) (y : Λ → R) :
    ∀ n k, wordSum X (∑ l, y l • P l) n k =
      ∑ x : Fin k → Λ, (∏ r, y (x r)) • letterWord X P n k x
  | 0, 0 => by simp [wordSum, letterWord]
  | 0, _ + 1 => by simp [wordSum, letterWord]
  | n + 1, 0 => by
    rw [wordSum, wordSum_letters X P y n 0]
    simp [letterWord]
  | n + 1, k + 1 => by
    rw [wordSum, wordSum_letters X P y n (k + 1), wordSum_letters X P y n k]
    simp only [letterWord, smul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_smul_comm]
    congr 1
    rw [sum_fin_succ_letter]
    simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.tail_cons, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [mul_comm]

/-- With all letter values `1`: the binomial words of `X` and `S = Σ_l P_l`. -/
lemma wordSum_sum_letters [Fintype Λ] (X : Matrix (Fin N) (Fin N) R)
    (P : Λ → Matrix (Fin N) (Fin N) R) (n k : ℕ) :
    wordSum X (∑ l, P l) n k = ∑ x : Fin k → Λ, letterWord X P n k x := by
  simpa using wordSum_letters X P (fun _ => (1 : R)) n k

lemma letterWord_eq_zero (X : Matrix (Fin N) (Fin N) R) (P : Λ → Matrix (Fin N) (Fin N) R) :
    ∀ n k (x : Fin k → Λ), n < k → letterWord X P n k x = 0
  | 0, 0, _, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _, _ => rfl
  | n + 1, 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, x, h => by
    rw [letterWord, letterWord_eq_zero X P n (k + 1) x (by omega),
      letterWord_eq_zero X P n k (Fin.tail x) (by omega)]
    simp

lemma letterWord_map {S : Type*} [CommRing S] (f : R →+* S) (X : Matrix (Fin N) (Fin N) R)
    (P : Λ → Matrix (Fin N) (Fin N) R) :
    ∀ n k (x : Fin k → Λ),
      letterWord (X.map f) (fun l => (P l).map f) n k x = (letterWord X P n k x).map f
  | 0, 0, _ => by simp [letterWord]
  | 0, _ + 1, _ => by simp [letterWord]
  | n + 1, 0, x => by rw [letterWord, letterWord, Matrix.map_mul, letterWord_map f X P n 0 x]
  | n + 1, k + 1, x => by
    rw [letterWord, letterWord, Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_mul,
      letterWord_map f X P n (k + 1) x, letterWord_map f X P n k (Fin.tail x)]

lemma letterWord_map_ofReal (X : Matrix (Fin N) (Fin N) ℝ) (P : Λ → Matrix (Fin N) (Fin N) ℝ)
    (n k : ℕ) (x : Fin k → Λ) :
    letterWord (X.map (fun a : ℝ => (a : ℂ))) (fun l => (P l).map (fun a : ℝ => (a : ℂ))) n k x =
      (letterWord X P n k x).map (fun a : ℝ => (a : ℂ)) :=
  letterWord_map Complex.ofRealHom X P n k x

end Words

/-! ### Nonnegativity and the real coefficients -/

section Real

variable {Λ : Type*} {X : Matrix (Fin N) (Fin N) ℝ} {P : Λ → Matrix (Fin N) (Fin N) ℝ}

lemma letterWord_nonneg (hX : ∀ i j, 0 ≤ X i j) (hP : ∀ l i j, 0 ≤ P l i j) :
    ∀ n k (x : Fin k → Λ) (i j : Fin N), 0 ≤ letterWord X P n k x i j
  | 0, 0, _, i, j => by
    simp only [letterWord, Matrix.one_apply]
    split_ifs <;> norm_num
  | 0, _ + 1, _, _, _ => le_refl 0
  | n + 1, 0, x, i, j => mul_nonneg_entries hX (letterWord_nonneg hX hP n 0 x) i j
  | n + 1, k + 1, x, i, j => by
    rw [letterWord, Matrix.add_apply]
    exact add_nonneg (mul_nonneg_entries hX (letterWord_nonneg hX hP n (k + 1) x) i j)
      (mul_nonneg_entries (hP _) (letterWord_nonneg hX hP n k (Fin.tail x)) i j)

lemma trace_letterWord_nonneg (hX : ∀ i j, 0 ≤ X i j) (hP : ∀ l i j, 0 ≤ P l i j) (n k : ℕ)
    (x : Fin k → Λ) : 0 ≤ trace (letterWord X P n k x) :=
  trace_nonneg_of_entries (letterWord_nonneg hX hP n k x)

variable (X P) in
/-- The letter word coefficient `c_k(x) = Σ_n Tr W_{n,k}(x) / n!`. -/
noncomputable def letterCoeff (k : ℕ) (x : Fin k → Λ) : ℝ :=
  ∑' n : ℕ, ((n.factorial : ℝ))⁻¹ * trace (letterWord X P n k x)

lemma letterCoeff_nonneg (hX : ∀ i j, 0 ≤ X i j) (hP : ∀ l i j, 0 ≤ P l i j) (k : ℕ)
    (x : Fin k → Λ) : 0 ≤ letterCoeff X P k x :=
  tsum_nonneg fun n => mul_nonneg (by positivity) (trace_letterWord_nonneg hX hP n k x)

variable [Fintype Λ]

/-- Every word is dominated by the full power: `Tr W_{n,k}(x) ≤ Tr (X + Σ_l P_l)^n`. -/
lemma trace_letterWord_le (hX : ∀ i j, 0 ≤ X i j) (hP : ∀ l i j, 0 ≤ P l i j) (n k : ℕ)
    (x : Fin k → Λ) : trace (letterWord X P n k x) ≤ trace ((X + ∑ l, P l) ^ n) := by
  have h := pow_add_smul_eq X (∑ l, P l) (1 : ℝ) n (n + k + 1) (by omega)
  rw [one_smul] at h
  rw [h, trace_sum]
  simp only [one_pow, one_smul, wordSum_sum_letters, trace_sum]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun k' => ∑ x' : Fin k' → Λ, trace (letterWord X P n k' x'))
    (fun k' _ => Finset.sum_nonneg fun x' _ => trace_letterWord_nonneg hX hP n k' x')
    (Finset.mem_range.mpr (by omega : k < n + k + 1)))
  exact Finset.single_le_sum (f := fun x' => trace (letterWord X P n k x'))
    (fun x' _ => trace_letterWord_nonneg hX hP n k x') (Finset.mem_univ x)

lemma summable_letterCoeff (hX : ∀ i j, 0 ≤ X i j) (hP : ∀ l i j, 0 ≤ P l i j) (k : ℕ)
    (x : Fin k → Λ) :
    Summable fun n : ℕ => ((n.factorial : ℝ))⁻¹ * trace (letterWord X P n k x) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (trace_letterWord_nonneg hX hP n k x))
    (fun n => mul_le_mul_of_nonneg_left (trace_letterWord_le hX hP n k x) (by positivity))
    (hasSum_trace_exp_real (X + ∑ l, P l)).summable

end Real

/-! ### The power-series identity for one thermal trace -/

section Complex

variable {Λ : Type*} [Fintype Λ]

/-- **The letter word expansion of one thermal trace**: for `X ≥ 0`, `P_l ≥ 0` entrywise and real
letter values `y`, `Tr e^{X + z Σ_l y_l P_l} = Σ_k (Σ_x c_k(x) Π_r y_{x_r}) z^k` for every
complex `z`. -/
theorem hasSum_trace_exp_letters {X : Matrix (Fin N) (Fin N) ℝ} (hX : ∀ i j, 0 ≤ X i j)
    {P : Λ → Matrix (Fin N) (Fin N) ℝ} (hP : ∀ l i j, 0 ≤ P l i j) (y : Λ → ℝ) (z : ℂ) :
    HasSum (fun k => (∑ x : Fin k → Λ, (letterCoeff X P k x : ℂ) * ∏ r, (y (x r) : ℂ)) * z ^ k)
      (trace (exp (X.map (fun a : ℝ => (a : ℂ)) +
        z • ∑ l, (y l : ℂ) • (P l).map (fun a : ℝ => (a : ℂ))))) := by
  set Xc := X.map (fun a : ℝ => (a : ℂ)) with hXc
  set Dc : Matrix (Fin N) (Fin N) ℂ := ∑ l, (y l : ℂ) • (P l).map (fun a : ℝ => (a : ℂ))
    with hDc
  set a : ℕ × ℕ → ℂ := fun p => ((p.1.factorial : ℂ))⁻¹ *
    (z ^ p.2 * ∑ x : Fin p.2 → Λ,
      (∏ r, (y (x r) : ℂ)) * ((trace (letterWord X P p.1 p.2 x) : ℝ) : ℂ)) with ha
  set M : ℝ := ∑ l, |y l| with hMdef
  set s : ℝ := ‖z‖ * M with hsdef
  set b : ℕ × ℕ → ℝ := fun p => ((p.1.factorial : ℝ))⁻¹ *
    (s ^ p.2 * ∑ x : Fin p.2 → Λ, trace (letterWord X P p.1 p.2 x)) with hb
  have hM : ∀ l, |y l| ≤ M := fun l =>
    Finset.single_le_sum (f := fun l => |y l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hs0 : 0 ≤ s := mul_nonneg (norm_nonneg _) hM0
  have htr : ∀ n k (x : Fin k → Λ), 0 ≤ trace (letterWord X P n k x) := fun n k x =>
    trace_letterWord_nonneg hX hP n k x
  have hb0 : 0 ≤ b := fun p => mul_nonneg (by positivity)
    (mul_nonneg (pow_nonneg hs0 _) (Finset.sum_nonneg fun x _ => htr _ _ x))
  have hab : ∀ p, ‖a p‖ ≤ b p := by
    intro p
    have h1 : ‖∑ x : Fin p.2 → Λ,
        (∏ r, (y (x r) : ℂ)) * ((trace (letterWord X P p.1 p.2 x) : ℝ) : ℂ)‖ ≤
        M ^ p.2 * ∑ x : Fin p.2 → Λ, trace (letterWord X P p.1 p.2 x) := by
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
          ‖∑ x : Fin p.2 → Λ,
            (∏ r, (y (x r) : ℂ)) * ((trace (letterWord X P p.1 p.2 x) : ℝ) : ℂ)‖) := by
          rw [ha, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_pow]
      _ ≤ ((p.1.factorial : ℝ))⁻¹ * (‖z‖ ^ p.2 *
          (M ^ p.2 * ∑ x : Fin p.2 → Λ, trace (letterWord X P p.1 p.2 x))) := by gcongr
      _ = b p := by
          rw [hb]
          show _ = _ * ((‖z‖ * M) ^ p.2 * _)
          rw [mul_pow]
          ring
  have hfinb : ∀ n k, n < k → b (n, k) = 0 := by
    intro n k h
    rw [hb]
    simp [letterWord_eq_zero X P n k _ h]
  have hrow : ∀ n, HasSum (fun k => b (n, k))
      (((n.factorial : ℝ))⁻¹ * trace ((X + s • ∑ l, P l) ^ n)) := by
    intro n
    have : HasSum (fun k => b (n, k)) (∑ k ∈ range (n + 1), b (n, k)) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => hfinb n k (by simpa using hk))
    convert this using 1
    rw [pow_add_smul_eq X _ s n (n + 1) (lt_add_one n), trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wordSum_sum_letters, trace_smul, trace_sum, hb]
    simp
  have hbs : Summable b := (summable_prod_of_nonneg hb0).mpr ⟨fun n => (hrow n).summable,
    (hasSum_trace_exp_real _).summable.congr fun n => ((hrow n).tsum_eq).symm⟩
  have has : Summable a := Summable.of_norm_bounded hbs hab
  have hfib1 : ∀ n, HasSum (fun k => a (n, k))
      (((n.factorial : ℂ))⁻¹ * trace ((Xc + z • Dc) ^ n)) := by
    intro n
    have hz : ∀ k ∉ range (n + 1), a (n, k) = 0 := fun k hk => by
      rw [ha]
      simp [letterWord_eq_zero X P n k _ (by simpa using hk)]
    have : HasSum (fun k => a (n, k)) (∑ k ∈ range (n + 1), a (n, k)) :=
      hasSum_sum_of_ne_finset_zero hz
    convert this using 1
    rw [pow_add_smul_eq Xc Dc z n (n + 1) (lt_add_one n), trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hDc, wordSum_letters, Finset.smul_sum, trace_sum, ha]
    simp only [trace_smul, smul_eq_mul, hXc,
      letterWord_map_ofReal, trace_map_ofReal,
      Finset.mul_sum]
  have htot : ∑' p, a p = trace (exp (Xc + z • Dc)) :=
    (has.hasSum.prod_fiberwise hfib1).unique (hasSum_trace_exp_complex _)
  have hswap : HasSum (a ∘ Equiv.prodComm ℕ ℕ) (∑' p, a p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr has.hasSum
  have hfib2 : ∀ k, HasSum (fun n => (a ∘ Equiv.prodComm ℕ ℕ) (k, n))
      ((∑ x : Fin k → Λ, (letterCoeff X P k x : ℂ) * ∏ r, (y (x r) : ℂ)) * z ^ k) := by
    intro k
    have hx : ∀ x : Fin k → Λ, HasSum (fun n : ℕ =>
        ((((n.factorial : ℝ))⁻¹ * trace (letterWord X P n k x) : ℝ) : ℂ))
        (letterCoeff X P k x : ℂ) :=
      fun x => Complex.hasSum_ofReal.mpr (summable_letterCoeff hX hP k x).hasSum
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

/-! ### One thermal trace with letters -/

section OneTrace

open PrimeNoise

/-- One thermal trace of `H₀ + zM` at complex coupling, `Tr e^{-t(H₀ + zM)}`. -/
noncomputable def traceExpM (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  trace (exp ((-(t : ℂ)) • (H₀.map (fun x : ℝ => (x : ℂ)) + z • M.map (fun x : ℝ => (x : ℂ)))))

lemma thermalZM_eq_prod {n : ℕ} (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : Fin n → ℝ) :
    TridiagDE.thermalZM H₀ M t = fun z => ∏ a, traceExpM H₀ M (t a) z := rfl

section Analytic

open scoped Matrix.Norms.Operator

lemma differentiable_traceExpM (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Differentiable ℂ (traceExpM H₀ M t) := by
  have hexp : ∀ X : Matrix (Fin N) (Fin N) ℂ, DifferentiableAt ℂ exp X := fun X =>
    ((exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := Matrix (Fin N) (Fin N) ℂ)).analyticAt_of_mem
      (by simp)).differentiableAt
  have htr : Differentiable ℂ (fun X : Matrix (Fin N) (Fin N) ℂ => trace X) :=
    (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℂ ℂ)).differentiable
  intro z
  have haff : DifferentiableAt ℂ (fun z : ℂ => (-(t : ℂ)) • (H₀.map (fun x : ℝ => (x : ℂ)) +
      z • M.map (fun x : ℝ => (x : ℂ)))) z := by fun_prop
  exact (htr _).comp z ((hexp _).comp z haff)

end Analytic

/-- The thermal product `Π_a Tr e^{-t_a(H₀ + zM)}` is entire. -/
theorem differentiable_thermalZM {n : ℕ} (H₀ M : Matrix (Fin N) (Fin N) ℝ) (t : Fin n → ℝ) :
    Differentiable ℂ (TridiagDE.thermalZM H₀ M t) := by
  rw [thermalZM_eq_prod]
  exact Differentiable.fun_finsetProd fun a _ => differentiable_traceExpM H₀ M (t a)

/-- With `M = -Q`: `-t(H₀ - zQ) = -tc + X + z (tQ)`, `X = t(c - H₀)`. -/
lemma neg_smul_neg_coupling_eq (H₀ Q : Matrix (Fin N) (Fin N) ℝ) (c t : ℝ) (z : ℂ) :
    (-(t : ℂ)) • (H₀.map (fun x : ℝ => (x : ℂ)) + z • (-Q).map (fun x : ℝ => (x : ℂ))) =
      (-((t * c : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        ((shiftMat H₀ c t).map (fun x : ℝ => (x : ℂ)) +
          z • (t • Q).map (fun x : ℝ => (x : ℂ))) := by
  ext i j
  simp only [shiftMat, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.map_apply, Matrix.neg_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

variable {Λ : Type*}

/-- The weights of one thermal trace: `w_k(x) = e^{-tc} t^k c_k(x) ≥ 0` with `X = t(c - H₀)`. -/
noncomputable def letterWeight (H₀ : Matrix (Fin N) (Fin N) ℝ) (P : Λ → Matrix (Fin N) (Fin N) ℝ)
    (c t : ℝ) (k : ℕ) (x : Fin k → Λ) : ℝ :=
  Real.exp (-(t * c)) * t ^ k * letterCoeff (shiftMat H₀ c t) P k x

variable {H₀ : Matrix (Fin N) (Fin N) ℝ} {P : Λ → Matrix (Fin N) (Fin N) ℝ} {c t : ℝ}

lemma letterWeight_nonneg (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (hc : ∀ j, H₀ j j ≤ c) (ht : 0 ≤ t)
    (hP : ∀ l i j, 0 ≤ P l i j) (k : ℕ) (x : Fin k → Λ) : 0 ≤ letterWeight H₀ P c t k x :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht k))
    (letterCoeff_nonneg (shiftMat_nonneg hH hc ht) hP k x)

variable [Fintype Λ]

lemma map_ofReal_sum_letters (P : Λ → Matrix (Fin N) (Fin N) ℝ) (y : Λ → ℝ) :
    (∑ l, y l • P l).map (fun x : ℝ => (x : ℂ)) =
      ∑ l, (y l : ℂ) • (P l).map (fun x : ℝ => (x : ℂ)) := by
  ext i j
  simp [Matrix.sum_apply]

/-- **Letter word expansion of one thermal trace** as a power series in the coupling. -/
theorem hasSum_traceExpM_letters (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (hc : ∀ j, H₀ j j ≤ c)
    (ht : 0 ≤ t) (hP : ∀ l i j, 0 ≤ P l i j) (ξ : Λ → ℝ) (z : ℂ) :
    HasSum (fun k => (∑ x : Fin k → Λ, (letterWeight H₀ P c t k x : ℂ) *
      ∏ r, (ξ (x r) : ℂ)) * z ^ k) (traceExpM H₀ (-(∑ l, ξ l • P l)) t z) := by
  have hQ : t • ∑ l, ξ l • P l = ∑ l, (t * ξ l) • P l := by
    rw [Finset.smul_sum]
    simp only [smul_smul]
  rw [traceExpM, neg_smul_neg_coupling_eq H₀ _ c t z, exp_smul_one_add_complex, trace_smul,
    smul_eq_mul, hQ, map_ofReal_sum_letters]
  have h := (hasSum_trace_exp_letters (shiftMat_nonneg hH hc ht) hP (fun l => t * ξ l) z).mul_left
    (Complex.exp (-((t * c : ℝ) : ℂ)))
  convert h using 1
  funext k
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [letterWeight]
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **Identification with `taylorCoeff`** for one thermal trace. -/
theorem taylorCoeff_traceExpM_letters (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0) (hc : ∀ j, H₀ j j ≤ c)
    (ht : 0 ≤ t) (hP : ∀ l i j, 0 ≤ P l i j) (ξ : Λ → ℝ) (k : ℕ) :
    taylorCoeff (traceExpM H₀ (-(∑ l, ξ l • P l)) t) k =
      ∑ x : Fin k → Λ, (letterWeight H₀ P c t k x : ℂ) * ∏ r, (ξ (x r) : ℂ) :=
  taylorCoeff_eq_of_hasSum (differentiable_traceExpM _ _ t) _
    (fun z => hasSum_traceExpM_letters hH hc ht hP ξ z) k

end OneTrace

/-! ### Letter polynomials with nonnegative weights -/

section LetterPoly

variable {Λ : Type*} [Fintype Λ]

/-- `F` is a homogeneous polynomial of degree `k` in the letter values `ξ`,
`F(ξ) = Σ_x w(x) Π_r ξ_{x_r}`, with nonnegative weights independent of `ξ`. -/
def IsLetterPoly (F : (Λ → ℝ) → ℂ) (k : ℕ) : Prop :=
  ∃ w : (Fin k → Λ) → ℝ, (∀ x, 0 ≤ w x) ∧ ∀ ξ, F ξ = ∑ x, (w x : ℂ) * ∏ r, (ξ (x r) : ℂ)

lemma IsLetterPoly.congr {F G : (Λ → ℝ) → ℂ} {k : ℕ} (h : IsLetterPoly F k)
    (hFG : ∀ ξ, F ξ = G ξ) : IsLetterPoly G k := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨w, h1, fun ξ => (hFG ξ).symm.trans (h2 ξ)⟩

lemma IsLetterPoly.cast {F : (Λ → ℝ) → ℂ} {k k' : ℕ} (h : IsLetterPoly F k) (hk : k = k') :
    IsLetterPoly F k' := by
  subst hk
  exact h

lemma isLetterPoly_zero (k : ℕ) : IsLetterPoly (fun _ : Λ → ℝ => (0 : ℂ)) k :=
  ⟨0, fun _ => le_rfl, fun ξ => by simp⟩

lemma isLetterPoly_one : IsLetterPoly (fun _ : Λ → ℝ => (1 : ℂ)) 0 :=
  ⟨fun _ => 1, fun _ => zero_le_one, fun ξ => by simp⟩

lemma IsLetterPoly.add {F G : (Λ → ℝ) → ℂ} {k : ℕ} (hF : IsLetterPoly F k)
    (hG : IsLetterPoly G k) : IsLetterPoly (fun ξ => F ξ + G ξ) k := by
  obtain ⟨w₁, h₁, hF⟩ := hF
  obtain ⟨w₂, h₂, hG⟩ := hG
  refine ⟨w₁ + w₂, fun x => add_nonneg (h₁ x) (h₂ x), fun ξ => ?_⟩
  show F ξ + G ξ = _
  rw [hF, hG, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.add_apply, Complex.ofReal_add]
  ring

lemma IsLetterPoly.sum {ι : Type*} (s : Finset ι) {F : ι → (Λ → ℝ) → ℂ} {k : ℕ}
    (h : ∀ i ∈ s, IsLetterPoly (F i) k) : IsLetterPoly (fun ξ => ∑ i ∈ s, F i ξ) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLetterPoly_zero (Λ := Λ) k
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma sum_fin_add_letter {M : Type*} [AddCommMonoid M] {i j : ℕ} (g : (Fin (i + j) → Λ) → M) :
    ∑ x, g x = ∑ y : Fin i → Λ, ∑ z : Fin j → Λ, g (Fin.append y z) := by
  rw [← (Fin.appendEquiv i j).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Products of letter polynomials**: degrees add and the weights stay nonnegative. -/
lemma IsLetterPoly.mul {F G : (Λ → ℝ) → ℂ} {i j : ℕ} (hF : IsLetterPoly F i)
    (hG : IsLetterPoly G j) : IsLetterPoly (fun ξ => F ξ * G ξ) (i + j) := by
  obtain ⟨w₁, h₁, hF⟩ := hF
  obtain ⟨w₂, h₂, hG⟩ := hG
  set w : (Fin (i + j) → Λ) → ℝ :=
    fun x => w₁ (fun r => x (Fin.castAdd j r)) * w₂ (fun r => x (Fin.natAdd i r)) with hw
  have happ : ∀ y z, w (Fin.append y z) = w₁ y * w₂ z := fun y z => by simp [hw]
  refine ⟨w, fun x => mul_nonneg (h₁ _) (h₂ _), fun ξ => ?_⟩
  show F ξ * G ξ = _
  rw [hF, hG, Finset.sum_mul_sum, sum_fin_add_letter]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [happ, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Complex.ofReal_mul]
  ring

end LetterPoly

/-! ### Products of thermal traces -/

section Product

open PrimeNoise

variable {Λ : Type*} [Fintype Λ] {H₀ : Matrix (Fin N) (Fin N) ℝ} {c : ℝ}

/-- **Products of thermal traces as letter polynomials** (induction over the set of
boundaries, Leibniz rule at each step). -/
theorem isLetterPoly_taylorCoeff_prod {n : ℕ} (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    (hc : ∀ j, H₀ j j ≤ c) (P : Λ → Matrix (Fin N) (Fin N) ℝ) (hP : ∀ l i j, 0 ≤ P l i j)
    (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) (s : Finset (Fin n)) (k : ℕ) :
    IsLetterPoly (fun ξ => taylorCoeff
      (fun z => ∏ a ∈ s, traceExpM H₀ (-(∑ l, ξ l • P l)) (t a) z) k) k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact isLetterPoly_one.congr fun ξ => by
        rw [taylorCoeff_const_one]
        simp
    · exact (isLetterPoly_zero k).congr fun ξ => by
        rw [taylorCoeff_const_one, ite_eq_right hk.ne']
  | insert a s ha ih =>
    have hmul : ∀ ξ : Λ → ℝ, taylorCoeff
        (fun z => ∏ b ∈ insert a s, traceExpM H₀ (-(∑ l, ξ l • P l)) (t b) z) k =
        ∑ i ∈ range (k + 1), taylorCoeff (traceExpM H₀ (-(∑ l, ξ l • P l)) (t a)) i *
          taylorCoeff (fun z => ∏ b ∈ s, traceExpM H₀ (-(∑ l, ξ l • P l)) (t b) z) (k - i) := by
      intro ξ
      have hprod : (fun z => ∏ b ∈ insert a s, traceExpM H₀ (-(∑ l, ξ l • P l)) (t b) z) =
          fun z => traceExpM H₀ (-(∑ l, ξ l • P l)) (t a) z *
            ∏ b ∈ s, traceExpM H₀ (-(∑ l, ξ l • P l)) (t b) z :=
        funext fun z => Finset.prod_insert ha
      rw [hprod, taylorCoeff_mul (differentiable_traceExpM _ _ _)
        (Differentiable.fun_finsetProd fun b _ => differentiable_traceExpM _ _ _)]
    have hterm : ∀ i ∈ range (k + 1), IsLetterPoly (fun ξ =>
        taylorCoeff (traceExpM H₀ (-(∑ l, ξ l • P l)) (t a)) i *
          taylorCoeff (fun z => ∏ b ∈ s, traceExpM H₀ (-(∑ l, ξ l • P l)) (t b) z) (k - i)) k := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : IsLetterPoly (fun ξ => taylorCoeff (traceExpM H₀ (-(∑ l, ξ l • P l)) (t a)) i) i :=
        ⟨letterWeight H₀ P c (t a) i, letterWeight_nonneg hH hc (ht a) hP i,
          fun ξ => taylorCoeff_traceExpM_letters hH hc (ht a) hP ξ i⟩
      exact (h1.mul (ih (k - i))).cast (by omega)
    exact (IsLetterPoly.sum (range (k + 1)) hterm).congr fun ξ => (hmul ξ).symm

end Product

/-- **Letter word expansion.** For `H₀` with nonpositive off-diagonal entries, entrywise
nonnegative letters `P l`, and `t_a ≥ 0`, the Taylor coefficients in `z` of
`Π_a Tr e^{-t_a (H₀ - z Σ_l ξ_l P_l)}` are polynomials in `ξ` with nonnegative weights
independent of `ξ`. -/
theorem thermalZM_letter_expansion {N n : ℕ} {Λ : Type*} [Fintype Λ]
    (H₀ : Matrix (Fin N) (Fin N) ℝ) (hH : ∀ j k, j ≠ k → H₀ j k ≤ 0)
    (P : Λ → Matrix (Fin N) (Fin N) ℝ) (hP : ∀ l i j, 0 ≤ P l i j)
    (t : Fin n → ℝ) (ht : ∀ a, 0 ≤ t a) :
    ∃ w : (k : ℕ) → (Fin k → Λ) → ℝ, (∀ k x, 0 ≤ w k x) ∧
      ∀ (ξ : Λ → ℝ) (k : ℕ),
        PrimeNoise.taylorCoeff (TridiagDE.thermalZM H₀ (-(∑ l, ξ l • P l)) t) k =
          ∑ x : Fin k → Λ, (w k x : ℂ) * ∏ r, (ξ (x r) : ℂ) := by
  have h : ∀ k, ∃ w : (Fin k → Λ) → ℝ, (∀ x, 0 ≤ w x) ∧ ∀ ξ : Λ → ℝ,
      PrimeNoise.taylorCoeff
        (fun z => ∏ a ∈ Finset.univ, traceExpM H₀ (-(∑ l, ξ l • P l)) (t a) z) k =
        ∑ x : Fin k → Λ, (w x : ℂ) * ∏ r, (ξ (x r) : ℂ) := fun k =>
    isLetterPoly_taylorCoeff_prod hH (diag_le_shiftConst H₀) P hP t ht Finset.univ k
  choose w hw0 hw using h
  exact ⟨w, hw0, fun ξ k => by rw [thermalZM_eq_prod]; exact hw k ξ⟩

end MellinAveraging.BondNoise

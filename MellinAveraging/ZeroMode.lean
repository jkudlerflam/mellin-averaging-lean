import Mathlib
import MellinAveraging.QuasiRandom
import MellinAveraging.PhaseWick.Trace

/-!
# The zero mode of the prime-phase observable is Gaussian (§4.3)

The paper (§4.3, after eq:MFph-MPiFph) identifies the zero mode `Π₀F_B` — the average of
`F_B(θ) = ∏_{a∈B} Tr exp[t_a(D(θ) - 2√L)]` over independent uniform phases — with the GUE thermal
moment `⟨F_B⟩_GUE` up to a power of `L`: "for a product of entries of total degree `q`, the
uniform-phase average has the same Wick pairings as independent Gaussian entries except when two
pairs reuse the same phase label … the relative collision correction is `q²/P_L`".

## The argument formalized here
At positive temperature (`t_a ≥ 0`) every word in the expansion of `F_B` has a nonnegative phase
average and a nonnegative Wick sum, and path by path
`0 ≤ ⟨w⟩_GUE - ⟨w⟩_θ ≤ C(N/2, 2)/P · ⟨w⟩_GUE` (`N` = degree of the word;
`PhaseWick.traceWord_bounds`).  The comparison is *multiplicative*, so it can be summed over
*all* degrees with the nonnegative weights `∏_a e^{-t_a s} t_a^{q_a}/q_a!` — no truncation in `q`
is needed.  The weight `N² ≤ (2/(eε))² e^{εN}` is absorbed by raising the temperatures by the
factor `e^ε`, which costs `e^{s Σt (e^ε - 1)}`; with `ε = 1/(1 + sΣt)` this is `O(1)`, and the
total error is `O((sΣt)²/P) · ⟨F_B⟩_GUE` at temperatures in `[β, 3β]`.

At the paper's scales `t_a = β_a (2/u_L)^{2/3} L^{1/6}`, `s = 2√L`, `P = L³`: `sΣt = O(L^{2/3})`,
so the error is `O(L^{4/3}/L³) = O(L^{-5/3})` times the GUE thermal moment.  **The paper's claim
holds with `c = 5/3`**, given that the GUE thermal moments are `O(u_L^A)` (input).

## Main results
* `hasSum_prod_fin`: products of `K` absolutely convergent series.
* `hasSum_trace_exp_shift`: `Tr exp(t(M - s)) = ∑_q e^{-ts} t^q/q! Tr M^q`.
* `prod_trace_pow_eq_traceWord'`, `gueMoment`, `phaseMoment`, `integral_prod_trace_pow`,
  `phaseMoment_bounds`: `E_θ ∏_c Tr D^{q_c}` vs. the GUE Wick sum `E_GUE ∏_c Tr G^{q_c}`
  (`PhaseWick.gueWick`), `0 ≤ phase ≤ GUE`, `GUE - phase ≤ C(N/2,2)/P · GUE`.
* `phaseThermal`, `gueThermal`, `hasSum_phaseThermal`: `Π₀F_B` (the uniform-phase average of the
  matrix-exponential observable) is the weighted sum of phase moments.
* `gueThermal_sub_phaseThermal_le`: the exact finite-`L` comparison
  `0 ≤ ⟨F⟩_GUE - Π₀F ≤ (1/(8P)) (2/(eε))² e^{sΣt(e^ε - 1)} ⟨F⟩_GUE(t e^ε)`.
* `zeroMode_gaussian`: at the paper's thermal coefficients,
  `|Π₀F_B - ⟨F_B⟩_GUE| ≤ C' u_L^A L^{-5/3}`.

## Input
`zeroMode_gaussian` assumes that the GUE thermal moments (defined by the Wick expansion
`PhaseWick.gueWick`) converge and are `≤ C u_L^A` for temperatures in `[β, 3β]` (the paper's
App. A bound on Gaussian thermal moments).  Only real (positive) temperatures are covered: for
complex `t_a` (the plateau, eq:tL) the positivity used here fails and the paper uses a
replacement argument instead.
-/

open Finset MeasureTheory Filter Topology Matrix

noncomputable section

namespace MellinAveraging.ZeroMode

open MellinAveraging.QuasiRandom MellinAveraging.PhaseWick

/-! ## Products of absolutely convergent series -/

/-- **Products of `K` absolutely convergent series**:
`∏_c ∑_n a_c(n) = ∑_{q : Fin K → ℕ} ∏_c a_c(q_c)`, absolutely. -/
theorem hasSum_prod_fin (K : ℕ) :
    ∀ (a : Fin K → ℕ → ℂ) (S : Fin K → ℂ), (∀ c, HasSum (a c) (S c)) →
      (∀ c, Summable fun n => ‖a c n‖) →
      HasSum (fun q : Fin K → ℕ => ∏ c, a c (q c)) (∏ c, S c) ∧
        Summable (fun q : Fin K → ℕ => ‖∏ c, a c (q c)‖) := by
  induction K with
  | zero =>
    intro a S _ _
    refine ⟨?_, ?_⟩
    · simp
    · exact (hasSum_unique (fun q : Fin 0 → ℕ => ‖∏ c, a c (q c)‖)).summable
  | succ K ih =>
    intro a S ha hn
    obtain ⟨hK, hKn⟩ := ih (fun c => a c.succ) (fun c => S c.succ)
      (fun c => ha c.succ) (fun c => hn c.succ)
    let e : ℕ × (Fin K → ℕ) ≃ (Fin (K + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (K + 1) => ℕ)
    have hcomp : ∀ x : ℕ × (Fin K → ℕ),
        ∏ c, a c (e x c) = a 0 x.1 * ∏ c, a c.succ (x.2 c) := by
      intro x
      show ∏ c, a c ((Fin.cons x.1 x.2 : Fin (K + 1) → ℕ) c) = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    set g : (Fin K → ℕ) → ℂ := fun q => ∏ c, a c.succ (q c) with hg
    have hnn : Summable fun x : ℕ × (Fin K → ℕ) => ‖a 0 x.1‖ * ‖g x.2‖ :=
      Summable.mul_of_nonneg (f := fun n => ‖a 0 n‖) (g := fun q => ‖g q‖) (hn 0) hKn
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hs : Summable fun x : ℕ × (Fin K → ℕ) => a 0 x.1 * g x.2 :=
      Summable.of_norm_bounded hnn fun x => le_of_eq (norm_mul _ _)
    have hm : HasSum (fun x : ℕ × (Fin K → ℕ) => a 0 x.1 * g x.2) (S 0 * ∏ c : Fin K, S c.succ) :=
      HasSum.mul (ha 0) hK hs
    refine ⟨?_, ?_⟩
    · rw [Fin.prod_univ_succ]
      refine (e.hasSum_iff).1 ?_
      have : ((fun q : Fin (K + 1) → ℕ => ∏ c, a c (q c)) ∘ ⇑e) =
          fun x : ℕ × (Fin K → ℕ) => a 0 x.1 * ∏ c, a c.succ (x.2 c) := funext hcomp
      rw [this]
      exact hm
    · refine (e.summable_iff).1 ?_
      have : ((fun q : Fin (K + 1) → ℕ => ‖∏ c, a c (q c)‖) ∘ ⇑e) =
          fun x : ℕ × (Fin K → ℕ) => ‖a 0 x.1‖ * ‖∏ c, a c.succ (x.2 c)‖ := by
        funext x
        rw [Function.comp_apply, hcomp, norm_mul]
      rw [this]
      exact hnn

/-! ## Thermal traces as power series -/

/-- `Tr exp(t(M - s)) = ∑_q e^{-ts} (t^q/q!) Tr M^q`. -/
theorem hasSum_trace_exp_shift {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) (t s : ℂ) :
    HasSum (fun q : ℕ => Complex.exp (-(t * s)) * (t ^ q / q.factorial) * trace (M ^ q))
      (trace (NormedSpace.exp (t • (M - s • (1 : Matrix (Fin L) (Fin L) ℂ))))) := by
  open scoped Matrix.Norms.Operator in
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • M)
  have h2 := h1.map (Matrix.traceAddMonoidHom (Fin L) ℂ) (continuous_id.matrix_trace)
  have hcomm : Commute (t • M) ((-(t * s)) • (1 : Matrix (Fin L) (Fin L) ℂ)) :=
    ((Commute.one_right M).smul_left t).smul_right _
  have hsplit : t • (M - s • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      t • M + (-(t * s)) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    rw [smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  open scoped Matrix.Norms.Operator in
  have hscal : NormedSpace.exp ((-(t * s)) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      Complex.exp (-(t * s)) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      Complex.exp_eq_exp_ℂ, NormedSpace.algebraMap_exp_comm]
    rfl
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hscal, mul_smul_comm, mul_one,
    Matrix.trace_smul, smul_eq_mul]
  have h3 := h2.mul_left (Complex.exp (-(t * s)))
  have heq : (fun q : ℕ => Complex.exp (-(t * s)) *
      (⇑(Matrix.traceAddMonoidHom (Fin L) ℂ) ∘ fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t • M) ^ n) q) =
      fun q : ℕ => Complex.exp (-(t * s)) * (t ^ q / q.factorial) * trace (M ^ q) := by
    funext q
    show Complex.exp (-(t * s)) * trace (((q.factorial : ℂ))⁻¹ • (t • M) ^ q) = _
    rw [smul_pow, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [heq] at h3
  exact h3

/-- `‖Tr M^n‖ ≤ L (L m)^n` if all entries of `M` have norm `≤ m`. -/
theorem norm_trace_pow_le {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) {m : ℝ} (hm : 0 ≤ m)
    (hM : ∀ i j, ‖M i j‖ ≤ m) (n : ℕ) : ‖trace (M ^ n)‖ ≤ L * ((L : ℝ) * m) ^ n := by
  have hpow : ∀ n : ℕ, ∀ i j, ‖(M ^ n) i j‖ ≤ ((L : ℝ) * m) ^ n := by
    intro n
    induction n with
    | zero =>
      intro i j
      rw [pow_zero, pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      calc ‖∑ k, (M ^ n) i k * M k j‖ ≤ ∑ k, ‖(M ^ n) i k * M k j‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin L, ((L : ℝ) * m) ^ n * m := by
            refine sum_le_sum fun k _ => ?_
            rw [norm_mul]
            exact mul_le_mul (ih i k) (hM k j) (norm_nonneg _) (by positivity)
        _ = ((L : ℝ) * m) ^ (n + 1) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
            ring
  unfold trace
  calc ‖∑ i, diag (M ^ n) i‖ ≤ ∑ i, ‖diag (M ^ n) i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin L, ((L : ℝ) * m) ^ n := sum_le_sum fun i _ => hpow n i i
    _ = L * ((L : ℝ) * m) ^ n := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Products of traces as words, including empty blocks -/

variable {L P : ℕ}

/-- Rotation inside each block of `Σ c, Fin (q c)` (blocks may be empty). -/
def blockRot' {K : ℕ} (q : Fin K → ℕ) : Equiv.Perm (Σ c, Fin (q c)) where
  toFun x := ⟨x.1, finRotate _ x.2⟩
  invFun x := ⟨x.1, (finRotate _).symm x.2⟩
  left_inv x := by
    obtain ⟨c, r⟩ := x
    exact congrArg (Sigma.mk c) ((finRotate (q c)).symm_apply_apply r)
  right_inv x := by
    obtain ⟨c, r⟩ := x
    exact congrArg (Sigma.mk c) ((finRotate (q c)).apply_symm_apply r)

/-- The successor permutation of `∏_c Tr M^{q_c}` on `N = ∑_c q_c` positions. -/
def prodRot' {K : ℕ} (q : Fin K → ℕ) : Equiv.Perm (Fin (∑ c, q c)) :=
  ((finSigmaFinEquiv (n := fun c => q c)).symm.trans (blockRot' q)).trans finSigmaFinEquiv

/-- A factor `L = Tr 1` for every empty block. -/
def emptyFactor (L : ℕ) {K : ℕ} (q : Fin K → ℕ) : ℕ := ∏ c, if q c = 0 then L else 1

theorem trace_pow_eq_traceWord' (M : Matrix (Fin L) (Fin L) ℂ) (m : ℕ) :
    trace (M ^ m) = (if m = 0 then (L : ℂ) else 1) * traceWord (finRotate m) M := by
  cases m with
  | zero => simp [traceWord]
  | succ m => simp [trace_pow_eq_traceWord]

/-- `∏_c Tr M^{q_c} = L^{#empty blocks} · traceWord (prodRot' q) M`. -/
theorem prod_trace_pow_eq_traceWord' (M : Matrix (Fin L) (Fin L) ℂ) {K : ℕ} (q : Fin K → ℕ) :
    ∏ c, trace (M ^ q c) = (emptyFactor L q : ℂ) * traceWord (prodRot' q) M := by
  simp_rw [trace_pow_eq_traceWord']
  rw [prod_mul_distrib]
  congr 1
  · simp only [emptyFactor, Nat.cast_prod]
    refine prod_congr rfl fun c _ => ?_
    split_ifs <;> simp
  · rw [prodRot', ← traceWord_reindex]
    unfold traceWord
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (Equiv.piCurry (fun c (_ : Fin (q c)) => Fin L)).symm _ _
      (fun I => ?_)
    rw [Fintype.prod_sigma]
    rfl

/-- The GUE moment `E_GUE ∏_c Tr G^{q_c}`, by Wick's theorem (`PhaseWick.gueWick`). -/
def gueMoment (L : ℕ) {K : ℕ} (q : Fin K → ℕ) : ℝ :=
  (emptyFactor L q : ℝ) * gueWick L (prodRot' q)

/-- The uniform-phase moment `E_θ ∏_c Tr D(θ)^{q_c}` (a real number). -/
def phaseMoment (L P : ℕ) {K : ℕ} (q : Fin K → ℕ) : ℝ :=
  (emptyFactor L q : ℝ) *
    ∑ i : Fin (∑ c, q c) → Fin L, phaseSum (fun r => entW P (i r) (i (prodRot' q r)))

theorem integral_prod_trace_pow (hP : 0 < P) {K : ℕ} (q : Fin K → ℕ) :
    ∫ θ, ∏ c, trace (phaseMatrix P θ ^ q c) ∂phaseAvg (MLab L P) = (phaseMoment L P q : ℂ) := by
  simp_rw [prod_trace_pow_eq_traceWord']
  rw [integral_const_mul, integral_traceWord hP, phaseMoment, Complex.ofReal_mul,
    Complex.ofReal_natCast]

/-- **Path by path, summed**: `0 ≤ E_θ ≤ E_GUE` and `E_GUE - E_θ ≤ C(N/2,2)/P · E_GUE` for
`∏_c Tr(·)^{q_c}`, `N = ∑_c q_c`. -/
theorem phaseMoment_bounds (hP : 0 < P) {K : ℕ} (q : Fin K → ℕ) :
    0 ≤ phaseMoment L P q ∧ phaseMoment L P q ≤ gueMoment L q ∧
      gueMoment L q - phaseMoment L P q ≤
        (((∑ c, q c) / 2).choose 2 : ℝ) / P * gueMoment L q := by
  obtain ⟨h1, h2⟩ := traceWord_bounds (L := L) hP (prodRot' q)
  have h0 : 0 ≤ ∑ i : Fin (∑ c, q c) → Fin L,
      phaseSum (fun r => entW P (i r) (i (prodRot' q r))) :=
    sum_nonneg fun i _ => phaseSum_nonneg _ fun r x => entW_nonneg _ _ _
  have hE : (0 : ℝ) ≤ emptyFactor L q := Nat.cast_nonneg _
  refine ⟨mul_nonneg hE h0, mul_le_mul_of_nonneg_left h1 hE, ?_⟩
  unfold gueMoment phaseMoment
  calc (emptyFactor L q : ℝ) * gueWick L (prodRot' q) - (emptyFactor L q : ℝ) *
        ∑ i : Fin (∑ c, q c) → Fin L, phaseSum (fun r => entW P (i r) (i (prodRot' q r)))
      = (emptyFactor L q : ℝ) * ((gueWick L (prodRot' q) : ℝ) -
          ∑ i : Fin (∑ c, q c) → Fin L, phaseSum (fun r => entW P (i r) (i (prodRot' q r)))) := by
        ring
    _ ≤ (emptyFactor L q : ℝ) * ((((∑ c, q c) / 2).choose 2 : ℝ) / P * gueWick L (prodRot' q)) :=
        mul_le_mul_of_nonneg_left h2 hE
    _ = _ := by ring

theorem gueMoment_nonneg {K : ℕ} (q : Fin K → ℕ) : 0 ≤ gueMoment L q :=
  mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-! ## The thermal observables -/

/-- The weight `∏_c e^{-t_c s} t_c^{q_c}/q_c!` of the multidegree `q`. -/
def wgt {K : ℕ} (t : Fin K → ℝ) (s : ℝ) (q : Fin K → ℕ) : ℝ :=
  ∏ c, (Real.exp (-(t c * s)) * (t c ^ q c / (q c).factorial))

theorem wgt_nonneg {K : ℕ} {t : Fin K → ℝ} (ht : ∀ c, 0 ≤ t c) (s : ℝ) (q : Fin K → ℕ) :
    0 ≤ wgt t s q :=
  prod_nonneg fun c _ => mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (ht c) _)
    (Nat.cast_nonneg _))

/-- **The zero mode** `Π₀F_B = ⟨∏_c Tr exp[t_c(D(θ) - s)]⟩_θ`, the average over independent
uniform phases. -/
def phaseThermal (L P : ℕ) {K : ℕ} (t : Fin K → ℝ) (s : ℝ) : ℂ :=
  ∫ θ, ∏ c, trace (NormedSpace.exp ((t c : ℂ) •
    (phaseMatrix P θ - (s : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))) ∂phaseAvg (MLab L P)

/-- **The GUE thermal moment** `⟨∏_c Tr exp[t_c(G - s)]⟩_GUE`, through the Wick expansion of the
moments. -/
def gueThermal (L : ℕ) {K : ℕ} (t : Fin K → ℝ) (s : ℝ) : ℝ :=
  ∑' q : Fin K → ℕ, wgt t s q * gueMoment L q

/-- A uniform bound on the entries of the phase matrix. -/
def entryBound (L P : ℕ) : ℝ := ∑ a : Fin L, ∑ b : Fin L, ∑ x, entW P a b x

theorem norm_phaseMatrix_le (hP : 0 < P) (θ : MLab L P → ℝ) (a b : Fin L) :
    ‖phaseMatrix P θ a b‖ ≤ entryBound L P := by
  rw [← factor_entW hP]
  refine (norm_factor_le _ _).trans ?_
  have h1 : ∑ x, ‖((entW P a b x : ℝ) : ℂ)‖ = ∑ x, entW P a b x := by
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (entW_nonneg _ _ _)]
  rw [h1]
  unfold entryBound
  calc ∑ x, entW P a b x ≤ ∑ b' : Fin L, ∑ x, entW P a b' x :=
        single_le_sum (f := fun b' => ∑ x, entW P a b' x)
          (fun b' _ => sum_nonneg fun x _ => entW_nonneg _ _ _) (mem_univ b)
    _ ≤ ∑ a' : Fin L, ∑ b' : Fin L, ∑ x, entW P a' b' x :=
        single_le_sum (f := fun a' => ∑ b' : Fin L, ∑ x, entW P a' b' x)
          (fun a' _ => sum_nonneg fun b' _ => sum_nonneg fun x _ => entW_nonneg _ _ _) (mem_univ a)

theorem entryBound_nonneg : 0 ≤ entryBound L P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => entW_nonneg _ _ _

theorem continuous_phaseMatrix (hP : 0 < P) : Continuous fun θ : MLab L P → ℝ => phaseMatrix P θ := by
  have : (fun θ : MLab L P → ℝ => phaseMatrix P θ) =
      fun θ a b => factor (fun x => (entW P a b x : ℂ)) θ := by
    funext θ a b
    exact (factor_entW hP θ a b).symm
  rw [this]
  exact continuous_pi fun a => continuous_pi fun b => continuous_factor _

/-- **`Π₀F` as a sum of phase moments**:
`Π₀F_B = ∑_q (∏_c e^{-t_c s} t_c^{q_c}/q_c!) · E_θ ∏_c Tr D^{q_c}`. -/
theorem hasSum_phaseThermal (hP : 0 < P) {K : ℕ} (t : Fin K → ℝ) (ht : ∀ c, 0 ≤ t c) (s : ℝ) :
    HasSum (fun q => ((wgt t s q * phaseMoment L P q : ℝ) : ℂ)) (phaseThermal L P t s) := by
  have hm0 : 0 ≤ entryBound L P := entryBound_nonneg
  -- the dominating series
  have hcoef0 : ∀ c (n : ℕ), 0 ≤ Real.exp (-(t c * s)) * (t c ^ n / n.factorial) := fun c n =>
    mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (ht c) n) (Nat.cast_nonneg _))
  have hbnd0 : ∀ c (n : ℕ), 0 ≤ Real.exp (-(t c * s)) * (t c ^ n / n.factorial) *
      (L * ((L : ℝ) * entryBound L P) ^ n) := fun c n =>
    mul_nonneg (hcoef0 c n) (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hm0) n))
  have hbnd_sum : ∀ c, HasSum (fun n : ℕ => Real.exp (-(t c * s)) * (t c ^ n / n.factorial) *
      (L * ((L : ℝ) * entryBound L P) ^ n))
      (Real.exp (-(t c * s)) * L * Real.exp (t c * ((L : ℝ) * entryBound L P))) := by
    intro c
    have h1 := NormedSpace.expSeries_div_hasSum_exp (t c * ((L : ℝ) * entryBound L P))
    rw [← Real.exp_eq_exp_ℝ] at h1
    have h2 := h1.mul_left (Real.exp (-(t c * s)) * L)
    have heq : (fun n : ℕ => Real.exp (-(t c * s)) * L *
        ((t c * ((L : ℝ) * entryBound L P)) ^ n / n.factorial)) =
        fun n : ℕ => Real.exp (-(t c * s)) * (t c ^ n / n.factorial) *
          (L * ((L : ℝ) * entryBound L P) ^ n) := by
      funext n
      rw [mul_pow]
      ring
    rw [heq] at h2
    exact h2
  have hbnd_norm : ∀ c, Summable fun n : ℕ => ‖Real.exp (-(t c * s)) *
      (t c ^ n / n.factorial) * (L * ((L : ℝ) * entryBound L P) ^ n)‖ := fun c =>
    (hbnd_sum c).summable.congr fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbnd0 c n)]
  obtain ⟨-, hBn'⟩ := hasSum_prod_fin K
    (fun c n => ((Real.exp (-(t c * s)) * (t c ^ n / n.factorial) *
      (L * ((L : ℝ) * entryBound L P) ^ n) : ℝ) : ℂ)) _
    (fun c => (Complex.hasSum_ofReal).2 (hbnd_sum c))
    (fun c => (hbnd_norm c).congr fun n => by rw [Complex.norm_real])
  have hBn : Summable fun q : Fin K → ℕ => ‖∏ c, (Real.exp (-(t c * s)) *
      (t c ^ (q c) / (q c).factorial) * (L * ((L : ℝ) * entryBound L P) ^ (q c)))‖ :=
    hBn'.congr fun q => by
      rw [norm_prod, norm_prod]
      refine prod_congr rfl fun c _ => ?_
      rw [Complex.norm_real]
  -- pointwise expansion
  have hnorm_a : ∀ (θ : MLab L P → ℝ) c (n : ℕ),
      ‖Complex.exp (-((t c : ℂ) * s)) * ((t c : ℂ) ^ n / n.factorial) *
        trace (phaseMatrix P θ ^ n)‖ ≤
      Real.exp (-(t c * s)) * (t c ^ n / n.factorial) * (L * ((L : ℝ) * entryBound L P) ^ n) := by
    intro θ c n
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (ht c)]
    have hexp : ‖Complex.exp (-((t c : ℂ) * s))‖ = Real.exp (-(t c * s)) := by
      rw [show -((t c : ℂ) * s) = ((-(t c * s) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
    rw [hexp]
    exact mul_le_mul_of_nonneg_left (norm_trace_pow_le _ hm0
      (fun i j => norm_phaseMatrix_le hP θ i j) n) (hcoef0 c n)
  have hpt : ∀ θ : MLab L P → ℝ, HasSum (fun q : Fin K → ℕ => ∏ c,
      (Complex.exp (-((t c : ℂ) * s)) * ((t c : ℂ) ^ (q c) / (q c).factorial) *
        trace (phaseMatrix P θ ^ (q c))))
      (∏ c, trace (NormedSpace.exp ((t c : ℂ) •
        (phaseMatrix P θ - (s : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))))) := by
    intro θ
    refine (hasSum_prod_fin K (fun c n => Complex.exp (-((t c : ℂ) * s)) *
      ((t c : ℂ) ^ n / n.factorial) * trace (phaseMatrix P θ ^ n)) _ (fun c => ?_)
      (fun c => ?_)).1
    · exact hasSum_trace_exp_shift (phaseMatrix P θ) (t c) s
    · exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (hnorm_a θ c)
        (hbnd_sum c).summable
  have hcont : ∀ (c : Fin K) (n : ℕ), Continuous fun θ : MLab L P → ℝ =>
      Complex.exp (-((t c : ℂ) * s)) * ((t c : ℂ) ^ n / n.factorial) *
        trace (phaseMatrix P θ ^ n) := fun c n =>
    continuous_const.mul ((continuous_phaseMatrix hP).pow n).matrix_trace
  have hint := hasSum_integral_of_dominated_convergence (μ := phaseAvg (MLab L P))
    (F := fun (q : Fin K → ℕ) (θ : MLab L P → ℝ) => ∏ c,
      (Complex.exp (-((t c : ℂ) * s)) * ((t c : ℂ) ^ (q c) / (q c).factorial) *
        trace (phaseMatrix P θ ^ (q c))))
    (fun q _ => ∏ c, (Real.exp (-(t c * s)) * (t c ^ (q c) / (q c).factorial) *
      (L * ((L : ℝ) * entryBound L P) ^ (q c))))
    (fun q => (continuous_finsetProd _ fun c _ => hcont c (q c)).aestronglyMeasurable)
    (fun q => Eventually.of_forall fun θ => by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun c _ => norm_nonneg _) (fun c _ => hnorm_a θ c (q c)))
    (Eventually.of_forall fun _ => hBn.of_norm)
    (integrable_const _)
    (Eventually.of_forall hpt)
  have heq : ∀ q : Fin K → ℕ, ∫ θ, ∏ c, (Complex.exp (-((t c : ℂ) * s)) *
      ((t c : ℂ) ^ (q c) / (q c).factorial) * trace (phaseMatrix P θ ^ (q c)))
      ∂phaseAvg (MLab L P) = ((wgt t s q * phaseMoment L P q : ℝ) : ℂ) := by
    intro q
    have hsplit : ∀ θ : MLab L P → ℝ, ∏ c, (Complex.exp (-((t c : ℂ) * s)) *
        ((t c : ℂ) ^ (q c) / (q c).factorial) * trace (phaseMatrix P θ ^ (q c))) =
        ((wgt t s q : ℝ) : ℂ) * ∏ c, trace (phaseMatrix P θ ^ q c) := by
      intro θ
      rw [prod_mul_distrib, wgt, Complex.ofReal_prod]
      congr 1
      refine prod_congr rfl fun c _ => ?_
      push_cast
      try ring
    simp_rw [hsplit]
    rw [integral_const_mul, integral_prod_trace_pow hP, Complex.ofReal_mul]
  simp_rw [heq] at hint
  exact hint

/-! ## The comparison -/

/-- `N² e^{-εN} ≤ (2/(eε))²`. -/
theorem sq_mul_exp_neg_le {ε : ℝ} (hε : 0 < ε) (N : ℝ) (hN : 0 ≤ N) :
    N ^ 2 * Real.exp (-(ε * N)) ≤ (2 / (Real.exp 1 * ε)) ^ 2 := by
  have he := Real.exp_pos 1
  have h1 : ε * N / 2 * Real.exp 1 ≤ Real.exp (ε * N / 2) := by
    have h0 := Real.add_one_le_exp (ε * N / 2 - 1)
    rw [Real.exp_sub] at h0
    rw [← le_div_iff₀ he]
    linarith
  have h2 : N ≤ 2 / (Real.exp 1 * ε) * Real.exp (ε * N / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h3 : N ^ 2 ≤ (2 / (Real.exp 1 * ε)) ^ 2 * Real.exp (ε * N) := by
    calc N ^ 2 ≤ (2 / (Real.exp 1 * ε) * Real.exp (ε * N / 2)) ^ 2 :=
          pow_le_pow_left₀ hN h2 2
      _ = (2 / (Real.exp 1 * ε)) ^ 2 * Real.exp (ε * N) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h3

/-- Raising all temperatures by `e^ε`:
`wgt_t(q) = wgt_{te^ε}(q) e^{-εN} e^{sΣt(e^ε - 1)}`. -/
theorem wgt_eq_mul {K : ℕ} (t : Fin K → ℝ) (s ε : ℝ) (q : Fin K → ℕ) :
    wgt t s q = wgt (fun c => t c * Real.exp ε) s q * (Real.exp (-(ε * ∑ c, (q c : ℝ))) *
      Real.exp (s * (∑ c, t c) * (Real.exp ε - 1))) := by
  have e1 : Real.exp (-(ε * ∑ c, (q c : ℝ))) = ∏ c, Real.exp (-(ε * q c)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [mul_sum, sum_neg_distrib]
  have e2 : Real.exp (s * (∑ c, t c) * (Real.exp ε - 1)) =
      ∏ c, Real.exp (s * t c * (Real.exp ε - 1)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [mul_sum, sum_mul]
  simp only [wgt]
  rw [e1, e2, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  have hA : Real.exp (-(t c * s)) = Real.exp (-(t c * Real.exp ε * s)) *
      Real.exp ((q c : ℝ) * ε) * Real.exp (-(ε * (q c : ℝ))) *
        Real.exp (s * t c * (Real.exp ε - 1)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hA, mul_pow, ← Real.exp_nat_mul]
  ring

theorem wgt_le_raise {K : ℕ} {t : Fin K → ℝ} (ht : ∀ c, 0 ≤ t c) (s : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (q : Fin K → ℕ) :
    wgt t s q ≤ Real.exp (s * (∑ c, t c) * (Real.exp ε - 1)) *
      wgt (fun c => t c * Real.exp ε) s q := by
  have ht' : ∀ c, 0 ≤ t c * Real.exp ε := fun c => mul_nonneg (ht c) (Real.exp_pos _).le
  have hN : 0 ≤ ∑ c, (q c : ℝ) := sum_nonneg fun c _ => Nat.cast_nonneg _
  have h1 : Real.exp (-(ε * ∑ c, (q c : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [wgt_eq_mul t s ε q]
  have h2 := wgt_nonneg ht' s q
  have h3 := Real.exp_pos (s * (∑ c, t c) * (Real.exp ε - 1))
  calc wgt (fun c => t c * Real.exp ε) s q * (Real.exp (-(ε * ∑ c, (q c : ℝ))) *
        Real.exp (s * (∑ c, t c) * (Real.exp ε - 1)))
      = (wgt (fun c => t c * Real.exp ε) s q * Real.exp (s * (∑ c, t c) * (Real.exp ε - 1))) *
          Real.exp (-(ε * ∑ c, (q c : ℝ))) := by ring
    _ ≤ (wgt (fun c => t c * Real.exp ε) s q * Real.exp (s * (∑ c, t c) * (Real.exp ε - 1))) *
          1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 h3.le)
    _ = _ := by ring

theorem wgt_mul_sq_le {K : ℕ} {t : Fin K → ℝ} (ht : ∀ c, 0 ≤ t c) (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (q : Fin K → ℕ) :
    wgt t s q * (∑ c, (q c : ℝ)) ^ 2 ≤ (2 / (Real.exp 1 * ε)) ^ 2 *
      Real.exp (s * (∑ c, t c) * (Real.exp ε - 1)) * wgt (fun c => t c * Real.exp ε) s q := by
  have ht' : ∀ c, 0 ≤ t c * Real.exp ε := fun c => mul_nonneg (ht c) (Real.exp_pos _).le
  have hN : 0 ≤ ∑ c, (q c : ℝ) := sum_nonneg fun c _ => Nat.cast_nonneg _
  have hsq := sq_mul_exp_neg_le hε _ hN
  rw [wgt_eq_mul t s ε q]
  have h2 := wgt_nonneg ht' s q
  have h3 := Real.exp_pos (s * (∑ c, t c) * (Real.exp ε - 1))
  calc wgt (fun c => t c * Real.exp ε) s q * (Real.exp (-(ε * ∑ c, (q c : ℝ))) *
        Real.exp (s * (∑ c, t c) * (Real.exp ε - 1))) * (∑ c, (q c : ℝ)) ^ 2
      = (wgt (fun c => t c * Real.exp ε) s q * Real.exp (s * (∑ c, t c) * (Real.exp ε - 1))) *
          ((∑ c, (q c : ℝ)) ^ 2 * Real.exp (-(ε * ∑ c, (q c : ℝ)))) := by ring
    _ ≤ (wgt (fun c => t c * Real.exp ε) s q * Real.exp (s * (∑ c, t c) * (Real.exp ε - 1))) *
          (2 / (Real.exp 1 * ε)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg h2 h3.le)
    _ = _ := by ring

/-- `C(n/2, 2) ≤ n²/8`. -/
theorem choose_half_two_le (n : ℕ) : (((n / 2).choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 8 := by
  have h1 : (((n / 2).choose 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) ^ 2 / 2 := by
    have := Nat.choose_le_pow_div (α := ℝ) 2 (n / 2)
    simpa using this
  have h2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := 2)
    simpa using this
  have h3 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 : ((n / 2 : ℕ) : ℝ) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := pow_le_pow_left₀ h3 h2 2
  nlinarith

/-- **The exact finite-`L` comparison of the zero mode with the GUE.**  For nonnegative
temperatures `t`, if the GUE thermal series converges at the raised temperatures `t e^ε`, then
the zero mode is real and
`0 ≤ ⟨F⟩_GUE - Π₀F ≤ (1/(8P)) (2/(eε))² e^{sΣt(e^ε - 1)} ⟨F⟩_GUE(t e^ε)`. -/
theorem gueThermal_sub_phaseThermal_le (hP : 0 < P) {K : ℕ} (t : Fin K → ℝ)
    (ht : ∀ c, 0 ≤ t c) (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hG : Summable fun q => wgt (fun c => t c * Real.exp ε) s q * gueMoment L q) :
    (phaseThermal L P t s).im = 0 ∧
      0 ≤ gueThermal L t s - (phaseThermal L P t s).re ∧
      gueThermal L t s - (phaseThermal L P t s).re ≤
        1 / (8 * P) * (2 / (Real.exp 1 * ε)) ^ 2 * Real.exp (s * (∑ c, t c) * (Real.exp ε - 1)) *
          gueThermal L (fun c => t c * Real.exp ε) s := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have ht' : ∀ c, 0 ≤ t c * Real.exp ε := fun c => mul_nonneg (ht c) (Real.exp_pos _).le
  have hE0 := Real.exp_pos (s * (∑ c, t c) * (Real.exp ε - 1))
  -- the GUE series at `t` converges
  have hGt : Summable fun q => wgt t s q * gueMoment L q := by
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (wgt_nonneg ht s q) (gueMoment_nonneg q))
      (fun q => ?_) (hG.mul_left (Real.exp (s * (∑ c, t c) * (Real.exp ε - 1))))
    have := mul_le_mul_of_nonneg_right (wgt_le_raise ht s hε.le q)
      (gueMoment_nonneg (L := L) q)
    calc wgt t s q * gueMoment L q
        ≤ Real.exp (s * (∑ c, t c) * (Real.exp ε - 1)) * wgt (fun c => t c * Real.exp ε) s q *
            gueMoment L q := this
      _ = _ := by ring
  have hbnds := fun q : Fin K → ℕ => phaseMoment_bounds (L := L) hP q
  have hPt : Summable fun q => wgt t s q * phaseMoment L P q :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (wgt_nonneg ht s q) (hbnds q).1)
      (fun q => mul_le_mul_of_nonneg_left (hbnds q).2.1 (wgt_nonneg ht s q)) hGt
  -- the zero mode is the real sum
  have hZ := hasSum_phaseThermal (L := L) hP t ht s
  have hZ' : HasSum (fun q => ((wgt t s q * phaseMoment L P q : ℝ) : ℂ))
      ((∑' q, wgt t s q * phaseMoment L P q : ℝ) : ℂ) :=
    (Complex.hasSum_ofReal).2 hPt.hasSum
  have hZeq : phaseThermal L P t s = ((∑' q, wgt t s q * phaseMoment L P q : ℝ) : ℂ) :=
    hZ.unique hZ'
  rw [hZeq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_, ?_⟩
  · rw [gueThermal, ← hGt.tsum_sub hPt]
    exact tsum_nonneg fun q => by
      rw [← mul_sub]
      exact mul_nonneg (wgt_nonneg ht s q) (sub_nonneg.2 (hbnds q).2.1)
  · have hterm : ∀ q, wgt t s q * gueMoment L q - wgt t s q * phaseMoment L P q ≤
        1 / (8 * P) * (2 / (Real.exp 1 * ε)) ^ 2 *
          Real.exp (s * (∑ c, t c) * (Real.exp ε - 1)) *
          (wgt (fun c => t c * Real.exp ε) s q * gueMoment L q) := by
      intro q
      have hw := wgt_nonneg ht s q
      have hg := gueMoment_nonneg (L := L) q
      have hNq : ((∑ c, q c : ℕ) : ℝ) = ∑ c, (q c : ℝ) := Nat.cast_sum _ _
      have hch := choose_half_two_le (∑ c, q c)
      rw [hNq] at hch
      have hdiff := (hbnds q).2.2
      have hsq := wgt_mul_sq_le ht s hε q
      calc wgt t s q * gueMoment L q - wgt t s q * phaseMoment L P q
          = wgt t s q * (gueMoment L q - phaseMoment L P q) := by ring
        _ ≤ wgt t s q * ((((∑ c, q c) / 2).choose 2 : ℝ) / P * gueMoment L q) :=
            mul_le_mul_of_nonneg_left hdiff hw
        _ ≤ wgt t s q * ((∑ c, (q c : ℝ)) ^ 2 / 8 / P * gueMoment L q) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hg) hw
            exact div_le_div_of_nonneg_right (by exact_mod_cast hch) hP'.le
        _ = 1 / (8 * P) * gueMoment L q * (wgt t s q * (∑ c, (q c : ℝ)) ^ 2) := by
            ring
        _ ≤ 1 / (8 * P) * gueMoment L q * ((2 / (Real.exp 1 * ε)) ^ 2 *
              Real.exp (s * (∑ c, t c) * (Real.exp ε - 1)) *
                wgt (fun c => t c * Real.exp ε) s q) :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity) hg)
        _ = _ := by ring
    rw [gueThermal, ← hGt.tsum_sub hPt, gueThermal, ← tsum_mul_left]
    exact hasSum_le hterm (hGt.sub hPt).hasSum (hG.mul_left _).hasSum

/-! ## At the paper's thermal coefficients -/

/-- The real thermal coefficient `t = β (2/u_L)^{2/3} L^{1/6}`, `u_L = log₂ L`. -/
def tcoef (β : ℝ) (L : ℕ) : ℝ := β * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 6 : ℝ)

/-- **§4.3: the zero mode is Gaussian up to `L^{-5/3}`.**  Assume the GUE thermal moments
(Wick expansion) converge and are `≤ C u_L^A` for temperatures `β' ∈ [β, 3β]` (App. A).  Then,
for `P_L = L³` phases per entry, shift `2√L` and `t_a = β_a (2/u_L)^{2/3} L^{1/6}`,
`|Π₀F_B - ⟨F_B⟩_GUE| ≤ (e^e/8)(1 + 2∑_a β_a)² C · u_L^A · L^{-5/3}` for all `L ≥ L₀ ≥ 4`. -/
theorem zeroMode_gaussian {K : ℕ} (β : Fin K → ℝ) (hβ : ∀ c, 0 ≤ β c) {C A : ℝ} {L0 : ℕ}
    (hL0 : 4 ≤ L0)
    (hGUE : ∀ L : ℕ, L0 ≤ L → ∀ β' : Fin K → ℝ, (∀ c, β c ≤ β' c ∧ β' c ≤ 3 * β c) →
      Summable (fun q => wgt (fun c => tcoef (β' c) L) (2 * Real.sqrt L) q * gueMoment L q) ∧
        gueThermal L (fun c => tcoef (β' c) L) (2 * Real.sqrt L) ≤ C * Real.logb 2 L ^ A)
    (L : ℕ) (hLL0 : L0 ≤ L) :
    ‖phaseThermal L (L ^ 3) (fun c => tcoef (β c) L) (2 * Real.sqrt L) -
        gueThermal L (fun c => tcoef (β c) L) (2 * Real.sqrt L)‖ ≤
      Real.exp (Real.exp 1) / 8 * (1 + 2 * ∑ c, β c) ^ 2 * C * Real.logb 2 L ^ A *
        (L : ℝ) ^ (-(5 / 3 : ℝ)) := by
  have hL : 4 ≤ L := hL0.trans hLL0
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hP : 0 < L ^ 3 := pow_pos (by omega) 3
  have hu2 : 2 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hL0]
    norm_num
    linarith
  have hfac1 : (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by rw [div_le_one (by linarith)]; exact hu2) (by norm_num)
  have hL6 : 0 ≤ (L : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have ht : ∀ c, 0 ≤ tcoef (β c) L := fun c =>
    mul_nonneg (mul_nonneg (hβ c) (by positivity)) hL6
  have hβsum : 0 ≤ ∑ c, β c := sum_nonneg fun c _ => hβ c
  -- abbreviations
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * Real.sqrt L * ∑ c, tcoef (β c) L := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact mul_nonneg (by positivity) (sum_nonneg fun c _ => ht c)
  have h1S0 : 0 < 1 + S := by linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (1 + S) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact one_div_pos.2 h1S0
  have hε1 : ε ≤ 1 := by rw [hεdef, div_le_one h1S0]; linarith
  have hSε : S * ε ≤ 1 := by
    rw [hεdef, mul_one_div, div_le_one h1S0]
    linarith
  have he1 : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.2 hε1
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  -- raised temperatures
  have hraise : (fun c => tcoef (β c) L * Real.exp ε) = fun c => tcoef (β c * Real.exp ε) L := by
    funext c
    simp only [tcoef]
    ring
  obtain ⟨hGs, hGb⟩ := hGUE L hLL0 (fun c => β c * Real.exp ε) fun c =>
    ⟨le_mul_of_one_le_right (hβ c) (Real.one_le_exp hε.le),
      (mul_le_mul_of_nonneg_left (he1.trans he3.le) (hβ c)).trans (le_of_eq (mul_comm _ _))⟩
  rw [← hraise] at hGs hGb
  obtain ⟨him, hlo, hhi⟩ := gueThermal_sub_phaseThermal_le (L := L) hP
    (fun c => tcoef (β c) L) ht (2 * Real.sqrt L) hε hGs
  -- the norm of the difference
  have hnorm : ‖phaseThermal L (L ^ 3) (fun c => tcoef (β c) L) (2 * Real.sqrt L) -
      (gueThermal L (fun c => tcoef (β c) L) (2 * Real.sqrt L) : ℂ)‖ =
      gueThermal L (fun c => tcoef (β c) L) (2 * Real.sqrt L) -
        (phaseThermal L (L ^ 3) (fun c => tcoef (β c) L) (2 * Real.sqrt L)).re := by
    have : phaseThermal L (L ^ 3) (fun c => tcoef (β c) L) (2 * Real.sqrt L) -
        (gueThermal L (fun c => tcoef (β c) L) (2 * Real.sqrt L) : ℂ) =
        (((phaseThermal L (L ^ 3) (fun c => tcoef (β c) L) (2 * Real.sqrt L)).re -
          gueThermal L (fun c => tcoef (β c) L) (2 * Real.sqrt L) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  rw [hnorm]
  refine hhi.trans ?_
  -- estimate the factors
  have hSexp : 2 * Real.sqrt L * (∑ c, tcoef (β c) L) * (Real.exp ε - 1) ≤ Real.exp 1 := by
    have h2 := Real.add_one_le_exp (-ε)
    have h3 : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp ε - 1 ≤ ε * Real.exp ε := by nlinarith [Real.exp_pos ε]
    have h5 : Real.exp ε - 1 ≤ ε * Real.exp 1 := by nlinarith [Real.exp_pos ε]
    rw [← hS]
    calc S * (Real.exp ε - 1) ≤ S * (ε * Real.exp 1) := mul_le_mul_of_nonneg_left h5 hS0
      _ = (S * ε) * Real.exp 1 := by ring
      _ ≤ 1 * Real.exp 1 := mul_le_mul_of_nonneg_right hSε (Real.exp_pos 1).le
      _ = Real.exp 1 := one_mul _
  have hSle : S ≤ 2 * (∑ c, β c) * (L : ℝ) ^ (2 / 3 : ℝ) := by
    have hsq : Real.sqrt L * (L : ℝ) ^ (1 / 6 : ℝ) = (L : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL0]
      norm_num
    have hterm : ∀ c, tcoef (β c) L ≤ β c * (L : ℝ) ^ (1 / 6 : ℝ) := fun c => by
      simp only [tcoef]
      calc β c * (2 / Real.logb 2 L) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 6 : ℝ)
          ≤ β c * 1 * (L : ℝ) ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac1 (hβ c)) hL6
        _ = β c * (L : ℝ) ^ (1 / 6 : ℝ) := by ring
    rw [hS]
    calc 2 * Real.sqrt L * ∑ c, tcoef (β c) L
        ≤ 2 * Real.sqrt L * ∑ c, β c * (L : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hterm c) (by positivity)
      _ = 2 * (∑ c, β c) * (Real.sqrt L * (L : ℝ) ^ (1 / 6 : ℝ)) := by
          rw [← sum_mul]
          ring
      _ = 2 * (∑ c, β c) * (L : ℝ) ^ (2 / 3 : ℝ) := by rw [hsq]
  have hL23 : 1 ≤ (L : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h1S : 1 + S ≤ (1 + 2 * ∑ c, β c) * (L : ℝ) ^ (2 / 3 : ℝ) := by nlinarith
  have hinv1 : 2 / (Real.exp 1 * ε) ≤ (1 + 2 * ∑ c, β c) * (L : ℝ) ^ (2 / 3 : ℝ) := by
    have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h6 : 2 / (Real.exp 1 * ε) = 2 * (1 + S) / Real.exp 1 := by
      rw [hεdef]
      field_simp
    have h7 : 2 * (1 + S) / Real.exp 1 ≤ 1 + S := by
      rw [div_le_iff₀ (Real.exp_pos 1)]
      nlinarith
    rw [h6]
    exact h7.trans h1S
  have hGnn : 0 ≤ gueThermal L (fun c => tcoef (β c) L * Real.exp ε) (2 * Real.sqrt L) :=
    tsum_nonneg fun q => mul_nonneg (wgt_nonneg (fun c => mul_nonneg (ht c)
      (Real.exp_pos _).le) _ q) (gueMoment_nonneg q)
  have hpow : ((L : ℝ) ^ (2 / 3 : ℝ)) ^ 2 / (8 * ((L ^ 3 : ℕ) : ℝ)) =
      (L : ℝ) ^ (-(5 / 3 : ℝ)) / 8 := by
    have e1 : ((L : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (L : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num
    have e2 : ((L ^ 3 : ℕ) : ℝ) = (L : ℝ) ^ (3 : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      norm_num
    have e3 : (L : ℝ) ^ (4 / 3 : ℝ) / (L : ℝ) ^ (3 : ℝ) = (L : ℝ) ^ (-(5 / 3 : ℝ)) := by
      rw [← Real.rpow_sub hL0]
      norm_num
    rw [e1, e2, show (8 : ℝ) * (L : ℝ) ^ (3 : ℝ) = (L : ℝ) ^ (3 : ℝ) * 8 by ring, ← div_div, e3]
  have hA1 : 0 ≤ 1 / (8 * ((L ^ 3 : ℕ) : ℝ)) := by positivity
  have hX2 : 0 ≤ (2 / (Real.exp 1 * ε)) ^ 2 := by positivity
  have hX3 := Real.exp_pos (2 * Real.sqrt L * (∑ c, tcoef (β c) L) * (Real.exp ε - 1))
  have hY2 : (2 / (Real.exp 1 * ε)) ^ 2 ≤ ((1 + 2 * ∑ c, β c) * (L : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hinv1 2
  have hY3 : Real.exp (2 * Real.sqrt L * (∑ c, tcoef (β c) L) * (Real.exp ε - 1)) ≤
      Real.exp (Real.exp 1) := Real.exp_le_exp.2 hSexp
  calc 1 / (8 * ((L ^ 3 : ℕ) : ℝ)) * (2 / (Real.exp 1 * ε)) ^ 2 *
        Real.exp (2 * Real.sqrt L * (∑ c, tcoef (β c) L) * (Real.exp ε - 1)) *
        gueThermal L (fun c => tcoef (β c) L * Real.exp ε) (2 * Real.sqrt L)
      ≤ 1 / (8 * ((L ^ 3 : ℕ) : ℝ)) * ((1 + 2 * ∑ c, β c) * (L : ℝ) ^ (2 / 3 : ℝ)) ^ 2 *
          Real.exp (Real.exp 1) * (C * Real.logb 2 L ^ A) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hY2 hA1) hY3 hX3.le
          (mul_nonneg hA1 (by positivity))) hGb hGnn
          (mul_nonneg (mul_nonneg hA1 (by positivity)) (Real.exp_pos _).le)
    _ = Real.exp (Real.exp 1) * (1 + 2 * ∑ c, β c) ^ 2 * (C * Real.logb 2 L ^ A) *
          (((L : ℝ) ^ (2 / 3 : ℝ)) ^ 2 / (8 * ((L ^ 3 : ℕ) : ℝ))) := by ring
    _ = _ := by
        rw [hpow]
        ring

end MellinAveraging.ZeroMode

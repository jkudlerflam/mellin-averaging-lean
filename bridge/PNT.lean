import PrimeNumberTheoremAnd.StrongPNT

/-!
# Mellin bridge: explicit consequences of the Strong PNT of PNT+

`StrongPNT` (PNT+) is stated for `ChebyshevPsi`, which is an `abbrev` for Mathlib's
`Chebyshev.psi x = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n`.  Here `θ` is Mathlib's
`Chebyshev.theta x = ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log p`.
-/

open Real Filter Asymptotics MeasureTheory
open scoped Chebyshev

namespace MellinBridge

/-- `√x ≤ e^{c²/2} · x · e^{-c √(log x)}` for `x ≥ 1` (AM–GM in the exponent). -/
lemma sqrt_le_exp_mul (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    √x ≤ exp (c ^ 2 / 2) * (x * exp (-c * √(log x))) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ log x := log_nonneg hx
  have hsq : √(log x) * √(log x) = log x := mul_self_sqrt hL
  have h1 : √x = exp (log x / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hx0]; ring_nf
  have h2 : exp (c ^ 2 / 2) * (x * exp (-c * √(log x)))
      = exp (c ^ 2 / 2 + log x + -c * √(log x)) := by
    rw [exp_add, exp_add, exp_log hx0]; ring
  rw [h1, h2, exp_le_exp]
  nlinarith [sq_nonneg (c - √(log x))]

/-- **Theorem 1.** Strong PNT for `θ`, global explicit form on `[2, ∞)`. -/
theorem theta_sub_self_le :
    ∃ K > 0, ∃ c > 0, ∀ x ≥ 2, |θ x - x| ≤ K * x * exp (-c * √(log x)) := by
  obtain ⟨c, hc, hO⟩ := StrongPNT
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hC
  obtain ⟨C₂, hC₂⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set x₁ := max x₀ 2 with hx₁
  refine ⟨|C| + |C₂| * exp (c ^ 2 / 2) + (log 4 + 1) * exp (c * √(log x₁)), ?_, c, hc, ?_⟩
  · have : 0 < log 4 := log_pos (by norm_num)
    positivity
  intro x hx
  have hx0 : 0 < x := by linarith
  have hE : 0 < exp (-c * √(log x)) := exp_pos _
  have hxE : 0 ≤ x * exp (-c * √(log x)) := by positivity
  have hthpsi := Chebyshev.theta_le_psi x
  have hth0 := Chebyshev.theta_nonneg x
  have hlog4 : 0 < log 4 := log_pos (by norm_num)
  rcases le_or_gt x₁ x with h | h
  · -- large x: use StrongPNT and ψ - θ = O(√x)
    have hbig := hx₀ x (le_trans (le_max_left _ _) h)
    simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs] at hbig
    have hrw : log x ^ ((1 : ℝ) / 2) = √(log x) := (sqrt_eq_rpow _).symm
    rw [hrw, abs_of_nonneg hxE] at hbig
    have hpsi : |ChebyshevPsi x - x| ≤ |C| * (x * exp (-c * √(log x))) :=
      hbig.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hxE)
    have hsq := sqrt_le_exp_mul c (show (1 : ℝ) ≤ x by linarith)
    have hd : θ x - x = (ChebyshevPsi x - x) - (ψ x - θ x) := by
      simp only [ChebyshevPsi]; ring
    have h2 : ψ x - θ x ≤ |C₂| * √x :=
      (hC₂ x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sqrt_nonneg _))
    have h3 : 0 ≤ ψ x - θ x := by linarith
    have h4 : |θ x - x| ≤ |C| * (x * exp (-c * √(log x))) + |C₂| * √x := by
      rw [hd]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h3]; linarith
    have h5 : |C₂| * √x ≤ |C₂| * exp (c ^ 2 / 2) * (x * exp (-c * √(log x))) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    have h6 : 0 ≤ (log 4 + 1) * exp (c * √(log x₁)) * (x * exp (-c * √(log x))) := by
      positivity
    calc |θ x - x| ≤ |C| * (x * exp (-c * √(log x))) + |C₂| * √x := h4
      _ ≤ _ := by nlinarith
  · -- bounded range 2 ≤ x < x₁: trivial bound
    have hth4 : θ x ≤ log 4 * x := Chebyshev.theta_le_log4_mul_x hx0.le
    have hab : |θ x - x| ≤ (log 4 + 1) * x := by
      rw [abs_le]; constructor <;> nlinarith
    have hmono : √(log x) ≤ √(log x₁) :=
      sqrt_le_sqrt (log_le_log hx0 h.le)
    have hone : 1 ≤ exp (c * √(log x₁)) * exp (-c * √(log x)) := by
      rw [← exp_add, one_le_exp_iff]; nlinarith
    have h7 : (log 4 + 1) * x ≤ (log 4 + 1) * exp (c * √(log x₁)) * (x * exp (-c * √(log x))) := by
      have : (log 4 + 1) * x * 1 ≤ (log 4 + 1) * x * (exp (c * √(log x₁)) * exp (-c * √(log x))) :=
        mul_le_mul_of_nonneg_left hone (by positivity)
      linarith
    have h8 : 0 ≤ (|C| + |C₂| * exp (c ^ 2 / 2)) * (x * exp (-c * √(log x))) := by positivity
    nlinarith


/-! ## Part 2: weighted prime sums over `(Q, eQ]` by Abel summation against `θ` -/

lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]

/-- `t ∈ [Q, eQ] ⇒ log (t/Q) ∈ [0,1]`. -/
lemma log_div_mem_Icc {Q t : ℝ} (hQ : 0 < Q) (ht : t ∈ Set.Icc Q (exp 1 * Q)) :
    log (t / Q) ∈ Set.Icc (0 : ℝ) 1 := by
  have ht0 : 0 < t := lt_of_lt_of_le hQ ht.1
  constructor
  · apply log_nonneg; rw [le_div_iff₀ hQ]; linarith [ht.1]
  · calc log (t / Q) ≤ log (exp 1) :=
          log_le_log (div_pos ht0 hQ) (by rw [div_le_iff₀ hQ]; linarith [ht.2])
      _ = 1 := log_exp 1

lemma hasDerivAt_log_div {Q t : ℝ} (hQ : 0 < Q) (ht : 0 < t) :
    HasDerivAt (fun y => log (y / Q)) t⁻¹ t := by
  have := ((hasDerivAt_id' t).div_const Q).log (by positivity)
  convert this using 1
  field_simp

/-- Change of variables `t = Q e^s`:  `∫_Q^{eQ} h(log(t/Q)) dt/t = ∫_0^1 h(s) ds`. -/
lemma integral_log_div (h : ℝ → ℝ) (hh : ContinuousOn h (Set.Icc 0 1)) {Q : ℝ} (hQ : 0 < Q) :
    ∫ t in Q..(exp 1 * Q), h (log (t / Q)) / t = ∫ s in (0 : ℝ)..1, h s := by
  have hQe : Q ≤ exp 1 * Q := by nlinarith [two_le_exp_one]
  have hderiv : ∀ t ∈ Set.uIcc Q (exp 1 * Q), HasDerivAt (fun y => log (y / Q)) t⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hQe] at ht
    exact hasDerivAt_log_div hQ (lt_of_lt_of_le hQ ht.1)
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc Q (exp 1 * Q)) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro t ht; rw [Set.uIcc_of_le hQe] at ht; exact (lt_of_lt_of_le hQ ht.1).ne'
  have himg : (fun y => log (y / Q)) '' Set.uIcc Q (exp 1 * Q) ⊆ Set.Icc 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le hQe] at ht
    exact log_div_mem_Icc hQ ht
  have key := intervalIntegral.integral_comp_mul_deriv' hderiv hcont (hh.mono himg)
  have h0 : log (Q / Q) = 0 := by rw [div_self hQ.ne', log_one]
  have h1 : log (exp 1 * Q / Q) = 1 := by rw [mul_div_assoc, div_self hQ.ne', mul_one, log_exp]
  rw [h0, h1] at key
  rw [← key]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Function.comp, div_eq_mul_inv]

/-- **Theorem 2 (conditional form).**  Let `K, c ≥ 0` be any constants with
`|θ x - x| ≤ K x e^{-c√(log x)}` for all `x ≥ 2` (e.g. those of `theta_sub_self_le`).
Then for every `Q ≥ 2`, every `f` that is `C¹` on `[0,1]` (derivative `f'`) and every bound
`|f| ≤ M` on `[0,1]`:
`|∑_{Q<p≤eQ} (log p / p) f(log(p/Q)) - ∫₀¹ f| ≤ K (3M + ∫₀¹ |f'|) e^{-c√(log Q)}`. -/
theorem prime_sum_sub_integral_le {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hθ : ∀ x ≥ 2, |θ x - x| ≤ K * x * exp (-c * √(log x)))
    {Q : ℝ} (hQ : 2 ≤ Q) (f f' : ℝ → ℝ) (M : ℝ)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hf' : ContinuousOn f' (Set.Icc 0 1))
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f s| ≤ M) :
    |(∑ p ∈ Finset.Ioc ⌊Q⌋₊ ⌊exp 1 * Q⌋₊ with p.Prime, log p / p * f (log (p / Q)))
        - ∫ s in (0 : ℝ)..1, f s|
      ≤ K * (3 * M + ∫ s in (0 : ℝ)..1, |f' s|) * exp (-c * √(log Q)) := by
  have hQ0 : 0 < Q := by linarith
  set R := exp 1 * Q with hR
  have hQR : Q ≤ R := by nlinarith [two_le_exp_one]
  set E := exp (-c * √(log Q)) with hE
  have hE0 : 0 < E := exp_pos _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  -- uniform remainder bound on [Q, ∞)
  have hrem : ∀ t, Q ≤ t → |θ t - t| ≤ K * E * t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have h1 := hθ t (by linarith)
    have h2 : exp (-c * √(log t)) ≤ E := by
      rw [hE, exp_le_exp]
      have : √(log Q) ≤ √(log t) := sqrt_le_sqrt (log_le_log hQ0 ht)
      nlinarith
    have : K * t * exp (-c * √(log t)) ≤ K * t * E :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hfc : ContinuousOn f (Set.Icc 0 1) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hs_cont : ContinuousOn (fun t => log (t / Q)) (Set.Icc Q R) :=
    fun t ht => (hasDerivAt_log_div hQ0 (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hs_maps : Set.MapsTo (fun t => log (t / Q)) (Set.Icc Q R) (Set.Icc 0 1) :=
    fun t ht => log_div_mem_Icc hQ0 ht
  have hfs : ContinuousOn (fun t => f (log (t / Q))) (Set.Icc Q R) := hfc.comp hs_cont hs_maps
  have hf's : ContinuousOn (fun t => f' (log (t / Q))) (Set.Icc Q R) := hf'.comp hs_cont hs_maps
  -- the weight g(t) = f(log(t/Q))/t and its derivative
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => f (log (t / Q)) / t := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ → ℝ,
      g' = fun t => (f' (log (t / Q)) - f (log (t / Q))) / t ^ 2 := ⟨_, rfl⟩
  have hg_deriv : ∀ t ∈ Set.Icc Q R, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 : HasDerivAt (fun y => f (log (y / Q))) (f' (log (t / Q)) * t⁻¹) t :=
      (hf _ (log_div_mem_Icc hQ0 ht)).comp t (hasDerivAt_log_div hQ0 ht0)
    have h2 := h1.div (hasDerivAt_id' t) ht0.ne'
    rw [hg, hg']
    convert h2 using 1
    beta_reduce; field_simp
  have hg'_cont : ContinuousOn g' (Set.Icc Q R) := by
    rw [hg']
    refine (hf's.sub hfs).div (continuousOn_pow 2) fun t ht => ?_
    have : 0 < t := by linarith [ht.1]
    positivity
  have hderiv_int : IntegrableOn (deriv g) (Set.Icc Q R) :=
    hg'_cont.integrableOn_Icc.congr_fun (fun t ht => ((hg_deriv t ht).deriv).symm)
      measurableSet_Icc
  -- Abel summation against θ
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun k => if k.Prime then log k else 0 := ⟨_, rfl⟩
  have hθsum : ∀ x : ℝ, ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, a k = θ x := by
    intro x; rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, ha]
  have habel := sum_mul_eq_sub_sub_integral_mul a hQ0.le hQR
    (fun t ht => (hg_deriv t ht).differentiableAt) hderiv_int
  simp only [hθsum] at habel
  have hLHS : ∑ k ∈ Finset.Ioc ⌊Q⌋₊ ⌊R⌋₊, g k * a k
      = ∑ p ∈ Finset.Ioc ⌊Q⌋₊ ⌊R⌋₊ with p.Prime, log p / p * f (log (p / Q)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hg, ha]
    split_ifs <;> ring
  rw [hLHS] at habel
  -- replace deriv g by g' on Ioc
  have hint_congr : ∫ t in Set.Ioc Q R, deriv g t * θ t = ∫ t in Set.Ioc Q R, g' t * θ t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      by rw [(hg_deriv t (Set.Ioc_subset_Icc_self ht)).deriv]
  rw [hint_congr] at habel
  -- integrability
  have hint1 : IntegrableOn (fun t => g' t * θ t) (Set.Ioc Q R) := by
    have := integrableOn_mul_sum_Icc a (m := 0) hQ0.le hg'_cont.integrableOn_Icc
    simp only [hθsum] at this
    exact this.mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun t => g' t * t) (Set.Ioc Q R) :=
    ((hg'_cont.mul continuousOn_id).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint3 : IntegrableOn (fun t => g' t * (θ t - t)) (Set.Ioc Q R) := by
    refine (hint1.sub hint2).congr_fun (fun t _ => ?_) measurableSet_Ioc
    simp only [Pi.sub_apply]; ring
  have hsplit : ∫ t in Set.Ioc Q R, g' t * θ t
      = (∫ t in Set.Ioc Q R, g' t * t) + ∫ t in Set.Ioc Q R, g' t * (θ t - t) := by
    rw [← integral_add hint2 hint3]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    ring
  -- main term
  have hmain : ∫ t in Set.Ioc Q R, g' t * t
      = (f 1 - f 0) - ∫ s in (0 : ℝ)..1, f s := by
    rw [← intervalIntegral.integral_of_le hQR]
    have h1 : ∫ t in Q..R, g' t * t = ∫ t in Q..R, (fun x => f' x - f x) (log (t / Q)) / t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hQR] at ht
      have : t ≠ 0 := by linarith [ht.1]
      rw [hg']; field_simp
    rw [h1, hR, integral_log_div (fun x => f' x - f x) (hf'.sub hfc) hQ0]
    have hii : IntervalIntegrable f' volume 0 1 :=
      (hf'.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    have hii2 : IntervalIntegrable f volume 0 1 :=
      (hfc.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    rw [intervalIntegral.integral_sub hii hii2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hf x (by rwa [Set.uIcc_of_le zero_le_one] at hx)) hii]
  have hgR : g R * R = f 1 := by
    simp only [hg]
    rw [hR, mul_div_assoc, div_self hQ0.ne', mul_one, log_exp]; field_simp
  have hgQ : g Q * Q = f 0 := by
    simp only [hg]; rw [div_self hQ0.ne', log_one]; field_simp
  -- the error identity
  have hident : (∑ p ∈ Finset.Ioc ⌊Q⌋₊ ⌊R⌋₊ with p.Prime, log p / p * f (log (p / Q)))
        - ∫ s in (0 : ℝ)..1, f s
      = g R * (θ R - R) - g Q * (θ Q - Q) - ∫ t in Set.Ioc Q R, g' t * (θ t - t) := by
    rw [habel, hsplit, hmain]
    have e1 : g R * θ R = g R * R + g R * (θ R - R) := by ring
    have e2 : g Q * θ Q = g Q * Q + g Q * (θ Q - Q) := by ring
    rw [e1, e2, hgR, hgQ]; ring
  -- boundary terms
  have hbdry : ∀ t ∈ Set.Icc Q R, |g t * (θ t - t)| ≤ M * (K * E) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [hg, abs_mul, abs_div, abs_of_pos ht0]
    have h1 := hM _ (log_div_mem_Icc hQ0 ht)
    have h2 := hrem t ht.1
    calc |f (log (t / Q))| / t * |θ t - t| ≤ M / t * (K * E * t) := by
          gcongr
      _ = M * (K * E) := by field_simp
  -- integral term
  have hbound_int : ‖∫ t in Set.Ioc Q R, g' t * (θ t - t)‖
      ≤ ∫ t in Set.Ioc Q R, K * E * ((fun x => |f' x| + |f x|) (log (t / Q)) / t) := by
    refine norm_integral_le_of_norm_le ?_ ?_
    · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      refine continuousOn_const.mul ((hf's.abs.add hfs.abs).div continuousOn_id fun t ht => ?_)
      show t ≠ 0; linarith [ht.1]
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      have ht' : t ∈ Set.Icc Q R := Set.Ioc_subset_Icc_self ht
      have ht0 : 0 < t := by linarith [ht.1]
      rw [Real.norm_eq_abs, hg', abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < t ^ 2)]
      have h2 := hrem t ht'.1
      have h3 : |f' (log (t / Q)) - f (log (t / Q))| ≤ |f' (log (t / Q))| + |f (log (t / Q))| :=
        abs_sub _ _
      calc |f' (log (t / Q)) - f (log (t / Q))| / t ^ 2 * |θ t - t|
          ≤ (|f' (log (t / Q))| + |f (log (t / Q))|) / t ^ 2 * (K * E * t) := by gcongr
        _ = K * E * ((|f' (log (t / Q))| + |f (log (t / Q))|) / t) := by field_simp
  have hint_eval : ∫ t in Set.Ioc Q R, K * E * ((fun x => |f' x| + |f x|) (log (t / Q)) / t)
      = K * E * ((∫ s in (0 : ℝ)..1, |f' s|) + ∫ s in (0 : ℝ)..1, |f s|) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hQR, hR,
      integral_log_div (fun x => |f' x| + |f x|) (hf'.abs.add hfc.abs) hQ0]
    congr 1
    exact intervalIntegral.integral_add
      ((hf'.abs.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
      ((hfc.abs.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
  have habsf : ∫ s in (0 : ℝ)..1, |f s| ≤ M := by
    calc ∫ s in (0 : ℝ)..1, |f s| ≤ ∫ _ in (0 : ℝ)..1, M :=
          intervalIntegral.integral_mono_on zero_le_one
            ((hfc.abs.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
            intervalIntegrable_const hM
      _ = M := by simp
  -- assemble
  rw [hident]
  have hA := hbdry R ⟨hQR, le_rfl⟩
  have hB := hbdry Q ⟨le_rfl, hQR⟩
  have hC : |∫ t in Set.Ioc Q R, g' t * (θ t - t)|
      ≤ K * E * ((∫ s in (0 : ℝ)..1, |f' s|) + M) := by
    have := hbound_int.trans_eq hint_eval
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    gcongr
  have hKE : 0 ≤ K * E := by positivity
  calc |g R * (θ R - R) - g Q * (θ Q - Q) - ∫ t in Set.Ioc Q R, g' t * (θ t - t)|
      ≤ |g R * (θ R - R)| + |g Q * (θ Q - Q)| + |∫ t in Set.Ioc Q R, g' t * (θ t - t)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ M * (K * E) + M * (K * E) + K * E * ((∫ s in (0 : ℝ)..1, |f' s|) + M) := by
        gcongr
    _ = K * (3 * M + ∫ s in (0 : ℝ)..1, |f' s|) * E := by ring

/-- **Theorem 2 (unconditional form).** There are `K, c > 0` such that for all `Q ≥ 2`, all
`f` that are `C¹` on `[0,1]` and all `M ≥ sup_{[0,1]} |f|`,
`|∑_{Q<p≤eQ} (log p / p) f(log(p/Q)) - ∫₀¹ f| ≤ K (3M + ∫₀¹ |f'|) e^{-c√(log Q)}`.
The constants `K, c` are those of `theta_sub_self_le`. -/
theorem prime_sum_sub_integral_le' :
    ∃ K > 0, ∃ c > 0, ∀ Q ≥ 2, ∀ (f f' : ℝ → ℝ) (M : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s) →
      ContinuousOn f' (Set.Icc 0 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |f s| ≤ M) →
      |(∑ p ∈ Finset.Ioc ⌊Q⌋₊ ⌊exp 1 * Q⌋₊ with p.Prime, log p / p * f (log (p / Q)))
          - ∫ s in (0 : ℝ)..1, f s|
        ≤ K * (3 * M + ∫ s in (0 : ℝ)..1, |f' s|) * exp (-c * √(log Q)) := by
  obtain ⟨K, hK, c, hc, hθ⟩ := theta_sub_self_le
  exact ⟨K, hK, c, hc, fun Q hQ f f' M hf hf' hM =>
    prime_sum_sub_integral_le hK.le hc.le hθ hQ f f' M hf hf' hM⟩

/-! ## Part 3: the scale choice `Q = 2^{(κ m)^2}` -/

/-- For `κ ≥ 2√(log 2)/c` and `Q = 2^{(κ m)^2}`, `exp(-c √(log Q)) ≤ 4^{-m}`. -/
theorem exp_neg_sqrt_log_le_four_pow {c : ℝ} (hc : 0 < c) {κ : ℕ}
    (hκ : 2 * √(log 2) / c ≤ κ) (m : ℕ) :
    exp (-c * √(log ((2 : ℝ) ^ ((κ * m) ^ 2)))) ≤ ((4 : ℝ) ^ m)⁻¹ := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hs : 0 ≤ √(log 2) := sqrt_nonneg _
  have hss : √(log 2) * √(log 2) = log 2 := mul_self_sqrt hl2.le
  have hlogQ : √(log ((2 : ℝ) ^ ((κ * m) ^ 2))) = (κ * m : ℝ) * √(log 2) := by
    rw [log_pow, sqrt_mul (by positivity)]
    push_cast
    rw [sqrt_sq (by positivity)]
  have h4 : ((4 : ℝ) ^ m)⁻¹ = exp (-(2 * m * log 2)) := by
    rw [exp_neg, show (2 * m * log 2) = (m : ℝ) * log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring,
      ← log_rpow (by norm_num), exp_log (by positivity), rpow_natCast]
  rw [hlogQ, h4, exp_le_exp]
  have hκ' : 2 * √(log 2) ≤ c * κ := by
    rw [div_le_iff₀ hc] at hκ; linarith
  have hm : (0 : ℝ) ≤ m := by positivity
  have : 2 * log 2 ≤ c * κ * √(log 2) := by nlinarith
  nlinarith

/-- **Theorem 3a.** Explicit admissible `κ`: `κ = ⌈2√(log 2)/c⌉₊ + 8`. -/
theorem exp_neg_sqrt_log_le_four_pow' {c : ℝ} (hc : 0 < c) (m : ℕ) :
    exp (-c * √(log ((2 : ℝ) ^ (((⌈2 * √(log 2) / c⌉₊ + 8) * m) ^ 2)))) ≤ ((4 : ℝ) ^ m)⁻¹ := by
  have := exp_neg_sqrt_log_le_four_pow hc (κ := ⌈2 * √(log 2) / c⌉₊ + 8)
    (by push_cast; linarith [Nat.le_ceil (2 * √(log 2) / c)]) m
  exact_mod_cast this

/-- **Theorem 3b.** `√y = Q^{4m}` for `y = 2^{8κ²m³}`, `Q = 2^{(κm)²}`. -/
theorem sqrt_y_eq (κ m : ℕ) :
    √((2 : ℝ) ^ (8 * κ ^ 2 * m ^ 3)) = ((2 : ℝ) ^ ((κ * m) ^ 2)) ^ (4 * m) := by
  rw [← pow_mul, show 8 * κ ^ 2 * m ^ 3 = 2 * ((κ * m) ^ 2 * (4 * m)) by ring, pow_mul,
    show ((2 : ℝ) ^ 2) ^ ((κ * m) ^ 2 * (4 * m)) = ((2 : ℝ) ^ ((κ * m) ^ 2 * (4 * m))) ^ 2 by
      rw [← pow_mul, ← pow_mul, mul_comm],
    sqrt_sq (by positivity)]

/-- The summation range `Finset.Ioc ⌊Q⌋₊ ⌊R⌋₊` is exactly `{p : Q < p ≤ R}`. -/
lemma mem_Ioc_floor_iff {Q R : ℝ} (hQ : 0 ≤ Q) (hR : 0 ≤ R) (p : ℕ) :
    p ∈ Finset.Ioc ⌊Q⌋₊ ⌊R⌋₊ ↔ Q < p ∧ (p : ℝ) ≤ R := by
  rw [Finset.mem_Ioc, Nat.floor_lt hQ, Nat.le_floor_iff hR]

/-- **Corollary (Theorems 2 + 3).** There are `K > 0` and `κ ∈ ℕ` with `κ ≥ 8` such that for
every `m ≥ 1`, with `Q = 2^{(κ m)²}`, every `C¹` `f` on `[0,1]` and every `M ≥ sup |f|`,
`|∑_{Q<p≤eQ} (log p / p) f(log(p/Q)) - ∫₀¹ f| ≤ K (3M + ∫₀¹ |f'|) 4^{-m}`. -/
theorem prime_sum_dyadic_scale :
    ∃ K > 0, ∃ κ : ℕ, 8 ≤ κ ∧ ∀ m : ℕ, 1 ≤ m → ∀ (f f' : ℝ → ℝ) (M : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s) →
      ContinuousOn f' (Set.Icc 0 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |f s| ≤ M) →
      |(∑ p ∈ Finset.Ioc ⌊(2 : ℝ) ^ ((κ * m) ^ 2)⌋₊ ⌊exp 1 * (2 : ℝ) ^ ((κ * m) ^ 2)⌋₊
            with p.Prime, log p / p * f (log (p / (2 : ℝ) ^ ((κ * m) ^ 2))))
          - ∫ s in (0 : ℝ)..1, f s|
        ≤ K * (3 * M + ∫ s in (0 : ℝ)..1, |f' s|) * ((4 : ℝ) ^ m)⁻¹ := by
  obtain ⟨K, hK, c, hc, hθ⟩ := theta_sub_self_le
  refine ⟨K, hK, ⌈2 * √(log 2) / c⌉₊ + 8, by omega, fun m hm f f' M hf hf' hM => ?_⟩
  have hn : 1 ≤ ((⌈2 * √(log 2) / c⌉₊ + 8) * m) ^ 2 := by
    have : 1 ≤ (⌈2 * √(log 2) / c⌉₊ + 8) * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hQ : (2 : ℝ) ≤ (2 : ℝ) ^ ((⌈2 * √(log 2) / c⌉₊ + 8) * m) ^ 2 := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  have h1 := prime_sum_sub_integral_le hK.le hc.le hθ hQ f f' M hf hf' hM
  have h2 := exp_neg_sqrt_log_le_four_pow' hc m
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hI : 0 ≤ ∫ s in (0 : ℝ)..1, |f' s| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  refine h1.trans ?_
  gcongr

end MellinBridge

#print axioms MellinBridge.theta_sub_self_le
#print axioms MellinBridge.prime_sum_sub_integral_le
#print axioms MellinBridge.prime_sum_sub_integral_le'
#print axioms MellinBridge.exp_neg_sqrt_log_le_four_pow
#print axioms MellinBridge.exp_neg_sqrt_log_le_four_pow'
#print axioms MellinBridge.sqrt_y_eq
#print axioms MellinBridge.mem_Ioc_floor_iff
#print axioms MellinBridge.prime_sum_dyadic_scale

import MellinAveraging.Minors.GUEFar

/-!
# Explicit row/column envelopes of the GUE-minor kernel (Cauchy–Schwarz)

The pointwise part of `GUEFar.MinorEnvelope`, proved: with `φ_j = gueHermiteFun j`,
`c_q = minorUpperCoeff`, `d_p = minorLowerCoeff`,
* `D_r(X) = K_r(X,X) = ∑_{j<r} φ_j(X)²` (diagonal blocks),
* `A₁(X) = ∑_q c_q φ_{r-q}(X)²`, `A₂(Y) = ∑_q c_q φ_{r'-q}(Y)²` (upper block),
* `B₁(X) = ∑_p d_p φ_{r+p}(X)²`, `B₂(Y) = ∑_p d_p φ_{r'+p}(Y)²` (lower block, convergent series),
satisfy, by Cauchy–Schwarz, `|K_r(X,Y)| ≤ √D_r(X)√D_r(Y)`, `|K_{r,r'}(X,Y)| ≤ √A₁(X)√A₂(Y)`,
`|K_{r',r}(Y,X)| ≤ √B₂(Y)√B₁(X)`. Hence the explicit envelopes
`R₁ = D_r + A₁/b`, `C₁ = D_r + B₁/c`,
`R₂ = D_{r'} + B₂/c`, `C₂ = D_{r'} + A₂/b`
satisfy all four row/column bounds with off-diagonal factors `b`, `c` (`minorEnvelope_of_integrals`).

What remains of `MinorEnvelope` is the thermal integral bound for the explicit effective weights
`√(R₁ C₁)`, `√(R₂ C₂)` (hypotheses `hI₁`, `hI₂`). `hfar_of_JN_explicit` restates `hfar` with
`b = c = L^{2/3}/k`, so that `hbc` holds automatically and the only analytic inputs left are these
integral bounds.
-/

open MeasureTheory Finset Real
open MellinAveraging.Literature

namespace MellinAveraging.Minors

/-! ## The coefficients -/

lemma minorLowerCoeff_nonneg (r r' p : ℕ) : 0 ≤ minorLowerCoeff r r' p := Real.sqrt_nonneg _

lemma minorUpperCoeff_nonneg (r r' q : ℕ) : 0 ≤ minorUpperCoeff r r' q := Real.sqrt_nonneg _

lemma dFac_nat_eq_sqrt_factorial (p r : ℕ) :
    dFac (p : ℤ) r = √(((r + p).factorial : ℝ) / (r.factorial : ℝ)) := by
  rw [dFac_nat_eq]
  congr 1
  have h := Nat.factorial_mul_descFactorial (n := r + p) (k := p) (by omega)
  rw [Nat.add_sub_cancel] at h
  have hf : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [eq_div_iff hf.ne', ← h]
  push_cast
  ring

/-- `d_p(r)/d_p(r+k)` is the paper's lower coefficient. -/
lemma minorLowerCoeff_eq (r k p : ℕ) :
    minorLowerCoeff r (r + k) p = dFac (p : ℤ) r / dFac (p : ℤ) (r + k) := by
  rw [dFac_nat_eq_sqrt_factorial, dFac_nat_eq_sqrt_factorial, ← Real.sqrt_div' _
    (by positivity : (0 : ℝ) ≤ ((r + k + p).factorial : ℝ) / ((r + k).factorial : ℝ))]
  unfold minorLowerCoeff
  congr 1
  have h1 : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have h2 : (0 : ℝ) < ((r + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h3 : (0 : ℝ) < ((r + k + p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp

lemma summable_minorLowerCoeff (r k : ℕ) (hk : 4 ≤ k) :
    Summable fun p => minorLowerCoeff r (r + k) p := by
  refine summable_of_sum_range_le (c := 1 + ((r : ℝ) + k) / (((k / 2 : ℕ) : ℝ) - 1))
    (fun p => minorLowerCoeff_nonneg _ _ _) (fun N => ?_)
  simp_rw [minorLowerCoeff_eq]
  exact sum_dFac_nat_ratio_le r k N hk

/-- Uniform bound on the paper's Hermite functions, `|φ_j| ≤ K₇ = 2^{-1/4} √7`. -/
lemma abs_gueHermiteFun_le_K₇ (j : ℕ) (X : ℝ) :
    |Hermite.gueHermiteFun j X| ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7 := by
  refine (HermiteBounds.abs_gueHermiteFun_le j X).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : (2 * (j : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      (by norm_num)
  calc √7 * (2 * (j : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ √7 * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = √7 := mul_one _

lemma summable_lower_sq (r k : ℕ) (hk : 4 ≤ k) (m : ℕ) (X : ℝ) :
    Summable fun p => minorLowerCoeff r (r + k) p * Hermite.gueHermiteFun (m + p) X ^ 2 := by
  refine ((summable_minorLowerCoeff r k hk).mul_right
    (((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2)).of_nonneg_of_le
    (fun p => mul_nonneg (minorLowerCoeff_nonneg _ _ _) (sq_nonneg _)) (fun p => ?_)
  apply mul_le_mul_of_nonneg_left _ (minorLowerCoeff_nonneg _ _ _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_gueHermiteFun_le_K₇ _ _) 2

/-! ## Cauchy–Schwarz -/

/-- Cauchy–Schwarz for series. -/
lemma abs_tsum_mul_le {a b : ℕ → ℝ} (ha : Summable fun p => a p ^ 2)
    (hb : Summable fun p => b p ^ 2) :
    |∑' p, a p * b p| ≤ √(∑' p, a p ^ 2) * √(∑' p, b p ^ 2) := by
  have hab : Summable fun p => a p * b p := by
    refine ((ha.add hb).div_const 2).of_norm_bounded (fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|a p| - |b p|), sq_abs (a p), sq_abs (b p)]
  have hlim := (hab.hasSum.tendsto_sum_nat).abs
  refine le_of_tendsto' hlim fun N => ?_
  calc |∑ p ∈ range N, a p * b p| ≤ ∑ p ∈ range N, |a p| * |b p| := by
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact sum_congr rfl fun p _ => abs_mul _ _
    _ ≤ √(∑ p ∈ range N, |a p| ^ 2) * √(∑ p ∈ range N, |b p| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑' p, a p ^ 2) * √(∑' p, b p ^ 2) := by
        simp_rw [sq_abs]
        gcongr
        · exact ha.sum_le_tsum _ fun p _ => sq_nonneg _
        · exact hb.sum_le_tsum _ fun p _ => sq_nonneg _

/-- Cauchy–Schwarz for finite weighted sums: `|∑ w a b| ≤ √(∑ w a²) √(∑ w b²)`, `w ≥ 0`. -/
lemma abs_sum_weighted_le {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |∑ i ∈ s, w i * a i * b i|
      ≤ √(∑ i ∈ s, w i * a i ^ 2) * √(∑ i ∈ s, w i * b i ^ 2) := by
  have e : ∀ i, w i * a i * b i = (√(w i) * a i) * (√(w i) * b i) := fun i => by
    have := Real.mul_self_sqrt (hw i)
    calc w i * a i * b i = (√(w i) * √(w i)) * a i * b i := by rw [this]
      _ = _ := by ring
  have e2 : ∀ i x, w i * x ^ 2 = |√(w i) * x| ^ 2 := fun i x => by
    rw [sq_abs, mul_pow, Real.sq_sqrt (hw i)]
  simp_rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul (√(w _) * a _), e2]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-! ## The four Cauchy–Schwarz bounds -/

/-- `D_r(X) = K_r(X,X)`. -/
noncomputable def diagEnv (r : ℕ) (X : ℝ) : ℝ := Hermite.gueKernel r X X

/-- `A₁(X) = ∑_q c_q φ_{r-q}(X)²`. -/
noncomputable def upperEnvR (r r' : ℕ) (X : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 r, minorUpperCoeff r r' q * Hermite.gueHermiteFun (r - q) X ^ 2

/-- `A₂(Y) = ∑_q c_q φ_{r'-q}(Y)²`. -/
noncomputable def upperEnvC (r r' : ℕ) (Y : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 r, minorUpperCoeff r r' q * Hermite.gueHermiteFun (r' - q) Y ^ 2

/-- `B₂(Y) = ∑_p d_p φ_{r'+p}(Y)²`. -/
noncomputable def lowerEnvR (r r' : ℕ) (Y : ℝ) : ℝ :=
  ∑' p, minorLowerCoeff r r' p * Hermite.gueHermiteFun (r' + p) Y ^ 2

/-- `B₁(X) = ∑_p d_p φ_{r+p}(X)²`. -/
noncomputable def lowerEnvC (r r' : ℕ) (X : ℝ) : ℝ :=
  ∑' p, minorLowerCoeff r r' p * Hermite.gueHermiteFun (r + p) X ^ 2

lemma diagEnv_nonneg (r : ℕ) (X : ℝ) : 0 ≤ diagEnv r X := by
  unfold diagEnv Hermite.gueKernel
  exact sum_nonneg fun j _ => mul_self_nonneg _

lemma gueHermiteFun_zero_pos (X : ℝ) : 0 < Hermite.gueHermiteFun 0 X := by
  unfold Hermite.gueHermiteFun
  simp only [Hermite.He_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, mul_one]
  positivity

lemma diagEnv_pos {N : ℕ} (hN : 1 ≤ N) (X : ℝ) : 0 < diagEnv N X := by
  unfold diagEnv Hermite.gueKernel
  have h0 := gueHermiteFun_zero_pos X
  calc (0 : ℝ) < Hermite.gueHermiteFun 0 X * Hermite.gueHermiteFun 0 X := mul_pos h0 h0
    _ ≤ ∑ j ∈ range N, Hermite.gueHermiteFun j X * Hermite.gueHermiteFun j X :=
        Finset.single_le_sum (f := fun j => Hermite.gueHermiteFun j X * Hermite.gueHermiteFun j X)
          (fun j _ => mul_self_nonneg _) (Finset.mem_range.2 (by omega))

lemma upperEnvR_nonneg (r r' : ℕ) (X : ℝ) : 0 ≤ upperEnvR r r' X :=
  sum_nonneg fun q _ => mul_nonneg (minorUpperCoeff_nonneg _ _ _) (sq_nonneg _)

lemma upperEnvC_nonneg (r r' : ℕ) (Y : ℝ) : 0 ≤ upperEnvC r r' Y :=
  sum_nonneg fun q _ => mul_nonneg (minorUpperCoeff_nonneg _ _ _) (sq_nonneg _)

lemma lowerEnvR_nonneg (r r' : ℕ) (Y : ℝ) : 0 ≤ lowerEnvR r r' Y :=
  tsum_nonneg fun p => mul_nonneg (minorLowerCoeff_nonneg _ _ _) (sq_nonneg _)

lemma lowerEnvC_nonneg (r r' : ℕ) (X : ℝ) : 0 ≤ lowerEnvC r r' X :=
  tsum_nonneg fun p => mul_nonneg (minorLowerCoeff_nonneg _ _ _) (sq_nonneg _)

theorem abs_gueKernel_le (r : ℕ) (X Y : ℝ) :
    |Hermite.gueKernel r X Y| ≤ √(diagEnv r X) * √(diagEnv r Y) := by
  have h := abs_sum_weighted_le (range r) (fun _ => (1 : ℝ))
    (fun j => Hermite.gueHermiteFun j X) (fun j => Hermite.gueHermiteFun j Y) (fun _ => zero_le_one)
  simp only [one_mul] at h
  unfold diagEnv Hermite.gueKernel
  simp_rw [← sq]
  exact h

theorem abs_minorKernelUpper_le (r r' : ℕ) (X Y : ℝ) :
    |minorKernelUpper r r' X Y| ≤ √(upperEnvR r r' X) * √(upperEnvC r r' Y) :=
  abs_sum_weighted_le (Icc 1 r) (fun q => minorUpperCoeff r r' q)
    (fun q => Hermite.gueHermiteFun (r - q) X) (fun q => Hermite.gueHermiteFun (r' - q) Y)
    (fun q => minorUpperCoeff_nonneg _ _ _)

theorem abs_minorKernelLower_le (r k : ℕ) (hk : 4 ≤ k) (Y X : ℝ) :
    |minorKernelLower r (r + k) Y X| ≤ √(lowerEnvR r (r + k) Y) * √(lowerEnvC r (r + k) X) := by
  have hd : ∀ p, 0 ≤ minorLowerCoeff r (r + k) p := fun p => minorLowerCoeff_nonneg _ _ _
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ,
      a = fun p => √(minorLowerCoeff r (r + k) p) * Hermite.gueHermiteFun (r + k + p) Y :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ,
      b = fun p => √(minorLowerCoeff r (r + k) p) * Hermite.gueHermiteFun (r + p) X := ⟨_, rfl⟩
  have ea : ∀ p, a p ^ 2 = minorLowerCoeff r (r + k) p * Hermite.gueHermiteFun (r + k + p) Y ^ 2 :=
    fun p => by rw [ha, mul_pow, Real.sq_sqrt (hd p)]
  have eb : ∀ p, b p ^ 2 = minorLowerCoeff r (r + k) p * Hermite.gueHermiteFun (r + p) X ^ 2 :=
    fun p => by rw [hb, mul_pow, Real.sq_sqrt (hd p)]
  have eab : ∀ p, minorLowerCoeff r (r + k) p * Hermite.gueHermiteFun (r + k + p) Y
      * Hermite.gueHermiteFun (r + p) X = a p * b p := fun p => by
    rw [ha, hb]
    have := Real.mul_self_sqrt (hd p)
    calc minorLowerCoeff r (r + k) p * Hermite.gueHermiteFun (r + k + p) Y
          * Hermite.gueHermiteFun (r + p) X
        = (√(minorLowerCoeff r (r + k) p) * √(minorLowerCoeff r (r + k) p))
            * Hermite.gueHermiteFun (r + k + p) Y * Hermite.gueHermiteFun (r + p) X := by
          rw [this]
      _ = _ := by ring
  have hsa : Summable fun p => a p ^ 2 := by
    simp_rw [ea]; exact summable_lower_sq r k hk (r + k) Y
  have hsb : Summable fun p => b p ^ 2 := by
    simp_rw [eb]; exact summable_lower_sq r k hk r X
  have h := abs_tsum_mul_le hsa hsb
  simp_rw [ea, eb] at h
  unfold minorKernelLower lowerEnvR lowerEnvC
  rw [abs_neg]
  simp_rw [eab]
  exact h

/-! ## Explicit envelopes -/

/-- The level-`r` row envelope `R₁ = D_r + A₁/b`. -/
noncomputable def envR₁ (r r' : ℕ) (b : ℝ) (X : ℝ) : ℝ :=
  diagEnv r X + upperEnvR r r' X / b

/-- The level-`r` column envelope `C₁ = D_r + B₁/c`. -/
noncomputable def envC₁ (r r' : ℕ) (c : ℝ) (X : ℝ) : ℝ :=
  diagEnv r X + lowerEnvC r r' X / c

/-- The level-`r'` row envelope `R₂ = D_{r'} + B₂/c`. -/
noncomputable def envR₂ (r r' : ℕ) (c : ℝ) (Y : ℝ) : ℝ :=
  diagEnv r' Y + lowerEnvR r r' Y / c

/-- The level-`r'` column envelope `C₂ = D_{r'} + A₂/b`. -/
noncomputable def envC₂ (r r' : ℕ) (b : ℝ) (Y : ℝ) : ℝ :=
  diagEnv r' Y + upperEnvC r r' Y / b

lemma measurable_diagEnv (r : ℕ) : Measurable (diagEnv r) := by
  unfold diagEnv Hermite.gueKernel
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_gueHermiteFun j).mul (measurable_gueHermiteFun j)

lemma measurable_upperEnvR (r r' : ℕ) : Measurable (upperEnvR r r') :=
  Finset.measurable_sum _ fun q _ => ((measurable_gueHermiteFun _).pow_const 2).const_mul _

lemma measurable_upperEnvC (r r' : ℕ) : Measurable (upperEnvC r r') :=
  Finset.measurable_sum _ fun q _ => ((measurable_gueHermiteFun _).pow_const 2).const_mul _

lemma measurable_lowerEnvR (r k : ℕ) (hk : 4 ≤ k) : Measurable (lowerEnvR r (r + k)) :=
  measurable_of_tendsto_metrizable (f := fun N Y => ∑ p ∈ range N,
      minorLowerCoeff r (r + k) p * Hermite.gueHermiteFun (r + k + p) Y ^ 2)
    (fun N => Finset.measurable_sum _ fun p _ =>
      ((measurable_gueHermiteFun _).pow_const 2).const_mul _)
    (tendsto_pi_nhds.2 fun Y => (summable_lower_sq r k hk (r + k) Y).hasSum.tendsto_sum_nat)

lemma measurable_lowerEnvC (r k : ℕ) (hk : 4 ≤ k) : Measurable (lowerEnvC r (r + k)) :=
  measurable_of_tendsto_metrizable (f := fun N X => ∑ p ∈ range N,
      minorLowerCoeff r (r + k) p * Hermite.gueHermiteFun (r + p) X ^ 2)
    (fun N => Finset.measurable_sum _ fun p _ =>
      ((measurable_gueHermiteFun _).pow_const 2).const_mul _)
    (tendsto_pi_nhds.2 fun X => (summable_lower_sq r k hk r X).hasSum.tendsto_sum_nat)

/-- `√x √y ≤ e √X √Y` whenever `x/e ≤ X`, `y/e ≤ Y`, `e > 0`. -/
lemma sqrt_mul_sqrt_le_scaled {x y e X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < e)
    (hX : x / e ≤ X) (hY : y / e ≤ Y) : √x * √y ≤ e * (√X * √Y) := by
  have h1 : √x = √e * √(x / e) := by
    rw [← Real.sqrt_mul he.le]; congr 1; field_simp
  have h2 : √y = √e * √(y / e) := by
    rw [← Real.sqrt_mul he.le]; congr 1; field_simp
  have hee : √e * √e = e := Real.mul_self_sqrt he.le
  rw [h1, h2]
  calc √e * √(x / e) * (√e * √(y / e)) = (√e * √e) * (√(x / e) * √(y / e)) := by ring
    _ = e * (√(x / e) * √(y / e)) := by rw [hee]
    _ ≤ e * (√X * √Y) := by
        gcongr

/-- **The pointwise part of `MinorEnvelope`.** With the explicit envelopes, only the thermal
integral bounds of the effective weights `√(R₁ C₁)`, `√(R₂ C₂)` remain as hypotheses. -/
theorem minorEnvelope_of_integrals {r k : ℕ} (hr : 1 ≤ r) (hk : 4 ≤ k) {n n' : ℕ} (f : Fin n → ℝ → ℝ)
    (g : Fin n' → ℝ → ℝ) {b c θ Λ : ℝ} (hb : 0 < b) (hc : 0 < c) (hθ : 1 ≤ θ) (hbθ : b ≤ θ)
    (hcθ : c ≤ θ)
    (hI₁ : ∀ s : Finset (Fin n), s.Nonempty →
      Integrable (fun t => |blockProd f s t| * envOf (envR₁ r (r + k) b) (envC₁ r (r + k) c) t) ∧
      ∫ t, |blockProd f s t| * envOf (envR₁ r (r + k) b) (envC₁ r (r + k) c) t ≤ Λ)
    (hI₂ : ∀ s : Finset (Fin n'), s.Nonempty →
      Integrable (fun t => |blockProd g s t| * envOf (envR₂ r (r + k) c) (envC₂ r (r + k) b) t) ∧
      ∫ t, |blockProd g s t| * envOf (envR₂ r (r + k) c) (envC₂ r (r + k) b) t ≤ Λ) :
    MinorEnvelope r (r + k) f g b c θ Λ := by
  have hD := diagEnv_nonneg
  have hDp : ∀ X, 0 < diagEnv r X := diagEnv_pos hr
  have hDp' : ∀ X, 0 < diagEnv (r + k) X := diagEnv_pos (by omega)
  refine ⟨envR₁ r (r + k) b, envC₁ r (r + k) c, envR₂ r (r + k) c, envC₂ r (r + k) b,
    fun X => add_pos_of_pos_of_nonneg (hDp X) (div_nonneg (upperEnvR_nonneg _ _ _) hb.le),
    fun X => add_pos_of_pos_of_nonneg (hDp X) (div_nonneg (lowerEnvC_nonneg _ _ _) hc.le),
    fun Y => add_pos_of_pos_of_nonneg (hDp' Y) (div_nonneg (lowerEnvR_nonneg _ _ _) hc.le),
    fun Y => add_pos_of_pos_of_nonneg (hDp' Y) (div_nonneg (upperEnvC_nonneg _ _ _) hb.le),
    ?_, ?_, ?_, ?_, hθ, hb.le, hbθ, hc.le, hcθ, ?_, ?_, ?_, ?_, hI₁, hI₂⟩
  · exact (measurable_diagEnv r).add ((measurable_upperEnvR _ _).div_const _)
  · exact (measurable_diagEnv r).add ((measurable_lowerEnvC r k hk).div_const _)
  · exact (measurable_diagEnv _).add ((measurable_lowerEnvR r k hk).div_const _)
  · exact (measurable_diagEnv _).add ((measurable_upperEnvC _ _).div_const _)
  · -- diagonal block at level `r`
    intro s t
    rw [one_mul]
    refine (abs_gueKernel_le r s t).trans ?_
    unfold envR₁ envC₁
    gcongr
    · have := div_nonneg (upperEnvR_nonneg r (r + k) s) hb.le; linarith
    · have := div_nonneg (lowerEnvC_nonneg r (r + k) t) hc.le; linarith
  · -- upper block
    intro s t
    refine (abs_minorKernelUpper_le r (r + k) s t).trans ?_
    unfold envR₁ envC₂
    exact sqrt_mul_sqrt_le_scaled (upperEnvR_nonneg r (r + k) s) (upperEnvC_nonneg r (r + k) t)
      hb (by linarith [hD r s]) (by linarith [hD (r + k) t])
  · -- lower block
    intro t s
    refine (abs_minorKernelLower_le r k hk t s).trans ?_
    unfold envR₂ envC₁
    exact sqrt_mul_sqrt_le_scaled (lowerEnvR_nonneg r (r + k) t) (lowerEnvC_nonneg r (r + k) s)
      hc (by linarith [hD (r + k) t]) (by linarith [hD r s])
  · -- diagonal block at level `r'`
    intro s t
    rw [one_mul]
    refine (abs_gueKernel_le (r + k) s t).trans ?_
    unfold envR₂ envC₂
    gcongr
    · have := div_nonneg (lowerEnvR_nonneg r (r + k) s) hc.le; linarith
    · have := div_nonneg (upperEnvC_nonneg r (r + k) t) hb.le; linarith

end MellinAveraging.Minors

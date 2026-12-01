import MellinAveraging.TopGrav.Amplitudes

/-!
# The JT low-temperature limit (§2, `eq:cl-Lampower`)

The JT amplitude glues `n` trumpets onto the Weil–Petersson volume, a polynomial in the `b_i²` of
degree `3g-3+n` whose top-degree part is `Ṽ_{g,n}` (the terms with powers of `κ₁` have lower
degree). Under `β → Λβ`, rescaling `b → √Λ b` gives one factor `Λ^{1/2}` per boundary and
`Λ^k` from the degree-`k` part, so the top part dominates with total power
`Λ^{3g-3+n} Λ^{n/2} = Λ^{(3/2)(2g+n-2)}`, and each lower degree costs `1/Λ`.

We prove this for an *arbitrary* polynomial `V(b) = P(b_1², …, b_n²)` with `deg P ≤ D`: the
statement only uses the top-degree part, which is what the limit uses. Polynomials in `y_i = b_i²`
are `MvPolynomial (Fin n) ℝ`; the homogeneous part of degree `k` is
`MvPolynomial.homogeneousComponent k P`.

## Main statements

* `gluePoly`, `trumpetGlue_eval`: the gluing integral of `P(b²)` as a linear functional of `P`.
* `trumpetGlue_rescale`: the change of variables `b → √Λ b`,
  `∫∏[b db Z_tr(Λβ,b)] V(b) = Λ^{n/2} ∫∏[b db Z_tr(β,b)] V(√Λ b)` (first part of `eq:cl-Lampower`).
* `gluePoly_scale_expansion`: exact expansion `∑_{k ≤ D} Λ^{k + n/2} (degree-k part glued at β)`.
* `trumpetGlue_lowTemperature`: `glue(Λβ, P) = Λ^{D + n/2} glue(β, P_D) + O(Λ^{D + n/2 - 1})`.
* `amplitude_lowTemperature`: for stable `(g,n)` and any `P` of degree `≤ 3g-3+n` whose top part is
  `Ṽ_{g,n}`, `u^{2-2g-n} glue(Λβ, P) = Λ^{(3/2)(2g+n-2)} Z_{g,n}(β) + O(Λ^{(3/2)(2g+n-2) - 1})`.
* `tendsto_amplitude_doubleScaling`: with `S̃₀ = S₀ - (3/2) log Λ` fixed, i.e.
  `u = ũ Λ^{3/2}`, the JT-type amplitude converges to the topological-gravity amplitude
  `Z_{g,n}(β; ũ)` as `Λ → ∞`.
-/

open Real MeasureTheory Set Nat Finset MvPolynomial Filter Asymptotics Topology

namespace MellinAveraging.TopGrav

/-! ## Gluing as a linear functional on polynomials in `b²` -/

/-- The gluing functional: `y^m ↦ ∏_i trumpetMoment m_i β_i`, extended linearly. -/
noncomputable def gluePoly {n : ℕ} (β : Fin n → ℝ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  (basisMonomials (Fin n) ℝ).constr ℝ fun m => ∏ i, trumpetMoment (m i) (β i)

theorem gluePoly_monomial {n : ℕ} (β : Fin n → ℝ) (m : Fin n →₀ ℕ) (c : ℝ) :
    gluePoly β (monomial m c) = c * ∏ i, trumpetMoment (m i) (β i) := by
  have : monomial m c = c • (basisMonomials (Fin n) ℝ m) := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, gluePoly, Module.Basis.constr_basis, smul_eq_mul]

theorem gluePoly_eq_sum {n : ℕ} (β : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    gluePoly β P = ∑ m ∈ P.support, P.coeff m * ∏ i, trumpetMoment (m i) (β i) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => gluePoly_monomial β m _

/-- The gluing integral of `V(b) = P(b_1², …, b_n²)` is `gluePoly β P`. -/
theorem trumpetGlue_eval {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, 0 < β i)
    (P : MvPolynomial (Fin n) ℝ) :
    trumpetGlue β (fun b => eval (fun i => b i ^ 2) P) = gluePoly β P := by
  have e : (fun b : Fin n → ℝ => eval (fun i => b i ^ 2) P) =
      fun b => ∑ m ∈ P.support, P.coeff m * ∏ i, (b i ^ 2) ^ m i := by
    funext b; rw [eval_eq']
  rw [e, gluePoly_eq_sum]
  exact trumpetGlue_sum hβ P.support (fun m => P.coeff m) (fun m i => m i)

/-- `Z_{g,n}` through the gluing functional. -/
theorem amplitude_eq_gluePoly (g : ℕ) {n : ℕ} (u : ℝ) {β : Fin n → ℝ} (hβ : ∀ i, 0 < β i) :
    amplitude g u β = u ^ (2 - 2 * (g : ℤ) - n) * gluePoly β (tildeVPoly g n) := by
  rw [amplitude, ← trumpetGlue_eval hβ]
  congr 2
  funext b
  exact (eval_tildeVPoly g b).symm

/-! ## Scaling -/

theorem trumpetMoment_smul (k : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (β : ℝ) :
    trumpetMoment k (Λ * β) = Λ ^ k * √Λ * trumpetMoment k β := by
  rw [trumpetMoment, trumpetMoment, sqrt_mul hΛ, mul_pow]; ring

/-- A homogeneous part of degree `j` picks up `Λ^{j + n/2}` under `β → Λβ`. -/
theorem gluePoly_smul_of_isHomogeneous {n : ℕ} {P : MvPolynomial (Fin n) ℝ} {j : ℕ}
    (hP : P.IsHomogeneous j) {Λ : ℝ} (hΛ : 0 ≤ Λ) (β : Fin n → ℝ) :
    gluePoly (fun i => Λ * β i) P = Λ ^ j * √Λ ^ n * gluePoly β P := by
  rw [gluePoly_eq_sum, gluePoly_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i, m i = j := by
    by_contra h
    exact (mem_support_iff.1 hm) (hP.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum]))
  simp_rw [trumpetMoment_smul _ hΛ]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **The rescaling `b → √Λ b`** (first part of `eq:cl-Lampower`): each boundary measure
`b db Z_tr(Λβ, b)` becomes `Λ^{1/2} b db Z_tr(β, b)`. -/
theorem trumpetGlue_rescale {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, 0 < β i) {Λ : ℝ} (hΛ : 0 < Λ)
    (P : MvPolynomial (Fin n) ℝ) :
    trumpetGlue (fun i => Λ * β i) (fun b => eval (fun i => b i ^ 2) P) =
      √Λ ^ n * trumpetGlue β (fun b => eval (fun i => (√Λ * b i) ^ 2) P) := by
  have e : (fun b : Fin n → ℝ => eval (fun i => (√Λ * b i) ^ 2) P) =
      fun b => ∑ m ∈ P.support, (P.coeff m * Λ ^ (∑ i, m i)) * ∏ i, (b i ^ 2) ^ m i := by
    funext b
    rw [eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc]
    congr 1
    simp_rw [mul_pow, sq_sqrt hΛ.le]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum : trumpetGlue β (fun b => ∑ m ∈ P.support,
        (P.coeff m * Λ ^ (∑ i, m i)) * ∏ i, (b i ^ 2) ^ m i) =
      ∑ m ∈ P.support, (P.coeff m * Λ ^ (∑ i, m i)) * ∏ i, trumpetMoment (m i) (β i) :=
    trumpetGlue_sum hβ P.support (fun m => P.coeff m * Λ ^ (∑ i, m i)) (fun m i => m i)
  rw [trumpetGlue_eval (fun i => mul_pos hΛ (hβ i)), e, hsum, gluePoly_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [trumpetMoment_smul _ hΛ.le]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma sum_homogeneousComponent_of_totalDegree_le {n : ℕ} {P : MvPolynomial (Fin n) ℝ} {D : ℕ}
    (hP : P.totalDegree ≤ D) :
    ∑ j ∈ range (D + 1), homogeneousComponent j P = P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    exact homogeneousComponent_eq_zero j P (by omega)

/-- **Exact expansion**: `glue(Λβ, P) = ∑_{k ≤ D} Λ^k Λ^{n/2} glue(β, P_k)`. -/
theorem gluePoly_scale_expansion {n : ℕ} {P : MvPolynomial (Fin n) ℝ} {D : ℕ}
    (hP : P.totalDegree ≤ D) {Λ : ℝ} (hΛ : 0 ≤ Λ) (β : Fin n → ℝ) :
    gluePoly (fun i => Λ * β i) P =
      ∑ j ∈ range (D + 1), Λ ^ j * √Λ ^ n * gluePoly β (homogeneousComponent j P) := by
  conv_lhs => rw [← sum_homogeneousComponent_of_totalDegree_le hP]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    gluePoly_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous j P) hΛ β

/-- The lower-degree parts are suppressed by `1/Λ`. -/
theorem gluePoly_scale_isBigO {n : ℕ} {P : MvPolynomial (Fin n) ℝ} {D : ℕ}
    (hP : P.totalDegree ≤ D) (β : Fin n → ℝ) :
    (fun Λ : ℝ => gluePoly (fun i => Λ * β i) P -
        Λ ^ D * √Λ ^ n * gluePoly β (homogeneousComponent D P)) =O[atTop]
      fun Λ : ℝ => Λ ^ ((D : ℝ) - 1) * √Λ ^ n := by
  have key : (fun Λ : ℝ => ∑ j ∈ range D,
        Λ ^ j * √Λ ^ n * gluePoly β (homogeneousComponent j P)) =ᶠ[atTop]
      fun Λ : ℝ => gluePoly (fun i => Λ * β i) P -
        Λ ^ D * √Λ ^ n * gluePoly β (homogeneousComponent D P) := by
    filter_upwards [eventually_ge_atTop 0] with Λ hΛ
    rw [gluePoly_scale_expansion hP hΛ, Finset.sum_range_succ]
    ring
  refine IsBigO.congr' ?_ key EventuallyEq.rfl
  refine IsBigO.fun_sum fun j hj => ?_
  have hj' : (j : ℝ) ≤ (D : ℝ) - 1 := by
    have h1 := Finset.mem_range.1 hj
    have h2 : (j : ℝ) + 1 ≤ D := by exact_mod_cast h1
    linarith
  refine IsBigO.of_bound |gluePoly β (homogeneousComponent j P)| ?_
  filter_upwards [eventually_ge_atTop 1] with Λ hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  have h1 : Λ ^ j ≤ Λ ^ ((D : ℝ) - 1) := by
    rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hΛ hj'
  have h2 : 0 ≤ √Λ ^ n := pow_nonneg (sqrt_nonneg _) _
  have h3 : 0 ≤ |gluePoly β (homogeneousComponent j P)| := abs_nonneg _
  have hf : ‖Λ ^ j * √Λ ^ n * gluePoly β (homogeneousComponent j P)‖ =
      Λ ^ j * √Λ ^ n * |gluePoly β (homogeneousComponent j P)| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hΛ0 j) h2)]
  have hg : ‖Λ ^ ((D : ℝ) - 1) * √Λ ^ n‖ = Λ ^ ((D : ℝ) - 1) * √Λ ^ n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hΛ0 _) h2)]
  show ‖Λ ^ j * √Λ ^ n * gluePoly β (homogeneousComponent j P)‖ ≤
    |gluePoly β (homogeneousComponent j P)| * ‖Λ ^ ((D : ℝ) - 1) * √Λ ^ n‖
  rw [hf, hg]
  calc Λ ^ j * √Λ ^ n * |gluePoly β (homogeneousComponent j P)|
      ≤ Λ ^ ((D : ℝ) - 1) * √Λ ^ n * |gluePoly β (homogeneousComponent j P)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) h3
    _ = |gluePoly β (homogeneousComponent j P)| * (Λ ^ ((D : ℝ) - 1) * √Λ ^ n) := by ring

lemma sqrt_pow_eq_rpow {Λ : ℝ} (hΛ : 0 ≤ Λ) (n : ℕ) : √Λ ^ n = Λ ^ ((n : ℝ) / 2) := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hΛ]
  ring_nf

/-- **Low-temperature limit for an arbitrary polynomial volume** `V(b) = P(b²)`, `deg P ≤ D`:
`∫∏[b db Z_tr(Λβ,b)] V = Λ^{D + n/2} ∫∏[b db Z_tr(β,b)] V_top + O(Λ^{D + n/2 - 1})`,
`V_top(b) = P_D(b²)` the top-degree part. -/
theorem trumpetGlue_lowTemperature {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, 0 < β i)
    (P : MvPolynomial (Fin n) ℝ) {D : ℕ} (hP : P.totalDegree ≤ D) :
    (fun Λ : ℝ => trumpetGlue (fun i => Λ * β i) (fun b => eval (fun i => b i ^ 2) P) -
        Λ ^ ((D : ℝ) + n / 2) *
          trumpetGlue β (fun b => eval (fun i => b i ^ 2) (homogeneousComponent D P)))
      =O[atTop] fun Λ : ℝ => Λ ^ ((D : ℝ) + n / 2 - 1) := by
  refine (gluePoly_scale_isBigO hP β).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with Λ hΛ
    rw [trumpetGlue_eval (fun i => mul_pos hΛ (hβ i)), trumpetGlue_eval hβ,
      sqrt_pow_eq_rpow hΛ.le, rpow_add hΛ, rpow_natCast]
  · filter_upwards [eventually_gt_atTop 0] with Λ hΛ
    rw [sqrt_pow_eq_rpow hΛ.le, ← rpow_add hΛ]
    ring_nf

/-- The power count `(3g-3+n) + n/2 = (3/2)(2g+n-2)` (stable `(g,n)`). -/
lemma dimM_add_half {g n : ℕ} (h : 2 < 2 * g + n) :
    (dimM g n : ℝ) + n / 2 = (3 / 2 : ℝ) * (2 * g + n - 2) := by
  have : 3 ≤ 3 * g + n := by omega
  rw [dimM, Nat.cast_sub this]
  push_cast
  ring

/-- **`eq:cl-Lampower`**: for stable `(g,n)` and any polynomial volume `V(b) = P(b²)` of degree
`≤ 3g-3+n` in the `b_i²` whose top-degree part is `Ṽ_{g,n}` (e.g. the Weil–Petersson volume),
`u^{2-2g-n} ∫∏[b db Z_tr(Λβ,b)] V = Λ^{(3/2)(2g+n-2)} Z_{g,n}(β) + O(Λ^{(3/2)(2g+n-2) - 1})`. -/
theorem amplitude_lowTemperature {g n : ℕ} (hst : 2 < 2 * g + n) (u : ℝ) {β : Fin n → ℝ}
    (hβ : ∀ i, 0 < β i) (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ dimM g n)
    (htop : homogeneousComponent (dimM g n) P = tildeVPoly g n) :
    (fun Λ : ℝ => u ^ (2 - 2 * (g : ℤ) - n) *
          trumpetGlue (fun i => Λ * β i) (fun b => eval (fun i => b i ^ 2) P) -
        Λ ^ ((3 / 2 : ℝ) * (2 * g + n - 2)) * amplitude g u β)
      =O[atTop] fun Λ : ℝ => Λ ^ ((3 / 2 : ℝ) * (2 * g + n - 2) - 1) := by
  have h := (trumpetGlue_lowTemperature hβ P hP).const_mul_left (u ^ (2 - 2 * (g : ℤ) - n))
  rw [dimM_add_half hst, htop] at h
  refine h.congr (fun Λ => ?_) (fun Λ => rfl)
  have : trumpetGlue β (fun b => eval (fun i => b i ^ 2) (tildeVPoly g n)) =
      trumpetGlue β (tildeV g) := by
    congr 1; funext b; exact eval_tildeVPoly g b
  rw [this, amplitude]
  ring

/-- **Double-scaling limit**: with `S̃₀ = S₀ - (3/2) log Λ` held fixed, i.e. `u = ũ Λ^{3/2}`
(`ũ = e^{S̃₀}`), the amplitude built from any such polynomial volume converges to the
topological-gravity amplitude `Z_{g,n}(β; ũ)` as `Λ → ∞`. -/
theorem tendsto_amplitude_doubleScaling {g n : ℕ} (hst : 2 < 2 * g + n) (ũ : ℝ)
    {β : Fin n → ℝ} (hβ : ∀ i, 0 < β i) (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree ≤ dimM g n) (htop : homogeneousComponent (dimM g n) P = tildeVPoly g n) :
    Tendsto (fun Λ : ℝ => (ũ * Λ ^ (3 / 2 : ℝ)) ^ (2 - 2 * (g : ℤ) - n) *
        trumpetGlue (fun i => Λ * β i) (fun b => eval (fun i => b i ^ 2) P))
      atTop (𝓝 (amplitude g ũ β)) := by
  have hO := amplitude_lowTemperature hst ũ hβ P hP htop
  set e : ℝ := (3 / 2 : ℝ) * (2 * g + n - 2) with he
  have hsmall : Tendsto (fun Λ : ℝ => Λ ^ (-e) *
      (ũ ^ (2 - 2 * (g : ℤ) - n) *
          trumpetGlue (fun i => Λ * β i) (fun b => eval (fun i => b i ^ 2) P) -
        Λ ^ e * amplitude g ũ β)) atTop (𝓝 0) := by
    have h1 := (isBigO_refl (fun Λ : ℝ => Λ ^ (-e)) atTop).mul hO
    have h2 : (fun Λ : ℝ => Λ ^ (-e) * Λ ^ (e - 1)) =ᶠ[atTop] fun Λ => Λ ^ (-(1 : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with Λ hΛ
      rw [← rpow_add hΛ]
      ring_nf
    exact (h1.congr' EventuallyEq.rfl h2).trans_tendsto (tendsto_rpow_neg_atTop one_pos)
  have hlim := hsmall.const_add (amplitude g ũ β)
  rw [add_zero] at hlim
  refine Tendsto.congr' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with Λ hΛ
  have hpow : (ũ * Λ ^ (3 / 2 : ℝ)) ^ (2 - 2 * (g : ℤ) - n) =
      ũ ^ (2 - 2 * (g : ℤ) - n) * Λ ^ (-e) := by
    rw [mul_zpow, ← rpow_intCast (Λ ^ (3 / 2 : ℝ)), ← rpow_mul hΛ.le]
    congr 2
    rw [he]
    push_cast
    ring
  have hinv : Λ ^ (-e) * Λ ^ e = 1 := by
    rw [← rpow_add hΛ]; simp
  rw [hpow]
  linear_combination (-amplitude g ũ β) * hinv

end MellinAveraging.TopGrav

import MellinAveraging.TopGrav.Volumes
import MellinAveraging.RankAverage

/-!
# Amplitudes of topological gravity `Z_{g,n}(β)` (§2, `sec:topgrav`)

With `u = e^{S_0}` and the trumpet `Z_tr(β,b) = (4πβ)^{-1/2} e^{-b²/(4β)}`
(`MellinAveraging.RankAverage.trumpet`), the connected amplitude of genus `g` with `n` boundaries
is
```
Z_{g,n}(β_1,…,β_n) = u^{2-2g-n} ∫_{ℝ_+^n} ∏_i [b_i db_i Z_tr(β_i,b_i)] Ṽ_{g,n}(b),
```
`amplitude g u β` below (the integral over `ℝ_+^n` is the Lebesgue integral over
`Set.univ.pi fun _ => Ioi 0`, `trumpetGlue`). Each boundary integral is a Gaussian moment,
`∫_0^∞ b^{2d+1} e^{-b²/(4β)} db = d! (4β)^{d+1}/2` (`integral_odd_pow_mul_exp_trumpet`), so
```
Z_{g,n}(β) = u^{2-2g-n} ∑_{|d|=3g-3+n} ⟨τ_d⟩_g ∏_i 2^{d_i} β_i^{d_i + 1/2}/√π     (`amplitude_eq`).
```

## Disk and cylinder

These are not gluing amplitudes of a volume (`tildeV` vanishes for `(0,1)` and `(0,2)`).
* The cylinder follows the paper: two trumpets glued with the measure `b db` ("`V_{0,2} = δ`"),
  `cylinder`, `= √(β₁β₂)/(2π(β₁+β₂))` by `RankAverage.integral_doubleTrumpet` (`cylinder_eq`).
* The disk is *taken as given by the paper's formula* `Z_{0,1} = u/(4√π β^{3/2})` (`disk`, the
  leading term of `eq:AiryDisk`); `disk_rescale` records its low-temperature power `Λ^{-3/2}`.

## Main statements

* `integral_odd_pow_mul_exp_neg_mul_sq`, `integral_odd_pow_mul_exp_trumpet`,
  `trumpetMoment`, `integral_trumpet_moment`.
* `trumpetGlue`, `trumpetGlue_sum` (closed form for any polynomial in the `b_i²`).
* `amplitude`, `boundaryWeight`, `amplitude_eq`.
* Values: `amplitude_zero_three`, `amplitude_one_one`, `amplitude_zero_four`, `amplitude_one_two`,
  `amplitude_two_one`, `amplitude_three_one`.
* `disk`, `disk_rescale`; `cylinder`, `cylinder_eq`.
-/

open Real MeasureTheory Set Nat Finset MvPolynomial

namespace MellinAveraging.TopGrav

open MellinAveraging.RankAverage (trumpet integral_doubleTrumpet)

/-! ## One boundary: Gaussian moments -/

lemma integrableOn_odd_pow_mul_exp_neg_mul_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun b : ℝ => b ^ (2 * k + 1) * exp (-c * b ^ 2)) (Ioi 0) := by
  have hq : (-1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := ((2 * k + 1 : ℕ) : ℝ))
    (b := c) hq (by norm_num) hc
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [rpow_natCast, rpow_two]

/-- `∫_0^∞ b^{2k+1} e^{-c b²} db = k!/(2 c^{k+1})`. -/
theorem integral_odd_pow_mul_exp_neg_mul_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ b in Ioi (0 : ℝ), b ^ (2 * k + 1) * exp (-c * b ^ 2) = k ! / (2 * c ^ (k + 1)) := by
  have hq : (-1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * k + 1 : ℕ) : ℝ)) (b := c)
    (by norm_num) hq hc
  have e : ∀ x : ℝ, x ^ (((2 * k + 1 : ℕ) : ℝ)) * exp (-c * x ^ (2 : ℝ)) =
      x ^ (2 * k + 1) * exp (-c * x ^ 2) := by
    intro x; rw [rpow_natCast, rpow_two]
  simp_rw [e] at h
  rw [h]
  have h1 : (((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 := by push_cast; ring
  have h2 : -(((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = -(((k + 1 : ℕ) : ℝ)) := by push_cast; ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, rpow_neg hc.le, rpow_natCast]
  have : 0 < c ^ (k + 1) := pow_pos hc _
  field_simp

/-- The paper's moment `∫_0^∞ b^{2d+1} e^{-b²/(4β)} db = d! (4β)^{d+1}/2`. -/
theorem integral_odd_pow_mul_exp_trumpet (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∫ b in Ioi (0 : ℝ), b ^ (2 * k + 1) * exp (-b ^ 2 / (4 * β)) =
      k ! * (4 * β) ^ (k + 1) / 2 := by
  have e : ∀ b : ℝ, b ^ (2 * k + 1) * exp (-b ^ 2 / (4 * β)) =
      b ^ (2 * k + 1) * exp (-(1 / (4 * β)) * b ^ 2) := by
    intro b; congr 2; ring
  simp_rw [e]
  rw [integral_odd_pow_mul_exp_neg_mul_sq k (by positivity)]
  rw [one_div, inv_pow]
  have : 0 < (4 * β) ^ (k + 1) := by positivity
  field_simp

/-- The trumpet moment `∫_0^∞ b db Z_tr(β,b) b^{2k} = k! 4^k β^{k+1/2}/√π`. -/
noncomputable def trumpetMoment (k : ℕ) (β : ℝ) : ℝ := k ! * 4 ^ k * β ^ k * √β / √π

lemma trumpet_moment_eq (k : ℕ) (β b : ℝ) :
    b * trumpet β b * (b ^ 2) ^ k =
      (√(4 * π * β))⁻¹ * (b ^ (2 * k + 1) * exp (-b ^ 2 / (4 * β))) := by
  simp only [trumpet]; ring

lemma integrableOn_trumpet_moment (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun b : ℝ => b * trumpet β b * (b ^ 2) ^ k) (Ioi 0) := by
  simp_rw [trumpet_moment_eq]
  refine Integrable.const_mul ?_ _
  have h := integrableOn_odd_pow_mul_exp_neg_mul_sq k (c := 1 / (4 * β)) (by positivity)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only
  congr 2; ring

theorem integral_trumpet_moment (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∫ b in Ioi (0 : ℝ), b * trumpet β b * (b ^ 2) ^ k = trumpetMoment k β := by
  simp_rw [trumpet_moment_eq]
  rw [integral_const_mul, integral_odd_pow_mul_exp_trumpet k hβ, trumpetMoment]
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ β = t ^ 2 := ⟨√β, sqrt_pos.2 hβ, (sq_sqrt hβ.le).symm⟩
  have hs : √(4 * π * t ^ 2) = 2 * √π * t := by
    rw [show 4 * π * t ^ 2 = (2 * t) ^ 2 * π by ring, sqrt_mul (by positivity),
      sqrt_sq (by positivity)]
    ring
  rw [hs, sqrt_sq ht.le]
  have hpi : 0 < √π := sqrt_pos.2 pi_pos
  field_simp
  ring

/-! ## Gluing `n` trumpets -/

/-- `∫_{ℝ_+^n} ∏_i [b_i db_i Z_tr(β_i,b_i)] V(b)`. -/
noncomputable def trumpetGlue {n : ℕ} (β : Fin n → ℝ) (V : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ b in Set.univ.pi (fun _ : Fin n => Ioi (0 : ℝ)), (∏ i, b i * trumpet (β i) (b i)) * V b

lemma trumpetGlue_eq_pi {n : ℕ} (β : Fin n → ℝ) (V : (Fin n → ℝ) → ℝ) :
    trumpetGlue β V = ∫ b, (∏ i, b i * trumpet (β i) (b i)) * V b
      ∂(Measure.pi fun _ : Fin n => volume.restrict (Ioi (0 : ℝ))) := by
  rw [trumpetGlue, volume_pi, Measure.restrict_pi_pi]

/-- **Closed form of the gluing** for a polynomial in the `b_i²`: each monomial `∏ (b_i²)^{m_i}`
integrates to `∏_i trumpetMoment m_i β_i`. -/
theorem trumpetGlue_sum {ι : Type*} {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, 0 < β i) (S : Finset ι)
    (c : ι → ℝ) (m : ι → Fin n → ℕ) :
    trumpetGlue β (fun b => ∑ s ∈ S, c s * ∏ i, (b i ^ 2) ^ m s i) =
      ∑ s ∈ S, c s * ∏ i, trumpetMoment (m s i) (β i) := by
  rw [trumpetGlue_eq_pi]
  have e : ∀ b : Fin n → ℝ, (∏ i, b i * trumpet (β i) (b i)) *
      (∑ s ∈ S, c s * ∏ i, (b i ^ 2) ^ m s i) =
      ∑ s ∈ S, c s * ∏ i, (b i * trumpet (β i) (b i) * (b i ^ 2) ^ m s i) := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finset.prod_mul_distrib]
    ring
  simp_rw [e]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul,
      integral_fintype_prod_eq_prod (f := fun i b => b * trumpet (β i) b * (b ^ 2) ^ m s i)]
    congr 1
    exact Finset.prod_congr rfl fun i _ => integral_trumpet_moment (m s i) (hβ i)
  · intro s _
    exact (Integrable.fintype_prod (f := fun i b => b * trumpet (β i) b * (b ^ 2) ^ m s i)
      fun i => integrableOn_trumpet_moment (m s i) (hβ i)).const_mul (c s)

/-! ## The amplitudes -/

/-- **The amplitude** `Z_{g,n}(β) = u^{2-2g-n} ∫_{ℝ_+^n} ∏ [b_i db_i Z_tr(β_i,b_i)] Ṽ_{g,n}(b)`,
`u = e^{S_0}` (stable `(g,n)`; it vanishes for `(0,1), (0,2)`, see `disk`, `cylinder`). -/
noncomputable def amplitude (g : ℕ) {n : ℕ} (u : ℝ) (β : Fin n → ℝ) : ℝ :=
  u ^ (2 - 2 * (g : ℤ) - n) * trumpetGlue β (tildeV g)

/-- The weight of one boundary with insertion `τ_d`: `2^d β^{d+1/2}/√π`. -/
noncomputable def boundaryWeight (d : ℕ) (β : ℝ) : ℝ := 2 ^ d * β ^ d * √β / √π

lemma tildeV_eq_sum (g : ℕ) {n : ℕ} :
    tildeV g = fun b : Fin n → ℝ => ∑ d ∈ Finset.Nat.antidiagonalTuple n (dimM g n),
      ((intersectionNumber g (taus d) : ℝ) / ∏ i, (2 ^ d i * ((d i)! : ℝ))) *
        ∏ i, (b i ^ 2) ^ d i := by
  funext b
  rw [tildeV]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul]

/-- **Closed form**: `Z_{g,n}(β) = u^{2-2g-n} ∑_{|d|=3g-3+n} ⟨τ_d⟩_g ∏_i 2^{d_i} β_i^{d_i+1/2}/√π`. -/
theorem amplitude_eq (g : ℕ) {n : ℕ} (u : ℝ) {β : Fin n → ℝ} (hβ : ∀ i, 0 < β i) :
    amplitude g u β = u ^ (2 - 2 * (g : ℤ) - n) *
      ∑ d ∈ Finset.Nat.antidiagonalTuple n (dimM g n),
        (intersectionNumber g (taus d) : ℝ) * ∏ i, boundaryWeight (d i) (β i) := by
  rw [amplitude, tildeV_eq_sum, trumpetGlue_sum hβ]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [trumpetMoment, boundaryWeight]
  have h4 : (4 : ℝ) ^ d i = 2 ^ d i * 2 ^ d i := by rw [← mul_pow]; norm_num
  have : (0 : ℝ) < (d i)! := by positivity
  rw [h4]
  field_simp

/-! ### Explicit amplitudes -/

lemma sqrt_pi_pos' : 0 < √π := sqrt_pos.2 pi_pos

/-- `Z_{0,3} = √(β₁β₂β₃)/(π^{3/2} u)`. -/
theorem amplitude_zero_three (u : ℝ) {β : Fin 3 → ℝ} (hβ : ∀ i, 0 < β i) :
    amplitude 0 u β = √(β 0) * √(β 1) * √(β 2) / (π * √π * u) := by
  have h : intersectionNumber 0 (taus (0 : Fin 3 → ℕ)) = 1 := by decide +kernel
  rw [amplitude_eq 0 u hβ]
  simp [dimM, Finset.Nat.antidiagonalTuple_zero_right, h, boundaryWeight, Fin.prod_univ_three]
  have hpp : π = √π ^ 2 := (sq_sqrt pi_pos.le).symm
  generalize √π = p at hpp ⊢
  rw [hpp]
  ring

/-- `Z_{1,1} = β^{3/2}/(12√π u)`. -/
theorem amplitude_one_one (u : ℝ) {β : Fin 1 → ℝ} (hβ : ∀ i, 0 < β i) :
    amplitude 1 u β = β 0 * √(β 0) / (12 * √π * u) := by
  have hs : Finset.Nat.antidiagonalTuple 1 (dimM 1 1) = {![1]} := by decide +kernel
  have h : intersectionNumber 1 (taus ![1]) = 1 / 24 := by decide +kernel
  rw [amplitude_eq 1 u hβ, hs, Finset.sum_singleton, h]
  simp [boundaryWeight]
  ring

/-- `Z_{0,4} = 2(β₁+β₂+β₃+β₄)√(β₁β₂β₃β₄)/(π² u²)`. -/
theorem amplitude_zero_four (u : ℝ) {β : Fin 4 → ℝ} (hβ : ∀ i, 0 < β i) :
    amplitude 0 u β = 2 * (β 0 + β 1 + β 2 + β 3) * (√(β 0) * √(β 1) * √(β 2) * √(β 3)) /
      (π ^ 2 * u ^ 2) := by
  have hs : Finset.Nat.antidiagonalTuple 4 (dimM 0 4) =
      {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]} := by decide +kernel
  have h1 : intersectionNumber 0 (taus ![1, 0, 0, 0]) = 1 := by decide +kernel
  have h2 : intersectionNumber 0 (taus ![0, 1, 0, 0]) = 1 := by decide +kernel
  have h3 : intersectionNumber 0 (taus ![0, 0, 1, 0]) = 1 := by decide +kernel
  have h4 : intersectionNumber 0 (taus ![0, 0, 0, 1]) = 1 := by decide +kernel
  rw [amplitude_eq 0 u hβ, hs, Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_singleton, h1, h2, h3, h4]
  simp [boundaryWeight, Fin.prod_univ_four]
  have hpp : π = √π ^ 2 := (sq_sqrt pi_pos.le).symm
  generalize √π = p at hpp ⊢
  rw [hpp]
  ring

/-- `Z_{1,2} = √(β₁β₂)(β₁² + β₁β₂ + β₂²)/(6π u²)`. -/
theorem amplitude_one_two (u : ℝ) {β : Fin 2 → ℝ} (hβ : ∀ i, 0 < β i) :
    amplitude 1 u β = √(β 0) * √(β 1) * (β 0 ^ 2 + β 0 * β 1 + β 1 ^ 2) / (6 * π * u ^ 2) := by
  have hs : Finset.Nat.antidiagonalTuple 2 (dimM 1 2) = {![0, 2], ![1, 1], ![2, 0]} := by
    decide +kernel
  have h1 : intersectionNumber 1 (taus ![0, 2]) = 1 / 24 := by decide +kernel
  have h2 : intersectionNumber 1 (taus ![1, 1]) = 1 / 24 := by decide +kernel
  have h3 : intersectionNumber 1 (taus ![2, 0]) = 1 / 24 := by decide +kernel
  rw [amplitude_eq 1 u hβ, hs, Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton, h1, h2, h3]
  simp [boundaryWeight, Fin.prod_univ_two]
  have hpp : π = √π ^ 2 := (sq_sqrt pi_pos.le).symm
  generalize √π = p at hpp ⊢
  rw [hpp]
  ring

/-- `Z_{2,1} = β^{9/2}/(72√π u³)`. -/
theorem amplitude_two_one (u : ℝ) {β : Fin 1 → ℝ} (hβ : ∀ i, 0 < β i) :
    amplitude 2 u β = β 0 ^ 4 * √(β 0) / (72 * √π * u ^ 3) := by
  have hs : Finset.Nat.antidiagonalTuple 1 (dimM 2 1) = {![4]} := by decide +kernel
  have h : intersectionNumber 2 (taus ![4]) = 1 / 1152 := by decide +kernel
  rw [amplitude_eq 2 u hβ, hs, Finset.sum_singleton, h]
  simp [boundaryWeight]
  ring

/-- `Z_{3,1} = β^{15/2}/(648√π u⁵)`. -/
theorem amplitude_three_one (u : ℝ) {β : Fin 1 → ℝ} (hβ : ∀ i, 0 < β i) :
    amplitude 3 u β = β 0 ^ 7 * √(β 0) / (648 * √π * u ^ 5) := by
  have hs : Finset.Nat.antidiagonalTuple 1 (dimM 3 1) = {![7]} := by decide +kernel
  have h : intersectionNumber 3 (taus ![7]) = 1 / 82944 := by decide +kernel
  rw [amplitude_eq 3 u hβ, hs, Finset.sum_singleton, h]
  simp [boundaryWeight]
  ring

/-! ## The disk -/

/-- **The disk** `Z_{0,1}(β) = u/(4√π β^{3/2})`, taken from the paper (leading term of
`eq:AiryDisk`); it is not a gluing amplitude. -/
noncomputable def disk (u β : ℝ) : ℝ := u / (4 * √π * (β * √β))

/-- Low-temperature scaling of the disk, `Z_{0,1}(Λβ) = Λ^{-3/2} Z_{0,1}(β)`, the power
`Λ^{(3/2)(2g+n-2)}` at `(g,n) = (0,1)`. -/
theorem disk_rescale (u : ℝ) {Λ β : ℝ} (hΛ : 0 < Λ) (hβ : 0 < β) :
    disk u (Λ * β) = Λ ^ (-(3 / 2 : ℝ)) * disk u β := by
  have h32 : Λ ^ (-(3 / 2 : ℝ)) = 1 / (Λ * √Λ) := by
    rw [rpow_neg hΛ.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hΛ, rpow_one,
      ← sqrt_eq_rpow, one_div]
  rw [h32, disk, disk, sqrt_mul hΛ.le]
  have := sqrt_pos.2 hβ
  have := sqrt_pos.2 hΛ
  have := sqrt_pi_pos'
  field_simp

/-! ## The cylinder -/

/-- **The cylinder** (double trumpet) `Z_{0,2}(β₁,β₂) = ∫_0^∞ b db Z_tr(β₁,b) Z_tr(β₂,b)`
(the `u`-power `u^0` is trivial). -/
noncomputable def cylinder (β₁ β₂ : ℝ) : ℝ := ∫ b in Ioi (0 : ℝ), b * trumpet β₁ b * trumpet β₂ b

/-- `eq:cl-dtgluing`: `Z_{0,2} = √(β₁β₂)/(2π(β₁+β₂))`. -/
theorem cylinder_eq {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) :
    cylinder β₁ β₂ = √(β₁ * β₂) / (2 * π * (β₁ + β₂)) :=
  integral_doubleTrumpet h₁ h₂

end MellinAveraging.TopGrav

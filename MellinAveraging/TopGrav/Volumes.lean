import MellinAveraging.TopGrav.Intersection

/-!
# Intersection-number volumes `Ṽ_{g,n}` (§2, `sec:topgrav`)

The paper's low-temperature volume is
`Ṽ_{g,n}(b) = (1/(3g-3+n)!) ∫_{M̄_{g,n}} (½ ∑_i b_i² ψ_i)^{3g-3+n}`.
Expanding the power multinomially and using `∫ ψ^d = ⟨τ_d⟩_g` gives
```
Ṽ_{g,n}(b) = ∑_{|d| = 3g-3+n} ∏_i b_i^{2d_i}/(2^{d_i} d_i!) ⟨τ_{d_1} ⋯ τ_{d_n}⟩_g ,
```
which is our definition `tildeV`, with `⟨τ_d⟩_g = intersectionNumber g d` (combinatorial, see
`MellinAveraging.TopGrav.Intersection`). The multinomial step is proved as
`tildeV_eq_psiIntegral`: the formal ψ-integral `psiIntegral g n`, the linear functional on
polynomials in `ψ_1, …, ψ_n` sending `ψ^d ↦ ⟨τ_d⟩_g`, applied to `(∑ (b_i²/2) ψ_i)^{3g-3+n}`
and divided by `(3g-3+n)!`, is `tildeV`.

`tildeVPoly g n` is the same volume as a polynomial in `y_i = b_i²`; it is homogeneous of degree
`3g-3+n` (`tildeVPoly_isHomogeneous`). This is the top-degree part used in the low-temperature
limit (`MellinAveraging.TopGrav.LowTemperature`).

## The unstable cases

For `(g,n) = (0,1), (0,2)` the formula gives `0` (`tildeV_zero_two`): the disk and the cylinder
are not obtained from a volume. Following the paper, the cylinder is the direct gluing of two
trumpets with the measure `b db` ("`V_{0,2} = δ`"); it and the disk are defined in
`MellinAveraging.TopGrav.Amplitudes`.

## Main statements

* `taus`, `taus_comp_perm`; `dimM g n = 3g - 3 + n`.
* `tildeV`.
* `psiIntegral`, `psiIntegral_monomial`, `tildeV_eq_psiIntegral` (multinomial identity).
* `tildeVPoly`, `eval_tildeVPoly`, `tildeVPoly_isHomogeneous`.
* Values: `tildeV_zero_three` (`= 1`), `tildeV_one_one` (`b²/48`), `tildeV_zero_four`
  (`½∑b_i²`), `tildeV_one_two` (`(b₁²+b₂²)²/192`), `tildeV_two_one` (`b⁸/442368`); these are the
  top-degree parts of the Weil–Petersson volumes `V_{1,1} = (b²+4π²)/48`, etc.
-/

open Nat Finset MvPolynomial

namespace MellinAveraging.TopGrav

/-! ## Insertions of a tuple -/

/-- The insertions `{d_1, …, d_n}` of a tuple `d : Fin n → ℕ`, as a multiset. -/
def taus {n : ℕ} (d : Fin n → ℕ) : Multiset ℕ := (Finset.univ : Finset (Fin n)).val.map d

@[simp] lemma card_taus {n : ℕ} (d : Fin n → ℕ) : Multiset.card (taus d) = n := by
  simp [taus]

lemma sum_taus {n : ℕ} (d : Fin n → ℕ) : (taus d).sum = ∑ i, d i := rfl

lemma taus_comp_perm {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    taus (d ∘ σ) = taus d := by
  simp only [taus, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- The dimension `3g - 3 + n` of `M̄_{g,n}` (as a natural number; it is truncated at `0` only in
the unstable cases `(0,0), (0,1), (0,2)`). -/
def dimM (g n : ℕ) : ℕ := 3 * g + n - 3

/-! ## The volume -/

/-- **The intersection-number volume** `Ṽ_{g,n}(b) = ∑_{|d|=3g-3+n} ∏_i b_i^{2d_i}/(2^{d_i}d_i!)
⟨τ_d⟩_g`. -/
noncomputable def tildeV (g : ℕ) {n : ℕ} (b : Fin n → ℝ) : ℝ :=
  ∑ d ∈ Finset.Nat.antidiagonalTuple n (dimM g n),
    (intersectionNumber g (taus d) : ℝ) * ∏ i, b i ^ (2 * d i) / (2 ^ d i * ((d i)! : ℝ))

/-- In the unstable case `(0,2)` the intersection formula gives nothing: the cylinder is not a
volume (see `cylinder` in `Amplitudes`). -/
theorem tildeV_zero_two (b : Fin 2 → ℝ) : tildeV 0 b = 0 := by
  have h : intersectionNumber 0 (taus (0 : Fin 2 → ℕ)) = 0 := by decide +kernel
  simp [tildeV, dimM, Finset.Nat.antidiagonalTuple_zero_right, h]

/-! ## The multinomial identity -/

/-- The formal ψ-class integral over `M̄_{g,n}`: the linear functional on polynomials in
`ψ_1, …, ψ_n` with `ψ_1^{m_1} ⋯ ψ_n^{m_n} ↦ ⟨τ_{m_1} ⋯ τ_{m_n}⟩_g`. -/
noncomputable def psiIntegral (g n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  (basisMonomials (Fin n) ℝ).constr ℝ fun m => (intersectionNumber g (taus m) : ℝ)

theorem psiIntegral_monomial (g : ℕ) {n : ℕ} (m : Fin n →₀ ℕ) (c : ℝ) :
    psiIntegral g n (monomial m c) = c * intersectionNumber g (taus m) := by
  have : monomial m c = c • (basisMonomials (Fin n) ℝ m) := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, psiIntegral, Module.Basis.constr_basis, smul_eq_mul]

lemma prod_C_mul_X_pow {n : ℕ} (x : Fin n → ℝ) (k : Fin n → ℕ) :
    ∏ i, (C (x i) * X i : MvPolynomial (Fin n) ℝ) ^ k i =
      monomial (Finsupp.equivFunOnFinite.symm k) (∏ i, x i ^ k i) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, ← C_pow, ← map_prod,
    Finsupp.coe_equivFunOnFinite_symm]

/-- **Multinomial identity**: `Ṽ_{g,n}(b) = (1/(3g-3+n)!) ∫_{M̄_{g,n}} (½ ∑_i b_i² ψ_i)^{3g-3+n}`,
with the ψ-integral `psiIntegral`. -/
theorem tildeV_eq_psiIntegral (g : ℕ) {n : ℕ} (b : Fin n → ℝ) :
    tildeV g b = (1 / ((dimM g n)! : ℝ)) *
      psiIntegral g n ((∑ i, C (b i ^ 2 / 2) * X i) ^ dimM g n) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.mul_sum]
  have hset : (Finset.univ : Finset (Fin n)).piAntidiag (dimM g n) =
      Finset.Nat.antidiagonalTuple n (dimM g n) := by
    ext k; simp [Finset.Nat.mem_antidiagonalTuple]
  rw [hset, tildeV]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : ∑ i, k i = dimM g n := Finset.Nat.mem_antidiagonalTuple.1 hk
  rw [prod_C_mul_X_pow, ← map_natCast (C : ℝ →+* MvPolynomial (Fin n) ℝ), C_mul_monomial,
    psiIntegral_monomial, Finsupp.coe_equivFunOnFinite_symm]
  have hfac : ∀ i, b i ^ (2 * k i) / (2 ^ k i * ((k i)! : ℝ)) =
      (b i ^ 2 / 2) ^ k i / ((k i)! : ℝ) := by
    intro i; rw [div_pow, ← pow_mul, div_div]
  simp_rw [hfac]
  rw [Finset.prod_div_distrib]
  have hspec : (∏ i, ((k i)! : ℝ)) * (Nat.multinomial Finset.univ k : ℝ) =
      ((dimM g n)! : ℝ) := by
    rw [← hk']; exact_mod_cast Nat.multinomial_spec Finset.univ k
  have hK : (∏ i, ((k i)! : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by positivity
  have hM : (Nat.multinomial Finset.univ k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos _ _).ne'
  rw [← hspec]
  field_simp

/-! ## The volume as a polynomial in `y_i = b_i²` -/

/-- `Ṽ_{g,n}` as a polynomial in `y_i = b_i²`:
`∑_{|d|=3g-3+n} ⟨τ_d⟩_g / ∏_i (2^{d_i} d_i!) · y^d`. -/
noncomputable def tildeVPoly (g n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ d ∈ Finset.Nat.antidiagonalTuple n (dimM g n),
    monomial (Finsupp.equivFunOnFinite.symm d)
      ((intersectionNumber g (taus d) : ℝ) / ∏ i, (2 ^ d i * ((d i)! : ℝ)))

theorem eval_tildeVPoly (g : ℕ) {n : ℕ} (b : Fin n → ℝ) :
    eval (fun i => b i ^ 2) (tildeVPoly g n) = tildeV g b := by
  rw [tildeVPoly, map_sum, tildeV]
  apply Finset.sum_congr rfl
  intro d _
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul]

/-- `Ṽ_{g,n}` is homogeneous of degree `3g-3+n` in the `b_i²`. -/
theorem tildeVPoly_isHomogeneous (g n : ℕ) : (tildeVPoly g n).IsHomogeneous (dimM g n) := by
  apply IsHomogeneous.sum
  intro d hd
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  simpa [Finsupp.coe_equivFunOnFinite_symm] using Finset.Nat.mem_antidiagonalTuple.1 hd

/-! ## Values -/

/-- `Ṽ_{0,3} = 1`. -/
theorem tildeV_zero_three (b : Fin 3 → ℝ) : tildeV 0 b = 1 := by
  have h : intersectionNumber 0 (taus (0 : Fin 3 → ℕ)) = 1 := by decide +kernel
  simp [tildeV, dimM, Finset.Nat.antidiagonalTuple_zero_right, h]

/-- `Ṽ_{1,1}(b) = b²/48` (top-degree part of `V_{1,1} = (b² + 4π²)/48`). -/
theorem tildeV_one_one (b : Fin 1 → ℝ) : tildeV 1 b = b 0 ^ 2 / 48 := by
  have hs : Finset.Nat.antidiagonalTuple 1 (dimM 1 1) = {![1]} := by decide +kernel
  have h : intersectionNumber 1 (taus ![1]) = 1 / 24 := by decide +kernel
  rw [tildeV, hs, Finset.sum_singleton, h]
  simp
  ring

/-- `Ṽ_{0,4}(b) = ½ ∑_i b_i²` (top-degree part of `V_{0,4} = ½(4π² + ∑ b_i²)`). -/
theorem tildeV_zero_four (b : Fin 4 → ℝ) :
    tildeV 0 b = (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) / 2 := by
  have hs : Finset.Nat.antidiagonalTuple 4 (dimM 0 4) =
      {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]} := by decide +kernel
  have h1 : intersectionNumber 0 (taus ![1, 0, 0, 0]) = 1 := by decide +kernel
  have h2 : intersectionNumber 0 (taus ![0, 1, 0, 0]) = 1 := by decide +kernel
  have h3 : intersectionNumber 0 (taus ![0, 0, 1, 0]) = 1 := by decide +kernel
  have h4 : intersectionNumber 0 (taus ![0, 0, 0, 1]) = 1 := by decide +kernel
  rw [tildeV, hs, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_singleton, h1, h2, h3, h4]
  simp [Fin.prod_univ_four]
  ring

/-- `Ṽ_{1,2}(b) = (b₁² + b₂²)²/192` (top-degree part of
`V_{1,2} = (4π² + b₁² + b₂²)(12π² + b₁² + b₂²)/192`). -/
theorem tildeV_one_two (b : Fin 2 → ℝ) : tildeV 1 b = (b 0 ^ 2 + b 1 ^ 2) ^ 2 / 192 := by
  have hs : Finset.Nat.antidiagonalTuple 2 (dimM 1 2) = {![0, 2], ![1, 1], ![2, 0]} := by
    decide +kernel
  have h1 : intersectionNumber 1 (taus ![0, 2]) = 1 / 24 := by decide +kernel
  have h2 : intersectionNumber 1 (taus ![1, 1]) = 1 / 24 := by decide +kernel
  have h3 : intersectionNumber 1 (taus ![2, 0]) = 1 / 24 := by decide +kernel
  rw [tildeV, hs, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_singleton, h1, h2, h3]
  simp [Fin.prod_univ_two]
  ring

/-- `Ṽ_{2,1}(b) = b⁸/442368` (top-degree part of `V_{2,1}`). -/
theorem tildeV_two_one (b : Fin 1 → ℝ) : tildeV 2 b = b 0 ^ 8 / 442368 := by
  have hs : Finset.Nat.antidiagonalTuple 1 (dimM 2 1) = {![4]} := by decide +kernel
  have h : intersectionNumber 2 (taus ![4]) = 1 / 1152 := by decide +kernel
  rw [tildeV, hs, Finset.sum_singleton, h]
  simp [Nat.factorial]
  ring

end MellinAveraging.TopGrav

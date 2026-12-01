import Mathlib
import MellinAveraging.I5Compare.FeynmanKac

/-!
# Input (I5) reduced to a white-noise comparison model (Theorem B of PROOF.md)

Input (I5) of `WhiteNoiseLimit.Route` / the `white` field of `Main.TridiagonalRouteInputs` asks
for `|E_G 𝔷(1) - m_B(u)| ≤ K u^A 2^{-m}`, where `E_G` is the average over the paper's Gaussian
(prime-covariance, band-limited at `Ω = 2^m`) site potential. Theorem A (`fk_compare`) compares
it with any Gaussian model whose covariance dominates it:

* **`abs_gauss_sub_le_of_dominating`**: if `cov M_W = cov M_P + cov M_Z` then for every `λ > 0`
  `|E_P - m| ≤ |E_W - m| + √(E_{√2 M_W}) · √((2/λ²)(E_{√λ M_Z} - 𝔷₀))`,
  and `E_P ≤ E_W`, `E_W - E_P ≥ E_Z - 𝔷₀` (so the comparison cannot beat the free response
  `E_Z - 𝔷₀` to the high-pass part `M_Z`).
* **`white_of_dominating`**: the `white`-shaped rate `K u^A 2^{-k}` follows (with `λ = 2^k`) from
  (W) `|E_W - m_B| ≤ K u^A 2^{-k}` for the dominating model, (G) `E_{√2 M_W} ≤ K u^A`, and
  (H) `E_{2^{k/2} M_Z} - 𝔷₀ ≤ K u^A`.
* **`white_half_of_dominating`**: with `λ = 1` the weaker rate `K u^A 2^{-k/2}` (which is the rate
  of the final theorem `tridiagonal_mellin_poles_route` anyway) follows from (W), (G) and the
  first-order free bound (H₁) `E_{M_Z} - 𝔷₀ ≤ K u^A 2^{-k}`.

The inputs (W), (G), (H)/(H₁) and the existence of the dominating decomposition are discussed in
`notes/I5_compare/PROOF.md`; they are not proved here.
-/

open Matrix MeasureTheory

namespace MellinAveraging.I5Compare

variable {n : ℕ} {Λ₁ Λ₂ Λ₃ : Type} [Fintype Λ₁] [DecidableEq Λ₁] [Fintype Λ₂] [DecidableEq Λ₂]
  [Fintype Λ₃] [DecidableEq Λ₃]

/-- **Theorem B (comparison with a dominating Gaussian model).** -/
theorem abs_gauss_sub_le_of_dominating {k : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j, i ≠ j → H₀ i j ≤ 0) (t : Fin k → ℝ) (ht : ∀ a, 0 ≤ t a)
    (MP : Fin n → Λ₁ → ℝ) (MZ : Fin n → Λ₂ → ℝ) (MW : Fin n → Λ₃ → ℝ)
    (hcov : ∀ i j, CorrelatedDiag.cov MW i j = CorrelatedDiag.cov MP i j + CorrelatedDiag.cov MZ i j)
    {lam : ℝ} (hlam : 0 < lam) (m : ℝ) :
    |gaussThermal H₀ t MP - m| ≤ |gaussThermal H₀ t MW - m| +
      √(gaussThermal H₀ t (smulM (√2) MW)) *
        √(2 / lam ^ 2 * (gaussThermal H₀ t (smulM (√lam) MZ) - thermalR H₀ t 0)) := by
  obtain ⟨h1, -, h3⟩ := fk_compare H₀ hH t ht MP MZ MW hcov hlam
  have htri := abs_sub_le (gaussThermal H₀ t MP) (gaussThermal H₀ t MW) m
  rw [abs_of_nonpos (by linarith : gaussThermal H₀ t MP - gaussThermal H₀ t MW ≤ 0)] at htri
  linarith

/-- The `white`-shaped rate from the dominating model, with `λ = 2^k`. `EP u`, `EW u`, `E2W u`,
`EZ u`, `Z0 u` stand for `E_P`, `E_W`, `E_{√2 M_W}`, `E_{2^{k/2} M_Z}`, `𝔷₀` at centre `u`
(prime scale `k`), and `hB` is the conclusion of `abs_gauss_sub_le_of_dominating` at `λ = 2^k`. -/
theorem white_of_dominating {EP EW E2W EZ Z0 m : ℝ → ℝ} {IsScale : ℝ → ℕ → Prop}
    (hB : ∀ u k, IsScale u k → |EP u - m u| ≤ |EW u - m u| +
      √(E2W u) * √(2 / ((2 : ℝ) ^ k) ^ 2 * (EZ u - Z0 u)))
    {K A U₀ : ℝ} (hK : 0 ≤ K)
    (hW : ∀ u, U₀ ≤ u → ∀ k, IsScale u k → |EW u - m u| ≤ K * (1 + u) ^ A * (2 : ℝ) ^ (-(k : ℝ)))
    (hG : ∀ u, U₀ ≤ u → E2W u ≤ K * (1 + u) ^ A)
    (hH : ∀ u, U₀ ≤ u → ∀ k, IsScale u k → EZ u - Z0 u ≤ K * (1 + u) ^ A) :
    ∀ u, max U₀ 0 ≤ u → ∀ k, IsScale u k →
      |EP u - m u| ≤ (1 + √2) * K * (1 + u) ^ A * (2 : ℝ) ^ (-(k : ℝ)) := by
  intro u hu k hk
  have hU : U₀ ≤ u := le_of_max_le_left hu
  have hu0 : 0 ≤ u := le_of_max_le_right hu
  set X : ℝ := K * (1 + u) ^ A with hX
  have hX0 : 0 ≤ X := mul_nonneg hK (Real.rpow_nonneg (by linarith) _)
  have h2k : (2 : ℝ) ^ (-(k : ℝ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hs1 : √(E2W u) ≤ √X := Real.sqrt_le_sqrt (hG u hU)
  have hs2 : √(2 / ((2 : ℝ) ^ k) ^ 2 * (EZ u - Z0 u)) ≤ √2 * √X * ((2 : ℝ) ^ k)⁻¹ := by
    have hin : 2 / ((2 : ℝ) ^ k) ^ 2 * (EZ u - Z0 u) ≤ 2 / ((2 : ℝ) ^ k) ^ 2 * X :=
      mul_le_mul_of_nonneg_left (hH u hU k hk) (by positivity)
    refine (Real.sqrt_le_sqrt hin).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_sq hpos.le]
    field_simp
  have hprod : √(E2W u) * √(2 / ((2 : ℝ) ^ k) ^ 2 * (EZ u - Z0 u)) ≤
      √X * (√2 * √X * ((2 : ℝ) ^ k)⁻¹) :=
    mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hXX : √X * (√2 * √X * ((2 : ℝ) ^ k)⁻¹) = √2 * X * ((2 : ℝ) ^ k)⁻¹ := by
    have := Real.mul_self_sqrt hX0
    calc √X * (√2 * √X * ((2 : ℝ) ^ k)⁻¹) = √2 * (√X * √X) * ((2 : ℝ) ^ k)⁻¹ := by ring
      _ = _ := by rw [this]
  have hw := hW u hU k hk
  rw [← hX, h2k] at hw
  calc |EP u - m u| ≤ |EW u - m u| + √(E2W u) * √(2 / ((2 : ℝ) ^ k) ^ 2 * (EZ u - Z0 u)) :=
        hB u k hk
    _ ≤ X * ((2 : ℝ) ^ k)⁻¹ + √2 * X * ((2 : ℝ) ^ k)⁻¹ := add_le_add hw (hprod.trans_eq hXX)
    _ = (1 + √2) * K * (1 + u) ^ A * (2 : ℝ) ^ (-(k : ℝ)) := by rw [h2k, hX]; ring

/-- The weaker rate `K u^A 2^{-k/2}` with `λ = 1`, from the first-order free bound (H₁). -/
theorem white_half_of_dominating {EP EW E2W EZ Z0 m : ℝ → ℝ} {IsScale : ℝ → ℕ → Prop}
    (hB : ∀ u k, IsScale u k → |EP u - m u| ≤ |EW u - m u| +
      √(E2W u) * √(2 / (1 : ℝ) ^ 2 * (EZ u - Z0 u)))
    {K A U₀ : ℝ} (hK : 0 ≤ K)
    (hW : ∀ u, U₀ ≤ u → ∀ k, IsScale u k →
      |EW u - m u| ≤ K * (1 + u) ^ A * (2 : ℝ) ^ (-((k : ℝ) / 2)))
    (hG : ∀ u, U₀ ≤ u → E2W u ≤ K * (1 + u) ^ A)
    (hH : ∀ u, U₀ ≤ u → ∀ k, IsScale u k → EZ u - Z0 u ≤ K * (1 + u) ^ A * (2 : ℝ) ^ (-(k : ℝ))) :
    ∀ u, max U₀ 0 ≤ u → ∀ k, IsScale u k →
      |EP u - m u| ≤ (1 + √2) * K * (1 + u) ^ A * (2 : ℝ) ^ (-((k : ℝ) / 2)) := by
  intro u hu k hk
  have hU : U₀ ≤ u := le_of_max_le_left hu
  have hu0 : 0 ≤ u := le_of_max_le_right hu
  set X : ℝ := K * (1 + u) ^ A with hX
  have hX0 : 0 ≤ X := mul_nonneg hK (Real.rpow_nonneg (by linarith) _)
  set e : ℝ := (2 : ℝ) ^ (-((k : ℝ) / 2)) with he
  have he0 : 0 ≤ e := by positivity
  have hee : e * e = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [he, ← Real.rpow_add (by norm_num)]; ring_nf
  have hs1 : √(E2W u) ≤ √X := Real.sqrt_le_sqrt (hG u hU)
  have hs2 : √(2 / (1 : ℝ) ^ 2 * (EZ u - Z0 u)) ≤ √2 * (√X * e) := by
    have hin : 2 / (1 : ℝ) ^ 2 * (EZ u - Z0 u) ≤ 2 * (X * (e * e)) := by
      rw [hee]; nlinarith [hH u hU k hk]
    refine (Real.sqrt_le_sqrt hin).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hX0, Real.sqrt_mul_self he0]
  have hprod : √(E2W u) * √(2 / (1 : ℝ) ^ 2 * (EZ u - Z0 u)) ≤ √X * (√2 * (√X * e)) :=
    mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hXX : √X * (√2 * (√X * e)) = √2 * X * e := by
    have := Real.mul_self_sqrt hX0
    calc √X * (√2 * (√X * e)) = √2 * (√X * √X) * e := by ring
      _ = _ := by rw [this]
  have hw := hW u hU k hk
  rw [← hX, ← he] at hw
  calc |EP u - m u| ≤ _ := hB u k hk
    _ ≤ X * e + √2 * X * e := add_le_add hw (hprod.trans_eq hXX)
    _ = (1 + √2) * K * (1 + u) ^ A * (2 : ℝ) ^ (-((k : ℝ) / 2)) := by rw [hX, he]; ring

end MellinAveraging.I5Compare

import MellinAveraging.HermiteEdgeB.Representation

/-!
# The normalising constant of the edge formula

`K_N = λ_N c_N T^{3N+1} √(2π) e^{-N/2}` (`edgeConst`) satisfies `K_N² · s_N = √π`, where
`s_N = N!/(√(2N)(N/e)^N)` is Mathlib's Stirling sequence (`edgeConst_sq_mul_stirlingSeq`).
With `√π ≤ s_N` (Mathlib) and Robbins' bound `s_N ≤ √π e^{1/(12N)}`
(`stirlingSeq_le`, from `Stirling.log_stirlingSeq_sdiff_le`), this gives
`|K_N - 1| ≤ 1/(12N) ≤ N^{-2/3}/12` (`abs_edgeConst_sub_one_le`).
-/

open Filter Topology
open scoped Real

noncomputable section

namespace MellinAveraging.HermiteEdgeB

open MellinAveraging.Hermite

/-- Robbins' upper Stirling bound: `s_{n+1} ≤ √π exp(1/(12(n+1)))`. -/
theorem stirlingSeq_le (n : ℕ) :
    Stirling.stirlingSeq (n + 1) ≤ √π * Real.exp (1 / (12 * ((n : ℝ) + 1))) := by
  set b : ℕ → ℝ := fun n => Real.log (Stirling.stirlingSeq (n + 1)) - 1 / (12 * ((n : ℝ) + 1))
    with hb
  have hmono : Monotone b := by
    refine monotone_nat_of_le_succ fun n => ?_
    have h := Stirling.log_stirlingSeq_sdiff_le (n + 1)
    simp only [hb]
    push_cast at h ⊢
    have e : 1 / (12 * ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1)) =
        1 / (12 * ((n : ℝ) + 1)) - 1 / (12 * ((n : ℝ) + 1 + 1)) := by
      field_simp; ring
    rw [e] at h
    linarith
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hlim : Tendsto b atTop (𝓝 (Real.log √π)) := by
    have h1 : Tendsto (fun n : ℕ => Stirling.stirlingSeq (n + 1)) atTop (𝓝 √π) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
    have h2 := ((Real.continuousAt_log hpi.ne').tendsto).comp h1
    have h3 : Tendsto (fun n : ℕ => 1 / (12 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => 12 * ((n : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (tendsto_inv_atTop_zero.comp this).congr fun n => by
        simp only [Function.comp_apply, one_div]
    have := h2.sub h3
    simpa [hb] using this
  have hle := hmono.ge_of_tendsto hlim n
  simp only [hb] at hle
  have hs := Stirling.stirlingSeq'_pos n
  calc Stirling.stirlingSeq (n + 1) = Real.exp (Real.log (Stirling.stirlingSeq (n + 1))) :=
        (Real.exp_log hs).symm
    _ ≤ Real.exp (Real.log √π + 1 / (12 * ((n : ℝ) + 1))) := Real.exp_le_exp.2 (by linarith)
    _ = √π * Real.exp (1 / (12 * ((n : ℝ) + 1))) := by rw [Real.exp_add, Real.exp_log hpi]

theorem edgeNorm_pos {N : ℕ} (hN : 0 < N) : 0 < edgeNorm N := by
  have := edgeT_pos hN
  unfold edgeNorm
  exact Real.sqrt_pos.2 (by positivity)

theorem edgeConst_pos {N : ℕ} (hN : 0 < N) : 0 < edgeConst N := by
  have h1 := edgeNorm_pos hN
  have h2 := hfConst_pos N
  have h3 := edgeT_pos hN
  unfold edgeConst
  positivity

/-- `K_N² s_N = √π`. -/
theorem edgeConst_sq_mul_stirlingSeq {N : ℕ} (hN : 0 < N) :
    edgeConst N ^ 2 * Stirling.stirlingSeq N = √π := by
  have hT0 := edgeT_pos hN
  have h6 : (N : ℝ) = edgeT N ^ 6 := (edgeT_pow_six N).symm
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hq : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h1 : edgeNorm N ^ 2 = edgeT N / √2 := edgeNorm_sq N
  have h2 : hfConst N ^ 2 = (√π * N.factorial)⁻¹ := by
    rw [hfConst, inv_pow, Real.sq_sqrt (by positivity)]
  have h3 : √(2 * π) ^ 2 = √2 ^ 2 * √π ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]
  have h4 : Real.exp (-(N : ℝ) / 2) ^ 2 = (Real.exp (N : ℝ))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have h5 : √(2 * (N : ℝ)) = √2 * edgeT N ^ 3 := sqrt_two_mul_eq N
  have h7 : ((N : ℝ) / Real.exp 1) ^ N = (edgeT N ^ 6) ^ N / Real.exp (N : ℝ) := by
    rw [div_pow, Real.exp_one_pow, h6]
  have hE : 0 < Real.exp (N : ℝ) := Real.exp_pos _
  rw [Stirling.stirlingSeq, h5, h7, edgeConst, mul_pow, mul_pow, mul_pow, mul_pow, h1, h2, h3, h4,
    ← pow_mul, ← pow_mul]
  field_simp
  ring

/-- `|K_N - 1| ≤ 1/(12N) ≤ ε_N²/12`. -/
theorem abs_edgeConst_sub_one_le {N : ℕ} (hN : 0 < N) :
    |edgeConst N - 1| ≤ edgeEps N ^ 2 / 12 := by
  have hK := edgeConst_pos hN
  have hsq := edgeConst_sq_mul_stirlingSeq hN
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hlow := Stirling.sqrt_pi_le_stirlingSeq hN.ne'
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hup := stirlingSeq_le n
  have hs : 0 < Stirling.stirlingSeq (n + 1) := Stirling.stirlingSeq'_pos n
  set s := Stirling.stirlingSeq (n + 1)
  set K := edgeConst (n + 1)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- `K² ≤ 1`
  have hK2 : K ^ 2 ≤ 1 := by
    have : K ^ 2 * s ≤ 1 * s := by rw [hsq, one_mul]; exact hlow
    exact le_of_mul_le_mul_right this hs
  have hK1 : K ≤ 1 := by nlinarith
  -- `K² ≥ exp(-1/(12(n+1))) ≥ 1 - 1/(12(n+1))`
  set δ := 1 / (12 * ((n : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hK2' : 1 - δ ≤ K ^ 2 := by
    have he : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have h2 : Real.exp (-δ) * s ≤ √π := by
      calc Real.exp (-δ) * s ≤ Real.exp (-δ) * (√π * Real.exp δ) :=
            mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
        _ = √π := by rw [mul_left_comm, he, mul_one]
    have h3 : Real.exp (-δ) ≤ K ^ 2 := by
      rw [← hsq] at h2
      exact le_of_mul_le_mul_right h2 hs
    linarith
  have hKK : K ^ 2 ≤ K := by nlinarith
  have hδε : δ ≤ edgeEps (n + 1) ^ 2 / 12 := by
    have hT1 := one_le_edgeT (N := n + 1) (by omega)
    have h6 : ((n + 1 : ℕ) : ℝ) = edgeT (n + 1) ^ 6 := (edgeT_pow_six (n + 1)).symm
    push_cast at h6
    rw [hδ, edgeEps, h6]
    have hT0 : 0 < edgeT (n + 1) := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num), inv_pow]
    rw [one_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have : edgeT (n + 1) ^ 4 ≤ edgeT (n + 1) ^ 6 := pow_le_pow_right₀ hT1 (by norm_num)
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

end MellinAveraging.HermiteEdgeB

import Mathlib

/-!
# Elementary sums for the free-walk estimates (`notes/band_white/PROOF.md` §6)

Riemann sums of `s^{-1/2}` and `min(A s^{-1/2}, B s^{-3/2})` at step `τ` (uniform in the number
of steps), the Gaussian sum `Σ_{q ≥ 1} e^{-c q²} ≤ ½√(π/c)`, and small real inequalities.
-/

open Finset Real

namespace MellinAveraging.BandWhite

/-- Key step: `1/√(n+1) ≤ 2(√(n+1) − √n)`. -/
lemma inv_sqrt_succ_le_two_mul_sub (n : ℕ) :
    1 / √((n : ℝ) + 1) ≤ 2 * (√((n : ℝ) + 1) - √(n : ℝ)) := by
  have ha : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have ha2 : √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hb2 : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  rw [div_le_iff₀ ha]
  nlinarith [sq_nonneg (√((n : ℝ) + 1) - √(n : ℝ))]

/-- `Σ_{g=1}^{G} g^{-1/2} ≤ 2√G`. -/
lemma sum_Icc_inv_sqrt_le (G : ℕ) : ∑ g ∈ Finset.Icc 1 G, 1 / √(g : ℝ) ≤ 2 * √(G : ℝ) := by
  induction G with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have key := inv_sqrt_succ_le_two_mul_sub n
    push_cast
    linarith

/-- Key step: `1/((n+1)√(n+1)) ≤ 2/√n − 2/√(n+1)` for `n ≥ 1`. -/
lemma inv_three_halves_succ_le (n : ℕ) (hn : 1 ≤ n) :
    1 / (((n : ℝ) + 1) * √((n : ℝ) + 1)) ≤ 2 / √(n : ℝ) - 2 / √((n : ℝ) + 1) := by
  set a := √((n : ℝ) + 1) with ha_def
  set b := √(n : ℝ) with hb_def
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  rw [← ha2]
  have h1 : 2 / b - 2 / a = 2 * (a - b) / (a * b) := by
    rw [div_sub_div _ _ hb.ne' ha.ne']
    ring
  rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
  have hT : 0 ≤ a * (a - b) ^ 2 * (2 * a + b) := by
    have := sq_nonneg (a - b)
    positivity
  have he : a * b * (a ^ 2 - b ^ 2 - 1) = 0 := by rw [ha2, hb2]; ring
  nlinarith [hT, he]

/-- Telescoping: `Σ_{G < g ≤ G+k} g^{-3/2} ≤ 2/√G − 2/√(G+k)` for `G ≥ 1`. -/
lemma sum_Ioc_inv_three_halves_le_aux (G : ℕ) (hG : 1 ≤ G) (k : ℕ) :
    ∑ g ∈ Finset.Ioc G (G + k), 1 / ((g : ℝ) * √(g : ℝ)) ≤
      2 / √(G : ℝ) - 2 / √((G + k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega)]
    have key := inv_three_halves_succ_le (G + k) (by omega)
    push_cast at key ih ⊢
    linarith

/-- `Σ_{G < g ≤ m} g^{-3/2} ≤ 3/√(G+1)`. -/
lemma sum_Ioc_inv_three_halves_le (G m : ℕ) :
    ∑ g ∈ Finset.Ioc G m, 1 / ((g : ℝ) * √(g : ℝ)) ≤ 3 / √((G : ℝ) + 1) := by
  have hpos : 0 < 3 / √((G : ℝ) + 1) := by
    have : 0 < √((G : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    positivity
  rcases le_or_gt m G with hmG | hGm
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    exact hpos.le
  obtain ⟨k, rfl⟩ : ∃ k, m = G + k := ⟨m - G, by omega⟩
  have hnonneg : 0 ≤ 2 / √((G + k : ℕ) : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos G with hG0 | hG1
  · subst hG0
    simp only [zero_add] at hGm ⊢
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ k)]
    have h1 := sum_Ioc_inv_three_halves_le_aux 1 le_rfl (k - 1)
    rw [show 1 + (k - 1) = k by omega] at h1
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one] at ⊢
    have h0 : ∑ g ∈ Finset.Ioc (0 : ℕ) 1, 1 / ((g : ℝ) * √(g : ℝ)) = 1 := by
      rw [show Finset.Ioc 0 1 = {1} by decide]
      simp
    simp only [Nat.cast_one, Real.sqrt_one, div_one] at h1
    have : 0 ≤ 2 / √(k : ℝ) := by positivity
    linarith
  · have h1 := sum_Ioc_inv_three_halves_le_aux G hG1 k
    have hG' : (1 : ℝ) ≤ G := by exact_mod_cast hG1
    have hsa : 0 < √(G : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsb : 0 < √((G : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have ha2 : √(G : ℝ) ^ 2 = (G : ℝ) := Real.sq_sqrt (by positivity)
    have hb2 : √((G : ℝ) + 1) ^ 2 = (G : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have h2 : 2 / √(G : ℝ) ≤ 3 / √((G : ℝ) + 1) := by
      rw [div_le_div_iff₀ hsa hsb]
      nlinarith [mul_pos hsa hsb, hsa, hsb, ha2, hb2, hG']
    linarith

/-- Riemann sum of `s^{-1/2}` at step `τ`: `τ Σ_{g=1}^m (gτ)^{-1/2} ≤ 2√(mτ)`. -/
lemma riemann_inv_sqrt_le {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    τ * ∑ g ∈ Finset.Icc 1 m, 1 / √((g : ℝ) * τ) ≤ 2 * √((m : ℝ) * τ) := by
  have hst : 0 < √τ := Real.sqrt_pos.mpr hτ
  have hterm : ∀ g ∈ Finset.Icc 1 m, 1 / √((g : ℝ) * τ) = (1 / √τ) * (1 / √(g : ℝ)) := by
    intro g _
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hτs : τ * (1 / √τ) = √τ := by
    calc τ * (1 / √τ) = (√τ * √τ) * (1 / √τ) := by rw [Real.mul_self_sqrt hτ.le]
      _ = √τ := by rw [mul_assoc, mul_one_div_cancel hst.ne', mul_one]
  rw [← mul_assoc, hτs]
  have := sum_Icc_inv_sqrt_le m
  calc √τ * ∑ g ∈ Finset.Icc 1 m, 1 / √(g : ℝ) ≤ √τ * (2 * √(m : ℝ)) :=
        mul_le_mul_of_nonneg_left this hst.le
    _ = 2 * (√(m : ℝ) * √τ) := by ring

/-- Riemann sum of `min(A s^{-1/2}, B s^{-3/2})` at step `τ`, uniformly in the number of steps:
`≤ 5√(AB)` (split at `s₀ = B/A`). -/
lemma riemann_min_le {A B τ : ℝ} (hA : 0 < A) (hB : 0 < B) (hτ : 0 < τ) (m : ℕ) :
    τ * ∑ g ∈ Finset.Icc 1 m,
        min (A / √((g : ℝ) * τ)) (B / (((g : ℝ) * τ) * √((g : ℝ) * τ))) ≤ 5 * √(A * B) := by
  set G := ⌊B / A / τ⌋₊ with hG_def
  have hs0 : 0 < B / A := div_pos hB hA
  have hGle : (G : ℝ) * τ ≤ B / A := by
    have := Nat.floor_le (div_nonneg hs0.le hτ.le)
    rwa [le_div_iff₀ hτ] at this
  have hGlt : B / A < ((G : ℝ) + 1) * τ := by
    have := Nat.lt_floor_add_one (B / A / τ)
    rwa [div_lt_iff₀ hτ] at this
  have hsplit : ∑ g ∈ Finset.Icc 1 m,
        min (A / √((g : ℝ) * τ)) (B / (((g : ℝ) * τ) * √((g : ℝ) * τ))) ≤
      ∑ g ∈ Finset.Icc 1 G, A / √((g : ℝ) * τ) +
        ∑ g ∈ Finset.Ioc G m, B / (((g : ℝ) * τ) * √((g : ℝ) * τ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun g => g ≤ G)]
    apply add_le_add
    · calc _ ≤ ∑ g ∈ (Finset.Icc 1 m).filter (fun g => g ≤ G), A / √((g : ℝ) * τ) :=
            Finset.sum_le_sum (fun g _ => min_le_left _ _)
        _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro g hg
            simp only [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
            refine ⟨?_, ?_⟩ <;> omega
          · intro g _ _
            exact div_nonneg hA.le (Real.sqrt_nonneg _)
    · calc _ ≤ ∑ g ∈ (Finset.Icc 1 m).filter (fun g => ¬ g ≤ G),
              B / (((g : ℝ) * τ) * √((g : ℝ) * τ)) :=
            Finset.sum_le_sum (fun g _ => min_le_right _ _)
        _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro g hg
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hg ⊢
            refine ⟨?_, ?_⟩ <;> omega
          · intro g _ _
            positivity
  -- the part `g ≤ G`
  have hAB : A * √(B / A) = √(A * B) := by
    rw [show A * B = A ^ 2 * (B / A) by field_simp, Real.sqrt_mul (sq_nonneg A),
      Real.sqrt_sq hA.le]
  have hP1 : τ * ∑ g ∈ Finset.Icc 1 G, A / √((g : ℝ) * τ) ≤ 2 * √(A * B) := by
    have h := riemann_inv_sqrt_le hτ G
    have h2 : √((G : ℝ) * τ) ≤ √(B / A) := Real.sqrt_le_sqrt hGle
    have heq : τ * ∑ g ∈ Finset.Icc 1 G, A / √((g : ℝ) * τ) =
        A * (τ * ∑ g ∈ Finset.Icc 1 G, 1 / √((g : ℝ) * τ)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      ring
    rw [heq, ← hAB]
    calc A * (τ * ∑ g ∈ Finset.Icc 1 G, 1 / √((g : ℝ) * τ)) ≤ A * (2 * √(B / A)) :=
          mul_le_mul_of_nonneg_left (by linarith) hA.le
      _ = 2 * (A * √(B / A)) := by ring
  -- the part `g > G`
  have hst : 0 < √τ := Real.sqrt_pos.mpr hτ
  have hsBA : 0 < √(B / A) := Real.sqrt_pos.mpr hs0
  have hBsq : B / √(B / A) = √(A * B) := by
    rw [div_eq_iff hsBA.ne', ← Real.sqrt_mul (mul_pos hA hB).le (B / A),
      show A * B * (B / A) = B ^ 2 by field_simp, Real.sqrt_sq hB.le]
  have hP2 : τ * ∑ g ∈ Finset.Ioc G m, B / (((g : ℝ) * τ) * √((g : ℝ) * τ)) ≤
      3 * √(A * B) := by
    have heq : τ * ∑ g ∈ Finset.Ioc G m, B / (((g : ℝ) * τ) * √((g : ℝ) * τ)) =
        B / √τ * ∑ g ∈ Finset.Ioc G m, 1 / ((g : ℝ) * √(g : ℝ)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g hg => ?_)
      have hg1 : (0 : ℝ) < g := by
        have := (Finset.mem_Ioc.mp hg).1
        exact_mod_cast (by omega : 0 < g)
      have hsg : 0 < √(g : ℝ) := Real.sqrt_pos.mpr hg1
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      field_simp
    rw [heq]
    have h := sum_Ioc_inv_three_halves_le G m
    have hsG : 0 < √((G : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    calc B / √τ * ∑ g ∈ Finset.Ioc G m, 1 / ((g : ℝ) * √(g : ℝ))
        ≤ B / √τ * (3 / √((G : ℝ) + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 3 * (B / (√((G : ℝ) + 1) * √τ)) := by ring
      _ ≤ 3 * (B / √(B / A)) := by
          gcongr
          rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (G : ℝ) + 1) τ]
          exact Real.sqrt_le_sqrt hGlt.le
      _ = 3 * √(A * B) := by rw [hBsq]
  calc τ * ∑ g ∈ Finset.Icc 1 m,
        min (A / √((g : ℝ) * τ)) (B / (((g : ℝ) * τ) * √((g : ℝ) * τ)))
      ≤ τ * (∑ g ∈ Finset.Icc 1 G, A / √((g : ℝ) * τ) +
        ∑ g ∈ Finset.Ioc G m, B / (((g : ℝ) * τ) * √((g : ℝ) * τ))) :=
        mul_le_mul_of_nonneg_left hsplit hτ.le
    _ ≤ 5 * √(A * B) := by rw [mul_add]; linarith

/-- Gaussian sum vs integral: `Σ_{q=1}^{N} e^{-c q²} ≤ ½√(π/c)`. -/
lemma sum_range_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ q ∈ Finset.range N, Real.exp (-c * ((q : ℝ) + 1) ^ 2) ≤ √(π / c) / 2 := by
  have hanti : AntitoneOn (fun x : ℝ => Real.exp (-c * x ^ 2)) (Set.Icc 0 (0 + (N : ℝ))) := by
    intro x hx y hy hxy
    simp only
    apply Real.exp_le_exp.mpr
    have : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.1 hxy 2
    nlinarith
  have h := hanti.sum_le_integral
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at h
  refine h.trans ?_
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N), ← integral_gaussian_Ioi c]
  refine MeasureTheory.setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))
    Set.Ioc_subset_Ioi_self.eventuallyLE

/-- `cosh x - 1 ≤ x²` for `|x| ≤ 1`. -/
lemma cosh_sub_one_le_sq {x : ℝ} (hx : |x| ≤ 1) : Real.cosh x - 1 ≤ x ^ 2 := by
  have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  have hx' : |-x| ≤ 1 := by rwa [abs_neg]
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx')).2
  rw [neg_sq] at h2
  rw [Real.cosh_eq]
  linarith

/-- `e^{|x|} ≤ 2 cosh x`. -/
lemma exp_abs_le_two_cosh (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rw [Real.cosh_eq]
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    linarith [Real.exp_pos x, Real.exp_pos (-x)]

/-- `x e^{-x} ≤ e^{-1}`. -/
lemma mul_exp_neg_le (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (x - 1)])
          (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

/-- Bernoulli-type bound: `(n+1) y^n δ ≤ (y+δ)^{n+1}` for `y, δ ≥ 0`. -/
lemma succ_mul_pow_mul_le {y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 ≤ δ) (n : ℕ) :
    ((n : ℝ) + 1) * y ^ n * δ ≤ (y + δ) ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul, pow_one]
    linarith
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hy
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy (le_add_of_nonneg_right hδ) (n + 1)) hδ
    push_cast
    calc ((n : ℝ) + 1 + 1) * y ^ (n + 1) * δ
        = y * (((n : ℝ) + 1) * y ^ n * δ) + δ * y ^ (n + 1) := by ring
      _ ≤ y * (y + δ) ^ (n + 1) + δ * (y + δ) ^ (n + 1) := add_le_add h1 h2
      _ = (y + δ) ^ (n + 1 + 1) := by ring

/-- `k y^{k-1} ≤ s (y + 1/s)^k` for `y ≥ 0`, `s > 0` (a crude bound used to sum `Σ_k s^k k y^{k-1}/k!`). -/
lemma nat_mul_pow_le {y s : ℝ} (hy : 0 ≤ y) (hs : 0 < s) (k : ℕ) :
    (k : ℝ) * y ^ (k - 1) ≤ s * (y + 1 / s) ^ k := by
  cases k with
  | zero => simp [hs.le]
  | succ n =>
    have h := succ_mul_pow_mul_le hy (by positivity : (0 : ℝ) ≤ 1 / s) n
    simp only [Nat.add_sub_cancel]
    push_cast
    calc ((n : ℝ) + 1) * y ^ n = s * (((n : ℝ) + 1) * y ^ n * (1 / s)) := by
          field_simp
      _ ≤ s * (y + 1 / s) ^ (n + 1) := mul_le_mul_of_nonneg_left h hs.le

end MellinAveraging.BandWhite

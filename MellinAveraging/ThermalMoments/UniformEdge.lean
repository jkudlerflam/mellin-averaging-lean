import MellinAveraging.Literature.SpecialFunctions
import MellinAveraging.AiryBounds.KernelBounds

/-!
# The edge kernel on windows growing with `N` (paper eq:Akernel, uniform version)

The project's Hermite-to-Airy theorems (`Hermite/EdgeLimit.lean`) hold on fixed compacts. App. A.1
needs `\widehat K_r - K_Ai = O(r^{-2/3})` for edge coordinates growing like a power of `u = log₂ r`.
Here this is derived from the cited uniform Airy-type asymptotics of a single Hermite function,
`Literature.OlverUniformEdge` (values only, on windows `|t| ≤ N^δ`, loss `(1+|t|)^K`, with `δ, K`
existential):

* `olver_edgeFunShift`: `|ũ_N - Ai| ≤ D (4+S)^k N^{-2/3}` on `[-(S+2), S+2]` (shift from the
  classical centring `√(2N+1)` to the half-step centring, `|d_N| ≤ N^{-2/3}`);
* `olver_edgeFunShift_C1`: the same for the derivative on `[-(S+1), S+1]`, from the perturbed Airy
  equation `ũ'' = (s + p_N) ũ` and two value mismatches a distance `1/(4(S+3))` apart
  (`Hermite.deriv_bound_of_two_values`);
* `olver_edgeKernel`: `|\widehat K_N(ξ,η) - K_Ai(ξ,η)| ≤ D (4+S)^k N^{-2/3}` on `[-S, S]²`
  (`Hermite.edgeKernel_sub_le`, Christoffel–Darboux), whenever `S + 3 ≤ N^δ`.

The window exponent `δ` is the (existential) one of `OlverUniformEdge`, capped at `1/3`.
-/

open Real Set

noncomputable section

namespace MellinAveraging.ThermalMoments

open MellinAveraging.Airy MellinAveraging.Hermite

theorem one_le_four_add {S : ℝ} (hS : 0 ≤ S) : 1 ≤ 4 + S := by linarith

/-- The cited uniform asymptotics, transported to `ũ_N = edgeFunShift N`. -/
theorem olver_edgeFunShift (hO : Literature.OlverUniformEdge) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 3 ∧ ∃ D : ℝ, 0 ≤ D ∧ ∃ k : ℕ, 1 ≤ k ∧
      ∀ N : ℕ, 0 < N → ∀ S : ℝ, 0 ≤ S → S + 3 ≤ (N : ℝ) ^ δ →
        ∀ s ∈ Icc (-(S + 2)) (S + 2), |edgeFunShift N s - Ai s| ≤ D * (4 + S) ^ k * edgeEps N ^ 2 := by
  obtain ⟨δ, hδ, K, C, hC⟩ := hO
  obtain ⟨CA', hCA'0, hCA'⟩ := AiryBounds.abs_Ai'_le_rpow
  set k : ℕ := ⌈max K 0⌉₊ + 1 with hk
  refine ⟨min δ (1 / 3), lt_min hδ (by norm_num), min_le_right _ _, |C| + CA',
    add_nonneg (abs_nonneg _) hCA'0, k, by omega, fun N hN S hS hwin s hs => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε := edgeEps_pos hN
  have hε1 := edgeEps_le_one hN
  have hε2 : edgeEps N ^ 2 ≤ 1 := by nlinarith
  have hd : |edgeShiftCorr N| ≤ edgeEps N ^ 2 := abs_edgeShiftCorr_le hN
  obtain ⟨d, hd_def⟩ : ∃ d, d = edgeShiftCorr N := ⟨_, rfl⟩
  rw [← hd_def] at hd
  obtain ⟨t, ht_def⟩ : ∃ t, t = s - d := ⟨_, rfl⟩
  have hsabs : |s| ≤ S + 2 := abs_le.2 ⟨hs.1, hs.2⟩
  have htabs : |t| ≤ S + 3 := by
    calc |t| ≤ |s| + |d| := by rw [ht_def]; exact abs_sub _ _
      _ ≤ S + 2 + 1 := add_le_add hsabs (hd.trans hε2)
      _ = S + 3 := by ring
  have hwin' : |t| ≤ (N : ℝ) ^ δ :=
    htabs.trans (hwin.trans (Real.rpow_le_rpow_of_exponent_le hN1 (min_le_left _ _)))
  have h1 := hC N (by exact_mod_cast hN) t hwin'
  rw [← Literature.edgeNorm_eq, ← Literature.edgeScale_eq, ← Literature.edgeEps_sq_eq] at h1
  have hcp : Real.sqrt (2 * (N : ℝ) + 1) + edgeScale N * t = classicalPoint N t := rfl
  have hts : t + edgeShiftCorr N = s := by rw [ht_def, hd_def]; ring
  rw [hcp, edgeNorm_mul_hermiteFun_classicalPoint hN, hts] at h1
  -- `Ai t` versus `Ai s`
  have hmem_s : s ∈ Icc (-(S + 3)) (S + 3) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmem_t : t ∈ Icc (-(S + 3)) (S + 3) := ⟨by linarith [(abs_le.1 htabs).1],
    by linarith [(abs_le.1 htabs).2]⟩
  have hA'b : ∀ x ∈ Icc (-(S + 3)) (S + 3), ‖Ai' x‖ ≤ CA' * (4 + S) := by
    intro x hx
    rw [Real.norm_eq_abs]
    refine (hCA' x).trans (mul_le_mul_of_nonneg_left ?_ hCA'0)
    have hx' : |x| ≤ S + 3 := abs_le.2 ⟨hx.1, hx.2⟩
    have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
    calc (1 + |x|) ^ (1 / 4 : ℝ) ≤ (1 + |x|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
      _ = 1 + |x| := Real.rpow_one _
      _ ≤ 4 + S := by linarith
  have h2 : |Ai t - Ai s| ≤ CA' * (4 + S) * |d| := by
    have := (convex_Icc (-(S + 3)) (S + 3)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hasDerivAt_Ai x).hasDerivWithinAt) hA'b hmem_s hmem_t
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, show t - s = -d by rw [ht_def]; ring,
      abs_neg] at this
  -- the polynomial loss
  have hW : 1 ≤ 4 + S := one_le_four_add hS
  have hpow : (1 + |t|) ^ K ≤ (4 + S) ^ k := by
    have h1t : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    calc (1 + |t|) ^ K ≤ (1 + |t|) ^ (max K 0) :=
          Real.rpow_le_rpow_of_exponent_le h1t (le_max_left _ _)
      _ ≤ (4 + S) ^ (max K 0) :=
          Real.rpow_le_rpow (by linarith [abs_nonneg t]) (by linarith) (le_max_right _ _)
      _ ≤ (4 + S) ^ (k : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hW ?_
          rw [hk]; push_cast
          linarith [Nat.le_ceil (max K 0)]
      _ = (4 + S) ^ k := Real.rpow_natCast _ _
  have hk1 : (4 + S) ≤ (4 + S) ^ k := by
    calc (4 + S) = (4 + S) ^ 1 := (pow_one _).symm
      _ ≤ (4 + S) ^ k := pow_le_pow_right₀ hW (by omega)
  have hpos : 0 ≤ (4 + S) ^ k := pow_nonneg (by linarith) _
  calc |edgeFunShift N s - Ai s| ≤ |edgeFunShift N s - Ai t| + |Ai t - Ai s| := abs_sub_le _ _ _
    _ ≤ C * edgeEps N ^ 2 * (1 + |t|) ^ K + CA' * (4 + S) * |d| := add_le_add h1 h2
    _ ≤ |C| * edgeEps N ^ 2 * (4 + S) ^ k + CA' * (4 + S) ^ k * edgeEps N ^ 2 := by
        apply add_le_add
        · calc C * edgeEps N ^ 2 * (1 + |t|) ^ K ≤ |C| * edgeEps N ^ 2 * (1 + |t|) ^ K := by
                gcongr; exact le_abs_self C
            _ ≤ |C| * edgeEps N ^ 2 * (4 + S) ^ k := by gcongr
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hk1 hCA'0) hd (abs_nonneg _)
            (mul_nonneg hCA'0 hpos)
    _ = (|C| + CA') * (4 + S) ^ k * edgeEps N ^ 2 := by ring

theorem exp_quarter_le_two : Real.exp (1 / 4) ≤ 2 := by
  have h := exp_five_sixteenths_le
  have h' : Real.exp (1 / 4) ≤ Real.exp (5 / 16) := Real.exp_le_exp.2 (by norm_num)
  linarith

/-- Values and derivatives of `ũ_N` on `[-(S+1), S+1]`. -/
theorem olver_edgeFunShift_C1 (hO : Literature.OlverUniformEdge) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 3 ∧ ∃ D : ℝ, 0 ≤ D ∧ ∃ k : ℕ, 1 ≤ k ∧
      ∀ N : ℕ, 0 < N → ∀ S : ℝ, 0 ≤ S → S + 3 ≤ (N : ℝ) ^ δ →
        ∀ s ∈ Icc (-(S + 1)) (S + 1),
          |edgeFunShift N s - Ai s| ≤ D * (4 + S) ^ k * edgeEps N ^ 2 ∧
          |edgeFunShiftDeriv N s - Ai' s| ≤ D * (4 + S) ^ k * edgeEps N ^ 2 := by
  obtain ⟨δ, hδ, hδ3, D₀, hD₀, k₀, hk₀, h₀⟩ := olver_edgeFunShift hO
  obtain ⟨CA, hCA0, hCA⟩ := AiryBounds.abs_Ai_le_rpow
  refine ⟨δ, hδ, hδ3, 18 * D₀ + CA, by linarith, k₀ + 2, by omega,
    fun N hN S hS hwin s hs => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε := edgeEps_pos hN
  have hε1 := edgeEps_le_one hN
  have hε2 : edgeEps N ^ 2 ≤ 1 := by nlinarith
  have hε2' : 0 ≤ edgeEps N ^ 2 := sq_nonneg _
  have hW : 1 ≤ 4 + S := one_le_four_add hS
  set W := 4 + S with hW_def
  set e₀ := D₀ * W ^ k₀ * edgeEps N ^ 2 with he₀
  have he₀0 : 0 ≤ e₀ := mul_nonneg (mul_nonneg hD₀ (pow_nonneg (by linarith) _)) hε2'
  have hval : ∀ x ∈ Icc (-(S + 2)) (S + 2), |edgeFunShift N x - Ai x| ≤ e₀ :=
    h₀ N hN S hS hwin
  -- `ε_N² (S+3)² ≤ 1`
  have hεS : edgeEps N ^ 2 * (S + 3) ^ 2 ≤ 1 := by
    rw [edgeEps_sq_eq]
    have h1 : (S + 3) ^ 2 ≤ ((N : ℝ) ^ δ) ^ 2 := pow_le_pow_left₀ (by linarith) hwin 2
    have h2 : ((N : ℝ) ^ δ) ^ 2 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
    have h3 : (N : ℝ) ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h4 : 0 ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
    calc (N : ℝ) ^ (-(2 / 3 : ℝ)) * (S + 3) ^ 2 ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) h4
      _ = 1 := h3
  set h := 1 / (4 * (S + 3)) with hh_def
  have hh0 : 0 < h := by rw [hh_def]; exact div_pos one_pos (by linarith)
  have hh1 : h ≤ 1 := by
    rw [hh_def, div_le_one (by linarith)]; linarith
  have hmem : ∀ x ∈ Icc s (s + h), x ∈ Icc (-(S + 2)) (S + 2) := fun x hx =>
    ⟨by linarith [hs.1, hx.1], by linarith [hs.2, hx.2]⟩
  set η := edgeEps N ^ 2 * (S + 3) ^ 2 / 4 with hη_def
  have hη0 : 0 ≤ η := by rw [hη_def]; positivity
  have hpert : ∀ x ∈ Icc s (s + h), |edgePert N x| ≤ η := by
    intro x hx
    have hx' := hmem x hx
    have := abs_edgePert_le hN (T := S + 2) (abs_le.2 ⟨hx'.1, hx'.2⟩)
    rw [hη_def]
    calc |edgePert N x| ≤ edgeEps N ^ 2 * (S + 2 + 1) ^ 2 / 4 := this
      _ = edgeEps N ^ 2 * (S + 3) ^ 2 / 4 := by ring
  have hderiv := deriv_bound_of_two_values (hasDerivAt_edgeFunShift N)
    (hasDerivAt_edgeFunShiftDeriv hN) hasDerivAt_Ai hasDerivAt_Ai'
    (P := fun x => x + edgePert N x) (R := fun x => x) (a := s) (h := h) (K := S + 3)
    (η := η) (M := CA) hh0 (by linarith) hη0 hCA0
    (fun x hx => by
      have hx' := hmem x hx
      calc |x + edgePert N x| ≤ |x| + |edgePert N x| := abs_add_le _ _
        _ ≤ (S + 2) + 1 := add_le_add (abs_le.2 ⟨hx'.1, hx'.2⟩)
            ((hpert x hx).trans (by rw [hη_def]; linarith))
        _ = S + 3 := by ring)
    (fun x hx => by simpa using hpert x hx)
    (fun x _ => (hCA x).trans (by
      have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
      have : (1 + |x|) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1x (by norm_num)
      nlinarith))
    (by
      have e1 : (S + 3) * h = 1 / 4 := by rw [hh_def]; field_simp
      rw [e1]
      have := exp_quarter_le_two
      linarith)
  have hv1 := hval s (hmem s ⟨le_rfl, by linarith⟩)
  have hv2 := hval (s + h) (hmem (s + h) ⟨by linarith, le_rfl⟩)
  have h2h : 2 / h = 8 * (S + 3) := by rw [hh_def]; field_simp; ring
  rw [h2h] at hderiv
  have hW1 : S + 3 ≤ W := by rw [hW_def]; linarith
  have hk : W ^ k₀ ≤ W ^ (k₀ + 2) := pow_le_pow_right₀ hW (by omega)
  have hk1 : W * W ^ k₀ ≤ W ^ (k₀ + 2) := by
    calc W * W ^ k₀ = W ^ (k₀ + 1) := by ring
      _ ≤ W ^ (k₀ + 2) := pow_le_pow_right₀ hW (by omega)
  have hk2 : W ^ 2 ≤ W ^ (k₀ + 2) := pow_le_pow_right₀ hW (by omega)
  have hWk0 : 0 ≤ W ^ k₀ := pow_nonneg (by linarith) _
  constructor
  · calc |edgeFunShift N s - Ai s| ≤ e₀ := hv1
      _ ≤ (18 * D₀ + CA) * W ^ (k₀ + 2) * edgeEps N ^ 2 := by
          rw [he₀]
          have : D₀ * W ^ k₀ ≤ (18 * D₀ + CA) * W ^ (k₀ + 2) :=
            mul_le_mul (by linarith) hk hWk0 (by linarith)
          exact mul_le_mul_of_nonneg_right this hε2'
  · refine hderiv.trans ?_
    -- `(8(S+3)+1) e₀ + 8(S+3) e₀ + 3 η CA h`
    have t1 : (8 * (S + 3) + 1) * |edgeFunShift N s - Ai s| ≤ 9 * W * e₀ :=
      mul_le_mul (by linarith) hv1 (abs_nonneg _) (by linarith)
    have t2 : 8 * (S + 3) * |edgeFunShift N (s + h) - Ai (s + h)| ≤ 8 * W * e₀ :=
      mul_le_mul (by linarith) hv2 (abs_nonneg _) (by linarith)
    have t3 : 3 * η * CA * h ≤ CA * W ^ 2 * edgeEps N ^ 2 := by
      rw [hη_def]
      have hS3 : (S + 3) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by linarith) hW1 2
      have : 3 * (edgeEps N ^ 2 * (S + 3) ^ 2 / 4) * CA * h ≤
          3 * (edgeEps N ^ 2 * W ^ 2 / 4) * CA * 1 := by
        apply mul_le_mul _ hh1 hh0.le (mul_nonneg (by positivity) hCA0)
        apply mul_le_mul_of_nonneg_right _ hCA0
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS3 hε2') (by norm_num)
      linarith [mul_nonneg (mul_nonneg hCA0 (sq_nonneg W)) hε2']
    have t4 : 17 * W * e₀ ≤ 17 * D₀ * W ^ (k₀ + 2) * edgeEps N ^ 2 := by
      rw [he₀]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 hD₀) hε2'
      nlinarith [this]
    have t5 : CA * W ^ 2 * edgeEps N ^ 2 ≤ CA * W ^ (k₀ + 2) * edgeEps N ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 hCA0) hε2'
    have t6 : 0 ≤ D₀ * W ^ (k₀ + 2) * edgeEps N ^ 2 :=
      mul_nonneg (mul_nonneg hD₀ (pow_nonneg (by linarith) _)) hε2'
    linarith

/-- Polynomial bookkeeping for `olver_edgeKernel`. -/
theorem kernel_bookkeeping {S M e ε2 M₀ D₁ P : ℝ} (hS : 0 ≤ S) (hM₀ : 0 ≤ M₀) (hD₁ : 0 ≤ D₁)
    (hP1 : 1 ≤ P) (hε2 : 0 ≤ ε2) (hε21 : ε2 ≤ 1) (hM0 : 0 ≤ M) (hM : M ≤ M₀ * (4 + S))
    (he0 : 0 ≤ e) (he : e ≤ D₁ * P * ε2) :
    (S + 3) * (2 * M + e) * e + ε2 * ((S + 2) ^ 2 * (M + e) ^ 2 / 4 + M ^ 2 / 2) ≤
      ((2 * M₀ + D₁) * D₁ + (M₀ + D₁) ^ 2 / 4 + M₀ ^ 2 / 2) *
        ((4 + S) ^ 2 * ((4 + S) * P) ^ 2) * ε2 := by
  have hW : 1 ≤ 4 + S := one_le_four_add hS
  have hW0 : 0 ≤ 4 + S := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hc1 : 1 ≤ (4 + S) * P := one_le_mul_of_one_le_of_one_le hW hP1
  have hc0 : 0 ≤ (4 + S) * P := by linarith
  -- `a = M₀ c`, `b = D₁ c` with `c = (4+S) P`
  have hMa : M ≤ M₀ * ((4 + S) * P) := hM.trans (by
    rw [← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg hM₀ hW0) hP1)
  have heb : e ≤ D₁ * ((4 + S) * P) * ε2 := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP0 hW) hD₁) hε2)
  have heb' : e ≤ D₁ * ((4 + S) * P) := heb.trans (mul_le_of_le_one_right
    (mul_nonneg hD₁ hc0) hε21)
  set c := (4 + S) * P with hc
  set W := 4 + S with hW_def
  have hS3 : S + 3 ≤ W := by rw [hW_def]; linarith
  have hS2 : (S + 2) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by linarith) (by rw [hW_def]; linarith) 2
  have hW2 : W ≤ W ^ 2 := by nlinarith
  have T1 : (S + 3) * (2 * M + e) * e ≤ W * ((2 * M₀ + D₁) * c) * (D₁ * c * ε2) := by
    refine mul_le_mul (mul_le_mul hS3 ?_ (by linarith) hW0) heb he0
      (mul_nonneg hW0 (mul_nonneg (by linarith) hc0))
    linarith
  have T1' : W * ((2 * M₀ + D₁) * c) * (D₁ * c * ε2) ≤
      W ^ 2 * ((2 * M₀ + D₁) * D₁ * c ^ 2) * ε2 := by
    have : W * ((2 * M₀ + D₁) * c) * (D₁ * c * ε2) = W * ((2 * M₀ + D₁) * D₁ * c ^ 2) * ε2 := by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW2
      (mul_nonneg (mul_nonneg (by linarith) hD₁) (sq_nonneg _))) hε2
  have h1 : (M + e) ^ 2 ≤ ((M₀ + D₁) * c) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : M ^ 2 ≤ (M₀ * c) ^ 2 := pow_le_pow_left₀ hM0 hMa 2
  have h3 : (S + 2) ^ 2 * (M + e) ^ 2 ≤ W ^ 2 * ((M₀ + D₁) * c) ^ 2 :=
    mul_le_mul hS2 h1 (sq_nonneg _) (sq_nonneg _)
  have h4 : (M₀ * c) ^ 2 ≤ W ^ 2 * (M₀ * c) ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
  have T2 : ε2 * ((S + 2) ^ 2 * (M + e) ^ 2 / 4 + M ^ 2 / 2) ≤
      ε2 * (W ^ 2 * ((M₀ + D₁) * c) ^ 2 / 4 + W ^ 2 * (M₀ * c) ^ 2 / 2) := by
    apply mul_le_mul_of_nonneg_left _ hε2
    have := div_le_div_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 4)
    have := div_le_div_of_nonneg_right (h2.trans h4) (by norm_num : (0 : ℝ) ≤ 2)
    exact add_le_add (by assumption) (by assumption)
  calc (S + 3) * (2 * M + e) * e + ε2 * ((S + 2) ^ 2 * (M + e) ^ 2 / 4 + M ^ 2 / 2)
      ≤ W ^ 2 * ((2 * M₀ + D₁) * D₁ * c ^ 2) * ε2 +
          ε2 * (W ^ 2 * ((M₀ + D₁) * c) ^ 2 / 4 + W ^ 2 * (M₀ * c) ^ 2 / 2) :=
        add_le_add (T1.trans T1') T2
    _ = ((2 * M₀ + D₁) * D₁ + (M₀ + D₁) ^ 2 / 4 + M₀ ^ 2 / 2) * (W ^ 2 * c ^ 2) * ε2 := by ring

/-- **Uniform edge-kernel limit on growing windows**, from `Literature.OlverUniformEdge`:
`|\widehat K_N(ξ,η) - K_Ai(ξ,η)| ≤ D (4+S)^k N^{-2/3}` for `ξ, η ∈ [-S, S]`, `S + 3 ≤ N^δ`. -/
theorem olver_edgeKernel (hO : Literature.OlverUniformEdge) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ D : ℝ, 0 ≤ D ∧ ∃ k : ℕ,
      ∀ N : ℕ, 0 < N → ∀ S : ℝ, 0 ≤ S → S + 3 ≤ (N : ℝ) ^ δ →
        ∀ ξ ∈ Icc (-S) S, ∀ η ∈ Icc (-S) S,
          |edgeKernel N ξ η - Hermite.airyKernel ξ η| ≤ D * (4 + S) ^ k * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨δ, hδ, -, D₁, hD₁, k₁, -, h₁⟩ := olver_edgeFunShift_C1 hO
  obtain ⟨CA, hCA0, hCA⟩ := AiryBounds.abs_Ai_le_rpow
  obtain ⟨CA', hCA'0, hCA'⟩ := AiryBounds.abs_Ai'_le_rpow
  have hM₀0 : 0 ≤ CA + CA' := add_nonneg hCA0 hCA'0
  refine ⟨δ, hδ, (2 * (CA + CA') + D₁) * D₁ + (CA + CA' + D₁) ^ 2 / 4 + (CA + CA') ^ 2 / 2,
    add_nonneg (add_nonneg (mul_nonneg (by linarith) hD₁) (by positivity)) (by positivity),
    4 + 2 * k₁, fun N hN S hS hwin ξ hξ η hη => ?_⟩
  have hε := edgeEps_pos hN
  have hε1 := edgeEps_le_one hN
  have hε2 : edgeEps N ^ 2 ≤ 1 := by nlinarith
  have hW : 1 ≤ 4 + S := one_le_four_add hS
  have hMb : ∀ s ∈ Icc (-(S + 1)) (S + 1),
      |Ai s| ≤ (CA + CA') * (4 + S) ∧ |Ai' s| ≤ (CA + CA') * (4 + S) := by
    intro s hs
    have hs' : |s| ≤ S + 1 := abs_le.2 ⟨hs.1, hs.2⟩
    have h1s : 1 ≤ 1 + |s| := by linarith [abs_nonneg s]
    have ha : |Ai s| ≤ CA := (hCA s).trans (by
      have : (1 + |s|) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1s (by norm_num)
      nlinarith)
    have ha' : |Ai' s| ≤ CA' * (4 + S) := (hCA' s).trans (by
      apply mul_le_mul_of_nonneg_left _ hCA'0
      calc (1 + |s|) ^ (1 / 4 : ℝ) ≤ (1 + |s|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1s (by norm_num)
        _ = 1 + |s| := Real.rpow_one _
        _ ≤ 4 + S := by linarith)
    constructor
    · calc |Ai s| ≤ CA := ha
        _ ≤ CA * (4 + S) := le_mul_of_one_le_right hCA0 hW
        _ ≤ (CA + CA') * (4 + S) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · calc |Ai' s| ≤ CA' * (4 + S) := ha'
        _ ≤ (CA + CA') * (4 + S) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have he := h₁ N hN S hS hwin
  have hk := edgeKernel_sub_le hasDerivAt_Ai hasDerivAt_Ai' hN hS hMb he hξ hη
  have hAK : airyTypeKernel Ai Ai' ξ η = Hermite.airyKernel ξ η := rfl
  rw [hAK] at hk
  refine hk.trans ?_
  have hP1 : 1 ≤ (4 + S) ^ k₁ := one_le_pow₀ hW
  have hbk := kernel_bookkeeping (M₀ := CA + CA') (D₁ := D₁) (P := (4 + S) ^ k₁)
    (M := (CA + CA') * (4 + S)) (e := D₁ * (4 + S) ^ k₁ * edgeEps N ^ 2) (ε2 := edgeEps N ^ 2)
    hS hM₀0 hD₁ hP1
    (sq_nonneg (edgeEps N)) hε2 (mul_nonneg hM₀0 (by linarith)) le_rfl
    (mul_nonneg (mul_nonneg hD₁ (by linarith)) (sq_nonneg _)) le_rfl
  rw [← edgeEps_sq_eq]
  refine hbk.trans (le_of_eq ?_)
  ring

end MellinAveraging.ThermalMoments

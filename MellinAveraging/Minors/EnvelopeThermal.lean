import MellinAveraging.Minors.EnvelopeCS

/-!
# Thermal integrals of the GUE-minor envelopes: `MinorEnvelope` for the paper's weights

Analytic inputs, all proved in `EdgeBounds`: the exact one-mode exponential moment
`∫ φ_j² e^{sX} = e^{s²/2} Σ_m C(j,m) s^{2m}/m!` (increasing in `j`) and the uniform edge bound
`∫ K_N(X,X) e^{σN^{1/6}(X-2√N)} ≤ σ^{-3/2} e^{σ³/4+3σ/4}`; and the uniform Hermite bound
`|φ_j| ≤ 2^{-1/4}√7 (2j+1)^{-1/12}` (`HermiteBounds`).

* **One mode near the edge** (`integral_sq_edgeWeight_le`): for `j ≤ N`,
  `∫ φ_j² w_{N,σ} ≤ C(σ) N^{-1/3}`: the `M = ⌊N^{1/3}⌋` modes `j, …, j+M-1` each carry at least
  the weight of mode `j` (monotonicity in `j`), and all of them sit inside `K_{N+M}`, whose thermal
  integral at the matched temperature is bounded; re-centring from `2√N` to `2√(N+M)` costs
  `e^{σ}`.
* **Pairing** (`integral_weight_sqrt_le`): the lower-block envelope `B` is only bounded (it is a
  convergent series of modes above the edge, decaying polynomially), so in `√(R C)` it is always
  paired with a Gaussian-decaying factor `G` (the diagonal kernel plus the upper-block envelope):
  `√(G (D + B/c)) ≤ G + √(Bm G)` with `Bm ≥ B/c`, and
  `w √(Bm G) ≤ ½[(3Bm/λ)(w³ + w) G + λ/(1 + λ²u²)]` (AM–GM against a Cauchy density, `w = e^{λu}`).
-/

open MeasureTheory Finset Real
open MellinAveraging.Literature

namespace MellinAveraging.Minors

local notation "φ" => Hermite.gueHermiteFun

/-! ## One mode against the edge weight -/

/-- `J(σ) = (σ/2)^{-3/2} e^{σ³/4 + 3σ/4}` (dominates the edge bound at `σ` and at `σ' ∈ [σ/2, σ]`). -/
noncomputable def edgeJ (σ : ℝ) : ℝ := (σ / 2) ^ (-(3 / 2 : ℝ)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4)

lemma edgeJ_pos {σ : ℝ} (hσ : 0 < σ) : 0 < edgeJ σ := by unfold edgeJ; positivity

lemma integral_gueKernel_edgeWeight_le_edgeJ (N : ℕ) {σ' σ : ℝ} (hσ' : 0 < σ') (h1 : σ / 2 ≤ σ')
    (h2 : σ' ≤ σ) : ∫ X, Hermite.gueKernel N X X * EdgeBounds.edgeWeight N σ' X ≤ edgeJ σ := by
  refine (EdgeBounds.integral_gueKernel_edgeWeight_le N hσ').trans ?_
  unfold edgeJ
  have hσ : 0 < σ := by linarith
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num))
    (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have := pow_le_pow_left₀ hσ'.le h2 3
  linarith

lemma integral_sq_mul_exp_mono (s : ℝ) {j j' : ℕ} (h : j ≤ j') :
    ∫ X, φ j X ^ 2 * Real.exp (s * X) ≤ ∫ X, φ j' X ^ 2 * Real.exp (s * X) := by
  rw [EdgeBounds.integral_gueHermiteFun_sq_mul_exp, EdgeBounds.integral_gueHermiteFun_sq_mul_exp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hs : ∀ m : ℕ, 0 ≤ s ^ (2 * m) := fun m => by rw [pow_mul]; positivity
  calc ∑ m ∈ range (j + 1), (j.choose m : ℝ) * s ^ (2 * m) / m.factorial
      ≤ ∑ m ∈ range (j + 1), (j'.choose m : ℝ) * s ^ (2 * m) / m.factorial :=
        sum_le_sum fun m _ => by
          have := hs m
          gcongr
    _ ≤ ∑ m ∈ range (j' + 1), (j'.choose m : ℝ) * s ^ (2 * m) / m.factorial :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun m _ _ => by have := hs m; positivity)

lemma gueKernel_diag_mul_exp_eq (N : ℕ) (s : ℝ) :
    (fun X => Hermite.gueKernel N X X * Real.exp (s * X))
      = fun X => ∑ i ∈ range N, φ i X ^ 2 * Real.exp (s * X) := by
  funext X
  unfold Hermite.gueKernel
  rw [Finset.sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- `M ∫ φ_j² e^{sX} ≤ ∫ K_{N'}(X,X) e^{sX}` for `j + M ≤ N'`. -/
lemma mul_integral_sq_mul_exp_le (s : ℝ) {j M N' : ℕ} (h : j + M ≤ N') :
    (M : ℝ) * ∫ X, φ j X ^ 2 * Real.exp (s * X)
      ≤ ∫ X, Hermite.gueKernel N' X X * Real.exp (s * X) := by
  rw [gueKernel_diag_mul_exp_eq,
    integral_finsetSum _ (fun i _ => EdgeBounds.integrable_gueHermiteFun_sq_mul_exp i s)]
  have hnn : ∀ i, 0 ≤ ∫ X, φ i X ^ 2 * Real.exp (s * X) := fun i =>
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  calc (M : ℝ) * ∫ X, φ j X ^ 2 * Real.exp (s * X)
      = ∑ i ∈ Ico j (j + M), ∫ X, φ j X ^ 2 * Real.exp (s * X) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; congr 2; omega
    _ ≤ ∑ i ∈ Ico j (j + M), ∫ X, φ i X ^ 2 * Real.exp (s * X) :=
        sum_le_sum fun i hi => integral_sq_mul_exp_mono s (mem_Ico.1 hi).1
    _ ≤ ∑ i ∈ range N', ∫ X, φ i X ^ 2 * Real.exp (s * X) :=
        sum_le_sum_of_subset_of_nonneg
          (fun i hi => mem_range.2 (by have := mem_Ico.1 hi; omega)) (fun i _ _ => hnn i)

lemma integrable_sq_edgeWeight (N j : ℕ) (σ : ℝ) :
    Integrable (fun X => φ j X ^ 2 * EdgeBounds.edgeWeight N σ X) := by
  have e : (fun X => φ j X ^ 2 * EdgeBounds.edgeWeight N σ X) = fun X =>
      Real.exp (-(2 * √N * (σ * (N : ℝ) ^ (1 / 6 : ℝ)))) *
        (φ j X ^ 2 * Real.exp ((σ * (N : ℝ) ^ (1 / 6 : ℝ)) * X)) := by
    funext X; rw [EdgeBounds.edgeWeight_eq]; ring
  rw [e]
  exact (EdgeBounds.integrable_gueHermiteFun_sq_mul_exp j _).const_mul _

lemma integrable_gueKernel_edgeWeight (N : ℕ) (σ : ℝ) :
    Integrable (fun X => Hermite.gueKernel N X X * EdgeBounds.edgeWeight N σ X) := by
  have e : (fun X => Hermite.gueKernel N X X * EdgeBounds.edgeWeight N σ X) = fun X =>
      Real.exp (-(2 * √N * (σ * (N : ℝ) ^ (1 / 6 : ℝ)))) *
        (Hermite.gueKernel N X X * Real.exp ((σ * (N : ℝ) ^ (1 / 6 : ℝ)) * X)) := by
    funext X; rw [EdgeBounds.edgeWeight_eq]; ring
  rw [e]
  exact (EdgeBounds.integrable_gueKernel_diag_mul_exp N _).const_mul _

/-- The per-mode constant `C(σ) = 2 e^{σ} J(σ)`. -/
noncomputable def modeC (σ : ℝ) : ℝ := 2 * Real.exp σ * edgeJ σ

/-- **One mode at or below the edge**: `∫ φ_j² w_{N,σ} ≤ C(σ) N^{-1/3}` for `j ≤ N`. -/
theorem integral_sq_edgeWeight_le {N j : ℕ} (hN : 1 ≤ N) (hj : j ≤ N) {σ : ℝ} (hσ : 0 < σ) :
    ∫ X, φ j X ^ 2 * EdgeBounds.edgeWeight N σ X ≤ modeC σ * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set x : ℝ := (N : ℝ) ^ (1 / 3 : ℝ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  set M : ℕ := ⌊x⌋₊ with hM
  have hM1 : 1 ≤ M := Nat.one_le_floor_iff _ |>.2 hx1
  have hMx : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxM : x < M + 1 := Nat.lt_floor_add_one x
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hxN : x ≤ N := by
    rw [hx]
    calc (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
      _ = N := Real.rpow_one _
  have hMN : (M : ℝ) ≤ N := hMx.trans hxN
  set N' : ℕ := N + M with hN'
  have hN'R : (N' : ℝ) = N + M := by push_cast [hN']; ring
  have hN'0 : (0 : ℝ) < N' := by rw [hN'R]; positivity
  set s : ℝ := σ * (N : ℝ) ^ (1 / 6 : ℝ) with hs
  have hs0 : 0 < s := by positivity
  set σ' : ℝ := s / (N' : ℝ) ^ (1 / 6 : ℝ) with hσ'
  have hσ's : σ' * (N' : ℝ) ^ (1 / 6 : ℝ) = s := by
    rw [hσ']; field_simp
  -- `σ/2 ≤ σ' ≤ σ`
  have hratio : σ' = σ * ((N : ℝ) / N') ^ (1 / 6 : ℝ) := by
    rw [hσ', hs, Real.div_rpow hN0.le hN'0.le]; ring
  have hq1 : (N : ℝ) / N' ≤ 1 := by rw [div_le_one hN'0, hN'R]; linarith
  have hq2 : (1 / 2 : ℝ) ≤ (N : ℝ) / N' := by
    rw [le_div_iff₀ hN'0, hN'R]; linarith
  have hσ'le : σ' ≤ σ := by
    rw [hratio]
    calc σ * ((N : ℝ) / N') ^ (1 / 6 : ℝ) ≤ σ * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one (by positivity) hq1 (by norm_num)) hσ.le
      _ = σ := mul_one _
  have hσ'ge : σ / 2 ≤ σ' := by
    rw [hratio]
    have : (1 / 2 : ℝ) ≤ ((N : ℝ) / N') ^ (1 / 6 : ℝ) :=
      calc (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 6 : ℝ) :=
            Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
        _ ≤ ((N : ℝ) / N') ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by norm_num) hq2 (by norm_num)
    nlinarith
  have hσ'0 : 0 < σ' := by linarith
  -- the moment inequality
  have hmom := mul_integral_sq_mul_exp_le s (j := j) (M := M) (N' := N') (by omega)
  -- rewrite both sides with edge weights
  have eL : ∫ X, φ j X ^ 2 * EdgeBounds.edgeWeight N σ X
      = Real.exp (-(2 * √N * s)) * ∫ X, φ j X ^ 2 * Real.exp (s * X) := by
    rw [← integral_const_mul]
    congr 1; funext X; rw [EdgeBounds.edgeWeight_eq]; ring
  have eR : ∫ X, Hermite.gueKernel N' X X * Real.exp (s * X)
      = Real.exp (2 * √N' * s) * ∫ X, Hermite.gueKernel N' X X * EdgeBounds.edgeWeight N' σ' X := by
    rw [← integral_const_mul]
    congr 1; funext X
    rw [EdgeBounds.edgeWeight_eq, hσ's]
    have h : Real.exp (2 * √N' * s) * Real.exp (-(2 * √N' * s)) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (-(Hermite.gueKernel N' X X * Real.exp (s * X))) * h
  have hJ := integral_gueKernel_edgeWeight_le_edgeJ N' hσ'0 hσ'ge hσ'le
  -- the re-centring cost
  have hshift : 2 * √N' * s - 2 * √N * s ≤ σ := by
    have hsq : √N' - √N ≤ M / (2 * √N) := by
      have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
      have hsN' : √(N : ℝ) ≤ √(N' : ℝ) := Real.sqrt_le_sqrt (by rw [hN'R]; linarith)
      have hprod : (√(N' : ℝ) - √N) * (√N' + √N) = M := by
        have h1 := Real.sq_sqrt hN'0.le
        have h2 := Real.sq_sqrt hN0.le
        nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hsx : s * M / (2 * √N) * 2 ≤ σ := by
      have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
      have e1 : √(N : ℝ) = (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hN0, Real.sqrt_eq_rpow]; norm_num
      rw [hs, e1]
      have hp6 : 0 < (N : ℝ) ^ (1 / 6 : ℝ) := by positivity
      have hp3 : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := by positivity
      field_simp
      rw [← hx]
      nlinarith
    calc 2 * √N' * s - 2 * √N * s = 2 * s * (√N' - √N) := by ring
      _ ≤ 2 * s * (M / (2 * √N)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = s * M / (2 * √N) * 2 := by ring
      _ ≤ σ := hsx
  -- assemble
  have hint0 : 0 ≤ ∫ X, φ j X ^ 2 * Real.exp (s * X) :=
    integral_nonneg fun X => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hMinv : 1 / (M : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hN0.le, ← hx, div_le_iff₀ (by linarith)]
    have : 0 < x := by linarith
    rw [mul_comm, ← mul_assoc, ← div_eq_mul_inv]
    rw [le_div_iff₀ this]
    nlinarith
  rw [eL]
  have hJ0 : 0 ≤ edgeJ σ := (edgeJ_pos hσ).le
  calc Real.exp (-(2 * √N * s)) * ∫ X, φ j X ^ 2 * Real.exp (s * X)
      = Real.exp (-(2 * √N * s)) / M * ((M : ℝ) * ∫ X, φ j X ^ 2 * Real.exp (s * X)) := by
        field_simp
    _ ≤ Real.exp (-(2 * √N * s)) / M *
          (Real.exp (2 * √N' * s) * ∫ X, Hermite.gueKernel N' X X * EdgeBounds.edgeWeight N' σ' X) := by
        rw [← eR]; exact mul_le_mul_of_nonneg_left hmom (by positivity)
    _ ≤ Real.exp (-(2 * √N * s)) / M * (Real.exp (2 * √N' * s) * edgeJ σ) := by
        gcongr
    _ = Real.exp (2 * √N' * s - 2 * √N * s) * edgeJ σ * (1 / M) := by
        rw [sub_eq_add_neg, Real.exp_add]; field_simp
    _ ≤ Real.exp σ * edgeJ σ * (2 * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
        gcongr
    _ = modeC σ * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by unfold modeC; ring

/-! ## The pairing inequality -/

lemma one_add_sq_mul_exp_le (x : ℝ) :
    (1 + x ^ 2) * Real.exp (2 * x) ≤ 3 * (Real.exp (3 * x) + Real.exp x) := by
  have hc : 1 + x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · have := Real.quadratic_le_exp_of_nonneg hx
      have := Real.exp_pos (-x)
      nlinarith
    · have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 hx)
      have := Real.exp_pos x
      nlinarith [neg_sq x]
  have e3 : Real.exp (3 * x) = Real.exp (2 * x) * Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have e1 : Real.exp x = Real.exp (2 * x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have hE := Real.exp_pos (2 * x)
  have h := mul_le_mul_of_nonneg_left hc hE.le
  nlinarith [mul_nonneg hE.le (sq_nonneg x)]

/-- `2√(ab) ≤ a + b` in the form used below. -/
lemma two_mul_le_add_of_sq_eq {Y a b : ℝ} (hY : 0 ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Y ^ 2 = a * b) : 2 * Y ≤ a + b := by
  have h2 : (2 * Y) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  calc 2 * Y = √((2 * Y) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ √((a + b) ^ 2) := Real.sqrt_le_sqrt h2
    _ = a + b := Real.sqrt_sq (by linarith)

/-- **AM–GM against a Cauchy density**: with `w = e^{λu}`,
`w √(Bm G) ≤ ½ [(3Bm/λ)(w³ + w) G + λ (1 + λ²u²)^{-1}]`. -/
lemma exp_mul_sqrt_le {Bm l u G : ℝ} (hβ : 0 ≤ Bm) (hl : 0 < l) (hG : 0 ≤ G) :
    Real.exp (l * u) * √(Bm * G)
      ≤ 3 * Bm / l * (Real.exp (3 * (l * u)) + Real.exp (l * u)) * G / 2
        + l * (1 + (l * u) ^ 2)⁻¹ / 2 := by
  set x := l * u with hx
  have hq : 0 < 1 + x ^ 2 := by positivity
  set a : ℝ := Bm * G * ((1 + x ^ 2) * Real.exp (2 * x)) / l with ha
  set bb : ℝ := l * (1 + x ^ 2)⁻¹ with hbb
  set Y : ℝ := Real.exp x * √(Bm * G) with hY
  have hY0 : 0 ≤ Y := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ bb := by positivity
  have hE2 : Real.exp x ^ 2 = Real.exp (2 * x) := by rw [sq, ← Real.exp_add]; ring_nf
  have hY2 : Y ^ 2 = a * bb := by
    rw [hY, mul_pow, hE2, Real.sq_sqrt (mul_nonneg hβ hG), ha, hbb]
    field_simp
  have hamgm := two_mul_le_add_of_sq_eq hY0 ha0 hb0 hY2
  have hkey := one_add_sq_mul_exp_le x
  have haa : a ≤ 3 * Bm / l * (Real.exp (3 * x) + Real.exp x) * G := by
    rw [ha, div_le_iff₀ hl]
    have : 3 * Bm / l * (Real.exp (3 * x) + Real.exp x) * G * l
        = Bm * G * (3 * (Real.exp (3 * x) + Real.exp x)) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hkey (mul_nonneg hβ hG)
  linarith

/-- `√(G H) ≤ G + √(Bm G)` when `0 ≤ H ≤ G + Bm`. -/
lemma sqrt_mul_le_add_sqrt {G H Bm : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H) (hβ : 0 ≤ Bm)
    (hHG : H ≤ G + Bm) : √(G * H) ≤ G + √(Bm * G) := by
  have hs := Real.sqrt_nonneg (Bm * G)
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : G * H ≤ G * (G + Bm) := mul_le_mul_of_nonneg_left hHG hG
  have h2 := Real.sq_sqrt (mul_nonneg hβ hG)
  nlinarith [mul_nonneg hG hs]

lemma integral_cauchy_shift {l : ℝ} (hl : 0 < l) (t₀ : ℝ) :
    Integrable (fun t => (1 + (l * (t - t₀)) ^ 2)⁻¹) ∧
      ∫ t, (1 + (l * (t - t₀)) ^ 2)⁻¹ = π / l := by
  refine ⟨(integrable_inv_one_add_mul_sq hl.ne').comp_sub_right t₀, ?_⟩
  rw [integral_sub_right_eq_self (fun t => (1 + (l * t) ^ 2)⁻¹) t₀,
    integral_univ_inv_one_add_mul_sq, abs_of_pos hl]

/-- **The thermal integral of `√(G H)`**, with `G` integrable against `w_{N,σ}` and `w_{N,3σ}`
and `0 ≤ H ≤ G + Bm`. -/
theorem integral_weight_sqrt_le (N : ℕ) {σ Bm : ℝ} (hσ : 0 < σ) (hN : 1 ≤ N) (hβ : 0 ≤ Bm)
    {G H : ℝ → ℝ} (hGm : Measurable G) (hHm : Measurable H) (hG0 : ∀ t, 0 ≤ G t)
    (hH0 : ∀ t, 0 ≤ H t) (hHG : ∀ t, H t ≤ G t + Bm)
    (hI1 : Integrable (fun t => EdgeBounds.edgeWeight N σ t * G t))
    (hI3 : Integrable (fun t => EdgeBounds.edgeWeight N (3 * σ) t * G t)) :
    Integrable (fun t => EdgeBounds.edgeWeight N σ t * √(G t * H t)) ∧
      ∫ t, EdgeBounds.edgeWeight N σ t * √(G t * H t)
        ≤ (∫ t, EdgeBounds.edgeWeight N σ t * G t)
          + 3 * Bm / (σ * (N : ℝ) ^ (1 / 6 : ℝ)) * ((∫ t, EdgeBounds.edgeWeight N (3 * σ) t * G t)
              + ∫ t, EdgeBounds.edgeWeight N σ t * G t) / 2 + π / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set l : ℝ := σ * (N : ℝ) ^ (1 / 6 : ℝ) with hl
  have hl0 : 0 < l := by positivity
  set t₀ : ℝ := 2 * √(N : ℝ) with ht₀
  obtain ⟨hCi, hCv⟩ := integral_cauchy_shift hl0 t₀
  have hw : ∀ t, EdgeBounds.edgeWeight N σ t = Real.exp (l * (t - t₀)) := fun t => rfl
  have hw3 : ∀ t, EdgeBounds.edgeWeight N (3 * σ) t = Real.exp (3 * (l * (t - t₀))) := fun t => by
    unfold EdgeBounds.edgeWeight; congr 1; rw [hl, ht₀]; ring
  set F : ℝ → ℝ := fun t => EdgeBounds.edgeWeight N σ t * G t
      + 3 * Bm / l * (EdgeBounds.edgeWeight N (3 * σ) t * G t
        + EdgeBounds.edgeWeight N σ t * G t) / 2 + l * (1 + (l * (t - t₀)) ^ 2)⁻¹ / 2 with hF
  have hFi : Integrable F :=
    ((hI1.add (((hI3.add hI1).const_mul (3 * Bm / l)).div_const 2)).add
      ((hCi.const_mul l).div_const 2))
  have hpt : ∀ t, EdgeBounds.edgeWeight N σ t * √(G t * H t) ≤ F t := fun t => by
    have h1 := sqrt_mul_le_add_sqrt (hG0 t) (hH0 t) hβ (hHG t)
    have h2 := exp_mul_sqrt_le (u := t - t₀) hβ hl0 (hG0 t)
    have hw0 := EdgeBounds.edgeWeight_pos N σ t
    simp only [hF]
    rw [hw3, hw]
    rw [hw] at hw0
    calc Real.exp (l * (t - t₀)) * √(G t * H t)
        ≤ Real.exp (l * (t - t₀)) * (G t + √(Bm * G t)) := mul_le_mul_of_nonneg_left h1 hw0.le
      _ = Real.exp (l * (t - t₀)) * G t + Real.exp (l * (t - t₀)) * √(Bm * G t) := by ring
      _ ≤ Real.exp (l * (t - t₀)) * G t + (3 * Bm / l * (Real.exp (3 * (l * (t - t₀)))
            + Real.exp (l * (t - t₀))) * G t / 2 + l * (1 + (l * (t - t₀)) ^ 2)⁻¹ / 2) := by
          linarith
      _ = _ := by ring
  have hm : Measurable fun t => EdgeBounds.edgeWeight N σ t * √(G t * H t) :=
    (EdgeBounds.continuous_edgeWeight N σ).measurable.mul ((hGm.mul hHm).sqrt)
  have hint : Integrable (fun t => EdgeBounds.edgeWeight N σ t * √(G t * H t)) :=
    hFi.mono' hm.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (EdgeBounds.edgeWeight_pos N σ t).le
        (Real.sqrt_nonneg _))]
      exact hpt t)
  refine ⟨hint, (integral_mono hint hFi hpt).trans (le_of_eq ?_)⟩
  have hS : Integrable (fun t => EdgeBounds.edgeWeight N (3 * σ) t * G t
      + EdgeBounds.edgeWeight N σ t * G t) := hI3.add hI1
  have hT : Integrable (fun t => 3 * Bm / l * (EdgeBounds.edgeWeight N (3 * σ) t * G t
      + EdgeBounds.edgeWeight N σ t * G t) / 2) := (hS.const_mul _).div_const 2
  have hA : Integrable (fun t => EdgeBounds.edgeWeight N σ t * G t
      + 3 * Bm / l * (EdgeBounds.edgeWeight N (3 * σ) t * G t
        + EdgeBounds.edgeWeight N σ t * G t) / 2) := hI1.add hT
  have hB : Integrable (fun t => l * (1 + (l * (t - t₀)) ^ 2)⁻¹ / 2) :=
    (hCi.const_mul l).div_const 2
  simp only [hF]
  rw [integral_add hA hB, integral_add hI1 hT, integral_div, integral_const_mul,
    integral_add hI3 hI1, integral_div, integral_const_mul, hCv]
  field_simp

/-! ## The explicit envelopes against the edge weights -/

/-- The Gaussian-decaying envelope `G = D_N + (∑_q c_q φ²_{N-q})/b` (`N = r` or `N = r'`). -/
noncomputable def upperG (N r r' : ℕ) (b : ℝ) (X : ℝ) : ℝ :=
  diagEnv N X + (∑ q ∈ Icc 1 r, minorUpperCoeff r r' q * φ (N - q) X ^ 2) / b

lemma upperG_nonneg (N r r' : ℕ) {b : ℝ} (hb : 0 < b) (X : ℝ) : 0 ≤ upperG N r r' b X :=
  add_nonneg (diagEnv_nonneg N X) (div_nonneg
    (sum_nonneg fun q _ => mul_nonneg (minorUpperCoeff_nonneg _ _ _) (sq_nonneg _)) hb.le)

lemma measurable_upperG (N r r' : ℕ) (b : ℝ) : Measurable (upperG N r r' b) :=
  (measurable_diagEnv N).add ((Finset.measurable_sum _ fun q _ =>
    ((measurable_gueHermiteFun _).pow_const 2).const_mul _).div_const _)

lemma envR₁_eq (r r' : ℕ) (b : ℝ) : envR₁ r r' b = upperG r r r' b := by
  funext X; unfold envR₁ upperG upperEnvR; rfl

lemma envC₂_eq (r r' : ℕ) (b : ℝ) : envC₂ r r' b = upperG r' r r' b := by
  funext X; unfold envC₂ upperG upperEnvC; rfl

/-- `∫ w_{N,σ} G ≤ J(σ) + (∑_q c_q / b) C(σ) N^{-1/3}`. -/
theorem integral_upperG_le {N r r' : ℕ} (hN : 1 ≤ N) (hrN : r ≤ N) {σ b : ℝ} (hσ : 0 < σ)
    (hb : 0 < b) :
    Integrable (fun t => EdgeBounds.edgeWeight N σ t * upperG N r r' b t) ∧
      ∫ t, EdgeBounds.edgeWeight N σ t * upperG N r r' b t
        ≤ edgeJ σ + (∑ q ∈ Icc 1 r, minorUpperCoeff r r' q) / b
            * (modeC σ * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
  have e : (fun t => EdgeBounds.edgeWeight N σ t * upperG N r r' b t) = fun t =>
      Hermite.gueKernel N t t * EdgeBounds.edgeWeight N σ t
        + (∑ q ∈ Icc 1 r, minorUpperCoeff r r' q
            * (φ (N - q) t ^ 2 * EdgeBounds.edgeWeight N σ t)) / b := by
    funext t; unfold upperG diagEnv
    rw [Finset.sum_div, Finset.sum_div, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun q _ => by ring
  have hi1 := integrable_gueKernel_edgeWeight N σ
  have hi2 : Integrable (fun t => (∑ q ∈ Icc 1 r, minorUpperCoeff r r' q
      * (φ (N - q) t ^ 2 * EdgeBounds.edgeWeight N σ t)) / b) :=
    (integrable_finsetSum _ fun q _ => (integrable_sq_edgeWeight N _ σ).const_mul _).div_const _
  rw [e]
  refine ⟨hi1.add hi2, ?_⟩
  rw [integral_add hi1 hi2, integral_div,
    integral_finsetSum _ fun q _ => (integrable_sq_edgeWeight N _ σ).const_mul _]
  have h1 := integral_gueKernel_edgeWeight_le_edgeJ N hσ (by linarith) (le_refl σ)
  have h2 : ∑ q ∈ Icc 1 r, ∫ t, minorUpperCoeff r r' q
        * (φ (N - q) t ^ 2 * EdgeBounds.edgeWeight N σ t)
      ≤ (∑ q ∈ Icc 1 r, minorUpperCoeff r r' q) * (modeC σ * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
    rw [Finset.sum_mul]
    refine sum_le_sum fun q _ => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_sq_edgeWeight_le hN (by omega) hσ)
      (minorUpperCoeff_nonneg _ _ _)
  have h2' := div_le_div_of_nonneg_right h2 hb.le
  calc (∫ t, Hermite.gueKernel N t t * EdgeBounds.edgeWeight N σ t)
        + (∑ q ∈ Icc 1 r, ∫ t, minorUpperCoeff r r' q
            * (φ (N - q) t ^ 2 * EdgeBounds.edgeWeight N σ t)) / b
      ≤ edgeJ σ + (∑ q ∈ Icc 1 r, minorUpperCoeff r r' q)
          * (modeC σ * (N : ℝ) ^ (-(1 / 3 : ℝ))) / b := add_le_add h1 h2'
    _ = _ := by ring

/-- `Ĵ(σ) = J(σ) + (S_c/b) C(σ) N^{-1/3}`. -/
noncomputable def hatJ (σ : ℝ) (N : ℕ) (Sc b : ℝ) : ℝ :=
  edgeJ σ + Sc / b * (modeC σ * (N : ℝ) ^ (-(1 / 3 : ℝ)))

/-- The one-level bound `Ĵ(σ) + (3β̄/(σN^{1/6})) (Ĵ(3σ) + Ĵ(σ))/2 + π/2`. -/
noncomputable def levelBound (σ : ℝ) (N : ℕ) (Sc b Bm : ℝ) : ℝ :=
  hatJ σ N Sc b + 3 * Bm / (σ * (N : ℝ) ^ (1 / 6 : ℝ)) * (hatJ (3 * σ) N Sc b + hatJ σ N Sc b) / 2
    + π / 2

/-- **One level**: `∫ w_{N,σ} √(G H) ≤ levelBound` whenever `0 ≤ H ≤ G + β̄`. -/
theorem integral_level_le {N r r' : ℕ} (hN : 1 ≤ N) (hrN : r ≤ N) {σ b Bm : ℝ} (hσ : 0 < σ)
    (hb : 0 < b) (hBm : 0 ≤ Bm) {H : ℝ → ℝ} (hHm : Measurable H) (hH0 : ∀ t, 0 ≤ H t)
    (hHG : ∀ t, H t ≤ upperG N r r' b t + Bm) :
    Integrable (fun t => EdgeBounds.edgeWeight N σ t * √(upperG N r r' b t * H t)) ∧
      ∫ t, EdgeBounds.edgeWeight N σ t * √(upperG N r r' b t * H t)
        ≤ levelBound σ N (∑ q ∈ Icc 1 r, minorUpperCoeff r r' q) b Bm := by
  obtain ⟨hi1, hb1⟩ := integral_upperG_le (r' := r') hN hrN hσ hb
  obtain ⟨hi3, hb3⟩ := integral_upperG_le (r' := r') hN hrN (by linarith : 0 < 3 * σ) hb
  obtain ⟨hint, hle⟩ := integral_weight_sqrt_le N hσ hN hBm (measurable_upperG N r r' b) hHm
    (upperG_nonneg N r r' hb) hH0 hHG hi1 hi3
  refine ⟨hint, hle.trans ?_⟩
  unfold levelBound hatJ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 ≤ 3 * Bm / (σ * (N : ℝ) ^ (1 / 6 : ℝ)) := by positivity
  gcongr

/-! ## The lower envelope is bounded; the upper coefficients sum to `≲ r/k` -/

/-- The off-diagonal factor `b = c = r^{2/3}/k`. -/
noncomputable def cB (r k : ℕ) : ℝ := (r : ℝ) ^ (2 / 3 : ℝ) / k

lemma cB_pos {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) : 0 < cB r k := by
  unfold cB
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < r := by exact_mod_cast hr
  positivity

lemma sq_gueHermiteFun_le {r j : ℕ} (hr : 1 ≤ r) (hj : r ≤ j) (X : ℝ) :
    φ j X ^ 2 ≤ 7 * (r : ℝ) ^ (-(1 / 6 : ℝ)) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h := HermiteBounds.abs_gueHermiteFun_le_nat (by omega : 1 ≤ j) X
  have h2 : φ j X ^ 2 ≤ (√7 * (j : ℝ) ^ (-(1 / 12 : ℝ))) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have e : (√7 * (j : ℝ) ^ (-(1 / 12 : ℝ))) ^ 2 = 7 * (j : ℝ) ^ (-(1 / 6 : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul hj0.le]
    norm_num
  rw [e] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Real.rpow_le_rpow_of_nonpos hr0 (by exact_mod_cast hj) (by norm_num)

lemma tsum_minorLowerCoeff_le {r k : ℕ} (hk : 4 ≤ k) (hkr : k ≤ r) :
    ∑' p, minorLowerCoeff r (r + k) p ≤ 17 * (r : ℝ) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkr' : (k : ℝ) ≤ r := by exact_mod_cast hkr
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * (k / 2) + 1)
  set m₁ : ℝ := ((k / 2 : ℕ) : ℝ) - 1 with hm₁
  have hm₁k : (k : ℝ) / 8 ≤ m₁ := by rw [hm₁]; linarith
  have hm₁0 : 0 < m₁ := by linarith
  have hbound : 1 + ((r : ℝ) + k) / m₁ ≤ 17 * (r : ℝ) / k := by
    have h1 : ((r : ℝ) + k) / m₁ ≤ 16 * r / k := by
      rw [div_le_div_iff₀ hm₁0 hk0]; nlinarith
    have h2 : (1 : ℝ) ≤ r / k := by rw [le_div_iff₀ hk0]; linarith
    have : 17 * (r : ℝ) / k = r / k + 16 * r / k := by ring
    linarith
  refine Real.tsum_le_of_sum_range_le (fun p => minorLowerCoeff_nonneg _ _ _) (fun N => ?_)
  simp_rw [minorLowerCoeff_eq]
  exact (sum_dFac_nat_ratio_le r k N hk).trans hbound

/-- **The lower envelopes are bounded**: `B/c ≤ 119 r^{1/6}`. -/
lemma lowerSeries_div_le {r k m : ℕ} (hr : 1 ≤ r) (hk : 4 ≤ k) (hkr : k ≤ r) (hm : r ≤ m)
    (X : ℝ) : (∑' p, minorLowerCoeff r (r + k) p * φ (m + p) X ^ 2) / cB r k
      ≤ 119 * (r : ℝ) ^ (1 / 6 : ℝ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hle : ∑' p, minorLowerCoeff r (r + k) p * φ (m + p) X ^ 2
      ≤ (∑' p, minorLowerCoeff r (r + k) p) * (7 * (r : ℝ) ^ (-(1 / 6 : ℝ))) := by
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun p => mul_le_mul_of_nonneg_left
      (sq_gueHermiteFun_le hr (by omega) X) (minorLowerCoeff_nonneg _ _ _))
      (summable_lower_sq r k hk m X) ((summable_minorLowerCoeff r k hk).mul_right _)
  have hS := tsum_minorLowerCoeff_le hk hkr
  have hr6 : (r : ℝ) ^ (-(1 / 6 : ℝ)) * r / (r : ℝ) ^ (2 / 3 : ℝ) = (r : ℝ) ^ (1 / 6 : ℝ) := by
    rw [show (r : ℝ) ^ (-(1 / 6 : ℝ)) * r = (r : ℝ) ^ (-(1 / 6 : ℝ) + 1) by
      rw [Real.rpow_add hr0, Real.rpow_one], ← Real.rpow_sub hr0]
    norm_num
  have hcB := cB_pos hr (by omega : 1 ≤ k)
  rw [div_le_iff₀ hcB]
  have hp : 0 ≤ 7 * (r : ℝ) ^ (-(1 / 6 : ℝ)) := by positivity
  calc ∑' p, minorLowerCoeff r (r + k) p * φ (m + p) X ^ 2
      ≤ (17 * (r : ℝ) / k) * (7 * (r : ℝ) ^ (-(1 / 6 : ℝ))) :=
        hle.trans (mul_le_mul_of_nonneg_right hS hp)
    _ = 119 * ((r : ℝ) ^ (-(1 / 6 : ℝ)) * r / (r : ℝ) ^ (2 / 3 : ℝ)) * cB r k := by
        unfold cB
        have : (0 : ℝ) < (r : ℝ) ^ (2 / 3 : ℝ) := by positivity
        field_simp
        ring
    _ = 119 * (r : ℝ) ^ (1 / 6 : ℝ) * cB r k := by rw [hr6]

lemma minorUpperCoeff_eq {r k q : ℕ} (hq : q ≤ r) :
    minorUpperCoeff r (r + k) q = dFac (-(q : ℤ)) (r + k) / dFac (-(q : ℤ)) r := by
  rw [dFac_neg_eq hq, dFac_neg_eq (by omega : q ≤ r + k),
    ← Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 1 / (r.descFactorial q : ℝ))]
  unfold minorUpperCoeff
  congr 1
  have h1 : ((r - q).factorial : ℝ) * r.descFactorial q = r.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hq
  have h2 : ((r + k - q).factorial : ℝ) * (r + k).descFactorial q = (r + k).factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial (by omega : q ≤ r + k)
  have d1 : (0 : ℝ) < r.descFactorial q := by exact_mod_cast Nat.descFactorial_pos.2 hq
  have d2 : (0 : ℝ) < (r + k).descFactorial q := by
    exact_mod_cast Nat.descFactorial_pos.2 (by omega : q ≤ r + k)
  have f1 : (0 : ℝ) < (r - q).factorial := by exact_mod_cast Nat.factorial_pos _
  have f2 : (0 : ℝ) < (r + k - q).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [← h1, ← h2]
  field_simp

lemma sum_minorUpperCoeff_le (r k : ℕ) (hk : 0 < k) :
    ∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q ≤ 2 * ((r : ℝ) + k) / k := by
  refine le_of_eq_of_le (sum_congr rfl fun q hq => minorUpperCoeff_eq (mem_Icc.1 hq).2)
    (sum_dFac_neg_ratio_le r k hk)

/-- `|∏_{a∈s} w_{N,τ(β_a)}| = w_{N, Σ_{a∈s} τ(β_a)}`. -/
lemma abs_blockProd_thermal (N : ℕ) {n : ℕ} (β : Fin n → ℝ) (s : Finset (Fin n)) (t : ℝ) :
    |blockProd (fun a => thermalWeight N (β a)) s t|
      = EdgeBounds.edgeWeight N (∑ a ∈ s, EdgeBounds.paperTau (β a) N) t := by
  unfold blockProd thermalWeight EdgeBounds.edgeWeight
  rw [abs_of_nonneg (prod_nonneg fun a _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul]

/-! ## `MinorEnvelope` for the paper's thermal weights -/

/-- **`MinorEnvelope` for the thermal weights**, with off-diagonal factors `b = c = r^{2/3}/k`,
`θ = 1`, and `Λ` any bound for the one-level quantities `levelBound` of the nonempty blocks. -/
theorem minorEnvelope_thermal {r k : ℕ} (hr : 1 ≤ r) (hk : 4 ≤ k) (hkr : k ≤ r)
    (hk23 : (r : ℝ) ^ (2 / 3 : ℝ) ≤ k) {n n' : ℕ} (β : Fin n → ℝ) (β' : Fin n' → ℝ)
    (hσ₁ : ∀ s : Finset (Fin n), s.Nonempty → 0 < ∑ a ∈ s, EdgeBounds.paperTau (β a) r)
    (hσ₂ : ∀ s : Finset (Fin n'), s.Nonempty →
      0 < ∑ a ∈ s, EdgeBounds.paperTau (β' a) (r + k)) {Λ : ℝ}
    (hΛ₁ : ∀ s : Finset (Fin n), s.Nonempty →
      levelBound (∑ a ∈ s, EdgeBounds.paperTau (β a) r) r
        (∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q) (cB r k) (119 * (r : ℝ) ^ (1 / 6 : ℝ)) ≤ Λ)
    (hΛ₂ : ∀ s : Finset (Fin n'), s.Nonempty →
      levelBound (∑ a ∈ s, EdgeBounds.paperTau (β' a) (r + k)) (r + k)
        (∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q) (cB r k) (119 * (r : ℝ) ^ (1 / 6 : ℝ)) ≤ Λ) :
    MinorEnvelope r (r + k) (fun a => thermalWeight r (β a))
      (fun a => thermalWeight (r + k) (β' a)) (cB r k) (cB r k) 1 Λ := by
  have hb := cB_pos hr (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hb1 : cB r k ≤ 1 := by unfold cB; rw [div_le_one hk0]; exact hk23
  have hBm : (0 : ℝ) ≤ 119 * (r : ℝ) ^ (1 / 6 : ℝ) := by positivity
  refine minorEnvelope_of_integrals hr hk _ _ hb hb le_rfl hb1 hb1 (fun s hs => ?_) (fun s hs => ?_)
  · -- level `r`
    have hH : ∀ t, envC₁ r (r + k) (cB r k) t
        ≤ upperG r r (r + k) (cB r k) t + 119 * (r : ℝ) ^ (1 / 6 : ℝ) := fun t => by
      unfold envC₁ upperG
      have h1 := lowerSeries_div_le (m := r) hr hk hkr le_rfl t
      have h2 : 0 ≤ (∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q * φ (r - q) t ^ 2) / cB r k :=
        div_nonneg (sum_nonneg fun q _ => mul_nonneg (minorUpperCoeff_nonneg _ _ _)
          (sq_nonneg _)) hb.le
      unfold lowerEnvC
      linarith
    have hHm : Measurable (envC₁ r (r + k) (cB r k)) :=
      (measurable_diagEnv r).add ((measurable_lowerEnvC r k hk).div_const _)
    have hH0 : ∀ t, 0 ≤ envC₁ r (r + k) (cB r k) t := fun t =>
      add_nonneg (diagEnv_nonneg r t) (div_nonneg (lowerEnvC_nonneg _ _ _) hb.le)
    obtain ⟨hint, hle⟩ := integral_level_le (r' := r + k) hr le_rfl (hσ₁ s hs) hb hBm hHm hH0 hH
    have e : (fun t => |blockProd (fun a => thermalWeight r (β a)) s t|
        * envOf (envR₁ r (r + k) (cB r k)) (envC₁ r (r + k) (cB r k)) t)
        = fun t => EdgeBounds.edgeWeight r (∑ a ∈ s, EdgeBounds.paperTau (β a) r) t
          * √(upperG r r (r + k) (cB r k) t * envC₁ r (r + k) (cB r k) t) := by
      funext t; rw [abs_blockProd_thermal, envR₁_eq]; rfl
    rw [e]
    exact ⟨hint, hle.trans (hΛ₁ s hs)⟩
  · -- level `r + k`
    have hH : ∀ t, envR₂ r (r + k) (cB r k) t
        ≤ upperG (r + k) r (r + k) (cB r k) t + 119 * (r : ℝ) ^ (1 / 6 : ℝ) := fun t => by
      unfold envR₂ upperG
      have h1 := lowerSeries_div_le (m := r + k) hr hk hkr (by omega) t
      have h2 : 0 ≤ (∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q * φ (r + k - q) t ^ 2)
          / cB r k := div_nonneg (sum_nonneg fun q _ => mul_nonneg (minorUpperCoeff_nonneg _ _ _)
          (sq_nonneg _)) hb.le
      unfold lowerEnvR
      linarith
    have hHm : Measurable (envR₂ r (r + k) (cB r k)) :=
      (measurable_diagEnv _).add ((measurable_lowerEnvR r k hk).div_const _)
    have hH0 : ∀ t, 0 ≤ envR₂ r (r + k) (cB r k) t := fun t =>
      add_nonneg (diagEnv_nonneg _ t) (div_nonneg (lowerEnvR_nonneg _ _ _) hb.le)
    obtain ⟨hint, hle⟩ := integral_level_le (r' := r + k) (by omega : 1 ≤ r + k)
      (by omega : r ≤ r + k) (hσ₂ s hs) hb hBm hHm hH0 hH
    have e : (fun t => |blockProd (fun a => thermalWeight (r + k) (β' a)) s t|
        * envOf (envR₂ r (r + k) (cB r k)) (envC₂ r (r + k) (cB r k)) t)
        = fun t => EdgeBounds.edgeWeight (r + k) (∑ a ∈ s, EdgeBounds.paperTau (β' a) (r + k)) t
          * √(upperG (r + k) r (r + k) (cB r k) t * envR₂ r (r + k) (cB r k) t) := by
      funext t; rw [abs_blockProd_thermal, envC₂_eq]; unfold envOf; rw [mul_comm (envR₂ _ _ _ t)]
    rw [e]
    exact ⟨hint, hle.trans (hΛ₂ s hs)⟩

/-! ## The one-level bound is `≲ u_N²` -/

/-- `Φ(σ) = J(σ)(1+8e^σ) + (357/σ)(J(3σ)(1+8e^{3σ}) + J(σ)(1+8e^σ))/2 + π/2`. -/
noncomputable def levelPhi (σ : ℝ) : ℝ :=
  edgeJ σ * (1 + 8 * Real.exp σ)
    + 357 / σ * (edgeJ (3 * σ) * (1 + 8 * Real.exp (3 * σ)) + edgeJ σ * (1 + 8 * Real.exp σ)) / 2
    + π / 2

lemma hatJ_le {r k N : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ r) (hN : r ≤ N) {σ : ℝ}
    (hσ : 0 < σ) :
    hatJ σ N (∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q) (cB r k)
      ≤ edgeJ σ * (1 + 8 * Real.exp σ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hSc := sum_minorUpperCoeff_le r k (by omega)
  have hSc4 : 2 * ((r : ℝ) + k) / k ≤ 4 * r / k := by
    rw [div_le_div_iff_of_pos_right hk0]; have : (k : ℝ) ≤ r := by exact_mod_cast hkr
    linarith
  have hcB := cB_pos hr hk
  have hNr : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (r : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hr0 (by exact_mod_cast hN) (by norm_num)
  have hfac : (∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q) / cB r k * (N : ℝ) ^ (-(1 / 3 : ℝ))
      ≤ 4 := by
    have h0 : 0 ≤ ∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q :=
      sum_nonneg fun q _ => minorUpperCoeff_nonneg _ _ _
    calc (∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q) / cB r k * (N : ℝ) ^ (-(1 / 3 : ℝ))
        ≤ (4 * r / k) / cB r k * (r : ℝ) ^ (-(1 / 3 : ℝ)) := by
          gcongr
          exact hSc.trans hSc4
      _ = 4 * ((r : ℝ) * (r : ℝ) ^ (-(1 / 3 : ℝ)) / (r : ℝ) ^ (2 / 3 : ℝ)) := by
          unfold cB
          have : (0 : ℝ) < (r : ℝ) ^ (2 / 3 : ℝ) := by positivity
          field_simp
      _ = 4 := by
          rw [show (r : ℝ) * (r : ℝ) ^ (-(1 / 3 : ℝ)) = (r : ℝ) ^ (1 + -(1 / 3 : ℝ)) by
            rw [Real.rpow_add hr0, Real.rpow_one], ← Real.rpow_sub hr0]
          norm_num
  unfold hatJ modeC
  have hJ := (edgeJ_pos hσ).le
  have he := (Real.exp_pos σ).le
  calc edgeJ σ + (∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q) / cB r k
        * (2 * Real.exp σ * edgeJ σ * (N : ℝ) ^ (-(1 / 3 : ℝ)))
      = edgeJ σ + ((∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q) / cB r k
        * (N : ℝ) ^ (-(1 / 3 : ℝ))) * (2 * Real.exp σ * edgeJ σ) := by ring
    _ ≤ edgeJ σ + 4 * (2 * Real.exp σ * edgeJ σ) := by gcongr
    _ = edgeJ σ * (1 + 8 * Real.exp σ) := by ring

lemma levelBound_le_levelPhi {r k N : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ r) (hN : r ≤ N)
    {σ : ℝ} (hσ : 0 < σ) :
    levelBound σ N (∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q) (cB r k)
      (119 * (r : ℝ) ^ (1 / 6 : ℝ)) ≤ levelPhi σ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 := hatJ_le hr hk hkr hN hσ
  have h3 := hatJ_le hr hk hkr hN (by linarith : 0 < 3 * σ)
  have hc : 3 * (119 * (r : ℝ) ^ (1 / 6 : ℝ)) / (σ * (N : ℝ) ^ (1 / 6 : ℝ)) ≤ 357 / σ := by
    have h6 : (r : ℝ) ^ (1 / 6 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow hr0.le (by exact_mod_cast hN) (by norm_num)
    have hp : 0 < (r : ℝ) ^ (1 / 6 : ℝ) := by positivity
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hpN : 0 < (N : ℝ) ^ (1 / 6 : ℝ) := by positivity
    rw [div_le_div_iff₀ (mul_pos hσ hpN) hσ]
    nlinarith
  have hJ0 : ∀ σ'', 0 < σ'' → 0 ≤ hatJ σ'' N (∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q)
      (cB r k) := fun σ'' h => by
    unfold hatJ modeC
    have := edgeJ_pos h
    have := cB_pos hr hk
    have : 0 ≤ ∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q :=
      sum_nonneg fun q _ => minorUpperCoeff_nonneg _ _ _
    positivity
  unfold levelBound levelPhi
  have hs := add_nonneg (hJ0 (3 * σ) (by linarith)) (hJ0 σ hσ)
  have hc0 : 0 ≤ 3 * (119 * (r : ℝ) ^ (1 / 6 : ℝ)) / (σ * (N : ℝ) ^ (1 / 6 : ℝ)) := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  gcongr

/-- The exponential factor `E(S) = e^{27S³/4 + 9S/4 + 3S}`. -/
noncomputable def Ebig (S : ℝ) : ℝ := Real.exp (27 * S ^ 3 / 4 + 9 * S / 4 + 3 * S)

lemma levelPhi_le {σ σlo σhi : ℝ} (hlo : 0 < σlo) (h1 : σlo ≤ σ) (h2 : σ ≤ σhi) :
    levelPhi σ ≤ 9 * (σlo / 2) ^ (-(3 / 2 : ℝ)) * Ebig σhi * (1 + 357 / σlo) + 2 := by
  have hσ : 0 < σ := by linarith
  set P := (σlo / 2) ^ (-(3 / 2 : ℝ)) with hP
  have hP0 : 0 < P := by positivity
  have hE0 : 0 < Ebig σhi := Real.exp_pos _
  have hσ3 : σ ^ 3 ≤ σhi ^ 3 := pow_le_pow_left₀ hσ.le h2 3
  have hhi0 : 0 ≤ σhi ^ 3 := pow_nonneg (by linarith) 3
  have hA : edgeJ σ * (1 + 8 * Real.exp σ) ≤ 9 * P * Ebig σhi := by
    unfold edgeJ Ebig
    have hp : (σ / 2) ^ (-(3 / 2 : ℝ)) ≤ P :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have he1 : 1 ≤ Real.exp σ := Real.one_le_exp hσ.le
    have hx : Real.exp (σ ^ 3 / 4 + 3 * σ / 4) * Real.exp σ
        ≤ Real.exp (27 * σhi ^ 3 / 4 + 9 * σhi / 4 + 3 * σhi) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
    calc (σ / 2) ^ (-(3 / 2 : ℝ)) * Real.exp (σ ^ 3 / 4 + 3 * σ / 4) * (1 + 8 * Real.exp σ)
        ≤ P * Real.exp (σ ^ 3 / 4 + 3 * σ / 4) * (9 * Real.exp σ) := by
          gcongr; linarith
      _ = 9 * P * (Real.exp (σ ^ 3 / 4 + 3 * σ / 4) * Real.exp σ) := by ring
      _ ≤ 9 * P * Real.exp (27 * σhi ^ 3 / 4 + 9 * σhi / 4 + 3 * σhi) := by gcongr
  have hB : edgeJ (3 * σ) * (1 + 8 * Real.exp (3 * σ)) ≤ 9 * P * Ebig σhi := by
    unfold edgeJ Ebig
    have hp : (3 * σ / 2) ^ (-(3 / 2 : ℝ)) ≤ P :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have he1 : 1 ≤ Real.exp (3 * σ) := Real.one_le_exp (by linarith)
    have hx : Real.exp ((3 * σ) ^ 3 / 4 + 3 * (3 * σ) / 4) * Real.exp (3 * σ)
        ≤ Real.exp (27 * σhi ^ 3 / 4 + 9 * σhi / 4 + 3 * σhi) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
    calc (3 * σ / 2) ^ (-(3 / 2 : ℝ)) * Real.exp ((3 * σ) ^ 3 / 4 + 3 * (3 * σ) / 4)
          * (1 + 8 * Real.exp (3 * σ))
        ≤ P * Real.exp ((3 * σ) ^ 3 / 4 + 3 * (3 * σ) / 4) * (9 * Real.exp (3 * σ)) := by
          gcongr; linarith
      _ = 9 * P * (Real.exp ((3 * σ) ^ 3 / 4 + 3 * (3 * σ) / 4) * Real.exp (3 * σ)) := by ring
      _ ≤ 9 * P * Real.exp (27 * σhi ^ 3 / 4 + 9 * σhi / 4 + 3 * σhi) := by gcongr
  have hC : 357 / σ ≤ 357 / σlo := div_le_div_of_nonneg_left (by norm_num) hlo h1
  have hpi : π / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have hA0 : 0 ≤ edgeJ σ * (1 + 8 * Real.exp σ) := by
    have := edgeJ_pos hσ; positivity
  have hB0 : 0 ≤ edgeJ (3 * σ) * (1 + 8 * Real.exp (3 * σ)) := by
    have := edgeJ_pos (by linarith : 0 < 3 * σ); positivity
  unfold levelPhi
  calc edgeJ σ * (1 + 8 * Real.exp σ)
        + 357 / σ * (edgeJ (3 * σ) * (1 + 8 * Real.exp (3 * σ)) + edgeJ σ * (1 + 8 * Real.exp σ))
          / 2 + π / 2
      ≤ 9 * P * Ebig σhi + 357 / σlo * (9 * P * Ebig σhi + 9 * P * Ebig σhi) / 2 + 2 := by
        gcongr
    _ = 9 * P * Ebig σhi * (1 + 357 / σlo) + 2 := by ring

/-- The constant `K(β_lo, B) = 9 (β_lo/2)^{-3/2} E(B) (1 + 357/β_lo) + 2`. -/
noncomputable def thermalK (βlo B : ℝ) : ℝ := 9 * (βlo / 2) ^ (-(3 / 2 : ℝ)) * Ebig B * (1 + 357 / βlo) + 2

lemma logb_two_ge_two {N : ℕ} (hN : 4 ≤ N) : 2 ≤ Real.logb 2 N := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < N))]
  norm_num; exact_mod_cast hN

/-- **The one-level bound for the paper's temperatures**: for `N ≥ 4`, `β_a ≥ β_lo > 0` and a
nonempty block `s`, `levelBound ≤ K(β_lo, Σβ) (u_N/2)²`. -/
theorem levelBound_le_log {r k N : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ r) (hN : r ≤ N)
    (hN4 : 4 ≤ N) {n : ℕ} (β : Fin n → ℝ) {βlo : ℝ} (hβlo : 0 < βlo) (hβ : ∀ a, βlo ≤ β a)
    (s : Finset (Fin n)) (hs : s.Nonempty) :
    0 < ∑ a ∈ s, EdgeBounds.paperTau (β a) N ∧
    levelBound (∑ a ∈ s, EdgeBounds.paperTau (β a) N) N
        (∑ q ∈ Icc 1 r, minorUpperCoeff r (r + k) q) (cB r k) (119 * (r : ℝ) ^ (1 / 6 : ℝ))
      ≤ thermalK βlo (∑ a, β a) * (Real.logb 2 N / 2) ^ 2 := by
  set u := Real.logb 2 N with hu
  have hu2 : 2 ≤ u := logb_two_ge_two hN4
  set τ : ℝ := (2 / u) ^ (2 / 3 : ℝ) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := Real.rpow_le_one (by positivity) (by rw [div_le_one (by linarith)]; exact hu2)
    (by norm_num)
  have hpT : ∀ a, EdgeBounds.paperTau (β a) N = β a * τ := fun a => rfl
  have hβ0 : ∀ a, 0 ≤ β a := fun a => hβlo.le.trans (hβ a)
  obtain ⟨a₀, ha₀⟩ := hs
  have hsum_lo : βlo ≤ ∑ a ∈ s, β a :=
    (hβ a₀).trans (Finset.single_le_sum (fun a _ => hβ0 a) ha₀)
  have hsum_hi : ∑ a ∈ s, β a ≤ ∑ a, β a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun a _ _ => hβ0 a)
  have hσ_eq : ∑ a ∈ s, EdgeBounds.paperTau (β a) N = τ * ∑ a ∈ s, β a := by
    simp_rw [hpT]; rw [Finset.mul_sum]; exact sum_congr rfl fun a _ => by ring
  set σ := ∑ a ∈ s, EdgeBounds.paperTau (β a) N with hσdef
  have hlo : τ * βlo ≤ σ := by rw [hσ_eq]; exact mul_le_mul_of_nonneg_left hsum_lo hτ0.le
  have hhi : σ ≤ ∑ a, β a := by
    rw [hσ_eq]
    calc τ * ∑ a ∈ s, β a ≤ 1 * ∑ a ∈ s, β a :=
          mul_le_mul_of_nonneg_right hτ1 (sum_nonneg fun a _ => hβ0 a)
      _ ≤ ∑ a, β a := by rw [one_mul]; exact hsum_hi
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hσ0, ?_⟩
  have h1 := levelBound_le_levelPhi (k := k) (N := N) hr hk hkr hN hσ0
  have h2 := levelPhi_le (by positivity : 0 < τ * βlo) hlo hhi
  refine h1.trans (h2.trans ?_)
  -- `(τβ_lo/2)^{-3/2} = (u/2)(β_lo/2)^{-3/2}` and `1/(τβ_lo) ≤ (u/2)/β_lo`
  have hτ32 : τ ^ (-(3 / 2 : ℝ)) = u / 2 := by
    rw [hτ, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.rpow_neg_one, inv_div]
  have hP : (τ * βlo / 2) ^ (-(3 / 2 : ℝ)) = u / 2 * (βlo / 2) ^ (-(3 / 2 : ℝ)) := by
    rw [mul_div_assoc, Real.mul_rpow hτ0.le (by positivity), hτ32]
  have hτinv : 1 / τ ≤ u / 2 := by
    have e : 1 / τ = (u / 2) ^ (2 / 3 : ℝ) := by
      rw [hτ, one_div, ← Real.inv_rpow (by positivity), inv_div]
    rw [e]
    calc (u / 2) ^ (2 / 3 : ℝ) ≤ (u / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = u / 2 := Real.rpow_one _
  have hlo' : 357 / (τ * βlo) ≤ 357 * (u / 2) / βlo := by
    rw [show 357 / (τ * βlo) = 357 * (1 / τ) / βlo by field_simp]
    gcongr
  have hu1 : 1 ≤ u / 2 := by linarith
  set c₁ := (βlo / 2) ^ (-(3 / 2 : ℝ)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hE0 : 0 < Ebig (∑ a, β a) := Real.exp_pos _
  rw [hP]
  unfold thermalK
  rw [← hc₁]
  calc 9 * (u / 2 * c₁) * Ebig (∑ a, β a) * (1 + 357 / (τ * βlo)) + 2
      ≤ 9 * (u / 2 * c₁) * Ebig (∑ a, β a) * (1 + 357 * (u / 2) / βlo) + 2 := by gcongr
    _ ≤ (9 * c₁ * Ebig (∑ a, β a) * (1 + 357 / βlo) + 2) * (u / 2) ^ 2 := by
        have h357 : 357 * (u / 2) / βlo = 357 / βlo * (u / 2) := by ring
        rw [h357]
        have hb0 : 0 ≤ 357 / βlo := by positivity
        have hK0 : 0 ≤ 9 * c₁ * Ebig (∑ a, β a) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hu1 hK0, mul_nonneg hK0 hb0,
          mul_le_mul_of_nonneg_left hu1 (mul_nonneg hK0 hb0)]

end MellinAveraging.Minors

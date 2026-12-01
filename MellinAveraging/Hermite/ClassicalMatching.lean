import MellinAveraging.Hermite.Conventions

/-!
# From the classical Plancherel–Rotach statement to one-point `C¹` matching

The classical edge asymptotics of Hermite functions (Plancherel–Rotach; Szegő, *Orthogonal
Polynomials*, Thm 8.22.9; Olver, *Asymptotics and Special Functions*, Ch. 11) read, in our
normalisation,

  `2^{-1/4} N^{1/12} ψ_N(√(2N+1) + 2^{-1/2} N^{-1/6} t) = Ai(t) + O(N^{-2/3})`

uniformly for `t` in compact sets. This file shows that the *values* of this statement on the
short interval `t ∈ [0, 1/16]` already imply the one-point `C¹` matching hypothesis of
`edge_limit_of_matching_gen` (value **and derivative** of `ũ_N` at a point), using only the
perturbed Airy equation for `ũ_N`:

* `classicalPoint_eq`, `abs_edgeShiftCorr_le`: the classical centre `√(2N+1)` is the half-step
  centre `√(2N) + 1/(2√(2N))` up to `σ_N d_N` with `|d_N| ≤ N^{-2/3}`;
* `deriv_bound_of_two_values`: for `y'' = P y`, `z'' = R z` on a short interval, the derivative
  mismatch at the left end is controlled by the value mismatches at both ends;
* `matching_of_classical`, `edge_limit_of_classical`, `paper_edge_limit_of_classical`.
-/

open Real Set

noncomputable section

namespace MellinAveraging.Hermite

/-! ## The classical centring -/

/-- The classical edge point `√(2N+1) + σ_N t`. -/
def classicalPoint (N : ℕ) (t : ℝ) : ℝ := √(2 * (N : ℝ) + 1) + edgeScale N * t

/-- Offset between the classical centre and the half-step centre, in edge units. -/
def edgeShiftCorr (N : ℕ) : ℝ :=
  (√(2 * (N : ℝ) + 1) - √(2 * (N : ℝ))) / edgeScale N - edgeEps N / 2

theorem classicalPoint_eq {N : ℕ} (hN : 0 < N) (t : ℝ) :
    classicalPoint N t = edgePoint N (t + edgeEps N / 2 + edgeShiftCorr N) := by
  have hσ := edgeScale_pos hN
  rw [classicalPoint, edgePoint, edgeShiftCorr]
  field_simp
  ring

/-- `λ_N ψ_N(√(2N+1) + σ_N t) = ũ_N(t + d_N)`. -/
theorem edgeNorm_mul_hermiteFun_classicalPoint {N : ℕ} (hN : 0 < N) (t : ℝ) :
    edgeNorm N * hermiteFun N (classicalPoint N t) = edgeFunShift N (t + edgeShiftCorr N) := by
  rw [classicalPoint_eq hN, edgeFunShift, edgeFun]
  congr 3; ring

/-- `|d_N| ≤ ε_N²`. (In fact `d_N = -(√(2N+1) - √(2N))²/(2 N^{1/3}) = O(N^{-4/3})`.) -/
theorem abs_edgeShiftCorr_le {N : ℕ} (hN : 0 < N) : |edgeShiftCorr N| ≤ edgeEps N ^ 2 := by
  have ht := edgeT_pos hN
  have ht1 := one_le_edgeT hN
  set t := edgeT N with ht_def
  set a := √(2 * (N : ℝ) + 1) with ha_def
  set b := √(2 * (N : ℝ)) with hb_def
  have h6 : (N : ℝ) = t ^ 6 := (edgeT_pow_six N).symm
  have hb : b = √2 * t ^ 3 := sqrt_two_mul_eq N
  have ha2 : a ^ 2 = 2 * t ^ 6 + 1 := by
    rw [ha_def, Real.sq_sqrt (by positivity), h6]
  have hb2 : b ^ 2 = 2 * t ^ 6 := by
    rw [hb, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hb0 : 0 < b := by rw [hb]; positivity
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hd : edgeShiftCorr N = -(a - b) ^ 2 / (2 * t ^ 2) := by
    rw [edgeShiftCorr, edgeScale, edgeEps, ← ha_def, ← hb_def, ← ht_def]
    field_simp
    rw [hb] at hb2 ⊢
    linear_combination ha2 - t ^ 6 * sqrt_two_sq
  have hprod : (a - b) * b ≤ 1 := by nlinarith
  have hsq : (a - b) ^ 2 * b ^ 2 ≤ 1 := by
    have h0 : 0 ≤ (a - b) * b := mul_nonneg (by linarith) hb0.le
    nlinarith
  rw [hd, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity),
    div_le_iff₀ (by positivity), edgeEps]
  rw [hb2] at hsq
  have ht4 : 1 ≤ t ^ 4 := one_le_pow₀ ht1
  have : (a - b) ^ 2 ≤ 1 / (2 * t ^ 6) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have e1 : ((t ^ 2)⁻¹) ^ 2 * (2 * t ^ 2) = 2 / t ^ 2 := by field_simp
  have e2 : 1 / (2 * t ^ 6) ≤ 2 / t ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : t ^ 2 ≤ t ^ 6 := pow_le_pow_right₀ ht1 (by norm_num)
    nlinarith
  rw [e1]
  exact this.trans e2

/-! ## Derivative mismatch from two value mismatches -/

/-- For `y'' = P y`, `z'' = R z` on `[a, a+h]` with `|P| ≤ K`, `|P - R| ≤ η`, `|z| ≤ M` and
`K h e^{K h} ≤ 1/2`, the derivative mismatch at `a` is bounded by the value mismatches at `a`
and `a + h`. -/
theorem deriv_bound_of_two_values {y y' z z' P R : ℝ → ℝ} {a h K η M : ℝ}
    (hy : ∀ s, HasDerivAt y (y' s) s) (hy' : ∀ s, HasDerivAt y' (P s * y s) s)
    (hz : ∀ s, HasDerivAt z (z' s) s) (hz' : ∀ s, HasDerivAt z' (R s * z s) s)
    (hh : 0 < h) (hK : 1 ≤ K) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hP : ∀ s ∈ Icc a (a + h), |P s| ≤ K) (hPR : ∀ s ∈ Icc a (a + h), |P s - R s| ≤ η)
    (hzM : ∀ s ∈ Icc a (a + h), |z s| ≤ M) (hsmall : K * h * Real.exp (K * h) ≤ 1 / 2) :
    |y' a - z' a| ≤
      (2 / h + 1) * |y a - z a| + 2 / h * |y (a + h) - z (a + h)| + 3 * η * M * h := by
  set δ := max |y a - z a| |y' a - z' a| with hδ_def
  set G := (δ + η * M * h) * Real.exp (K * h) with hG_def
  have hE := Real.exp_pos (K * h)
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hηM : 0 ≤ η * M := mul_nonneg hη hM
  have hfw := ode_compare_forward hy hy' hz hz' (a := a) (b := a + h) hK hη hM hP hPR hzM
  have hG : ∀ t ∈ Icc a (a + h), max |y t - z t| |y' t - z' t| ≤ G := by
    intro t ht
    refine (hfw t ht).trans ?_
    apply mul_le_mul
    · have : t - a ≤ h := by linarith [ht.2]
      nlinarith
    · exact Real.exp_le_exp.2 (by nlinarith [ht.2])
    · exact (Real.exp_pos _).le
    · positivity
  -- bound on the second derivative of `e = y - z`
  have hB : ∀ t ∈ Icc a (a + h), ‖P t * y t - R t * z t‖ ≤ K * G + η * M := by
    intro t ht
    have e3 : P t * y t - R t * z t = P t * (y t - z t) + (P t - R t) * z t := by ring
    rw [Real.norm_eq_abs, e3]
    have h1 : |y t - z t| ≤ G := (le_max_left _ _).trans (hG t ht)
    calc |P t * (y t - z t) + (P t - R t) * z t|
        ≤ |P t| * |y t - z t| + |P t - R t| * |z t| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ K * G + η * M := add_le_add
          (mul_le_mul (hP t ht) h1 (abs_nonneg _) (by linarith))
          (mul_le_mul (hPR t ht) (hzM t ht) (abs_nonneg _) hη)
  -- `|e'(t) - e'(a)| ≤ (K G + η M) h`
  have he' : ∀ t ∈ Icc a (a + h), ‖(y' t - z' t) - (y' a - z' a)‖ ≤ (K * G + η * M) * h := by
    intro t ht
    have := (convex_Icc a (a + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => y' s - z' s) (fun s _ => ((hy' s).sub (hz' s)).hasDerivWithinAt) hB
      ⟨le_rfl, by linarith⟩ ht
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  -- Taylor remainder `g(t) = e(t) - e(a) - e'(a)(t-a)`
  set g : ℝ → ℝ := fun t => (y t - z t) - (y a - z a) - (y' a - z' a) * (t - a)
  have hg : ∀ t, HasDerivAt g ((y' t - z' t) - (y' a - z' a)) t := fun t => by
    have := (((hy t).sub (hz t)).sub_const (y a - z a)).sub
      (((hasDerivAt_id t).sub_const a).const_mul (y' a - z' a))
    exact this.congr_deriv (by simp)
  have hgmvt := (convex_Icc a (a + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hg t).hasDerivWithinAt) he' ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hga : g a = 0 := by simp [g]
  rw [hga, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, show a + h - a = h by ring,
    abs_of_pos hh] at hgmvt
  have hgb : g (a + h) = (y (a + h) - z (a + h)) - (y a - z a) - (y' a - z' a) * h := by
    simp only [g]; ring
  rw [hgb] at hgmvt
  -- main estimate
  have hmain : |y' a - z' a| * h ≤ |y (a + h) - z (a + h)| + |y a - z a| +
      (K * G + η * M) * h * h := by
    have e1 : (y' a - z' a) * h = (y (a + h) - z (a + h)) - (y a - z a) -
        ((y (a + h) - z (a + h)) - (y a - z a) - (y' a - z' a) * h) := by ring
    rw [← abs_of_pos hh, ← abs_mul, e1, abs_of_pos hh]
    calc |(y (a + h) - z (a + h)) - (y a - z a) -
          ((y (a + h) - z (a + h)) - (y a - z a) - (y' a - z' a) * h)|
        ≤ |(y (a + h) - z (a + h)) - (y a - z a)| +
            |(y (a + h) - z (a + h)) - (y a - z a) - (y' a - z' a) * h| := abs_sub _ _
      _ ≤ |y (a + h) - z (a + h)| + |y a - z a| + (K * G + η * M) * h * h := by
          linarith [abs_sub (y (a + h) - z (a + h)) (y a - z a)]
  have hδle : δ ≤ |y a - z a| + |y' a - z' a| :=
    max_le (by linarith [abs_nonneg (y' a - z' a)]) (by linarith [abs_nonneg (y a - z a)])
  have hKG : K * G * h * h ≤ h / 2 * (|y a - z a| + |y' a - z' a| + η * M * h) := by
    have : K * G * h * h = (K * h * Real.exp (K * h)) * (h * (δ + η * M * h)) := by
      simp only [hG_def]; ring
    rw [this]
    have h0 : 0 ≤ h * (δ + η * M * h) := by positivity
    calc (K * h * Real.exp (K * h)) * (h * (δ + η * M * h))
        ≤ 1 / 2 * (h * (δ + η * M * h)) := mul_le_mul_of_nonneg_right hsmall h0
      _ ≤ h / 2 * (|y a - z a| + |y' a - z' a| + η * M * h) := by nlinarith
  have hfinal : |y' a - z' a| * (h / 2) ≤
      |y (a + h) - z (a + h)| + |y a - z a| + h / 2 * |y a - z a| + 3 / 2 * (η * M * h) * h := by
    nlinarith
  have e2 : (2 / h + 1) * |y a - z a| + 2 / h * |y (a + h) - z (a + h)| + 3 * η * M * h =
      (|y (a + h) - z (a + h)| + |y a - z a| + h / 2 * |y a - z a| +
        3 / 2 * (η * M * h) * h) / (h / 2) := by
    field_simp; ring
  rw [e2, le_div_iff₀ (by positivity)]
  exact hfinal

/-! ## Classical Plancherel–Rotach implies the matching hypothesis -/

section AirySolution

variable {A A' : ℝ → ℝ}

theorem exp_five_sixteenths_le : Real.exp (5 / 16) ≤ 16 / 11 := by
  have h := Real.add_one_le_exp (-(5 / 16 : ℝ))
  have hm : Real.exp (-(5 / 16 : ℝ)) * Real.exp (5 / 16) = 1 := by
    rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (5 / 16 : ℝ)
  nlinarith

/-- **Classical values on `[0, 1/16]` ⇒ one-point `C¹` matching.** If
`|λ_N ψ_N(√(2N+1) + σ_N t) - A(t)| ≤ C N^{-2/3}` for `t ∈ [0, 1/16]` (the classical
Plancherel–Rotach statement, values only), then for each `N` there is `s₀ ∈ [-1, 1]` at which
`ũ_N`, `ũ_N'` match `A`, `A'` to `O(N^{-2/3})`. -/
theorem matching_of_classical (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) {C : ℝ}
    (hcl : ∀ N : ℕ, 0 < N → ∀ t ∈ Icc (0 : ℝ) (1 / 16),
      |edgeNorm N * hermiteFun N (classicalPoint N t) - A t| ≤ C * edgeEps N ^ 2) :
    ∃ C' : ℝ, ∀ N : ℕ, 0 < N → ∃ s₀ ∈ Icc (-1 : ℝ) 1,
      |edgeFunShift N s₀ - A s₀| ≤ C' * edgeEps N ^ 2 ∧
        |edgeFunShiftDeriv N s₀ - A' s₀| ≤ C' * edgeEps N ^ 2 := by
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hA s).continuousAt
  have hA'c : Continuous A' := continuous_iff_continuousAt.2 fun s => (hA' s).continuousAt
  obtain ⟨M₁, hM₁⟩ := exists_bound_Icc hAc 2
  obtain ⟨M₂, hM₂⟩ := exists_bound_Icc hA'c 2
  set M := max M₁ M₂
  have hM : ∀ s ∈ Icc (-2 : ℝ) 2, |A s| ≤ M ∧ |A' s| ≤ M := fun s hs =>
    ⟨(hM₁ s hs).trans (le_max_left _ _), (hM₂ s hs).trans (le_max_right _ _)⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩).1
  have hC : 0 ≤ C := by
    have h1 := hcl 1 one_pos 0 ⟨le_rfl, by norm_num⟩
    have he := edgeEps_pos (N := 1) one_pos
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) (by positivity)
  refine ⟨66 * (C + M), fun N hN => ?_⟩
  have hε := edgeEps_pos hN
  have hε1 := edgeEps_le_one hN
  have hε2 : edgeEps N ^ 2 ≤ 1 := by nlinarith
  set d := edgeShiftCorr N with hd_def
  have hd := abs_edgeShiftCorr_le hN
  rw [← hd_def] at hd
  have hd1 : |d| ≤ 1 := hd.trans hε2
  obtain ⟨hd1l, hd1r⟩ := abs_le.1 hd1
  -- value mismatches at `d` and `d + h`
  have hval : ∀ t ∈ Icc (0 : ℝ) (1 / 16),
      |edgeFunShift N (t + d) - A (t + d)| ≤ (C + M) * edgeEps N ^ 2 := by
    intro t ht
    have h1 := hcl N hN t ht
    rw [edgeNorm_mul_hermiteFun_classicalPoint hN] at h1
    have hmem1 : t + d ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmem2 : t ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : |A t - A (t + d)| ≤ M * |d| := by
      have := (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ => (hA s).hasDerivWithinAt)
        (fun s hs => by rw [Real.norm_eq_abs]; exact (hM s hs).2) hmem1 hmem2
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, show t - (t + d) = -d by ring, abs_neg] at this
    calc |edgeFunShift N (t + d) - A (t + d)|
        ≤ |edgeFunShift N (t + d) - A t| + |A t - A (t + d)| := abs_sub_le _ _ _
      _ ≤ C * edgeEps N ^ 2 + M * edgeEps N ^ 2 :=
          add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hd hM0))
      _ = (C + M) * edgeEps N ^ 2 := by ring
  have hv0 := hval 0 ⟨le_rfl, by norm_num⟩
  have hv1 := hval (1 / 16) ⟨by norm_num, le_rfl⟩
  rw [zero_add] at hv0
  rw [add_comm] at hv1
  -- derivative mismatch at `d`
  have hmemI : ∀ s ∈ Icc d (d + 1 / 16), s ∈ Icc (-2 : ℝ) 2 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hpert : ∀ s ∈ Icc d (d + 1 / 16), |edgePert N s| ≤ 9 / 4 * edgeEps N ^ 2 := by
    intro s hs
    have hsm := hmemI s hs
    have := abs_edgePert_le hN (T := 2) (abs_le.2 ⟨hsm.1, hsm.2⟩)
    linarith
  have hderiv := deriv_bound_of_two_values (hasDerivAt_edgeFunShift N)
    (hasDerivAt_edgeFunShiftDeriv hN) hA hA' (P := fun s => s + edgePert N s) (R := fun s => s)
    (a := d) (h := 1 / 16) (K := 5) (η := 9 / 4 * edgeEps N ^ 2) (M := M)
    (by norm_num) (by norm_num) (by positivity) hM0
    (fun s hs => by
      have hsm := hmemI s hs
      have hp := hpert s hs
      calc |s + edgePert N s| ≤ |s| + |edgePert N s| := abs_add_le _ _
        _ ≤ 2 + 9 / 4 := add_le_add (abs_le.2 ⟨hsm.1, hsm.2⟩) (hp.trans (by nlinarith))
        _ ≤ 5 := by norm_num)
    (fun s hs => by simpa using hpert s hs)
    (fun s hs => (hM s (hmemI s hs)).1)
    (by have := exp_five_sixteenths_le; norm_num; nlinarith)
  refine ⟨d, ⟨hd1l, hd1r⟩, ?_, ?_⟩
  · refine hv0.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · refine hderiv.trans ?_
    nlinarith

/-- **Hermite edge limit from the classical (values-only) Plancherel–Rotach statement on
`[0, 1/16]`**: conclusions of `edge_limit_of_matching_gen`. -/
theorem edge_limit_of_classical (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) {C : ℝ}
    (hcl : ∀ N : ℕ, 0 < N → ∀ t ∈ Icc (0 : ℝ) (1 / 16),
      |edgeNorm N * hermiteFun N (classicalPoint N t) - A t| ≤ C * edgeEps N ^ 2)
    {S : ℝ} (hS : 0 ≤ S) :
    ∃ C' : ℝ, ∀ N : ℕ, 0 < N →
      (∀ s ∈ Icc (-S) S, |edgeFunShift N s - A s| ≤ C' * edgeEps N ^ 2 ∧
        |edgeFunShiftDeriv N s - A' s| ≤ C' * edgeEps N ^ 2) ∧
      (∀ s ∈ Icc (-S) S, |edgeFun N s - A s| ≤ C' * edgeEps N) ∧
      (∀ ξ ∈ Icc (-S) S, ∀ η ∈ Icc (-S) S,
        |edgeKernel N ξ η - airyTypeKernel A A' ξ η| ≤ C' * edgeEps N ^ 2) := by
  obtain ⟨C₁, h₁⟩ := matching_of_classical hA hA' hcl
  exact edge_limit_of_matching_gen hA hA' h₁ hS

/-- Paper-variable version of `edge_limit_of_classical`. -/
theorem paper_edge_limit_of_classical (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) {C : ℝ}
    (hcl : ∀ N : ℕ, 0 < N → ∀ t ∈ Icc (0 : ℝ) (1 / 16),
      |edgeNorm N * hermiteFun N (classicalPoint N t) - A t| ≤ C * edgeEps N ^ 2)
    {S : ℝ} (hS : 0 ≤ S) :
    ∃ C' : ℝ, ∀ r : ℕ, 0 < r →
      (∀ x ∈ Icc (-S) S,
        |(r : ℝ) ^ (1 / 12 : ℝ) * gueHermiteFun r (paperEdgePoint r x) -
          A (x - (r : ℝ) ^ (-(1 / 3 : ℝ)) / 2)| ≤ C' * (r : ℝ) ^ (-(2 / 3 : ℝ))) ∧
      (∀ x ∈ Icc (-S) S,
        |(r : ℝ) ^ (1 / 12 : ℝ) * gueHermiteFun r (paperEdgePoint r x) - A x| ≤
          C' * (r : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      (∀ x ∈ Icc (-S) S, ∀ y ∈ Icc (-S) S,
        |(r : ℝ) ^ (-(1 / 6 : ℝ)) * gueKernel r (paperEdgePoint r x) (paperEdgePoint r y) -
          airyTypeKernel A A' x y| ≤ C' * (r : ℝ) ^ (-(2 / 3 : ℝ))) := by
  obtain ⟨C₁, h₁⟩ := matching_of_classical hA hA' hcl
  exact paper_edge_limit_of_matching hA hA' h₁ hS

end AirySolution

end MellinAveraging.Hermite

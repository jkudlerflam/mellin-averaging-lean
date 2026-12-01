import MellinAveraging.Hermite.Kernel

/-!
# Hermite functions at the soft edge

Edge scaling for the physicists' Hermite functions `ψ_N = hermiteFun N`:

  `x = √(2N) + σ_N s`,  `σ_N = 2^{-1/2} N^{-1/6}`,  `ε_N = N^{-1/3}`,
  `u_N(s) = 2^{-1/4} N^{1/12} ψ_N(√(2N) + σ_N s)`.

(The normalisation is `2^{-1/4} N^{1/12}`, not `2^{+1/4} N^{1/12}`: with it the rescaled
kernel `σ_N K_N` is exactly a Wronskian of `u_N`, see `sub_mul_edgeKernel`.)

Fully proved here:
* `hasDerivAt_edgeFunDeriv`: the exact rescaled oscillator equation
  `u_N'' = (s - ε_N/2 + ε_N² s²/4) u_N`;
* `hasDerivAt_edgeFunShiftDeriv`: for the half-step shifted function
  `ũ_N(s) = u_N(s + ε_N/2)` (centre `√(2N) + 1/(2√(2N))`), `ũ_N'' = (s + p_N(s)) ũ_N` with
  `p_N(s) = ε_N² (s + ε_N/2)² / 4 = O(N^{-2/3})` on compacts;
* `sub_mul_edgeKernel`, `edgeKernel_diag`: the exact rescaled Christoffel–Darboux identity
  `(ξ-η) σ_N K_N = u_N(ξ)u_N'(η) - u_N'(ξ)u_N(η) - (ε_N/2)(ξ-η) u_N(ξ)u_N(η)`;
* `ode_compare`: a Grönwall comparison for `y'' = P y` versus `z'' = R z`;
* `edgeFunShift_sub_le`: two-sided ODE comparison of `ũ_N` with any solution `A` of the Airy
  equation `A'' = s A`, controlled by the mismatch at one point;
* `edgeKernel_sub_le`: rescaled kernel minus the Airy-type kernel of `A`, bounded by the
  `C¹` distance of `ũ_N` from `A` plus `O(ε_N²)` (the `O(ε_N)` half-step terms cancel);
* `edge_limit_of_matching_gen` / `edge_limit_of_matching`: if `ũ_N` and `ũ_N'` match `A`, `A'`
  at one point (fixed, or `N`-dependent in a fixed interval) to `O(N^{-2/3})`, then on every
  compact: `ũ_N = A + O(N^{-2/3})` in `C¹`, `u_N = A + O(N^{-1/3})`, and
  `σ_N K_N = K_A + O(N^{-2/3})`.

The matching at one point (Plancherel–Rotach at the edge) is not proved here; it is the
hypothesis of `edge_limit_of_matching_gen`. `ClassicalMatching.lean` derives it from the
classical values-only statement on `t ∈ [0, 1/16]`.
-/

open Real Set Filter Topology

noncomputable section

namespace MellinAveraging.Hermite

/-! ## Edge scaling parameters -/

/-- `t_N = N^{1/6}`. -/
def edgeT (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 6 : ℝ)

/-- `σ_N = 2^{-1/2} N^{-1/6}`. -/
def edgeScale (N : ℕ) : ℝ := (√2 * edgeT N)⁻¹

/-- `ε_N = N^{-1/3}`. -/
def edgeEps (N : ℕ) : ℝ := (edgeT N ^ 2)⁻¹

/-- `λ_N = 2^{-1/4} N^{1/12}`. -/
def edgeNorm (N : ℕ) : ℝ := √(edgeT N / √2)

/-- Edge point `x = √(2N) + σ_N s`. -/
def edgePoint (N : ℕ) (s : ℝ) : ℝ := √(2 * N) + edgeScale N * s

theorem edgeT_nonneg (N : ℕ) : 0 ≤ edgeT N := Real.rpow_nonneg (Nat.cast_nonneg N) _

theorem edgeT_pos {N : ℕ} (hN : 0 < N) : 0 < edgeT N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem edgeT_pow_six (N : ℕ) : edgeT N ^ 6 = N := by
  unfold edgeT
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

theorem sqrt_two_mul_eq (N : ℕ) : √(2 * (N : ℝ)) = √2 * edgeT N ^ 3 := by
  rw [Real.sqrt_mul (by norm_num), ← edgeT_pow_six N,
    show edgeT N ^ 6 = (edgeT N ^ 3) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (edgeT_nonneg N) 3)]

theorem edgeScale_eq (N : ℕ) :
    edgeScale N = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
  rw [edgeScale, mul_inv, Real.rpow_neg (by norm_num), Real.rpow_neg (Nat.cast_nonneg N),
    Real.sqrt_eq_rpow, edgeT]

theorem edgeEps_eq (N : ℕ) : edgeEps N = (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  rw [edgeEps, edgeT, Real.rpow_neg (Nat.cast_nonneg N), ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

theorem edgeNorm_eq (N : ℕ) :
    edgeNorm N = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 12 : ℝ) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [edgeNorm, Real.sqrt_eq_rpow, Real.div_rpow (edgeT_nonneg N) (Real.sqrt_nonneg 2),
    edgeT, ← Real.rpow_mul (Nat.cast_nonneg N), Real.sqrt_eq_rpow,
    ← Real.rpow_mul h2, Real.rpow_neg h2, div_eq_mul_inv, mul_comm]
  norm_num

theorem edgeEps_pos {N : ℕ} (hN : 0 < N) : 0 < edgeEps N := by
  have := edgeT_pos hN; unfold edgeEps; positivity

theorem edgeScale_pos {N : ℕ} (hN : 0 < N) : 0 < edgeScale N := by
  have := edgeT_pos hN; unfold edgeScale; positivity

theorem one_le_edgeT {N : ℕ} (hN : 0 < N) : 1 ≤ edgeT N := by
  unfold edgeT
  exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

theorem edgeEps_le_one {N : ℕ} (hN : 0 < N) : edgeEps N ≤ 1 := by
  have := one_le_edgeT hN
  unfold edgeEps
  exact inv_le_one_of_one_le₀ (one_le_pow₀ this)

theorem sqrt_two_sq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem edgeNorm_sq (N : ℕ) : edgeNorm N ^ 2 = edgeT N / √2 :=
  Real.sq_sqrt (div_nonneg (edgeT_nonneg N) (Real.sqrt_nonneg 2))

/-- `λ_N² σ_N = 1/2`. -/
theorem edgeNorm_sq_mul_edgeScale {N : ℕ} (hN : 0 < N) :
    edgeNorm N ^ 2 * edgeScale N = 1 / 2 := by
  have ht := edgeT_pos hN
  rw [edgeNorm_sq, edgeScale]
  field_simp
  linear_combination (-1 : ℝ) * sqrt_two_sq

/-- `ε_N λ_N² = σ_N`. -/
theorem edgeEps_mul_edgeNorm_sq {N : ℕ} (hN : 0 < N) :
    edgeEps N * edgeNorm N ^ 2 = edgeScale N := by
  have ht := edgeT_pos hN
  rw [edgeNorm_sq, edgeScale, edgeEps]
  field_simp

/-- `σ_N² = ε_N / 2`. -/
theorem edgeScale_sq {N : ℕ} (hN : 0 < N) : edgeScale N ^ 2 = edgeEps N / 2 := by
  have ht := edgeT_pos hN
  rw [edgeScale, edgeEps]
  field_simp
  linear_combination (-1 : ℝ) * sqrt_two_sq

/-- The oscillator potential in edge variables:
`σ_N² ((√(2N) + σ_N s)² - 2N - 1) = s - ε_N/2 + ε_N² s²/4`. -/
theorem edgeScale_sq_mul_potential {N : ℕ} (hN : 0 < N) (s : ℝ) :
    edgeScale N ^ 2 * (edgePoint N s ^ 2 - 2 * N - 1) =
      s - edgeEps N / 2 + edgeEps N ^ 2 * s ^ 2 / 4 := by
  have ht := edgeT_pos hN
  have h6 := edgeT_pow_six N
  rw [edgePoint, sqrt_two_mul_eq, edgeScale, edgeEps, ← h6]
  field_simp
  linear_combination
    (4 * √2 ^ 2 * edgeT N ^ 2 + 8 * √2 ^ 2 * edgeT N ^ 8 - 8 * √2 ^ 2 * edgeT N ^ 4 * s
      - 2 * (√2 ^ 2 + 2) * s ^ 2) * sqrt_two_sq

/-! ## The rescaled Hermite function and its equation -/

/-- The rescaled Hermite function `u_N(s) = 2^{-1/4} N^{1/12} ψ_N(√(2N) + σ_N s)`. -/
def edgeFun (N : ℕ) (s : ℝ) : ℝ := edgeNorm N * hermiteFun N (edgePoint N s)

/-- Its derivative `u_N'(s) = λ_N σ_N ψ_N'(√(2N) + σ_N s)`. -/
def edgeFunDeriv (N : ℕ) (s : ℝ) : ℝ :=
  edgeNorm N * edgeScale N * hermiteFunDeriv N (edgePoint N s)

theorem hasDerivAt_edgePoint (N : ℕ) (s : ℝ) : HasDerivAt (edgePoint N) (edgeScale N) s := by
  have := ((hasDerivAt_id s).const_mul (edgeScale N)).const_add (√(2 * (N : ℝ)))
  rw [mul_one] at this
  exact this

theorem hasDerivAt_edgeFun (N : ℕ) (s : ℝ) : HasDerivAt (edgeFun N) (edgeFunDeriv N s) s := by
  have h := ((hasDerivAt_hermiteFun N (edgePoint N s)).comp s
    (hasDerivAt_edgePoint N s)).const_mul (edgeNorm N)
  refine h.congr_deriv ?_
  simp only [edgeFunDeriv]; ring

/-- **Rescaled oscillator equation**: `u_N'' = (s - ε_N/2 + ε_N² s²/4) u_N`. -/
theorem hasDerivAt_edgeFunDeriv {N : ℕ} (hN : 0 < N) (s : ℝ) :
    HasDerivAt (edgeFunDeriv N)
      ((s - edgeEps N / 2 + edgeEps N ^ 2 * s ^ 2 / 4) * edgeFun N s) s := by
  have h := ((hasDerivAt_hermiteFunDeriv N (edgePoint N s)).comp s
    (hasDerivAt_edgePoint N s)).const_mul (edgeNorm N * edgeScale N)
  refine h.congr_deriv ?_
  rw [← edgeScale_sq_mul_potential hN s]
  simp only [edgeFun]; ring

/-- The perturbation `p_N(s) = ε_N² (s + ε_N/2)² / 4` of the Airy equation for `ũ_N`. -/
def edgePert (N : ℕ) (s : ℝ) : ℝ := edgeEps N ^ 2 * (s + edgeEps N / 2) ^ 2 / 4

/-- Half-step shifted rescaled function `ũ_N(s) = u_N(s + ε_N/2)`, i.e. `ψ_N` centred at
`√(2N) + 1/(2√(2N))` (which is `√(2N+1)` up to `O(N^{-3/2})`). -/
def edgeFunShift (N : ℕ) (s : ℝ) : ℝ := edgeFun N (s + edgeEps N / 2)

def edgeFunShiftDeriv (N : ℕ) (s : ℝ) : ℝ := edgeFunDeriv N (s + edgeEps N / 2)

theorem hasDerivAt_edgeFunShift (N : ℕ) (s : ℝ) :
    HasDerivAt (edgeFunShift N) (edgeFunShiftDeriv N s) s := by
  have h := (hasDerivAt_edgeFun N (s + edgeEps N / 2)).comp s
    ((hasDerivAt_id s).add_const (edgeEps N / 2))
  refine h.congr_deriv ?_
  simp [edgeFunShiftDeriv]

/-- **Perturbed Airy equation**: `ũ_N'' = (s + p_N(s)) ũ_N`. -/
theorem hasDerivAt_edgeFunShiftDeriv {N : ℕ} (hN : 0 < N) (s : ℝ) :
    HasDerivAt (edgeFunShiftDeriv N) ((s + edgePert N s) * edgeFunShift N s) s := by
  have h := (hasDerivAt_edgeFunDeriv hN (s + edgeEps N / 2)).comp s
    ((hasDerivAt_id s).add_const (edgeEps N / 2))
  refine h.congr_deriv ?_
  simp only [edgePert, edgeFunShift, mul_one]
  ring

/-- `|p_N(s)| ≤ ε_N² (T + 1)² / 4` for `|s| ≤ T`. -/
theorem abs_edgePert_le {N : ℕ} (hN : 0 < N) {T s : ℝ} (hs : |s| ≤ T) :
    |edgePert N s| ≤ edgeEps N ^ 2 * (T + 1) ^ 2 / 4 := by
  have he := edgeEps_pos hN
  have he1 := edgeEps_le_one hN
  have hT : 0 ≤ T := (abs_nonneg s).trans hs
  rw [edgePert, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ edgeEps N ^ 2 * (s + edgeEps N / 2) ^ 2 / 4)]
  have h1 : |s + edgeEps N / 2| ≤ T + 1 := by
    calc |s + edgeEps N / 2| ≤ |s| + |edgeEps N / 2| := abs_add_le _ _
      _ ≤ T + 1 := by rw [abs_of_pos (by linarith : 0 < edgeEps N / 2)]; linarith
  have h2 : (s + edgeEps N / 2) ^ 2 ≤ (T + 1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (edgeEps N))
  linarith

/-! ## The rescaled kernel -/

/-- The rescaled Hermite kernel `σ_N K_N(√(2N) + σ_N ξ, √(2N) + σ_N η)`. -/
def edgeKernel (N : ℕ) (ξ η : ℝ) : ℝ :=
  edgeScale N * hermiteKernel N (edgePoint N ξ) (edgePoint N η)

/-- **Rescaled Christoffel–Darboux identity**:
`(ξ-η) σ_N K_N = u_N(ξ)u_N'(η) - u_N'(ξ)u_N(η) - (ε_N/2)(ξ-η) u_N(ξ) u_N(η)`. -/
theorem sub_mul_edgeKernel {N : ℕ} (hN : 0 < N) (ξ η : ℝ) :
    (ξ - η) * edgeKernel N ξ η =
      (edgeFun N ξ * edgeFunDeriv N η - edgeFunDeriv N ξ * edgeFun N η) -
        edgeEps N / 2 * (ξ - η) * edgeFun N ξ * edgeFun N η := by
  have h := sub_mul_hermiteKernel_eq_wronskian N (edgePoint N ξ) (edgePoint N η)
  have hxy : edgePoint N ξ - edgePoint N η = edgeScale N * (ξ - η) := by
    simp only [edgePoint]; ring
  rw [hxy] at h
  have h3 := edgeNorm_sq_mul_edgeScale hN
  have h5 := edgeEps_mul_edgeNorm_sq hN
  simp only [edgeKernel, edgeFun, edgeFunDeriv]
  linear_combination h
    - (hermiteFun N (edgePoint N ξ) * hermiteFunDeriv N (edgePoint N η)
        - hermiteFunDeriv N (edgePoint N ξ) * hermiteFun N (edgePoint N η)) * h3
    + ((ξ - η) * hermiteFun N (edgePoint N ξ) * hermiteFun N (edgePoint N η) / 2) * h5

/-- **Rescaled kernel on the diagonal**: `σ_N K_N(x,x) = u_N'(ξ)² - (ξ + ε_N² ξ²/4) u_N(ξ)²`. -/
theorem edgeKernel_diag {N : ℕ} (hN : 0 < N) (ξ : ℝ) :
    edgeKernel N ξ ξ =
      edgeFunDeriv N ξ ^ 2 - (ξ + edgeEps N ^ 2 * ξ ^ 2 / 4) * edgeFun N ξ ^ 2 := by
  rw [edgeKernel, hermiteKernel_diag]
  have hp := edgeScale_sq_mul_potential hN ξ
  have h3 := edgeNorm_sq_mul_edgeScale hN
  have hσ := edgeScale_sq hN
  simp only [edgeFun, edgeFunDeriv]
  set x := edgePoint N ξ
  linear_combination
    (-(edgeScale N) * hermiteFunDeriv N x ^ 2 +
        hermiteFun N x ^ 2 * edgeScale N * (x ^ 2 - 2 * N)) * h3
      - (hermiteFun N x ^ 2 * edgeNorm N ^ 2) * hσ
      - (hermiteFun N x ^ 2 * edgeNorm N ^ 2) * hp

/-- The Airy-type kernel of a function `f` with derivative `f'`:
`(f(ξ)f'(η) - f'(ξ)f(η))/(ξ-η)` off the diagonal and `f'(ξ)² - ξ f(ξ)²` on it.
For `f = Ai` this is the Airy kernel `K_Ai`. -/
def airyTypeKernel (f f' : ℝ → ℝ) (ξ η : ℝ) : ℝ :=
  if ξ = η then f' ξ ^ 2 - ξ * f ξ ^ 2 else (f ξ * f' η - f' ξ * f η) / (ξ - η)

/-! ## Grönwall comparison for `y'' = P y` versus `z'' = R z` -/

/-- `gronwallBound δ K ε x ≤ (δ + ε x) e^{K x}` for `K > 0`, `ε ≥ 0`. -/
theorem gronwallBound_le_simple {δ K ε x : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  have hE := Real.exp_pos (K * x)
  have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
    have h := Real.add_one_le_exp (-(K * x))
    have hm : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have h2 : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    nlinarith [mul_le_mul_of_nonneg_left h1 hε]
  nlinarith

/-- Forward comparison on `[a, b]` starting from the data at `a`. -/
theorem ode_compare_forward {y y' z z' P R : ℝ → ℝ} {a b K η M : ℝ}
    (hy : ∀ s, HasDerivAt y (y' s) s) (hy' : ∀ s, HasDerivAt y' (P s * y s) s)
    (hz : ∀ s, HasDerivAt z (z' s) s) (hz' : ∀ s, HasDerivAt z' (R s * z s) s)
    (hK : 1 ≤ K) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hP : ∀ s ∈ Icc a b, |P s| ≤ K) (hPR : ∀ s ∈ Icc a b, |P s - R s| ≤ η)
    (hzM : ∀ s ∈ Icc a b, |z s| ≤ M) :
    ∀ s ∈ Icc a b, max |y s - z s| |y' s - z' s| ≤
      (max |y a - z a| |y' a - z' a| + η * M * (s - a)) * Real.exp (K * (s - a)) := by
  set f : ℝ → ℝ × ℝ := fun s => (y s - z s, y' s - z' s) with hf
  set f' : ℝ → ℝ × ℝ := fun s => (y' s - z' s, P s * y s - R s * z s) with hf'
  have hderiv : ∀ s, HasDerivAt f (f' s) s := fun s =>
    ((hy s).sub (hz s)).prodMk ((hy' s).sub (hz' s))
  have hnorm : ∀ s, ‖f s‖ = max |y s - z s| |y' s - z' s| := fun s => by
    simp [f, Real.norm_eq_abs]
  have hbound : ∀ s ∈ Ico a b, ‖f' s‖ ≤ K * ‖f s‖ + η * M := by
    intro s hs
    have hs' : s ∈ Icc a b := Ico_subset_Icc_self hs
    rw [hnorm]
    simp only [f', Prod.norm_mk, Real.norm_eq_abs]
    have e1 : |y s - z s| ≤ max |y s - z s| |y' s - z' s| := le_max_left _ _
    have e2 : |y' s - z' s| ≤ max |y s - z s| |y' s - z' s| := le_max_right _ _
    have hm0 : 0 ≤ max |y s - z s| |y' s - z' s| := le_trans (abs_nonneg _) e1
    have hηM : 0 ≤ η * M := mul_nonneg hη hM
    apply max_le
    · nlinarith
    · have e3 : P s * y s - R s * z s = P s * (y s - z s) + (P s - R s) * z s := by ring
      rw [e3]
      calc |P s * (y s - z s) + (P s - R s) * z s|
          ≤ |P s| * |y s - z s| + |P s - R s| * |z s| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        _ ≤ K * max |y s - z s| |y' s - z' s| + η * M :=
            add_le_add (mul_le_mul (hP s hs') e1 (abs_nonneg _) (by linarith))
              (mul_le_mul (hPR s hs') (hzM s hs') (abs_nonneg _) hη)
  have hcont : ContinuousOn f (Icc a b) := fun s _ => (hderiv s).continuousAt.continuousWithinAt
  have hder : ∀ s ∈ Ico a b, HasDerivWithinAt f (f' s) (Ici s) s :=
    fun s _ => (hderiv s).hasDerivWithinAt
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder (le_of_eq (hnorm a)) hbound
  intro s hs
  rw [← hnorm]
  exact (hg s hs).trans
    (gronwallBound_le_simple (by linarith) (mul_nonneg hη hM))

/-- Backward comparison on `[a, b]` starting from the data at `b`. -/
theorem ode_compare_backward {y y' z z' P R : ℝ → ℝ} {a b K η M : ℝ}
    (hy : ∀ s, HasDerivAt y (y' s) s) (hy' : ∀ s, HasDerivAt y' (P s * y s) s)
    (hz : ∀ s, HasDerivAt z (z' s) s) (hz' : ∀ s, HasDerivAt z' (R s * z s) s)
    (hK : 1 ≤ K) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hP : ∀ s ∈ Icc a b, |P s| ≤ K) (hPR : ∀ s ∈ Icc a b, |P s - R s| ≤ η)
    (hzM : ∀ s ∈ Icc a b, |z s| ≤ M) :
    ∀ s ∈ Icc a b, max |y s - z s| |y' s - z' s| ≤
      (max |y b - z b| |y' b - z' b| + η * M * (b - s)) * Real.exp (K * (b - s)) := by
  have hY : ∀ t, HasDerivAt (fun t => y (-t)) (-y' (-t)) t := fun t => by
    have := (hy (-t)).comp t (hasDerivAt_neg t)
    exact this.congr_deriv (by ring)
  have hY' : ∀ t, HasDerivAt (fun t => -y' (-t)) (P (-t) * y (-t)) t := fun t => by
    have := ((hy' (-t)).comp t (hasDerivAt_neg t)).neg
    exact this.congr_deriv (by simp)
  have hZ : ∀ t, HasDerivAt (fun t => z (-t)) (-z' (-t)) t := fun t => by
    have := (hz (-t)).comp t (hasDerivAt_neg t)
    exact this.congr_deriv (by ring)
  have hZ' : ∀ t, HasDerivAt (fun t => -z' (-t)) (R (-t) * z (-t)) t := fun t => by
    have := ((hz' (-t)).comp t (hasDerivAt_neg t)).neg
    exact this.congr_deriv (by simp)
  have mem : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have key := ode_compare_forward hY hY' hZ hZ' (a := -b) (b := -a) hK hη hM
    (fun t ht => hP _ (mem t ht)) (fun t ht => hPR _ (mem t ht)) (fun t ht => hzM _ (mem t ht))
  intro s hs
  have := key (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simp only [neg_neg] at this
  have e1 : ∀ u v : ℝ, |-u - -v| = |u - v| := fun u v => by
    rw [show -u - -v = -(u - v) by ring, abs_neg]
  rw [e1, e1, show -s - -b = b - s by ring] at this
  exact this

/-- **Two-sided Grönwall comparison** on `[a, b]` from the data at an interior point `s₀`. -/
theorem ode_compare {y y' z z' P R : ℝ → ℝ} {a b s₀ K η M : ℝ}
    (hy : ∀ s, HasDerivAt y (y' s) s) (hy' : ∀ s, HasDerivAt y' (P s * y s) s)
    (hz : ∀ s, HasDerivAt z (z' s) s) (hz' : ∀ s, HasDerivAt z' (R s * z s) s)
    (hK : 1 ≤ K) (hη : 0 ≤ η) (hM : 0 ≤ M) (hs₀ : s₀ ∈ Icc a b)
    (hP : ∀ s ∈ Icc a b, |P s| ≤ K) (hPR : ∀ s ∈ Icc a b, |P s - R s| ≤ η)
    (hzM : ∀ s ∈ Icc a b, |z s| ≤ M) :
    ∀ s ∈ Icc a b, max |y s - z s| |y' s - z' s| ≤
      (max |y s₀ - z s₀| |y' s₀ - z' s₀| + η * M * (b - a)) * Real.exp (K * (b - a)) := by
  intro s hs
  have hδ : 0 ≤ max |y s₀ - z s₀| |y' s₀ - z' s₀| := le_trans (abs_nonneg _) (le_max_left _ _)
  have mono : ∀ d, 0 ≤ d → d ≤ b - a →
      (max |y s₀ - z s₀| |y' s₀ - z' s₀| + η * M * d) * Real.exp (K * d) ≤
        (max |y s₀ - z s₀| |y' s₀ - z' s₀| + η * M * (b - a)) * Real.exp (K * (b - a)) := by
    intro d hd hdb
    have hηM : 0 ≤ η * M := mul_nonneg hη hM
    apply mul_le_mul
    · nlinarith
    · exact Real.exp_le_exp.2 (by nlinarith)
    · positivity
    · nlinarith
  rcases le_total s₀ s with h | h
  · have := ode_compare_forward hy hy' hz hz' (a := s₀) (b := b) hK hη hM
      (fun t ht => hP t ⟨hs₀.1.trans ht.1, ht.2⟩) (fun t ht => hPR t ⟨hs₀.1.trans ht.1, ht.2⟩)
      (fun t ht => hzM t ⟨hs₀.1.trans ht.1, ht.2⟩) s ⟨h, hs.2⟩
    exact this.trans (mono _ (by linarith) (by linarith [hs₀.1, hs.2]))
  · have := ode_compare_backward hy hy' hz hz' (a := a) (b := s₀) hK hη hM
      (fun t ht => hP t ⟨ht.1, ht.2.trans hs₀.2⟩) (fun t ht => hPR t ⟨ht.1, ht.2.trans hs₀.2⟩)
      (fun t ht => hzM t ⟨ht.1, ht.2.trans hs₀.2⟩) s ⟨hs.1, h⟩
    exact this.trans (mono _ (by linarith) (by linarith [hs₀.2, hs.1]))

/-! ## Comparison of `ũ_N` with a solution of the Airy equation -/

section AirySolution

variable {A A' : ℝ → ℝ}

/-- **ODE comparison at the edge.** For any solution `A` of the Airy equation `A'' = s A`
(e.g. `Ai`), on `[-S, S]` the `C¹` distance between `ũ_N` and `A` is controlled by the mismatch
at a single point `s₀ ∈ [-S, S]` plus an explicit `O(ε_N²) = O(N^{-2/3})` term. -/
theorem edgeFunShift_sub_le (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) {N : ℕ} (hN : 0 < N) {S M s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (-S) S) (hM : ∀ s ∈ Icc (-S) S, |A s| ≤ M) :
    ∀ s ∈ Icc (-S) S,
      max |edgeFunShift N s - A s| |edgeFunShiftDeriv N s - A' s| ≤
        (max |edgeFunShift N s₀ - A s₀| |edgeFunShiftDeriv N s₀ - A' s₀| +
            edgeEps N ^ 2 * (S + 1) ^ 2 / 4 * M * (2 * S)) *
          Real.exp ((S + (S + 1) ^ 2 / 4 + 1) * (2 * S)) := by
  have hS : 0 ≤ S := by linarith [hs₀.1, hs₀.2]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM s₀ hs₀)
  have he := edgeEps_pos hN
  have he1 := edgeEps_le_one hN
  have habs : ∀ s ∈ Icc (-S) S, |s| ≤ S := fun s hs => abs_le.2 ⟨hs.1, hs.2⟩
  have key := ode_compare (hasDerivAt_edgeFunShift N) (hasDerivAt_edgeFunShiftDeriv hN) hA hA'
    (P := fun s => s + edgePert N s) (R := fun s => s) (a := -S) (b := S)
    (K := S + (S + 1) ^ 2 / 4 + 1) (η := edgeEps N ^ 2 * (S + 1) ^ 2 / 4) (M := M)
    (by nlinarith) (by positivity) hM0 hs₀
    (fun s hs => by
      have h1 := abs_edgePert_le hN (habs s hs)
      have h2 : edgeEps N ^ 2 * (S + 1) ^ 2 / 4 ≤ (S + 1) ^ 2 / 4 := by
        have : edgeEps N ^ 2 ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_right this (sq_nonneg (S + 1))
        linarith
      calc |s + edgePert N s| ≤ |s| + |edgePert N s| := abs_add_le _ _
        _ ≤ S + (S + 1) ^ 2 / 4 + 1 := by linarith [habs s hs])
    (fun s hs => by simpa using abs_edgePert_le hN (habs s hs)) hM
  intro s hs
  simpa [show S - -S = 2 * S by ring] using key s hs

/-- Continuous functions are bounded on `[-S, S]`. -/
theorem exists_bound_Icc {f : ℝ → ℝ} (hf : Continuous f) (S : ℝ) :
    ∃ M, ∀ s ∈ Icc (-S) S, |f s| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -S) (b := S)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨M, fun s hs => by simpa [Real.norm_eq_abs] using hM s hs⟩

/-- **Edge limit of `ψ_N` with rate, from matching at one (possibly `N`-dependent) point.**
If for every `N ≥ 1` there is a point `s₀ ∈ [-T, T]` where `ũ_N`, `ũ_N'` agree with `A`, `A'` up
to `C N^{-2/3}`, then on every `[-S, S]`, `ũ_N = A + O(N^{-2/3})` and `ũ_N' = A' + O(N^{-2/3})`
uniformly. -/
theorem edgeFunShift_rate_gen (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) {T C : ℝ}
    (hmatch : ∀ N : ℕ, 0 < N → ∃ s₀ ∈ Icc (-T) T,
      |edgeFunShift N s₀ - A s₀| ≤ C * edgeEps N ^ 2 ∧
        |edgeFunShiftDeriv N s₀ - A' s₀| ≤ C * edgeEps N ^ 2) (S : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ N : ℕ, 0 < N → ∀ s ∈ Icc (-S) S,
      |edgeFunShift N s - A s| ≤ C' * edgeEps N ^ 2 ∧
        |edgeFunShiftDeriv N s - A' s| ≤ C' * edgeEps N ^ 2 := by
  obtain ⟨s₁, hs₁, h₁⟩ := hmatch 1 one_pos
  have hT : 0 ≤ T := by linarith [hs₁.1, hs₁.2]
  set S' := max S T
  have hTS' : Icc (-T) T ⊆ Icc (-S') S' := Icc_subset_Icc (by linarith [le_max_right S T])
    (le_max_right _ _)
  have hSS' : Icc (-S) S ⊆ Icc (-S') S' := Icc_subset_Icc (by linarith [le_max_left S T])
    (le_max_left _ _)
  have hC : 0 ≤ C := by
    have he := edgeEps_pos (N := 1) one_pos
    have : 0 ≤ C * edgeEps 1 ^ 2 := (abs_nonneg _).trans h₁.1
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hA s).continuousAt
  obtain ⟨M, hM⟩ := exists_bound_Icc hAc S'
  have hS'0 : 0 ≤ S' := hT.trans (le_max_right _ _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by linarith, hS'0⟩)
  set E := Real.exp ((S' + (S' + 1) ^ 2 / 4 + 1) * (2 * S'))
  have hE : 0 < E := Real.exp_pos _
  refine ⟨(C + (S' + 1) ^ 2 / 4 * M * (2 * S')) * E,
    mul_nonneg (add_nonneg hC (mul_nonneg (mul_nonneg (by positivity) hM0) (by linarith))) hE.le,
    ?_⟩
  intro N hN s hs
  obtain ⟨s₀, hs₀, hm⟩ := hmatch N hN
  have key := edgeFunShift_sub_le hA hA' hN (hTS' hs₀) hM s (hSS' hs)
  have hδ : max |edgeFunShift N s₀ - A s₀| |edgeFunShiftDeriv N s₀ - A' s₀| ≤
      C * edgeEps N ^ 2 := max_le hm.1 hm.2
  have hbound : max |edgeFunShift N s - A s| |edgeFunShiftDeriv N s - A' s| ≤
      (C + (S' + 1) ^ 2 / 4 * M * (2 * S')) * E * edgeEps N ^ 2 := by
    refine key.trans ?_
    calc (max |edgeFunShift N s₀ - A s₀| |edgeFunShiftDeriv N s₀ - A' s₀| +
            edgeEps N ^ 2 * (S' + 1) ^ 2 / 4 * M * (2 * S')) * E
        ≤ (C * edgeEps N ^ 2 + edgeEps N ^ 2 * (S' + 1) ^ 2 / 4 * M * (2 * S')) * E :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le
      _ = (C + (S' + 1) ^ 2 / 4 * M * (2 * S')) * E * edgeEps N ^ 2 := by ring
  exact ⟨(le_max_left _ _).trans hbound, (le_max_right _ _).trans hbound⟩

/-- **Edge limit of `ψ_N` with rate, from matching at one fixed point.** -/
theorem edgeFunShift_rate (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) {s₀ C : ℝ}
    (hmatch : ∀ N : ℕ, 0 < N → |edgeFunShift N s₀ - A s₀| ≤ C * edgeEps N ^ 2 ∧
      |edgeFunShiftDeriv N s₀ - A' s₀| ≤ C * edgeEps N ^ 2) (S : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ N : ℕ, 0 < N → ∀ s ∈ Icc (-S) S,
      |edgeFunShift N s - A s| ≤ C' * edgeEps N ^ 2 ∧
        |edgeFunShiftDeriv N s - A' s| ≤ C' * edgeEps N ^ 2 :=
  edgeFunShift_rate_gen hA hA' (T := |s₀|)
    (fun N hN => ⟨s₀, ⟨neg_abs_le s₀, le_abs_self s₀⟩, hmatch N hN⟩) S

/-! ## Comparison of the kernels -/

/-- `|u v - u₀ v₀| ≤ (2M + e) e` when `|u - u₀|, |v - v₀| ≤ e` and `|u₀|, |v₀| ≤ M`. -/
theorem abs_mul_sub_mul_le {u v u₀ v₀ e M : ℝ} (hu : |u - u₀| ≤ e) (hv : |v - v₀| ≤ e)
    (hu₀ : |u₀| ≤ M) (hv₀ : |v₀| ≤ M) : |u * v - u₀ * v₀| ≤ (2 * M + e) * e := by
  have he : 0 ≤ e := (abs_nonneg _).trans hu
  have hM : 0 ≤ M := (abs_nonneg _).trans hu₀
  have hu' : |u| ≤ M + e := by
    calc |u| = |u₀ + (u - u₀)| := by ring_nf
      _ ≤ |u₀| + |u - u₀| := abs_add_le _ _
      _ ≤ M + e := add_le_add hu₀ hu
  have e1 : u * v - u₀ * v₀ = u * (v - v₀) + v₀ * (u - u₀) := by ring
  rw [e1]
  calc |u * (v - v₀) + v₀ * (u - u₀)| ≤ |u| * |v - v₀| + |v₀| * |u - u₀| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ (M + e) * e + M * e := add_le_add (mul_le_mul hu' hv (abs_nonneg _) (by linarith))
        (mul_le_mul hv₀ hu (abs_nonneg _) ((abs_nonneg _).trans hv₀))
    _ = (2 * M + e) * e := by ring

/-- Off-diagonal comparison of Wronskians of `y'' = (s + p) y` and `z'' = s z`:
`|W_y(a,b) - W_z(a,b)| ≤ B |b - a|`. -/
theorem abs_wronskian_sub_le {y y' z z' p : ℝ → ℝ} {T e η M : ℝ}
    (hy : ∀ s, HasDerivAt y (y' s) s) (hy' : ∀ s, HasDerivAt y' ((s + p s) * y s) s)
    (hz : ∀ s, HasDerivAt z (z' s) s) (hz' : ∀ s, HasDerivAt z' (s * z s) s)
    (he : ∀ s ∈ Icc (-T) T, |y s - z s| ≤ e ∧ |y' s - z' s| ≤ e)
    (hM : ∀ s ∈ Icc (-T) T, |z s| ≤ M ∧ |z' s| ≤ M)
    (hp : ∀ s ∈ Icc (-T) T, |p s| ≤ η) {a b : ℝ} (ha : a ∈ Icc (-T) T) (hb : b ∈ Icc (-T) T) :
    |(y a * y' b - y' a * y b) - (z a * z' b - z' a * z b)| ≤
      (T * (2 * M + e) * e + η * (M + e) ^ 2 + (2 * M + e) * e) * |b - a| := by
  set F : ℝ → ℝ := fun t => (y a * y' t - y' a * y t) - (z a * z' t - z' a * z t)
  set F' : ℝ → ℝ := fun t =>
    (y a * ((t + p t) * y t) - y' a * y' t) - (z a * (t * z t) - z' a * z' t)
  have hF : ∀ t, HasDerivAt F (F' t) t := fun t =>
    ((((hy' t).const_mul (y a)).sub ((hy t).const_mul (y' a))).sub
      (((hz' t).const_mul (z a)).sub ((hz t).const_mul (z' a))))
  have hT : 0 ≤ T := by linarith [ha.1, ha.2]
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he a ha).1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ha).1
  have hya : |y a| ≤ M + e := by
    calc |y a| = |z a + (y a - z a)| := by ring_nf
      _ ≤ |z a| + |y a - z a| := abs_add_le _ _
      _ ≤ M + e := add_le_add (hM a ha).1 (he a ha).1
  have hbound : ∀ t ∈ Icc (-T) T, ‖F' t‖ ≤ T * (2 * M + e) * e + η * (M + e) ^ 2 + (2 * M + e) * e := by
    intro t ht
    have hyt : |y t| ≤ M + e := by
      calc |y t| = |z t + (y t - z t)| := by ring_nf
        _ ≤ |z t| + |y t - z t| := abs_add_le _ _
        _ ≤ M + e := add_le_add (hM t ht).1 (he t ht).1
    have h1 := abs_mul_sub_mul_le (he a ha).1 (he t ht).1 (hM a ha).1 (hM t ht).1
    have h2 := abs_mul_sub_mul_le (he a ha).2 (he t ht).2 (hM a ha).2 (hM t ht).2
    have htT : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
    have e1 : F' t = t * (y a * y t - z a * z t) + p t * (y a * y t) -
        (y' a * y' t - z' a * z' t) := by simp only [F']; ring
    rw [Real.norm_eq_abs, e1]
    have hpy : |p t * (y a * y t)| ≤ η * (M + e) ^ 2 := by
      rw [abs_mul, abs_mul, sq]
      exact mul_le_mul (hp t ht) (mul_le_mul hya hyt (abs_nonneg _) (by linarith))
        (by positivity) ((abs_nonneg _).trans (hp t ht))
    have hty : |t * (y a * y t - z a * z t)| ≤ T * ((2 * M + e) * e) := by
      rw [abs_mul]; exact mul_le_mul htT h1 (abs_nonneg _) hT
    calc |t * (y a * y t - z a * z t) + p t * (y a * y t) - (y' a * y' t - z' a * z' t)|
        ≤ |t * (y a * y t - z a * z t)| + |p t * (y a * y t)| + |y' a * y' t - z' a * z' t| := by
          refine (abs_sub _ _).trans ?_
          linarith [abs_add_le (t * (y a * y t - z a * z t)) (p t * (y a * y t))]
      _ ≤ T * ((2 * M + e) * e) + η * (M + e) ^ 2 + (2 * M + e) * e := by linarith
      _ = T * (2 * M + e) * e + η * (M + e) ^ 2 + (2 * M + e) * e := by ring
  have hmvt := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hF t).hasDerivWithinAt) hbound ha hb
  have hFa : F a = 0 := by simp only [F]; ring
  rw [hFa, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt

/-- Diagonal comparison: `|(y'² - (a + p) y²) - (z'² - a z²)| ≤ B`. -/
theorem abs_diag_sub_le {y y' z z' p : ℝ → ℝ} {T e η M a : ℝ}
    (he : ∀ s ∈ Icc (-T) T, |y s - z s| ≤ e ∧ |y' s - z' s| ≤ e)
    (hM : ∀ s ∈ Icc (-T) T, |z s| ≤ M ∧ |z' s| ≤ M)
    (hp : ∀ s ∈ Icc (-T) T, |p s| ≤ η) (ha : a ∈ Icc (-T) T) :
    |(y' a ^ 2 - (a + p a) * y a ^ 2) - (z' a ^ 2 - a * z a ^ 2)| ≤
      T * (2 * M + e) * e + η * (M + e) ^ 2 + (2 * M + e) * e := by
  have hT : 0 ≤ T := by linarith [ha.1, ha.2]
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he a ha).1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ha).1
  have hya : |y a| ≤ M + e := by
    calc |y a| = |z a + (y a - z a)| := by ring_nf
      _ ≤ |z a| + |y a - z a| := abs_add_le _ _
      _ ≤ M + e := add_le_add (hM a ha).1 (he a ha).1
  have h1 := abs_mul_sub_mul_le (he a ha).1 (he a ha).1 (hM a ha).1 (hM a ha).1
  have h2 := abs_mul_sub_mul_le (he a ha).2 (he a ha).2 (hM a ha).2 (hM a ha).2
  have haT : |a| ≤ T := abs_le.2 ⟨ha.1, ha.2⟩
  have e1 : (y' a ^ 2 - (a + p a) * y a ^ 2) - (z' a ^ 2 - a * z a ^ 2) =
      (y' a * y' a - z' a * z' a) - a * (y a * y a - z a * z a) - p a * (y a * y a) := by ring
  rw [e1]
  have hpy : |p a * (y a * y a)| ≤ η * (M + e) ^ 2 := by
    rw [abs_mul, abs_mul, sq]
    exact mul_le_mul (hp a ha) (mul_le_mul hya hya (abs_nonneg _) (by linarith))
      (by positivity) ((abs_nonneg _).trans (hp a ha))
  have hay : |a * (y a * y a - z a * z a)| ≤ T * ((2 * M + e) * e) := by
    rw [abs_mul]; exact mul_le_mul haT h1 (abs_nonneg _) hT
  calc |(y' a * y' a - z' a * z' a) - a * (y a * y a - z a * z a) - p a * (y a * y a)|
      ≤ |y' a * y' a - z' a * z' a| + |a * (y a * y a - z a * z a)| + |p a * (y a * y a)| := by
        refine (abs_sub _ _).trans ?_
        linarith [abs_sub (y' a * y' a - z' a * z' a) (a * (y a * y a - z a * z a))]
    _ ≤ (2 * M + e) * e + T * ((2 * M + e) * e) + η * (M + e) ^ 2 := by linarith
    _ = T * (2 * M + e) * e + η * (M + e) ^ 2 + (2 * M + e) * e := by ring

/-- Along the diagonal direction the Airy-type kernel of an Airy solution satisfies
`d/dτ K_A(ξ-τ, η-τ) = A(ξ-τ) A(η-τ)`. -/
theorem hasDerivAt_airyTypeKernel_shift (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) (ξ η τ : ℝ) :
    HasDerivAt (fun τ => airyTypeKernel A A' (ξ - τ) (η - τ)) (A (ξ - τ) * A (η - τ)) τ := by
  have hlin : ∀ c : ℝ, HasDerivAt (fun τ : ℝ => c - τ) (-1) τ := fun c => by
    simpa using (hasDerivAt_id τ).const_sub c
  have hAc : ∀ c : ℝ, HasDerivAt (fun τ => A (c - τ)) (A' (c - τ) * (-1)) τ := fun c =>
    (hA (c - τ)).comp τ (hlin c)
  have hA'c : ∀ c : ℝ, HasDerivAt (fun τ => A' (c - τ)) ((c - τ) * A (c - τ) * (-1)) τ :=
    fun c => (hA' (c - τ)).comp τ (hlin c)
  by_cases hξη : ξ = η
  · subst hξη
    have hfun : (fun τ => airyTypeKernel A A' (ξ - τ) (ξ - τ)) =
        fun τ => A' (ξ - τ) * A' (ξ - τ) - (ξ - τ) * (A (ξ - τ) * A (ξ - τ)) := by
      funext τ; rw [airyTypeKernel, ite_eq_left rfl]; ring
    rw [hfun]
    have := ((hA'c ξ).mul (hA'c ξ)).sub ((hlin ξ).mul ((hAc ξ).mul (hAc ξ)))
    exact this.congr_deriv (by simp only [Pi.mul_apply]; ring)
  · have hne : ξ - η ≠ 0 := sub_ne_zero.2 hξη
    have hfun : (fun τ => airyTypeKernel A A' (ξ - τ) (η - τ)) =
        fun τ => (A (ξ - τ) * A' (η - τ) - A' (ξ - τ) * A (η - τ)) / (ξ - η) := by
      funext τ
      have h1 : ξ - τ ≠ η - τ := fun h => hξη (by linarith)
      simp only [airyTypeKernel, ite_eq_right h1]
      congr 1; ring
    rw [hfun]
    have := (((hAc ξ).mul (hA'c η)).sub ((hA'c ξ).mul (hAc η))).div_const (ξ - η)
    refine this.congr_deriv ?_
    field_simp
    ring

/-- **Half-step shift of the Airy-type kernel**:
`|K_A(ξ-h, η-h) - h A(ξ-h)A(η-h) - K_A(ξ,η)| ≤ 2 M² h²`. -/
theorem airyTypeKernel_shift_le (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) {T M h ξ η : ℝ}
    (hM : ∀ s ∈ Icc (-T) T, |A s| ≤ M ∧ |A' s| ≤ M) (hh : 0 ≤ h)
    (hξ : ∀ τ ∈ Icc 0 h, ξ - τ ∈ Icc (-T) T) (hη : ∀ τ ∈ Icc 0 h, η - τ ∈ Icc (-T) T) :
    |airyTypeKernel A A' (ξ - h) (η - h) - h * (A (ξ - h) * A (η - h)) -
        airyTypeKernel A A' ξ η| ≤ 2 * M ^ 2 * h ^ 2 := by
  have hlin : ∀ (c τ : ℝ), HasDerivAt (fun τ : ℝ => c - τ) (-1) τ := fun c τ => by
    simpa using (hasDerivAt_id τ).const_sub c
  set m : ℝ → ℝ := fun τ => A (ξ - τ) * A (η - τ)
  set m' : ℝ → ℝ := fun τ => A' (ξ - τ) * (-1) * A (η - τ) + A (ξ - τ) * (A' (η - τ) * (-1))
  have hm : ∀ τ, HasDerivAt m (m' τ) τ := fun τ =>
    ((hA (ξ - τ)).comp τ (hlin ξ τ)).mul ((hA (η - τ)).comp τ (hlin η τ))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (hξ 0 ⟨le_rfl, hh⟩)).1
  have hm'b : ∀ τ ∈ Icc 0 h, ‖m' τ‖ ≤ 2 * M ^ 2 := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := hM _ (hξ τ hτ)
    obtain ⟨h3, h4⟩ := hM _ (hη τ hτ)
    simp only [m', Real.norm_eq_abs]
    have e1 : A' (ξ - τ) * (-1) * A (η - τ) + A (ξ - τ) * (A' (η - τ) * (-1)) =
        -(A' (ξ - τ) * A (η - τ) + A (ξ - τ) * A' (η - τ)) := by ring
    rw [e1, abs_neg]
    calc |A' (ξ - τ) * A (η - τ) + A (ξ - τ) * A' (η - τ)|
        ≤ |A' (ξ - τ)| * |A (η - τ)| + |A (ξ - τ)| * |A' (η - τ)| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ M * M + M * M := add_le_add (mul_le_mul h2 h3 (abs_nonneg _) hM0)
          (mul_le_mul h1 h4 (abs_nonneg _) hM0)
      _ = 2 * M ^ 2 := by ring
  have hmvt1 : ∀ τ ∈ Icc 0 h, |m τ - m h| ≤ 2 * M ^ 2 * h := by
    intro τ hτ
    have := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hm t).hasDerivWithinAt) hm'b ⟨hh, le_rfl⟩ hτ
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1]
  set G : ℝ → ℝ := fun τ => airyTypeKernel A A' (ξ - τ) (η - τ) - τ * m h
  have hG : ∀ τ, HasDerivAt G (m τ - m h) τ := fun τ => by
    have := (hasDerivAt_airyTypeKernel_shift hA hA' ξ η τ).sub ((hasDerivAt_id τ).mul_const (m h))
    exact this.congr_deriv (by simp [m])
  have hmvt2 := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hG t).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs]; exact hmvt1 t ht) ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩
  simp only [G, sub_zero, zero_mul, Real.norm_eq_abs] at hmvt2
  rw [abs_of_nonneg hh] at hmvt2
  calc |airyTypeKernel A A' (ξ - h) (η - h) - h * (A (ξ - h) * A (η - h)) -
        airyTypeKernel A A' ξ η|
      = |airyTypeKernel A A' (ξ - h) (η - h) - h * m h - airyTypeKernel A A' ξ η| := rfl
    _ ≤ 2 * M ^ 2 * h * h := hmvt2
    _ = 2 * M ^ 2 * h ^ 2 := by ring

/-- **Kernel comparison at the edge.** If `ũ_N`, `ũ_N'` are within `e` of `A`, `A'` on
`[-(S+1), S+1]`, then on `[-S, S]²` the rescaled Hermite kernel is within
`(S+3)(2M+e)e + ε_N²((S+2)²(M+e)²/4 + M²/2)` of the Airy-type kernel `K_A`.
The `O(ε_N)` terms coming from the half-step shift cancel exactly. -/
theorem edgeKernel_sub_le (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) {N : ℕ} (hN : 0 < N) {S M e : ℝ} (hS : 0 ≤ S)
    (hM : ∀ s ∈ Icc (-(S + 1)) (S + 1), |A s| ≤ M ∧ |A' s| ≤ M)
    (he : ∀ s ∈ Icc (-(S + 1)) (S + 1),
      |edgeFunShift N s - A s| ≤ e ∧ |edgeFunShiftDeriv N s - A' s| ≤ e)
    {ξ η : ℝ} (hξ : ξ ∈ Icc (-S) S) (hη : η ∈ Icc (-S) S) :
    |edgeKernel N ξ η - airyTypeKernel A A' ξ η| ≤
      (S + 3) * (2 * M + e) * e + edgeEps N ^ 2 * ((S + 2) ^ 2 * (M + e) ^ 2 / 4 + M ^ 2 / 2) := by
  have hε := edgeEps_pos hN
  have hε1 := edgeEps_le_one hN
  set h := edgeEps N / 2 with hh_def
  have hh : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 / 2 := by linarith
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he 0 ⟨by linarith, by linarith⟩).1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by linarith, by linarith⟩).1
  have memT : ∀ x ∈ Icc (-S) S, ∀ τ ∈ Icc 0 h, x - τ ∈ Icc (-(S + 1)) (S + 1) :=
    fun x hx τ hτ => ⟨by linarith [hx.1, hτ.2], by linarith [hx.2, hτ.1]⟩
  have hξ' := memT ξ hξ h ⟨hh, le_rfl⟩
  have hη' := memT η hη h ⟨hh, le_rfl⟩
  have hp : ∀ s ∈ Icc (-(S + 1)) (S + 1), |edgePert N s| ≤ edgeEps N ^ 2 * (S + 2) ^ 2 / 4 :=
    fun s hs => by
      have := abs_edgePert_le hN (T := S + 1) (abs_le.2 ⟨hs.1, hs.2⟩)
      rwa [show S + 1 + 1 = S + 2 by ring] at this
  have hu : ∀ x, edgeFunShift N (x - h) = edgeFun N x := fun x => by
    simp only [edgeFunShift, hh_def, sub_add_cancel]
  have hu' : ∀ x, edgeFunShiftDeriv N (x - h) = edgeFunDeriv N x := fun x => by
    simp only [edgeFunShiftDeriv, hh_def, sub_add_cancel]
  set B := (S + 1) * (2 * M + e) * e + edgeEps N ^ 2 * (S + 2) ^ 2 / 4 * (M + e) ^ 2 +
    (2 * M + e) * e with hB
  -- Step A: the Wronskian part.
  have stepA : |(edgeKernel N ξ η + h * (edgeFun N ξ * edgeFun N η)) -
      airyTypeKernel A A' (ξ - h) (η - h)| ≤ B := by
    by_cases hξη : ξ = η
    · subst hξη
      have hd := abs_diag_sub_le (y := edgeFunShift N) (y' := edgeFunShiftDeriv N) (z := A)
        (z' := A') (p := edgePert N) he hM hp hξ'
      rw [hu, hu'] at hd
      rw [edgeKernel_diag hN, airyTypeKernel, ite_eq_left rfl]
      have e1 : edgeFunDeriv N ξ ^ 2 - (ξ + edgeEps N ^ 2 * ξ ^ 2 / 4) * edgeFun N ξ ^ 2 +
          h * (edgeFun N ξ * edgeFun N ξ) =
          edgeFunDeriv N ξ ^ 2 - (ξ - h + edgePert N (ξ - h)) * edgeFun N ξ ^ 2 := by
        simp only [edgePert, hh_def]; ring
      rw [e1]
      exact hd
    · have hne : ξ - η ≠ 0 := sub_ne_zero.2 hξη
      have hw := abs_wronskian_sub_le (y := edgeFunShift N) (y' := edgeFunShiftDeriv N)
        (z := A) (z' := A') (p := edgePert N) (hasDerivAt_edgeFunShift N)
        (hasDerivAt_edgeFunShiftDeriv hN) hA hA' he hM hp hξ' hη'
      rw [hu, hu, hu', hu', show η - h - (ξ - h) = -(ξ - η) by ring, abs_neg] at hw
      have hK : edgeKernel N ξ η + h * (edgeFun N ξ * edgeFun N η) =
          (edgeFun N ξ * edgeFunDeriv N η - edgeFunDeriv N ξ * edgeFun N η) / (ξ - η) := by
        rw [eq_div_iff hne]
        have := sub_mul_edgeKernel hN ξ η
        simp only [hh_def]
        linear_combination this
      have h1 : ξ - h ≠ η - h := fun h' => hξη (by linarith)
      rw [hK, airyTypeKernel, ite_eq_right h1, show ξ - h - (η - h) = ξ - η by ring, ← sub_div,
        abs_div, div_le_iff₀ (abs_pos.2 hne)]
      exact hw
  -- Step B: the shift.
  have stepB := airyTypeKernel_shift_le hA hA' hM hh (memT ξ hξ) (memT η hη)
  -- Step C: the product term.
  have stepC : |h * (edgeFun N ξ * edgeFun N η) - h * (A (ξ - h) * A (η - h))| ≤
      h * ((2 * M + e) * e) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hh]
    refine mul_le_mul_of_nonneg_left ?_ hh
    rw [← hu ξ, ← hu η]
    exact abs_mul_sub_mul_le (he _ hξ').1 (he _ hη').1 (hM _ hξ').1 (hM _ hη').1
  have total : |edgeKernel N ξ η - airyTypeKernel A A' ξ η| ≤
      B + 2 * M ^ 2 * h ^ 2 + h * ((2 * M + e) * e) := by
    have e1 : edgeKernel N ξ η - airyTypeKernel A A' ξ η =
        ((edgeKernel N ξ η + h * (edgeFun N ξ * edgeFun N η)) -
          airyTypeKernel A A' (ξ - h) (η - h)) +
        (airyTypeKernel A A' (ξ - h) (η - h) - h * (A (ξ - h) * A (η - h)) -
          airyTypeKernel A A' ξ η) -
        (h * (edgeFun N ξ * edgeFun N η) - h * (A (ξ - h) * A (η - h))) := by ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    linarith [abs_add_le ((edgeKernel N ξ η + h * (edgeFun N ξ * edgeFun N η)) -
          airyTypeKernel A A' (ξ - h) (η - h))
        (airyTypeKernel A A' (ξ - h) (η - h) - h * (A (ξ - h) * A (η - h)) -
          airyTypeKernel A A' ξ η)]
  refine total.trans ?_
  have hq : 0 ≤ (2 * M + e) * e := by positivity
  have h2 : h * ((2 * M + e) * e) ≤ (2 * M + e) * e := by nlinarith
  have h3 : 2 * M ^ 2 * h ^ 2 = edgeEps N ^ 2 * (M ^ 2 / 2) := by simp only [hh_def]; ring
  rw [hB, h3]
  nlinarith

/-- **Edge limit from one-point matching.** Suppose `A'' = s A` and, for each `N ≥ 1`, the
half-step-shifted rescaled Hermite function matches `A` at some point `s₀ = s₀(N) ∈ [-T, T]` to
order `N^{-2/3}`: `|ũ_N(s₀) - A(s₀)|, |ũ_N'(s₀) - A'(s₀)| ≤ C ε_N²`. Then for every `S ≥ 0` there is `C'` with,
for all `N ≥ 1`,
* `|ũ_N - A|, |ũ_N' - A'| ≤ C' N^{-2/3}` on `[-S, S]`;
* `|u_N - A| ≤ C' N^{-1/3}` on `[-S, S]` (centring at `√(2N)` costs a half step `ε_N/2`);
* `|σ_N K_N(√(2N)+σ_N ξ, √(2N)+σ_N η) - K_A(ξ, η)| ≤ C' N^{-2/3}` on `[-S, S]²`.
Here `ε_N = N^{-1/3}` (`edgeEps_eq`). -/
theorem edge_limit_of_matching_gen (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) {T C : ℝ}
    (hmatch : ∀ N : ℕ, 0 < N → ∃ s₀ ∈ Icc (-T) T,
      |edgeFunShift N s₀ - A s₀| ≤ C * edgeEps N ^ 2 ∧
        |edgeFunShiftDeriv N s₀ - A' s₀| ≤ C * edgeEps N ^ 2) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C' : ℝ, ∀ N : ℕ, 0 < N →
      (∀ s ∈ Icc (-S) S, |edgeFunShift N s - A s| ≤ C' * edgeEps N ^ 2 ∧
        |edgeFunShiftDeriv N s - A' s| ≤ C' * edgeEps N ^ 2) ∧
      (∀ s ∈ Icc (-S) S, |edgeFun N s - A s| ≤ C' * edgeEps N) ∧
      (∀ ξ ∈ Icc (-S) S, ∀ η ∈ Icc (-S) S,
        |edgeKernel N ξ η - airyTypeKernel A A' ξ η| ≤ C' * edgeEps N ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := edgeFunShift_rate_gen hA hA' hmatch (S + 1)
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hA s).continuousAt
  have hA'c : Continuous A' := continuous_iff_continuousAt.2 fun s => (hA' s).continuousAt
  obtain ⟨M₁, hM₁⟩ := exists_bound_Icc hAc (S + 1)
  obtain ⟨M₂, hM₂⟩ := exists_bound_Icc hA'c (S + 1)
  set M := max M₁ M₂
  have hM : ∀ s ∈ Icc (-(S + 1)) (S + 1), |A s| ≤ M ∧ |A' s| ≤ M := fun s hs =>
    ⟨(hM₁ s hs).trans (le_max_left _ _), (hM₂ s hs).trans (le_max_right _ _)⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by linarith, by linarith⟩).1
  set Ck := (S + 3) * (2 * M + C₁) * C₁ + ((S + 2) ^ 2 * (M + C₁) ^ 2 / 4 + M ^ 2 / 2)
  set C' := max (C₁ + M) Ck
  have hC'1 : C₁ ≤ C' := (le_add_of_nonneg_right hM0).trans (le_max_left _ _)
  have hC'2 : C₁ + M ≤ C' := le_max_left _ _
  have hC'3 : Ck ≤ C' := le_max_right _ _
  refine ⟨C', fun N hN => ⟨?_, ?_, ?_⟩⟩
  · intro s hs
    have h := h₁ N hN s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hC'1 (sq_nonneg _)),
      h.2.trans (mul_le_mul_of_nonneg_right hC'1 (sq_nonneg _))⟩
  · intro s hs
    have hε := edgeEps_pos hN
    have hε1 := edgeEps_le_one hN
    have hmem : s - edgeEps N / 2 ∈ Icc (-(S + 1)) (S + 1) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsmem : s ∈ Icc (-(S + 1)) (S + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := (h₁ N hN _ hmem).1
    rw [show edgeFunShift N (s - edgeEps N / 2) = edgeFun N s by
      simp only [edgeFunShift, sub_add_cancel]] at h1
    have h2 : |A (s - edgeEps N / 2) - A s| ≤ M * (edgeEps N / 2) := by
      have := (convex_Icc (-(S + 1)) (S + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ => (hA t).hasDerivWithinAt)
        (fun t ht => by rw [Real.norm_eq_abs]; exact (hM t ht).2) hsmem hmem
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show s - edgeEps N / 2 - s = -(edgeEps N / 2) by ring,
        abs_neg, abs_of_pos (show (0 : ℝ) < edgeEps N / 2 by linarith)] at this
      exact this
    have hεε : edgeEps N ^ 2 ≤ edgeEps N := by nlinarith
    calc |edgeFun N s - A s|
        ≤ |edgeFun N s - A (s - edgeEps N / 2)| + |A (s - edgeEps N / 2) - A s| :=
          abs_sub_le _ _ _
      _ ≤ C₁ * edgeEps N ^ 2 + M * (edgeEps N / 2) := add_le_add h1 h2
      _ ≤ (C₁ + M) * edgeEps N := by nlinarith [mul_le_mul_of_nonneg_left hεε hC₁]
      _ ≤ C' * edgeEps N := mul_le_mul_of_nonneg_right hC'2 hε.le
  · intro ξ hξ η hη
    have hε := edgeEps_pos hN
    have hε1 := edgeEps_le_one hN
    have hε2 : edgeEps N ^ 2 ≤ 1 := by nlinarith
    set e := C₁ * edgeEps N ^ 2 with he_def
    have he0 : 0 ≤ e := by positivity
    have hele : e ≤ C₁ := by nlinarith
    have hk := edgeKernel_sub_le hA hA' hN hS hM (e := e) (h₁ N hN) hξ hη
    refine hk.trans ?_
    have t1 : (S + 3) * (2 * M + e) * e ≤ (S + 3) * (2 * M + C₁) * C₁ * edgeEps N ^ 2 := by
      rw [he_def]
      have : (S + 3) * (2 * M + C₁ * edgeEps N ^ 2) ≤ (S + 3) * (2 * M + C₁) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h0 : 0 ≤ C₁ * edgeEps N ^ 2 := he0
      nlinarith [mul_le_mul_of_nonneg_right this h0]
    have t2 : (M + e) ^ 2 ≤ (M + C₁) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have t3 : edgeEps N ^ 2 * ((S + 2) ^ 2 * (M + e) ^ 2 / 4 + M ^ 2 / 2) ≤
        edgeEps N ^ 2 * ((S + 2) ^ 2 * (M + C₁) ^ 2 / 4 + M ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have := mul_le_mul_of_nonneg_left t2 (sq_nonneg (S + 2))
      linarith
    calc (S + 3) * (2 * M + e) * e + edgeEps N ^ 2 * ((S + 2) ^ 2 * (M + e) ^ 2 / 4 + M ^ 2 / 2)
        ≤ Ck * edgeEps N ^ 2 := by simp only [Ck]; nlinarith
      _ ≤ C' * edgeEps N ^ 2 := mul_le_mul_of_nonneg_right hC'3 (sq_nonneg _)

theorem edge_limit_of_matching (hA : ∀ s, HasDerivAt A (A' s) s)
    (hA' : ∀ s, HasDerivAt A' (s * A s) s) {s₀ C : ℝ}
    (hmatch : ∀ N : ℕ, 0 < N → |edgeFunShift N s₀ - A s₀| ≤ C * edgeEps N ^ 2 ∧
      |edgeFunShiftDeriv N s₀ - A' s₀| ≤ C * edgeEps N ^ 2) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C' : ℝ, ∀ N : ℕ, 0 < N →
      (∀ s ∈ Icc (-S) S, |edgeFunShift N s - A s| ≤ C' * edgeEps N ^ 2 ∧
        |edgeFunShiftDeriv N s - A' s| ≤ C' * edgeEps N ^ 2) ∧
      (∀ s ∈ Icc (-S) S, |edgeFun N s - A s| ≤ C' * edgeEps N) ∧
      (∀ ξ ∈ Icc (-S) S, ∀ η ∈ Icc (-S) S,
        |edgeKernel N ξ η - airyTypeKernel A A' ξ η| ≤ C' * edgeEps N ^ 2) :=
  edge_limit_of_matching_gen hA hA' (T := |s₀|)
    (fun N hN => ⟨s₀, ⟨neg_abs_le s₀, le_abs_self s₀⟩, hmatch N hN⟩) hS

end AirySolution

/-- `ε_N² = N^{-2/3}`. -/
theorem edgeEps_sq_eq (N : ℕ) : edgeEps N ^ 2 = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
  rw [edgeEps_eq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

end MellinAveraging.Hermite

import MellinAveraging.Hermite.Functions

/-!
# The Hermite kernel

`K_N(x,y) = Σ_{n<N} ψ_n(x) ψ_n(y)` for the orthonormal (physicists') Hermite functions
`ψ_n = hermiteFun n` of `MellinAveraging/Hermite/Functions.lean`.

Main results:
* `sub_mul_hermiteKernel`, `hermiteKernel_eq_christoffelDarboux`: Christoffel–Darboux,
  `K_N(x,y) = √(N/2) (ψ_N(x)ψ_{N-1}(y) - ψ_{N-1}(x)ψ_N(y)) / (x - y)`;
* `sub_mul_hermiteKernel_eq_wronskian`: the same kernel written through `ψ_N` and `ψ_N'` only,
  `(x-y) K_N(x,y) = ½(ψ_N(x)ψ_N'(y) - ψ_N'(x)ψ_N(y)) - ½(x-y) ψ_N(x)ψ_N(y)`;
* `hermiteKernel_diag`: `K_N(x,x) = ½(ψ_N'(x)² - (x² - 2N) ψ_N(x)²)`;
* `integral_hermiteKernel_mul`: reproducing property `∫ K_N(x,z) K_N(z,y) dz = K_N(x,y)`;
* `integral_hermiteKernel_diag`: `∫ K_N(x,x) dx = N`.
-/

open Real MeasureTheory Finset

noncomputable section

namespace MellinAveraging.Hermite

/-- The Hermite kernel `K_N(x,y) = Σ_{n<N} ψ_n(x) ψ_n(y)`. -/
def hermiteKernel (N : ℕ) (x y : ℝ) : ℝ := ∑ n ∈ range N, hermiteFun n x * hermiteFun n y

theorem hermiteKernel_symm (N : ℕ) (x y : ℝ) : hermiteKernel N x y = hermiteKernel N y x := by
  unfold hermiteKernel
  exact sum_congr rfl fun n _ => mul_comm _ _

theorem hermiteKernel_succ (N : ℕ) (x y : ℝ) :
    hermiteKernel (N + 1) x y = hermiteKernel N x y + hermiteFun N x * hermiteFun N y := by
  simp [hermiteKernel, sum_range_succ]

theorem hermiteKernel_diag_nonneg (N : ℕ) (x : ℝ) : 0 ≤ hermiteKernel N x x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

/-- **Christoffel–Darboux** (multiplied out):
`(x - y) K_N(x,y) = √(N/2) (ψ_N(x)ψ_{N-1}(y) - ψ_{N-1}(x)ψ_N(y))`. -/
theorem sub_mul_hermiteKernel (N : ℕ) (x y : ℝ) :
    (x - y) * hermiteKernel N x y =
      √((N : ℝ) / 2) *
        (hermiteFun N x * hermiteFun (N - 1) y - hermiteFun (N - 1) x * hermiteFun N y) := by
  induction N with
  | zero => simp [hermiteKernel]
  | succ N ih =>
    rw [hermiteKernel_succ, mul_add, ih]
    have rx := hermiteFun_three_term N x
    have ry := hermiteFun_three_term N y
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination (hermiteFun N y) * rx - (hermiteFun N x) * ry

/-- **Christoffel–Darboux formula** for `x ≠ y`. -/
theorem hermiteKernel_eq_christoffelDarboux (N : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    hermiteKernel N x y =
      √((N : ℝ) / 2) *
        (hermiteFun N x * hermiteFun (N - 1) y - hermiteFun (N - 1) x * hermiteFun N y) /
          (x - y) := by
  rw [eq_div_iff (sub_ne_zero.2 hxy), mul_comm]
  exact sub_mul_hermiteKernel N x y

/-- Christoffel–Darboux through `ψ_N` and `ψ_N'` only:
`(x-y) K_N(x,y) = ½(ψ_N(x)ψ_N'(y) - ψ_N'(x)ψ_N(y)) - ½ (x-y) ψ_N(x)ψ_N(y)`. -/
theorem sub_mul_hermiteKernel_eq_wronskian (N : ℕ) (x y : ℝ) :
    (x - y) * hermiteKernel N x y =
      (hermiteFun N x * hermiteFunDeriv N y - hermiteFunDeriv N x * hermiteFun N y) / 2 -
        (x - y) * hermiteFun N x * hermiteFun N y / 2 := by
  rw [sub_mul_hermiteKernel, sqrt_div_two, hermiteFunDeriv, hermiteFunDeriv]
  ring

/-- **Diagonal of the kernel**: `K_N(x,x) = ½ (ψ_N'(x)² - (x² - 2N) ψ_N(x)²)`. -/
theorem hermiteKernel_diag (N : ℕ) (x : ℝ) :
    hermiteKernel N x x =
      (hermiteFunDeriv N x ^ 2 - (x ^ 2 - 2 * N) * hermiteFun N x ^ 2) / 2 := by
  induction N with
  | zero => simp [hermiteKernel, hermiteFunDeriv]; ring
  | succ N ih =>
    rw [hermiteKernel_succ, ih, hermiteFunDeriv_eq_raise N x, hermiteFunDeriv]
    simp only [Nat.add_sub_cancel]
    push_cast
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs : √((N : ℝ) + 1) * √((N : ℝ) + 1) = (N : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    linear_combination
      ((hermiteFun (N + 1) x ^ 2 - hermiteFun N x ^ 2) / 2 *
          (√((N : ℝ) + 1) * √((N : ℝ) + 1))) * h2 +
        (hermiteFun (N + 1) x ^ 2 - hermiteFun N x ^ 2) * hs

/-- **Reproducing property**: `∫ K_N(x,z) K_N(z,y) dz = K_N(x,y)`. -/
theorem integral_hermiteKernel_mul (N : ℕ) (x y : ℝ) :
    ∫ z, hermiteKernel N x z * hermiteKernel N z y = hermiteKernel N x y := by
  have e : (fun z => hermiteKernel N x z * hermiteKernel N z y) = fun z =>
      ∑ m ∈ range N, ∑ n ∈ range N,
        (hermiteFun m x * hermiteFun n y) * (hermiteFun m z * hermiteFun n z) := by
    funext z
    rw [hermiteKernel, hermiteKernel, sum_mul_sum]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
  rw [e, integral_finsetSum]
  · have inner : ∀ m ∈ range N,
        ∫ z, ∑ n ∈ range N, (hermiteFun m x * hermiteFun n y) *
          (hermiteFun m z * hermiteFun n z) = hermiteFun m x * hermiteFun m y := by
      intro m hm
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, integral_hermiteFun_mul, mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq]
        simp [hm]
      · intro n _
        exact (integrable_hermiteFun_mul m n).const_mul _
    rw [sum_congr rfl inner, hermiteKernel]
  · intro m _
    exact integrable_finsetSum _ fun n _ => (integrable_hermiteFun_mul m n).const_mul _

/-- `∫ K_N(x,z)² dz = K_N(x,x)`. -/
theorem integral_hermiteKernel_sq (N : ℕ) (x : ℝ) :
    ∫ z, hermiteKernel N x z ^ 2 = hermiteKernel N x x := by
  rw [← integral_hermiteKernel_mul N x x]
  congr 1; funext z
  rw [sq, hermiteKernel_symm N z x]

/-- **Trace**: `∫ K_N(x,x) dx = N`. -/
theorem integral_hermiteKernel_diag (N : ℕ) : ∫ x, hermiteKernel N x x = N := by
  unfold hermiteKernel
  rw [integral_finsetSum]
  · simp_rw [integral_hermiteFun_mul, ite_true]
    simp
  · intro n _
    exact integrable_hermiteFun_mul n n

theorem integrable_hermiteKernel_diag (N : ℕ) : Integrable (fun x => hermiteKernel N x x) := by
  unfold hermiteKernel
  exact integrable_finsetSum _ fun n _ => integrable_hermiteFun_mul n n

end MellinAveraging.Hermite

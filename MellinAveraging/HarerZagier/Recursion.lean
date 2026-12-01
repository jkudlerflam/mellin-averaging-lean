import MellinAveraging.Hermite.Conventions

/-!
# The Harer–Zagier recursion for GUE moments

Paper normalisation: `⟨G_ii²⟩ = ⟨|G_ij|²⟩ = 1`, one-point function `K_L(X,X)` with
`K_L = MellinAveraging.Hermite.gueKernel L` (same formula as `MellinAveraging.GUE.gueKernel`; `= Σ_{j<L} φ_j(X)²`, `φ_j = He_j e^{-X²/4}/((2π)^{1/4}√j!)`).
The `2k`-th moment of the one-point function is

  `T_L(k) = ∫ X^{2k} K_L(X,X) dX`         (`gueMoment L k`),

which equals `E Tr G_L^{2k}` (see `TraceIdentity.lean`).

Main results:
* `diagDeriv3`: the diagonal `ρ(x) = K^ψ_N(x,x)` of the physicists' Hermite kernel satisfies
  the third-order equation `ρ''' = 4(x² - 2N) ρ' - 4x ρ`;
* `hermite_moment_recursion`: for `M_k = ∫ x^{2k} ρ`,
  `8(k+2) M_{k+1} = 8N(2k+1) M_k + 2k(4k²-1) M_{k-1}`;
* `gueMoment_eq`: `T_L(k) = 2^k M_k`;
* `harerZagier_recursion`: `(k+2) T_L(k+1) = (4k+2) L T_L(k) + k(4k²-1) T_L(k-1)`,
  and `gueMoment_zero`: `T_L(0) = L`.
-/

open Real MeasureTheory Finset
open MellinAveraging.Hermite

noncomputable section

namespace MellinAveraging.HarerZagier

/-! ## Moment-integrable functions -/

/-- `f` has all polynomial moments integrable. -/
def Good (f : ℝ → ℝ) : Prop := ∀ a : ℕ, Integrable (fun x => x ^ a * f x)

theorem Good.add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun x => f x + g x) :=
  fun a => ((hf a).add (hg a)).congr (Filter.Eventually.of_forall fun x => by simp; ring)

theorem Good.sub {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun x => f x - g x) :=
  fun a => ((hf a).sub (hg a)).congr (Filter.Eventually.of_forall fun x => by simp; ring)

theorem Good.const_mul {f : ℝ → ℝ} (hf : Good f) (c : ℝ) : Good (fun x => c * f x) :=
  fun a => ((hf a).const_mul c).congr (Filter.Eventually.of_forall fun x => by simp; ring)

theorem Good.mul_id {f : ℝ → ℝ} (hf : Good f) : Good (fun x => x * f x) :=
  fun a => (hf (a + 1)).congr (Filter.Eventually.of_forall fun x => by simp; ring)

theorem Good.congr {f g : ℝ → ℝ} (hf : Good f) (h : ∀ x, f x = g x) : Good g := by
  have : f = g := funext h
  rwa [← this]

theorem good_hermiteFun_mul (m n : ℕ) : Good (fun x => hermiteFun m x * hermiteFun n x) :=
  fun a => (integrable_pow_mul_hermiteFun_mul a m n).congr
    (Filter.Eventually.of_forall fun x => by simp; ring)

theorem good_hermiteFun_mul_deriv (m n : ℕ) :
    Good (fun x => hermiteFun m x * hermiteFunDeriv n x) := by
  have := ((good_hermiteFun_mul m (n - 1)).const_mul (√2 * √(n : ℝ))).sub
    (good_hermiteFun_mul m n).mul_id
  exact this.congr fun x => by simp only [hermiteFunDeriv]; ring

theorem good_deriv_mul_deriv (m n : ℕ) :
    Good (fun x => hermiteFunDeriv m x * hermiteFunDeriv n x) := by
  have h1 := (good_hermiteFun_mul_deriv (m - 1) n).const_mul (√2 * √(m : ℝ))
  have h2 := (good_hermiteFun_mul_deriv m n).mul_id
  exact (h1.sub h2).congr fun x => by simp only [hermiteFunDeriv]; ring

/-- **Integration by parts against a monomial**: `∫ x^m f' = -m ∫ x^{m-1} f`. -/
theorem integral_pow_mul_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : Good f) (hg' : Good f') (m : ℕ) :
    ∫ x, x ^ m * f' x = -((m : ℝ) * ∫ x, x ^ (m - 1) * f x) := by
  have hu : ∀ x, HasDerivAt (fun x : ℝ => x ^ m) ((m : ℝ) * x ^ (m - 1)) x := fun x => by
    simpa using hasDerivAt_pow m x
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hf x)
    (hg' m) (((hg (m - 1)).const_mul (m : ℝ)).congr
      (Filter.Eventually.of_forall fun x => by simp; ring)) (hg m)
  rw [h, ← integral_const_mul]
  congr 2; funext x; ring

/-! ## The diagonal of the Hermite kernel and its third-order equation -/

section Diag

variable (N : ℕ)

/-- `ρ = ½(ψ'² - (x² - 2N) ψ²) = K^ψ_N(x,x)`. -/
def diag0 (x : ℝ) : ℝ :=
  (hermiteFunDeriv N x ^ 2 - (x ^ 2 - 2 * N) * hermiteFun N x ^ 2) / 2

/-- `ρ' = -x ψ² - ψ ψ'`. -/
def diag1 (x : ℝ) : ℝ := -(x * hermiteFun N x ^ 2) - hermiteFun N x * hermiteFunDeriv N x

/-- `ρ'' = -ψ² - 2x ψψ' - ψ'² - (x² - 2N - 1) ψ²`. -/
def diag2 (x : ℝ) : ℝ :=
  -(hermiteFun N x ^ 2) - 2 * x * (hermiteFun N x * hermiteFunDeriv N x) -
    hermiteFunDeriv N x ^ 2 - (x ^ 2 - 2 * N - 1) * hermiteFun N x ^ 2

/-- `ρ''' = 4(x² - 2N) ρ' - 4x ρ`. -/
def diag3 (x : ℝ) : ℝ := 4 * (x ^ 2 - 2 * N) * diag1 N x - 4 * x * diag0 N x

theorem diag0_eq (x : ℝ) : diag0 N x = hermiteKernel N x x := by
  rw [hermiteKernel_diag, diag0]

theorem diagDeriv0 (x : ℝ) : HasDerivAt (diag0 N) (diag1 N x) x := by
  have hψ := hasDerivAt_hermiteFun N x
  have hψ' := hasDerivAt_hermiteFunDeriv N x
  have hx2 : HasDerivAt (fun x : ℝ => x ^ 2 - 2 * N) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).sub_const (2 * (N : ℝ))
  have := (((hψ'.pow 2).sub (hx2.mul (hψ.pow 2))).div_const 2)
  refine this.congr_deriv ?_
  simp only [diag1, Pi.pow_apply, Pi.mul_apply]; push_cast; ring

theorem diagDeriv1 (x : ℝ) : HasDerivAt (diag1 N) (diag2 N x) x := by
  have hψ := hasDerivAt_hermiteFun N x
  have hψ' := hasDerivAt_hermiteFunDeriv N x
  have := (((hasDerivAt_id x).mul (hψ.pow 2)).neg).sub (hψ.mul hψ')
  refine this.congr_deriv ?_
  simp only [diag2, id, Pi.pow_apply, Pi.mul_apply]; push_cast; ring

theorem diagDeriv2 (x : ℝ) : HasDerivAt (diag2 N) (diag3 N x) x := by
  have hψ := hasDerivAt_hermiteFun N x
  have hψ' := hasDerivAt_hermiteFunDeriv N x
  have hx : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hV : HasDerivAt (fun x : ℝ => x ^ 2 - 2 * N - 1) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const (2 * (N : ℝ))).sub_const 1
  have := ((((hψ.pow 2).neg).sub (hx.mul (hψ.mul hψ'))).sub (hψ'.pow 2)).sub
    (hV.mul (hψ.pow 2))
  refine this.congr_deriv ?_
  simp only [diag3, diag1, diag0, Pi.pow_apply, Pi.mul_apply]; push_cast; ring

theorem good_diag0 : Good (diag0 N) := by
  have h := ((good_deriv_mul_deriv N N).sub
    ((good_hermiteFun_mul N N).mul_id.mul_id.sub ((good_hermiteFun_mul N N).const_mul
      (2 * (N : ℝ))))).const_mul (1 / 2)
  exact h.congr fun x => by simp only [diag0]; ring

theorem good_diag1 : Good (diag1 N) := by
  have h := ((good_hermiteFun_mul N N).mul_id.const_mul (-1)).sub (good_hermiteFun_mul_deriv N N)
  exact h.congr fun x => by simp only [diag1]; ring

theorem good_diag2 : Good (diag2 N) := by
  have hψψ := good_hermiteFun_mul N N
  have h := (((hψψ.const_mul (-1)).sub ((good_hermiteFun_mul_deriv N N).mul_id.const_mul 2)).sub
    (good_deriv_mul_deriv N N)).sub
      ((hψψ.mul_id.mul_id.sub (hψψ.const_mul (2 * (N : ℝ)))).sub hψψ)
  exact h.congr fun x => by simp only [diag2]; ring

theorem good_diag3 : Good (diag3 N) := by
  have h := ((good_diag1 N).mul_id.mul_id.const_mul 4).sub
    (((good_diag1 N).const_mul (8 * (N : ℝ))).add ((good_diag0 N).mul_id.const_mul 4))
  exact h.congr fun x => by simp only [diag3]; ring

/-- The physicists' moment `M_k = ∫ x^{2k} K^ψ_N(x,x) dx`. -/
def hermiteMoment (k : ℕ) : ℝ := ∫ x, x ^ (2 * k) * diag0 N x

/-- **Moment recursion** (physicists' normalisation):
`8(k+2) M_{k+1} = 8N(2k+1) M_k + 2k(4k²-1) M_{k-1}`. -/
theorem hermite_moment_recursion (k : ℕ) :
    8 * ((k : ℝ) + 2) * hermiteMoment N (k + 1) =
      8 * N * (2 * k + 1) * hermiteMoment N k +
        2 * k * (4 * (k : ℝ) ^ 2 - 1) * hermiteMoment N (k - 1) := by
  have I0 := integral_pow_mul_deriv (diagDeriv0 N) (good_diag0 N) (good_diag1 N)
  have I1 := integral_pow_mul_deriv (diagDeriv1 N) (good_diag1 N) (good_diag2 N)
  have I2 := integral_pow_mul_deriv (diagDeriv2 N) (good_diag2 N) (good_diag3 N)
  -- expand `∫ x^{2k+1} ρ'''` using the equation
  have hE : ∫ x, x ^ (2 * k + 1) * diag3 N x =
      4 * (∫ x, x ^ (2 * k + 3) * diag1 N x) - 8 * N * (∫ x, x ^ (2 * k + 1) * diag1 N x) -
        4 * (∫ x, x ^ (2 * (k + 1)) * diag0 N x) := by
    have e : (fun x => x ^ (2 * k + 1) * diag3 N x) = fun x =>
        (4 * (x ^ (2 * k + 3) * diag1 N x) - 8 * N * (x ^ (2 * k + 1) * diag1 N x)) -
          4 * (x ^ (2 * (k + 1)) * diag0 N x) := by
      funext x; simp only [diag3]; ring
    have hA := ((good_diag1 N) (2 * k + 3)).const_mul (4 : ℝ)
    have hB := ((good_diag1 N) (2 * k + 1)).const_mul (8 * (N : ℝ))
    have hC := ((good_diag0 N) (2 * (k + 1))).const_mul (4 : ℝ)
    have hAB : Integrable (fun x => 4 * (x ^ (2 * k + 3) * diag1 N x) -
        8 * N * (x ^ (2 * k + 1) * diag1 N x)) := hA.sub hB
    rw [e, integral_sub hAB hC, integral_sub hA hB, integral_const_mul,
      integral_const_mul, integral_const_mul]
  have a1 := I0 (2 * k + 3)
  rw [show 2 * k + 3 - 1 = 2 * (k + 1) by omega] at a1
  have a2 := I0 (2 * k + 1)
  rw [show 2 * k + 1 - 1 = 2 * k by omega] at a2
  have a3 := I2 (2 * k + 1)
  rw [show 2 * k + 1 - 1 = 2 * k by omega] at a3
  unfold hermiteMoment
  push_cast at a1 a2 a3
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have b := I1 (2 * 0)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_mul, neg_zero] at b
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at a1 a2 a3 hE ⊢
    linear_combination hE - a3 + 4 * a1 - 8 * (N : ℝ) * a2 + b
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have b := I1 (2 * (j + 1))
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at b
    have c := I0 (2 * j + 1)
    rw [show 2 * j + 1 - 1 = 2 * j by omega] at c
    rw [Nat.add_sub_cancel]
    push_cast at b c a1 a2 a3 hE ⊢
    linear_combination hE - a3 + 4 * a1 - 8 * (N : ℝ) * a2 + (2 * ((j : ℝ) + 1) + 1) * b
      - 2 * ((j : ℝ) + 1) * (2 * ((j : ℝ) + 1) + 1) * c

end Diag

/-! ## GUE moments in the paper's normalisation -/

/-- `T_L(k) = ∫ X^{2k} K_L(X,X) dX`, with the paper's GUE kernel. -/
def gueMoment (L k : ℕ) : ℝ := ∫ X, X ^ (2 * k) * gueKernel L X X

/-- `T_L(k) = 2^k M_k`. -/
theorem gueMoment_eq (L k : ℕ) : gueMoment L k = 2 ^ k * hermiteMoment L k := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have e : (fun X => X ^ (2 * k) * gueKernel L X X) =
      fun X => (2 ^ k * (√2)⁻¹) * (fun x => x ^ (2 * k) * diag0 L x) (X / √2) := by
    funext X
    rw [gueKernel_eq, ← diag0_eq]
    have : X ^ (2 * k) = 2 ^ k * (X / √2) ^ (2 * k) := by
      rw [div_pow, pow_mul (√2) 2 k, hs, mul_div_cancel₀ _ (by positivity)]
    rw [this]; ring
  rw [gueMoment, e, integral_const_mul, Measure.integral_comp_div
    (fun x => x ^ (2 * k) * diag0 L x), smul_eq_mul, abs_of_pos h2, hermiteMoment]
  field_simp

/-- `T_L(0) = L`. -/
theorem gueMoment_zero (L : ℕ) : gueMoment L 0 = L := by
  rw [gueMoment_eq, hermiteMoment]
  simp only [pow_zero, mul_zero, one_mul]
  simp_rw [diag0_eq]
  exact integral_hermiteKernel_diag L

/-- **Harer–Zagier recursion**:
`(k+2) T_L(k+1) = (4k+2) L T_L(k) + k(4k²-1) T_L(k-1)`. -/
theorem harerZagier_recursion (L k : ℕ) :
    ((k : ℝ) + 2) * gueMoment L (k + 1) =
      (4 * k + 2) * L * gueMoment L k +
        k * (4 * (k : ℝ) ^ 2 - 1) * gueMoment L (k - 1) := by
  have h := hermite_moment_recursion L k
  rw [gueMoment_eq, gueMoment_eq, gueMoment_eq]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, pow_zero, pow_one,
      one_mul] at h ⊢
    linear_combination h / 4
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h ⊢
    push_cast at h ⊢
    linear_combination ((2 : ℝ) ^ j / 2) * h

end MellinAveraging.HarerZagier

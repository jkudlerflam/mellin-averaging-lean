import MellinAveraging.Hermite.AiryEdge

/-!
# Literature black boxes: Airy and Hermite functions (App. A.1, A.2)

* `AiryAsymptoticsRight`, `AiryAsymptoticsLeft` — leading-order Airy asymptotics with error term
  (used for "the edge density is `≃ √|x|/π` inside the edge and falls like `e^{-4/3 x^{3/2}}`
  outside it", App. A.1, and for the extended-Airy integrals of §6 / App. A.2).
* `SzegoPlancherelRotachEdge` — Plancherel–Rotach asymptotics of Hermite functions at the soft
  edge on fixed compacts, rate `N^{-2/3}` (Szegő Thm 8.22.9; Olver; paper eq:PR).
  `classicalPlancherelRotach_of_szego` shows it implies the project's
  `Hermite.ClassicalPlancherelRotach` (which is in fact already proved unconditionally in
  `HermiteEdgeB/PlancherelRotach.lean`).
* `OlverUniformEdge` — the same on windows `|t| ≤ N^δ` growing with `N`, with a polynomial loss
  (Olver's uniform Airy-type expansion). This is the form the paper's "corrections `r^{-2/3}` for
  edge coordinates that grow at most like a power of `u`" needs; stated with existential
  exponents only.
* `KrasikovBound` — `|ψ_n(x)| ≤ C n^{-1/12}` uniformly in `x` (Krasikov 2004). Already proved in
  the project (`HermiteBounds.abs_hermiteFun_le_nat`, constant `√7`).

Normalizations: `Ai` is `MellinAveraging.Airy.Ai` (fixed by `∫ e^{px} Ai = e^{p³/3}`, equal to the
paper's `(1/π)∫_0^∞ cos(t³/3 + xt) dt`); `hermiteFun n = ψ_n = (2^n n! √π)^{-1/2} H_n(x) e^{-x²/2}`,
`H_n` the physicists' Hermite polynomial (`MellinAveraging.Hermite.hermiteFun`).
-/

open Real Set

noncomputable section

namespace MellinAveraging.Literature

open MellinAveraging.Airy MellinAveraging.Hermite

/-! ## Airy function asymptotics -/

/-- `ζ = (2/3) x^{3/2}`. -/
def airyZeta (x : ℝ) : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)

/-- **Airy asymptotics on the right** (Olver, *Asymptotics and Special Functions*, Ch. 11, §1;
DLMF 9.7.5 and 9.7.6, leading term with its error): for `x ≥ 1`,
`Ai(x) = e^{-ζ}/(2√π x^{1/4}) (1 + O(ζ^{-1}))` and `Ai'(x) = -x^{1/4} e^{-ζ}/(2√π) (1 + O(ζ^{-1}))`.
(The asymptotic expansions hold as `x → ∞`; on a compact `[1, X₀]` the bound is trivial because the
right-hand sides are positive and continuous, so one constant serves all `x ≥ 1`.) -/
def AiryAsymptoticsRight : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |Ai x - Real.exp (-airyZeta x) / (2 * Real.sqrt π * x ^ (1 / 4 : ℝ))| ≤
        C * Real.exp (-airyZeta x) * x ^ (-(1 / 4 : ℝ)) / airyZeta x ∧
      |Ai' x + x ^ (1 / 4 : ℝ) * Real.exp (-airyZeta x) / (2 * Real.sqrt π)| ≤
        C * Real.exp (-airyZeta x) * x ^ (1 / 4 : ℝ) / airyZeta x

/-- **Airy asymptotics on the left** (Olver, Ch. 11, §1; DLMF 9.7.9 and 9.7.10, leading term with
its error): for `x ≥ 1`,
`Ai(-x) = π^{-1/2} x^{-1/4} [cos(ζ - π/4) + O(ζ^{-1})]` and
`Ai'(-x) = π^{-1/2} x^{1/4} [sin(ζ - π/4) + O(ζ^{-1})]`. -/
def AiryAsymptoticsLeft : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |Ai (-x) - x ^ (-(1 / 4 : ℝ)) * Real.cos (airyZeta x - π / 4) / Real.sqrt π| ≤
        C * x ^ (-(1 / 4 : ℝ)) / airyZeta x ∧
      |Ai' (-x) - x ^ (1 / 4 : ℝ) * Real.sin (airyZeta x - π / 4) / Real.sqrt π| ≤
        C * x ^ (1 / 4 : ℝ) / airyZeta x

/-! ## Hermite functions at the soft edge -/

/-- **Plancherel–Rotach asymptotics at the soft edge** (Szegő, *Orthogonal Polynomials*, 4th ed.,
Thm 8.22.9(c); Olver, Ch. 11; Johnstone 2001/2012 use the same form).

Szegő states, for `x = (2N+1)^{1/2} - 2^{-1/2} 3^{-1/3} N^{-1/6} t` with `t` complex and bounded,
`e^{-x²/2} H_N(x) = 3^{1/3} π^{-3/4} 2^{N/2+1/4} (N!)^{1/2} N^{-1/12} {A(t) + O(N^{-2/3})}`,
with Szegő's Airy function `A(t) = π 3^{-1/3} Ai(-3^{-1/3} t)`.
**Translation.** Put `s = -3^{-1/3} t` and divide by `(2^N N! √π)^{1/2}`: for real `s` in a
bounded set,
`2^{-1/4} N^{1/12} ψ_N(√(2N+1) + 2^{-1/2} N^{-1/6} s) = Ai(s) + O(N^{-2/3})`.
We state only real arguments in a compact `[-T, T]` (weaker than the source, which allows complex
bounded `t`). The constants were checked against the project's proved version
(`HermiteEdgeB.classicalPlancherelRotach`); Szegő's text itself was not re-consulted. -/
def SzegoPlancherelRotachEdge : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc (-T) T,
    |(2 : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 12 : ℝ) *
          hermiteFun N (Real.sqrt (2 * (N : ℝ) + 1) +
            (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 6 : ℝ)) * t) - Ai t|
      ≤ C * (N : ℝ) ^ (-(2 / 3 : ℝ))

/-- **Uniform Airy-type asymptotics on growing windows** (Olver, *Uniform asymptotic expansions
for Weber parabolic cylinder functions of large orders*, J. Res. NBS 63B (1959) 131–169; Olver,
*Asymptotics and Special Functions*, Ch. 11–12: uniform expansion of `U(a, x)` in terms of
`Ai(a^{2/3} ζ)`).

Olver's expansion is uniform in the whole turning-point region; re-expanding his variable `ζ(x)`
around the turning point shows that the error relative to the plain Airy profile grows only
polynomially in `t` as long as `|t|` is a small power of `N` (heuristically
`|t|^{9/4} N^{-2/3}` inside the edge). We could not consult the source and state only the
qualitative consequence, with **existential** window exponent `δ > 0` and loss exponent `K`:
for `|t| ≤ N^δ`, `|2^{-1/4} N^{1/12} ψ_N(√(2N+1) + 2^{-1/2} N^{-1/6} t) - Ai(t)| ≤
C N^{-2/3} (1 + |t|)^K`. This is what App. A.1 needs ("`\widehat K_r - K_Ai ∼ r^{-2/3}` for edge
coordinates that grow at most like a power of `u`", `u = log₂ r`). -/
def OlverUniformEdge : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ K C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ, |t| ≤ (N : ℝ) ^ δ →
    |(2 : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 12 : ℝ) *
          hermiteFun N (Real.sqrt (2 * (N : ℝ) + 1) +
            (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 6 : ℝ)) * t) - Ai t|
      ≤ C * (N : ℝ) ^ (-(2 / 3 : ℝ)) * (1 + |t|) ^ K

/-- **Krasikov's uniform bound** (I. Krasikov, *New bounds on the Hermite polynomials*, East J.
Approx. 10 (2004) 355–362, Thm 1): `max_x e^{-x²} H_n(x)² ≲ 2^n n! n^{-1/6}` (explicit constant,
`n ≥ 6`; the paper's `|φ_j| ≲ j^{-1/12}`). We state only the order of magnitude, with an
unspecified constant, for the normalized functions:
`|ψ_n(x)| ≤ C n^{-1/12}` for all `n ≥ 1`, `x ∈ ℝ`. (Krasikov's explicit constant and theorem
number are from memory and not re-checked; the order `n^{-1/12}` is sharp at the turning point
by `SzegoPlancherelRotachEdge`.)

Status: **proved** in the project with `C = √7` (`HermiteBounds.abs_hermiteFun_le_nat`,
`HermiteBounds/Uniform.lean`); in the paper's normalization `φ_j(X) = 2^{-1/4} ψ_j(X/√2)` this is
`HermiteBounds.abs_gueHermiteFun_le_nat`. -/
def KrasikovBound : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |hermiteFun n x| ≤ C * (n : ℝ) ^ (-(1 / 12 : ℝ))

/-! ## Cross-check with `Hermite.ClassicalPlancherelRotach` -/

theorem edgeNorm_eq (N : ℕ) : edgeNorm N = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 12 : ℝ) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : Real.sqrt (edgeT N) = (N : ℝ) ^ (1 / 12 : ℝ) := by
    rw [edgeT, Real.sqrt_eq_rpow, ← Real.rpow_mul hN]
    norm_num
  have h2 : Real.sqrt (Real.sqrt 2) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [edgeNorm, Real.sqrt_div' _ (Real.sqrt_nonneg 2), h1, h2,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem edgeScale_eq (N : ℕ) :
    edgeScale N = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
  rw [edgeScale, edgeT, mul_inv, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (Nat.cast_nonneg N), Real.sqrt_eq_rpow]

theorem edgeEps_sq_eq (N : ℕ) : edgeEps N ^ 2 = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [edgeEps, edgeT, inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hN,
    Real.rpow_neg hN]
  norm_num

/-- Szegő's statement (on the compact `[-1/16, 1/16]`) implies the project's
`ClassicalPlancherelRotach` (values on `[0, 1/16]`). The latter is already proved
(`HermiteEdgeB.classicalPlancherelRotach`), so this is only a consistency check of
normalizations. -/
theorem classicalPlancherelRotach_of_szego (h : SzegoPlancherelRotachEdge) :
    ClassicalPlancherelRotach := by
  obtain ⟨C, hC⟩ := h (1 / 16) (by norm_num)
  refine ⟨C, fun N hN t ht => ?_⟩
  have ht' : t ∈ Icc (-(1 / 16 : ℝ)) (1 / 16) := ⟨by linarith [ht.1], ht.2⟩
  have key := hC N hN t ht'
  rw [edgeNorm_eq, classicalPoint, edgeScale_eq, edgeEps_sq_eq]
  exact key

/-- Consistency of the two Hermite statements: the uniform version implies Szegő's on `[-1, 1]`
(where `|t| ≤ 1 ≤ N^δ` and the loss `(1 + |t|)^K` is bounded). -/
theorem szego_unit_of_olver (h : OlverUniformEdge) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc (-1 : ℝ) 1,
      |(2 : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 12 : ℝ) *
            hermiteFun N (Real.sqrt (2 * (N : ℝ) + 1) +
              (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 6 : ℝ)) * t) - Ai t|
        ≤ C * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨δ, hδ, K, C, hC⟩ := h
  refine ⟨|C| * 2 ^ |K|, fun N hN t ht => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
  have hNδ : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ.le
  have key := hC N hN t (ht1.trans hNδ)
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h1t : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have h2t : 1 + |t| ≤ 2 := by linarith
  have hK : (1 + |t|) ^ K ≤ 2 ^ |K| := by
    calc (1 + |t|) ^ K ≤ (1 + |t|) ^ |K| := Real.rpow_le_rpow_of_exponent_le h1t (le_abs_self K)
      _ ≤ 2 ^ |K| := Real.rpow_le_rpow (by linarith) h2t (abs_nonneg K)
  have hK0 : 0 ≤ (1 + |t|) ^ K := Real.rpow_nonneg (by linarith) _
  calc _ ≤ C * (N : ℝ) ^ (-(2 / 3 : ℝ)) * (1 + |t|) ^ K := key
    _ ≤ |C| * (N : ℝ) ^ (-(2 / 3 : ℝ)) * (1 + |t|) ^ K := by
        gcongr
        exact le_abs_self C
    _ ≤ |C| * (N : ℝ) ^ (-(2 / 3 : ℝ)) * 2 ^ |K| := by gcongr
    _ = |C| * 2 ^ |K| * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by ring

end MellinAveraging.Literature

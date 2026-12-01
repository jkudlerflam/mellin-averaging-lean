import Mathlib
import MellinAveraging.PrimeNoise

/-!
# Literature black boxes: prime numbers (§4.2, §4.3)

* `PrimeNumberTheoremErrorTerm` — de la Vallée Poussin's prime number theorem with error term,
  for Chebyshev's `θ`. **Already proved** (not a black box): it is `MellinBridge.theta_sub_self_le`
  in `bridge/PNT.lean`, derived from the fully proved `StrongPNT` of the PNT+ project (that file
  builds inside a PNT+ checkout and cannot be imported here).
* `PNTExplicitExponent` — the same with the explicit exponent `c = 1/5`. This is what the paper's
  "far below `2^{-m}` for the known value of `c`" needs (`c > √(log 2)/8 ≈ 0.104`), and what the
  field `TridiagonalInputs.pnt` of `Inputs.lean` requires. It is **not** given by PNT+ (whose
  `StrongPNT` has an unspecified `c > 0`); it follows from explicit-constant versions of the
  theorem.
* `RosserSchoenfeldNthPrime`, `NthPrimeUpperBound` — upper bound for the `n`-th prime (§4.3,
  cited as Rosser 1962).

Cross-checks proved here: `pntErrorTerm_iff` (the definition matches `PrimeNoise.PNTErrorTerm`),
`pnt_field_of_explicit` (the explicit exponent gives the constant part of
`TridiagonalInputs.pnt`), `nthPrimeUpperBound_of_rosserSchoenfeld`.
-/

open Real

noncomputable section

namespace MellinAveraging.Literature

/-- **Prime number theorem with the classical error term** (de la Vallée Poussin 1899; e.g.
Ingham, *The Distribution of Prime Numbers*, Ch. II, or Montgomery–Vaughan, *Multiplicative
Number Theory I*, Thm 6.9, both for `ψ`; the passage `ψ → θ` costs `O(√x)`):
there are `K` and `c > 0` with
`|θ(x) - x| ≤ K x e^{-c √(log x)}` for all `x ≥ 2`, `θ(x) = ∑_{p ≤ x} log p` (`Chebyshev.theta`).

Status: **proved** in this project's bridge, `MellinBridge.theta_sub_self_le` (`bridge/PNT.lean`,
from PNT+'s `StrongPNT`), with exactly this shape (and `K > 0`). Theorem numbers above are from
memory and were not re-checked against the books. -/
def PrimeNumberTheoremErrorTerm : Prop :=
  ∃ K c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.theta x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))

/-- **Prime number theorem with an explicit exponent `c = 1/5`.** Implied by any explicit version
of de la Vallée Poussin's theorem with `c > 1/5` after absorbing powers of `log x`, e.g.
Platt–Trudgian, *The error term in the prime number theorem*, Math. Comp. 90 (2021) 871–881:
`|ψ(x) - x| ≤ 9.22 x (log x)^{3/2} e^{-0.8476 √(log x)}` for `x ≥ 2` (constants quoted from memory,
not re-checked; any published explicit `c > 1/5` suffices), together with `|ψ - θ| = O(√x)`.
We deliberately state the weak exponent `1/5`, which is all that is needed
(`8 c √(log 2) ≥ log 2`). Not provided by PNT+ (`StrongPNT` has an existential `c`). -/
def PNTExplicitExponent : Prop :=
  ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.theta x - x| ≤ K * x * Real.exp (-(1 / 5) * Real.sqrt (Real.log x))

/-- **Rosser–Schoenfeld upper bound for the `n`-th prime** (Rosser & Schoenfeld, *Approximate
formulas for some functions of prime numbers*, Illinois J. Math. 6 (1962) 64–94, Thm 3, (3.13)):
`p_n < n (log n + log log n)` for `n ≥ 6`, where `p_1 = 2` is the first prime, i.e.
`p_n = Nat.nth Nat.Prime (n - 1)`. (Theorem/equation numbers from memory, not re-checked.) -/
def RosserSchoenfeldNthPrime : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    (Nat.nth Nat.Prime (n - 1) : ℝ) < n * (Real.log n + Real.log (Real.log n))

/-- The weak form `p_n ≤ C n log n` (`n ≥ 6`, 1-indexed) used in §4.3 ("`p_{P_tot} ≤ C P_tot log
P_tot`"). The project proves the 0-indexed version with `C = 32` from Chebyshev's bound
(`QuasiRandom.nth_prime_le`), which discharges `Inputs.PrimeInputs`. -/
def NthPrimeUpperBound : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 6 ≤ n → (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ C * n * Real.log n

/-! ## Cross-checks -/

/-- `PrimeNumberTheoremErrorTerm` is literally `∃ K c, 0 < c ∧ PrimeNoise.PNTErrorTerm K c`. -/
theorem pntErrorTerm_iff :
    PrimeNumberTheoremErrorTerm ↔ ∃ K c : ℝ, 0 < c ∧ PrimeNoise.PNTErrorTerm K c :=
  Iff.rfl

/-- The explicit exponent gives the constant part of the field `TridiagonalInputs.pnt`:
`PNTErrorTerm K c` with `c ≥ 0` and `log 2 ≤ 8 c √(log 2)`. -/
theorem pnt_field_of_explicit (h : PNTExplicitExponent) :
    ∃ K c : ℝ, PrimeNoise.PNTErrorTerm K c ∧ 0 ≤ c ∧
      Real.log 2 ≤ 8 * c * Real.sqrt (Real.log 2) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, 1 / 5, hK, by norm_num, ?_⟩
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hs0 : 0 ≤ Real.sqrt (Real.log 2) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (Real.log 2) ≤ 1 := by
    have := Real.sqrt_le_sqrt hl1
    rwa [Real.sqrt_one] at this
  have hsq : Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) = Real.log 2 :=
    Real.mul_self_sqrt hl
  nlinarith

/-- Rosser–Schoenfeld gives the weak form with `C = 2`. -/
theorem nthPrimeUpperBound_of_rosserSchoenfeld (h : RosserSchoenfeldNthPrime) :
    NthPrimeUpperBound := by
  refine ⟨2, fun n hn => ?_⟩
  have h1 := h n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hll : Real.log (Real.log n) ≤ Real.log n := by
    have := Real.log_le_sub_one_of_pos hlog
    linarith
  have : (n : ℝ) * (Real.log n + Real.log (Real.log n)) ≤ 2 * n * Real.log n := by
    nlinarith
  linarith

end MellinAveraging.Literature

import Mathlib
import MellinAveraging.WhiteNoiseLimit.CornerModel

/-!
# The near cells of a rank are good off `cornerBad` (input I3(b) of §4.2)

`cornerBad k C xs` collects the window positions `x` whose rank `L = edgeRank x` has, at the
phases `θ_p = ω_p y_{L+1}` of its edge, an interval integral of the prime noise over a unit
interval `[x₀, x₀ + 1]`, `x₀ ∈ xs` (positions relative to the edge), above `18 (C+1) √k`.

Here we show that off `cornerBad k C (relGrid N)`, with the relative unit grid
`relGrid N = {0, -1, …, -(N-1)}` covering the edge region of depth `D`, every near site
`y_{L-dd}`, `dd < D`, lying in the band `k` has a good unit cell `⌊y_{L-dd}⌋` for the band-`k` noise
`V₀ = primeNoise k 0` at the pruning threshold `36 (C+1) √k` (`hgood_of_not_cornerBad`), which is
the hypothesis `hgood` of `CornerLocalize.hPre_of_corner`.

The mechanism (`goodCell_of_rel`): shifting by the edge `e`, `∫_{y'}^{y''} V₀ = ∫_{y'-e}^{y''-e}
V₀^{θ(e)}`; the shifted interval lies in `[x₀, x₀ + 2)`, `x₀ = ⌊n - e⌋`, and splitting it at
`x₀ + 1` bounds it by two unit-interval integrals.
-/

open MeasureTheory

noncomputable section

namespace MellinAveraging.WhiteNoiseLimit.CornerModel

open MellinAveraging.CornerPhase

/-- The relative unit grid `{0, -1, …, -(N-1)}`. -/
def relGrid (N : ℕ) : Finset ℝ := (Finset.range N).image fun j : ℕ => -(j : ℝ)

lemma card_relGrid_le (N : ℕ) : ((relGrid N).card : ℝ) ≤ N := by
  have h := Finset.card_image_le (s := Finset.range N) (f := fun j : ℕ => -(j : ℝ))
  rw [Finset.card_range] at h
  exact Nat.cast_le.mpr h

/-- Integers in `[1 - N, 0]` lie on the relative grid. -/
lemma mem_relGrid {N : ℕ} {x₀ : ℤ} (h0 : x₀ ≤ 0) (hN : 1 - (N : ℤ) ≤ x₀) :
    (x₀ : ℝ) ∈ relGrid N := by
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -x₀ by omega)
  refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩
  rw [show x₀ = -(j : ℤ) by omega]
  push_cast
  ring

/-- band of a point in `[2^{(8k)^3}, 2^{(8(k+1))^3})` -/
lemma bandScale_eq_of_mem {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (h1 : (2 : ℝ) ^ ((8 * k) ^ 3) ≤ y)
    (h2 : y < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3)) : CornerPhase.bandScale y = k := by
  have hkle : k ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    have hk2 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hkk : k ≤ (8 * k) ^ 3 := by
      calc k ≤ 8 * k := by omega
        _ ≤ (8 * k) ^ 3 := Nat.le_self_pow (by norm_num) _
    have : (2 : ℝ) ^ k ≤ 2 ^ ((8 * k) ^ 3) := pow_le_pow_right₀ (by norm_num) hkk
    linarith
  have key : ∀ inst : DecidablePred (fun m : ℕ => (2 : ℝ) ^ ((8 * m) ^ 3) ≤ y),
      @Nat.findGreatest _ inst ⌊y⌋₊ = k := by
    intro inst
    rw [Nat.findGreatest_eq_iff]
    refine ⟨hkle, fun _ => h1, fun m hm _ hP => ?_⟩
    have hle : (8 * (k + 1)) ^ 3 ≤ (8 * m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : (2 : ℝ) ^ ((8 * (k + 1)) ^ 3) ≤ 2 ^ ((8 * m) ^ 3) :=
      pow_le_pow_right₀ (by norm_num) hle
    exact (not_le.2 (lt_of_lt_of_le h2 this)) hP
  unfold CornerPhase.bandScale
  rw [key]
  exact max_eq_right hk

/-- The interval noise of band `k` is the interval integral of `primeNoise k θ`. -/
lemma intervalNoise_eq_integral (k : ℕ) (θ : PrimeNoise.primeWindow k → ℝ) (a b : ℝ) :
    PrimeNoise.intervalNoise (2 ^ k) (2 ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) a b θ =
      ∫ s in a..b, primeNoise k θ s := rfl

lemma continuous_primeNoise (k : ℕ) (θ : PrimeNoise.primeWindow k → ℝ) :
    Continuous (primeNoise k θ) := by
  unfold primeNoise
  fun_prop

/-- Two adjacent unit intervals: if all partial integrals of `f` inside `[c, c+1]` and inside
`[c+1, c+2]` are bounded by `B`, all partial integrals inside `[c, c+2]` are bounded by `2B`
(split at `c + 1`). -/
lemma abs_integral_le_two_mul {f : ℝ → ℝ} (hf : Continuous f) {B c : ℝ}
    (h0 : ∀ s ∈ Set.Icc c (c + 1), ∀ t ∈ Set.Icc c (c + 1), |∫ u in s..t, f u| ≤ B)
    (h1 : ∀ s ∈ Set.Icc (c + 1) (c + 1 + 1), ∀ t ∈ Set.Icc (c + 1) (c + 1 + 1),
      |∫ u in s..t, f u| ≤ B)
    {a b : ℝ} (ha : a ∈ Set.Icc c (c + 2)) (hb : b ∈ Set.Icc c (c + 2)) :
    |∫ u in a..b, f u| ≤ 2 * B := by
  have hpiece : ∀ z ∈ Set.Icc c (c + 2),
      |∫ u in z..c + 1, f u| ≤ B ∧ |∫ u in c + 1..z, f u| ≤ B := by
    rintro z ⟨hz1, hz2⟩
    rcases le_total z (c + 1) with hz | hz
    · have hm : c + 1 ∈ Set.Icc c (c + 1) := ⟨by linarith, le_rfl⟩
      have hzm : z ∈ Set.Icc c (c + 1) := ⟨hz1, hz⟩
      exact ⟨h0 z hzm _ hm, h0 _ hm z hzm⟩
    · have hm : c + 1 ∈ Set.Icc (c + 1) (c + 1 + 1) := ⟨le_rfl, by linarith⟩
      have hzm : z ∈ Set.Icc (c + 1) (c + 1 + 1) := ⟨hz, by linarith⟩
      exact ⟨h1 z hzm _ hm, h1 _ hm z hzm⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a (c + 1))
    (hf.intervalIntegrable (c + 1) b)]
  calc |(∫ u in a..c + 1, f u) + ∫ u in c + 1..b, f u|
      ≤ |∫ u in a..c + 1, f u| + |∫ u in c + 1..b, f u| := abs_add_le _ _
    _ ≤ B + B := add_le_add (hpiece a ha).1 (hpiece b hb).2
    _ = 2 * B := by ring

/-- one absolute cell is good if the two relative unit intervals covering it are good -/
theorem goodCell_of_rel {C : ℝ} (_hC : 0 ≤ C + 1) {k : ℕ} (e : ℝ) (n : ℤ)
    (h : ∀ x₀ : ℤ, (x₀ = ⌊(n : ℝ) - e⌋ ∨ x₀ = ⌊(n : ℝ) - e⌋ + 1) →
      ∀ s ∈ Set.Icc (x₀ : ℝ) (x₀ + 1), ∀ t ∈ Set.Icc (x₀ : ℝ) (x₀ + 1),
        |PrimeNoise.intervalNoise (2 ^ k) (2 ^ ((8 * k) ^ 2)) (PrimeNoise.primeWindow k) s t
          (CornerPhase.edgePhase k e)| ≤ 18 * (C + 1) * Real.sqrt k) :
    EdgeOperator.GoodCell (CornerInputs.V0band k) (CornerInputs.Bband C k) n := by
  set x₀ := ⌊(n : ℝ) - e⌋ with hx₀
  have hfl1 : (x₀ : ℝ) ≤ n - e := Int.floor_le _
  have hfl2 : (n : ℝ) - e < x₀ + 1 := Int.lt_floor_add_one _
  have hf : Continuous (primeNoise k (edgePhase k e)) := continuous_primeNoise k _
  have h0 := h x₀ (Or.inl rfl)
  have h1 := h (x₀ + 1) (Or.inr rfl)
  push_cast at h1
  simp only [intervalNoise_eq_integral] at h0 h1
  intro y' hy' y'' hy''
  have hshift : ∫ t in y'..y'', CornerInputs.V0band k t =
      ∫ s in y' - e..y'' - e, primeNoise k (edgePhase k e) s := by
    have hc := intervalIntegral.integral_comp_sub_right (a := y') (b := y'')
      (primeNoise k (edgePhase k e)) e
    rw [← hc]
    congr 1
    funext t
    exact primeNoise_shift k e t
  have hB : CornerInputs.Bband C k = 2 * (18 * (C + 1) * Real.sqrt k) := by
    unfold CornerInputs.Bband
    ring
  rw [hshift, hB]
  exact abs_integral_le_two_mul hf h0 h1
    ⟨by linarith [hy'.1], by linarith [hy'.2]⟩ ⟨by linarith [hy''.1], by linarith [hy''.2]⟩

lemma ySite_le_ySite {i j : ℕ} (h : i ≤ j) :
    CorrelatedDiag.ySite i ≤ CorrelatedDiag.ySite j := by
  unfold CorrelatedDiag.ySite
  have hij : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ h
  have := Real.rpow_le_rpow (by positivity) hij (by norm_num : (0 : ℝ) ≤ 2 / 3)
  linarith

lemma ySite_lt_ySite {i j : ℕ} (h : i < j) :
    CorrelatedDiag.ySite i < CorrelatedDiag.ySite j := by
  unfold CorrelatedDiag.ySite
  have hij : (i : ℝ) + 1 < (j : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ h
  have := Real.rpow_lt_rpow (by positivity) hij (by norm_num : (0 : ℝ) < 2 / 3)
  linarith

/-- **I3(b)**: if `x` is not `cornerBad` for the grid `relGrid N` (N covering the edge region of
the rank `L = edgeRank x`, depths `< D`) and the near sites lie in band `k`, the near cells are good. -/
theorem hgood_of_not_cornerBad {C : ℝ} (hC : 0 ≤ C + 1) {k D N : ℕ} {x : ℝ}
    (hDL : D ≤ EdgeWindow.edgeRank x)
    (hN : EdgeWindow.rankEdge (EdgeWindow.edgeRank x) -
        CorrelatedDiag.ySite (EdgeWindow.edgeRank x - D) + 3 ≤ N)
    (hband : ∀ dd : Fin D, (2 : ℝ) ^ ((8 * k) ^ 3) ≤
        CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd) ∧
        CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd) < (2 : ℝ) ^ ((8 * (k + 1)) ^ 3))
    (hk : 1 ≤ k) (hx : x ∉ CornerPhase.cornerBad k C (relGrid N)) :
    ∀ dd : Fin D, CornerPhase.bandScale (CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)) = k ∧
      EdgeOperator.GoodCell (CornerInputs.V0band k) (CornerInputs.Bband C k)
        ⌊CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)⌋ := by
  intro dd
  refine ⟨bandScale_eq_of_mem hk (hband dd).1 (hband dd).2, ?_⟩
  set L := EdgeWindow.edgeRank x with hL
  set e := EdgeWindow.rankEdge L with he
  have hdd := dd.isLt
  have heL : e = CorrelatedDiag.ySite L := rfl
  have hlt : CorrelatedDiag.ySite (L - 1 - dd) < e := by
    rw [heL]
    exact ySite_lt_ySite (by omega)
  have hge : CorrelatedDiag.ySite (L - D) ≤ CorrelatedDiag.ySite (L - 1 - dd) :=
    ySite_le_ySite (by omega)
  set n := ⌊CorrelatedDiag.ySite (L - 1 - dd)⌋ with hn
  have hn1 : (n : ℝ) ≤ CorrelatedDiag.ySite (L - 1 - dd) := Int.floor_le _
  have hn2 : CorrelatedDiag.ySite (L - 1 - dd) < n + 1 := Int.lt_floor_add_one _
  have hup : ⌊(n : ℝ) - e⌋ < 0 := Int.floor_lt.2 (by push_cast; linarith)
  have hlo : 1 - (N : ℤ) < ⌊(n : ℝ) - e⌋ := by
    rw [Int.lt_floor_iff]
    push_cast
    linarith
  refine goodCell_of_rel hC e n fun x₀ hx₀ s hs t ht => not_lt.1 fun hlt' =>
    hx ⟨(x₀ : ℝ), ?_, s, hs, t, ht, hlt'⟩
  rcases hx₀ with rfl | rfl
  · exact mem_relGrid (by omega) (by omega)
  · exact mem_relGrid (by omega) (by omega)

end MellinAveraging.WhiteNoiseLimit.CornerModel

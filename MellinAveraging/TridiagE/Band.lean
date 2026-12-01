import Mathlib
import MellinAveraging.WhiteNoiseLimit.CornerGeom
import MellinAveraging.WhiteNoiseLimit.CornerBounds

/-!
# Prime bands with threshold `e^{(8m)³}` (§4.1, current version)

The current construction of §4.1 (`sec:Tridiag`) takes, at the position `y`, the band `m`
to be the largest integer with `y ≥ e^{(8m)³}` (or `m = 1`), the band limit `Ω = e^m` and the
prime scale `Q = 2^{(8m)²}` (unchanged). This file sets up the band function and the elementary
facts about it; the old schedule (threshold `2^{(8m)³}`, `Ω = 2^m`) is `CornerPhase.bandScale`.

**Cells.** The potential is pruned on the unit cells `[n, n + 1)`, and the energy bound
(`LatticePrune.CellPot`) needs the band to be constant on each cell. With the threshold
`2^{(8m)³}` (an integer) this is automatic; `e^{(8m)³}` is not an integer, so here the band of a
point is the band of its cell: `bandScale y` is the largest `m` with `e^{(8m)³} ≤ ⌊y⌋ + 1`, i.e.
the cell `[n, n + 1)` belongs to the band `m` as soon as it meets `[e^{(8m)³}, ∞)`. Equivalently
`bandScale y` is the largest `m` with `y ≥ ⌊e^{(8m)³}⌋`; it agrees with the pointwise rule
`y ≥ e^{(8m)³}` off the cells `[⌊e^{(8m)³}⌋, e^{(8m)³})`, one per band boundary.

* `bandScale`, `rankBand`; `bandScale_eq_of_floor_eq` (constant on cells), `one_le_bandScale`,
  `bandScale_le_mY` (below the old `CornerInputs.mY`, so the old global constants still bound the
  new bands);
* `bandScale_eq_of_mem`: a point of `[e^{(8k)³}, e^{(8(k+1))³} - 1)` is in the band `k`;
* `rankWindow_band`, `exceptional_band_interval`: the analogues of
  `WhiteNoiseLimit.CornerModel.rankWindow_band`, `exceptional_band_interval`.
-/

noncomputable section

namespace MellinAveraging.TridiagE

open MellinAveraging.WhiteNoiseLimit.CornerModel MellinAveraging.WhiteNoiseLimit.CornerInputs

/-! ### The base `e` -/

lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]

lemma exp_one_le_three : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le

lemma one_le_exp_one : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one

lemma ePow_mono {a b : ℕ} (h : a ≤ b) : Real.exp 1 ^ a ≤ Real.exp 1 ^ b :=
  pow_le_pow_right₀ one_le_exp_one h

lemma two_pow_le_ePow (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp 1 ^ n :=
  pow_le_pow_left₀ (by norm_num) two_le_exp_one n

lemma ePow_le_four_pow (n : ℕ) : Real.exp 1 ^ n ≤ (4 : ℝ) ^ n :=
  pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [exp_one_le_three]) n

lemma ePow_eq_exp (n : ℕ) : Real.exp 1 ^ n = Real.exp n := by
  rw [← Real.exp_nat_mul, mul_one]

/-- `e^N - 2^N ≥ 1` for `N ≥ 2`. -/
lemma two_pow_add_one_le_ePow {N : ℕ} (hN : 2 ≤ N) : (2 : ℝ) ^ N + 1 ≤ Real.exp 1 ^ N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have h2 : (2 : ℝ) ^ M ≤ Real.exp 1 ^ M := two_pow_le_ePow M
  have h1 : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (7.29 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
  rw [pow_add, pow_add]
  nlinarith

/-- `k + 1 ≤ e^{(8k)³}`. -/
lemma succ_le_ePow_cube (k : ℕ) : (k : ℝ) + 1 ≤ Real.exp 1 ^ ((8 * k) ^ 3) := by
  have h1 : (k : ℝ) + 1 ≤ 2 ^ k := by
    have : k + 1 ≤ 2 ^ k ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact Or.inr h
      · exact Or.inl Nat.lt_two_pow_self
    rcases this with h | h
    · exact_mod_cast h
    · subst h; norm_num
  have hkk : k ≤ (8 * k) ^ 3 := by
    calc k ≤ 8 * k := by omega
      _ ≤ (8 * k) ^ 3 := Nat.le_self_pow (by norm_num) _
  calc (k : ℝ) + 1 ≤ 2 ^ k := h1
    _ ≤ Real.exp 1 ^ k := two_pow_le_ePow k
    _ ≤ Real.exp 1 ^ ((8 * k) ^ 3) := ePow_mono hkk

/-! ### The band of a position -/

/-- **The prime band** `m(y)`: the largest `m` with `e^{(8m)³} ≤ ⌊y⌋ + 1` (the band of the unit
cell of `y`), and at least `1`. -/
def bandScale (y : ℝ) : ℕ := by
  classical
  exact max 1 (Nat.findGreatest (fun m => Real.exp 1 ^ ((8 * m) ^ 3) ≤ (⌊y⌋₊ : ℝ) + 1) ⌊y⌋₊)

/-- The prime band of the rank `L`: the band of its edge `y_{L+1}`. -/
def rankBand (L : ℕ) : ℕ := bandScale (EdgeWindow.rankEdge L)

/-- The band depends only on the unit cell. -/
lemma bandScale_eq_of_floor_eq {a t : ℝ} (h : ⌊a⌋ = ⌊t⌋) : bandScale a = bandScale t := by
  have hN : ⌊a⌋₊ = ⌊t⌋₊ := by rw [← Int.floor_toNat, ← Int.floor_toNat, h]
  unfold bandScale
  simp only [hN]

lemma one_le_bandScale (y : ℝ) : 1 ≤ bandScale y := by
  unfold bandScale
  exact le_max_left _ _

/-- The band below an integer `Y` is at most the old `mY Y` (`e^{(8m)³} ≥ 2^{(8m)³} + 1`). -/
lemma bandScale_le_mY {Y : ℕ} {y : ℝ} (hy : y < Y) : bandScale y ≤ mY Y := by
  classical
  unfold bandScale mY
  refine max_le_max le_rfl ?_
  set g := Nat.findGreatest (fun m => Real.exp 1 ^ ((8 * m) ^ 3) ≤ (⌊y⌋₊ : ℝ) + 1) ⌊y⌋₊ with hg
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hP : Real.exp 1 ^ ((8 * g) ^ 3) ≤ (⌊y⌋₊ : ℝ) + 1 := Nat.findGreatest_of_ne_zero hg.symm hpos.ne'
  have hgn : g ≤ ⌊y⌋₊ := Nat.findGreatest_le _
  have hN : 2 ≤ (8 * g) ^ 3 := by
    have : 8 ≤ 8 * g := by omega
    have := Nat.pow_le_pow_left this 3
    omega
  have h1 := two_pow_add_one_le_ePow hN
  have h2pos : (1 : ℝ) ≤ 2 ^ ((8 * g) ^ 3) := one_le_pow₀ (by norm_num)
  have hy1 : (1 : ℝ) ≤ ⌊y⌋₊ := by linarith
  have hy0 : 0 < y := by
    have : (1 : ℝ) ≤ y := le_trans hy1 (Nat.floor_le (by
      by_contra h
      rw [Nat.floor_of_nonpos (not_le.mp h).le] at hy1
      norm_num at hy1))
    linarith
  have hfl : ⌊y⌋₊ < Y := (Nat.floor_lt hy0.le).mpr hy
  have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ Y := by exact_mod_cast hfl
  exact Nat.le_findGreatest (hgn.trans hfl.le) (by linarith)

/-- **The band of a point** of `[e^{(8k)³}, e^{(8(k+1))³} - 1)` is `k`. -/
lemma bandScale_eq_of_mem {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (h1 : Real.exp 1 ^ ((8 * k) ^ 3) ≤ y)
    (h2 : y + 1 < Real.exp 1 ^ ((8 * (k + 1)) ^ 3)) : bandScale y = k := by
  have hk1 := succ_le_ePow_cube k
  have hy0 : 0 ≤ y := by linarith
  have hfl1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hfl2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hkle : k ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    linarith
  have key : ∀ inst : DecidablePred
      (fun m : ℕ => Real.exp 1 ^ ((8 * m) ^ 3) ≤ (⌊y⌋₊ : ℝ) + 1),
      @Nat.findGreatest _ inst ⌊y⌋₊ = k := by
    intro inst
    rw [Nat.findGreatest_eq_iff]
    refine ⟨hkle, fun _ => by linarith, fun m hm _ hP => ?_⟩
    have hle : (8 * (k + 1)) ^ 3 ≤ (8 * m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have := ePow_mono hle
    linarith
  unfold bandScale
  rw [key]
  exact max_eq_right hk

/-! ### Band constancy on a rank window -/

/-- **Band constancy** (`WhiteNoiseLimit.CornerModel.rankWindow_band` for the `e` thresholds): a
rank `L` with edge in `[y₀, y₀ + W + 1]` and edge region of depth `D` of length `≤ W`, inside a
window with margins `W`, `2W` (`W ≥ 2`) in the band `k`, has all its near sites in the band `k`,
and `rankBand L = k`. -/
theorem rankWindow_band {k L D : ℕ} {y₀ W : ℝ} (hk : 1 ≤ k)
    (hlo : Real.exp 1 ^ ((8 * k) ^ 3) + W ≤ y₀)
    (hhi : y₀ + 2 * W < Real.exp 1 ^ ((8 * (k + 1)) ^ 3))
    (hW : 2 ≤ W) (hL1 : y₀ ≤ EdgeWindow.rankEdge L) (hL2 : EdgeWindow.rankEdge L ≤ y₀ + W + 1)
    (hDL : D ≤ L) (hedge : EdgeWindow.rankEdge L - CorrelatedDiag.ySite (L - D) ≤ W) :
    (∀ dd : Fin D, Real.exp 1 ^ ((8 * k) ^ 3) ≤ CorrelatedDiag.ySite (L - 1 - dd) ∧
        CorrelatedDiag.ySite (L - 1 - dd) + 1 < Real.exp 1 ^ ((8 * (k + 1)) ^ 3)) ∧
      rankBand L = k := by
  have heL : EdgeWindow.rankEdge L = CorrelatedDiag.ySite L := rfl
  refine ⟨fun dd => ?_, ?_⟩
  · have hdd := dd.isLt
    have hge : CorrelatedDiag.ySite (L - D) ≤ CorrelatedDiag.ySite (L - 1 - dd) :=
      ySite_le_ySite (by omega)
    have hle : CorrelatedDiag.ySite (L - 1 - dd) ≤ CorrelatedDiag.ySite L :=
      ySite_le_ySite (by omega)
    rw [← heL] at hle
    exact ⟨by linarith, by linarith⟩
  · exact bandScale_eq_of_mem hk (by linarith) (by linarith)

/-! ### The exceptional interval of the smooth window -/

lemma geom_band_succ (j : ℕ) :
    16 * Real.exp 1 ^ ((8 * j) ^ 3) ≤ Real.exp 1 ^ ((8 * (j + 1)) ^ 3) := by
  have hn : (8 * j) ^ 3 + 4 ≤ (8 * (j + 1)) ^ 3 := by
    have e : (8 * (j + 1)) ^ 3 = (8 * j) ^ 3 + (1536 * j ^ 2 + 1536 * j + 512) := by ring
    rw [e]
    exact Nat.add_le_add_left (le_add_left (by norm_num)) _
  have h16 : (16 : ℝ) ≤ Real.exp 1 ^ 4 :=
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := two_pow_le_ePow 4
  calc 16 * Real.exp 1 ^ ((8 * j) ^ 3) ≤ Real.exp 1 ^ 4 * Real.exp 1 ^ ((8 * j) ^ 3) :=
        mul_le_mul_of_nonneg_right h16 (by positivity)
    _ = Real.exp 1 ^ ((8 * j) ^ 3 + 4) := by rw [pow_add]; ring
    _ ≤ _ := ePow_mono hn

lemma geom_band_conclusion {m k : ℕ} {y₀ W : ℝ} (hm : 1 ≤ m) (hW : 1 ≤ W)
    (h1 : Real.exp 1 ^ ((8 * m) ^ 3) + W ≤ y₀)
    (h2 : y₀ + 2 * W < Real.exp 1 ^ ((8 * (m + 1)) ^ 3)) (hkm : k ≤ m + 1) :
    1 ≤ bandScale y₀ ∧ Real.exp 1 ^ ((8 * bandScale y₀) ^ 3) + W ≤ y₀ ∧
      y₀ + 2 * W < Real.exp 1 ^ ((8 * (bandScale y₀ + 1)) ^ 3) ∧ k ≤ bandScale y₀ + 1 := by
  have hb : bandScale y₀ = m := bandScale_eq_of_mem hm (by linarith) (by linarith)
  rw [hb]
  exact ⟨hm, h1, h2, hkm⟩

/-- **The exceptional interval** (`WhiteNoiseLimit.CornerModel.exceptional_band_interval` for the
`e` thresholds): for `y₀` in the smooth window `[edgeY (u - w), edgeY (u + w)]` around
`Y = edgeY u ≥ e^{513}` (in the band `k`), off one interval `[c₁, c₁ + 3W]`, `W = √Y`, the window
`(y₀ - W, y₀ + 2W)` lies inside the band `bandScale y₀ ≥ k - 1`. -/
theorem exceptional_band_interval {u w W : ℝ} {k : ℕ} (hY : Real.exp 1 ^ 513 ≤ edgeY u)
    (hw : w ≤ 1 / 2) (hW : W = Real.sqrt (edgeY u)) (hk : 1 ≤ k)
    (hk1 : Real.exp 1 ^ ((8 * k) ^ 3) ≤ edgeY u)
    (hk2 : edgeY u < Real.exp 1 ^ ((8 * (k + 1)) ^ 3)) :
    ∃ c₁ : ℝ, ∀ y₀, edgeY (u - w) ≤ y₀ → y₀ ≤ edgeY (u + w) → y₀ ∉ Set.Icc c₁ (c₁ + 3 * W) →
      1 ≤ bandScale y₀ ∧ Real.exp 1 ^ ((8 * bandScale y₀) ^ 3) + W ≤ y₀ ∧
        y₀ + 2 * W < Real.exp 1 ^ ((8 * (bandScale y₀ + 1)) ^ 3) ∧ k ≤ bandScale y₀ + 1 := by
  set Y := edgeY u with hYdef
  have hY0 : 0 < Y := EdgeWindow.edgeY_pos u
  have h256 : (256 : ℝ) ≤ Real.exp 1 ^ 513 := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ 513 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ Real.exp 1 ^ 513 := two_pow_le_ePow 513
  have hYbig : (256 : ℝ) ≤ Y := h256.trans hY
  have hB512 : 2 * Real.exp 1 ^ 512 ≤ Real.exp 1 ^ 513 := by
    rw [pow_succ]
    have := two_le_exp_one
    have : (0 : ℝ) ≤ Real.exp 1 ^ 512 := by positivity
    nlinarith
  -- `W = √Y ≤ Y/16`
  have hW0 : 0 ≤ W := by rw [hW]; exact Real.sqrt_nonneg _
  have hW2 : W ^ 2 = Y := by rw [hW]; exact Real.sq_sqrt hY0.le
  have hW16 : 16 ≤ W := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hW0 ?_
    rw [hW2]; norm_num; exact hYbig
  have hW1 : 1 ≤ W := by linarith
  have hWY : W ≤ Y / 16 := by
    have h := mul_le_mul_of_nonneg_right hW16 hW0
    have e : W * W = Y := by rw [← hW2]; ring
    linarith
  -- the smooth window lies in `[Y/2, 2Y]`
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hup : ∀ y₀, y₀ ≤ edgeY (u + w) → y₀ ≤ 2 * Y := by
    intro y₀ h
    have h1 : edgeY (u + w) ≤ edgeY (u + 1 / 2) := EdgeWindow.edgeY_le_edgeY (by linarith)
    have h2 : edgeY (u + 1 / 2) ≤ 2 * Y := by
      rw [EdgeWindow.edgeY_add, ← hYdef]
      have h3 : Real.exp (2 * Real.log 2 / 3 * (1 / 2)) ≤ 2 := by
        calc Real.exp (2 * Real.log 2 / 3 * (1 / 2)) ≤ Real.exp (Real.log 2) :=
              Real.exp_le_exp.2 (by linarith)
          _ = 2 := Real.exp_log (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left h3 hY0.le
      linarith
    linarith
  have hlow : ∀ y₀, edgeY (u - w) ≤ y₀ → Y / 2 ≤ y₀ := by
    intro y₀ h
    have h1 : edgeY (u - 1 / 2) ≤ edgeY (u - w) := EdgeWindow.edgeY_le_edgeY (by linarith)
    have h2 : Y / 2 ≤ edgeY (u - 1 / 2) := by
      rw [sub_eq_add_neg, EdgeWindow.edgeY_add, ← hYdef]
      have h3 : 1 / 2 ≤ Real.exp (2 * Real.log 2 / 3 * (-(1 / 2))) := by
        calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 hY0.le
      linarith
    linarith
  have hBk1 := geom_band_succ k
  have hBk2 := geom_band_succ (k + 1)
  have hBk0 : (0 : ℝ) < Real.exp 1 ^ ((8 * k) ^ 3) := by positivity
  by_cases hA : Real.exp 1 ^ ((8 * (k + 1)) ^ 3) ≤ 4 * Y
  · -- the boundary `B_{k+1}` is near: exclude around it
    clear hY h256 hB512
    refine ⟨Real.exp 1 ^ ((8 * (k + 1)) ^ 3) - 2 * W, fun y₀ h1 h2 hc => ?_⟩
    have hy1 := hlow y₀ h1
    have hy2 := hup y₀ h2
    rcases not_and_or.1 (fun h => hc ⟨h.1, h.2⟩) with h | h
    · -- below: band `k`
      have h' : y₀ < Real.exp 1 ^ ((8 * (k + 1)) ^ 3) - 2 * W := lt_of_not_ge h
      exact geom_band_conclusion hk hW1 (by linarith) (by linarith) (by omega)
    · -- above: band `k + 1`
      have h' : Real.exp 1 ^ ((8 * (k + 1)) ^ 3) - 2 * W + 3 * W < y₀ := lt_of_not_ge h
      exact geom_band_conclusion (m := k + 1) (by omega) hW1 (by linarith) (by linarith)
        (by omega)
  · -- the boundary `B_k` is the only one near: exclude around it
    have hA' : 4 * Y < Real.exp 1 ^ ((8 * (k + 1)) ^ 3) := lt_of_not_ge hA
    refine ⟨Real.exp 1 ^ ((8 * k) ^ 3) - 2 * W, fun y₀ h1 h2 hc => ?_⟩
    have hy1 := hlow y₀ h1
    have hy2 := hup y₀ h2
    rcases not_and_or.1 (fun h => hc ⟨h.1, h.2⟩) with h | h
    · -- below: band `k - 1`
      have h' : y₀ < Real.exp 1 ^ ((8 * k) ^ 3) - 2 * W := lt_of_not_ge h
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rcases Nat.eq_zero_or_pos j with hj | hj
      · exfalso
        subst hj
        have hB1 : Real.exp 1 ^ ((8 * (0 + 1)) ^ 3) = Real.exp 1 ^ 512 := by norm_num
        rw [hB1] at h'
        generalize Real.exp 1 ^ 512 = B at hB512 h'
        generalize Real.exp 1 ^ 513 = C at hB512 hY
        linarith
      · clear hY h256 hB512
        have hBj := geom_band_succ j
        exact geom_band_conclusion hj hW1 (by linarith) (by linarith) le_rfl
    · -- above: band `k`
      clear hY h256 hB512
      have h' : Real.exp 1 ^ ((8 * k) ^ 3) - 2 * W + 3 * W < y₀ := lt_of_not_ge h
      exact geom_band_conclusion hk hW1 (by linarith) (by linarith) (by omega)

end MellinAveraging.TridiagE

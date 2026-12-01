import Mathlib
import MellinAveraging.BondNoise.Bands
import MellinAveraging.TridiagE.Model

/-!
# Band bounds for the site + bond corner with `Ω = e^m` (shadowing `BondNoise.Bands`)

The declarations of `BondNoise.Bands` whose statements involve the schedule, for the corner of
`TridiagE.Model` (band `TridiagE.bandScale`, threshold `e^{(8m)³}`, `Ω = e^m`, `Q = 2^{(8m)²}`).
The schedule-free lemmas (`mem_primeWindowW_bounds`, `omega_mem_Icc`, `card_primeWindowDE_le`,
`cellPot_add_div`, `sixth_root_le`, …) are reused from `BondNoise.Bands`.

* on its window `0 ≤ ω_p ≤ e^m` and `0 ≤ α_p ≤ e^m`, so `MbandDE m ≤ 15 · 2^{(8m)²} e^m`;
* the global sums `MmaxDE`, `ΛmaxDE` still run over the bands `1 ≤ m ≤ CornerInputs.mY Y` of the
  old schedule: every new band below `Y` is among them (`TridiagE.bandScale_le_mY`);
* `cellPot_bandCut`: the new band is constant on unit cells (`TridiagE.bandScale_eq_of_floor_eq`);
* largeness for `L ≥ 2^{512}`: unchanged statements (`e^M ≤ 4^M` is absorbed by `2^{(8M)³}`).
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.TridiagE.BondNoise

open MellinAveraging.CornerPhase MellinAveraging.EdgeOperator MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerInputs MellinAveraging.TridiagDE
open MellinAveraging.BondNoise MellinAveraging.TridiagDE

/-! ### Definitions -/

/-- amplitude and Lipschitz sums of band `m` over all its primes -/
def MbandDE (m : ℕ) : ℝ := ∑ p ∈ TridiagDE.primeWindowDE m, TridiagE.ampDE m p

/-- The Lipschitz sum of band `m`: `Σ_p α_p |ω_p|` over site and bond primes. -/
def ΛbandDE (m : ℕ) : ℝ :=
  ∑ p ∈ TridiagDE.primeWindowDE m, TridiagE.ampDE m p * |TridiagE.omegaDE m p|

/-- The amplitude sum over all bands below `Y` (the bands of the old schedule dominate). -/
def MmaxDE (Y : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 (CornerInputs.mY Y), MbandDE m

/-- The Lipschitz sum over all bands below `Y`. -/
def ΛmaxDE (Y : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 (CornerInputs.mY Y), ΛbandDE m

/-- the combined site+bond potential `(V + W)/√2`, cut off at `Y` -/
def VWcut (C : ℝ) (Y : ℕ) (y : ℝ) : ℝ :=
  if y < Y then (TridiagE.paperVDE C y + TridiagE.paperWDE C y) / √2 else 0

/-- A potential given band by band (`P m` on the cells of band `m`), cut off at `Y`. -/
def bandCut (P : ℕ → ℝ → ℝ) (Y : ℕ) (y : ℝ) : ℝ := if y < Y then P (bandScale y) y else 0

/-! ### Frequencies, amplitudes -/

lemma omegaDE_bounds {m p : ℕ} (hp : p ∈ primeWindowDE m) :
    0 ≤ omegaDE m p ∧ omegaDE m p ≤ Real.exp 1 ^ m := by
  have hΩ : (0 : ℝ) ≤ Real.exp 1 ^ m := by positivity
  unfold omegaDE
  split_ifs with hW
  · obtain ⟨h1, h2⟩ := mem_primeWindowW_bounds hW
    exact omega_mem_Icc hΩ (by positivity) h1 h2
  · have hV : p ∈ PrimeNoise.primeWindow m := by
      rcases Finset.mem_union.mp hp with h | h
      · exact h
      · exact absurd h hW
    obtain ⟨h1, h2⟩ := mem_primeWindow_bounds hV
    exact omega_mem_Icc hΩ (by positivity) h1 h2

lemma abs_omegaDE_le {m p : ℕ} (hp : p ∈ primeWindowDE m) :
    |omegaDE m p| ≤ Real.exp 1 ^ m := by
  obtain ⟨h0, h1⟩ := omegaDE_bounds hp
  rw [abs_of_nonneg h0]; exact h1

lemma ampDE_nonneg (m p : ℕ) : 0 ≤ ampDE m p := Real.sqrt_nonneg _

/-- The Fejér amplitudes are at most `e^m`. -/
lemma ampDE_le {m p : ℕ} (hp : p ∈ primeWindowDE m) : ampDE m p ≤ Real.exp 1 ^ m := by
  obtain ⟨hω0, hω1⟩ := omegaDE_bounds hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_primeWindowDE hp).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : Real.log p ≤ p := Real.log_le_self hp0.le
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hpi : 3 ≤ Real.pi := Real.pi_gt_three.le
  have h2m : (1 : ℝ) ≤ Real.exp 1 ^ m := one_le_pow₀ one_le_exp_one
  have hΩ : (0 : ℝ) < Real.exp 1 ^ m := by positivity
  have hf0 : 0 ≤ 1 - omegaDE m p / Real.exp 1 ^ m := by
    rw [sub_nonneg, div_le_one hΩ]; exact hω1
  have hf1 : 1 - omegaDE m p / Real.exp 1 ^ m ≤ 1 := by
    have := div_nonneg hω0 hΩ.le; linarith
  have hX0 : 0 ≤ 2 * Real.exp 1 ^ m * Real.log p / (Real.pi * p) := by positivity
  have hX : 2 * Real.exp 1 ^ m * Real.log p / (Real.pi * p) ≤ (Real.exp 1 ^ m) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hA : 2 * Real.exp 1 ^ m * Real.log p ≤ 2 * Real.exp 1 ^ m * p :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hB : (2 : ℝ) ≤ Real.exp 1 ^ m * Real.pi := by nlinarith
    have hB' : 2 * Real.exp 1 ^ m * p ≤ (Real.exp 1 ^ m * Real.pi) * (Real.exp 1 ^ m * p) := by
      have := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ Real.exp 1 ^ m * p)
      linarith
    nlinarith
  unfold ampDE
  calc Real.sqrt (2 * Real.exp 1 ^ m * Real.log p / (Real.pi * p) *
        (1 - omegaDE m p / Real.exp 1 ^ m))
      ≤ Real.sqrt ((Real.exp 1 ^ m) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have := mul_le_mul_of_nonneg_left hf1 hX0
        linarith
    _ = Real.exp 1 ^ m := Real.sqrt_sq hΩ.le

/-! ### The band sums -/

lemma MbandDE_nonneg (m : ℕ) : 0 ≤ MbandDE m :=
  Finset.sum_nonneg fun p _ => ampDE_nonneg m p

lemma ΛbandDE_nonneg (m : ℕ) : 0 ≤ ΛbandDE m :=
  Finset.sum_nonneg fun p _ => mul_nonneg (ampDE_nonneg m p) (abs_nonneg _)

lemma MmaxDE_nonneg (Y : ℕ) : 0 ≤ MmaxDE Y :=
  Finset.sum_nonneg fun m _ => MbandDE_nonneg m

lemma ΛmaxDE_nonneg (Y : ℕ) : 0 ≤ ΛmaxDE Y :=
  Finset.sum_nonneg fun m _ => ΛbandDE_nonneg m

lemma MbandDE_le_MmaxDE {Y m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ mY Y) : MbandDE m ≤ MmaxDE Y :=
  Finset.single_le_sum (f := MbandDE) (fun k _ => MbandDE_nonneg k) (Finset.mem_Icc.mpr ⟨h1, hm⟩)

lemma ΛbandDE_le_ΛmaxDE {Y m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ mY Y) : ΛbandDE m ≤ ΛmaxDE Y :=
  Finset.single_le_sum (f := ΛbandDE) (fun k _ => ΛbandDE_nonneg k) (Finset.mem_Icc.mpr ⟨h1, hm⟩)

lemma MbandDE_le (m : ℕ) : MbandDE m ≤ 15 * 2 ^ ((8 * m) ^ 2) * Real.exp 1 ^ m := by
  unfold MbandDE
  calc ∑ p ∈ primeWindowDE m, ampDE m p
      ≤ ∑ _p ∈ primeWindowDE m, Real.exp 1 ^ m := Finset.sum_le_sum fun p hp => ampDE_le hp
    _ = (primeWindowDE m).card * Real.exp 1 ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 15 * 2 ^ ((8 * m) ^ 2) * Real.exp 1 ^ m :=
        mul_le_mul_of_nonneg_right (card_primeWindowDE_le m) (by positivity)

lemma ΛbandDE_le (m : ℕ) :
    ΛbandDE m ≤ 15 * 2 ^ ((8 * m) ^ 2) * Real.exp 1 ^ m * Real.exp 1 ^ m := by
  unfold ΛbandDE
  calc ∑ p ∈ primeWindowDE m, ampDE m p * |omegaDE m p|
      ≤ ∑ _p ∈ primeWindowDE m, Real.exp 1 ^ m * Real.exp 1 ^ m :=
        Finset.sum_le_sum fun p hp => mul_le_mul (ampDE_le hp) (abs_omegaDE_le hp)
          (abs_nonneg _) (by positivity)
    _ = (primeWindowDE m).card * (Real.exp 1 ^ m * Real.exp 1 ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 15 * 2 ^ ((8 * m) ^ 2) * (Real.exp 1 ^ m * Real.exp 1 ^ m) :=
        mul_le_mul_of_nonneg_right (card_primeWindowDE_le m) (by positivity)
    _ = _ := by ring

/-- A cosine sum over the primes of band `m` with coefficients dominated by `α_p` is continuous,
bounded by `MbandDE m` and `ΛbandDE m`-Lipschitz. -/
lemma cosSumDE_bounds (m : ℕ) (a : ℕ → ℝ) (ha : ∀ p, |a p| ≤ ampDE m p) :
    Continuous (fun y => ∑ p ∈ primeWindowDE m, a p * Real.cos (omegaDE m p * y)) ∧
    (∀ y, |∑ p ∈ primeWindowDE m, a p * Real.cos (omegaDE m p * y)| ≤ MbandDE m) ∧
    ∀ x y, |(∑ p ∈ primeWindowDE m, a p * Real.cos (omegaDE m p * x)) -
      ∑ p ∈ primeWindowDE m, a p * Real.cos (omegaDE m p * y)| ≤ ΛbandDE m * |x - y| := by
  obtain ⟨hc, hb, hl⟩ := cosineSum_bounds (primeWindowDE m) a (omegaDE m)
  refine ⟨hc, fun y => (hb y).trans (Finset.sum_le_sum fun p _ => ha p), fun x y => ?_⟩
  refine (hl x y).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (ha p) (abs_nonneg _)

lemma abs_ampV_le (m p : ℕ) : |ampV m p| ≤ ampDE m p := by
  unfold ampV
  split_ifs
  · rw [abs_of_nonneg (ampDE_nonneg m p)]
  · rw [abs_zero]; exact ampDE_nonneg m p

lemma abs_ampW_le (m p : ℕ) : |ampW m p| ≤ ampDE m p := by
  unfold ampW
  split_ifs
  · rw [abs_of_nonneg (ampDE_nonneg m p)]
  · rw [abs_zero]; exact ampDE_nonneg m p

lemma V0DE_eq (m : ℕ) :
    V0DE m = fun y => ∑ p ∈ primeWindowDE m, ampV m p * Real.cos (omegaDE m p * y) := by
  funext y
  unfold V0DE noiseV
  rw [← Finset.sum_coe_sort (primeWindowDE m)]
  simp

lemma W0DE_eq (m : ℕ) :
    W0DE m = fun y => ∑ p ∈ primeWindowDE m, ampW m p * Real.cos (omegaDE m p * y) := by
  funext y
  unfold W0DE noiseW
  rw [← Finset.sum_coe_sort (primeWindowDE m)]
  simp

lemma V0DE_bounds (m : ℕ) :
    Continuous (V0DE m) ∧ (∀ y, |V0DE m y| ≤ MbandDE m) ∧
      ∀ x y, |V0DE m x - V0DE m y| ≤ ΛbandDE m * |x - y| := by
  rw [V0DE_eq]; exact cosSumDE_bounds m _ (abs_ampV_le m)

lemma W0DE_bounds (m : ℕ) :
    Continuous (W0DE m) ∧ (∀ y, |W0DE m y| ≤ MbandDE m) ∧
      ∀ x y, |W0DE m x - W0DE m y| ≤ ΛbandDE m * |x - y| := by
  rw [W0DE_eq]; exact cosSumDE_bounds m _ (abs_ampW_le m)

/-! ### Cell potentials -/

/-- **A band-by-band potential cut off at `Y` is a cell potential**, with constants dominating
those of the bands `1 ≤ m ≤ mY Y` (the new band is constant on unit cells and at most `mY Y`). -/
theorem cellPot_bandCut {P : ℕ → ℝ → ℝ} {Bf Mf Λf : ℕ → ℝ} (Y : ℕ) {B M Λ : ℝ}
    (hP : ∀ m, LatticePrune.CellPot (P m) (Bf m) (Mf m) (Λf m))
    (hB : ∀ m, 1 ≤ m → m ≤ mY Y → Bf m ≤ B)
    (hM : ∀ m, 1 ≤ m → m ≤ mY Y → Mf m ≤ M)
    (hΛ : ∀ m, 1 ≤ m → m ≤ mY Y → Λf m ≤ Λ)
    (hB0 : 0 ≤ B) (hM0 : 0 ≤ M) (hΛ0 : 0 ≤ Λ) :
    LatticePrune.CellPot (bandCut P Y) B M Λ := by
  have hband : ∀ y : ℝ, y < Y → 1 ≤ bandScale y ∧ bandScale y ≤ mY Y :=
    fun y hy => ⟨one_le_bandScale y, bandScale_le_mY hy⟩
  refine ⟨?_, ?_, ?_, ?_, hΛ0⟩
  · -- local integrability: a finite sum of indicators of the band potentials
    set S : ℕ → Set ℝ := fun m => {y | y < Y ∧ bandScale y = m}
    have hS : ∀ m, MeasurableSet (S m) := by
      intro m
      have : S m = Set.Iio (Y : ℝ) ∩ Int.floor ⁻¹' {n : ℤ | bandScale (n : ℝ) = m} := by
        ext y
        simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iio, Set.mem_preimage]
        rw [bandScale_eq_of_floor_eq (Int.floor_intCast ⌊y⌋).symm]
      rw [this]
      exact measurableSet_Iio.inter
        (Int.measurable_floor (Set.to_countable _).measurableSet)
    have heq : bandCut P Y = fun y => ∑ m ∈ Finset.Icc 1 (mY Y), (S m).indicator (P m) y := by
      funext y
      by_cases hy : y < Y
      · rw [Finset.sum_eq_single (bandScale y)]
        · rw [Set.indicator_of_mem (show y ∈ S (bandScale y) from ⟨hy, rfl⟩)]
          simp [bandCut, hy]
        · intro m _ hm
          exact Set.indicator_of_notMem (fun h => hm h.2.symm) _
        · intro h
          exact absurd (Finset.mem_Icc.mpr (hband y hy)) h
      · simp only [bandCut, hy, ↓reduceIte]
        refine (Finset.sum_eq_zero fun m _ => ?_).symm
        exact Set.indicator_of_notMem (fun h => hy h.1) _
    rw [heq]
    exact locallyIntegrable_finsetSum _ fun m _ => (hP m).locInt.indicator (hS m)
  · -- the pruning bound on every cell
    intro n y' hy' y'' hy''
    by_cases hn : n < (Y : ℤ)
    · set m := bandScale (n : ℝ)
      have hmem : ∀ x ∈ Set.Ico (n : ℝ) (n + 1), bandCut P Y x = P m x := by
        intro x hx
        have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr hx
        have hxY : x < Y := by
          have : (n : ℝ) + 1 ≤ Y := by exact_mod_cast hn
          linarith [hx.2]
        simp only [bandCut, hxY, ↓reduceIte]
        rw [bandScale_eq_of_floor_eq (show ⌊x⌋ = ⌊(n : ℝ)⌋ by rw [hfl, Int.floor_intCast])]
      have hsub : ∀ x ∈ Set.uIoc y' y'', x ≠ (n : ℝ) + 1 → x ∈ Set.Ico (n : ℝ) (n + 1) := by
        intro x hx hne
        have hx' := Set.uIcc_subset_Icc hy' hy'' (Set.uIoc_subset_uIcc hx)
        exact ⟨hx'.1, lt_of_le_of_ne hx'.2 hne⟩
      have hae : ∀ᵐ x ∂volume, x ∉ ({(n : ℝ) + 1} : Set ℝ) :=
        (Set.countable_singleton _).ae_notMem volume
      rw [intervalIntegral.integral_congr_ae (g := P m)
        (hae.mono fun x hx hxI => hmem x (hsub x hxI fun h => hx (Set.mem_singleton_iff.mpr h)))]
      have hmY : m ≤ mY Y := bandScale_le_mY (by exact_mod_cast hn)
      exact ((hP m).pruned n y' hy' y'' hy'').trans (hB m (one_le_bandScale _) hmY)
    · have hzero : Set.EqOn (bandCut P Y) (fun _ => (0 : ℝ)) (Set.uIcc y' y'') := by
        intro x hx
        have hx' := Set.uIcc_subset_Icc hy' hy'' hx
        have : ¬ x < Y := by
          have : (Y : ℝ) ≤ n := by exact_mod_cast not_lt.mp hn
          linarith [hx'.1]
        simp [bandCut, this]
      rw [intervalIntegral.integral_congr hzero]
      simpa using hB0
  · intro y
    by_cases hy : y < Y
    · simp only [bandCut, hy, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hband y hy
      exact ((hP _).bdd y).trans (hM _ h1 h2)
    · simp only [bandCut, hy, ↓reduceIte, abs_zero]
      exact hM0
  · intro a t h
    have hiff : a < Y ↔ t < Y := by rw [lt_iff_floor_lt, lt_iff_floor_lt, h]
    by_cases ha : a < Y
    · have ht := hiff.mp ha
      simp only [bandCut, ha, ht, ↓reduceIte]
      rw [bandScale_eq_of_floor_eq h]
      obtain ⟨h1, h2⟩ := hband t ht
      refine ((hP _).lip a t h).trans ?_
      exact mul_le_mul_of_nonneg_right (hΛ _ h1 h2) (abs_nonneg _)
    · have ht : ¬ t < Y := fun h' => ha (hiff.mpr h')
      simp only [bandCut, ha, ht, ↓reduceIte, sub_zero, abs_zero]
      exact mul_nonneg hΛ0 (abs_nonneg _)

/-- **The cut-off site + bond potential `(V + W)/√2` is a cell potential.** -/
theorem cellPot_VWcut {C : ℝ} (hC : -1 ≤ C) (Y : ℕ) :
    LatticePrune.CellPot (VWcut C Y) (√2 * CornerInputs.Bmax C Y) (√2 * MmaxDE Y)
      (√2 * ΛmaxDE Y) := by
  set P : ℕ → ℝ → ℝ := fun m y =>
    (prune (V0DE m) (Bband C m) y + prune (W0DE m) (Bband C m) y) / √2
  have hband : ∀ m, LatticePrune.CellPot (P m) ((Bband C m + Bband C m) / √2)
      ((MbandDE m + MbandDE m) / √2) ((ΛbandDE m + ΛbandDE m) / √2) := fun m => by
    have hB : 0 ≤ Bband C m := by
      unfold Bband; have := Real.sqrt_nonneg (m : ℝ); nlinarith
    obtain ⟨hc, hb, hl⟩ := V0DE_bounds m
    obtain ⟨hc', hb', hl'⟩ := W0DE_bounds m
    exact cellPot_add_div (LatticePrune.cellPot_prune hc hb hl hB)
      (LatticePrune.cellPot_prune hc' hb' hl' hB) (by positivity)
  have e : VWcut C Y = bandCut P Y := rfl
  have hs : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  rw [e]
  refine cellPot_bandCut Y hband (fun m _ hm => ?_) (fun m h1 hm => ?_) (fun m h1 hm => ?_)
    ?_ (mul_nonneg hs (MmaxDE_nonneg Y)) (mul_nonneg hs (ΛmaxDE_nonneg Y))
  · rw [add_self_div_sqrt_two]
    exact mul_le_mul_of_nonneg_left (Bband_le_Bmax hC hm) hs
  · rw [add_self_div_sqrt_two]
    exact mul_le_mul_of_nonneg_left (MbandDE_le_MmaxDE h1 hm) hs
  · rw [add_self_div_sqrt_two]
    exact mul_le_mul_of_nonneg_left (ΛbandDE_le_ΛmaxDE h1 hm) hs
  · refine mul_nonneg hs ?_
    unfold Bmax Bband
    have := Real.sqrt_nonneg ((mY Y : ℕ) : ℝ)
    nlinarith

/-! ### Pointwise bounds and the couplings -/

lemma abs_paperVDE_le {C : ℝ} (_hC : -1 ≤ C) {Y : ℕ} {y : ℝ} (hy : y < Y) :
    |TridiagE.paperVDE C y| ≤ MmaxDE Y := by
  obtain ⟨-, hb, -⟩ := V0DE_bounds (bandScale y)
  exact (LatticePrune.abs_prune_le hb y).trans
    (MbandDE_le_MmaxDE (one_le_bandScale y) (bandScale_le_mY hy))

lemma abs_paperWDE_le {C : ℝ} (_hC : -1 ≤ C) {Y : ℕ} {y : ℝ} (hy : y < Y) :
    |TridiagE.paperWDE C y| ≤ MmaxDE Y := by
  obtain ⟨-, hb, -⟩ := W0DE_bounds (bandScale y)
  exact (LatticePrune.abs_prune_le hb y).trans
    (MbandDE_le_MmaxDE (one_le_bandScale y) (bandScale_le_mY hy))

/-- site + 2·bond coupling is the lattice potential of `VWcut` -/
theorem siteCoup_add_bondCoup {C : ℝ} {L : ℕ} (hL : 4 ≤ L) (j : ℕ) (hj : j < L) :
    TridiagE.siteCoupDE C L j + 2 * TridiagE.bondCoupDE C L j =
      latticePot L (VWcut C L) j := by
  unfold siteCoupDE bondCoupDE latticePot VWcut
  rw [ySite_eq]
  simp only [ycoord_lt hL hj, ↓reduceIte]
  have h2 : (0 : ℝ) < √2 := by positivity
  field_simp

lemma abs_siteCoupDE_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : 4 ≤ L) {j : ℕ} (hj : j < L) :
    |TridiagE.siteCoupDE C L j| ≤ ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) * MmaxDE L := by
  unfold siteCoupDE
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact mul_le_mul_of_nonneg_left (abs_paperVDE_le hC (ycoord_lt hL hj))
    (Real.rpow_nonneg (by positivity) _)

lemma abs_bondCoupDE_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : 4 ≤ L) {j : ℕ} (hj : j < L) :
    |TridiagE.bondCoupDE C L j| ≤ ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 * MmaxDE L := by
  unfold bondCoupDE
  have h0 : 0 ≤ ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (by norm_num)
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (abs_paperWDE_le hC (ycoord_lt hL hj)) h0

/-! ### Largeness -/

/-- `e^M ≤ 2^M · 2^M`. -/
lemma ePow_le_two_pow_mul (M : ℕ) : Real.exp 1 ^ M ≤ (2 : ℝ) ^ M * 2 ^ M := by
  calc Real.exp 1 ^ M ≤ 4 ^ M := ePow_le_four_pow M
    _ = 2 ^ M * 2 ^ M := by rw [← mul_pow]; norm_num

/-- largeness for `L ≥ 2^512` (strong form: the caller needs margin) -/
theorem MmaxDE_le {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    1000 * MmaxDE L ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by
  obtain ⟨hM1, hML⟩ := mY_spec hL
  set M := mY L
  have hmono : ∀ k ∈ Finset.Icc 1 M, (15 : ℝ) * 2 ^ ((8 * k) ^ 2) * Real.exp 1 ^ k ≤
      15 * 2 ^ ((8 * M) ^ 2) * Real.exp 1 ^ M := by
    intro k hk
    obtain ⟨_, hkM⟩ := Finset.mem_Icc.mp hk
    have h1 : (2 : ℝ) ^ ((8 * k) ^ 2) ≤ 2 ^ ((8 * M) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    have h2 : Real.exp 1 ^ k ≤ Real.exp 1 ^ M := ePow_mono hkM
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  have hsum : MmaxDE L ≤ M * (15 * 2 ^ ((8 * M) ^ 2) * Real.exp 1 ^ M) := by
    unfold MmaxDE
    refine le_trans (Finset.sum_le_sum fun k _ => MbandDE_le k) ?_
    exact sum_Icc_le_card_mul (fun k => 15 * 2 ^ ((8 * k) ^ 2) * Real.exp 1 ^ k) hmono
  have hMpow : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hME : (M : ℝ) * Real.exp 1 ^ M ≤ 2 ^ M * (2 ^ M * 2 ^ M) :=
    mul_le_mul hMpow (ePow_le_two_pow_mul M) (by positivity) (by positivity)
  set N₁ := 14 + (8 * M) ^ 2 + 3 * M
  have hN : 6 * N₁ ≤ (8 * M) ^ 3 := by
    have h2 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by norm_num)
    have h1 : M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) M
    have h0 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM1
    simp only [N₁, mul_pow]
    omega
  have hbound : 1000 * MmaxDE L ≤ (2 : ℝ) ^ N₁ := by
    have h2 : (1000 : ℝ) * (M * (15 * 2 ^ ((8 * M) ^ 2) * Real.exp 1 ^ M)) ≤ 2 ^ N₁ := by
      have e : (2 : ℝ) ^ N₁ = 2 ^ 14 * 2 ^ ((8 * M) ^ 2) * (2 ^ M * (2 ^ M * 2 ^ M)) := by
        simp only [N₁, pow_add]; ring
      rw [e]
      have hP : (0 : ℝ) ≤ 2 ^ ((8 * M) ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_left hME hP
      have e2 : (1000 : ℝ) * (M * (15 * 2 ^ ((8 * M) ^ 2) * Real.exp 1 ^ M)) =
          15000 * (2 ^ ((8 * M) ^ 2) * (M * Real.exp 1 ^ M)) := by ring
      rw [e2]
      have h3 : (0 : ℝ) ≤ 2 ^ ((8 * M) ^ 2) * (2 ^ M * (2 ^ M * 2 ^ M)) := by positivity
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1000)]
  have hsix : ((2 : ℝ) ^ N₁) ^ 6 ≤ L := by
    rw [← pow_mul]
    calc (2 : ℝ) ^ (N₁ * 6) ≤ 2 ^ ((8 * M) ^ 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ L := hML
  exact hbound.trans (sixth_root_le hsix)

/-- The Lipschitz largeness condition for `L ≥ 2^512`. -/
theorem ΛmaxDE_le {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    1000 * ΛmaxDE L ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by
  obtain ⟨hM1, hML⟩ := mY_spec hL
  set M := mY L
  have hmono : ∀ k ∈ Finset.Icc 1 M,
      (15 : ℝ) * 2 ^ ((8 * k) ^ 2) * Real.exp 1 ^ k * Real.exp 1 ^ k ≤
        15 * 2 ^ ((8 * M) ^ 2) * Real.exp 1 ^ M * Real.exp 1 ^ M := by
    intro k hk
    obtain ⟨_, hkM⟩ := Finset.mem_Icc.mp hk
    have h1 : (2 : ℝ) ^ ((8 * k) ^ 2) ≤ 2 ^ ((8 * M) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    have h2 : Real.exp 1 ^ k ≤ Real.exp 1 ^ M := ePow_mono hkM
    have := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h2
      (by positivity) (by positivity)
    nlinarith
  have hsum : ΛmaxDE L ≤ M * (15 * 2 ^ ((8 * M) ^ 2) * Real.exp 1 ^ M * Real.exp 1 ^ M) := by
    unfold ΛmaxDE
    refine le_trans (Finset.sum_le_sum fun k _ => ΛbandDE_le k) ?_
    exact sum_Icc_le_card_mul
      (fun k => 15 * 2 ^ ((8 * k) ^ 2) * Real.exp 1 ^ k * Real.exp 1 ^ k) hmono
  have hMpow : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hEE : Real.exp 1 ^ M * Real.exp 1 ^ M ≤ (2 ^ M * 2 ^ M) * (2 ^ M * 2 ^ M) :=
    mul_le_mul (ePow_le_two_pow_mul M) (ePow_le_two_pow_mul M) (by positivity) (by positivity)
  have hME : (M : ℝ) * (Real.exp 1 ^ M * Real.exp 1 ^ M) ≤
      2 ^ M * ((2 ^ M * 2 ^ M) * (2 ^ M * 2 ^ M)) :=
    mul_le_mul hMpow hEE (by positivity) (by positivity)
  set N₁ := 14 + (8 * M) ^ 2 + 5 * M
  have hN : 6 * N₁ ≤ (8 * M) ^ 3 := by
    have h2 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by norm_num)
    have h1 : M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) M
    have h0 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM1
    simp only [N₁, mul_pow]
    omega
  have hbound : 1000 * ΛmaxDE L ≤ (2 : ℝ) ^ N₁ := by
    have h2 : (1000 : ℝ) * (M * (15 * 2 ^ ((8 * M) ^ 2) * Real.exp 1 ^ M * Real.exp 1 ^ M)) ≤
        2 ^ N₁ := by
      have e : (2 : ℝ) ^ N₁ =
          2 ^ 14 * 2 ^ ((8 * M) ^ 2) * (2 ^ M * ((2 ^ M * 2 ^ M) * (2 ^ M * 2 ^ M))) := by
        simp only [N₁, pow_add]; ring
      rw [e]
      have hP : (0 : ℝ) ≤ 2 ^ ((8 * M) ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_left hME hP
      have e2 : (1000 : ℝ) * (M * (15 * 2 ^ ((8 * M) ^ 2) * Real.exp 1 ^ M * Real.exp 1 ^ M)) =
          15000 * (2 ^ ((8 * M) ^ 2) * (M * (Real.exp 1 ^ M * Real.exp 1 ^ M))) := by ring
      rw [e2]
      have h3 : (0 : ℝ) ≤ 2 ^ ((8 * M) ^ 2) * (2 ^ M * ((2 ^ M * 2 ^ M) * (2 ^ M * 2 ^ M))) := by
        positivity
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1000)]
  have hsix : ((2 : ℝ) ^ N₁) ^ 6 ≤ L := by
    rw [← pow_mul]
    calc (2 : ℝ) ^ (N₁ * 6) ≤ 2 ^ ((8 * M) ^ 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ L := hML
  exact hbound.trans (sixth_root_le hsix)

end MellinAveraging.TridiagE.BondNoise

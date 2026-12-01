import Mathlib
import MellinAveraging.TridiagDE.Model
import MellinAveraging.WhiteNoiseLimit.CornerBounds

/-!
# Band bounds for the site + bond corner

The corner of `TridiagDE.Model` carries two pruned prime potentials, the site field `V`
(`paperVDE`) and the bond field `W` (`paperWDE`); in band `m` both are cosine sums over the
primes of `primeWindowDE m` with the Fejér amplitudes `ampDE m p` and frequencies `omegaDE m p`.
This file collects the elementary deterministic facts about them, in the form used for the
diagonal-only corner in `WhiteNoiseLimit.CornerInputs` / `CornerBounds`:

* amplitudes and frequencies: on its window `0 ≤ ω_p ≤ 2^m` and `0 ≤ α_p ≤ 2^m`, the window has
  at most `15 · 2^{(8m)²}` primes (`MbandDE_le`, `ΛbandDE_le`);
* `V₀`, `W₀` of band `m` are continuous, bounded by `MbandDE m` and `ΛbandDE m`-Lipschitz;
* `cellPot_VWcut`: the combination `(V + W)/√2` cut off at `Y` is a cell potential with constants
  `√2 Bmax`, `√2 MmaxDE`, `√2 ΛmaxDE` (pruning bounds add, both bands are cut on the same cells);
* `siteCoup_add_bondCoup`: `U_j + 2 B_j` is the lattice potential of `VWcut C L` (this is the
  combination entering the energy bound through the bond–site identity);
* pointwise bounds on `V`, `W`, `U_j`, `B_j` by `MmaxDE`;
* largeness: `1000 MmaxDE L ≤ L^{1/6}` and `1000 ΛmaxDE L ≤ L^{1/6}` for `L ≥ 2^{512}`.
-/

open MeasureTheory Finset

noncomputable section

namespace MellinAveraging.BondNoise

open MellinAveraging.CornerPhase MellinAveraging.EdgeOperator MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerInputs MellinAveraging.TridiagDE

/-! ### Definitions -/

/-- amplitude and Lipschitz sums of band `m` over all its primes -/
def MbandDE (m : ℕ) : ℝ := ∑ p ∈ TridiagDE.primeWindowDE m, TridiagDE.ampDE m p

/-- The Lipschitz sum of band `m`: `Σ_p α_p |ω_p|` over site and bond primes. -/
def ΛbandDE (m : ℕ) : ℝ :=
  ∑ p ∈ TridiagDE.primeWindowDE m, TridiagDE.ampDE m p * |TridiagDE.omegaDE m p|

/-- The amplitude sum over all bands below `Y`. -/
def MmaxDE (Y : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 (CornerInputs.mY Y), MbandDE m

/-- The Lipschitz sum over all bands below `Y`. -/
def ΛmaxDE (Y : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 (CornerInputs.mY Y), ΛbandDE m

/-- the combined site+bond potential `(V + W)/√2`, cut off at `Y` -/
def VWcut (C : ℝ) (Y : ℕ) (y : ℝ) : ℝ :=
  if y < Y then (TridiagDE.paperVDE C y + TridiagDE.paperWDE C y) / √2 else 0

/-- A potential given band by band (`P m` on the cells of band `m`), cut off at `Y`. -/
def bandCut (P : ℕ → ℝ → ℝ) (Y : ℕ) (y : ℝ) : ℝ := if y < Y then P (bandScale y) y else 0

/-! ### Windows, frequencies, amplitudes -/

lemma mem_primeWindowW_bounds {m p : ℕ} (hp : p ∈ primeWindowW m) :
    (4 : ℝ) * 2 ^ ((8 * m) ^ 2) < p ∧ (p : ℝ) ≤ Real.exp 1 * (4 * 2 ^ ((8 * m) ^ 2)) := by
  unfold primeWindowW at hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, -⟩ := hp
  refine ⟨by exact_mod_cast h1, ?_⟩
  have := (Nat.le_floor_iff (by positivity)).mp h2
  exact this.trans_eq (by ring)

lemma prime_of_mem_primeWindowDE {m p : ℕ} (hp : p ∈ primeWindowDE m) : p.Prime := by
  unfold primeWindowDE PrimeNoise.primeWindow primeWindowW at hp
  rcases Finset.mem_union.mp hp with h | h
  · exact (Finset.mem_filter.mp h).2
  · exact (Finset.mem_filter.mp h).2

/-- A frequency `Ω log(p/Q)` with `Q < p ≤ eQ` lies in `[0, Ω]`. -/
lemma omega_mem_Icc {Ω Q : ℝ} (hΩ : 0 ≤ Ω) (hQ : 0 < Q) {p : ℕ} (h1 : Q < p)
    (h2 : (p : ℝ) ≤ Real.exp 1 * Q) :
    0 ≤ PrimeNoise.omega Ω Q p ∧ PrimeNoise.omega Ω Q p ≤ Ω := by
  have hr1 : 1 ≤ (p : ℝ) / Q := by rw [le_div_iff₀ hQ, one_mul]; exact h1.le
  have hr2 : (p : ℝ) / Q ≤ Real.exp 1 := by rw [div_le_iff₀ hQ]; exact h2
  have hl0 : 0 ≤ Real.log ((p : ℝ) / Q) := Real.log_nonneg hr1
  have hl1 : Real.log ((p : ℝ) / Q) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by linarith)]; exact hr2
  unfold PrimeNoise.omega
  exact ⟨mul_nonneg hΩ hl0, by nlinarith⟩

lemma omegaDE_bounds {m p : ℕ} (hp : p ∈ primeWindowDE m) :
    0 ≤ omegaDE m p ∧ omegaDE m p ≤ 2 ^ m := by
  have hΩ : (0 : ℝ) ≤ 2 ^ m := by positivity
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

lemma abs_omegaDE_le {m p : ℕ} (hp : p ∈ primeWindowDE m) : |omegaDE m p| ≤ 2 ^ m := by
  obtain ⟨h0, h1⟩ := omegaDE_bounds hp
  rw [abs_of_nonneg h0]; exact h1

lemma ampDE_nonneg (m p : ℕ) : 0 ≤ ampDE m p := Real.sqrt_nonneg _

/-- The Fejér amplitudes are at most `2^m`. -/
lemma ampDE_le {m p : ℕ} (hp : p ∈ primeWindowDE m) : ampDE m p ≤ 2 ^ m := by
  obtain ⟨hω0, hω1⟩ := omegaDE_bounds hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_primeWindowDE hp).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : Real.log p ≤ p := Real.log_le_self hp0.le
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hpi : 3 ≤ Real.pi := Real.pi_gt_three.le
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hΩ : (0 : ℝ) < 2 ^ m := by positivity
  have hf0 : 0 ≤ 1 - omegaDE m p / 2 ^ m := by
    rw [sub_nonneg, div_le_one hΩ]; exact hω1
  have hf1 : 1 - omegaDE m p / 2 ^ m ≤ 1 := by
    have := div_nonneg hω0 hΩ.le; linarith
  have hX0 : 0 ≤ 2 * (2 : ℝ) ^ m * Real.log p / (Real.pi * p) := by positivity
  have hX : 2 * (2 : ℝ) ^ m * Real.log p / (Real.pi * p) ≤ (2 ^ m) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hA : 2 * (2 : ℝ) ^ m * Real.log p ≤ 2 * 2 ^ m * p :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hB : (2 : ℝ) ≤ 2 ^ m * Real.pi := by nlinarith
    have hB' : 2 * (2 : ℝ) ^ m * p ≤ (2 ^ m * Real.pi) * (2 ^ m * p) := by
      have := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 ^ m * p)
      linarith
    nlinarith
  unfold ampDE
  calc Real.sqrt (2 * 2 ^ m * Real.log p / (Real.pi * p) * (1 - omegaDE m p / 2 ^ m))
      ≤ Real.sqrt ((2 ^ m) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have := mul_le_mul_of_nonneg_left hf1 hX0
        linarith
    _ = 2 ^ m := Real.sqrt_sq hΩ.le

lemma card_primeWindowW_le (m : ℕ) :
    ((primeWindowW m).card : ℝ) ≤ 12 * 2 ^ ((8 * m) ^ 2) := by
  unfold primeWindowW
  have h1 := Finset.card_filter_le (Finset.Ioc (4 * 2 ^ ((8 * m) ^ 2))
    ⌊4 * Real.exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊) Nat.Prime
  rw [Nat.card_Ioc] at h1
  have h3 : (⌊4 * Real.exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊ : ℝ) ≤
      4 * Real.exp 1 * 2 ^ ((8 * m) ^ 2) := Nat.floor_le (by positivity)
  have h4 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have h5 : (0 : ℝ) ≤ 2 ^ ((8 * m) ^ 2) := by positivity
  have : ((Finset.filter Nat.Prime (Finset.Ioc (4 * 2 ^ ((8 * m) ^ 2))
      ⌊4 * Real.exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊)).card : ℝ) ≤
      (⌊4 * Real.exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊ : ℝ) := by
    exact_mod_cast h1.trans (Nat.sub_le _ _)
  nlinarith

lemma card_primeWindowDE_le (m : ℕ) :
    ((primeWindowDE m).card : ℝ) ≤ 15 * 2 ^ ((8 * m) ^ 2) := by
  have hu := Finset.card_union_le (PrimeNoise.primeWindow m) (primeWindowW m)
  have h1 := card_primeWindow_le m
  have h2 := card_primeWindowW_le m
  unfold primeWindowDE
  calc ((PrimeNoise.primeWindow m ∪ primeWindowW m).card : ℝ)
      ≤ (PrimeNoise.primeWindow m).card + (primeWindowW m).card := by exact_mod_cast hu
    _ ≤ 15 * 2 ^ ((8 * m) ^ 2) := by linarith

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

lemma MbandDE_le (m : ℕ) : MbandDE m ≤ 15 * 2 ^ ((8 * m) ^ 2) * 2 ^ m := by
  unfold MbandDE
  calc ∑ p ∈ primeWindowDE m, ampDE m p
      ≤ ∑ _p ∈ primeWindowDE m, (2 : ℝ) ^ m := Finset.sum_le_sum fun p hp => ampDE_le hp
    _ = (primeWindowDE m).card * 2 ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 15 * 2 ^ ((8 * m) ^ 2) * 2 ^ m :=
        mul_le_mul_of_nonneg_right (card_primeWindowDE_le m) (by positivity)

lemma ΛbandDE_le (m : ℕ) : ΛbandDE m ≤ 15 * 2 ^ ((8 * m) ^ 2) * 2 ^ m * 2 ^ m := by
  unfold ΛbandDE
  calc ∑ p ∈ primeWindowDE m, ampDE m p * |omegaDE m p|
      ≤ ∑ _p ∈ primeWindowDE m, (2 : ℝ) ^ m * 2 ^ m :=
        Finset.sum_le_sum fun p hp => mul_le_mul (ampDE_le hp) (abs_omegaDE_le hp)
          (abs_nonneg _) (by positivity)
    _ = (primeWindowDE m).card * (2 ^ m * 2 ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 15 * 2 ^ ((8 * m) ^ 2) * (2 ^ m * 2 ^ m) :=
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

/-- The sum of two cell potentials, divided by `c > 0`, is a cell potential. -/
lemma cellPot_add_div {V W : ℝ → ℝ} {B M Λ B' M' Λ' c : ℝ}
    (hV : LatticePrune.CellPot V B M Λ) (hW : LatticePrune.CellPot W B' M' Λ') (hc : 0 < c) :
    LatticePrune.CellPot (fun y => (V y + W y) / c) ((B + B') / c) ((M + M') / c)
      ((Λ + Λ') / c) where
  locInt := by
    have := (hV.locInt.add hW.locInt).smul c⁻¹
    convert this using 1
    funext y
    simp [div_eq_inv_mul]
  pruned := by
    intro n y' hy' y'' hy''
    have hiV := intervalIntegrable_of_locallyIntegrable hV.locInt y' y''
    have hiW := intervalIntegrable_of_locallyIntegrable hW.locInt y' y''
    beta_reduce
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hiV hiW, abs_div,
      abs_of_pos hc]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (hV.pruned n y' hy' y'' hy'') (hW.pruned n y' hy' y'' hy''))) hc.le
  bdd := fun y => by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hV.bdd y) (hW.bdd y)))
      hc.le
  lip := fun a t h => by
    have h1 := hV.lip a t h
    have h2 := hW.lip a t h
    have hs : |V a + W a - (V t + W t)| ≤ (Λ + Λ') * |a - t| := by
      calc |V a + W a - (V t + W t)| = |(V a - V t) + (W a - W t)| := by ring_nf
        _ ≤ |V a - V t| + |W a - W t| := abs_add_le _ _
        _ ≤ Λ * |a - t| + Λ' * |a - t| := add_le_add h1 h2
        _ = (Λ + Λ') * |a - t| := by ring
    rw [← sub_div, abs_div, abs_of_pos hc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hs hc.le
  lip_nonneg := div_nonneg (add_nonneg hV.lip_nonneg hW.lip_nonneg) hc.le

/-- **A band-by-band potential cut off at `Y` is a cell potential**, with constants dominating
those of the bands `1 ≤ m ≤ mY Y` (the proof of `cellPot_Vcut`, for a general band family). -/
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

lemma add_self_div_sqrt_two (x : ℝ) : (x + x) / √2 = √2 * x := by
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [div_eq_iff h2.ne']
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-x) * this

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
    |TridiagDE.paperVDE C y| ≤ MmaxDE Y := by
  obtain ⟨-, hb, -⟩ := V0DE_bounds (bandScale y)
  exact (LatticePrune.abs_prune_le hb y).trans
    (MbandDE_le_MmaxDE (one_le_bandScale y) (bandScale_le_mY hy))

lemma abs_paperWDE_le {C : ℝ} (_hC : -1 ≤ C) {Y : ℕ} {y : ℝ} (hy : y < Y) :
    |TridiagDE.paperWDE C y| ≤ MmaxDE Y := by
  obtain ⟨-, hb, -⟩ := W0DE_bounds (bandScale y)
  exact (LatticePrune.abs_prune_le hb y).trans
    (MbandDE_le_MmaxDE (one_le_bandScale y) (bandScale_le_mY hy))

lemma ySite_eq (j : ℕ) : CorrelatedDiag.ySite j = ycoord ((j : ℝ) + 1) := rfl

/-- site + 2·bond coupling is the lattice potential of `VWcut` -/
theorem siteCoup_add_bondCoup {C : ℝ} {L : ℕ} (hL : 4 ≤ L) (j : ℕ) (hj : j < L) :
    TridiagDE.siteCoupDE C L j + 2 * TridiagDE.bondCoupDE C L j =
      latticePot L (VWcut C L) j := by
  unfold siteCoupDE bondCoupDE latticePot VWcut
  rw [ySite_eq]
  simp only [ycoord_lt hL hj, ↓reduceIte]
  have h2 : (0 : ℝ) < √2 := by positivity
  field_simp

lemma abs_siteCoupDE_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : 4 ≤ L) {j : ℕ} (hj : j < L) :
    |TridiagDE.siteCoupDE C L j| ≤ ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) * MmaxDE L := by
  unfold siteCoupDE
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact mul_le_mul_of_nonneg_left (abs_paperVDE_le hC (ycoord_lt hL hj))
    (Real.rpow_nonneg (by positivity) _)

lemma abs_bondCoupDE_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : 4 ≤ L) {j : ℕ} (hj : j < L) :
    |TridiagDE.bondCoupDE C L j| ≤ ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 * MmaxDE L := by
  unfold bondCoupDE
  have h0 : 0 ≤ ((L : ℝ) / ((j : ℝ) + 1)) ^ ((1 : ℝ) / 6) / 2 :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (by norm_num)
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (abs_paperWDE_le hC (ycoord_lt hL hj)) h0

/-! ### Largeness -/

lemma sixth_root_le {a : ℝ} {L : ℕ} (h : a ^ 6 ≤ L) : a ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by
  apply LatticePrune.le_of_pow_six_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [LatticePrune.rpow_sixth_pow_six (Nat.cast_nonneg _)]
  exact h

/-- largeness for `L ≥ 2^512` (strong form: the caller needs margin) -/
theorem MmaxDE_le {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    1000 * MmaxDE L ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by
  obtain ⟨hM1, hML⟩ := mY_spec hL
  set M := mY L
  have hmono : ∀ k ∈ Finset.Icc 1 M, (15 : ℝ) * 2 ^ ((8 * k) ^ 2) * 2 ^ k ≤
      15 * 2 ^ ((8 * M) ^ 2) * 2 ^ M := by
    intro k hk
    obtain ⟨_, hkM⟩ := Finset.mem_Icc.mp hk
    have h1 : (2 : ℝ) ^ ((8 * k) ^ 2) ≤ 2 ^ ((8 * M) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hkM
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  have hsum : MmaxDE L ≤ M * (15 * 2 ^ ((8 * M) ^ 2) * 2 ^ M) := by
    unfold MmaxDE
    refine le_trans (Finset.sum_le_sum fun k _ => MbandDE_le k) ?_
    exact sum_Icc_le_card_mul (fun k => 15 * 2 ^ ((8 * k) ^ 2) * 2 ^ k) hmono
  have hMpow : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self).le
  set N₁ := 14 + (8 * M) ^ 2 + 2 * M
  have hN : 6 * N₁ ≤ (8 * M) ^ 3 := by
    have h2 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by norm_num)
    have h1 : M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) M
    have h0 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM1
    simp only [N₁, mul_pow]
    omega
  have hbound : 1000 * MmaxDE L ≤ (2 : ℝ) ^ N₁ := by
    have h2 : (1000 : ℝ) * (M * (15 * 2 ^ ((8 * M) ^ 2) * 2 ^ M)) ≤ 2 ^ N₁ := by
      have e : (2 : ℝ) ^ N₁ = 2 ^ 14 * 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M := by
        simp only [N₁, pow_add, two_mul]; ring
      rw [e]
      have : (0 : ℝ) ≤ 2 ^ ((8 * M) ^ 2) * 2 ^ M := by positivity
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
  have hmono : ∀ k ∈ Finset.Icc 1 M, (15 : ℝ) * 2 ^ ((8 * k) ^ 2) * 2 ^ k * 2 ^ k ≤
      15 * 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M := by
    intro k hk
    obtain ⟨_, hkM⟩ := Finset.mem_Icc.mp hk
    have h1 : (2 : ℝ) ^ ((8 * k) ^ 2) ≤ 2 ^ ((8 * M) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hkM
    have := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h2
      (by positivity) (by positivity)
    nlinarith
  have hsum : ΛmaxDE L ≤ M * (15 * 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M) := by
    unfold ΛmaxDE
    refine le_trans (Finset.sum_le_sum fun k _ => ΛbandDE_le k) ?_
    exact sum_Icc_le_card_mul (fun k => 15 * 2 ^ ((8 * k) ^ 2) * 2 ^ k * 2 ^ k) hmono
  have hMpow : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self).le
  set N₁ := 14 + (8 * M) ^ 2 + 3 * M
  have hN : 6 * N₁ ≤ (8 * M) ^ 3 := by
    have h2 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by norm_num)
    have h1 : M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) M
    have h0 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM1
    simp only [N₁, mul_pow]
    omega
  have hbound : 1000 * ΛmaxDE L ≤ (2 : ℝ) ^ N₁ := by
    have h2 : (1000 : ℝ) * (M * (15 * 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M)) ≤ 2 ^ N₁ := by
      have e : (2 : ℝ) ^ N₁ = 2 ^ 14 * 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M * 2 ^ M := by
        simp only [N₁, pow_add]; ring
      rw [e]
      have : (0 : ℝ) ≤ 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M := by positivity
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1000)]
  have hsix : ((2 : ℝ) ^ N₁) ^ 6 ≤ L := by
    rw [← pow_mul]
    calc (2 : ℝ) ^ (N₁ * 6) ≤ 2 ^ ((8 * M) ^ 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ L := hML
  exact hbound.trans (sixth_root_le hsix)

end MellinAveraging.BondNoise

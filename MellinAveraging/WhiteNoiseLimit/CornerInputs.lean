import Mathlib
import MellinAveraging.CornerPhase
import MellinAveraging.WhiteNoiseLimit.LatticePrune
import MellinAveraging.WhiteNoiseLimit.Decoupling

/-!
# Inputs I1–I3 for the paper's corner `cornerZ` (§4.2)

`CornerPhase.lean` defines the rank-`L` corner: the free edge operator `paperEdgeOp L` plus
`diag U`, `U = cornerCoupling C L`, built from the paper's pruned prime potential `paperV C`
(the prime sum at the scale `m(y)` of the band containing `y`, pruned on unit cells at
`36(C+1)√m`), and the thermal product `cornerZ C β L`.

* **Identification** (`cornerCoupling_eq_cut`): `U_j = √2 (L/(j+1))^{1/6} V(y_{j+1})` is the
  lattice potential of `WhiteNoiseLimit.LatticePrune` for the cut-off potential `Vcut C L`
  (`paperV` below `y = L`, which contains every site of the corner).
* **Band structure** (`cellPot_Vcut`): `Vcut C Y` is a cell potential: on each unit cell it is
  the prime sum of one band (or `0`), so it is bounded by `Mmax Y`, `Λmax Y`-Lipschitz inside
  cells, pruned at `Bmax C Y = 36(C+1)√(mY Y)`, and locally integrable.
* **I1** (`norm_cornerZ_le`, `cornerZ_truncation`): for `|v| ≤ 2`,
  `|𝔷_L(v)| ≤ Π_a e^{t_a K} Tr e^{-t_a H₀/2}` with `K = 2(8B+3) + 8(576B²+1)`,
  `B = Bmax C L`, and `|𝔷_L(1) - Σ_{k≤d} 𝔷_k| ≤ 2^{-d} Π_a e^{t_a K} Tr e^{-t_a H₀/2}`, under the
  elementary largeness conditions `120 Mmax L ≤ L^{1/3}`, `6 Λmax L ≤ L^{1/3}`.
* **I2 + I3** (`cornerZ_localize`): the Taylor polynomial of `𝔷_L` of degree `d` is the
  near-site polynomial `sitePoly w d U^{near}` (`U^{near}` = `U` on the sites `j ≥ J`, `0`
  beyond the cut), with the word weights `w` of `thermalZ_word_expansion`, up to
  `2n L^{n-1} Σ_a D_a (1 + M Σ_a t_a)^d`, `M = √2 L^{1/6} Mmax L`, `D_a` the explicit Dirichlet
  decoupling bound of `paper_decoupling_airy`; `cornerZ_sitePoly` states this with the word
  weights. On good cells the near-site potential is the unpruned prime sum written in the
  phases of the rank edge (`nearPot_of_good`).
-/

open MeasureTheory Matrix NormedSpace Finset

noncomputable section

namespace MellinAveraging.WhiteNoiseLimit.CornerInputs

open MellinAveraging.CornerPhase MellinAveraging.EdgeOperator MellinAveraging.WhiteNoiseLimit

/-! ### Bands of the prime potential -/

/-- The prime sum of band `m` (no phases). -/
def V0band (m : ℕ) : ℝ → ℝ := primeNoise m 0

/-- The pruning threshold of band `m`. -/
def Bband (C : ℝ) (m : ℕ) : ℝ := 36 * (C + 1) * Real.sqrt m

/-- The amplitude sum of band `m`. -/
def Mband (m : ℕ) : ℝ := ∑ p ∈ PrimeNoise.primeWindow m, PrimeNoise.amp (2 ^ m) p

/-- The Lipschitz constant of band `m`. -/
def Λband (m : ℕ) : ℝ := ∑ p ∈ PrimeNoise.primeWindow m,
  PrimeNoise.amp (2 ^ m) p * |PrimeNoise.omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p|

lemma V0band_eq (m : ℕ) (y : ℝ) :
    V0band m y = ∑ p ∈ PrimeNoise.primeWindow m, PrimeNoise.amp (2 ^ m) p *
      Real.cos (PrimeNoise.omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p * y) := by
  unfold V0band primeNoise
  rw [← Finset.sum_coe_sort (PrimeNoise.primeWindow m)]
  simp

lemma V0band_bounds (m : ℕ) :
    Continuous (V0band m) ∧ (∀ y, |V0band m y| ≤ Mband m) ∧
      ∀ x y, |V0band m x - V0band m y| ≤ Λband m * |x - y| := by
  obtain ⟨hc, hb, hl⟩ := cosineSum_bounds (PrimeNoise.primeWindow m) (PrimeNoise.amp (2 ^ m))
    (PrimeNoise.omega (2 ^ m) (2 ^ ((8 * m) ^ 2)))
  have habs : ∀ p, |PrimeNoise.amp (2 ^ m) p| = PrimeNoise.amp (2 ^ m) p :=
    fun p => abs_of_nonneg (Real.sqrt_nonneg _)
  have he : V0band m = fun y => ∑ p ∈ PrimeNoise.primeWindow m, PrimeNoise.amp (2 ^ m) p *
      Real.cos (PrimeNoise.omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p * y) := funext (V0band_eq m)
  refine ⟨he ▸ hc, fun y => ?_, fun x y => ?_⟩
  · rw [he]
    have := hb y
    simp only [habs] at this
    exact this
  · rw [he]
    have := hl x y
    simp only [habs] at this
    exact this

lemma Mband_nonneg (m : ℕ) : 0 ≤ Mband m :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma Λband_nonneg (m : ℕ) : 0 ≤ Λband m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

/-- `paperV` is the pruned prime sum of the band of `y`. -/
lemma paperV_eq (C y : ℝ) :
    paperV C y = prune (V0band (bandScale y)) (Bband C (bandScale y)) y := rfl

lemma two_pow_le_iff_floor (N : ℕ) (a : ℝ) :
    (2 : ℝ) ^ N ≤ a ↔ ((2 : ℤ) ^ N) ≤ ⌊a⌋ := by
  rw [Int.le_floor]
  push_cast
  rfl

/-- The band depends only on the unit cell. -/
lemma bandScale_eq_of_floor_eq {a t : ℝ} (h : ⌊a⌋ = ⌊t⌋) : bandScale a = bandScale t := by
  have hN : ⌊a⌋₊ = ⌊t⌋₊ := by rw [← Int.floor_toNat, ← Int.floor_toNat, h]
  have hP : ∀ m, ((2 : ℝ) ^ ((8 * m) ^ 3) ≤ a) ↔ ((2 : ℝ) ^ ((8 * m) ^ 3) ≤ t) := fun m => by
    rw [two_pow_le_iff_floor, two_pow_le_iff_floor, h]
  unfold bandScale
  simp only [hN, hP]

lemma one_le_bandScale (y : ℝ) : 1 ≤ bandScale y := by
  unfold bandScale
  exact le_max_left _ _

/-- The largest band below `Y`. -/
def mY (Y : ℕ) : ℕ := by
  classical
  exact max 1 (Nat.findGreatest (fun m => (2 : ℝ) ^ ((8 * m) ^ 3) ≤ Y) Y)

lemma bandScale_le_mY {Y : ℕ} {y : ℝ} (hy : y < Y) : bandScale y ≤ mY Y := by
  classical
  unfold bandScale mY
  refine max_le_max le_rfl (Nat.findGreatest_mono (fun m hm => hm.trans hy.le) ?_)
  rcases le_or_gt y 0 with h0 | h0
  · rw [Nat.floor_of_nonpos h0]; exact Nat.zero_le _
  · exact Nat.le_of_lt_succ ((Nat.floor_lt h0.le).mpr (by push_cast; linarith))

/-- The global bounds below `Y`. -/
def Mmax (Y : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 (mY Y), Mband m
def Λmax (Y : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 (mY Y), Λband m
def Bmax (C : ℝ) (Y : ℕ) : ℝ := Bband C (mY Y)

lemma Mband_le_Mmax {Y : ℕ} {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ mY Y) : Mband m ≤ Mmax Y :=
  Finset.single_le_sum (f := Mband) (fun k _ => Mband_nonneg k) (Finset.mem_Icc.mpr ⟨h1, hm⟩)

lemma Λband_le_Λmax {Y : ℕ} {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ mY Y) : Λband m ≤ Λmax Y :=
  Finset.single_le_sum (f := Λband) (fun k _ => Λband_nonneg k) (Finset.mem_Icc.mpr ⟨h1, hm⟩)

lemma Bband_le_Bmax {C : ℝ} (hC : -1 ≤ C) {Y m : ℕ} (hm : m ≤ mY Y) : Bband C m ≤ Bmax C Y := by
  unfold Bmax Bband
  have : 0 ≤ 36 * (C + 1) := by linarith
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm)) this

/-- The paper's potential, cut off at the integer `Y` (above every site of the corner). -/
def Vcut (C : ℝ) (Y : ℕ) (y : ℝ) : ℝ := if y < Y then paperV C y else 0

lemma lt_iff_floor_lt (Y : ℕ) (a : ℝ) : a < Y ↔ ⌊a⌋ < (Y : ℤ) := by
  rw [Int.floor_lt]
  push_cast
  rfl

/-- **The cut-off potential is a cell potential.** -/
theorem cellPot_Vcut {C : ℝ} (hC : -1 ≤ C) (Y : ℕ) :
    LatticePrune.CellPot (Vcut C Y) (Bmax C Y) (Mmax Y) (Λmax Y) := by
  have hband : ∀ y : ℝ, y < Y → 1 ≤ bandScale y ∧ bandScale y ≤ mY Y :=
    fun y hy => ⟨one_le_bandScale y, bandScale_le_mY hy⟩
  have hcell : ∀ m, LatticePrune.CellPot (prune (V0band m) (Bband C m)) (Bband C m) (Mband m)
      (Λband m) := fun m => by
    obtain ⟨hc, hb, hl⟩ := V0band_bounds m
    exact LatticePrune.cellPot_prune hc hb hl (by unfold Bband; have := Real.sqrt_nonneg (m : ℝ); nlinarith)
  have hBmax0 : 0 ≤ Bmax C Y := by
    unfold Bmax Bband
    have := Real.sqrt_nonneg ((mY Y : ℕ) : ℝ)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- local integrability: a finite sum of indicators of pruned band potentials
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
    have heq : Vcut C Y = fun y => ∑ m ∈ Finset.Icc 1 (mY Y),
        (S m).indicator (prune (V0band m) (Bband C m)) y := by
      funext y
      by_cases hy : y < Y
      · rw [Finset.sum_eq_single (bandScale y)]
        · rw [Set.indicator_of_mem (show y ∈ S (bandScale y) from ⟨hy, rfl⟩)]
          simp [Vcut, hy, paperV_eq]
        · intro m _ hm
          exact Set.indicator_of_notMem (fun h => hm h.2.symm) _
        · intro h
          exact absurd (Finset.mem_Icc.mpr (hband y hy)) h
      · simp only [Vcut, hy, ↓reduceIte]
        refine (Finset.sum_eq_zero fun m _ => ?_).symm
        exact Set.indicator_of_notMem (fun h => hy h.1) _
    rw [heq]
    exact locallyIntegrable_finsetSum _ fun m _ => (hcell m).locInt.indicator (hS m)
  · -- the pruning bound on every cell
    intro n y' hy' y'' hy''
    by_cases hn : n < (Y : ℤ)
    · set m := bandScale (n : ℝ)
      have hmem : ∀ x ∈ Set.Ico (n : ℝ) (n + 1), Vcut C Y x = prune (V0band m) (Bband C m) x := by
        intro x hx
        have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr hx
        have hxY : x < Y := by
          have : (n : ℝ) + 1 ≤ Y := by exact_mod_cast hn
          linarith [hx.2]
        simp only [Vcut, hxY, ↓reduceIte, paperV_eq]
        rw [bandScale_eq_of_floor_eq (show ⌊x⌋ = ⌊(n : ℝ)⌋ by rw [hfl, Int.floor_intCast])]
      have hsub : ∀ x ∈ Set.uIoc y' y'', x ≠ (n : ℝ) + 1 → x ∈ Set.Ico (n : ℝ) (n + 1) := by
        intro x hx hne
        have hx' := Set.uIcc_subset_Icc hy' hy'' (Set.uIoc_subset_uIcc hx)
        exact ⟨hx'.1, lt_of_le_of_ne hx'.2 hne⟩
      have hae : ∀ᵐ x ∂volume, x ∉ ({(n : ℝ) + 1} : Set ℝ) :=
        (Set.countable_singleton _).ae_notMem volume
      rw [intervalIntegral.integral_congr_ae (g := prune (V0band m) (Bband C m))
        (hae.mono fun x hx hxI => hmem x (hsub x hxI fun h => hx (Set.mem_singleton_iff.mpr h)))]
      have hmY : m ≤ mY Y := bandScale_le_mY (by exact_mod_cast hn)
      exact ((hcell m).pruned n y' hy' y'' hy'').trans (Bband_le_Bmax hC hmY)
    · have hzero : Set.EqOn (Vcut C Y) (fun _ => (0 : ℝ)) (Set.uIcc y' y'') := by
        intro x hx
        have hx' := Set.uIcc_subset_Icc hy' hy'' hx
        have : ¬ x < Y := by
          have : (Y : ℝ) ≤ n := by exact_mod_cast not_lt.mp hn
          linarith [hx'.1]
        simp [Vcut, this]
      rw [intervalIntegral.integral_congr hzero]
      simpa using hBmax0
  · intro y
    by_cases hy : y < Y
    · simp only [Vcut, hy, ↓reduceIte, paperV_eq]
      obtain ⟨h1, h2⟩ := hband y hy
      exact ((hcell _).bdd y).trans (Mband_le_Mmax h1 h2)
    · simp only [Vcut, hy, ↓reduceIte, abs_zero]
      exact Finset.sum_nonneg fun m _ => Mband_nonneg m
  · intro a t h
    have hiff : a < Y ↔ t < Y := by rw [lt_iff_floor_lt, lt_iff_floor_lt, h]
    by_cases ha : a < Y
    · have ht := hiff.mp ha
      simp only [Vcut, ha, ht, ↓reduceIte, paperV_eq]
      rw [bandScale_eq_of_floor_eq h]
      obtain ⟨h1, h2⟩ := hband t ht
      refine ((hcell _).lip a t h).trans ?_
      exact mul_le_mul_of_nonneg_right (Λband_le_Λmax h1 h2) (abs_nonneg _)
    · have ht : ¬ t < Y := fun h' => ha (hiff.mpr h')
      simp only [Vcut, ha, ht, ↓reduceIte, sub_zero, abs_zero]
      exact mul_nonneg (Finset.sum_nonneg fun m _ => Λband_nonneg m) (abs_nonneg _)
  · exact Finset.sum_nonneg fun m _ => Λband_nonneg m

/-! ### The corner's coupling is the lattice potential of the cut-off potential -/

lemma cornerCoupling_eq (C : ℝ) (L : ℕ) (j : Fin L) :
    cornerCoupling C L j = latticePot L (paperV C) j := by
  unfold cornerCoupling cornerDiag latticePot CorrelatedDiag.cSite CorrelatedDiag.ySite ycoord
  have hj : (0 : ℝ) < ((j : ℕ) : ℝ) + 1 := by positivity
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [Real.div_rpow hL hj.le, show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hj.le]
  have : 0 < (((j : ℕ) : ℝ) + 1) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hj _
  field_simp

lemma ycoord_lt {L : ℕ} (hL : 4 ≤ L) {j : ℕ} (hj : j < L) : ycoord ((j : ℝ) + 1) < L := by
  unfold ycoord
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  have h1 : ((j : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ (L : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hj) (by norm_num)
  have hc : (3 : ℝ) / 2 < (L : ℝ) ^ ((1 : ℝ) / 3) := by
    by_contra hcon
    push Not at hcon
    have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hL0.le _) hcon 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le] at h3
    norm_num at h3
    have : (4 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hsplit : (L : ℝ) = (L : ℝ) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hpos : 0 < (L : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
  nlinarith

/-- **Identification**: the corner's coupling is the lattice potential of `Vcut C L`. -/
lemma cornerCoupling_eq_cut (C : ℝ) {L : ℕ} (hL : 4 ≤ L) (j : Fin L) :
    cornerCoupling C L j = latticePot L (Vcut C L) j := by
  rw [cornerCoupling_eq]
  unfold latticePot
  congr 1
  simp only [Vcut, ycoord_lt hL j.isLt, ↓reduceIte]

lemma abs_cornerCoupling_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : 4 ≤ L) (j : Fin L) :
    |cornerCoupling C L j| ≤ √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L := by
  rw [cornerCoupling_eq_cut C hL, latticePot, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hj : (1 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  have hdiv : (L : ℝ) / (((j : ℕ) : ℝ) + 1) ≤ L :=
    div_le_self (Nat.cast_nonneg L) hj
  have hr : ((L : ℝ) / (((j : ℕ) : ℝ) + 1)) ^ ((1 : ℝ) / 6) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
  have hV := (cellPot_Vcut hC L).bdd (ycoord (((j : ℕ) : ℝ) + 1))
  have hM0 := (cellPot_Vcut hC L).M_nonneg
  calc √2 * ((L : ℝ) / (((j : ℕ) : ℝ) + 1)) ^ ((1 : ℝ) / 6) * |Vcut C L (ycoord (((j : ℕ) : ℝ) + 1))|
      ≤ √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L := by
        apply mul_le_mul _ hV (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg 2)

/-! ### I1 for the corner -/

lemma paperTau_nonneg {b : ℝ} (hb : 0 ≤ b) (L : ℕ) : 0 ≤ EdgeBounds.paperTau b L := by
  unfold EdgeBounds.paperTau
  have := EdgeBounds.logb_two_nonneg L
  exact mul_nonneg hb (Real.rpow_nonneg (div_nonneg (by norm_num) this) _)

/-- The energy-bound hypotheses for the corner. -/
theorem corner_energyHyp {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : 64 ≤ L)
    (hML : 120 * Mmax L ≤ (L : ℝ) ^ ((1 : ℝ) / 3))
    (hΛL : 6 * Λmax L ≤ (L : ℝ) ^ ((1 : ℝ) / 3)) :
    EnergyHyp (paperEdgeOp L) (cornerCoupling C L) (8 * Bmax C L + 3)
      (576 * Bmax C L ^ 2 + 1) := by
  obtain ⟨Ubar, g, hg0, hU, hB₁, hG⟩ := latticePot_decomp_cell L hL (cellPot_Vcut hC L) hML hΛL
  refine ⟨⟨paperBond L, paperPot L, Ubar, g, paperBond_pos L (by omega), paperPot_nonneg L,
    fun ψ => (paperEdgeOp_quadForm L ψ).ge, hg0, fun i => ?_, hB₁, hG⟩, by positivity⟩
  rw [cornerCoupling_eq_cut C (by omega) i]
  exact hU i

/-- The exponent `K = 2(8B+3) + 8(576B²+1)` of the energy bound. -/
def cornerK (C : ℝ) (L : ℕ) : ℝ := 2 * (8 * Bmax C L + 3) + 8 * (576 * Bmax C L ^ 2 + 1)

/-- **I1 for the corner**: `|𝔷_L(v)| ≤ Π_a e^{t_a K} Tr e^{-t_a H₀/2}` for `|v| ≤ 2`. -/
theorem norm_cornerZ_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : 64 ≤ L)
    (hML : 120 * Mmax L ≤ (L : ℝ) ^ ((1 : ℝ) / 3))
    (hΛL : 6 * Λmax L ≤ (L : ℝ) ^ ((1 : ℝ) / 3)) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a)
    (v : ℂ) (hv : ‖v‖ ≤ 2) :
    ‖cornerZ C β L v‖ ≤ ∏ a, Real.exp (EdgeBounds.paperTau (β a) L * cornerK C L) *
      trace (exp ((-(EdgeBounds.paperTau (β a) L / 2)) • paperEdgeOp L)) := by
  have hE := corner_energyHyp hC hL hML hΛL
  have ht : ∀ a, 0 ≤ EdgeBounds.paperTau (β a) L := fun a => paperTau_nonneg (hβ a) L
  unfold cornerZ thermalZ
  refine (norm_prod_trace_exp_coupling_le _ (paperEdgeOp_offdiag L (by omega)) _ v _ ht).trans ?_
  refine Finset.prod_le_prod₀
    (fun a _ => trace_exp_nonneg (isHermitian_coupling (paperEdgeOp_isHermitian L) _ _ _))
    fun a _ => ?_
  exact trace_exp_coupling_le_energy (paperEdgeOp_isHermitian L) hE
    ((Complex.abs_re_le_norm v).trans hv) (ht a)

/-- **The Cauchy truncation for the corner**:
`|𝔷_L(1) - Σ_{k≤d} 𝔷_k| ≤ 2^{-d} Π_a e^{t_a K} Tr e^{-t_a H₀/2}`. -/
theorem cornerZ_truncation {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : 64 ≤ L)
    (hML : 120 * Mmax L ≤ (L : ℝ) ^ ((1 : ℝ) / 3))
    (hΛL : 6 * Λmax L ≤ (L : ℝ) ^ ((1 : ℝ) / 3)) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a)
    (d : ℕ) :
    ‖cornerZ C β L 1 - ∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) k‖ ≤
      (∏ a, Real.exp (EdgeBounds.paperTau (β a) L * cornerK C L) *
        trace (exp ((-(EdgeBounds.paperTau (β a) L / 2)) • paperEdgeOp L))) / 2 ^ d :=
  cauchy_truncation_of_energy (paperEdgeOp_isHermitian L) (paperEdgeOp_offdiag L (by omega))
    (corner_energyHyp hC hL hML hΛL) _ (fun a => paperTau_nonneg (hβ a) L) d

/-! ### I2 + I3 for the corner -/

/-- The near-site potential: `U` on the sites `j ≥ J`, `0` beyond the cut. -/
def nearPot (C : ℝ) (L J : ℕ) (j : Fin L) : ℝ :=
  if (j : ℕ) < J then 0 else cornerCoupling C L j

/-- The explicit Dirichlet decoupling bound of `paper_decoupling_airy`. -/
def decBound (L J J₁ : ℕ) (t : ℝ) : ℝ :=
  L * Real.exp (-(t * (((L : ℝ) - J) * (L : ℝ) ^ (-(1 : ℝ) / 3)))) +
    2 * t * ((L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ)) *
      (Real.exp (-(t * (((L : ℝ) - J₁) * (L : ℝ) ^ (-(1 : ℝ) / 3) - 5))) *
          Real.exp (-((L : ℝ) ^ (-(1 : ℝ) / 3))) +
        ((L : ℝ) - J₁) * (L : ℝ) ^ (-(1 : ℝ) / 3) * t * Real.exp (t * 5) *
          Real.exp (-((L : ℝ) ^ (-(1 : ℝ) / 3) * (2 * ((J₁ : ℝ) - J) + 1))))

lemma decBound_nonneg {L J J₁ : ℕ} (hJ₁ : J₁ ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ decBound L J J₁ t := by
  have h1 : (0 : ℝ) ≤ (L : ℝ) - J₁ := by
    have : (J₁ : ℝ) ≤ L := by exact_mod_cast hJ₁
    linarith
  unfold decBound
  have : 0 ≤ (L : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  positivity

/-- **Edge localization for the corner (I3)**: the Taylor polynomial of degree `d` of `𝔷_L`
differs from that of the near-site thermal product by at most
`2n L^{n-1} Σ_a D_a (1 + √2 L^{1/6} Mmax(L) Σ_a t_a)^d`, `D_a = decBound L J J₁ t_a`. -/
theorem cornerZ_localize {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : 64 ≤ L) {n : ℕ}
    (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a) (J J₁ : ℕ) (hJ : 1 ≤ J) (hJL : J < L) (hJJ : J ≤ J₁)
    (hJ₁ : J₁ ≤ L) (d : ℕ) :
    ‖∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) k -
        ∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff
          (thermalZ (paperEdgeOp L) (nearPot C L J) (fun a => EdgeBounds.paperTau (β a) L)) k‖ ≤
      2 * n * ((L : ℝ) ^ (n - 1) * ∑ a, decBound L J J₁ (EdgeBounds.paperTau (β a) L)) *
        (1 + √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L *
          ∑ a, EdgeBounds.paperTau (β a) L) ^ d := by
  have ht : ∀ a, 0 ≤ EdgeBounds.paperTau (β a) L := fun a => paperTau_nonneg (hβ a) L
  have hM0 : 0 ≤ √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L :=
    mul_nonneg (by positivity) (cellPot_Vcut hC L).M_nonneg
  refine paper_localization L (by omega) J _ ht _ (fun a => decBound_nonneg hJ₁ (ht a))
    (fun a => paper_decoupling_airy L J J₁ hJ hJL hJJ hJ₁ (ht a)) (cornerCoupling C L)
    (nearPot C L J) (fun j hj => ?_) hM0 (abs_cornerCoupling_le hC (by omega)) (fun j => ?_) d
  · have : ¬ (j : ℕ) < J := fun h => hj (by simp [cutSet, h])
    simp [nearPot, this]
  · unfold nearPot
    split_ifs
    · rw [abs_zero]; exact hM0
    · exact abs_cornerCoupling_le hC (by omega) j

/-- **I2 + I3 for the corner, in site-polynomial form**: there are word weights `w` (depending
only on `L` and the temperatures, from `thermalZ_word_expansion`) such that for every degree `d`
the real part of the Taylor polynomial of `𝔷_L` is the site polynomial `sitePoly w d` of the
near-site potential up to the localization error of `cornerZ_localize`. -/
theorem cornerZ_sitePoly {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : 64 ≤ L) {n : ℕ}
    (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a) (J J₁ : ℕ) (hJ : 1 ≤ J) (hJL : J < L) (hJJ : J ≤ J₁)
    (hJ₁ : J₁ ≤ L) :
    ∃ w : (k : ℕ) → (Fin k → Fin L) → ℝ,
      (∀ k, ∑ x, |w k x| ≤ (∑ a, EdgeBounds.paperTau (β a) L) ^ k / k.factorial *
        ∏ a, trace (exp ((-(EdgeBounds.paperTau (β a) L)) • paperEdgeOp L))) ∧
      ∀ d, |sitePoly w d (nearPot C L J) -
        (∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) k).re| ≤
        2 * n * ((L : ℝ) ^ (n - 1) * ∑ a, decBound L J J₁ (EdgeBounds.paperTau (β a) L)) *
          (1 + √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L *
            ∑ a, EdgeBounds.paperTau (β a) L) ^ d := by
  obtain ⟨w, hw1, -, -, hw4⟩ := thermalZ_word_expansion (paperEdgeOp L)
    (paperEdgeOp_offdiag L (by omega)) (fun a => EdgeBounds.paperTau (β a) L)
    (fun a => paperTau_nonneg (hβ a) L)
  refine ⟨w, hw1, fun d => ?_⟩
  have hloc := cornerZ_localize hC hL β hβ J J₁ hJ hJL hJJ hJ₁ d
  rw [hw4 (nearPot C L J) d] at hloc
  rw [abs_sub_comm]
  calc |(∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) k).re -
        sitePoly w d (nearPot C L J)|
      = |((∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) k) -
          ((sitePoly w d (nearPot C L J) : ℝ) : ℂ)).re| := by
        rw [Complex.sub_re, Complex.ofReal_re]
    _ ≤ ‖(∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) k) -
          ((sitePoly w d (nearPot C L J) : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := hloc

/-- **On good cells the near-site potential is the unpruned prime sum, written in the phases of
an edge `e`**: if the unit cell of the site `y_{j+1}` is good for its band `m`, then
`U_j = √2 (L/(j+1))^{1/6} Σ_p α_p cos(ω_p (y_{j+1} - e) + ω_p e)` (`primeNoise_shift`). -/
lemma nearPot_of_good (C : ℝ) {L : ℕ} (J : ℕ) (j : Fin L) (hj : J ≤ (j : ℕ))
    (hg : GoodCell (V0band (bandScale (ycoord (((j : ℕ) : ℝ) + 1))))
      (Bband C (bandScale (ycoord (((j : ℕ) : ℝ) + 1)))) ⌊ycoord (((j : ℕ) : ℝ) + 1)⌋)
    (e : ℝ) :
    nearPot C L J j = √2 * ((L : ℝ) / (((j : ℕ) : ℝ) + 1)) ^ ((1 : ℝ) / 6) *
      primeNoise (bandScale (ycoord (((j : ℕ) : ℝ) + 1)))
        (edgePhase (bandScale (ycoord (((j : ℕ) : ℝ) + 1))) e)
        (ycoord (((j : ℕ) : ℝ) + 1) - e) := by
  have hnj : ¬ (j : ℕ) < J := not_lt.mpr hj
  simp only [nearPot, hnj, ↓reduceIte]
  rw [cornerCoupling_eq, latticePot, paperV_eq, prune_of_good hg
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩, V0band, ← primeNoise_shift]

end MellinAveraging.WhiteNoiseLimit.CornerInputs

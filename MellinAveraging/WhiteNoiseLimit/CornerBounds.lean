import Mathlib
import MellinAveraging.WhiteNoiseLimit.CornerInputs
import MellinAveraging.WhiteNoiseLimit.FreeTrace

/-!
# The elementary bounds for the corner and I1 in polynomial form

* `mY_spec`: for `L ≥ 2^{512}` the top band `M = mY L` satisfies `M ≥ 1` and `2^{(8M)^3} ≤ L`.
* `Mmax_le`, `Λmax_le`: `120 Mmax L ≤ L^{1/3}` and `6 Λmax L ≤ L^{1/3}` for `L ≥ 2^{512}` (the
  largeness conditions of `norm_cornerZ_le`), from `|primeWindow m| ≤ 3·2^{(8m)²}`,
  `α_p ≤ 2^m`, `|ω_p| ≤ 2^m`.
* `paperTau_mul_cornerK_le`: `t_a · K ≤ β_a κ(C)` with `κ(C) = 14 + 576(C+1) + 5971968(C+1)²`.
* `free_trace_paperTau`: `Tr e^{-(t/2) H₀} ≤ 4 E₀ √E₀ + 2` at `t = paperTau β L`, with
  `E₀ = 1 + (2/β) u^{5/3}`, `u = log₂ L`, provided `4(E₀ + 1) ≤ L^{2/3}`
  (`eventually_free_trace_cond`: true for all large `L`).
* **`norm_cornerZ_le_poly`**: `|𝔷_L(v)| ≤ Π_a e^{β_a κ(C)} (4 E₀(β_a) √E₀(β_a) + 2)` for
  `|v| ≤ 2`: I1 for the corner with every hypothesis discharged (for `L ≥ 2^{512}` and the
  eventual condition).
* `freeE_poly`: `4 E₀ √E₀ + 2 ≤ 6 (1+2/β)^{3/2} (1 + log₂ L)^{5/2}`.
* `decBound_le`: with the cut at depth `2D` and threshold `D` sites (`X = D L^{-1/3}`) and
  `t ≤ 1`, the Dirichlet decoupling is `≤ (L + 2e⁵ L^{2/3}(1 + X)) e^{-tX}`.
* `cornerZ_localize_two_pow`: the localization error is `≤ 2^{-k}` once
  `1200 n² L^{n+1} (1 + √L Σβ)^d 2^k ≤ e^{t_min X}`; `depth_condition`: this holds when
  `β_min X ≥ (u/2)^{2/3} (log(1200 n²) + (n+1+d) u + d log(1+Σβ) + k)`.
-/

open Matrix NormedSpace Finset Filter

noncomputable section

namespace MellinAveraging.WhiteNoiseLimit.CornerInputs

open MellinAveraging.CornerPhase MellinAveraging.EdgeOperator MellinAveraging.WhiteNoiseLimit

/-! ### The top band -/

lemma mY_spec {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    1 ≤ mY L ∧ (2 : ℝ) ^ ((8 * mY L) ^ 3) ≤ L := by
  classical
  have hP1 : (2 : ℝ) ^ ((8 * 1) ^ 3) ≤ L := by norm_num; exact hL
  have h1L : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ (by norm_num)) hL
    exact_mod_cast this
  have hge := Nat.le_findGreatest (P := fun m => (2 : ℝ) ^ ((8 * m) ^ 3) ≤ L) h1L hP1
  have hspec := Nat.findGreatest_spec (P := fun m => (2 : ℝ) ^ ((8 * m) ^ 3) ≤ L) h1L hP1
  have heq : mY L = Nat.findGreatest (fun m => (2 : ℝ) ^ ((8 * m) ^ 3) ≤ L) L := by
    unfold mY
    rw [max_eq_right hge]
  rw [heq]
  exact ⟨hge, hspec⟩

/-! ### Amplitudes and frequencies -/

lemma card_primeWindow_le (m : ℕ) :
    ((PrimeNoise.primeWindow m).card : ℝ) ≤ 3 * 2 ^ ((8 * m) ^ 2) := by
  unfold PrimeNoise.primeWindow
  have h1 := Finset.card_filter_le (Finset.Ioc (2 ^ ((8 * m) ^ 2))
    ⌊Real.exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊) Nat.Prime
  rw [Nat.card_Ioc] at h1
  have h2 : ((⌊Real.exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊ - 2 ^ ((8 * m) ^ 2) : ℕ) : ℝ) ≤
      ⌊Real.exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊ := by
    exact_mod_cast Nat.sub_le _ _
  have h3 : (⌊Real.exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊ : ℝ) ≤ Real.exp 1 * 2 ^ ((8 * m) ^ 2) :=
    Nat.floor_le (by positivity)
  have h4 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have h5 : (0 : ℝ) ≤ 2 ^ ((8 * m) ^ 2) := by positivity
  have : ((Finset.filter Nat.Prime (Finset.Ioc (2 ^ ((8 * m) ^ 2))
      ⌊Real.exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊)).card : ℝ) ≤
      ((⌊Real.exp 1 * (2 : ℝ) ^ ((8 * m) ^ 2)⌋₊ - 2 ^ ((8 * m) ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast h1
  nlinarith

lemma mem_primeWindow_bounds {m p : ℕ} (hp : p ∈ PrimeNoise.primeWindow m) :
    (2 : ℝ) ^ ((8 * m) ^ 2) < p ∧ (p : ℝ) ≤ Real.exp 1 * 2 ^ ((8 * m) ^ 2) := by
  unfold PrimeNoise.primeWindow at hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, -⟩ := hp
  refine ⟨by exact_mod_cast h1, ?_⟩
  have := (Nat.le_floor_iff (by positivity)).mp h2
  exact this

lemma amp_le {m : ℕ} (hm : 1 ≤ m) {p : ℕ} (hp : p ∈ PrimeNoise.primeWindow m) :
    PrimeNoise.amp (2 ^ m) p ≤ 2 ^ m := by
  obtain ⟨h1, -⟩ := mem_primeWindow_bounds hp
  have hp1 : (1 : ℝ) ≤ p := le_trans (one_le_pow₀ (by norm_num)) h1.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : Real.log p ≤ p := Real.log_le_self hp0.le
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h2m : (2 : ℝ) ≤ 2 ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  unfold PrimeNoise.amp
  have hfrac : 2 * (2 : ℝ) ^ m * Real.log p / (Real.pi * p) ≤ (2 ^ m) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hl : Real.log p ≤ Real.pi * p := by nlinarith
    have h2m0 : (0 : ℝ) ≤ 2 ^ m := by positivity
    have hpp : 0 ≤ Real.pi * p := by positivity
    calc 2 * (2 : ℝ) ^ m * Real.log p ≤ 2 * 2 ^ m * (Real.pi * p) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ 2 ^ m * 2 ^ m * (Real.pi * p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2m h2m0) hpp
      _ = (2 ^ m) ^ 2 * (Real.pi * p) := by ring
  calc Real.sqrt (2 * (2 : ℝ) ^ m * Real.log p / (Real.pi * p)) ≤ Real.sqrt ((2 ^ m) ^ 2) :=
        Real.sqrt_le_sqrt hfrac
    _ = 2 ^ m := Real.sqrt_sq (by positivity)

lemma abs_omega_le {m p : ℕ} (hp : p ∈ PrimeNoise.primeWindow m) :
    |PrimeNoise.omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p| ≤ 2 ^ m := by
  obtain ⟨h1, h2⟩ := mem_primeWindow_bounds hp
  have hQ : (0 : ℝ) < 2 ^ ((8 * m) ^ 2) := by positivity
  have hr1 : 1 ≤ (p : ℝ) / 2 ^ ((8 * m) ^ 2) := by rw [le_div_iff₀ hQ, one_mul]; exact h1.le
  have hr2 : (p : ℝ) / 2 ^ ((8 * m) ^ 2) ≤ Real.exp 1 := by rw [div_le_iff₀ hQ]; exact h2
  have hl0 : 0 ≤ Real.log ((p : ℝ) / 2 ^ ((8 * m) ^ 2)) := Real.log_nonneg hr1
  have hl1 : Real.log ((p : ℝ) / 2 ^ ((8 * m) ^ 2)) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by linarith)]; exact hr2
  unfold PrimeNoise.omega
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ m), abs_of_nonneg hl0]
  calc (2 : ℝ) ^ m * Real.log ((p : ℝ) / 2 ^ ((8 * m) ^ 2)) ≤ 2 ^ m * 1 :=
        mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = 2 ^ m := mul_one _

lemma Mband_le {m : ℕ} (hm : 1 ≤ m) : Mband m ≤ 3 * 2 ^ ((8 * m) ^ 2) * 2 ^ m := by
  unfold Mband
  calc ∑ p ∈ PrimeNoise.primeWindow m, PrimeNoise.amp (2 ^ m) p
      ≤ ∑ _p ∈ PrimeNoise.primeWindow m, (2 : ℝ) ^ m := Finset.sum_le_sum fun p hp => amp_le hm hp
    _ = (PrimeNoise.primeWindow m).card * 2 ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * 2 ^ ((8 * m) ^ 2) * 2 ^ m :=
        mul_le_mul_of_nonneg_right (card_primeWindow_le m) (by positivity)

lemma Λband_le {m : ℕ} (hm : 1 ≤ m) : Λband m ≤ 3 * 2 ^ ((8 * m) ^ 2) * 2 ^ m * 2 ^ m := by
  unfold Λband
  calc ∑ p ∈ PrimeNoise.primeWindow m, PrimeNoise.amp (2 ^ m) p *
        |PrimeNoise.omega (2 ^ m) (2 ^ ((8 * m) ^ 2)) p|
      ≤ ∑ _p ∈ PrimeNoise.primeWindow m, (2 : ℝ) ^ m * 2 ^ m :=
        Finset.sum_le_sum fun p hp => mul_le_mul (amp_le hm hp) (abs_omega_le hp)
          (abs_nonneg _) (by positivity)
    _ = (PrimeNoise.primeWindow m).card * (2 ^ m * 2 ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * 2 ^ ((8 * m) ^ 2) * (2 ^ m * 2 ^ m) :=
        mul_le_mul_of_nonneg_right (card_primeWindow_le m) (by positivity)
    _ = _ := by ring

/-- Bound a sum over the bands `1 ≤ k ≤ M` by `M` times its largest (last) term. -/
lemma sum_Icc_le_card_mul {M : ℕ} (f : ℕ → ℝ) (hf : ∀ k ∈ Finset.Icc 1 M, f k ≤ f M) :
    ∑ k ∈ Finset.Icc 1 M, f k ≤ M * f M := by
  calc ∑ k ∈ Finset.Icc 1 M, f k ≤ ∑ _k ∈ Finset.Icc 1 M, f M := Finset.sum_le_sum hf
    _ = M * f M := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

lemma cube_root_le {a : ℝ} {L : ℕ} (h : a ^ 3 ≤ L) : a ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := by
  apply LatticePrune.le_of_pow_three_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have e : ((L : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = L := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  rw [e]; exact h

/-- **The amplitude condition**: `120 Mmax L ≤ L^{1/3}` for `L ≥ 2^{512}`. -/
theorem Mmax_le {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) : 120 * Mmax L ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨hM1, hML⟩ := mY_spec hL
  set M := mY L
  have hmono : ∀ k ∈ Finset.Icc 1 M, (3 : ℝ) * 2 ^ ((8 * k) ^ 2) * 2 ^ k ≤
      3 * 2 ^ ((8 * M) ^ 2) * 2 ^ M := by
    intro k hk
    obtain ⟨_, hkM⟩ := Finset.mem_Icc.mp hk
    have h1 : (2 : ℝ) ^ ((8 * k) ^ 2) ≤ 2 ^ ((8 * M) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hkM
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  have hsum : Mmax L ≤ M * (3 * 2 ^ ((8 * M) ^ 2) * 2 ^ M) := by
    unfold Mmax
    refine le_trans (Finset.sum_le_sum fun k hk => Mband_le (Finset.mem_Icc.mp hk).1) ?_
    exact sum_Icc_le_card_mul (fun k => 3 * 2 ^ ((8 * k) ^ 2) * 2 ^ k) hmono
  have hMpow : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self).le
  set N₁ := 9 + (8 * M) ^ 2 + 2 * M
  have hN : 3 * N₁ ≤ (8 * M) ^ 3 := by
    simp only [N₁]
    have : 1 ≤ M := hM1
    nlinarith [Nat.mul_le_mul this this, Nat.mul_le_mul (Nat.mul_le_mul this this) this]
  have hbound : 120 * Mmax L ≤ (2 : ℝ) ^ N₁ := by
    have h2 : (120 : ℝ) * (M * (3 * 2 ^ ((8 * M) ^ 2) * 2 ^ M)) ≤ 2 ^ N₁ := by
      have e : (2 : ℝ) ^ N₁ = 2 ^ 9 * 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M := by
        simp only [N₁, pow_add, two_mul]; ring
      rw [e]
      have : (0 : ℝ) ≤ 2 ^ ((8 * M) ^ 2) * 2 ^ M := by positivity
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 120)]
  have hcube : ((2 : ℝ) ^ N₁) ^ 3 ≤ L := by
    rw [← pow_mul]
    calc (2 : ℝ) ^ (N₁ * 3) ≤ 2 ^ ((8 * M) ^ 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ L := hML
  exact hbound.trans (cube_root_le hcube)

/-- **The Lipschitz condition**: `6 Λmax L ≤ L^{1/3}` for `L ≥ 2^{512}`. -/
theorem Λmax_le {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) : 6 * Λmax L ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨hM1, hML⟩ := mY_spec hL
  set M := mY L
  have hmono : ∀ k ∈ Finset.Icc 1 M, (3 : ℝ) * 2 ^ ((8 * k) ^ 2) * 2 ^ k * 2 ^ k ≤
      3 * 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M := by
    intro k hk
    obtain ⟨_, hkM⟩ := Finset.mem_Icc.mp hk
    have h1 : (2 : ℝ) ^ ((8 * k) ^ 2) ≤ 2 ^ ((8 * M) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hkM
    have := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h2
      (by positivity) (by positivity)
    nlinarith
  have hsum : Λmax L ≤ M * (3 * 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M) := by
    unfold Λmax
    refine le_trans (Finset.sum_le_sum fun k hk => Λband_le (Finset.mem_Icc.mp hk).1) ?_
    exact sum_Icc_le_card_mul (fun k => 3 * 2 ^ ((8 * k) ^ 2) * 2 ^ k * 2 ^ k) hmono
  have hMpow : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self).le
  set N₁ := 5 + (8 * M) ^ 2 + 3 * M
  have hN : 3 * N₁ ≤ (8 * M) ^ 3 := by
    simp only [N₁]
    have : 1 ≤ M := hM1
    nlinarith [Nat.mul_le_mul this this, Nat.mul_le_mul (Nat.mul_le_mul this this) this]
  have hbound : 6 * Λmax L ≤ (2 : ℝ) ^ N₁ := by
    have h2 : (6 : ℝ) * (M * (3 * 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M)) ≤ 2 ^ N₁ := by
      have e : (2 : ℝ) ^ N₁ = 2 ^ 5 * 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M * 2 ^ M := by
        simp only [N₁, pow_add]; ring
      rw [e]
      have : (0 : ℝ) ≤ 2 ^ ((8 * M) ^ 2) * 2 ^ M * 2 ^ M := by positivity
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 6)]
  have hcube : ((2 : ℝ) ^ N₁) ^ 3 ≤ L := by
    rw [← pow_mul]
    calc (2 : ℝ) ^ (N₁ * 3) ≤ 2 ^ ((8 * M) ^ 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ L := hML
  exact hbound.trans (cube_root_le hcube)

/-! ### The exponent `t_a K` -/

/-- The constant `κ(C) = 14 + 576(C+1) + 5971968(C+1)²` bounding `t_a K / β_a`. -/
def cornerKappa (C : ℝ) : ℝ := 14 + 576 * (C + 1) + 5971968 * (C + 1) ^ 2

lemma cornerK_le {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hM : 1 ≤ mY L) :
    cornerK C L ≤ 14 + (576 * (C + 1) + 5971968 * (C + 1) ^ 2) * mY L := by
  have hC1 : 0 ≤ C + 1 := by linarith
  have hM1 : (1 : ℝ) ≤ mY L := by exact_mod_cast hM
  have hsq : √(mY L : ℝ) ≤ mY L := by
    calc √(mY L : ℝ) ≤ √((mY L : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = mY L := Real.sqrt_sq (by linarith)
  have hB2 : Bmax C L ^ 2 = 1296 * (C + 1) ^ 2 * mY L := by
    unfold Bmax Bband
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hB : Bmax C L = 36 * (C + 1) * √(mY L : ℝ) := rfl
  unfold cornerK
  rw [hB2, hB]
  nlinarith [mul_le_mul_of_nonneg_left hsq hC1]

lemma logb_ge_of_mY {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    ((8 * mY L : ℕ) : ℝ) ^ 3 ≤ Real.logb 2 L := by
  obtain ⟨-, h⟩ := mY_spec hL
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  rw [Real.le_logb_iff_rpow_le (by norm_num) hL0]
  rw [show ((8 * mY L : ℕ) : ℝ) ^ 3 = (((8 * mY L) ^ 3 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  exact h

lemma paperTau_mul_mY_le {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    EdgeBounds.paperTau β L * mY L ≤ β := by
  have hu := logb_ge_of_mY hL
  obtain ⟨hM1, -⟩ := mY_spec hL
  set u := Real.logb 2 L
  set M := mY L
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ hM
  push_cast at hu
  have hu1 : 512 * (M : ℝ) ^ 3 ≤ u := by nlinarith
  have hu0 : 0 < u := by nlinarith
  have h0 : (0 : ℝ) ≤ 2 / u := by positivity
  set x := (2 / u) ^ ((2 : ℝ) / 3)
  have hx0 : 0 ≤ x := Real.rpow_nonneg h0 _
  have hx3 : x ^ 3 = (2 / u) ^ 2 := by
    simp only [x]
    rw [← Real.rpow_mul_natCast h0]; norm_num
  have hxM : x * M ≤ 1 := by
    apply LatticePrune.le_of_pow_three_le zero_le_one
    rw [mul_pow, hx3, div_pow, div_mul_eq_mul_div, one_pow, div_le_one (by positivity)]
    nlinarith
  unfold EdgeBounds.paperTau
  calc β * x * M = β * (x * M) := by ring
    _ ≤ β * 1 := mul_le_mul_of_nonneg_left hxM hβ
    _ = β := mul_one _

lemma paperTau_le_self {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) :
    EdgeBounds.paperTau β L ≤ β := by
  obtain ⟨hM1, -⟩ := mY_spec hL
  have hM : (1 : ℝ) ≤ mY L := by exact_mod_cast hM1
  have ht := paperTau_nonneg hβ L
  nlinarith [paperTau_mul_mY_le hβ hL]

/-- **The exponent**: `t_a K ≤ β_a κ(C)` for `L ≥ 2^{512}`. -/
theorem paperTau_mul_cornerK_le {C : ℝ} (hC : -1 ≤ C) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ}
    (hL : (2 : ℝ) ^ 512 ≤ L) : EdgeBounds.paperTau β L * cornerK C L ≤ β * cornerKappa C := by
  obtain ⟨hM1, -⟩ := mY_spec hL
  have hK := cornerK_le hC hM1
  have ht := paperTau_nonneg hβ L
  have h1 := paperTau_mul_mY_le hβ hL
  have h2 := paperTau_le_self hβ hL
  have hκ : 0 ≤ 576 * (C + 1) + 5971968 * (C + 1) ^ 2 := by
    have : 0 ≤ C + 1 := by linarith
    positivity
  unfold cornerKappa
  calc EdgeBounds.paperTau β L * cornerK C L
      ≤ EdgeBounds.paperTau β L * (14 + (576 * (C + 1) + 5971968 * (C + 1) ^ 2) * mY L) :=
        mul_le_mul_of_nonneg_left hK ht
    _ = 14 * EdgeBounds.paperTau β L +
          (576 * (C + 1) + 5971968 * (C + 1) ^ 2) * (EdgeBounds.paperTau β L * mY L) := by ring
    _ ≤ 14 * β + (576 * (C + 1) + 5971968 * (C + 1) ^ 2) * β := by
        gcongr
    _ = β * (14 + 576 * (C + 1) + 5971968 * (C + 1) ^ 2) := by ring

/-! ### The free trace at the corner temperature -/

/-- `E₀(β, L) = 1 + (2/β) u^{5/3}`, `u = log₂ L`. -/
def freeE (β : ℝ) (L : ℕ) : ℝ := 1 + 2 / β * Real.logb 2 L ^ ((5 : ℝ) / 3)

lemma one_le_freeE {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L) : 1 ≤ freeE β L := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  unfold freeE
  have : 0 ≤ Real.logb 2 L ^ ((5 : ℝ) / 3) := Real.rpow_nonneg this _
  have : 0 ≤ 2 / β := by positivity
  nlinarith

lemma paperTau_pos {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 2 ≤ L) : 0 < EdgeBounds.paperTau β L := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hu : 0 < Real.logb 2 L := Real.logb_pos (by norm_num) (by linarith)
  unfold EdgeBounds.paperTau
  exact mul_pos hβ (Real.rpow_pos_of_pos (by positivity) _)

lemma log_div_paperTau_le {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 2 ≤ L) :
    Real.log L / (EdgeBounds.paperTau β L / 2) ≤ 2 / β * Real.logb 2 L ^ ((5 : ℝ) / 3) := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hu : 0 < Real.logb 2 L := Real.logb_pos (by norm_num) (by linarith)
  set u := Real.logb 2 L
  have hlog : Real.log L = u * Real.log 2 := by
    simp only [u, Real.logb]; field_simp
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h23 : (1 : ℝ) ≤ 2 ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hx : (2 / u) ^ ((2 : ℝ) / 3) = 2 ^ ((2 : ℝ) / 3) / u ^ ((2 : ℝ) / 3) :=
    Real.div_rpow (by norm_num) hu.le _
  have hu53 : u ^ ((5 : ℝ) / 3) = u * u ^ ((2 : ℝ) / 3) := by
    rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num, Real.rpow_add hu, Real.rpow_one]
  have hu23 : 0 < u ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hu _
  have hτ := paperTau_pos hβ hL
  rw [div_le_iff₀ (by positivity)]
  unfold EdgeBounds.paperTau
  rw [hx, hu53, hlog]
  have e : 2 / β * (u * u ^ ((2 : ℝ) / 3)) * (β * (2 ^ ((2 : ℝ) / 3) / u ^ ((2 : ℝ) / 3)) / 2) =
      u * 2 ^ ((2 : ℝ) / 3) := by
    field_simp
  rw [e]
  nlinarith

/-- **The free trace at the corner temperature**: for `β > 0`, `t = paperTau β L`,
`Tr e^{-(t/2) H₀} ≤ 4 E₀ √E₀ + 2`, `E₀ = 1 + (2/β) (log₂ L)^{5/3}`, once `4(E₀+1) ≤ L^{2/3}`. -/
theorem free_trace_paperTau {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 2 ≤ L)
    (hcond : 4 * (freeE β L + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3)) :
    trace (exp ((-(EdgeBounds.paperTau β L / 2)) • paperEdgeOp L)) ≤
      4 * freeE β L * √(freeE β L) + 2 := by
  have hs : 0 < EdgeBounds.paperTau β L / 2 := by have := paperTau_pos hβ hL; positivity
  have hF1 := one_le_freeE hβ (by omega : 1 ≤ L)
  have hE : max 1 (Real.log L / (EdgeBounds.paperTau β L / 2)) ≤ freeE β L := by
    refine max_le hF1 ((log_div_paperTau_le hβ hL).trans ?_)
    unfold freeE; linarith
  have hE1 : 1 ≤ max 1 (Real.log L / (EdgeBounds.paperTau β L / 2)) := le_max_left _ _
  refine (free_trace_le_log L (by omega) hs (le_trans (by linarith) hcond)).trans ?_
  have := Real.sqrt_le_sqrt hE
  have : 0 ≤ √(max 1 (Real.log L / (EdgeBounds.paperTau β L / 2))) := Real.sqrt_nonneg _
  nlinarith

/-- The largeness condition of `free_trace_paperTau` holds for all large `L`. -/
theorem eventually_free_trace_cond {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ L : ℕ in atTop, 4 * (freeE β L + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := 2 / β / Real.log 2 ^ ((5 : ℝ) / 3)
  have hc : 0 < c := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop ((5 : ℝ) / 3) (by norm_num : (0 : ℝ) < 2 / 3)).bound
    (by positivity : (0 : ℝ) < 1 / (8 * c))
  have h2 : ∀ᶠ x : ℝ in atTop, 16 ≤ x ^ ((2 : ℝ) / 3) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 16
  have h3 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  refine (tendsto_natCast_atTop_atTop.eventually (h1.and (h2.and h3))).mono ?_
  rintro L ⟨hA, hB, hC⟩
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hC
  have hx0 : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlr0 : 0 ≤ Real.log L ^ ((5 : ℝ) / 3) := Real.rpow_nonneg hlog0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlr0, abs_of_nonneg hx0] at hA
  have hF : freeE β L = 1 + c * Real.log L ^ ((5 : ℝ) / 3) := by
    unfold freeE
    rw [Real.logb, Real.div_rpow hlog0 hl2.le]
    simp only [c]; ring
  rw [hF]
  have : c * Real.log L ^ ((5 : ℝ) / 3) ≤ (L : ℝ) ^ ((2 : ℝ) / 3) / 8 := by
    calc c * Real.log L ^ ((5 : ℝ) / 3) ≤ c * (1 / (8 * c) * (L : ℝ) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hA hc.le
      _ = (L : ℝ) ^ ((2 : ℝ) / 3) / 8 := by field_simp
  linarith

/-- The free trace bound in polynomial form: `4 E₀ √E₀ + 2 ≤ 6 (1+2/β)^{3/2} (1 + log₂ L)^{5/2}`. -/
lemma freeE_poly {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 1 ≤ L) :
    4 * freeE β L * √(freeE β L) + 2 ≤
      6 * ((1 + 2 / β) * √(1 + 2 / β)) * (1 + Real.logb 2 L) ^ ((5 : ℝ) / 2) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hu : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  set u := Real.logb 2 L
  have hw1 : (1 : ℝ) ≤ (1 + u) ^ ((5 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hwu : u ^ ((5 : ℝ) / 3) ≤ (1 + u) ^ ((5 : ℝ) / 3) :=
    Real.rpow_le_rpow hu (by linarith) (by norm_num)
  have hb : 0 ≤ 2 / β := by positivity
  set A := (1 + 2 / β) * (1 + u) ^ ((5 : ℝ) / 3)
  have hFA : freeE β L ≤ A := by
    unfold freeE; simp only [A]; nlinarith
  have hF1 := one_le_freeE hβ hL
  have hsF : 1 ≤ √(freeE β L) := Real.one_le_sqrt.mpr hF1
  have hsA := Real.sqrt_le_sqrt hFA
  have hstep : 4 * freeE β L * √(freeE β L) + 2 ≤ 6 * (A * √A) := by
    have : 1 ≤ freeE β L * √(freeE β L) := by nlinarith
    have : freeE β L * √(freeE β L) ≤ A * √A :=
      mul_le_mul hFA hsA (Real.sqrt_nonneg _) (by linarith)
    nlinarith
  refine hstep.trans (le_of_eq ?_)
  have h1u : (0 : ℝ) ≤ 1 + u := by linarith
  have hsq : √((1 + u) ^ ((5 : ℝ) / 3)) = (1 + u) ^ ((5 : ℝ) / 6) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1u]; norm_num
  have hadd : (1 + u) ^ ((5 : ℝ) / 3) * (1 + u) ^ ((5 : ℝ) / 6) = (1 + u) ^ ((5 : ℝ) / 2) := by
    rcases h1u.lt_or_eq with h | h
    · rw [← Real.rpow_add h]; norm_num
    · rw [← h]; norm_num
  simp only [A]
  rw [Real.sqrt_mul (by positivity), hsq]
  rw [← hadd]; ring

/-! ### I1 for the corner, fully discharged -/

/-- **I1 for the corner with all size hypotheses discharged**: for `L ≥ 2^{512}`, `β_a > 0`
and `4(E₀(β_a)+1) ≤ L^{2/3}` (true for all large `L`, `eventually_free_trace_cond`),
`|𝔷_L(v)| ≤ Π_a e^{β_a κ(C)} (4 E₀(β_a) √E₀(β_a) + 2)` for `|v| ≤ 2`. -/
theorem norm_cornerZ_le_poly {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) {n : ℕ}
    (β : Fin n → ℝ) (hβ : ∀ a, 0 < β a)
    (hcond : ∀ a, 4 * (freeE (β a) L + 1) ≤ (L : ℝ) ^ ((2 : ℝ) / 3)) (v : ℂ) (hv : ‖v‖ ≤ 2) :
    ‖cornerZ C β L v‖ ≤
      ∏ a, Real.exp (β a * cornerKappa C) * (4 * freeE (β a) L * √(freeE (β a) L) + 2) := by
  have h64 : 64 ≤ L := by
    have : (64 : ℝ) ≤ L := le_trans (le_trans (by norm_num : (64 : ℝ) ≤ 2 ^ 6)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) hL
    exact_mod_cast this
  refine (norm_cornerZ_le hC h64 (Mmax_le hL) (Λmax_le hL) β (fun a => (hβ a).le) v hv).trans ?_
  refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg (Real.exp_pos _).le
    (trace_exp_paper_pos L (by omega) _).le) fun a _ => ?_
  exact mul_le_mul (Real.exp_le_exp.mpr (paperTau_mul_cornerK_le hC (hβ a).le hL))
    (free_trace_paperTau (hβ a) (by omega) (hcond a)) (trace_exp_paper_pos L (by omega) _).le
    (Real.exp_pos _).le

/-! ### The decoupling error at depth `X` and the choice of `X` -/

lemma rpow_sixth_mul_sqrt (L : ℕ) :
    (L : ℝ) ^ ((1 : ℝ) / 6) * √(L : ℝ) = (L : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]; norm_num

/-- With the cut at `J = L - 2D`, the threshold `J₁ = L - D`, `X = D L^{-1/3}` and `t ≤ 1`,
the Dirichlet decoupling bound is `≤ (L + 2e⁵ L^{2/3}(1+X)) e^{-tX}`. -/
lemma decBound_le {L D : ℕ} (hD : 2 * D ≤ L) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    decBound L (L - 2 * D) (L - D) t ≤
      (L + 2 * Real.exp 5 * (L : ℝ) ^ ((2 : ℝ) / 3) * (1 + D * (L : ℝ) ^ (-(1 : ℝ) / 3))) *
        Real.exp (-(t * (D * (L : ℝ) ^ (-(1 : ℝ) / 3)))) := by
  have hc1 : ((L - 2 * D : ℕ) : ℝ) = L - 2 * D := by rw [Nat.cast_sub hD]; push_cast; ring
  have hc2 : ((L - D : ℕ) : ℝ) = L - D := by rw [Nat.cast_sub (by omega)]
  unfold decBound
  rw [hc1, hc2, rpow_sixth_mul_sqrt]
  set α := (L : ℝ) ^ (-(1 : ℝ) / 3)
  have hα : 0 ≤ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set X := (D : ℝ) * α with hXdef
  have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) hα
  have e1 : ((L : ℝ) - (L - 2 * D)) * α = 2 * X := by rw [hXdef]; ring
  have e2 : ((L : ℝ) - (L - D)) * α = X := by rw [hXdef]; ring
  have e3 : α * (2 * (((L : ℝ) - D) - (L - 2 * D)) + 1) = 2 * X + α := by rw [hXdef]; ring
  rw [e1, e2, e3]
  set P := (L : ℝ) ^ ((2 : ℝ) / 3)
  have hP : 0 ≤ P := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set E := Real.exp (-(t * X))
  have h1 : Real.exp (-(t * (2 * X))) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-(t * (X - 5))) * Real.exp (-α) ≤ Real.exp 5 * E := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have h3 : Real.exp (t * 5) * Real.exp (-(2 * X + α)) ≤ Real.exp 5 * E := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have h4 : X * t * Real.exp (t * 5) * Real.exp (-(2 * X + α)) ≤ X * (Real.exp 5 * E) := by
    calc X * t * Real.exp (t * 5) * Real.exp (-(2 * X + α))
        = X * t * (Real.exp (t * 5) * Real.exp (-(2 * X + α))) := by ring
      _ ≤ X * 1 * (Real.exp 5 * E) := by gcongr
      _ = X * (Real.exp 5 * E) := by ring
  have h6 : 2 * t * P * (Real.exp (-(t * (X - 5))) * Real.exp (-α) +
      X * t * Real.exp (t * 5) * Real.exp (-(2 * X + α))) ≤
      2 * 1 * P * (Real.exp 5 * E + X * (Real.exp 5 * E)) := by
    have h5 : 0 ≤ Real.exp (-(t * (X - 5))) * Real.exp (-α) +
        X * t * Real.exp (t * 5) * Real.exp (-(2 * X + α)) := by positivity
    calc 2 * t * P * (Real.exp (-(t * (X - 5))) * Real.exp (-α) +
          X * t * Real.exp (t * 5) * Real.exp (-(2 * X + α)))
        ≤ 2 * 1 * P * (Real.exp (-(t * (X - 5))) * Real.exp (-α) +
          X * t * Real.exp (t * 5) * Real.exp (-(2 * X + α))) := by gcongr
      _ ≤ 2 * 1 * P * (Real.exp 5 * E + X * (Real.exp 5 * E)) := by gcongr
  have h7 : (L : ℝ) * Real.exp (-(t * (2 * X))) ≤ L * E :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  calc _ ≤ (L : ℝ) * E + 2 * 1 * P * (Real.exp 5 * E + X * (Real.exp 5 * E)) := add_le_add h7 h6
    _ = _ := by ring

lemma exp_five_le : Real.exp 5 ≤ 149 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 := pow_le_pow_left₀ h0.le h.le 5
    _ ≤ 149 := by norm_num

lemma paperTau_mono {β β' : ℝ} (h : β ≤ β') (L : ℕ) :
    EdgeBounds.paperTau β L ≤ EdgeBounds.paperTau β' L := by
  unfold EdgeBounds.paperTau
  have : (0 : ℝ) ≤ Real.logb 2 L ∨ Real.logb 2 L < 0 := le_or_gt _ _
  apply mul_le_mul_of_nonneg_right h
  rcases this with h0 | h0
  · exact Real.rpow_nonneg (by positivity) _
  · -- `logb 2 L < 0` is impossible for natural `L`
    exfalso
    rcases Nat.eq_zero_or_pos L with hL | hL
    · simp [hL] at h0
    · have : (1 : ℝ) ≤ L := by exact_mod_cast hL
      linarith [Real.logb_nonneg (b := 2) (by norm_num) this]

/-- **The localization error is `≤ 2^{-k}` at depth `X = D L^{-1/3}`**: cut at `J = L - 2D`,
threshold `J₁ = L - D`, provided `1200 n² L^{n+1} (1 + √L Σβ)^d 2^k ≤ e^{t_min X}`
with `t_min = paperTau β_min L` (see `depth_condition` for an explicit `X`). -/
theorem cornerZ_localize_two_pow {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : (2 : ℝ) ^ 512 ≤ L) {n : ℕ}
    (β : Fin n → ℝ) {βmin : ℝ} (hβmin0 : 0 ≤ βmin) (hβmin : ∀ a, βmin ≤ β a)
    (ht1 : ∀ a, EdgeBounds.paperTau (β a) L ≤ 1) (D : ℕ) (hD1 : 1 ≤ D) (hD : 2 * D < L)
    (d k : ℕ)
    (hX : 1200 * (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) * (1 + √(L : ℝ) * ∑ a, β a) ^ d * 2 ^ k ≤
      Real.exp (EdgeBounds.paperTau βmin L * (D * (L : ℝ) ^ (-(1 : ℝ) / 3)))) :
    ‖∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) j -
        ∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff
          (thermalZ (paperEdgeOp L) (nearPot C L (L - 2 * D))
            (fun a => EdgeBounds.paperTau (β a) L)) j‖ ≤ 1 / 2 ^ k := by
  have h64 : 64 ≤ L := by
    have : (64 : ℝ) ≤ L := le_trans (le_trans (by norm_num : (64 : ℝ) ≤ 2 ^ 6)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) hL
    exact_mod_cast this
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hβ : ∀ a, 0 ≤ β a := fun a => hβmin0.trans (hβmin a)
  have ht0 : ∀ a, 0 ≤ EdgeBounds.paperTau (β a) L := fun a => paperTau_nonneg (hβ a) L
  have hloc := cornerZ_localize hC h64 β hβ (L - 2 * D) (L - D) (by omega) (by omega) (by omega)
    (by omega) d
  refine hloc.trans ?_
  set α := (L : ℝ) ^ (-(1 : ℝ) / 3)
  have hα0 : 0 ≤ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hα1 : α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  set X := (D : ℝ) * α
  have hX0 : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) hα0
  have hXL : X ≤ L := by
    have : (D : ℝ) ≤ L := by exact_mod_cast (by omega : D ≤ L)
    calc X ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left hα1 (Nat.cast_nonneg _)
      _ ≤ L := by linarith
  set tm := EdgeBounds.paperTau βmin L
  set E := Real.exp (-(tm * X))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hP : (L : ℝ) ^ ((2 : ℝ) / 3) ≤ L := by
    calc (L : ℝ) ^ ((2 : ℝ) / 3) ≤ (L : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one _
  have hP0 : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdec : ∀ a, decBound L (L - 2 * D) (L - D) (EdgeBounds.paperTau (β a) L) ≤
      600 * (L : ℝ) ^ 2 * E := by
    intro a
    refine (decBound_le hD.le (ht0 a) (ht1 a)).trans ?_
    have hte : Real.exp (-(EdgeBounds.paperTau (β a) L * X)) ≤ E :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (paperTau_mono (hβmin a) L) hX0))
    have hpre : (L : ℝ) + 2 * Real.exp 5 * (L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X) ≤ 600 * (L : ℝ) ^ 2 := by
      have h5 := exp_five_le
      have h50 := (Real.exp_pos 5).le
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have h1X : (1 : ℝ) + X ≤ 1 + L := by linarith
      have h1X0 : (0 : ℝ) ≤ 1 + X := by linarith
      have hPX : (L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X) ≤ L * (1 + L) :=
        mul_le_mul hP h1X h1X0 hL0
      have hPX0 : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X) := mul_nonneg hP0 h1X0
      have h149 : Real.exp 5 * ((L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X)) ≤ 149 * (L * (1 + L)) :=
        mul_le_mul h5 hPX hPX0 (by norm_num)
      have hLL : (L : ℝ) ≤ (L : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hL0 hL1
      have e : (L : ℝ) + 2 * Real.exp 5 * (L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X) =
          L + 2 * (Real.exp 5 * ((L : ℝ) ^ ((2 : ℝ) / 3) * (1 + X))) := by ring
      have e2 : (149 : ℝ) * (L * (1 + L)) = 149 * L + 149 * L ^ 2 := by ring
      rw [e]
      linarith only [h149, hLL, hL0, e2]
    calc _ ≤ 600 * (L : ℝ) ^ 2 * Real.exp (-(EdgeBounds.paperTau (β a) L * X)) :=
          mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
      _ ≤ 600 * (L : ℝ) ^ 2 * E := mul_le_mul_of_nonneg_left hte (by positivity)
  have hsum : ∑ a, decBound L (L - 2 * D) (L - D) (EdgeBounds.paperTau (β a) L) ≤
      n * (600 * (L : ℝ) ^ 2 * E) := by
    calc _ ≤ ∑ _a : Fin n, 600 * (L : ℝ) ^ 2 * E := Finset.sum_le_sum fun a _ => hdec a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM := Mmax_le hL
  have hM0 : 0 ≤ Mmax L := Finset.sum_nonneg fun m _ => Mband_nonneg m
  have hS : ∑ a, EdgeBounds.paperTau (β a) L ≤ ∑ a, β a :=
    Finset.sum_le_sum fun a _ => paperTau_le_self (hβ a) hL
  have hS0 : 0 ≤ ∑ a, EdgeBounds.paperTau (β a) L := Finset.sum_nonneg fun a _ => ht0 a
  have hsix : (L : ℝ) ^ ((1 : ℝ) / 6) * (L : ℝ) ^ ((1 : ℝ) / 3) = √(L : ℝ) := by
    rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num), Real.sqrt_eq_rpow]; norm_num
  have hcoef : √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L ≤ √(L : ℝ) := by
    have hs2 : √2 ≤ 120 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h6 : (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have : 120 * ((L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * (L : ℝ) ^ ((1 : ℝ) / 3) := by
      nlinarith
    rw [hsix] at this
    have h7 : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L := mul_nonneg h6 hM0
    nlinarith
  have hbase : 1 + √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L * ∑ a, EdgeBounds.paperTau (β a) L ≤
      1 + √(L : ℝ) * ∑ a, β a := by
    have : 0 ≤ √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L := by positivity
    have := mul_le_mul hcoef hS hS0 (Real.sqrt_nonneg _)
    linarith
  have hbase0 : 0 ≤ 1 + √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L *
      ∑ a, EdgeBounds.paperTau (β a) L := by positivity
  have hpowL : (n : ℝ) ^ 2 * ((L : ℝ) ^ (n - 1) * (L : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · rw [← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
  set B := 1 + √(L : ℝ) * ∑ a, β a
  have hB0 : 0 ≤ B := by
    have : 0 ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => hβ a
    positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hLn : (0 : ℝ) ≤ (L : ℝ) ^ (n - 1) := by positivity
  calc 2 * n * ((L : ℝ) ^ (n - 1) * ∑ a, decBound L (L - 2 * D) (L - D)
          (EdgeBounds.paperTau (β a) L)) *
        (1 + √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L * ∑ a, EdgeBounds.paperTau (β a) L) ^ d
      ≤ 2 * n * ((L : ℝ) ^ (n - 1) * (n * (600 * (L : ℝ) ^ 2 * E))) * B ^ d := by
        gcongr
    _ = 1200 * ((n : ℝ) ^ 2 * ((L : ℝ) ^ (n - 1) * (L : ℝ) ^ 2)) * B ^ d * E := by ring
    _ ≤ 1200 * ((n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1)) * B ^ d * E := by gcongr
    _ = 1200 * (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) * B ^ d * E := by ring
    _ ≤ 1 / 2 ^ k := by
        rw [le_div_iff₀ (by positivity)]
        have hEE : Real.exp (tm * X) * E = 1 := by
          rw [← Real.exp_add]; simp
        calc 1200 * (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) * B ^ d * E * 2 ^ k
            = (1200 * (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) * B ^ d * 2 ^ k) * E := by ring
          _ ≤ Real.exp (tm * X) * E := mul_le_mul_of_nonneg_right hX hE0
          _ = 1 := hEE

/-- **The choice of depth**: the hypothesis of `cornerZ_localize_two_pow` holds as soon as
`β_min X ≥ (u/2)^{2/3} (log(1200 n²) + (n + 1 + d) u + d log(1 + Σβ) + k)`, `u = log₂ L`;
so `X ~ (n + d) u^{5/3} / β_min` suffices. -/
lemma depth_condition {L : ℕ} (hL : 2 ≤ L) {n d k : ℕ} (hn : 1 ≤ n) {S βmin X : ℝ}
    (hS : 0 ≤ S)
    (hX : (Real.logb 2 L / 2) ^ ((2 : ℝ) / 3) *
        (Real.log (1200 * n ^ 2) + (n + 1 + d) * Real.logb 2 L + d * Real.log (1 + S) + k) ≤
        βmin * X) :
    1200 * (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) * (1 + √(L : ℝ) * S) ^ d * 2 ^ k ≤
      Real.exp (EdgeBounds.paperTau βmin L * X) := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hu : 0 < Real.logb 2 L := Real.logb_pos (by norm_num) (by linarith)
  set u := Real.logb 2 L
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL : Real.log L = u * Real.log 2 := by simp only [u, Real.logb]; field_simp
  have hlogLu : Real.log L ≤ u := by rw [hlogL]; nlinarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  set Q := Real.log (1200 * n ^ 2) + (n + 1 + d) * u + d * Real.log (1 + S) + k
  -- `t_min X ≥ Q`
  have hQ : Q ≤ EdgeBounds.paperTau βmin L * X := by
    have hc : (2 / u) ^ ((2 : ℝ) / 3) * (u / 2) ^ ((2 : ℝ) / 3) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      rw [show 2 / u * (u / 2) = 1 by field_simp]; simp
    have h0 : 0 ≤ (2 / u) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
    have := mul_le_mul_of_nonneg_left hX h0
    unfold EdgeBounds.paperTau
    calc Q = (2 / u) ^ ((2 : ℝ) / 3) * (u / 2) ^ ((2 : ℝ) / 3) * Q := by rw [hc, one_mul]
      _ ≤ (2 / u) ^ ((2 : ℝ) / 3) * (βmin * X) := by linarith
      _ = βmin * (2 / u) ^ ((2 : ℝ) / 3) * X := by ring
  -- `log LHS ≤ Q`
  have hsL : 1 ≤ √(L : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hB : 1 + √(L : ℝ) * S ≤ (1 + S) * √(L : ℝ) := by nlinarith
  have hB0 : 0 < 1 + √(L : ℝ) * S := by positivity
  have hlogB : Real.log (1 + √(L : ℝ) * S) ≤ Real.log (1 + S) + u := by
    calc Real.log (1 + √(L : ℝ) * S) ≤ Real.log ((1 + S) * √(L : ℝ)) :=
          Real.log_le_log hB0 hB
      _ = Real.log (1 + S) + Real.log L / 2 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt hL0.le]
      _ ≤ Real.log (1 + S) + u := by linarith
  have hn1 : (0 : ℝ) < 1200 * n ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hlog : Real.log (1200 * (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) * (1 + √(L : ℝ) * S) ^ d * 2 ^ k)
      ≤ Q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    simp only [Q]
    push_cast
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h1 : ((n : ℝ) + 1) * Real.log L ≤ ((n : ℝ) + 1) * u :=
      mul_le_mul_of_nonneg_left hlogLu (by positivity)
    have h2 : (d : ℝ) * Real.log (1 + √(L : ℝ) * S) ≤ d * (Real.log (1 + S) + u) :=
      mul_le_mul_of_nonneg_left hlogB hd
    have h3 : (k : ℝ) * Real.log 2 ≤ k := by nlinarith
    nlinarith
  calc _ = Real.exp (Real.log (1200 * (n : ℝ) ^ 2 * (L : ℝ) ^ (n + 1) *
        (1 + √(L : ℝ) * S) ^ d * 2 ^ k)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (EdgeBounds.paperTau βmin L * X) := Real.exp_le_exp.mpr (hlog.trans hQ)

end MellinAveraging.WhiteNoiseLimit.CornerInputs

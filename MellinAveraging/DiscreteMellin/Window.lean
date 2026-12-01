import MellinAveraging.Main
import MellinAveraging.DiscreteMellin.Riemann

/-!
# The discrete window average (eq:Fbar) versus the continuous one

The paper's eq:Fbar defines the window average of a rank sequence as the weighted sum
`F̄_η(u) = ∑_L c_L(u) F_L`, `c_L(u) = ((u_{L+1} - u_L)/w_η(u)) φ((u_L - u)/w_η(u))`,
`w_η(u) = e^{-ηu}` (eq:window) — `discreteAvg`. The formalization of §3 and §4
(`RankAverage.smoothAvg`) smooths the staircase instead:
`F̄(u) = ∫ φ(x) F(u + x w_η(u)) dx = ∑_L F_L ∫_{u_L}^{u_{L+1}} φ((v - u)/w)/w dv`.

The two differ only through the replacement of the kernel `φ((v-u)/w)/w` on a cell by its value
at the left knot. The kernel has slope `≤ Φ' e^{2ηu}`, the cells meeting the window have width
`≲ e^{-κu}`, and the window has length `2w`, so for knots as in `Knots t κ C` and
`|F_L| ≤ K (1 + u_L)^A`:
`|F̄^{discrete}(u) - F̄^{smooth}(u)| ≤ K' (2 + u)^A e^{-(κ - η) u}` (`abs_discreteAvg_sub_smoothAvg_le`).
For `η < κ` this is smaller than every power of `1/u`, so every statement
"window average = `m_B(u)` up to `o(u^{-P})`" (or up to `O(e^{-cu})`) transfers
(`discreteAvg_close_of_smoothAvg_close`, `discreteAvg_exp_close_of_smoothAvg_exp_close`).
For `u_L = log₂ L`: `κ = log 2` and the paper's `η < (log 2)/6` (in the Lean's rank convention).
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace MellinAveraging.DiscreteMellin

/-- The weights of eq:Fbar, `c_L(u) = ((u_{L+1} - u_L)/w_η(u)) φ((u_L - u)/w_η(u))` with
`w_η(u) = e^{-ηu}` (eq:window). -/
def discreteWeight (φ : ℝ → ℝ) (η : ℝ) (t : ℕ → ℝ) (u : ℝ) (L : ℕ) : ℝ :=
  (t (L + 1) - t L) / Real.exp (-η * u) * φ ((t L - u) / Real.exp (-η * u))

/-- **eq:Fbar**, the discrete window average `F̄_η(u) = ∑_L c_L(u) F_L`. -/
def discreteAvg (φ : ℝ → ℝ) (η : ℝ) (t : ℕ → ℝ) (F : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' L : ℕ, discreteWeight φ η t u L * F L

/-- `c_L(u) = (u_{L+1} - u_L) k_u(u_L)` with the kernel `k_u` of `RankAverage.smoothAvg`. -/
theorem discreteWeight_eq (φ : ℝ → ℝ) (η : ℝ) (t : ℕ → ℝ) (u : ℝ) (L : ℕ) :
    discreteWeight φ η t u L = (t (L + 1) - t L) * RankAverage.smoothKernel φ η u (t L) := by
  unfold discreteWeight RankAverage.smoothKernel
  have h : Real.exp (-η * u) = (Real.exp (η * u))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h, div_inv_eq_mul, div_inv_eq_mul]
  ring

/-- The kernel of `smoothAvg` is Lipschitz in `v` with constant `Φ' e^{2ηu}`. -/
theorem abs_smoothKernel_sub_le_v {φ φ' : ℝ → ℝ} {Φ' : ℝ} (hφd : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ'b : ∀ x, |φ' x| ≤ Φ') (η u v v' : ℝ) :
    |RankAverage.smoothKernel φ η u v - RankAverage.smoothKernel φ η u v'| ≤
      Φ' * Real.exp (2 * η * u) * |v - v'| := by
  unfold RankAverage.smoothKernel
  set E := Real.exp (η * u) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hlip : |φ ((v - u) * E) - φ ((v' - u) * E)| ≤ Φ' * |(v - u) * E - (v' - u) * E| := by
    have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := φ') (fun x _ => (hφd x).hasDerivWithinAt)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hφ'b x)
      (mem_univ ((v' - u) * E)) (mem_univ ((v - u) * E))
    simpa [Real.norm_eq_abs] using this
  have h1 : |(v - u) * E - (v' - u) * E| = |v - v'| * E := by
    rw [← sub_mul, abs_mul, abs_of_pos hE, sub_sub_sub_cancel_right]
  rw [h1] at hlip
  have h2 : Real.exp (2 * η * u) = E * E := by rw [hEdef, ← Real.exp_add]; ring_nf
  rw [← sub_mul, abs_mul, abs_of_pos hE, h2]
  calc |φ ((v - u) * E) - φ ((v' - u) * E)| * E ≤ Φ' * (|v - v'| * E) * E :=
        mul_le_mul_of_nonneg_right hlip hE.le
    _ = Φ' * (E * E) * |v - v'| := by ring

/-- `(2 + u)^A e^{-2εu} ≤ c e^{-εu}` for `u ≥ 0`. -/
theorem exists_two_add_rpow_mul_exp_le {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : ℝ, 0 ≤ u →
      (2 + u) ^ A * Real.exp (-(2 * ε) * u) ≤ c * Real.exp (-ε * u) := by
  obtain ⟨c₀, hc₀, hc⟩ := exists_one_add_rpow_le_exp hA hε
  refine ⟨c₀ * Real.exp ε, by positivity, fun u hu => ?_⟩
  have h1 : (2 + u) ^ A ≤ c₀ * Real.exp (ε * (1 + u)) := by
    have := hc (1 + u) (by linarith)
    rwa [show 1 + (1 + u) = 2 + u by ring] at this
  calc (2 + u) ^ A * Real.exp (-(2 * ε) * u)
      ≤ c₀ * Real.exp (ε * (1 + u)) * Real.exp (-(2 * ε) * u) := by gcongr
    _ = c₀ * Real.exp ε * Real.exp (-ε * u) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf

variable {t : ℕ → ℝ} {κ C : ℝ}

/-- **Discrete versus continuous window average.** For knots as in `Knots t κ C`, a `C¹` profile,
`0 < η ≤ κ`, a sequence with `|F_L| ≤ K (1 + u_L)^A` (`L ≥ 2`) and any function `Fs` equal to
`F_L` on `[u_L, u_{L+1})` (`L ≥ 2`, e.g. the rank staircase eq:FB), for `u ≥ u_2 + 1`
`|∑_L c_L(u) F_L - ∫ φ(x) Fs(u + x w_η(u)) dx| ≤ K' (2 + u)^A e^{-(κ - η) u}`. -/
theorem abs_discreteAvg_sub_smoothAvg_le (hk : Knots t κ C)
    {φ φ' : ℝ → ℝ} {Φ Φ' : ℝ} (hφ : Profile φ φ' Φ Φ') {η : ℝ} (hη : 0 < η) (hηκ : η ≤ κ)
    {F : ℕ → ℝ} {K A : ℝ} (hA : 0 ≤ A) (hF : ∀ L, 2 ≤ L → |F L| ≤ K * (1 + t L) ^ A)
    {Fs : ℝ → ℝ} (hFs : ∀ L, 2 ≤ L → ∀ v ∈ Ico (t L) (t (L + 1)), Fs v = F L) :
    ∃ K' : ℝ, ∀ u, t 2 + 1 ≤ u →
      |discreteAvg φ η t F u - RankAverage.smoothAvg φ η Fs u| ≤
        K' * (2 + u) ^ A * Real.exp (-(κ - η) * u) := by
  have hκ := hk.kappa_pos
  have hC := hk.C_nonneg
  have ht2 := hk.pos
  have hφc := hφ.continuous
  have hK : 0 ≤ K := by
    have h1 := hF 2 le_rfl
    have h2 : 0 < (1 + t 2) ^ A := Real.rpow_pos_of_pos (by linarith) _
    by_contra hK
    have : K * (1 + t 2) ^ A < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hK) h2
    linarith [abs_nonneg (F 2)]
  have hΦ' : 0 ≤ Φ' := (abs_nonneg _).trans (hφ.deriv_bound 0)
  set E := Real.exp (κ * (1 + C)) with hEdef
  have hE : 0 < E := Real.exp_pos _
  refine ⟨2 * K * Φ' * C * E * (1 + C * E), fun u hu => ?_⟩
  have hu0 : 0 ≤ u := by linarith
  set w := Real.exp (-(η * u)) with hwdef
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  set δ := C * E * Real.exp (-κ * u) with hδdef
  have hδ0 : 0 ≤ δ := mul_nonneg (mul_nonneg hC hE.le) (Real.exp_pos _).le
  set k : ℝ → ℝ := fun v => RankAverage.smoothKernel φ η u v with hkdef
  have hkc : Continuous k :=
    (hφc.comp ((continuous_id.sub continuous_const).mul continuous_const)).mul continuous_const
  have hk0 : ∀ v, v ≤ u - w ∨ u + w ≤ v → k v = 0 := fun v hv =>
    RankAverage.smoothKernel_eq_zero hφc hφ.supp hv
  -- a rank `N` beyond the window
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hk.tendsto.eventually (eventually_ge_atTop (u + 1)))
  set N := max N₀ 2 with hNdef
  have hN2 : 2 ≤ N := le_max_right _ _
  have hNu : u + 1 ≤ t N := hN₀ N (le_max_left _ _)
  -- the weight bound and the error majorant
  set M := K * (2 + u) ^ A * (Φ' * Real.exp (2 * η * u)) * δ with hMdef
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (by linarith) _))
    (mul_nonneg hΦ' (Real.exp_pos _).le)) hδ0
  set J := Icc (u - w - δ) (u + w + δ) with hJdef
  set g : ℝ → ℝ := J.indicator fun _ => M with hgdef
  have hg0 : ∀ v, 0 ≤ g v := fun v => by
    rw [hgdef]; by_cases hv : v ∈ J <;> simp [hv, hM0]
  have hgint : Integrable g := (continuous_const.integrableOn_Icc).integrable_indicator
    measurableSet_Icc
  -- Step 1: the discrete sum is a finite sum over `2 ≤ L < N`
  have hdisc : discreteAvg φ η t F u =
      ∑ L ∈ Finset.Ico 2 N, (t (L + 1) - t L) * k (t L) * F L := by
    unfold discreteAvg
    rw [tsum_eq_sum (s := Finset.Ico 2 N) ?_]
    · refine Finset.sum_congr rfl fun L _ => ?_
      rw [discreteWeight_eq]
    · intro L hL
      rw [discreteWeight_eq]
      have : k (t L) = 0 := by
        rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hL
        rcases hL with hL | hL
        · refine hk0 _ (Or.inl ?_)
          have := hk.mono (show L ≤ 2 by omega)
          linarith
        · refine hk0 _ (Or.inr ?_)
          have := hk.mono hL
          linarith
      simp only [hkdef] at this
      rw [this]; ring
  -- Step 2: the smooth average as a sum over the same cells
  have hFk : ∀ c : ℝ, Continuous fun v => c * k v := fun c => continuous_const.mul hkc
  have hcell : ∀ L ∈ Ico 2 N, EqOn (fun v => Fs v * k v) (fun v => F L * k v)
      (Ioo (t L) (t (L + 1))) := by
    intro L hL v hv
    simp only
    rw [hFs L hL.1 v (Ioo_subset_Ico_self hv)]
  have hle : ∀ L, t L ≤ t (L + 1) := fun L => hk.mono (Nat.le_succ L)
  have hint : ∀ L ∈ Ico 2 N, IntervalIntegrable (fun v => Fs v * k v) volume
      (t L) (t (L + 1)) := fun L hL =>
    intervalIntegrable_congr_Ioo (hle L) (hcell L hL) ((hFk (F L)).intervalIntegrable _ _)
  have hsmooth : RankAverage.smoothAvg φ η Fs u =
      ∑ L ∈ Finset.Ico 2 N, ∫ v in t L..t (L + 1), F L * k v := by
    rw [RankAverage.smoothAvg_eq_intervalIntegral hφc hφ.supp η Fs (a := t 2) (b := t N)
      (by linarith) (by linarith),
      ← intervalIntegral.sum_integral_adjacent_intervals_Ico hN2 hint]
    exact Finset.sum_congr rfl fun L hL =>
      intervalIntegral_congr_Ioo (hle L) (hcell L (Finset.mem_Ico.1 hL))
  -- Step 3: cell by cell
  have hdiff : ∀ L ∈ Finset.Ico 2 N, (t (L + 1) - t L) * k (t L) * F L -
      ∫ v in t L..t (L + 1), F L * k v = ∫ v in t L..t (L + 1), F L * (k (t L) - k v) := by
    intro L _
    have : (fun v => F L * (k (t L) - k v)) = fun v => F L * k (t L) - F L * k v := by
      funext v; ring
    rw [this, intervalIntegral.integral_sub intervalIntegrable_const
      ((hFk (F L)).intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- Step 4: pointwise bound on a cell
  have hpt : ∀ L ∈ Finset.Ico 2 N, ∀ v ∈ Icc (t L) (t (L + 1)),
      |F L * (k (t L) - k v)| ≤ g v := by
    intro L hL v hv
    have hL2 : 2 ≤ L := (Finset.mem_Ico.1 hL).1
    by_cases hz : k (t L) = 0 ∧ k v = 0
    · rw [hz.1, hz.2, sub_zero, mul_zero, abs_zero]; exact hg0 v
    have hΔC : t (L + 1) - t L ≤ C := hk.gap_le_C hL2
    -- the cell meets the window
    have hcase : (u - w < t L ∧ t L < u + w) ∨ (u - w < v ∧ v < u + w) := by
      rw [not_and_or] at hz
      rcases hz with hz | hz
      · left
        by_contra hc
        rw [not_and_or, not_lt, not_lt] at hc
        exact hz (hk0 _ hc)
      · right
        by_contra hc
        rw [not_and_or, not_lt, not_lt] at hc
        exact hz (hk0 _ hc)
    have hTL : u - w - C < t L ∧ t L < u + w := by
      rcases hcase with h1 | h1
      · exact ⟨by linarith, h1.2⟩
      · exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hΔδ : t (L + 1) - t L ≤ δ := by
      refine (hk.gap_le L hL2).trans ?_
      rw [hδdef, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [hEdef, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [hTL.1]
    have hvJ : v ∈ J := by
      rcases hcase with h1 | h1
      · exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      · exact ⟨by linarith, by linarith⟩
    have hgv : g v = M := by rw [hgdef, indicator_of_mem hvJ]
    rw [hgv, abs_mul]
    have hFL : |F L| ≤ K * (2 + u) ^ A :=
      (hF L hL2).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by linarith [hk.pos_of_two_le hL2]) (by linarith [hTL.2]) hA) hK)
    have hkd : |k (t L) - k v| ≤ Φ' * Real.exp (2 * η * u) * δ := by
      refine (abs_smoothKernel_sub_le_v hφ.deriv hφ.deriv_bound η u (t L) v).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hΦ' (Real.exp_pos _).le)
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hv.1])]
      linarith [hv.2]
    calc |F L| * |k (t L) - k v| ≤ (K * (2 + u) ^ A) * (Φ' * Real.exp (2 * η * u) * δ) :=
          mul_le_mul hFL hkd (abs_nonneg _) (mul_nonneg hK (Real.rpow_nonneg (by linarith) _))
      _ = M := by rw [hMdef]; ring
  -- Step 5: sum the cells
  rw [hdisc, hsmooth, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff]
  have hgii : ∀ L ∈ Ico 2 N, IntervalIntegrable g volume (t L) (t (L + 1)) :=
    fun L _ => hgint.intervalIntegrable
  have hP : 0 ≤ 2 * K * Φ' * C * E * (2 + u) ^ A :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hΦ') hC) hE.le)
      (Real.rpow_nonneg (by linarith) _)
  calc |∑ L ∈ Finset.Ico 2 N, ∫ v in t L..t (L + 1), F L * (k (t L) - k v)|
      ≤ ∑ L ∈ Finset.Ico 2 N, |∫ v in t L..t (L + 1), F L * (k (t L) - k v)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ L ∈ Finset.Ico 2 N, ∫ v in t L..t (L + 1), g v := by
        refine Finset.sum_le_sum fun L hL => ?_
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le (hle L)
          (Eventually.of_forall fun v hv => ?_) hgint.intervalIntegrable
        rw [Real.norm_eq_abs]
        exact hpt L hL v (Ioc_subset_Icc_self hv)
    _ = ∫ v in t 2..t N, g v := intervalIntegral.sum_integral_adjacent_intervals_Ico hN2 hgii
    _ ≤ ∫ v, g v := by
        rw [intervalIntegral.integral_of_le (hk.mono hN2)]
        exact setIntegral_le_integral hgint (Eventually.of_forall hg0)
    _ = (2 * w + 2 * δ) * M := by
        rw [hgdef, integral_indicator_const _ measurableSet_Icc,
          Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring
    _ ≤ 2 * K * Φ' * C * E * (1 + C * E) * (2 + u) ^ A * Real.exp (-(κ - η) * u) := by
        have e1 : w * (Real.exp (2 * η * u) * Real.exp (-κ * u)) = Real.exp (-(κ - η) * u) := by
          rw [hwdef, ← Real.exp_add, ← Real.exp_add]; ring_nf
        have e2 : Real.exp (-κ * u) * (Real.exp (2 * η * u) * Real.exp (-κ * u)) ≤
            Real.exp (-(κ - η) * u) := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; nlinarith
        calc (2 * w + 2 * δ) * M = 2 * K * Φ' * C * E * (2 + u) ^ A *
              (w * (Real.exp (2 * η * u) * Real.exp (-κ * u)) +
                C * E * (Real.exp (-κ * u) * (Real.exp (2 * η * u) * Real.exp (-κ * u)))) := by
              rw [hMdef, hδdef]; ring
          _ ≤ 2 * K * Φ' * C * E * (2 + u) ^ A *
              (Real.exp (-(κ - η) * u) + C * E * Real.exp (-(κ - η) * u)) := by
              rw [e1]
              exact mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left e2 (mul_nonneg hC hE.le))) hP
          _ = _ := by ring

/-- **Transfer, every power of `1/u`.** If the continuous window average of the staircase is
`m(u) + O(u^{-N})` for every `N`, so is the discrete window average eq:Fbar (for `η < κ`). -/
theorem discreteAvg_close_of_smoothAvg_close (hk : Knots t κ C)
    {φ φ' : ℝ → ℝ} {Φ Φ' : ℝ} (hφ : Profile φ φ' Φ Φ') {η : ℝ} (hη : 0 < η) (hηκ : η < κ)
    {F : ℕ → ℝ} {K A : ℝ} (hA : 0 ≤ A) (hF : ∀ L, 2 ≤ L → |F L| ≤ K * (1 + t L) ^ A)
    {Fs : ℝ → ℝ} (hFs : ∀ L, 2 ≤ L → ∀ v ∈ Ico (t L) (t (L + 1)), Fs v = F L) {m : ℝ → ℝ}
    (hclose : ∀ N : ℕ, ∃ C₁ U : ℝ, ∀ u, U ≤ u →
      |RankAverage.smoothAvg φ η Fs u - m u| ≤ C₁ * u ^ (-(N : ℝ))) :
    ∀ N : ℕ, ∃ C₁ U : ℝ, ∀ u, U ≤ u → |discreteAvg φ η t F u - m u| ≤ C₁ * u ^ (-(N : ℝ)) := by
  obtain ⟨K', hK'⟩ := abs_discreteAvg_sub_smoothAvg_le hk hφ hη hηκ.le hA hF hFs
  set ε := (κ - η) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨c, hc0, hc⟩ := exists_two_add_rpow_mul_exp_le hA hε0
  intro N
  obtain ⟨C₁, U, hU⟩ := hclose N
  refine ⟨C₁ + |K'| * c * (N.factorial / ε ^ N), max U (max (t 2 + 1) 1), fun u hu => ?_⟩
  have huU : U ≤ u := le_of_max_le_left hu
  have hu2 : t 2 + 1 ≤ u := le_trans (le_max_left _ _) (le_of_max_le_right hu)
  have hu1 : 1 ≤ u := le_trans (le_max_right _ _) (le_of_max_le_right hu)
  have hu0 : 0 < u := by linarith
  have hexp := MellinAveraging.two_mul_exp_neg_le_rpow hε0 N hu0
  have hpow0 : 0 ≤ u ^ (-(N : ℝ)) := Real.rpow_nonneg hu0.le _
  have h1 : K' * (2 + u) ^ A * Real.exp (-(κ - η) * u) ≤
      |K'| * c * (N.factorial / ε ^ N) * u ^ (-(N : ℝ)) := by
    have hA0 : 0 ≤ (2 + u) ^ A := Real.rpow_nonneg (by linarith) _
    have hκη : -(κ - η) = -(2 * ε) := by rw [hε]; ring
    calc K' * (2 + u) ^ A * Real.exp (-(κ - η) * u)
        ≤ |K'| * ((2 + u) ^ A * Real.exp (-(2 * ε) * u)) := by
          rw [hκη, mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |K'| * (c * Real.exp (-ε * u)) :=
          mul_le_mul_of_nonneg_left (hc u hu0.le) (abs_nonneg _)
      _ ≤ |K'| * (c * ((N.factorial / ε ^ N) * u ^ (-(N : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) (abs_nonneg _)
          have : 2 * Real.exp (-ε * u) ≤ 2 * (N.factorial / ε ^ N * u ^ (-(N : ℝ))) := by
            calc 2 * Real.exp (-ε * u) ≤ 2 * N.factorial / ε ^ N * u ^ (-(N : ℝ)) := hexp
              _ = 2 * (N.factorial / ε ^ N * u ^ (-(N : ℝ))) := by ring
          linarith
      _ = |K'| * c * (N.factorial / ε ^ N) * u ^ (-(N : ℝ)) := by ring
  calc |discreteAvg φ η t F u - m u|
      ≤ |discreteAvg φ η t F u - RankAverage.smoothAvg φ η Fs u| +
          |RankAverage.smoothAvg φ η Fs u - m u| := abs_sub_le _ _ _
    _ ≤ |K'| * c * (N.factorial / ε ^ N) * u ^ (-(N : ℝ)) + C₁ * u ^ (-(N : ℝ)) :=
        add_le_add ((hK' u hu2).trans h1) (hU u huU)
    _ = (C₁ + |K'| * c * (N.factorial / ε ^ N)) * u ^ (-(N : ℝ)) := by ring

/-- **Transfer, exponential rate** (eq:Fbar=m). If the continuous window average of the staircase
is `m(u) + O(e^{-c'u})`, the discrete window average eq:Fbar is
`m(u) + O(e^{-min(c', (κ-η)/2) u})` (for `η < κ`). -/
theorem discreteAvg_exp_close_of_smoothAvg_exp_close (hk : Knots t κ C)
    {φ φ' : ℝ → ℝ} {Φ Φ' : ℝ} (hφ : Profile φ φ' Φ Φ') {η : ℝ} (hη : 0 < η) (hηκ : η < κ)
    {F : ℕ → ℝ} {K A : ℝ} (hA : 0 ≤ A) (hF : ∀ L, 2 ≤ L → |F L| ≤ K * (1 + t L) ^ A)
    {Fs : ℝ → ℝ} (hFs : ∀ L, 2 ≤ L → ∀ v ∈ Ico (t L) (t (L + 1)), Fs v = F L) {m : ℝ → ℝ}
    {c' C₀ U₀ : ℝ}
    (hclose : ∀ u, U₀ ≤ u → |RankAverage.smoothAvg φ η Fs u - m u| ≤ C₀ * Real.exp (-c' * u)) :
    ∃ C₁ U : ℝ, ∀ u, U ≤ u →
      |discreteAvg φ η t F u - m u| ≤ C₁ * Real.exp (-(min c' ((κ - η) / 2)) * u) := by
  obtain ⟨K', hK'⟩ := abs_discreteAvg_sub_smoothAvg_le hk hφ hη hηκ.le hA hF hFs
  set ε := (κ - η) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨c, hc0, hc⟩ := exists_two_add_rpow_mul_exp_le hA hε0
  set c₀ := min c' ε with hc₀
  refine ⟨|C₀| + |K'| * c, max U₀ (max (t 2 + 1) 0), fun u hu => ?_⟩
  have huU : U₀ ≤ u := le_of_max_le_left hu
  have hu2 : t 2 + 1 ≤ u := le_trans (le_max_left _ _) (le_of_max_le_right hu)
  have hu0 : 0 ≤ u := le_trans (le_max_right _ _) (le_of_max_le_right hu)
  have hmono : ∀ a : ℝ, c₀ ≤ a → Real.exp (-a * u) ≤ Real.exp (-c₀ * u) := fun a ha =>
    Real.exp_le_exp.2 (by nlinarith)
  have h1 : K' * (2 + u) ^ A * Real.exp (-(κ - η) * u) ≤ |K'| * c * Real.exp (-c₀ * u) := by
    have hκη : -(κ - η) = -(2 * ε) := by rw [hε]; ring
    calc K' * (2 + u) ^ A * Real.exp (-(κ - η) * u)
        ≤ |K'| * ((2 + u) ^ A * Real.exp (-(2 * ε) * u)) := by
          rw [hκη, mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self _)
            (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
      _ ≤ |K'| * (c * Real.exp (-ε * u)) := mul_le_mul_of_nonneg_left (hc u hu0) (abs_nonneg _)
      _ ≤ |K'| * (c * Real.exp (-c₀ * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono ε (min_le_right _ _)) hc0)
            (abs_nonneg _)
      _ = |K'| * c * Real.exp (-c₀ * u) := by ring
  have h2 : C₀ * Real.exp (-c' * u) ≤ |C₀| * Real.exp (-c₀ * u) :=
    mul_le_mul (le_abs_self _) (hmono c' (min_le_left _ _)) (Real.exp_pos _).le (abs_nonneg _)
  calc |discreteAvg φ η t F u - m u|
      ≤ |discreteAvg φ η t F u - RankAverage.smoothAvg φ η Fs u| +
          |RankAverage.smoothAvg φ η Fs u - m u| := abs_sub_le _ _ _
    _ ≤ |K'| * c * Real.exp (-c₀ * u) + |C₀| * Real.exp (-c₀ * u) :=
        add_le_add ((hK' u hu2).trans h1) ((hclose u huU).trans h2)
    _ = (|C₀| + |K'| * c) * Real.exp (-c₀ * u) := by ring

/-! ### The rank staircase `u_L = log₂ L` -/

/-- The rank staircase `RankAverage.rankExtension` takes the value `F_L` on
`[log₂ L, log₂ (L+1))`, in the form required above. -/
theorem rankExtension_eq_log2 (F : ℕ → ℝ) {L : ℕ} (hL : 2 ≤ L) {v : ℝ}
    (hv : v ∈ Ico (log2Knots L) (log2Knots (L + 1))) : RankAverage.rankExtension F v = F L := by
  refine RankAverage.rankExtension_eq F (by omega) hv.1 ?_
  have := hv.2
  unfold log2Knots at this
  rw [RankAverage.uRank]
  push_cast at this
  exact this

end MellinAveraging.DiscreteMellin

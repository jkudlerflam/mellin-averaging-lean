import MellinAveraging.Defect.Mean.Defs
import MellinAveraging.ThermalMoments.UniformEdge
import MellinAveraging.ThermalMoments.GUEKernel
import MellinAveraging.AiryBounds.KernelBounds
import MellinAveraging.Airy.TwoPoint

/-!
# Hermite → Airy for one thermal matrix element, uniformly in the mode shift (§6, Finding 10)

For a corner of rank `n ∈ [L/2, L]` and mode shifts `1 ≤ q ≤ H`, `0 ≤ j ≤ H`,
`H ≲ L^{1/3} (2 + log₂ L)`, the thermal matrix element
`∫ w_{n,τ_n}(X) φ_{n-q}(X) φ_{n+j}(X) dX` (`τ_n = paperTau β n`) is
`h ∫ e^{t x} Ai(x + qh) Ai(x - jh) dx = h · airyElt t (qh) (-jh)` with `h = L^{-1/3}`,
`t = paperTau β L`, up to `O((2 + log₂ L)^p (L^{-1/3} + (L-n)/L) h)`.

Input: `Literature.OlverUniformEdge` only.

Proof (helpers in `MatrixElementAux`):
* `modeElt_eq`: in the edge variable `X = X_n(x)` the weight is `e^{τ x}`;
  `integral_airy_pair`: `∫ e^{tx} Ai(x+a) Ai(x+b) = airyElt t a b`.
* `pointwise_level`: `n^{1/12} φ_N(X_n(x)) = Ai(x - (N-n)h) + O(polylog · (h + (L-n)/L))` for
  `|N - n| ≤ H`, `|x| ≤ W` polylogarithmic (Olver at level `N`, then the exact shift
  `s - (x - (N-n)h)` of `s_sub_formula`).
* `integral_diff_le`: window `[-W₋, W₊]` plus five explicit tails (right Hermite tail by AM–GM
  against the kernel bound and orthonormality, left tails by `|φ| ≤ K₇`, Airy right tail by
  `abs_Ai_le`); `tails_le`, `window_numerics`: bookkeeping with `W₊ = 8 tt²`, `W₋ = 8 tt⁵/β`,
  `tt = (u/2)^{1/3}`.
-/

open MeasureTheory Real Set
open MellinAveraging.Literature MellinAveraging.Airy

noncomputable section

namespace MellinAveraging.Defect.Mean.MatrixElementAux

/-! ### Elementary real inequalities -/

theorem abs_rpow_sub_one_le {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |r ^ θ - 1| ≤ |r - 1| := by
  rcases le_total 1 r with h1 | h1
  · have a : 1 ≤ r ^ θ := Real.one_le_rpow h1 hθ0
    have b : r ^ θ ≤ r := by
      calc r ^ θ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hθ1
        _ = r := Real.rpow_one r
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have a : r ^ θ ≤ 1 := Real.rpow_le_one hr.le h1 hθ0
    have b : r ≤ r ^ θ := by
      calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
        _ ≤ r ^ θ := Real.rpow_le_rpow_of_exponent_ge hr h1 hθ1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- `|a^{-θ} - b^{-θ}| ≤ a^{-θ} |a - b| / b` for `θ ∈ [0,1]`. -/
theorem abs_rpow_neg_sub_le {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |a ^ (-θ) - b ^ (-θ)| ≤ a ^ (-θ) * (|a - b| / b) := by
  have hab : 0 < a / b := div_pos ha hb
  have haθ : 0 < a ^ θ := Real.rpow_pos_of_pos ha θ
  have hbθ : 0 < b ^ θ := Real.rpow_pos_of_pos hb θ
  have e : b ^ (-θ) = a ^ (-θ) * (a / b) ^ θ := by
    rw [Real.div_rpow ha.le hb.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le]
    field_simp
  have h1 := abs_rpow_sub_one_le hab hθ0 hθ1
  have h2 : |a / b - 1| = |a - b| / b := by
    rw [div_sub_one hb.ne', abs_div, abs_of_pos hb]
  have hapos : 0 < a ^ (-θ) := Real.rpow_pos_of_pos ha _
  rw [e, show a ^ (-θ) - a ^ (-θ) * (a / b) ^ θ = a ^ (-θ) * (-((a / b) ^ θ - 1)) by ring,
    abs_mul, abs_neg, abs_of_pos hapos, ← h2]
  exact mul_le_mul_of_nonneg_left h1 hapos.le

theorem abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have key : ∀ x y : ℝ, x ≤ y → y ≤ M → Real.exp y - Real.exp x ≤ Real.exp M * (y - x) := by
    intro x y hxy hyM
    have h1 : Real.exp x = Real.exp y * Real.exp (x - y) := by rw [← Real.exp_add]; ring_nf
    have h2 : 1 - (y - x) ≤ Real.exp (x - y) := by linarith [Real.add_one_le_exp (x - y)]
    have h3 : Real.exp y ≤ Real.exp M := Real.exp_le_exp.2 hyM
    have h4 : 0 ≤ y - x := by linarith
    calc Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (x - y)) := by rw [h1]; ring
      _ ≤ Real.exp y * (y - x) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp M * (y - x) := mul_le_mul_of_nonneg_right h3 h4
  rcases le_total a b with h | h
  · have := key a b h hb
    have e1 : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have e2 : |Real.exp a - Real.exp b| = Real.exp b - Real.exp a := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.exp_le_exp.2 h])]
    rw [e1, e2]; exact this
  · have := key b a h ha
    have e1 : |a - b| = a - b := abs_of_nonneg (by linarith)
    have e2 : |Real.exp a - Real.exp b| = Real.exp a - Real.exp b :=
      abs_of_nonneg (by linarith [Real.exp_le_exp.2 h])
    rw [e1, e2]; exact this

theorem rpow_neg_third_cube {a : ℝ} (ha : 0 < a) : (a ^ (-(1 / 3 : ℝ))) ^ 3 = a⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le,
    show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

theorem le_of_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb (by norm_num)).1 h

theorem integral_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, Real.exp (-(b * |x|)) = 2 / b := by
  have h := integral_comp_abs (f := fun y => Real.exp (-(b * y)))
  rw [h]
  have h2 := integral_exp_mul_Ioi (a := -b) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at h2
  simp_rw [← neg_mul]
  rw [h2]
  field_simp

/-! ### Edge change of variables -/

theorem integral_comp_edgePoint {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ) :
    ∫ x, g (Hermite.paperEdgePoint n x) = (n : ℝ) ^ (1 / 6 : ℝ) * ∫ X, g X := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s := (n : ℝ) ^ (-(1 / 6 : ℝ)) with hs_def
  have hs : 0 < s := Real.rpow_pos_of_pos hn' _
  have h1 : ∫ x, g (2 * √(n : ℝ) + s * x) = |s⁻¹| • ∫ y, g (2 * √(n : ℝ) + y) :=
    Measure.integral_comp_mul_left (fun y => g (2 * √(n : ℝ) + y)) s
  have h2 := integral_add_left_eq_self (μ := (volume : Measure ℝ)) g (2 * √(n : ℝ))
  show ∫ x, g (2 * √(n : ℝ) + s * x) = _
  rw [h1, h2, smul_eq_mul, abs_of_pos (inv_pos.2 hs), hs_def, ← Real.rpow_neg hn'.le, neg_neg]

theorem integrable_comp_edgePoint {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun x => g (Hermite.paperEdgePoint n x)) := by
  have hs : (n : ℝ) ^ (-(1 / 6 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  exact (hg.comp_add_left (2 * √(n : ℝ))).comp_mul_left' hs

theorem edgeWeight_edgePoint {n : ℕ} (hn : 0 < n) (τ x : ℝ) :
    EdgeBounds.edgeWeight n τ (Hermite.paperEdgePoint n x) = Real.exp (τ * x) := by
  unfold EdgeBounds.edgeWeight Hermite.paperEdgePoint
  congr 1
  have h6 := EdgeBounds.rpow_sixth_mul_rpow_neg_sixth hn
  calc τ * (n : ℝ) ^ (1 / 6 : ℝ) * (2 * √(n : ℝ) + (n : ℝ) ^ (-(1 / 6 : ℝ)) * x - 2 * √(n : ℝ))
      = τ * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) * x := by ring
    _ = τ * x := by rw [h6, mul_one]

/-- The matrix element in the edge variable `X = X_n(x)`. -/
theorem modeElt_eq {n : ℕ} (hn : 0 < n) (τ : ℝ) (i k : ℕ) :
    modeElt n τ i k = ∫ x, (n : ℝ) ^ (-(1 / 6 : ℝ)) * (Real.exp (τ * x) *
      (Hermite.gueHermiteFun i (Hermite.paperEdgePoint n x) *
        Hermite.gueHermiteFun k (Hermite.paperEdgePoint n x))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := integral_comp_edgePoint hn (fun X => EdgeBounds.edgeWeight n τ X *
    (Hermite.gueHermiteFun i X * Hermite.gueHermiteFun k X))
  simp only [edgeWeight_edgePoint hn] at h
  unfold modeElt
  rw [integral_const_mul, h, ← mul_assoc, ← Real.rpow_add hn']
  norm_num

theorem integrable_modeElt_integrand {n : ℕ} (hn : 0 < n) (τ : ℝ) (i k : ℕ) :
    Integrable (fun x => (n : ℝ) ^ (-(1 / 6 : ℝ)) * (Real.exp (τ * x) *
      (Hermite.gueHermiteFun i (Hermite.paperEdgePoint n x) *
        Hermite.gueHermiteFun k (Hermite.paperEdgePoint n x)))) := by
  have hg : Integrable (fun X => EdgeBounds.edgeWeight n τ X *
      (Hermite.gueHermiteFun i X * Hermite.gueHermiteFun k X)) :=
    (EdgeBounds.integrable_mul_edgeWeight i k n τ 1).congr (ae_of_all _ fun X => by ring)
  have := (integrable_comp_edgePoint hn hg).const_mul ((n : ℝ) ^ (-(1 / 6 : ℝ)))
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [edgeWeight_edgePoint hn]

theorem integrable_gueHermiteFun_sq (k : ℕ) :
    Integrable (fun X => Hermite.gueHermiteFun k X ^ 2) := by
  refine (EdgeBounds.integrable_mul_edgeWeight k k 1 0 1).congr (ae_of_all _ fun X => ?_)
  simp only [EdgeBounds.edgeWeight, zero_mul, Real.exp_zero]
  ring

theorem integral_sq_edgePoint {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∫ x, (n : ℝ) ^ (-(1 / 6 : ℝ)) * Hermite.gueHermiteFun k (Hermite.paperEdgePoint n x) ^ 2 = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := integral_comp_edgePoint hn (fun X => Hermite.gueHermiteFun k X ^ 2)
  have h1 : ∫ X, Hermite.gueHermiteFun k X ^ 2 = 1 := by
    have := Hermite.integral_gueHermiteFun_mul k k
    simp only [ite_true] at this
    simpa [sq] using this
  rw [integral_const_mul, h, h1, mul_one, ← Real.rpow_add hn']
  norm_num

theorem integrable_sq_edgePoint {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Integrable (fun x => (n : ℝ) ^ (-(1 / 6 : ℝ)) *
      Hermite.gueHermiteFun k (Hermite.paperEdgePoint n x) ^ 2) :=
  (integrable_comp_edgePoint hn (integrable_gueHermiteFun_sq k)).const_mul _

theorem sq_le_edgeKernel {n i : ℕ} (hi : i < n) (x : ℝ) :
    (n : ℝ) ^ (-(1 / 6 : ℝ)) * Hermite.gueHermiteFun i (Hermite.paperEdgePoint n x) ^ 2 ≤
      Hermite.edgeKernel n x x := by
  rw [← Hermite.paper_edgeKernel_eq]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  unfold Hermite.gueKernel
  rw [sq]
  exact Finset.single_le_sum (f := fun k => Hermite.gueHermiteFun k (Hermite.paperEdgePoint n x) *
    Hermite.gueHermiteFun k (Hermite.paperEdgePoint n x))
    (fun k _ => mul_self_nonneg _) (Finset.mem_range.2 hi)

/-! ### The Airy side -/

theorem integral_airy_pair {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    ∫ x, Real.exp (t * x) * (Ai (x + a) * Ai (x + b)) = airyElt t a b := by
  have h := integral_exp_mul_Ai_shift ht a (b - a)
  rw [show a + (b - a) = b by ring] at h
  rw [h, airyElt, ← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integrable_airy_pair {t : ℝ} (ht : 0 < t) {CA : ℝ} (hCA : ∀ y, |Ai y| ≤ CA) (a b : ℝ) :
    Integrable (fun x => Real.exp (t * x) * (Ai (x + a) * Ai (x + b))) := by
  have h1 := (((integrable_exp_mul_Ai ht).comp_add_right a).abs).const_mul
    (CA * Real.exp (-(t * a)))
  refine h1.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_Ai.comp (continuous_id.add continuous_const)).mul
        (continuous_Ai.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
  · simp only [Real.norm_eq_abs]
    have hCA0 : 0 ≤ CA := (abs_nonneg _).trans (hCA 0)
    have e : Real.exp (t * x) = Real.exp (-(t * a)) * Real.exp (t * (x + a)) := by
      rw [← Real.exp_add]; ring_nf
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _), e]
    have := hCA (x + b)
    have h0 : 0 ≤ Real.exp (-(t * a)) * Real.exp (t * (x + a)) * |Ai (x + a)| := by positivity
    calc Real.exp (-(t * a)) * Real.exp (t * (x + a)) * (|Ai (x + a)| * |Ai (x + b)|)
        = (Real.exp (-(t * a)) * Real.exp (t * (x + a)) * |Ai (x + a)|) * |Ai (x + b)| := by ring
      _ ≤ (Real.exp (-(t * a)) * Real.exp (t * (x + a)) * |Ai (x + a)|) * CA :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring

/-! ### One Hermite function at a shifted level, against `Ai` -/

theorem olver_at_point {δ D₀ : ℝ} {k : ℕ}
    (hOl : ∀ N : ℕ, 0 < N → ∀ S : ℝ, 0 ≤ S → S + 3 ≤ (N : ℝ) ^ δ →
      ∀ s ∈ Icc (-(S + 2)) (S + 2), |Hermite.edgeFunShift N s - Ai s| ≤
        D₀ * (4 + S) ^ k * Hermite.edgeEps N ^ 2)
    {N : ℕ} (hN : 0 < N) {S : ℝ} (hS : 0 ≤ S) (hwin : S + 3 ≤ (N : ℝ) ^ δ) {Y : ℝ}
    (hs : |(N : ℝ) ^ (1 / 6 : ℝ) * (Y - 2 * √(N : ℝ)) - (N : ℝ) ^ (-(1 / 3 : ℝ)) / 2| ≤ S + 2) :
    |(N : ℝ) ^ (1 / 12 : ℝ) * Hermite.gueHermiteFun N Y -
        Ai ((N : ℝ) ^ (1 / 6 : ℝ) * (Y - 2 * √(N : ℝ)) - (N : ℝ) ^ (-(1 / 3 : ℝ)) / 2)| ≤
      D₀ * (4 + S) ^ k * ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
  set s := (N : ℝ) ^ (1 / 6 : ℝ) * (Y - 2 * √(N : ℝ)) - (N : ℝ) ^ (-(1 / 3 : ℝ)) / 2 with hs_def
  have h := hOl N hN S hS hwin s ⟨by linarith [(abs_le.1 hs).1], (abs_le.1 hs).2⟩
  rw [Hermite.paper_edgeFunShift_eq, Hermite.edgeEps_eq] at h
  have hY : Hermite.paperEdgePoint N (s + (N : ℝ) ^ (-(1 / 3 : ℝ)) / 2) = Y := by
    rw [hs_def, sub_add_cancel, Hermite.paperEdgePoint, ← mul_assoc,
      mul_comm ((N : ℝ) ^ (-(1 / 6 : ℝ))), EdgeBounds.rpow_sixth_mul_rpow_neg_sixth hN, one_mul]
    ring
  rw [hY] at h
  exact h

theorem s_formula {n N x : ℝ} (hn : 0 < n) (hN : 0 < N) :
    N ^ (1 / 6 : ℝ) * (2 * √n + n ^ (-(1 / 6 : ℝ)) * x - 2 * √N) - N ^ (-(1 / 3 : ℝ)) / 2 =
      (N / n) ^ (1 / 6 : ℝ) * x - 2 * N ^ (-(1 / 3 : ℝ)) * (√N * (√N - √n)) -
        N ^ (-(1 / 3 : ℝ)) / 2 := by
  have e1 : N ^ (1 / 6 : ℝ) * n ^ (-(1 / 6 : ℝ)) = (N / n) ^ (1 / 6 : ℝ) := by
    rw [Real.div_rpow hN.le hn.le, Real.rpow_neg hn.le]
    ring
  have e2 : N ^ (1 / 6 : ℝ) = N ^ (-(1 / 3 : ℝ)) * √N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]
    norm_num
  rw [← e1]
  linear_combination (2 * √n - 2 * √N) * e2

theorem s_sub_formula {n N x h m ρ : ℝ} (hn : 0 ≤ n) (hN : 0 ≤ N) :
    ρ * x - 2 * m * (√N * (√N - √n)) - m / 2 - (x - (N - n) * h) =
      (ρ - 1) * x + (N - n) * (h - m) - m * (√N - √n) ^ 2 - m / 2 := by
  have ha := Real.sq_sqrt hN
  have hb := Real.sq_sqrt hn
  linear_combination (-m) * ha + m * hb

theorem sqrt_sub_bounds {n N : ℝ} (hn : 0 < n) (hN : 0 ≤ N) :
    |√N * (√N - √n)| ≤ |N - n| ∧ (√N - √n) ^ 2 ≤ (N - n) ^ 2 / n := by
  have ha := Real.sq_sqrt hN
  have hb := Real.sq_sqrt hn.le
  have ha0 := Real.sqrt_nonneg N
  have hb0 : 0 < √n := Real.sqrt_pos.2 hn
  have hfac : N - n = (√N + √n) * (√N - √n) := by linear_combination -ha + hb
  constructor
  · rw [abs_mul, abs_of_nonneg ha0, hfac, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √N + √n)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · rw [le_div_iff₀ hn, hfac, mul_pow]
    have : n ≤ (√N + √n) ^ 2 := by nlinarith
    calc (√N - √n) ^ 2 * n ≤ (√N - √n) ^ 2 * (√N + √n) ^ 2 :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = (√N + √n) ^ 2 * (√N - √n) ^ 2 := by ring

theorem abs_div_sub_one {a b : ℝ} (hb : 0 < b) : |a / b - 1| = |a - b| / b := by
  rw [div_sub_one hb.ne', abs_div, abs_of_pos hb]

set_option maxHeartbeats 4000000 in
/-- **Hermite at level `N` versus `Ai` at the shifted argument**, on a window `|x| ≤ W`. -/
theorem pointwise_level {δ D₀ : ℝ} {k : ℕ} (hD₀ : 0 ≤ D₀)
    (hOl : ∀ N : ℕ, 0 < N → ∀ S : ℝ, 0 ≤ S → S + 3 ≤ (N : ℝ) ^ δ →
      ∀ s ∈ Icc (-(S + 2)) (S + 2), |Hermite.edgeFunShift N s - Ai s| ≤
        D₀ * (4 + S) ^ k * Hermite.edgeEps N ^ 2)
    {CA CA' : ℝ} (hCA0 : 0 ≤ CA) (hCA : ∀ y, |Ai y| ≤ CA) (hCA'0 : 0 ≤ CA')
    (hCA' : ∀ y, |Ai' y| ≤ CA' * (1 + |y|) ^ (1 / 4 : ℝ))
    {L n N : ℕ} {H D w W : ℝ} (hn0 : 0 < n) (hN0 : 0 < N)
    (hLn : (L : ℝ) ≤ 2 * n) (hnL : (n : ℝ) ≤ L)
    (hNn : |(N : ℝ) - n| ≤ H) (hH4 : 4 * H ≤ L)
    (hHh : H * (L : ℝ) ^ (-(1 / 3 : ℝ)) ≤ D * w) (hD : 0 ≤ D) (hw : 1 ≤ w)
    (hW : 0 ≤ W) (hwin : 2 * W + 4 * D * w + 3 ≤ (N : ℝ) ^ δ)
    {x : ℝ} (hx : |x| ≤ W) :
    |(n : ℝ) ^ (1 / 12 : ℝ) * Hermite.gueHermiteFun N (Hermite.paperEdgePoint n x) -
        Ai (x - ((N : ℝ) - n) * (L : ℝ) ^ (-(1 / 3 : ℝ)))| ≤
      (8 * D₀ * (4 + (2 * W + 4 * D * w)) ^ k + 4 * D * w * CA +
        CA' * (2 * W + 4 * D * w + 3) * (2 * D * w * W + 6 * D ^ 2 * w ^ 2 + 2 * D * w + 1)) *
        ((L : ℝ) ^ (-(1 / 3 : ℝ)) + ((L : ℝ) - n) / L) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hLR : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hH0 : 0 ≤ H := (abs_nonneg _).trans hNn
  obtain ⟨hNn1, hNn2⟩ := abs_le.1 hNn
  have hNL4 : (L : ℝ) ≤ 4 * N := by linarith
  have hDw : 0 ≤ D * w := mul_nonneg hD (by linarith)
  -- the Olver step, at `Y = X_n(x)`
  have hsf := s_formula (x := x) hnR hNR
  have hsq := sqrt_sub_bounds hnR hNR.le
  have hmh := abs_rpow_neg_sub_le hNR hLR (θ := 1 / 3) (by norm_num) (by norm_num)
  have hm3 := rpow_neg_third_cube hNR
  have hm0 : 0 < (N : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hNR _
  have hh3 := rpow_neg_third_cube hLR
  have hh0 : 0 < (L : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hLR _
  have hρ := abs_rpow_sub_one_le (div_pos hNR hnR) (θ := 1 / 6) (by norm_num) (by norm_num)
  have hρ' := abs_rpow_sub_one_le (div_pos hnR hNR) (θ := 1 / 12) (by norm_num) (by norm_num)
  have hρ'e : ((n : ℝ) / N) ^ (1 / 12 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) = (n : ℝ) ^ (1 / 12 : ℝ) := by
    rw [Real.div_rpow hnR.le hNR.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hNR _).ne']
  rw [abs_div_sub_one hnR] at hρ
  rw [abs_div_sub_one hNR] at hρ'
  rw [← hρ'e]
  unfold Hermite.paperEdgePoint
  -- names
  obtain ⟨h, hh_def⟩ : ∃ h, h = (L : ℝ) ^ (-(1 / 3 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m, m = (N : ℝ) ^ (-(1 / 3 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ, ρ = ((N : ℝ) / n) ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  obtain ⟨ρ', hρ'_def⟩ : ∃ ρ', ρ' = ((n : ℝ) / N) ^ (1 / 12 : ℝ) := ⟨_, rfl⟩
  obtain ⟨P, hP_def⟩ : ∃ P, P = √(N : ℝ) * (√(N : ℝ) - √(n : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ Q, Q = (√(N : ℝ) - √(n : ℝ)) ^ 2 := ⟨_, rfl⟩
  have hΔ := s_sub_formula (x := x) (h := h) (m := m) (ρ := ρ) hnR.le hNR.le
  rw [← hP_def, ← hQ_def] at hΔ
  rw [← hP_def, ← hQ_def] at hsq
  rw [← hm_def, ← hρ_def, ← hP_def] at hsf
  rw [← hm_def, ← hh_def] at hmh
  rw [← hm_def] at hm3 hm0
  rw [← hh_def] at hh3 hh0 hHh ⊢
  rw [← hρ_def] at hρ
  rw [← hρ'_def] at hρ' ⊢
  -- elementary bounds
  have hh1 : h ≤ 1 := le_of_cube_le hh0.le zero_le_one (by
    rw [hh3, one_pow]; exact inv_le_one_of_one_le₀ hL1)
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hm2h : m ≤ 2 * h := le_of_cube_le hm0.le (by linarith) (by
    rw [hm3, mul_pow, hh3, show (2 : ℝ) ^ 3 * (L : ℝ)⁻¹ = 8 / L by ring, inv_eq_one_div,
      div_le_div_iff₀ hNR hLR]
    linarith)
  have hm1 : m ≤ 1 := le_of_cube_le hm0.le zero_le_one (by
    rw [hm3, one_pow]; exact inv_le_one_of_one_le₀ hN1)
  have hHL : H / L ≤ D * w * h ^ 2 := by
    rw [div_eq_mul_inv, ← hh3]
    calc H * h ^ 3 = (H * h) * h ^ 2 := by ring
      _ ≤ (D * w) * h ^ 2 := mul_le_mul_of_nonneg_right hHh (sq_nonneg h)
  have hHn : H / n ≤ 2 * (D * w * h ^ 2) := by
    calc H / n ≤ H / (L / 2) := div_le_div_of_nonneg_left hH0 (by positivity) (by linarith)
      _ = 2 * (H / L) := by field_simp
      _ ≤ 2 * (D * w * h ^ 2) := by linarith
  have hHN : H / N ≤ 4 * (D * w * h ^ 2) := by
    calc H / N ≤ H / (L / 4) := div_le_div_of_nonneg_left hH0 (by positivity) (by linarith)
      _ = 4 * (H / L) := by field_simp
      _ ≤ 4 * (D * w * h ^ 2) := by linarith
  have hHn2 : H / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hnR]; linarith
  have hHN1 : H / N ≤ 1 := by
    rw [div_le_iff₀ hNR]; linarith
  have hNn' : |(N : ℝ) - n| / n ≤ H / n := div_le_div_of_nonneg_right hNn hnR.le
  have hnN' : |(n : ℝ) - N| / N ≤ H / N := by
    rw [abs_sub_comm]; exact div_le_div_of_nonneg_right hNn hNR.le
  have hρ1 : |ρ - 1| ≤ 2 * (D * w * h ^ 2) := hρ.trans (hNn'.trans hHn)
  have hρ2 : ρ ≤ 2 := by linarith [(abs_le.1 (hρ.trans (hNn'.trans hHn2))).2]
  have hρ'1 : |ρ' - 1| ≤ 4 * (D * w * h ^ 2) := hρ'.trans (hnN'.trans hHN)
  have hρ'2 : ρ' ≤ 2 := by linarith [(abs_le.1 (hρ'.trans (hnN'.trans hHN1))).2]
  have hρ'0 : 0 ≤ ρ' := by rw [hρ'_def]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ_def]; positivity
  have hP : |P| ≤ H := hsq.1.trans hNn
  have hQ0 : 0 ≤ Q := by rw [hQ_def]; positivity
  have hQ : Q ≤ H * (2 * (D * w * h ^ 2)) := by
    calc Q ≤ ((N : ℝ) - n) ^ 2 / n := hsq.2
      _ ≤ H ^ 2 / n := by
          apply div_le_div_of_nonneg_right _ hnR.le
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hNn 2
      _ = H * (H / n) := by ring
      _ ≤ H * (2 * (D * w * h ^ 2)) := mul_le_mul_of_nonneg_left hHn hH0
  have hNL : |(N : ℝ) - L| ≤ H + ((L : ℝ) - n) := by
    rw [abs_le]; constructor <;> linarith
  have hLn0 : 0 ≤ ((L : ℝ) - n) / L := div_nonneg (by linarith) hLR.le
  -- `s` is in the window
  set S := 2 * W + 4 * D * w with hS_def
  have hS0 : 0 ≤ S := by positivity
  obtain ⟨s, hs_def⟩ : ∃ s, s = ρ * x - 2 * m * P - m / 2 := ⟨_, rfl⟩
  have hsabs : |s| ≤ S + 2 := by
    rw [hs_def]
    have h1 : |ρ * x| ≤ 2 * W := by
      rw [abs_mul, abs_of_nonneg hρ0]
      exact mul_le_mul hρ2 hx (abs_nonneg _) (by norm_num)
    have h2 : |2 * m * P| ≤ 4 * D * w := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * m)]
      calc 2 * m * |P| ≤ 2 * (2 * h) * H :=
            mul_le_mul (by linarith) hP (abs_nonneg _) (by positivity)
        _ = 4 * (H * h) := by ring
        _ ≤ 4 * (D * w) := by linarith
        _ = 4 * D * w := by ring
    have h3 : |m / 2| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; linarith
    calc |ρ * x - 2 * m * P - m / 2| ≤ |ρ * x| + |2 * m * P| + |m / 2| := by
          have := abs_sub (ρ * x - 2 * m * P) (m / 2)
          have := abs_sub (ρ * x) (2 * m * P)
          linarith
      _ ≤ 2 * W + 4 * D * w + 1 := by linarith
      _ ≤ S + 2 := by rw [hS_def]; linarith
  have hsS : |(N : ℝ) ^ (1 / 6 : ℝ) * (2 * √(n : ℝ) + (n : ℝ) ^ (-(1 / 6 : ℝ)) * x - 2 * √(N : ℝ)) -
      (N : ℝ) ^ (-(1 / 3 : ℝ)) / 2| ≤ S + 2 := by
    rw [← hm_def, hsf, ← hs_def]; exact hsabs
  have hol := olver_at_point hOl hN0 hS0 hwin hsS
  rw [← hm_def, hsf, ← hs_def] at hol
  -- the target argument is in the window too
  obtain ⟨A₀, hA₀_def⟩ : ∃ A₀, A₀ = x - ((N : ℝ) - n) * h := ⟨_, rfl⟩
  rw [← hA₀_def]
  have hA₀abs : |A₀| ≤ S + 2 := by
    rw [hA₀_def]
    have : |((N : ℝ) - n) * h| ≤ D * w := by
      rw [abs_mul, abs_of_pos hh0]
      exact (mul_le_mul_of_nonneg_right hNn hh0.le).trans hHh
    have := abs_sub x (((N : ℝ) - n) * h)
    rw [hS_def]; nlinarith
  -- the shift `s - A₀`
  have hΔb : |s - A₀| ≤ (2 * D * w * W + 6 * D ^ 2 * w ^ 2 + 2 * D * w + 1) *
      (h + ((L : ℝ) - n) / L) := by
    rw [hs_def, hA₀_def, hΔ]
    have t1 : |(ρ - 1) * x| ≤ 2 * D * w * W * h := by
      rw [abs_mul]
      calc |ρ - 1| * |x| ≤ (2 * (D * w * h ^ 2)) * W :=
            mul_le_mul hρ1 hx (abs_nonneg _) (by positivity)
        _ ≤ (2 * (D * w * h)) * W := by
            apply mul_le_mul_of_nonneg_right _ hW
            have := mul_le_mul_of_nonneg_left hh2 hDw
            linarith
        _ = 2 * D * w * W * h := by ring
    have t2 : |((N : ℝ) - n) * (h - m)| ≤ 2 * D ^ 2 * w ^ 2 * h + 2 * D * w * (((L : ℝ) - n) / L) := by
      rw [abs_mul, abs_sub_comm h m]
      have hb1 : |m - h| ≤ 2 * h * ((H + ((L : ℝ) - n)) / L) := by
        refine hmh.trans ?_
        apply mul_le_mul hm2h (div_le_div_of_nonneg_right hNL hLR.le) (by positivity) (by positivity)
      calc |(N : ℝ) - n| * |m - h| ≤ H * (2 * h * ((H + ((L : ℝ) - n)) / L)) :=
            mul_le_mul hNn hb1 (abs_nonneg _) hH0
        _ = 2 * (H * h) * (H / L) + 2 * (H * h) * (((L : ℝ) - n) / L) := by ring
        _ ≤ 2 * (D * w) * (D * w * h ^ 2) + 2 * (D * w) * (((L : ℝ) - n) / L) := by
            gcongr
        _ ≤ 2 * (D * w) * (D * w * h) + 2 * (D * w) * (((L : ℝ) - n) / L) := by
            gcongr
        _ = 2 * D ^ 2 * w ^ 2 * h + 2 * D * w * (((L : ℝ) - n) / L) := by ring
    have t3 : |m * Q| ≤ 4 * D ^ 2 * w ^ 2 * h := by
      rw [abs_of_nonneg (mul_nonneg hm0.le hQ0)]
      calc m * Q ≤ (2 * h) * (H * (2 * (D * w * h ^ 2))) :=
            mul_le_mul hm2h hQ hQ0 (by positivity)
        _ = 4 * (H * h) * (D * w) * h ^ 2 := by ring
        _ ≤ 4 * (D * w) * (D * w) * h := by
            have := mul_le_mul_of_nonneg_left hh2 hDw
            have h5 : 0 ≤ 4 * (D * w) := by positivity
            calc 4 * (H * h) * (D * w) * h ^ 2 ≤ 4 * (D * w) * (D * w) * h ^ 2 := by gcongr
              _ ≤ 4 * (D * w) * (D * w) * h := by gcongr
        _ = 4 * D ^ 2 * w ^ 2 * h := by ring
    have t4 : |m / 2| ≤ h := by rw [abs_of_pos (by positivity)]; linarith
    have tri : |(ρ - 1) * x + ((N : ℝ) - n) * (h - m) - m * Q - m / 2| ≤
        |(ρ - 1) * x| + |((N : ℝ) - n) * (h - m)| + |m * Q| + |m / 2| := by
      have a1 := abs_sub ((ρ - 1) * x + ((N : ℝ) - n) * (h - m) - m * Q) (m / 2)
      have a2 := abs_sub ((ρ - 1) * x + ((N : ℝ) - n) * (h - m)) (m * Q)
      have a3 := abs_add_le ((ρ - 1) * x) (((N : ℝ) - n) * (h - m))
      linarith
    have hfin : 2 * D * w * W * h + (2 * D ^ 2 * w ^ 2 * h + 2 * D * w * (((L : ℝ) - n) / L)) +
        4 * D ^ 2 * w ^ 2 * h + h ≤ (2 * D * w * W + 6 * D ^ 2 * w ^ 2 + 2 * D * w + 1) *
          (h + ((L : ℝ) - n) / L) := by
      have e : (2 * D * w * W + 6 * D ^ 2 * w ^ 2 + 2 * D * w + 1) * (h + ((L : ℝ) - n) / L) =
          (2 * D * w * W * h + (2 * D ^ 2 * w ^ 2 * h + 2 * D * w * (((L : ℝ) - n) / L)) +
            4 * D ^ 2 * w ^ 2 * h + h) + (2 * D * w * h +
              (2 * D * w * W + 6 * D ^ 2 * w ^ 2 + 1) * (((L : ℝ) - n) / L)) := by ring
      rw [e]
      have : 0 ≤ 2 * D * w * h + (2 * D * w * W + 6 * D ^ 2 * w ^ 2 + 1) * (((L : ℝ) - n) / L) :=
        add_nonneg (by positivity) (mul_nonneg (by positivity) hLn0)
      linarith
    linarith
  -- `Ai` is Lipschitz on the window
  have hAiL : |Ai s - Ai A₀| ≤ CA' * (S + 3) * |s - A₀| := by
    have hmem_s : s ∈ Icc (-(S + 2)) (S + 2) := ⟨by linarith [(abs_le.1 hsabs).1], (abs_le.1 hsabs).2⟩
    have hmem_A : A₀ ∈ Icc (-(S + 2)) (S + 2) :=
      ⟨by linarith [(abs_le.1 hA₀abs).1], (abs_le.1 hA₀abs).2⟩
    have hA'b : ∀ y ∈ Icc (-(S + 2)) (S + 2), ‖Ai' y‖ ≤ CA' * (S + 3) := by
      intro y hy
      rw [Real.norm_eq_abs]
      refine (hCA' y).trans (mul_le_mul_of_nonneg_left ?_ hCA'0)
      have hy' : |y| ≤ S + 2 := abs_le.2 ⟨hy.1, hy.2⟩
      have h1y : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
      calc (1 + |y|) ^ (1 / 4 : ℝ) ≤ (1 + |y|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1y (by norm_num)
        _ = 1 + |y| := Real.rpow_one _
        _ ≤ S + 3 := by linarith
    have := (convex_Icc (-(S + 2)) (S + 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hasDerivAt_Ai y).hasDerivWithinAt) hA'b hmem_A hmem_s
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at this
  -- assemble
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ, Φ = (N : ℝ) ^ (1 / 12 : ℝ) *
      Hermite.gueHermiteFun N (2 * √(n : ℝ) + (n : ℝ) ^ (-(1 / 6 : ℝ)) * x) := ⟨_, rfl⟩
  rw [← hΦ_def] at hol
  rw [mul_assoc, ← hΦ_def]
  have hm2 : m ^ 2 ≤ 4 * h := by nlinarith
  have hk0 : 0 ≤ D₀ * (4 + S) ^ k := by positivity
  have T1 : ρ' * |Φ - Ai s| ≤ 8 * D₀ * (4 + S) ^ k * h := by
    calc ρ' * |Φ - Ai s| ≤ 2 * (D₀ * (4 + S) ^ k * m ^ 2) :=
          mul_le_mul hρ'2 hol (abs_nonneg _) (by norm_num)
      _ ≤ 2 * (D₀ * (4 + S) ^ k * (4 * h)) := by gcongr
      _ = 8 * D₀ * (4 + S) ^ k * h := by ring
  have T2 : |ρ' - 1| * |Ai s| ≤ 4 * D * w * CA * h := by
    calc |ρ' - 1| * |Ai s| ≤ (4 * (D * w * h ^ 2)) * CA :=
          mul_le_mul hρ'1 (hCA s) (abs_nonneg _) (by positivity)
      _ ≤ (4 * (D * w * h)) * CA := by
          apply mul_le_mul_of_nonneg_right _ hCA0
          have := mul_le_mul_of_nonneg_left hh2 hDw
          linarith
      _ = 4 * D * w * CA * h := by ring
  have hsplit : ρ' * Φ - Ai A₀ = ρ' * (Φ - Ai s) + (ρ' - 1) * Ai s + (Ai s - Ai A₀) := by ring
  have T3 := mul_le_mul_of_nonneg_left hΔb (by positivity : 0 ≤ CA' * (S + 3))
  rw [hsplit]
  calc |ρ' * (Φ - Ai s) + (ρ' - 1) * Ai s + (Ai s - Ai A₀)|
      ≤ ρ' * |Φ - Ai s| + |ρ' - 1| * |Ai s| + |Ai s - Ai A₀| := by
        have a1 := abs_add_le (ρ' * (Φ - Ai s) + (ρ' - 1) * Ai s) (Ai s - Ai A₀)
        have a2 := abs_add_le (ρ' * (Φ - Ai s)) ((ρ' - 1) * Ai s)
        rw [abs_mul, abs_mul, abs_of_nonneg hρ'0] at a2
        linarith
    _ ≤ 8 * D₀ * (4 + S) ^ k * h + 4 * D * w * CA * h +
          CA' * (S + 3) * ((2 * D * w * W + 6 * D ^ 2 * w ^ 2 + 2 * D * w + 1) *
            (h + ((L : ℝ) - n) / L)) := by linarith [hAiL]
    _ ≤ _ := by
        rw [hS_def]
        have hB : 0 ≤ 8 * D₀ * (4 + (2 * W + 4 * D * w)) ^ k + 4 * D * w * CA := by positivity
        nlinarith


/-! ### Window and tails, pointwise -/

theorem window_le {c h τ t x a b A B e CA M W : ℝ} (hh : 0 ≤ h) (hCA : 0 ≤ CA)
    (he : 0 ≤ e) (ha : |a - A| ≤ e) (hb : |b - B| ≤ e) (hA : |A| ≤ CA) (hB : |B| ≤ CA)
    (hτx : τ * x ≤ M) (htx : t * x ≤ M) (hxW : |x| ≤ W) :
    |c * (Real.exp (τ * x) * (a * b)) - h * (Real.exp (t * x) * (A * B))| ≤
      Real.exp M * ((|c - h| + h * (|τ - t| * W)) * (CA + e) ^ 2 + h * (e * (2 * CA + e))) := by
  have hE := abs_exp_sub_exp_le hτx htx
  rw [show τ * x - t * x = (τ - t) * x by ring, abs_mul] at hE
  have hE' : |Real.exp (τ * x) - Real.exp (t * x)| ≤ Real.exp M * (|τ - t| * W) :=
    hE.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxW (abs_nonneg _))
      (Real.exp_pos _).le)
  have ha' : |a| ≤ CA + e := by
    have := abs_sub_abs_le_abs_sub a A; linarith
  have hb' : |b| ≤ CA + e := by
    have := abs_sub_abs_le_abs_sub b B; linarith
  have hCAe : 0 ≤ CA + e := by linarith
  have hab : |a * b| ≤ (CA + e) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul ha' hb' (abs_nonneg _) hCAe
  have hd : |a * b - A * B| ≤ e * (2 * CA + e) := by
    rw [show a * b - A * B = (a - A) * b + A * (b - B) by ring]
    calc |(a - A) * b + A * (b - B)| ≤ |(a - A) * b| + |A * (b - B)| := abs_add_le _ _
      _ = |a - A| * |b| + |A| * |b - B| := by rw [abs_mul, abs_mul]
      _ ≤ e * (CA + e) + CA * e :=
          add_le_add (mul_le_mul ha hb' (abs_nonneg _) he) (mul_le_mul hA hb (abs_nonneg _) hCA)
      _ = e * (2 * CA + e) := by ring
  have e1 : Real.exp (τ * x) ≤ Real.exp M := Real.exp_le_exp.2 hτx
  have e2 : Real.exp (t * x) ≤ Real.exp M := Real.exp_le_exp.2 htx
  have hM : 0 ≤ Real.exp M := (Real.exp_pos _).le
  have T1 : |(c - h) * Real.exp (τ * x) * (a * b)| ≤ |c - h| * Real.exp M * (CA + e) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)) hab (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hM)
  have T2 : |h * (Real.exp (τ * x) - Real.exp (t * x)) * (a * b)| ≤
      h * (Real.exp M * (|τ - t| * W)) * (CA + e) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hh]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hE' hh) hab (abs_nonneg _)
      (mul_nonneg hh ((abs_nonneg _).trans hE'))
  have T3 : |h * Real.exp (t * x) * (a * b - A * B)| ≤ h * Real.exp M * (e * (2 * CA + e)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left e2 hh) hd (abs_nonneg _) (mul_nonneg hh hM)
  have hsplit : c * (Real.exp (τ * x) * (a * b)) - h * (Real.exp (t * x) * (A * B)) =
      (c - h) * Real.exp (τ * x) * (a * b) + h * (Real.exp (τ * x) - Real.exp (t * x)) * (a * b) +
        h * Real.exp (t * x) * (a * b - A * B) := by ring
  rw [hsplit]
  have a1 := abs_add_le ((c - h) * Real.exp (τ * x) * (a * b) +
    h * (Real.exp (τ * x) - Real.exp (t * x)) * (a * b)) (h * Real.exp (t * x) * (a * b - A * B))
  have a2 := abs_add_le ((c - h) * Real.exp (τ * x) * (a * b))
    (h * (Real.exp (τ * x) - Real.exp (t * x)) * (a * b))
  have hfin : |c - h| * Real.exp M * (CA + e) ^ 2 + h * (Real.exp M * (|τ - t| * W)) * (CA + e) ^ 2 +
      h * Real.exp M * (e * (2 * CA + e)) =
      Real.exp M * ((|c - h| + h * (|τ - t| * W)) * (CA + e) ^ 2 + h * (e * (2 * CA + e))) := by
    ring
  linarith

/-- Right tail on the Hermite side: AM–GM, one factor against the kernel, one against
orthonormality. -/
theorem herm_right_tail_pt {c p r κ τ ε W x l : ℝ} (hc : 0 ≤ c) (hl : 0 < l) (hε : 0 ≤ ε)
    (hκ : c * p ^ 2 ≤ κ) (hx : W ≤ x) :
    |c * (Real.exp (τ * x) * (p * r))| ≤
      l * Real.exp (-(ε * W)) / 2 * (Real.exp ((2 * τ + ε) * x) * κ) + c * r ^ 2 / (2 * l) := by
  have h2 := ThermalMoments.two_abs_mul_le (Real.exp (τ * x) * p) r l hl
  have hexp : Real.exp (τ * x) * p * (Real.exp (τ * x) * p) = Real.exp (2 * τ * x) * p ^ 2 := by
    rw [show 2 * τ * x = τ * x + τ * x by ring, Real.exp_add]; ring
  have hexp2 : Real.exp (2 * τ * x) ≤ Real.exp (-(ε * W)) * Real.exp ((2 * τ + ε) * x) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hε (sub_nonneg.2 hx)]
  have hα : |c * (Real.exp (τ * x) * (p * r))| = c * |Real.exp (τ * x) * p * r| := by
    rw [abs_mul, abs_of_nonneg hc, mul_assoc]
  rw [hα]
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  have h3 : c * (2 * |Real.exp (τ * x) * p * r|) ≤
      c * (l * (Real.exp (2 * τ * x) * p ^ 2) + r * r / l) := by
    apply mul_le_mul_of_nonneg_left _ hc
    rw [← hexp]; exact h2
  have h4 : Real.exp (2 * τ * x) * (c * p ^ 2) ≤
      Real.exp (-(ε * W)) * Real.exp ((2 * τ + ε) * x) * κ :=
    mul_le_mul hexp2 hκ (by positivity) (by positivity)
  have h5 : c * (l * (Real.exp (2 * τ * x) * p ^ 2) + r * r / l) =
      l * (Real.exp (2 * τ * x) * (c * p ^ 2)) + c * r ^ 2 / l := by ring
  have h6 : l * Real.exp (-(ε * W)) / 2 * (Real.exp ((2 * τ + ε) * x) * κ) =
      l * (Real.exp (-(ε * W)) * Real.exp ((2 * τ + ε) * x) * κ) / 2 := by ring
  have h7 : c * r ^ 2 / (2 * l) = c * r ^ 2 / l / 2 := by ring
  rw [h6, h7]
  have h8 := mul_le_mul_of_nonneg_left h4 hl.le
  linarith

/-- Left tails: a bounded integrand against `e^{τ x}`, `x ≤ -W`. -/
theorem left_tail_pt {c p r K τ W x : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ) (hW : 0 ≤ W)
    (hp : |p| ≤ K) (hr : |r| ≤ K) (hx : x ≤ -W) :
    |c * (Real.exp (τ * x) * (p * r))| ≤
      c * K ^ 2 * Real.exp (-(τ * W / 2)) * Real.exp (-(τ / 2 * |x|)) := by
  have hx0 : x ≤ 0 := by linarith
  have he : Real.exp (τ * x) ≤ Real.exp (-(τ * W / 2)) * Real.exp (-(τ / 2 * |x|)) := by
    rw [← Real.exp_add, abs_of_nonpos hx0]; apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hτ.le (by linarith : 0 ≤ -W - x)]
  have hK : 0 ≤ K := (abs_nonneg _).trans hp
  rw [abs_mul, abs_of_nonneg hc, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
  calc c * (Real.exp (τ * x) * (|p| * |r|)) ≤
      c * ((Real.exp (-(τ * W / 2)) * Real.exp (-(τ / 2 * |x|))) * (K * K)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact mul_le_mul he (mul_le_mul hp hr (abs_nonneg _) hK) (by positivity) (by positivity)
    _ = _ := by ring

/-- Right tail on the Airy side: `|Ai(x+a)| ≤ e^{c³/3 - cx}` with `c = t + tt`. -/
theorem airy_right_tail_pt {h t tt a b x W CA : ℝ} (hh : 0 ≤ h) (ht : 0 < t) (htt : 1 / 2 ≤ tt)
    (ha : 0 ≤ a) (hCA : ∀ y, |Ai y| ≤ CA) (hW : 0 ≤ W) (hx : W ≤ x) :
    |h * (Real.exp (t * x) * (Ai (x + a) * Ai (x + b)))| ≤
      h * CA * Real.exp ((t + tt) ^ 3 / 3) * Real.exp (-(tt * W / 2)) *
        Real.exp (-(tt / 2 * |x|)) := by
  have hc : 0 < t + tt := by linarith
  have h1 := abs_Ai_le hc (x + a)
  have hden : 1 ≤ 2 * √(π * (t + tt)) := by
    have h14 : (1 / 4 : ℝ) ≤ π * (t + tt) := by nlinarith [Real.pi_gt_three]
    have e : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have := Real.sqrt_le_sqrt h14
    linarith
  have hx0 : 0 ≤ x := le_trans hW hx
  have h2 : |Ai (x + a)| ≤ Real.exp ((t + tt) ^ 3 / 3 - (t + tt) * x) := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    calc Real.exp ((t + tt) ^ 3 / 3 - (t + tt) * (x + a))
        ≤ Real.exp ((t + tt) ^ 3 / 3 - (t + tt) * x) :=
          Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc.le ha])
      _ ≤ Real.exp ((t + tt) ^ 3 / 3 - (t + tt) * x) * (2 * √(π * (t + tt))) :=
          le_mul_of_one_le_right (Real.exp_pos _).le hden
  have h3 : Real.exp (t * x) * Real.exp ((t + tt) ^ 3 / 3 - (t + tt) * x) ≤
      Real.exp ((t + tt) ^ 3 / 3) * Real.exp (-(tt * W / 2)) * Real.exp (-(tt / 2 * |x|)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, abs_of_nonneg hx0]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ tt) (by linarith : 0 ≤ x - W)]
  have hCA0 : 0 ≤ CA := (abs_nonneg _).trans (hCA 0)
  rw [abs_mul, abs_of_nonneg hh, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
  calc h * (Real.exp (t * x) * (|Ai (x + a)| * |Ai (x + b)|)) ≤
      h * (Real.exp (t * x) * (Real.exp ((t + tt) ^ 3 / 3 - (t + tt) * x) * CA)) := by
        apply mul_le_mul_of_nonneg_left _ hh
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul h2 (hCA _) (abs_nonneg _) (Real.exp_pos _).le
    _ = h * CA * (Real.exp (t * x) * Real.exp ((t + tt) ^ 3 / 3 - (t + tt) * x)) := by ring
    _ ≤ h * CA * (Real.exp ((t + tt) ^ 3 / 3) * Real.exp (-(tt * W / 2)) *
          Real.exp (-(tt / 2 * |x|))) := mul_le_mul_of_nonneg_left h3 (mul_nonneg hh hCA0)
    _ = _ := by ring

/-! ### The temperatures -/

theorem tau_facts {β : ℝ} (hβ : 0 < β) {L n : ℕ} (hL : 4 ≤ L) (hnL : n ≤ L)
    (hLn : (L : ℝ) ≤ 2 * n) :
    0 < EdgeBounds.paperTau β L ∧ EdgeBounds.paperTau β L ≤ EdgeBounds.paperTau β n ∧
    EdgeBounds.paperTau β L * ((Real.logb 2 L / 2) ^ (1 / 3 : ℝ)) ^ 2 = β ∧
    EdgeBounds.paperTau β n * ((Real.logb 2 L / 2) ^ (1 / 3 : ℝ)) ^ 2 ≤ 2 * β ∧
    EdgeBounds.paperTau β n ≤ 2 * β ∧ EdgeBounds.paperTau β L ≤ 2 * β ∧
    EdgeBounds.paperTau β n - EdgeBounds.paperTau β L ≤ 8 * β * (((L : ℝ) - n) / L) := by
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hnL' : (n : ℝ) ≤ L := by exact_mod_cast hnL
  have hu2 : 2 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hLpos]; norm_num; linarith
  have hun_le : Real.logb 2 n ≤ Real.logb 2 L :=
    Real.logb_le_logb_of_le (by norm_num) hnpos hnL'
  have hun_ge : Real.logb 2 L - 1 ≤ Real.logb 2 n := by
    have h1 : Real.logb 2 ((L : ℝ) / 2) ≤ Real.logb 2 n :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    rw [Real.logb_div hLpos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at h1
    exact h1
  have huv : Real.logb 2 L - Real.logb 2 n ≤ 4 * (((L : ℝ) - n) / L) := by
    have e : Real.logb 2 L - Real.logb 2 n = Real.log ((L : ℝ) / n) / Real.log 2 := by
      rw [← Real.logb_div hLpos.ne' hnpos.ne']; rfl
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl1 : Real.log ((L : ℝ) / n) ≤ (L : ℝ) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hLn0 : 0 ≤ ((L : ℝ) - n) / L := div_nonneg (by linarith) hLpos.le
    have hLn' : (L : ℝ) / n - 1 ≤ 2 * (((L : ℝ) - n) / L) := by
      rw [div_sub_one hnpos.ne', div_le_iff₀ hnpos]
      rw [show 2 * (((L : ℝ) - n) / L) * n = ((L : ℝ) - n) * (2 * n / L) by ring]
      have : 1 ≤ 2 * (n : ℝ) / L := by rw [le_div_iff₀ hLpos]; linarith
      nlinarith
    rw [e, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 4 * (((L : ℝ) - n) / L))
    linarith
  obtain ⟨u, hu⟩ : ∃ u, u = Real.logb 2 L := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Real.logb 2 n := ⟨_, rfl⟩
  rw [← hu, ← hv] at huv hun_ge hun_le
  rw [← hu] at hu2 ⊢
  have hv1 : 1 ≤ v := by linarith
  have hv0 : 0 < v := by linarith
  have hu0 : 0 < u := by linarith
  have hr1 : 1 ≤ u / v := by rw [le_div_iff₀ hv0]; linarith
  have hr2 : u / v ≤ 2 := by rw [div_le_iff₀ hv0]; linarith
  have hr23 : (u / v) ^ (2 / 3 : ℝ) ≤ u / v := by
    calc (u / v) ^ (2 / 3 : ℝ) ≤ (u / v) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      _ = u / v := Real.rpow_one _
  have hr23' : 1 ≤ (u / v) ^ (2 / 3 : ℝ) := Real.one_le_rpow hr1 (by norm_num)
  have hτ : EdgeBounds.paperTau β n = EdgeBounds.paperTau β L * (u / v) ^ (2 / 3 : ℝ) := by
    unfold EdgeBounds.paperTau
    rw [← hu, ← hv, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    field_simp
  obtain ⟨-, -, hc, -, -⟩ := ThermalMoments.scale_facts (by linarith : 1 ≤ u)
  have htF := EdgeBounds.paperTau_facts hβ (κ := 0) le_rfl (by linarith : 1 ≤ u)
  have hτF := EdgeBounds.paperTau_facts hβ (κ := 0) le_rfl hv1
  have ht0 : 0 < EdgeBounds.paperTau β L := by
    unfold EdgeBounds.paperTau; rw [← hu]; exact htF.1
  have ht2 : EdgeBounds.paperTau β L ≤ 2 * β := by
    unfold EdgeBounds.paperTau; rw [← hu]; exact htF.2.1
  have hτ2 : EdgeBounds.paperTau β n ≤ 2 * β := by
    unfold EdgeBounds.paperTau; rw [← hv]; exact hτF.2.1
  have htt : EdgeBounds.paperTau β L * ((u / 2) ^ (1 / 3 : ℝ)) ^ 2 = β := by
    unfold EdgeBounds.paperTau; rw [← hu, mul_assoc, hc, mul_one]
  refine ⟨ht0, ?_, htt, ?_, hτ2, ht2, ?_⟩
  · rw [hτ]; exact le_mul_of_one_le_right ht0.le hr23'
  · rw [hτ, mul_right_comm, htt]; nlinarith
  · rw [hτ]
    have h1 : (u / v) - 1 ≤ u - v := by
      rw [div_sub_one hv0.ne', div_le_iff₀ hv0]; nlinarith
    calc EdgeBounds.paperTau β L * (u / v) ^ (2 / 3 : ℝ) - EdgeBounds.paperTau β L
        = EdgeBounds.paperTau β L * ((u / v) ^ (2 / 3 : ℝ) - 1) := by ring
      _ ≤ (2 * β) * (4 * (((L : ℝ) - n) / L)) := by
          apply mul_le_mul ht2 (by linarith) (by linarith) (by linarith)
      _ = 8 * β * (((L : ℝ) - n) / L) := by ring

theorem exp_neg_logb_le {L : ℕ} (hL : 1 ≤ L) : Real.exp (-Real.logb 2 L) ≤ (L : ℝ)⁻¹ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h := EdgeBounds.logb_two_ge_log hL
  calc Real.exp (-Real.logb 2 L) ≤ Real.exp (-Real.log L) := Real.exp_le_exp.2 (by linarith)
    _ = (L : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hL0]

/-! ### The integral estimate -/

set_option maxHeartbeats 4000000 in
/-- **Window plus tails.** If the two integrands differ by at most `E` on the window
`[-W₋, W₊]`, the matrix element and the Airy element differ by at most `E (W₊ + W₋)` plus five
explicit tail terms. -/
theorem integral_diff_le {n i k : ℕ} (hn : 0 < n) (hi : i < n) {τ t h a b tt l Wp Wm E CA : ℝ}
    (hτ : 0 < τ) (ht : 0 < t) (hh : 0 ≤ h) (ha : 0 ≤ a) (htt : 1 / 2 ≤ tt) (hl : 0 < l)
    (hWp : 0 ≤ Wp) (hWm : 0 ≤ Wm) (hCA : ∀ y, |Ai y| ≤ CA)
    (hwin : ∀ x ∈ Icc (-Wm) Wp,
      |(n : ℝ) ^ (-(1 / 6 : ℝ)) * (Real.exp (τ * x) *
          (Hermite.gueHermiteFun i (Hermite.paperEdgePoint n x) *
            Hermite.gueHermiteFun k (Hermite.paperEdgePoint n x))) -
        h * (Real.exp (t * x) * (Ai (x + a) * Ai (x + b)))| ≤ E) :
    |modeElt n τ i k - h * airyElt t a b| ≤
      E * (Wp + Wm) + (l * Real.exp (-(tt * Wp)) / 2 * ThermalMoments.mgfB (2 * τ + tt) +
          1 / (2 * l)) +
        (n : ℝ) ^ (-(1 / 6 : ℝ)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2 *
          Real.exp (-(τ * Wm / 2)) * (4 / τ) +
        h * CA * Real.exp ((t + tt) ^ 3 / 3) * Real.exp (-(tt * Wp / 2)) * (4 / tt) +
        h * CA ^ 2 * Real.exp (-(t * Wm / 2)) * (4 / t) := by
  have hE : 0 ≤ E := (abs_nonneg _).trans (hwin 0 ⟨by linarith, hWp⟩)
  have hCA0 : 0 ≤ CA := (abs_nonneg _).trans (hCA 0)
  have htt0 : 0 < tt := by linarith
  have hmode := modeElt_eq hn τ i k
  have hF := integrable_modeElt_integrand hn τ i k
  have hg₂ := integrable_sq_edgePoint hn k
  have hsq := integral_sq_edgePoint hn k
  have hκ : ∀ x, (n : ℝ) ^ (-(1 / 6 : ℝ)) *
      Hermite.gueHermiteFun i (Hermite.paperEdgePoint n x) ^ 2 ≤ Hermite.edgeKernel n x x :=
    fun x => sq_le_edgeKernel hi x
  obtain ⟨c₆, hc₆_def⟩ : ∃ c, c = (n : ℝ) ^ (-(1 / 6 : ℝ)) := ⟨_, rfl⟩
  have hc₆ : 0 ≤ c₆ := by rw [hc₆_def]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨K₇, hK₇⟩ : ∃ K, K = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7 := ⟨_, rfl⟩
  rw [← hc₆_def] at hwin hmode hF hg₂ hsq hκ ⊢
  rw [← hK₇]
  have hφ : ∀ m X, |Hermite.gueHermiteFun m X| ≤ K₇ := fun m X => by
    rw [hK₇]; exact Minors.abs_gueHermiteFun_le_K₇ m X
  have hG : Integrable (fun x => h * (Real.exp (t * x) * (Ai (x + a) * Ai (x + b)))) :=
    (integrable_airy_pair ht hCA a b).const_mul h
  have hairy : h * airyElt t a b =
      ∫ x, h * (Real.exp (t * x) * (Ai (x + a) * Ai (x + b))) := by
    rw [integral_const_mul, integral_airy_pair ht]
  rw [hmode, hairy, ← integral_sub hF hG]
  -- the dominating function
  have hg₁ := ThermalMoments.integrable_exp_mul_edgeKernel_diag hn (2 * τ + tt)
  have hind : Integrable (fun x => (Icc (-Wm) Wp).indicator (fun _ => E) x) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have he₁ := integrable_exp_neg_mul_abs (b := τ / 2) (by positivity)
  have he₂ := integrable_exp_neg_mul_abs (b := tt / 2) (by positivity)
  have he₃ := integrable_exp_neg_mul_abs (b := t / 2) (by positivity)
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = l * Real.exp (-(tt * Wp)) / 2 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, C = c₆ * K₇ ^ 2 * Real.exp (-(τ * Wm / 2)) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C, C = h * CA * Real.exp ((t + tt) ^ 3 / 3) *
    Real.exp (-(tt * Wp / 2)) := ⟨_, rfl⟩
  obtain ⟨C₄, hC₄⟩ : ∃ C, C = h * CA ^ 2 * Real.exp (-(t * Wm / 2)) := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; positivity
  have hC₄0 : 0 ≤ C₄ := by rw [hC₄]; positivity
  have hI1 := (hg₁.const_mul A₁).add (hg₂.div_const (2 * l))
  have hI2 := hind.add hI1
  have hI3 := hI2.add (he₁.const_mul C₂)
  have hI4 := hI3.add (he₂.const_mul C₃)
  have hΦ := hI4.add (he₃.const_mul C₄)
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le hΦ ?_) ?_
  · -- the pointwise bound
    refine ae_of_all _ fun x => ?_
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have hn1 : 0 ≤ (Icc (-Wm) Wp).indicator (fun _ => E) x :=
      Set.indicator_nonneg (fun _ _ => hE) x
    have hn2 : 0 ≤ A₁ * (Real.exp ((2 * τ + tt) * x) * Hermite.edgeKernel n x x) +
        c₆ * Hermite.gueHermiteFun k (Hermite.paperEdgePoint n x) ^ 2 / (2 * l) :=
      add_nonneg (mul_nonneg hA₁0 (mul_nonneg (Real.exp_pos _).le
        (ThermalMoments.edgeKernel_diag_nonneg n x))) (by positivity)
    have hn3 : 0 ≤ C₂ * Real.exp (-(τ / 2 * |x|)) := by positivity
    have hn4 : 0 ≤ C₃ * Real.exp (-(tt / 2 * |x|)) := by positivity
    have hn5 : 0 ≤ C₄ * Real.exp (-(t / 2 * |x|)) := by positivity
    have htri := abs_sub (c₆ * (Real.exp (τ * x) *
      (Hermite.gueHermiteFun i (Hermite.paperEdgePoint n x) *
        Hermite.gueHermiteFun k (Hermite.paperEdgePoint n x))))
      (h * (Real.exp (t * x) * (Ai (x + a) * Ai (x + b))))
    rcases lt_or_ge Wp x with hxR | hxR
    · have hF1 := herm_right_tail_pt (τ := τ)
        (r := Hermite.gueHermiteFun k (Hermite.paperEdgePoint n x)) hc₆ hl htt0.le (hκ x) hxR.le
      rw [← hA₁] at hF1
      have hG1 := airy_right_tail_pt (b := b) hh ht htt ha hCA hWp hxR.le
      rw [← hC₃] at hG1
      have hind0 : (Icc (-Wm) Wp).indicator (fun _ => E) x = 0 :=
        Set.indicator_of_notMem (fun hx => by linarith [hx.2]) _
      linarith
    · rcases lt_or_ge x (-Wm) with hxL | hxL
      · have hF1 := left_tail_pt hc₆ hτ hWm (hφ i (Hermite.paperEdgePoint n x))
          (hφ k (Hermite.paperEdgePoint n x)) hxL.le
        rw [← hC₂] at hF1
        have hG1 := left_tail_pt hh ht hWm (hCA (x + a)) (hCA (x + b)) hxL.le
        rw [← hC₄] at hG1
        have hind0 : (Icc (-Wm) Wp).indicator (fun _ => E) x = 0 :=
          Set.indicator_of_notMem (fun hx => by linarith [hx.1]) _
        linarith
      · have hmem : x ∈ Icc (-Wm) Wp := ⟨hxL, hxR⟩
        have h1 := hwin x hmem
        rw [Set.indicator_of_mem hmem]
        linarith
  · -- the integral of the dominating function
    rw [integral_add' hI4 (he₃.const_mul C₄), integral_add' hI3 (he₂.const_mul C₃),
      integral_add' hI2 (he₁.const_mul C₂), integral_add' hind hI1,
      integral_add' (hg₁.const_mul A₁) (hg₂.div_const (2 * l))]
    have i1 : ∫ x, (Icc (-Wm) Wp).indicator (fun _ => E) x = E * (Wp + Wm) := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)]
      ring
    have i3 : ∀ C s : ℝ, 0 < s → ∫ x, C * Real.exp (-(s / 2 * |x|)) = C * (4 / s) := by
      intro C s hs
      rw [integral_const_mul, integral_exp_neg_mul_abs (by positivity)]
      congr 1
      field_simp
      ring
    rw [i1, i3 C₂ τ hτ, i3 C₃ tt htt0, i3 C₄ t ht, integral_const_mul, integral_div, hsq]
    have hm := ThermalMoments.integral_exp_mul_edgeKernel_diag_le hn (σ := 2 * τ + tt)
      (by positivity)
    have hm' := mul_le_mul_of_nonneg_left hm hA₁0
    rw [hA₁] at hm' ⊢
    rw [hC₂, hC₃, hC₄]
    linarith

end MellinAveraging.Defect.Mean.MatrixElementAux

namespace MellinAveraging.Defect.Mean.MatrixElementAux

/-! ### Bookkeeping -/

set_option maxHeartbeats 1000000 in
/-- The five tail terms of `integral_diff_le`, at `W₊ = 8 tt²`, `W₋ = 8 tt⁵/β`, are `O(w/L)`. -/
theorem tails_le {β t τ tt u h CA L c₆ w Wp Wm : ℝ} (hβ : 0 < β) (ht : 0 < t) (htτ : t ≤ τ)
    (ht2 : t ≤ 2 * β) (hτ2 : τ ≤ 2 * β) (htt12 : 1 / 2 ≤ tt) (htt3 : tt ^ 3 = u / 2)
    (htt : t * tt ^ 2 = β) (hu : 0 ≤ u) (hL : 0 < L) (hexpu : Real.exp (-u) ≤ L⁻¹)
    (_hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hCA : 0 ≤ CA) (_hc₆0 : 0 ≤ c₆) (hc₆ : c₆ ≤ 1)
    (httw : tt ^ 2 ≤ w) (hWp : Wp = 8 * tt ^ 2) (hWm : Wm = 8 * tt ^ 5 / β) :
    (L * Real.exp (-(tt * Wp)) / 2 * ThermalMoments.mgfB (2 * τ + tt) + 1 / (2 * L)) +
        c₆ * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2 * Real.exp (-(τ * Wm / 2)) * (4 / τ) +
        h * CA * Real.exp ((t + tt) ^ 3 / 3) * Real.exp (-(tt * Wp / 2)) * (4 / tt) +
        h * CA ^ 2 * Real.exp (-(t * Wm / 2)) * (4 / t) ≤
      ((5 * Real.exp (ThermalMoments.cE₂ (4 * β)) + 1) + 8 * CA * Real.exp (32 * β ^ 3 / 3) +
        (4 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2 / β + 4 * CA ^ 2 / β) * w) * L⁻¹ := by
  subst hWp hWm
  have hτ0 : 0 < τ := lt_of_lt_of_le ht htτ
  have htt0 : 0 < tt := by linarith
  have hLne : L ≠ 0 := hL.ne'
  have hLi : 0 ≤ L⁻¹ := inv_nonneg.2 hL.le
  have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨K₇, hK₇⟩ : ∃ K, K = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7 := ⟨_, rfl⟩
  rw [← hK₇]
  -- the right Hermite tail
  have hR := ThermalMoments.right_tail_le (B' := 4 * β) (σ := 2 * τ) (t := tt) (by linarith)
    (by linarith) htt12
  have hm0 : 0 ≤ ThermalMoments.mgfB (2 * τ + tt) := by
    unfold ThermalMoments.mgfB; exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.exp_pos _).le
  have hT1 : L * Real.exp (-(tt * (8 * tt ^ 2))) / 2 * ThermalMoments.mgfB (2 * τ + tt) ≤
      5 / 2 * Real.exp (ThermalMoments.cE₂ (4 * β)) * L⁻¹ := by
    have e1 : Real.exp (-(tt * (8 * tt ^ 2))) =
        Real.exp (-(5 * tt ^ 3)) * Real.exp (-(tt * (3 * tt ^ 2))) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(5 * tt ^ 3)) * Real.exp (-tt ^ 3) =
        Real.exp (-u) * (Real.exp (-u) * Real.exp (-u)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, htt3]; ring_nf
    calc L * Real.exp (-(tt * (8 * tt ^ 2))) / 2 * ThermalMoments.mgfB (2 * τ + tt)
        = L / 2 * Real.exp (-(5 * tt ^ 3)) *
            (Real.exp (-(tt * (3 * tt ^ 2))) * ThermalMoments.mgfB (2 * τ + tt)) := by
          rw [e1]; ring
      _ ≤ L / 2 * Real.exp (-(5 * tt ^ 3)) *
            (5 * Real.exp (ThermalMoments.cE₂ (4 * β)) * Real.exp (-tt ^ 3)) := by gcongr
      _ = 5 / 2 * Real.exp (ThermalMoments.cE₂ (4 * β)) * L *
            (Real.exp (-(5 * tt ^ 3)) * Real.exp (-tt ^ 3)) := by ring
      _ = 5 / 2 * Real.exp (ThermalMoments.cE₂ (4 * β)) * L *
            (Real.exp (-u) * (Real.exp (-u) * Real.exp (-u))) := by rw [e2]
      _ ≤ 5 / 2 * Real.exp (ThermalMoments.cE₂ (4 * β)) * L * (L⁻¹ * (L⁻¹ * 1)) := by gcongr
      _ = 5 / 2 * Real.exp (ThermalMoments.cE₂ (4 * β)) * L⁻¹ := by field_simp
  -- the left cut
  have hWm' : t * (8 * tt ^ 5 / β) / 2 = 2 * u := by
    rw [show t * (8 * tt ^ 5 / β) / 2 = 4 * tt ^ 3 * (t * tt ^ 2) / β by ring, htt, htt3]
    field_simp; ring
  have hWm'' : 2 * u ≤ τ * (8 * tt ^ 5 / β) / 2 := by
    rw [← hWm']
    have h0 : 0 ≤ 8 * tt ^ 5 / β := by positivity
    have := mul_le_mul_of_nonneg_right htτ h0
    linarith
  have heL : Real.exp (-(τ * (8 * tt ^ 5 / β) / 2)) ≤ L⁻¹ :=
    (Real.exp_le_exp.2 (by linarith)).trans hexpu
  have heL' : Real.exp (-(t * (8 * tt ^ 5 / β) / 2)) ≤ L⁻¹ :=
    (Real.exp_le_exp.2 (by linarith)).trans hexpu
  have h4t' : 4 / t ≤ 4 * w / β := by
    have h2 : 4 / t = 4 * tt ^ 2 / β := by rw [← htt]; field_simp
    rw [h2]; exact div_le_div_of_nonneg_right (by linarith) hβ.le
  have h4t : 4 / τ ≤ 4 * w / β :=
    (div_le_div_of_nonneg_left (by norm_num) ht htτ).trans h4t'
  have hT2 : c₆ * K₇ ^ 2 * Real.exp (-(τ * (8 * tt ^ 5 / β) / 2)) * (4 / τ) ≤
      1 * K₇ ^ 2 * L⁻¹ * (4 * w / β) := by gcongr
  have hT4 : h * CA ^ 2 * Real.exp (-(t * (8 * tt ^ 5 / β) / 2)) * (4 / t) ≤
      1 * CA ^ 2 * L⁻¹ * (4 * w / β) := by gcongr
  -- the right Airy tail
  have hcube : (t + tt) ^ 3 ≤ 4 * (t ^ 3 + tt ^ 3) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t + tt) (sq_nonneg (t - tt))]
  have ht3 : t ^ 3 ≤ (2 * β) ^ 3 := pow_le_pow_left₀ ht.le ht2 3
  have hexp3 : Real.exp ((t + tt) ^ 3 / 3) * Real.exp (-(tt * (8 * tt ^ 2) / 2)) ≤
      Real.exp (32 * β ^ 3 / 3) * L⁻¹ := by
    rw [← Real.exp_add]
    calc Real.exp ((t + tt) ^ 3 / 3 + -(tt * (8 * tt ^ 2) / 2))
        ≤ Real.exp (32 * β ^ 3 / 3 + -u) := by
          apply Real.exp_le_exp.2
          have e : tt * (8 * tt ^ 2) / 2 = 4 * tt ^ 3 := by ring
          rw [e]
          linarith
      _ = Real.exp (32 * β ^ 3 / 3) * Real.exp (-u) := Real.exp_add _ _
      _ ≤ Real.exp (32 * β ^ 3 / 3) * L⁻¹ := by gcongr
  have h4tt : 4 / tt ≤ 8 := by rw [div_le_iff₀ htt0]; linarith
  have hT3 : h * CA * Real.exp ((t + tt) ^ 3 / 3) * Real.exp (-(tt * (8 * tt ^ 2) / 2)) * (4 / tt) ≤
      1 * CA * (Real.exp (32 * β ^ 3 / 3) * L⁻¹) * 8 := by
    calc h * CA * Real.exp ((t + tt) ^ 3 / 3) * Real.exp (-(tt * (8 * tt ^ 2) / 2)) * (4 / tt)
        = h * CA * (Real.exp ((t + tt) ^ 3 / 3) * Real.exp (-(tt * (8 * tt ^ 2) / 2))) *
            (4 / tt) := by ring
      _ ≤ 1 * CA * (Real.exp (32 * β ^ 3 / 3) * L⁻¹) * 8 := by gcongr
  have hhalf : 1 / (2 * L) = L⁻¹ / 2 := by field_simp
  rw [hhalf]
  have hK0 : 0 ≤ K₇ ^ 2 := sq_nonneg _
  have hfin : 5 / 2 * Real.exp (ThermalMoments.cE₂ (4 * β)) * L⁻¹ + L⁻¹ / 2 +
      1 * K₇ ^ 2 * L⁻¹ * (4 * w / β) + 1 * CA * (Real.exp (32 * β ^ 3 / 3) * L⁻¹) * 8 +
      1 * CA ^ 2 * L⁻¹ * (4 * w / β) ≤
      ((5 * Real.exp (ThermalMoments.cE₂ (4 * β)) + 1) + 8 * CA * Real.exp (32 * β ^ 3 / 3) +
        (4 * K₇ ^ 2 / β + 4 * CA ^ 2 / β) * w) * L⁻¹ := by
    have e : ((5 * Real.exp (ThermalMoments.cE₂ (4 * β)) + 1) + 8 * CA * Real.exp (32 * β ^ 3 / 3) +
        (4 * K₇ ^ 2 / β + 4 * CA ^ 2 / β) * w) * L⁻¹ =
        (5 / 2 * Real.exp (ThermalMoments.cE₂ (4 * β)) * L⁻¹ + L⁻¹ / 2 +
          1 * K₇ ^ 2 * L⁻¹ * (4 * w / β) + 1 * CA * (Real.exp (32 * β ^ 3 / 3) * L⁻¹) * 8 +
          1 * CA ^ 2 * L⁻¹ * (4 * w / β)) +
        (5 / 2 * Real.exp (ThermalMoments.cE₂ (4 * β)) * L⁻¹ + L⁻¹ / 2) := by ring
    rw [e]
    have : 0 ≤ 5 / 2 * Real.exp (ThermalMoments.cE₂ (4 * β)) * L⁻¹ + L⁻¹ / 2 := by positivity
    linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- The window term of `integral_diff_le` is `O(w^4 P² (h + ℓ) h)`. -/
theorem window_numerics {c h τ t W Q ℓ CA β KW K₁ w P : ℝ} (hh : 0 ≤ h) (hℓ : 0 ≤ ℓ)
    (hh1 : h ≤ 1) (hℓ1 : ℓ ≤ 1) (hCA : 0 ≤ CA) (hβ : 0 < β) (hKW : 0 ≤ KW) (hK₁ : 0 ≤ K₁)
    (hw1 : 1 ≤ w) (hP1 : 1 ≤ P) (hW0 : 0 ≤ W) (hW : W ≤ KW * w ^ 2)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ K₁ * P) (hc : |c - h| ≤ 2 * h * ℓ) (hτt : |τ - t| ≤ 8 * β * ℓ) :
    Real.exp (16 * β) * ((|c - h| + h * (|τ - t| * W)) * (CA + Q * (h + ℓ)) ^ 2 +
        h * (Q * (h + ℓ) * (2 * CA + Q * (h + ℓ)))) * W ≤
      KW * Real.exp (16 * β) * ((2 + 8 * β * KW) * (CA + 2 * K₁) ^ 2 + K₁ * (2 * CA + 2 * K₁)) *
        (w ^ 4 * P ^ 2) * ((h + ℓ) * h) := by
  have he₀0 : 0 ≤ h + ℓ := by linarith
  have he₀2 : h + ℓ ≤ 2 := by linarith
  have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw1
  have hX : 0 ≤ h * (h + ℓ) := mul_nonneg hh he₀0
  have hP0 : 0 ≤ P := by linarith
  have B1 : |c - h| + h * (|τ - t| * W) ≤ h * (h + ℓ) * ((2 + 8 * β * KW) * w ^ 2) := by
    have a1 : |c - h| ≤ h * (h + ℓ) * (2 * w ^ 2) := by
      calc |c - h| ≤ 2 * h * ℓ := hc
        _ ≤ 2 * h * (h + ℓ) := by linarith [mul_nonneg hh hh]
        _ = h * (h + ℓ) * 2 := by ring
        _ ≤ h * (h + ℓ) * (2 * w ^ 2) := by gcongr; linarith
    have a2 : h * (|τ - t| * W) ≤ h * (h + ℓ) * (8 * β * KW * w ^ 2) := by
      calc h * (|τ - t| * W) ≤ h * ((8 * β * ℓ) * (KW * w ^ 2)) := by gcongr
        _ ≤ h * ((8 * β * (h + ℓ)) * (KW * w ^ 2)) := by gcongr; linarith
        _ = h * (h + ℓ) * (8 * β * KW * w ^ 2) := by ring
    have e : h * (h + ℓ) * ((2 + 8 * β * KW) * w ^ 2) =
        h * (h + ℓ) * (2 * w ^ 2) + h * (h + ℓ) * (8 * β * KW * w ^ 2) := by ring
    rw [e]; linarith
  have hQe : Q * (h + ℓ) ≤ K₁ * P * 2 := mul_le_mul hQ he₀2 he₀0 (by positivity)
  have B2 : CA + Q * (h + ℓ) ≤ (CA + 2 * K₁) * P := by
    have : CA ≤ CA * P := le_mul_of_one_le_right hCA hP1
    linarith
  have B3 : Q * (h + ℓ) * (2 * CA + Q * (h + ℓ)) ≤
      (h + ℓ) * (K₁ * (2 * CA + 2 * K₁) * P ^ 2) := by
    have a1 : Q * (h + ℓ) ≤ K₁ * P * (h + ℓ) := mul_le_mul_of_nonneg_right hQ he₀0
    have a2 : 2 * CA + Q * (h + ℓ) ≤ (2 * CA + 2 * K₁) * P := by
      have : 2 * CA ≤ 2 * CA * P := le_mul_of_one_le_right (by positivity) hP1
      linarith
    calc Q * (h + ℓ) * (2 * CA + Q * (h + ℓ)) ≤ (K₁ * P * (h + ℓ)) * ((2 * CA + 2 * K₁) * P) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = (h + ℓ) * (K₁ * (2 * CA + 2 * K₁) * P ^ 2) := by ring
  have B4 : (CA + Q * (h + ℓ)) ^ 2 ≤ (CA + 2 * K₁) ^ 2 * P ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) B2 2
  have hE : (|c - h| + h * (|τ - t| * W)) * (CA + Q * (h + ℓ)) ^ 2 +
      h * (Q * (h + ℓ) * (2 * CA + Q * (h + ℓ))) ≤
      h * (h + ℓ) * (((2 + 8 * β * KW) * (CA + 2 * K₁) ^ 2 + K₁ * (2 * CA + 2 * K₁)) *
        (w ^ 2 * P ^ 2)) := by
    have c1 := mul_le_mul B1 B4 (sq_nonneg _) (by positivity)
    have c2 := mul_le_mul_of_nonneg_left B3 hh
    have c3 : h * ((h + ℓ) * (K₁ * (2 * CA + 2 * K₁) * P ^ 2)) ≤
        h * ((h + ℓ) * (K₁ * (2 * CA + 2 * K₁) * (w ^ 2 * P ^ 2))) := by
      gcongr; exact le_mul_of_one_le_left (sq_nonneg P) hw2
    have e : h * (h + ℓ) * (((2 + 8 * β * KW) * (CA + 2 * K₁) ^ 2 + K₁ * (2 * CA + 2 * K₁)) *
        (w ^ 2 * P ^ 2)) = h * (h + ℓ) * ((2 + 8 * β * KW) * w ^ 2) * ((CA + 2 * K₁) ^ 2 * P ^ 2) +
          h * ((h + ℓ) * (K₁ * (2 * CA + 2 * K₁) * (w ^ 2 * P ^ 2))) := by ring
    rw [e]; linarith
  have hE0 : 0 ≤ (|c - h| + h * (|τ - t| * W)) * (CA + Q * (h + ℓ)) ^ 2 +
      h * (Q * (h + ℓ) * (2 * CA + Q * (h + ℓ))) := by positivity
  calc Real.exp (16 * β) * ((|c - h| + h * (|τ - t| * W)) * (CA + Q * (h + ℓ)) ^ 2 +
        h * (Q * (h + ℓ) * (2 * CA + Q * (h + ℓ)))) * W
      ≤ Real.exp (16 * β) * (h * (h + ℓ) * (((2 + 8 * β * KW) * (CA + 2 * K₁) ^ 2 +
          K₁ * (2 * CA + 2 * K₁)) * (w ^ 2 * P ^ 2))) * (KW * w ^ 2) := by gcongr
    _ = _ := by ring

end MellinAveraging.Defect.Mean.MatrixElementAux

namespace MellinAveraging.Defect.Mean

open MatrixElementAux in
set_option maxHeartbeats 8000000 in
/-- **One thermal matrix element, uniformly in the mode shifts.** -/
theorem modeElt_sub_airyElt (hO : OlverUniformEdge) {β D : ℝ} (hβ : 0 < β) (hD : 0 < D) :
    ∃ C : ℝ, ∃ p : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ n : ℕ, n ≤ L → 2 * (L - n) ≤ L →
      ∀ q j : ℕ, 1 ≤ q → (q : ℝ) ≤ D * (L : ℝ) ^ (1 / 3 : ℝ) * (2 + Real.logb 2 L) →
        (j : ℝ) ≤ D * (L : ℝ) ^ (1 / 3 : ℝ) * (2 + Real.logb 2 L) →
        |modeElt n (EdgeBounds.paperTau β n) (n - q) (n + j) -
            (L : ℝ) ^ (-(1 / 3 : ℝ)) * airyElt (EdgeBounds.paperTau β L)
              (q * (L : ℝ) ^ (-(1 / 3 : ℝ))) (-(j * (L : ℝ) ^ (-(1 / 3 : ℝ))))| ≤
          C * (2 + Real.logb 2 L) ^ p * ((L : ℝ) ^ (-(1 / 3 : ℝ)) + ((L - n : ℕ) : ℝ) / L) *
            (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨δ, hδ, hδ3, D₀, hD₀, k, -, hOl⟩ := ThermalMoments.olver_edgeFunShift hO
  obtain ⟨CA, hCA0, hCAr⟩ := AiryBounds.abs_Ai_le_rpow
  obtain ⟨CA', hCA'0, hCA'⟩ := AiryBounds.abs_Ai'_le_rpow
  have hCA : ∀ y, |Ai y| ≤ CA := fun y => (hCAr y).trans (by
    have h1y : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
    have : (1 + |y|) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1y (by norm_num)
    exact mul_le_of_le_one_right hCA0 this)
  obtain ⟨KW, hKW⟩ : ∃ K : ℝ, K = 8 + 8 / β := ⟨_, rfl⟩
  obtain ⟨KS, hKS⟩ : ∃ K : ℝ, K = 2 * KW + 4 * D := ⟨_, rfl⟩
  have hKW0 : 0 ≤ KW := by rw [hKW]; positivity
  have hKS0 : 0 ≤ KS := by rw [hKS]; positivity
  obtain ⟨r₁, hr₁⟩ := ThermalMoments.polylog_window (K := 4 * KS + 3) (by positivity) hδ
  obtain ⟨r₂, hr₂⟩ := ThermalMoments.polylog_window (K := 4 * D) (by positivity)
    (δ := 2 / 3) (by norm_num)
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℝ, K = 8 * D₀ * (4 + KS) ^ k + 4 * D * CA +
      CA' * (3 + KS) * (2 * D * KW + 6 * D ^ 2 + 2 * D + 1) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨Kwin, hKwin⟩ : ∃ K : ℝ, K = KW * Real.exp (16 * β) *
      ((2 + 8 * β * KW) * (CA + 2 * K₁) ^ 2 + K₁ * (2 * CA + 2 * K₁)) := ⟨_, rfl⟩
  obtain ⟨KT, hKT⟩ : ∃ K : ℝ, K = (5 * Real.exp (ThermalMoments.cE₂ (4 * β)) + 1) +
      8 * CA * Real.exp (32 * β ^ 3 / 3) +
      (4 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2 / β + 4 * CA ^ 2 / β) := ⟨_, rfl⟩
  have hKwin0 : 0 ≤ Kwin := by rw [hKwin]; positivity
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  refine ⟨Kwin + KT, 2 * (2 * k + 5) + 4, max (max r₁ r₂) 4, ?_⟩
  intro L hL n hnL hLn q j hq1 hqH hjH
  have hL4 : 4 ≤ L := le_trans (le_max_right _ _) hL
  have hLr₁ : r₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLr₂ : r₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLn2 : L ≤ 2 * n := by omega
  have hn0 : 0 < n := by omega
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLnR : (L : ℝ) ≤ 2 * n := by exact_mod_cast hLn2
  have hnLR : (n : ℝ) ≤ L := by exact_mod_cast hnL
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  rw [Nat.cast_sub hnL]
  -- temperatures and scales
  obtain ⟨ht0, htτ, htt, hτtt, hτ2, ht2, hτt⟩ := tau_facts hβ hL4 hnL hLnR
  have hu2 : 2 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hLpos]; norm_num; linarith
  have hwin₁ := hr₁ L hLr₁
  have hwin₂ := hr₂ L hLr₂
  have hexpu := exp_neg_logb_le (L := L) (by omega)
  obtain ⟨-, htt3, -, htt12, httw⟩ :=
    ThermalMoments.scale_facts (by linarith : 1 ≤ Real.logb 2 L)
  have hh3 := rpow_neg_third_cube hLpos
  have hh0 : 0 < (L : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hLpos _
  have hL13 : (L : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hL23 : (L : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ) = L := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hL13pos : 0 < (L : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hcn := abs_rpow_neg_sub_le hnpos hLpos (θ := 1 / 3) (by norm_num) (by norm_num)
  have hn3 := rpow_neg_third_cube hnpos
  have hn30 : 0 < (n : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hnpos _
  have hc6 : (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hc6' : (n : ℝ) ^ (-(1 / 6 : ℝ)) =
      (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 12 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) := by
    rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]; norm_num
  -- generalize
  obtain ⟨u, hu⟩ : ∃ u, u = Real.logb 2 L := ⟨_, rfl⟩
  rw [← hu] at hqH hjH hu2 hwin₁ hwin₂ hexpu htt3 htt12 httw htt hτtt ⊢
  obtain ⟨tt, htt_def⟩ : ∃ tt, tt = (u / 2) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  rw [← htt_def] at htt3 htt12 httw htt hτtt
  obtain ⟨t, ht_def⟩ : ∃ t, t = EdgeBounds.paperTau β L := ⟨_, rfl⟩
  obtain ⟨τ, hτ_def⟩ : ∃ τ, τ = EdgeBounds.paperTau β n := ⟨_, rfl⟩
  rw [← ht_def] at ht0 htτ htt ht2 hτt ⊢
  rw [← hτ_def] at htτ hτtt hτ2 hτt ⊢
  obtain ⟨h, hh_def⟩ : ∃ h, h = (L : ℝ) ^ (-(1 / 3 : ℝ)) := ⟨_, rfl⟩
  rw [← hh_def] at hh3 hh0 hL13 hcn ⊢
  obtain ⟨w, hw_def⟩ : ∃ w, w = 2 + u := ⟨_, rfl⟩
  rw [← hw_def] at hqH hjH hwin₁ hwin₂ httw ⊢
  have hu0 : 0 < u := by linarith
  have hw1 : 1 ≤ w := by rw [hw_def]; linarith
  have hw4 : 4 ≤ w := by rw [hw_def]; linarith
  have hww : w ≤ w ^ 2 := by
    calc w = w * 1 := (mul_one w).symm
      _ ≤ w * w := mul_le_mul_of_nonneg_left hw1 (by linarith)
      _ = w ^ 2 := (sq w).symm
  have hh1 : h ≤ 1 := le_of_cube_le hh0.le zero_le_one (by
    rw [hh3, one_pow]; exact inv_le_one_of_one_le₀ hL1)
  -- the mode cutoff
  obtain ⟨H, hH_def⟩ : ∃ H, H = D * (L : ℝ) ^ (1 / 3 : ℝ) * w := ⟨_, rfl⟩
  rw [← hH_def] at hqH hjH
  have hHh : H * h = D * w := by
    rw [hH_def]; linear_combination (D * w) * hL13
  have hH0 : 0 ≤ H := by rw [hH_def]; positivity
  have hH4 : 4 * H ≤ L := by
    have h1 : 4 * D * w ≤ (L : ℝ) ^ (2 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hww (by positivity : (0 : ℝ) ≤ 4 * D)
      linarith
    calc 4 * H = (L : ℝ) ^ (1 / 3 : ℝ) * (4 * D * w) := by rw [hH_def]; ring
      _ ≤ (L : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 hL13pos.le
      _ = L := hL23
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqn' : q < n := by
    have : (q : ℝ) < n := by linarith
    exact_mod_cast this
  have hqn : q ≤ n := hqn'.le
  have hN₁0 : 0 < n - q := by omega
  have hcast₁ : ((n - q : ℕ) : ℝ) = (n : ℝ) - q := Nat.cast_sub hqn
  have hcast₂ : ((n + j : ℕ) : ℝ) = (n : ℝ) + j := Nat.cast_add n j
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hN₁L : (L : ℝ) ≤ 4 * ((n - q : ℕ) : ℝ) := by rw [hcast₁]; linarith
  have hN₂L : (L : ℝ) ≤ 4 * ((n + j : ℕ) : ℝ) := by rw [hcast₂]; linarith
  have hN₁n : |((n - q : ℕ) : ℝ) - n| ≤ H := by
    rw [hcast₁, show (n : ℝ) - q - n = -q by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hqH
  have hN₂n : |((n + j : ℕ) : ℝ) - n| ≤ H := by
    rw [hcast₂, show (n : ℝ) + j - n = j by ring, abs_of_nonneg hj0]
    exact hjH
  -- the scale `tt`
  have htt0 : 0 < tt := by linarith
  have htt2w : tt ^ 2 ≤ w := by
    have : tt ^ 2 ≤ 1 + tt ^ 3 := by
      linarith [mul_nonneg (sq_nonneg (tt - 1)) (by linarith : (0 : ℝ) ≤ tt + 1)]
    rw [hw_def]; linarith
  have htt5w : tt ^ 5 ≤ w ^ 2 := by
    have e : tt ^ 5 = tt ^ 3 * tt ^ 2 := by ring
    rw [e, htt3]
    have : u / 2 ≤ w := by rw [hw_def]; linarith
    calc u / 2 * tt ^ 2 ≤ w * tt ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg tt)
      _ ≤ w * w := mul_le_mul_of_nonneg_left htt2w (by linarith)
      _ = w ^ 2 := by ring
  -- the window
  obtain ⟨Wp, hWp_def⟩ : ∃ W, W = 8 * tt ^ 2 := ⟨_, rfl⟩
  obtain ⟨Wm, hWm_def⟩ : ∃ W, W = 8 * tt ^ 5 / β := ⟨_, rfl⟩
  have hWp0 : 0 ≤ Wp := by rw [hWp_def]; positivity
  have hWm0 : 0 ≤ Wm := by rw [hWm_def]; positivity
  obtain ⟨W, hW_def⟩ : ∃ W, W = Wp + Wm := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW_def]; linarith
  have hWw : W ≤ KW * w ^ 2 := by
    rw [hW_def, hWp_def, hWm_def, hKW]
    have h1 : 8 * tt ^ 2 ≤ 8 * w ^ 2 := by linarith
    have h2 : 8 * tt ^ 5 / β ≤ 8 * w ^ 2 / β := div_le_div_of_nonneg_right (by linarith) hβ.le
    have e : (8 + 8 / β) * w ^ 2 = 8 * w ^ 2 + 8 * w ^ 2 / β := by ring
    rw [e]; linarith
  have hS : 2 * W + 4 * D * w ≤ KS * w ^ 2 := by
    rw [hKS]
    have := mul_le_mul_of_nonneg_left hww (by positivity : (0 : ℝ) ≤ 4 * D)
    linarith
  have hwinN : ∀ N : ℕ, (L : ℝ) ≤ 4 * N → 2 * W + 4 * D * w + 3 ≤ (N : ℝ) ^ δ := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by linarith
    have h1 : (L : ℝ) ^ δ ≤ (4 * (N : ℝ)) ^ δ := Real.rpow_le_rpow hLpos.le hN hδ.le
    have h2 : (4 * (N : ℝ)) ^ δ = (4 : ℝ) ^ δ * (N : ℝ) ^ δ :=
      Real.mul_rpow (by norm_num) hNpos.le
    have h3 : (4 : ℝ) ^ δ ≤ 4 := by
      calc (4 : ℝ) ^ δ ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := Real.rpow_one 4
    have h4 : 0 ≤ (N : ℝ) ^ δ := Real.rpow_nonneg hNpos.le _
    have h5 : 12 ≤ 3 * w ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hw4 2
      norm_num at this; linarith
    have h6 : (L : ℝ) ^ δ ≤ 4 * (N : ℝ) ^ δ := by
      rw [h2] at h1
      have := mul_le_mul_of_nonneg_right h3 h4
      linarith
    linarith
  -- the pointwise Hermite → Airy bound
  obtain ⟨Q, hQ_def⟩ : ∃ Q, Q = 8 * D₀ * (4 + (2 * W + 4 * D * w)) ^ k + 4 * D * w * CA +
      CA' * (2 * W + 4 * D * w + 3) * (2 * D * w * W + 6 * D ^ 2 * w ^ 2 + 2 * D * w + 1) :=
    ⟨_, rfl⟩
  have hHh' : H * (L : ℝ) ^ (-(1 / 3 : ℝ)) ≤ D * w := by rw [← hh_def, hHh]
  have hpt : ∀ N : ℕ, 0 < N → (L : ℝ) ≤ 4 * N → |(N : ℝ) - n| ≤ H → ∀ x, |x| ≤ W →
      |(n : ℝ) ^ (1 / 12 : ℝ) * Hermite.gueHermiteFun N (Hermite.paperEdgePoint n x) -
        Ai (x - ((N : ℝ) - n) * h)| ≤ Q * (h + ((L : ℝ) - n) / L) := by
    intro N hN0 hNL hNn x hx
    have := pointwise_level hD₀ hOl hCA0 hCA hCA'0 hCA' (L := L) hn0 hN0 hLnR hnLR hNn hH4 hHh'
      hD.le hw1 hW0 (hwinN N hNL) hx
    rw [← hh_def, ← hQ_def] at this
    exact this
  have hQ0 : 0 ≤ Q := by rw [hQ_def]; positivity
  have hQK : Q ≤ K₁ * w ^ (2 * k + 5) := by
    have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw1
    have hw3 : w ^ 2 ≤ w ^ 3 := pow_le_pow_right₀ hw1 (by norm_num)
    have hw13 : w ≤ w ^ 3 := by
      calc w = w ^ 1 := (pow_one w).symm
        _ ≤ w ^ 3 := pow_le_pow_right₀ hw1 (by norm_num)
    have hw03 : 1 ≤ w ^ 3 := one_le_pow₀ hw1
    have hDw : 0 ≤ D * w := by positivity
    have a1 : (4 + (2 * W + 4 * D * w)) ^ k ≤ (4 + KS) ^ k * w ^ (2 * k) := by
      rw [pow_mul, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have a2 : 2 * W + 4 * D * w + 3 ≤ (3 + KS) * w ^ 2 := by linarith
    have a3 : 2 * D * w * W + 6 * D ^ 2 * w ^ 2 + 2 * D * w + 1 ≤
        (2 * D * KW + 6 * D ^ 2 + 2 * D + 1) * w ^ 3 := by
      have b1 : D * w * W ≤ D * w * (KW * w ^ 2) := mul_le_mul_of_nonneg_left hWw hDw
      have b2 : D ^ 2 * w ^ 2 ≤ D ^ 2 * w ^ 3 := mul_le_mul_of_nonneg_left hw3 (sq_nonneg D)
      have b3 : D * w ≤ D * w ^ 3 := mul_le_mul_of_nonneg_left hw13 hD.le
      have e : (2 * D * KW + 6 * D ^ 2 + 2 * D + 1) * w ^ 3 =
          2 * (D * w * (KW * w ^ 2)) + 6 * (D ^ 2 * w ^ 3) + 2 * (D * w ^ 3) + w ^ 3 := by ring
      rw [e]; linarith
    have hp1 : w ^ (2 * k) ≤ w ^ (2 * k + 5) := pow_le_pow_right₀ hw1 (by omega)
    have hp2 : w ≤ w ^ (2 * k + 5) := by
      calc w = w ^ 1 := (pow_one w).symm
        _ ≤ w ^ (2 * k + 5) := pow_le_pow_right₀ hw1 (by omega)
    have hp3 : w ^ 2 * w ^ 3 ≤ w ^ (2 * k + 5) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hw1 (by omega)
    have c1 : 8 * D₀ * (4 + (2 * W + 4 * D * w)) ^ k ≤ 8 * D₀ * (4 + KS) ^ k * w ^ (2 * k + 5) := by
      calc 8 * D₀ * (4 + (2 * W + 4 * D * w)) ^ k ≤ 8 * D₀ * ((4 + KS) ^ k * w ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left a1 (by positivity)
        _ ≤ 8 * D₀ * ((4 + KS) ^ k * w ^ (2 * k + 5)) := by gcongr
        _ = 8 * D₀ * (4 + KS) ^ k * w ^ (2 * k + 5) := by ring
    have c2 : 4 * D * w * CA ≤ 4 * D * CA * w ^ (2 * k + 5) := by
      have := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ 4 * D * CA)
      linarith
    have c3 : CA' * (2 * W + 4 * D * w + 3) * (2 * D * w * W + 6 * D ^ 2 * w ^ 2 + 2 * D * w + 1) ≤
        CA' * (3 + KS) * (2 * D * KW + 6 * D ^ 2 + 2 * D + 1) * w ^ (2 * k + 5) := by
      calc CA' * (2 * W + 4 * D * w + 3) * (2 * D * w * W + 6 * D ^ 2 * w ^ 2 + 2 * D * w + 1)
          ≤ CA' * ((3 + KS) * w ^ 2) * ((2 * D * KW + 6 * D ^ 2 + 2 * D + 1) * w ^ 3) := by
            gcongr
        _ = CA' * (3 + KS) * (2 * D * KW + 6 * D ^ 2 + 2 * D + 1) * (w ^ 2 * w ^ 3) := by ring
        _ ≤ CA' * (3 + KS) * (2 * D * KW + 6 * D ^ 2 + 2 * D + 1) * w ^ (2 * k + 5) := by
            gcongr
    rw [hQ_def, hK₁]
    have e : (8 * D₀ * (4 + KS) ^ k + 4 * D * CA +
        CA' * (3 + KS) * (2 * D * KW + 6 * D ^ 2 + 2 * D + 1)) * w ^ (2 * k + 5) =
        8 * D₀ * (4 + KS) ^ k * w ^ (2 * k + 5) + 4 * D * CA * w ^ (2 * k + 5) +
          CA' * (3 + KS) * (2 * D * KW + 6 * D ^ 2 + 2 * D + 1) * w ^ (2 * k + 5) := by ring
    rw [e]; linarith
  -- the window bound
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ, ℓ = ((L : ℝ) - n) / L := ⟨_, rfl⟩
  rw [← hℓ_def] at hτt hpt ⊢
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ_def]; exact div_nonneg (by linarith) hLpos.le
  have hℓ1 : ℓ ≤ 1 := by rw [hℓ_def, div_le_one hLpos]; linarith
  have hcnh : |(n : ℝ) ^ (-(1 / 3 : ℝ)) - h| ≤ 2 * h * ℓ := by
    have hn2h : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 2 * h := le_of_cube_le hn30.le (by linarith) (by
      rw [hn3, mul_pow, hh3, show (2 : ℝ) ^ 3 * (L : ℝ)⁻¹ = 8 / L by ring, inv_eq_one_div,
        div_le_div_iff₀ hnpos hLpos]
      linarith)
    refine hcn.trans ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith), ← hℓ_def]
    exact mul_le_mul_of_nonneg_right hn2h hℓ0
  have hτt' : |τ - t| ≤ 8 * β * ℓ := by
    rw [abs_of_nonneg (by linarith)]; exact hτt
  obtain ⟨E, hE_def⟩ : ∃ E, E = Real.exp (16 * β) * ((|(n : ℝ) ^ (-(1 / 3 : ℝ)) - h| +
      h * (|τ - t| * W)) * (CA + Q * (h + ℓ)) ^ 2 + h * (Q * (h + ℓ) * (2 * CA + Q * (h + ℓ)))) :=
    ⟨_, rfl⟩
  have hwinE : ∀ x ∈ Icc (-Wm) Wp,
      |(n : ℝ) ^ (-(1 / 6 : ℝ)) * (Real.exp (τ * x) *
          (Hermite.gueHermiteFun (n - q) (Hermite.paperEdgePoint n x) *
            Hermite.gueHermiteFun (n + j) (Hermite.paperEdgePoint n x))) -
        h * (Real.exp (t * x) * (Ai (x + q * h) * Ai (x + -(j * h))))| ≤ E := by
    intro x hx
    have hxW : |x| ≤ W := by
      rw [hW_def, abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h1 := hpt (n - q) hN₁0 hN₁L hN₁n x hxW
    have h2 := hpt (n + j) (by omega) hN₂L hN₂n x hxW
    rw [hcast₁, show x - ((n : ℝ) - q - n) * h = x + q * h by ring] at h1
    rw [hcast₂, show x - ((n : ℝ) + j - n) * h = x + -(j * h) by ring] at h2
    have hτx : τ * x ≤ 16 * β := by
      have := mul_le_mul_of_nonneg_left hx.2 (by linarith : 0 ≤ τ)
      rw [hWp_def] at this; linarith
    have htx : t * x ≤ 16 * β := by
      have := mul_le_mul_of_nonneg_left hx.2 ht0.le
      rw [hWp_def] at this; linarith
    have hw := window_le (c := (n : ℝ) ^ (-(1 / 3 : ℝ))) hh0.le hCA0
      (mul_nonneg hQ0 (by linarith)) h1 h2 (hCA _) (hCA _) hτx htx hxW
    rw [hE_def]
    calc _ = |(n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.exp (τ * x) *
          ((n : ℝ) ^ (1 / 12 : ℝ) * Hermite.gueHermiteFun (n - q) (Hermite.paperEdgePoint n x) *
            ((n : ℝ) ^ (1 / 12 : ℝ) * Hermite.gueHermiteFun (n + j) (Hermite.paperEdgePoint n x)))) -
          h * (Real.exp (t * x) * (Ai (x + q * h) * Ai (x + -(j * h))))| := by
          rw [hc6']; ring_nf
      _ ≤ _ := hw
  -- window plus tails
  have hmain := integral_diff_le (i := n - q) (k := n + j) hn0 (by omega) (lt_of_lt_of_le ht0 htτ)
    ht0 hh0.le (by positivity : (0 : ℝ) ≤ q * h) htt12 hLpos hWp0 hWm0 hCA hwinE
  refine hmain.trans ?_
  have hT := tails_le hβ ht0 htτ ht2 hτ2 htt12 htt3 htt hu0.le hLpos hexpu hh0.le hh1 hCA0
    (Real.rpow_nonneg hnpos.le _) hc6 htt2w hWp_def hWm_def
  have hWn := window_numerics hh0.le hℓ0 hh1 hℓ1 hCA0 hβ hKW0 hK₁0 hw1
    (one_le_pow₀ hw1 : 1 ≤ w ^ (2 * k + 5)) hW0 hWw hQ0 hQK hcnh hτt'
  rw [← hE_def, ← hKwin] at hWn
  have hpow : w ^ (2 * (2 * k + 5) + 4) = w ^ 4 * (w ^ (2 * k + 5)) ^ 2 := by ring
  have hwp1 : w ≤ w ^ (2 * (2 * k + 5) + 4) := by
    calc w = w ^ 1 := (pow_one w).symm
      _ ≤ w ^ (2 * (2 * k + 5) + 4) := pow_le_pow_right₀ hw1 (by omega)
  have hLh : (L : ℝ)⁻¹ ≤ (h + ℓ) * h := by
    rw [← hh3]
    have a : h ^ 3 ≤ h * h := by
      have := mul_le_mul_of_nonneg_left hh1 (mul_nonneg hh0.le hh0.le)
      calc h ^ 3 = h * h * h := by ring
        _ ≤ h * h * 1 := this
        _ = h * h := by ring
    have b : 0 ≤ ℓ * h := mul_nonneg hℓ0 hh0.le
    linarith
  have hTK : ((5 * Real.exp (ThermalMoments.cE₂ (4 * β)) + 1) + 8 * CA * Real.exp (32 * β ^ 3 / 3) +
      (4 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2 / β + 4 * CA ^ 2 / β) * w) * (L : ℝ)⁻¹ ≤
      KT * w ^ (2 * (2 * k + 5) + 4) * ((h + ℓ) * h) := by
    have hLi : 0 ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hLpos.le
    have a1 : (5 * Real.exp (ThermalMoments.cE₂ (4 * β)) + 1) + 8 * CA * Real.exp (32 * β ^ 3 / 3) +
        (4 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √7) ^ 2 / β + 4 * CA ^ 2 / β) * w ≤ KT * w := by
      rw [hKT]
      have hA0 : 0 ≤ (5 * Real.exp (ThermalMoments.cE₂ (4 * β)) + 1) +
          8 * CA * Real.exp (32 * β ^ 3 / 3) := by positivity
      have := mul_le_mul_of_nonneg_left hw1 hA0
      linarith
    calc _ ≤ (KT * w) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_right a1 hLi
      _ ≤ (KT * w ^ (2 * (2 * k + 5) + 4)) * ((h + ℓ) * h) := by gcongr
  rw [hW_def] at hWn
  have hfinal : Kwin * (w ^ 4 * (w ^ (2 * k + 5)) ^ 2) * ((h + ℓ) * h) +
      KT * w ^ (2 * (2 * k + 5) + 4) * ((h + ℓ) * h) =
      (Kwin + KT) * w ^ (2 * (2 * k + 5) + 4) * (h + ℓ) * h := by rw [hpow]; ring
  rw [← hfinal]
  linarith

end MellinAveraging.Defect.Mean

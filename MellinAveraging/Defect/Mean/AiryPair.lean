import MellinAveraging.Defect.Mean.Defs
import MellinAveraging.Airy.TwoPoint
import MellinAveraging.AiryBounds.KernelBounds

/-!
# The Airy side of the §6 mixed mean

* `integral_exp_mul_Ai_mul_Ai_eq`: `∫ e^{tx} Ai(x+a) Ai(x+b) dx = airyElt t a b` (eq:Aiintegral).
* `pairConn_eq_integral`: Fubini, `pairConn β₁ β₂ μ u = ∫_{a>0} ∫_{b<0} pairDensity t₁ t₂ σ a b`
  with `t_i = edgeTime β_i u`, `σ = sigmaOf μ u`.
* `airySum_sub_pairConn`: the Riemann sum `airySum` at step `h = L^{-1/3}`, cutoff
  `H = cutoff D L`, is `pairConn` up to `O((2 + log₂ L)^p L^{-1/3})`.
-/

open MeasureTheory Real Set
open MellinAveraging.Literature MellinAveraging.Airy

noncomputable section

namespace MellinAveraging.Defect.Mean

namespace AiryPairAux

/-- A uniform bound on `Ai`. -/
lemma abs_Ai_le_const : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |Ai z| ≤ C := by
  obtain ⟨C, hC, h⟩ := AiryBounds.abs_Ai_le_rpow
  refine ⟨C, hC, fun z => (h z).trans ?_⟩
  have : (1 + |z|) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z]) (by norm_num)
  exact mul_le_of_le_one_right hC this

/-- For `a ≥ 0`: `|e^{tx} Ai(x+a)| ≤ B e^{-t|x|}`. -/
lemma exp_mul_Ai_add_bound {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x a : ℝ, 0 ≤ a →
      |Real.exp (t * x) * Ai (x + a)| ≤ B * Real.exp (-(t * |x|)) := by
  obtain ⟨C, hC, hCb⟩ := abs_Ai_le_const
  set K := Real.exp ((2 * t) ^ 3 / 3) / (2 * √(π * (2 * t))) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K + C, by positivity, fun x a ha => ?_⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  by_cases hxa : 0 ≤ x + a
  · have h1 := abs_Ai_le (c := 2 * t) (by positivity) (x + a)
    have h2 : Real.exp (t * x) * Real.exp ((2 * t) ^ 3 / 3 - 2 * t * (x + a)) ≤
        Real.exp ((2 * t) ^ 3 / 3) * Real.exp (-(t * |x|)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : |x| ≤ x + 2 * a := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    calc Real.exp (t * x) * |Ai (x + a)|
        ≤ Real.exp (t * x) * (Real.exp ((2 * t) ^ 3 / 3 - 2 * t * (x + a)) /
            (2 * √(π * (2 * t)))) := by gcongr
      _ = Real.exp (t * x) * Real.exp ((2 * t) ^ 3 / 3 - 2 * t * (x + a)) /
            (2 * √(π * (2 * t))) := by ring
      _ ≤ Real.exp ((2 * t) ^ 3 / 3) * Real.exp (-(t * |x|)) / (2 * √(π * (2 * t))) := by
          gcongr
      _ = K * Real.exp (-(t * |x|)) := by rw [hK]; ring
      _ ≤ (K + C) * Real.exp (-(t * |x|)) := by gcongr; linarith
  · push Not at hxa
    have hx : x < 0 := by linarith
    have e : Real.exp (t * x) = Real.exp (-(t * |x|)) := by rw [abs_of_neg hx]; congr 1; ring
    rw [e]
    calc Real.exp (-(t * |x|)) * |Ai (x + a)| ≤ Real.exp (-(t * |x|)) * C := by
          gcongr; exact hCb _
      _ ≤ (K + C) * Real.exp (-(t * |x|)) := by rw [mul_comm]; gcongr; linarith

/-! ### Riemann sums on the quadrant `a > 0 ≥ b` -/

/-- The cell `((q-1)h, qh] × (-(p+1)h, -ph]` attached to the grid point `(qh, -ph)`. -/
def cellSet (h : ℝ) (i : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Ioc (((i.1 : ℝ) - 1) * h) ((i.1 : ℝ) * h) ×ˢ Ioc (-(((i.2 : ℝ) + 1) * h)) (-((i.2 : ℝ) * h))

lemma nat_le_of_mul_lt {h : ℝ} (hh : 0 < h) {m n : ℕ} (H : (m : ℝ) * h < ((n : ℝ) + 1) * h) :
    m ≤ n := by
  have h1 : (m : ℝ) < n + 1 := lt_of_mul_lt_mul_right H hh.le
  have h2 : m < n + 1 := by exact_mod_cast h1
  omega

lemma abs_exp_sub_exp_le_aux {x y : ℝ} (hxy : x ≤ y) :
    |Real.exp x - Real.exp y| ≤ |x - y| * max (Real.exp x) (Real.exp y) := by
  have h1 : Real.exp y * (x - y + 1) ≤ Real.exp x := by
    calc Real.exp y * (x - y + 1) ≤ Real.exp y * Real.exp (x - y) := by
          gcongr; exact Real.add_one_le_exp _
      _ = Real.exp x := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  rw [abs_of_nonpos (show Real.exp x - Real.exp y ≤ 0 by linarith),
    abs_of_nonpos (show x - y ≤ 0 by linarith)]
  calc -(Real.exp x - Real.exp y) ≤ -(x - y) * Real.exp y := by linarith
    _ ≤ -(x - y) * max (Real.exp x) (Real.exp y) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)

/-- `|e^x - e^y| ≤ |x - y| max(e^x, e^y)`. -/
lemma abs_exp_sub_exp_le (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ |x - y| * max (Real.exp x) (Real.exp y) := by
  rcases le_total x y with hxy | hxy
  · exact abs_exp_sub_exp_le_aux hxy
  · rw [abs_sub_comm, abs_sub_comm x, max_comm]; exact abs_exp_sub_exp_le_aux hxy

lemma prod_restrict_vol (s t : Set ℝ) :
    (volume.restrict s).prod (volume.restrict t) =
      (volume : Measure (ℝ × ℝ)).restrict (s ×ˢ t) := by
  rw [Measure.prod_restrict, Measure.volume_eq_prod]

lemma integrableOn_exp_prod {σ : ℝ} (hσ : 0 < σ) (K c d : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ => K * (Real.exp (-σ * z.1) * Real.exp (σ * z.2)))
      (Ioi c ×ˢ Iic d) := by
  rw [IntegrableOn, ← prod_restrict_vol]
  exact ((exp_neg_integrableOn_Ioi c hσ).mul_prod (integrableOn_exp_mul_Iic hσ d)).const_mul K

lemma integral_exp_prod {σ : ℝ} (hσ : 0 < σ) (K c d : ℝ) :
    ∫ z in Ioi c ×ˢ Iic d, K * (Real.exp (-σ * z.1) * Real.exp (σ * z.2)) =
      K * (Real.exp (-σ * c) / σ * (Real.exp (σ * d) / σ)) := by
  rw [← prod_restrict_vol, integral_const_mul,
    integral_prod_mul (fun a => Real.exp (-σ * a)) (fun b => Real.exp (σ * b)),
    integral_exp_mul_Ioi (by linarith : -σ < 0), integral_exp_mul_Iic hσ]
  ring

/-- **Riemann sum on the quadrant.** For `P` dominated by `K e^{-σa} e^{σb}` on `a ≥ 0 ≥ b`
and with oscillation `≤ ε` on `h`-cells of the box `[0, M] × [-M, 0]`, `M = (H+1)h`, the grid sum
over `(qh, -ph)`, `1 ≤ q ≤ H`, `0 ≤ p ≤ H`, approximates `∫_{a>0} ∫_{b<0} P`. -/
lemma riemann_error (P : ℝ → ℝ → ℝ) (hPc : Continuous fun z : ℝ × ℝ => P z.1 z.2)
    {h σ K ε : ℝ} (hh : 0 < h) (hσ : 0 < σ) (hK : 0 ≤ K) (H : ℕ)
    (hdom : ∀ a b, 0 ≤ a → b ≤ 0 → |P a b| ≤ K * (Real.exp (-σ * a) * Real.exp (σ * b)))
    (hlip : ∀ a b a' b', 0 ≤ a → a ≤ ((H : ℝ) + 1) * h → -(((H : ℝ) + 1) * h) ≤ b → b ≤ 0 →
      0 ≤ a' → a' ≤ ((H : ℝ) + 1) * h → -(((H : ℝ) + 1) * h) ≤ b' → b' ≤ 0 →
      |a - a'| ≤ h → |b - b'| ≤ h → |P a b - P a' b'| ≤ ε) :
    |∑ q ∈ Finset.Icc 1 H, ∑ p ∈ Finset.range (H + 1), h ^ 2 * P (q * h) (-(p * h)) -
        ∫ a in Ioi (0 : ℝ), ∫ b in Iio (0 : ℝ), P a b| ≤
      (H : ℝ) * (H + 1) * h ^ 2 * ε + 2 * K * Real.exp (-σ * (H * h)) / σ ^ 2 := by
  set M : ℝ := ((H : ℝ) + 1) * h with hM
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hHh0 : 0 ≤ (H : ℝ) * h := by positivity
  have hHhM : (H : ℝ) * h ≤ M := by rw [hM]; linarith
  have hM0 : 0 < M := by rw [hM]; positivity
  -- integrability on the quadrant
  have hfΩ : IntegrableOn (fun z : ℝ × ℝ => P z.1 z.2) (Ioi 0 ×ˢ Iic 0) := by
    refine (integrableOn_exp_prod hσ K 0 0).mono' hPc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Iic)).mpr
      (Filter.Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_eq_abs]
    exact hdom z.1 z.2 (le_of_lt (mem_prod.mp hz).1) (mem_prod.mp hz).2
  -- iterated integral as a set integral
  have hI : ∫ a in Ioi (0 : ℝ), ∫ b in Iio (0 : ℝ), P a b =
      ∫ z in Ioi (0 : ℝ) ×ˢ Iic (0 : ℝ), P z.1 z.2 := by
    have hfΩ' : Integrable (fun z : ℝ × ℝ => P z.1 z.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Iic (0 : ℝ)))) := by
      rw [prod_restrict_vol]; exact hfΩ
    have e1 : ∀ a, ∫ b in Iio (0 : ℝ), P a b = ∫ b in Iic (0 : ℝ), P a b :=
      fun a => integral_Iic_eq_integral_Iio.symm
    calc ∫ a in Ioi (0 : ℝ), ∫ b in Iio (0 : ℝ), P a b
        = ∫ a in Ioi (0 : ℝ), ∫ b in Iic (0 : ℝ), P a b := by simp_rw [e1]
      _ = ∫ z, P z.1 z.2 ∂((volume.restrict (Ioi (0 : ℝ))).prod
            (volume.restrict (Iic (0 : ℝ)))) := (integral_prod _ hfΩ').symm
      _ = _ := by rw [prod_restrict_vol]
  -- decomposition of the quadrant: box ∪ (A₁ ∪ A₂)
  have hA₁_m : MeasurableSet (Ioi ((H : ℝ) * h) ×ˢ Iic (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Iic
  have hA₂_m : MeasurableSet (Ioc (0 : ℝ) (H * h) ×ˢ Iic (-M)) :=
    measurableSet_Ioc.prod measurableSet_Iic
  have hΩ : Ioi (0 : ℝ) ×ˢ Iic (0 : ℝ) = Ioc (0 : ℝ) (H * h) ×ˢ Ioc (-M) 0 ∪
      (Ioi ((H : ℝ) * h) ×ˢ Iic (0 : ℝ) ∪ Ioc (0 : ℝ) (H * h) ×ˢ Iic (-M)) := by
    ext ⟨a, b⟩
    simp only [mem_union, mem_prod, mem_Ioi, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨ha, hb⟩
      by_cases h1 : a ≤ H * h
      · by_cases h2 : -M < b
        · exact Or.inl ⟨⟨ha, h1⟩, h2, hb⟩
        · exact Or.inr (Or.inr ⟨⟨ha, h1⟩, not_lt.mp h2⟩)
      · exact Or.inr (Or.inl ⟨not_le.mp h1, hb⟩)
    · rintro (⟨⟨ha, -⟩, -, hb⟩ | ⟨ha, hb⟩ | ⟨⟨ha, -⟩, hb⟩)
      · exact ⟨ha, hb⟩
      · exact ⟨lt_of_le_of_lt hHh0 ha, hb⟩
      · exact ⟨ha, by linarith⟩
  have hsub_box : Ioc (0 : ℝ) (H * h) ×ˢ Ioc (-M) 0 ⊆ Ioi 0 ×ˢ Iic 0 :=
    prod_mono Ioc_subset_Ioi_self Ioc_subset_Iic_self
  have hsub_A₁ : Ioi ((H : ℝ) * h) ×ˢ Iic (0 : ℝ) ⊆ Ioi 0 ×ˢ Iic 0 :=
    prod_mono (Ioi_subset_Ioi hHh0) subset_rfl
  have hsub_A₂ : Ioc (0 : ℝ) (H * h) ×ˢ Iic (-M) ⊆ Ioi 0 ×ˢ Iic 0 :=
    prod_mono Ioc_subset_Ioi_self (Iic_subset_Iic.mpr (by linarith))
  have hdisj1 : Disjoint (Ioc (0 : ℝ) (H * h) ×ˢ Ioc (-M) 0)
      (Ioi ((H : ℝ) * h) ×ˢ Iic (0 : ℝ) ∪ Ioc (0 : ℝ) (H * h) ×ˢ Iic (-M)) := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ hz hz'
    simp only [mem_union, mem_prod, mem_Ioi, mem_Iic, mem_Ioc] at hz hz'
    rcases hz' with ⟨h1, -⟩ | ⟨-, h2⟩
    · linarith [hz.1.2]
    · linarith [hz.2.1]
  have hdisj2 : Disjoint (Ioi ((H : ℝ) * h) ×ˢ Iic (0 : ℝ)) (Ioc (0 : ℝ) (H * h) ×ˢ Iic (-M)) := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ hz hz'
    simp only [mem_prod, mem_Ioi, mem_Iic, mem_Ioc] at hz hz'
    linarith [hz.1, hz'.1.2]
  have hsplit : ∫ z in Ioi (0 : ℝ) ×ˢ Iic (0 : ℝ), P z.1 z.2 =
      (∫ z in Ioc (0 : ℝ) (H * h) ×ˢ Ioc (-M) 0, P z.1 z.2) +
        ((∫ z in Ioi ((H : ℝ) * h) ×ˢ Iic (0 : ℝ), P z.1 z.2) +
          ∫ z in Ioc (0 : ℝ) (H * h) ×ˢ Iic (-M), P z.1 z.2) := by
    rw [hΩ, setIntegral_union hdisj1 (hA₁_m.union hA₂_m) (hfΩ.mono_set hsub_box)
      ((hfΩ.mono_set hsub_A₁).union (hfΩ.mono_set hsub_A₂)),
      setIntegral_union hdisj2 hA₂_m (hfΩ.mono_set hsub_A₁) (hfΩ.mono_set hsub_A₂)]
  -- the box is the union of the cells
  set T : Finset (ℕ × ℕ) := Finset.Icc 1 H ×ˢ Finset.range (H + 1) with hT
  have hcell_sub : ∀ i ∈ T, cellSet h i ⊆ Ioc (0 : ℝ) (H * h) ×ˢ Ioc (-M) 0 := by
    rintro ⟨q, p⟩ hi ⟨a, b⟩ hz
    simp only [T, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hi
    simp only [cellSet, mem_prod, mem_Ioc] at hz ⊢
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hi.1.1
    have hqH : (q : ℝ) ≤ H := by exact_mod_cast hi.1.2
    have hpH : (p : ℝ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.mp hi.2
    have e1 : 0 ≤ ((q : ℝ) - 1) * h := mul_nonneg (by linarith) hh.le
    have e2 : (q : ℝ) * h ≤ H * h := mul_le_mul_of_nonneg_right hqH hh.le
    have e3 : ((p : ℝ) + 1) * h ≤ ((H : ℝ) + 1) * h :=
      mul_le_mul_of_nonneg_right (by linarith) hh.le
    have e4 : 0 ≤ (p : ℝ) * h := by positivity
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
      by linarith [hz.2.2]⟩
  have hbox_eq : Ioc (0 : ℝ) (H * h) ×ˢ Ioc (-M) 0 = ⋃ i ∈ T, cellSet h i := by
    apply Subset.antisymm
    · rintro ⟨a, b⟩ hz
      simp only [mem_prod, mem_Ioc] at hz
      obtain ⟨⟨ha0, haH⟩, hbM, hb0⟩ := hz
      have hah : 0 < a / h := div_pos ha0 hh
      have hbh : 0 ≤ -b / h := div_nonneg (by linarith) hh.le
      refine mem_iUnion₂.mpr ⟨(⌈a / h⌉₊, ⌊-b / h⌋₊), ?_, ?_⟩
      · simp only [T, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
        refine ⟨⟨Nat.ceil_pos.mpr hah, Nat.ceil_le.mpr ?_⟩, (Nat.floor_lt hbh).mpr ?_⟩
        · rw [div_le_iff₀ hh]; exact haH
        · rw [div_lt_iff₀ hh]; push_cast; linarith
      · simp only [cellSet, mem_prod, mem_Ioc]
        have c1 : (⌈a / h⌉₊ : ℝ) < a / h + 1 := Nat.ceil_lt_add_one hah.le
        have c2 : a / h ≤ ⌈a / h⌉₊ := Nat.le_ceil (a / h)
        have f1 : (⌊-b / h⌋₊ : ℝ) ≤ -b / h := Nat.floor_le hbh
        have f2 : -b / h < ⌊-b / h⌋₊ + 1 := Nat.lt_floor_add_one (-b / h)
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · have : (⌈a / h⌉₊ : ℝ) - 1 < a / h := by linarith
          exact (lt_div_iff₀ hh).mp this
        · exact (div_le_iff₀ hh).mp c2
        · have : -b < ((⌊-b / h⌋₊ : ℝ) + 1) * h := (div_lt_iff₀ hh).mp f2
          linarith
        · have : (⌊-b / h⌋₊ : ℝ) * h ≤ -b := (le_div_iff₀ hh).mp f1
          linarith
    · exact iUnion₂_subset hcell_sub
  have hpair : Set.Pairwise (↑T : Set (ℕ × ℕ)) (Function.onFun Disjoint (cellSet h)) := by
    rintro ⟨q, p⟩ - ⟨q', p'⟩ - hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ hz hz'
    simp only [cellSet, mem_prod, mem_Ioc] at hz hz'
    apply hne
    have e1 : q ≤ q' := nat_le_of_mul_lt hh (by linarith [hz.1.1, hz'.1.2])
    have e2 : q' ≤ q := nat_le_of_mul_lt hh (by linarith [hz'.1.1, hz.1.2])
    have e3 : p ≤ p' := nat_le_of_mul_lt hh (by linarith [hz.2.2, hz'.2.1])
    have e4 : p' ≤ p := nat_le_of_mul_lt hh (by linarith [hz'.2.2, hz.2.1])
    rw [le_antisymm e1 e2, le_antisymm e3 e4]
  have hbox_int : ∫ z in Ioc (0 : ℝ) (H * h) ×ˢ Ioc (-M) 0, P z.1 z.2 =
      ∑ i ∈ T, ∫ z in cellSet h i, P z.1 z.2 := by
    rw [hbox_eq]
    exact integral_biUnion_finset T (fun i _ => measurableSet_Ioc.prod measurableSet_Ioc) hpair
      (fun i hi => hfΩ.mono_set ((hcell_sub i hi).trans hsub_box))
  -- one cell
  have hcell_vol : ∀ i, (volume : Measure (ℝ × ℝ)) (cellSet h i) =
      ENNReal.ofReal h * ENNReal.ofReal h := by
    intro i
    rw [cellSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    congr 2 <;> ring
  have hcell_fin : ∀ i, (volume : Measure (ℝ × ℝ)) (cellSet h i) < ⊤ := by
    intro i; rw [hcell_vol]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hcell_real : ∀ i, (volume : Measure (ℝ × ℝ)).real (cellSet h i) = h ^ 2 := by
    intro i
    rw [measureReal_def, hcell_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le]; ring
  have hcell_err : ∀ i ∈ T, |h ^ 2 * P (i.1 * h) (-(i.2 * h)) -
      ∫ z in cellSet h i, P z.1 z.2| ≤ h ^ 2 * ε := by
    intro i hi
    have hint : IntegrableOn (fun z : ℝ × ℝ => P z.1 z.2) (cellSet h i) :=
      hfΩ.mono_set ((hcell_sub i hi).trans hsub_box)
    have hconst : ∫ _ in cellSet h i, P (i.1 * h) (-(i.2 * h)) =
        h ^ 2 * P (i.1 * h) (-(i.2 * h)) := by
      rw [setIntegral_const, hcell_real, smul_eq_mul]
    have hbd : ∀ z ∈ cellSet h i, ‖P (i.1 * h) (-(i.2 * h)) - P z.1 z.2‖ ≤ ε := by
      rintro ⟨a, b⟩ hz
      obtain ⟨q, p⟩ := i
      simp only [T, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hi
      simp only [cellSet, mem_prod, mem_Ioc] at hz
      obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hz
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hi.1.1
      have hqH : (q : ℝ) ≤ H := by exact_mod_cast hi.1.2
      have hpH : (p : ℝ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.mp hi.2
      have e1 : 0 ≤ ((q : ℝ) - 1) * h := mul_nonneg (by linarith) hh.le
      have e2 : (q : ℝ) * h ≤ H * h := mul_le_mul_of_nonneg_right hqH hh.le
      have e3 : ((p : ℝ) + 1) * h ≤ ((H : ℝ) + 1) * h :=
        mul_le_mul_of_nonneg_right (by linarith) hh.le
      have e4 : 0 ≤ (p : ℝ) * h := by positivity
      rw [Real.norm_eq_abs, abs_sub_comm]
      refine hlip a b (q * h) (-(p * h)) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    have key := norm_setIntegral_le_of_norm_le_const (hcell_fin i) hbd
    rw [integral_sub (integrableOn_const (hcell_fin i).ne) hint, hconst, hcell_real,
      Real.norm_eq_abs] at key
    linarith [key]
  -- the grid sum minus the box integral
  have hsum : ∑ q ∈ Finset.Icc 1 H, ∑ p ∈ Finset.range (H + 1), h ^ 2 * P (q * h) (-(p * h)) =
      ∑ i ∈ T, h ^ 2 * P (i.1 * h) (-(i.2 * h)) := by
    rw [hT, Finset.sum_product]
  have hcard : (T.card : ℝ) = (H : ℝ) * (H + 1) := by
    rw [hT, Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]; push_cast
    ring
  have hbox_err : |∑ i ∈ T, h ^ 2 * P (i.1 * h) (-(i.2 * h)) -
      ∑ i ∈ T, ∫ z in cellSet h i, P z.1 z.2| ≤ (H : ℝ) * (H + 1) * h ^ 2 * ε := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ T, |h ^ 2 * P (i.1 * h) (-(i.2 * h)) - ∫ z in cellSet h i, P z.1 z.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ T, h ^ 2 * ε := Finset.sum_le_sum hcell_err
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  -- the tails
  have htail : ∀ s : Set (ℝ × ℝ), MeasurableSet s → s ⊆ Ioi 0 ×ˢ Iic 0 → ∀ c d : ℝ,
      s ⊆ Ioi c ×ˢ Iic d →
      |∫ z in s, P z.1 z.2| ≤ K * (Real.exp (-σ * c) / σ * (Real.exp (σ * d) / σ)) := by
    intro s hs hsΩ c d hscd
    rw [← integral_exp_prod hσ K c d]
    calc |∫ z in s, P z.1 z.2|
        ≤ ∫ z in s, K * (Real.exp (-σ * z.1) * Real.exp (σ * z.2)) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le ((integrableOn_exp_prod hσ K c d).mono_set hscd) ?_
          refine (ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall fun z hz => ?_)
          have hz' := hsΩ hz
          rw [Real.norm_eq_abs]
          exact hdom z.1 z.2 (le_of_lt (mem_prod.mp hz').1) (mem_prod.mp hz').2
      _ ≤ _ := setIntegral_mono_set (integrableOn_exp_prod hσ K c d)
          (Filter.Eventually.of_forall fun z => mul_nonneg hK (by positivity))
          hscd.eventuallyLE
  have hA₁ := htail _ hA₁_m hsub_A₁ ((H : ℝ) * h) 0 subset_rfl
  have hA₂ := htail _ hA₂_m hsub_A₂ 0 (-M) (prod_mono Ioc_subset_Ioi_self subset_rfl)
  have hEM : Real.exp (σ * -M) ≤ Real.exp (-σ * (H * h)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hHhM hσ.le
    linarith
  have e1 : K * (Real.exp (-σ * (H * h)) / σ * (Real.exp (σ * 0) / σ)) =
      K * Real.exp (-σ * (H * h)) / σ ^ 2 := by
    rw [mul_zero, Real.exp_zero]; ring
  have e2 : K * (Real.exp (-σ * 0) / σ * (Real.exp (σ * -M) / σ)) ≤
      K * Real.exp (-σ * (H * h)) / σ ^ 2 := by
    rw [mul_zero, Real.exp_zero]
    have : K * (1 / σ * (Real.exp (σ * -M) / σ)) = K * Real.exp (σ * -M) / σ ^ 2 := by
      ring
    rw [this]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEM hK) (by positivity)
  rw [e1] at hA₁
  have hb := abs_le.mp hbox_err
  have h1 := abs_le.mp hA₁
  have h2 := abs_le.mp (hA₂.trans e2)
  have e4 : 2 * K * Real.exp (-σ * (H * h)) / σ ^ 2 =
      2 * (K * Real.exp (-σ * (H * h)) / σ ^ 2) := by ring
  rw [hI, hsplit, hsum, hbox_int, e4, abs_le]
  constructor <;> linarith [hb.1, hb.2, h1.1, h1.2, h2.1, h2.2]

/-! ### Bounds on `pairDensity` -/

/-- `e^{t³/3}/(2√(πt))`, the uniform bound on `airyElt t a b` for `a ≥ 0 ≥ b`. -/
def Kt (t : ℝ) : ℝ := Real.exp (t ^ 3 / 3) / (2 * √(π * t))

lemma Kt_nonneg (t : ℝ) : 0 ≤ Kt t := by unfold Kt; positivity

lemma airyElt_nonneg (t a b : ℝ) : 0 ≤ airyElt t a b := by unfold airyElt; positivity

lemma airyElt_le_Kt {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : b ≤ 0) :
    airyElt t a b ≤ Kt t := by
  unfold airyElt Kt
  have key : t ^ 3 / 12 - t * (a + b) / 2 - (a - b) ^ 2 / (4 * t) =
      t ^ 3 / 3 - ((a + b + t ^ 2) ^ 2 - 4 * a * b) / (4 * t) := by
    field_simp; ring
  have hnn : 0 ≤ ((a + b + t ^ 2) ^ 2 - 4 * a * b) / (4 * t) := by
    apply div_nonneg _ (by positivity)
    linarith [sq_nonneg (a + b + t ^ 2), mul_nonneg ha (neg_nonneg.mpr hb)]
  have hexp : Real.exp (t ^ 3 / 12 - t * (a + b) / 2 - (a - b) ^ 2 / (4 * t)) ≤
      Real.exp (t ^ 3 / 3) :=
    Real.exp_le_exp.mpr (by rw [key]; linarith)
  exact div_le_div_of_nonneg_right hexp (by positivity)

lemma pairDensity_nonneg (t₁ t₂ σ a b : ℝ) : 0 ≤ pairDensity t₁ t₂ σ a b := by
  unfold pairDensity
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (airyElt_nonneg _ _ _) (airyElt_nonneg _ _ _))

lemma pairDensity_le {t₁ t₂ σ a b : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ha : 0 ≤ a) (hb : b ≤ 0) :
    pairDensity t₁ t₂ σ a b ≤ Kt t₂ * Kt t₁ * (Real.exp (-σ * a) * Real.exp (σ * b)) := by
  unfold pairDensity
  have e : Real.exp (-(σ * (a - b))) = Real.exp (-σ * a) * Real.exp (σ * b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, mul_comm (Kt t₂ * Kt t₁)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (airyElt_le_Kt ht₂ ha hb) (airyElt_le_Kt ht₁ ha hb)
    (airyElt_nonneg _ _ _) (Kt_nonneg _)) (by positivity)

lemma pairDensity_le_K {t₁ t₂ σ a b : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hσ : 0 ≤ σ) (ha : 0 ≤ a)
    (hb : b ≤ 0) : pairDensity t₁ t₂ σ a b ≤ Kt t₂ * Kt t₁ := by
  have h1 := pairDensity_le (σ := σ) ht₁ ht₂ ha hb
  have h2 : Real.exp (-σ * a) * Real.exp (σ * b) ≤ 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    linarith [mul_nonneg hσ ha, mul_nonneg hσ (neg_nonneg.mpr hb)]
  have h3 : 0 ≤ Kt t₂ * Kt t₁ := mul_nonneg (Kt_nonneg _) (Kt_nonneg _)
  calc pairDensity t₁ t₂ σ a b ≤ _ := h1
    _ ≤ Kt t₂ * Kt t₁ * 1 := mul_le_mul_of_nonneg_left h2 h3
    _ = _ := mul_one _

/-- Oscillation of `pairDensity` on `h`-cells of `[0, M] × [-M, 0]`. -/
lemma pairDensity_lip {t₁ t₂ σ h M : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hσ : 0 < σ)
    {a b a' b' : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hbM : -M ≤ b) (hb : b ≤ 0)
    (ha' : 0 ≤ a') (haM' : a' ≤ M) (hbM' : -M ≤ b') (hb' : b' ≤ 0)
    (hda : |a - a'| ≤ h) (hdb : |b - b'| ≤ h) :
    |pairDensity t₁ t₂ σ a b - pairDensity t₁ t₂ σ a' b'| ≤
      Kt t₂ * Kt t₁ * (2 * h * (σ + t₁ + t₂ + M * (1 / t₁ + 1 / t₂))) := by
  have hh0 : 0 ≤ h := (abs_nonneg _).trans hda
  have hM0 : 0 ≤ M := ha.trans haM
  set c : ℝ := (2 * √(π * t₂)) * (2 * √(π * t₁)) with hc
  have hc0 : 0 < c := by positivity
  set Φ : ℝ → ℝ → ℝ := fun a b => -(σ * (a - b)) +
    (t₂ ^ 3 / 12 - t₂ * (a + b) / 2 - (a - b) ^ 2 / (4 * t₂)) +
    (t₁ ^ 3 / 12 - t₁ * (a + b) / 2 - (a - b) ^ 2 / (4 * t₁)) with hΦ
  have hP : ∀ a b, pairDensity t₁ t₂ σ a b = Real.exp (Φ a b) / c := by
    intro a b
    simp only [pairDensity, airyElt, Φ, c]
    rw [Real.exp_add, Real.exp_add]
    ring
  have hE : ∀ a b, 0 ≤ a → b ≤ 0 → Real.exp (Φ a b) ≤ c * (Kt t₂ * Kt t₁) := by
    intro a b ha hb
    have h1 := pairDensity_le_K (σ := σ) ht₁ ht₂ hσ.le ha hb
    rw [hP, div_le_iff₀ hc0] at h1
    linarith
  have hδd : |(a - b) - (a' - b')| ≤ 2 * h := by
    rw [abs_le] at hda hdb ⊢; constructor <;> linarith [hda.1, hda.2, hdb.1, hdb.2]
  have hδs : |(a + b) - (a' + b')| ≤ 2 * h := by
    rw [abs_le] at hda hdb ⊢; constructor <;> linarith [hda.1, hda.2, hdb.1, hdb.2]
  have hsum : |(a - b) + (a' - b')| ≤ 4 * M := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hk : 0 < 1 / (4 * t₁) + 1 / (4 * t₂) := by positivity
  have hid : Φ a b - Φ a' b' = -(σ * ((a - b) - (a' - b'))) -
      (t₁ + t₂) / 2 * ((a + b) - (a' + b')) -
      (1 / (4 * t₁) + 1 / (4 * t₂)) * (((a - b) - (a' - b')) * ((a - b) + (a' - b'))) := by
    simp only [Φ]; ring
  have T1 : |σ * ((a - b) - (a' - b'))| ≤ σ * (2 * h) := by
    rw [abs_mul, abs_of_pos hσ]; exact mul_le_mul_of_nonneg_left hδd hσ.le
  have T2 : |(t₁ + t₂) / 2 * ((a + b) - (a' + b'))| ≤ (t₁ + t₂) * h := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (t₁ + t₂) / 2)]
    calc (t₁ + t₂) / 2 * |(a + b) - (a' + b')| ≤ (t₁ + t₂) / 2 * (2 * h) :=
          mul_le_mul_of_nonneg_left hδs (by positivity)
      _ = (t₁ + t₂) * h := by ring
  have T3 : |(1 / (4 * t₁) + 1 / (4 * t₂)) * (((a - b) - (a' - b')) * ((a - b) + (a' - b')))| ≤
      (1 / (4 * t₁) + 1 / (4 * t₂)) * (2 * h * (4 * M)) := by
    rw [abs_mul, abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hδd hsum (abs_nonneg _) (by positivity)) hk.le
  have e3 : (1 / (4 * t₁) + 1 / (4 * t₂)) * (2 * h * (4 * M)) =
      2 * h * (M * (1 / t₁ + 1 / t₂)) := by
    field_simp
  rw [e3] at T3
  have hΦd : |Φ a b - Φ a' b'| ≤ 2 * h * (σ + t₁ + t₂ + M * (1 / t₁ + 1 / t₂)) := by
    rw [hid]
    have q1 := abs_le.mp T1
    have q2 := abs_le.mp T2
    have q3 := abs_le.mp T3
    have ht : 0 ≤ h * (t₁ + t₂) := by positivity
    rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2]
  rw [hP, hP, ← sub_div, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
  calc |Real.exp (Φ a b) - Real.exp (Φ a' b')|
      ≤ |Φ a b - Φ a' b'| * max (Real.exp (Φ a b)) (Real.exp (Φ a' b')) :=
        abs_exp_sub_exp_le _ _
    _ ≤ (2 * h * (σ + t₁ + t₂ + M * (1 / t₁ + 1 / t₂))) * (c * (Kt t₂ * Kt t₁)) :=
        mul_le_mul hΦd (max_le (hE a b ha hb) (hE a' b' ha' hb'))
          (le_max_of_le_left (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

lemma one_div_sqrt_le {x : ℝ} (hx : 0 < x) : 1 / √x ≤ 1 + 1 / x := by
  have hs := Real.sqrt_pos.mpr hx
  rw [div_le_iff₀ hs]
  have h1 : (1 + 1 / x) * √x = √x + √x / x := by ring
  have h2 : √x / x = 1 / √x := by
    rw [div_eq_div_iff hx.ne' hs.ne', one_mul, Real.mul_self_sqrt hx.le]
  rw [h1, h2]
  rcases le_total 1 (√x) with h | h
  · have : 0 ≤ 1 / √x := by positivity
    linarith
  · have : 1 ≤ 1 / √x := by rw [le_div_iff₀ hs]; linarith
    linarith

/-- The final bookkeeping of the error terms. -/
lemma final_arith {x M K Λ σ E h w D μ c₁₂ cΛ : ℝ} (hx0 : 0 ≤ x) (hxw : x ≤ (D + 2) * w)
    (hM0 : 0 ≤ M) (hMw : M ≤ (D + 2) * w) (hK0 : 0 ≤ K) (hKw : K ≤ c₁₂ * w ^ 2)
    (hΛ0 : 0 ≤ Λ) (hΛw : Λ ≤ cΛ * w ^ 2) (hh : 0 < h) (hμ : 0 < μ) (hμσ : μ ≤ σ)
    (hE0 : 0 ≤ E) (hEh : E ≤ h) (hw : 1 ≤ w) (hc₁₂ : 0 ≤ c₁₂) :
    x * M * (K * (2 * h * Λ)) + 2 * K * E / σ ^ 2 ≤
      (2 * (D + 2) ^ 2 * c₁₂ * cΛ + 2 * c₁₂ / μ ^ 2) * w ^ 6 * h := by
  have hw0 : 0 ≤ w := by linarith
  have hDw : 0 ≤ (D + 2) * w := hx0.trans hxw
  have hKw0 : 0 ≤ c₁₂ * w ^ 2 := hK0.trans hKw
  have hΛw0 : 0 ≤ cΛ * w ^ 2 := hΛ0.trans hΛw
  have hσ : 0 < σ := lt_of_lt_of_le hμ hμσ
  have t1 : x * M * (K * (2 * h * Λ)) ≤
      ((D + 2) * w) * ((D + 2) * w) * ((c₁₂ * w ^ 2) * (2 * h * (cΛ * w ^ 2))) := by
    apply mul_le_mul (mul_le_mul hxw hMw hM0 hDw) _ (by positivity) (by positivity)
    apply mul_le_mul hKw _ (by positivity) hKw0
    exact mul_le_mul_of_nonneg_left hΛw (by positivity)
  have t2 : 2 * K * E / σ ^ 2 ≤ 2 * (c₁₂ * w ^ 2) * h / μ ^ 2 := by
    have n1 : 2 * K * E ≤ 2 * (c₁₂ * w ^ 2) * h :=
      mul_le_mul (mul_le_mul_of_nonneg_left hKw (by norm_num)) hEh hE0 (by positivity)
    have n2 : μ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hμ.le hμσ 2
    calc 2 * K * E / σ ^ 2 ≤ 2 * (c₁₂ * w ^ 2) * h / σ ^ 2 :=
          div_le_div_of_nonneg_right n1 (by positivity)
      _ ≤ 2 * (c₁₂ * w ^ 2) * h / μ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) n2
  have hw26 : w ^ 2 ≤ w ^ 6 := pow_le_pow_right₀ hw (by norm_num)
  have t3 : 2 * (c₁₂ * w ^ 2) * h / μ ^ 2 ≤ 2 * c₁₂ / μ ^ 2 * w ^ 6 * h := by
    have l : 2 * (c₁₂ * w ^ 2) * h / μ ^ 2 = (2 * c₁₂ * h / μ ^ 2) * w ^ 2 := by ring
    have r : 2 * c₁₂ / μ ^ 2 * w ^ 6 * h = (2 * c₁₂ * h / μ ^ 2) * w ^ 6 := by ring
    rw [l, r]; exact mul_le_mul_of_nonneg_left hw26 (by positivity)
  have t4 : ((D + 2) * w) * ((D + 2) * w) * ((c₁₂ * w ^ 2) * (2 * h * (cΛ * w ^ 2))) =
      2 * (D + 2) ^ 2 * c₁₂ * cΛ * w ^ 6 * h := by ring
  linarith [t1, t2, t3, t4]

end AiryPairAux

open AiryPairAux

/-- eq:Aiintegral, in the form of `airyElt`. -/
theorem integral_exp_mul_Ai_mul_Ai_eq {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    ∫ x : ℝ, Real.exp (t * x) * (Ai (x + a) * Ai (x + b)) = airyElt t a b := by
  have h := integral_exp_mul_Ai_shift ht a (b - a)
  have e : a + (b - a) = b := by ring
  simp only [e] at h
  rw [h, airyElt, ← mul_div_assoc, ← Real.exp_add]
  congr 2; ring

/-- Fubini: the connected extended-Airy pair moment in the mode variables. -/
theorem pairConn_eq_integral {β₁ β₂ μ u : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 < μ)
    (hu : 0 < u) :
    pairConn β₁ β₂ μ u = ∫ a in Ioi (0 : ℝ), ∫ b in Iio (0 : ℝ),
      pairDensity (edgeTime β₁ u) (edgeTime β₂ u) (sigmaOf μ u) a b := by
  unfold pairConn
  have ht₁ : 0 < edgeTime β₁ u := mul_pos hβ₁ (Real.rpow_pos_of_pos (by positivity) _)
  have ht₂ : 0 < edgeTime β₂ u := mul_pos hβ₂ (Real.rpow_pos_of_pos (by positivity) _)
  have hσ : 0 < sigmaOf μ u := mul_pos hμ (Real.rpow_pos_of_pos (by positivity) _)
  set t₁ := edgeTime β₁ u
  set t₂ := edgeTime β₂ u
  set σ := sigmaOf μ u
  set μT : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Iio (0 : ℝ)))
    with hμT
  set g : ℝ → ℝ → ℝ × ℝ → ℝ := fun τ x T => Real.exp (τ * x) * (Ai (x + T.1) * Ai (x + T.2))
    with hg
  set w : ℝ × ℝ → ℝ := fun T => Real.exp (-(σ * T.1)) * Real.exp (σ * T.2) with hw
  set Φ : ℝ × ℝ → ℝ × ℝ → ℝ := fun X T => w T * (g t₂ X.1 T * g t₁ X.2 T) with hΦ_def
  obtain ⟨B₁, hB₁0, hB₁⟩ := exp_mul_Ai_add_bound ht₁
  obtain ⟨B₂, hB₂0, hB₂⟩ := exp_mul_Ai_add_bound ht₂
  obtain ⟨C, hC0, hC⟩ := abs_Ai_le_const
  set H₁ : ℝ × ℝ → ℝ := fun X =>
    (B₂ * C * Real.exp (-(t₂ * |X.1|))) * (B₁ * C * Real.exp (-(t₁ * |X.2|))) with hH₁_def
  set H₂ : ℝ × ℝ → ℝ := fun T => Real.exp (-σ * T.1) * Real.exp (σ * T.2) with hH₂_def
  have hH₁ : Integrable H₁ ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    ((integrable_exp_neg_mul_abs ht₂).const_mul (B₂ * C)).mul_prod
      ((integrable_exp_neg_mul_abs ht₁).const_mul (B₁ * C))
  have hH₂ : Integrable H₂ μT :=
    (exp_neg_integrableOn_Ioi 0 hσ).mul_prod
      ((integrableOn_exp_mul_Iic hσ 0).mono_set Iio_subset_Iic_self)
  have hT : ∀ᵐ T ∂μT, 0 < T.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hgb : ∀ τ B, 0 ≤ B → (∀ x a : ℝ, 0 ≤ a →
      |Real.exp (τ * x) * Ai (x + a)| ≤ B * Real.exp (-(τ * |x|))) →
      ∀ x (T : ℝ × ℝ), 0 ≤ T.1 → |g τ x T| ≤ B * C * Real.exp (-(τ * |x|)) := by
    intro τ B hB0 hB x T hT1
    simp only [g]
    rw [← mul_assoc, abs_mul]
    calc |Real.exp (τ * x) * Ai (x + T.1)| * |Ai (x + T.2)|
        ≤ (B * Real.exp (-(τ * |x|))) * C :=
          mul_le_mul (hB x T.1 hT1) (hC _) (abs_nonneg _) (by positivity)
      _ = B * C * Real.exp (-(τ * |x|)) := by ring
  have hbound : ∀ X T, 0 < T.1 → ‖Φ X T‖ ≤ H₁ X * H₂ T := by
    intro X T hT1
    have b2 := hgb t₂ B₂ hB₂0 hB₂ X.1 T hT1.le
    have b1 := hgb t₁ B₁ hB₁0 hB₁ X.2 T hT1.le
    have hw0 : |w T| = H₂ T := by
      simp only [w, H₂]; rw [abs_of_pos (by positivity), neg_mul]
    rw [Real.norm_eq_abs]
    show |w T * (g t₂ X.1 T * g t₁ X.2 T)| ≤ H₁ X * H₂ T
    rw [abs_mul, hw0, abs_mul]
    have hH₂0 : 0 ≤ H₂ T := by simp only [H₂]; positivity
    calc H₂ T * (|g t₂ X.1 T| * |g t₁ X.2 T|)
        ≤ H₂ T * ((B₂ * C * Real.exp (-(t₂ * |X.1|))) * (B₁ * C * Real.exp (-(t₁ * |X.2|)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul b2 b1 (abs_nonneg _) (by positivity)) hH₂0
      _ = H₁ X * H₂ T := by simp only [H₁]; ring
  have hcont : Continuous (Function.uncurry Φ) := by
    simp only [Φ, w, g, Function.uncurry_def]
    fun_prop
  have hΦ : Integrable (Function.uncurry Φ)
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod μT) := by
    refine (hH₁.mul_prod hH₂).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hT] with z hz
    exact hbound z.1 z.2 hz
  have hpt : ∀ x y : ℝ, Real.exp (t₂ * x) * Real.exp (t₁ * y) *
      (-(extAiryUpper σ x y * extAiryLower σ x y)) = ∫ T, Φ (x, y) T ∂μT := by
    intro x y
    have e1 : -(extAiryUpper σ x y * extAiryLower σ x y) =
        (∫ a in Ioi (0 : ℝ), Real.exp (-(σ * a)) * (Ai (x + a) * Ai (y + a))) *
          ∫ b in Iio (0 : ℝ), Real.exp (σ * b) * (Ai (y + b) * Ai (x + b)) := by
      simp only [extAiryUpper, extAiryLower]; ring
    rw [e1, ← integral_prod_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun T => ?_)
    simp only [Φ, w, g]; ring
  have hX : ∀ T : ℝ × ℝ, ∫ X, Φ X T ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      pairDensity t₁ t₂ σ T.1 T.2 := by
    intro T
    simp only [Φ]
    rw [integral_const_mul, integral_prod_mul (fun x => g t₂ x T) (fun y => g t₁ y T)]
    simp only [g]
    rw [integral_exp_mul_Ai_mul_Ai_eq ht₂, integral_exp_mul_Ai_mul_Ai_eq ht₁, pairDensity]
    simp only [w]
    rw [← Real.exp_add]
    congr 2; ring
  have hint : Integrable (fun X : ℝ × ℝ => ∫ T, Φ X T ∂μT)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hΦ.integral_prod_left
  have hP : Integrable (fun T : ℝ × ℝ => pairDensity t₁ t₂ σ T.1 T.2) μT := by
    have h := hΦ.integral_prod_right
    simp only [Function.uncurry_apply_pair] at h
    exact h.congr (Filter.Eventually.of_forall hX)
  calc ∫ x, ∫ y, Real.exp (t₂ * x) * Real.exp (t₁ * y) *
          (-(extAiryUpper σ x y * extAiryLower σ x y))
      = ∫ x, ∫ y, ∫ T, Φ (x, y) T ∂μT := by simp_rw [hpt]
    _ = ∫ X, ∫ T, Φ X T ∂μT ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        (integral_prod _ hint).symm
    _ = ∫ T, ∫ X, Φ X T ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) ∂μT :=
        integral_integral_swap hΦ
    _ = ∫ T, pairDensity t₁ t₂ σ T.1 T.2 ∂μT := by simp_rw [hX]
    _ = ∫ a in Ioi (0 : ℝ), ∫ b in Iio (0 : ℝ), pairDensity t₁ t₂ σ a b := integral_prod _ hP

/-- The Riemann sum converges to `pairConn` at rate `L^{-1/3}` (up to powers of `log₂ L`). -/
theorem airySum_sub_pairConn {β₁ β₂ μ D : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hμ : 0 < μ)
    (hD : 2 ≤ μ * D) :
    ∃ C : ℝ, ∃ p : ℕ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      |airySum (edgeTime β₁ (Real.logb 2 L)) (edgeTime β₂ (Real.logb 2 L))
            (sigmaOf μ (Real.logb 2 L)) ((L : ℝ) ^ (-(1 / 3 : ℝ))) (cutoff D L) -
          pairConn β₁ β₂ μ (Real.logb 2 L)| ≤
        C * (2 + Real.logb 2 L) ^ p * (L : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hD0 : 0 < D := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon hμ.le
    linarith
  set c₁ := Real.exp (β₁ ^ 3 / 3) * (1 + 1 / β₁) with hc₁
  set c₂ := Real.exp (β₂ ^ 3 / 3) * (1 + 1 / β₂) with hc₂
  set cΛ := μ + β₁ + β₂ + (D + 2) * (1 / β₁ + 1 / β₂) with hcΛ
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  have hc₁₂ : 0 ≤ c₂ * c₁ := mul_nonneg hc₂0 hc₁0
  refine ⟨2 * (D + 2) ^ 2 * (c₂ * c₁) * cΛ + 2 * (c₂ * c₁) / μ ^ 2, 6, 4, fun L hL => ?_⟩
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hu2 : 2 ≤ Real.logb 2 L := by
    rw [Real.logb, le_div_iff₀ hlog2]
    have e4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) hL4
    linarith
  set u := Real.logb 2 L with hu_def
  have hu0 : 0 < u := by linarith
  have hune : u ≠ 0 := hu0.ne'
  set w := 2 + u with hw_def
  have hw1 : 1 ≤ w := by linarith
  have huw : u ≤ w := by linarith
  have hww : w ≤ w ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hw1
  have hw2 : 1 ≤ w ^ 2 := hw1.trans hww
  have huw2 : u ≤ w ^ 2 := huw.trans hww
  -- the step `h = L^{-1/3}`
  set ℓ := (L : ℝ) ^ (1 / 3 : ℝ) with hℓ_def
  have hℓ1 : 1 ≤ ℓ := Real.one_le_rpow (by linarith) (by norm_num)
  have hℓpos : 0 < ℓ := by linarith
  have hℓne : ℓ ≠ 0 := hℓpos.ne'
  have hhℓ : (L : ℝ) ^ (-(1 / 3 : ℝ)) = ℓ⁻¹ := Real.rpow_neg hL0.le _
  set h := (L : ℝ) ^ (-(1 / 3 : ℝ)) with hh_def
  have hh0 : 0 < h := by rw [hhℓ]; positivity
  have hh1 : h ≤ 1 := by rw [hhℓ]; exact inv_le_one_of_one_le₀ hℓ1
  -- the cutoff
  set H := cutoff D L with hH_def
  have hDℓu : 0 ≤ D * ℓ * u := by positivity
  have hHlo : D * ℓ * u ≤ (H : ℝ) := by
    rw [hH_def, cutoff]; exact Nat.le_ceil _
  have hHhi : (H : ℝ) < D * ℓ * u + 1 := by
    rw [hH_def, cutoff]; exact Nat.ceil_lt_add_one hDℓu
  have hHh_lo : D * u ≤ (H : ℝ) * h := by
    rw [hhℓ]
    have : D * u = D * ℓ * u * ℓ⁻¹ := by
      calc D * u = D * u * (ℓ * ℓ⁻¹) := by rw [mul_inv_cancel₀ hℓne, mul_one]
        _ = D * ℓ * u * ℓ⁻¹ := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hHlo (by positivity)
  have hHh_hi : (H : ℝ) * h ≤ D * u + h := by
    rw [hhℓ]
    have : D * u + ℓ⁻¹ = (D * ℓ * u + 1) * ℓ⁻¹ := by
      calc D * u + ℓ⁻¹ = D * u * (ℓ * ℓ⁻¹) + ℓ⁻¹ := by rw [mul_inv_cancel₀ hℓne, mul_one]
        _ = (D * ℓ * u + 1) * ℓ⁻¹ := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hHhi.le (by positivity)
  have hwexp : (D + 2) * w = D * u + 2 * D + 4 + 2 * u := by rw [hw_def]; ring
  have hHhw : (H : ℝ) * h ≤ (D + 2) * w := by rw [hwexp]; linarith
  have hMw : ((H : ℝ) + 1) * h ≤ (D + 2) * w := by rw [hwexp]; linarith
  -- the times `t_i` and the separation `σ`
  have hu2' : 2 / u ≤ 1 := by rw [div_le_one hu0]; exact hu2
  have hr0 : 0 < 2 / u := by positivity
  have hr23 : (2 / u) ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hr0.le hu2' (by norm_num)
  have hr23' : 2 / u ≤ (2 / u) ^ ((2 : ℝ) / 3) := by
    have := Real.rpow_le_rpow_of_exponent_ge hr0 hu2' (show (2 : ℝ) / 3 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hs1 : 1 ≤ (u / 2) ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hs2 : (u / 2) ^ ((1 : ℝ) / 3) ≤ u / 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ u / 2 by linarith)
      (show (1 : ℝ) / 3 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have htb : ∀ β : ℝ, 0 < β → 0 < edgeTime β u ∧ edgeTime β u ≤ β ∧
      1 / edgeTime β u ≤ u / (2 * β) := by
    intro β hβ
    have hpos : 0 < β * (2 / u) ^ ((2 : ℝ) / 3) := by positivity
    refine ⟨hpos, ?_, ?_⟩
    · show β * (2 / u) ^ ((2 : ℝ) / 3) ≤ β
      linarith [mul_le_mul_of_nonneg_left hr23 hβ.le]
    · show 1 / (β * (2 / u) ^ ((2 : ℝ) / 3)) ≤ u / (2 * β)
      rw [div_le_div_iff₀ hpos (by positivity)]
      have e : u * (β * (2 / u)) = 2 * β := by field_simp
      have := mul_le_mul_of_nonneg_left hr23' (by positivity : (0 : ℝ) ≤ u * β)
      linarith
  obtain ⟨ht₁0, ht₁β, ht₁i⟩ := htb β₁ hβ₁
  obtain ⟨ht₂0, ht₂β, ht₂i⟩ := htb β₂ hβ₂
  have hσlo : μ ≤ sigmaOf μ u := by
    unfold sigmaOf
    linarith [mul_le_mul_of_nonneg_left hs1 hμ.le]
  have hσhi : sigmaOf μ u ≤ μ * u := by
    unfold sigmaOf
    calc μ * (u / 2) ^ ((1 : ℝ) / 3) ≤ μ * (u / 2) := mul_le_mul_of_nonneg_left hs2 hμ.le
      _ ≤ μ * u := mul_le_mul_of_nonneg_left (by linarith) hμ.le
  have hσ0 : 0 < sigmaOf μ u := by linarith
  set t₁ := edgeTime β₁ u with ht₁_def
  set t₂ := edgeTime β₂ u with ht₂_def
  set σ := sigmaOf μ u with hσ_def
  -- `K = Kt t₂ Kt t₁ ≲ w²`
  have hKt : ∀ β t : ℝ, 0 < β → 0 < t → t ≤ β → 1 / t ≤ u / (2 * β) →
      Kt t ≤ (Real.exp (β ^ 3 / 3) * (1 + 1 / β)) * w := by
    intro β t hβ ht htβ hti
    unfold Kt
    have e1 : Real.exp (t ^ 3 / 3) ≤ Real.exp (β ^ 3 / 3) := by
      apply Real.exp_le_exp.mpr
      have := pow_le_pow_left₀ ht.le htβ 3
      linarith
    have hpt : 0 < π * t := by positivity
    have hspt := Real.sqrt_pos.mpr hpt
    have i1 : 1 / (2 * √(π * t)) ≤ 1 / √(π * t) :=
      one_div_le_one_div_of_le hspt (by linarith)
    have i2 := one_div_sqrt_le hpt
    have i3 : 1 / (π * t) ≤ 1 / t :=
      one_div_le_one_div_of_le ht (le_mul_of_one_le_left ht.le (by linarith [Real.pi_gt_three]))
    have a1 : u / (2 * β) ≤ u / β := div_le_div_of_nonneg_left hu0.le hβ (by linarith)
    have a2 : u / β = (1 / β) * u := by ring
    have a3 : 0 ≤ 1 / β := by positivity
    have e3 : 1 + 1 / t ≤ (1 + 1 / β) * w := by
      rw [hw_def]; linarith
    calc Real.exp (t ^ 3 / 3) / (2 * √(π * t))
        = Real.exp (t ^ 3 / 3) * (1 / (2 * √(π * t))) := by ring
      _ ≤ Real.exp (β ^ 3 / 3) * ((1 + 1 / β) * w) :=
        mul_le_mul e1 (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hK0 : 0 ≤ Kt t₂ * Kt t₁ := mul_nonneg (Kt_nonneg _) (Kt_nonneg _)
  have hKw : Kt t₂ * Kt t₁ ≤ c₂ * c₁ * w ^ 2 := by
    calc Kt t₂ * Kt t₁ ≤ (c₂ * w) * (c₁ * w) :=
          mul_le_mul (hKt β₂ t₂ hβ₂ ht₂0 ht₂β ht₂i) (hKt β₁ t₁ hβ₁ ht₁0 ht₁β ht₁i) (Kt_nonneg _)
            (mul_nonneg hc₂0 (by linarith))
      _ = c₂ * c₁ * w ^ 2 := by ring
  -- `Λ ≲ w²`
  have hinv : ∀ β t : ℝ, 0 < β → 1 / t ≤ u / (2 * β) → 1 / t ≤ (1 / β) * w := by
    intro β t hβ hti
    have a1 : u / (2 * β) ≤ u / β := div_le_div_of_nonneg_left hu0.le hβ (by linarith)
    have a2 : u / β = (1 / β) * u := by ring
    have a3 : (1 / β) * u ≤ (1 / β) * w := mul_le_mul_of_nonneg_left huw (by positivity)
    linarith
  have hi : 1 / t₁ + 1 / t₂ ≤ (1 / β₁ + 1 / β₂) * w := by
    have := hinv β₁ t₁ hβ₁ ht₁i
    have := hinv β₂ t₂ hβ₂ ht₂i
    linarith
  have hMi : ((H : ℝ) + 1) * h * (1 / t₁ + 1 / t₂) ≤ (D + 2) * w * ((1 / β₁ + 1 / β₂) * w) :=
    mul_le_mul hMw hi (by positivity) (mul_nonneg (by linarith) (by linarith))
  have hΛw : σ + t₁ + t₂ + ((H : ℝ) + 1) * h * (1 / t₁ + 1 / t₂) ≤ cΛ * w ^ 2 := by
    rw [hcΛ]
    have b1 : σ ≤ μ * w ^ 2 := hσhi.trans (mul_le_mul_of_nonneg_left huw2 hμ.le)
    have b2 : β₁ ≤ β₁ * w ^ 2 := le_mul_of_one_le_right hβ₁.le hw2
    have b3 : β₂ ≤ β₂ * w ^ 2 := le_mul_of_one_le_right hβ₂.le hw2
    linarith [hMi, b1, b2, b3, ht₁β, ht₂β]
  -- the tail factor `e^{-σHh} ≤ h`
  have hEh : Real.exp (-σ * (H * h)) ≤ h := by
    have a1 : μ * (D * u) ≤ σ * (H * h) := mul_le_mul hσlo hHh_lo (by positivity) hσ0.le
    have a2 : 2 * u ≤ μ * D * u := mul_le_mul_of_nonneg_right hD hu0.le
    have h2 : Real.exp (-u) ≤ h := by
      rw [hh_def, Real.rpow_def_of_pos hL0, Real.exp_le_exp, hu_def, Real.logb]
      have hl2 : Real.log 2 ≤ 3 := by
        have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
        linarith
      have : Real.log L / 3 ≤ Real.log L / Real.log 2 :=
        div_le_div_of_nonneg_left hlogL hlog2 hl2
      linarith
    calc Real.exp (-σ * (H * h)) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ h := h2
  -- the Riemann-sum estimate
  have hPc : Continuous fun z : ℝ × ℝ => pairDensity t₁ t₂ σ z.1 z.2 := by
    unfold pairDensity airyElt; fun_prop
  have hmain := riemann_error (pairDensity t₁ t₂ σ) hPc hh0 hσ0 hK0 H
    (fun a b ha hb => by
      rw [abs_of_nonneg (pairDensity_nonneg _ _ _ _ _)]; exact pairDensity_le ht₁0 ht₂0 ha hb)
    (fun a b a' b' ha haM hbM hb ha' haM' hbM' hb' hda hdb =>
      pairDensity_lip ht₁0 ht₂0 hσ0 ha haM hbM hb ha' haM' hbM' hb' hda hdb)
  have hx0 : 0 ≤ (H : ℝ) * h := by positivity
  have hM0 : 0 ≤ ((H : ℝ) + 1) * h := by positivity
  have hΛ0 : 0 ≤ σ + t₁ + t₂ + ((H : ℝ) + 1) * h * (1 / t₁ + 1 / t₂) := by positivity
  rw [pairConn_eq_integral hβ₁ hβ₂ hμ hu0]
  unfold airySum
  calc _ ≤ _ := hmain
    _ = ((H : ℝ) * h) * (((H : ℝ) + 1) * h) * (Kt t₂ * Kt t₁ *
          (2 * h * (σ + t₁ + t₂ + ((H : ℝ) + 1) * h * (1 / t₁ + 1 / t₂)))) +
          2 * (Kt t₂ * Kt t₁) * Real.exp (-σ * (H * h)) / σ ^ 2 := by ring
    _ ≤ _ := final_arith hx0 hHhw hM0 hMw hK0 hKw hΛ0 hΛw hh0 hμ hσlo (Real.exp_pos _).le hEh
          hw1 hc₁₂

end MellinAveraging.Defect.Mean

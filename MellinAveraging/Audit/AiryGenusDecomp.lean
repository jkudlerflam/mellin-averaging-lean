import MellinAveraging.Audit.AiryGenusKey

/-!
# Integrating out a zero direction of the quadratic part

Let `Q` be admissible on `ℝ^{m+1}` with a zero `v ≥ 0`, `v ≠ 0`, and `L_i > 0`. Up to the null set
of ties, the orthant is the disjoint union of the pieces
`U_a = {s : s_a > 0, s_a v_b < s_b v_a for b ≠ a}` (`a` the strict argmin of `s_b / v_b`), for
`a ∈ supp v`. In coordinates `s = (s_a, s_{≠a}) = (r, y)` one has
`s = ins_a(0, y - r w) + (r / v_a) v` with `w_j = v_{a.succAbove j} / v_a`, so on `U_a`
`exp(-z ℓ(s) - Q(s)) = e^{-z ℓ(v) r / v_a} · exp(-z ℓ(ins_a(0, y')) - Q(ins_a(0, y')))`,
`y' = y - r w ∈ (0,∞)^m`. Translation invariance in `y` and the `r`-integral give
(`gInt_decomp`)

  `J(z) = ∑_{a ∈ supp v} v_a / (z ℓ(v)) · J_a(z)`.

Induction on `m` then gives `exists_entire_gInt`: `z^{|ι|} J(z)` is the restriction of an entire
function to `z > 0`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real

namespace MellinAveraging.Audit

open MellinAveraging.AiryExpansion

/-! ### Integrability -/

theorem integrableOn_gIntegrand {ι : Type*} [Fintype ι] {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    {Q : (ι → ℝ) → ℝ} (hQ : AdmQ Q) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun s : ι → ℝ => Real.exp (-(z * ∑ i, L i * s i) - Q s)) (orthant ι) := by
  have hdom : Integrable (fun s : ι → ℝ => ∏ i, Real.exp (-(z * L i) * s i))
      (volume.restrict (orthant ι)) := by
    rw [volume_restrict_orthant]
    exact Integrable.fintype_prod (f := fun i y => Real.exp (-(z * L i) * y))
      fun i => exp_neg_integrableOn_Ioi 0 (mul_pos hz (hL i))
  have hc : Continuous fun s : ι → ℝ => Real.exp (-(z * ∑ i, L i * s i) - Q s) := by
    have := hQ.cont; fun_prop
  refine hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have h0 := hQ.nonneg s
  have h : ∑ i, -(z * L i) * s i = -(z * ∑ i, L i * s i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

/-! ### The pieces of the orthant -/

variable {m : ℕ}

/-- The support `{a : v_a > 0}`. -/
def supp (v : Fin (m + 1) → ℝ) : Finset (Fin (m + 1)) := Finset.univ.filter fun a => 0 < v a

theorem mem_supp {v : Fin (m + 1) → ℝ} {a : Fin (m + 1)} : a ∈ supp v ↔ 0 < v a := by
  simp [supp]

/-- The piece where `a` is the strict argmin of `s_b / v_b`. -/
def piece (v : Fin (m + 1) → ℝ) (a : Fin (m + 1)) : Set (Fin (m + 1) → ℝ) :=
  {s | 0 < s a ∧ ∀ b, b ≠ a → s a * v b < s b * v a}

theorem measurableSet_piece (v : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    MeasurableSet (piece v a) := by
  have e : piece v a = {s | 0 < s a} ∩ ⋂ b, {s | b ≠ a → s a * v b < s b * v a} := by
    ext s; simp [piece]
  rw [e]
  refine (measurableSet_lt measurable_const (measurable_pi_apply a)).inter
    (MeasurableSet.iInter fun b => ?_)
  by_cases hb : b = a
  · simp [hb]
  · simp only [ne_eq, hb, not_false_eq_true, forall_const]
    exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem piece_subset_orthant {v : Fin (m + 1) → ℝ} (hv : ∀ i, 0 ≤ v i) {a : Fin (m + 1)}
    (hva : 0 < v a) : piece v a ⊆ orthant (Fin (m + 1)) := by
  rintro s ⟨hsa, hs⟩ b -
  show 0 < s b
  by_cases hb : b = a
  · subst hb; exact hsa
  · have h := hs b hb
    have h1 : 0 ≤ s a * v b := mul_nonneg hsa.le (hv b)
    exact pos_of_mul_pos_left (lt_of_le_of_lt h1 h) hva.le

theorem piece_disjoint (v : Fin (m + 1) → ℝ) {a b : Fin (m + 1)} (hab : a ≠ b) :
    Disjoint (piece v a) (piece v b) := by
  rw [Set.disjoint_left]
  rintro s ⟨-, ha⟩ ⟨-, hb⟩
  have h1 := ha b hab.symm
  have h2 := hb a hab
  linarith

/-- The ties `s_a v_b = s_b v_a`, `a ≠ b` in the support. -/
def ties (v : Fin (m + 1) → ℝ) : Set (Fin (m + 1) → ℝ) :=
  ⋃ a ∈ supp v, ⋃ b ∈ (supp v).erase a, {s | s a * v b = s b * v a}

theorem volume_tie {v : Fin (m + 1) → ℝ} {a b : Fin (m + 1)} (hab : a ≠ b) (hva : 0 < v a) :
    volume {s : Fin (m + 1) → ℝ | s a * v b = s b * v a} = 0 := by
  let f : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := v b • LinearMap.proj a - v a • LinearMap.proj b
  have hset : {s : Fin (m + 1) → ℝ | s a * v b = s b * v a} = (LinearMap.ker f : Set _) := by
    ext s
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, f, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.coe_proj, Function.eval, smul_eq_mul, sub_eq_zero]
    constructor <;> intro h <;> linarith
  rw [hset]
  apply Measure.addHaar_submodule
  intro htop
  have h : (Pi.single b 1 : Fin (m + 1) → ℝ) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
  simp only [LinearMap.mem_ker, f, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.coe_proj,
    Function.eval, smul_eq_mul, Pi.single_apply, hab, ite_false, ite_true, mul_zero,
    mul_one, zero_sub, neg_eq_zero] at h
  exact hva.ne' h

theorem volume_ties (v : Fin (m + 1) → ℝ) : volume (ties v) = 0 := by
  unfold ties
  refine measure_iUnion_null fun a => measure_iUnion_null fun ha => measure_iUnion_null fun b =>
    measure_iUnion_null fun hb => ?_
  exact volume_tie (Finset.ne_of_mem_erase hb).symm (mem_supp.mp ha)

theorem orthant_diff_subset_ties {v : Fin (m + 1) → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hS : (supp v).Nonempty) :
    orthant (Fin (m + 1)) \ (⋃ a ∈ supp v, piece v a) ⊆ ties v := by
  rintro s ⟨hs, hsU⟩
  obtain ⟨a, haS, hmin⟩ := (supp v).exists_min_image (fun b => s b / v b) hS
  have hva : 0 < v a := mem_supp.mp haS
  have hsa : 0 < s a := hs a (Set.mem_univ a)
  have hnot : s ∉ piece v a := fun h => hsU (Set.mem_iUnion₂.mpr ⟨a, haS, h⟩)
  simp only [piece, Set.mem_ofPred_eq, not_and, not_forall, not_lt] at hnot
  obtain ⟨b, hba, hle⟩ := hnot hsa
  have hsb : 0 < s b := hs b (Set.mem_univ b)
  have hvb : 0 < v b := by
    rcases (hv b).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hle
      nlinarith [mul_pos hsb hva]
  have hbS : b ∈ supp v := mem_supp.mpr hvb
  have h := hmin b hbS
  rw [div_le_div_iff₀ hva hvb] at h
  have heq : s a * v b = s b * v a := le_antisymm h hle
  exact Set.mem_iUnion₂.mpr ⟨a, haS, Set.mem_iUnion₂.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hbS⟩, heq⟩⟩

theorem setIntegral_orthant_eq_sum_piece {v : Fin (m + 1) → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hS : (supp v).Nonempty) {F : (Fin (m + 1) → ℝ) → ℝ}
    (hF : IntegrableOn F (orthant (Fin (m + 1)))) :
    ∫ s in orthant (Fin (m + 1)), F s = ∑ a ∈ supp v, ∫ s in piece v a, F s := by
  have hsub : (⋃ a ∈ supp v, piece v a) ⊆ orthant (Fin (m + 1)) :=
    Set.iUnion₂_subset fun a ha => piece_subset_orthant hv (mem_supp.mp ha)
  have hae : orthant (Fin (m + 1)) =ᵐ[volume] ⋃ a ∈ supp v, piece v a := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · exact measure_mono_null (orthant_diff_subset_ties hv hS) (volume_ties v)
    · rw [Set.sdiff_eq_empty.mpr hsub]; exact measure_empty
  rw [setIntegral_congr_set hae]
  exact integral_biUnion_finset _ (fun a _ => measurableSet_piece v a)
    (fun a _ b _ hab => piece_disjoint v hab)
    (fun a ha => hF.mono_set (piece_subset_orthant hv (mem_supp.mp ha)))

/-! ### The integral over one piece -/

/-- `ℓ(ins_a(0, y)) = ∑_j L_{a.succAbove j} y_j`. -/
theorem sum_mul_insertNth_zero (L : Fin (m + 1) → ℝ) (a : Fin (m + 1)) (y : Fin m → ℝ) :
    ∑ i, L i * (Fin.insertNth a 0 y : Fin (m + 1) → ℝ) i = ∑ j, L (a.succAbove j) * y j := by
  rw [Fin.sum_univ_succAbove _ a]
  simp

theorem setIntegral_piece {L : Fin (m + 1) → ℝ} {Q : (Fin (m + 1) → ℝ) → ℝ} (hQ : AdmQ Q)
    {v : Fin (m + 1) → ℝ} (hQv : Q v = 0) {a : Fin (m + 1)} (hva : 0 < v a) {z : ℝ}
    (hc : 0 < z * ∑ i, L i * v i)
    (hint : IntegrableOn (fun s : Fin (m + 1) → ℝ => Real.exp (-(z * ∑ i, L i * s i) - Q s))
      (piece v a)) :
    ∫ s in piece v a, Real.exp (-(z * ∑ i, L i * s i) - Q s) =
      v a / (z * ∑ i, L i * v i) *
        gInt (fun j => L (a.succAbove j)) (fun y => Q (Fin.insertNth a 0 y)) z := by
  set F : (Fin (m + 1) → ℝ) → ℝ := fun s => Real.exp (-(z * ∑ i, L i * s i) - Q s) with hFdef
  set lv : ℝ := ∑ i, L i * v i with hlv
  set w : Fin m → ℝ := fun j => v (a.succAbove j) / v a with hw
  set Fa : (Fin m → ℝ) → ℝ := fun y =>
    Real.exp (-(z * ∑ j, L (a.succAbove j) * y j) - Q (Fin.insertNth a 0 y)) with hFa
  set g : ℝ → ℝ := fun r => Real.exp (-(z * lv / v a) * r) with hg
  have hdecomp : ∀ (r : ℝ) (y : Fin m → ℝ), (Fin.insertNth a r y : Fin (m + 1) → ℝ) =
      Fin.insertNth a 0 (y - r • w) + (r / v a) • v := by
    intro r y
    funext i
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
    · simp only [Fin.insertNth_apply_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add]
      field_simp
    · simp only [Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hw]
      field_simp
      ring
  have hlin : ∀ (x : Fin (m + 1) → ℝ) (c : ℝ), ∑ i, L i * (x + c • v) i =
      ∑ i, L i * x i + c * lv := by
    intro x c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hlv,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hF : ∀ (r : ℝ) (y : Fin m → ℝ), F (Fin.insertNth a r y) = g r * Fa (y - r • w) := by
    intro r y
    simp only [hFdef, hFa, hg]
    rw [hdecomp r y, hQ.ker v hQv, hlin, sum_mul_insertNth_zero, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hmem : ∀ (r : ℝ) (y : Fin m → ℝ), (Fin.insertNth a r y : Fin (m + 1) → ℝ) ∈ piece v a ↔
      (0 < r ∧ y - r • w ∈ orthant (Fin m)) := by
    intro r y
    have key : ∀ j, (r * v (a.succAbove j) < y j * v a ↔ 0 < (y - r • w) j) := by
      intro j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw, sub_pos, mul_div_assoc',
        div_lt_iff₀ hva]
    simp only [piece, Set.mem_ofPred_eq, Fin.insertNth_apply_same, orthant, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_Ioi]
    constructor
    · rintro ⟨hr, h⟩
      refine ⟨hr, fun j => (key j).mp ?_⟩
      have := h (a.succAbove j) (Fin.succAbove_ne a j)
      rwa [Fin.insertNth_apply_succAbove] at this
    · rintro ⟨hr, h⟩
      refine ⟨hr, fun b hb => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
      rw [Fin.insertNth_apply_succAbove]
      exact (key j).mpr (h j)
  have hpt : ∀ (r : ℝ) (y : Fin m → ℝ), (piece v a).indicator F (Fin.insertNth a r y) =
      (Ioi 0).indicator g r * (orthant (Fin m)).indicator Fa (y - r • w) := by
    intro r y
    by_cases h : (Fin.insertNth a r y : Fin (m + 1) → ℝ) ∈ piece v a
    · obtain ⟨hr, hy⟩ := (hmem r y).mp h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr),
        Set.indicator_of_mem hy, hF]
    · rw [Set.indicator_of_notMem h]
      by_cases hr : 0 < r
      · have hy : y - r • w ∉ orthant (Fin m) := fun hy => h ((hmem r y).mpr ⟨hr, hy⟩)
        rw [Set.indicator_of_notMem hy, mul_zero]
      · rw [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr), zero_mul]
  -- change of variables `s = ins_a(r, y)`
  have hφ := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) a)
  have hInt : Integrable ((piece v a).indicator F) (Measure.pi fun _ => volume) :=
    (integrable_indicator_iff (measurableSet_piece v a)).mpr hint
  have hInt2 : Integrable (fun p : ℝ × (Fin m → ℝ) => (piece v a).indicator F
      (Fin.insertNth a p.1 p.2)) ((volume : Measure ℝ).prod (Measure.pi fun _ => volume)) := by
    have := (hφ.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hInt
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply] at this
    exact this
  have step1 : ∫ s in piece v a, F s =
      ∫ p : ℝ × (Fin m → ℝ), (piece v a).indicator F (Fin.insertNth a p.1 p.2)
        ∂((volume : Measure ℝ).prod (Measure.pi fun _ => volume)) := by
    rw [← integral_indicator (measurableSet_piece v a)]
    have := hφ.symm.integral_comp' ((piece v a).indicator F)
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply] at this
    exact this.symm
  have hJa : ∫ y : Fin m → ℝ, (orthant (Fin m)).indicator Fa y =
      gInt (fun j => L (a.succAbove j)) (fun y => Q (Fin.insertNth a 0 y)) z := by
    rw [integral_indicator measurableSet_orthant]
    rfl
  have hr : ∫ r in Ioi (0 : ℝ), g r = v a / (z * lv) := by
    simp only [hg]
    have hneg : -(z * lv / v a) < 0 := by
      have : 0 < z * lv / v a := div_pos hc hva
      linarith
    rw [integral_exp_mul_Ioi hneg 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  rw [step1, integral_prod _ hInt2]
  simp_rw [hpt]
  simp_rw [integral_const_mul]
  have htr : ∀ r : ℝ, ∫ y : Fin m → ℝ, (orthant (Fin m)).indicator Fa (y - r • w)
      ∂(Measure.pi fun _ => volume) = ∫ y : Fin m → ℝ, (orthant (Fin m)).indicator Fa y := by
    intro r
    exact integral_sub_right_eq_self (μ := (volume : Measure (Fin m → ℝ)))
      (fun y => (orthant (Fin m)).indicator Fa y) (r • w)
  simp_rw [htr, hJa, integral_mul_const, integral_indicator measurableSet_Ioi, hr]

/-! ### The reduction formula and the induction -/

/-- **Integrating out a zero direction**: `J(z) = ∑_{a ∈ supp v} v_a/(z ℓ(v)) J_a(z)`. -/
theorem gInt_decomp {L : Fin (m + 1) → ℝ} (hL : ∀ i, 0 < L i) {Q : (Fin (m + 1) → ℝ) → ℝ}
    (hQ : AdmQ Q) {v : Fin (m + 1) → ℝ} (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0) (hQv : Q v = 0)
    {z : ℝ} (hz : 0 < z) :
    gInt L Q z = ∑ a ∈ supp v, v a / (z * ∑ i, L i * v i) *
      gInt (fun j => L (a.succAbove j)) (fun y => Q (Fin.insertNth a 0 y)) z := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have hvi₀ : 0 < v i₀ := lt_of_le_of_ne (hv i₀) (Ne.symm hi₀)
  have hS : (supp v).Nonempty := ⟨i₀, mem_supp.mpr hvi₀⟩
  have hlv : 0 < ∑ i, L i * v i :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hL i).le (hv i))
      ⟨i₀, Finset.mem_univ _, mul_pos (hL i₀) hvi₀⟩
  have hint := integrableOn_gIntegrand hL hQ hz
  unfold gInt
  rw [setIntegral_orthant_eq_sum_piece hv hS hint]
  refine Finset.sum_congr rfl fun a ha => ?_
  exact setIntegral_piece hQ hQv (mem_supp.mp ha) (mul_pos hz hlv)
    (hint.mono_set (piece_subset_orthant hv (mem_supp.mp ha)))

/-- The positive definite case: `z^k J(z)` is entire for every `k`. -/
theorem exists_entire_of_pd {ι : Type*} [Fintype ι] (L : ι → ℝ) {Q : (ι → ℝ) → ℝ}
    (hQ : AdmQ Q) {lam : ℝ} (hlam : 0 < lam)
    (hpd : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i) → lam * ‖s‖ ^ 2 ≤ Q s) (k : ℕ) :
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∀ z : ℝ, 0 < z → (z : ℂ) ^ k * (gInt L Q z : ℂ) = Φ z :=
  ⟨fun w => w ^ k * gIntC L Q w, (differentiable_id.pow k).mul (entire_of_pd L hQ hlam hpd),
    fun z _ => by simp only [gIntC_ofReal]⟩

/-- **Key lemma on `Fin m`.** -/
theorem exists_entire_gInt_fin (m : ℕ) : ∀ (L : Fin m → ℝ) (Q : (Fin m → ℝ) → ℝ),
    (∀ i, 0 < L i) → AdmQ Q →
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∀ z : ℝ, 0 < z → (z : ℂ) ^ m * (gInt L Q z : ℂ) = Φ z := by
  induction m with
  | zero =>
    intro L Q _ hQ
    rcases dichotomy hQ with ⟨v, -, hv0, -⟩ | ⟨lam, hlam, hpd⟩
    · exact absurd (Subsingleton.elim v 0) hv0
    · exact exists_entire_of_pd L hQ hlam hpd 0
  | succ m ih =>
    intro L Q hL hQ
    rcases dichotomy hQ with ⟨v, hv, hv0, hQv⟩ | ⟨lam, hlam, hpd⟩
    · choose Φ hΦ hΦeq using fun a : Fin (m + 1) =>
        ih (fun j => L (a.succAbove j)) (fun y => Q (Fin.insertNth a 0 y)) (fun j => hL _)
          (hQ.face a)
      set lv : ℝ := ∑ i, L i * v i with hlvdef
      have hlv : lv ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
          by_contra h; push Not at h; exact hv0 (funext h)
        have hvi₀ : 0 < v i₀ := lt_of_le_of_ne (hv i₀) (Ne.symm hi₀)
        exact (Finset.sum_pos' (fun i _ => mul_nonneg (hL i).le (hv i))
          ⟨i₀, Finset.mem_univ _, mul_pos (hL i₀) hvi₀⟩).ne'
      refine ⟨fun w => ∑ a ∈ supp v, ((v a / lv : ℝ) : ℂ) * Φ a w, ?_, fun z hz => ?_⟩
      · exact Differentiable.fun_sum fun a _ => (differentiable_const _).mul (hΦ a)
      · rw [gInt_decomp hL hQ hv hv0 hQv hz, ← hlvdef, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hΦeq a z hz]
        have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
        have hlv0 : (lv : ℂ) ≠ 0 := by exact_mod_cast hlv
        push_cast
        field_simp
        ring
    · exact exists_entire_of_pd L hQ hlam hpd (m + 1)

/-! ### Transport to an arbitrary finite index set -/

theorem gInt_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (L : ι → ℝ)
    (Q : (ι → ℝ) → ℝ) (z : ℝ) :
    gInt L Q z = gInt (fun k => L (e.symm k)) (fun t => Q (fun i => t (e i))) z := by
  unfold gInt
  rw [← integral_indicator measurableSet_orthant, ← integral_indicator measurableSet_orthant]
  have h := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e.symm
  rw [← h.integral_comp']
  congr 1
  funext t
  have happ : (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm) t = fun i => t (e i) := by
    funext i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  rw [happ]
  have hmem : (fun i => t (e i)) ∈ orthant ι ↔ t ∈ orthant κ := by
    simp only [orthant, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioi]
    constructor
    · intro h k; simpa using h (e.symm k)
    · intro h i; exact h (e i)
  by_cases ht : t ∈ orthant κ
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mpr ht)]
    rw [← e.sum_comp (fun k => L (e.symm k) * t k)]
    simp only [Equiv.symm_apply_apply]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h => ht (hmem.mp h))]

theorem AdmQ.comp_equiv {ι κ : Type*} {Q : (ι → ℝ) → ℝ} (hQ : AdmQ Q) (e : ι ≃ κ) :
    AdmQ (fun t : κ → ℝ => Q (fun i => t (e i))) where
  cont := hQ.cont.comp (by fun_prop)
  nonneg := fun _ => hQ.nonneg _
  smul := fun c s => hQ.smul c _
  ker := fun v hv x t => hQ.ker _ hv _ t

/-- **Key lemma**: for `L > 0` and admissible `Q`, `z^{|ι|} J(z)` agrees on `z > 0` with an
entire function. -/
theorem exists_entire_gInt {ι : Type*} [Fintype ι] {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    {Q : (ι → ℝ) → ℝ} (hQ : AdmQ Q) :
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∀ z : ℝ, 0 < z → (z : ℂ) ^ Fintype.card ι * (gInt L Q z : ℂ) = Φ z := by
  set e := Fintype.equivFin ι
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_entire_gInt_fin (Fintype.card ι) (fun k => L (e.symm k))
    (fun t => Q (fun i => t (e i))) (fun k => hL _) (hQ.comp_equiv e)
  refine ⟨Φ, hΦ, fun z hz => ?_⟩
  rw [gInt_equiv e L Q z]
  exact hΦeq z hz

end MellinAveraging.Audit

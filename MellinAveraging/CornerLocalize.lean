import Mathlib
import MellinAveraging.WhiteNoiseLimit.CornerInputs

/-!
# The hypothesis `hPre` of `corner_localize` from the corner's Taylor polynomial (§4.2)

`CornerPhase.corner_localize_window` needs, on the good positions `x` of a rank window
(`L = edgeRank x`), that the site polynomial `P_u = sitePolyAt k Lr D w_ref d x` in the reference
site values `refSite k Lr D θ_x` is the Taylor polynomial of `𝔷_L` up to a small error. This file
assembles that bound from `WhiteNoiseLimit.CornerInputs.cornerZ_sitePoly`:

1. **Multilinear Lipschitz bound** (`abs_sitePoly_sub_le`): for `|a_i|, |b_i| ≤ M`,
   `|P(a) - P(b)| ≤ (Σ_{j≤d} Σ_z |w_j(z)| j M^{j-1}) sup_i |a_i - b_i|` (`sitePolyLip`); and for
   two weight systems `|P_w(a) - P_{w'}(a)| ≤ Σ_j (Σ_z |w_j(z) - w'_j(z)|) M^j`
   (`abs_sitePoly_sub_weights_le`).
2. **Depth reindexing** (`sitePoly_nearPot_depth`): with the cut `J = L - D`, the rank-`L` site
   polynomial of the near-site potential is a site polynomial on the depths `0, …, D-1`
   (`siteOfDepth`: depth `dd` ↦ site `L - 1 - dd`) with the weights `depthWeights w D`, and
   `Σ_z |depthWeights w D j z| ≤ Σ_x |w_j(x)|` (`sum_abs_depthWeights_le`). The word weights of
   the corner are fixed as `cornerWeights β L` (a choice from `thermalZ_word_expansion`), and
   `cornerZ_sitePoly_weights` is `cornerZ_sitePoly` for this choice.
3. **Site values** (`nearPot_depth_eq_refSite`): on good cells of band `k`, the near value at depth
   `dd` is exactly `refSite k L D θ dd` with the phases `θ = edgePhase k (rankEdge L)`. Against the
   reference rank `Lr` (same phases): `abs_refSite_sub_le`, with the **proved** bounds
   `abs_refPref_sub_le` (`|Δc'| ≤ √2 dd |L - Lr|/((L-dd)(Lr-dd))`), `abs_refPos_sub_le`
   (`|Δŷ| ≤ (dd+1)/3 (min(L,Lr) - dd)^{-4/3} |L - Lr|`, mean value theorem), and their forms for
   `4D ≤ L`, `2|L - Lr| ≤ L`: `|Δc'| ≤ 24 D |L - Lr| L^{-2}`, `|Δŷ| ≤ 6 D |L - Lr| L^{-4/3}`,
   giving `|a^{(L)}_dd - a^{(Lr)}_dd| ≤ siteErr k Lr D L`.
4. **`hPre_of_corner`** (and the pointwise `hPre_of_corner_at`, the uniform
   `hPre_of_corner_unif`): `|P_u(x) - Re Σ_{j≤d} 𝔷_j| ≤ eLoc + crossErr`, where `eLoc` is the
   localization error of `cornerZ_sitePoly` with `J = L - D` and
   `crossErr = Σ_j δ_w(j) (3 Mband k)^j + sitePolyLip w_ref d (3 Mband k) · siteErr k Lr D L`.

## Named inputs (hypotheses, not proved here)
* `hgood`: the unit cells of all near sites `y_{L-dd}`, `dd < D`, are good for band `k`, and their
  band is `k` (this is the I3(b) lattice-pruning input relating goodness to `cornerBad`);
* `hw`: the cross-rank comparison of the word weights,
  `Σ_z |depthWeights (cornerWeights β L) D j z - w_ref j z| ≤ δ_w j` for `j ≤ d` (operator
  perturbation theory in `L` of `paperEdgeOp L` and the temperatures `τ_L(β_a)`).
The size conditions (`64 ≤ L`, `1 ≤ D`, `4D ≤ L`, `2|L - Lr| ≤ L`, `L - D ≤ J₁ ≤ L`) are elementary.
-/

open MeasureTheory

noncomputable section

namespace MellinAveraging.CornerLocalize

open MellinAveraging.CornerPhase MellinAveraging.EdgeOperator MellinAveraging.WhiteNoiseLimit
  MellinAveraging.WhiteNoiseLimit.CornerInputs

/-! ### 1. Multilinear Lipschitz bounds for site polynomials -/

/-- `|Π_r a_r - Π_r b_r| ≤ j M^{j-1} δ` for `|a_r|, |b_r| ≤ M`, `|a_r - b_r| ≤ δ`. -/
lemma abs_prod_fin_sub_le : ∀ (j : ℕ) {a b : Fin j → ℝ} {M δ : ℝ},
    (∀ r, |a r| ≤ M) → (∀ r, |b r| ≤ M) → (∀ r, |a r - b r| ≤ δ) →
    |∏ r, a r - ∏ r, b r| ≤ j * M ^ (j - 1) * δ
  | 0, a, b, M, δ, _, _, _ => by simp
  | j + 1, a, b, M, δ, ha, hb, hab => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hM : 0 ≤ M := (abs_nonneg _).trans (ha 0)
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hab 0)
    have ih := abs_prod_fin_sub_le j (a := fun r => a r.succ) (b := fun r => b r.succ)
      (fun r => ha r.succ) (fun r => hb r.succ) (fun r => hab r.succ)
    have hP : |∏ r : Fin j, a r.succ| ≤ M ^ j := by
      rw [Finset.abs_prod]
      calc ∏ r : Fin j, |a r.succ| ≤ ∏ _r : Fin j, M :=
            Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) (fun r _ => ha r.succ)
        _ = M ^ j := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e : a 0 * ∏ r : Fin j, a r.succ - b 0 * ∏ r : Fin j, b r.succ =
        (a 0 - b 0) * ∏ r : Fin j, a r.succ +
          b 0 * (∏ r : Fin j, a r.succ - ∏ r : Fin j, b r.succ) := by ring
    rw [e]
    have h1 : |(a 0 - b 0) * ∏ r : Fin j, a r.succ| ≤ δ * M ^ j := by
      rw [abs_mul]; exact mul_le_mul (hab 0) hP (abs_nonneg _) hδ
    have h2 : |b 0 * (∏ r : Fin j, a r.succ - ∏ r : Fin j, b r.succ)| ≤
        M * (j * M ^ (j - 1) * δ) := by
      rw [abs_mul]; exact mul_le_mul (hb 0) ih (abs_nonneg _) hM
    have h3 : M * (j * M ^ (j - 1) * δ) ≤ j * M ^ j * δ := by
      rcases j with _ | i
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        apply le_of_eq
        ring
    have h4 := abs_add_le ((a 0 - b 0) * ∏ r : Fin j, a r.succ)
      (b 0 * (∏ r : Fin j, a r.succ - ∏ r : Fin j, b r.succ))
    rw [Nat.add_sub_cancel]
    push_cast
    nlinarith

/-- The Lipschitz constant `Σ_{j≤d} Σ_z |w_j(z)| j M^{j-1}` of a site polynomial on `|a_i| ≤ M`. -/
def sitePolyLip {D : ℕ} (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) (M : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ∑ z : Fin j → Fin D, |w j z| * (j * M ^ (j - 1))

/-- **Multilinear Lipschitz bound**: if `|a_i|, |b_i| ≤ M` and `|a_i - b_i| ≤ δ`, then
`|P(a) - P(b)| ≤ (Σ_{j≤d} Σ_z |w_j(z)| j M^{j-1}) δ`. -/
theorem abs_sitePoly_sub_le {D : ℕ} (w : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ)
    {a b : Fin D → ℝ} {M δ : ℝ} (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M)
    (hab : ∀ i, |a i - b i| ≤ δ) :
    |sitePoly w d a - sitePoly w d b| ≤ sitePolyLip w d M * δ := by
  unfold sitePoly sitePolyLip
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [← mul_sub, abs_mul]
  calc |w j z| * |∏ r, a (z r) - ∏ r, b (z r)| ≤ |w j z| * (j * M ^ (j - 1) * δ) :=
        mul_le_mul_of_nonneg_left (abs_prod_fin_sub_le j (fun r => ha (z r))
          (fun r => hb (z r)) (fun r => hab (z r))) (abs_nonneg _)
    _ = |w j z| * (j * M ^ (j - 1)) * δ := by ring

/-- **Two weight systems**: `|P_w(a) - P_{w'}(a)| ≤ Σ_j (Σ_z |w_j(z) - w'_j(z)|) M^j` for
`|a_i| ≤ M`. -/
theorem abs_sitePoly_sub_weights_le {D : ℕ} (w w' : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ)
    {a : Fin D → ℝ} {M : ℝ} (ha : ∀ i, |a i| ≤ M) :
    |sitePoly w d a - sitePoly w' d a| ≤
      ∑ j ∈ Finset.range (d + 1), (∑ z : Fin j → Fin D, |w j z - w' j z|) * M ^ j := by
  unfold sitePoly
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [← sub_mul, abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ r, |a (z r)| ≤ ∏ _r : Fin j, M :=
        Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) (fun r _ => ha _)
    _ = M ^ j := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 2. Reindexing the rank-`L` corner by depth -/

/-- The site `L - 1 - dd` of depth `dd < D ≤ L`. -/
def siteOfDepth (L D : ℕ) (h : D ≤ L) (dd : Fin D) : Fin L :=
  ⟨L - 1 - dd, by have := dd.isLt; omega⟩

/-- The word weights on depths: `w^{(L)}_j(z) = w_j(L - 1 - z)` (and `0` if `D > L`). -/
def depthWeights {L : ℕ} (w : (j : ℕ) → (Fin j → Fin L) → ℝ) (D j : ℕ) (z : Fin j → Fin D) : ℝ :=
  if h : D ≤ L then w j (siteOfDepth L D h ∘ z) else 0

lemma siteOfDepth_injective {L D : ℕ} (h : D ≤ L) : Function.Injective (siteOfDepth L D h) := by
  intro a b hab
  have e := congrArg Fin.val hab
  simp only [siteOfDepth] at e
  have := a.isLt
  have := b.isLt
  ext
  omega

lemma comp_siteOfDepth_injective {L D : ℕ} (h : D ≤ L) (j : ℕ) :
    Function.Injective (fun z : Fin j → Fin D => siteOfDepth L D h ∘ z) :=
  fun _ _ hzz => funext fun r => siteOfDepth_injective h (congrFun hzz r)

/-- A sum over the words of `Fin L` that vanishes on words touching a site `< L - D` is a sum over
the words of depths. -/
lemma sum_words_depth {L D : ℕ} (h : D ≤ L) (j : ℕ) (f : (Fin j → Fin L) → ℝ)
    (hf : ∀ x : Fin j → Fin L, (∃ r, (x r : ℕ) < L - D) → f x = 0) :
    ∑ x : Fin j → Fin L, f x = ∑ z : Fin j → Fin D, f (siteOfDepth L D h ∘ z) := by
  classical
  have himg : ∑ x ∈ Finset.univ.image (fun z : Fin j → Fin D => siteOfDepth L D h ∘ z), f x =
      ∑ z : Fin j → Fin D, f (siteOfDepth L D h ∘ z) :=
    Finset.sum_image fun _ _ _ _ hzz => comp_siteOfDepth_injective h j hzz
  rw [← himg]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hf x ?_
  by_contra hne
  push Not at hne
  apply hx
  rw [Finset.mem_image]
  refine ⟨fun r => ⟨L - 1 - x r, by have := hne r; have := (x r).isLt; omega⟩,
    Finset.mem_univ _, ?_⟩
  funext r
  ext
  simp only [Function.comp, siteOfDepth]
  have := hne r
  have := (x r).isLt
  omega

/-- **Depth reindexing**: a site polynomial in a potential vanishing on the sites `< L - D` is the
site polynomial with the depth weights in the values at the depths. -/
theorem sitePoly_depth {L D : ℕ} (h : D ≤ L) (w : (j : ℕ) → (Fin j → Fin L) → ℝ) (d : ℕ)
    (U : Fin L → ℝ) (hU : ∀ i : Fin L, (i : ℕ) < L - D → U i = 0) :
    sitePoly w d U = sitePoly (depthWeights w D) d (fun dd => U (siteOfDepth L D h dd)) := by
  unfold sitePoly
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_words_depth h j (fun x => w j x * ∏ r, U (x r))]
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp only [depthWeights, dite_eq_left h, Function.comp]
  · rintro x ⟨r, hr⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (hU _ hr), mul_zero]

/-- The near-site polynomial of rank `L` with the cut `J = L - D`, reindexed by depth. -/
theorem sitePoly_nearPot_depth (C : ℝ) {L D : ℕ} (h : D ≤ L) (w : (j : ℕ) → (Fin j → Fin L) → ℝ)
    (d : ℕ) :
    sitePoly w d (nearPot C L (L - D)) =
      sitePoly (depthWeights w D) d (fun dd => nearPot C L (L - D) (siteOfDepth L D h dd)) :=
  sitePoly_depth h w d _ fun i hi => by simp [nearPot, hi]

/-- The depth weights are no larger than the weights: `Σ_z |w^{(L)}_j(z)| ≤ Σ_x |w_j(x)|`. -/
theorem sum_abs_depthWeights_le {L : ℕ} (w : (j : ℕ) → (Fin j → Fin L) → ℝ) (D j : ℕ) :
    ∑ z : Fin j → Fin D, |depthWeights w D j z| ≤ ∑ x : Fin j → Fin L, |w j x| := by
  classical
  by_cases h : D ≤ L
  · have himg : ∑ x ∈ Finset.univ.image (fun z : Fin j → Fin D => siteOfDepth L D h ∘ z),
        |w j x| = ∑ z : Fin j → Fin D, |w j (siteOfDepth L D h ∘ z)| :=
      Finset.sum_image fun _ _ _ _ hzz => comp_siteOfDepth_injective h j hzz
    simp only [depthWeights, dite_eq_left h]
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun x _ _ => abs_nonneg _
  · simp only [depthWeights, dite_eq_right h, abs_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun x _ => abs_nonneg _

/-- The word weights of the rank-`L` corner: a fixed choice of the weights of
`thermalZ_word_expansion` for `paperEdgeOp L` at the temperatures `τ_L(β_a)` (`0` in the degenerate
cases `L = 0` or a negative temperature). -/
def cornerWeights {n : ℕ} (β : Fin n → ℝ) (L : ℕ) : (j : ℕ) → (Fin j → Fin L) → ℝ := by
  classical
  exact if h : 0 < L ∧ ∀ a, 0 ≤ EdgeBounds.paperTau (β a) L then
    Classical.choose (thermalZ_word_expansion (paperEdgeOp L) (paperEdgeOp_offdiag L h.1)
      (fun a => EdgeBounds.paperTau (β a) L) h.2)
  else fun _ _ => 0

open Matrix NormedSpace in
/-- The defining properties of `cornerWeights`: the `ℓ¹` bound and the Taylor polynomials. -/
lemma cornerWeights_spec {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a) {L : ℕ} (hL : 0 < L) :
    (∀ j, ∑ x, |cornerWeights β L j x| ≤ (∑ a, EdgeBounds.paperTau (β a) L) ^ j / j.factorial *
        ∏ a, trace (exp ((-(EdgeBounds.paperTau (β a) L)) • paperEdgeOp L))) ∧
      ∀ (V : Fin L → ℝ) (m : ℕ), ∑ j ∈ Finset.range (m + 1), PrimeNoise.taylorCoeff
        (thermalZ (paperEdgeOp L) V (fun a => EdgeBounds.paperTau (β a) L)) j =
        ((sitePoly (cornerWeights β L) m V : ℝ) : ℂ) := by
  have h : 0 < L ∧ ∀ a, 0 ≤ EdgeBounds.paperTau (β a) L :=
    ⟨hL, fun a => paperTau_nonneg (hβ a) L⟩
  have hs := Classical.choose_spec (thermalZ_word_expansion (paperEdgeOp L)
    (paperEdgeOp_offdiag L h.1) (fun a => EdgeBounds.paperTau (β a) L) h.2)
  have e : cornerWeights β L = Classical.choose (thermalZ_word_expansion (paperEdgeOp L)
      (paperEdgeOp_offdiag L h.1) (fun a => EdgeBounds.paperTau (β a) L) h.2) := by
    unfold cornerWeights
    rw [dite_eq_left h]
  rw [e]
  exact ⟨hs.1, hs.2.2.2⟩

/-- **I2 + I3 for the corner with the weights `cornerWeights β L`** (`cornerZ_sitePoly` for this
choice of the word weights). -/
theorem cornerZ_sitePoly_weights {C : ℝ} (hC : -1 ≤ C) {L : ℕ} (hL : 64 ≤ L) {n : ℕ}
    (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a) (J J₁ : ℕ) (hJ : 1 ≤ J) (hJL : J < L) (hJJ : J ≤ J₁)
    (hJ₁ : J₁ ≤ L) (d : ℕ) :
    |sitePoly (cornerWeights β L) d (nearPot C L J) -
        (∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) k).re| ≤
      2 * n * ((L : ℝ) ^ (n - 1) * ∑ a, decBound L J J₁ (EdgeBounds.paperTau (β a) L)) *
        (1 + √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L * ∑ a, EdgeBounds.paperTau (β a) L) ^ d := by
  have hloc := cornerZ_localize hC hL β hβ J J₁ hJ hJL hJJ hJ₁ d
  rw [(cornerWeights_spec β hβ (by omega)).2 (nearPot C L J) d] at hloc
  rw [abs_sub_comm]
  calc |(∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) k).re -
        sitePoly (cornerWeights β L) d (nearPot C L J)|
      = |((∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) k) -
          ((sitePoly (cornerWeights β L) d (nearPot C L J) : ℝ) : ℂ)).re| := by
        rw [Complex.sub_re, Complex.ofReal_re]
    _ ≤ ‖(∑ k ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) k) -
          ((sitePoly (cornerWeights β L) d (nearPot C L J) : ℝ) : ℂ)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ _ := hloc

/-! ### 3. The site values on good cells and the reference site values -/

lemma cast_sub_one_sub {L dd : ℕ} (h : dd < L) : (((L - 1 - dd : ℕ) : ℝ) + 1) = (L : ℝ) - dd := by
  have e : L - 1 - dd + dd + 1 = L := by omega
  have e' : ((L - 1 - dd : ℕ) : ℝ) + dd + 1 = L := by exact_mod_cast e
  linarith

/-- **On good cells the near value at depth `dd` is the reference site value of rank `L`**: if the
cell of `y_{L-dd}` is good for its band and the band is `k`, then
`U_{L-1-dd} = √2 (L/(L-dd))^{1/6} V₀^{θ}(y_{L-dd} - y_{L+1}) = refSite k L D θ dd`,
`θ = edgePhase k (rankEdge L)`. -/
theorem nearPot_depth_eq_refSite (C : ℝ) {k L D : ℕ} (h : D ≤ L) (dd : Fin D)
    (hband : bandScale (CorrelatedDiag.ySite (L - 1 - dd)) = k)
    (hg : GoodCell (V0band k) (Bband C k) ⌊CorrelatedDiag.ySite (L - 1 - dd)⌋) :
    nearPot C L (L - D) (siteOfDepth L D h dd) =
      refSite k L D (edgePhase k (EdgeWindow.rankEdge L)) dd := by
  have hdd : (dd : ℕ) < L := lt_of_lt_of_le dd.isLt h
  have hj : L - D ≤ ((siteOfDepth L D h dd : Fin L) : ℕ) := by
    show L - D ≤ L - 1 - (dd : ℕ)
    have := dd.isLt
    omega
  have hy : ycoord ((((siteOfDepth L D h dd : Fin L) : ℕ) : ℝ) + 1) =
      CorrelatedDiag.ySite (L - 1 - dd) := rfl
  rw [nearPot_of_good C (L - D) _ hj (by rw [hy, hband]; exact hg) (EdgeWindow.rankEdge L),
    hy, hband]
  unfold refSite refPref refPos
  rw [show (((siteOfDepth L D h dd : Fin L) : ℕ) : ℝ) + 1 = (L : ℝ) - ((dd : ℕ) : ℝ) from
    cast_sub_one_sub hdd]

/-- `|V₀^θ(y)| ≤ Mband k`. -/
lemma abs_primeNoise_le_Mband (k : ℕ) (θ : PrimeNoise.primeWindow k → ℝ) (y : ℝ) :
    |primeNoise k θ y| ≤ Mband k := by
  refine (abs_primeNoise_le k θ y).trans (le_of_eq ?_)
  unfold Mband
  rw [← Finset.sum_coe_sort (PrimeNoise.primeWindow k)]
  exact Finset.sum_congr rfl fun p _ => abs_of_nonneg (Real.sqrt_nonneg _)

/-- `V₀^θ` is `Λband k`-Lipschitz. -/
lemma abs_primeNoise_sub_le (k : ℕ) (θ : PrimeNoise.primeWindow k → ℝ) (y y' : ℝ) :
    |primeNoise k θ y - primeNoise k θ y'| ≤ Λband k * |y - y'| := by
  have hamp : ∀ p : ℕ, 0 ≤ PrimeNoise.amp (2 ^ k) p := fun p => Real.sqrt_nonneg _
  unfold primeNoise Λband
  rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort (PrimeNoise.primeWindow k), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hamp _)]
  calc PrimeNoise.amp (2 ^ k) p *
        |Real.cos (PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * y + θ p) -
          Real.cos (PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * y' + θ p)|
      ≤ PrimeNoise.amp (2 ^ k) p *
          |PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * y + θ p -
            (PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * y' + θ p)| :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (hamp _)
    _ = PrimeNoise.amp (2 ^ k) p * |PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p| *
          |y - y'| := by
        rw [show PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * y + θ p -
            (PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * y' + θ p) =
            PrimeNoise.omega (2 ^ k) (2 ^ ((8 * k) ^ 2)) p * (y - y') by ring, abs_mul, mul_assoc]

/-- **Same phases, different position and prefactor**:
`|a^{(L)}_dd - a^{(Lr)}_dd| ≤ |Δc'| Mband k + |c'^{(Lr)}| Λband k |Δŷ|`. -/
theorem abs_refSite_sub_le (k L Lr D : ℕ) (θ : PrimeNoise.primeWindow k → ℝ) (dd : Fin D) :
    |refSite k L D θ dd - refSite k Lr D θ dd| ≤
      |refPref L dd - refPref Lr dd| * Mband k +
        |refPref Lr dd| * (Λband k * |refPos L dd - refPos Lr dd|) := by
  unfold refSite
  have e : refPref L dd * primeNoise k θ (refPos L dd) -
      refPref Lr dd * primeNoise k θ (refPos Lr dd) =
      (refPref L dd - refPref Lr dd) * primeNoise k θ (refPos L dd) +
        refPref Lr dd * (primeNoise k θ (refPos L dd) - primeNoise k θ (refPos Lr dd)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul_of_nonneg_left (abs_primeNoise_le_Mband _ _ _) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left (abs_primeNoise_sub_le _ _ _ _) (abs_nonneg _)

/-! #### The prefactor -/

/-- `|X^{1/6} - Y^{1/6}| ≤ |X - Y|` for `X, Y ≥ 1`. -/
lemma abs_rpow_sixth_sub_le {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    |X ^ ((1 : ℝ) / 6) - Y ^ ((1 : ℝ) / 6)| ≤ |X - Y| := by
  wlog hXY : Y ≤ X generalizing X Y
  · rw [abs_sub_comm, abs_sub_comm X]; exact this hY hX (le_of_not_ge hXY)
  have hv1 : 1 ≤ Y ^ ((1 : ℝ) / 6) := Real.one_le_rpow hY (by norm_num)
  have hvu : Y ^ ((1 : ℝ) / 6) ≤ X ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (by linarith) hXY (by norm_num)
  have hX6 : (X ^ ((1 : ℝ) / 6)) ^ 6 = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hY6 : (Y ^ ((1 : ℝ) / 6)) ^ 6 = Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  generalize X ^ ((1 : ℝ) / 6) = u at hvu hX6 ⊢
  generalize Y ^ ((1 : ℝ) / 6) = v at hv1 hvu hY6 ⊢
  subst hX6 hY6
  have hv0 : 0 ≤ v := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hS : 1 ≤ u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3 + u * v ^ 4 + v ^ 5 := by
    have : 1 ≤ v ^ 5 := one_le_pow₀ hv1
    have : 0 ≤ u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3 + u * v ^ 4 := by positivity
    linarith
  have key : u ^ 6 - v ^ 6 =
      (u - v) * (u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3 + u * v ^ 4 + v ^ 5) := by ring
  have h6 : v ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ hv0 hvu 6
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), key]
  nlinarith [mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hvu)]

/-- **The prefactors of two ranks**: `|c'^{(L)}_dd - c'^{(Lr)}_dd| ≤
√2 dd |L - Lr| / ((L - dd)(Lr - dd))` for `dd < L, Lr`. -/
theorem abs_refPref_sub_le {L Lr dd : ℕ} (hL : dd < L) (hLr : dd < Lr) :
    |refPref L dd - refPref Lr dd| ≤
      √2 * ((dd : ℝ) * |(L : ℝ) - Lr| / (((L : ℝ) - dd) * ((Lr : ℝ) - dd))) := by
  have h1 : (dd : ℝ) < L := by exact_mod_cast hL
  have h2 : (dd : ℝ) < Lr := by exact_mod_cast hLr
  have hL0 : (0 : ℝ) < (L : ℝ) - dd := by linarith
  have hLr0 : (0 : ℝ) < (Lr : ℝ) - dd := by linarith
  have hd0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have hX : 1 ≤ (L : ℝ) / ((L : ℝ) - dd) := by rw [le_div_iff₀ hL0]; linarith
  have hY : 1 ≤ (Lr : ℝ) / ((Lr : ℝ) - dd) := by rw [le_div_iff₀ hLr0]; linarith
  unfold refPref
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  refine mul_le_mul_of_nonneg_left ((abs_rpow_sixth_sub_le hX hY).trans (le_of_eq ?_))
    (Real.sqrt_nonneg 2)
  rw [div_sub_div _ _ hL0.ne' hLr0.ne', abs_div, abs_of_pos (mul_pos hL0 hLr0),
    show (L : ℝ) * ((Lr : ℝ) - dd) - ((L : ℝ) - dd) * Lr = dd * ((Lr : ℝ) - L) by ring,
    abs_mul, abs_of_nonneg hd0, abs_sub_comm (Lr : ℝ)]

/-- `0 ≤ c'^{(Lr)}_dd ≤ 3` for `2 dd < Lr`. -/
lemma refPref_le_three {Lr dd : ℕ} (h : 2 * dd < Lr) : 0 ≤ refPref Lr dd ∧ refPref Lr dd ≤ 3 := by
  have h' : 2 * (dd : ℝ) < Lr := by exact_mod_cast h
  have hd0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have hLr0 : (0 : ℝ) < (Lr : ℝ) - dd := by linarith
  have hX1 : 1 ≤ (Lr : ℝ) / ((Lr : ℝ) - dd) := by rw [le_div_iff₀ hLr0]; linarith
  have hX2 : (Lr : ℝ) / ((Lr : ℝ) - dd) ≤ 2 := by rw [div_le_iff₀ hLr0]; linarith
  have hr : ((Lr : ℝ) / ((Lr : ℝ) - dd)) ^ ((1 : ℝ) / 6) ≤ 2 := by
    calc ((Lr : ℝ) / ((Lr : ℝ) - dd)) ^ ((1 : ℝ) / 6)
        ≤ ((Lr : ℝ) / ((Lr : ℝ) - dd)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ ≤ 2 := by rw [Real.rpow_one]; exact hX2
  have hr0 : 0 ≤ ((Lr : ℝ) / ((Lr : ℝ) - dd)) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by linarith) _
  have hs : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  unfold refPref
  refine ⟨mul_nonneg (Real.sqrt_nonneg 2) hr0, ?_⟩
  calc √2 * ((Lr : ℝ) / ((Lr : ℝ) - dd)) ^ ((1 : ℝ) / 6) ≤ 3 / 2 * 2 :=
        mul_le_mul hs hr hr0 (by norm_num)
    _ = 3 := by norm_num

/-! #### The position (mean value theorem) -/

/-- `0 ≤ a^{-1/3} - b^{-1/3} ≤ (b - a)/3 · a^{-4/3}` for `0 < a ≤ b`. -/
lemma rpow_neg_third_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ a ^ (-(1 : ℝ) / 3) - b ^ (-(1 : ℝ) / 3) ∧
      a ^ (-(1 : ℝ) / 3) - b ^ (-(1 : ℝ) / 3) ≤ (b - a) / 3 * a ^ (-(4 : ℝ) / 3) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have e1 : ∀ x : ℝ, 0 < x → x ^ (-(1 : ℝ) / 3) = (x ^ ((1 : ℝ) / 3))⁻¹ := fun x hx => by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hx.le]
  have e4 : a ^ (-(4 : ℝ) / 3) = ((a ^ ((1 : ℝ) / 3)) ^ 4)⁻¹ := by
    rw [show -(4 : ℝ) / 3 = -((1 : ℝ) / 3 * ((4 : ℕ) : ℝ)) by norm_num, Real.rpow_neg ha.le,
      Real.rpow_mul ha.le, Real.rpow_natCast]
  have e3 : ∀ x : ℝ, 0 < x → (x ^ ((1 : ℝ) / 3)) ^ 3 = x := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hu : 0 < a ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ha _
  have huv : a ^ ((1 : ℝ) / 3) ≤ b ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow ha.le hab (by norm_num)
  have ha3 := e3 a ha
  have hb3 := e3 b hb
  rw [e1 a ha, e1 b hb, e4]
  generalize a ^ ((1 : ℝ) / 3) = u at hu huv ha3 ⊢
  generalize b ^ ((1 : ℝ) / 3) = v at huv hb3 ⊢
  subst ha3 hb3
  have hv : 0 < v := lt_of_lt_of_le hu huv
  refine ⟨sub_nonneg.mpr ((inv_le_inv₀ hv hu).mpr huv), ?_⟩
  rw [inv_sub_inv hu.ne' hv.ne', show (v ^ 3 - u ^ 3) / 3 * (u ^ 4)⁻¹ = (v ^ 3 - u ^ 3) / (3 * u ^ 4)
    by ring, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : u ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hu.le huv 3
  have h2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu.le huv 2
  have h3 : u * u ^ 2 ≤ u * v ^ 2 := mul_le_mul_of_nonneg_left h2 hu.le
  have h4 : u ^ 2 * u ≤ u ^ 2 * v := mul_le_mul_of_nonneg_left huv (by positivity)
  have hq : 0 ≤ v ^ 3 + u * v ^ 2 + u ^ 2 * v - 3 * u ^ 3 := by nlinarith
  have key : (v ^ 3 - u ^ 3) * (u * v) - (v - u) * (3 * u ^ 4) =
      (v - u) * u * (v ^ 3 + u * v ^ 2 + u ^ 2 * v - 3 * u ^ 3) := by ring
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr huv) hu.le) hq]

/-- The derivative of `g(t) = (3/2)((t - c)^{2/3} - (t + 1)^{2/3})`. -/
lemma hasDerivAt_posFun {c t : ℝ} (hc : 0 ≤ c) (hct : c < t) :
    HasDerivAt (fun s : ℝ => 3 / 2 * ((s - c) ^ ((2 : ℝ) / 3) - (s + 1) ^ ((2 : ℝ) / 3)))
      ((t - c) ^ (-(1 : ℝ) / 3) - (t + 1) ^ (-(1 : ℝ) / 3)) t := by
  have h1 := ((hasDerivAt_id' t).sub_const c).rpow_const (p := (2 : ℝ) / 3)
    (Or.inl (sub_ne_zero.mpr (ne_of_gt hct)))
  have h2 := ((hasDerivAt_id' t).add_const 1).rpow_const (p := (2 : ℝ) / 3)
    (Or.inl (by linarith : t + 1 ≠ 0).symm.symm)
  have h3 := (h1.sub h2).const_mul (3 / 2 : ℝ)
  convert h3 using 1
  rw [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num]
  ring

/-- **Mean value bound**: for `m > c ≥ 0` and `x, y ≥ m`,
`|g(x) - g(y)| ≤ (c+1)/3 · (m - c)^{-4/3} |x - y|`. -/
lemma abs_posFun_sub_le {c m x y : ℝ} (hc : 0 ≤ c) (hcm : c < m) (hx : m ≤ x) (hy : m ≤ y) :
    |3 / 2 * ((x - c) ^ ((2 : ℝ) / 3) - (x + 1) ^ ((2 : ℝ) / 3)) -
        3 / 2 * ((y - c) ^ ((2 : ℝ) / 3) - (y + 1) ^ ((2 : ℝ) / 3))| ≤
      (c + 1) / 3 * (m - c) ^ (-(4 : ℝ) / 3) * |x - y| := by
  have hder : ∀ t ∈ Set.Ici m, HasDerivWithinAt
      (fun s : ℝ => 3 / 2 * ((s - c) ^ ((2 : ℝ) / 3) - (s + 1) ^ ((2 : ℝ) / 3)))
      ((t - c) ^ (-(1 : ℝ) / 3) - (t + 1) ^ (-(1 : ℝ) / 3)) (Set.Ici m) t :=
    fun t ht => (hasDerivAt_posFun hc (lt_of_lt_of_le hcm ht)).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ici m, ‖(t - c) ^ (-(1 : ℝ) / 3) - (t + 1) ^ (-(1 : ℝ) / 3)‖ ≤
      (c + 1) / 3 * (m - c) ^ (-(4 : ℝ) / 3) := by
    intro t ht
    have ht' : m ≤ t := ht
    have htc : 0 < t - c := by linarith
    obtain ⟨h0, h1⟩ := rpow_neg_third_sub_le htc (by linarith : t - c ≤ t + 1)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    refine h1.trans ?_
    rw [show t + 1 - (t - c) = c + 1 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Ici m)
    (show y ∈ Set.Ici m from hy) (show x ∈ Set.Ici m from hx)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at this

lemma refPos_eq {L dd : ℕ} (h : dd < L) :
    refPos L dd = 3 / 2 * (((L : ℝ) - dd) ^ ((2 : ℝ) / 3) - ((L : ℝ) + 1) ^ ((2 : ℝ) / 3)) := by
  unfold refPos CorrelatedDiag.ySite EdgeWindow.rankEdge
  rw [cast_sub_one_sub h]
  ring

/-- **The positions of two ranks**: `|ŷ^{(L)}_dd - ŷ^{(Lr)}_dd| ≤
(dd+1)/3 · (min(L, Lr) - dd)^{-4/3} |L - Lr|` for `dd < L, Lr`. -/
theorem abs_refPos_sub_le {L Lr dd : ℕ} (hL : dd < L) (hLr : dd < Lr) :
    |refPos L dd - refPos Lr dd| ≤
      ((dd : ℝ) + 1) / 3 * (min (L : ℝ) Lr - dd) ^ (-(4 : ℝ) / 3) * |(L : ℝ) - Lr| := by
  rw [refPos_eq hL, refPos_eq hLr]
  have h1 : (dd : ℝ) < L := by exact_mod_cast hL
  have h2 : (dd : ℝ) < Lr := by exact_mod_cast hLr
  exact abs_posFun_sub_le (Nat.cast_nonneg _) (lt_min h1 h2) (min_le_left _ _) (min_le_right _ _)

/-! #### The bounds in powers of `L` -/

/-- `(1/4)^{-4/3} ≤ 16`. -/
lemma quarter_rpow_le : ((1 : ℝ) / 4) ^ (-(4 : ℝ) / 3) ≤ 16 := by
  rw [one_div, Real.inv_rpow (by norm_num), show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring,
    Real.rpow_neg (by norm_num), inv_inv]
  calc (4 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 16 := by rw [Real.rpow_two]; norm_num

/-- The elementary consequences of `dd < D`, `4D ≤ L`, `2|L - Lr| ≤ L`. -/
lemma depth_bounds {L Lr D dd : ℕ} (hdd : dd < D) (hD : 4 * (D : ℝ) ≤ L)
    (hLr : 2 * |(L : ℝ) - Lr| ≤ L) :
    (L : ℝ) / 4 ≤ (L : ℝ) - dd ∧ (L : ℝ) / 4 ≤ (Lr : ℝ) - dd ∧
      (L : ℝ) / 4 ≤ min (L : ℝ) Lr - dd ∧ 0 < (L : ℝ) ∧ (dd : ℝ) + 1 ≤ D ∧
      dd < L ∧ dd < Lr ∧ 2 * dd < L ∧ 2 * dd < Lr := by
  have hdd' : (dd : ℝ) + 1 ≤ D := by exact_mod_cast hdd
  have hd0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have hab := abs_le.mp (show |(L : ℝ) - Lr| ≤ L / 2 by linarith)
  have hLpos : (0 : ℝ) < L := by linarith
  have h1 : (L : ℝ) / 4 ≤ (L : ℝ) - dd := by linarith
  have h2 : (L : ℝ) / 4 ≤ (Lr : ℝ) - dd := by linarith [hab.1, hab.2]
  refine ⟨h1, h2, ?_, hLpos, hdd', ?_, ?_, ?_, ?_⟩
  · have : (L : ℝ) / 4 + dd ≤ min (L : ℝ) Lr := le_min (by linarith) (by linarith)
    linarith
  · exact_mod_cast (show (dd : ℝ) < L by linarith)
  · exact_mod_cast (show (dd : ℝ) < Lr by linarith)
  · exact_mod_cast (show 2 * (dd : ℝ) < L by linarith)
  · exact_mod_cast (show 2 * (dd : ℝ) < Lr by linarith)

/-- **Prefactor**: `|c'^{(L)}_dd - c'^{(Lr)}_dd| ≤ 24 D |L - Lr| / L²` (`dd < D`, `4D ≤ L`,
`2|L - Lr| ≤ L`). -/
theorem abs_refPref_sub_le_pow {L Lr D dd : ℕ} (hdd : dd < D) (hD : 4 * (D : ℝ) ≤ L)
    (hLr : 2 * |(L : ℝ) - Lr| ≤ L) :
    |refPref L dd - refPref Lr dd| ≤ 24 * D * |(L : ℝ) - Lr| / (L : ℝ) ^ 2 := by
  obtain ⟨h1, h2, -, hLpos, hdD, hL, hLr', -, -⟩ := depth_bounds hdd hD hLr
  refine (abs_refPref_sub_le hL hLr').trans ?_
  have hd0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have hX : 0 ≤ |(L : ℝ) - Lr| := abs_nonneg _
  have hP0 : 0 < ((L : ℝ) - dd) * ((Lr : ℝ) - dd) := mul_pos (by linarith) (by linarith)
  have hden : (L : ℝ) ^ 2 / 16 ≤ ((L : ℝ) - dd) * ((Lr : ℝ) - dd) := by
    have := mul_le_mul h1 h2 (by linarith) (by linarith)
    calc (L : ℝ) ^ 2 / 16 = (L : ℝ) / 4 * ((L : ℝ) / 4) := by ring
      _ ≤ _ := this
  have hfrac : (dd : ℝ) * |(L : ℝ) - Lr| / (((L : ℝ) - dd) * ((Lr : ℝ) - dd)) ≤
      D * |(L : ℝ) - Lr| / ((L : ℝ) ^ 2 / 16) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hX) (by positivity) hden
  have hs : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have e : (D : ℝ) * |(L : ℝ) - Lr| / ((L : ℝ) ^ 2 / 16) =
      16 * (D * |(L : ℝ) - Lr| / (L : ℝ) ^ 2) := by
    rw [div_div_eq_mul_div]; ring
  calc √2 * ((dd : ℝ) * |(L : ℝ) - Lr| / (((L : ℝ) - dd) * ((Lr : ℝ) - dd)))
      ≤ 3 / 2 * (16 * (D * |(L : ℝ) - Lr| / (L : ℝ) ^ 2)) := by
        rw [← e]
        exact mul_le_mul hs hfrac (div_nonneg (mul_nonneg hd0 hX) hP0.le) (by norm_num)
    _ = 24 * D * |(L : ℝ) - Lr| / (L : ℝ) ^ 2 := by ring

/-- **Position**: `|ŷ^{(L)}_dd - ŷ^{(Lr)}_dd| ≤ 6 D |L - Lr| L^{-4/3}` (`dd < D`, `4D ≤ L`,
`2|L - Lr| ≤ L`). -/
theorem abs_refPos_sub_le_pow {L Lr D dd : ℕ} (hdd : dd < D) (hD : 4 * (D : ℝ) ≤ L)
    (hLr : 2 * |(L : ℝ) - Lr| ≤ L) :
    |refPos L dd - refPos Lr dd| ≤ 6 * D * |(L : ℝ) - Lr| * (L : ℝ) ^ (-(4 : ℝ) / 3) := by
  obtain ⟨-, -, h3, hLpos, hdD, hL, hLr', -, -⟩ := depth_bounds hdd hD hLr
  refine (abs_refPos_sub_le hL hLr').trans ?_
  have hX : 0 ≤ |(L : ℝ) - Lr| := abs_nonneg _
  have hP : (min (L : ℝ) Lr - dd) ^ (-(4 : ℝ) / 3) ≤ 16 * (L : ℝ) ^ (-(4 : ℝ) / 3) := by
    calc (min (L : ℝ) Lr - dd) ^ (-(4 : ℝ) / 3) ≤ ((L : ℝ) / 4) ^ (-(4 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) h3 (by norm_num)
      _ = (L : ℝ) ^ (-(4 : ℝ) / 3) * ((1 : ℝ) / 4) ^ (-(4 : ℝ) / 3) := by
          rw [show (L : ℝ) / 4 = (L : ℝ) * (1 / 4) by ring,
            Real.mul_rpow hLpos.le (by norm_num)]
      _ ≤ (L : ℝ) ^ (-(4 : ℝ) / 3) * 16 :=
          mul_le_mul_of_nonneg_left quarter_rpow_le (Real.rpow_nonneg hLpos.le _)
      _ = 16 * (L : ℝ) ^ (-(4 : ℝ) / 3) := by ring
  have hP0 : 0 ≤ (min (L : ℝ) Lr - dd) ^ (-(4 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  have hQ : 0 ≤ (D : ℝ) * |(L : ℝ) - Lr| * (L : ℝ) ^ (-(4 : ℝ) / 3) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hX) (Real.rpow_nonneg hLpos.le _)
  calc ((dd : ℝ) + 1) / 3 * (min (L : ℝ) Lr - dd) ^ (-(4 : ℝ) / 3) * |(L : ℝ) - Lr|
      ≤ (D : ℝ) / 3 * (16 * (L : ℝ) ^ (-(4 : ℝ) / 3)) * |(L : ℝ) - Lr| :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hP hP0 (by positivity)) hX
    _ = 16 / 3 * ((D : ℝ) * |(L : ℝ) - Lr| * (L : ℝ) ^ (-(4 : ℝ) / 3)) := by ring
    _ ≤ 6 * ((D : ℝ) * |(L : ℝ) - Lr| * (L : ℝ) ^ (-(4 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hQ
    _ = 6 * D * |(L : ℝ) - Lr| * (L : ℝ) ^ (-(4 : ℝ) / 3) := by ring

/-- The site-value error of the ranks `L` and `Lr`:
`D |L - Lr| (24 Mband k / L² + 18 Λband k L^{-4/3})`. -/
def siteErr (k Lr D L : ℕ) : ℝ :=
  D * |(L : ℝ) - Lr| * (24 * Mband k / (L : ℝ) ^ 2 + 18 * Λband k * (L : ℝ) ^ (-(4 : ℝ) / 3))

/-- **Site values of two ranks at the same phases**: `|a^{(L)}_dd - a^{(Lr)}_dd| ≤ siteErr`. -/
theorem abs_refSite_sub_le_siteErr {k L Lr D : ℕ} (hD : 4 * (D : ℝ) ≤ L)
    (hLr : 2 * |(L : ℝ) - Lr| ≤ L) (θ : PrimeNoise.primeWindow k → ℝ) (dd : Fin D) :
    |refSite k L D θ dd - refSite k Lr D θ dd| ≤ siteErr k Lr D L := by
  obtain ⟨-, -, -, -, -, -, -, -, hLr2⟩ := depth_bounds dd.isLt hD hLr
  have hpref := abs_refPref_sub_le_pow dd.isLt hD hLr
  have hpos := abs_refPos_sub_le_pow dd.isLt hD hLr
  obtain ⟨hp0, hp3⟩ := refPref_le_three hLr2
  have hM0 := Mband_nonneg k
  have hΛ0 := Λband_nonneg k
  refine (abs_refSite_sub_le k L Lr D θ dd).trans ?_
  rw [abs_of_nonneg hp0]
  have t1 := mul_le_mul_of_nonneg_right hpref hM0
  have t2 : refPref Lr dd * (Λband k * |refPos L dd - refPos Lr dd|) ≤
      3 * (Λband k * (6 * D * |(L : ℝ) - Lr| * (L : ℝ) ^ (-(4 : ℝ) / 3))) :=
    mul_le_mul hp3 (mul_le_mul_of_nonneg_left hpos hΛ0) (mul_nonneg hΛ0 (abs_nonneg _))
      (by norm_num)
  have e : (D : ℝ) * |(L : ℝ) - Lr| *
      (24 * Mband k / (L : ℝ) ^ 2 + 18 * Λband k * (L : ℝ) ^ (-(4 : ℝ) / 3)) =
      24 * D * |(L : ℝ) - Lr| / (L : ℝ) ^ 2 * Mband k +
        3 * (Λband k * (6 * D * |(L : ℝ) - Lr| * (L : ℝ) ^ (-(4 : ℝ) / 3))) := by ring
  unfold siteErr
  rw [e]
  linarith

/-! ### 4. The discharge of `hPre` -/

/-- The localization error of `cornerZ_sitePoly` with the cut `J = L - D`. -/
def eLoc {n : ℕ} (β : Fin n → ℝ) (D J₁ d L : ℕ) : ℝ :=
  2 * n * ((L : ℝ) ^ (n - 1) * ∑ a, decBound L (L - D) J₁ (EdgeBounds.paperTau (β a) L)) *
    (1 + √2 * (L : ℝ) ^ ((1 : ℝ) / 6) * Mmax L * ∑ a, EdgeBounds.paperTau (β a) L) ^ d

/-- The cross-rank error: the word weights (`Σ_j δ_w(j) M^j`) and the site values
(`sitePolyLip w_ref d M · siteErr`), `M = 3 Mband k`. -/
def crossErr (k Lr D d : ℕ) (wref : (j : ℕ) → (Fin j → Fin D) → ℝ) (δw : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), δw j * (3 * Mband k) ^ j +
    sitePolyLip wref d (3 * Mband k) * siteErr k Lr D L

/-- **`hPre` at one rank**: for the rank `L` (`64 ≤ L`, `1 ≤ D`, `4D ≤ L`, `2|L - Lr| ≤ L`, cut
`J = L - D ≤ J₁ ≤ L`), if the near cells are good for band `k` (`hgood`) and the depth weights of
the corner are `δ_w`-close to `w_ref` (`hw`), then the reference site polynomial at the phases of
the rank edge is the real part of the Taylor polynomial of `𝔷_L` up to `eLoc + crossErr`. -/
theorem hPre_of_corner_at {C : ℝ} (hC : -1 ≤ C) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a)
    {k Lr D : ℕ} (wref : (j : ℕ) → (Fin j → Fin D) → ℝ) (d J₁ : ℕ) {L : ℕ}
    (hL : 64 ≤ L) (hD0 : 1 ≤ D) (hD : 4 * (D : ℝ) ≤ L) (hLr : 2 * |(L : ℝ) - Lr| ≤ L)
    (hJ₁ : L - D ≤ J₁) (hJ₁L : J₁ ≤ L)
    (hgood : ∀ dd : Fin D, bandScale (CorrelatedDiag.ySite (L - 1 - dd)) = k ∧
      GoodCell (V0band k) (Bband C k) ⌊CorrelatedDiag.ySite (L - 1 - dd)⌋)
    {δw : ℕ → ℝ}
    (hw : ∀ j ≤ d, ∑ z : Fin j → Fin D,
      |depthWeights (cornerWeights β L) D j z - wref j z| ≤ δw j) :
    |sitePoly wref d (refSite k Lr D (edgePhase k (EdgeWindow.rankEdge L))) -
        (∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) j).re| ≤
      eLoc β D J₁ d L + crossErr k Lr D d wref δw L := by
  have h4 : 4 * D ≤ L := by exact_mod_cast hD
  have hDL : D ≤ L := by omega
  set θ := edgePhase k (EdgeWindow.rankEdge L)
  -- (I2)+(I3): the Taylor polynomial is the near-site polynomial
  have h1 := cornerZ_sitePoly_weights hC hL β hβ (L - D) J₁ (by omega) (by omega) hJ₁ hJ₁L d
  -- reindexing by depth, and the near values on good cells
  rw [sitePoly_nearPot_depth C hDL] at h1
  have h3 : (fun dd => nearPot C L (L - D) (siteOfDepth L D hDL dd)) = refSite k L D θ :=
    funext fun dd => nearPot_depth_eq_refSite C hDL dd (hgood dd).1 (hgood dd).2
  rw [h3] at h1
  -- the site values are bounded by `3 Mband k`
  have hM0 : 0 ≤ 3 * Mband k := by have := Mband_nonneg k; linarith
  have hsite : ∀ {L' : ℕ}, (∀ dd : Fin D, 2 * (dd : ℕ) < L') →
      ∀ dd : Fin D, |refSite k L' D θ dd| ≤ 3 * Mband k := by
    intro L' hL' dd
    obtain ⟨hp0, hp3⟩ := refPref_le_three (hL' dd)
    unfold refSite
    rw [abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul hp3 (abs_primeNoise_le_Mband k θ _) (abs_nonneg _) (by norm_num)
  have haL := hsite fun dd => (depth_bounds dd.isLt hD hLr).2.2.2.2.2.2.2.1
  have haR := hsite fun dd => (depth_bounds dd.isLt hD hLr).2.2.2.2.2.2.2.2
  -- the site values of the ranks `Lr` and `L`
  have hδ : ∀ dd : Fin D, |refSite k Lr D θ dd - refSite k L D θ dd| ≤ siteErr k Lr D L :=
    fun dd => by rw [abs_sub_comm]; exact abs_refSite_sub_le_siteErr hD hLr θ dd
  have hA := abs_sitePoly_sub_le wref d haR haL hδ
  -- the word weights of the ranks `L` and the reference
  have hB := abs_sitePoly_sub_weights_le (depthWeights (cornerWeights β L) D) wref d haL
  have hB' : ∑ j ∈ Finset.range (d + 1), (∑ z : Fin j → Fin D,
      |depthWeights (cornerWeights β L) D j z - wref j z|) * (3 * Mband k) ^ j ≤
      ∑ j ∈ Finset.range (d + 1), δw j * (3 * Mband k) ^ j :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (hw j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (pow_nonneg hM0 j)
  rw [abs_sub_comm] at hB
  have t1 := abs_sub_le (sitePoly wref d (refSite k Lr D θ)) (sitePoly wref d (refSite k L D θ))
    (∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) j).re
  have t2 := abs_sub_le (sitePoly wref d (refSite k L D θ))
    (sitePoly (depthWeights (cornerWeights β L) D) d (refSite k L D θ))
    (∑ j ∈ Finset.range (d + 1), PrimeNoise.taylorCoeff (cornerZ C β L) j).re
  unfold eLoc crossErr
  linarith

/-- **`hPre` of `corner_localize_window`, pointwise form**: on the window positions that are not
`cornerBad`, with `L = edgeRank x`, the reference site polynomial `P_u = sitePolyAt k Lr D w_ref d`
is the real part of the Taylor polynomial of `𝔷_L` up to `eLoc + crossErr` at the rank `L`.
Named inputs: `hgood` (goodness of the near cells, I3(b)) and `hw` (cross-rank word weights). -/
theorem hPre_of_corner {C : ℝ} (hC : -1 ≤ C) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a)
    {k Lr D : ℕ} (wref : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) (J₁ : ℕ → ℕ)
    {y y₀ : ℝ} (xs : Finset ℝ) {δw : ℕ → ℝ} (hD0 : 1 ≤ D)
    (hsize : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      64 ≤ EdgeWindow.edgeRank x ∧ 4 * (D : ℝ) ≤ EdgeWindow.edgeRank x ∧
      2 * |(EdgeWindow.edgeRank x : ℝ) - Lr| ≤ EdgeWindow.edgeRank x ∧
      EdgeWindow.edgeRank x - D ≤ J₁ (EdgeWindow.edgeRank x) ∧
      J₁ (EdgeWindow.edgeRank x) ≤ EdgeWindow.edgeRank x)
    (hgood : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs → ∀ dd : Fin D,
      bandScale (CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)) = k ∧
      GoodCell (V0band k) (Bband C k) ⌊CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)⌋)
    (hw : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs → ∀ j ≤ d,
      ∑ z : Fin j → Fin D,
        |depthWeights (cornerWeights β (EdgeWindow.edgeRank x)) D j z - wref j z| ≤ δw j) :
    ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      |sitePolyAt k Lr D wref d x - (∑ j ∈ Finset.range (d + 1),
        PrimeNoise.taylorCoeff (cornerZ C β (EdgeWindow.edgeRank x)) j).re| ≤
      eLoc β D (J₁ (EdgeWindow.edgeRank x)) d (EdgeWindow.edgeRank x) +
        crossErr k Lr D d wref δw (EdgeWindow.edgeRank x) := by
  intro x hx hxb
  obtain ⟨h64, hD, hLr, hJ, hJL⟩ := hsize x hx hxb
  exact hPre_of_corner_at hC β hβ wref d _ h64 hD0 hD hLr hJ hJL (hgood x hx hxb) (hw x hx hxb)

/-- **`hPre` of `corner_localize_window`** (uniform form, exactly the hypothesis `hPre`), given a
uniform bound `e_loc` on `eLoc + crossErr` over the good ranks of the window. -/
theorem hPre_of_corner_unif {C : ℝ} (hC : -1 ≤ C) {n : ℕ} (β : Fin n → ℝ) (hβ : ∀ a, 0 ≤ β a)
    {k Lr D : ℕ} (wref : (j : ℕ) → (Fin j → Fin D) → ℝ) (d : ℕ) (J₁ : ℕ → ℕ)
    {y y₀ : ℝ} (xs : Finset ℝ) {δw : ℕ → ℝ} {e_loc : ℝ} (hD0 : 1 ≤ D)
    (hsize : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      64 ≤ EdgeWindow.edgeRank x ∧ 4 * (D : ℝ) ≤ EdgeWindow.edgeRank x ∧
      2 * |(EdgeWindow.edgeRank x : ℝ) - Lr| ≤ EdgeWindow.edgeRank x ∧
      EdgeWindow.edgeRank x - D ≤ J₁ (EdgeWindow.edgeRank x) ∧
      J₁ (EdgeWindow.edgeRank x) ≤ EdgeWindow.edgeRank x)
    (hgood : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs → ∀ dd : Fin D,
      bandScale (CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)) = k ∧
      GoodCell (V0band k) (Bband C k) ⌊CorrelatedDiag.ySite (EdgeWindow.edgeRank x - 1 - dd)⌋)
    (hw : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs → ∀ j ≤ d,
      ∑ z : Fin j → Fin D,
        |depthWeights (cornerWeights β (EdgeWindow.edgeRank x)) D j z - wref j z| ≤ δw j)
    (he : ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      eLoc β D (J₁ (EdgeWindow.edgeRank x)) d (EdgeWindow.edgeRank x) +
        crossErr k Lr D d wref δw (EdgeWindow.edgeRank x) ≤ e_loc) :
    ∀ x ∈ Set.Ioc y₀ (y₀ + Real.sqrt y), x ∉ cornerBad k C xs →
      |sitePolyAt k Lr D wref d x - (∑ j ∈ Finset.range (d + 1),
        PrimeNoise.taylorCoeff (cornerZ C β (EdgeWindow.edgeRank x)) j).re| ≤ e_loc :=
  fun x hx hxb => (hPre_of_corner hC β hβ wref d J₁ xs hD0 hsize hgood hw x hx hxb).trans
    (he x hx hxb)

end MellinAveraging.CornerLocalize

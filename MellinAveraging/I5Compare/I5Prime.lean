import Mathlib
import MellinAveraging.I5Compare.BondLaws
import MellinAveraging.I5Compare.BondMomentsPaper
import MellinAveraging.GUE.Tridiagonalize

/-!
# Input I5′: the lattice-white model vs Dumitriu–Edelman (PROOF_I5prime.md §5)

The lattice-white model (`latticeW`): diagonal `N(0,1)`, bond `j` (Lean index; paper bond `j+1`)
`√(j+1) + r_j/2`. The Dumitriu–Edelman model: same diagonal, bond `χ_{2(j+1)}/√2`
(`GUE.chiLaw (j+1)`). By `abs_integral_thermProd_sub_le` their thermal products differ by at most
the DE loop functional of `|Π_j ρ_{j+1}(m_j) - 1|`, which is bounded pointwise
(`abs_ratio_sub_one_le_edge`, `abs_ratio_sub_one_le_global`) by explicit loop statistics:

* `mcount P j = ½ Σ_a bondCount (P a) j` (up-crossings), `loopS P = Σ_j m_j²/(j+1)`,
  `loopN P = Σ_j m_j`, `edgeLoops P` (all visited sites `≥ L/2` in paper numbering);
* on edge loops with `S ≤ 1`: `|Πρ - 1| ≤ Λ e^Λ`, `Λ = (2/L)^{1/2}·8 S^{3/2} + N/(2L)`;
* always: `|Πρ - 1| ≤ e^{S/2} + 1`.

**`latticeW_sub_DE_le`**: if the DE loop functional of the resulting majorant `loopMajorant` is
at most `B` for every truncation (the free-walk estimate, Lemma 4.1 of PROOF_I5prime.md — a named
hypothesis, not proved here) and the χ-moments are `E(χ²_{2(j+1)}/2)^m = D_{j+1}(m)` (also a
hypothesis here), then `|E_W 𝔷 - E_DE 𝔷| ≤ B`.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MellinAveraging.I5Compare

open MellinAveraging.SAO

variable {L : ℕ}

/-! ### Loop statistics -/

/-- Total number of steps of the loops across bond `j`. -/
def ntot {n : ℕ} {k : Fin n → ℕ} (P : (a : Fin n) → Fin (k a + 1) → Fin L) (j : Fin L) : ℕ :=
  ∑ a, bondCount (P a) j

/-- Up-crossings `m_j = ½ Σ_a bondCount`. -/
def mcount {n : ℕ} {k : Fin n → ℕ} (P : (a : Fin n) → Fin (k a + 1) → Fin L) (j : Fin L) : ℕ :=
  ntot P j / 2

/-- `S = Σ_j m_j²/(j+1)` (paper bond index `j+1`). -/
noncomputable def loopS {n : ℕ} {k : Fin n → ℕ} (P : (a : Fin n) → Fin (k a + 1) → Fin L) : ℝ :=
  ∑ j, (mcount P j : ℝ) ^ 2 / ((j : ℝ) + 1)

/-- `N = Σ_j m_j`. -/
noncomputable def loopN {n : ℕ} {k : Fin n → ℕ} (P : (a : Fin n) → Fin (k a + 1) → Fin L) : ℝ :=
  ∑ j, (mcount P j : ℝ)

/-- All visited sites have paper index `≥ L/2`. -/
def edgeLoops {n : ℕ} {k : Fin n → ℕ} (P : (a : Fin n) → Fin (k a + 1) → Fin L) : Prop :=
  ∀ a t, L ≤ 2 * ((P a t : ℕ) + 1)

/-- `Λ = 8 (2/L)^{1/2} S^{3/2} + N/(2L)`. -/
noncomputable def loopLam {n : ℕ} {k : Fin n → ℕ} (P : (a : Fin n) → Fin (k a + 1) → Fin L) : ℝ :=
  8 * Real.sqrt (2 / L) * (loopS P * Real.sqrt (loopS P)) + loopN P / (2 * L)

open Classical in
/-- The pointwise majorant of `|Πρ - 1|`. -/
noncomputable def loopMajorant {n : ℕ} {k : Fin n → ℕ}
    (P : (a : Fin n) → Fin (k a + 1) → Fin L) : ℝ :=
  if edgeLoops P ∧ loopS P ≤ 1 then loopLam P * Real.exp (loopLam P)
  else Real.exp (loopS P / 2) + 1

/-! ### Elementary facts -/

lemma abs_exp_sub_one_le_mul (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have h1 := Real.add_one_le_exp (-x)
    rw [Real.exp_neg] at h1
    have he := Real.exp_pos x
    have h2 := mul_le_mul_of_nonneg_right h1 he.le
    rw [inv_mul_cancel₀ he.ne'] at h2
    nlinarith
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
    have h1 := Real.add_one_le_exp x
    have : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

lemma even_ntot {n : ℕ} {k : Fin n → ℕ} {P : (a : Fin n) → Fin (k a + 1) → Fin L}
    (hP : P ∈ Fintype.piFinset fun a => closedMotzkin L (k a)) (j : Fin L) : Even (ntot P j) := by
  unfold ntot
  refine Finset.even_sum _ fun a _ => ?_
  have h := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hP a)).2
  exact even_bondCount h.2 h.1 j

lemma ntot_eq_two_mul {n : ℕ} {k : Fin n → ℕ} {P : (a : Fin n) → Fin (k a + 1) → Fin L}
    (hP : P ∈ Fintype.piFinset fun a => closedMotzkin L (k a)) (j : Fin L) :
    ntot P j = 2 * mcount P j := by
  unfold mcount
  obtain ⟨r, hr⟩ := even_ntot hP j
  omega

/-- On edge loops every crossed bond has paper index `≥ L/2`. -/
lemma two_mul_bond_ge {n : ℕ} {k : Fin n → ℕ} {P : (a : Fin n) → Fin (k a + 1) → Fin L}
    (hedge : edgeLoops P) (j : Fin L) (hj : mcount P j ≠ 0) : (L : ℝ) ≤ 2 * ((j : ℝ) + 1) := by
  have hn : ntot P j ≠ 0 := by unfold mcount at hj; omega
  unfold ntot at hn
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  unfold bondCount at ha
  obtain ⟨t, ht⟩ := Finset.card_ne_zero.mp ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  have h1 := hedge a t.castSucc
  have h2 := hedge a t.succ
  have hj' : stepBond (P a) t = j := ht.2
  unfold stepBond at hj'
  have : L ≤ 2 * ((j : ℕ) + 1) := by
    rcases min_choice ((P a t.castSucc : ℕ)) (P a t.succ) with h | h <;> rw [h] at hj' <;> omega
  exact_mod_cast this

/-! ### The pointwise bound -/

/-- `ρ_J(m) = G(√J, ¼; m)/D_J(m)`. -/
noncomputable def rhoP (J : ℝ) (m : ℕ) : ℝ := gaussEvenMom (√J) (1 / 4) m / dePoch J m

lemma rhoP_pos {J : ℝ} (hJ : 0 < J) (m : ℕ) : 0 < rhoP J m :=
  div_pos (gaussEvenMom_pos (Real.sqrt_pos.mpr hJ) (by norm_num) m) (dePoch_pos hJ m)

lemma loopS_nonneg {n : ℕ} {k : Fin n → ℕ} (P : (a : Fin n) → Fin (k a + 1) → Fin L) :
    0 ≤ loopS P := Finset.sum_nonneg fun j _ => by positivity

lemma loopN_nonneg {n : ℕ} {k : Fin n → ℕ} (P : (a : Fin n) → Fin (k a + 1) → Fin L) :
    0 ≤ loopN P := Finset.sum_nonneg fun j _ => by positivity

lemma loopLam_nonneg {n : ℕ} {k : Fin n → ℕ} (P : (a : Fin n) → Fin (k a + 1) → Fin L) :
    0 ≤ loopLam P := by
  unfold loopLam
  have := loopS_nonneg P
  have := loopN_nonneg P
  positivity

/-- `|Σ_j log ρ_{j+1}(m_j)| ≤ Λ` on edge loops with `S ≤ 1`. -/
lemma abs_sum_log_rho_le_edge {n : ℕ} {k : Fin n → ℕ} {P : (a : Fin n) → Fin (k a + 1) → Fin L}
    (hL : 0 < L) (hedge : edgeLoops P) (hS : loopS P ≤ 1) :
    |∑ j : Fin L, Real.log (rhoP ((j : ℝ) + 1) (mcount P j))| ≤ loopLam P := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set S := loopS P with hSdef
  have hS0 : 0 ≤ S := loopS_nonneg P
  have hterm : ∀ j : Fin L, |Real.log (rhoP ((j : ℝ) + 1) (mcount P j))| ≤
      8 * Real.sqrt (2 / L) * Real.sqrt S * ((mcount P j : ℝ) ^ 2 / ((j : ℝ) + 1)) +
        (mcount P j : ℝ) / (2 * L) := by
    intro j
    by_cases hm : mcount P j = 0
    · rw [hm]; simp [rhoP]
    have hJ : (L : ℝ) ≤ 2 * ((j : ℝ) + 1) := two_mul_bond_ge hedge j hm
    have hJ1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg (j : ℕ) : (0:ℝ) ≤ j)]
    have hJ0 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    set m : ℝ := (mcount P j : ℝ)
    have hmS : m ^ 2 / ((j : ℝ) + 1) ≤ S := by
      rw [hSdef, loopS]
      exact Finset.single_le_sum (f := fun j => (mcount P j : ℝ) ^ 2 / ((j : ℝ) + 1))
        (fun _ _ => by positivity) (Finset.mem_univ j)
    have hm2 : m ^ 2 ≤ (j : ℝ) + 1 := by
      have := hmS.trans hS
      rwa [div_le_one hJ0] at this
    have h := abs_log_ratio_paper_le hJ1 hm2
    refine h.trans (add_le_add ?_ ?_)
    · -- `8 m³/J² ≤ 8 √(2/L) √S m²/J`
      have hm0 : 0 ≤ m := by positivity
      have hsq : m / ((j : ℝ) + 1) ≤ Real.sqrt S * Real.sqrt (2 / L) := by
        rw [← Real.sqrt_mul hS0]
        apply Real.le_sqrt_of_sq_le
        rw [div_pow]
        calc m ^ 2 / ((j : ℝ) + 1) ^ 2 = m ^ 2 / ((j : ℝ) + 1) * (1 / ((j : ℝ) + 1)) := by
              field_simp
          _ ≤ S * (2 / L) := by
              apply mul_le_mul hmS _ (by positivity) hS0
              rw [div_le_div_iff₀ hJ0 hL']; linarith
      calc 8 * m ^ 3 / ((j : ℝ) + 1) ^ 2 = 8 * (m ^ 2 / ((j : ℝ) + 1)) * (m / ((j : ℝ) + 1)) := by
            field_simp
        _ ≤ 8 * (m ^ 2 / ((j : ℝ) + 1)) * (Real.sqrt S * Real.sqrt (2 / L)) := by gcongr
        _ = _ := by ring
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hm0 : 0 ≤ m := by positivity
      nlinarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  unfold loopLam
  rw [← hSdef]
  unfold loopN
  have : 8 * Real.sqrt (2 / L) * Real.sqrt S * S = 8 * Real.sqrt (2 / L) * (S * Real.sqrt S) := by
    ring
  rw [hSdef] at this ⊢
  unfold loopS at this ⊢
  linarith

/-- `|Σ_j log ρ_{j+1}(m_j)| ≤ S/2` always. -/
lemma abs_sum_log_rho_le_global {n : ℕ} {k : Fin n → ℕ}
    (P : (a : Fin n) → Fin (k a + 1) → Fin L) :
    |∑ j : Fin L, Real.log (rhoP ((j : ℝ) + 1) (mcount P j))| ≤ loopS P / 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold loopS
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := abs_log_ratio_paper_global (by positivity : (0:ℝ) < (j : ℝ) + 1) (mcount P j)
  unfold rhoP
  have e : (mcount P j : ℝ) ^ 2 / ((j : ℝ) + 1) / 2 = (mcount P j : ℝ) ^ 2 / (2 * ((j : ℝ) + 1)) := by
    rw [div_div, mul_comm]
  rw [e]
  exact h

/-- The product of the ratios as an exponential. -/
lemma prod_rhoP_eq_exp {n : ℕ} {k : Fin n → ℕ} (P : (a : Fin n) → Fin (k a + 1) → Fin L) :
    ∏ j : Fin L, rhoP ((j : ℝ) + 1) (mcount P j) =
      Real.exp (∑ j : Fin L, Real.log (rhoP ((j : ℝ) + 1) (mcount P j))) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Real.exp_log (rhoP_pos (by positivity) _)]

/-- **The pointwise bound** `|Π_j ρ_{j+1}(m_j) - 1| ≤ loopMajorant`. -/
theorem abs_prod_rhoP_sub_one_le {n : ℕ} {k : Fin n → ℕ} (hL : 0 < L)
    (P : (a : Fin n) → Fin (k a + 1) → Fin L) :
    |∏ j : Fin L, rhoP ((j : ℝ) + 1) (mcount P j) - 1| ≤ loopMajorant P := by
  rw [prod_rhoP_eq_exp]
  set x := ∑ j : Fin L, Real.log (rhoP ((j : ℝ) + 1) (mcount P j))
  unfold loopMajorant
  split_ifs with h
  · have hx := abs_sum_log_rho_le_edge hL h.1 h.2
    refine (abs_exp_sub_one_le_mul x).trans ?_
    exact mul_le_mul hx (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le (loopLam_nonneg P)
  · have hx := abs_sum_log_rho_le_global P
    have h1 : Real.exp x ≤ Real.exp (loopS P / 2) := Real.exp_le_exp.mpr (abs_le.mp hx).2
    have h2 := Real.exp_pos x
    rw [abs_le]; constructor <;> linarith [Real.exp_pos (loopS P / 2)]

/-! ### The comparison theorem -/

/-- Monotonicity of the loop functional in the observable (on closed loops). -/
lemma loopSum_mono {n : ℕ} (η ν : Fin L → Measure ℝ) {τ : Fin n → ℝ} (hτ : ∀ a, 0 ≤ τ a)
    (c : ℝ) (K : ℕ) (hη0 : ∀ i r, 0 ≤ mom (η i) r) (hν0 : ∀ j r, 0 ≤ mom (ν j) r)
    {Φ Ψ : (k : Fin n → ℕ) → ((a : Fin n) → Fin (k a + 1) → Fin L) → ℝ}
    (h : ∀ (k : Fin n → ℕ) (P : (a : Fin n) → Fin (k a + 1) → Fin L),
      P ∈ Fintype.piFinset (fun a => closedMotzkin L (k a)) → Φ k P ≤ Ψ k P) :
    loopSum η ν τ c K Φ ≤ loopSum η ν τ c K Ψ := by
  unfold loopSum
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun a _ => by unfold serW; have := hτ a; positivity)
  refine Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (h k P hP) ?_
  exact mul_nonneg (Finset.prod_nonneg fun j _ => hν0 j _) (Finset.prod_nonneg fun i _ => hη0 i _)

/-- The diagonal law `N(0,1)`. -/
noncomputable def diagLaw (_i : Fin L) : Measure ℝ := gaussianReal 0 1

/-- The paper's lattice-white bond law: bond `j` (paper `j+1`) is `√(j+1) + r/2`. -/
noncomputable def bondLawW (j : Fin L) : Measure ℝ := gaussianReal (√((j : ℝ) + 1)) (1 / 4)

/-- The Dumitriu–Edelman bond law `χ_{2(j+1)}/√2`. -/
noncomputable def bondLawDE (j : Fin L) : Measure ℝ := GUE.chiLaw ((j : ℕ) + 1)

instance (i : Fin L) : IsProbabilityMeasure (diagLaw i) := by unfold diagLaw; infer_instance
instance (j : Fin L) : IsProbabilityMeasure (bondLawW j) := by unfold bondLawW; infer_instance
instance (j : Fin L) : IsProbabilityMeasure (bondLawDE j) := by unfold bondLawDE; infer_instance

/-- The χ facts used (to be discharged from the χ² law): exponential moments, positive moments,
and `E(χ²_{2(j+1)}/2)^m = D_{j+1}(m)`. -/
structure ChiFacts (L : ℕ) : Prop where
  expMoments : ∀ j : Fin L, HasExpMoments (bondLawDE j)
  pos : ∀ (j : Fin L) (r : ℕ), 0 < mom (bondLawDE j) r
  even : ∀ (j : Fin L) (m : ℕ), mom (bondLawDE j) (2 * m) = dePoch ((j : ℝ) + 1) m

/-- **I5′, reduction to the DE loop estimate.** For the lattice-white model (`N(0,1)` diagonal,
bonds `√(j+1) + r/2`) and the Dumitriu–Edelman model (`χ_{2(j+1)}/√2` bonds), the thermal
products `Π_a Tr e^{τ_a(G - c)}` (`τ_a ≥ 0`) satisfy `|E_W 𝔷 - E_DE 𝔷| ≤ B` as soon as the DE loop
functional of `loopMajorant` is at most `B` for every truncation `K` (PROOF_I5prime.md Lemma 4.1:
`B = poly(u) L^{-1/3}`). -/
theorem latticeW_sub_DE_le (hL : 0 < L) (hchi : ChiFacts L) {n : ℕ} {τ : Fin n → ℝ}
    (hτ : ∀ a, 0 ≤ τ a) (c : ℝ) {B : ℝ}
    (hF : ∀ K, loopSum (diagLaw (L := L)) bondLawDE τ c K (fun _ P => loopMajorant P) ≤ B) :
    |(∫ x, thermProd τ c (randTri (L := L) x) ∂(jointLaw diagLaw bondLawW)) -
        ∫ x, thermProd τ c (randTri (L := L) x) ∂(jointLaw diagLaw bondLawDE)| ≤ B := by
  have hη0 : ∀ (i : Fin L) r, 0 ≤ mom (diagLaw i) r := fun i r => mom_gaussianReal_zero_nonneg 1 r
  refine abs_integral_thermProd_sub_le diagLaw bondLawW bondLawDE
    (fun i => hasExpMoments_gaussianReal 0 1) (fun j => hasExpMoments_gaussianReal _ _)
    hchi.expMoments hη0 hchi.pos hτ c fun K => ?_
  refine le_trans ?_ (hF K)
  refine loopSum_mono diagLaw bondLawDE hτ c K hη0 (fun j r => (hchi.pos j r).le) ?_
  intro k P hP
  have hratio : (∏ j, mom (bondLawW j) (∑ a, bondCount (P a) j)) /
      (∏ j, mom (bondLawDE j) (∑ a, bondCount (P a) j)) =
      ∏ j : Fin L, rhoP ((j : ℝ) + 1) (mcount P j) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h2 : (∑ a, bondCount (P a) j) = 2 * mcount P j := ntot_eq_two_mul hP j
    rw [h2, hchi.even, bondLawW, mom_gaussianReal_even]
    unfold rhoP
    norm_num
  rw [hratio]
  exact abs_prod_rhoP_sub_one_le hL P

end MellinAveraging.I5Compare

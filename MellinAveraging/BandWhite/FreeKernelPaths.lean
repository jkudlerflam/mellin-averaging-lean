import Mathlib
import MellinAveraging.SAO.PathExpansion

/-!
# Pinned path sums for single-loop Trotter path measures (`notes/band_white/PROOF.md` §6)

For a square matrix `K` on a finite type and closed paths `p_0, …, p_m` with weight
`w_p = [p_0 = p_m] Π_r K(p_r, p_{r+1})` (`cw`):

* `sum_paths_pin3`, `sum_paths_pin4`: paths with pinned points factor into matrix powers;
* `sum_cw_pin2`: `Σ_p w_p [p_{r+1} = x][p_{r'+1} = y] = K^g(x,y) K^{m-g}(y,x)` (`g = r' - r ≥ 0`);
* `pocc` (occupation count), `sum_cw_pocc_mul`: the second occupation moments;
* `sum_sum_dist_le`: `Σ_{r,r'} f(|r - r'|) ≤ 2m Σ_{g<m} f(g)` for `f ≥ 0`;
* `sum_comp_le_of_injective`, `pathProd_mono`: path-level domination.
-/

open Finset Matrix MellinAveraging.SAO

namespace MellinAveraging.BandWhite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The occupation count of a path `p_0, …, p_m` at `x` (number of steps ending at `x`). -/
def pocc {m : ℕ} (p : Fin (m + 1) → ι) (x : ι) : ℝ :=
  ((Finset.univ.filter fun r : Fin m => p r.succ = x).card : ℝ)

omit [Fintype ι] in
lemma pocc_eq_sum {m : ℕ} (p : Fin (m + 1) → ι) (x : ι) :
    pocc p x = ∑ r : Fin m, if p r.succ = x then (1 : ℝ) else 0 := by
  unfold pocc
  rw [Finset.sum_boole]

omit [Fintype ι] in
lemma pocc_nonneg {m : ℕ} (p : Fin (m + 1) → ι) (x : ι) : 0 ≤ pocc p x := by
  unfold pocc; positivity

/-- The closed-path weight `[p_0 = p_m] Π_r K(p_r, p_{r+1})`. -/
def cw (K : Matrix ι ι ℝ) {m : ℕ} (p : Fin (m + 1) → ι) : ℝ :=
  if p 0 = p (Fin.last m) then pathProd K p else 0

omit [Fintype ι] in
lemma cw_nonneg {K : Matrix ι ι ℝ} (hK : ∀ i j, 0 ≤ K i j) {m : ℕ} (p : Fin (m + 1) → ι) :
    0 ≤ cw K p := by
  unfold cw pathProd
  split_ifs
  · exact Finset.prod_nonneg fun t _ => hK _ _
  · exact le_rfl

omit [Fintype ι] [DecidableEq ι] in
lemma pathProd_mono {K K' : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ K i j) (h : ∀ i j, K i j ≤ K' i j)
    {m : ℕ} (p : Fin (m + 1) → ι) : pathProd K p ≤ pathProd K' p := by
  unfold pathProd
  exact Finset.prod_le_prod₀ (fun t _ => h0 _ _) (fun t _ => h _ _)

/-- Peeling off the first step of a path whose other constraints only involve its tail. -/
lemma sum_paths_peel (K : Matrix ι ι ℝ) {m : ℕ} (i : ι) (P : (Fin (m + 1) → ι) → Prop)
    [DecidablePred P] :
    ∑ p : Fin (m + 1 + 1) → ι, (if p 0 = i ∧ P (Fin.tail p) then pathProd K p else 0) =
      ∑ w, K i w * ∑ q : Fin (m + 1) → ι, (if q 0 = w ∧ P q then pathProd K q else 0) := by
  rw [sum_fun_fin_succ, Finset.sum_eq_single i]
  · simp only [Fin.cons_zero, Fin.tail_cons, pathProd_cons, true_and]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (q 0)]
    · by_cases hP : P q <;> simp [hP]
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [hx]
  · simp

lemma sum_paths_pin3_zero (K : Matrix ι ι ℝ) {m : ℕ} (i z j : ι) :
    ∑ p : Fin (m + 1) → ι,
        (if p 0 = i ∧ p 0 = z ∧ p (Fin.last m) = j then pathProd K p else 0) =
      (K ^ 0) i z * (K ^ (m - 0)) z j := by
  rw [pow_zero, one_apply, Nat.sub_zero, pow_apply_eq_sum_paths, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · subst h
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [and_self_left]
  · refine Finset.sum_eq_zero fun p _ => ?_
    refine ite_eq_right ?_
    rintro ⟨h1, h2, -⟩
    exact h (h1.symm.trans h2)

/-- Paths with one interior pinned point: `Σ_{p_0 = i, p_a = z, p_m = j} Π K = K^a(i,z) K^{m-a}(z,j)`. -/
theorem sum_paths_pin3 (K : Matrix ι ι ℝ) {m a : ℕ} (ha : a ≤ m) (i z j : ι) :
    ∑ p : Fin (m + 1) → ι,
        (if p 0 = i ∧ p ⟨a, Nat.lt_succ_of_le ha⟩ = z ∧ p (Fin.last m) = j then pathProd K p
          else 0) =
      (K ^ a) i z * (K ^ (m - a)) z j := by
  induction m generalizing a i with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp ha
    exact sum_paths_pin3_zero K i z j
  | succ m ih =>
    cases a with
    | zero => exact sum_paths_pin3_zero K i z j
    | succ a =>
      have ha' : a ≤ m := Nat.le_of_succ_le_succ ha
      refine (sum_paths_peel K i (fun q : Fin (m + 1) → ι =>
        q ⟨a, Nat.lt_succ_of_le ha'⟩ = z ∧ q (Fin.last m) = j)).trans ?_
      simp_rw [@ih a ha']
      rw [pow_succ', Matrix.mul_apply, Finset.sum_mul, Nat.add_sub_add_right]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring

lemma sum_paths_pin4_zero (K : Matrix ι ι ℝ) {m b : ℕ} (hb : b ≤ m) (i x y j : ι) :
    ∑ p : Fin (m + 1) → ι,
        (if p 0 = i ∧ p 0 = x ∧ p ⟨b, Nat.lt_succ_of_le hb⟩ = y ∧ p (Fin.last m) = j
          then pathProd K p else 0) =
      (K ^ 0) i x * (K ^ (b - 0)) x y * (K ^ (m - b)) y j := by
  rw [pow_zero, one_apply, Nat.sub_zero, mul_assoc, ← sum_paths_pin3 K hb, ite_mul, one_mul,
    zero_mul]
  split_ifs with h
  · subst h
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [and_self_left]
  · refine Finset.sum_eq_zero fun p _ => ?_
    refine ite_eq_right ?_
    rintro ⟨h1, h2, -⟩
    exact h (h1.symm.trans h2)

/-- Paths with two interior pinned points `a ≤ b`. -/
theorem sum_paths_pin4 (K : Matrix ι ι ℝ) {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) (i x y j : ι) :
    ∑ p : Fin (m + 1) → ι,
        (if p 0 = i ∧ p ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ = x ∧
            p ⟨b, Nat.lt_succ_of_le hb⟩ = y ∧ p (Fin.last m) = j then pathProd K p else 0) =
      (K ^ a) i x * (K ^ (b - a)) x y * (K ^ (m - b)) y j := by
  induction m generalizing a b i with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact sum_paths_pin4_zero K hb i x y j
  | succ m ih =>
    cases a with
    | zero => exact sum_paths_pin4_zero K hb i x y j
    | succ a =>
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hab' : a ≤ b := Nat.le_of_succ_le_succ hab
      have hb' : b ≤ m := Nat.le_of_succ_le_succ hb
      refine (sum_paths_peel K i (fun q : Fin (m + 1) → ι =>
        q ⟨a, Nat.lt_succ_of_le (hab'.trans hb')⟩ = x ∧ q ⟨b, Nat.lt_succ_of_le hb'⟩ = y ∧
          q (Fin.last m) = j)).trans ?_
      simp_rw [@ih a b hab' hb']
      rw [pow_succ', Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Nat.add_sub_add_right,
        Nat.add_sub_add_right]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring

/-- The two-point function with pinned times `a ≤ b`. -/
lemma sum_cw_pin_aux (K : Matrix ι ι ℝ) {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) (x y : ι) :
    ∑ p : Fin (m + 1) → ι,
        cw K p * ((if p ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ = x then (1 : ℝ) else 0) *
          (if p ⟨b, Nat.lt_succ_of_le hb⟩ = y then (1 : ℝ) else 0)) =
      (K ^ (b - a)) x y * (K ^ (m - (b - a))) y x := by
  have hcw : ∀ p : Fin (m + 1) → ι,
      cw K p = ∑ i, if p 0 = i ∧ p (Fin.last m) = i then pathProd K p else 0 := by
    intro p
    unfold cw
    rw [Finset.sum_eq_single (p 0)]
    · by_cases hc : p 0 = p (Fin.last m)
      · simp [hc]
      · simp [hc, Ne.symm hc]
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  have h2 : ∀ (i : ι) (p : Fin (m + 1) → ι),
      (if p 0 = i ∧ p (Fin.last m) = i then pathProd K p else 0) *
          ((if p ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ = x then (1 : ℝ) else 0) *
            (if p ⟨b, Nat.lt_succ_of_le hb⟩ = y then (1 : ℝ) else 0)) =
        if p 0 = i ∧ p ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ = x ∧
            p ⟨b, Nat.lt_succ_of_le hb⟩ = y ∧ p (Fin.last m) = i then pathProd K p else 0 := by
    intro i p
    by_cases hA : p 0 = i ∧ p ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ = x ∧
        p ⟨b, Nat.lt_succ_of_le hb⟩ = y ∧ p (Fin.last m) = i
    · obtain ⟨g1, g2, g3, g4⟩ := hA
      simp [g1, g2, g3, g4]
    · rw [ite_eq_right hA]
      simp only [not_and_or] at hA
      rcases hA with g | g | g | g <;> simp [g]
  simp_rw [hcw, Finset.sum_mul, h2]
  rw [Finset.sum_comm]
  simp_rw [sum_paths_pin4 K hab hb]
  have he : m - (b - a) = (m - b) + a := by omega
  rw [he, pow_add, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Two-point function of the closed path measure.** -/
theorem sum_cw_pin2 (K : Matrix ι ι ℝ) {m : ℕ} (r r' : Fin m) (x y : ι) :
    ∑ p : Fin (m + 1) → ι,
        cw K p * ((if p r.succ = x then (1 : ℝ) else 0) * (if p r'.succ = y then (1 : ℝ) else 0)) =
      if r ≤ r' then (K ^ ((r' : ℕ) - r)) x y * (K ^ (m - ((r' : ℕ) - r))) y x
      else (K ^ ((r : ℕ) - r')) y x * (K ^ (m - ((r : ℕ) - r'))) x y := by
  have hr := r.isLt
  have hr' := r'.isLt
  split_ifs with h
  · have h' : (r : ℕ) ≤ r' := h
    have key := sum_cw_pin_aux K (m := m) (a := (r : ℕ) + 1) (b := (r' : ℕ) + 1) (by omega) (by omega) x y
    rw [Nat.add_sub_add_right] at key
    exact key
  · have h' : (r' : ℕ) < r := not_le.mp h
    have key := sum_cw_pin_aux K (m := m) (a := (r' : ℕ) + 1) (b := (r : ℕ) + 1) (by omega) (by omega) y x
    rw [Nat.add_sub_add_right] at key
    rw [← key]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact congrArg (cw K p * ·) (mul_comm _ _)

/-- **Second occupation moments of the closed path measure.** -/
theorem sum_cw_pocc_mul (K : Matrix ι ι ℝ) {m : ℕ} (x y : ι) :
    ∑ p : Fin (m + 1) → ι, cw K p * (pocc p x * pocc p y) =
      ∑ r : Fin m, ∑ r' : Fin m,
        if r ≤ r' then (K ^ ((r' : ℕ) - r)) x y * (K ^ (m - ((r' : ℕ) - r))) y x
        else (K ^ ((r : ℕ) - r')) y x * (K ^ (m - ((r : ℕ) - r'))) x y := by
  simp_rw [pocc_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r' _ => sum_cw_pin2 K r r' x y

/-- A sum of a nonnegative function along an injection into `range m`. -/
lemma sum_le_sum_range_of_injOn {m : ℕ} (f : ℕ → ℝ) (hf : ∀ g, 0 ≤ f g) (s : Finset (Fin m))
    (g : Fin m → ℕ) (hg : Set.InjOn g s) (hlt : ∀ r ∈ s, g r < m) :
    ∑ r ∈ s, f (g r) ≤ ∑ n ∈ Finset.range m, f n := by
  rw [← Finset.sum_image hg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hf n
  intro n hn
  rw [Finset.mem_image] at hn
  obtain ⟨r, hr, rfl⟩ := hn
  exact Finset.mem_range.mpr (hlt r hr)

/-- `Σ_{r,r'} f(|r - r'|) ≤ 2m Σ_{g<m} f(g)` for `f ≥ 0`. -/
lemma sum_sum_dist_le {m : ℕ} (f : ℕ → ℝ) (hf : ∀ g, 0 ≤ f g) :
    ∑ r : Fin m, ∑ r' : Fin m, f (if r ≤ r' then (r' : ℕ) - r else (r : ℕ) - r') ≤
      2 * m * ∑ g ∈ Finset.range m, f g := by
  have key : ∀ r : Fin m, ∑ r' : Fin m, f (if r ≤ r' then (r' : ℕ) - r else (r : ℕ) - r') ≤
      2 * ∑ g ∈ Finset.range m, f g := by
    intro r
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r' => r ≤ r'), two_mul]
    apply add_le_add
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun r' hr' => ?_))
        (sum_le_sum_range_of_injOn f hf (Finset.univ.filter fun r' : Fin m => r ≤ r')
          (fun r' : Fin m => (r' : ℕ) - r) ?_ ?_)
      · rw [ite_eq_left (Finset.mem_filter.mp hr').2]
      · intro a ha b hb hab
        have ha' : (r : ℕ) ≤ a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' : (r : ℕ) ≤ b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        have hab' : (a : ℕ) - r = (b : ℕ) - r := hab
        exact Fin.ext (by omega)
      · intro a _
        have := a.isLt
        show (a : ℕ) - r < m
        omega
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun r' hr' => ?_))
        (sum_le_sum_range_of_injOn f hf (Finset.univ.filter fun r' : Fin m => ¬ r ≤ r')
          (fun r' : Fin m => (r : ℕ) - r') ?_ ?_)
      · rw [ite_eq_right (Finset.mem_filter.mp hr').2]
      · intro a ha b hb hab
        have ha' : (a : ℕ) < r := not_le.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' : (b : ℕ) < r := not_le.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        have hab' : (r : ℕ) - a = (r : ℕ) - b := hab
        exact Fin.ext (by omega)
      · intro a _
        have := r.isLt
        show (r : ℕ) - a < m
        omega
  calc _ ≤ ∑ _r : Fin m, 2 * ∑ g ∈ Finset.range m, f g := Finset.sum_le_sum fun r _ => key r
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

omit [DecidableEq ι] in
/-- Extending paths along an injection only adds nonnegative terms. -/
lemma sum_comp_le_of_injective {κ : Type*} [Fintype κ] {e : ι → κ} (he : Function.Injective e)
    {m : ℕ} (F : (Fin (m + 1) → κ) → ℝ) (hF : ∀ q, 0 ≤ F q) :
    ∑ p : Fin (m + 1) → ι, F (e ∘ p) ≤ ∑ q : Fin (m + 1) → κ, F q := by
  have hinj : Function.Injective fun p : Fin (m + 1) → ι => e ∘ p :=
    fun p p' h => funext fun t => he (congrFun h t)
  calc ∑ p : Fin (m + 1) → ι, F (e ∘ p)
      = ∑ q ∈ Finset.univ.map ⟨fun p : Fin (m + 1) → ι => e ∘ p, hinj⟩, F q :=
        (Finset.sum_map Finset.univ ⟨fun p : Fin (m + 1) → ι => e ∘ p, hinj⟩ F).symm
    _ ≤ ∑ q, F q := Finset.sum_le_univ_sum_of_nonneg fun q => hF q

end MellinAveraging.BandWhite

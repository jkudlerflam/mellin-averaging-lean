import Mathlib

/-!
# Intersection numbers of topological gravity (§2, `sec:topgrav`)

The paper's intersection-number volume is built from the ψ-class intersection numbers
`⟨τ_{d_1} ⋯ τ_{d_n}⟩_g = ∫_{M̄_{g,n}} ψ_1^{d_1} ⋯ ψ_n^{d_n}`.

## What is (and is not) formalized

Mathlib has no moduli spaces of curves, so the geometric integral cannot be formalized.
**We define the intersection numbers combinatorially instead**: `intersectionNumber g d` is the
unique solution of the Dijkgraaf–Verlinde–Verlinde (DVV, Virasoro) recursion
```
(2a+1)!! ⟨τ_a τ_e⟩_g = ∑_{x ∈ e} (2a+2x-1)!!/(2x-1)!! ⟨τ_{a+x-1} τ_{e∖x}⟩_g
    + ½ ∑_{r+s=a-2} (2r+1)!! (2s+1)!! [ ⟨τ_r τ_s τ_e⟩_{g-1}
        + ∑_{g₁+g₂=g} ∑_{I ⊔ J = e} ⟨τ_r τ_I⟩_{g₁} ⟨τ_s τ_J⟩_{g₂} ]
```
(`(-1)!! = 1`, `τ_{-1} = 0`, the sums over `I ⊔ J` run over sub-multisets of insertions,
counted with multiplicity as subsets of points), with the initial data `⟨τ_0³⟩_0 = 1`,
`⟨τ_1⟩_1 = 1/24`, and `⟨τ_d⟩_g = 0` unless the dimension constraint `∑ d_i = 3g - 3 + n` holds.

The recursion is applied with the *smallest* insertion `a` as the distinguished point. Each step
is then an instance of DVV, and the recursion terminates because `∑ d_i + n` strictly decreases.
For `a = 0` the DVV relation is the string equation and for `a = 1` it is the dilaton equation;
both are proved below for an arbitrary (not necessarily smallest) τ₀ resp. τ₁, as theorems.

**Not formalized (recorded here only, not as an axiom):** Kontsevich's theorem (Witten's
conjecture) that the geometric numbers `∫_{M̄_{g,n}} ψ^d` satisfy DVV, hence coincide with
`intersectionNumber`. Nothing below depends on it. We also do not prove that DVV holds with an
arbitrary point distinguished (equivalent to the Virasoro commutation relations); it is not needed
for the volumes and amplitudes.

## Conventions

Insertions form a `Multiset ℕ`, so the numbers are symmetric by construction
(`intersectionNumber_perm` restates this for lists). Values are rational.
`(2x-1)‼` is computed in `ℕ`, where `2*0-1 = 0` and `0‼ = 1` gives `(-1)!! = 1`.

The definition is by structural recursion on a fuel parameter, so the kernel can evaluate it:
sample values are proved by `decide +kernel` (kernel evaluation; no axioms beyond the
standard ones, unlike `native_decide`).

## Main statements

* `intersectionNumber`, `intersectionNumber_eq_step` (the defining recursion),
  `intersectionNumber_eq_zero_of_dim` (dimension constraint), `intersectionNumber_perm`.
* `dvv`: the DVV relation with the smallest insertion distinguished.
* `string_equation`, `string_equation_of_stable`, `dilaton_equation`,
  `dilaton_equation_of_stable`.
* Sample values: `intersectionNumber_tau0_cube` (`⟨τ_0³⟩_0 = 1`), `intersectionNumber_tau1`
  (`⟨τ_1⟩_1 = 1/24`), `intersectionNumber_tau4` (`⟨τ_4⟩_2 = 1/1152`) and more.
-/

open Nat

namespace MellinAveraging.TopGrav

open Multiset

/-! ## The smallest insertion -/

/-- The smallest element of a multiset of naturals (`0` on the empty multiset). -/
def minInsertion (d : Multiset ℕ) : ℕ := d.fold min d.sup

lemma fold_min_le_of_mem (b : ℕ) {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) : s.fold min b ≤ x := by
  induction s using Multiset.induction_on with
  | empty => simp at hx
  | cons a s ih =>
    rw [fold_cons_left]
    rcases mem_cons.1 hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx)

lemma le_fold_min' {b c : ℕ} {s : Multiset ℕ} (hb : c ≤ b) (hs : ∀ x ∈ s, c ≤ x) :
    c ≤ s.fold min b := by
  induction s using Multiset.induction_on with
  | empty => simpa using hb
  | cons a s ih =>
    rw [fold_cons_left]
    exact le_min (hs a (mem_cons_self a s)) (ih fun x hx => hs x (mem_cons_of_mem hx))

lemma fold_min_mem (b : ℕ) (s : Multiset ℕ) : s.fold min b ∈ b ::ₘ s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [fold_cons_left]
    rcases min_choice a (s.fold min b) with h | h <;> rw [h]
    · exact mem_cons_of_mem (mem_cons_self a s)
    · rcases mem_cons.1 ih with h' | h'
      · rw [h']; exact mem_cons_self _ _
      · exact mem_cons_of_mem (mem_cons_of_mem h')

lemma minInsertion_le {d : Multiset ℕ} {x : ℕ} (hx : x ∈ d) : minInsertion d ≤ x :=
  fold_min_le_of_mem _ hx

lemma minInsertion_mem {d : Multiset ℕ} (hd : d ≠ 0) : minInsertion d ∈ d := by
  rcases mem_cons.1 (fold_min_mem d.sup d) with h | h
  · obtain ⟨x, hx⟩ := exists_mem_of_ne_zero hd
    have h1 : minInsertion d ≤ x := minInsertion_le hx
    have h2 : x ≤ d.sup := le_sup hx
    have h3 : minInsertion d = d.sup := h
    have : x = minInsertion d := le_antisymm (h3 ▸ h2) h1
    rw [← this]; exact hx
  · exact h

lemma minInsertion_cons {a : ℕ} {e : Multiset ℕ} (ha : ∀ x ∈ e, a ≤ x) :
    minInsertion (a ::ₘ e) = a :=
  le_antisymm (minInsertion_le (mem_cons_self a e))
    (le_fold_min' (le_sup (mem_cons_self a e)) (by
      intro x hx
      rcases mem_cons.1 hx with rfl | hx
      exacts [le_rfl, ha x hx]))

/-! ## The DVV recursion -/

/-- The complexity `∑ d_i + n`, which strictly decreases along the DVV recursion. -/
def complexity (d : Multiset ℕ) : ℕ := d.sum + card d

/-- The DVV coefficient `(2a+2x-1)!!/(2x-1)!!`. -/
def dvvCoeff (a x : ℕ) : ℚ := ((2 * a + 2 * x - 1)‼ : ℚ) / ((2 * x - 1)‼ : ℚ)

/-- The right-hand side of the DVV relation for `⟨τ_a τ_e⟩_g`, with the correlators supplied by
`F`: the merging term, then (for `a ≥ 2`) the handle-removal and splitting terms with
`r + s = a - 2`. -/
def dvvRhs (F : ℕ → Multiset ℕ → ℚ) (g a : ℕ) (e : Multiset ℕ) : ℚ :=
  (e.map fun x => if a + x = 0 then 0 else
      dvvCoeff a x * F g ((a + x - 1) ::ₘ e.erase x)).sum +
  if 2 ≤ a then
    (1 / 2 : ℚ) * ∑ r ∈ Finset.range (a - 1),
      ((2 * r + 1)‼ : ℚ) * ((2 * (a - 2 - r) + 1)‼ : ℚ) *
        ((if 1 ≤ g then F (g - 1) (r ::ₘ (a - 2 - r) ::ₘ e) else 0) +
          (e.powerset.map fun I => ∑ h ∈ Finset.range (g + 1),
            F h (r ::ₘ I) * F (g - h) ((a - 2 - r) ::ₘ (e - I))).sum)
  else 0

/-- One step of the recursion: dimension constraint, the two initial values, and otherwise DVV
with the smallest insertion distinguished. -/
def dvvStep (F : ℕ → Multiset ℕ → ℚ) (g : ℕ) (d : Multiset ℕ) : ℚ :=
  if d.sum + 3 = 3 * g + card d then
    if card d = 3 ∧ g = 0 then 1
    else if card d = 1 ∧ g = 1 then 1 / 24
    else if d = 0 then 0
    else dvvRhs F g (minInsertion d) (d.erase (minInsertion d)) /
      ((2 * minInsertion d + 1)‼ : ℚ)
  else 0

/-- The recursion with a fuel parameter (structural, hence kernel-computable). -/
def dvvFuel : ℕ → ℕ → Multiset ℕ → ℚ
  | 0, _, _ => 0
  | n + 1, g, d => dvvStep (dvvFuel n) g d

/-- **The intersection numbers** `⟨τ_{d_1} ⋯ τ_{d_n}⟩_g` of topological gravity, defined by the
DVV recursion with `⟨τ_0³⟩_0 = 1`, `⟨τ_1⟩_1 = 1/24` (see the module docstring; the identification
with `∫_{M̄_{g,n}} ψ^d` is Kontsevich's theorem, not formalized). -/
def intersectionNumber (g : ℕ) (d : Multiset ℕ) : ℚ := dvvFuel (complexity d + 1) g d

lemma complexity_cons (a : ℕ) (e : Multiset ℕ) :
    complexity (a ::ₘ e) = a + e.sum + card e + 1 := by
  simp only [complexity, sum_cons, card_cons]; ring

lemma dvvRhs_congr {F G : ℕ → Multiset ℕ → ℚ} {g a : ℕ} {e : Multiset ℕ}
    (h : ∀ g' d', complexity d' < complexity (a ::ₘ e) → F g' d' = G g' d') :
    dvvRhs F g a e = dvvRhs G g a e := by
  rw [complexity_cons] at h
  unfold dvvRhs
  congr 1
  · congr 1
    apply map_congr rfl
    intro x hx
    split_ifs with h0
    · rfl
    · congr 1
      apply h
      have h1 := sum_erase hx
      have h2 := card_erase_add_one hx
      rw [complexity_cons]
      omega
  · by_cases ha2 : 2 ≤ a
    · rw [ite_eq_left ha2, ite_eq_left ha2]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      have hr' := Finset.mem_range.1 hr
      congr 1
      congr 1
      · by_cases hg : 1 ≤ g
        · rw [ite_eq_left hg, ite_eq_left hg]
          apply h
          rw [complexity_cons]
          simp only [sum_cons, card_cons]
          omega
        · rw [ite_eq_right hg, ite_eq_right hg]
      · congr 1
        apply map_congr rfl
        intro I hI
        have hIe : I ≤ e := mem_powerset.1 hI
        have hsplit : I + (e - I) = e := add_tsub_cancel_of_le hIe
        have hs := congrArg Multiset.sum hsplit
        have hc := congrArg card hsplit
        rw [sum_add] at hs
        rw [card_add] at hc
        apply Finset.sum_congr rfl
        intro k _
        rw [h, h]
        · rw [complexity_cons]; omega
        · rw [complexity_cons]; omega
    · rw [ite_eq_right ha2, ite_eq_right ha2]

lemma dvvStep_congr {F G : ℕ → Multiset ℕ → ℚ} {g : ℕ} {d : Multiset ℕ}
    (h : ∀ g' d', complexity d' < complexity d → F g' d' = G g' d') :
    dvvStep F g d = dvvStep G g d := by
  unfold dvvStep
  split_ifs with h1 h2 h3 h4
  · rfl
  · rfl
  · rfl
  · congr 1
    apply dvvRhs_congr
    rwa [cons_erase (minInsertion_mem h4)]
  · rfl

lemma dvvFuel_eq_of_lt : ∀ (n m g : ℕ) (d : Multiset ℕ), complexity d < n → complexity d < m →
    dvvFuel n g d = dvvFuel m g d
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, m + 1, g, d, hn, hm => by
    simp only [dvvFuel]
    apply dvvStep_congr
    intro g' d' hd'
    exact dvvFuel_eq_of_lt n m g' d' (by omega) (by omega)

/-- The defining recursion of the intersection numbers. -/
theorem intersectionNumber_eq_step (g : ℕ) (d : Multiset ℕ) :
    intersectionNumber g d = dvvStep intersectionNumber g d := by
  show dvvStep (dvvFuel (complexity d)) g d = _
  apply dvvStep_congr
  intro g' d' hd'
  exact dvvFuel_eq_of_lt _ _ _ _ hd' (Nat.lt_succ_self _)

/-- **Dimension constraint**: `⟨τ_d⟩_g = 0` unless `∑ d_i = 3g - 3 + n`. -/
theorem intersectionNumber_eq_zero_of_dim {g : ℕ} {d : Multiset ℕ}
    (h : d.sum + 3 ≠ 3 * g + card d) : intersectionNumber g d = 0 := by
  rw [intersectionNumber_eq_step]; simp [dvvStep, h]

/-- **Symmetry** under permutations of the insertions (built into the multiset formulation). -/
theorem intersectionNumber_perm (g : ℕ) {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    intersectionNumber g (l₁ : Multiset ℕ) = intersectionNumber g (l₂ : Multiset ℕ) := by
  rw [Multiset.coe_eq_coe.2 h]

/-- The empty correlator vanishes (`⟨⟩_1` is unstable). -/
@[simp] theorem intersectionNumber_zero (g : ℕ) : intersectionNumber g 0 = 0 := by
  rw [intersectionNumber_eq_step]
  unfold dvvStep
  split_ifs with h1 h2 h3 <;> simp_all

/-! ## Initial values -/

/-- `⟨τ_0³⟩_0 = 1`. -/
theorem intersectionNumber_tau0_cube : intersectionNumber 0 {0, 0, 0} = 1 := by
  decide +kernel

/-- `⟨τ_1⟩_1 = 1/24`. -/
theorem intersectionNumber_tau1 : intersectionNumber 1 {1} = 1 / 24 := by
  decide +kernel

/-! ## The DVV relation -/

lemma dvvRhs_eq_zero_of_dim {g a : ℕ} {e : Multiset ℕ}
    (h : (a ::ₘ e).sum + 3 ≠ 3 * g + card (a ::ₘ e)) :
    dvvRhs intersectionNumber g a e = 0 := by
  simp only [sum_cons, card_cons] at h
  unfold dvvRhs
  rw [Multiset.sum_eq_zero, zero_add]
  · by_cases ha2 : 2 ≤ a
    · rw [ite_eq_left ha2, Finset.sum_eq_zero, mul_zero]
      intro r hr
      have hr' := Finset.mem_range.1 hr
      have hA : (if 1 ≤ g then intersectionNumber (g - 1) (r ::ₘ (a - 2 - r) ::ₘ e) else 0)
          = 0 := by
        by_cases hg : 1 ≤ g
        · rw [ite_eq_left hg]
          apply intersectionNumber_eq_zero_of_dim
          simp only [sum_cons, card_cons]
          omega
        · rw [ite_eq_right hg]
      rw [hA, zero_add, Multiset.sum_eq_zero, mul_zero]
      intro y hy
      obtain ⟨I, hI, rfl⟩ := mem_map.1 hy
      have hIe : I ≤ e := mem_powerset.1 hI
      have hsplit : I + (e - I) = e := add_tsub_cancel_of_le hIe
      have hs := congrArg Multiset.sum hsplit
      have hc := congrArg card hsplit
      rw [sum_add] at hs
      rw [card_add] at hc
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_range.1 hk
      by_cases hd1 : (r ::ₘ I).sum + 3 = 3 * k + card (r ::ₘ I)
      · rw [intersectionNumber_eq_zero_of_dim (d := (a - 2 - r) ::ₘ (e - I)), mul_zero]
        simp only [sum_cons, card_cons] at hd1 ⊢
        omega
      · rw [intersectionNumber_eq_zero_of_dim hd1, zero_mul]
    · rw [ite_eq_right ha2]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    split_ifs with h0
    · rfl
    · rw [intersectionNumber_eq_zero_of_dim, mul_zero]
      have h1 := sum_erase hx
      have h2 := card_erase_add_one hx
      simp only [sum_cons, card_cons]
      omega

/-- **The DVV (Virasoro) relation**, with the smallest insertion `a` distinguished:
`(2a+1)!! ⟨τ_a τ_e⟩_g = dvvRhs ⟨⟩ g a e`, the right side spelled out in the module docstring.
It holds for every `(g, a, e)` except the two initial values `⟨τ_0³⟩_0` and `⟨τ_1⟩_1`. -/
theorem dvv {g a : ℕ} {e : Multiset ℕ} (ha : ∀ x ∈ e, a ≤ x)
    (h₁ : ¬ (g = 0 ∧ a ::ₘ e = {0, 0, 0})) (h₂ : ¬ (g = 1 ∧ a ::ₘ e = {1})) :
    ((2 * a + 1)‼ : ℚ) * intersectionNumber g (a ::ₘ e) =
      (e.map fun x => if a + x = 0 then 0 else
          dvvCoeff a x * intersectionNumber g ((a + x - 1) ::ₘ e.erase x)).sum +
      if 2 ≤ a then
        (1 / 2 : ℚ) * ∑ r ∈ Finset.range (a - 1),
          ((2 * r + 1)‼ : ℚ) * ((2 * (a - 2 - r) + 1)‼ : ℚ) *
            ((if 1 ≤ g then intersectionNumber (g - 1) (r ::ₘ (a - 2 - r) ::ₘ e) else 0) +
              (e.powerset.map fun I => ∑ h ∈ Finset.range (g + 1),
                intersectionNumber h (r ::ₘ I) *
                  intersectionNumber (g - h) ((a - 2 - r) ::ₘ (e - I))).sum)
      else 0 := by
  change _ = dvvRhs intersectionNumber g a e
  have hpos : ((2 * a + 1)‼ : ℚ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  by_cases hdim : (a ::ₘ e).sum + 3 = 3 * g + card (a ::ₘ e)
  · have hdim' := hdim
    simp only [sum_cons, card_cons] at hdim'
    have hb1 : ¬ (card (a ::ₘ e) = 3 ∧ g = 0) := by
      rintro ⟨hc, rfl⟩
      apply h₁
      refine ⟨rfl, ?_⟩
      rw [card_cons] at hc
      have he2 : card e = 2 := by omega
      have hsum : a + e.sum = 0 := by omega
      obtain ⟨x, y, rfl⟩ := card_eq_two.1 he2
      simp only [insert_eq_cons, sum_cons, sum_singleton] at hsum
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      have ha0 : a = 0 := by omega
      subst hx hy ha0
      rfl
    have hb2 : ¬ (card (a ::ₘ e) = 1 ∧ g = 1) := by
      rintro ⟨hc, rfl⟩
      apply h₂
      refine ⟨rfl, ?_⟩
      rw [card_cons] at hc
      have he : e = 0 := card_eq_zero.1 (by omega)
      subst he
      have ha1 : a = 1 := by simp at hdim'; omega
      subst ha1
      rfl
    rw [intersectionNumber_eq_step]
    unfold dvvStep
    rw [ite_eq_left hdim, ite_eq_right hb1, ite_eq_right hb2, ite_eq_right (cons_ne_zero), minInsertion_cons ha,
      erase_cons_head]
    field_simp
  · rw [intersectionNumber_eq_zero_of_dim hdim, mul_zero]
    exact (dvvRhs_eq_zero_of_dim hdim).symm

/-! ## String and dilaton equations -/

lemma dvvCoeff_zero_left (x : ℕ) : dvvCoeff 0 x = 1 := by
  have : ((2 * x - 1)‼ : ℚ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  simp [dvvCoeff, this]

lemma dvvCoeff_one_left (x : ℕ) : dvvCoeff 1 x = 2 * x + 1 := by
  cases x with
  | zero => simp [dvvCoeff]
  | succ x =>
    have h1 : 2 * 1 + 2 * (x + 1) - 1 = (2 * x + 1) + 2 := by omega
    have h2 : 2 * (x + 1) - 1 = 2 * x + 1 := by omega
    have : ((2 * x + 1)‼ : ℚ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    rw [dvvCoeff, h1, h2, Nat.doubleFactorial_add_two]
    push_cast
    field_simp
    ring

/-- **String equation** `⟨τ_0 τ_e⟩_g = ∑_{x ∈ e} ⟨τ_{x-1} τ_{e∖x}⟩_g` (terms with `x = 0`
dropped), valid for all `(g, e)` except the initial value `⟨τ_0³⟩_0`. -/
theorem string_equation {g : ℕ} {e : Multiset ℕ} (h : ¬ (g = 0 ∧ e = {0, 0})) :
    intersectionNumber g (0 ::ₘ e) =
      (e.map fun x => if x = 0 then 0 else intersectionNumber g ((x - 1) ::ₘ e.erase x)).sum := by
  have hd := dvv (g := g) (a := 0) (e := e) (fun x _ => Nat.zero_le x)
    (by
      rintro ⟨rfl, he⟩
      exact h ⟨rfl, (cons_inj_right 0).1 (by simpa only [insert_eq_cons] using he)⟩)
    (by
      rintro ⟨_, he⟩
      have : (0 : ℕ) ∈ ({1} : Multiset ℕ) := he ▸ mem_cons_self 0 e
      simp at this)
  simpa [dvvCoeff_zero_left] using hd

/-- String equation in the stable range `2g - 2 + n > 0` (`n = #e`). -/
theorem string_equation_of_stable {g : ℕ} {e : Multiset ℕ} (h : 2 < 2 * g + card e) :
    intersectionNumber g (0 ::ₘ e) =
      (e.map fun x => if x = 0 then 0 else intersectionNumber g ((x - 1) ::ₘ e.erase x)).sum := by
  apply string_equation
  rintro ⟨rfl, rfl⟩
  simp at h

lemma sum_map_two_mul_add_one (e : Multiset ℕ) :
    (e.map fun x : ℕ => (2 * (x : ℚ) + 1)).sum = 2 * (e.sum : ℚ) + card e := by
  induction e using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]; ring

lemma dilaton_aux : ∀ (n : ℕ) {g : ℕ} {e : Multiset ℕ}, card e = n → ¬ (g = 1 ∧ e = 0) →
    intersectionNumber g (1 ::ₘ e) = (2 * (g : ℚ) - 2 + card e) * intersectionNumber g e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g e hn hge
  by_cases h0 : (0 : ℕ) ∈ e
  · -- a `τ_0` is present: commute the dilaton past the string equation
    obtain ⟨f, rfl⟩ : ∃ f, e = 0 ::ₘ f := ⟨e.erase 0, (cons_erase h0).symm⟩
    rw [cons_swap, string_equation (by
      rintro ⟨_, hf⟩
      have : (1 : ℕ) ∈ ({0, 0} : Multiset ℕ) := hf ▸ mem_cons_self 1 f
      simp at this)]
    rw [map_cons, sum_cons, ite_eq_right one_ne_zero, Nat.sub_self, erase_cons_head]
    have htail : (f.map fun x => if x = 0 then 0 else
        intersectionNumber g ((x - 1) ::ₘ (1 ::ₘ f).erase x)).sum =
        (2 * (g : ℚ) - 2 + card f) * (f.map fun x => if x = 0 then 0 else
          intersectionNumber g ((x - 1) ::ₘ f.erase x)).sum := by
      rw [← sum_map_mul_left]
      congr 1
      apply map_congr rfl
      intro x hx
      split_ifs with hx0
      · simp
      · rw [erase_cons_tail_of_mem hx, cons_swap]
        have hc : card ((x - 1) ::ₘ f.erase x) = card f := by
          rw [card_cons, card_erase_add_one hx]
        rw [ih (card ((x - 1) ::ₘ f.erase x)) (by rw [hc, ← hn, card_cons]; omega) rfl
          (by simp), hc]
    rw [htail, card_cons]
    by_cases hb : g = 0 ∧ f = {0, 0}
    · obtain ⟨rfl, rfl⟩ := hb
      simp
      ring
    · rw [← string_equation hb]
      push_cast
      ring
  · -- no `τ_0`: the DVV relation at `a = 1` is the dilaton equation
    have ha : ∀ x ∈ e, 1 ≤ x := fun x hx =>
      Nat.one_le_iff_ne_zero.2 (fun h => h0 (h ▸ hx))
    have hd := dvv (g := g) (a := 1) (e := e) ha
      (by
        rintro ⟨_, he⟩
        have : (1 : ℕ) ∈ ({0, 0, 0} : Multiset ℕ) := he ▸ mem_cons_self 1 e
        simp at this)
      (by
        rintro ⟨rfl, he⟩
        exact hge ⟨rfl, (cons_inj_right 1).1 he⟩)
    have hmap : (e.map fun x => if 1 + x = 0 then 0 else
        dvvCoeff 1 x * intersectionNumber g ((1 + x - 1) ::ₘ e.erase x)) =
        e.map fun x : ℕ => (2 * (x : ℚ) + 1) * intersectionNumber g e := by
      apply map_congr rfl
      intro x hx
      rw [ite_eq_right (by omega), dvvCoeff_one_left, show 1 + x - 1 = x by omega, cons_erase hx]
    rw [hmap, sum_map_mul_right, sum_map_two_mul_add_one] at hd
    have h3 : ((2 * 1 + 1)‼ : ℚ) = 3 := by norm_num [Nat.doubleFactorial]
    simp only [show ¬ (2 ≤ 1) by omega, ite_false, add_zero] at hd
    rw [h3] at hd
    by_cases hdim : e.sum + 3 = 3 * g + card e
    · have hq : (e.sum : ℚ) + 3 = 3 * g + card e := by exact_mod_cast hdim
      have : (e.sum : ℚ) = 3 * g + card e - 3 := by linarith
      rw [this] at hd
      linarith
    · rw [intersectionNumber_eq_zero_of_dim hdim] at hd ⊢
      linarith

/-- **Dilaton equation** `⟨τ_1 τ_e⟩_g = (2g - 2 + n) ⟨τ_e⟩_g` (`n = #e`), valid for all
`(g, e)` except the initial value `⟨τ_1⟩_1`. -/
theorem dilaton_equation {g : ℕ} {e : Multiset ℕ} (h : ¬ (g = 1 ∧ e = 0)) :
    intersectionNumber g (1 ::ₘ e) = (2 * (g : ℚ) - 2 + card e) * intersectionNumber g e :=
  dilaton_aux _ rfl h

/-- Dilaton equation in the stable range `2g - 2 + n > 0`. -/
theorem dilaton_equation_of_stable {g : ℕ} {e : Multiset ℕ} (h : 2 < 2 * g + card e) :
    intersectionNumber g (1 ::ₘ e) = (2 * (g : ℚ) - 2 + card e) * intersectionNumber g e := by
  apply dilaton_equation
  rintro ⟨rfl, rfl⟩
  simp at h

/-! ## Sample values (kernel evaluation of the recursion) -/

/-- `⟨τ_0³ τ_1⟩_0 = 1`. -/
theorem intersectionNumber_tau0_cube_tau1 : intersectionNumber 0 {0, 0, 0, 1} = 1 := by
  decide +kernel

/-- `⟨τ_0⁴ τ_2⟩_0 = 1`. -/
theorem intersectionNumber_tau0_four_tau2 : intersectionNumber 0 {0, 0, 0, 0, 2} = 1 := by
  decide +kernel

/-- `⟨τ_0³ τ_1²⟩_0 = 2`. -/
theorem intersectionNumber_tau0_cube_tau1_sq : intersectionNumber 0 {0, 0, 0, 1, 1} = 2 := by
  decide +kernel

/-- `⟨τ_0 τ_2⟩_1 = 1/24`. -/
theorem intersectionNumber_tau0_tau2 : intersectionNumber 1 {0, 2} = 1 / 24 := by
  decide +kernel

/-- `⟨τ_1²⟩_1 = 1/24`. -/
theorem intersectionNumber_tau1_sq : intersectionNumber 1 {1, 1} = 1 / 24 := by
  decide +kernel

/-- `⟨τ_4⟩_2 = 1/1152`. -/
theorem intersectionNumber_tau4 : intersectionNumber 2 {4} = 1 / 1152 := by
  decide +kernel

/-- `⟨τ_1 τ_4⟩_2 = 1/384`. -/
theorem intersectionNumber_tau1_tau4 : intersectionNumber 2 {1, 4} = 1 / 384 := by
  decide +kernel

/-- `⟨τ_2 τ_3⟩_2 = 29/5760`. -/
theorem intersectionNumber_tau2_tau3 : intersectionNumber 2 {2, 3} = 29 / 5760 := by
  decide +kernel

/-- `⟨τ_2³⟩_2 = 7/240`. -/
theorem intersectionNumber_tau2_cube : intersectionNumber 2 {2, 2, 2} = 7 / 240 := by
  decide +kernel

/-- `⟨τ_7⟩_3 = 1/82944`. -/
theorem intersectionNumber_tau7 : intersectionNumber 3 {7} = 1 / 82944 := by
  decide +kernel

end MellinAveraging.TopGrav

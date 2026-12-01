import MellinAveraging.WittenKontsevich.TwoPointExact
import MellinAveraging.TopGrav.Intersection

/-!
# Airy matrix model ↔ topological gravity: one and two boundaries

Topological-gravity side: `⟨τ_d⟩_g = TopGrav.intersectionNumber g d` (the solution of the DVV
recursion). The paper's amplitude is
`Z_{g,n}(β) = u^{2−2g−n} ∑_{|d| = 3g−3+n} ⟨τ_d⟩_g ∏_i 2^{d_i} β_i^{d_i} √β_i/√π`
(`TopGrav.amplitude_eq`); `tgCoeff g β` is this sum without the power of `u`, and `tgAmp1`,
`tgAmp2` are its `n = 1, 2` cases written out.
Matrix side: `airyDisk β u = ⟨Z_Ai(β;u)⟩`, `airyCylinder β₁ β₂ u = ⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c`.

## Main statements

* `dvv_unique`: a family `F` solving the DVV step (`F = dvvStep F`) is `intersectionNumber`.
* `WittenKontsevichAiry`: the (black-boxed) Witten–Kontsevich correspondence for the Airy
  model, stated for a connected-correlator function `conn`.

One boundary, all genera:
* `airyDisk_hasSum_genus`: `⟨Z_Ai(β;u)⟩ = ∑_{g ≥ 0} u^{1−2g} diskCoeff g β` (convergent);
  `diskCoeff_zero`: the `g = 0` term is the disk `1/(4√π β^{3/2})`;
  `diskCoeff_eq`: for `g ≥ 1`, `diskCoeff g β = (24^g g!)⁻¹ 2^{3g−2} β^{3g−2} √β/√π`.
* `diskCoeff_eq_tgAmp1_iff`: for `g ≥ 1`, `diskCoeff g = tgAmp1 g` (`= Z_{g,1}`) iff
  `⟨τ_{3g−2}⟩_g = 1/(24^g g!)`; `diskCoeff_eq_tgAmp1`: true for `g = 1, 2, 3`.

Two boundaries, all genera (`TwoPointExact`):
* `airyCylinder_hasSum`: `⟨Z_Ai Z_Ai⟩_c = ∑_{g ≥ 0} u^{−2g} cylCoeff β₁ β₂ g`; `cylCoeff_zero`:
  genus zero is the double trumpet; `cylCoeff_eq_airyTwo`: explicit Airy two-point numbers.
* `cylCoeff_eq_tgAmp2_of`: if `⟨τ_d τ_{3g−1−d}⟩_g = airyTwo g d` for all `d < 3g`, then
  `cylCoeff g = tgAmp2 g` (`= Z_{g,2}`); `airyTwo_genus_one/two/three` verify this for
  `g = 1, 2, 3` by kernel evaluation of DVV, so `cylCoeff_eq_tgAmp2` holds for `g ≤ 3`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real Nat

namespace MellinAveraging.WittenKontsevich

open MellinAveraging.Airy MellinAveraging.TopGrav

/-! ### Uniqueness of the DVV solution -/

/-- **DVV determines the intersection numbers**: a family `F g d` satisfying the DVV step
(dimension constraint, the two initial values, and the DVV relation with the smallest insertion
distinguished) is `intersectionNumber`. -/
theorem dvv_unique {F : ℕ → Multiset ℕ → ℚ} (hF : ∀ g d, F g d = dvvStep F g d) :
    F = intersectionNumber := by
  have key : ∀ n (g : ℕ) (d : Multiset ℕ), complexity d = n → F g d = intersectionNumber g d := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g d hd
      rw [hF, intersectionNumber_eq_step]
      apply dvvStep_congr
      intro g' d' hd'
      exact ih _ (hd ▸ hd') g' d' rfl
  funext g d
  exact key _ g d rfl

/-! ### Topological-gravity amplitudes and the black-boxed correspondence -/

/-- `Z_{g,n}(β)` without its power `u^{2−2g−n}`:
`∑_{|d| = 3g−3+n} ⟨τ_d⟩_g ∏_i 2^{d_i} β_i^{d_i} √β_i / √π`. This is literally the sum in
`TopGrav.amplitude_eq` (`taus d = univ.val.map d`, `boundaryWeight d β = 2^d β^d √β/√π`,
`dimM g n = 3g + n − 3`), so `amplitude g u β = u^{2−2g−n} * tgCoeff g β`. -/
def tgCoeff (g : ℕ) {n : ℕ} (β : Fin n → ℝ) : ℝ :=
  ∑ d ∈ Finset.Nat.antidiagonalTuple n (3 * g + n - 3),
    (intersectionNumber g ((Finset.univ : Finset (Fin n)).val.map d) : ℝ) *
      ∏ i, (2 : ℝ) ^ d i * β i ^ d i * √(β i) / √π

/-- **The Witten–Kontsevich correspondence for the Airy model** (Witten, Kontsevich; Okounkov
2000 for the Airy-kernel form) — the statement to be black-boxed. `conn n β u` is the connected
thermal correlator `⟨Z_Ai(β_1;u) ⋯ Z_Ai(β_n;u)⟩_c` of the Airy point process
(`conn 1 ![β] = airyDisk β`, `conn 2 ![β₁, β₂] = airyCylinder β₁ β₂`). It has an asymptotic
genus expansion `∑_g u^{2−2g−n} A_g(β)` whose stable coefficients (`2g − 2 + n > 0`) are the
topological-gravity amplitudes built from the DVV numbers; the two unstable genus-zero
coefficients (disk, cylinder) are left free here (they are `diskCoeff_zero`, `cylCoeff_zero`). -/
def WittenKontsevichAiry (conn : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (β : Fin n → ℝ), (∀ i, 0 < β i) → ∃ A : ℕ → ℝ,
    (∀ g : ℕ, 2 < 2 * g + n → A g = tgCoeff g β) ∧
    ∀ G : ℕ, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      |conn n β u - ∑ g ∈ Finset.range (G + 1), u ^ (2 - 2 * (g : ℤ) - n) * A g| ≤
        C * u ^ (-(2 * (G : ℤ) + n))

/-- `Z_{g,1}(β)` without its power of `u`: `⟨τ_{3g−2}⟩_g 2^{3g−2} β^{3g−2} √β / √π`. -/
def tgAmp1 (g : ℕ) (β : ℝ) : ℝ :=
  (intersectionNumber g {3 * g - 2} : ℝ) * 2 ^ (3 * g - 2) * β ^ (3 * g - 2) * √β / √π

/-- `Z_{g,2}(β₁, β₂)` without its power of `u`:
`∑_{d₁+d₂ = 3g−1} ⟨τ_{d₁}τ_{d₂}⟩_g 2^{3g−1} β₁^{d₁} β₂^{d₂} √(β₁β₂) / π`. -/
def tgAmp2 (g : ℕ) (β₁ β₂ : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (3 * g),
    (intersectionNumber g {d, 3 * g - 1 - d} : ℝ) * 2 ^ (3 * g - 1) * β₁ ^ d *
      β₂ ^ (3 * g - 1 - d) * √(β₁ * β₂) / π

/-! ### One boundary, all genera -/

/-- The genus-`g` coefficient of `⟨Z_Ai(β;u)⟩` (of `u^{1−2g}`): `(β³/3)^g/g! · 1/(4√π β^{3/2})`. -/
def diskCoeff (g : ℕ) (β : ℝ) : ℝ := (β ^ 3 / 3) ^ g / g ! * (1 / (4 * √π * β ^ ((3 : ℝ) / 2)))

/-- **Genus expansion of the disk**: `⟨Z_Ai(β;u)⟩ = ∑_{g ≥ 0} u^{1−2g} diskCoeff g β`. -/
theorem airyDisk_hasSum_genus {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasSum (fun g : ℕ => u * (u ^ 2)⁻¹ ^ g * diskCoeff g β) (airyDisk β u) := by
  convert airyDisk_hasSum hβ hu using 1
  ext g
  unfold diskCoeff
  ring

/-- The genus-zero coefficient is the disk `1/(4√π β^{3/2})`. -/
theorem diskCoeff_zero (β : ℝ) : diskCoeff 0 β = 1 / (4 * √π * β ^ ((3 : ℝ) / 2)) := by
  simp [diskCoeff]

/-- For `g ≥ 1` the disk coefficient has the topological-gravity form with `⟨τ_{3g−2}⟩_g`
replaced by `1/(24^g g!)`. -/
theorem diskCoeff_eq {g : ℕ} (hg : 1 ≤ g) {β : ℝ} (hβ : 0 < β) :
    diskCoeff g β = (1 / (24 ^ g * g !) : ℝ) * 2 ^ (3 * g - 2) * β ^ (3 * g - 2) * √β / √π := by
  unfold diskCoeff
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have h3 : 3 * (k + 1) - 2 = 3 * k + 1 := by omega
  rw [h3]
  have hb32 : β ^ ((3 : ℝ) / 2) = β * √β := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hβ, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hb32]
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ β = t ^ 2 :=
    ⟨√β, Real.sqrt_pos.mpr hβ, (Real.sq_sqrt hβ.le).symm⟩
  rw [Real.sqrt_sq ht.le,
    show (24 : ℝ) ^ (k + 1) = 3 ^ (k + 1) * 8 ^ (k + 1) by rw [← mul_pow]; norm_num,
    show (2 : ℝ) ^ (3 * k + 1) = 2 * 8 ^ k by rw [pow_succ, pow_mul, mul_comm]; norm_num]
  have hp0 : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have h13 : (1 / 3 : ℝ) ^ k * 3 ^ k = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination (t ^ 6 * t ^ (k * 6) * 8 ^ k * 8) * h13

/-- **One boundary**: for `g ≥ 1`, the genus-`g` Airy coefficient equals the topological-gravity
amplitude `Z_{g,1}` iff `⟨τ_{3g−2}⟩_g = 1/(24^g g!)`. -/
theorem diskCoeff_eq_tgAmp1_iff {g : ℕ} (hg : 1 ≤ g) {β : ℝ} (hβ : 0 < β) :
    diskCoeff g β = tgAmp1 g β ↔ intersectionNumber g {3 * g - 2} = 1 / (24 ^ g * g !) := by
  rw [diskCoeff_eq hg hβ, tgAmp1]
  have hne : (2 : ℝ) ^ (3 * g - 2) * β ^ (3 * g - 2) * √β / √π ≠ 0 := by
    have : 0 < √β := Real.sqrt_pos.mpr hβ
    have : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have e1 : ∀ x : ℝ, x * 2 ^ (3 * g - 2) * β ^ (3 * g - 2) * √β / √π =
      x * (2 ^ (3 * g - 2) * β ^ (3 * g - 2) * √β / √π) := fun x => by ring
  rw [e1, e1, mul_left_inj' hne]
  constructor
  · intro h
    have h' : ((1 / (24 ^ g * g !) : ℚ) : ℝ) = (intersectionNumber g {3 * g - 2} : ℝ) := by
      push_cast; exact h
    exact_mod_cast h'.symm
  · intro h
    rw [h]
    push_cast
    ring

/-- **One boundary, genera 1, 2, 3**: `diskCoeff g = Z_{g,1}` (`⟨τ_1⟩_1 = 1/24`,
`⟨τ_4⟩_2 = 1/1152`, `⟨τ_7⟩_3 = 1/82944` from the DVV recursion). -/
theorem diskCoeff_eq_tgAmp1 {g : ℕ} (hg1 : 1 ≤ g) (hg3 : g ≤ 3) {β : ℝ} (hβ : 0 < β) :
    diskCoeff g β = tgAmp1 g β := by
  rw [diskCoeff_eq_tgAmp1_iff hg1 hβ]
  interval_cases g
  · rw [intersectionNumber_tau1]; norm_num
  · rw [show 3 * 2 - 2 = 4 by rfl, intersectionNumber_tau4]; norm_num [Nat.factorial]
  · rw [show 3 * 3 - 2 = 7 by rfl, intersectionNumber_tau7]; norm_num [Nat.factorial]

/-! ### Two boundaries, all genera -/

/-- **Two boundaries, genus `g ≥ 1`, reduced to numbers**: if the DVV two-point numbers agree with
the Airy two-point numbers, `⟨τ_d τ_{3g−1−d}⟩_g = airyTwo g d` for all `d < 3g`, then the
genus-`g` connected two-boundary Airy coefficient is the topological-gravity amplitude `Z_{g,2}`. -/
theorem cylCoeff_eq_tgAmp2_of {g : ℕ} (hg : 1 ≤ g)
    (h : ∀ d, d < 3 * g → intersectionNumber g {d, 3 * g - 1 - d} = airyTwo g d)
    {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : 0 < β₂) :
    cylCoeff β₁ β₂ g = tgAmp2 g β₁ β₂ := by
  rw [cylCoeff_eq_airyTwo hg h₁ h₂, tgAmp2]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [h d (Finset.mem_range.mp hd)]

/-- DVV two-point numbers = Airy two-point numbers in genus 1 (kernel evaluation). -/
theorem airyTwo_genus_one :
    ∀ d, d < 3 * 1 → intersectionNumber 1 {d, 3 * 1 - 1 - d} = airyTwo 1 d := by
  decide +kernel

/-- DVV two-point numbers = Airy two-point numbers in genus 2 (kernel evaluation). -/
theorem airyTwo_genus_two :
    ∀ d, d < 3 * 2 → intersectionNumber 2 {d, 3 * 2 - 1 - d} = airyTwo 2 d := by
  decide +kernel

/-- DVV two-point numbers = Airy two-point numbers in genus 3 (kernel evaluation). -/
theorem airyTwo_genus_three :
    ∀ d, d < 3 * 3 → intersectionNumber 3 {d, 3 * 3 - 1 - d} = airyTwo 3 d := by
  decide +kernel

/-- **Two boundaries, genera 1, 2, 3**: the `u^{−2g}` coefficient of the connected two-boundary
Airy amplitude `⟨Z_Ai(β₁;u) Z_Ai(β₂;u)⟩_c` is the topological-gravity amplitude `Z_{g,2}`. -/
theorem cylCoeff_eq_tgAmp2 {g : ℕ} (hg1 : 1 ≤ g) (hg3 : g ≤ 3) {β₁ β₂ : ℝ}
    (h₁ : 0 < β₁) (h₂ : 0 < β₂) :
    cylCoeff β₁ β₂ g = tgAmp2 g β₁ β₂ := by
  interval_cases g
  · exact cylCoeff_eq_tgAmp2_of le_rfl airyTwo_genus_one h₁ h₂
  · exact cylCoeff_eq_tgAmp2_of (by norm_num) airyTwo_genus_two h₁ h₂
  · exact cylCoeff_eq_tgAmp2_of (by norm_num) airyTwo_genus_three h₁ h₂

end MellinAveraging.WittenKontsevich

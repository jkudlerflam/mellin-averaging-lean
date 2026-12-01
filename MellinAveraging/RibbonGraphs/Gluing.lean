import MellinAveraging.RibbonGraphs.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Algebra.BigOperators.Fin

/-!
# Polygon gluings: a normal form for ribbon graphs, classification and finiteness

Every ribbon graph with `n` labelled faces is isomorphic to one obtained by gluing `n` polygons:
the half-edges are `Poly q = Σ i : Fin n, Fin (q i + 1)` (face `i` is a `(q i + 1)`-gon),
the face permutation is the rotation `rot q : (i, j) ↦ (i, j + 1)` and the edges are given by a
fixed-point-free involution `σ` of `Poly q` (the gluing of the sides). The vertex rotation is
then `σ₀ = σ * (rot q)⁻¹`. This is `glue σ`.

Main results:
* `exists_iso_glue`: every ribbon graph is isomorphic to a polygon gluing (with `q i + 1` the
  number of sides of face `i`).
* `eq_of_iso_glue`: isomorphic gluings have the same face sizes.
* `glue_iso_iff`: two gluings of the same polygons are isomorphic iff they are conjugate under
  the group `RotGroup q = ∏ᵢ ℤ/(qᵢ+1)` of independent rotations of the polygons.
* `autEquivStabilizer`: `Aut (glue σ) ≃ stabilizer (RotGroup q) σ`.
* `card_fpf`: the number of fixed-point-free involutions of a set of size `2E` is
  `(2E)! / (2^E E!)`; together with an explicit (computable) enumeration `fpfFinset` of the
  perfect matchings of `Poly q` this gives a cheap way to evaluate sums over all gluings.
* `orbit_sum`: the orbit–stabilizer identity
  `(1/|G|) ∑ₓ F x = ∑_{orbits ω} F ω / |Stab ω|`.
* `IsoClasses g n`, `IsoClassesTriv g n`: the (finite) types of isomorphism classes, with
  `isoClasses_exists` / `isoClasses_unique` (every valid ribbon graph is isomorphic to exactly
  one representative); `card_isoClasses_finite`.
-/

set_option linter.unusedSectionVars false

namespace MellinAveraging.RibbonGraphs

open Equiv Equiv.Perm Finset Function RibbonGraph
open Fin.NatCast

variable {n : ℕ}

/-! ## Polygons and their rotation -/

/-- Half-edges of `n` polygons; the `i`-th polygon has `q i + 1` sides. -/
abbrev Poly (q : Fin n → ℕ) := Σ i : Fin n, Fin (q i + 1)

/-- Rotation of every polygon by one step. -/
def rot (q : Fin n → ℕ) : Perm (Poly q) := Equiv.sigmaCongrRight fun _ => Equiv.addRight 1

lemma rot_apply (q : Fin n → ℕ) (i : Fin n) (j : Fin (q i + 1)) :
    rot q ⟨i, j⟩ = ⟨i, j + 1⟩ := rfl

lemma rot_pow_apply (q : Fin n → ℕ) (i : Fin n) (j : Fin (q i + 1)) (k : ℕ) :
    (rot q ^ k) ⟨i, j⟩ = ⟨i, j + (k : Fin (q i + 1))⟩ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, rot_apply, Nat.cast_succ, add_assoc]

lemma rot_pow_fst (q : Fin n → ℕ) (x : Poly q) (k : ℕ) : ((rot q ^ k) x).1 = x.1 := by
  obtain ⟨i, j⟩ := x; rw [rot_pow_apply]

lemma rot_sameCycle_iff (q : Fin n → ℕ) (x y : Poly q) : (rot q).SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← hk, rot_pow_fst]
  · obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := y
    rintro (rfl : i = i')
    refine ⟨((j' - j : Fin (q i + 1)) : ℕ), ?_⟩
    rw [zpow_natCast, rot_pow_apply, Fin.cast_val_eq_self, add_sub_cancel]

lemma card_poly (q : Fin n → ℕ) : Fintype.card (Poly q) = ∑ i, (q i + 1) := by
  simp [Fintype.card_sigma]

/-! ## Gluings -/

/-- Fixed-point-free involutions of the polygon sides (= gluing patterns). -/
abbrev FPF (q : Fin n → ℕ) := {σ : Perm (Poly q) // ∀ h, σ (σ h) = h ∧ σ h ≠ h}

/-- The ribbon graph obtained by gluing the polygons according to `σ`. -/
def glue {q : Fin n → ℕ} (σ : FPF q) : RibbonGraph (Poly q) n where
  σ₀ := σ.1 * (rot q)⁻¹
  σ₁ := σ.1
  σ₁_invol h := (σ.2 h).1
  σ₁_ne h := (σ.2 h).2
  face := Sigma.fst
  face_eq_iff h h' := by
    have : (σ.1 * (rot q)⁻¹)⁻¹ * σ.1 = rot q := by
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [this, rot_sameCycle_iff]
  face_surj i := ⟨⟨i, 0⟩, rfl⟩

@[simp] lemma glue_σ₁ {q : Fin n → ℕ} (σ : FPF q) : (glue σ).σ₁ = σ.1 := rfl
@[simp] lemma glue_face {q : Fin n → ℕ} (σ : FPF q) : (glue σ).face = Sigma.fst := rfl
lemma glue_σ₀ {q : Fin n → ℕ} (σ : FPF q) : (glue σ).σ₀ = σ.1 * (rot q)⁻¹ := rfl

lemma glue_σ₂ {q : Fin n → ℕ} (σ : FPF q) : (glue σ).σ₂ = rot q := by
  simp only [σ₂, glue_σ₀, glue_σ₁]
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-! ## The rotation group -/

/-- Independent rotations of the polygons. -/
abbrev RotGroup (q : Fin n → ℕ) := Multiplicative (∀ i, Fin (q i + 1))

/-- Translation `(i, j) ↦ (i, c i + j)`. -/
def transl {q : Fin n → ℕ} (c : ∀ i, Fin (q i + 1)) : Perm (Poly q) :=
  Equiv.sigmaCongrRight fun i => Equiv.addLeft (c i)

lemma transl_apply {q : Fin n → ℕ} (c : ∀ i, Fin (q i + 1)) (i : Fin n) (j : Fin (q i + 1)) :
    transl c ⟨i, j⟩ = ⟨i, c i + j⟩ := rfl

lemma transl_fst {q : Fin n → ℕ} (c : ∀ i, Fin (q i + 1)) (x : Poly q) : (transl c x).1 = x.1 :=
  rfl

lemma transl_add {q : Fin n → ℕ} (c d : ∀ i, Fin (q i + 1)) :
    transl (c + d) = transl c * transl d := by
  refine Equiv.ext fun ⟨i, j⟩ => ?_
  simp [transl_apply, add_assoc]

lemma transl_zero (q : Fin n → ℕ) : transl (0 : ∀ i, Fin (q i + 1)) = 1 := by
  refine Equiv.ext fun ⟨i, j⟩ => ?_
  simp [transl_apply]

lemma transl_rot {q : Fin n → ℕ} (c : ∀ i, Fin (q i + 1)) (x : Poly q) :
    transl c (rot q x) = rot q (transl c x) := by
  obtain ⟨i, j⟩ := x
  simp only [rot_apply, transl_apply, add_assoc]

lemma transl_injective (q : Fin n → ℕ) : Function.Injective (transl (q := q)) := by
  intro c d h
  funext i
  have := congrArg (fun φ : Perm (Poly q) => φ ⟨i, 0⟩) h
  simp only [transl_apply, add_zero, Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact this

/-- Translation as a group homomorphism. -/
def translHom (q : Fin n → ℕ) : RotGroup q →* Perm (Poly q) where
  toFun c := transl (Multiplicative.toAdd c)
  map_one' := transl_zero q
  map_mul' c d := transl_add _ _

lemma translHom_apply (q : Fin n → ℕ) (c : RotGroup q) :
    translHom q c = transl (Multiplicative.toAdd c) := rfl

lemma card_rotGroup (q : Fin n → ℕ) : Fintype.card (RotGroup q) = ∏ i, (q i + 1) := by
  simp [RotGroup, Fintype.card_pi]

/-- Conjugation of a fixed-point-free involution by a permutation. -/
def conjFPF {q : Fin n → ℕ} (τ : Perm (Poly q)) (σ : FPF q) : FPF q :=
  ⟨τ * σ.1 * τ⁻¹, fun h => by
    refine ⟨by simp [(σ.2 _).1], ?_⟩
    simp only [Perm.mul_apply]
    intro hh
    apply (σ.2 (τ⁻¹ h)).2
    rw [Perm.eq_inv_iff_eq]
    exact hh⟩

instance (q : Fin n → ℕ) : MulAction (RotGroup q) (FPF q) where
  smul c σ := conjFPF (translHom q c) σ
  one_smul σ := by
    apply Subtype.ext
    show translHom q 1 * σ.1 * (translHom q 1)⁻¹ = σ.1
    simp
  mul_smul c d σ := by
    apply Subtype.ext
    show translHom q (c * d) * σ.1 * (translHom q (c * d))⁻¹ =
      translHom q c * (translHom q d * σ.1 * (translHom q d)⁻¹) * (translHom q c)⁻¹
    simp only [map_mul, mul_inv_rev]
    group

lemma smul_val {q : Fin n → ℕ} (c : RotGroup q) (σ : FPF q) :
    (c • σ).1 = translHom q c * σ.1 * (translHom q c)⁻¹ := rfl

/-- A self-map of the polygons preserving the face labels and commuting with the rotation is a
translation. -/
lemma exists_transl_of_comm {q : Fin n → ℕ} (φ : Poly q → Poly q) (hfst : ∀ x, (φ x).1 = x.1)
    (hrot : ∀ x, φ (rot q x) = rot q (φ x)) : ∃ c, ∀ x, φ x = transl c x := by
  have h0 : ∀ i, ∃ a : Fin (q i + 1), φ ⟨i, 0⟩ = ⟨i, a⟩ := by
    intro i
    have := hfst ⟨i, 0⟩
    revert this
    generalize φ ⟨i, 0⟩ = y
    obtain ⟨i', a⟩ := y
    rintro (rfl : i' = i)
    exact ⟨a, rfl⟩
  choose c hc using h0
  have hpow : ∀ (k : ℕ) x, φ ((rot q ^ k) x) = (rot q ^ k) (φ x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro x; rw [pow_succ', Perm.mul_apply, hrot, ih, Perm.mul_apply]
  refine ⟨c, fun ⟨i, j⟩ => ?_⟩
  have hj : (⟨i, j⟩ : Poly q) = (rot q ^ (j : ℕ)) ⟨i, 0⟩ := by
    rw [rot_pow_apply, Fin.cast_val_eq_self, zero_add]
  rw [transl_apply]
  conv_lhs => rw [hj]
  rw [hpow, hc, rot_pow_apply, Fin.cast_val_eq_self]

/-! ## Classification of gluings -/

/-- Translations by elements of the rotation group are isomorphisms of gluings. -/
def isoOfSmul {q : Fin n → ℕ} (c : RotGroup q) (σ : FPF q) : Iso (glue σ) (glue (c • σ)) where
  toEquiv := translHom q c
  map_σ₁ h := by
    simp only [glue_σ₁, smul_val, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  map_σ₀ h := by
    have hr : ∀ x, translHom q c ((rot q)⁻¹ x) = (rot q)⁻¹ (translHom q c x) := by
      intro x
      rw [eq_comm, Perm.inv_eq_iff_eq, translHom_apply, ← transl_rot (Multiplicative.toAdd c)]
      simp
    simp only [glue_σ₀, smul_val, Perm.mul_apply]
    rw [← hr]
    simp only [Perm.coe_inv, Equiv.symm_apply_apply]
  map_face h := transl_fst (Multiplicative.toAdd c) h

/-- If `φ` commutes with a gluing `σ` (as a function equal to a translation), conjugating `σ` by
the translation gives back the image gluing. -/
lemma conj_eq_of_comm {q : Fin n → ℕ} {σ τ : FPF q} (φ : Poly q ≃ Poly q)
    (hφ : ∀ h, φ (σ.1 h) = τ.1 (φ h)) (c : ∀ i, Fin (q i + 1)) (hc : ∀ x, φ x = transl c x) :
    Multiplicative.ofAdd c • σ = τ := by
  apply Subtype.ext
  rw [smul_val]
  refine Equiv.ext fun x => ?_
  simp only [Perm.mul_apply, translHom_apply, toAdd_ofAdd]
  have hinv : (transl c)⁻¹ x = φ.symm x := by
    rw [Perm.inv_eq_iff_eq, ← hc, Equiv.apply_symm_apply]
  rw [hinv, ← hc, hφ, Equiv.apply_symm_apply]

theorem glue_iso_iff {q : Fin n → ℕ} (σ τ : FPF q) :
    Nonempty (Iso (glue σ) (glue τ)) ↔ ∃ c : RotGroup q, c • σ = τ := by
  constructor
  · rintro ⟨e⟩
    have hrot : ∀ x, e.toEquiv (rot q x) = rot q (e.toEquiv x) := by
      intro x
      have := e.map_σ₂ x
      rwa [glue_σ₂, glue_σ₂] at this
    obtain ⟨c, hc⟩ := exists_transl_of_comm e.toEquiv (fun x => e.map_face x) hrot
    exact ⟨Multiplicative.ofAdd c, conj_eq_of_comm e.toEquiv (fun h => e.map_σ₁ h) c hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨isoOfSmul c σ⟩

/-- Isomorphic gluings have the same face sizes. -/
theorem eq_of_iso_glue {q q' : Fin n → ℕ} {σ : FPF q} {τ : FPF q'}
    (e : Iso (glue σ) (glue τ)) : q = q' := by
  funext i
  have h1 : Fintype.card {x : Poly q // x.1 = i} = q i + 1 := by
    rw [Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]
  have h2 : Fintype.card {x : Poly q' // x.1 = i} = q' i + 1 := by
    rw [Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]
  have h3 : Fintype.card {x : Poly q // x.1 = i} = Fintype.card {x : Poly q' // x.1 = i} :=
    Fintype.card_congr (e.toEquiv.subtypeEquiv fun x => by
      have := e.map_face x
      simp only [glue_face] at this
      rw [this])
  omega

lemma aut_comm_rot {q : Fin n → ℕ} {σ : FPF q} {φ : Perm (Poly q)} (hφ : φ ∈ (glue σ).Aut)
    (x : Poly q) : φ (rot q x) = rot q (φ x) := by
  have h := Iso.map_σ₂ (⟨φ, hφ.1, hφ.2.1, hφ.2.2⟩ : Iso (glue σ) (glue σ)) x
  rw [glue_σ₂] at h
  exact h

/-- The rotation underlying an automorphism of a gluing. -/
noncomputable def autToRot {q : Fin n → ℕ} {σ : FPF q} (φ : (glue σ).Aut) : ∀ i, Fin (q i + 1) :=
  Classical.choose (exists_transl_of_comm φ.1 φ.2.2.2 (aut_comm_rot φ.2))

lemma autToRot_spec {q : Fin n → ℕ} {σ : FPF q} (φ : (glue σ).Aut) (x : Poly q) :
    φ.1 x = transl (autToRot φ) x :=
  Classical.choose_spec (exists_transl_of_comm φ.1 φ.2.2.2 (aut_comm_rot φ.2)) x

lemma translHom_mem_aut {q : Fin n → ℕ} {σ : FPF q} (c : RotGroup q) (hc : c • σ = σ) :
    translHom q c ∈ (glue σ).Aut := by
  have h1 := congrArg Subtype.val hc
  rw [smul_val] at h1
  have hcomm : ∀ h, translHom q c (σ.1 h) = σ.1 (translHom q c h) := by
    intro h
    conv_rhs => rw [← h1]
    simp only [Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  have hr : ∀ x, translHom q c ((rot q)⁻¹ x) = (rot q)⁻¹ (translHom q c x) := by
    intro x
    rw [eq_comm, Perm.inv_eq_iff_eq, translHom_apply, ← transl_rot (Multiplicative.toAdd c)]
    simp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [glue_σ₀, Perm.mul_apply, hcomm, hr]
  · exact hcomm h
  · exact transl_fst (Multiplicative.toAdd c) h

/-- The automorphism group of a gluing is the stabilizer in the rotation group. -/
noncomputable def autEquivStabilizer {q : Fin n → ℕ} (σ : FPF q) :
    (glue σ).Aut ≃ MulAction.stabilizer (RotGroup q) σ where
  toFun φ := ⟨Multiplicative.ofAdd (autToRot φ), MulAction.mem_stabilizer_iff.2
    (conj_eq_of_comm φ.1 (fun h => φ.2.2.1 h) _ (autToRot_spec φ))⟩
  invFun c := ⟨translHom q c.1, translHom_mem_aut c.1 (MulAction.mem_stabilizer_iff.1 c.2)⟩
  left_inv φ := by
    apply Subtype.ext
    refine Equiv.ext fun x => ?_
    simp only [translHom_apply, toAdd_ofAdd]
    exact (autToRot_spec φ x).symm
  right_inv c := by
    apply Subtype.ext
    simp only
    have : autToRot (σ := σ) ⟨translHom q c.1,
        translHom_mem_aut c.1 (MulAction.mem_stabilizer_iff.1 c.2)⟩ = Multiplicative.toAdd c.1 := by
      apply transl_injective q
      refine Equiv.ext fun x => ?_
      rw [← autToRot_spec]
      rfl
    rw [this]
    rfl

lemma card_aut_glue {q : Fin n → ℕ} (σ : FPF q) :
    Nat.card (glue σ).Aut = Nat.card (MulAction.stabilizer (RotGroup q) σ) :=
  Nat.card_congr (autEquivStabilizer σ)

/-! ## Every ribbon graph is a gluing -/

section Normalize

variable {H : Type*} [Fintype H] [DecidableEq H] (Γ : RibbonGraph H n)

lemma face_iterate_σ₂ (k : ℕ) (h : H) : Γ.face (Γ.σ₂^[k] h) = Γ.face h := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Γ.face_σ₂, ih]

lemma cycleLen_σ₂_eq (h : H) :
    cycleLen Γ.σ₂ h = Fintype.card {x // Γ.face x = Γ.face h} := by
  rw [cycleLen, Fintype.card_subtype]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  rw [Γ.face_eq_iff']
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Every ribbon graph with `n` labelled faces is isomorphic to a polygon gluing, the `i`-th
polygon having as many sides as the `i`-th face. -/
theorem exists_iso_glue : ∃ (q : Fin n → ℕ) (σ : FPF q), Nonempty (Iso (glue σ) Γ) ∧
    ∀ i, q i + 1 = Fintype.card {x // Γ.face x = i} := by
  choose r hr using Γ.face_surj
  set p : Fin n → ℕ := fun i => Fintype.card {x // Γ.face x = i} with hp
  have hppos : ∀ i, 0 < p i := fun i => Fintype.card_pos_iff.2 ⟨⟨r i, hr i⟩⟩
  set q : Fin n → ℕ := fun i => p i - 1 with hq
  have hqp : ∀ i, q i + 1 = p i := fun i => by simp only [hq]; have := hppos i; omega
  have hper : ∀ i, minimalPeriod Γ.σ₂ (r i) = q i + 1 := by
    intro i
    rw [← cycleLen_eq_minimalPeriod, cycleLen_σ₂_eq, hr, hqp]
  let e : Poly q → H := fun x => Γ.σ₂^[x.2.val] (r x.1)
  have he_face : ∀ x, Γ.face (e x) = x.1 := by
    rintro ⟨i, j⟩; simp only [e, face_iterate_σ₂, hr]
  have he_inj : Function.Injective e := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := by
      have h1 := he_face ⟨i, j⟩
      have h2 := he_face ⟨i', j'⟩
      rw [h] at h1
      exact h1.symm.trans h2
    subst hi
    have hj : j.val = j'.val := by
      have hlt : ∀ k : Fin (q i + 1), k.val ∈ Set.Iio (minimalPeriod Γ.σ₂ (r i)) := by
        intro k; rw [hper]; exact k.isLt
      exact iterate_injOn_Iio_minimalPeriod (hlt j) (hlt j') h
    rw [Fin.ext hj]
  have hcard : Fintype.card (Poly q) = Fintype.card H := by
    rw [card_poly, ← Fintype.card_congr (Equiv.sigmaFiberEquiv Γ.face), Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ => hqp i
  have he_bij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).2 ⟨he_inj, hcard⟩
  let E : Poly q ≃ H := Equiv.ofBijective e he_bij
  have hE : ∀ x, E x = e x := fun _ => rfl
  let σ : FPF q := ⟨(E.trans Γ.σ₁).trans E.symm, fun x => by
    refine ⟨by simp [Γ.σ₁_invol], ?_⟩
    simp only [Equiv.trans_apply, ne_eq]
    rw [Equiv.symm_apply_eq]
    exact Γ.σ₁_ne _⟩
  have hErot : ∀ x, E (rot q x) = Γ.σ₂ (E x) := by
    rintro ⟨i, j⟩
    simp only [hE, e, rot_apply]
    rw [← Function.iterate_succ_apply' Γ.σ₂, ← iterate_mod_minimalPeriod_eq (n := j.val + 1),
      hper, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  refine ⟨q, σ, ⟨⟨E, fun x => ?_, fun x => ?_, fun x => ?_⟩⟩, hqp⟩
  · -- vertex rotations correspond
    show E (σ.1 ((rot q)⁻¹ x)) = Γ.σ₀ (E x)
    have h1 : E ((rot q)⁻¹ x) = Γ.σ₂⁻¹ (E x) := by
      rw [Perm.eq_inv_iff_eq, ← hErot]
      simp
    simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, h1]
    rw [Γ.σ₀_eq, Perm.mul_apply]
  · show E (E.symm (Γ.σ₁ (E x))) = Γ.σ₁ (E x)
    exact E.apply_symm_apply _
  · exact he_face x

end Normalize

/-! ## Fixed-point-free involutions: counting and explicit enumeration -/

section FPFCount

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number `(2E)! / (2^E E!)` of perfect matchings of a set of size `m = 2E` (zero for odd
`m`). -/
def fpfCount (m : ℕ) : ℕ :=
  if Even m then Nat.factorial m / (2 ^ (m / 2) * Nat.factorial (m / 2)) else 0

lemma isFPF_iff_cycleType (σ : Perm α) (E : ℕ) (hE : Fintype.card α = 2 * E) :
    (∀ h, σ (σ h) = h ∧ σ h ≠ h) ↔ σ.cycleType = Multiset.replicate E 2 := by
  constructor
  · intro hσ
    have hsq : σ ^ 2 = 1 := by
      ext x; simp [sq, (hσ x).1]
    have hdvd : ∀ k ∈ σ.cycleType, k = 2 := by
      intro k hk
      have h1 : k ∣ 2 := (dvd_of_mem_cycleType hk).trans (orderOf_dvd_of_pow_eq_one hsq)
      have h2 := two_le_of_mem_cycleType hk
      have := Nat.le_of_dvd two_pos h1
      omega
    have hsupp : σ.support = univ := by
      ext x; simp [Perm.mem_support, (hσ x).2]
    have hsum := sum_cycleType σ
    rw [hsupp, card_univ, hE] at hsum
    rw [Multiset.eq_replicate]
    refine ⟨?_, hdvd⟩
    have : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 :=
      Multiset.eq_replicate.2 ⟨rfl, hdvd⟩
    rw [this, Multiset.sum_replicate, smul_eq_mul] at hsum
    omega
  · intro hct
    have hsq : σ ^ 2 = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, hct, Multiset.lcm_dvd]
      intro b hb
      rw [Multiset.eq_of_mem_replicate hb]
    have hsupp : σ.support = univ := by
      apply Finset.eq_univ_of_card
      rw [← sum_cycleType, hct, Multiset.sum_replicate, smul_eq_mul, hE, mul_comm]
    intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (fun τ : Perm α => τ h) hsq
      simpa [sq] using this
    · have : h ∈ σ.support := hsupp ▸ mem_univ h
      exact Perm.mem_support.1 this

lemma card_eq_two_mul_of_fpf (σ : Perm α) (hσ : ∀ h, σ (σ h) = h ∧ σ h ≠ h) :
    Fintype.card α = 2 * numCycles σ := by
  have h := numCycles_eq_sum σ
  have h2 : ∀ x, cycleLen σ x = 2 := fun x => cycleLen_eq_two_of_invol (hσ x).1 (hσ x).2
  simp only [h2, Finset.sum_const, card_univ, nsmul_eq_mul] at h
  have : (Fintype.card α : ℚ) = 2 * numCycles σ := by rw [h]; ring
  exact_mod_cast this

/-- The number of fixed-point-free involutions of a finite set of size `m` is `fpfCount m`. -/
theorem card_fpf :
    Fintype.card {σ : Perm α // ∀ h, σ (σ h) = h ∧ σ h ≠ h} = fpfCount (Fintype.card α) := by
  rw [fpfCount]
  split_ifs with hev
  · obtain ⟨E, hE⟩ := hev
    have hE' : Fintype.card α = 2 * E := by omega
    rw [Fintype.card_subtype]
    rw [Finset.filter_congr (fun σ _ => isFPF_iff_cycleType σ E hE')]
    rw [card_of_cycleType]
    have hsum : (Multiset.replicate E 2).sum = 2 * E := by
      rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
    rw [ite_eq_left_iff.2 (fun h => absurd ⟨by rw [hsum, hE'], fun a ha => (Multiset.eq_of_mem_replicate ha).ge⟩ h)]
    rw [hsum, hE', Nat.sub_self, Nat.factorial_zero, one_mul, Multiset.prod_replicate]
    have h2 : 2 * E / 2 = E := by omega
    rw [h2]
    congr 2
    rcases Nat.eq_zero_or_pos E with rfl | hpos
    · simp
    · rw [Multiset.toFinset_replicate, if_neg (by omega), Finset.prod_singleton,
        Multiset.count_replicate_self]
  · rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨σ, hσ⟩
    exact hev ⟨numCycles σ, by rw [card_eq_two_mul_of_fpf σ hσ]; ring⟩

end FPFCount

/-- All perfect matchings of a list, as lists of pairs (`fuel` bounds the recursion). -/
def matchingsAux {β : Type*} [DecidableEq β] : ℕ → List β → List (List (β × β))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | k + 1, a :: l => l.flatMap fun b => (matchingsAux k (l.erase b)).map ((a, b) :: ·)

/-- The partner of `x` in a matching (or `x` itself). -/
def partner {β : Type*} [DecidableEq β] : List (β × β) → β → β
  | [], x => x
  | (a, b) :: m, x => if x = a then b else if x = b then a else partner m x

/-- Decode a matching into a fixed-point-free involution (if it is one). -/
def decodeMatching (q : Fin n → ℕ) (m : List (Poly q × Poly q)) : Option (FPF q) :=
  if h : ∀ x, partner m (partner m x) = x ∧ partner m x ≠ x then
    some ⟨⟨partner m, partner m, fun x => (h x).1, fun x => (h x).1⟩, h⟩
  else none

/-- An explicit list of the half-edges of `Poly q`. -/
def polyList (q : Fin n → ℕ) : List (Poly q) :=
  (List.finRange n).flatMap fun i => (List.finRange (q i + 1)).map fun j => ⟨i, j⟩

/-- An explicit (computable, cheap) enumeration of gluing patterns. -/
def fpfFinset (q : Fin n → ℕ) : Finset (FPF q) :=
  ((matchingsAux (polyList q).length (polyList q)).filterMap (decodeMatching q)).toFinset

/-- If the explicit enumeration has the right cardinality, it is everything. -/
lemma fpfFinset_eq_univ (q : Fin n → ℕ)
    (h : (fpfFinset q).card = fpfCount (∑ i, (q i + 1))) : fpfFinset q = univ := by
  apply Finset.eq_univ_of_card
  rw [h, card_fpf, card_poly]

/-! ## Orbit–stabilizer -/

/-- `(1/|G|) ∑ₓ F x = ∑_{orbits} F / |Stab|` for an invariant function. -/
theorem orbit_sum {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    [Fintype (MulAction.orbitRel.Quotient G X)] (F : X → ℚ) (hF : ∀ (g : G) x, F (g • x) = F x) :
    (Fintype.card G : ℚ)⁻¹ * ∑ x, F x =
      ∑ ω : MulAction.orbitRel.Quotient G X,
        F ω.out / Nat.card (MulAction.stabilizer G ω.out) := by
  classical
  rw [← Equiv.sum_comp (MulAction.selfEquivSigmaOrbits G X).symm, Fintype.sum_sigma,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hconst : ∀ x : MulAction.orbit G ω.out,
      F ((MulAction.selfEquivSigmaOrbits G X).symm ⟨ω, x⟩) = F ω.out := by
    rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := hx
    exact hF g _
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G ω.out
  rw [Nat.card_eq_fintype_card]
  have hst : (Fintype.card (MulAction.stabilizer G ω.out) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hor : (Fintype.card (MulAction.orbit G ω.out) : ℚ) ≠ 0 := by
    have : Nonempty (MulAction.orbit G ω.out) := ⟨⟨ω.out, MulAction.mem_orbit_self _⟩⟩
    exact_mod_cast Fintype.card_pos.ne'
  rw [← horb]
  push_cast
  field_simp

/-! ## Isomorphism classes -/

/-- Maximal number of half-edges `6(2g - 2 + n)` of a ribbon graph of type `(g, n)` with all
vertex degrees `≥ 3` (truncated at zero). -/
def maxHalfEdges (g n : ℕ) : ℕ := 6 * (2 * g + n - 2)

/-- Face-size vectors (face `i` has `q i + 1` sides) with at most `M` half-edges. -/
def comps (n M : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => range M).filter fun q => ∑ i, (q i + 1) ≤ M

lemma mem_comps {M : ℕ} {q : Fin n → ℕ} : q ∈ comps n M ↔ ∑ i, (q i + 1) ≤ M := by
  simp only [comps, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h i
  have : q i + 1 ≤ ∑ i, (q i + 1) :=
    Finset.single_le_sum (f := fun i => q i + 1) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

/-- Face-size vectors with exactly `M` half-edges. -/
def compsEq (n M : ℕ) : Finset (Fin n → ℕ) := (comps n M).filter fun q => ∑ i, (q i + 1) = M

/-- Connected, genus `g`, all vertex degrees `≥ 3`. -/
def IsValid (g : ℕ) {H : Type*} [Fintype H] [DecidableEq H] (Γ : RibbonGraph H n) : Prop :=
  Γ.DegGeThree ∧ Γ.Connected ∧ Γ.HasGenus g

/-- Connected, genus `g`, trivalent. -/
def IsValidTriv (g : ℕ) {H : Type*} [Fintype H] [DecidableEq H] (Γ : RibbonGraph H n) : Prop :=
  Γ.Trivalent ∧ Γ.Connected ∧ Γ.HasGenus g

instance (g : ℕ) {H : Type*} [Fintype H] [DecidableEq H] (Γ : RibbonGraph H n) :
    Decidable (IsValid g Γ) := inferInstanceAs (Decidable (_ ∧ _))

instance (g : ℕ) {H : Type*} [Fintype H] [DecidableEq H] (Γ : RibbonGraph H n) :
    Decidable (IsValidTriv g Γ) := inferInstanceAs (Decidable (_ ∧ _))

lemma RibbonGraph.Iso.isValid_iff {g : ℕ} {H H' : Type*} [Fintype H] [DecidableEq H] [Fintype H']
    [DecidableEq H'] {Γ : RibbonGraph H n} {Γ' : RibbonGraph H' n} (e : Iso Γ Γ') :
    IsValid g Γ' ↔ IsValid g Γ := by
  simp only [IsValid, e.degGeThree_iff, e.connected_iff, e.hasGenus_iff]

lemma RibbonGraph.Iso.isValidTriv_iff {g : ℕ} {H H' : Type*} [Fintype H] [DecidableEq H] [Fintype H']
    [DecidableEq H'] {Γ : RibbonGraph H n} {Γ' : RibbonGraph H' n} (e : Iso Γ Γ') :
    IsValidTriv g Γ' ↔ IsValidTriv g Γ := by
  simp only [IsValidTriv, e.trivalent_iff, e.connected_iff, e.hasGenus_iff]

lemma IsValidTriv.isValid {g : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    {Γ : RibbonGraph H n} (h : IsValidTriv g Γ) : IsValid g Γ :=
  ⟨h.1.degGeThree, h.2⟩

open Classical in
/-- Isomorphism classes of connected ribbon graphs of genus `g` with `n` labelled faces and all
vertex degrees `≥ 3`: orbits of valid gluings, over all admissible face sizes. -/
def IsoClasses (g n : ℕ) : Type :=
  Σ q : comps n (maxHalfEdges g n),
    {ω : MulAction.orbitRel.Quotient (RotGroup q.1) (FPF q.1) // IsValid g (glue ω.out)}

open Classical in
/-- Isomorphism classes of connected trivalent ribbon graphs of genus `g` with `n` labelled
faces. -/
def IsoClassesTriv (g n : ℕ) : Type :=
  Σ q : compsEq n (maxHalfEdges g n),
    {ω : MulAction.orbitRel.Quotient (RotGroup q.1) (FPF q.1) // IsValidTriv g (glue ω.out)}

noncomputable instance (g n : ℕ) : Fintype (IsoClasses g n) := by
  classical
  unfold IsoClasses
  infer_instance

noncomputable instance (g n : ℕ) : Fintype (IsoClassesTriv g n) := by
  classical
  unfold IsoClassesTriv
  infer_instance

/-- The representative ribbon graph of an isomorphism class. -/
noncomputable def IsoClasses.rep {g : ℕ} (x : IsoClasses g n) : RibbonGraph (Poly x.1.1) n :=
  glue x.2.1.out

/-- The representative ribbon graph of a trivalent isomorphism class. -/
noncomputable def IsoClassesTriv.rep {g : ℕ} (x : IsoClassesTriv g n) :
    RibbonGraph (Poly x.1.1) n :=
  glue x.2.1.out

lemma glue_out_iso {q : Fin n → ℕ} (σ : FPF q) :
    Nonempty (Iso (glue (Quotient.out (Quotient.mk (MulAction.orbitRel (RotGroup q) (FPF q)) σ)))
      (glue σ)) := by
  have h : Nonempty (Iso (glue σ)
      (glue (Quotient.out (Quotient.mk (MulAction.orbitRel (RotGroup q) (FPF q)) σ)))) := by
    rw [glue_iso_iff]
    obtain ⟨c, hc⟩ := Quotient.mk_out (s := MulAction.orbitRel (RotGroup q) (FPF q)) σ
    exact ⟨c, hc⟩
  obtain ⟨e⟩ := h
  exact ⟨e.symm⟩

/-- Existence: every connected ribbon graph of genus `g` with `n` labelled faces and all degrees
`≥ 3` is isomorphic to the representative of some class. -/
theorem isoClasses_exists {g : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (Γ : RibbonGraph H n) (hΓ : IsValid g Γ) :
    ∃ x : IsoClasses g n, Nonempty (Iso x.rep Γ) := by
  obtain ⟨q, σ, ⟨e⟩, hq⟩ := exists_iso_glue Γ
  have hcard : ∑ i, (q i + 1) = Fintype.card H := by
    rw [← card_poly]; exact e.card_eq
  have hbound := Γ.card_le_of_degGeThree hΓ.1 hΓ.2.2
  have hq' : q ∈ comps n (maxHalfEdges g n) := by
    rw [mem_comps, hcard, maxHalfEdges]; omega
  obtain ⟨e'⟩ := glue_out_iso σ
  refine ⟨⟨⟨q, hq'⟩, ⟨Quotient.mk _ σ, ?_⟩⟩, ⟨e'.trans e⟩⟩
  exact ((e'.trans e).isValid_iff).1 hΓ

/-- Existence (trivalent version). -/
theorem isoClassesTriv_exists {g : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (Γ : RibbonGraph H n) (hΓ : IsValidTriv g Γ) :
    ∃ x : IsoClassesTriv g n, Nonempty (Iso x.rep Γ) := by
  obtain ⟨q, σ, ⟨e⟩, hq⟩ := exists_iso_glue Γ
  have hcard : ∑ i, (q i + 1) = Fintype.card H := by
    rw [← card_poly]; exact e.card_eq
  have hbound := Γ.card_eq_of_trivalent hΓ.1 hΓ.2.2
  have hq' : q ∈ compsEq n (maxHalfEdges g n) := by
    refine mem_filter.2 ⟨mem_comps.2 ?_, ?_⟩ <;> rw [hcard, maxHalfEdges] <;> omega
  obtain ⟨e'⟩ := glue_out_iso σ
  refine ⟨⟨⟨q, hq'⟩, ⟨Quotient.mk _ σ, ?_⟩⟩, ⟨e'.trans e⟩⟩
  exact ((e'.trans e).isValidTriv_iff).1 hΓ

/-- Uniqueness: distinct classes have non-isomorphic representatives. -/
theorem isoClasses_unique {g : ℕ} (x y : IsoClasses g n) (e : Iso x.rep y.rep) : x = y := by
  obtain ⟨⟨q, hq⟩, ⟨ω, hω⟩⟩ := x
  obtain ⟨⟨q', hq'⟩, ⟨ω', hω'⟩⟩ := y
  have hqq : q = q' := eq_of_iso_glue e
  subst hqq
  have : ω = ω' := by
    have h := (glue_iso_iff _ _).1 ⟨e⟩
    rw [← Quotient.out_eq ω, ← Quotient.out_eq ω']
    obtain ⟨c, hc⟩ := h
    refine Quotient.sound ⟨c⁻¹, ?_⟩
    show c⁻¹ • _ = _
    rw [← inv_smul_smul c (Quotient.out ω)]
    exact congrArg (c⁻¹ • ·) hc.symm
  subst this
  rfl

/-- Uniqueness (trivalent version). -/
theorem isoClassesTriv_unique {g : ℕ} (x y : IsoClassesTriv g n) (e : Iso x.rep y.rep) :
    x = y := by
  obtain ⟨⟨q, hq⟩, ⟨ω, hω⟩⟩ := x
  obtain ⟨⟨q', hq'⟩, ⟨ω', hω'⟩⟩ := y
  have hqq : q = q' := eq_of_iso_glue e
  subst hqq
  have : ω = ω' := by
    have h := (glue_iso_iff _ _).1 ⟨e⟩
    rw [← Quotient.out_eq ω, ← Quotient.out_eq ω']
    obtain ⟨c, hc⟩ := h
    refine Quotient.sound ⟨c⁻¹, ?_⟩
    show c⁻¹ • _ = _
    rw [← inv_smul_smul c (Quotient.out ω)]
    exact congrArg (c⁻¹ • ·) hc.symm
  subst this
  rfl

/-- Finiteness of the set of isomorphism classes of trivalent ribbon graphs of type `(g, n)`:
there is a finite list of trivalent ribbon graphs, each with `6(2g-2+n)` half-edges, such that
every trivalent connected ribbon graph of genus `g` with `n` labelled faces (on any finite set
of half-edges) is isomorphic to exactly one of them. -/
theorem finite_isoClassesTriv (g : ℕ) :
    Finite (IsoClassesTriv g n) ∧
    (∀ x : IsoClassesTriv g n, IsValidTriv g x.rep ∧
      ((Fintype.card (Poly x.1.1) : ℤ) = 6 * (2 * g - 2 + n))) ∧
    (∀ {H : Type} [Fintype H] [DecidableEq H] (Γ : RibbonGraph H n), IsValidTriv g Γ →
      ∃! x : IsoClassesTriv g n, Nonempty (Iso x.rep Γ)) := by
  refine ⟨inferInstance, fun x => ⟨x.2.2, ?_⟩, fun Γ hΓ => ?_⟩
  · exact x.rep.card_eq_of_trivalent x.2.2.1 x.2.2.2.2
  · obtain ⟨x, hx⟩ := isoClassesTriv_exists Γ hΓ
    refine ⟨x, hx, fun y ⟨hy⟩ => ?_⟩
    obtain ⟨hx⟩ := hx
    exact isoClassesTriv_unique y x (hy.trans hx.symm)

end MellinAveraging.RibbonGraphs

import Catalogue.MinusTypeOrthogonalGroupsOverFiniteFields
import Catalogue.Properties.Groups
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The group `O^-_2(q)` is solvable.

Let `N(z_1, z_2) := z_1^2 + z_1 z_2 + a z_2^2`, where `X^2 + X + a` has no root in `K`, so that
`4a - 1 ≠ 0`. An isometry `g = [[p, q], [r, s]]` of `N` satisfies `N(p, r) = 1`, `N(q, s) = a`, and
`2pq + ps + qr + 2ars = 1`, and these relations force either `q = -ar, s = p + r` (a *rotation*, the
multiplication by `p - r ω` in `K(ω)`, `ω^2 + ω + a = 0`) or `q = p + ar, s = -p` (a *reflection*):
`4a - 1` times each of `(s - p - r)(s + p)`, `(q + ar)(q - p - ar)`, `(q + ar)(s + p)`, and
`(s - p - r)(q - p - ar)` is a combination of the three relations. No isometry is both. Products of
two rotations or of two reflections are rotations, and mixed products are reflections, so every
commutator is a rotation; rotations commute with each other, so the second derived subgroup is
trivial. -/

namespace Catalogue.Properties.MinusTypeOrthogonalPlane

open Catalogue.Properties Matrix

variable (K : Type) [Field K] (a : K)

/-- The group `O^-_2(K)` of the record O000736 for `n = 1`. -/
abbrev G2 : Type := MinusTypeOrthogonalGroupsOverFiniteFields 1 K a

variable {K a}

instance isEmpty_fin_zero : IsEmpty (Fin (1 - 1)) := ⟨fun x => Fin.elim0 x⟩

/-- The entry of an element of `O^-_2(K)` in the row `i` and the column `j`. -/
def ent (g : G2 K a) (i j : Fin 2) : K := (g.val.val : Matrix _ _ K) (Sum.inr i) (Sum.inr j)

/-- The entries of a product of two elements of `O^-_2(K)`. -/
theorem ent_mul (g h : G2 K a) (i j : Fin 2) :
    ent (g * h) i j = ent g i 0 * ent h 0 j + ent g i 1 * ent h 1 j := by
  simp [ent, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Two elements of `O^-_2(K)` with the same entries are equal. -/
theorem ext_ent {g h : G2 K a} (e : ∀ i j, ent g i j = ent h i j) : g = h := by
  apply Subtype.ext; apply Units.ext
  ext (x | x) (y | y)
  · exact x.elim (fun x => Fin.elim0 x) (fun x => Fin.elim0 x)
  · exact x.elim (fun x => Fin.elim0 x) (fun x => Fin.elim0 x)
  · exact y.elim (fun x => Fin.elim0 x) (fun x => Fin.elim0 x)
  · exact e x y

/-- An isometry `[[p, q], [r, s]]` of `N` satisfies `N(p, r) = 1`, `N(q, s) = a`, and
`2pq + ps + rq + 2ars = 1`. -/
theorem ent_relations (g : G2 K a) :
    ent g 0 0 ^ 2 + ent g 0 0 * ent g 1 0 + a * ent g 1 0 ^ 2 = 1 ∧
      ent g 0 1 ^ 2 + ent g 0 1 * ent g 1 1 + a * ent g 1 1 ^ 2 = a ∧
      2 * ent g 0 0 * ent g 0 1 + ent g 0 0 * ent g 1 1 + ent g 1 0 * ent g 0 1 +
        2 * a * ent g 1 0 * ent g 1 1 = 1 := by
  have key : ∀ x y : K, (ent g 0 0 * x + ent g 0 1 * y) ^ 2 +
      (ent g 0 0 * x + ent g 0 1 * y) * (ent g 1 0 * x + ent g 1 1 * y) +
      a * (ent g 1 0 * x + ent g 1 1 * y) ^ 2 = x ^ 2 + x * y + a * y ^ 2 := by
    intro x y
    have := g.2 (Sum.elim (fun _ => 0) ![x, y])
    simpa [MinusTypeOrthogonalGroups.form, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two, ent] using this
  have h10 := key 1 0
  have h01 := key 0 1
  have h11 := key 1 1
  simp only [mul_one, mul_zero, add_zero, zero_add, one_pow, zero_pow two_ne_zero] at h10 h01 h11
  refine ⟨by linear_combination h10, by linear_combination h01, ?_⟩
  linear_combination h11 - h10 - h01

/-- A rotation: `q = -ar` and `s = p + r`. -/
def IsRot (g : G2 K a) : Prop := ent g 0 1 = -a * ent g 1 0 ∧ ent g 1 1 = ent g 0 0 + ent g 1 0

/-- A reflection: `q = p + ar` and `s = -p`. -/
def IsRefl (g : G2 K a) : Prop := ent g 0 1 = ent g 0 0 + a * ent g 1 0 ∧ ent g 1 1 = -ent g 0 0

/-- Let `X^2 + X + a` have no root. Then `4a - 1 ≠ 0`: otherwise `2 ≠ 0` and `-1/2` is a root. -/
theorem four_mul_sub_one_ne_zero (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) : 4 * a - 1 ≠ 0 := by
  intro h
  by_cases h2 : (2 : K) = 0
  · apply one_ne_zero (α := K)
    linear_combination (2 * a) * h2 - h
  · apply ha (-2⁻¹)
    field_simp
    linear_combination h

/-- Let `X^2 + X + a` have no root. Then every element of `O^-_2(K)` is a rotation or a reflection. -/
theorem isRot_or_isRefl (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) (g : G2 K a) : IsRot g ∨ IsRefl g := by
  obtain ⟨hE1, hE2, hE3⟩ := ent_relations g
  have h4 := four_mul_sub_one_ne_zero ha
  set p := ent g 0 0
  set q := ent g 0 1
  set r := ent g 1 0
  set s := ent g 1 1
  have F1 : (4 * a - 1) * ((s - p - r) * (s + p)) = 0 := by
    linear_combination (-4*a + 4*q^2 + 4*q*s + s^2 + 1) * hE1 + (-4*a*r^2 + r^2 + 4) * hE2 +
      (2*a*r*s - 2*p*q - p*s - q*r - r*s - 1) * hE3
  have F2 : (4 * a - 1) * ((q + a * r) * (q - p - a * r)) = 0 := by
    linear_combination (-4*a*q^2 + a*s^2 + 2*q^2 + q*s) * hE1 +
      (4*a^2*r^2 + 4*a*p*r - a*r^2 - p*r + 1) * hE2 +
      (-2*a^2*r*s + 2*a*p*q - a*p*s - a*q*r - a - p*q) * hE3
  have F3 : (4 * a - 1) * ((q + a * r) * (s + p)) = 0 := by
    linear_combination (-4*a*q*s - 2*a*s^2 - 2*q^2 - q*s) * hE1 + (-4*a*p*r + p*r - 2) * hE2 +
      (2*a*p*s + 2*a*q*r + a*r*s + 2*a + p*q) * hE3
  have F4 : (4 * a - 1) * ((s - p - r) * (q - p - a * r)) = 0 := by
    linear_combination (-4*a*q*s - 2*a*s^2 + 4*a - 2*q^2 - q*s - 1) * hE1 +
      (-4*a*p*r + p*r - 2) * hE2 + (2*a*p*s + 2*a*q*r + a*r*s - 2*a + p*q + 1) * hE3
  have G1 := (mul_eq_zero.mp F1).resolve_left h4
  have G2' := (mul_eq_zero.mp F2).resolve_left h4
  have G3 := (mul_eq_zero.mp F3).resolve_left h4
  have G4 := (mul_eq_zero.mp F4).resolve_left h4
  by_cases hsp : s + p = 0
  · by_cases hspr : s - p - r = 0
    · rcases mul_eq_zero.mp G2' with hq | hq
      · left; exact ⟨by linear_combination hq, by linear_combination hspr⟩
      · right; exact ⟨by linear_combination hq, by linear_combination hsp⟩
    · right
      exact ⟨by linear_combination (mul_eq_zero.mp G4).resolve_left hspr,
        by linear_combination hsp⟩
  · left
    exact ⟨by linear_combination (mul_eq_zero.mp G3).resolve_right hsp,
      by linear_combination (mul_eq_zero.mp G1).resolve_right hsp⟩

/-- Let `X^2 + X + a` have no root. Then no element of `O^-_2(K)` is both a rotation and a
reflection. -/
theorem not_isRot_and_isRefl (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) (g : G2 K a) :
    ¬ (IsRot g ∧ IsRefl g) := by
  rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hE1 := (ent_relations g).1
  have h4a := four_mul_sub_one_ne_zero ha
  have hr : (4 * a - 1) * ent g 1 0 = 0 := by linear_combination h2 - h4 + 2 * h1 - 2 * h3
  have hr0 := (mul_eq_zero.mp hr).resolve_left h4a
  have hp0 : ent g 0 0 = 0 := by linear_combination h1 - h3 - 2 * a * hr0
  apply one_ne_zero (α := K)
  rw [← hE1, hp0, hr0]
  ring

/-- Let `X^2 + X + a` have no root. Then a product of two elements of `O^-_2(K)` is a rotation
exactly when both factors are rotations or both are reflections. -/
theorem isRot_mul (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) (g h : G2 K a) :
    IsRot (g * h) ↔ (IsRot g ↔ IsRot h) := by
  have hgh := not_isRot_and_isRefl ha (g * h)
  have hg := not_isRot_and_isRefl ha g
  have hh := not_isRot_and_isRefl ha h
  have e00 := ent_mul g h 0 0
  have e01 := ent_mul g h 0 1
  have e10 := ent_mul g h 1 0
  have e11 := ent_mul g h 1 1
  rcases isRot_or_isRefl ha g with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
    rcases isRot_or_isRefl ha h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : IsRot (g * h) := ⟨by rw [e01, e10, g1, g2, h1, h2]; ring,
      by rw [e11, e00, e10, g1, g2, h1, h2]; ring⟩
    exact ⟨fun _ => ⟨fun _ => ⟨h1, h2⟩, fun _ => ⟨g1, g2⟩⟩, fun _ => this⟩
  · have : IsRefl (g * h) := ⟨by rw [e01, e00, e10, g1, g2, h1, h2]; ring,
      by rw [e11, e00, g1, g2, h1, h2]; ring⟩
    exact ⟨fun hr => absurd ⟨hr, this⟩ hgh, fun hiff => absurd ⟨hiff.1 ⟨g1, g2⟩, ⟨h1, h2⟩⟩ hh⟩
  · have : IsRefl (g * h) := ⟨by rw [e01, e00, e10, g1, g2, h1, h2]; ring,
      by rw [e11, e00, g1, g2, h1, h2]; ring⟩
    exact ⟨fun hr => absurd ⟨hr, this⟩ hgh, fun hiff => absurd ⟨hiff.2 ⟨h1, h2⟩, ⟨g1, g2⟩⟩ hg⟩
  · have : IsRot (g * h) := ⟨by rw [e01, e10, g1, g2, h1, h2]; ring,
      by rw [e11, e00, e10, g1, g2, h1, h2]; ring⟩
    exact ⟨fun _ => ⟨fun h' => absurd ⟨h', ⟨g1, g2⟩⟩ hg, fun h' => absurd ⟨h', ⟨h1, h2⟩⟩ hh⟩,
      fun _ => this⟩

/-- The identity of `O^-_2(K)` is a rotation. -/
theorem isRot_one : IsRot (1 : G2 K a) := by
  simp [IsRot, ent]

/-- Let `X^2 + X + a` have no root. Then an element of `O^-_2(K)` and its inverse are both rotations
or both not. -/
theorem isRot_inv (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) (g : G2 K a) : IsRot g⁻¹ ↔ IsRot g := by
  have := isRot_mul ha g g⁻¹
  rw [mul_inv_cancel] at this
  exact (this.mp isRot_one).symm

/-- Let `X^2 + X + a` have no root. Then the rotations form a subgroup of `O^-_2(K)`. -/
def rotSubgroup (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) : Subgroup (G2 K a) where
  carrier := {g | IsRot g}
  mul_mem' := fun {g h} hg hh => (isRot_mul ha g h).mpr ⟨fun _ => hh, fun _ => hg⟩
  one_mem' := isRot_one
  inv_mem' := fun {g} hg => (isRot_inv ha g).mpr hg

/-- Let `X^2 + X + a` have no root. Then every commutator of `O^-_2(K)` is a rotation. -/
theorem commutator_le_rot (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) :
    commutator (G2 K a) ≤ rotSubgroup ha := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ h _
  show IsRot (g * h * g⁻¹ * h⁻¹)
  rw [isRot_mul ha, isRot_mul ha, isRot_mul ha, isRot_inv ha, isRot_inv ha]
  tauto

/-- Two rotations commute. -/
theorem rot_comm {g h : G2 K a} (hg : IsRot g) (hh : IsRot h) : g * h = h * g := by
  obtain ⟨g1, g2⟩ := hg
  obtain ⟨h1, h2⟩ := hh
  apply ext_ent
  intro i j
  rw [ent_mul, ent_mul]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, g1, g2, h1, h2] <;> ring

/-- Let `X^2 + X + a` have no root in `K`. Then `O^-_2(K)` is solvable: its commutator subgroup
consists of rotations, which commute with each other. -/
theorem isSolvableGroup_one (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) :
    IsSolvableGroup (MinusTypeOrthogonalGroupsOverFiniteFields 1 K a) := by
  refine ⟨⟨2, ?_⟩⟩
  rw [eq_bot_iff, derivedSeries_succ, derivedSeries_one]
  refine (Subgroup.commutator_mono (commutator_le_rot ha) (commutator_le_rot ha)).trans ?_
  rw [Subgroup.commutator_le]
  intro g hg h hh
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact rot_comm hg hh

end Catalogue.Properties.MinusTypeOrthogonalPlane

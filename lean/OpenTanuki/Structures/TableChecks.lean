import OpenTanuki.Structures.Table
import OpenTanuki.Structures.Loop
import Catalogue.Properties.Basic
import Mathlib.Data.Fintype.Card

/-! Decidable checks identify table identities with the corresponding properties of the carrier.
Positive certificates give structures whose multiplication is the table lookup. -/

namespace OpenTanuki.Structures.OpTable

variable {n : ℕ}

open Quasigroup

/-- Check a Boolean predicate on every label in table order. -/
def all (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

/-- A universal table check succeeds exactly when every label passes. -/
theorem all_eq_true {p : Fin n → Bool} : all p = true ↔ ∀ i, p i = true := by
  simp only [all, List.all_eq_true, List.mem_finRange, true_implies]

/-- Check associativity on all triples of labels. -/
def checkAssociative (t : OpTable n) : Bool :=
  all fun a => all fun b => all fun c => decide (t.get (t.get a b) c = t.get a (t.get b c))

/-- The table passes the associativity check exactly when the carrier is associative. -/
theorem checkAssociative_iff (t : OpTable n) :
    t.checkAssociative = true ↔ Catalogue.Properties.IsAssociative t.Carrier := by
  simp only [checkAssociative, all_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h⟩, fun h => h.assoc⟩

/-- Check commutativity on all pairs. -/
def checkCommutative (t : OpTable n) : Bool :=
  all fun a => all fun b => decide (t.get a b = t.get b a)

/-- The commutativity check recognizes commutative carrier multiplication. -/
theorem checkCommutative_iff (t : OpTable n) :
    t.checkCommutative = true ↔ Catalogue.Properties.IsCommutative t.Carrier := by
  simp only [checkCommutative, all_eq_true, decide_eq_true_eq]
  exact (isMulCommutative_iff (M := t.Carrier)).symm

/-- Check idempotence on the diagonal of the table. -/
def checkIdempotent (t : OpTable n) : Bool :=
  all fun a => decide (t.get a a = a)

/-- The diagonal check recognizes idempotent carrier multiplication. -/
theorem checkIdempotent_iff (t : OpTable n) :
    t.checkIdempotent = true ↔ ∀ a : t.Carrier, a * a = a := by
  simp only [checkIdempotent, all_eq_true, decide_eq_true_eq]
  rfl

/-- Test whether a label is a two-sided identity. -/
def checkIdentity (t : OpTable n) (e : Fin n) : Bool :=
  all fun a => decide (t.get e a = a ∧ t.get a e = a)

/-- A label passes the identity check exactly when it is an identity on both sides. -/
theorem checkIdentity_iff (t : OpTable n) (e : t.Carrier) :
    t.checkIdentity e = true ↔ ∀ a : t.Carrier, e * a = a ∧ a * e = a := by
  simp only [checkIdentity, all_eq_true, decide_eq_true_eq]
  rfl

/-- Find the label of the two-sided identity, if there is one. -/
def identity? (t : OpTable n) : Option (Fin n) :=
  (List.finRange n).find? t.checkIdentity

/-- The identity returned by the search acts as the identity on both sides. -/
theorem identity?_some (t : OpTable n) {e : t.Carrier} (h : t.identity? = some e) :
    ∀ a : t.Carrier, e * a = a ∧ a * e = a :=
  (t.checkIdentity_iff e).mp (List.find?_some h)

/-- The identity search succeeds exactly on unital tables. -/
theorem identity?_isSome (t : OpTable n) :
    t.identity?.isSome = true ↔ Catalogue.Properties.IsUnital t.Carrier := by
  simp only [identity?, List.find?_isSome, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, h⟩
    exact ⟨⟨e, (t.checkIdentity_iff e).mp h⟩⟩
  · intro h
    obtain ⟨e, he⟩ := h.isUnital
    exact ⟨e, (t.checkIdentity_iff e).mpr he⟩

/-- Check that every row and every column is injective. -/
def checkLatin (t : OpTable n) : Bool :=
  all fun a => all fun b => all fun c =>
    decide ((t.get a b = t.get a c → b = c) ∧ (t.get b a = t.get c a → b = c))

/-- The Latin check recognizes tables with bijective left and right translations. -/
theorem checkLatin_iff (t : OpTable n) :
    t.checkLatin = true ↔
      (∀ a : t.Carrier, Function.Bijective (a * ·)) ∧
      (∀ a : t.Carrier, Function.Bijective (· * a)) := by
  simp only [checkLatin, all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have hi : Function.Injective (a * ·) := fun b c hbc => (h a b c).1 hbc
      exact ⟨hi, Finite.injective_iff_surjective.mp hi⟩
    · have hi : Function.Injective (· * a) := fun b c hbc => (h a b c).2 hbc
      exact ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  · rintro ⟨hl, hr⟩ a b c
    exact ⟨fun hab => (hl a).1 hab, fun hab => (hr a).1 hab⟩

private def findLabel (p : Fin n → Bool) (existsLabel : ∃ a, p a = true) : Fin n :=
  ((List.finRange n).find? p).get (by simpa [List.find?_isSome] using existsLabel)

private theorem findLabel_spec (p : Fin n → Bool) (h : ∃ a, p a = true) :
    p (findLabel p h) = true := by
  unfold findLabel
  exact List.find?_some (Option.some_get _).symm

private def mulEq (t : OpTable n) (a b c : Fin n) : Bool := decide (t.get a b = c)

private theorem mulEq_iff (t : OpTable n) (a b c : Fin n) :
    t.mulEq a b c = true ↔ t.get a b = c := by simp only [mulEq, decide_eq_true_eq]

private def inverseAt (t : OpTable n) (e a b : Fin n) : Bool :=
  decide (t.get a b = e ∧ t.get b a = e)

private theorem inverseAt_iff (t : OpTable n) (e a b : Fin n) :
    t.inverseAt e a b = true ↔ t.get a b = e ∧ t.get b a = e := by
  simp only [inverseAt, decide_eq_true_eq]

/-- Check whether every element has a two-sided inverse at the specified identity label. -/
def checkInverses (t : OpTable n) (e : Fin n) : Bool :=
  all fun a => ((List.finRange n).find? (t.inverseAt e a)).isSome

/-- The inverse check succeeds exactly when every carrier element has a two-sided inverse. -/
theorem checkInverses_iff (t : OpTable n) (e : t.Carrier) :
    t.checkInverses e = true ↔ ∀ a : t.Carrier, ∃ b : t.Carrier, a * b = e ∧ b * a = e := by
  simp only [checkInverses, all_eq_true, List.find?_isSome, List.mem_finRange, true_and]
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h a
    exact ⟨b, (t.inverseAt_iff e a b).mp hb⟩
  · intro h a
    obtain ⟨b, hb⟩ := h a
    exact ⟨b, (t.inverseAt_iff e a b).mpr hb⟩

/-- A table which passes the associativity check gives an associative carrier. -/
@[instance_reducible] def semigroup (t : OpTable n) (h : t.checkAssociative = true) :
    Semigroup t.Carrier where
  mul_assoc := (t.checkAssociative_iff.mp h).assoc

/-- An associative table with a checked identity gives a monoid carrier. -/
@[instance_reducible] def monoid (t : OpTable n) (ha : t.checkAssociative = true)
    (e : t.Carrier) (he : t.checkIdentity e = true) : Monoid t.Carrier where
  toSemigroup := t.semigroup ha
  one := e
  one_mul x := (t.checkIdentity_iff e |>.mp he x).1
  mul_one x := (t.checkIdentity_iff e |>.mp he x).2

/-- A monoid table with checked inverses gives a group carrier. -/
@[instance_reducible] def group (t : OpTable n) (ha : t.checkAssociative = true)
    (e : t.Carrier) (he : t.checkIdentity e = true) (hi : t.checkInverses e = true) :
    Group t.Carrier where
  toMonoid := t.monoid ha e he
  inv a := findLabel (t.inverseAt e a)
    (by
      obtain ⟨b, hb⟩ := (t.checkInverses_iff e).mp hi a
      exact ⟨b, (t.inverseAt_iff _ _ _).mpr hb⟩)
  inv_mul_cancel a := ((t.inverseAt_iff e a _).mp (findLabel_spec _ _)).2

/-- A Latin table gives a quasigroup with divisions found by finite search. -/
@[instance_reducible] def quasigroup (t : OpTable n) (h : t.checkLatin = true) :
    Quasigroup t.Carrier where
  toMul := inferInstance
  ldiv a b := findLabel (fun c => t.mulEq a c b)
    (by
      obtain ⟨c, hc⟩ := ((t.checkLatin_iff.mp h).1 a).2 b
      exact ⟨c, (t.mulEq_iff _ _ _).mpr hc⟩)
  rdiv a b := findLabel (fun c => t.mulEq c b a)
    (by
      obtain ⟨c, hc⟩ := ((t.checkLatin_iff.mp h).2 b).2 a
      exact ⟨c, (t.mulEq_iff _ _ _).mpr hc⟩)
  mul_ldiv a b := (t.mulEq_iff a _ b).mp (findLabel_spec (fun c => t.mulEq a c b) _)
  ldiv_mul a b := by
    apply ((t.checkLatin_iff.mp h).1 a).1
    exact (t.mulEq_iff a _ (t.get a b)).mp (findLabel_spec (fun c => t.mulEq a c (t.get a b)) _)
  rdiv_mul a b := (t.mulEq_iff _ b a).mp (findLabel_spec (fun c => t.mulEq c b a) _)
  mul_rdiv a b := by
    apply ((t.checkLatin_iff.mp h).2 b).1
    exact (t.mulEq_iff _ b (t.get a b)).mp (findLabel_spec (fun c => t.mulEq c b (t.get a b)) _)

/-- A Latin table with a checked identity gives a loop. -/
@[instance_reducible] def loop (t : OpTable n) (hl : t.checkLatin = true)
    (e : t.Carrier) (he : t.checkIdentity e = true) : Loop t.Carrier :=
  @Loop.mk t.Carrier (t.quasigroup hl) ⟨e⟩
    (fun x => (t.checkIdentity_iff e |>.mp he x).1)
    (fun x => (t.checkIdentity_iff e |>.mp he x).2)

end OpenTanuki.Structures.OpTable

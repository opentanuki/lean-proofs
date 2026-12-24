import OpenTanuki.Structures.TableChecks

/-! Groups among the rows of a census table.

A row `r : GroupRow` stores a table of order `n` in the bytes of one number, the entry in row `a`
and column `b` being the byte at the position `n a + b` from the least significant byte.
`GroupRow.checkBytes` checks that every byte is below `n`, and `GroupRow.checkGroupFast` checks,
reading the entries as numbers, that the table is associative, that `0` is a two-sided identity,
and that every element has a two-sided inverse, in `n³` steps;
`GroupRow.group` is the group of a row that passes it, whose multiplication is the table lookup.
`GroupRow.groupInvariant` is the sorted list of the codes `2¹⁶ o + 2⁸ c + s` of the elements, where
`o` is the order of the element, `c` the number of elements commuting with it, and `s` the number of
its square roots. The three numbers are preserved by every isomorphism of groups, so two rows with
different invariants hold nonisomorphic groups. -/

namespace Catalogue.CensusGroups

open OpenTanuki Structures

/-- The order `n` is positive when `Fin (n * n)` has an element. -/
theorem order_pos {n : ℕ} (k : Fin (n * n)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    exact absurd k.isLt (Nat.not_lt_zero _)
  · exact h

/-- The table on `Fin n` whose entry in row `i` and column `j` is the byte of `W` at the position
`n i + j`, counted from the least significant byte, reduced modulo `n`. -/
def bytesTable (n W : ℕ) : OpTable n :=
  Structures.OpTable.ofIndexed fun k => ⟨(W >>> (8 * k.val)) % 256 % n, Nat.mod_lt _ (order_pos k)⟩

/-- The entry in row `a` and column `b` of `bytesTable n W`, as a number. -/
def entry (n W a b : ℕ) : ℕ := (W >>> (8 * (b + n * a))) % 256 % n

/-- The entries of `bytesTable n W` are given by `entry`. -/
theorem bytesTable_get_val (n W : ℕ) (a b : Fin n) :
    ((bytesTable n W).get a b).val = entry n W a.val b.val := rfl

/-- Check `p i` for every `i < k`. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => allBelow p k && p k

/-- `allBelow p k` gives `p i` for every `i < k`. -/
theorem allBelow_spec {p : ℕ → Bool} : ∀ {k : ℕ}, allBelow p k = true → ∀ i < k, p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, h, i, hi => by
    have h' := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact allBelow_spec h'.1 i hi
    · exact h'.2

/-- Check that every byte of `W` below position `n²` is below `n` and that `W` has no byte at a
position `n²` or higher, so that `bytesTable n W` reads the bytes without reduction. -/
def bytesInRange (n W : ℕ) : Bool :=
  allBelow (fun k => decide ((W >>> (8 * k)) % 256 < n)) (n * n) && W >>> (8 * (n * n)) == 0

/-- Check `p i` for some `i < k`. -/
def anyBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => anyBelow p k || p k

/-- `anyBelow p k` gives some `i < k` with `p i`. -/
theorem anyBelow_spec {p : ℕ → Bool} : ∀ {k : ℕ}, anyBelow p k = true → ∃ i < k, p i = true
  | 0, h => absurd h Bool.false_ne_true
  | k + 1, h => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨i, hi, hp⟩ := anyBelow_spec h
      exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · exact ⟨k, Nat.lt_succ_self k, h⟩

/-- The number of `i < k` with `p i`. -/
def countBelow (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countBelow p k + if p k then 1 else 0

/-- A row of the census of small groups: a table of order `order` stored in the bytes of `bytes`. -/
structure GroupRow where
  /-- The order of the group. -/
  order : ℕ
  /-- The entries, one byte each, row by row from the least significant byte. -/
  bytes : ℕ
  deriving DecidableEq

namespace GroupRow

/-- The table of a row. -/
def table (r : GroupRow) : OpTable r.order := bytesTable r.order r.bytes

/-- Check that the bytes of a row are exactly the entries of its table. -/
def checkBytes (r : GroupRow) : Bool := bytesInRange r.order r.bytes

/-- The entry in row `a` and column `b` of the table of a row, as a number. -/
def value (r : GroupRow) (a b : ℕ) : ℕ := entry r.order r.bytes a b

/-- The entries of the table of a row are given by `value`. -/
theorem table_get_val (r : GroupRow) (a b : Fin r.order) :
    (r.table.get a b).val = r.value a.val b.val := rfl

/-- Associativity at the entries `a`, `b`, and `c`, read as numbers. -/
def assocAt (r : GroupRow) (a b c : ℕ) : Bool :=
  r.value (r.value a b) c == r.value a (r.value b c)

/-- The identity laws for the element `0` at the entry `a`, read as numbers. -/
def identityAt (r : GroupRow) (a : ℕ) : Bool :=
  r.value 0 a == a && r.value a 0 == a

/-- Some element `b` satisfies `a b = 0 = b a`, read as numbers. -/
def inverseAt (r : GroupRow) (a : ℕ) : Bool :=
  anyBelow (fun b => r.value a b == 0 && r.value b a == 0) r.order

/-- Check associativity, the identity `0`, and inverses, reading the entries as numbers. -/
def checkGroupFast (r : GroupRow) : Bool :=
  decide (0 < r.order) &&
    allBelow (fun a => allBelow (fun b => allBelow (r.assocAt a b) r.order) r.order) r.order &&
    allBelow r.identityAt r.order && allBelow r.inverseAt r.order

/-- The order of a row that passes the fast check is positive. -/
theorem order_pos_of_fast {r : GroupRow} (h : r.checkGroupFast = true) : 0 < r.order :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1).1

/-- The element `0` of a row that passes the fast check. -/
def one (r : GroupRow) (h : r.checkGroupFast = true) : r.table.Carrier :=
  (⟨0, order_pos_of_fast h⟩ : Fin r.order)

/-- The fast check gives the associativity check of the table. -/
theorem checkAssociative_of_fast {r : GroupRow} (h : r.checkGroupFast = true) :
    r.table.checkAssociative = true := by
  have hA := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2
  refine Structures.OpTable.all_eq_true.mpr fun a => Structures.OpTable.all_eq_true.mpr fun b =>
    Structures.OpTable.all_eq_true.mpr fun c => ?_
  have habc := allBelow_spec (allBelow_spec (allBelow_spec hA a.val a.isLt) b.val b.isLt) c.val c.isLt
  simp only [assocAt, beq_iff_eq] at habc
  refine decide_eq_true (Fin.ext ?_)
  rw [table_get_val, table_get_val, table_get_val, table_get_val]
  exact habc

/-- The fast check gives the identity check of the element `0`. -/
theorem checkIdentity_of_fast {r : GroupRow} (h : r.checkGroupFast = true) :
    r.table.checkIdentity (r.one h) = true := by
  have hI := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  refine Structures.OpTable.all_eq_true.mpr fun a => ?_
  have ha := allBelow_spec hI a.val a.isLt
  simp only [identityAt, Bool.and_eq_true_iff, beq_iff_eq] at ha
  exact decide_eq_true ⟨Fin.ext ha.1, Fin.ext ha.2⟩

/-- The fast check gives the inverse check at the element `0`. -/
theorem checkInverses_of_fast {r : GroupRow} (h : r.checkGroupFast = true) :
    r.table.checkInverses (r.one h) = true := by
  have hV := (Bool.and_eq_true_iff.mp h).2
  refine (r.table.checkInverses_iff (r.one h)).mpr fun a => ?_
  obtain ⟨b, hb, hab⟩ := anyBelow_spec (allBelow_spec hV a.val a.isLt)
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at hab
  refine ⟨(⟨b, hb⟩ : Fin r.order), ?_, ?_⟩
  · change r.table.get a ⟨b, hb⟩ = r.one h
    exact Fin.ext hab.1
  · change r.table.get ⟨b, hb⟩ a = r.one h
    exact Fin.ext hab.2

/-- The group of a row that passes `checkGroupFast`, with identity `0` and the table as its
multiplication. -/
@[instance_reducible] def group (r : GroupRow) (h : r.checkGroupFast = true) :
    Group r.table.Carrier :=
  r.table.group (checkAssociative_of_fast h) (r.one h) (checkIdentity_of_fast h)
    (checkInverses_of_fast h)

/-- The number of factors `a` in the least power `a ^ k = 0`, by multiplying at most `fuel`
times; `x` is the current power and `k` its number of factors. -/
def orderSteps (r : GroupRow) (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, k => k
  | fuel + 1, x, k => if x == 0 then k else orderSteps r a fuel (r.value x a) (k + 1)

/-- The order of the element `a` of a group row. -/
def elementOrder (r : GroupRow) (a : ℕ) : ℕ := orderSteps r a r.order a 1

/-- The code `2¹⁶ o + 2⁸ c + s` of the element `a`: its order `o`, the number `c` of elements
commuting with it, and the number `s` of its square roots. -/
def elementCode (r : GroupRow) (a : ℕ) : ℕ :=
  65536 * r.elementOrder a + 256 * countBelow (fun b => r.value a b == r.value b a) r.order +
    countBelow (fun b => r.value b b == a) r.order

/-- The sorted list of the codes of the elements of a row. -/
def groupInvariant (r : GroupRow) : List ℕ :=
  ((List.range r.order).map r.elementCode).insertionSort (· ≤ ·)

end GroupRow

end Catalogue.CensusGroups

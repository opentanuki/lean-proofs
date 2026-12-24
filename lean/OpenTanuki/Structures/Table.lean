import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Equiv.Defs

/-! Finite binary operations stored as row-major arrays, with a carrier whose multiplication
is the table lookup. Enumerating a magma gives a table with a multiplicatively equivalent carrier. -/

namespace OpenTanuki.Structures

/-- A binary operation on `Fin n` given by its row-major array of entries. -/
structure OpTable (n : ℕ) where
  entries : Array ℕ
  size_eq : entries.size = n * n
  entryAt : Fin (n * n) → Fin n
  entryAt_eq (k : Fin (n * n)) : (entryAt k).val = entries[k.val]'(size_eq.symm ▸ k.isLt)

namespace OpTable

variable {n : ℕ}

/-- Two certified lookup functions for the same row-major entries define the same table. -/
theorem ext_entries {t u : OpTable n} (h : t.entries = u.entries) : t = u := by
  cases t with
  | mk tdata ts tget ht =>
    cases u with
    | mk udata us uget hu =>
      change tdata = udata at h
      cases h
      have he : tget = uget := funext fun i => Fin.ext ((ht i).trans (hu i).symm)
      cases he
      rfl

/-- Equality of operation tables is decided by comparing their row-major entries. -/
instance : DecidableEq (OpTable n) := fun t u =>
  decidable_of_iff (t.entries.toList = u.entries.toList)
    ⟨fun h => ext_entries (Array.ext' h), fun h => congrArg (fun v => v.entries.toList) h⟩

/-- The entry at row `i` and column `j`. -/
def get (t : OpTable n) (i j : Fin n) : Fin n :=
  t.entryAt (finProdFinEquiv (i, j))

/-- The lookup agrees with the row-major array. -/
theorem get_val (t : OpTable n) (i j : Fin n) :
    (t.get i j).val = t.entries[(finProdFinEquiv (i, j)).val]'(
      t.size_eq.symm ▸ (finProdFinEquiv (i, j)).isLt) :=
  t.entryAt_eq _

/-- Every stored entry lies in the carrier. -/
theorem entry_lt (t : OpTable n) (a : ℕ) (ha : a ∈ t.entries) : a < n := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp ha
  let k' : Fin (n * n) := ⟨k, t.size_eq ▸ hk⟩
  rw [← t.entryAt_eq k']
  exact (t.entryAt k').isLt

/-- Construct a table from an array of entries in range. -/
def ofEntries (entries : Array ℕ) (hs : entries.size = n * n)
    (hlt : ∀ a ∈ entries, a < n) : OpTable n where
  entries := entries
  size_eq := hs
  entryAt k := ⟨entries[k.val]'(hs.symm ▸ k.isLt), hlt _ (Array.getElem_mem _)⟩
  entryAt_eq _ := rfl

/-- Validate a literal row-major array as an operation table. -/
def ofArray? (n : ℕ) (entries : Array ℕ) : Option (OpTable n) :=
  if hs : entries.size = n * n then
    if h : entries.toList.all (fun a => decide (a < n)) then
      some (ofEntries entries hs (fun a ha =>
        of_decide_eq_true (List.all_eq_true.mp h a (Array.mem_toList_iff.mpr ha))))
    else none
  else none

/-- Tabulate a function of the row-major index, retaining its direct lookup. -/
def ofIndexed (f : Fin (n * n) → Fin n) : OpTable n where
  entries := Array.ofFn fun k => (f k).val
  size_eq := Array.size_ofFn
  entryAt := f
  entryAt_eq k :=
    (Array.getElem_ofFn (f := fun l => (f l).val) (Array.size_ofFn.symm ▸ k.isLt)).symm

/-- Tabulate a binary operation in row-major order. -/
def ofFn (f : Fin n → Fin n → Fin n) : OpTable n :=
  ofIndexed fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Looking up an entry of a tabulated operation recovers the operation. -/
@[simp] theorem get_ofFn (f : Fin n → Fin n → Fin n) (i j : Fin n) :
    (ofFn f).get i j = f i j := by
  change f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = f i j
  rw [Equiv.symm_apply_apply]

/-- Decode a table from its low `n²` base-`n` digits, with the first entry least significant. -/
def ofPacked (n word : ℕ) : OpTable n :=
  ofIndexed fun k => ⟨word / n ^ k.val % n,
    Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by simpa only [h, Nat.mul_zero, Nat.not_lt_zero] using k.isLt)⟩

/-- The elements of a table, with the table operation as multiplication. -/
def Carrier (_t : OpTable n) : Type := Fin n

instance (t : OpTable n) : Mul t.Carrier := ⟨t.get⟩
instance (t : OpTable n) : DecidableEq t.Carrier := inferInstanceAs (DecidableEq (Fin n))
instance (t : OpTable n) : Fintype t.Carrier := inferInstanceAs (Fintype (Fin n))

/-- The labels of the carrier are its elements in table order. -/
def carrierEquiv (t : OpTable n) : t.Carrier ≃ Fin n := Equiv.refl _

/-- The table of an enumerated magma. -/
def ofMagma {M : Type*} [Mul M] (e : M ≃ Fin n) : OpTable n :=
  ofFn fun i j => e (e.symm i * e.symm j)

/-- The enumeration identifies a magma with the carrier of its table. -/
def mulEquivOfMagma {M : Type*} [Mul M] (e : M ≃ Fin n) : M ≃* (ofMagma e).Carrier where
  toEquiv := e
  map_mul' x y := by
    change e (x * y) = (ofMagma e).get (e x) (e y)
    simp [ofMagma]

end OpTable

end OpenTanuki.Structures

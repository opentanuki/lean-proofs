import OpenTanuki.RepresentationTheory.Finite
import Mathlib.Data.List.NodupEquivFin

/-! Helpers for the tests of representations of finite groups in `Tests.FiniteReps.*`: arrays of
coordinate lists read from lists of rows, coordinate lists packed into natural numbers, and
permutations given by their values. The data of the tests were computed by GAP's
`IrreducibleRepresentations`, `CharacterTable`, and `ConjugacyClasses` on the regular permutation
representation of the multiplication table of Mathlib's group, with the elements in the
enumeration of each test. -/

namespace OpenTanuki.Tests.FiniteReps

/-- The array of a list of rows of coordinate lists. -/
def matOf {a b : ℕ} (rows : List (List (List ℤ))) : Fin a → Fin b → List ℤ :=
  fun i j => (rows.getD i.val []).getD j.val []

/-- The coordinate list of `k` integers packed into a natural number in base `2^16`, each with the
offset `2^15`. -/
def unpack (k N : ℕ) : List ℤ :=
  (List.range k).map fun i => ((N / 2 ^ (16 * i) % 2 ^ 16 : ℕ) : ℤ) - 2 ^ 15

/-- The array of a list of rows of packed coordinate lists. -/
def packedMatOf {a b : ℕ} (k : ℕ) (rows : List (List ℕ)) : Fin a → Fin b → List ℤ :=
  fun i j => unpack k ((rows.getD i.val []).getD j.val 0)

/-- A permutation of `Fin k` from its values and the values of its inverse. -/
def mkPerm {k : ℕ} (f g : Fin k → Fin k) (h₁ : ∀ x, g (f x) = x := by decide)
    (h₂ : ∀ x, f (g x) = x := by decide) : Equiv.Perm (Fin k) :=
  ⟨f, g, h₁, h₂⟩

/-- The unpacking of the packed coordinates `[1, 0]` is the list of the integer `1`. -/
example : unpack 2 (32769 + 32768 * 2 ^ 16) = [1, 0] := by decide

end OpenTanuki.Tests.FiniteReps

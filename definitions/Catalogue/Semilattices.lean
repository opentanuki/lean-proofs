import Mathlib.Order.Lattice
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.Defs

/-! The semilattices: O000646 (Semilattices).

For a finite partially ordered set `S` in which every two elements `x` and `y` have a greatest
lower bound `x ⊓ y`, a finite `SemilatticeInf` in Mathlib, the semilattice `(S, ∧)` is `S` with
the product `xy := x ⊓ y`. -/

namespace Catalogue

/-- The semilattice `(S, ∧)` of a finite meet-semilattice `S`: a copy of `S` with the product
`xy := x ⊓ y`. -/
def Semilattices (S : Type*) [SemilatticeInf S] [Finite S] : Type _ := S

namespace Semilattices

variable {S : Type*} [SemilatticeInf S] [Finite S]

/-- The element of `(S, ∧)` given by `x ∈ S`. -/
def mk (x : S) : Semilattices S := x

/-- The element of `S` underlying an element of `(S, ∧)`. -/
def val (x : Semilattices S) : S := x

/-- The product `xy := x ⊓ y`. -/
instance : Mul (Semilattices S) := ⟨fun x y => mk (val x ⊓ val y)⟩

/-- The product of two elements is their greatest lower bound. -/
theorem mk_mul_mk (x y : S) : mk x * mk y = mk (x ⊓ y) := rfl

instance [DecidableEq S] : DecidableEq (Semilattices S) := inferInstanceAs (DecidableEq S)

instance [Fintype S] : Fintype (Semilattices S) := inferInstanceAs (Fintype S)

end Semilattices

end Catalogue

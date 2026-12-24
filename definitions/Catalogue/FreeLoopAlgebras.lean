import Catalogue.FreeLoops

/-! The loop algebras of the free loops: O000617 (Free loop algebras).

The loop algebra of the free loop `FL_k` on `k` generators is the magma algebra of `FreeLoops k`, with
the elements of the loop as its basis; it has infinite dimension. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The loop algebra `R[FL_k]` of the free loop `FL_k` on `k` generators, over a commutative
ring `R`:
the free `R`-module with basis `[x]` for the elements `x` and the product `[x][y] := [xy]`. -/
abbrev FreeLoopAlgebras (k : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (FreeLoops k)

/-- The basis `[x]` of the loop algebra, indexed by the elements `x` of the loop. -/
noncomputable def FreeLoopAlgebras.basis (k : ℕ) (R : Type*) [CommRing R] :
    Basis (FreeLoops k) R (FreeLoopAlgebras k R) :=
  MonoidAlgebra.basis (FreeLoops k) R

end Catalogue

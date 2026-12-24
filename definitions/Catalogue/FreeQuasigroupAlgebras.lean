import Catalogue.FreeQuasigroups

/-! The quasigroup algebras of the free quasigroups: O000619 (Free quasigroup algebras).

The quasigroup algebra of the free quasigroup `FQ_k` on `k` generators is the magma algebra of `FreeQuasigroups k`, with
the elements of the quasigroup as its basis; it has infinite dimension. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The quasigroup algebra `R[FQ_k]` of the free quasigroup `FQ_k` on `k` generators, over a
commutative ring `R`:
the free `R`-module with basis `[x]` for the elements `x` and the product `[x][y] := [xy]`. -/
abbrev FreeQuasigroupAlgebras (k : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (FreeQuasigroups k)

/-- The basis `[x]` of the quasigroup algebra, indexed by the elements `x` of the quasigroup. -/
noncomputable def FreeQuasigroupAlgebras.basis (k : ℕ) (R : Type*) [CommRing R] :
    Basis (FreeQuasigroups k) R (FreeQuasigroupAlgebras k R) :=
  MonoidAlgebra.basis (FreeQuasigroups k) R

end Catalogue

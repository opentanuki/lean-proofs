import Catalogue.Semilattices
import OpenTanuki.Structures.MagmaAlgebra

/-! The semilattice algebras: O000647 (Semilattice algebras).

For a finite semilattice `(S, ∧)` with an enumeration `e : S ≃ Fin N` of its elements
`s_0, …, s_{N-1}`, which is part of the data, the semigroup algebra `R[S]` over a commutative ring
`R` with identity is the magma algebra of `(S, ∧)`, with basis `[s_0], …, [s_{N-1}]` in this order
and the product `[x][y] := [x ∧ y]`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The semigroup algebra `R[S]` of a finite semilattice `(S, ∧)` over `R`. -/
abbrev SemilatticeAlgebras (S : Type*) [SemilatticeInf S] [Finite S] (R : Type*) [CommRing R] :
    Type _ :=
  MagmaAlgebra R (Semilattices S)

/-- The listing of `(S, ∧)` by an enumeration `e` of `S`. -/
def SemilatticeAlgebras.equiv {S : Type*} [SemilatticeInf S] [Finite S] {N : ℕ} (e : S ≃ Fin N) :
    Semilattices S ≃ Fin N := e

/-- The basis `[s_0], …, [s_{N-1}]` of `R[S]`, with `[x]` at the index `e x`. -/
noncomputable def SemilatticeAlgebras.basis (S : Type*) [SemilatticeInf S] [Finite S]
    (R : Type*) [CommRing R] {N : ℕ} (e : S ≃ Fin N) :
    Basis (Fin N) R (SemilatticeAlgebras S R) :=
  MagmaAlgebra.basis R (Semilattices S) (SemilatticeAlgebras.equiv e)

end Catalogue

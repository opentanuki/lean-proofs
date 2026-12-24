import Catalogue.InverseSemigroups
import OpenTanuki.Structures.MagmaAlgebra

/-! The inverse semigroup algebras: O000649 (Inverse semigroup algebras).

For a finite inverse semigroup `S` with an enumeration `e : S ≃ Fin N` of its elements
`s_0, …, s_{N-1}`, which is part of the data, the semigroup algebra `R[S]` over a commutative ring
`R` with identity is the magma algebra of `S`, with basis `[s_0], …, [s_{N-1}]` in this order and
the product `[x][y] := [xy]`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The semigroup algebra `R[S]` of a finite inverse semigroup `S` over `R`. -/
abbrev InverseSemigroupAlgebras (S : Type*) [Semigroup S] [Finite S] (h : IsInverseSemigroup S)
    (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (InverseSemigroups S h)

/-- The basis `[s_0], …, [s_{N-1}]` of `R[S]`, with `[x]` at the index `e x`. -/
noncomputable def InverseSemigroupAlgebras.basis (S : Type*) [Semigroup S] [Finite S]
    (h : IsInverseSemigroup S) (R : Type*) [CommRing R] {N : ℕ} (e : S ≃ Fin N) :
    Basis (Fin N) R (InverseSemigroupAlgebras S h R) :=
  MagmaAlgebra.basis R (InverseSemigroups S h) e

end Catalogue

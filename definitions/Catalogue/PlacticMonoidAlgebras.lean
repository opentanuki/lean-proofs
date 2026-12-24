import Catalogue.PlacticMonoids
import OpenTanuki.Structures.MagmaAlgebra

/-! The plactic monoid algebras: O000638 (Plactic monoid algebras).

The plactic monoid algebra `R[Pl_k]` over a commutative ring `R` with identity is Mathlib's
`MonoidAlgebra` of the plactic monoid `Pl_k`: the free `R`-module with basis `[T]` for the elements
`T` of `Pl_k`, which correspond to the semistandard Young tableaux with entries in `{1, …, k}` by
Knuth's theorem, and the product `[T][U] := [T · U]`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The plactic monoid algebra `R[Pl_k]`: the monoid algebra over `R` of the plactic monoid on the
ordered alphabet `1 < ⋯ < k`. -/
abbrev PlacticMonoidAlgebras (k : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (PlacticMonoids k)

/-- The basis `[T]` of `R[Pl_k]`, indexed by the elements `T` of the plactic monoid. -/
noncomputable def PlacticMonoidAlgebras.basis (k : ℕ) (R : Type*) [CommRing R] :
    Basis (PlacticMonoids k) R (PlacticMonoidAlgebras k R) :=
  MonoidAlgebra.basis (PlacticMonoids k) R

end Catalogue

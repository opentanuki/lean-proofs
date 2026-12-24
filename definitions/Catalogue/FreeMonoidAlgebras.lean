import Catalogue.FreeMonoids
import OpenTanuki.Structures.MagmaAlgebra

/-! The free monoid algebras: O000634 (Free monoid algebras).

The free monoid algebra `R⟨X_k⟩ := R[X_k^*]` over a commutative ring `R` with identity is
Mathlib's `MonoidAlgebra` of the free monoid `FreeMonoid (Fin k)`: the free `R`-module with basis
`[w]` for the words `w` and the product `[u][v] := [uv]`, the concatenation. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The free monoid algebra `R⟨X_k⟩`: the monoid algebra over `R` of the free monoid on `k`
letters, the algebra of polynomials in `k` noncommuting variables. -/
abbrev FreeMonoidAlgebras (k : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MonoidAlgebra R (FreeMonoids k)

/-- The basis `[w]` of `R⟨X_k⟩`, indexed by the words `w`. -/
noncomputable def FreeMonoidAlgebras.basis (k : ℕ) (R : Type*) [CommRing R] :
    Basis (FreeMonoids k) R (FreeMonoidAlgebras k R) :=
  MonoidAlgebra.basis (FreeMonoids k) R

end Catalogue

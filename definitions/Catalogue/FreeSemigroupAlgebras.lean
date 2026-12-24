import Catalogue.FreeSemigroups
import OpenTanuki.Structures.MagmaAlgebra

/-! The free semigroup algebras: O000636 (Free semigroup algebras).

The free semigroup algebra `R⟨X_k⟩₊ := R[X_k^+]` over a commutative ring `R` with identity is the
magma algebra of the free semigroup `FreeSemigroup (Fin k)`: the free `R`-module with basis `[w]`
for the nonempty words `w` and the product `[u][v] := [uv]`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The free semigroup algebra `R⟨X_k⟩₊`: the semigroup algebra over `R` of the free semigroup on
`k` letters. -/
abbrev FreeSemigroupAlgebras (k : ℕ) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (FreeSemigroups k)

/-- The basis `[w]` of `R⟨X_k⟩₊`, indexed by the nonempty words `w`. -/
noncomputable def FreeSemigroupAlgebras.basis (k : ℕ) (R : Type*) [CommRing R] :
    Basis (FreeSemigroups k) R (FreeSemigroupAlgebras k R) :=
  MonoidAlgebra.basis (FreeSemigroups k) R

end Catalogue

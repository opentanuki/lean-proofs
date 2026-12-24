import Catalogue.BicyclicMonoid
import OpenTanuki.Structures.MagmaAlgebra

/-! The bicyclic monoid algebra: O000640 (Bicyclic monoid algebra).

The bicyclic monoid algebra `R[𝓑]` over a commutative ring `R` with identity is the magma algebra
of the bicyclic monoid `𝓑`: the free `R`-module with basis `[q^a p^b]` for `a, b ≥ 0` and the
product `[q^a p^b][q^c p^d] := [q^{a - b + max(b, c)} p^{d - c + max(b, c)}]`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The bicyclic monoid algebra `R[𝓑]`: the magma algebra over `R` of the bicyclic monoid. -/
abbrev BicyclicMonoidAlgebra (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R BicyclicMonoid

/-- The basis `[q^a p^b]` of `R[𝓑]`, indexed by the normal forms `q^a p^b`. -/
noncomputable def BicyclicMonoidAlgebra.basis (R : Type*) [CommRing R] :
    Basis BicyclicMonoid R (BicyclicMonoidAlgebra R) :=
  MonoidAlgebra.basis BicyclicMonoid R

end Catalogue

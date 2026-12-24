import Catalogue.BicyclicMonoidAlgebra
import Catalogue.Properties.BicyclicMonoid

/-! The properties of the bicyclic monoid algebra `R[𝓑]` that the record O000640 asserts: it is
unital and associative, since `𝓑` is (`MagmaAlgebra.isUnital`, `MagmaAlgebra.isAssociative`), and
not commutative over a nonzero ring, by the transfer theorem `MagmaAlgebra.isCommutative_iff`. -/

namespace Catalogue.BicyclicMonoidAlgebra

open OpenTanuki Structures Properties

/-- The bicyclic monoid algebra `R[𝓑]` is unital: the basis element `[q^0p^0]` is the identity. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (BicyclicMonoidAlgebra R) :=
  MagmaAlgebra.isUnital R BicyclicMonoid.isUnital

/-- The bicyclic monoid algebra `R[𝓑]` is associative, since the bicyclic monoid is. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (BicyclicMonoidAlgebra R) :=
  MagmaAlgebra.isAssociative R BicyclicMonoid.isAssociative

/-- Over a nonzero ring `R`, the bicyclic monoid algebra `R[𝓑]` is not commutative: the products
`[p][q] = [1]` and `[q][p] = [qp]` are different basis elements. -/
theorem not_isCommutative (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (BicyclicMonoidAlgebra R) := fun h =>
  BicyclicMonoid.not_isCommutative ((MagmaAlgebra.isCommutative_iff R).1 h)

end Catalogue.BicyclicMonoidAlgebra

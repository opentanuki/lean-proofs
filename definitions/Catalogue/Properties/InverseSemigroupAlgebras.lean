import Catalogue.InverseSemigroupAlgebras
import Catalogue.Properties.InverseSemigroups

/-! The properties of the inverse semigroup algebras `R[S]` that the record O000649 asserts. The
algebra is associative, since `S` is (`isAssociative`). The record's claim that the complex algebra
is semisimple, Munn's theorem, is not proved here. -/

namespace Catalogue.InverseSemigroupAlgebras

open OpenTanuki Structures Properties

/-- The algebra `R[S]` of a finite inverse semigroup `S` is associative, since `S` is. -/
theorem isAssociative (S : Type*) [Semigroup S] [Finite S] (h : IsInverseSemigroup S) (R : Type*)
    [CommRing R] : IsAssociative (InverseSemigroupAlgebras S h R) :=
  MagmaAlgebra.isAssociative R (InverseSemigroups.isAssociative S h)

end Catalogue.InverseSemigroupAlgebras

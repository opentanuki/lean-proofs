import Catalogue.InverseSemigroups
import Catalogue.Properties.Support.MagmasSemigroupsQuandles

/-! The property of the inverse semigroups that the record O000648 asserts: an inverse semigroup
is a semigroup, so it is associative. -/

namespace Catalogue.InverseSemigroups

open Properties

/-- A finite inverse semigroup `S` is associative, being a semigroup. -/
theorem isAssociative (S : Type*) [Semigroup S] [Finite S] (h : IsInverseSemigroup S) :
    IsAssociative (InverseSemigroups S h) :=
  isAssociative_iff.2 mul_assoc

end Catalogue.InverseSemigroups

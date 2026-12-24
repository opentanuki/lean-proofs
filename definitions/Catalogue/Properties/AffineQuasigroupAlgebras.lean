import Catalogue.AffineQuasigroupAlgebras
import Catalogue.Properties.AffineQuasigroups

/-! The properties of the affine quasigroup algebras `R[Aff(A; a, b, c)]` that the record O000621
asserts, with their converses over a nonzero ring: associativity and commutativity hold in the
algebra exactly when they hold in the quasigroup, that is, for `a = b = 1` and for `a = b`. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace AffineQuasigroupAlgebras

variable {A : Type*} [CommRing A] (a b : Aˣ) (c : A) (R : Type*) [CommRing R]

/-- The algebra `R[Aff(A; a, b, c)]` is associative over every commutative ring `R` when
`a = b = 1`. -/
theorem isAssociative (hab : a = 1 ∧ b = 1) :
    Properties.IsAssociative (AffineQuasigroupAlgebras A a b c R) :=
  Structures.MagmaAlgebra.isAssociative R ((AffineQuasigroups.isAssociative_iff a b c).2 hab)

/-- The algebra `R[Aff(A; a, b, c)]` is not associative over a nonzero commutative ring `R` unless
`a = b = 1`. -/
theorem not_isAssociative [Nontrivial R] (hab : ¬(a = 1 ∧ b = 1)) :
    ¬Properties.IsAssociative (AffineQuasigroupAlgebras A a b c R) :=
  Properties.MagmaAlgebra.not_isAssociative R fun h =>
    hab ((AffineQuasigroups.isAssociative_iff a b c).1 h)

/-- The algebra `R[Aff(A; a, b, c)]` is commutative over every commutative ring `R` when `a = b`. -/
theorem isCommutative (hab : a = b) :
    Properties.IsCommutative (AffineQuasigroupAlgebras A a b c R) :=
  Structures.MagmaAlgebra.isCommutative R ((AffineQuasigroups.isCommutative_iff a b c).2 hab)

/-- The algebra `R[Aff(A; a, b, c)]` is not commutative over a nonzero commutative ring `R` when
`a ≠ b`. -/
theorem not_isCommutative [Nontrivial R] (hab : a ≠ b) :
    ¬Properties.IsCommutative (AffineQuasigroupAlgebras A a b c R) :=
  Properties.MagmaAlgebra.not_isCommutative R fun h =>
    hab ((AffineQuasigroups.isCommutative_iff a b c).1 h)

end AffineQuasigroupAlgebras

end Catalogue

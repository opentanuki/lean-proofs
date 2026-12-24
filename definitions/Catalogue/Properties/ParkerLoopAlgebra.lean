import Catalogue.ParkerLoopAlgebra
import Catalogue.Properties.ParkerLoop

/-! The properties of the algebra `R[P]` of the Parker loop that the record O000607 asserts: it is
unital, and over a nonzero ring it is neither associative nor commutative, because the Parker loop
is neither and distinct elements of the loop give independent basis elements. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace ParkerLoopAlgebra

variable (R : Type*) [CommRing R]

/-- The algebra `R[P]` of the Parker loop is unital over every commutative ring `R`. -/
theorem isUnital : Properties.IsUnital (ParkerLoopAlgebra R) :=
  Structures.MagmaAlgebra.isUnital R (isUnital_of_loop ParkerLoop)

/-- The algebra `R[P]` of the Parker loop is not associative over a nonzero commutative ring `R`. -/
theorem not_isAssociative [Nontrivial R] : ¬Properties.IsAssociative (ParkerLoopAlgebra R) :=
  Properties.MagmaAlgebra.not_isAssociative R ParkerLoop.not_isAssociative

/-- The algebra `R[P]` of the Parker loop is not commutative over a nonzero commutative ring `R`. -/
theorem not_isCommutative [Nontrivial R] : ¬Properties.IsCommutative (ParkerLoopAlgebra R) :=
  Properties.MagmaAlgebra.not_isCommutative R ParkerLoop.not_isCommutative

end ParkerLoopAlgebra

end Catalogue

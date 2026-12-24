import Catalogue.SimpleBolLoopOrder96Algebra
import Catalogue.Properties.SimpleBolLoopOrder96

/-! The properties of the algebra `R[B_96]` of the simple Bol loop of order 96 that the record
O000615 asserts: it is unital, and over a nonzero ring it is neither associative nor commutative,
because the loop is neither and distinct elements of the loop give independent basis elements. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace SimpleBolLoopOrder96Algebra

variable (R : Type*) [CommRing R]

/-- The algebra `R[B_96]` is unital over every commutative ring `R`, with identity `[1]`. -/
theorem isUnital : Properties.IsUnital (SimpleBolLoopOrder96Algebra R) :=
  Structures.MagmaAlgebra.isUnital R (isUnital_of_loop SimpleBolLoopOrder96)

/-- The algebra `R[B_96]` is not associative over a nonzero commutative ring `R`. -/
theorem not_isAssociative [Nontrivial R] :
    ¬Properties.IsAssociative (SimpleBolLoopOrder96Algebra R) :=
  Properties.MagmaAlgebra.not_isAssociative R SimpleBolLoopOrder96.not_isAssociative

/-- The algebra `R[B_96]` is not commutative over a nonzero commutative ring `R`. -/
theorem not_isCommutative [Nontrivial R] :
    ¬Properties.IsCommutative (SimpleBolLoopOrder96Algebra R) :=
  Properties.MagmaAlgebra.not_isCommutative R SimpleBolLoopOrder96.not_isCommutative

end SimpleBolLoopOrder96Algebra

end Catalogue

import Catalogue.PaigeLoopAlgebras
import Catalogue.Properties.PaigeLoops

/-! The properties of the Paige loop algebras `R[M*(F)]` that the record O000601 asserts: they are
unital, and over a nonzero ring they are neither associative nor commutative, because the Paige loop
`M*(F)` is neither and distinct elements of the loop give independent basis elements. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace PaigeLoopAlgebras

variable (F : Type*) [Field F] (R : Type*) [CommRing R]

/-- The Paige loop algebra `R[M*(F)]` is unital over every commutative ring `R`. -/
theorem isUnital : Properties.IsUnital (PaigeLoopAlgebras F R) :=
  Structures.MagmaAlgebra.isUnital R (isUnital_of_loop (PaigeLoops F))

/-- The Paige loop algebra `R[M*(F)]` is not associative over a nonzero commutative ring `R`. -/
theorem not_isAssociative [Nontrivial R] : ¬Properties.IsAssociative (PaigeLoopAlgebras F R) :=
  Properties.MagmaAlgebra.not_isAssociative R (PaigeLoops.not_isAssociative F)

/-- The Paige loop algebra `R[M*(F)]` is not commutative over a nonzero commutative ring `R`. -/
theorem not_isCommutative [Nontrivial R] : ¬Properties.IsCommutative (PaigeLoopAlgebras F R) :=
  Properties.MagmaAlgebra.not_isCommutative R (PaigeLoops.not_isCommutative F)

end PaigeLoopAlgebras

end Catalogue

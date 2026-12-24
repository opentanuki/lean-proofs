import Catalogue.OctavianUnitLoopAlgebra
import Catalogue.Properties.OctavianUnitLoop

/-! The properties of the algebra `R[O_240]` of the loop of unit octavians that the record O000613
asserts: it is unital, and over a nonzero ring it is neither associative nor commutative, because
the loop is neither and distinct elements of the loop give independent basis elements. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace OctavianUnitLoopAlgebra

variable (R : Type*) [CommRing R]

/-- The algebra `R[O_240]` is unital over every commutative ring `R`, with identity `[1]`. -/
theorem isUnital : Properties.IsUnital (OctavianUnitLoopAlgebra R) :=
  Structures.MagmaAlgebra.isUnital R (isUnital_of_loop OctavianUnitLoop)

/-- The algebra `R[O_240]` is not associative over a nonzero commutative ring `R`. -/
theorem not_isAssociative [Nontrivial R] : ¬Properties.IsAssociative (OctavianUnitLoopAlgebra R) :=
  Properties.MagmaAlgebra.not_isAssociative R OctavianUnitLoop.not_isAssociative

/-- The algebra `R[O_240]` is not commutative over a nonzero commutative ring `R`. -/
theorem not_isCommutative [Nontrivial R] : ¬Properties.IsCommutative (OctavianUnitLoopAlgebra R) :=
  Properties.MagmaAlgebra.not_isCommutative R OctavianUnitLoop.not_isCommutative

end OctavianUnitLoopAlgebra

end Catalogue

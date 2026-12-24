import Catalogue.SteinerLoopAlgebras
import Catalogue.Properties.SteinerLoops

/-! The properties of the Steiner loop algebras `R[L(S)]` that the record O000609 asserts: they are
unital and commutative, because the Steiner loop `L(S)` is. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace SteinerLoopAlgebras

variable {v : ℕ} (t : SteinerTable v) (R : Type*) [CommRing R]

/-- The Steiner loop algebra `R[L(S)]` is unital over every commutative ring `R`, with identity
`[e]`. -/
theorem isUnital : Properties.IsUnital (SteinerLoopAlgebras t R) :=
  Structures.MagmaAlgebra.isUnital R (isUnital_of_loop (SteinerLoops t))

/-- The Steiner loop algebra `R[L(S)]` is commutative over every commutative ring `R`. -/
theorem isCommutative : Properties.IsCommutative (SteinerLoopAlgebras t R) :=
  Structures.MagmaAlgebra.isCommutative R (SteinerLoops.isCommutative t)

end SteinerLoopAlgebras

end Catalogue

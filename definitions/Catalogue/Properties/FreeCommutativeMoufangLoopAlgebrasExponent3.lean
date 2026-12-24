import Catalogue.FreeCommutativeMoufangLoopAlgebrasExponent3
import Catalogue.Properties.FreeCommutativeMoufangLoopsExponent3

/-! The properties of the algebras `R[F_n]` of the free commutative Moufang loops of exponent three
that the record O000611 asserts: they are unital and commutative, because `F_n` is a commutative
loop, and over a nonzero ring they are not associative for `n ≥ 3`, because `F_n` is not, while
for `n ≤ 2` they are associative (`isAssociative`), because `F_n` is. -/

namespace Catalogue

open OpenTanuki Structures Properties

namespace FreeCommutativeMoufangLoopAlgebrasExponent3

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The algebra `R[F_n]` is unital over every commutative ring `R`, with identity `[1]`. -/
theorem isUnital : Properties.IsUnital (FreeCommutativeMoufangLoopAlgebrasExponent3 n R) :=
  Structures.MagmaAlgebra.isUnital R (isUnital_of_loop (FreeCommutativeMoufangLoopsExponent3 n))

/-- The algebra `R[F_n]` is commutative over every commutative ring `R`. -/
theorem isCommutative : Properties.IsCommutative (FreeCommutativeMoufangLoopAlgebrasExponent3 n R) :=
  Structures.MagmaAlgebra.isCommutative R (FreeCommutativeMoufangLoopsExponent3.isCommutative n)

variable {n} in
/-- The algebra `R[F_n]` is not associative over a nonzero commutative ring `R` for `n ≥ 3`. -/
theorem not_isAssociative [Nontrivial R] (hn : 3 ≤ n) :
    ¬Properties.IsAssociative (FreeCommutativeMoufangLoopAlgebrasExponent3 n R) :=
  Properties.MagmaAlgebra.not_isAssociative R (FreeCommutativeMoufangLoopsExponent3.not_isAssociative hn)

variable {n} in
/-- Let `n ≤ 2`. Then the algebra `R[F_n]` is associative over every commutative ring `R`, since
`F_n` is associative. -/
theorem isAssociative (hn : n ≤ 2) :
    Properties.IsAssociative (FreeCommutativeMoufangLoopAlgebrasExponent3 n R) :=
  Structures.MagmaAlgebra.isAssociative R (FreeCommutativeMoufangLoopsExponent3.isAssociative hn)

end FreeCommutativeMoufangLoopAlgebrasExponent3

end Catalogue

import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.ParkerLoopAlgebra
import Catalogue.RankHelpers.CodeLoops
/-! Over every field, multiplication in the Parker loop algebra, for the Parker loop of order
`2^13 = 8192`, has tensor rank at least `8192`. The algebra is unital of dimension `8192`, so every
element is the product of the identity with itself, and the values of multiplication span the whole
algebra. -/

namespace ParkerLoopAlgebra.R006041

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Parker loop algebra has tensor rank at least `8192`.
-/
theorem main (F : Type*) [Field F] :
    8192 ≤ bilinearRank (parkerLoopAlgebraMultiplication F) := by
  have h := finrank_le_algebraRank F (ParkerLoopAlgebra F)
  rw [finrank_eq_of_basis (ParkerLoopAlgebra.basis F)] at h
  exact h

end ParkerLoopAlgebra.R006041

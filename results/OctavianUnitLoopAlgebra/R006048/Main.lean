import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.OctavianUnitLoopAlgebra

/-! Over every field, multiplication in the unit octavian loop algebra, for the loop of the 240 unit
octavians, has tensor rank at least `240`. The algebra is unital of dimension `240`, so every
element is the product of the identity with itself, and the values of multiplication span the whole
algebra. -/

namespace OctavianUnitLoopAlgebra.R006048

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the unit octavian loop algebra has tensor rank at least
`240`. -/
theorem main (F : Type*) [Field F] :
    240 ≤ bilinearRank (unitOctavianLoopAlgebraMultiplication F) := by
  have h := finrank_le_algebraRank F (OctavianUnitLoopAlgebra F)
  rw [finrank_eq_of_basis (OctavianUnitLoopAlgebra.basis F)] at h
  exact h

end OctavianUnitLoopAlgebra.R006048

import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.QuaternionGroupAlgebra

/-! Over every field, multiplication in `F[Q_8]`, for the quaternion group `Q_8`, has tensor rank at
least `8`. The algebra is unital of dimension `8`, so every element is the product of the identity
with itself, and the values of multiplication span the whole algebra. -/

namespace QuaternionGroupAlgebra.R006024

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[Q_8]` has tensor rank at least `8`. -/
theorem main (F : Type*) [Field F] :
    8 ≤ bilinearRank (quaternionGroupAlgebraMultiplication F) := by
  have h := finrank_le_algebraRank F (QuaternionGroupAlgebra F)
  rw [finrank_eq_of_basis (QuaternionGroupAlgebra.basis F)] at h
  exact h

end QuaternionGroupAlgebra.R006024

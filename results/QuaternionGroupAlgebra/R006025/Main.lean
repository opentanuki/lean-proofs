import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.QuaternionGroupAlgebra

/-! Over every nonzero commutative ring, multiplication in `R[Q_8]`, for the quaternion group `Q_8`,
has tensor rank at most `64`. One product suffices for each of the `64` pairs of basis elements. -/

namespace QuaternionGroupAlgebra.R006025

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, multiplication in `R[Q_8]` has tensor rank at most `64`. -/
theorem main (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (quaternionGroupAlgebraMultiplication R) ≤ 64 := by
  have h := bilinearRank_le_finrank_mul_finrank (quaternionGroupAlgebraMultiplication R)
  rw [finrank_eq_of_basis (QuaternionGroupAlgebra.basis R)] at h
  exact h.trans_eq (by ring)

end QuaternionGroupAlgebra.R006025

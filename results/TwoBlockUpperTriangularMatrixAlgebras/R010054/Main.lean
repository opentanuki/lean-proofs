import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RankHelpers.TriangularMatrixAlgebras
/-! Over every field, the multiplication of the two-block upper triangular matrices `T_{a,b}` has
tensor rank at least `a^2 + ab + b^2`. The algebra is a subalgebra of `M_{a+b}` that contains the
identity matrix and has dimension `a^2 + ab + b^2`, so the values of its product span it. -/

namespace TwoBlockUpperTriangularMatrixAlgebras.R010054

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the multiplication of the two-block upper triangular matrices `T_{a,b}(F)`
has tensor rank at least `a ^ 2 + a * b + b ^ 2`. -/
theorem main (a b : ℕ) (F : Type*) [Field F] :
    a ^ 2 + a * b + b ^ 2 ≤ bilinearRank (twoBlockUpperTriangularMatrixMultiplication a b F) := by
  have h := finrank_le_algebraRank F (TwoBlockUpperTriangularMatrixAlgebras a b F)
  rw [finrank_eq_of_basis (TwoBlockUpperTriangularMatrixAlgebras.basis a b F)] at h
  exact h

end TwoBlockUpperTriangularMatrixAlgebras.R010054

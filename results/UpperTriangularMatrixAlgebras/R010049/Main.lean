import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RankHelpers.TriangularMatrixAlgebras
/-! Over every field, the multiplication of the upper triangular `n × n` matrices has tensor rank at
least `n(n+1)/2`. The algebra `T_n` is associative with the identity matrix as identity and has
dimension `n(n+1)/2`, so the values of the product span it. -/

namespace UpperTriangularMatrixAlgebras.R010049

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the multiplication of the upper triangular `n × n` matrices over `F` has
tensor rank at least `n * (n + 1) / 2`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    n * (n + 1) / 2 ≤ bilinearRank (upperTriangularMatrixMultiplication n F) := by
  have h := finrank_le_algebraRank F (UpperTriangularMatrixAlgebras n F)
  rw [finrank_eq_of_basis (UpperTriangularMatrixAlgebras.basis n F)] at h
  exact h

end UpperTriangularMatrixAlgebras.R010049

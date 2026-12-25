import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.RankHelpers.TriangularMatrixAlgebras
/-! Over every commutative ring with the strong rank condition, the multiplication of the strictly
upper triangular `n × n` matrices has tensor rank at most `≤ft({n(n-1)}{2}\right)^2`, the square of
the dimension: expanding both arguments in a basis uses one product for each pair of basis elements.
-/

namespace StrictlyUpperTriangularMatrixAlgebras.R010052

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the multiplication of the
strictly upper triangular `n × n` matrices over `R` has tensor rank at most `(n * (n - 1) / 2) ^ 2`.
-/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (strictlyUpperTriangularMatrixMultiplication n R) ≤ (n * (n - 1) / 2) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (strictlyUpperTriangularMatrixMultiplication n R)
  rw [finrank_eq_of_basis (StrictlyUpperTriangularMatrixAlgebras.basis n R)] at h
  exact h.trans_eq (sq _).symm

end StrictlyUpperTriangularMatrixAlgebras.R010052

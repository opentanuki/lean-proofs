import Catalogue.RankHelpers.MatrixCoordinates
import Catalogue.Maps.UpperTriangularTimesLowerTriangularMatrixMultiplication

/-! Over every field, the product of an upper triangular `n × n` matrix and a lower triangular
`n × n` matrix has tensor rank at least `n^2`. Each of these matrix units `E_{ik}` of the output is
the product of two matrices of the given shapes with a single coordinate `±1`, so the output basis
vectors at these positions are values of the map and the values span a space of dimension at least
`n^2`: `E_{ik} = E_{ik} E_{kk}` for `i ≤ k` and `E_{ik} = E_{ii} E_{ik}` for `i > k`. -/

namespace MatrixAlgebras.R010111

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of an upper triangular `n × n` matrix and a lower triangular
`n × n` matrix over `F` has tensor rank at least `n ^ 2`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    n ^ 2 ≤ bilinearRank (upperTriangularTimesLowerTriangularMatrixMultiplication F n) := by
  have h := card_le_bilinearRank_of_matrix_units (upperTriangularTimesLowerTriangularMatrixMultiplication F n) _ _
    (fun x y => upperTriangularTimesLowerTriangularMatrixMultiplication_apply F n x y) (Finset.univ) fun ik hik => ?_
  · simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using h
  obtain ⟨i, k⟩ := ik
  rcases le_or_gt i k with hik | hik
  · refine ⟨Pi.single (upperCoord n i k hik) 1, Pi.single (lowerCoord n k k le_rfl) 1, ?_⟩
    rw [upperOfCoords_single, lowerOfCoords_single, Matrix.single_mul_single_same, one_mul]
  · refine ⟨Pi.single (upperCoord n i i le_rfl) 1, Pi.single (lowerCoord n i k hik.le) 1, ?_⟩
    rw [upperOfCoords_single, lowerOfCoords_single, Matrix.single_mul_single_same, one_mul]

end MatrixAlgebras.R010111

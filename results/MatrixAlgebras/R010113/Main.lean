import Catalogue.RankHelpers.MatrixCoordinates
import Catalogue.Maps.UpperTriangularTimesSymmetricMatrixMultiplication

/-! Over every field, the product of an upper triangular `n × n` matrix and a symmetric `n × n`
matrix has tensor rank at least `n^2`. Each of these matrix units `E_{ik}` of the output is the
product of two matrices of the given shapes with a single coordinate `±1`, so the output basis
vectors at these positions are values of the map and the values span a space of dimension at least
`n^2`: `E_{ik} = E_{ii} (E_{ik} + E_{ki})` for `i ≠ k` and `E_{ii} = E_{ii} E_{ii}`. -/

namespace MatrixAlgebras.R010113

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of an upper triangular `n × n` matrix and a symmetric `n × n`
matrix over `F` has tensor rank at least `n ^ 2`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    n ^ 2 ≤ bilinearRank (upperTriangularTimesSymmetricMatrixMultiplication F n) := by
  have h := card_le_bilinearRank_of_matrix_units (upperTriangularTimesSymmetricMatrixMultiplication F n) _ _
    (fun x y => upperTriangularTimesSymmetricMatrixMultiplication_apply F n x y) (Finset.univ) fun ik hik => ?_
  · simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using h
  obtain ⟨i, k⟩ := ik
  by_cases hne : i = k
  · subst hne
    refine ⟨Pi.single (upperCoord n i i le_rfl) 1, Pi.single (upperCoord n i i le_rfl) 1, ?_⟩
    rw [upperOfCoords_single, symmetricOfCoords_single_diag, Matrix.single_mul_single_same, one_mul]
  · obtain ⟨y, hy⟩ := exists_symmetricOfCoords_eq (R := F) hne
    refine ⟨Pi.single (upperCoord n i i le_rfl) 1, y, ?_⟩
    rw [upperOfCoords_single, hy, mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hne, one_mul, add_zero]

end MatrixAlgebras.R010113

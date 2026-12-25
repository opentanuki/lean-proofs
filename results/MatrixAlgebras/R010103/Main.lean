import Catalogue.RankHelpers.MatrixCoordinates
import Catalogue.Maps.UpperTriangularTimesDenseMatrixMultiplication

/-! Over every field, the product of an upper triangular `n × n` matrix and a dense `n × p` matrix
has tensor rank at least `np`. Each of these matrix units `E_{ik}` of the output is the product of
two matrices of the given shapes with a single coordinate `±1`, so the output basis vectors at these
positions are values of the map and the values span a space of dimension at least `np`: the diagonal
matrix unit `E_{ii}` is of this shape and `E_{ii} E_{ik} = E_{ik}` for every matrix unit `E_{ik}` of
the second factor. -/

namespace MatrixAlgebras.R010103

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of an upper triangular `n × n` matrix and a dense `n × p`
matrix over `F` has tensor rank at least `n * p`. -/
theorem main (n p : ℕ) (F : Type*) [Field F] :
    n * p ≤ bilinearRank (upperTriangularTimesDenseMatrixMultiplication F n p) := by
  have h := card_le_bilinearRank_of_matrix_units (upperTriangularTimesDenseMatrixMultiplication F n p) _ _
    (fun x y => upperTriangularTimesDenseMatrixMultiplication_apply F n p x y) Finset.univ fun ik _ => ?_
  · simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h
  obtain ⟨i, k⟩ := ik
  refine ⟨Pi.single (upperCoord n i i le_rfl) 1, Pi.single (finProdFinEquiv (i, k)) 1, ?_⟩
  rw [upperOfCoords_single, denseOfCoords_single, Matrix.single_mul_single_same, one_mul]

end MatrixAlgebras.R010103

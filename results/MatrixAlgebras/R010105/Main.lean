import Catalogue.RankHelpers.MatrixCoordinates
import Catalogue.Maps.SymmetricTimesDenseMatrixMultiplication

/-! Over every field, the product of a symmetric `n × n` matrix and a dense `n × p` matrix has
tensor rank at least `np`. Each of these matrix units `E_{ik}` of the output is the product of two
matrices of the given shapes with a single coordinate `±1`, so the output basis vectors at these
positions are values of the map and the values span a space of dimension at least `np`: the diagonal
matrix unit `E_{ii}` is of this shape and `E_{ii} E_{ik} = E_{ik}` for every matrix unit `E_{ik}` of
the second factor. -/

namespace MatrixAlgebras.R010105

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of a symmetric `n × n` matrix and a dense `n × p` matrix over
`F` has tensor rank at least `n * p`. -/
theorem main (n p : ℕ) (F : Type*) [Field F] :
    n * p ≤ bilinearRank (symmetricTimesDenseMatrixMultiplication F n p) := by
  have h := card_le_bilinearRank_of_matrix_units (symmetricTimesDenseMatrixMultiplication F n p) _ _
    (fun x y => symmetricTimesDenseMatrixMultiplication_apply F n p x y) Finset.univ fun ik _ => ?_
  · simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h
  obtain ⟨i, k⟩ := ik
  refine ⟨Pi.single (upperCoord n i i le_rfl) 1, Pi.single (finProdFinEquiv (i, k)) 1, ?_⟩
  rw [symmetricOfCoords_single_diag, denseOfCoords_single, Matrix.single_mul_single_same, one_mul]

end MatrixAlgebras.R010105

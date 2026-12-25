import Catalogue.RankHelpers.MatrixCoordinates
import Catalogue.Maps.SymmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication

/-! Over every field, the product of a symmetric `n × n` matrix and a zero-diagonal skew-symmetric
`n × n` matrix has tensor rank at least `n^2 - n`. Each of these matrix units `E_{ik}` of the output
is the product of two matrices of the given shapes with a single coordinate `±1`, so the output
basis vectors at these positions are values of the map and the values span a space of dimension at
least `n^2 - n`: `E_{ik} = E_{ii} (E_{ik} - E_{ki})` for every `i ≠ k`. -/

namespace MatrixAlgebras.R010123

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of a symmetric `n × n` matrix and a zero-diagonal
skew-symmetric `n × n` matrix over `F` has tensor rank at least `n ^ 2 - n`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    n ^ 2 - n ≤ bilinearRank (symmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication F n) := by
  have h := card_le_bilinearRank_of_matrix_units (symmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication F n) _ _
    (fun x y => symmetricTimesZeroDiagonalSkewSymmetricMatrixMultiplication_apply F n x y) (Finset.univ.offDiag) fun ik hik => ?_
  · rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h
    rwa [sq]
  obtain ⟨i, k⟩ := ik
  have hne : i ≠ k := (Finset.mem_offDiag.mp hik).2.2
  obtain ⟨y, hy⟩ := exists_skewOfCoords_eq (R := F) hne
  refine ⟨Pi.single (upperCoord n i i le_rfl) 1, y, ?_⟩
  rw [symmetricOfCoords_single_diag, hy, mul_sub, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hne, one_mul, sub_zero]

end MatrixAlgebras.R010123

import Catalogue.RankHelpers.MatrixCoordinates
import Catalogue.Maps.UpperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication

/-! Over every field, the product of an upper triangular `n × n` matrix and a zero-diagonal
skew-symmetric `n × n` matrix has tensor rank at least `n^2 - 1`. Each of these matrix units
`E_{ik}` of the output is the product of two matrices of the given shapes with a single coordinate
`±1`, so the output basis vectors at these positions are values of the map and the values span a
space of dimension at least `n^2 - 1`: `E_{ik} = E_{ii} (E_{ik} - E_{ki})` for `i ≠ k` and
`E_{ii} = E_{i,n} (E_{n,i} - E_{i,n})` for `i < n`, which covers every matrix unit except `E_{nn}`.
-/

namespace MatrixAlgebras.R010125

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of an upper triangular `n × n` matrix and a zero-diagonal
skew-symmetric `n × n` matrix over `F` has tensor rank at least `n ^ 2 - 1`. -/
theorem main (n : ℕ) (hn : 0 < n) (F : Type*) [Field F] :
    n ^ 2 - 1 ≤ bilinearRank (upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication F n) := by
  have h := card_le_bilinearRank_of_matrix_units (upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication F n) _ _
    (fun x y => upperTriangularTimesZeroDiagonalSkewSymmetricMatrixMultiplication_apply F n x y) (Finset.univ.erase (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)) fun ik hik => ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
    rwa [sq]
  obtain ⟨i, k⟩ := ik
  have hik' : (i, k) ≠ (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := Finset.ne_of_mem_erase hik
  by_cases hne : i = k
  · subst hne
    have hl : i ≠ ⟨n - 1, by omega⟩ := fun h => hik' (by rw [h])
    have hlt : i < ⟨n - 1, by omega⟩ := by
      have := i.isLt
      have : (i : ℕ) ≠ n - 1 := fun h => hl (Fin.ext h)
      exact Fin.lt_def.mpr (show (i : ℕ) < n - 1 by omega)
    obtain ⟨y, hy⟩ := exists_skewOfCoords_eq (R := F) hl.symm
    refine ⟨Pi.single (upperCoord n i ⟨n - 1, by omega⟩ hlt.le) 1, y, ?_⟩
    rw [upperOfCoords_single, hy, mul_sub, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hl.symm, one_mul, sub_zero]
  · obtain ⟨y, hy⟩ := exists_skewOfCoords_eq (R := F) hne
    refine ⟨Pi.single (upperCoord n i i le_rfl) 1, y, ?_⟩
    rw [upperOfCoords_single, hy, mul_sub, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hne, one_mul, sub_zero]

end MatrixAlgebras.R010125

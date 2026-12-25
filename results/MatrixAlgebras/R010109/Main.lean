import Catalogue.RankHelpers.MatrixCoordinates
import Catalogue.Maps.ZeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication

/-! Over every field, the product of a zero-diagonal skew-symmetric `n × n` matrix and a dense
`n × p` matrix has tensor rank at least `np`. Each of these matrix units `E_{ik}` of the output is
the product of two matrices of the given shapes with a single coordinate `±1`, so the output basis
vectors at these positions are values of the map and the values span a space of dimension at least
`np`: `(E_{ij} - E_{ji}) E_{jk} = E_{ik}` for every `j ≠ i`, which exists when `n ≥ 2`. -/

namespace MatrixAlgebras.R010109

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of a zero-diagonal skew-symmetric `n × n` matrix and a dense
`n × p` matrix over `F` has tensor rank at least `n * p`. -/
theorem main (n p : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    n * p ≤ bilinearRank (zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication F n p) := by
  have h := card_le_bilinearRank_of_matrix_units
    (zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication F n p) _ _
    (fun x y => zeroDiagonalSkewSymmetricTimesDenseMatrixMultiplication_apply F n p x y)
    Finset.univ fun ik _ => ?_
  · simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h
  obtain ⟨i, k⟩ := ik
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i :=
    ⟨if (i : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun h => by
      split_ifs at h with h0 <;> simp [Fin.ext_iff] at h <;> omega⟩
  obtain ⟨x, hx⟩ := exists_skewOfCoords_eq (R := F) hj.symm
  refine ⟨x, Pi.single (finProdFinEquiv (j, k)) 1, ?_⟩
  rw [hx, denseOfCoords_single, Matrix.sub_mul, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hj.symm, one_mul, sub_zero]

end MatrixAlgebras.R010109

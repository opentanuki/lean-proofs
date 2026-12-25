import Catalogue.RankHelpers.MatrixCoordinates
import Catalogue.Maps.ProductOfTwoZeroDiagonalSkewSymmetricMatrices

/-! Over every field, the product of a zero-diagonal skew-symmetric `n × n` matrix and a
zero-diagonal skew-symmetric `n × n` matrix has tensor rank at least `n^2 - n`. Each of these matrix
units `E_{ik}` of the output is the product of two matrices of the given shapes with a single
coordinate `±1`, so the output basis vectors at these positions are values of the map and the values
span a space of dimension at least `n^2 - n`: `E_{ik} = (E_{ij} - E_{ji})(E_{jk} - E_{kj})` for
distinct `i`, `j`, `k`, which exist when `n ≥ 3`. -/

namespace MatrixAlgebras.R010127

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of a zero-diagonal skew-symmetric `n × n` matrix and a
zero-diagonal skew-symmetric `n × n` matrix over `F` has tensor rank at least `n ^ 2 - n`. -/
theorem main (n : ℕ) (hn : 3 ≤ n) (F : Type*) [Field F] :
    n ^ 2 - n ≤ bilinearRank (productOfTwoZeroDiagonalSkewSymmetricMatrices F n) := by
  have h := card_le_bilinearRank_of_matrix_units (productOfTwoZeroDiagonalSkewSymmetricMatrices F n) _ _
    (fun x y => productOfTwoZeroDiagonalSkewSymmetricMatrices_apply F n x y) (Finset.univ.offDiag) fun ik hik => ?_
  · rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h
    rwa [sq]
  obtain ⟨i, k⟩ := ik
  have hne : i ≠ k := (Finset.mem_offDiag.mp hik).2.2
  obtain ⟨j, hji, hjk⟩ : ∃ j : Fin n, j ≠ i ∧ j ≠ k := by
    by_cases h0 : (0 : ℕ) ≠ i ∧ (0 : ℕ) ≠ k
    · exact ⟨⟨0, by omega⟩, fun h => h0.1 (by rw [← h]), fun h => h0.2 (by rw [← h])⟩
    · by_cases h1 : (1 : ℕ) ≠ i ∧ (1 : ℕ) ≠ k
      · exact ⟨⟨1, by omega⟩, fun h => h1.1 (by rw [← h]), fun h => h1.2 (by rw [← h])⟩
      · refine ⟨⟨2, by omega⟩, fun h => ?_, fun h => ?_⟩ <;>
          simp only [Fin.ext_iff] at h hne <;> omega
  obtain ⟨x, hx⟩ := exists_skewOfCoords_eq (R := F) hji.symm
  obtain ⟨y, hy⟩ := exists_skewOfCoords_eq (R := F) hjk
  refine ⟨x, y, ?_⟩
  rw [hx, hy, sub_mul, mul_sub, mul_sub, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hjk, Matrix.single_mul_single_of_ne _ _ _ _ hji.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hne, one_mul]
  simp

end MatrixAlgebras.R010127

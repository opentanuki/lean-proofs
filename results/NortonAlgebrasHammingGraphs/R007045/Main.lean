import OpenTanuki.Algebra.NaiveBounds
import Catalogue.NortonAlgebrasHammingGraphs

/-! Over every field, the Norton product of the Hamming graph `H(n, q)` on its eigenspace of index
`i` has tensor rank at most the square of the dimension `n.choose i * (q - 1) ^ i` of the algebra:
expanding both factors in the basis writes the map with one product for each pair of basis elements. -/

namespace NortonAlgebrasHammingGraphs.R007045

open OpenTanuki Catalogue Module

/-- Over every field, the Norton product of the Hamming graph `H(n, q)` on its eigenspace of index
`i` has tensor rank at most `(n.choose i * (q - 1) ^ i) ^ 2`: one product for each pair of basis
elements. -/
theorem main (n q i : ℕ) (F : Type*) [Field F] :
    bilinearRank (nortonHammingProduct n q i F) ≤ (n.choose i * (q - 1) ^ i) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (nortonHammingProduct n q i F)
  rw [finrank_eq_of_basis (NortonAlgebrasHammingGraphs.basis n q i F)] at h
  exact le_of_le_of_eq h (sq _).symm

end NortonAlgebrasHammingGraphs.R007045

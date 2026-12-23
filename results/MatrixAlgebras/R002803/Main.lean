import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of an upper triangular and a lower triangular 3 × 3 matrix has tensor rank at most 13.
The bound comes from the scheme `ul-333-rank13-rec-0-2-5-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002803

open OpenTanuki SparseDecomposition

private def part0 : List (Term 6 6 9 ℤ) := [
  ⟨[(2, 1), (4, 2), (5, -2)], [(5, 1)], [(0, 52), (1, 44), (2, 1), (3, 3), (4, 2), (5, 1), (6, 2), (8, 1)]⟩,
  ⟨[(4, 1), (5, -1)], [(5, 1)], [(0, -106), (1, -90), (2, -2), (3, 1), (5, -1), (6, -4), (8, -2)]⟩,
  ⟨[(2, 1), (4, -1), (5, 7)], [(1, 2), (3, 1), (5, -9)], [(0, 2), (1, 2), (3, 1), (4, 1)]⟩,
  ⟨[(1, 1), (2, -1), (3, -2), (4, 2), (5, -9)], [(2, 1)], [(1, 1)]⟩,
  ⟨[(2, 1), (5, -1)], [(5, 1)], [(0, -42), (1, -37), (3, -2), (4, -1), (5, -1), (6, -2), (8, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 2), (3, 1), (4, -2), (5, 14)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(5, 1)], [(3, 1), (4, -2), (5, -2)], [(0, 5), (1, 5), (3, -2), (4, -2), (6, -1), (7, -1)]⟩,
  ⟨[(3, 1), (4, -2), (5, 4)], [(1, 1), (2, -1), (3, 1), (4, -1), (5, -3)], [(0, -1), (3, -1)]⟩,
  ⟨[(1, 1), (2, -2), (3, -1), (4, 2), (5, -14)], [(0, 1), (1, 1)], [(0, 1)]⟩,
  ⟨[(2, 1), (4, -2), (5, 9)], [(2, 1), (4, 1), (5, -5)], [(0, -1), (1, -1), (3, -1), (4, -1)]⟩,
  ⟨[(5, 1)], [(3, 1), (4, -1), (5, -2)], [(0, -10), (1, -5), (3, 4), (4, 2), (6, 2), (7, 1)]⟩,
  ⟨[(3, 1), (4, -1), (5, 2)], [(1, 2), (2, -2), (3, 1), (4, -1), (5, -3)], [(1, -2), (4, -1)]⟩,
  ⟨[(2, 1), (3, -1), (5, 5)], [(1, 2), (2, -1), (3, 1), (4, -1), (5, -3)], [(0, -1), (1, -2), (3, -1), (4, -1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 6 6 9 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.upperTimesLower (R := ℤ) 3 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 13. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.upperTimesLower (R := S) 3) ≤ 13 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 6 6
    (StructuredMatMul.Shape.upper.coeff 3) (StructuredMatMul.Shape.lower.coeff 3) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 13. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.upperTimesLower (R := F) 3) ≤ 13 :=
  rank_le F

end MatrixAlgebras.R002803

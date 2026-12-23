import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of an upper triangular 3 × 3 matrix and a dense 3 × 3 matrix has tensor rank at most 17.
The bound comes from the scheme `ug-333-rank17-rec-6-0-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002773

open OpenTanuki SparseDecomposition

private def part0 : List (Term 6 9 9 ℤ) := [
  ⟨[(0, 5), (1, 1), (2, 1), (3, -2), (4, -2), (5, 2)], [(6, 1)], [(0, -1), (2, -1), (3, -1), (5, -1)]⟩,
  ⟨[(1, 1), (3, -1)], [(3, 1), (4, -1), (5, -1)], [(0, -2), (1, -2), (2, 1), (3, 2), (4, 2), (5, 2)]⟩,
  ⟨[(5, 1)], [(6, 1), (8, -1)], [(1, 1), (2, -1), (7, -1), (8, -1)]⟩,
  ⟨[(1, 2), (3, -1)], [(3, 1), (4, -1), (5, -1)], [(2, -1), (3, -1), (4, -1), (5, -1)]⟩,
  ⟨[(3, 1)], [(3, 1), (5, -1)], [(0, 2), (1, 2), (3, 1), (4, 1)]⟩,
  ⟨[(0, 1), (1, -1), (3, 2)], [(3, 3), (4, -2), (5, -2), (6, -1)], [(0, -1), (1, -1)]⟩,
  ⟨[(0, 1), (2, 1), (4, -1), (5, 1)], [(3, 1), (4, -1), (6, -1), (7, 1)], [(1, 1), (2, -1)]⟩,
  ⟨[(4, 1)], [(6, 1), (8, -1)], [(2, 3), (4, -2), (5, -1), (7, -2)]⟩,
  ⟨[(0, 1)], [(0, 1), (1, -1), (2, -1)], [(0, -2), (1, -2), (2, -1)]⟩,
  ⟨[(5, 1)], [(6, 1)], [(3, 1), (5, 1), (6, 1), (8, 1)]⟩,
  ⟨[(4, 2), (5, -1)], [(6, 1), (7, 1), (8, -1)], [(1, 1), (2, -1), (7, -1)]⟩,
  ⟨[(0, 5), (1, 1), (2, 1), (3, -1), (4, -1), (5, 1)], [(3, 1), (4, -1)], [(0, 2), (2, 2), (3, 1), (5, 1)]⟩,
  ⟨[(4, 1)], [(6, 2), (7, 1), (8, -2)], [(1, -1), (4, 1), (7, 2)]⟩,
  ⟨[(0, 5), (1, 1), (2, 1), (3, -2), (4, -1), (5, 1)], [(3, 1), (4, -1), (6, -1)], [(0, -2), (1, -1), (2, -1), (3, -1), (5, -1)]⟩,
  ⟨[(2, 1), (4, 1)], [(6, 1), (7, -1), (8, -1)], [(2, -1)]⟩,
  ⟨[(0, 1)], [(0, 1), (1, -1), (3, -4), (4, 4), (6, -1), (7, 1)], [(0, 2), (1, 1), (2, 1)]⟩,
  ⟨[(0, 1)], [(0, 1), (2, -2), (3, 11), (4, -10), (5, -2), (6, -4), (7, -2)], [(0, 1), (1, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 6 9 9 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.upperTimesDense (R := ℤ) 3 3 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 17. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.upperTimesDense (R := S) 3 3) ≤ 17 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 6 9
    (StructuredMatMul.Shape.upper.coeff 3) (StructuredMatMul.denseCoeff 3 3) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 17. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.upperTimesDense (R := F) 3 3) ≤ 17 :=
  rank_le F

end MatrixAlgebras.R002773

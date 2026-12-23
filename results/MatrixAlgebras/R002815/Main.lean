import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of an upper triangular and a symmetric 3 × 3 matrix has tensor rank at most 14.
The bound comes from the scheme `us-333-rank14-rec-0-6-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002815

open OpenTanuki SparseDecomposition

private def part0 : List (Term 6 6 9 ℤ) := [
  ⟨[(3, 1), (4, 1)], [(4, 1)], [(3, 1), (4, 1), (5, 1)]⟩,
  ⟨[(2, 1)], [(2, 1), (4, 1), (5, -1)], [(2, -1)]⟩,
  ⟨[(1, 1), (2, 1)], [(4, 1)], [(1, 1), (2, 1)]⟩,
  ⟨[(5, 1)], [(4, 1)], [(7, 1), (8, 1)]⟩,
  ⟨[(3, 1)], [(1, 1), (3, -1)], [(4, -1)]⟩,
  ⟨[(0, 1), (1, 1)], [(1, 1)], [(0, 1), (1, 1)]⟩,
  ⟨[(5, 1)], [(2, 1), (4, 1), (5, -1)], [(6, 1)]⟩,
  ⟨[(4, 1)], [(4, 1), (5, -1)], [(3, -1), (5, -1)]⟩,
  ⟨[(1, 1)], [(1, 1), (3, -1), (4, 1)], [(1, -1)]⟩,
  ⟨[(3, 1)], [(1, 1), (4, -1)], [(3, 1), (4, 1)]⟩,
  ⟨[(4, 1)], [(2, 1), (5, -1)], [(3, 1)]⟩,
  ⟨[(5, 1)], [(4, 1), (5, -1)], [(6, -1), (8, -1)]⟩,
  ⟨[(0, 1), (2, 1)], [(2, 1)], [(0, 1), (2, 1)]⟩,
  ⟨[(0, 1)], [(0, 1), (1, -1), (2, -1)], [(0, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 6 6 9 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.upperTimesSymmetric (R := ℤ) 3 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 14. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.upperTimesSymmetric (R := S) 3) ≤ 14 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 6 6
    (StructuredMatMul.Shape.upper.coeff 3) (StructuredMatMul.Shape.symmetric.coeff 3) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 14. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.upperTimesSymmetric (R := F) 3) ≤ 14 :=
  rank_le F

end MatrixAlgebras.R002815

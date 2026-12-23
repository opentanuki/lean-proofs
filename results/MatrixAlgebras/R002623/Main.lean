import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of an upper triangular and a lower triangular 2 × 2 matrix has tensor rank at most 5.
The bound comes from the monomial decomposition, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002623

open OpenTanuki SparseDecomposition

private def part0 : List (Term 3 3 4 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(1, 1)], [(1, 1)], [(0, 1)]⟩,
  ⟨[(1, 1)], [(2, 1)], [(1, 1)]⟩,
  ⟨[(2, 1)], [(1, 1)], [(2, 1)]⟩,
  ⟨[(2, 1)], [(2, 1)], [(3, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 3 3 4 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.upperTimesLower (R := ℤ) 2 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 5. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.upperTimesLower (R := S) 2) ≤ 5 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 3 3
    (StructuredMatMul.Shape.upper.coeff 2) (StructuredMatMul.Shape.lower.coeff 2) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 5. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.upperTimesLower (R := F) 2) ≤ 5 :=
  rank_le F

end MatrixAlgebras.R002623

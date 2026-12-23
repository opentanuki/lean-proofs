import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of an upper triangular 2 × 2 matrix and a dense 2 × 2 matrix has tensor rank at most 6.
The bound comes from the monomial decomposition, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002605

open OpenTanuki SparseDecomposition

private def part0 : List (Term 3 4 4 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(0, 1)], [(1, 1)], [(1, 1)]⟩,
  ⟨[(1, 1)], [(2, 1)], [(0, 1)]⟩,
  ⟨[(1, 1)], [(3, 1)], [(1, 1)]⟩,
  ⟨[(2, 1)], [(2, 1)], [(2, 1)]⟩,
  ⟨[(2, 1)], [(3, 1)], [(3, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 3 4 4 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.upperTimesDense (R := ℤ) 2 2 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 6. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.upperTimesDense (R := S) 2 2) ≤ 6 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 3 4
    (StructuredMatMul.Shape.upper.coeff 2) (StructuredMatMul.denseCoeff 2 2) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 6. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.upperTimesDense (R := F) 2 2) ≤ 6 :=
  rank_le F

end MatrixAlgebras.R002605

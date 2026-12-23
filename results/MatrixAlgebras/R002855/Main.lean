import OpenTanuki.Catalogue.StructuredMatMul

/-! Over the field with two elements, the product of a zero-diagonal skew-symmetric 3 × 3 matrix and a dense 3 × 3 matrix has tensor rank at most 15.
The bound comes from the scheme `kg-333-rank15-rec-0-0-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002855

open OpenTanuki SparseDecomposition

private def part0 : List (Term 3 9 9 ℤ) := [
  ⟨[(0, 1)], [(2, 1)], [(2, -1), (5, -1), (8, -1)]⟩,
  ⟨[(2, 1)], [(3, 1), (6, 1)], [(0, -1), (4, -1), (5, -1), (6, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1)], [(1, 1), (4, -1), (5, 1)], [(8, -1)]⟩,
  ⟨[(2, 1)], [(3, 1), (6, 1), (8, 1)], [(4, 1), (5, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(2, 1), (5, 1)], [(2, 1), (8, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(0, 1), (4, 1)], [(1, 1), (7, 1)]⟩,
  ⟨[(1, 1)], [(4, 1), (7, 1)], [(1, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1)], [(1, 1), (4, -1)], [(7, 1), (8, 1)]⟩,
  ⟨[(1, 1), (2, 1)], [(6, 1)], [(0, 1), (3, 1), (6, 1)]⟩,
  ⟨[(1, 1)], [(0, 1), (6, 1)], [(3, -1), (6, -1)]⟩,
  ⟨[(1, 1)], [(2, 1), (5, 1), (8, 1)], [(2, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(0, 1)], [(1, -1), (3, -1), (7, -1)]⟩,
  ⟨[(0, 1), (2, 1)], [(3, 1)], [(0, 1)]⟩,
  ⟨[(0, 1), (2, 1)], [(1, 1)], [(4, -1), (7, -1)]⟩,
  ⟨[(2, 1)], [(1, 1), (7, 1), (8, -1)], [(4, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 3 9 9 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.skewTimesDense (R := ℤ) 3 3 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 15. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.skewTimesDense (R := S) 3 3) ≤ 15 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 3 9
    (StructuredMatMul.Shape.skew.coeff 3) (StructuredMatMul.denseCoeff 3 3) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over the field with two elements, the product has tensor rank at most 15. -/
theorem main : tensorRank (Tensor.skewTimesDense (R := ZMod 2) 3 3) ≤ 15 :=
  rank_le (ZMod 2)

end MatrixAlgebras.R002855

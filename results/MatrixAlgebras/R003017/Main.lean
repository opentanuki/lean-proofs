import OpenTanuki.Catalogue.StructuredMatMul

/-! Over the field with two elements, the product of an upper triangular and a symmetric 4 × 4 matrix has tensor rank at most 29.
The bound comes from the scheme `us-444-rank29-rec-0-9-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R003017

open OpenTanuki SparseDecomposition

private def part0 : List (Term 10 10 16 ℤ) := [
  ⟨[(0, 1), (3, 1), (7, -1), (8, -1)], [(3, 1)], [(8, -1), (10, -1), (11, -1)]⟩,
  ⟨[(3, 1)], [(3, 1), (6, 1), (8, 1), (9, -1)], [(3, -1)]⟩,
  ⟨[(4, 1), (6, 1)], [(5, 1), (6, -1), (7, -1), (8, 1)], [(5, -1), (7, -1)]⟩,
  ⟨[(5, 1), (7, 1)], [(2, 1), (5, 1), (7, -1)], [(4, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(1, 1), (5, -1)], [(0, 1), (1, 1)]⟩,
  ⟨[(7, 1)], [(2, 1), (3, -1), (7, -1), (8, 1)], [(9, -1), (10, -1)]⟩,
  ⟨[(9, 1)], [(8, 1)], [(0, 1), (3, 1), (8, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]⟩,
  ⟨[(5, 1), (6, 1)], [(5, 1), (7, -1)], [(4, -1), (6, -1), (7, -1)]⟩,
  ⟨[(9, 1)], [(3, 1), (8, -1)], [(0, 1), (3, 1), (8, 1), (10, 1), (11, 1), (12, 1)]⟩,
  ⟨[(4, 1)], [(4, 1), (6, -1), (7, -1), (8, 1)], [(5, 1)]⟩,
  ⟨[(0, 1), (2, 1)], [(2, 1), (5, -1)], [(0, 1), (2, 1)]⟩,
  ⟨[(9, 1)], [(6, 1), (9, -1)], [(15, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1)], [(5, 1)], [(0, 1), (1, 1), (2, 1)]⟩,
  ⟨[(7, 1)], [(2, 1), (3, -1)], [(4, -1), (8, 1), (9, 1), (10, 1)]⟩,
  ⟨[(2, 1), (3, 1)], [(8, 1)], [(2, 1), (3, 1)]⟩,
  ⟨[(1, 1), (3, 1)], [(6, 1)], [(1, 1), (3, 1)]⟩,
  ⟨[(4, 1), (5, 1)], [(7, 1), (8, -1)], [(5, 1), (6, 1)]⟩,
  ⟨[(4, 1)], [(1, 1)], [(4, 1)]⟩,
  ⟨[(6, 1), (8, 1)], [(3, 1), (6, 1), (9, -1)], [(9, 1)]⟩,
  ⟨[(0, 1), (3, 1), (9, -1)], [(3, 1)], [(0, 1), (3, 1), (8, 1), (10, 1), (11, 1)]⟩,
  ⟨[(6, 1)], [(5, 1), (6, -1), (7, -1), (9, 1)], [(7, 1), (9, 1)]⟩,
  ⟨[(4, 1), (5, 1), (6, 1)], [(5, 1), (7, -1), (8, 1)], [(5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(9, 1)], [(6, 1), (8, -1)], [(13, 1), (15, 1)]⟩,
  ⟨[(1, 1)], [(1, 1), (4, -1), (6, 1)], [(1, -1)]⟩,
  ⟨[(7, 1), (8, 1)], [(3, 1), (8, -1)], [(9, -1), (10, -1), (11, -1)]⟩,
  ⟨[(0, 1)], [(0, 1), (1, -1), (2, -1), (3, -1), (5, 1)], [(0, 1)]⟩,
  ⟨[(6, 1), (7, -1)], [(3, 1), (5, 1), (7, -1)], [(4, 1), (9, -1)]⟩,
  ⟨[(2, 1)], [(2, 1), (7, -1), (8, 1)], [(2, -1)]⟩,
  ⟨[(8, 1)], [(8, 1), (9, -1)], [(9, -1), (11, -1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 10 10 16 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.upperTimesSymmetric (R := ℤ) 4 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 29. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.upperTimesSymmetric (R := S) 4) ≤ 29 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 10 10
    (StructuredMatMul.Shape.upper.coeff 4) (StructuredMatMul.Shape.symmetric.coeff 4) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over the field with two elements, the product has tensor rank at most 29. -/
theorem main : tensorRank (Tensor.upperTimesSymmetric (R := ZMod 2) 4) ≤ 29 :=
  rank_le (ZMod 2)

end MatrixAlgebras.R003017

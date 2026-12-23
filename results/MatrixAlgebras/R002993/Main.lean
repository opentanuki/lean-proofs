import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of an upper triangular and a lower triangular 4 × 4 matrix has tensor rank at most 27.
The bound comes from the scheme `ul-444-rank27-rec-0-5-8-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002993

open OpenTanuki SparseDecomposition

private def part0 : List (Term 10 10 16 ℤ) := [
  ⟨[(3, 1), (6, 1), (7, -1), (9, -1)], [(5, -1), (7, 1), (8, -1)], [(1, 1), (9, 1), (10, 1)]⟩,
  ⟨[(4, 1)], [(1, 1), (2, -1)], [(4, 1)]⟩,
  ⟨[(6, 1)], [(9, 1)], [(7, 1), (9, 1), (10, 1)]⟩,
  ⟨[(6, 1), (7, -1), (8, 1), (9, -1)], [(3, 1), (4, -1), (5, 1), (7, -1), (8, 1)], [(0, -1), (1, 1), (5, -1), (8, -1)]⟩,
  ⟨[(1, 1), (3, -1), (8, 1)], [(0, 1), (6, 1)], [(0, -1)]⟩,
  ⟨[(1, 1), (2, -1), (5, -1), (7, 1)], [(2, 1), (3, 1)], [(1, 1), (4, -1), (5, -1)]⟩,
  ⟨[(6, 1), (9, -1)], [(5, 1), (8, 1)], [(1, -1), (2, -1), (5, 1), (6, 1)]⟩,
  ⟨[(9, 1)], [(8, 1)], [(5, 1), (6, 1), (9, 1), (10, 1), (13, 1), (14, 1)]⟩,
  ⟨[(5, 1), (6, -1), (7, 1), (8, -1), (9, 1)], [(3, 1), (4, -1), (5, 1)], [(1, 1), (5, -1)]⟩,
  ⟨[(9, 1)], [(6, 1), (9, -1)], [(0, 1), (8, 1), (12, 1)]⟩,
  ⟨[(9, 1)], [(7, 1), (8, -1)], [(5, 1), (9, 1), (10, 1), (13, 1)]⟩,
  ⟨[(1, 1), (2, -1), (4, 1), (5, -1), (7, 1)], [(2, 1)], [(4, 1), (5, 1)]⟩,
  ⟨[(3, 1), (6, 1), (9, -1)], [(5, 1), (8, 1)], [(1, 1), (2, 1), (9, 1), (10, 1)]⟩,
  ⟨[(3, 1), (9, -1)], [(9, 1)], [(3, 1), (11, 1)]⟩,
  ⟨[(3, 1), (8, -1)], [(9, 1)], [(0, 1), (3, 1), (8, 1), (9, 1), (10, 1), (12, 1), (15, 1)]⟩,
  ⟨[(2, 1), (5, 1), (7, -1)], [(2, 1), (4, 1)], [(1, 1)]⟩,
  ⟨[(6, 1), (8, 1), (9, -1)], [(3, 1), (4, -1), (5, 1), (6, 1), (7, -1), (8, 1)], [(0, 1), (8, 1)]⟩,
  ⟨[(1, 1)], [(1, 1), (3, 1), (6, 1)], [(0, 1)]⟩,
  ⟨[(7, 1)], [(4, 1), (5, -1), (7, 1), (8, -1)], [(0, 1), (1, 1), (8, 1), (9, 1)]⟩,
  ⟨[(2, 1), (3, -1), (5, -1), (6, 1), (9, -1)], [(5, 1)], [(1, 1), (5, -1), (6, -1)]⟩,
  ⟨[(2, 1), (3, -1)], [(5, 1)], [(1, -1), (2, 1), (5, 1), (6, 1)]⟩,
  ⟨[(0, 1), (1, 1), (3, -1), (8, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(3, 1), (6, 1), (8, -1)], [(7, 1), (9, 1)], [(9, -1), (10, -1)]⟩,
  ⟨[(3, 1), (8, -1), (9, -1)], [(9, 1)], [(0, -1), (3, -1), (8, -1), (11, -1), (12, -1), (15, -1)]⟩,
  ⟨[(6, 1)], [(6, 1)], [(0, -1), (4, 1), (8, -1)]⟩,
  ⟨[(1, 1), (2, -1), (7, 1)], [(3, 1)], [(0, -1), (1, -1), (4, 1), (5, 1)]⟩,
  ⟨[(7, 1), (8, -1)], [(7, 1), (8, -1)], [(1, -1), (5, 1), (10, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 10 10 16 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.upperTimesLower (R := ℤ) 4 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 27. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.upperTimesLower (R := S) 4) ≤ 27 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 10 10
    (StructuredMatMul.Shape.upper.coeff 4) (StructuredMatMul.Shape.lower.coeff 4) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 27. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.upperTimesLower (R := F) 4) ≤ 27 :=
  rank_le F

end MatrixAlgebras.R002993

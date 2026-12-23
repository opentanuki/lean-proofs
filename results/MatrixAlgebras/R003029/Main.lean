import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of an upper triangular and a zero-diagonal skew-symmetric 4 × 4 matrix has tensor rank at most 24.
The bound comes from the scheme `uk-444-rank24-rec-0-6-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R003029

open OpenTanuki SparseDecomposition

private def part0 : List (Term 10 6 16 ℤ) := [
  ⟨[(3, 1), (6, 1), (8, -1), (9, 1)], [(1, 1), (2, -1), (3, -1), (4, 1), (5, -1)], [(9, 1)]⟩,
  ⟨[(9, 1)], [(4, 1), (5, -1)], [(6, -1), (7, -1), (8, -1), (12, -1), (13, -1)]⟩,
  ⟨[(1, 1), (4, 1)], [(0, 1), (4, -1)], [(0, -1), (1, -1)]⟩,
  ⟨[(2, 1), (7, 1), (8, 1), (9, -1)], [(2, 1), (5, -1)], [(3, -1), (8, -1), (9, -1)]⟩,
  ⟨[(0, 1), (2, 1), (3, -1), (7, 1), (8, 1), (9, -1)], [(2, 1)], [(3, 1), (4, -1), (9, 1)]⟩,
  ⟨[(6, 1), (9, 1)], [(4, 1), (5, -1)], [(6, 1), (7, 1), (9, -1)]⟩,
  ⟨[(4, 1)], [(0, 1), (3, -1)], [(4, -1), (5, -1), (6, -1)]⟩,
  ⟨[(4, 1)], [(0, 1), (4, -1)], [(0, 1), (1, 1), (5, 1), (6, 1)]⟩,
  ⟨[(9, 1)], [(2, 1), (4, -1)], [(0, -1), (2, 1), (3, 1), (7, 1), (9, 1), (10, 1), (13, 1), (14, 1)]⟩,
  ⟨[(7, 1)], [(5, 1)], [(2, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1)]⟩,
  ⟨[(0, 1), (2, 1), (3, -1), (6, -1), (7, 1), (8, 1), (9, -1)], [(1, 1), (2, -1), (3, -1)], [(4, -1), (9, 1)]⟩,
  ⟨[(0, 1), (2, 1), (3, -1), (5, -1), (6, -1), (7, 1), (8, 1), (9, -1)], [(1, 1), (3, -1)], [(2, 1), (4, 1), (9, -1)]⟩,
  ⟨[(3, 1), (9, -1)], [(2, 1), (4, -1)], [(0, -1), (3, 1), (9, 1)]⟩,
  ⟨[(3, 1), (5, 1), (6, 1), (7, -1), (8, -1), (9, 1)], [(1, 1), (3, -1), (5, -1)], [(2, 1), (9, -1)]⟩,
  ⟨[(0, 1), (1, 1)], [(0, 1), (3, 1)], [(1, 1)]⟩,
  ⟨[(1, 1), (3, 1)], [(4, 1)], [(0, -1), (1, -1), (3, 1)]⟩,
  ⟨[(9, 1)], [(2, 1), (4, -1), (5, 1)], [(2, -1), (7, -1), (8, -1), (10, -1), (12, -1), (13, -1), (14, -1)]⟩,
  ⟨[(2, 1), (7, 1)], [(1, 1), (2, -1), (5, 1)], [(8, -1), (9, -1)]⟩,
  ⟨[(2, 1)], [(1, 1)], [(0, -1), (2, -1), (8, 1), (9, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1)], [(3, 1)], [(1, -1), (2, 1), (4, 1), (5, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (4, 1), (5, 1)], [(3, 1)], [(4, -1), (5, -1)]⟩,
  ⟨[(4, 1), (6, -1)], [(4, 1)], [(5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(5, 1), (6, 1), (8, 1)], [(5, 1)], [(2, -1), (3, -1), (8, -1), (9, -1), (10, -1)]⟩,
  ⟨[(5, 1), (6, 1), (7, -1), (9, 1)], [(5, 1)], [(2, 2), (3, 1), (7, 1), (8, 1), (10, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 10 6 16 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.upperTimesSkew (R := ℤ) 4 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 24. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.upperTimesSkew (R := S) 4) ≤ 24 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 10 6
    (StructuredMatMul.Shape.upper.coeff 4) (StructuredMatMul.Shape.skew.coeff 4) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 24. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.upperTimesSkew (R := F) 4) ≤ 24 :=
  rank_le F

end MatrixAlgebras.R003029

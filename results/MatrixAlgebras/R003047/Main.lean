import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of a zero-diagonal skew-symmetric 4 × 4 matrix and a dense 4 × 4 matrix has tensor rank at most 36.
The bound comes from the scheme `kg-444-rank36-rec-0-0-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R003047

open OpenTanuki SparseDecomposition

private def part0 : List (Term 6 16 16 ℤ) := [
  ⟨[(0, 1), (3, 1), (4, -1)], [(1, 1), (5, 1), (13, 1)], [(5, -1)]⟩,
  ⟨[(1, 1), (2, -1), (4, 1), (5, 1)], [(1, 1)], [(13, 1)]⟩,
  ⟨[(3, 1)], [(10, 1)], [(4, -1), (6, 1), (7, 1), (8, 1), (10, 1), (11, 1), (14, 1)]⟩,
  ⟨[(1, 1), (3, -1)], [(3, 1)], [(11, -1), (15, -1)]⟩,
  ⟨[(3, 1)], [(1, 1), (5, 1), (9, 1), (13, 1)], [(5, 1), (9, -1)]⟩,
  ⟨[(4, 1)], [(1, 1), (5, 1), (7, -1), (11, -1)], [(3, 1), (7, 1), (15, 1)]⟩,
  ⟨[(0, 1), (3, -1)], [(3, 1), (7, 1), (11, 1), (15, 1)], [(7, -1)]⟩,
  ⟨[(0, 1), (2, -1), (3, -1), (4, 1), (5, -1)], [(11, 1), (15, 1)], [(3, -1), (14, -1)]⟩,
  ⟨[(0, 1), (2, -1), (3, -1), (4, 1), (5, -1)], [(6, 1), (11, -1), (15, -1)], [(14, -1)]⟩,
  ⟨[(1, 1)], [(8, 1)], [(0, 1), (1, -1), (2, 1), (8, -1), (9, -1), (10, -1), (13, -1)]⟩,
  ⟨[(1, 1), (3, 1), (5, 1)], [(0, 1), (8, -1)], [(8, -1)]⟩,
  ⟨[(4, 1)], [(14, 1)], [(6, 1)]⟩,
  ⟨[(3, 1), (5, 1)], [(15, 1)], [(3, -1), (9, 1), (11, 1)]⟩,
  ⟨[(0, 1), (4, 1)], [(7, 1), (11, 1), (15, 1)], [(3, 1), (7, 1)]⟩,
  ⟨[(3, 1), (5, 1)], [(1, 1), (6, 1), (9, 1), (10, 1), (13, 1), (15, -1)], [(9, 1)]⟩,
  ⟨[(0, 1), (2, 1), (4, 1), (5, 1)], [(0, 1), (12, 1)], [(12, -1)]⟩,
  ⟨[(0, 1)], [(2, 1)], [(1, -1), (2, -1), (5, -1), (6, -1), (14, -1)]⟩,
  ⟨[(1, 1), (5, 1)], [(1, 1), (6, 1), (9, 1), (10, 1), (14, 1)], [(10, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(12, 1)], [(0, -1), (1, -1), (2, -1), (12, -1), (14, -1)]⟩,
  ⟨[(0, 1), (4, 1)], [(0, 1), (4, -1), (12, 1)], [(4, 1), (12, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(2, 1), (6, 1), (13, 1)], [(2, 1), (14, 1)]⟩,
  ⟨[(3, 1), (5, 1)], [(6, 1), (10, 1)], [(9, -1), (10, -1), (14, -1)]⟩,
  ⟨[(1, 1), (2, -1), (3, -1), (4, 1), (5, -1)], [(11, 1)], [(3, 1), (15, 1)]⟩,
  ⟨[(5, 1)], [(0, 1), (8, -1), (12, 1)], [(8, 1), (12, 1)]⟩,
  ⟨[(0, 1)], [(4, 1), (12, 1)], [(0, 1), (4, -1), (12, 1)]⟩,
  ⟨[(1, 1), (2, -1), (3, -1)], [(3, 1), (11, -1)], [(15, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(12, 1), (13, -1)], [(1, 1), (2, 1), (14, 1)]⟩,
  ⟨[(1, 1)], [(2, 1), (6, 1), (9, 1), (10, 1), (14, 1)], [(2, 1), (10, -1)]⟩,
  ⟨[(1, 1), (5, 1)], [(1, 1), (9, 1)], [(9, -1), (10, -1), (13, -1)]⟩,
  ⟨[(3, 1)], [(0, 1), (3, 1), (4, -1), (7, 1), (8, -1), (15, 1)], [(4, -1), (8, 1)]⟩,
  ⟨[(3, 1)], [(3, 1), (7, 1), (10, 1), (15, 1)], [(4, 1), (7, -1), (8, -1), (11, -1)]⟩,
  ⟨[(1, 1), (2, -1)], [(2, 1), (6, 1), (14, 1)], [(2, -1)]⟩
]

private def part1 : List (Term 6 16 16 ℤ) := [
  ⟨[(0, 2), (3, -1), (4, 1)], [(0, 1), (4, -1)], [(4, -1)]⟩,
  ⟨[(0, 1)], [(2, 1), (5, 1), (13, 1)], [(1, 1), (5, 1)]⟩,
  ⟨[(4, 1)], [(1, 1), (5, 1)], [(3, -1), (5, -1), (7, -1), (13, -1), (15, -1)]⟩,
  ⟨[(1, 1)], [(8, 1), (9, 1)], [(1, 1), (2, -1), (9, 1), (10, 1), (13, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 6 16 16 ℤ) := part0 ++ part1

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.skewTimesDense (R := ℤ) 4 4 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 36. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.skewTimesDense (R := S) 4 4) ≤ 36 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 6 16
    (StructuredMatMul.Shape.skew.coeff 4) (StructuredMatMul.denseCoeff 4 4) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 36. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.skewTimesDense (R := F) 4 4) ≤ 36 :=
  rank_le F

end MatrixAlgebras.R003047

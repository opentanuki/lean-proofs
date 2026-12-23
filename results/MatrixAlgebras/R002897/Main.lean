import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of a symmetric 4 × 4 matrix and a dense 4 × 4 matrix has tensor rank at most 40.
The bound comes from the scheme `sg-444-rank40-rec-0-0-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002897

open OpenTanuki SparseDecomposition

private def part0 : List (Term 10 16 16 ℤ) := [
  ⟨[(2, 1), (8, -1)], [(0, 1), (8, 1)], [(0, 1), (8, 1)]⟩,
  ⟨[(6, 1), (8, 1), (9, -1)], [(12, 1), (14, 1), (15, -1)], [(12, -1), (14, -1), (15, -1)]⟩,
  ⟨[(3, 1), (8, 1), (9, -1)], [(13, 1)], [(13, -1)]⟩,
  ⟨[(1, 1)], [(2, 1), (6, 1), (10, 1)], [(2, 1), (6, 1), (10, 1)]⟩,
  ⟨[(5, 1)], [(5, 1), (9, 1)], [(5, 1), (9, 1)]⟩,
  ⟨[(3, 1)], [(2, 1), (3, -1), (10, 1), (11, -1), (14, 1), (15, -1)], [(3, -1), (11, -1), (15, -1)]⟩,
  ⟨[(2, 1), (5, 1), (7, -1), (8, 1)], [(9, 1)], [(9, -1)]⟩,
  ⟨[(1, 1), (2, -1), (3, 1), (5, -1), (7, 1), (8, -1)], [(10, 1), (11, -1)], [(11, -1)]⟩,
  ⟨[(8, 1)], [(0, 1), (8, 1), (12, 1)], [(0, 1), (8, 1), (12, 1)]⟩,
  ⟨[(4, 1), (5, -1), (6, -1)], [(6, 1)], [(6, 1), (7, 1)]⟩,
  ⟨[(1, 1), (3, -1), (8, 1)], [(0, 1), (4, 1)], [(0, 1), (4, 1)]⟩,
  ⟨[(4, 1), (5, -1), (6, -1)], [(6, 1), (7, -1)], [(7, -1)]⟩,
  ⟨[(1, 1), (6, -1)], [(1, 1), (5, 1)], [(1, 1), (5, 1)]⟩,
  ⟨[(6, 1)], [(6, 1), (14, 1)], [(6, 1), (7, 1), (14, 1), (15, 1)]⟩,
  ⟨[(3, 1), (8, -1)], [(0, 1), (4, 1), (12, 1)], [(0, 1), (4, 1), (12, 1)]⟩,
  ⟨[(6, 1)], [(1, 1), (5, 1), (13, 1)], [(1, 1), (5, 1), (7, 1), (13, 1), (15, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(2, 1)], [(2, 1)]⟩,
  ⟨[(5, 1)], [(4, 1), (8, 1)], [(4, 1), (8, 1)]⟩,
  ⟨[(8, 1)], [(9, 1), (13, 1)], [(9, 1), (13, 1)]⟩,
  ⟨[(2, 1), (5, 1), (7, -1)], [(8, 1)], [(8, -1)]⟩,
  ⟨[(3, 1), (8, -1)], [(10, 1), (14, 1)], [(10, -1), (14, -1)]⟩,
  ⟨[(1, 1), (2, -1), (3, 1)], [(3, 1), (11, 1)], [(2, -1), (3, -1), (10, -1), (11, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (6, 1)], [(1, 1)], [(1, 1)]⟩,
  ⟨[(1, 1), (2, -1), (3, 1), (5, -1), (7, 1), (8, -1)], [(10, 1)], [(10, 1), (11, 1)]⟩,
  ⟨[(1, 1), (2, -1), (3, 1)], [(2, 1), (3, -1), (10, 1), (11, -1)], [(2, -1), (10, -1)]⟩,
  ⟨[(1, 1), (5, -1)], [(7, 1), (11, 1)], [(7, -1), (11, -1)]⟩,
  ⟨[(1, 1)], [(3, 1), (7, 1), (11, 1)], [(3, 1), (7, 1), (11, 1)]⟩,
  ⟨[(6, 1), (8, 1), (9, -1)], [(12, 1), (15, -1)], [(14, 1), (15, 1)]⟩,
  ⟨[(1, 1), (3, -1), (4, -1), (5, 1), (6, 1), (8, 1)], [(4, 1)], [(4, -1)]⟩,
  ⟨[(0, 1), (2, -1)], [(3, 1)], [(3, 1)]⟩,
  ⟨[(1, 1), (4, -1), (5, 1)], [(5, 1)], [(5, -1)]⟩,
  ⟨[(3, 1), (6, -1), (8, -1)], [(4, 1), (12, 1)], [(4, -1), (12, -1)]⟩
]

private def part1 : List (Term 10 16 16 ℤ) := [
  ⟨[(1, 1), (5, -1)], [(6, 1), (10, 1)], [(6, -1), (10, -1)]⟩,
  ⟨[(3, 1), (8, -1)], [(11, 1), (15, 1)], [(11, -1), (15, -1)]⟩,
  ⟨[(3, 1)], [(2, 1), (10, 1), (14, 1)], [(2, 1), (3, 1), (10, 1), (11, 1), (14, 1), (15, 1)]⟩,
  ⟨[(6, 1)], [(1, 1), (5, 1), (6, 1), (7, -1), (13, 1), (14, 1), (15, -1)], [(7, -1), (15, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(6, 1), (8, 1), (9, -1)], [(14, 1), (15, -1)], [(12, 1), (15, 1)]⟩,
  ⟨[(2, 1)], [(1, 1), (9, 1)], [(1, 1), (9, 1)]⟩,
  ⟨[(3, 1), (6, -1)], [(1, 1), (13, 1)], [(1, 1), (13, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 10 16 16 ℤ) := part0 ++ part1

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 4 4 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 40. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.symmetricTimesDense (R := S) 4 4) ≤ 40 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 10 16
    (StructuredMatMul.Shape.symmetric.coeff 4) (StructuredMatMul.denseCoeff 4 4) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 40. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.symmetricTimesDense (R := F) 4 4) ≤ 40 :=
  rank_le F

end MatrixAlgebras.R002897

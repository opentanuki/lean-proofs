import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of an upper triangular and a symmetric 4 × 4 matrix has tensor rank at most 28.
The bound comes from the scheme `us-444-rank28-rec-0-7-0-q` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers after scaling the tensor by 2. -/

namespace MatrixAlgebras.R003011

open OpenTanuki SparseDecomposition

private def part0 : List (Term 10 10 16 ℤ) := [
  ⟨[(8, 1)], [(8, 1), (9, -2)], [(11, -1)]⟩,
  ⟨[(7, 2), (8, 1)], [(8, 1)], [(10, 2), (11, 1)]⟩,
  ⟨[(0, 1)], [(0, 1), (1, -1), (3, 1)], [(0, 2)]⟩,
  ⟨[(2, 1), (5, -1), (6, -1), (9, 1)], [(2, 1), (7, -1), (8, 2)], [(0, 1), (2, -2), (3, -1), (4, -1), (8, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (4, 1), (5, -1), (6, -2), (7, -2), (8, -1), (9, 2)], [(6, 1)], [(9, -2)]⟩,
  ⟨[(9, 1)], [(3, 1), (6, -1)], [(0, 2), (3, 2), (4, 2), (7, 2), (8, 4), (12, 2), (15, 2)]⟩,
  ⟨[(4, 1)], [(4, 1), (5, -1), (6, 1)], [(5, 2)]⟩,
  ⟨[(2, 2), (3, 1), (9, -1)], [(2, 1), (5, -1), (8, 1)], [(2, 2), (3, 1)]⟩,
  ⟨[(7, 1)], [(7, 1), (8, -2)], [(0, 2), (3, -2), (4, -2), (8, 2), (10, 2)]⟩,
  ⟨[(0, 1), (2, -1), (3, -1), (5, -1), (6, -1), (9, 2)], [(2, 1), (5, -1)], [(0, -1), (2, 2), (3, 1), (4, -1)]⟩,
  ⟨[(0, 1), (2, 1), (3, -1), (5, -1), (6, -1), (7, -2), (9, 2)], [(2, 1), (3, -2), (5, -1), (6, 2)], [(0, 1), (3, -1), (4, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (4, -3), (5, -3)], [(5, 1)], [(0, -1), (1, -1), (2, -1), (4, -1), (5, -1), (6, -1)]⟩,
  ⟨[(9, 1)], [(6, 2), (8, -1)], [(2, -2), (3, -2), (6, -2), (7, -2), (14, -2), (15, -2)]⟩,
  ⟨[(0, 2), (1, 1), (3, -1), (4, 1), (6, -1), (9, 2)], [(1, 1), (5, -1)], [(0, 1), (1, 1), (4, 1)]⟩,
  ⟨[(1, 1)], [(1, 1), (4, -1), (6, 1)], [(1, -2)]⟩,
  ⟨[(9, 1)], [(6, 1)], [(0, 2), (1, 2), (2, 4), (3, 4), (4, 2), (5, 2), (6, 4), (7, 4), (8, 4), (12, 2), (13, 2), (14, 4), (15, 4)]⟩,
  ⟨[(9, 1)], [(3, 1), (6, -1), (8, 1), (9, -1)], [(3, -2), (7, -2), (15, -2)]⟩,
  ⟨[(2, 1), (5, -1), (6, -1), (7, -2), (9, 1)], [(2, 1), (3, -2), (7, -1), (8, 2)], [(0, -1), (3, 1), (4, 1), (8, -1)]⟩,
  ⟨[(1, 1), (3, 1), (4, -1), (6, 1), (9, -2)], [(1, 1), (5, -1), (6, 2)], [(0, 1), (1, 1), (4, -1)]⟩,
  ⟨[(4, 1), (6, -1), (9, 1)], [(6, 1)], [(1, 2), (3, 2), (5, -2), (7, 2), (9, 4)]⟩,
  ⟨[(0, 1), (3, -1), (6, -1), (9, 2)], [(1, 1), (2, -1), (3, 1)], [(4, -2)]⟩,
  ⟨[(2, 1), (5, -1), (6, -1), (7, -2), (8, -1), (9, 3)], [(3, 1)], [(8, -2)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (4, -1), (5, -1)], [(5, 1)], [(0, 2), (1, 3), (2, 3), (3, 1), (4, 2), (5, 1), (6, 1), (9, 1)]⟩,
  ⟨[(3, 1), (9, -1)], [(2, 1), (3, -2), (5, -1), (6, 2), (8, 1), (9, -2)], [(3, -1)]⟩,
  ⟨[(6, 1), (9, -1)], [(5, 1), (6, -2), (7, -1), (8, 3), (9, -2)], [(7, -1)]⟩,
  ⟨[(5, 1), (6, 1), (9, -1)], [(5, 1), (7, -1), (8, 2)], [(2, -2), (6, 2), (7, 2)]⟩,
  ⟨[(5, 2), (6, 1), (9, -1)], [(5, 1), (7, -1), (8, 1)], [(6, -2), (7, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (4, -1), (5, -1), (7, -2)], [(5, 1), (6, -2)], [(0, 1), (3, -1), (4, -1), (9, -1)]⟩
]

/-- The terms of a decomposition of 2 times the product tensor over the integers. -/
def terms : List (Term 10 10 16 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    2 * Tensor.upperTimesSymmetric (R := ℤ) 4 i j o) = true := by
  decide +kernel

/-- Over every commutative ring in which 2 is a unit, the product has tensor rank at most 28. -/
theorem rank_le (S : Type*) [CommRing S] (hD : IsUnit (2 : S)) :
    tensorRank (Tensor.upperTimesSymmetric (R := S) 4) ≤ 28 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 10 10
    (StructuredMatMul.Shape.upper.coeff 4) (StructuredMatMul.Shape.symmetric.coeff 4) 2 terms checked S
    (by exact_mod_cast hD)
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 28. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.upperTimesSymmetric (R := F) 4) ≤ 28 :=
  rank_le F (isUnit_iff_ne_zero.mpr (by norm_num))

end MatrixAlgebras.R003011

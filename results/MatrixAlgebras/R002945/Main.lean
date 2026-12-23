import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of a symmetric and a zero-diagonal skew-symmetric 4 × 4 matrix has tensor rank at most 24.
The bound comes from the scheme `sk-444-rank24-rec-0-0-0-q` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers after scaling the tensor by 2. -/

namespace MatrixAlgebras.R002945

open OpenTanuki SparseDecomposition

private def part0 : List (Term 10 6 16 ℤ) := [
  ⟨[(0, 1), (1, -1), (2, -1), (8, -1)], [(1, 1), (2, -1)], [(1, 2), (2, 2), (8, -2), (9, 2), (10, 2), (12, 2), (13, -2), (14, -2), (15, -2)]⟩,
  ⟨[(1, 1), (6, 1)], [(0, 1), (2, -1), (4, -1)], [(0, -2), (5, 2), (9, -2)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (6, -1), (8, -1), (9, -1)], [(2, 1)], [(0, -1), (1, 2), (2, 2), (3, 2), (5, 1), (10, 1), (12, 2), (13, -2), (14, -2), (15, -1)]⟩,
  ⟨[(5, 1)], [(0, 1), (1, -1), (3, -2), (4, 1), (5, -1)], [(0, 1), (1, 2), (5, 1), (9, 2), (10, -1), (13, -2), (15, -1)]⟩,
  ⟨[(1, 1), (4, -1), (5, -1), (6, -1), (8, -1), (9, -1)], [(4, 1)], [(7, -2)]⟩,
  ⟨[(1, 1), (6, 1), (8, 1), (9, 1)], [(2, 1), (4, 1)], [(0, -2), (3, 2), (5, 2), (7, 2), (9, -2)]⟩,
  ⟨[(2, 1), (3, 1), (5, -1), (6, -1), (7, -1), (8, -1)], [(3, 1), (5, 1)], [(0, 2), (6, 2), (9, 2), (13, -2), (14, -2), (15, -2)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (4, 1), (5, 1), (6, 1)], [(0, 1)], [(4, -2)]⟩,
  ⟨[(6, 1), (8, 1), (9, 1)], [(2, 1), (4, 1), (5, 1)], [(0, 1), (3, -2), (5, -1), (7, -2), (10, -1), (11, -2), (15, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (6, -1)], [(0, 1), (2, -1)], [(0, -4), (4, -2), (5, 2), (9, -2), (12, 2), (15, 2)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1), (4, -1), (5, -1), (6, -1), (7, -1), (8, -1)], [(3, 1)], [(6, -2)]⟩,
  ⟨[(5, 1), (6, 1), (8, 1), (9, 1)], [(4, 1), (5, -1)], [(0, 1), (5, -1), (7, -2), (9, 2), (10, 1), (11, 2), (13, -2), (15, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1)], [(0, 1), (1, 1), (2, -1)], [(0, 3), (4, 2), (5, -1), (8, 2), (10, -1), (12, -2), (15, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (5, 1), (7, 1), (8, 1)], [(1, 1)], [(0, -2), (8, -2), (13, 2), (14, 2), (15, 2)]⟩,
  ⟨[(2, 1), (8, 1)], [(1, 1), (2, -1), (5, -1)], [(1, 2), (2, 2), (9, 2), (10, 2), (13, -2), (14, -2), (15, -2)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1), (5, -1), (7, -1), (8, -1)], [(1, 1), (3, 1)], [(1, 2), (2, 2), (6, 2), (9, 2)]⟩,
  ⟨[(2, 1), (5, -1), (6, -1), (7, -1), (8, -1), (9, -1)], [(5, 1)], [(1, 2), (2, 2), (11, -2)]⟩,
  ⟨[(2, 1), (3, 1), (5, -1), (7, -1), (8, -1)], [(1, 1), (3, 1), (5, 1)], [(0, -2), (1, -2), (2, -2), (6, -2), (9, -2), (13, 2), (14, 2), (15, 2)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1), (5, -1)], [(0, 1), (1, -1), (3, -1)], [(1, 2), (9, 2)]⟩,
  ⟨[(3, 1), (5, -1), (6, -1), (8, -1)], [(3, 1), (4, -1), (5, 1)], [(9, -2), (13, 2)]⟩,
  ⟨[(3, 1), (6, -1)], [(0, 1), (2, -1), (3, -1), (4, 1), (5, -1)], [(0, 2), (15, -2)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (5, 1)], [(0, 1), (1, -1)], [(0, 1), (1, 2), (4, 2), (5, -1), (8, -2), (9, 2), (10, 1), (15, -1)]⟩,
  ⟨[(3, 1), (5, 1)], [(0, 1), (1, -1), (3, -1), (4, 1), (5, -1)], [(0, -2), (1, -2), (9, -2), (13, 2), (15, 2)]⟩,
  ⟨[(2, 1), (6, 1), (8, 1), (9, 1)], [(2, 1), (5, 1)], [(1, 2), (2, 2), (3, 2), (9, 2), (10, 2), (11, 2), (13, -2), (14, -2), (15, -2)]⟩
]

/-- The terms of a decomposition of 2 times the product tensor over the integers. -/
def terms : List (Term 10 6 16 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    2 * Tensor.symmetricTimesSkew (R := ℤ) 4 i j o) = true := by
  decide +kernel

/-- Over every commutative ring in which 2 is a unit, the product has tensor rank at most 24. -/
theorem rank_le (S : Type*) [CommRing S] (hD : IsUnit (2 : S)) :
    tensorRank (Tensor.symmetricTimesSkew (R := S) 4) ≤ 24 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 10 6
    (StructuredMatMul.Shape.symmetric.coeff 4) (StructuredMatMul.Shape.skew.coeff 4) 2 terms checked S
    (by exact_mod_cast hD)
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 24. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.symmetricTimesSkew (R := F) 4) ≤ 24 :=
  rank_le F (isUnit_iff_ne_zero.mpr (by norm_num))

end MatrixAlgebras.R002945

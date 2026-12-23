import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of an upper triangular and a zero-diagonal skew-symmetric 3 × 3 matrix has tensor rank at most 10.
The bound comes from the scheme `uk-333-rank10-rec-0-3-0-q` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers after scaling the tensor by 2. -/

namespace MatrixAlgebras.R002833

open OpenTanuki SparseDecomposition

private def part0 : List (Term 6 3 9 ℤ) := [
  ⟨[(5, 1)], [(1, 1)], [(0, -2), (6, -2)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, 1), (5, 1)], [(0, 1), (1, -1), (2, 1)], [(1, 1), (3, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, -1), (5, -1)], [(0, 1), (1, -1), (2, -1)], [(1, 1), (3, 1)]⟩,
  ⟨[(0, 1), (1, -1), (3, 1), (4, 1)], [(1, 1), (2, -1)], [(1, 1), (2, 1), (3, -1)]⟩,
  ⟨[(4, 2), (5, -1)], [(2, 1)], [(1, 1), (2, 1), (4, -1)]⟩,
  ⟨[(2, 1), (5, -1)], [(0, 1), (1, -2)], [(0, 1), (3, -1)]⟩,
  ⟨[(3, 1), (5, 1)], [(2, 1)], [(2, 2), (5, 2)]⟩,
  ⟨[(5, 1)], [(2, 1)], [(1, -1), (2, -1), (4, -1), (5, -2), (7, -2)]⟩,
  ⟨[(1, 2), (2, 1), (5, -1)], [(0, 1)], [(0, -1), (3, -1)]⟩,
  ⟨[(0, 1), (1, 1), (3, -1), (4, -1)], [(1, 1), (2, 1)], [(1, 1), (2, 1), (3, 1)]⟩
]

/-- The terms of a decomposition of 2 times the product tensor over the integers. -/
def terms : List (Term 6 3 9 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    2 * Tensor.upperTimesSkew (R := ℤ) 3 i j o) = true := by
  decide +kernel

/-- Over every commutative ring in which 2 is a unit, the product has tensor rank at most 10. -/
theorem rank_le (S : Type*) [CommRing S] (hD : IsUnit (2 : S)) :
    tensorRank (Tensor.upperTimesSkew (R := S) 3) ≤ 10 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 6 3
    (StructuredMatMul.Shape.upper.coeff 3) (StructuredMatMul.Shape.skew.coeff 3) 2 terms checked S
    (by exact_mod_cast hD)
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 10. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.upperTimesSkew (R := F) 3) ≤ 10 :=
  rank_le F (isUnit_iff_ne_zero.mpr (by norm_num))

end MatrixAlgebras.R002833

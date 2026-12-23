import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of an upper triangular and a diagonal-plus-skew 3 × 3 matrix has tensor rank at most 14.
The bound comes from the scheme `uw-333-rank14-rec-0-6-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002791

open OpenTanuki SparseDecomposition

private def part0 : List (Term 6 6 9 ℤ) := [
  ⟨[(5, 1)], [(4, 1)], [(7, -1)]⟩,
  ⟨[(4, 1)], [(4, 1), (5, 1)], [(5, 1)]⟩,
  ⟨[(1, 1), (2, -1)], [(4, 1)], [(1, 1), (2, 1)]⟩,
  ⟨[(3, 1), (4, 1), (5, -1)], [(2, 1)], [(3, -1)]⟩,
  ⟨[(0, 1), (1, -1)], [(1, 1)], [(0, 1), (1, 1)]⟩,
  ⟨[(0, 1)], [(0, 1), (1, -1), (2, -1)], [(0, 1)]⟩,
  ⟨[(3, 1), (4, -1)], [(4, 1)], [(4, 1), (5, 1)]⟩,
  ⟨[(2, 1)], [(2, 1), (4, 1), (5, 1)], [(2, 1)]⟩,
  ⟨[(1, 1)], [(1, 1), (3, 1), (4, -1)], [(1, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(2, 1)], [(0, 1), (2, 1)]⟩,
  ⟨[(3, 1)], [(1, 1), (2, -1), (3, 1), (4, -1)], [(4, 1)]⟩,
  ⟨[(5, 1)], [(2, 1)], [(3, -1), (6, -1), (8, -1)]⟩,
  ⟨[(5, 1)], [(2, 1), (5, 1)], [(8, 1)]⟩,
  ⟨[(3, 1)], [(1, 1), (2, -1)], [(3, -1), (4, -1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 6 6 9 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.upperTimesDiagSkew (R := ℤ) 3 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 14. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.upperTimesDiagSkew (R := S) 3) ≤ 14 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 6 6
    (StructuredMatMul.Shape.upper.coeff 3) (StructuredMatMul.Shape.diagSkew.coeff 3) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 14. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.upperTimesDiagSkew (R := F) 3) ≤ 14 :=
  rank_le F

end MatrixAlgebras.R002791

import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of a symmetric 3 × 3 matrix and a dense 3 × 3 matrix has tensor rank at most 18.
The bound comes from the scheme `sg-333-rank18-rec-0-0-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002713

open OpenTanuki SparseDecomposition

private def part0 : List (Term 6 9 9 ℤ) := [
  ⟨[(2, 1)], [(1, 1), (7, 1)], [(1, 1), (7, 1)]⟩,
  ⟨[(1, 1), (3, -1), (4, 1)], [(4, 1)], [(4, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1)], [(1, 1)], [(1, 1)]⟩,
  ⟨[(4, 1)], [(4, 1), (7, 1)], [(4, 1), (7, 1)]⟩,
  ⟨[(1, 1)], [(1, 1), (4, 1)], [(1, 1), (4, 1)]⟩,
  ⟨[(2, 1), (4, 1), (5, -1)], [(8, 1)], [(8, -1)]⟩,
  ⟨[(1, 1), (2, -1)], [(0, 1), (3, 1)], [(0, 1), (3, 1)]⟩,
  ⟨[(4, 1)], [(5, 1), (8, 1)], [(5, 1), (8, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1)], [(2, 1)], [(2, 1)]⟩,
  ⟨[(2, 1), (4, 1), (5, -1)], [(7, 1)], [(7, -1)]⟩,
  ⟨[(4, 1), (5, -1)], [(6, 1)], [(6, -1)]⟩,
  ⟨[(2, 1), (4, -1)], [(3, 1), (6, 1)], [(3, -1), (6, -1)]⟩,
  ⟨[(1, 1)], [(2, 1), (5, 1)], [(2, 1), (5, 1)]⟩,
  ⟨[(1, 1), (2, -1), (3, -1), (4, 1)], [(3, 1)], [(3, -1)]⟩,
  ⟨[(0, 1), (1, -1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(2, 1)], [(0, 1), (2, -1), (3, 1), (6, 1), (8, -1)], [(0, 1), (3, 1), (6, 1)]⟩,
  ⟨[(2, 1)], [(2, 1), (8, 1)], [(0, 1), (2, 1), (3, 1), (6, 1), (8, 1)]⟩,
  ⟨[(1, 1), (3, -1), (4, 1)], [(5, 1)], [(5, -1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 6 9 9 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 3 3 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 18. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.symmetricTimesDense (R := S) 3 3) ≤ 18 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 6 9
    (StructuredMatMul.Shape.symmetric.coeff 3) (StructuredMatMul.denseCoeff 3 3) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 18. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.symmetricTimesDense (R := F) 3 3) ≤ 18 :=
  rank_le F

end MatrixAlgebras.R002713

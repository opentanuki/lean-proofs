import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of a symmetric and a zero-diagonal skew-symmetric 3 × 3 matrix has tensor rank at most 11.
The bound comes from the scheme `sk-333-rank11-rec-0-0-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002755

open OpenTanuki SparseDecomposition

private def part0 : List (Term 6 3 9 ℤ) := [
  ⟨[(0, 1), (2, 1)], [(0, 1)], [(1, 1)]⟩,
  ⟨[(2, 1)], [(0, 1), (2, 1)], [(0, -1), (1, -1), (7, 1), (8, 1)]⟩,
  ⟨[(2, 1), (4, -1)], [(0, 1), (1, -1), (2, 1)], [(0, 2), (4, -1), (8, -1)]⟩,
  ⟨[(1, 1)], [(1, 1), (2, -1)], [(0, -1), (2, -1), (4, 1), (5, 1)]⟩,
  ⟨[(4, 1), (5, 1)], [(1, 1)], [(6, -1)]⟩,
  ⟨[(1, 1), (3, 1)], [(2, 1)], [(5, 1)]⟩,
  ⟨[(1, 1), (2, 1), (4, -2)], [(0, 1), (1, -1), (2, 1)], [(0, -1), (4, 1)]⟩,
  ⟨[(4, 1)], [(0, 1), (1, -1)], [(3, 1), (4, 1), (6, -1), (8, -1)]⟩,
  ⟨[(0, 1), (1, 1)], [(1, 1)], [(2, 1)]⟩,
  ⟨[(3, 1), (4, 1)], [(0, 1)], [(3, -1)]⟩,
  ⟨[(2, 1), (5, 1)], [(2, 1)], [(7, -1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 6 3 9 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesSkew (R := ℤ) 3 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 11. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.symmetricTimesSkew (R := S) 3) ≤ 11 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 6 3
    (StructuredMatMul.Shape.symmetric.coeff 3) (StructuredMatMul.Shape.skew.coeff 3) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 11. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.symmetricTimesSkew (R := F) 3) ≤ 11 :=
  rank_le F

end MatrixAlgebras.R002755

import OpenTanuki.Catalogue.StructuredMatMul

/-! Over the field with two elements, the product of an upper triangular and a zero-diagonal skew-symmetric 3 × 3 matrix has tensor rank at most 11.
The bound comes from the scheme `uk-333-rank11-rec-0-5-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002839

open OpenTanuki SparseDecomposition

private def part0 : List (Term 6 3 9 ℤ) := [
  ⟨[(5, 1)], [(2, 1)], [(7, -1)]⟩,
  ⟨[(5, 1)], [(1, 1)], [(6, -1)]⟩,
  ⟨[(4, 1)], [(2, 1)], [(4, -1)]⟩,
  ⟨[(4, 1)], [(1, 1)], [(3, -1)]⟩,
  ⟨[(3, 1)], [(2, 1)], [(5, 1)]⟩,
  ⟨[(2, 1)], [(2, 1)], [(0, 1), (1, -1)]⟩,
  ⟨[(1, 1), (2, 1)], [(1, 1), (2, 1)], [(0, -1)]⟩,
  ⟨[(3, 1)], [(0, 1)], [(3, -1)]⟩,
  ⟨[(0, 1), (1, -1)], [(0, 1), (1, -1)], [(2, -1)]⟩,
  ⟨[(1, 1)], [(0, 1), (1, -1), (2, -1)], [(0, -1), (2, -1)]⟩,
  ⟨[(0, 1)], [(0, 1)], [(1, 1), (2, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 6 3 9 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.upperTimesSkew (R := ℤ) 3 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 11. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.upperTimesSkew (R := S) 3) ≤ 11 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 6 3
    (StructuredMatMul.Shape.upper.coeff 3) (StructuredMatMul.Shape.skew.coeff 3) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over the field with two elements, the product has tensor rank at most 11. -/
theorem main : tensorRank (Tensor.upperTimesSkew (R := ZMod 2) 3) ≤ 11 :=
  rank_le (ZMod 2)

end MatrixAlgebras.R002839

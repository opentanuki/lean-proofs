import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of two diagonal-plus-skew 3 × 3 matrices has tensor rank at most 15.
The bound comes from the scheme `ww-333-rank15-rec-0-0-0-z` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers. -/

namespace MatrixAlgebras.R002701

open OpenTanuki SparseDecomposition

private def part0 : List (Term 6 6 9 ℤ) := [
  ⟨[(2, 1)], [(0, 1), (1, -1), (4, 1), (5, 1)], [(1, -1), (7, 1)]⟩,
  ⟨[(4, 1)], [(1, 1), (2, 1), (3, 1), (5, 1)], [(3, -1), (6, 1)]⟩,
  ⟨[(1, 1), (2, 1)], [(0, 1), (2, -1)], [(0, 1), (1, 1), (6, -1), (7, -1)]⟩,
  ⟨[(3, 1), (4, -1)], [(1, 1), (4, 1)], [(1, 1), (2, 1), (4, 1), (5, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(1, 1), (2, -1)], [(0, -1), (2, -1), (3, -1), (5, -1)]⟩,
  ⟨[(1, 1)], [(0, 1), (2, -1), (3, -1), (4, 1)], [(1, -1), (3, -1), (6, 1), (7, 1)]⟩,
  ⟨[(1, 1), (3, 1), (4, -1)], [(1, 1), (3, -1), (4, 1)], [(4, -1)]⟩,
  ⟨[(2, 1), (5, 1)], [(4, 1), (5, 1)], [(3, -1), (5, -1), (6, 1), (8, 1)]⟩,
  ⟨[(2, 1), (4, 1), (5, 1)], [(2, 1), (4, 1), (5, 1)], [(1, 1), (2, 1), (3, 1), (5, 1), (6, -1), (7, -1), (8, -1)]⟩,
  ⟨[(0, 1), (2, -1), (3, -1), (4, 1)], [(1, 1)], [(1, 1), (2, 1), (3, 1), (5, 1)]⟩,
  ⟨[(4, 1), (5, 1)], [(2, 1), (5, 1)], [(1, -1), (2, -1), (7, 1), (8, 1)]⟩,
  ⟨[(1, 1), (2, -1), (3, -1), (5, -1)], [(4, 1)], [(1, 1), (2, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1)], [(0, 1), (1, 1), (2, -1)], [(0, 1)]⟩,
  ⟨[(0, 1), (1, 1), (4, 1), (5, 1)], [(2, 1)], [(3, -1), (5, -1)]⟩,
  ⟨[(1, 1), (4, -1)], [(3, 1), (4, -1)], [(3, -1), (4, -1), (6, 1), (7, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 6 6 9 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.diagSkewTimesDiagSkew (R := ℤ) 3 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 15. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.diagSkewTimesDiagSkew (R := S) 3) ≤ 15 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 6 6
    (StructuredMatMul.Shape.diagSkew.coeff 3) (StructuredMatMul.Shape.diagSkew.coeff 3) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 15. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.diagSkewTimesDiagSkew (R := F) 3) ≤ 15 :=
  rank_le F

end MatrixAlgebras.R002701

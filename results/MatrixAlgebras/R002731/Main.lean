import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of a symmetric and a diagonal-plus-skew 3 × 3 matrix has tensor rank at most 14.
The bound comes from the scheme `sw-333-rank14-rec-0-2-1-q` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers after scaling the tensor by 2. -/

namespace MatrixAlgebras.R002731

open OpenTanuki SparseDecomposition

private def part0 : List (Term 6 6 9 ℤ) := [
  ⟨[(1, 1), (2, -1), (3, 1), (4, -1)], [(4, 1), (5, -1)], [(1, 2), (4, -1), (5, 1), (7, -1), (8, -1)]⟩,
  ⟨[(1, 1), (3, 1), (4, -1)], [(0, 1), (3, 1), (5, 1)], [(1, 2), (4, -2), (7, -2)]⟩,
  ⟨[(0, 1), (2, -1), (3, -1), (5, 1)], [(2, 1)], [(1, -2), (2, 2), (6, -2), (7, -2)]⟩,
  ⟨[(1, 1), (2, -1), (3, 1), (4, -1)], [(0, 1), (1, -1)], [(0, 1), (1, -1), (3, 1), (4, 1), (7, 2)]⟩,
  ⟨[(3, 1), (4, -1)], [(0, 1), (2, -1), (3, 1), (4, 1)], [(1, -2), (4, 2)]⟩,
  ⟨[(0, 1), (2, 1), (3, -1), (4, 1)], [(0, 1), (1, -1), (2, -1)], [(0, 1), (1, -1), (3, 1), (4, 1), (6, 1), (7, 1)]⟩,
  ⟨[(1, 1), (3, 1)], [(1, 1), (2, 1), (3, 1), (5, 1)], [(4, 2), (7, 2)]⟩,
  ⟨[(0, 1), (2, -1), (3, -1), (4, 1)], [(0, 1), (1, 1), (2, -1)], [(0, -1), (1, -1), (3, 1), (4, 1), (6, -1), (7, -1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1), (4, -1), (5, -2)], [(4, 1), (5, 1)], [(4, 1), (5, -1), (7, 1), (8, -1)]⟩,
  ⟨[(0, 2), (1, -1), (2, -1), (3, -1), (4, 1)], [(0, 1), (1, 1)], [(0, 1), (1, 1), (3, -1), (4, -1)]⟩,
  ⟨[(1, 1), (2, 1), (3, 1), (5, -1)], [(2, 1), (4, 1), (5, 1)], [(1, -1), (2, 1), (4, -1), (5, 1), (7, -1), (8, 1)]⟩,
  ⟨[(1, 1), (2, -1), (3, 1), (5, -1)], [(2, 1), (4, -1), (5, 1)], [(1, 1), (2, -1), (4, -1), (5, 1), (7, -1), (8, -1)]⟩,
  ⟨[(3, 1), (5, -1)], [(2, 1), (4, -1)], [(1, -2), (2, 2), (4, 2), (5, -2)]⟩,
  ⟨[(0, 1), (3, -1)], [(1, 1), (2, 1)], [(3, 2), (4, 2), (6, 2), (7, 2)]⟩
]

/-- The terms of a decomposition of 2 times the product tensor over the integers. -/
def terms : List (Term 6 6 9 ℤ) := part0

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    2 * Tensor.symmetricTimesDiagSkew (R := ℤ) 3 i j o) = true := by
  decide +kernel

/-- Over every commutative ring in which 2 is a unit, the product has tensor rank at most 14. -/
theorem rank_le (S : Type*) [CommRing S] (hD : IsUnit (2 : S)) :
    tensorRank (Tensor.symmetricTimesDiagSkew (R := S) 3) ≤ 14 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 6 6
    (StructuredMatMul.Shape.symmetric.coeff 3) (StructuredMatMul.Shape.diagSkew.coeff 3) 2 terms checked S
    (by exact_mod_cast hD)
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 14. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.symmetricTimesDiagSkew (R := F) 3) ≤ 14 :=
  rank_le F (isUnit_iff_ne_zero.mpr (by norm_num))

end MatrixAlgebras.R002731

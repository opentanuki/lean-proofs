import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every field of characteristic zero, the product of two diagonal-plus-skew 4 × 4 matrices has tensor rank at most 33.
The bound comes from the scheme `ww-444-rank33-rec-0-0-0-q` of Khoruzhii, Gelß, and Pokutta, written in the coordinates of the map and
checked over the integers after scaling the tensor by 2. -/

namespace MatrixAlgebras.R002885

open OpenTanuki SparseDecomposition

private def part0 : List (Term 10 10 16 ℤ) := [
  ⟨[(2, 4), (5, 2), (7, -2), (8, 1)], [(2, 1), (5, 1), (7, 1), (8, 1)], [(11, -1), (14, -2)]⟩,
  ⟨[(6, 1)], [(1, 1), (3, -1), (4, 1), (5, -1), (8, -1), (9, 1)], [(5, -2), (13, -2)]⟩,
  ⟨[(6, 1), (8, -1)], [(5, 1), (8, 1)], [(5, -2), (6, -2), (13, -2), (14, -2)]⟩,
  ⟨[(5, 1), (7, 1)], [(5, 1), (7, -1)], [(5, -1), (6, -1), (9, -1), (10, -1)]⟩,
  ⟨[(5, 1), (7, -1)], [(5, 1), (7, 1)], [(2, -1), (5, 1), (6, 1), (8, -2), (9, 1), (10, -1)]⟩,
  ⟨[(3, 1), (6, -1)], [(1, 1), (3, -1)], [(4, -2), (5, -2), (12, -2), (13, -2)]⟩,
  ⟨[(3, 1), (8, -1)], [(2, 1), (8, 2)], [(2, -1), (12, -2), (14, -2)]⟩,
  ⟨[(2, 1)], [(2, 1)], [(0, -2), (1, -2), (2, -4), (4, -2), (5, -4), (6, -2), (8, -2), (9, -2), (10, -2)]⟩,
  ⟨[(3, 2), (6, 1), (9, -1)], [(3, 2), (6, 1), (9, 1)], [(3, 1), (12, 1)]⟩,
  ⟨[(5, 1), (8, 1)], [(6, 1), (8, -1)], [(5, -2), (7, -2), (9, -2), (11, -2)]⟩,
  ⟨[(0, 1), (2, -1), (3, -1), (4, 1), (5, 1), (6, 1)], [(1, 1)], [(4, -2), (5, -2)]⟩,
  ⟨[(2, 1), (5, -1)], [(1, 1), (2, -1)], [(4, -2), (5, -2), (8, -2), (9, -2)]⟩,
  ⟨[(6, 1), (9, -1)], [(6, 1), (9, 1)], [(3, -1), (5, 1), (7, 1), (12, -1), (13, 1), (15, -1)]⟩,
  ⟨[(2, 1)], [(0, 2), (1, -2), (2, 4), (3, -1), (5, 4), (7, 4), (8, 2)], [(8, -1)]⟩,
  ⟨[(1, 1)], [(0, 1), (2, 1), (3, 1), (4, 1), (5, -1), (6, -1)], [(1, 2), (5, 2)]⟩,
  ⟨[(0, 2), (1, 2), (3, 1), (5, -1), (7, 1), (8, -1)], [(2, 1)], [(2, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(0, 1), (1, -1)], [(0, 1), (1, -1), (4, -1), (5, -1)]⟩,
  ⟨[(0, 2), (1, 2), (2, 1), (3, -5), (6, -2), (8, 2), (9, 2)], [(3, 1)], [(3, 1)]⟩,
  ⟨[(8, 1)], [(8, 1)], [(2, -2), (3, -4), (5, -4), (6, -2), (7, -2), (8, -4), (9, -2), (10, -2), (11, -2), (12, -4), (13, -2), (14, -2), (15, -2)]⟩,
  ⟨[(1, 1), (3, -1), (4, -1), (5, -1), (8, -1), (9, -1)], [(6, 1)], [(5, -2), (7, -2)]⟩,
  ⟨[(2, 4), (3, 2), (5, 2), (6, 1), (7, -2), (8, -1), (9, -1)], [(8, 1)], [(14, 2)]⟩,
  ⟨[(1, 1), (2, -1)], [(2, 1), (5, -1)], [(1, -2), (2, -2), (5, -2), (6, -2)]⟩,
  ⟨[(1, 1), (2, -1), (4, -1), (6, -1), (7, -1), (8, 1)], [(5, 1)], [(5, -2), (6, -2)]⟩,
  ⟨[(2, 1), (8, 2)], [(3, 1), (8, -2)], [(3, -1), (8, -1), (11, -2)]⟩,
  ⟨[(6, 1), (9, 1)], [(6, 1), (9, -1)], [(5, -1), (7, -1), (13, -1), (15, -1)]⟩,
  ⟨[(2, 2), (5, 1), (7, -1)], [(2, 1), (5, 1), (7, 1)], [(2, 1), (8, 2), (11, 2), (14, 4)]⟩,
  ⟨[(8, 1)], [(2, 1), (3, 4), (5, 1), (6, 2), (7, 1), (8, -7), (9, 2)], [(11, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(0, 1), (1, 1)], [(0, 1), (1, 1), (4, 1), (5, 1)]⟩,
  ⟨[(3, 1)], [(0, 1), (1, -1), (2, -1), (3, 3), (6, 1), (8, -2), (9, 1)], [(12, -2)]⟩,
  ⟨[(5, 1)], [(1, 1), (2, -1), (4, 1), (6, -1), (7, 1), (8, 1)], [(5, -2), (9, -2)]⟩,
  ⟨[(1, 1), (4, -1), (5, -1), (6, -1)], [(1, 1), (4, 1), (5, -1), (6, -1)], [(5, -2)]⟩,
  ⟨[(3, 1)], [(3, 1)], [(0, -2), (1, -2), (3, -1), (4, -2), (5, -4), (7, -2), (13, -2), (15, -2)]⟩
]

private def part1 : List (Term 10 10 16 ℤ) := [
  ⟨[(1, 1), (3, -1)], [(3, 1), (6, -1)], [(1, -2), (3, -2), (5, -2), (7, -2)]⟩
]

/-- The terms of a decomposition of 2 times the product tensor over the integers. -/
def terms : List (Term 10 10 16 ℤ) := part0 ++ part1

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    2 * Tensor.diagSkewTimesDiagSkew (R := ℤ) 4 i j o) = true := by
  decide +kernel

/-- Over every commutative ring in which 2 is a unit, the product has tensor rank at most 33. -/
theorem rank_le (S : Type*) [CommRing S] (hD : IsUnit (2 : S)) :
    tensorRank (Tensor.diagSkewTimesDiagSkew (R := S) 4) ≤ 33 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 10 10
    (StructuredMatMul.Shape.diagSkew.coeff 4) (StructuredMatMul.Shape.diagSkew.coeff 4) 2 terms checked S
    (by exact_mod_cast hD)
  exact h

/-- Over every field of characteristic zero, the product has tensor rank at most 33. -/
theorem main (F : Type*) [Field F] [CharZero F] : tensorRank (Tensor.diagSkewTimesDiagSkew (R := F) 4) ≤ 33 :=
  rank_le F (isUnit_iff_ne_zero.mpr (by norm_num))

end MatrixAlgebras.R002885

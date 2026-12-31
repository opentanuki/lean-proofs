import Catalogue.Maps.DiagonalPlusSkewTimesDenseMatrixMultiplication
import Catalogue.Maps.SymmetricTimesDenseMatrixMultiplication
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructuredMatrixProducts
import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Catalogue.SignedPattern
import OpenTanuki.Catalogue.BilinearCounts
import OpenTanuki.Bilinear.Coordinates
import Mathlib.Algebra.CharP.CharAndCard

/-! Over a field with two elements the diagonal-plus-skew `5 × 5` matrix is the symmetric matrix with the same coordinates, so its product with a dense `5 × 5` matrix is the symmetric times dense product, which an integer decomposition computes over every commutative ring. -/

namespace MatrixAlgebras.R013549
open OpenTanuki Catalogue

/-- Over a commutative ring of characteristic `2`, the diagonal-plus-skew matrix with given
coordinates is the symmetric matrix with the same coordinates, since `-a = a`. -/
theorem diagSkew_eq_symmetric {A : Type*} [CommRing A] [CharP A 2] (n : ℕ)
    (x : Fin (n * (n + 1) / 2) → A) : diagSkewOfCoords n x = symmetricOfCoords n x := by
  ext i j
  simp only [diagSkewOfCoords, symmetricOfCoords, Matrix.of_apply]
  split_ifs <;> simp [CharTwo.neg_eq]

/-- Over a commutative ring of characteristic `2`, the product of a diagonal-plus-skew matrix and
a dense matrix is the product of the symmetric matrix with the same coordinates and the dense
matrix. -/
theorem map_eq (R : Type*) [CommRing R] [CharP R 2] (n p : ℕ) :
    diagonalPlusSkewTimesDenseMatrixMultiplication R n p =
      symmetricTimesDenseMatrixMultiplication R n p := by
  refine LinearMap.ext₂ fun x y => ?_
  simp only [diagonalPlusSkewTimesDenseMatrixMultiplication,
    symmetricTimesDenseMatrixMultiplication, shapeProduct_apply, shapeMatrix_diagSkew,
    shapeMatrix_symmetric, diagSkew_eq_symmetric]

/-- A field with two elements has characteristic `2`. -/
theorem charP_two (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) : CharP R 2 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  charP_of_card_eq_prime hcard

open OpenTanuki SparseDecomposition

private def part0 : List (Term 15 25 25 ℤ) := [
  ⟨[(13, 1)], [(6, 1), (9, -2), (15, 1), (16, 1), (17, 1), (19, -2), (20, 1), (21, 1), (22, 1), (24, -2)], [(9, -1), (17, -1), (19, -1), (22, -1), (24, -1)]⟩,
  ⟨[(4, 1)], [(0, 1), (1, 1), (2, 1), (3, -1), (4, -1), (5, 1), (7, 1), (20, 1), (21, 1), (22, 1), (23, -1), (24, -1)], [(3, -1), (23, -1)]⟩,
  ⟨[(11, 1)], [(11, 1), (13, -1), (14, -1), (21, 1), (23, -1), (24, -1)], [(12, -1), (13, -1), (22, -1), (23, -1)]⟩,
  ⟨[(10, 1)], [(12, 1), (14, -1), (17, 1), (19, -1)], [(11, -1), (14, -1), (16, -1), (19, -1)]⟩,
  ⟨[(8, 1), (13, -1)], [(9, 1), (24, 1)], [(9, 1), (24, 1)]⟩,
  ⟨[(1, 1)], [(1, 1), (3, -1), (4, -1), (6, 1), (8, -1), (9, -1)], [(3, -1), (8, -1)]⟩,
  ⟨[(3, 1)], [(0, 1), (1, 1), (2, -1), (3, -1), (15, 1), (16, 1), (17, -1), (18, -1)], [(2, -1), (17, -1)]⟩,
  ⟨[(11, 1)], [(14, 1), (24, 1)], [(11, 1), (12, 1), (14, 1), (21, 1), (22, 1), (24, 1)]⟩,
  ⟨[(1, 1), (4, -1), (5, -1), (6, 1), (7, 1), (8, 1)], [(7, 1)], [(7, -1)]⟩,
  ⟨[(13, 1)], [(9, 1), (15, -1), (17, -1), (19, 1), (20, -1), (22, -1), (24, 1)], [(9, -1), (15, -1), (17, -1), (18, -1), (19, -1), (20, -1), (22, -1), (23, -1), (24, -1)]⟩,
  ⟨[(2, 1), (6, 1), (7, -1), (9, -1), (10, 1), (11, 1)], [(13, 1)], [(13, -1)]⟩,
  ⟨[(1, 1), (5, -1), (6, 1), (7, 1), (8, 1), (13, -1)], [(6, 1), (9, -1)], [(9, 1)]⟩,
  ⟨[(3, 1), (7, 1), (10, 1), (12, -1)], [(16, 1), (19, -1)], [(19, 1)]⟩,
  ⟨[(4, 1)], [(0, 1), (4, -1), (5, 1), (20, 1), (24, -1)], [(0, 1), (3, 1), (5, 1), (20, 1), (23, 1)]⟩,
  ⟨[(3, 1), (7, 1), (12, -1), (13, 1)], [(15, 1)], [(15, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (4, -1)], [(1, 1)], [(1, 1)]⟩,
  ⟨[(8, 1), (13, -1)], [(6, 1), (21, 1)], [(6, 1), (21, 1)]⟩,
  ⟨[(10, 1)], [(11, 1), (12, 1), (14, -1), (16, 1), (17, 1), (19, -1)], [(11, 1), (16, 1)]⟩,
  ⟨[(6, 1)], [(7, 1), (9, -1), (12, 1), (14, -1)], [(9, -1), (14, -1)]⟩,
  ⟨[(7, 1)], [(7, 1), (17, 1)], [(7, 1), (17, 1)]⟩,
  ⟨[(7, 1), (10, -1)], [(5, 1), (13, 1), (15, 1), (18, 1)], [(13, -1), (18, -1)]⟩,
  ⟨[(4, 1)], [(2, 1), (7, 1), (22, 1)], [(2, 1), (3, 1), (7, 1), (22, 1), (23, 1)]⟩,
  ⟨[(11, 1)], [(5, 1), (10, 1), (11, -1), (14, 1), (20, 1), (21, -1), (24, 1)], [(11, -1), (13, -1), (21, -1), (23, -1)]⟩,
  ⟨[(7, 1), (13, -1)], [(9, 1), (19, 1)], [(9, 1), (19, 1)]⟩,
  ⟨[(7, 1), (10, -1)], [(5, 1), (15, 1)], [(5, 1), (13, 1), (15, 1), (18, 1)]⟩,
  ⟨[(2, 1)], [(0, 1), (3, -1), (10, 1), (13, -1)], [(3, -1), (13, -1)]⟩,
  ⟨[(4, 1), (8, 1), (11, 1), (14, -1)], [(21, 1), (24, -1)], [(24, 1)]⟩,
  ⟨[(2, 1)], [(0, 1), (4, -1), (10, 1), (14, -1)], [(4, -1), (14, -1)]⟩,
  ⟨[(8, 1), (11, 1), (13, 1), (14, -1)], [(22, 1)], [(22, -1)]⟩,
  ⟨[(2, 1), (6, 1), (9, -1)], [(10, 1)], [(10, -1)]⟩,
  ⟨[(7, 1), (13, -1)], [(6, 1), (16, 1)], [(6, 1), (16, 1)]⟩,
  ⟨[(1, 1)], [(1, 1), (4, -1), (6, 1), (9, -1)], [(1, 1), (3, 1), (6, 1), (8, 1)]⟩
]

private def part1 : List (Term 15 25 25 ℤ) := [
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1)], [(0, 1), (2, -1)], [(2, -1)]⟩,
  ⟨[(6, 1)], [(6, 1), (7, -1), (11, 1), (12, -1)], [(6, 1), (11, 1)]⟩,
  ⟨[(2, 1)], [(0, 1), (1, 1), (2, -1), (10, 1), (11, 1), (12, -1)], [(0, 1), (3, 1), (4, 1), (10, 1), (13, 1), (14, 1)]⟩,
  ⟨[(11, 1)], [(5, 1), (10, 1), (11, -1), (12, -1), (13, 1), (14, 2), (20, 1), (21, -1), (22, -1), (23, 1), (24, 2)], [(5, 1), (10, 1), (11, 1), (13, 1), (20, 1), (21, 1), (23, 1)]⟩,
  ⟨[(1, 1), (5, -1), (6, 1), (8, 1)], [(8, 1)], [(8, -1)]⟩,
  ⟨[(3, 1)], [(1, 1), (3, -1), (16, 1), (18, -1)], [(0, -1), (3, -1), (4, -1), (15, -1), (18, -1), (19, -1)]⟩,
  ⟨[(13, 1)], [(6, 1), (9, -1), (16, 1), (17, 1), (19, -1), (21, 1), (22, 1), (24, -1)], [(6, 1), (9, 1), (16, 1), (17, 1), (19, 1), (21, 1), (22, 1), (24, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1)], [(0, 1)], [(0, 1), (2, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (4, -1)], [(3, 1), (4, -1)], [(3, 1)]⟩,
  ⟨[(4, 1)], [(4, 1), (24, 1)], [(0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (20, 1), (21, 1), (23, 1), (24, 1)]⟩,
  ⟨[(2, 1), (6, 1), (9, -1), (10, 1), (11, 1)], [(11, 1), (14, -1)], [(12, 1), (14, 1)]⟩,
  ⟨[(4, 1), (8, 1), (11, 1), (14, -1)], [(21, 1)], [(21, -1), (24, -1)]⟩,
  ⟨[(10, 1)], [(5, 1), (10, 1), (15, 1)], [(5, 1), (10, 1), (12, 1), (14, 1), (15, 1), (17, 1), (19, 1)]⟩,
  ⟨[(2, 1), (6, 1), (9, -1), (10, 1), (11, 1)], [(11, 1), (12, 1), (14, -1)], [(12, -1)]⟩,
  ⟨[(2, 1)], [(1, 1), (11, 1)], [(1, 1), (2, 1), (11, 1), (12, 1)]⟩,
  ⟨[(1, 1), (5, -1), (6, 1), (7, 1), (8, 1), (13, -1)], [(6, 1)], [(6, -1), (9, -1)]⟩,
  ⟨[(13, 1)], [(9, 1), (17, -1), (19, 1), (22, -1), (24, 1)], [(6, 1), (9, 1), (15, 1), (16, 1), (19, 1), (20, 1), (21, 1), (24, 1)]⟩,
  ⟨[(6, 1)], [(7, 1), (12, 1)], [(6, 1), (7, 1), (9, 1), (11, 1), (12, 1), (14, 1)]⟩,
  ⟨[(3, 1), (7, 1), (10, 1), (12, -1)], [(16, 1)], [(16, -1), (19, -1)]⟩,
  ⟨[(8, 1)], [(8, 1), (23, 1)], [(8, 1), (23, 1)]⟩,
  ⟨[(1, 1), (4, -1)], [(0, 1), (5, 1)], [(0, 1), (2, 1), (5, 1), (7, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, -1), (4, -1)], [(4, 1)], [(3, 1), (4, 1)]⟩,
  ⟨[(4, 1), (8, -1)], [(7, 1), (22, 1)], [(7, -1), (22, -1)]⟩,
  ⟨[(7, 1)], [(8, 1), (13, 1), (18, 1)], [(8, 1), (13, 1), (18, 1)]⟩,
  ⟨[(8, 1), (13, 1), (14, -1)], [(20, 1)], [(20, -1)]⟩,
  ⟨[(4, 1), (8, -1), (11, 1)], [(5, 1), (20, 1)], [(5, -1), (20, -1)]⟩,
  ⟨[(3, 1)], [(0, 1), (1, 1), (3, -1), (15, 1), (16, 1), (18, -1)], [(0, 1), (2, 1), (4, 1), (15, 1), (17, 1), (19, 1)]⟩,
  ⟨[(1, 1), (4, -1)], [(0, 1), (2, -1), (5, 1), (7, -1)], [(2, -1), (7, -1)]⟩,
  ⟨[(4, 1), (8, 1), (11, 1), (13, 1), (14, -1)], [(23, 1)], [(23, -1)]⟩,
  ⟨[(2, 1), (6, 1), (9, -1), (10, 1), (11, 1)], [(11, 1)], [(11, -1), (14, -1)]⟩,
  ⟨[(3, 1), (10, 1), (12, -1), (13, 1)], [(18, 1)], [(18, -1)]⟩,
  ⟨[(6, 1), (10, -1), (11, -1)], [(5, 1), (10, 1)], [(5, 1), (10, 1)]⟩
]

private def part2 : List (Term 15 25 25 ℤ) := [
  ⟨[(13, 1)], [(9, 1), (15, -1), (17, -1), (18, 1), (19, 1), (20, -1), (22, -1), (23, 1), (24, 1)], [(18, 1), (23, 1)]⟩,
  ⟨[(3, 1), (7, 1), (10, 1), (12, -1), (13, 1)], [(17, 1)], [(17, -1)]⟩,
  ⟨[(4, 1)], [(1, 1), (4, -1), (21, 1), (24, -1)], [(1, 1), (3, 1), (21, 1), (23, 1)]⟩,
  ⟨[(3, 1)], [(1, 1), (16, 1)], [(1, 1), (3, 1), (16, 1), (18, 1)]⟩,
  ⟨[(1, 1)], [(4, 1), (9, 1)], [(1, 1), (4, 1), (6, 1), (9, 1)]⟩,
  ⟨[(1, 1), (4, -1), (5, -1), (6, 1), (7, 1), (8, 1), (10, -1), (11, -1)], [(5, 1)], [(5, -1)]⟩,
  ⟨[(10, 1)], [(5, 1), (10, 1), (12, -1), (15, 1), (17, -1)], [(12, -1), (14, -1), (17, -1), (19, -1)]⟩,
  ⟨[(3, 1)], [(0, 1), (4, -1), (15, 1), (19, -1)], [(4, -1), (19, -1)]⟩,
  ⟨[(2, 1)], [(1, 1), (2, -1), (11, 1), (12, -1)], [(0, -1), (2, -1), (3, -1), (4, -1), (10, -1), (12, -1), (13, -1), (14, -1)]⟩,
  ⟨[(11, 1)], [(11, 1), (12, 1), (13, -1), (14, -2), (21, 1), (22, 1), (23, -1), (24, -2)], [(5, 1), (10, 1), (11, 1), (12, 1), (13, 1), (20, 1), (21, 1), (22, 1), (23, 1)]⟩,
  ⟨[(6, 1), (7, -1)], [(8, 1), (13, 1)], [(8, 1), (13, 1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 15 25 25 ℤ) := part0 ++ part1 ++ part2

/-- The sparse checker accepts slice `0` of the first mode. -/
theorem checked_0 : checkSlice terms (0 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (0 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `1` of the first mode. -/
theorem checked_1 : checkSlice terms (1 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (1 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `2` of the first mode. -/
theorem checked_2 : checkSlice terms (2 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (2 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `3` of the first mode. -/
theorem checked_3 : checkSlice terms (3 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (3 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `4` of the first mode. -/
theorem checked_4 : checkSlice terms (4 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (4 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `5` of the first mode. -/
theorem checked_5 : checkSlice terms (5 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (5 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `6` of the first mode. -/
theorem checked_6 : checkSlice terms (6 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (6 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `7` of the first mode. -/
theorem checked_7 : checkSlice terms (7 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (7 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `8` of the first mode. -/
theorem checked_8 : checkSlice terms (8 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (8 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `9` of the first mode. -/
theorem checked_9 : checkSlice terms (9 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (9 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `10` of the first mode. -/
theorem checked_10 : checkSlice terms (10 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (10 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `11` of the first mode. -/
theorem checked_11 : checkSlice terms (11 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (11 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `12` of the first mode. -/
theorem checked_12 : checkSlice terms (12 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (12 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `13` of the first mode. -/
theorem checked_13 : checkSlice terms (13 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (13 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `14` of the first mode. -/
theorem checked_14 : checkSlice terms (14 : Fin 15)
    ((StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) (14 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14

/-- Over every commutative ring, the product has tensor rank at most 75. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.symmetricTimesDense (R := S) 5 5) ≤ 75 := by
  exact StructuredMatMul.tensorRank_tensor_le_of_check 15 25
    (StructuredMatMul.Shape.symmetric.coeff 5) (StructuredMatMul.denseCoeff 5 5) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])

/-- The two integer tensors agree on the slice `0` of the first mode. -/
theorem int_tensor_eq_0 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (0 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (0 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `1` of the first mode. -/
theorem int_tensor_eq_1 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (1 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (1 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `2` of the first mode. -/
theorem int_tensor_eq_2 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (2 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (2 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `3` of the first mode. -/
theorem int_tensor_eq_3 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (3 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (3 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `4` of the first mode. -/
theorem int_tensor_eq_4 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (4 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (4 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `5` of the first mode. -/
theorem int_tensor_eq_5 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (5 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (5 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `6` of the first mode. -/
theorem int_tensor_eq_6 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (6 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (6 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `7` of the first mode. -/
theorem int_tensor_eq_7 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (7 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (7 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `8` of the first mode. -/
theorem int_tensor_eq_8 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (8 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (8 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `9` of the first mode. -/
theorem int_tensor_eq_9 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (9 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (9 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `10` of the first mode. -/
theorem int_tensor_eq_10 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (10 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (10 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `11` of the first mode. -/
theorem int_tensor_eq_11 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (11 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (11 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `12` of the first mode. -/
theorem int_tensor_eq_12 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (12 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (12 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `13` of the first mode. -/
theorem int_tensor_eq_13 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (13 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (13 : Fin 15) j o := by
  decide +kernel

/-- The two integer tensors agree on the slice `14` of the first mode. -/
theorem int_tensor_eq_14 : ∀ j o,
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm (14 : Fin 15)) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 (14 : Fin 15) j o := by
  decide +kernel

/-- The structured product tensor of the symmetric times dense product equals the tensor of the
same product with the coordinates of the symmetric factor listed row by row. -/
theorem int_tensor_eq (i : Fin (5 * (5 + 1) / 2)) (j : Fin (5 * 5)) (o : Fin (5 * 5)) :
    structuredProduct (R := ℤ) .symmetric .dense 5 5 5
        (Fin.cast (MatrixShape.dim_symmetric 5).symm i) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 5 5 i j o := by
  fin_cases i
  · exact int_tensor_eq_0 j o
  · exact int_tensor_eq_1 j o
  · exact int_tensor_eq_2 j o
  · exact int_tensor_eq_3 j o
  · exact int_tensor_eq_4 j o
  · exact int_tensor_eq_5 j o
  · exact int_tensor_eq_6 j o
  · exact int_tensor_eq_7 j o
  · exact int_tensor_eq_8 j o
  · exact int_tensor_eq_9 j o
  · exact int_tensor_eq_10 j o
  · exact int_tensor_eq_11 j o
  · exact int_tensor_eq_12 j o
  · exact int_tensor_eq_13 j o
  · exact int_tensor_eq_14 j o

/-- The coordinate tensor of the symmetric times dense product in the standard bases. -/
theorem bilinearTensor_eq (R : Type) [CommRing R] :
    bilinearTensor (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _)
        (symmetricTimesDenseMatrixMultiplication R 5 5) =
      Tensor.symmetricTimesDense (R := R) 5 5 := by
  rw [bilinearTensor_symmetricTimesDenseMatrixMultiplication, Tensor.symmetricTimesDense,
    StructuredMatMul.tensor_eq_cast]
  funext i j o
  have h := congrArg (Int.cast : ℤ → R) (int_tensor_eq i j o)
  rw [← structuredProduct_cast]
  exact h

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearBorderRank (Catalogue.diagonalPlusSkewTimesDenseMatrixMultiplication R 5 5) ≤ 75 := by
  have := charP_two R hcard
  rw [map_eq, bilinearBorderRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_eq]
  exact (borderRank_le_tensorRank _).trans (rank_le R)

end MatrixAlgebras.R013549
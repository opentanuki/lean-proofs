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

/-! Over a field with two elements the diagonal-plus-skew `3 × 3` matrix is the symmetric matrix with the same coordinates, so its product with a dense `3 × 3` matrix is the symmetric times dense product, which an integer decomposition computes over every commutative ring. -/

namespace MatrixAlgebras.R013537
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
  exact StructuredMatMul.tensorRank_tensor_le_of_check 6 9
    (StructuredMatMul.Shape.symmetric.coeff 3) (StructuredMatMul.denseCoeff 3 3) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])

/-- The structured product tensor of the symmetric times dense product equals the tensor of the
same product with the coordinates of the symmetric factor listed row by row. -/
theorem int_tensor_eq : ∀ i j o,
    structuredProduct (R := ℤ) .symmetric .dense 3 3 3
        (Fin.cast (MatrixShape.dim_symmetric 3).symm i) (Fin.cast (MatrixShape.dim_dense 3 3).symm j) o =
      Tensor.symmetricTimesDense (R := ℤ) 3 3 i j o := by
  decide +kernel

/-- The coordinate tensor of the symmetric times dense product in the standard bases. -/
theorem bilinearTensor_eq (R : Type) [CommRing R] :
    bilinearTensor (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _)
        (symmetricTimesDenseMatrixMultiplication R 3 3) =
      Tensor.symmetricTimesDense (R := R) 3 3 := by
  rw [bilinearTensor_symmetricTimesDenseMatrixMultiplication, Tensor.symmetricTimesDense,
    StructuredMatMul.tensor_eq_cast]
  funext i j o
  have h := congrArg (Int.cast : ℤ → R) (int_tensor_eq i j o)
  rw [← structuredProduct_cast]
  exact h

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearBorderRank (Catalogue.diagonalPlusSkewTimesDenseMatrixMultiplication R 3 3) ≤ 18 := by
  have := charP_two R hcard
  rw [map_eq, bilinearBorderRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_eq]
  exact (borderRank_le_tensorRank _).trans (rank_le R)

end MatrixAlgebras.R013537
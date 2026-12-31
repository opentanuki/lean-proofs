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

/-! Every entry of the product of a diagonal-plus-skew `3 × 3` matrix and a dense `3 × 3` matrix is a signed sum of `3` products of one coordinate of each factor, with a term of sign `1`, so a straight-line program computes it with that many products and one fewer additions or subtractions. -/

namespace MatrixAlgebras.R013539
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

/-- The integer coordinate tensor of the diagonal-plus-skew times dense product. -/
def intTensor : Tensor (3 * (3 + 1) / 2) (3 * 3) (3 * 3) ℤ := fun i j o =>
  structuredProduct (R := ℤ) .diagSkew .dense 3 3 3
    (Fin.cast (MatrixShape.dim_diagSkew 3).symm i) (Fin.cast (MatrixShape.dim_dense 3 3).symm j) o

/-- The sign pattern of the integer coordinate tensor. -/
def signs (i : Fin (3 * (3 + 1) / 2)) (j : Fin (3 * 3)) (o : Fin (3 * 3)) : Option Bool :=
  if intTensor i j o = 0 then none else if intTensor i j o = 1 then some false else some true

/-- Every entry of the integer coordinate tensor is `0`, `1`, or `-1`. -/
theorem intTensor_signs : ∀ i j o, intTensor i j o = Tensor.ofSigns signs i j o := by
  decide +kernel

/-- The coordinate tensor of the diagonal-plus-skew times dense product over every commutative
ring is that of its sign pattern. -/
theorem bilinearTensor_eq_ofSigns (R : Type) [CommRing R] :
    bilinearTensor (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _)
        (diagonalPlusSkewTimesDenseMatrixMultiplication R 3 3) = Tensor.ofSigns signs := by
  rw [bilinearTensor_diagonalPlusSkewTimesDenseMatrixMultiplication]
  funext i j o
  rw [← structuredProduct_cast]
  change ((intTensor i j o : ℤ) : R) = _
  rw [intTensor_signs]
  simp only [Tensor.ofSigns]
  split <;> simp

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.diagonalPlusSkewTimesDenseMatrixMultiplication R 3 3)) ≤ 54 := by
  have _h := hcard
  rw [coordinatePolynomials_eq_bilinearPolynomial, bilinearTensor_eq_ofSigns]
  exact totalComplexity_ofSigns_le _ (by decide) _ (by decide)

end MatrixAlgebras.R013539
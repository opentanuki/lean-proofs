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

/-! The `25` entries of the product of a diagonal-plus-skew `5 × 5` matrix and a dense `5 × 5` matrix are linearly independent: the entry `(i, k)` alone contains the monomial `w_ii b_ik`. A straight-line program needs one operation for each of them. -/

namespace MatrixAlgebras.R013550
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
def intTensor : Tensor (5 * (5 + 1) / 2) (5 * 5) (5 * 5) ℤ := fun i j o =>
  structuredProduct (R := ℤ) .diagSkew .dense 5 5 5
    (Fin.cast (MatrixShape.dim_diagSkew 5).symm i) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o

/-- The sign pattern of the integer coordinate tensor. -/
def signs (i : Fin (5 * (5 + 1) / 2)) (j : Fin (5 * 5)) (o : Fin (5 * 5)) : Option Bool :=
  if intTensor i j o = 0 then none else if intTensor i j o = 1 then some false else some true

/-- Every entry of the integer coordinate tensor is `0`, `1`, or `-1`. -/
theorem intTensor_signs : ∀ i j o, intTensor i j o = Tensor.ofSigns signs i j o := by
  decide +kernel

/-- The coordinate tensor of the diagonal-plus-skew times dense product over every commutative
ring is that of its sign pattern. -/
theorem bilinearTensor_eq_ofSigns (R : Type) [CommRing R] :
    bilinearTensor (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _)
        (diagonalPlusSkewTimesDenseMatrixMultiplication R 5 5) = Tensor.ofSigns signs := by
  rw [bilinearTensor_diagonalPlusSkewTimesDenseMatrixMultiplication]
  funext i j o
  rw [← structuredProduct_cast]
  change ((intTensor i j o : ℤ) : R) = _
  rw [intTensor_signs]
  simp only [Tensor.ofSigns]
  split <;> simp

/-- The first coordinate of the private monomial of an output: the diagonal entry of its row. -/
def pivotRow : Fin (5 * 5) → Fin (5 * (5 + 1) / 2) :=
  ![0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 9, 9, 9, 9, 9, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14]

/-- The pivots of distinct outputs vanish at the other output. -/
theorem pivot_zero : ∀ a b : Fin (5 * 5), a ≠ b → intTensor (pivotRow a) a b = 0 := by
  decide +kernel

/-- The pivot of an output is `1`. -/
theorem pivot_one : ∀ a : Fin (5 * 5), intTensor (pivotRow a) a a = 1 := by
  decide +kernel

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    25 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.diagonalPlusSkewTimesDenseMatrixMultiplication R 5 5)) := by
  have _h := hcard
  rw [coordinatePolynomials_eq_bilinearPolynomial, bilinearTensor_diagonalPlusSkewTimesDenseMatrixMultiplication]
  have hT : ∀ i j o, structuredProduct (R := R) .diagSkew .dense 5 5 5
      (Fin.cast (MatrixShape.dim_diagSkew 5).symm i) (Fin.cast (MatrixShape.dim_dense 5 5).symm j) o =
      ((intTensor i j o : ℤ) : R) := fun i j o => by
    rw [← structuredProduct_cast]; rfl
  refine Tensor.le_totalComplexity_of_linearIndependent _ (d := 5 * 5) id
    (Tensor.linearIndependent_bilinearPolynomial _ id pivotRow id (fun a b hab => ?_) fun a => ?_)
  · simp only [id, hT, pivot_zero a b hab, Int.cast_zero]
  · simp only [id, hT, pivot_one a, Int.cast_one]
    exact one_ne_zero

end MatrixAlgebras.R013550
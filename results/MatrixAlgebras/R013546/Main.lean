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

/-! Over a field with two elements the diagonal-plus-skew `5 × 5` matrix is the symmetric matrix with the same coordinates, so its product with a dense `5 × 5` matrix is the symmetric times dense product, whose border rank a flattening minor with unit pivots bounds from below over every field. -/

namespace MatrixAlgebras.R013546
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

/-- Reindexing the first two modes along equalities of their sizes keeps the tensor rank. -/
theorem tensorRank_cast {F : Type} [Field F] {m m' n' k : ℕ} {nn : ℕ} (h1 : m = m') (h2 : nn = n')
    (T : Tensor m nn k F) :
    tensorRank (fun a b o => T (Fin.cast h1.symm a) (Fin.cast h2.symm b) o : Tensor m' n' k F) =
      tensorRank T := by
  subst h1 h2
  rfl

/-- Reindexing the first two modes along equalities of their sizes keeps the border rank. -/
theorem borderRank_cast {F : Type} [Field F] {m m' n' k : ℕ} {nn : ℕ} (h1 : m = m') (h2 : nn = n')
    (T : Tensor m nn k F) :
    borderRank (fun a b o => T (Fin.cast h1.symm a) (Fin.cast h2.symm b) o : Tensor m' n' k F) =
      borderRank T := by
  subst h1 h2
  rfl

open OpenTanuki

private def projectionTable : List ℤ := [1,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,0,0,0,-1,0,-1,0,-1,0,0,0,0,1,1,0,0,0,0,1,0,0,-1,-1,-1,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,-1,0,-1,0,0,0,1]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .symmetric 5 5)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 15 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0],[0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0],[0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0],[0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0],[0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,-1],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]]]

private def projected : Tensor 5 (MatrixShape.dim .dense 5 5) (5 * 5) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .dense 5 5 5) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .dense 5 5 5) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(20,0),(24,0),(24,20),(9,10),(17,0),(17,20),(24,10),(17,10),(20,20),(24,5),(9,0),(9,20),(9,5),(5,10),(17,5),(5,0)],[(20,10),(18,0),(3,10),(10,10),(5,20),(17,15),(3,0),(18,10),(3,20),(12,20),(20,5),(12,0),(5,15),(12,5),(5,5),(12,10)],[(9,15),(24,15),(10,0),(20,15),(10,20),(10,5),(18,5),(6,0),(6,20),(18,15),(6,10),(3,5),(3,15),(6,15),(10,15),(6,5)],[(20,1),(24,1),(24,21),(9,11),(17,1),(17,21),(24,11),(17,11),(20,21),(24,6),(9,1),(9,21),(9,6),(5,11),(17,6),(5,1)],[(20,11),(18,1),(3,11),(10,11),(5,21),(17,16),(3,1),(18,11),(3,21),(12,21),(20,6),(12,1),(5,16),(12,6),(5,6),(12,11)],[(9,16),(24,16),(10,1),(20,16),(10,21),(10,6),(18,6),(6,1),(6,21),(18,16),(6,11),(3,6),(3,16),(6,16),(10,16),(6,6)],[(20,2),(24,2),(24,22),(9,12),(17,2),(17,22),(24,12),(17,12),(20,22),(24,7),(9,2),(9,22),(9,7),(5,12),(17,7),(5,2)],[(20,12),(18,2),(3,12),(10,12),(5,22),(17,17),(3,2),(18,12),(3,22),(12,22),(20,7),(12,2),(5,17),(12,7),(5,7),(12,12)],[(9,17),(24,17),(10,2),(20,17),(10,22),(10,7),(18,7),(6,2),(6,22),(18,17),(6,12),(3,7),(3,17),(6,17),(10,17),(6,7)],[(20,3),(24,3),(24,23),(9,13),(17,3),(17,23),(24,13),(17,13),(20,23),(24,8),(9,3),(9,23),(9,8),(5,13),(17,8),(5,3)],[(20,13),(18,3),(3,13),(10,13),(5,23),(17,18),(3,3),(18,13),(3,23),(12,23),(20,8),(12,3),(5,18),(12,8),(5,8),(12,13)],[(9,18),(24,18),(10,3),(20,18),(10,23),(10,8),(18,8),(6,3),(6,23),(18,18),(6,13),(3,8),(3,18),(6,18),(10,18),(6,8)],[(20,4),(24,4),(24,24),(9,14),(17,4),(17,24),(24,14),(17,14),(20,24),(24,9),(9,4),(9,24),(9,9),(5,14),(17,9),(5,4)],[(20,14),(18,4),(3,14),(10,14),(5,24),(17,19),(3,4),(18,14),(3,24),(12,24),(20,9),(12,4),(5,19),(12,9),(5,9),(12,14)],[(9,19),(24,19),(10,4),(20,19),(10,24),(10,9),(18,9),(6,4),(6,24),(18,19),(6,14)]]

private def colTable : List (List (ℕ × ℕ)) := [[(21,0),(25,0),(25,15),(11,15),(21,15),(25,5),(26,15),(19,15),(28,5),(25,10),(13,15),(25,20),(13,5),(7,15),(21,5),(21,10)],[(22,15),(19,0),(11,5),(26,0),(21,20),(19,10),(19,5),(26,5),(19,20),(28,20),(28,10),(13,0),(7,10),(13,10),(13,20),(14,15)],[(11,10),(26,10),(11,0),(22,10),(26,20),(14,5),(22,5),(7,0),(22,20),(22,0),(7,5),(11,20),(7,20),(14,0),(14,20),(14,10)],[(21,1),(25,1),(25,16),(11,16),(21,16),(25,6),(26,16),(19,16),(28,6),(25,11),(13,16),(25,21),(13,6),(7,16),(21,6),(21,11)],[(22,16),(19,1),(11,6),(26,1),(21,21),(19,11),(19,6),(26,6),(19,21),(28,21),(28,11),(13,1),(7,11),(13,11),(13,21),(14,16)],[(11,11),(26,11),(11,1),(22,11),(26,21),(14,6),(22,6),(7,1),(22,21),(22,1),(7,6),(11,21),(7,21),(14,1),(14,21),(14,11)],[(21,2),(25,2),(25,17),(11,17),(21,17),(25,7),(26,17),(19,17),(28,7),(25,12),(13,17),(25,22),(13,7),(7,17),(21,7),(21,12)],[(22,17),(19,2),(11,7),(26,2),(21,22),(19,12),(19,7),(26,7),(19,22),(28,22),(28,12),(13,2),(7,12),(13,12),(13,22),(14,17)],[(11,12),(26,12),(11,2),(22,12),(26,22),(14,7),(22,7),(7,2),(22,22),(22,2),(7,7),(11,22),(7,22),(14,2),(14,22),(14,12)],[(21,3),(25,3),(25,18),(11,18),(21,18),(25,8),(26,18),(19,18),(28,8),(25,13),(13,18),(25,23),(13,8),(7,18),(21,8),(21,13)],[(22,18),(19,3),(11,8),(26,3),(21,23),(19,13),(19,8),(26,8),(19,23),(28,23),(28,13),(13,3),(7,13),(13,13),(13,23),(14,18)],[(11,13),(26,13),(11,3),(22,13),(26,23),(14,8),(22,8),(7,3),(22,23),(22,3),(7,8),(11,23),(7,23),(14,3),(14,23),(14,13)],[(21,4),(25,4),(25,19),(11,19),(21,19),(25,9),(26,19),(19,19),(28,9),(25,14),(13,19),(25,24),(13,9),(7,19),(21,9),(21,14)],[(22,19),(19,4),(11,9),(26,4),(21,24),(19,14),(19,9),(26,9),(19,24),(28,24),(28,14),(13,4),(7,14),(13,14),(13,24),(14,19)],[(11,14),(26,14),(11,4),(22,14),(26,24),(14,9),(22,9),(7,4),(22,24),(22,4),(7,9)]]

private def rows (i : Fin 235) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .dense 5 5) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 235) : Set.powersetCard (Fin 5) 3 × Fin (5 * 5) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 235) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 235) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 235, 0 ≤ i.val → i.val < 6 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 235, 6 ≤ i.val → i.val < 12 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 235, 12 ≤ i.val → i.val < 18 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 235, 18 ≤ i.val → i.val < 24 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 235, 24 ≤ i.val → i.val < 30 → GoodDir i := by
  decide +kernel

private theorem good5 : ∀ i : Fin 235, 30 ≤ i.val → i.val < 36 → GoodDir i := by
  decide +kernel

private theorem good6 : ∀ i : Fin 235, 36 ≤ i.val → i.val < 42 → GoodDir i := by
  decide +kernel

private theorem good7 : ∀ i : Fin 235, 42 ≤ i.val → i.val < 48 → GoodDir i := by
  decide +kernel

private theorem good8 : ∀ i : Fin 235, 48 ≤ i.val → i.val < 54 → GoodDir i := by
  decide +kernel

private theorem good9 : ∀ i : Fin 235, 54 ≤ i.val → i.val < 60 → GoodDir i := by
  decide +kernel

private theorem good10 : ∀ i : Fin 235, 60 ≤ i.val → i.val < 66 → GoodDir i := by
  decide +kernel

private theorem good11 : ∀ i : Fin 235, 66 ≤ i.val → i.val < 72 → GoodDir i := by
  decide +kernel

private theorem good12 : ∀ i : Fin 235, 72 ≤ i.val → i.val < 78 → GoodDir i := by
  decide +kernel

private theorem good13 : ∀ i : Fin 235, 78 ≤ i.val → i.val < 84 → GoodDir i := by
  decide +kernel

private theorem good14 : ∀ i : Fin 235, 84 ≤ i.val → i.val < 90 → GoodDir i := by
  decide +kernel

private theorem good15 : ∀ i : Fin 235, 90 ≤ i.val → i.val < 96 → GoodDir i := by
  decide +kernel

private theorem good16 : ∀ i : Fin 235, 96 ≤ i.val → i.val < 102 → GoodDir i := by
  decide +kernel

private theorem good17 : ∀ i : Fin 235, 102 ≤ i.val → i.val < 108 → GoodDir i := by
  decide +kernel

private theorem good18 : ∀ i : Fin 235, 108 ≤ i.val → i.val < 114 → GoodDir i := by
  decide +kernel

private theorem good19 : ∀ i : Fin 235, 114 ≤ i.val → i.val < 120 → GoodDir i := by
  decide +kernel

private theorem good20 : ∀ i : Fin 235, 120 ≤ i.val → i.val < 126 → GoodDir i := by
  decide +kernel

private theorem good21 : ∀ i : Fin 235, 126 ≤ i.val → i.val < 132 → GoodDir i := by
  decide +kernel

private theorem good22 : ∀ i : Fin 235, 132 ≤ i.val → i.val < 138 → GoodDir i := by
  decide +kernel

private theorem good23 : ∀ i : Fin 235, 138 ≤ i.val → i.val < 144 → GoodDir i := by
  decide +kernel

private theorem good24 : ∀ i : Fin 235, 144 ≤ i.val → i.val < 150 → GoodDir i := by
  decide +kernel

private theorem good25 : ∀ i : Fin 235, 150 ≤ i.val → i.val < 156 → GoodDir i := by
  decide +kernel

private theorem good26 : ∀ i : Fin 235, 156 ≤ i.val → i.val < 162 → GoodDir i := by
  decide +kernel

private theorem good27 : ∀ i : Fin 235, 162 ≤ i.val → i.val < 168 → GoodDir i := by
  decide +kernel

private theorem good28 : ∀ i : Fin 235, 168 ≤ i.val → i.val < 174 → GoodDir i := by
  decide +kernel

private theorem good29 : ∀ i : Fin 235, 174 ≤ i.val → i.val < 180 → GoodDir i := by
  decide +kernel

private theorem good30 : ∀ i : Fin 235, 180 ≤ i.val → i.val < 186 → GoodDir i := by
  decide +kernel

private theorem good31 : ∀ i : Fin 235, 186 ≤ i.val → i.val < 192 → GoodDir i := by
  decide +kernel

private theorem good32 : ∀ i : Fin 235, 192 ≤ i.val → i.val < 198 → GoodDir i := by
  decide +kernel

private theorem good33 : ∀ i : Fin 235, 198 ≤ i.val → i.val < 204 → GoodDir i := by
  decide +kernel

private theorem good34 : ∀ i : Fin 235, 204 ≤ i.val → i.val < 210 → GoodDir i := by
  decide +kernel

private theorem good35 : ∀ i : Fin 235, 210 ≤ i.val → i.val < 216 → GoodDir i := by
  decide +kernel

private theorem good36 : ∀ i : Fin 235, 216 ≤ i.val → i.val < 222 → GoodDir i := by
  decide +kernel

private theorem good37 : ∀ i : Fin 235, 222 ≤ i.val → i.val < 228 → GoodDir i := by
  decide +kernel

private theorem good38 : ∀ i : Fin 235, 228 ≤ i.val → i.val < 234 → GoodDir i := by
  decide +kernel

private theorem good39 : ∀ i : Fin 235, 234 ≤ i.val → i.val < 235 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 235) : GoodDir i :=
  if h : i.val < 6 then good0 i (by omega) h else if h : i.val < 12 then good1 i (by omega) h else if h : i.val < 18 then good2 i (by omega) h else if h : i.val < 24 then good3 i (by omega) h else if h : i.val < 30 then good4 i (by omega) h else if h : i.val < 36 then good5 i (by omega) h else if h : i.val < 42 then good6 i (by omega) h else if h : i.val < 48 then good7 i (by omega) h else if h : i.val < 54 then good8 i (by omega) h else if h : i.val < 60 then good9 i (by omega) h else if h : i.val < 66 then good10 i (by omega) h else if h : i.val < 72 then good11 i (by omega) h else if h : i.val < 78 then good12 i (by omega) h else if h : i.val < 84 then good13 i (by omega) h else if h : i.val < 90 then good14 i (by omega) h else if h : i.val < 96 then good15 i (by omega) h else if h : i.val < 102 then good16 i (by omega) h else if h : i.val < 108 then good17 i (by omega) h else if h : i.val < 114 then good18 i (by omega) h else if h : i.val < 120 then good19 i (by omega) h else if h : i.val < 126 then good20 i (by omega) h else if h : i.val < 132 then good21 i (by omega) h else if h : i.val < 138 then good22 i (by omega) h else if h : i.val < 144 then good23 i (by omega) h else if h : i.val < 150 then good24 i (by omega) h else if h : i.val < 156 then good25 i (by omega) h else if h : i.val < 162 then good26 i (by omega) h else if h : i.val < 168 then good27 i (by omega) h else if h : i.val < 174 then good28 i (by omega) h else if h : i.val < 180 then good29 i (by omega) h else if h : i.val < 186 then good30 i (by omega) h else if h : i.val < 192 then good31 i (by omega) h else if h : i.val < 198 then good32 i (by omega) h else if h : i.val < 204 then good33 i (by omega) h else if h : i.val < 210 then good34 i (by omega) h else if h : i.val < 216 then good35 i (by omega) h else if h : i.val < 222 then good36 i (by omega) h else if h : i.val < 228 then good37 i (by omega) h else if h : i.val < 234 then good38 i (by omega) h else good39 i (by omega) (by omega)

private theorem good (i : Fin 235) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of a symmetric `5 × 5` matrix and a dense `5 × 5` matrix has border rank at least 40. -/
theorem borderRank_ge (F : Type) [Field F] :
    40 ≤ borderRank (structuredProduct (R := F) .symmetric .dense 5 5 5) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .symmetric .dense 5 5 5) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 235 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    40 ≤ OpenTanuki.bilinearRank (Catalogue.diagonalPlusSkewTimesDenseMatrixMultiplication R 5 5) := by
  have := charP_two R hcard
  rw [map_eq, bilinearRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_symmetricTimesDenseMatrixMultiplication, tensorRank_cast]
  · exact le_trans (by decide) ((borderRank_ge R).trans (borderRank_le_tensorRank _))
  all_goals decide

end MatrixAlgebras.R013546
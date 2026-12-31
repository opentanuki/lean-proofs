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

/-! Over a field with two elements the diagonal-plus-skew `2 × 2` matrix is the symmetric matrix with the same coordinates, so its product with a dense `2 × 2` matrix is the symmetric times dense product, whose border rank a flattening minor with unit pivots bounds from below over every field. -/

namespace MatrixAlgebras.R013530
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

private def rowTable : List ℕ := [0,1,2,3]

private def colTable : List (ℕ × ℕ) := [(0,0),(1,0),(0,1),(1,1)]

private def rows (i : Fin 4) : Fin (MatrixShape.dim .dense 2 2) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 4) : Fin (2 * 2) × Fin (MatrixShape.dim .symmetric 2 2) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 4) : ℤ := (NaturalFlattening.flatSecond).toFun (structuredProduct (R := ℤ) .symmetric .dense 2 2 2) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true]

private abbrev GoodDir (i : Fin 4) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 4, 0 ≤ i.val → i.val < 4 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 4) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 4) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank at least 4. -/
theorem borderRank_ge (F : Type) [Field F] :
    4 ≤ borderRank (structuredProduct (R := F) .symmetric .dense 2 2 2) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatSecond) F (structuredProduct (R := ℤ) .symmetric .dense 2 2 2) rows cols unit good
  rw [structuredProduct_cast] at h
  simpa using h

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    4 ≤ OpenTanuki.bilinearBorderRank (Catalogue.diagonalPlusSkewTimesDenseMatrixMultiplication R 2 2) := by
  have := charP_two R hcard
  rw [map_eq, bilinearBorderRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_symmetricTimesDenseMatrixMultiplication, borderRank_cast]
  · exact le_trans (by decide) (borderRank_ge R)
  all_goals decide

end MatrixAlgebras.R013530
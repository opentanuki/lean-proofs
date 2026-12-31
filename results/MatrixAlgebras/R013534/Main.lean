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

/-! Over a field with two elements the diagonal-plus-skew `3 × 3` matrix is the symmetric matrix with the same coordinates, so its product with a dense `3 × 3` matrix is the symmetric times dense product, whose border rank a flattening minor with unit pivots bounds from below over every field. -/

namespace MatrixAlgebras.R013534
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

private def projectionTable : List ℤ := [0,0,-1,0,0,1,1,0,1,0,0,0,1,-1,0,0,-1,0,0,0,0,1,0,0,0,0,0,-1,-1,0]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .symmetric 3 3)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 6 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,-1],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,1,0,0],[0,-1,0,0,0,0,0,1,0],[0,0,-1,0,0,0,0,0,1]],[[1,0,0,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0],[0,0,1,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0]],[[1,0,0,-1,0,0,0,0,0],[0,1,0,0,-1,0,0,0,0],[0,0,1,0,0,-1,0,0,0],[-1,0,0,0,0,0,-1,0,0],[0,-1,0,0,0,0,0,-1,0],[0,0,-1,0,0,0,0,0,-1],[0,0,0,-1,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,-1,0,0,0]],[[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,-1,0,0],[0,0,0,0,-1,0,0,-1,0],[0,0,0,0,0,-1,0,0,-1],[0,0,0,-1,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,-1,0,0,0]]]

private def projected : Tensor 5 (MatrixShape.dim .dense 3 3) (3 * 3) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .dense 3 3 3) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .dense 3 3 3) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(6,0),(5,0),(3,0),(6,1),(5,1),(3,1),(6,2),(5,2),(3,2),(6,6),(5,6),(17,6),(18,6),(17,0),(18,0),(20,6)],[(20,0),(17,3),(18,3),(6,7),(5,7),(17,7),(18,7),(17,1),(18,1),(20,7),(20,1),(17,4),(18,4),(6,8),(5,8),(17,8)],[(18,8),(17,2),(18,2),(20,8),(20,2),(17,5),(18,5),(5,3),(9,6),(6,3),(10,6),(9,0),(10,0),(20,3),(12,6),(12,0)],[(9,3),(10,3),(12,3),(24,3),(24,0),(24,6),(5,4),(9,7),(6,4),(10,7),(9,1),(10,1),(20,4),(12,7),(12,1),(9,4)],[(10,4),(12,4),(24,4),(24,1),(24,7),(5,5),(9,8),(6,5),(10,8),(9,2),(10,2),(20,5),(12,8),(12,2),(9,5),(10,5)],[(12,5),(24,5),(24,2),(24,8),(3,6)]]

private def colTable : List (List (ℕ × ℕ)) := [[(7,6),(7,0),(7,3),(7,7),(7,1),(7,4),(7,8),(7,2),(7,5),(22,3),(21,3),(19,0),(19,6),(21,0),(22,0),(21,6)],[(22,6),(25,3),(26,3),(22,4),(21,4),(19,1),(19,7),(21,1),(22,1),(21,7),(22,7),(25,4),(26,4),(22,5),(21,5),(19,2)],[(19,8),(21,2),(22,2),(21,8),(22,8),(25,5),(26,5),(13,3),(11,0),(14,3),(11,6),(13,0),(14,0),(28,3),(13,6),(14,6)],[(25,6),(26,6),(28,6),(28,0),(26,0),(25,0),(13,4),(11,1),(14,4),(11,7),(13,1),(14,1),(28,4),(13,7),(14,7),(25,7)],[(26,7),(28,7),(28,1),(26,1),(25,1),(13,5),(11,2),(14,5),(11,8),(13,2),(14,2),(28,5),(13,8),(14,8),(25,8),(26,8)],[(28,8),(28,2),(26,2),(25,2),(19,3)]]

private def rows (i : Fin 85) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .dense 3 3) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 85) : Set.powersetCard (Fin 5) 3 × Fin (3 * 3) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 85) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 85) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 85, 0 ≤ i.val → i.val < 17 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 85, 17 ≤ i.val → i.val < 34 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 85, 34 ≤ i.val → i.val < 51 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 85, 51 ≤ i.val → i.val < 68 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 85, 68 ≤ i.val → i.val < 85 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 85) : GoodDir i :=
  if h : i.val < 17 then good0 i (by omega) h else if h : i.val < 34 then good1 i (by omega) h else if h : i.val < 51 then good2 i (by omega) h else if h : i.val < 68 then good3 i (by omega) h else good4 i (by omega) (by omega)

private theorem good (i : Fin 85) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of a symmetric `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 15. -/
theorem borderRank_ge (F : Type) [Field F] :
    15 ≤ borderRank (structuredProduct (R := F) .symmetric .dense 3 3 3) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .symmetric .dense 3 3 3) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 85 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    14 ≤ OpenTanuki.bilinearRank (Catalogue.diagonalPlusSkewTimesDenseMatrixMultiplication R 3 3) := by
  have := charP_two R hcard
  rw [map_eq, bilinearRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_symmetricTimesDenseMatrixMultiplication, tensorRank_cast]
  · exact le_trans (by decide) ((borderRank_ge R).trans (borderRank_le_tensorRank _))
  all_goals decide

end MatrixAlgebras.R013534
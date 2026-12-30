import OpenTanuki.Catalogue.StructuredMatrixProducts
import Catalogue.Maps.DiagonalPlusSkewTimesDenseMatrixMultiplication
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the product of a diagonal-plus-skew `3 × 3` matrix and a dense `3 × 3` matrix has
tensor rank at least `15`. A Koszul flattening of degree `2` of a projection of the first mode
to dimension `5` has a `85 × 85` minor with successive unit pivots, which bounds the border rank
by `85/6` over every field. -/

namespace MatrixAlgebras.R002694
open OpenTanuki Catalogue

private def projectionTable : List ℤ := [0,0,0,0,-1,0,0,0,-1,-1,0,0,0,0,0,0,0,-1,1,0,-1,-1,0,0,0,1,0,1,0,0]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .diagSkew 3 3)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 6 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1],[0,0,0,-1,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,-1,0,0,0]],[[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1],[0,0,0,-1,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,-1,0,0,0],[-1,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,-1]],[[1,0,0,0,0,0,1,0,0],[0,1,0,0,0,0,0,1,0],[0,0,1,0,0,0,0,0,1],[0,0,0,-1,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,-1,0,0,0],[-1,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0]],[[0,0,0,-1,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,-1,0,0,0],[1,0,0,1,0,0,0,0,0],[0,1,0,0,1,0,0,0,0],[0,0,1,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]]]

private def projected : Tensor 5 (MatrixShape.dim .dense 3 3) (3 * 3) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .diagSkew .dense 3 3 3) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .diagSkew .dense 3 3 3) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(5,4),(5,3),(5,5),(6,8),(5,6),(5,0),(20,6),(5,8),(12,6),(6,7),(5,7),(5,1),(20,7),(6,4),(3,7),(12,8)],[(6,2),(5,2),(20,8),(6,5),(20,5),(3,8),(12,5),(12,2),(10,8),(9,8),(20,2),(18,8),(24,8),(3,2),(6,3),(3,6)],[(12,3),(9,6),(20,0),(24,6),(18,6),(3,0),(17,8),(3,5),(17,5),(9,5),(17,2),(24,5),(18,5),(9,2),(10,5),(10,2)],[(18,2),(24,2),(6,6),(6,0),(20,3),(12,0),(10,6),(17,6),(3,3),(9,3),(12,4),(20,1),(24,7),(18,7),(17,3),(9,0)],[(10,3),(18,0),(24,0),(9,7),(12,7),(6,1),(20,4),(17,7),(3,4),(12,1),(10,7),(17,0),(24,3),(18,3),(10,0),(9,4)],[(17,1),(18,4),(24,4),(3,1),(17,4)]]

private def colTable : List (List (ℕ × ℕ)) := [[(21,1),(21,0),(21,2),(7,5),(7,0),(13,0),(21,3),(7,2),(13,3),(7,4),(7,1),(13,1),(21,4),(22,1),(7,7),(13,5)],[(14,2),(13,2),(21,5),(22,2),(22,5),(7,8),(14,5),(28,5),(14,8),(13,8),(28,2),(22,8),(28,8),(11,2),(22,0),(7,6)],[(14,3),(13,6),(28,0),(28,6),(22,6),(11,0),(21,8),(19,2),(19,5),(11,5),(25,2),(25,8),(19,8),(25,5),(11,8),(26,5)],[(26,2),(26,8),(7,3),(14,0),(22,3),(28,3),(14,6),(21,6),(19,0),(11,3),(14,4),(28,1),(28,7),(22,7),(19,3),(25,3)],[(11,6),(26,0),(26,6),(13,7),(13,4),(14,1),(22,4),(21,7),(19,1),(28,4),(14,7),(25,0),(25,6),(19,6),(26,3),(11,4)],[(25,1),(19,7),(25,7),(11,1),(19,4)]]

private def rows (i : Fin 85) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .dense 3 3) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 85) : Set.powersetCard (Fin 5) 3 × Fin (3 * 3) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 85) : ℤ :=
  (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private abbrev GoodDir (i : Fin 85) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 85, 0 ≤ i.val → i.val < 16 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 85, 16 ≤ i.val → i.val < 32 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 85, 32 ≤ i.val → i.val < 48 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 85, 48 ≤ i.val → i.val < 64 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 85, 64 ≤ i.val → i.val < 80 → GoodDir i := by
  decide +kernel

private theorem good5 : ∀ i : Fin 85, 80 ≤ i.val → i.val < 85 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 85) : GoodDir i :=
  if h : i.val < 16 then good0 i (by omega) h else if h : i.val < 32 then good1 i (by omega) h else if h : i.val < 48 then good2 i (by omega) h else if h : i.val < 64 then good3 i (by omega) h else if h : i.val < 80 then good4 i (by omega) h else good5 i (by omega) (by omega)

private theorem good (i : Fin 85) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the structured product has border rank at least `15`. -/
theorem borderRank_ge (F : Type) [Field F] :
    15 ≤ borderRank (structuredProduct (R := F) .diagSkew .dense 3 3 3) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .diagSkew .dense 3 3 3)
    projection rows cols (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 85 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Reindexing the first two modes along equalities of their sizes keeps the tensor rank. -/
theorem tensorRank_cast {F : Type} [Field F] {m m' n' k : ℕ} {nn : ℕ} (h1 : m = m') (h2 : nn = n')
    (T : Tensor m nn k F) :
    tensorRank (fun a b o => T (Fin.cast h1.symm a) (Fin.cast h2.symm b) o : Tensor m' n' k F) =
      tensorRank T := by
  subst h1 h2
  rfl

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 3) :
    15 ≤ OpenTanuki.bilinearRank (Catalogue.diagonalPlusSkewTimesDenseMatrixMultiplication R 3 3) := by
  have _ := hcard
  rw [bilinearRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_diagonalPlusSkewTimesDenseMatrixMultiplication, tensorRank_cast]
  · exact (borderRank_ge R).trans (borderRank_le_tensorRank _)
  all_goals decide

end MatrixAlgebras.R002694
import OpenTanuki.Catalogue.StructuredMatrixProducts
import Catalogue.Maps.DiagonalPlusSkewTimesDenseMatrixMultiplication
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, the product of a diagonal-plus-skew `4 × 4` matrix and a dense `4 × 4` matrix has
tensor rank at least `27`. A Koszul flattening of degree `2` of a projection of the first mode
to dimension `5` has a `157 × 157` minor with successive unit pivots, which bounds the border rank
by `157/6` over every field. -/

namespace MatrixAlgebras.R002878
open OpenTanuki Catalogue

private def projectionTable : List ℤ := [0,1,1,0,1,0,0,0,0,-1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,-1,-1,0,0,0,0,0,1,0,0,1,0,1,0,0,1,0,0]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .diagSkew 4 4)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0,0],[1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,-1,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,-1],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]],[[0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1]],[[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]

private def projected : Tensor 5 (MatrixShape.dim .dense 4 4) (4 * 4) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .diagSkew .dense 4 4 4) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .diagSkew .dense 4 4 4) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(6,10),(12,6),(12,10),(18,9),(18,13),(18,11),(18,15),(6,9),(6,13),(3,9),(6,5),(18,5),(18,1),(6,11),(6,15),(3,11)],[(6,7),(18,7),(18,12),(18,3),(18,14),(18,2),(12,2),(12,5),(12,9),(10,9),(18,8),(12,7),(10,11),(6,3),(20,7),(12,11)],[(18,0),(6,6),(18,10),(10,10),(20,11),(5,11),(20,15),(5,7),(20,3),(24,11),(3,15),(10,7),(5,15),(17,11),(6,14),(3,10)],[(6,2),(10,14),(20,6),(20,10),(5,10),(5,6),(3,14),(5,14),(3,2),(17,6),(18,6),(20,2),(20,14),(17,10),(3,6),(24,10)],[(24,14),(24,7),(10,3),(10,15),(3,3),(17,7),(3,7),(12,1),(10,6),(24,6),(10,2),(9,6),(24,2),(9,10),(17,14),(5,2)],[(17,2),(9,2),(9,14),(12,14),(9,7),(24,3),(9,11),(17,15),(5,3),(12,15),(6,8),(6,12),(3,8),(6,4),(18,4),(12,4)],[(12,0),(10,8),(6,0),(10,12),(20,4),(20,8),(5,8),(5,4),(3,12),(3,0),(17,4),(20,0),(10,4),(12,8),(5,12),(20,12)],[(17,8),(24,8),(24,12),(24,4),(10,0),(9,4),(24,0),(3,4),(12,3),(9,15),(24,15),(17,3),(9,3),(6,1),(10,13),(20,5)],[(20,9),(5,9),(20,13),(5,5),(20,1),(3,13),(3,1),(10,5),(17,5),(5,13),(17,9),(3,5),(24,9),(24,13),(24,5),(10,1)],[(9,5),(24,1),(9,9),(17,13),(5,1),(9,13),(12,13),(17,1),(9,1),(9,8),(17,12),(17,0),(9,0)]]

private def colTable : List (List (ℕ × ℕ)) := [[(22,2),(28,6),(14,6),(22,13),(19,13),(22,15),(19,15),(22,1),(14,1),(7,13),(7,1),(19,1),(26,13),(22,3),(14,3),(7,15)],[(7,3),(19,3),(19,12),(26,15),(19,14),(26,14),(13,6),(28,5),(14,5),(26,1),(22,12),(28,7),(26,3),(14,15),(22,11),(14,7)],[(26,12),(7,2),(22,14),(26,2),(22,7),(21,3),(28,3),(7,7),(21,7),(28,15),(7,11),(11,3),(13,3),(21,15),(14,2),(7,14)],[(14,14),(14,10),(22,10),(22,6),(21,2),(7,6),(7,10),(13,2),(11,14),(19,10),(19,2),(21,6),(28,2),(21,14),(19,6),(28,14)],[(28,10),(26,7),(26,11),(14,11),(11,15),(19,11),(19,7),(13,5),(11,2),(26,6),(26,10),(11,10),(25,6),(11,6),(25,2),(21,10)],[(25,14),(25,10),(13,10),(13,14),(11,11),(25,7),(11,7),(25,3),(21,11),(13,15),(22,0),(14,0),(7,12),(7,0),(19,0),(28,4)],[(13,4),(26,0),(14,12),(14,8),(22,8),(22,4),(21,0),(7,4),(7,8),(11,12),(19,8),(21,4),(11,0),(14,4),(13,0),(28,0)],[(21,12),(28,12),(28,8),(26,4),(26,8),(11,8),(25,4),(19,4),(13,7),(13,11),(28,11),(25,15),(25,11),(14,13),(14,9),(22,9)],[(22,5),(21,1),(28,1),(7,5),(21,5),(7,9),(11,13),(11,1),(19,9),(13,1),(21,13),(19,5),(28,13),(28,9),(26,5),(26,9)],[(11,9),(25,5),(11,5),(25,1),(21,9),(13,9),(13,13),(25,13),(25,9),(11,4),(25,0),(25,12),(25,8)]]

private def rows (i : Fin 157) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .dense 4 4) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 157) : Set.powersetCard (Fin 5) 3 × Fin (4 * 4) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 157) : ℤ :=
  (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private abbrev GoodDir (i : Fin 157) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 157, 0 ≤ i.val → i.val < 16 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 157, 16 ≤ i.val → i.val < 32 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 157, 32 ≤ i.val → i.val < 48 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 157, 48 ≤ i.val → i.val < 64 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 157, 64 ≤ i.val → i.val < 80 → GoodDir i := by
  decide +kernel

private theorem good5 : ∀ i : Fin 157, 80 ≤ i.val → i.val < 96 → GoodDir i := by
  decide +kernel

private theorem good6 : ∀ i : Fin 157, 96 ≤ i.val → i.val < 112 → GoodDir i := by
  decide +kernel

private theorem good7 : ∀ i : Fin 157, 112 ≤ i.val → i.val < 128 → GoodDir i := by
  decide +kernel

private theorem good8 : ∀ i : Fin 157, 128 ≤ i.val → i.val < 144 → GoodDir i := by
  decide +kernel

private theorem good9 : ∀ i : Fin 157, 144 ≤ i.val → i.val < 157 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 157) : GoodDir i :=
  if h : i.val < 16 then good0 i (by omega) h else if h : i.val < 32 then good1 i (by omega) h else if h : i.val < 48 then good2 i (by omega) h else if h : i.val < 64 then good3 i (by omega) h else if h : i.val < 80 then good4 i (by omega) h else if h : i.val < 96 then good5 i (by omega) h else if h : i.val < 112 then good6 i (by omega) h else if h : i.val < 128 then good7 i (by omega) h else if h : i.val < 144 then good8 i (by omega) h else good9 i (by omega) (by omega)

private theorem good (i : Fin 157) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the structured product has border rank at least `27`. -/
theorem borderRank_ge (F : Type) [Field F] :
    27 ≤ borderRank (structuredProduct (R := F) .diagSkew .dense 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .diagSkew .dense 4 4 4)
    projection rows cols (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 157 ≤ (5 - 1).choose 2 * _ at h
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
    27 ≤ OpenTanuki.bilinearRank (Catalogue.diagonalPlusSkewTimesDenseMatrixMultiplication R 4 4) := by
  have _ := hcard
  rw [bilinearRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_diagonalPlusSkewTimesDenseMatrixMultiplication, tensorRank_cast]
  · exact (borderRank_ge R).trans (borderRank_le_tensorRank _)
  all_goals decide

end MatrixAlgebras.R002878
import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of two symmetric `4 × 4` matrices has tensor rank at least 17. A Koszul flattening of degree 2 of a projection of the first mode to dimension 5 has a `97 × 97` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002926

open OpenTanuki

private def projectionTable : List ℤ := [0,1,0,0,0,1,-1,1,1,0,-1,1,-1,0,0,0,1,-1,0,0,1,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,1,-1,-1,1,0,0,0,0,0,0,0,-1,1,0]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .symmetric 4 4)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,1,0,0,1,0,0,0,-1,0,0,0],[0,0,0,0,1,0,1,0,1,0,0,0,1,0,0,0],[0,0,0,0,-1,0,0,1,1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,1,0,0,0,-1,0,0],[0,0,1,0,0,1,0,0,0,1,1,0,0,1,-1,0],[0,0,0,1,0,-1,0,0,0,1,0,1,0,0,0,-1],[0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,0],[0,0,0,0,0,0,-1,1,0,0,1,1,0,0,0,1],[0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0,0]],[[-1,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0],[1,-1,0,0,0,1,0,0,0,-1,0,0,1,0,0,0],[-1,0,-1,0,0,0,1,0,-1,0,-1,0,0,0,0,0],[0,0,0,-1,1,0,0,1,0,0,0,-1,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,-1,1,0,0,0,0,0,0,-1,0,0,0,0,1,0],[0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1],[0,0,-1,0,0,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,-1,0,0,1,0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]],[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,0,1,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,-1,1],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,-1]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0],[0,0,0,0,1,0,0,0,-1,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,-1,1,0],[0,0,0,0,0,1,0,0,0,-1,0,0,0,1,0,1],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0],[0,0,0,0,0,0,1,0,0,0,-1,-1,0,0,1,-1],[0,0,0,0,0,0,0,1,0,0,0,-1,0,0,0,1]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]]]

private def projected : Tensor 5 (MatrixShape.dim .symmetric 4 4) (4 * 4) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .symmetric 4 4 4) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .symmetric 4 4 4) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(3,0),(6,0),(5,0),(3,4),(9,4),(10,4),(24,0),(24,1),(24,2),(24,3),(17,3),(20,6),(18,3),(20,1),(17,0),(20,5)],[(17,2),(24,4),(24,5),(24,7),(24,6),(24,8),(17,6),(18,6),(17,8),(18,8),(20,3),(20,8),(20,0),(20,2),(18,0),(18,2)],[(20,7),(18,7),(20,9),(5,2),(5,3),(6,2),(6,3),(12,2),(6,7),(6,8),(5,8),(12,8),(12,7),(10,8),(10,7),(5,7)],[(17,7),(18,5),(17,5),(3,7),(3,8),(6,5),(6,6),(20,4),(18,1),(17,1),(3,2),(5,5),(3,3),(5,6),(9,2),(12,5)],[(10,2),(9,8),(10,3),(12,0),(12,3),(12,6),(9,3),(12,1),(10,0),(9,0),(10,1),(9,1),(12,4),(10,6),(9,6),(10,5)],[(3,6),(9,7),(9,5),(3,1),(5,1),(6,1),(6,4),(5,4),(3,5),(18,4),(17,4),(3,9),(6,9),(5,9),(12,9),(10,9)],[(9,9)]]

private def colTable : List (List (ℕ × ℕ)) := [[(7,0),(7,4),(7,8),(11,13),(11,1),(11,9),(28,0),(28,1),(26,0),(28,3),(25,4),(21,3),(26,4),(22,5),(21,0),(21,5)],[(21,2),(25,1),(26,1),(26,2),(25,3),(26,3),(25,5),(26,5),(19,3),(26,6),(28,4),(22,3),(22,4),(21,4),(22,0),(19,4)],[(22,2),(19,6),(21,7),(21,12),(21,8),(22,12),(22,8),(28,12),(22,14),(22,10),(7,6),(14,6),(13,6),(14,10),(26,10),(21,10)],[(21,14),(26,14),(19,2),(19,14),(19,10),(7,10),(22,9),(22,13),(22,1),(19,0),(19,12),(7,2),(19,8),(7,3),(25,12),(13,2)],[(14,2),(11,6),(26,8),(14,8),(13,4),(14,3),(13,3),(13,5),(14,0),(13,0),(11,8),(11,0),(14,1),(14,9),(11,3),(26,9)],[(11,5),(11,10),(11,2),(11,12),(13,12),(7,5),(7,9),(7,1),(7,13),(19,9),(19,1),(7,15),(7,11),(7,7),(13,7),(11,11)],[(11,7)]]

private def rows (i : Fin 97) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .symmetric 4 4) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 97) : Set.powersetCard (Fin 5) 3 × Fin (4 * 4) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 97) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,false,true,false,true]

private abbrev GoodDir (i : Fin 97) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 97, 0 ≤ i.val → i.val < 15 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 97, 15 ≤ i.val → i.val < 30 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 97, 30 ≤ i.val → i.val < 45 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 97, 45 ≤ i.val → i.val < 60 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 97, 60 ≤ i.val → i.val < 75 → GoodDir i := by
  decide +kernel

private theorem good5 : ∀ i : Fin 97, 75 ≤ i.val → i.val < 90 → GoodDir i := by
  decide +kernel

private theorem good6 : ∀ i : Fin 97, 90 ≤ i.val → i.val < 97 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 97) : GoodDir i :=
  if h : i.val < 15 then good0 i (by omega) h else if h : i.val < 30 then good1 i (by omega) h else if h : i.val < 45 then good2 i (by omega) h else if h : i.val < 60 then good3 i (by omega) h else if h : i.val < 75 then good4 i (by omega) h else if h : i.val < 90 then good5 i (by omega) h else good6 i (by omega) (by omega)

private theorem good (i : Fin 97) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of two symmetric `4 × 4` matrices has border rank at least 17. -/
theorem borderRank_ge (F : Type) [Field F] :
    17 ≤ borderRank (structuredProduct (R := F) .symmetric .symmetric 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .symmetric .symmetric 4 4 4) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 97 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of two symmetric `4 × 4` matrices has tensor rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ tensorRank (structuredProduct (R := F) .symmetric .symmetric 4 4 4) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002926

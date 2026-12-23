import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of two diagonal-plus-skew `4 × 4` matrices has tensor rank at least 17. A Koszul flattening of degree 2 of a projection of the second mode to dimension 5 has a `97 × 97` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002884

open OpenTanuki

private def projectionTable : List ℤ := [1,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,1,1,1,1,0,1,0,-1,0,-1,0,0,1,0,0,1,-1,0,0,0,0,-1,1,-1,1,0,0,0,0,0,0,0]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .diagSkew 4 4)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[1,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[-1,0,-1,0,-1,-1,0,-1,0,0,0,0,0,0,0,0],[0,-1,0,0,-1,0,0,-1,0,0,0,0,0,0,0,0],[1,0,0,0,-1,1,-1,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0],[0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0],[0,1,-1,0,0,0,0,0,-1,-1,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,-1,0,0,0,0],[-1,0,0,0,0,0,0,0,-1,1,-1,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0],[1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,1],[-1,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,-1],[-1,0,0,-1,0,0,0,0,0,0,0,0,-1,0,0,-1],[0,0,0,0,0,0,0,0,0,0,0,0,-1,1,-1,0]],[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,-1,0,1,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,1,0,-1,1,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,1,0,1,0],[0,0,0,0,-1,0,0,-1,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,-1,1,0,0,-1,-1],[0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,1,0],[0,0,0,0,0,0,0,0,-1,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,1],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]

private def projected : Tensor (MatrixShape.dim .diagSkew 4 4) 5 (4 * 4) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (structuredProduct (R := ℤ) .diagSkew .diagSkew 4 4 4) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (structuredProduct (R := ℤ) .diagSkew .diagSkew 4 4 4) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(6,2),(10,3),(6,3),(12,3),(12,2),(12,1),(6,6),(10,7),(6,1),(10,2),(10,1),(3,3),(9,3),(18,3),(24,3),(6,7)],[(12,7),(12,6),(20,1),(5,1),(12,0),(24,1),(9,1),(18,2),(6,0),(6,5),(10,6),(10,0),(18,1),(3,1),(5,2),(5,3)],[(3,7),(9,7),(18,7),(24,7),(10,9),(12,10),(10,8),(24,11),(3,11),(9,11),(20,2),(18,0),(3,0),(20,3),(20,0),(24,0)],[(9,0),(5,0),(20,5),(24,5),(12,4),(9,5),(17,2),(17,3),(17,0),(12,8),(18,9),(3,9),(9,9),(3,10),(3,5),(10,4)],[(18,5),(3,6),(6,4),(5,6),(5,7),(5,10),(5,11),(10,12),(18,13),(18,8),(3,4),(18,4),(20,7),(20,4),(24,4),(9,4)],[(5,4),(20,8),(3,8),(9,8),(5,8),(5,14),(9,14),(5,15),(24,15),(17,6),(17,7),(17,4),(18,12),(20,12),(3,12),(17,11)],[(17,8)]]

private def colTable : List (List (ℕ × ℕ)) := [[(22,0),(14,0),(14,3),(14,2),(28,0),(13,0),(22,1),(14,1),(7,0),(26,0),(11,0),(11,3),(11,2),(26,3),(26,2),(14,6)],[(14,5),(28,1),(21,0),(13,1),(28,2),(25,0),(13,2),(22,2),(7,1),(14,4),(26,1),(11,1),(19,0),(7,2),(7,3),(13,3)],[(11,6),(11,5),(26,6),(26,5),(14,7),(14,8),(26,7),(26,8),(11,8),(11,7),(22,3),(19,1),(19,2),(28,3),(21,1),(25,1)],[(25,2),(21,2),(28,4),(28,5),(13,4),(13,5),(19,3),(25,3),(21,3),(28,7),(22,7),(7,7),(13,7),(7,5),(11,4),(26,4)],[(22,5),(7,4),(22,4),(7,6),(13,6),(7,8),(13,8),(14,9),(22,8),(19,5),(19,4),(22,6),(28,6),(21,4),(25,4),(25,5)],[(21,5),(28,8),(19,7),(25,7),(21,7),(7,9),(11,9),(13,9),(26,9),(19,6),(25,6),(21,6),(22,9),(28,9),(19,8),(25,8)],[(21,8)]]

private def rows (i : Fin 97) : Set.powersetCard (Fin 5) 2 × Fin (4 * 4) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 97) : Set.powersetCard (Fin 5) 3 × Fin (MatrixShape.dim .diagSkew 4 4) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 97) : ℤ := (NaturalFlattening.koszulDegreeSecond 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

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

/-- Over every field, the product of two diagonal-plus-skew `4 × 4` matrices has border rank at least 17. -/
theorem borderRank_ge (F : Type) [Field F] :
    17 ≤ borderRank (structuredProduct (R := F) .diagSkew .diagSkew 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 2) F (structuredProduct (R := ℤ) .diagSkew .diagSkew 4 4 4) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 97 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of two diagonal-plus-skew `4 × 4` matrices has tensor rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ tensorRank (structuredProduct (R := F) .diagSkew .diagSkew 4 4 4) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002884

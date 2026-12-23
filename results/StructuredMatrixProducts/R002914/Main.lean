import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has tensor rank at least 17. A Koszul flattening of degree 2 of a projection of the first mode to dimension 5 has a `97 × 97` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002914

open OpenTanuki

private def projectionTable : List ℤ := [0,0,0,0,0,0,1,1,0,1,-1,0,0,0,0,1,0,0,1,0,-1,0,0,1,-1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,-1,0,0]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .symmetric 4 4)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,-1,0,1],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,1,0,0,-1,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1]],[[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,-1,0,-1,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,1,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,-1,0,1,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1,0,0,-1,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]],[[-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,-1,0,0,1,0,0,0,0,0,0,0,0,1,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0],[-1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0],[-1,0,0,0,-1,0,0,0,1,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,-1,0,0,0,-1,0,0,0,1,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,1,0,0,0,1,0,0,0,-1,0,0,0,0,0],[0,0,0,1,0,0,0,1,0,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]

private def projected : Tensor 5 (MatrixShape.dim .diagSkew 4 4) (4 * 4) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .diagSkew 4 4 4) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .diagSkew 4 4 4) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(3,9),(5,9),(24,0),(24,1),(24,2),(24,3),(12,2),(20,2),(5,0),(10,0),(18,0),(10,1),(10,2),(18,2),(12,5),(5,1)],[(5,2),(12,7),(20,7),(24,8),(10,4),(24,4),(10,5),(18,5),(6,7),(10,8),(18,8),(24,5),(10,7),(18,7),(9,2),(3,7)],[(17,2),(12,8),(6,2),(5,3),(10,3),(12,0),(18,1),(24,6),(20,5),(20,8),(24,9),(6,5),(18,3),(20,0),(12,1),(10,6)],[(18,4),(9,5),(17,5),(5,7),(9,8),(17,8),(3,2),(9,0),(17,0),(9,3),(17,3),(3,8),(9,1),(3,5),(17,1),(3,0)],[(3,3),(3,1),(3,6),(9,4),(9,6),(5,5),(17,6),(5,4),(9,9),(5,8),(17,9),(5,6),(12,3),(6,0),(6,8),(10,9)],[(6,3),(6,1),(20,3),(18,9),(20,1),(18,6),(12,4),(12,6),(12,9),(6,9),(6,6),(6,4),(3,4),(17,4),(20,6),(20,4)],[(20,9)]]

private def colTable : List (List (ℕ × ℕ)) := [[(7,3),(7,11),(28,12),(28,13),(28,14),(28,15),(28,4),(28,0),(13,8),(14,12),(22,12),(14,4),(26,8),(26,0),(14,13),(13,9)],[(21,8),(13,10),(22,14),(28,2),(14,5),(28,5),(14,6),(26,1),(22,6),(14,2),(22,2),(28,6),(26,10),(26,2),(25,4),(11,2)],[(19,2),(13,14),(14,10),(13,11),(14,15),(14,0),(22,4),(26,9),(28,1),(21,14),(28,3),(22,10),(22,15),(22,0),(28,8),(14,1)],[(22,5),(13,6),(25,1),(21,6),(13,2),(21,2),(11,10),(11,0),(19,0),(13,0),(21,0),(7,2),(25,8),(11,1),(19,1),(11,8)],[(7,0),(19,8),(7,1),(25,9),(11,9),(13,1),(21,1),(21,9),(11,11),(13,3),(21,3),(21,11),(13,12),(14,8),(7,14),(14,3)],[(7,4),(7,12),(21,4),(22,3),(22,8),(22,1),(28,9),(14,9),(14,11),(7,7),(7,15),(7,13),(7,5),(19,9),(21,5),(22,9)],[(22,11)]]

private def rows (i : Fin 97) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .diagSkew 4 4) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 97) : Set.powersetCard (Fin 5) 3 × Fin (4 * 4) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 97) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,true,false,false,false,false,false,false,true,true]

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

/-- Over every field, the product of a symmetric `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has border rank at least 17. -/
theorem borderRank_ge (F : Type) [Field F] :
    17 ≤ borderRank (structuredProduct (R := F) .symmetric .diagSkew 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .symmetric .diagSkew 4 4 4) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 97 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has tensor rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ tensorRank (structuredProduct (R := F) .symmetric .diagSkew 4 4 4) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002914

import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of two symmetric `3 × 3` matrices has tensor rank at least 10. A Koszul flattening of degree 2 of a projection of the first mode to dimension 5 has a `55 × 55` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002742

open OpenTanuki

private def projectionTable : List ℤ := [0,-1,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,1,-1,-1,-1,-1,0,1,0,0,-1,0,1,-1]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .symmetric 3 3)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 6 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,-1,0,0,0,0,0],[-1,0,0,0,-1,0,0,0,0],[0,0,0,0,0,-1,-1,0,0],[0,-1,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,-1]],[[0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]],[[-1,0,0,-1,0,0,-1,0,0],[-1,-1,0,-1,-1,0,0,-1,0],[-1,0,-1,0,0,-1,1,0,-1],[0,-1,0,0,-1,0,0,0,0],[0,-1,-1,0,0,-1,0,1,0],[0,0,-1,0,0,0,0,0,1]],[[0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,1,-1,0],[-1,0,0,1,0,0,-1,0,-1],[0,0,0,0,0,0,0,1,0],[0,-1,0,0,1,0,0,-1,1],[0,0,-1,0,0,1,0,0,-1]]]

private def projected : Tensor 5 (MatrixShape.dim .symmetric 3 3) (3 * 3) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .symmetric 3 3 3) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .symmetric 3 3 3) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(24,0),(9,0),(17,0),(6,1),(5,3),(6,3),(6,4),(12,3),(10,4),(18,4),(3,5),(6,2),(6,0),(6,5),(5,1),(5,4)],[(12,1),(20,1),(5,2),(5,0),(12,0),(20,0),(12,2),(20,2),(5,5),(12,4),(20,3),(20,4),(12,5),(20,5),(9,2),(10,2)],[(24,2),(17,2),(18,2),(17,4),(9,5),(9,4),(24,4),(17,5),(10,5),(18,5),(3,2),(3,4),(18,1),(18,0),(18,3),(17,1)],[(24,1),(17,3),(24,3),(3,0),(3,1),(10,1),(10,0)]]

private def colTable : List (List (ℕ × ℕ)) := [[(25,3),(25,6),(25,0),(7,0),(7,4),(7,1),(14,1),(14,4),(14,7),(22,7),(19,2),(22,0),(14,0),(14,2),(7,3),(13,1)],[(14,3),(21,4),(21,0),(13,0),(13,3),(21,3),(28,3),(28,0),(21,5),(13,2),(28,4),(28,1),(28,5),(28,2),(13,6),(14,6)],[(28,6),(21,6),(22,6),(19,5),(25,5),(13,7),(28,7),(25,2),(26,5),(26,2),(11,8),(11,2),(19,0),(26,0),(26,1),(19,3)],[(26,3),(19,4),(25,1),(11,6),(19,6),(11,0),(26,6)]]

private def rows (i : Fin 55) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .symmetric 3 3) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 55) : Set.powersetCard (Fin 5) 3 × Fin (3 * 3) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 55) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,true,false,true,false,false,false,true]

private abbrev GoodDir (i : Fin 55) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 55, 0 ≤ i.val → i.val < 27 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 55, 27 ≤ i.val → i.val < 54 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 55, 54 ≤ i.val → i.val < 55 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 55) : GoodDir i :=
  if h : i.val < 27 then good0 i (by omega) h else if h : i.val < 54 then good1 i (by omega) h else good2 i (by omega) (by omega)

private theorem good (i : Fin 55) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of two symmetric `3 × 3` matrices has border rank at least 10. -/
theorem borderRank_ge (F : Type) [Field F] :
    10 ≤ borderRank (structuredProduct (R := F) .symmetric .symmetric 3 3 3) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .symmetric .symmetric 3 3 3) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 55 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of two symmetric `3 × 3` matrices has tensor rank at least 10. -/
theorem main (F : Type) [Field F] [CharZero F] :
    10 ≤ tensorRank (structuredProduct (R := F) .symmetric .symmetric 3 3 3) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002742

import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has tensor rank at least 17. A Koszul flattening of degree 1 of a projection of the second mode to dimension 5 has a `65 × 65` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002944

open OpenTanuki

private def projectionTable : List ℤ := [0,0,-1,0,-1,0,0,1,1,0,0,1,0,0,1,0,0,1,0,-1,0,0,0,0,1,0,0,0,0,0]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .skew 4 4)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 6 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],[-1,0,0,1,0,0,0,0,0,0,1,1,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]],[[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],[-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,1],[-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]],[[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],[0,0,0,0,-1,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0]],[[0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,-1],[0,0,0,0,-1,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,-1,0,-1,0,0,1],[0,0,0,0,0,0,0,0,-1,0,-1,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]]

private def projected : Tensor (MatrixShape.dim .symmetric 4 4) 5 (4 * 4) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (structuredProduct (R := ℤ) .symmetric .skew 4 4 4) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (structuredProduct (R := ℤ) .symmetric .skew 4 4 4) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(1,1),(1,5),(1,9),(1,13),(16,5),(16,9),(16,13),(2,4),(4,4),(8,4),(2,7),(4,7),(4,6),(8,7),(8,12),(2,6)],[(8,6),(1,8),(16,11),(1,11),(16,8),(16,12),(8,13),(16,14),(8,14),(1,2),(4,2),(1,6),(1,3),(4,3),(1,7),(4,11)],[(16,7),(4,8),(2,11),(8,11),(4,5),(4,10),(4,15),(4,1),(4,9),(1,10),(1,15),(2,1),(8,1),(16,4),(8,8),(2,12)],[(4,12),(8,5),(8,0),(1,14),(8,10),(2,9),(8,9),(2,13),(4,13),(16,10),(16,15),(2,2),(2,14),(4,14),(2,5),(2,10)],[(2,15)]]

private def colTable : List (List (ℕ × ℕ)) := [[(17,0),(17,1),(17,2),(17,3),(17,6),(17,8),(17,9),(18,4),(20,4),(24,4),(3,4),(5,4),(6,1),(12,1),(24,6),(6,6)],[(10,1),(9,7),(17,5),(3,7),(18,7),(24,8),(9,9),(24,3),(10,9),(9,0),(12,0),(9,1),(3,0),(6,0),(3,1),(5,2)],[(17,4),(20,5),(3,5),(9,5),(20,1),(6,2),(5,6),(20,0),(20,2),(3,2),(5,3),(18,0),(24,0),(18,5),(24,5),(18,6)],[(20,6),(9,6),(24,1),(9,3),(10,8),(3,8),(9,8),(3,9),(5,9),(18,2),(18,3),(10,0),(10,3),(12,3),(18,1),(10,2)],[(3,3)]]

private def rows (i : Fin 65) : Set.powersetCard (Fin 5) 1 × Fin (4 * 4) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 65) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .symmetric 4 4) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 65) : ℤ := (NaturalFlattening.koszulDegreeSecond 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 65) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 65, 0 ≤ i.val → i.val < 23 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 65, 23 ≤ i.val → i.val < 46 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 65, 46 ≤ i.val → i.val < 65 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 65) : GoodDir i :=
  if h : i.val < 23 then good0 i (by omega) h else if h : i.val < 46 then good1 i (by omega) h else good2 i (by omega) (by omega)

private theorem good (i : Fin 65) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of a symmetric `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has border rank at least 17. -/
theorem borderRank_ge (F : Type) [Field F] :
    17 ≤ borderRank (structuredProduct (R := F) .symmetric .skew 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 1) F (structuredProduct (R := ℤ) .symmetric .skew 4 4 4) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 65 ≤ (5 - 1).choose 1 * _ at h
  have hc : (5 - 1).choose 1 = 4 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a zero-diagonal skew-symmetric `4 × 4` matrix has tensor rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ tensorRank (structuredProduct (R := F) .symmetric .skew 4 4 4) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002944

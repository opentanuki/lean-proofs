import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `5 × 5` matrices has tensor rank at least 25. A Koszul flattening of degree 1 of a projection of the second mode to dimension 5 has a `97 × 97` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R003274

open OpenTanuki

private def projectionTable : List ℤ := [1,-1,0,-1,1,0,0,0,1,0,0,0,1,-1,-1,0,0,0,0,0,0,1,1,0,-1,1,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .skew 5 5)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[-1,0,1,0,0,0,-1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,1,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[1,-1,0,0,1,0,0,0,0,0,0,-1,1,0,1,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],[-1,1,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,1,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0],[-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0]],[[1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,1],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1]],[[0,0,0,0,0,1,-1,0,0,1,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,1,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,1,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,-1,1,0,0,-1],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0]]]

private def projected : Tensor (MatrixShape.dim .skew 5 5) 5 (5 * 5) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (structuredProduct (R := ℤ) .skew .skew 5 5 5) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (structuredProduct (R := ℤ) .skew .skew 5 5 5) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(8,3),(8,8),(4,11),(4,13),(2,13),(4,14),(4,1),(2,4),(2,11),(1,13),(2,14),(16,13),(16,14),(16,11),(8,4),(1,3)],[(4,6),(1,7),(4,8),(2,8),(4,9),(2,3),(16,3),(8,11),(4,12),(2,1),(8,1),(4,2),(16,1),(1,1),(4,16),(4,0)],[(4,23),(4,21),(4,10),(16,15),(16,5),(16,7),(1,15),(2,5),(8,5),(8,15),(4,7),(8,18),(4,20),(8,6),(8,7),(1,8)],[(8,9),(1,9),(2,2),(2,0),(8,2),(1,2),(8,12),(2,24),(2,21),(8,21),(2,23),(4,22),(1,24),(16,0),(1,0),(2,19)],[(2,16),(2,12),(2,6),(2,9),(16,8),(16,9),(16,2),(1,12),(1,18),(4,17),(1,17),(1,19),(16,19),(16,24),(2,10),(8,10)],[(16,21),(16,23),(16,10),(16,16),(16,12),(16,6),(2,20),(2,7),(2,17),(8,17),(1,5),(2,15),(8,20),(2,22),(8,22),(8,23)],[(8,0)]]

private def colTable : List (List (ℕ × ℕ)) := [[(12,0),(10,0),(5,1),(6,1),(6,4),(20,1),(12,1),(3,1),(6,7),(5,4),(18,1),(20,4),(17,1),(20,7),(9,1),(5,0)],[(12,4),(9,5),(6,0),(10,4),(20,0),(10,1),(24,1),(12,7),(5,8),(6,2),(12,2),(5,3),(20,2),(5,2),(5,7),(20,3)],[(12,8),(6,8),(20,8),(17,5),(18,5),(24,5),(17,9),(18,6),(24,6),(24,9),(5,6),(10,2),(6,9),(9,4),(9,6),(3,0)],[(24,0),(17,0),(3,3),(18,3),(9,3),(9,2),(9,8),(3,8),(10,8),(12,9),(6,6),(12,6),(17,3),(18,2),(3,2),(3,7)],[(10,7),(3,4),(6,5),(18,0),(24,4),(17,4),(24,2),(9,7),(5,5),(5,9),(3,5),(17,2),(17,7),(17,8),(18,8),(24,8)],[(20,9),(20,6),(18,7),(24,7),(18,4),(20,5),(3,6),(10,5),(3,9),(9,9),(17,6),(18,9),(10,9),(10,6),(12,3),(10,3)],[(24,3)]]

private def rows (i : Fin 97) : Set.powersetCard (Fin 5) 1 × Fin (5 * 5) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 97) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .skew 5 5) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 97) : ℤ := (NaturalFlattening.koszulDegreeSecond 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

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

/-- Over every field, the product of two zero-diagonal skew-symmetric `5 × 5` matrices has border rank at least 25. -/
theorem borderRank_ge (F : Type) [Field F] :
    25 ≤ borderRank (structuredProduct (R := F) .skew .skew 5 5 5) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 1) F (structuredProduct (R := ℤ) .skew .skew 5 5 5) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 97 ≤ (5 - 1).choose 1 * _ at h
  have hc : (5 - 1).choose 1 = 4 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `5 × 5` matrices has tensor rank at least 25. -/
theorem main (F : Type) [Field F] [CharZero F] :
    25 ≤ tensorRank (structuredProduct (R := F) .skew .skew 5 5 5) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003274

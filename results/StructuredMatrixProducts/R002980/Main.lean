import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has tensor rank at least 17. A Koszul flattening of degree 1 of a projection of the second mode to dimension 4 has a `49 × 49` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002980

open OpenTanuki

private def projectionTable : List ℤ := [-1,-1,-1,1,1,-1,0,0,1,0,0,0,1,0,-1,0,0,-1,0,0,-1,-1,-1,1,0,0,0,0,0,0,1,1,0,0,0,1,-1,-1,0,0]

private def projection : Matrix (Fin 4) (Fin (MatrixShape.dim .diagSkew 4 4)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[-1,-1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,-1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0]],[[1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,1,1,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,1,-1,0,0,0,0,0,0,0,0]],[[0,0,0,0,1,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,-1,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,1,1,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,-1,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]]]

private def projected : Tensor (MatrixShape.dim .upper 4 4) 4 (4 * 4) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .diagSkew 4 4 4) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .diagSkew 4 4 4) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(1,7),(8,7),(8,5),(1,6),(8,9),(1,9),(1,10),(8,10),(2,9),(2,10),(4,11),(1,8),(4,8),(2,8),(4,10),(8,8)],[(4,12),(1,13),(8,12),(2,13),(2,14),(2,12),(2,0),(4,1),(2,2),(8,0),(4,2),(4,0),(1,0),(4,3),(2,1),(2,3)],[(1,2),(8,2),(1,1),(1,3),(8,1),(8,3),(2,4),(4,5),(2,6),(8,4),(4,6),(4,4),(1,4),(4,7),(2,5),(1,5)],[(8,6)]]

private def colTable : List (List (ℕ × ℕ)) := [[(9,4),(9,5),(10,4),(3,5),(9,7),(9,8),(3,7),(10,7),(10,8),(3,8),(5,7),(5,8),(6,7),(6,8),(12,7),(12,8)],[(5,9),(9,9),(12,9),(10,9),(3,9),(6,9),(6,3),(6,1),(3,3),(12,3),(12,2),(6,2),(5,1),(12,1),(10,3),(6,0)],[(3,0),(10,0),(3,1),(5,0),(9,1),(9,0),(6,6),(6,4),(3,6),(12,6),(12,5),(6,5),(5,4),(12,4),(10,6),(3,4)],[(10,5)]]

private def rows (i : Fin 49) : Set.powersetCard (Fin 4) 1 × Fin (4 * 4) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 49) : Set.powersetCard (Fin 4) 2 × Fin (MatrixShape.dim .upper 4 4) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 49) : ℤ := (NaturalFlattening.koszulDegreeSecond 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,true,true]

private abbrev GoodDir (i : Fin 49) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 49, 0 ≤ i.val → i.val < 30 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 49, 30 ≤ i.val → i.val < 49 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 49) : GoodDir i :=
  if h : i.val < 30 then good0 i (by omega) h else good1 i (by omega) (by omega)

private theorem good (i : Fin 49) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has border rank at least 17. -/
theorem borderRank_ge (F : Type) [Field F] :
    17 ≤ borderRank (structuredProduct (R := F) .upper .diagSkew 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 1) F (structuredProduct (R := ℤ) .upper .diagSkew 4 4 4) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 49 ≤ (4 - 1).choose 1 * _ at h
  have hc : (4 - 1).choose 1 = 3 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a diagonal-plus-skew `4 × 4` matrix has tensor rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ tensorRank (structuredProduct (R := F) .upper .diagSkew 4 4 4) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002980

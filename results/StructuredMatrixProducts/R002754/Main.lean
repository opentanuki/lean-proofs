import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of a symmetric `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has tensor rank at least 9. A Koszul flattening of degree 1 of a projection of the second mode to dimension 3 has a `17 × 17` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002754

open OpenTanuki

private def projectionTable : List ℤ := [-1,0,-1,0,0,-1,1,1,1]

private def projection : Matrix (Fin 3) (Fin (MatrixShape.dim .skew 3 3)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 3 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0]],[[1,0,-1,0,-1,0,0,0,0],[0,0,-1,0,0,0,0,0,0],[-1,0,1,0,1,1,0,0,0]],[[0,1,0,0,0,0,0,-1,0],[0,1,0,0,0,0,0,0,0],[-1,-1,0,0,0,0,0,1,1]],[[0,0,0,1,0,-1,0,0,0],[0,0,0,0,0,-1,0,0,0],[0,0,0,-1,0,1,0,0,0]],[[0,0,0,0,1,0,1,0,-1],[0,0,0,0,1,0,0,0,-1],[0,0,0,-1,-1,0,-1,0,1]],[[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,-1,-1,0]]]

private def projected : Tensor (MatrixShape.dim .symmetric 3 3) 3 (3 * 3) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (structuredProduct (R := ℤ) .symmetric .skew 3 3 3) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (structuredProduct (R := ℤ) .symmetric .skew 3 3 3) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(4,0),(1,0),(4,2),(4,3),(1,5),(2,5),(2,3),(4,4),(1,4),(2,4),(1,2),(4,1),(1,1),(2,2),(2,1),(2,6)],[(2,7)]]

private def colTable : List (List (ℕ × ℕ)) := [[(5,1),(5,2),(6,1),(5,3),(3,3),(6,3),(6,4),(5,4),(3,4),(3,1),(5,0),(6,2),(3,2),(6,0),(3,0),(6,5)],[(3,5)]]

private def rows (i : Fin 17) : Set.powersetCard (Fin 3) 1 × Fin (3 * 3) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 17) : Set.powersetCard (Fin 3) 2 × Fin (MatrixShape.dim .symmetric 3 3) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 17) : ℤ := (NaturalFlattening.koszulDegreeSecond 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 17) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 17, 0 ≤ i.val → i.val < 17 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 17) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 17) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of a symmetric `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has border rank at least 9. -/
theorem borderRank_ge (F : Type) [Field F] :
    9 ≤ borderRank (structuredProduct (R := F) .symmetric .skew 3 3 3) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 1) F (structuredProduct (R := ℤ) .symmetric .skew 3 3 3) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 17 ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of a symmetric `3 × 3` matrix and a zero-diagonal skew-symmetric `3 × 3` matrix has tensor rank at least 9. -/
theorem main (F : Type) [Field F] [CharZero F] :
    9 ≤ tensorRank (structuredProduct (R := F) .symmetric .skew 3 3 3) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002754

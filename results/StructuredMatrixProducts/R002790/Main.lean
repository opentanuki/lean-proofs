import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a diagonal-plus-skew `3 × 3` matrix has tensor rank at least 10. A Koszul flattening of degree 1 of a projection of the second mode to dimension 4 has a `28 × 28` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002790

open OpenTanuki

private def projectionTable : List ℤ := [0,1,-1,0,0,0,-1,-1,0,0,-1,-1,0,1,1,0,-1,0,1,-1,0,0,0,0]

private def projection : Matrix (Fin 4) (Fin (MatrixShape.dim .diagSkew 3 3)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 6 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,1,-1,0,0,0,0,0,0],[-1,-1,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0],[1,-1,0,0,0,0,0,0,0]],[[-1,0,0,0,0,0,0,0,0],[1,0,-1,0,0,0,0,0,0],[-1,0,-1,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0]],[[1,0,0,0,0,0,0,0,0],[0,1,-1,0,0,0,0,0,0],[-1,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]],[[0,0,0,-1,0,0,0,0,0],[0,0,0,1,0,-1,0,0,0],[0,0,0,-1,0,-1,0,0,0],[0,0,0,1,0,0,0,0,0]],[[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,-1,0,0,0],[0,0,0,-1,1,0,0,0,0],[0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,-1],[0,0,0,0,0,0,-1,1,0],[0,0,0,0,0,0,0,0,0]]]

private def projected : Tensor (MatrixShape.dim .upper 3 3) 4 (3 * 3) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .diagSkew 3 3 3) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .diagSkew 3 3 3) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(2,5),(4,5),(4,6),(1,7),(2,6),(8,8),(8,7),(8,6),(8,0),(1,0),(8,1),(8,2),(1,1),(2,0),(2,1),(2,2)],[(1,2),(4,0),(4,1),(4,2),(8,3),(1,3),(8,4),(8,5),(2,3),(1,5),(4,3),(1,4)]]

private def colTable : List (List (ℕ × ℕ)) := [[(6,3),(6,4),(5,5),(3,5),(6,5),(10,5),(12,5),(9,5),(9,2),(9,1),(12,2),(10,2),(9,0),(10,1),(10,0),(3,0)],[(3,1),(5,1),(6,0),(5,0),(9,4),(9,3),(12,4),(10,4),(10,3),(3,3),(5,3),(3,4)]]

private def rows (i : Fin 28) : Set.powersetCard (Fin 4) 1 × Fin (3 * 3) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 28) : Set.powersetCard (Fin 4) 2 × Fin (MatrixShape.dim .upper 3 3) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 28) : ℤ := (NaturalFlattening.koszulDegreeSecond 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true]

private abbrev GoodDir (i : Fin 28) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 28, 0 ≤ i.val → i.val < 28 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 28) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 28) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `3 × 3` matrix and a diagonal-plus-skew `3 × 3` matrix has border rank at least 10. -/
theorem borderRank_ge (F : Type) [Field F] :
    10 ≤ borderRank (structuredProduct (R := F) .upper .diagSkew 3 3 3) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 1) F (structuredProduct (R := ℤ) .upper .diagSkew 3 3 3) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 28 ≤ (4 - 1).choose 1 * _ at h
  have hc : (4 - 1).choose 1 = 3 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a diagonal-plus-skew `3 × 3` matrix has tensor rank at least 10. -/
theorem main (F : Type) [Field F] [CharZero F] :
    10 ≤ tensorRank (structuredProduct (R := F) .upper .diagSkew 3 3 3) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002790

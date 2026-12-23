import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of an upper triangular `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank at least 5. A Koszul flattening of degree 1 of a projection of the second mode to dimension 4 has a `13 × 13` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002604

open OpenTanuki

private def projectionTable : List ℤ := [1,-1,0,0,0,0,0,-1,0,1,1,-1,0,-1,0,-1]

private def projection : Matrix (Fin 4) (Fin (MatrixShape.dim .dense 2 2)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 4 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[1,-1,0,0],[0,0,0,0],[0,1,0,0],[0,-1,0,0]],[[0,0,0,0],[0,-1,0,0],[1,-1,0,0],[0,-1,0,0]],[[0,0,0,0],[0,0,0,-1],[0,0,1,-1],[0,0,0,-1]]]

private def projected : Tensor (MatrixShape.dim .upper 2 2) 4 (2 * 2) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .dense 2 2 2) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .dense 2 2 2) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(4,0),(1,0),(1,2),(2,2),(8,2),(8,3),(2,1),(2,0),(4,1),(8,1),(8,0),(1,1),(1,3)]]

private def colTable : List (List (ℕ × ℕ)) := [[(5,0),(5,1),(5,2),(6,2),(12,2),(10,2),(6,0),(3,0),(6,1),(12,0),(12,1),(9,0),(3,2)]]

private def rows (i : Fin 13) : Set.powersetCard (Fin 4) 1 × Fin (2 * 2) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 13) : Set.powersetCard (Fin 4) 2 × Fin (MatrixShape.dim .upper 2 2) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 13) : ℤ := (NaturalFlattening.koszulDegreeSecond 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,false,false,false,false,false,true,true]

private abbrev GoodDir (i : Fin 13) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 13, 0 ≤ i.val → i.val < 13 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 13) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 13) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `2 × 2` matrix and a dense `2 × 2` matrix has border rank at least 5. -/
theorem borderRank_ge (F : Type) [Field F] :
    5 ≤ borderRank (structuredProduct (R := F) .upper .dense 2 2 2) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 1) F (structuredProduct (R := ℤ) .upper .dense 2 2 2) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 13 ≤ (4 - 1).choose 1 * _ at h
  have hc : (4 - 1).choose 1 = 3 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of an upper triangular `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank at least 5. -/
theorem main (F : Type) [Field F] [CharZero F] :
    5 ≤ tensorRank (structuredProduct (R := F) .upper .dense 2 2 2) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002604

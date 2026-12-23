import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a symmetric `4 × 4` matrix has tensor rank at least 17. A Koszul flattening of degree 1 of a projection of the second mode to dimension 4 has a `49 × 49` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R003010

open OpenTanuki

private def projectionTable : List ℤ := [1,-1,1,0,0,0,0,0,0,1,1,0,-1,1,1,0,0,0,-1,-1,0,0,0,-1,0,0,0,0,0,0,1,-1,0,1,0,-1,1,0,-1,0]

private def projection : Matrix (Fin 4) (Fin (MatrixShape.dim .symmetric 4 4)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[1,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,-1,1,0,0,0,0,0,0,0,0]],[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,-1,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,-1,-1,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,1,-1,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,-1,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,-1,-1,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,1,-1,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,-1],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,1,1,-1,0]]]

private def projected : Tensor (MatrixShape.dim .upper 4 4) 4 (4 * 4) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .symmetric 4 4 4) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .symmetric 4 4 4) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(8,5),(2,6),(2,5),(2,7),(8,7),(1,6),(8,10),(2,9),(8,11),(1,9),(8,8),(4,9),(2,11),(1,11),(2,8),(1,8)],[(4,11),(4,8),(1,13),(2,13),(8,12),(4,12),(1,14),(1,12),(4,0),(4,1),(4,3),(8,3),(4,2),(1,3),(2,3),(2,0)],[(1,1),(1,0),(8,0),(1,2),(2,1),(2,2),(8,2),(8,1),(4,4),(4,5),(4,7),(4,6),(2,4),(1,5),(1,4),(1,7)],[(8,4)]]

private def colTable : List (List (ℕ × ℕ)) := [[(10,4),(10,6),(10,5),(3,6),(9,6),(9,4),(10,8),(10,7),(9,8),(9,7),(12,8),(12,7),(3,8),(3,7),(6,8),(5,8)],[(6,7),(5,7),(9,9),(10,9),(12,9),(6,9),(3,9),(5,9),(5,1),(6,1),(6,2),(12,0),(12,1),(5,0),(6,0),(6,3)],[(3,1),(3,2),(9,2),(9,1),(10,2),(3,0),(10,0),(9,0),(5,4),(6,4),(6,5),(12,4),(6,6),(3,4),(5,6),(3,5)],[(9,5)]]

private def rows (i : Fin 49) : Set.powersetCard (Fin 4) 1 × Fin (4 * 4) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 49) : Set.powersetCard (Fin 4) 2 × Fin (MatrixShape.dim .upper 4 4) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 49) : ℤ := (NaturalFlattening.koszulDegreeSecond 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,true]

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

/-- Over every field, the product of an upper triangular `4 × 4` matrix and a symmetric `4 × 4` matrix has border rank at least 17. -/
theorem borderRank_ge (F : Type) [Field F] :
    17 ≤ borderRank (structuredProduct (R := F) .upper .symmetric 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 1) F (structuredProduct (R := ℤ) .upper .symmetric 4 4 4) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 49 ≤ (4 - 1).choose 1 * _ at h
  have hc : (4 - 1).choose 1 = 3 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a symmetric `4 × 4` matrix has tensor rank at least 17. -/
theorem main (F : Type) [Field F] [CharZero F] :
    17 ≤ tensorRank (structuredProduct (R := F) .upper .symmetric 4 4 4) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003010

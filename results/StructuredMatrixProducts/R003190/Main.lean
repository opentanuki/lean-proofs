import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of an upper triangular `5 × 5` matrix and a diagonal-plus-skew `5 × 5` matrix has tensor rank at least 25. The third flattening has a `25 × 25` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R003190

open OpenTanuki

private def rowTable : List ℕ := [20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

private def colTable : List (ℕ × ℕ) := [(14,4),(14,8),(14,11),(14,13),(14,14),(0,0),(0,1),(0,2),(0,3),(0,4),(5,1),(5,5),(5,6),(5,7),(5,8),(9,2),(9,6),(9,9),(9,10),(9,11),(12,3),(12,7),(12,10),(12,12),(12,13)]

private def rows (i : Fin 25) : Fin (5 * 5) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 25) : Fin (MatrixShape.dim .upper 5 5) × Fin (MatrixShape.dim .diagSkew 5 5) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 25) : ℤ := (NaturalFlattening.flatThird).toFun (structuredProduct (R := ℤ) .upper .diagSkew 5 5 5) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 25) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 25, 0 ≤ i.val → i.val < 25 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 25) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 25) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `5 × 5` matrix and a diagonal-plus-skew `5 × 5` matrix has border rank at least 25. -/
theorem borderRank_ge (F : Type) [Field F] :
    25 ≤ borderRank (structuredProduct (R := F) .upper .diagSkew 5 5 5) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatThird) F (structuredProduct (R := ℤ) .upper .diagSkew 5 5 5) rows cols unit good
  rw [structuredProduct_cast] at h
  simpa using h

/-- Over every field of characteristic zero, the product of an upper triangular `5 × 5` matrix and a diagonal-plus-skew `5 × 5` matrix has tensor rank at least 25. -/
theorem main (F : Type) [Field F] [CharZero F] :
    25 ≤ tensorRank (structuredProduct (R := F) .upper .diagSkew 5 5 5) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003190

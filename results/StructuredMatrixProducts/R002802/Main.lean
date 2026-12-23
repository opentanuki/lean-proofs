import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a lower triangular `3 × 3` matrix has tensor rank at least 9. The third flattening has a `9 × 9` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002802

open OpenTanuki

private def rowTable : List ℕ := [2,5,6,7,8,0,1,3,4]

private def colTable : List (ℕ × ℕ) := [(2,5),(4,5),(5,3),(5,4),(5,5),(0,0),(1,2),(3,1),(3,2)]

private def rows (i : Fin 9) : Fin (3 * 3) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 9) : Fin (MatrixShape.dim .upper 3 3) × Fin (MatrixShape.dim .lower 3 3) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 9) : ℤ := (NaturalFlattening.flatThird).toFun (structuredProduct (R := ℤ) .upper .lower 3 3 3) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 9) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 9, 0 ≤ i.val → i.val < 9 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 9) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 9) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `3 × 3` matrix and a lower triangular `3 × 3` matrix has border rank at least 9. -/
theorem borderRank_ge (F : Type) [Field F] :
    9 ≤ borderRank (structuredProduct (R := F) .upper .lower 3 3 3) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatThird) F (structuredProduct (R := ℤ) .upper .lower 3 3 3) rows cols unit good
  rw [structuredProduct_cast] at h
  simpa using h

/-- Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a lower triangular `3 × 3` matrix has tensor rank at least 9. -/
theorem main (F : Type) [Field F] [CharZero F] :
    9 ≤ tensorRank (structuredProduct (R := F) .upper .lower 3 3 3) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002802

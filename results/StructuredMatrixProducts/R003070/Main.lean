import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has tensor rank at least 15. The third flattening has a `15 × 15` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R003070

open OpenTanuki

private def rowTable : List ℕ := [6,7,2,3,9,11,1,13,14,8,4,12,5,10,15]

private def colTable : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(1,3),(2,0),(2,1),(3,0),(3,1),(4,0),(0,0),(1,1),(2,2)]

private def rows (i : Fin 15) : Fin (4 * 4) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 15) : Fin (MatrixShape.dim .skew 4 4) × Fin (MatrixShape.dim .skew 4 4) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 15) : ℤ := (NaturalFlattening.flatThird).toFun (structuredProduct (R := ℤ) .skew .skew 4 4 4) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 15) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 15, 0 ≤ i.val → i.val < 15 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 15) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 15) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has border rank at least 15. -/
theorem borderRank_ge (F : Type) [Field F] :
    15 ≤ borderRank (structuredProduct (R := F) .skew .skew 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatThird) F (structuredProduct (R := ℤ) .skew .skew 4 4 4) rows cols unit good
  rw [structuredProduct_cast] at h
  simpa using h

/-- Over the field with two elements, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has tensor rank at least 15. -/
theorem main :
    15 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .skew .skew 4 4 4) :=
  le_trans (by decide) ((borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003070

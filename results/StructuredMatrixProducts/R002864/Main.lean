import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has tensor rank 8. The third flattening has
an `8 × 8` minor with successive unit pivots, which bounds the border rank below over every field,
and an explicit decomposition of length 8 over the field with two elements bounds the tensor rank
above. -/

namespace StructuredMatrixProducts.R002864

open OpenTanuki

private def rowTable : List ℕ := [5,2,7,1,6,3,0,4]

private def colTable : List (ℕ × ℕ) := [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1),(1,1),(2,2)]

private def rows (i : Fin 8) : Fin (3 * 3) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 8) : Fin (MatrixShape.dim .skew 3 3) × Fin (MatrixShape.dim .skew 3 3) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 8) : ℤ := (NaturalFlattening.flatThird).toFun (structuredProduct (R := ℤ) .skew .skew 3 3 3) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 8) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 8, 0 ≤ i.val → i.val < 8 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 8) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 8) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has border rank at least 8. -/
theorem borderRank_ge (F : Type) [Field F] :
    8 ≤ borderRank (structuredProduct (R := F) .skew .skew 3 3 3) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatThird) F (structuredProduct (R := ℤ) .skew .skew 3 3 3) rows cols unit good
  rw [structuredProduct_cast] at h
  simpa using h

private def aTable : List (List ℕ) := [[1,1,0],[0,1,0],[1,0,0],[1,1,1],[1,1,1],[0,1,0],[1,1,0],[0,1,1]]

private def bTable : List (List ℕ) := [[1,1,0],[0,0,1],[0,1,1],[0,1,1],[1,1,0],[1,0,0],[1,1,1],[1,0,0]]

private def cTable : List (List ℕ) := [[0,0,1,1,1,1,0,0,1],[1,1,1,0,0,1,0,0,1],[1,0,0,0,0,1,0,0,1],[0,0,0,0,1,0,0,0,1],[0,0,0,1,1,0,0,0,1],[1,0,0,1,0,0,1,1,1],[1,0,1,0,1,1,0,0,0],[0,0,0,1,1,0,1,0,1]]

/-- A decomposition of length 8 over the field with two elements. -/
private def decomposition : Decomposition (structuredProduct (R := (ZMod 2)) .skew .skew 3 3 3) 8 where
  a t i := ((aTable.getD t.val []).getD i.val 0 : ZMod 2)
  b t j := ((bTable.getD t.val []).getD j.val 0 : ZMod 2)
  c t o := ((cTable.getD t.val []).getD o.val 0 : ZMod 2)
  coefficients := by decide +kernel

/-- Over the field with two elements, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has tensor rank at most 8. -/
theorem tensorRank_le_eight : tensorRank (structuredProduct (R := (ZMod 2)) .skew .skew 3 3 3) ≤ 8 :=
  OpenTanuki.tensorRank_le decomposition

/-- Over the field with two elements, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has tensor rank 8. -/
theorem main : tensorRank (structuredProduct (R := (ZMod 2)) .skew .skew 3 3 3) = 8 :=
  le_antisymm tensorRank_le_eight ((borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002864

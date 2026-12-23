import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank at least 4. The second flattening has a `4 × 4` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002568

open OpenTanuki

private def rowTable : List ℕ := [0,1,2,3]

private def colTable : List (ℕ × ℕ) := [(0,0),(1,0),(0,1),(1,1)]

private def rows (i : Fin 4) : Fin (MatrixShape.dim .dense 2 2) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 4) : Fin (2 * 2) × Fin (MatrixShape.dim .symmetric 2 2) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 4) : ℤ := (NaturalFlattening.flatSecond).toFun (structuredProduct (R := ℤ) .symmetric .dense 2 2 2) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true]

private abbrev GoodDir (i : Fin 4) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 4, 0 ≤ i.val → i.val < 4 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 4) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 4) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank at least 4. -/
theorem borderRank_ge (F : Type) [Field F] :
    4 ≤ borderRank (structuredProduct (R := F) .symmetric .dense 2 2 2) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatSecond) F (structuredProduct (R := ℤ) .symmetric .dense 2 2 2) rows cols unit good
  rw [structuredProduct_cast] at h
  simpa using h

/-- Over the field with two elements, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank at least 4. -/
theorem main :
    4 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .symmetric .dense 2 2 2) :=
  le_trans (by decide) ((borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002568

import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a lower triangular `4 × 4` matrix has tensor rank at least 16. The third flattening has a `16 × 16` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002992

open OpenTanuki

private def rowTable : List ℕ := [3,7,11,12,13,14,15,0,1,2,4,5,6,8,9,10]

private def colTable : List (ℕ × ℕ) := [(3,9),(6,9),(8,9),(9,6),(9,7),(9,8),(9,9),(0,0),(1,2),(2,5),(4,1),(4,2),(5,5),(7,3),(7,4),(7,5)]

private def rows (i : Fin 16) : Fin (4 * 4) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 16) : Fin (MatrixShape.dim .upper 4 4) × Fin (MatrixShape.dim .lower 4 4) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 16) : ℤ := (NaturalFlattening.flatThird).toFun (structuredProduct (R := ℤ) .upper .lower 4 4 4) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 16) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 16, 0 ≤ i.val → i.val < 16 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 16) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 16) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `4 × 4` matrix and a lower triangular `4 × 4` matrix has border rank at least 16. -/
theorem borderRank_ge (F : Type) [Field F] :
    16 ≤ borderRank (structuredProduct (R := F) .upper .lower 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatThird) F (structuredProduct (R := ℤ) .upper .lower 4 4 4) rows cols unit good
  rw [structuredProduct_cast] at h
  simpa using h

/-- Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a lower triangular `4 × 4` matrix has tensor rank at least 16. -/
theorem main (F : Type) [Field F] [CharZero F] :
    16 ≤ tensorRank (structuredProduct (R := F) .upper .lower 4 4 4) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002992

import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has tensor rank 1. The first flattening has a `1 × 1` minor with successive unit pivots, which bounds the border rank below over every field, and the tensor rank is at most the product of the dimensions of the two inputs. -/

namespace StructuredMatrixProducts.R002676

open OpenTanuki

private def rowTable : List ℕ := [0]

private def colTable : List (ℕ × ℕ) := [(0,0)]

private def rows (i : Fin 1) : Fin (MatrixShape.dim .skew 2 2) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 1) : Fin (MatrixShape.dim .skew 2 2) × Fin (2 * 2) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 1) : ℤ := (NaturalFlattening.flatFirst).toFun (structuredProduct (R := ℤ) .skew .skew 2 2 2) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true]

private abbrev GoodDir (i : Fin 1) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 1, 0 ≤ i.val → i.val < 1 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 1) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 1) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has border rank at least 1. -/
theorem borderRank_ge (F : Type) [Field F] :
    1 ≤ borderRank (structuredProduct (R := F) .skew .skew 2 2 2) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatFirst) F (structuredProduct (R := ℤ) .skew .skew 2 2 2) rows cols unit good
  rw [structuredProduct_cast] at h
  simpa using h

/-- Over every field, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has tensor rank at most 1, the product of the dimensions
of the two inputs. -/
theorem tensorRank_le (F : Type) [Field F] : tensorRank (structuredProduct (R := F) .skew .skew 2 2 2) ≤ 1 :=
  (tensorRank_le_mul_left _).trans (by decide)

/-- Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `2 × 2` matrices has tensor rank 1. -/
theorem main (F : Type) [Field F] [CharZero F] :
    tensorRank (structuredProduct (R := F) .skew .skew 2 2 2) = 1 :=
  le_antisymm (tensorRank_le F) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002676

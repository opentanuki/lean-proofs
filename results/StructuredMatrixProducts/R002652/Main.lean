import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of an upper triangular `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has tensor rank 3. The first flattening has a `3 × 3` minor with successive unit pivots, which bounds the border rank below over every field, and the tensor rank is at most the product of the dimensions of the two inputs. -/

namespace StructuredMatrixProducts.R002652

open OpenTanuki

private def rowTable : List ℕ := [0,1,2]

private def colTable : List (ℕ × ℕ) := [(0,1),(0,0),(0,2)]

private def rows (i : Fin 3) : Fin (MatrixShape.dim .upper 2 2) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 3) : Fin (MatrixShape.dim .skew 2 2) × Fin (2 * 2) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 3) : ℤ := (NaturalFlattening.flatFirst).toFun (structuredProduct (R := ℤ) .upper .skew 2 2 2) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true]

private abbrev GoodDir (i : Fin 3) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 3, 0 ≤ i.val → i.val < 3 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 3) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 3) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has border rank at least 3. -/
theorem borderRank_ge (F : Type) [Field F] :
    3 ≤ borderRank (structuredProduct (R := F) .upper .skew 2 2 2) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatFirst) F (structuredProduct (R := ℤ) .upper .skew 2 2 2) rows cols unit good
  rw [structuredProduct_cast] at h
  simpa using h

/-- Over every field, the product of an upper triangular `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has tensor rank at most 3, the product of the dimensions
of the two inputs. -/
theorem tensorRank_le (F : Type) [Field F] : tensorRank (structuredProduct (R := F) .upper .skew 2 2 2) ≤ 3 :=
  (tensorRank_le_mul_left _).trans (by decide)

/-- Over every field of characteristic zero, the product of an upper triangular `2 × 2` matrix and a zero-diagonal skew-symmetric `2 × 2` matrix has tensor rank 3. -/
theorem main (F : Type) [Field F] [CharZero F] :
    tensorRank (structuredProduct (R := F) .upper .skew 2 2 2) = 3 :=
  le_antisymm (tensorRank_le F) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002652

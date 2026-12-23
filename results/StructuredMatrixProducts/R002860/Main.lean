import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has tensor rank 9. The third flattening is a `9 × 9` integer matrix of determinant 2, certified by its adjugate, which bounds the border rank below over every field in which `2 ≠ 0`, and the tensor rank is at most the product of the dimensions of the two inputs. -/

namespace StructuredMatrixProducts.R002860

open OpenTanuki

private def rows (i : Fin 9) : Fin (3 * 3) := finMod (by decide) i.val

private def cols (i : Fin 9) : Fin (MatrixShape.dim .skew 3 3) × Fin (MatrixShape.dim .skew 3 3) :=
  (finMod (by decide) (i.val / 3), finMod (by decide) (i.val % 3))

private def adjugateTable : List (List ℤ) := [[-1,0,0,0,-1,0,0,0,1],[0,0,0,0,0,-2,0,0,0],[0,0,2,0,0,0,0,0,0],[0,0,0,0,0,0,0,-2,0],[-1,0,0,0,1,0,0,0,-1],[0,-2,0,0,0,0,0,0,0],[0,0,0,0,0,0,2,0,0],[0,0,0,-2,0,0,0,0,0],[1,0,0,0,-1,0,0,0,-1]]

private def adjugate : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j => (adjugateTable.getD i.val []).getD j.val 0

private theorem certificate :
    ((NaturalFlattening.flatThird.{0}).intMatrix (structuredProduct (R := ℤ) .skew .skew 3 3 3)).submatrix rows cols * adjugate =
      (2 : ℤ) • 1 := by
  have key : ∀ w : Fin 9 × Fin 9, (((NaturalFlattening.flatThird.{0}).toFun (structuredProduct (R := ℤ) .skew .skew 3 3 3)).submatrix rows cols *
      adjugate) w.1 w.2 = ((2 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ)) w.1 w.2 := by
    decide +kernel
  rw [NaturalFlattening.intMatrix_eq]
  funext i j
  exact key (i, j)

/-- Over every field in which `2 ≠ 0`, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has border rank at least 9. -/
theorem borderRank_ge (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : 9 ≤ borderRank (structuredProduct (R := F) .skew .skew 3 3 3) := by
  have h := (NaturalFlattening.flatThird.{0}).le_borderRank_of_int_mul_eq_smul_one
    (F := F) (structuredProduct (R := ℤ) .skew .skew 3 3 3) rows cols adjugate certificate (by push_cast; exact h2)
  rw [structuredProduct_cast] at h
  simpa using h

/-- Over every field, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has tensor rank at most 9, the product of the dimensions of the
two inputs. -/
theorem tensorRank_le (F : Type) [Field F] : tensorRank (structuredProduct (R := F) .skew .skew 3 3 3) ≤ 9 :=
  (tensorRank_le_mul_left _).trans (by decide)

/-- Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `3 × 3` matrices has tensor rank 9. -/
theorem main (F : Type) [Field F] [CharZero F] :
    tensorRank (structuredProduct (R := F) .skew .skew 3 3 3) = 9 :=
  le_antisymm (tensorRank_le F) ((borderRank_ge F two_ne_zero).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002860

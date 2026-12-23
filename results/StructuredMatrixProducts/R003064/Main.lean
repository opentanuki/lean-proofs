import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has tensor rank at least 16. The third flattening has a `16 × 16` integer minor of determinant -2, certified by its adjugate, which bounds the border rank below over every field in which `2 ≠ 0`. -/

namespace StructuredMatrixProducts.R003064

open OpenTanuki

private def rows (i : Fin 16) : Fin (4 * 4) := finMod (by decide) i.val

private def colTable : List (ℕ × ℕ) := [(0,2),(0,3),(1,0),(1,3),(1,5),(2,0),(2,1),(2,2),(3,3),(3,4),(4,0),(4,2),(4,4),(4,5),(5,2),(5,5)]

private def cols (i : Fin 16) : Fin (MatrixShape.dim .skew 4 4) × Fin (MatrixShape.dim .skew 4 4) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private def adjugateTable : List (List ℤ) := [[0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0],[0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0],[0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-2,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0],[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,-1],[0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0],[0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,1],[0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0],[-1,0,0,0,0,-1,0,0,0,0,1,0,0,0,0,1]]

private def adjugate : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j => (adjugateTable.getD i.val []).getD j.val 0

private theorem certificate :
    ((NaturalFlattening.flatThird.{0}).intMatrix (structuredProduct (R := ℤ) .skew .skew 4 4 4)).submatrix rows cols * adjugate =
      (-2 : ℤ) • 1 := by
  have key : ∀ w : Fin 16 × Fin 16, (((NaturalFlattening.flatThird.{0}).toFun (structuredProduct (R := ℤ) .skew .skew 4 4 4)).submatrix rows cols *
      adjugate) w.1 w.2 = ((-2 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)) w.1 w.2 := by
    decide +kernel
  rw [NaturalFlattening.intMatrix_eq]
  funext i j
  exact key (i, j)

/-- Over every field in which `2 ≠ 0`, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has border rank at least 16. -/
theorem borderRank_ge (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : 16 ≤ borderRank (structuredProduct (R := F) .skew .skew 4 4 4) := by
  have h := (NaturalFlattening.flatThird.{0}).le_borderRank_of_int_mul_eq_smul_one
    (F := F) (structuredProduct (R := ℤ) .skew .skew 4 4 4) rows cols adjugate certificate (by push_cast; simpa using h2)
  rw [structuredProduct_cast] at h
  simpa using h

/-- Over every field of characteristic zero, the product of two zero-diagonal skew-symmetric `4 × 4` matrices has tensor rank at least 16. -/
theorem main (F : Type) [Field F] [CharZero F] :
    16 ≤ tensorRank (structuredProduct (R := F) .skew .skew 4 4 4) :=
  (borderRank_ge F two_ne_zero).trans (borderRank_le_tensorRank _)

end StructuredMatrixProducts.R003064

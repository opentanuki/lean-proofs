import StructuredMatrixProducts.R002582.Main

/-! Over every field of characteristic zero, the product of two symmetric `2 × 2` matrices has tensor rank 5. The Koszul certificate of `StructuredMatrixProducts.R002582` bounds the border
rank below by 5 over every field, and five products, `(s₁₁ + s₁₂)(s'₁₁ + s'₁₂)`,
`(s₁₂ + s₂₂)(s'₁₂ + s'₂₂)`, `(s₁₁ - s₁₂)(s'₁₁ - s'₁₂)`, `(s₁₂ - s₂₂)(s'₁₂ - s'₂₂)`, and
`s₁₂ (s'₁₁ - s'₂₂)`, compute twice the product, which bounds the tensor rank above by 5 whenever
`2 ≠ 0`. -/

namespace StructuredMatrixProducts.R002578

open OpenTanuki

private def aTable : List (List ℤ) := [[1,1,0],[0,1,1],[1,-1,0],[0,1,-1],[0,1,0]]

private def bTable : List (List ℤ) := [[1,1,0],[0,1,1],[1,-1,0],[0,1,-1],[1,0,-1]]

private def cTable : List (List ℤ) := [[1,1,0,0],[0,0,1,1],[1,-1,0,0],[0,0,-1,1],[0,-2,2,0]]

/-- A decomposition of length 5 of twice the tensor, with integer factors. -/
private def decomposition :
    Decomposition (fun i j o => 2 * structuredProduct (R := ℤ) .symmetric .symmetric 2 2 2 i j o) 5 where
  a t i := (aTable.getD t.val []).getD i.val 0
  b t j := (bTable.getD t.val []).getD j.val 0
  c t o := (cTable.getD t.val []).getD o.val 0
  coefficients := by decide +kernel

/-- Over every field in which `2 ≠ 0`, the product of two symmetric `2 × 2` matrices has tensor rank at most 5. -/
theorem tensorRank_le (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    tensorRank (structuredProduct (R := F) .symmetric .symmetric 2 2 2) ≤ 5 := by
  have d := decomposition.map (Int.castRingHom F)
  have hT : structuredProduct (R := F) .symmetric .symmetric 2 2 2 = (2 : F)⁻¹ •
      (fun i j o => (Int.castRingHom F) (2 * structuredProduct (R := ℤ) .symmetric .symmetric 2 2 2 i j o)) := by
    rw [← structuredProduct_cast]
    funext i j o
    simp [h2]
  rw [hT]
  exact (tensorRank_smul_le _ _).trans (OpenTanuki.tensorRank_le d)

/-- Over every field of characteristic zero, the product of two symmetric `2 × 2` matrices has tensor rank 5. -/
theorem main (F : Type) [Field F] [CharZero F] :
    tensorRank (structuredProduct (R := F) .symmetric .symmetric 2 2 2) = 5 :=
  le_antisymm (tensorRank_le F two_ne_zero)
    ((StructuredMatrixProducts.R002582.borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002578

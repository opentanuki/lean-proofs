import MatrixAlgebras.R017773.CharZero
import MatrixAlgebras.R003471.Main

/-! Field comparison and the existing OpenTanuki integral upper bound.
No unproved lower bound enters the field comparison. -/

namespace MatrixAlgebras.R017773
open OpenTanuki

theorem rational_le_23 :
    tensorRank (Tensor.matMul (R := ℚ) 3 3 3) ≤ 23 :=
  MatrixAlgebras.R003471.main ℚ

/-- The two extreme ranks bound matrix multiplication over every field
of characteristic zero. -/
theorem sandwich (K : Type*) [Field K] [CharZero K] :
    tensorRank (Tensor.matMul (R := ℂ) 3 3 3) ≤ tensorRank (Tensor.matMul (R := K) 3 3 3) ∧
    tensorRank (Tensor.matMul (R := K) 3 3 3) ≤ tensorRank (Tensor.matMul (R := ℚ) 3 3 3) ∧
    tensorRank (Tensor.matMul (R := ℚ) 3 3 3) ≤ 23 :=
  ⟨complex_le_charZero K, matMul_map_le (Rat.castHom K) 3 3 3, rational_le_23⟩

theorem exact_of_23 (lower : 23 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3))
    (K : Type*) [Field K] [CharZero K] :
    tensorRank (Tensor.matMul (R := K) 3 3 3) = 23 :=
  le_antisymm (MatrixAlgebras.R003471.main K) (lower.trans (complex_le_charZero K))

theorem exact_of_rational (lower : 22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3))
    (scheme : Decomposition (Tensor.matMul (R := ℚ) 3 3 3) 22)
    (K : Type*) [Field K] [CharZero K] :
    tensorRank (Tensor.matMul (R := K) 3 3 3) = 22 :=
  le_antisymm ((sandwich K).2.1.trans (tensorRank_le scheme)) (lower.trans (complex_le_charZero K))

end MatrixAlgebras.R017773

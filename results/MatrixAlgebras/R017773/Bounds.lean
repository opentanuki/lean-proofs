import MatrixAlgebras.R017773.AllFields
import MatrixAlgebras.R017773.Twenty
import MatrixAlgebras.R017773.TwentyOne

/-! Unconditional local bounds with explicit coefficient fields. -/
namespace MatrixAlgebras.R017773
open OpenTanuki

theorem verified_bounds (K : Type*) [Field K] [CharZero K] :
    21 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) ∧
    tensorRank (Tensor.matMul (R := ℂ) 3 3 3) ≤ tensorRank (Tensor.matMul (R := K) 3 3 3) ∧
    tensorRank (Tensor.matMul (R := K) 3 3 3) ≤ tensorRank (Tensor.matMul (R := ℚ) 3 3 3) ∧
    tensorRank (Tensor.matMul (R := ℚ) 3 3 3) ≤ 23 :=
  ⟨TwentyOne.complex, sandwich K⟩

theorem charZero_lower_bound_twenty_one (K : Type*) [Field K] [CharZero K] :
    21 ≤ tensorRank (Tensor.matMul (R := K) 3 3 3) :=
  TwentyOne.complex.trans (complex_le_charZero K)

theorem complex_lower_bound_twenty :
    20 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) :=
  Twenty.charZero ℂ

end MatrixAlgebras.R017773

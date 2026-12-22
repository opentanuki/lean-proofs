import OpenTanuki.Standard.Blaeser

/-! Bläser's lower bound: the multiplication of two `n × n` matrices has tensor rank at least
`5n²/2 − 3n` over every field. -/

namespace MatrixAlgebras.BlaeserSquare

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨n, n, n⟩` has rank at least
`5n²/2 − 3n`. -/
theorem main (F : Type*) [Field F] (n : ℕ) :
    (5 / 2 : ℚ) * n ^ 2 - 3 * n ≤ tensorRank (Tensor.matMul n n n : Tensor _ _ _ F) := by
  have h : ((5 * n ^ 2 : ℕ) : ℚ) ≤
      ((2 * tensorRank (Tensor.matMul n n n : Tensor _ _ _ F) + 6 * n : ℕ) : ℚ) :=
    Nat.cast_le.mpr (tensorRank_matMul_blaeser_square F n)
  push_cast at h
  linarith

end MatrixAlgebras.BlaeserSquare

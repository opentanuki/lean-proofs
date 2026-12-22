import OpenTanuki.Standard.TwoByTwo

/-! The product of a `2 × 2` matrix and a `2 × p` matrix has tensor rank `⌈7p/2⌉` over every
field. -/

namespace MatrixAlgebras.RankTwoTwoP

open OpenTanuki

/-- Over every field, the matrix multiplication tensor `⟨2, 2, p⟩` has rank `⌈7p/2⌉`, written
as `(7p + 1) / 2` with division of natural numbers. -/
theorem main (F : Type*) [Field F] (p : ℕ) :
    tensorRank (Tensor.matMul 2 2 p : Tensor _ _ _ F) = (7 * p + 1) / 2 :=
  tensorRank_matMul_two_two p

end MatrixAlgebras.RankTwoTwoP

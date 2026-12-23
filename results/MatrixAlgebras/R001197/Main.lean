import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 3` matrix by
a `3 × 16` matrix with at most `160` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001197

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 3, 16⟩` is at most `160`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 3 16 : Tensor _ _ _ F).bilinearPolynomial ≤ 160 :=
  totalComplexity_matMul_le F 2 3 16 160 (by norm_num) (by norm_num)

end MatrixAlgebras.R001197

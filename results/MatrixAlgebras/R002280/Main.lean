import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 8` matrix by
a `8 × 8` matrix with at most `360` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002280

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 8, 8⟩` is at most `360`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 8 8 : Tensor _ _ _ F).bilinearPolynomial ≤ 360 :=
  totalComplexity_matMul_le F 3 8 8 360 (by norm_num) (by norm_num)

end MatrixAlgebras.R002280

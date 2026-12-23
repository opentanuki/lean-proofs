import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `4 × 4` matrix by
a `4 × 5` matrix with at most `140` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R002298

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨4, 4, 5⟩` is at most `140`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 4 4 5 : Tensor _ _ _ F).bilinearPolynomial ≤ 140 :=
  totalComplexity_matMul_le F 4 4 5 140 (by norm_num) (by norm_num)

end MatrixAlgebras.R002298

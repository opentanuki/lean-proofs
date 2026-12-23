import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 3` matrix by
a `3 × 99` matrix with at most `990` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001387

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 3, 99⟩` is at most `990`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 3 99 : Tensor _ _ _ F).bilinearPolynomial ≤ 990 :=
  totalComplexity_matMul_le F 2 3 99 990 (by norm_num) (by norm_num)

end MatrixAlgebras.R001387

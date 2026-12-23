import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 12` matrix by
a `12 × 12` matrix with at most `828` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001927

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 12, 12⟩` is at most `828`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 12 12 : Tensor _ _ _ F).bilinearPolynomial ≤ 828 :=
  totalComplexity_matMul_le F 3 12 12 828 (by norm_num) (by norm_num)

end MatrixAlgebras.R001927

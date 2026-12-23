import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `3 × 11` matrix by
a `11 × 11` matrix with at most `693` additions, subtractions, products, and scalar multiplications.
-/

namespace MatrixAlgebras.R001918

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨3, 11, 11⟩` is at most `693`.
-/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 3 11 11 : Tensor _ _ _ F).bilinearPolynomial ≤ 693 :=
  totalComplexity_matMul_le F 3 11 11 693 (by norm_num) (by norm_num)

end MatrixAlgebras.R001918

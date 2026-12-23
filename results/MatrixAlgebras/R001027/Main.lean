import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field of characteristic zero, a straight-line program multiplies a `2 × 22` matrix by
a `22 × 22` matrix with at most `1892` additions, subtractions, products, and scalar
multiplications. -/

namespace MatrixAlgebras.R001027

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the total complexity of `⟨2, 22, 22⟩` is at most
`1892`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    totalComplexity (Tensor.matMul 2 22 22 : Tensor _ _ _ F).bilinearPolynomial ≤ 1892 :=
  totalComplexity_matMul_le F 2 22 22 1892 (by norm_num) (by norm_num)

end MatrixAlgebras.R001027

import OpenTanuki.Catalogue.ProgramBuilder

/-! Over every field, a straight-line program multiplies a `9 × 9` matrix by a `9 × 9` matrix with
at most `1377` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R004018

open OpenTanuki StraightLine

/-- Over every field, the total complexity of `⟨9, 9, 9⟩` is at most `1377`. -/
theorem main (F : Type*) [Field F] :
    totalComplexity (Tensor.matMul 9 9 9 : Tensor _ _ _ F).bilinearPolynomial ≤ 1377 :=
  totalComplexity_matMul_le F 9 9 9 1377 (by norm_num) (by norm_num)

end MatrixAlgebras.R004018

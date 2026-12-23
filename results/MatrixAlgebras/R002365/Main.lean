import OpenTanuki.Catalogue.ProgramBuilder
import Mathlib.Data.ZMod.Basic

/-! Over the field with three elements, a straight-line program multiplies a `4 × 5` matrix by a `5
× 5` matrix with at most `180` additions, subtractions, products, and scalar multiplications. -/

namespace MatrixAlgebras.R002365

open OpenTanuki StraightLine

/-- Over the field with three elements, the total complexity of `⟨4, 5, 5⟩` is at most `180`. -/
theorem main :
    totalComplexity (Tensor.matMul 4 5 5 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial ≤ 180 :=
  totalComplexity_matMul_le (ZMod 3) 4 5 5 180 (by norm_num) (by norm_num)

end MatrixAlgebras.R002365

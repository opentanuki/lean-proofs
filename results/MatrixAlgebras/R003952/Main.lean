import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program with divisions multiplies a `4 × 4`
matrix by a `4 × 4` matrix with at most `46` products and divisions. Waksman's commutative algorithm
uses `46` products and no divisions. -/

namespace MatrixAlgebras.R003952

open OpenTanuki StraightLine

/-- Over the field with three elements, the number of products and divisions needed to compute `⟨4,
4, 4⟩` as rational functions is at most `46`. -/
theorem main :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (4 * 4 + 4 * 4)) (ZMod 3))
          (Division.RatFun (4 * 4 + 4 * 4) (ZMod 3))
        ((Tensor.matMul 4 4 4 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial k)) ≤ 46 :=
  divisionComplexity_matMul_waksman_le (ZMod 3) (by decide : (2 : ZMod 3) ≠ 0) 4 4 4 46
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003952

import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program with divisions multiplies a `8 × 8`
matrix by a `8 × 8` matrix with at most `316` products and divisions. Waksman's commutative
algorithm uses `316` products and no divisions. -/

namespace MatrixAlgebras.R004012

open OpenTanuki StraightLine

/-- Over the field with three elements, the number of products and divisions needed to compute `⟨8,
8, 8⟩` as rational functions is at most `316`. -/
theorem main :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (8 * 8 + 8 * 8)) (ZMod 3))
          (Division.RatFun (8 * 8 + 8 * 8) (ZMod 3))
        ((Tensor.matMul 8 8 8 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial k)) ≤ 316 :=
  divisionComplexity_matMul_waksman_le (ZMod 3) (by decide : (2 : ZMod 3) ≠ 0) 8 8 8 316
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R004012

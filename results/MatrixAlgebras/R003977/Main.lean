import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Algebra.Field.ZMod

/-! Over the field with three elements, a straight-line program with divisions multiplies a `6 × 6`
matrix by a `6 × 6` matrix with at most `141` products and divisions. Waksman's commutative
algorithm uses `141` products and no divisions. -/

namespace MatrixAlgebras.R003977

open OpenTanuki StraightLine

/-- Over the field with three elements, the number of products and divisions needed to compute `⟨6,
6, 6⟩` as rational functions is at most `141`. -/
theorem main :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (6 * 6 + 6 * 6)) (ZMod 3))
          (Division.RatFun (6 * 6 + 6 * 6) (ZMod 3))
        ((Tensor.matMul 6 6 6 : Tensor _ _ _ (ZMod 3)).bilinearPolynomial k)) ≤ 141 :=
  divisionComplexity_matMul_waksman_le (ZMod 3) (by decide : (2 : ZMod 3) ≠ 0) 6 6 6 141
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003977

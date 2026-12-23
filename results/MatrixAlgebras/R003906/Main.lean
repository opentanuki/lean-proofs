import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Algebra.CharP.Basic

/-! Over every field of characteristic other than two, a straight-line program with divisions
multiplies a `14 × 14` matrix by a `14 × 14` matrix with at most `1561` products and divisions.
Waksman's commutative algorithm uses `1561` products and no divisions. -/

namespace MatrixAlgebras.R003906

open OpenTanuki StraightLine

/-- Over every field of characteristic other than two, the number of products and divisions needed
to compute `⟨14, 14, 14⟩` as rational functions is at most `1561`. -/
theorem main (F : Type*) [Field F] (hF : ringChar F ≠ 2) :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (14 * 14 + 14 * 14)) F)
          (Division.RatFun (14 * 14 + 14 * 14) F)
        ((Tensor.matMul 14 14 14 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 1561 :=
  divisionComplexity_matMul_waksman_le F (Ring.two_ne_zero hF) 14 14 14 1561
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003906

import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Algebra.CharP.Basic

/-! Over every field of characteristic other than two, a straight-line program with divisions
multiplies a `16 × 16` matrix by a `16 × 16` matrix with at most `2296` products and divisions.
Waksman's commutative algorithm uses `2296` products and no divisions. -/

namespace MatrixAlgebras.R003936

open OpenTanuki StraightLine

/-- Over every field of characteristic other than two, the number of products and divisions needed
to compute `⟨16, 16, 16⟩` as rational functions is at most `2296`. -/
theorem main (F : Type*) [Field F] (hF : ringChar F ≠ 2) :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (16 * 16 + 16 * 16)) F)
          (Division.RatFun (16 * 16 + 16 * 16) F)
        ((Tensor.matMul 16 16 16 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 2296 :=
  divisionComplexity_matMul_waksman_le F (Ring.two_ne_zero hF) 16 16 16 2296
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003936

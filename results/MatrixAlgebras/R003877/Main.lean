import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Algebra.CharP.Basic

/-! Over every field of characteristic other than two, a straight-line program with divisions
multiplies a `12 × 12` matrix by a `12 × 12` matrix with at most `1002` products and divisions.
Waksman's commutative algorithm uses `1002` products and no divisions. -/

namespace MatrixAlgebras.R003877

open OpenTanuki StraightLine

/-- Over every field of characteristic other than two, the number of products and divisions needed
to compute `⟨12, 12, 12⟩` as rational functions is at most `1002`. -/
theorem main (F : Type*) [Field F] (hF : ringChar F ≠ 2) :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (12 * 12 + 12 * 12)) F)
          (Division.RatFun (12 * 12 + 12 * 12) F)
        ((Tensor.matMul 12 12 12 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 1002 :=
  divisionComplexity_matMul_waksman_le F (Ring.two_ne_zero hF) 12 12 12 1002
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003877

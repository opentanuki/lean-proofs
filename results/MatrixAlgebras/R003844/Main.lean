import OpenTanuki.Catalogue.QuadraticAlgorithm
import Mathlib.Algebra.CharP.Basic

/-! Over every field of characteristic other than two, a straight-line program with divisions
multiplies a `10 × 10` matrix by a `10 × 10` matrix with at most `595` products and divisions.
Waksman's commutative algorithm uses `595` products and no divisions. -/

namespace MatrixAlgebras.R003844

open OpenTanuki StraightLine

/-- Over every field of characteristic other than two, the number of products and divisions needed
to compute `⟨10, 10, 10⟩` as rational functions is at most `595`. -/
theorem main (F : Type*) [Field F] (hF : ringChar F ≠ 2) :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (10 * 10 + 10 * 10)) F)
          (Division.RatFun (10 * 10 + 10 * 10) F)
        ((Tensor.matMul 10 10 10 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 595 :=
  divisionComplexity_matMul_waksman_le F (Ring.two_ne_zero hF) 10 10 10 595
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003844

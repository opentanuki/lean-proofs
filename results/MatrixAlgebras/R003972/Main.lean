import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a straight-line program with divisions multiplies a `6
× 6` matrix by a `6 × 6` matrix with at most `141` products and divisions. Waksman's commutative
algorithm uses `141` products and no divisions. -/

namespace MatrixAlgebras.R003972

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the number of products and divisions needed to compute
`⟨6, 6, 6⟩` as rational functions is at most `141`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (6 * 6 + 6 * 6)) F)
          (Division.RatFun (6 * 6 + 6 * 6) F)
        ((Tensor.matMul 6 6 6 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 141 :=
  divisionComplexity_matMul_waksman_le F two_ne_zero 6 6 6 141 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003972

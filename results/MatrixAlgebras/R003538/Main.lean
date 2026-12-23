import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a straight-line program with divisions multiplies a `4
× 4` matrix by a `4 × 4` matrix with at most `46` products and divisions. Waksman's commutative
algorithm uses `46` products and no divisions. -/

namespace MatrixAlgebras.R003538

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the number of products and divisions needed to compute
`⟨4, 4, 4⟩` as rational functions is at most `46`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (4 * 4 + 4 * 4)) F)
          (Division.RatFun (4 * 4 + 4 * 4) F)
        ((Tensor.matMul 4 4 4 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 46 :=
  divisionComplexity_matMul_waksman_le F two_ne_zero 4 4 4 46 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R003538

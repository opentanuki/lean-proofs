import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field of characteristic zero, a straight-line program with divisions multiplies a `8
× 8` matrix by a `8 × 8` matrix with at most `316` products and divisions. Waksman's commutative
algorithm uses `316` products and no divisions. -/

namespace MatrixAlgebras.R004004

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the number of products and divisions needed to compute
`⟨8, 8, 8⟩` as rational functions is at most `316`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (8 * 8 + 8 * 8)) F)
          (Division.RatFun (8 * 8 + 8 * 8) F)
        ((Tensor.matMul 8 8 8 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 316 :=
  divisionComplexity_matMul_waksman_le F two_ne_zero 8 8 8 316 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end MatrixAlgebras.R004004

import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field, a straight-line program with divisions multiplies a `14 × 14` matrix by a `14
× 14` matrix with at most `1568` products and divisions. Winograd's commutative algorithm uses
`1568` products and no divisions. -/

namespace MatrixAlgebras.R003911

open OpenTanuki StraightLine

/-- Over every field, the number of products and divisions needed to compute `⟨14, 14, 14⟩` as
rational functions is at most `1568`. -/
theorem main (F : Type*) [Field F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (14 * 14 + 14 * 14)) F)
          (Division.RatFun (14 * 14 + 14 * 14) F)
        ((Tensor.matMul 14 14 14 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 1568 :=
  divisionComplexity_matMul_winograd_le F 14 14 14 1568 (by norm_num) (by norm_num)

end MatrixAlgebras.R003911

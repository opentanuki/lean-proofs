import OpenTanuki.Catalogue.Rosowski

/-! Over every field of characteristic zero, a straight-line program with divisions multiplies a `5
× 5` matrix by a `5 × 5` matrix with at most `85` products and divisions. Rosowski's commutative
algorithm uses `85` products and no divisions. -/

namespace MatrixAlgebras.R003564

open OpenTanuki StraightLine

/-- Over every field of characteristic zero, the number of products and divisions needed to compute
`⟨5, 5, 5⟩` as rational functions is at most `85`. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (5 * 5 + 5 * 5)) F)
          (Division.RatFun (5 * 5 + 5 * 5) F)
        ((Tensor.matMul 5 5 5 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 85 :=
  divisionComplexity_matMul_rosowski_odd_le F 5 5 5 85 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003564

import OpenTanuki.Catalogue.Rosowski

/-! Over every field, a straight-line program with divisions multiplies a `13 × 13` matrix by a `13
× 13` matrix with at most `1261` products and divisions. Rosowski's commutative algorithm uses
`1261` products and no divisions. -/

namespace MatrixAlgebras.R003892

open OpenTanuki StraightLine

/-- Over every field, the number of products and divisions needed to compute `⟨13, 13, 13⟩` as
rational functions is at most `1261`. -/
theorem main (F : Type*) [Field F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (13 * 13 + 13 * 13)) F)
          (Division.RatFun (13 * 13 + 13 * 13) F)
        ((Tensor.matMul 13 13 13 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 1261 :=
  divisionComplexity_matMul_rosowski_odd_le F 13 13 13 1261 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003892

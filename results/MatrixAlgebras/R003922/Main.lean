import OpenTanuki.Catalogue.Rosowski

/-! Over every field, a straight-line program with divisions multiplies a `15 × 15` matrix by a `15
× 15` matrix with at most `1905` products and divisions. Rosowski's commutative algorithm uses
`1905` products and no divisions. -/

namespace MatrixAlgebras.R003922

open OpenTanuki StraightLine

/-- Over every field, the number of products and divisions needed to compute `⟨15, 15, 15⟩` as
rational functions is at most `1905`. -/
theorem main (F : Type*) [Field F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (15 * 15 + 15 * 15)) F)
          (Division.RatFun (15 * 15 + 15 * 15) F)
        ((Tensor.matMul 15 15 15 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 1905 :=
  divisionComplexity_matMul_rosowski_odd_le F 15 15 15 1905 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003922

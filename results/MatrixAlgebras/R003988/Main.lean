import OpenTanuki.Catalogue.Rosowski

/-! Over every field, a straight-line program with divisions multiplies a `7 × 7` matrix by a `7 ×
7` matrix with at most `217` products and divisions. Rosowski's commutative algorithm uses `217`
products and no divisions. -/

namespace MatrixAlgebras.R003988

open OpenTanuki StraightLine

/-- Over every field, the number of products and divisions needed to compute `⟨7, 7, 7⟩` as rational
functions is at most `217`. -/
theorem main (F : Type*) [Field F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (7 * 7 + 7 * 7)) F)
          (Division.RatFun (7 * 7 + 7 * 7) F)
        ((Tensor.matMul 7 7 7 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 217 :=
  divisionComplexity_matMul_rosowski_odd_le F 7 7 7 217 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003988

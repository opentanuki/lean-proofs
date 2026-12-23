import OpenTanuki.Catalogue.Rosowski

/-! Over every field, a straight-line program with divisions multiplies a `9 × 9` matrix by a `9 ×
9` matrix with at most `441` products and divisions. Rosowski's commutative algorithm uses `441`
products and no divisions. -/

namespace MatrixAlgebras.R004023

open OpenTanuki StraightLine

/-- Over every field, the number of products and divisions needed to compute `⟨9, 9, 9⟩` as rational
functions is at most `441`. -/
theorem main (F : Type*) [Field F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (9 * 9 + 9 * 9)) F)
          (Division.RatFun (9 * 9 + 9 * 9) F)
        ((Tensor.matMul 9 9 9 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 441 :=
  divisionComplexity_matMul_rosowski_odd_le F 9 9 9 441 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R004023

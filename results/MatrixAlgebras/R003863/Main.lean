import OpenTanuki.Catalogue.Rosowski

/-! Over every field, a straight-line program with divisions multiplies a `11 × 11` matrix by a `11
× 11` matrix with at most `781` products and divisions. Rosowski's commutative algorithm uses `781`
products and no divisions. -/

namespace MatrixAlgebras.R003863

open OpenTanuki StraightLine

/-- Over every field, the number of products and divisions needed to compute `⟨11, 11, 11⟩` as
rational functions is at most `781`. -/
theorem main (F : Type*) [Field F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (11 * 11 + 11 * 11)) F)
          (Division.RatFun (11 * 11 + 11 * 11) F)
        ((Tensor.matMul 11 11 11 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 781 :=
  divisionComplexity_matMul_rosowski_odd_le F 11 11 11 781 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MatrixAlgebras.R003863

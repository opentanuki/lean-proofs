import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field, a straight-line program with divisions multiplies a `6 × 6` matrix by a `6 ×
6` matrix with at most `144` products and divisions. Winograd's commutative algorithm uses `144`
products and no divisions. -/

namespace MatrixAlgebras.R003975

open OpenTanuki StraightLine

/-- Over every field, the number of products and divisions needed to compute `⟨6, 6, 6⟩` as rational
functions is at most `144`. -/
theorem main (F : Type*) [Field F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (6 * 6 + 6 * 6)) F)
          (Division.RatFun (6 * 6 + 6 * 6) F)
        ((Tensor.matMul 6 6 6 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 144 :=
  divisionComplexity_matMul_winograd_le F 6 6 6 144 (by norm_num) (by norm_num)

end MatrixAlgebras.R003975

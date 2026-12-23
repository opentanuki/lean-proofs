import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field, a straight-line program with divisions multiplies a `8 × 8` matrix by a `8 ×
8` matrix with at most `320` products and divisions. Winograd's commutative algorithm uses `320`
products and no divisions. -/

namespace MatrixAlgebras.R004009

open OpenTanuki StraightLine

/-- Over every field, the number of products and divisions needed to compute `⟨8, 8, 8⟩` as rational
functions is at most `320`. -/
theorem main (F : Type*) [Field F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (8 * 8 + 8 * 8)) F)
          (Division.RatFun (8 * 8 + 8 * 8) F)
        ((Tensor.matMul 8 8 8 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 320 :=
  divisionComplexity_matMul_winograd_le F 8 8 8 320 (by norm_num) (by norm_num)

end MatrixAlgebras.R004009

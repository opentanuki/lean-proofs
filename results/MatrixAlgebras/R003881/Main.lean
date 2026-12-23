import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field, a straight-line program with divisions multiplies a `12 × 12` matrix by a `12
× 12` matrix with at most `1008` products and divisions. Winograd's commutative algorithm uses
`1008` products and no divisions. -/

namespace MatrixAlgebras.R003881

open OpenTanuki StraightLine

/-- Over every field, the number of products and divisions needed to compute `⟨12, 12, 12⟩` as
rational functions is at most `1008`. -/
theorem main (F : Type*) [Field F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (12 * 12 + 12 * 12)) F)
          (Division.RatFun (12 * 12 + 12 * 12) F)
        ((Tensor.matMul 12 12 12 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 1008 :=
  divisionComplexity_matMul_winograd_le F 12 12 12 1008 (by norm_num) (by norm_num)

end MatrixAlgebras.R003881

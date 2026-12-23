import OpenTanuki.Catalogue.QuadraticAlgorithm

/-! Over every field, a straight-line program with divisions multiplies a `10 × 10` matrix by a `10
× 10` matrix with at most `600` products and divisions. Winograd's commutative algorithm uses `600`
products and no divisions. -/

namespace MatrixAlgebras.R003851

open OpenTanuki StraightLine

/-- Over every field, the number of products and divisions needed to compute `⟨10, 10, 10⟩` as
rational functions is at most `600`. -/
theorem main (F : Type*) [Field F] :
    Division.complexity Division.Costs.multiplicative
      (fun k => algebraMap (MvPolynomial (Fin (10 * 10 + 10 * 10)) F)
          (Division.RatFun (10 * 10 + 10 * 10) F)
        ((Tensor.matMul 10 10 10 : Tensor _ _ _ F).bilinearPolynomial k)) ≤ 600 :=
  divisionComplexity_matMul_winograd_le F 10 10 10 600 (by norm_num) (by norm_num)

end MatrixAlgebras.R003851

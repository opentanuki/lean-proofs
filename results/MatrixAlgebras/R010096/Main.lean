import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.MatrixWeightedOneLayerBoundary

/-! Over every commutative ring with the strong rank condition and for all weights `D_a`, `D_b`,
`D_c` and corner coefficients `λ`, the matrix-weighted one-layer boundary has tensor rank at most
`(a+1)^2(b+1)(c+1)`, the product of the dimension `(a+1)(b+1)` of the first input and the dimension
`(a+1)(c+1)` of the output. -/

namespace MatrixAlgebras.R010096

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the matrix-weighted one-layer
boundary `S_{D,λ}` has tensor rank at most `(a + 1) ^ 2 * (b + 1) * (c + 1)`. -/
theorem main (a b c : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R]
    (Da : Matrix (Fin a) (Fin a) R) (Db : Matrix (Fin b) (Fin b) R) (Dc : Matrix (Fin c) (Fin c) R)
    (lam : R) :
    bilinearRank (matrixWeightedOneLayerBoundary R a b c Da Db Dc lam) ≤
      (a + 1) ^ 2 * (b + 1) * (c + 1) :=
  (bilinearRank_pi_le_mul_output _).trans_eq (by ring)

end MatrixAlgebras.R010096

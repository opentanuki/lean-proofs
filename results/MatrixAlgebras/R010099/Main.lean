import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.MultilevelStructuredMatrixVectorProduct

/-! Over every commutative ring with the strong rank condition, the multilevel structured
matrix-vector product with `P = P_1 ·s P_s` coefficients and matrices of size `N = k_1 ·s k_s` has
tensor rank at most `PN`, the product of the dimensions of its two inputs. -/

namespace MatrixAlgebras.R010099

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the multilevel structured
matrix-vector product with levels of sizes `k j` and `P j` spanning matrices has tensor rank at most
`(∏ j, P j) * (∏ j, k j)`, the number `P` of coefficients times the size `N` of the matrix. -/
theorem main (s : ℕ) (k P : Fin s → ℕ) (R : Type*) [CommRing R] [StrongRankCondition R]
    (B : (j : Fin s) → Fin (P j) → Matrix (Fin (k j)) (Fin (k j)) R) :
    bilinearRank (multilevelStructuredMatrixVectorProduct R s k P B) ≤ (∏ j, P j) * ∏ j, k j :=
  bilinearRank_pi_le_mul _

end MatrixAlgebras.R010099

import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.MatrixMultiplicationWithFixedSparsityPatterns

/-! Over every commutative ring with the strong rank condition, the product of an `a × b` matrix
supported on the `s` positions of `P` and a `b × c` matrix supported on the `t` positions of `Q` has
tensor rank at most `st`, the product of the dimensions of its two inputs. -/

namespace MatrixAlgebras.R010100

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the product of matrices
supported on the patterns `P` and `Q` has tensor rank at most `P.card * Q.card`. -/
theorem main (a b c : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R]
    (P : Finset (Fin a × Fin b)) (Q : Finset (Fin b × Fin c)) :
    bilinearRank (matrixMultiplicationWithFixedSparsityPatterns R a b c P Q) ≤ P.card * Q.card := by
  refine (bilinearRank_pi_le_mul _).trans_eq ?_
  rw [length_rowMajorPositions, length_rowMajorPositions]
  simp

end MatrixAlgebras.R010100

import OpenTanuki.Algebra.NaiveBounds
import Catalogue.AlmostAbelianLieAlgebras

/-! Over every field, the bracket of the almost-abelian Lie algebra `F ⋉_D F^(d-1)` has tensor rank
at most the square of the dimension `d` of the algebra: expanding both factors in the basis writes
the map with one product for each pair of basis elements. -/

namespace AlmostAbelianLieAlgebras.R007030

open OpenTanuki Catalogue Module

/-- Over every field, the bracket of the almost-abelian Lie algebra `F ⋉_D F^(d-1)` has tensor rank
at most `d ^ 2`: one product for each pair of basis elements. -/
theorem main (d : ℕ) (F : Type*) [Field F] (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    bilinearRank (almostAbelianLieBracket d F D) ≤ d ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (almostAbelianLieBracket d F D)
  rw [finrank_eq_of_basis (AlmostAbelianLieAlgebras.basis d F D)] at h
  exact le_of_le_of_eq h (sq _).symm

end AlmostAbelianLieAlgebras.R007030

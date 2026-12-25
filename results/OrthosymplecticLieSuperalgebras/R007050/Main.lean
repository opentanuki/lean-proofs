import OpenTanuki.Algebra.NaiveBounds
import Catalogue.OrthosymplecticLieSuperalgebras

/-! Over every field in which `2` is invertible, the supercommutator of the orthosymplectic Lie
superalgebra `osp(1|2n)` has tensor rank at most the square of the dimension `n * (2 * n + 1) + 2 *
n` of the algebra: expanding both factors in the basis writes the map with one product for each pair
of basis elements. -/

namespace OrthosymplecticLieSuperalgebras.R007050

open OpenTanuki Catalogue Module

/-- Over every field in which `2` is invertible, the supercommutator of the orthosymplectic Lie
superalgebra `osp(1|2n)` has tensor rank at most `(n * (2 * n + 1) + 2 * n) ^ 2`: one product for
each pair of basis elements. -/
theorem main (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    bilinearRank (orthosymplecticLieSuperbracket n F) ≤ (n * (2 * n + 1) + 2 * n) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (orthosymplecticLieSuperbracket n F)
  rw [finrank_eq_of_basis (OrthosymplecticLieSuperalgebras.basis n F)] at h
  exact le_of_le_of_eq h (sq _).symm

end OrthosymplecticLieSuperalgebras.R007050

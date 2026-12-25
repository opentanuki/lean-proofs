import OpenTanuki.Algebra.NaiveBounds
import Catalogue.SymplecticBlockLieAlgebras

/-! Over every field of characteristic `p`, the bracket of the symplectic Block Lie algebra `H(2m;
1)` has tensor rank at most the square of the dimension `p ^ (2 * m) - 1` of the algebra: expanding
both factors in the basis writes the map with one product for each pair of basis elements. -/

namespace SymplecticBlockLieAlgebras.R007055

open OpenTanuki Catalogue Module

/-- Over every field of characteristic `p`, the bracket of the symplectic Block Lie algebra `H(2m;
1)` has tensor rank at most `(p ^ (2 * m) - 1) ^ 2`: one product for each pair of basis elements. -/
theorem main (m p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    bilinearRank (symplecticBlockLieBracket m p F) ≤ (p ^ (2 * m) - 1) ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (symplecticBlockLieBracket m p F)
  rw [finrank_eq_of_basis (SymplecticBlockLieAlgebras.basis m p F)] at h
  exact le_of_le_of_eq h (sq _).symm

end SymplecticBlockLieAlgebras.R007055

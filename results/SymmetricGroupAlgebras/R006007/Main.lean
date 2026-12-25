import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SymmetricGroupAlgebras

/-! Over every nonzero commutative ring, multiplication in `R[S_n]`, for the symmetric group `S_n`,
has tensor rank at most `(n!)²`. One product suffices for each of the `(n!)²` pairs of basis
elements. -/

namespace SymmetricGroupAlgebras.R006007

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, such as every nonzero
commutative ring, multiplication in `R[S_n]` has tensor rank at most `(n!)²`. -/
theorem main (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (symmetricGroupAlgebraMultiplication n R) ≤ n.factorial ^ 2 := by
  have h := bilinearRank_le_finrank_mul_finrank (symmetricGroupAlgebraMultiplication n R)
  rw [finrank_eq_of_basis (SymmetricGroupAlgebras.basis n R)] at h
  exact h.trans_eq (by ring)

end SymmetricGroupAlgebras.R006007
